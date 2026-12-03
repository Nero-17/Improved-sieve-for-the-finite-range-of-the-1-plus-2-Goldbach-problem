#!/usr/bin/env bash
set -euo pipefail

kit="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
workspace="$(cd "$1" && pwd)"
fixed_sources="$workspace/src"
mkdir -p "$2"
run="$(cd "$2" && pwd)"
workers="${3:-12}"
stage="${4:-all}"
shard_start="${5:-0}"
shard_end="${6:-1320}"
case "$stage" in
  prepare|arithmetic|coverage|all) ;;
  *) echo "Expected stage: prepare, arithmetic, coverage, or all" >&2; exit 2 ;;
esac
if [[ ! "$shard_start" =~ ^(0|[1-9][0-9]{0,3})$ || ! "$shard_end" =~ ^[1-9][0-9]{0,3}$ ]] ||
    ((shard_start >= shard_end || shard_end > 1320)); then
  echo "Expected a nonempty shard range within [0,1320)" >&2
  exit 2
fi
batch="corpus"
if ((shard_start != 0 || shard_end != 1320)); then
  if [[ "$stage" != prepare && "$stage" != arithmetic ]]; then
    echo "A partial shard range can run only the prepare or arithmetic stage" >&2
    exit 2
  fi
  batch="shard-${shard_start}-$((shard_end - 1))"
fi
export LC_ALL=C

exec 8>"$run/supervisor.lock"
flock -n 8
if [[ "$stage" == coverage ]] &&
    ! grep -q $'\tarithmetic-ready\tcorpus$' "$run/progress.tsv"; then
  echo "The existing arithmetic replay must reach arithmetic-ready before coverage" >&2
  exit 3
fi
source_dir="$run/sources"
build_dir="$run/objects"
pending_dir="$run/pending"
logs="$run/logs"
mkdir -p "$source_dir" "$build_dir" "$pending_dir" "$logs"

export PATH="$HOME/.elan/bin:$PATH"
cd "$workspace"
lean --version | tee "$run/toolchain.txt"
grep -q 'version 4.36.0,.*commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9,' "$run/toolchain.txt"
checker="$(lean --print-prefix)/bin/leanchecker"
test -x "$checker"
export LEAN_PATH="$build_dir"

emit_status() {
  local phase="$1"
  local module="$2"
  printf '%s\t%s\t%s\n' "$(date -u +%FT%TZ)" "$phase" "$module" >> "$run/progress.tsv"
}

measure() {
  local report="$1"
  shift
  if [[ -x /usr/bin/time ]]; then
    /usr/bin/time -v -o "$report" "$@"
    return
  fi
  python3 - "$report" "$@" <<'PY'
from pathlib import Path
import resource
import subprocess
import sys
import time

started = time.monotonic()
result = subprocess.run(sys.argv[2:], stdin=subprocess.DEVNULL, check=False)
usage = resource.getrusage(resource.RUSAGE_CHILDREN)
Path(sys.argv[1]).write_text(
    f"wall_s={time.monotonic() - started:.3f} peak_rss_kib={usage.ru_maxrss} "
    f"exit_code={result.returncode}\n",
    encoding="utf-8",
)
raise SystemExit(result.returncode)
PY
}

compile_once() {
  local module="$1"
  local input="$source_dir/$module.lean"
  local output="$build_dir/$module.olean"
  local identity="$logs/$module.compile.sha256"
  local pending="$pending_dir/$module.olean"
  if [[ -f "$identity" ]] && sha256sum --status -c "$identity"; then
    return
  fi
  emit_status compile-start "$module"
  rm -f -- "$pending" "$pending.server" "$pending.private"
  if ! measure "$logs/$module.compile.time" \
      lean -j1 --root="$source_dir" -o "$pending" "$input" \
        >"$logs/$module.compile.log" 2>&1; then
    emit_status compile-failed "$module"
    return 1
  fi
  mv -- "$pending"* "$build_dir/"
  sha256sum "$input" "$output"* > "$identity"
  emit_status compile-verified "$module"
}

replay_once() {
  local module="$1"
  local output="$build_dir/$module.olean"
  local identity="$logs/$module.replay.sha256"
  if [[ -f "$identity" ]] && sha256sum --status -c "$identity"; then
    return
  fi
  emit_status replay-start "$module"
  if ! measure "$logs/$module.replay.time" \
      "$checker" -v "$module" >"$logs/$module.replay.log" 2>&1; then
    emit_status replay-failed "$module"
    return 1
  fi
  sha256sum "$output"* > "$identity"
  emit_status replay-verified "$module"
}

check_shard() {
  compile_once "$1" && replay_once "$1"
}

kit_manifest="$run/kit.sha256"
if [[ -f "$kit_manifest" ]]; then
  sha256sum --status -c "$kit_manifest"
else
  sha256sum "$kit/sprint_central_integral.py" "$fixed_sources/SprintCentralIntegralKernel.lean" \
    "$fixed_sources/SprintCentralIntegralRows.lean" "$fixed_sources/SprintCentralIntegralCoveredRows.lean" > "$kit_manifest"
fi
if [[ ! -f "$run/sources.sha256" ]]; then
  emit_status generation-start corpus
  measure "$logs/generate.time" python3 "$kit/sprint_central_integral.py" \
    --lean-corpus "$source_dir" --rows-per-shard 1 --capacities-per-check 256 --binary-pack-size 8 \
    >"$logs/generate.log" 2>&1
  for module in Kernel Rows CoveredRows; do
    cp "$fixed_sources/SprintCentralIntegral$module.lean" "$source_dir/"
  done
  sha256sum "$source_dir"/*.lean > "$run/sources.sha256"
  emit_status generation-verified corpus
else
  sha256sum --status -c "$run/sources.sha256"
fi

check_shard SprintCentralIntegralKernel
check_shard SprintCentralIntegralRows
export run source_dir build_dir pending_dir logs checker
export -f emit_status measure compile_once replay_once check_shard

mapfile -t data_modules < <(printf '%s\n' "$source_dir"/SprintCentralIntegralData*.lean |
  sed -E 's|.*/([^/]+)\.lean$|\1|')
mapfile -t check_modules < <(printf '%s\n' "$source_dir"/SprintCentralIntegralChecks*.lean |
  sed -E 's|.*/([^/]+)\.lean$|\1|')
mapfile -t coverage_modules < <(printf '%s\n' "$source_dir"/SprintCentralIntegralCoverage[0-9]*.lean |
  sed -E 's|.*/([^/]+)\.lean$|\1|')
for count in "${#data_modules[@]}" "${#check_modules[@]}" "${#coverage_modules[@]}"; do
  test "$count" -eq 1320
done
if [[ "$stage" != coverage ]]; then
  if [[ "$batch" != corpus ]]; then
    shard_count=$((shard_end - shard_start))
    check_modules=("${check_modules[@]:shard_start:shard_count}")
    # A check imports both the current and previous numeric data modules.
    # Files are sorted lexically, so that dependency can cross a slice boundary.
    mapfile -t data_modules < <(
      for module in "${check_modules[@]}"; do
        suffix="${module#SprintCentralIntegralChecks}"
        printf 'SprintCentralIntegralData%s\n' "$suffix"
        if ((10#$suffix > 0)); then
          printf 'SprintCentralIntegralData%03d\n' "$((10#$suffix - 1))"
        fi
      done | sort -u
    )
  fi
  printf '%s\n' "${check_modules[@]}" > "$run/shards.txt"
  printf '%s\0' "${data_modules[@]}" |
    xargs -0 -r -n1 -P "$workers" bash -c 'check_shard "$1"' _
  emit_status data-ready "$batch"
  if [[ "$stage" == prepare ]]; then exit 0; fi

  printf '%s\0' "${check_modules[@]}" |
    xargs -0 -r -n1 -P "$workers" bash -c 'check_shard "$1"' _
  emit_status arithmetic-ready "$batch"
  if [[ "$stage" == arithmetic ]]; then exit 0; fi
fi

coverage_manifest="$run/coverage-sources.sha256"
if [[ -f "$coverage_manifest" ]]; then
  sha256sum --status -c "$coverage_manifest"
else
  python3 "$kit/sprint_central_integral.py" --lean-coverage "$source_dir" \
    --rows-per-shard 1 --coverage-group-size 32
  sha256sum "$source_dir"/SprintCentralIntegralCoverageGroup*.lean \
    "$source_dir/SprintCentralIntegralCoverageChunked.lean" > "$coverage_manifest.pending"
  mv -- "$coverage_manifest.pending" "$coverage_manifest"
fi

check_shard SprintCentralIntegralCorpus
library_path="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$build_dir:$library_path"
check_shard SprintCentralIntegralCoveredRows
printf '%s\0' "${coverage_modules[@]}" |
  xargs -0 -r -n1 -P "$workers" bash -c 'check_shard "$1"' _
mapfile -t coverage_groups < <(printf '%s\n' "$source_dir"/SprintCentralIntegralCoverageGroup*.lean |
  sed -E 's|.*/([^/]+)\.lean$|\1|')
test "${#coverage_groups[@]}" -eq 42

first_group="${coverage_groups[0]}"
check_shard "$first_group"
group_workers=1
if [[ -f "$logs/$first_group.compile.time" && -f "$logs/$first_group.replay.time" ]]; then
  peak=$(awk '
    /Maximum resident set size/ { if ($NF > peak) peak = $NF }
    {
      for (i = 1; i <= NF; i++) {
        if ($i ~ /^peak_rss_kib=/) {
          split($i, field, "=")
          if (field[2] + 0 > peak) peak = field[2] + 0
        }
      }
    }
    END { print peak + 0 }
  ' "$logs/$first_group.compile.time" "$logs/$first_group.replay.time")
  available=$(awk '/^MemAvailable:/ {print $2}' /proc/meminfo)
  if ((peak > 0 && available > 8388608)); then
    capacity=$(((available - 8388608) / (peak + peak / 4)))
    if ((capacity > workers)); then capacity="$workers"; fi
    if ((capacity > 1)); then group_workers="$capacity"; fi
  fi
fi
emit_status coverage-group-workers "$group_workers"
printf '%s\0' "${coverage_groups[@]:1}" |
  xargs -0 -r -n1 -P "$group_workers" bash -c 'check_shard "$1"' _
check_shard SprintCentralIntegralCoverageChunked
emit_status coverage-ready corpus
