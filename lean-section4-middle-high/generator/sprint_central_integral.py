"""Generate a kernel-checkable upper-grid batch for the r016 integral recurrence."""

import argparse
from fractions import Fraction
from pathlib import Path


MESH = 128
UNIT = 10**12
CAPACITY_LIMIT = 7335
ROWS = (105, 120, 140, 165, 200, 285)
PACK_SIZE = 40
PACK_BITS = 48


def ceil_div(numerator, denominator):
    return (numerator + denominator - 1) // denominator


def upper_rows(top_limit, capacity_limit):
    """Yield the untested, tested, and continuation-only integer enclosures."""
    untested = [0] * (capacity_limit + 1)
    tested = untested.copy()
    extra = untested.copy()
    yield MESH, (untested, tested, extra)

    for height in range(MESH + 1, top_limit + 1):
        lower = height - 1
        lower_third = 3 * lower
        upper_third = 3 * height
        next_untested = [0] * (capacity_limit + 1)
        next_tested = next_untested.copy()
        next_extra = next_untested.copy()
        reject_first = ceil_div(MESH * UNIT, lower * height)

        for capacity in range(capacity_limit + 1):
            reduced = max(0, capacity - height)
            if capacity < height:
                next_tested[capacity] = tested[capacity] + reject_first
                next_untested[capacity] = untested[capacity] + ceil_div(next_tested[0], lower)
            else:
                next_untested[capacity] = untested[capacity] + ceil_div(next_tested[reduced], lower)
                stop = max(lower_third, min(upper_third, capacity))
                continuation = ceil_div(
                    (stop - lower_third) * next_untested[reduced], lower_third
                )
                singleton = ceil_div(
                    (upper_third - stop) * MESH * UNIT, stop * height
                )
                next_tested[capacity] = tested[capacity] + continuation + singleton

            extra_stop = max(lower_third, min(upper_third, capacity + 1))
            next_extra[capacity] = extra[capacity] + ceil_div(
                (extra_stop - lower_third) * next_untested[reduced], lower_third
            )

        untested, tested, extra = next_untested, next_tested, next_extra
        yield height, (untested, tested, extra)


def endpoint_values():
    """Recompute the exact six rational endpoint estimates outside Lean."""
    theta = Fraction(19, 40)
    a = Fraction(3, 32)
    d = Fraction(21, 80)
    singleton_cap = Fraction(53585861388132, 10**14)
    endpoint_heights = {
        ceil_div(MESH * 5 * bound, 126): bound for bound in ROWS
    }
    for height, (untested, _, extra) in upper_rows(max(endpoint_heights), CAPACITY_LIMIT):
        if height not in endpoint_heights:
            continue

        bound = endpoint_heights[height]
        cutoff = Fraction(126, 5 * bound)
        mark_left = a
        total = 0
        for capacity in range(int(MESH * (theta - a) / (a * cutoff)), -1, -1):
            mark_right = min(d, theta - a * cutoff * Fraction(capacity, MESH))
            if mark_right > mark_left:
                ratio = (mark_right - mark_left) / mark_left
                cell = (ratio - ratio**2 / 2 + ratio**3 / 3) * UNIT / 2
                total += ceil_div(cell.numerator, cell.denominator) * extra[capacity]
                mark_left = mark_right
            if mark_right == d:
                break

        assert mark_left == d
        root_capacity = int(MESH * theta / (a * cutoff))
        root = untested[root_capacity]
        lower = 1 - Fraction(root, UNIT) / cutoff - singleton_cap - Fraction(total, UNIT**2) / cutoff
        print(bound, height, root_capacity, root, total, int(lower * 10**6), flush=True)


def packed_chunks(values, pack_size):
    chunks = []
    for start in range(0, len(values), pack_size):
        block = 0
        for offset, value in enumerate(values[start : start + pack_size]):
            assert 0 <= value < 1 << PACK_BITS
            block |= value << (offset * PACK_BITS)
        chunks.append(str(block))
    return chunks


def pack_row(values):
    return "#[" + ", ".join(packed_chunks(values, PACK_SIZE)) + "]"


def write_packed_data(output, first, rows):
    for column, parity in enumerate(("untested", "tested", "extra")):
        output.write(f"def {parity}Data : Array (Array Nat) := #[\n")
        output.write(",\n".join(pack_row(row[column]) for row in rows))
        output.write("\n]\n\n")
    output.write(
        "def entry (packed : Array (Array Nat)) (height capacity : Nat) : Nat :=\n"
        f"  let block := (packed[height - {first}]?.getD #[])[capacity / {PACK_SIZE}]?.getD 0\n"
        f"  (block >>> ({PACK_BITS} * (capacity % {PACK_SIZE}))) % {1 << PACK_BITS}\n\n"
        "def bounds : NaturalBounds := ⟨entry untestedData, entry testedData, entry extraData⟩\n\n"
    )


def binary_lookup(candidates, identifier, offset=0):
    if all(candidate == candidates[0] for candidate in candidates):
        return candidates[0]
    half = len(candidates) // 2
    split = offset + half
    lower = binary_lookup(candidates[:half], identifier, offset)
    upper = binary_lookup(candidates[half:], identifier, split)
    return f"(if {identifier} < {split} then {lower} else {upper})"


def write_binary_packed_data(output, first, rows, pack_size):
    for column, parity in enumerate(("untested", "tested", "extra")):
        names = []
        for offset, row in enumerate(rows):
            name = f"{parity}Row{first + offset}"
            names.append(name)
            chunks = packed_chunks(row[column], pack_size)
            expression = binary_lookup(chunks, "block")
            argument = "block" if "if block " in expression else "_"
            output.write(
                f"private def {name} ({argument} : Nat) : Nat :=\n"
                f"  {expression}\n\n"
            )
        height_expression = binary_lookup(names, "height", first)
        height_argument = "height" if "if height " in height_expression else "_"
        output.write(
            f"private def {parity}Data ({height_argument} : Nat) : Nat → Nat :=\n"
            f"  {height_expression}\n\n"
        )
    output.write(
        "private def entry (packed : Nat → Nat → Nat) (height capacity : Nat) : Nat :=\n"
        f"  let block := packed height (capacity / {pack_size})\n"
        f"  (block >>> ({PACK_BITS} * (capacity % {pack_size}))) % {1 << PACK_BITS}\n\n"
        "def bounds : NaturalBounds := ⟨entry untestedData, entry testedData, entry extraData⟩\n\n"
    )


def write_kernel_batch(target, first, count, cap, capacities_per_check, binary_pack_size=0):
    """Write self-contained Nat data and small independent kernel checks."""
    top = first + count - 1
    data = [
        row for height, row in upper_rows(top, cap) if first - 1 <= height
    ]
    with target.open("w", encoding="utf-8", newline="\n") as output:
        output.write("import SprintCentralIntegralKernel\n\n")
        output.write("namespace UnifiedSievePilot.SprintCentralIntegral\n\n")
        output.write(f"namespace Batch{first}To{top}Cap{cap}\n\n")
        if binary_pack_size:
            write_binary_packed_data(output, first - 1, data, binary_pack_size)
        else:
            write_packed_data(output, first - 1, data)
        for height in range(first, top + 1):
            for capacity in range(0, cap + 1, capacities_per_check):
                size = min(capacities_per_check, cap + 1 - capacity)
                output.write(
                    "set_option maxRecDepth 32768 in\n"
                    "set_option maxHeartbeats 3000000 in\n"
                    f"theorem checked{height}_{capacity} :\n"
                    f"    gridBlockChecked {MESH} {UNIT} bounds {height} 1 {capacity} {size} = true :=\n"
                    "  by decide +kernel\n\n"
                )
        output.write(f"end Batch{first}To{top}Cap{cap}\n\n")
        output.write("end UnifiedSievePilot.SprintCentralIntegral\n")


def write_corpus_data(target, name, first, rows, binary_pack_size):
    with target.open("w", encoding="utf-8", newline="\n") as output:
        output.write("import SprintCentralIntegralKernel\n\n")
        output.write(f"namespace UnifiedSievePilot.SprintCentralIntegral.{name}\n\n")
        if binary_pack_size:
            write_binary_packed_data(output, first, rows, binary_pack_size)
        else:
            write_packed_data(output, first, rows)
        output.write(f"end UnifiedSievePilot.SprintCentralIntegral.{name}\n")


def write_corpus_checks(directory, shard, first, last, width, count, data_names):
    valid_cap = count * width - 1
    check_name = f"SprintCentralIntegralChecks{shard:03}"
    with (directory / f"{check_name}.lean").open("w", encoding="utf-8", newline="\n") as output:
        output.write("import SprintCentralIntegralRows\n")
        output.write(f"import {data_names[shard]}\n")
        if shard:
            output.write(f"import {data_names[shard - 1]}\n")
        output.write("\n")
        output.write(f"namespace UnifiedSievePilot.SprintCentralIntegral.{check_name}\n\n")
        if shard:
            output.write(
                "def localDataAt (height : Nat) : NaturalBounds :=\n"
                f"  if height < {first} then {data_names[shard - 1]}.bounds else {data_names[shard]}.bounds\n\n"
            )
        else:
            output.write(f"def localDataAt (_ : Nat) : NaturalBounds := {data_names[shard]}.bounds\n\n")
        output.write("def localBounds : NaturalBounds := rowsByHeight localDataAt\n\n")
        for height in range(first, last + 1):
            for batch in range(count):
                output.write(
                    "set_option maxRecDepth 32768 in\n"
                    "set_option maxHeartbeats 3000000 in\n"
                    f"theorem checked{height}_{batch} :\n"
                    f"    gridBlockChecked {MESH} {UNIT} localBounds {height} 1 {batch * width} {width} = true :=\n"
                    "  by decide +kernel\n\n"
                )
        output.write(f"end UnifiedSievePilot.SprintCentralIntegral.{check_name}\n")

    cover_name = f"SprintCentralIntegralCoverage{shard:03}"
    with (directory / f"{cover_name}.lean").open("w", encoding="utf-8", newline="\n") as output:
        output.write(f"import {check_name}\nimport SprintCentralIntegralCoveredRows\n\n")
        output.write(f"namespace UnifiedSievePilot.SprintCentralIntegral.{cover_name}\n")
        output.write(f"open {check_name}\n\n")
        for height in range(first, last + 1):
            output.write(
                f"private theorem row{height} (capacity : Nat) (inside : capacity ≤ {valid_cap}) :\n"
                f"    gridCellChecked {MESH} {UNIT} localBounds {height} capacity = true := by\n"
                f"  generalize partition : capacity / {width} = batch\n"
                f"  have remainder := Nat.mod_lt capacity (by decide : 0 < {width})\n"
                f"  have decomposition := Nat.mod_add_div capacity {width}\n"
                "  rw [partition] at decomposition\n"
                f"  have batchUpper : batch < {count} := by omega\n"
                f"  have cellLower : {width} * batch ≤ capacity := by omega\n"
                f"  have cellUpper : capacity < {width} * batch + {width} := by omega\n"
                f"  have block : gridBlockChecked {MESH} {UNIT} localBounds {height} 1 "
                f"({width} * batch) {width} = true := by\n"
                "    interval_cases batch\n"
            )
            for batch in range(count):
                output.write(f"    · exact checked{height}_{batch}\n")
            output.write(
                "  exact gridCellChecked_of_block block (by omega) (by omega) cellLower cellUpper\n\n"
            )
        output.write(
            f"theorem covered (height capacity : Nat) (first : {first} ≤ height) (last : height ≤ {last})\n"
            f"    (inside : capacity ≤ {valid_cap}) : gridCellChecked {MESH} {UNIT} localBounds height capacity = true := by\n"
            "  interval_cases height\n"
        )
        for height in range(first, last + 1):
            output.write(f"  · exact row{height} capacity inside\n")
        output.write(f"\nend UnifiedSievePilot.SprintCentralIntegral.{cover_name}\n")


def write_coverage_branch(output, shard, rows_per_shard):
    first_checked = MESH + 1
    first = first_checked + rows_per_shard * shard
    check_name = f"SprintCentralIntegralChecks{shard:03}"
    cover_name = f"SprintCentralIntegralCoverage{shard:03}"
    output.write(
        f"  · have current : {check_name}.localDataAt height = corpusDataAt height := by\n"
        f"      unfold {check_name}.localDataAt corpusDataAt\n"
    )
    if shard:
        output.write(f"      rw [if_neg (by omega : ¬height < {first})]\n")
    output.write("      rw [partition] <;> rfl\n")
    output.write(
        f"    have previous : {check_name}.localDataAt (height - 1) = corpusDataAt (height - 1) := by\n"
        f"      unfold {check_name}.localDataAt corpusDataAt\n"
    )
    if shard:
        output.write(
            f"      by_cases firstRow : height = {first}\n"
            f"      · have priorShard : (height - 1 - {first_checked}) / {rows_per_shard} = {shard - 1} := by omega\n"
            f"        rw [if_pos (by omega : height - 1 < {first}), priorShard] <;> rfl\n"
            f"      · have priorShard : (height - 1 - {first_checked}) / {rows_per_shard} = {shard} := by omega\n"
            f"        rw [if_neg (by omega : ¬height - 1 < {first}), priorShard] <;> rfl\n"
        )
    else:
        output.write(
            f"      have priorShard : (height - 1 - {first_checked}) / {rows_per_shard} = 0 := by omega\n"
            "      rw [priorShard] <;> rfl\n"
        )
    output.write(
        f"    have agree := gridCellChecked_rows_congr (mesh := {MESH}) (unit := {UNIT}) "
        "(height := height) (capacity := capacity) previous current\n"
        "    unfold corpus\n"
        "    rw [← agree]\n"
        f"    exact {cover_name}.covered height capacity (by omega) (by omega) (by omega)\n"
    )


def write_chunked_coverage(directory, rows_per_shard, group_size, height_limit, capacity_limit):
    directory.mkdir(exist_ok=True, parents=True)
    shard_count = ceil_div(height_limit - MESH, rows_per_shard)
    groups = [(start, min(start + group_size, shard_count))
              for start in range(0, shard_count, group_size)]
    index = f"(height - {MESH + 1}) / {rows_per_shard}"
    arguments = (
        f"(height : Nat) (first : {MESH} < height) (last : height ≤ {height_limit})\n"
        f"    (capacity : Nat) (inside : capacity ≤ {capacity_limit})"
    )
    conclusion = f"gridCellChecked {MESH} {UNIT} corpus height capacity = true := by\n"
    namespace = "UnifiedSievePilot.SprintCentralIntegral"
    for group, (start, end) in enumerate(groups):
        module = f"SprintCentralIntegralCoverageGroup{group:03}"
        with (directory / f"{module}.lean").open("w", encoding="utf-8", newline="\n") as output:
            output.write("import SprintCentralIntegralCorpus\n")
            for shard in range(start, end):
                output.write(f"import SprintCentralIntegralCoverage{shard:03}\n")
            output.write(
                f"\nnamespace {namespace}.{module}\n\n"
                "set_option maxHeartbeats 15000000 in\n"
                f"theorem checked {arguments}\n"
                f"    (groupLower : {start} ≤ {index}) (groupUpper : {index} < {end}) :\n"
                f"    {conclusion}"
                f"  generalize partition : {index} = shard\n"
                f"  have remainder := Nat.mod_lt (height - {MESH + 1}) (by decide : 0 < {rows_per_shard})\n"
                f"  have decomposition := Nat.mod_add_div (height - {MESH + 1}) {rows_per_shard}\n"
                "  rw [partition] at decomposition groupLower groupUpper\n"
                "  interval_cases shard\n"
            )
            for shard in range(start, end):
                write_coverage_branch(output, shard, rows_per_shard)
            output.write(f"\nend {namespace}.{module}\n")

    with (directory / "SprintCentralIntegralCoverageChunked.lean").open(
            "w", encoding="utf-8", newline="\n") as output:
        for group in range(len(groups)):
            output.write(f"import SprintCentralIntegralCoverageGroup{group:03}\n")
        output.write(
            f"\nnamespace {namespace}\n\n"
            "set_option maxHeartbeats 15000000 in\n"
            f"theorem checkedCorpusChunked {arguments} :\n"
            f"    {conclusion}"
            f"  generalize partition : {index} = shard\n"
            f"  have remainder := Nat.mod_lt (height - {MESH + 1}) (by decide : 0 < {rows_per_shard})\n"
            f"  have decomposition := Nat.mod_add_div (height - {MESH + 1}) {rows_per_shard}\n"
            "  rw [partition] at decomposition\n"
            f"  have shardUpper : shard < {shard_count} := by omega\n"
            f"  have groupRemainder := Nat.mod_lt shard (by decide : 0 < {group_size})\n"
            f"  have groupDecomposition := Nat.mod_add_div shard {group_size}\n"
            f"  generalize groupIndex : shard / {group_size} = group\n"
            "  rw [groupIndex] at groupDecomposition\n"
            f"  have groupUpper : group < {len(groups)} := by omega\n"
            "  interval_cases group\n"
        )
        for group in range(len(groups)):
            output.write(
                f"  · exact SprintCentralIntegralCoverageGroup{group:03}.checked\n"
                "      height first last capacity inside (by omega) (by omega)\n"
            )
        output.write(f"\n#print axioms checkedCorpusChunked\n\nend {namespace}\n")


def write_corpus(directory, rows_per_shard, width, binary_pack_size,
                 *, height_limit=1448, capacity_limit=CAPACITY_LIMIT):
    directory.mkdir(exist_ok=True, parents=True)
    count = ceil_div(capacity_limit + 1, width)
    padded_cap = count * width - 1
    data_names = []
    rows = []
    first = MESH
    first_checked = MESH + 1
    for height, row in upper_rows(height_limit, padded_cap):
        rows.append(row)
        at_shard_end = height >= first_checked and (height - MESH) % rows_per_shard == 0
        if at_shard_end or height == height_limit:
            name = f"SprintCentralIntegralData{len(data_names):03}"
            write_corpus_data(directory / f"{name}.lean", name, first, rows, binary_pack_size)
            data_names.append(name)
            rows = []
            first = height + 1

    with (directory / "SprintCentralIntegralCorpus.lean").open("w", encoding="utf-8", newline="\n") as output:
        output.write("import SprintCentralIntegralRows\n")
        for name in data_names:
            output.write(f"import {name}\n")
        output.write("\nnamespace UnifiedSievePilot.SprintCentralIntegral\n\n")
        alternatives = [f"{name}.bounds" for name in data_names]
        if binary_pack_size:
            output.write(
                "private def dataShard (shard : Nat) : NaturalBounds :=\n"
                f"  {binary_lookup(alternatives, 'shard')}\n\n"
                "def corpusDataAt (height : Nat) : NaturalBounds :=\n"
                f"  dataShard ((height - {first_checked}) / {rows_per_shard})\n\n"
            )
        else:
            output.write("private def dataShards : Array NaturalBounds := #[\n")
            output.write(",\n".join(f"  {branch}" for branch in alternatives))
            output.write(
                "\n]\n\n"
                "def corpusDataAt (height : Nat) : NaturalBounds :=\n"
                f"  dataShards[(height - {first_checked}) / {rows_per_shard}]?.getD ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩\n\n"
            )
        output.write(
            "def corpus : NaturalBounds := rowsByHeight corpusDataAt\n\n"
            "end UnifiedSievePilot.SprintCentralIntegral\n"
        )

    shard_count = ceil_div(height_limit - MESH, rows_per_shard)
    for shard in range(shard_count):
        first = first_checked + rows_per_shard * shard
        write_corpus_checks(directory, shard, first, min(height_limit, first + rows_per_shard - 1), width, count, data_names)

    with (directory / "SprintCentralIntegralCoverageProof.lean").open("w", encoding="utf-8", newline="\n") as output:
        output.write("import SprintCentralIntegralCorpus\n")
        for shard in range(shard_count):
            output.write(f"import SprintCentralIntegralCoverage{shard:03}\n")
        output.write(
            "\nnamespace UnifiedSievePilot.SprintCentralIntegral\n\n"
            "set_option maxHeartbeats 15000000 in\n"
            f"theorem checkedCorpus (height : Nat) (first : {MESH} < height) (last : height ≤ {height_limit})\n"
            f"    (capacity : Nat) (inside : capacity ≤ {capacity_limit}) :\n"
            f"    gridCellChecked {MESH} {UNIT} corpus height capacity = true := by\n"
            f"  generalize partition : (height - {first_checked}) / {rows_per_shard} = shard\n"
            f"  have remainder := Nat.mod_lt (height - {first_checked}) (by decide : 0 < {rows_per_shard})\n"
            f"  have decomposition := Nat.mod_add_div (height - {first_checked}) {rows_per_shard}\n"
            "  rw [partition] at decomposition\n"
            f"  have shardUpper : shard < {shard_count} := by omega\n"
            "  interval_cases shard\n"
        )
        for shard in range(shard_count):
            write_coverage_branch(output, shard, rows_per_shard)
        output.write("\n#print axioms checkedCorpus\n\nend UnifiedSievePilot.SprintCentralIntegral\n")

    if height_limit != 1448 or capacity_limit != CAPACITY_LIMIT:
        return
    with (directory / "SprintCentralIntegralVerifiedCorpus.lean").open("w", encoding="utf-8", newline="\n") as output:
        output.write(
            "import SprintCentralIntegralSixRows\n"
            "import SprintCentralIntegralCoverageProof\n\n"
            "namespace UnifiedSievePilot.SprintCentralIntegral\n"
            "\nset_option maxRecDepth 32768 in\n"
            "set_option maxHeartbeats 12000000 in\n"
            "theorem corpusEndpoints (mass : FirstRejectionMass) (row : Fin 6) :\n"
            "    (endpointPrincipalLower row : ℝ) / 10 ^ 6 ≤\n"
            "      continuousPrincipal mass.untested mass.tested (25.2 / endpoint row) := by\n"
            "  apply continuousPrincipal_endpoints_of_checkedTables mass corpus checkedCorpus row\n"
            "  · fin_cases row <;> decide +kernel\n"
            "  · fin_cases row <;> decide +kernel\n\n"
            "#print axioms corpusEndpoints\n\n"
            "end UnifiedSievePilot.SprintCentralIntegral\n"
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--lean-batch", type=Path)
    output.add_argument("--lean-corpus", type=Path)
    output.add_argument("--lean-coverage", type=Path)
    parser.add_argument("--rows-per-shard", default=8, type=int)
    parser.add_argument("--first-height", type=int, default=MESH + 1)
    parser.add_argument("--height-count", type=int, default=1)
    parser.add_argument("--capacity-limit", type=int, default=255)
    parser.add_argument("--capacities-per-check", type=int, default=256)
    parser.add_argument("--binary-pack-size", type=int, default=0)
    parser.add_argument("--coverage-group-size", type=int, default=32)
    parser.add_argument("--coverage-height-limit", type=int, default=1448)
    parser.add_argument("--coverage-capacity-limit", type=int, default=CAPACITY_LIMIT)
    options = parser.parse_args()
    assert options.binary_pack_size >= 0
    if options.lean_corpus is not None:
        assert options.rows_per_shard > 0 and options.capacities_per_check > 0
        write_corpus(options.lean_corpus, options.rows_per_shard, options.capacities_per_check, options.binary_pack_size)
    elif options.lean_coverage is not None:
        if (options.rows_per_shard < 1 or options.coverage_group_size < 1
                or options.coverage_height_limit <= MESH or options.coverage_capacity_limit < 0):
            parser.error("Invalid coverage shard size or corpus extent")
        write_chunked_coverage(options.lean_coverage, options.rows_per_shard,
                               options.coverage_group_size, options.coverage_height_limit,
                               options.coverage_capacity_limit)
    elif options.lean_batch is None:
        endpoint_values()
    else:
        assert MESH < options.first_height and options.height_count > 0
        assert options.capacity_limit >= 0 and options.capacities_per_check > 0
        write_kernel_batch(
            options.lean_batch,
            options.first_height,
            options.height_count,
            options.capacity_limit,
            options.capacities_per_check,
            options.binary_pack_size,
        )
