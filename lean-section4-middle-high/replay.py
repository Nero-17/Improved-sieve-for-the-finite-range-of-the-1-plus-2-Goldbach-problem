#!/usr/bin/env python3
"""Rebuild and independently replay the Section 4 comparison on pinned Lean."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
from urllib.request import urlopen


ROOT = Path(__file__).resolve().parent
ENTRY = 'SprintCentralCertifiedMiddle'
FINAL_THEOREM = 'UnifiedSievePilot.sprintRangeMarginFrom90'
LEAN_VERSION = 'version 4.36.0,'
LEAN_COMMIT = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
GENERATED = re.compile(r'SprintCentralIntegral(?:Data\d+|Corpus|CoverageChunked)\Z')


def checksum(path):
    with path.open('rb') as source:
        digest = hashlib.sha256()
        for piece in iter(lambda: source.read(1024 * 1024), b''):
            digest.update(piece)
        return digest.hexdigest()


def check_sources():
    manifest = ROOT / 'source-sha256.txt'
    declared = {}
    for record in manifest.read_text('utf-8').splitlines():
        digest, path = record.split('  ', 1)
        if not re.fullmatch(r'[0-9a-f]{64}', digest) or Path(path).is_absolute() or '..' in Path(path).parts:
            raise ValueError(f'Malformed source identity {record}')
        if checksum(ROOT / path) != digest:
            raise ValueError(f'File differs from the release source manifest: {path}')
        declared[path] = digest
    graph = json.loads((ROOT / 'imports.json').read_text('utf-8'))
    packaged = {p.relative_to(ROOT).as_posix() for p in (ROOT / 'src').rglob('*.lean')}
    expected = {f"src/{module.replace('.', '/')}.lean" for module in graph['module']
                if module not in graph['download']}
    if packaged != expected or not expected <= declared.keys():
        raise ValueError('Lean source files and import graph differ')
    referenced = {name for imports in graph['module'].values() for name in imports}
    unavailable = referenced - set(graph['module']) - set(graph['packages'])
    if any(not GENERATED.fullmatch(module) for module in unavailable):
        raise ValueError(f'Unresolved imports: {sorted(unavailable)}')
    print(f'Verified {len(packaged)} packaged Lean sources and replay inputs', flush=True)
    return graph


def run_command(command, env, log):
    started = time.monotonic()
    with log.open('wb') as stream:
        subprocess.run(command, cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT, check=True)
    return round(time.monotonic() - started, 3)


def axiom_audit(log):
    result = log.read_text('utf-8')
    declaration = re.search(rf"'{re.escape(FINAL_THEOREM)}' depends on axioms: \[([^\]]*)\]", result)
    if declaration is None or {word.strip() for word in declaration[1].split(',')} != AXIOMS:
        raise ValueError(f'Unexpected theorem axiom report in {log}')


def run_build(work, jobs, graph):
    version = subprocess.check_output(['lean', '--version'], cwd=ROOT, text=True).strip()
    if LEAN_VERSION not in version or LEAN_COMMIT not in version:
        raise ValueError(f'Unexpected Lean toolchain: {version}')
    checker = Path(subprocess.check_output(['lean', '--print-prefix'], cwd=ROOT, text=True).strip()) / 'bin/leanchecker'
    packages = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=ROOT, text=True).strip()
    pin = checksum(ROOT / 'source-sha256.txt')
    work = work / pin
    work.mkdir(parents=True, exist_ok=True)
    lock = (work / 'replay.lock').open('a')
    import fcntl
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    vendor = work / 'vendor'
    for module, item in graph['download'].items():
        target = vendor / (module.replace('.', '/') + '.lean')
        if not target.is_file() or checksum(target) != item['sha256']:
            target.parent.mkdir(parents=True, exist_ok=True)
            with urlopen(item['url'], timeout=60) as response:
                source_data = response.read(1024 * 1024 + 1)
            if len(source_data) > 1024 * 1024 or hashlib.sha256(source_data).hexdigest() != item['sha256']:
                raise ValueError(f'Pinned external source differs for {module}')
            target.write_bytes(source_data)
    generated = work / 'central'
    subprocess.run(['bash', str(ROOT / 'generator/run_central_corpus.sh'), str(ROOT), str(generated), str(jobs)],
                   cwd=ROOT, check=True)
    objects = work / 'objects'
    logs = work / 'logs'
    logs.mkdir(exist_ok=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(objects), str(generated / 'objects'), packages)))
    modules = graph['module']
    seeded = {'SprintCentralIntegralKernel', 'SprintCentralIntegralRows', 'SprintCentralIntegralCoveredRows'}
    missing_packages = [module for module in graph['packages'] if not any(
        (Path(package) / (module.replace('.', '/') + '.olean')).is_file()
        for package in packages.split(os.pathsep) if package)]
    if missing_packages:
        toolchain = checker.parent.parent / 'lib/lean'
        missing_packages = [name for name in missing_packages
                            if not (toolchain / (name.replace('.', '/') + '.olean')).is_file()]
        if missing_packages:
            raise ValueError(f'Missing dependencies from the pinned Lake cache: {missing_packages[:10]}')

    def build(module):
        relative = module.replace('.', '/')
        output = objects / f'{relative}.olean'
        output.parent.mkdir(parents=True, exist_ok=True)
        receipt = logs / f'{module}.verified.json'
        source_root = vendor if module in graph['download'] else ROOT / 'src'
        source = source_root / f'{relative}.lean'
        compile_log = logs / f'{module}.compile.log'
        replay_log = logs / f'{module}.replay.log'

        def dependencies():
            for name in modules[module]:
                if name in modules or GENERATED.fullmatch(name):
                    directory = generated / 'objects' if name in seeded or GENERATED.fullmatch(name) else objects
                    yield directory / f"{name.replace('.', '/')}.olean"

        inputs = {str(path.relative_to(work)): checksum(path) for path in dependencies()}
        if receipt.is_file() and output.is_file():
            prior = json.loads(receipt.read_text('utf-8'))
            if prior['inputs'] == inputs and prior['output'] == checksum(output):
                if module == ENTRY:
                    axiom_audit(compile_log)
                return
        start = ['lean', '-j1', f'--root={source_root}', '-DmaxHeartbeats=4000000', '-DmaxRecDepth=20000']
        compile_s = run_command([*start, '-o', str(output), str(source)], env, compile_log)
        replay_s = run_command([str(checker), '-v', module], env, replay_log)
        if module == ENTRY:
            axiom_audit(compile_log)
        report = {'compile_s': compile_s, 'replay_s': replay_s, 'inputs': inputs, 'output': checksum(output)}
        pending_receipt = receipt.with_suffix('.pending')
        pending_receipt.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
        pending_receipt.replace(receipt)
        print(f'{module} compile={compile_s:.3f}s replay={replay_s:.3f}s', flush=True)

    complete = set(seeded)
    pending = set(modules) - complete
    with ThreadPoolExecutor(max_workers=jobs) as executor:
        running = {}
        while pending or running:
            for name in sorted(pending):
                if len(running) >= jobs:
                    break
                if all(dependency in complete or dependency not in modules for dependency in modules[name]):
                    running[executor.submit(build, name)] = name
                    pending.remove(name)
            if not running:
                raise ValueError(f'Cannot resolve dependency order: {sorted(pending)[:10]}')
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in finished:
                name = running.pop(future)
                future.result()
                complete.add(name)
    print(f'VERIFIED {FINAL_THEOREM}', flush=True)
    lock.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check-sources', action='store_true', help='verify only source identities and import graph')
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--build-dir', type=Path, default=ROOT / '.replay')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    graph = check_sources()
    if not args.check_sources:
        run_build(args.build_dir.resolve(), args.jobs, graph)


if __name__ == '__main__':
    main()
