"""Restore Lean source snapshots from the release index and its ZIP volumes."""

import argparse
import hashlib
import json
import os
import zipfile
from contextlib import ExitStack
from pathlib import Path, PurePosixPath


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('index', type=Path, help='Downloaded index ZIP')
    parser.add_argument('output', type=Path, help='Empty or new output folder')
    parser.add_argument('--prefix', default='', help='Restore only indexed paths starting with this prefix')
    parser.add_argument('--sha256', help='Select a specific source hash from the index')
    args = parser.parse_args()
    if args.output.exists() and any(args.output.iterdir()):
        parser.error('output folder must be empty')
    destination = args.output.resolve()
    if os.name == 'nt':
        absolute = str(destination)
        if not absolute.startswith('\\\\?\\'):
            prefix = '\\\\?\\UNC\\' if absolute.startswith('\\\\') else '\\\\?\\'
            destination = Path(prefix + (absolute[2:] if absolute.startswith('\\\\') else absolute))
    destination.mkdir(parents=True, exist_ok=True)
    restored = 0

    with ExitStack() as stack:
        index = stack.enter_context(zipfile.ZipFile(args.index))
        volumes = {}
        with index.open('source-index.jsonl') as stream:
            for line in stream:
                row = json.loads(line)
                if not row['path'].startswith(args.prefix):
                    continue
                if args.sha256 and row['sha256'] != args.sha256:
                    continue
                relative_path = PurePosixPath(row['path'])
                if relative_path.is_absolute() or '..' in relative_path.parts or '\\' in row['path']:
                    raise ValueError(f'Invalid indexed path: {relative_path}')
                volume_name = row['volume']
                if Path(volume_name).name != volume_name:
                    raise ValueError(f'Invalid volume name: {volume_name}')
                if volume_name not in volumes:
                    volumes[volume_name] = stack.enter_context(zipfile.ZipFile(args.index.parent / volume_name))
                digest = row['sha256']
                data = volumes[volume_name].read(f'sources/{digest}.lean-or-license')
                if len(data) != row['size'] or hashlib.sha256(data).hexdigest() != digest:
                    raise ValueError(f'Source hash mismatch: {relative_path}')
                target = (destination / Path(*relative_path.parts)).resolve()
                if not target.is_relative_to(destination):
                    raise ValueError(f'Indexed path escaped the destination: {relative_path}')
                if target.exists():
                    if target.read_bytes() != data:
                        raise ValueError(f'Conflicting source snapshots: {relative_path}. Select a specific version with --sha256.')
                    continue
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
                restored += 1
    if not restored:
        parser.error('no indexed source files matched')
    print(f'Restored {restored} files')


if __name__ == '__main__':
    main()
