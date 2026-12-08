# Lean source handoff

The [8 December 2026 release](https://github.com/Nero-17/Improved-sieve-for-the-finite-range-of-the-1-plus-2-Goldbach-problem/releases/tag/lean-source-handoff-2026-12-08) preserves the available Section 4 Lean source snapshots, including unfinished proofs, alternate attempts, and in-progress assembly modules. The source snapshots can contain the same module name with different contents in different directories. Keep the original directory boundaries when selecting a version to work on.

- **Workspace volumes** contain individual source paths, Lean project configuration files, and license notices. Each ZIP has its own `SHA256SUMS` file.
- **Archive volumes** preserve source variants found inside earlier inputs and handoffs. The index identifies each file by path, hash, and ZIP volume. In an index path, `!/` marks an archive boundary.
- **Cloud source snapshots** contain `.lean` files exported from the project directories on the listed VPS hosts. The companion source index records size and SHA-256 for each individual archive member.

The release inventory states which locations were reached and which locations still need recovery. Verify the downloaded files against the published SHA-256 values before restoring or replaying them.

The 32a boot disk contained no project Lean source in the inspected roots. The 32a persistent warm-seed snapshot matched 29,754 source paths and hashes on the existing US16 warm seed. The original 32a guest remained unreachable over public SSH and IAP, which leaves its local SSD working data outside the verified inventory. The guest was left running without a restart.

The `spot01-priority-post-snapshot` archive contains 290 source paths recovered directly from the stopped Spot01 project disk. Every path is new or byte-different compared with the earlier Iowa snapshot. Four inaccessible dependency-object directories on 32b are outside the verified source inventory.

For a content-addressed archive volume, download the index and corresponding volumes to one directory. Use Python 3.10 or later to restore an indexed subtree to an empty directory.

```sh
python restore.py Q248-Lean-archives-index.zip restored --prefix outputs/q248-sprint-dec05/
```

If the index lists multiple versions of the same logical path, use `--sha256` with the desired hash and a new output directory to recover that version.

The [whole-row checkpoints](../lean-section4-low/) record **126 of 135** formally accepted rows, with exact imports and original replay evidence where published. Use those checkpoints to distinguish verified results from source snapshots. The toolchain and setup for replay are described in the [7 December checkpoint](../lean-section4-low/checkpoints/2026-12-07/#verify-and-replay).
