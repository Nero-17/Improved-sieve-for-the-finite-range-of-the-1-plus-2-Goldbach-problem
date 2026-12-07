# Section 4 lower-range Lean checkpoint, 7 December 2026

This checkpoint adds canonical Lean sources, compiled objects, and original acceptance receipts for **46 rows** of the frozen lower-range table. Together with the [5 December checkpoint](../2026-12-05/), the public per-row records cover **126 of 135 rows**: 1–73, 75, 76, 78, and 86–135. The 46 new rows are 59–73, 75, 76, 78, and 108–135.

Each published row proves that the actual ordinary sieve score exceeds the switched score by more than `(3 / 10000) * sieveScale N` and gives a representation on its stated closed interval, for even natural numbers under explicit Dirichlet GRH. All included receipts record the three standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Whole-range composition remains pending.

- [Acceptance index](acceptance-index.json) records the exact rational endpoints and receipt hashes.
- [Source](src/), [compiled objects](objects/), and [original receipts](receipts/) are grouped by zero-padded row number.
- [SHA256SUMS](SHA256SUMS) covers every published source, object, receipt, and the index.
- The [partial proof update](partial/) records later component acceptances for the nine remaining rows.

## Verify and replay

From this directory, run `sha256sum -c SHA256SUMS`. Each receipt also binds the corresponding source and compiled object. The manuscript revision is `ad05bb0f11324c2c7184218c26ad2fdd0a9b41bf`; the table SHA-256 is `4dcd7f4829581e6f71a01607eb6db2337290932806c1c8ba727b6cc84d51a8c2`.

For kernel replay, use the pinned Linux x86-64 Q248 handoff workspace from the [previous release](https://github.com/Nero-17/Improved-sieve-for-the-finite-range-of-the-1-plus-2-Goldbach-problem/releases/tag/lean-section4-low-80-2026-12-05) with Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Restore the exact per-row transitive dependency overlays before replay. This checkpoint contains the row modules and evidence; the previously released handoff supplies the base workspace, and some later row dependencies require additional overlays.

With the selected row's pinned dependencies in `LEAN_PATH`, prepend the published object directory and invoke the original replay helper, for example:

```sh
LEAN_PATH="$PWD/objects/072:$LEAN_PATH" python3   "$Q248_HANDOFF/codespace/replay-closure-tools/replay_with_exact_imports.py"   SprintBatchRow072
```

Use an isolated search path per row. In particular, resolving a module with the same name from a different row does not establish that its bytes match the accepted dependency.
