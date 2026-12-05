# Section 4 lower-range Lean checkpoint, 80 of 135 rows

This checkpoint verifies rows **1–58 and 86–107** of the frozen Section 4 table, adding 33 rows to the previous 47-row release. Each new row has an original acceptance receipt and SHA-256-matched Lean source and objects. The paper revision is `ad05bb0f11324c2c7184218c26ad2fdd0a9b41bf`. The table SHA-256 is `4dcd7f4829581e6f71a01607eb6db2337290932806c1c8ba727b6cc84d51a8c2`.

The independently replayed Lean theorem `UnifiedSievePilot.sprintBatchLowRangeThrough058` covers **42.83 ≤ log N ≤ 55.375**. For even natural numbers under explicit Dirichlet GRH, it proves that the ordinary sieve score exceeds the switched score by more than `0.00030 * sieveScale N` and yields the claimed representation. The original LeanChecker receipt and replay output are in the coverage directory. Rows 59–85 and 108–135 remain outside this lower-range checkpoint.

## Files and replay

- `src/` and `receipts/` give the registered modules, canonical wrappers, and original receipts for the 33 newly accepted rows.
- `coverage/` gives the continuous theorem and its recorded replay.
- `q248-verified-low-index.json` is the full 80-row acceptance index. `verified-delta.json` identifies the newly added rows and their audited hashes.
- The [Release assets](https://github.com/Nero-17/Improved-sieve-for-the-finite-range-of-the-1-plus-2-Goldbach-problem/releases/tag/lean-section4-low-80-2026-12-05) include the compiled Lean objects, source and supporting material. Restore them in the original Q248 handoff workspace with Lean 4.36.0 at commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

Verify downloads with `sha256sum -c SHA256SUMS`. Extract the four Release archives from the handoff workspace root in the order below. The archives retain the recorded overlay paths.

1. `q248-acceptance-checkpoint-073.tar.gz`
2. `q248-acceptance-delta-073-078.tar.gz`
3. `q248-acceptance-delta-078-079.tar.gz`
4. `q248-acceptance-delta-079-080.tar.gz`


The release normalizes four runner links to relative paths. The source, Lean objects and acceptance receipts retain their original bytes. Eighteen files referenced by historical intermediate coverage entries were not included in the Drive archives. The 33 new per-row receipts and the current continuous theorem's replay are included.
