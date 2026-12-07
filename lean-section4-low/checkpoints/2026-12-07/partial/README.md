# Section 4 lower-range partial proof update

As of 19:39 UTC on 7 December 2026, **126 of 135 rows** have formal whole-row acceptance. The remaining rows are 74, 77, and 79–85. This update records progress within those rows for manuscript revision `ad05bb0f11324c2c7184218c26ad2fdd0a9b41bf`, using Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

| Row | Verified milestone | Remaining work |
| --- | --- | --- |
| 74 | Sub8's 192 finite components and spectral root passed. The row consumer now recognizes three of nine required branches. | Sub1–6 and the whole-row replay. |
| 77 | The original Sub4 Part30 passed and was registered. Sub12 has 180 of 192 accepted components. Sub8 has 84 of 128 accepted finite components. | The remaining finite and spectral components and whole-row replay. |
| 79 | The `cap349` branch passed all 64 finite components and 14 assembly stages and was registered alongside `cap347`. | Six `cap337` spectral roots. The independently checked Sub2 W13 window still needs to be connected to the final full-data definitions. |
| 80 | The `p353` and `p359` analysis roots passed. The `p367` Even first join passed, and 40 of 43 `p367` Census inputs passed independent target replay. | The complete `p367` certificate and the other whole-row dependencies. |
| 81 | `cap373` Sub13 Parts38 and 39 passed independent target replay and were registered, bringing that branch to 42 of 128 components and 84 of 256 gates. | The remaining components and row assembly. |
| 82 | Part20 has 18 of 42 numeric leaves verified. The shared 41-corner geometry and symbolic transport passed. | Finish the remaining numeric leaves and connect the original conclusions. |
| 83 | `cap401` Parts18 and 19 passed original replay. Part23 passed independent target replay. The Census chain passed through D70. | Complete the finite and Census dependencies and assemble the row. |
| 84 | Band0 has 178 of 2,000 verified regions and 91 of 2,025 verified internal joins. Band1 has two verified regions and their first parent join. All 42 groups for the `p419` Leaf4 passed. | Complete the remaining coverage and the final Leaf4 assembly. |
| 85 | For the first Census value, 331 groups and the Suffix30 conclusion passed on `[30,40)`. Two separate batches of 24 groups each passed on `[23,26)` and `[26,30)`. | Finish the remaining groups, the suffix assembly, and the rest of the row. |

The two gaps in the whole-range assembly are `[60,62]` and `[249/4,65]` in `log N`. The fixed global representation statement retains explicit Dirichlet GRH and `BinaryGoldbachUpTo (4 * 10 ^ 18)`. The [whole-row checkpoint](../) remains the source for the verified intervals, exact row receipts, and replay instructions.

## Downloadable proof artifacts

The [selected source and terminal objects](artifacts/) include public acceptance receipt summaries. The [compiled object bundles](object-deltas/) contain 1,322 objects from the corresponding verified transfer archives, with relative-path SHA-256 manifests. Replay also requires the exact base workspace and shared dependency overlays.
