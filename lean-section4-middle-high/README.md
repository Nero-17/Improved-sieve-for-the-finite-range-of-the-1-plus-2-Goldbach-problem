# Section 4 in Lean 4.36

For every even natural number $N$ with $90\leq\log N\leq4600$, the actual ordinary sieve score minus the actual switched sieve score is strictly greater than $0.00030\times\operatorname{sieveScale}(N)$ under the explicit Dirichlet GRH hypothesis. The normalization is $\operatorname{sieveScale}(N)=\frac N6 V_N(N^{3/32})$ as defined in `RowAssembly.lean`.

The entry declaration is `UnifiedSievePilot.sprintRangeMarginFrom90`. Its conclusion is `SprintRangeMargin 90 4600`. `ChenSections.GeneralizedRiemannHypothesis` supplies the Riemann hypothesis for $\zeta$ and the critical-line assertion for primitive Dirichlet $L$-functions in the open critical strip. [Entry source](src/SprintCentralCertifiedMiddle.lean) · [GRH declaration](src/ChenSections/GRHHypotheses.lean)

| Item | Pin or measured result |
| --- | --- |
| Manuscript | `ad05bb0f11324c2c7184218c26ad2fdd0a9b41bf` |
| Lean | 4.36.0, `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Accepted entry source SHA-256 | `b369c7bafc0862c963e39a2cb87a4b71bdbf7a8a8cd78196d54534ab314c9f6a` |
| Accepted entry object SHA-256 | `7ff99cedf3e16dfb2d7b67bb1d43e5731b0b34d727360fff4fff0acb7a89c299` |
| Entry translation on the pinned Linux environment | 8.724 s |
| Independent entry replay with `leanchecker` | 32.216 s |
| Audited axiom dependencies | `propext`, `Classical.choice`, `Quot.sound` |

The entry combines the central interval ending at $\log N=285$ and the upper comparison through $\log N=4600$. The central integral calculation uses 1,320 independently checked arithmetic shards and 42 groups that cover the shards. The entry timings above measure the final module after its dependencies were available. [Verification record](verification.json)

## Replay from source

Use Linux with Bash, Python 3.10 or newer, and Lean from Elan. Run these commands in this directory.

```sh
python3 replay.py --check-sources
lake exe cache get
python3 replay.py --jobs 2
```

The source check compares SHA-256 identities and the import graph. The full replay regenerates the central arithmetic tables and coverage proofs, runs Lean and then `leanchecker` on the regenerated modules and the supplied proof closure, and checks the axiom report for the entry theorem. The full run is a batch computation. Use `--build-dir` to place its objects and reports on a disk with sufficient space. Re-running with the same inputs reuses completed replay receipts. Set `--jobs` for the available CPU and memory.

The verification record describes the accepted Codespace run. The replay program uses the pinned releases of Lean and Mathlib, source files from the accepted project trees and archives, and deterministic generation of the central integral tables. Public third-party sources retain their original notices. The replay fetches `Schoenfeld/Psi1.lean` from its fixed public upstream revision and checks the downloaded bytes before use. [Third-party notices](licenses/README.md)
