# Improved sieve for the finite range of the 1 + 2 Goldbach problem

This repository contains the numerical certificate and Lean checks for the finite-range sieve of Nero Ziyu Li and Zihao Shen. The sieve uses one choice of weights for even integers with $42.83\leq L=\log N\leq 4600$. All margins below are expressed in units of $N V_N(N^{3/32})/6$.

The analytic estimates use Alpöge's theorem that the zeros of the Riemann zeta function and primitive Dirichlet $L$-functions in the open critical strip have real part $1/2$. This theorem supplies the zero input in the supporting derivations. [Formal theorem statements and proofs](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Main.lean) · [Independent verification](https://math.mit.edu/~drew/shortgrh/)

The complete numerical supplement is available as [a ZIP archive](sieve-certificate.zip) and as a [browsable directory](certificate/). The derivations and source files in that directory are identical to the files in the archive.

## Reproduce the numerical checks

From the root of the checkout, use Python 3.10 or later and NumPy. Run with Python assertions enabled.

```sh
python -m pip install numpy
python -B certificate/verify.py
```

The verifier checks all file hashes and the coverage and differences of the 135 stored lower-range entries. It independently evaluates the six directed integrals, the derivative polynomial used between endpoints, and the rational comparison at $L=280$.

| Range in $L$ | Check | Certified lower bound for the difference |
| --- | --- | --- |
| $[42.83,90]$ | 135 closed intervals with matching rational endpoints | $0.000352165717$ |
| $[90,105], [105,120], [120,140], [140,165], [165,200], [200,285]$ | Continuous comparison at the enclosing endpoints | $920,1107,458,556,872,317$ millionths, respectively |
| $[280,4600]$ | Increasing rational lower bound evaluated at 280 | Greater than $0.00031064$ |

To regenerate both entries of each of the 135 rows from its rational endpoints and compare them with the certified bounds, run the longer computation:

```sh
python -B certificate/verify.py --recompute-low --workers 1
```

The worker count controls parallelism. The [135 rows](certificate/section4-r016-certificate.jsonl), [continuous integral verifier](certificate/continuous.py), [upper endpoint verifier](certificate/upper_endpoint.py), and [notes on the estimates](certificate/README.md) can also be inspected individually.

## Lean checks

The [Lean 4.36 formalization of Section 4](lean-section4-middle-high/) proves a strict gap greater than $0.00030$ in the same sieve units for every even $N$ with $90\leq\log N\leq4600$, under the explicit Dirichlet GRH hypothesis. The directory gives the theorem, toolchain pins, and verification record for manuscript revision `ad05bb0f11324c2c7184218c26ad2fdd0a9b41bf`.

The [lower-range Lean 4.36 checkpoints](lean-section4-low/) publish source, compiled objects or release links, and acceptance receipts for 126 of the 135 cells with independently checked proofs for the actual sieve gap under explicit Dirichlet GRH. The [7 December checkpoint](lean-section4-low/checkpoints/2026-12-07/) adds 46 cells.

The [7 December partial proof update](lean-section4-low/checkpoints/2026-12-07/partial/) records verified components of the nine remaining cells and the dependencies still needed for whole-range composition.

The [Lean source handoff](lean-source-handoff/) preserves workspace and cloud source snapshots, including unfinished proof modules and alternative attempts.

With Lean 4.32.1 and its standard library, run:

```sh
lean FiniteRange.lean
```

The [Lean source](FiniteRange.lean) verifies the endpoints, differences and strict margins of the 135 lower rows and six middle comparisons by exact integer arithmetic. Its ordered-interval lemma deduces a representation from the three range results supplied as hypotheses. The three declarations print their axiom dependencies. The analytic estimates and the directed integration are justified in the paper and numerical supplement.

The companion paper gives the earlier interval-dependent proof and the upper half-line result. [Zenodo, version 1](https://doi.org/10.5281/zenodo.24603388)
