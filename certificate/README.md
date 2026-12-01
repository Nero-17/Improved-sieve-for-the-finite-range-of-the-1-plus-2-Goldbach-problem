# Numerical supplement

The three comparisons in the paper use the same sieve weights. Python 3.10 or later and NumPy are required. Run with assertions enabled.

    python verify.py

This checks the checksums, coverage and differences of the 135 certified rows, the six directed evaluations of the common Volterra integral, the monotonicity polynomial and the rational bound at the upper end.

    python verify.py --recompute-low --workers 1

This longer command also recomputes the 135 pairs of ordinary and switched bounds from their rational endpoints. The optional worker count controls parallelism. The saved line in low-replay.txt identifies the earlier full run of the same verifier. The quick comparison of the price columns uses the stored bounds.

## Where the estimates come from

* Section 2 of the paper defines the sieve. The derivations directory contains the local ordinary expansions, the correction for primes dividing the even integer, and the switched radius calculation.
* For the lower range, work/q248-middle/nov30-final.py drives the interval computations, nov30-joint.py combines the ordinary and switched estimates and nov30-record-primes.py handles the short-prime correction. The remaining modules retain the relative paths used in the original computation.
* For the intermediate range, continuous.py computes the two zero-initialized integral recursions and separates off the immediately rejected singleton. work/q248-middle/nov30-first-reject-monotone.md gives the monotonicity argument for Abel summation. In the same directory, nov30-three-cells-global.md gives the deductions before replacing the principal by the continuous integral. Only its expenses and square saving are used here.
* work/q248-middle/nov30-high-no-label-table.md derives the square saving and the convex upper bound for distribution through 108. work/unified-chen-20261127/next-radial-rational-lemma.tex and work/q248-middle/nov30-high-switch.md give the radial and two frequency estimates.
* Equations (1) and (2) in work/unified-chen-20261127/unify-high-20261129-logconcave.md give the constant ordinary bound and the last-prime distribution estimate used at the upper end. Its companion Python file checks the inputs. upper_endpoint.py evaluates the rational endpoint bound; the degree-five comparison at 280 suffices for the paper.
