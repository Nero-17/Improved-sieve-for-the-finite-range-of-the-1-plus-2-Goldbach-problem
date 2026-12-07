# Section 4 lower range in Lean 4.36

## Latest checkpoint

The [7 December checkpoint](checkpoints/2026-12-07/) adds 46 accepted cells. The public checkpoints now cover 126 of 135 cells.

The [partial proof update](checkpoints/2026-12-07/partial/) records subsequent acceptance of individual components in the remaining cells.

## 5 December checkpoint

The [5 December checkpoint](checkpoints/2026-12-05/) records 80 of 135 accepted cells and the continuous theorem through log N = 55.375.

## 4 December checkpoint

This snapshot records Lean acceptance for **47 of the 135 lower-range cells** of manuscript revision `ad05bb0f11324c2c7184218c26ad2fdd0a9b41bf`. The accepted cells are **1–38, 43–47, and 86–89**. Each recorded result proves a strict gap between the actual ordinary and switched sieve scores on its stated closed interval, under the explicit Dirichlet GRH hypothesis. This is partial Lean coverage of the lower range $42.83\leq\log N\leq90$. The numerical verification of all 135 rows is described in the repository README.

[The acceptance index](acceptance-index.json) lists the verification records and SHA-256 hashes of the retained Lean objects. The archived registered proof matches its acceptance record for each of the 47 cells. Canonical row wrappers are also retained for 44 cells. Cells 22 and 23 were accepted in the joint verification for cells 22–29, and cell 43 retains its original independently checked module.

| Item | Pin |
| --- | --- |
| Lean | `leanprover/lean4:v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Published lower-range table SHA-256 | `4dcd7f4829581e6f71a01607eb6db2337290932806c1c8ba727b6cc84d51a8c2` |

## Replay a recorded proof

Extract the proof archives from the release. The public assets include the pinned Lake project and a replay sample. On Linux x86-64 with Elan and Python 3.11 or later, run the following from the extraction directory. [Release assets](https://github.com/Nero-17/Improved-sieve-for-the-finite-range-of-the-1-plus-2-Goldbach-problem/releases/tag/lean-section4-low-2026-12-04)

```sh
elan toolchain install leanprover/lean4:v4.36.0
(cd codespace && lake exe cache get)
python3 replay_row.py 1
```

The script checks the target object's SHA-256 before independently replaying it with stock `leanchecker`. Cell 1 passed this command on a Linux Codespace. Pass `--registered` to replay an original registered module and `--overlay PATH` to supply a dependency directory where required by the recorded import order. The source-based batch entry is `codespace/sprint_batch.py --mode proof`.
