# Quantum weight sharing

Code and formal proofs for the paper **Symmetry without inverses: sharing a quantum weight in equivariant quantum neural networks** (Q. C. Nguyen).

Neural networks reuse one weight many times and are often built to respect a symmetry. This repository studies both principles when the weight is a **quantum state**, available in a single copy, and when the symmetry is **dephasing**, which has no inverse. It contains:

- **`Qcat`**, a small NumPy library of quantum channels, parametric circuits, weight tying and equivariance, with semidefinite programs for the sharing errors of the paper;
- **`examples`**, four notebooks that explain the questions and reproduce the main numbers;
- **`tests`**, 73 unit tests of the library;
- **`lean`**, machine-checked proofs of the main bounds in Lean 4 with Mathlib.

## Main results

| Result | In words | Code | Lean |
|---|---|---|---|
| Sharing theorem | One weight state that serves *n* uses behaves, as *n* grows, like a layer that measures the weight once and keeps the outcome. The best error tends to a distance Δ. | `sharing_error`, `classical_distance` | `sharing_lower`, `sharing_upper` |
| Averaging theorem | No average onto the dephasing-covariant channels is perfect. The best one that keeps populations keeps a fraction 1/(d−1) of the coherences. | `dephasing_visibility`, `dephasing_twirl` | `average_exists`, `average_optimal` |
| Symmetry for groups | For a compact group, respecting the symmetry costs nothing extra. | `twirl` | `group_price` (finite groups) |
| Smallest separation | A qubit-weight layer can be shared perfectly, but symmetric sharing has limiting error (√2−1)/4 ≈ 0.104. | `separation_layer` | `separation₆_exact` |
| Maximal separation | Layers V_p, *p* an odd prime: perfect sharing without the symmetry, error ≥ 1 − β_p − (1 − 1/p)/√n with it, and 1 − β_p → 1. | `unbiased_layer`, `unbiased_overlap`, `unbiased_overlap_bound`, `sharing_error(..., symmetric=True)` | `separation`, `betaBound_tendsto`, `symmetric_devices_fail_fast` |

`lean/README.md` lists every verified statement, and every part that is proved by hand only.

## Repository layout

```
Qcat/        the library
  Qobject.py     quantum-classical systems, A @ B (both) and A + B (one or the other)
  Qchannel.py    quantum channels, composition, copying and its impossibility
  Qpara.py       parametric channels, weight tying, quantum weights, exact gradients
  Qmonad.py      group and monoid actions, equivariant channels, averages without a group
  Qfunctor.py    folds (recurrent, tree) and unfolds (Mealy machines), Hankel rank
  Qarch.py       ten architectures, each with its raw circuit, algebra law and tying matrix
  Qsharing.py    sharing error of one quantum weight, distance to classical-weight layers, the layers V_p
  Qtrain.py      training with Adam and parameter-shift gradients
examples/    four notebooks, their workflow images and the script that draws them
tests/       unit tests (pytest)
lean/        Lean 4 proofs: Qcat.lean, QcatSharing.lean, QcatAverage.lean, QcatFinite.lean
```

## Requirements

- Python 3 with NumPy. This is all that `Qcat` itself needs.
- cvxpy, for the semidefinite programs in `Qsharing` (`sharing_error`, `classical_distance`).
- Matplotlib, for the notebooks; pytest, for the tests.

Tested with Python 3.13, NumPy 2.3, cvxpy 1.9 (solvers SCS and Clarabel), Matplotlib 3.10 and pytest 8.4.

```bash
pip install numpy cvxpy matplotlib pytest
```

## Quick start

Run Python from the root of the repository.

```python
from Qcat import *

print_table()                                     # ten architectures against their algebra laws

ring = equivariant(4)                             # translation-equivariant circuit on 4 qubits
ring.check()                                      # law error of the tied and of the untied circuit
ring.derived_tying()                              # solve the law instead of assuming the tying

cell = circuit(['XI', 'ZX', 'YY'])                # your own parametric channel
tied = (cell >> cell).tie([0, 1, 2, 0, 1, 2])     # weight tying: 6 raw parameters, 3 free ones

cloning_layer_error(2, 2)                         # 0.25, error of sharing a qubit weight that is output twice
sharing_error(partial_swap_layer(1.0), 2)         # best error for two uses, a semidefinite program
unbiased_overlap(3), unbiased_overlap_bound(3)    # beta_3 = 0.7124 and its analytical bound 0.7182
dephasing_visibility(3, 2)                        # 0.5 = 1/(d-1), the best average for dephasing
```

## The notebooks

Each notebook states the problem, why it matters, and what data or formulas it uses, before the computations.

| Notebook | Content |
|---|---|
| `01_One_Framework_for_QNNs` | Equivariant, convolutional, recurrent, tree and graph quantum networks as algebras of one kind; which weights each law forces to be shared. |
| `02_Learning_with_Algebra_Laws` | Training experiments: does the right law help on new data, compared with equally few weights tied at random? |
| `03_Sharing_One_Quantum_Weight` | The sharing theorem in numbers: errors for two uses, the limit Δ, and optimal cloning as a special case. |
| `04_Equivariance_without_Groups` | When dephasing is beyond groups, the best average, symmetric sharing of random layers, the exact separations (the qubit-weight layer and the layers V_p), and a warning for learning with covariant layers. |

Open them from the `examples` folder, for example with `jupyter notebook examples/`.

## Tests

```bash
python -m pytest tests
```

All 73 tests pass in about 15 seconds.

## Lean proofs

The proofs use Lean 4 and Mathlib, both at version 4.37.0. They contain no `sorry` and use only the three standard axioms of Lean. To check them:

```bash
cd lean
lake exe cache get
lake build
```

The first command downloads the compiled Mathlib, several gigabytes, into `lean/.lake`. Lean guarantees that the theorems follow from their definitions. Whether the definitions say what the paper says has to be checked by reading them; `lean/README.md` lists them.

## Notes

- Conventions: qubit 0 is the most significant bit, rotations are exp(−iθP/2), and channels are dense matrices, which is comfortable up to about 6 qubits.
- Some comments, notebooks and `lean/README.md` refer to `Weight_Tying_Theorem.md` and `Equivariant_Sharing.md`. These were working notes that are not part of this repository; their statements and proofs are in the paper, where the numbering of the theorems differs.

## Citation

If you use this code, please cite:

> Q. C. Nguyen, *Symmetry without inverses: sharing a quantum weight in equivariant quantum neural networks*, manuscript (2026). Code: https://github.com/ChuongQuoc1413017/quantum-weight-sharing
