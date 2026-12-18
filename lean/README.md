# Machine-checked proofs

This folder contains the Lean 4 formalization of the main bounds of the paper **Symmetry without inverses: sharing a quantum weight in equivariant quantum neural networks**.

- Lean 4.37.0 and Mathlib v4.37.0 (see `lean-toolchain` and `lakefile.toml`).
- No `sorry`, and only the three standard axioms of Lean: `propext`, `Classical.choice` and `Quot.sound`. Each file ends with `#print axioms` for its main theorems, and the build prints the result.
- All files were re-checked with the independent kernel checker `leanchecker`.

## Files

| File | Content |
|---|---|
| `Qcat.lean` | Choi matrices, dephasing covariance, classical-weight layers, the trace distance; the layers $V_p$ and the smallest example; the multiplier of the best average; diagonal readout |
| `QcatSharing.lean` | Causal devices with $n$ uses and the sharing theorem, with and without a symmetry at every use; the first form of the failure of symmetric devices on $V_p$ |
| `QcatAverage.lean` | Optimality of the best average, groups versus dephasing, the price of symmetry, the exact value of the smallest example |
| `QcatFinite.lean` | The finite-use bound for symmetric devices on $V_p$ |

## What is verified

Results are named by what they say. The numbers in brackets are those of the current manuscript and may change between versions.

| Result in the paper | Lean name | File |
|---|---|---|
| Sharing theorem [Thm. 2], lower bound: every causal device with $n$ uses, any linear law at every use | `sharing_lower` | `QcatSharing` |
| Sharing theorem [Thm. 2], upper bound: measure the weight once and reuse the outcome | `sharing_upper` | `QcatSharing` |
| Symmetric devices [Thm. 10], both bounds: the sharing theorem with the covariance law at every use | `sharing_lower`, `sharing_upper` with `covariant` | `QcatSharing` |
| Best average [Thm. 5]: existence and optimality of visibility $1/(d-1)$ | `average_exists`, `average_optimal`, `mult_psd_iff` | `QcatAverage`, `Qcat` |
| No group gives the covariant channels [Cor. 7], for finite groups and $d\ge3$ | `no_group` | `QcatAverage` |
| Price of symmetry [Thm. 9]: (a) for finite groups, (b) for dephasing | `group_price`, `monoid_price` | `QcatAverage` |
| Smallest example [Thm. 13]: $\Delta=0$, covariance for every weight, $\Delta_{\mathcal D}=(\sqrt2-1)/4$ exactly | `J₆_classical`, `J₆_cov`, `separation₆`, `separation₆_exact` | `Qcat`, `QcatAverage` |
| Layers $V_p$ [Thm. 14]: $\Delta=0$, covariance for every weight, $\Delta_{\mathcal D}\ge1-\frac1p-\frac{p-1}{p^{3/2}}$, and this bound tends to 1 | `J_classical`, `J_cov_weight`, `separation`, `betaBound_tendsto` | `Qcat` |
| Devices on $V_p$ [Cor. 15]: some device has error 0; every symmetric device has error $\ge 1-\beta_p-(1-\frac1p)/\sqrt n$, with the explicit bound on $\beta_p$ | `devices_succeed`, `symmetric_devices_fail_fast` | `QcatSharing`, `QcatFinite` |
| The same, weaker form with $(p^3-\frac12)\sqrt{(p-1)/n}$, which follows from the sharing theorem | `symmetric_devices_fail` | `QcatSharing` |
| Diagonal readout [Prop. 16], first statement | `diagonal_readout` | `Qcat` |
| The definitions are not empty | `depolarizing`, `average_exists`, `devices_succeed` | `Qcat`, `QcatAverage`, `QcatSharing` |

## What is not verified

| Result | Status |
|---|---|
| Exact value $1-\beta_p$ for $V_p$ [Thm. 14] and the construction of Appendix B | proved by hand; the construction is also checked numerically for $p=3$ and $p=5$ |
| Monotonicity of $e_n$ [Thm. 2] | proved by hand |
| Compact groups in Cor. 7 and Thm. 9(a) | proved by hand; Lean covers finite groups |
| Qubit case of Cor. 7 ($\mathbb Z_2$ symmetry) | proved by hand |
| Product of stochastic matrices in Prop. 16 | proved by hand; `diagonal_readout` covers one linear map |
| Propositions on group devices [Prop. 11] and networks [Prop. 12] | proved by hand |
| Remarks on averages [Rem. 6], block dephasing [Rem. 8] and the worst-case metric [Rem. 1] | proved by hand |
| The entropic version of the sharing theorem [Rem. 3] | proved by hand |
| Novelty | Lean checks correctness, not novelty |

## What a reader must still check by eye

Lean guarantees that the statements follow from the definitions, not that the definitions say what the paper means. Please compare these with the text:

| Definition | Meaning |
|---|---|
| `Cov` | dephasing covariance of a Choi matrix |
| `IsChoi N q` | $q$ times the normalized Choi matrix of a channel |
| `ClassicalWeight` | measure the weight, then apply a channel from a given class |
| `traceDist` | half the sum of the absolute eigenvalues of the difference |
| `Uses`, `Device`, `marg` | Choi state of a causal device with $n$ uses, the law at every use, the marginal of use $j$ |
| `covariant` | the covariance law as a linear subspace, used for symmetric devices |
| `Average`, `Action` | averages with visibility $\lambda$; finite groups acting by unitaries |
| `J`, `J₆` | the Choi states of the layers $V_p$ and of the smallest example |
| `betaBound` | the explicit upper bound $(1+(p-1)/\sqrt p)/p$ on $\beta_p$ |

Two conventions: everything is stated for Choi matrices, not for channels as maps; and weight vectors are complex conjugated, because the weight is transposed in a Choi matrix.

In `Device`, causality is the condition that, without its output, the input of a use is maximally mixed and independent of everything before it. That these matrices are exactly the Choi states of networks with memory is a known theorem on quantum combs, which is used here as the definition.

## How the finite-use bound is proved

`QcatFinite.lean` follows Appendix C of the paper. Each use is measured in the orthonormal vectors $t_{ck}$ and their complement, and the weight is tested with the vectors $u_{ck}$. The movement of the weight register is controlled as in the sharing theorem, with the constant $\sqrt{(d-1)/d}$ of a rank-one projector against a traceless matrix (`ketbra_traceless`). The general step over all uses is `test_all`; the product bound for covariant parts is reused from `Qcat.lean` (`product_bound`, `K_classical`).

## Run it again

From this folder:

```bash
lake exe cache get
lake build
```

The first command downloads the compiled Mathlib into `.lake` (about 7.6 GB); the folder can be deleted at any time and downloaded again. To check a file with the independent kernel checker after building, run for example `lake env leanchecker QcatFinite`.
