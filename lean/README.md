# Machine-checked proofs

Lean 4.37.0 with Mathlib v4.37.0. No `sorry`, and only the three standard axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`). All files were re-checked with `leanchecker`.

## What is verified

WT = [Weight_Tying_Theorem.md](../Weight_Tying_Theorem.md), ES = [Equivariant_Sharing.md](../Equivariant_Sharing.md).

| Result | Lean name | File |
|---|---|---|
| **WT Theorem 1 and ES Theorem 8**, lower bound: every causal device, $n$ uses, any linear law at every use | `sharing_lower` | `QcatSharing` |
| same, upper bound: measure once, reuse the outcome | `sharing_upper` | `QcatSharing` |
| **ES Corollary 9**: symmetric devices fail on $V_p$, ordinary devices succeed | `symmetric_devices_fail`, `devices_succeed` | `QcatSharing` |
| **Paper Corollary 10, finite form**: symmetric devices on $V_p$ have error $\ge 1-\beta_p-(1-\frac1p)/\sqrt n$, with the explicit bound on $\beta_p$ | `symmetric_devices_fail_fast` | `QcatFinite` |
| **ES Theorem 7**: $\Delta=0$, equivariance, $\Delta_M\ge1-\frac1p-\frac{p-1}{p^{3/2}}$, limit 1 | `J_classical`, `J_cov_weight`, `separation`, `betaBound_tendsto` | `Qcat` |
| **ES Theorem 6**: $\Delta=0$, equivariance, $\Delta_M=\frac{\sqrt2-1}4$ exactly | `J₆_classical`, `J₆_cov`, `separation₆`, `separation₆_exact` | `Qcat`, `QcatAverage` |
| **ES Theorem 1**: best average, existence and optimality | `average_exists`, `average_optimal`, `mult_psd_iff` | `QcatAverage`, `Qcat` |
| **ES Corollary 2** for finite groups | `no_group` | `QcatAverage` |
| **ES Theorem 4**: (a) for finite groups, (b) | `group_price`, `monoid_price` | `QcatAverage` |
| **ES Proposition 10** | `diagonal_readout` | `Qcat` |
| The definitions are not empty | `depolarizing`, `average_exists`, `devices_succeed` | |

## What is NOT verified

| Result | Status |
|---|---|
| ES Theorem 7, exact value $1-\beta_p$ | the lower bound is formal; the matching construction (Step 4) is checked numerically at $p=3$ |
| ES Corollary 2 and Theorem 4(a) for infinite compact groups | proved by hand; Lean covers finite groups |
| ES Proposition 3 | proved by hand |
| ES Corollary 2, qubit case ($\mathbb Z_2$); Theorem 6, smallest dimensions | proved by hand |
| ES Proposition 10, product of stochastic matrices | proved by hand; `diagonal_readout` covers one linear map |
| WT: monotonicity of $e_n$, entropic version, Proposition 5, Corollary 6 | proved by hand, Proposition 5 also checked numerically |
| Novelty | Lean checks correctness, not novelty |

## What a reader must still check by eye

Lean guarantees that the statements follow from the definitions, not that the definitions say what we mean. Please compare these with the text:

| Definition | Meaning |
|---|---|
| `Cov` | dephasing covariance of a Choi matrix |
| `IsChoi N q` | $q$ times the normalized Choi matrix of a channel |
| `ClassicalWeight` | measure the weight, then apply a channel from a given class |
| `traceDist` | half the sum of the absolute eigenvalues of the difference |
| `Uses`, `Device`, `marg` | Choi state of a causal device with $n$ uses, the law at every use, the marginal of use $j$ |
| `Average`, `Action` | averages with visibility $\lambda$; finite groups acting by unitaries |
| `J`, `J₆` | the layers of Theorems 7 and 6 |

Two conventions: everything is stated for Choi matrices, not for channels as maps. Weight vectors are complex conjugated, because the weight is transposed in a Choi matrix.

In `Device`, causality is the condition that, without its output, the input of a use is maximally mixed and independent of everything before it. That these matrices are exactly the Choi states of networks with memory is a known theorem on quantum combs, which is used here as the definition.

## Run it again

```bash
lake exe cache get && lake build
```

The folder `.lake` holds Mathlib (about 7.6 GB). It can be deleted at any time; the command above downloads it again.
