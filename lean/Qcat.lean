/-
Created on Thursday Dec 17, 2026

Machine-checked parts of Equivariant_Sharing.md. Everything is stated on Choi matrices.
  dephasing covariance of a channel A -> B with Choi matrix N : (D_A @ 1) N = (1 @ D_B) N
-/
import Mathlib

open Matrix Finset
open scoped ComplexOrder Kronecker BigOperators

noncomputable section
namespace Qcat

variable {P A B : Type*} [Fintype P] [Fintype A] [Fintype B] [DecidableEq P] [DecidableEq A] [DecidableEq B]

/-- dephasing of the input, acting on a Choi matrix -/
def dephIn (N : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  fun u v => if u.1 = v.1 then N u v else 0

/-- dephasing of the output, acting on a Choi matrix -/
def dephOut (N : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  fun u v => if u.2 = v.2 then N u v else 0

/-- dephasing covariance: dephasing before the channel = dephasing after the channel -/
def Cov (N : Matrix (A × B) (A × B) ℂ) : Prop := dephIn N = dephOut N

omit [Fintype A] [Fintype B] in
/-- Fact 0: the entries with i = j, a ≠ b vanish -/
theorem Cov.same_input {N : Matrix (A × B) (A × B) ℂ} (h : Cov N) {i : A} {a b : B} (hab : a ≠ b) :
    N (i, a) (i, b) = 0 := by
  have := congrFun (congrFun h (i, a)) (i, b)
  simpa [dephIn, dephOut, hab] using this

omit [Fintype A] [Fintype B] in
/-- Fact 0: the entries with i ≠ j, a = b vanish -/
theorem Cov.same_output {N : Matrix (A × B) (A × B) ℂ} (h : Cov N) {i j : A} {a : B} (hij : i ≠ j) :
    N (i, a) (j, a) = 0 := by
  have := congrFun (congrFun h (i, a)) (j, a)
  simpa [dephIn, dephOut, hij] using this.symm

omit [Fintype A] [Fintype B] in
/-- Fact 0, the converse -/
theorem cov_of_entries {N : Matrix (A × B) (A × B) ℂ} (h1 : ∀ i a b, a ≠ b → N (i, a) (i, b) = 0)
    (h2 : ∀ i j a, i ≠ j → N (i, a) (j, a) = 0) : Cov N := by
  funext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j <;> by_cases hab : a = b
  · simp [dephIn, dephOut, hij, hab]
  · subst hij; simp [dephIn, dephOut, hab, h1 i a b hab]
  · subst hab; simp [dephIn, dephOut, hij, h2 i j a hij]
  · simp [dephIn, dephOut, hij, hab]

/-- q times the normalized Choi matrix of a channel A -> B -/
structure IsChoi (N : Matrix (A × B) (A × B) ℂ) (q : ℝ) : Prop where
  psd : N.PosSemidef
  trace_out : ∀ i j, ∑ b, N (i, b) (j, b) = if i = j then ((q / Fintype.card A : ℝ) : ℂ) else 0

/-- Choi matrices of classical-weight layers whose parts satisfy a property (`Cov` or nothing):
sum_y phi_y @ N_y with states phi_y of the weight and channels N_y of weight q_y, sum_y q_y = 1.
(The condition sum_y q_y phi_y = 1/d_P of a measurement is an extra field.) -/
structure ClassicalWeight (part : Matrix (A × B) (A × B) ℂ → Prop)
    (σ : Matrix (P × (A × B)) (P × (A × B)) ℂ) where
  Y : Type
  fin : Fintype Y
  φ : Y → Matrix P P ℂ
  N : Y → Matrix (A × B) (A × B) ℂ
  q : Y → ℝ
  φ_psd : ∀ y, (φ y).PosSemidef
  φ_trace : ∀ y, (φ y).trace = 1
  choi : ∀ y, IsChoi (N y) (q y)
  q_sum : ∑ y, q y = 1
  povm : ∑ y, ((q y : ℝ) : ℂ) • φ y = ((1 / Fintype.card P : ℝ) : ℂ) • (1 : Matrix P P ℂ)
  parts : ∀ y, part (N y)
  eq : σ = ∑ y, φ y ⊗ₖ N y

/-- trace distance of two Hermitian matrices, half the sum of |eigenvalues| of the difference -/
def traceDist {n : Type*} [Fintype n] [DecidableEq n] (X Y : Matrix n n ℂ) : ℝ :=
  if h : (X - Y).IsHermitian then (∑ i, |h.eigenvalues i|) / 2 else 0

/-- a test 0 ≤ K ≤ 1 bounds the trace distance from below (easy half of Helstrom's theorem) -/
theorem test_le_traceDist {n : Type*} [Fintype n] [DecidableEq n] {X Y K : Matrix n n ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (htr : X.trace = Y.trace)
    (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef) :
    (K * (X - Y)).trace.re ≤ traceDist X Y := by
  have h : (X - Y).IsHermitian := hX.sub hY
  simp only [traceDist, h, ↓reduceDIte]
  set U : Matrix n n ℂ := (h.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : Uᴴ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff' (A := U)).1 h.eigenvectorUnitary.2
    simpa [star_eq_conjTranspose] using this
  have spec : X - Y = U * diagonal (fun i => (h.eigenvalues i : ℂ)) * Uᴴ := by
    have := h.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using this
  have k0 : ∀ i, 0 ≤ ((Uᴴ * K * U) i i).re := fun i =>
    (Complex.le_def.1 ((hK.conjTranspose_mul_mul_same U).diag_nonneg (i := i))).1
  have k1 : ∀ i, ((Uᴴ * K * U) i i).re ≤ 1 := fun i => by
    have := (Complex.le_def.1 ((hK1.conjTranspose_mul_mul_same U).diag_nonneg (i := i))).1
    have e : Uᴴ * (1 - K) * U = 1 - Uᴴ * K * U := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU]
    rw [e] at this
    simpa using this
  have tr : (K * (X - Y)).trace.re = ∑ i, ((Uᴴ * K * U) i i).re * h.eigenvalues i := by
    conv_lhs => rw [spec]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mul_diagonal, Complex.mul_re]
  have zero : ∑ i, h.eigenvalues i = 0 := by
    have := h.trace_eq_sum_eigenvalues
    rw [Matrix.trace_sub, htr, sub_self] at this
    have e : ((∑ i, h.eigenvalues i : ℝ) : ℂ) = 0 := by rw [Complex.ofReal_sum]; exact this.symm
    exact Complex.ofReal_eq_zero.1 e
  rw [tr]
  have : ∀ i, ((Uᴴ * K * U) i i).re * h.eigenvalues i ≤ (|h.eigenvalues i| + h.eigenvalues i) / 2 := fun i => by
    rcases le_total 0 (h.eigenvalues i) with hl | hl
    · rw [abs_of_nonneg hl]; nlinarith [k1 i]
    · rw [abs_of_nonpos hl]; nlinarith [k0 i]
  calc _ ≤ ∑ i, (|h.eigenvalues i| + h.eigenvalues i) / 2 := Finset.sum_le_sum fun i _ => this i
    _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, zero, add_zero]

/-! ### Families of almost orthogonal vectors -/

/-- unit vectors with pairwise overlaps at most ε: the sum of their projectors is at most 1 + (n - 1) ε -/
theorem almost_orthogonal {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : ι → E) (ε : ℝ) (h1 : ∀ c, ‖u c‖ = 1) (h2 : ∀ c d, c ≠ d → ‖inner ℂ (u c) (u d)‖ ≤ ε) (hε : 0 ≤ ε)
    (hι : 1 ≤ Fintype.card ι) (ψ : E) :
    ∑ c, ‖inner ℂ (u c) ψ‖ ^ 2 ≤ (1 + (Fintype.card ι - 1) * ε) * ‖ψ‖ ^ 2 := by
  set a : ι → ℂ := fun c => inner ℂ (u c) ψ with ha
  set S : ℝ := ∑ c, ‖a c‖ ^ 2 with hS
  set G : ℝ := 1 + (Fintype.card ι - 1) * ε with hG
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  have hG0 : 0 ≤ G := by have := mul_nonneg (sub_nonneg.2 hcard) hε; linarith
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set w : E := ∑ c, a c • u c with hw
  have e1 : inner ℂ w ψ = (S : ℂ) := by
    rw [hw, sum_inner, hS, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [inner_smul_left]
    show (starRingEnd ℂ) (a c) * a c = _
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have e2 : ‖w‖ ^ 2 ≤ G * S := by
    have : (‖w‖ ^ 2 : ℝ) = (inner ℂ w w).re := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [this, hw, sum_inner, Complex.re_sum]
    have row : ∀ c, (inner ℂ (a c • u c) (∑ d, a d • u d)).re
        ≤ ∑ d, (if c = d then ‖a c‖ ^ 2 else ε * ((‖a c‖ ^ 2 + ‖a d‖ ^ 2) / 2)) := fun c => by
      rw [inner_sum, Complex.re_sum]
      refine Finset.sum_le_sum fun d _ => ?_
      refine (Complex.re_le_norm _).trans ?_
      rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj]
      split_ifs with h
      · subst h
        rw [inner_self_eq_norm_sq_to_K, h1]; simp [sq]
      · have := h2 c d h
        have h3 : ‖a c‖ * ‖a d‖ ≤ (‖a c‖ ^ 2 + ‖a d‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖a c‖ - ‖a d‖)]
        calc ‖a c‖ * (‖a d‖ * ‖inner ℂ (u c) (u d)‖) = ‖inner ℂ (u c) (u d)‖ * (‖a c‖ * ‖a d‖) := by ring
          _ ≤ ε * ((‖a c‖ ^ 2 + ‖a d‖ ^ 2) / 2) := mul_le_mul this h3 (by positivity) hε
    refine (Finset.sum_le_sum fun c _ => row c).trans (le_of_eq ?_)
    have split : ∀ c d : ι, (if c = d then ‖a c‖ ^ 2 else ε * ((‖a c‖ ^ 2 + ‖a d‖ ^ 2) / 2))
        = ε * ((‖a c‖ ^ 2 + ‖a d‖ ^ 2) / 2) + (if c = d then (1 - ε) * ‖a c‖ ^ 2 else 0) := fun c d => by
      split_ifs with h
      · subst h; ring
      · ring
    simp_rw [split, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, ← Finset.sum_div,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← hS]
    rw [hG]; ring
  have e3 : S ≤ ‖w‖ * ‖ψ‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) w ψ
    rwa [e1, Complex.norm_real, Real.norm_of_nonneg hS0] at this
  have e4 : S ^ 2 ≤ G * S * ‖ψ‖ ^ 2 := by
    calc S ^ 2 ≤ (‖w‖ * ‖ψ‖) ^ 2 := pow_le_pow_left₀ hS0 e3 2
      _ = ‖w‖ ^ 2 * ‖ψ‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e2 (sq_nonneg _)
  rcases hS0.eq_or_lt with h | h
  · rw [← h]; positivity
  · nlinarith

/-! ### Gauss sums -/
section Gauss
variable {p : ℕ} [Fact p.Prime]

/-- the character x ↦ exp(2πi x/p) -/
abbrev e (x : ZMod p) : ℂ := ZMod.stdAddChar x

theorem e_add (x y : ZMod p) : e (x + y) = e x * e y := AddChar.map_add_eq_mul _ _ _
theorem e_zero : e (0 : ZMod p) = 1 := AddChar.map_zero_eq_one _
theorem e_neg (x : ZMod p) : e (-x) = star (e x) := by
  have := AddChar.map_neg_eq_conj (ZMod.stdAddChar (N := p)) x
  simpa using this

theorem sum_e (a : ZMod p) : ∑ x : ZMod p, e (a * x) = if a = 0 then (p : ℂ) else 0 := by
  have := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := p)) a (ZMod.isPrimitive_stdAddChar p)
  simp only [ZMod.card] at this
  have h : ∑ x : ZMod p, e (a * x) = ∑ x, ZMod.stdAddChar (x * a) :=
    Finset.sum_congr rfl fun x _ => by rw [mul_comm]
  rw [h]
  refine this.trans ?_
  split_ifs <;> simp

/-- |sum_x exp(2πi (k x + c x²)/p)|² = p for c ≠ 0 -/
theorem gauss_sq (hp : p ≠ 2) (k c : ZMod p) (hc : c ≠ 0) : ‖∑ x : ZMod p, e (k * x + c * x ^ 2)‖ ^ 2 = p := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
  have key : (∑ x : ZMod p, e (k * x + c * x ^ 2)) * star (∑ x : ZMod p, e (k * x + c * x ^ 2)) = (p : ℂ) := by
    rw [star_sum, Finset.sum_mul_sum, Finset.sum_comm]
    have : ∀ y : ZMod p, ∑ x : ZMod p, e (k * x + c * x ^ 2) * star (e (k * y + c * y ^ 2))
        = ∑ h : ZMod p, e (k * h + c * h ^ 2) * e (2 * c * h * y) := fun y => by
      rw [← Equiv.sum_comp (Equiv.addRight y)]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← e_neg, ← e_add, ← e_add]
      congr 1
      simp only [Equiv.coe_addRight]; ring
    simp_rw [this]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_e]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro h _ hh; simp [h2, hc, hh]
    · simp
  have : ((‖∑ x : ZMod p, e (k * x + c * x ^ 2)‖ ^ 2 : ℝ) : ℂ) = (p : ℂ) := by
    rw [← key, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl
  exact_mod_cast this
end Gauss

/-! ### Theorem 7: the separation that tends to 1 -/
section Unbiased
variable (p : ℕ) [Fact p.Prime]

/-- data x output: output = (copy of the data label, register s) -/
abbrev AB := ZMod p × (ZMod p × ZMod p)

/-- the weight vector u_{ck} (complex conjugated, because the weight is transposed in a Choi matrix) -/
def uvec (c k : ZMod p) : ZMod p → ℂ := fun x => e (-(k * x + c * x ^ 2)) / Real.sqrt p

/-- the normalized Choi vector of the isometry T_{ck} |i> = w^(k i) |i> @ sum_s w^(c s) |s> / sqrt p -/
def tvec (c k : ZMod p) : AB p → ℂ := fun u => if u.2.1 = u.1 then e (k * u.1 + c * u.2.2) / p else 0

/-- rank-one matrix |v><v| -/
def ketbra {n : Type*} (v : n → ℂ) : Matrix n n ℂ := vecMulVec v (star v)

/-- the Choi state of the layer V_p -/
def J : Matrix (ZMod p × AB p) (ZMod p × AB p) ℂ :=
  ∑ ck : ZMod p × ZMod p, (((1 / (p : ℝ) ^ 2 : ℝ)) : ℂ) • (ketbra (uvec p ck.1 ck.2) ⊗ₖ ketbra (tvec p ck.1 ck.2))

variable {p}
theorem p_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
theorem p_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
theorem sqrt_sq : ((Real.sqrt p : ℝ) : ℂ) * (Real.sqrt p : ℝ) = p := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (p_pos (p := p)).le]; simp

theorem ketbra_psd {n : Type*} [Fintype n] (v : n → ℂ) : (ketbra v).PosSemidef := posSemidef_vecMulVec_self_star v

/-- all the entries of J -/
theorem J_entry (x x' i j b b' s s' : ZMod p) :
    J p (x, i, b, s) (x', j, b', s') =
      if b = i ∧ b' = j ∧ i - x = j - x' ∧ s - x ^ 2 = s' - x' ^ 2 then 1 / (p : ℂ) ^ 3 else 0 := by
  have hp := p_ne (p := p)
  simp only [J, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, ketbra, vecMulVec_apply, Pi.star_apply, uvec,
    tvec, smul_eq_mul]
  by_cases hb : b = i
  swap
  · simp [hb]
  by_cases hb' : b' = j
  swap
  · simp [hb']
  simp only [hb, hb', true_and, ite_true]
  have term : ∀ ck : ZMod p × ZMod p,
      (((1 / (p : ℝ) ^ 2 : ℝ)) : ℂ) * (e (-(ck.2 * x + ck.1 * x ^ 2)) / (Real.sqrt p : ℝ) *
        star (e (-(ck.2 * x' + ck.1 * x' ^ 2)) / ((Real.sqrt p : ℝ) : ℂ)) *
        (e (ck.2 * i + ck.1 * s) / p * star (e (ck.2 * j + ck.1 * s') / (p : ℂ))))
      = 1 / (p : ℂ) ^ 5 * (e (((s - x ^ 2) - (s' - x' ^ 2)) * ck.1) * e (((i - x) - (j - x')) * ck.2)) := fun ck => by
    have e1 : e (((s - x ^ 2) - (s' - x' ^ 2)) * ck.1) * e (((i - x) - (j - x')) * ck.2)
        = e (-(ck.2 * x + ck.1 * x ^ 2)) * star (e (-(ck.2 * x' + ck.1 * x' ^ 2))) *
          (e (ck.2 * i + ck.1 * s) * star (e (ck.2 * j + ck.1 * s'))) := by
      rw [← e_neg, ← e_neg, ← e_add, ← e_add, ← e_add, ← e_add]; congr 1; ring
    rw [e1]
    have sp : ((Real.sqrt p : ℝ) : ℂ) ≠ 0 := by
      have := Real.sqrt_pos.2 (p_pos (p := p)); exact_mod_cast this.ne'
    have s1 : star (((Real.sqrt p : ℝ) : ℂ)) = (Real.sqrt p : ℝ) := Complex.conj_ofReal _
    have s2 : star ((p : ℂ)) = p := by simp
    rw [star_div₀, star_div₀, s1, s2]
    push_cast
    field_simp
    rw [show ((Real.sqrt p : ℝ) : ℂ) ^ 2 = p by rw [sq]; exact sqrt_sq]
    ring
  simp_rw [term]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, sum_e, sum_e]
  simp only [sub_eq_zero]
  by_cases h1 : s - x ^ 2 = s' - x' ^ 2 <;> by_cases h2 : i - x = j - x' <;> simp [h1, h2]
  field_simp

/-- V_p is dephasing covariant for every weight state: all the blocks of the weight are covariant -/
theorem J_cov (x x' : ZMod p) : Cov (fun u v => J p (x, u) (x', v)) := by
  refine cov_of_entries (fun i a b hab => ?_) (fun i j a hij => ?_)
  · obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
    rw [J_entry, ite_eq_right]
    rintro ⟨h1, h2, h3, h4⟩
    have hx : x = x' := by linear_combination -h3
    subst hx
    exact hab (by rw [h1, h2, show a2 = b2 by linear_combination h4])
  · obtain ⟨a1, a2⟩ := a
    rw [J_entry, ite_eq_right]
    rintro ⟨h1, h2, _, _⟩
    exact hij (h1.symm.trans h2)

/-- the test of Theorem 7, the projector K = p² J -/
def K (p : ℕ) [Fact p.Prime] : Matrix (ZMod p × AB p) (ZMod p × AB p) ℂ :=
  ∑ ck : ZMod p × ZMod p, ketbra (uvec p ck.1 ck.2) ⊗ₖ ketbra (tvec p ck.1 ck.2)

theorem K_eq : K p = ((p : ℂ) ^ 2) • J p := by
  have hp := p_ne (p := p)
  rw [K, J, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ck _ => ?_
  rw [smul_smul]; push_cast; field_simp; simp

theorem K_entry (x x' i j b b' s s' : ZMod p) :
    K p (x, i, b, s) (x', j, b', s') =
      if b = i ∧ b' = j ∧ i - x = j - x' ∧ s - x ^ 2 = s' - x' ^ 2 then 1 / (p : ℂ) else 0 := by
  have hp := p_ne (p := p)
  rw [K_eq, Matrix.smul_apply, J_entry, smul_eq_mul]
  split_ifs <;> field_simp <;> simp

theorem K_psd : (K p).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ => (ketbra_psd _).kronecker (ketbra_psd _)

theorem K_idem : K p * K p = K p := by
  have hp := p_ne (p := p)
  ext ⟨x, i, b, s⟩ ⟨x', j, b', s'⟩
  rw [Matrix.mul_apply, K_entry]
  simp only [Fintype.sum_prod_type, K_entry]
  have term : ∀ y i' b1 t : ZMod p,
      ((if b = i ∧ b1 = i' ∧ i - x = i' - y ∧ s - x ^ 2 = t - y ^ 2 then 1 / (p : ℂ) else 0) *
        if b1 = i' ∧ b' = j ∧ i' - y = j - x' ∧ t - y ^ 2 = s' - x' ^ 2 then 1 / (p : ℂ) else 0)
      = if t = s - x ^ 2 + y ^ 2 then (if b1 = i' then (if i' = i - x + y then
          (if b = i ∧ b' = j ∧ i - x = j - x' ∧ s - x ^ 2 = s' - x' ^ 2 then 1 / (p : ℂ) ^ 2 else 0) else 0) else 0) else 0 := by
    intro y i' b1 t
    by_cases h1 : t = s - x ^ 2 + y ^ 2
    swap
    · have : ¬ (s - x ^ 2 = t - y ^ 2) := fun h => h1 (by linear_combination -h)
      simp [h1, this]
    by_cases h2 : b1 = i'
    swap
    · simp [h2]
    by_cases h3 : i' = i - x + y
    swap
    · have : ¬ (i - x = i' - y) := fun h => h3 (by linear_combination -h)
      simp [h3, this]
    subst h1 h2 h3
    by_cases h4 : b = i <;> by_cases h5 : b' = j <;> by_cases h6 : i - x = j - x' <;>
      by_cases h7 : s - x ^ 2 = s' - x' ^ 2 <;> simp [h4, h5, h6, h7, sq]
  simp_rw [term]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  split_ifs
  · field_simp
  · simp

theorem one_sub_K_psd : (1 - K p).PosSemidef := by
  have h : (1 - K p)ᴴ * (1 - K p) = 1 - K p := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, K_psd.isHermitian.eq, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, K_idem]
    simp
  rw [← h]; exact Matrix.posSemidef_conjTranspose_mul_self _

theorem J_psd : (J p).PosSemidef := by
  have hp := p_ne (p := p)
  have : J p = ((1 / (p : ℝ) ^ 2 : ℝ) : ℂ) • K p := by
    rw [K_eq, smul_smul]; push_cast; field_simp; simp
  rw [this]
  exact K_psd.smul (by exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2))

theorem J_trace : (J p).trace = 1 := by
  have hp := p_ne (p := p)
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, J_entry, and_true]
  have : ∀ i b : ZMod p, (if b = i ∧ b = i then 1 / (p : ℂ) ^ 3 else 0) = if b = i then 1 / (p : ℂ) ^ 3 else 0 := by
    intro i b; by_cases h : b = i <;> simp [h]
  simp only [this, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  field_simp

theorem K_J_trace : (K p * J p).trace = 1 := by
  have hp := p_ne (p := p)
  have : J p = (1 / (p : ℂ) ^ 2) • K p := by rw [K_eq, smul_smul]; field_simp; simp
  rw [this, Matrix.mul_smul, K_idem, ← this, J_trace]

/-- the expectation value <v|M|v> -/
def ev {n : Type*} [Fintype n] (v : n → ℂ) (M : Matrix n n ℂ) : ℂ := star v ⬝ᵥ (M *ᵥ v)

theorem trace_ketbra_mul {n : Type*} [Fintype n] (v : n → ℂ) (M : Matrix n n ℂ) : (ketbra v * M).trace = ev v M := by
  rw [ketbra, ev, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec]

theorem ev_nonneg {n : Type*} [Fintype n] (v : n → ℂ) {M : Matrix n n ℂ} (h : M.PosSemidef) : 0 ≤ ev v M :=
  h.dotProduct_mulVec_nonneg v

theorem ev_re {n : Type*} [Fintype n] (v : n → ℂ) {M : Matrix n n ℂ} (h : M.PosSemidef) :
    0 ≤ (ev v M).re ∧ (((ev v M).re : ℝ) : ℂ) = ev v M := by
  have := Complex.le_def.1 (ev_nonneg v h)
  exact ⟨this.1, Complex.ext rfl (by simpa using this.2)⟩

/-- the value of the test on a product is a sum of products of expectation values -/
theorem K_value (φ : Matrix (ZMod p) (ZMod p) ℂ) (N : Matrix (AB p) (AB p) ℂ) :
    (K p * (φ ⊗ₖ N)).trace = ∑ c, ∑ k, ev (uvec p c k) φ * ev (tvec p c k) N := by
  rw [K, Finset.sum_mul, Matrix.trace_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, trace_ketbra_mul, trace_ketbra_mul]

/-- the step where covariance enters: the total of the data factors is at most q/p for EVERY basis c -/
theorem data_factor {N : Matrix (AB p) (AB p) ℂ} {q : ℝ} (hN : IsChoi N q) (hc : Cov N) (c : ZMod p) :
    ∑ k, (ev (tvec p c k) N).re ≤ q / p := by
  have hp := p_ne (p := p)
  have pp := p_pos (p := p)
  have expand : ∀ k, ev (tvec p c k) N = ∑ i : ZMod p, ∑ s : ZMod p, ∑ j : ZMod p, ∑ s' : ZMod p,
      1 / (p : ℂ) ^ 2 * (e ((j - i) * k) * e (c * (s' - s)) * N (i, i, s) (j, j, s')) := fun k => by
    simp only [ev, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, tvec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    simp only [ite_true]
    have e1 : e ((j - i) * k) * e (c * (s' - s)) = star (e (k * i + c * s)) * e (k * j + c * s') := by
      rw [← e_neg, ← e_add, ← e_add]; congr 1; ring
    rw [e1, star_div₀, show star ((p : ℂ)) = p by simp]
    field_simp
  have total : ∑ k, ev (tvec p c k) N = 1 / (p : ℂ) * ∑ i : ZMod p, ∑ s : ZMod p, N (i, i, s) (i, i, s) := by
    simp_rw [expand]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · rw [Finset.sum_comm, Finset.sum_eq_single s]
      · simp [e_zero]; field_simp
      · intro s' _ hs
        have : N (i, i, s) (i, i, s') = 0 := hc.same_input (by simpa using hs.symm)
        simp [this]
      · simp
    · intro j _ hj
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s' _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, sum_e, ite_eq_right (sub_ne_zero.2 hj)]
      simp
    · simp
  have diag : ∀ u, 0 ≤ (N u u).re := fun u => (Complex.le_def.1 (hN.psd.diag_nonneg (i := u))).1
  have row : ∀ i : ZMod p, ∑ s : ZMod p, (N (i, i, s) (i, i, s)).re ≤ q / p := fun i => by
    have h := congrArg Complex.re (hN.trace_out i i)
    simp only [ite_true, Complex.ofReal_re, Complex.re_sum, ZMod.card, Fintype.sum_prod_type] at h
    rw [← h]
    exact Finset.single_le_sum (f := fun b => ∑ s : ZMod p, (N (i, b, s) (i, b, s)).re)
      (fun b _ => Finset.sum_nonneg fun s _ => diag _) (Finset.mem_univ i)
  have re_total : ∑ k, (ev (tvec p c k) N).re = 1 / (p : ℝ) * ∑ i : ZMod p, ∑ s : ZMod p, (N (i, i, s) (i, i, s)).re := by
    have := congrArg Complex.re total
    rw [Complex.re_sum, show (1 / (p : ℂ)) = ((1 / (p : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul] at this
    simpa [Complex.re_sum] using this
  rw [re_total]
  calc 1 / (p : ℝ) * ∑ i : ZMod p, ∑ s : ZMod p, (N (i, i, s) (i, i, s)).re
      ≤ 1 / (p : ℝ) * ∑ _i : ZMod p, q / p := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => row i) (by positivity)
    _ = q / p := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; field_simp

/-- the p bases are mutually unbiased -/
theorem unbiased (hp2 : p ≠ 2) {c d : ZMod p} (hcd : c ≠ d) (k l : ZMod p) :
    ‖inner ℂ (WithLp.toLp 2 (star (uvec p c k)) : EuclideanSpace ℂ (ZMod p)) (WithLp.toLp 2 (star (uvec p d l)))‖
      = 1 / Real.sqrt p := by
  have pp := p_pos (p := p)
  have sp := Real.sqrt_pos.2 pp
  have h : inner ℂ (WithLp.toLp 2 (star (uvec p c k)) : EuclideanSpace ℂ (ZMod p)) (WithLp.toLp 2 (star (uvec p d l)))
      = (∑ x : ZMod p, e ((l - k) * x + (d - c) * x ^ 2)) / p := by
    rw [PiLp.inner_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [RCLike.inner_apply, Pi.star_apply, uvec]
    have e1 : e ((l - k) * x + (d - c) * x ^ 2) = star (e (-(l * x + d * x ^ 2))) * e (-(k * x + c * x ^ 2)) := by
      rw [← e_neg, ← e_add]; congr 1; ring
    rw [e1, starRingEnd_apply, star_star, star_div₀, show star (((Real.sqrt p : ℝ) : ℂ)) = (Real.sqrt p : ℝ) from Complex.conj_ofReal _,
      div_mul_div_comm, sqrt_sq]
  have g := gauss_sq hp2 (l - k) (d - c) (sub_ne_zero.2 hcd.symm)
  rw [h, norm_div, Complex.norm_natCast, show ‖∑ x : ZMod p, e ((l - k) * x + (d - c) * x ^ 2)‖ = Real.sqrt p by
    rw [← g, Real.sqrt_sq (norm_nonneg _)]]
  rw [div_eq_div_iff pp.ne' sp.ne', one_mul, Real.mul_self_sqrt pp.le]

theorem uvec_norm (c k : ZMod p) : ‖(WithLp.toLp 2 (star (uvec p c k)) : EuclideanSpace ℂ (ZMod p))‖ = 1 := by
  have pp := p_pos (p := p)
  rw [EuclideanSpace.norm_eq]
  have : ∀ x, ‖(WithLp.toLp 2 (star (uvec p c k)) : EuclideanSpace ℂ (ZMod p)) x‖ ^ 2 = 1 / p := fun x => by
    have h1 : ‖e (-(k * x + c * x ^ 2))‖ = 1 := AddChar.norm_apply _ _
    simp only [Pi.star_apply, norm_star, uvec, norm_div, h1, Complex.norm_real, Real.norm_eq_abs]
    rw [div_pow, sq_abs, Real.sq_sqrt pp.le, one_pow]
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one_div_cancel pp.ne', Real.sqrt_one]

/-- a positive semidefinite matrix is Cᴴ C -/
theorem exists_sqrt {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    ∃ C : Matrix n n ℂ, M = Cᴴ * C := by
  set U : Matrix n n ℂ := (hM.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  have spec : M = U * diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    have := hM.isHermitian.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using this
  refine ⟨diagonal (fun i => ((Real.sqrt (hM.isHermitian.eigenvalues i) : ℝ) : ℂ)) * Uᴴ, ?_⟩
  have d : diagonal (fun i => ((Real.sqrt (hM.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
      diagonal (fun i => ((Real.sqrt (hM.isHermitian.eigenvalues i) : ℝ) : ℂ))
      = diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hM.eigenvalues_nonneg i)]
  have h : (diagonal (fun i => ((Real.sqrt (hM.isHermitian.eigenvalues i) : ℝ) : ℂ)))ᴴ
      = diagonal (fun i => ((Real.sqrt (hM.isHermitian.eigenvalues i) : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]; congr 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _),
    d, ← Matrix.mul_assoc]
  exact spec

/-- uncertainty: no weight state fits one vector of every basis -/
theorem weight_factor (hp2 : p ≠ 2) {φ : Matrix (ZMod p) (ZMod p) ℂ} (hφ : φ.PosSemidef) (htr : φ.trace = 1)
    (k : ZMod p → ZMod p) : ∑ c, (ev (uvec p c (k c)) φ).re ≤ 1 + ((p : ℝ) - 1) * (1 / Real.sqrt p) := by
  obtain ⟨C, rfl⟩ := exists_sqrt hφ
  set ψ : ZMod p → EuclideanSpace ℂ (ZMod p) := fun r => WithLp.toLp 2 (C r) with hψ
  set v : ZMod p → EuclideanSpace ℂ (ZMod p) := fun c => WithLp.toLp 2 (star (uvec p c (k c))) with hv
  have h1 : ∀ c, (ev (uvec p c (k c)) (Cᴴ * C)).re = ∑ r, ‖inner ℂ (v c) (ψ r)‖ ^ 2 := fun c => by
    rw [ev, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have : inner ℂ (v c) (ψ r) = (C *ᵥ uvec p c (k c)) r := by
      rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [hv, hψ, RCLike.inner_apply]
    rw [this, Pi.star_apply, ← Complex.normSq_eq_norm_sq]
    have := Complex.normSq_eq_conj_mul_self (z := (C *ᵥ uvec p c (k c)) r)
    rw [← starRingEnd_apply, ← this, Complex.ofReal_re]
  have h2 : ∑ r, ‖ψ r‖ ^ 2 = 1 := by
    have := congrArg Complex.re htr
    rw [Matrix.trace, Complex.re_sum] at this
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at this
    rw [Finset.sum_comm] at this
    rw [← this]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Complex.normSq_eq_norm_sq]
    have := Complex.normSq_eq_conj_mul_self (z := C r x)
    rw [← starRingEnd_apply, ← this, Complex.ofReal_re]
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc ∑ r, ∑ c, ‖inner ℂ (v c) (ψ r)‖ ^ 2
      ≤ ∑ r, (1 + ((p : ℝ) - 1) * (1 / Real.sqrt p)) * ‖ψ r‖ ^ 2 := by
        refine Finset.sum_le_sum fun r _ => ?_
        have := almost_orthogonal v (1 / Real.sqrt p) (fun c => uvec_norm c _)
          (fun c d h => (unbiased hp2 h _ _).le) (by positivity) (by rw [ZMod.card]; exact (Fact.out : p.Prime).one_le) (ψ r)
        simpa [ZMod.card] using this
    _ = _ := by rw [← Finset.mul_sum, h2, mul_one]

/-- the bound of Theorem 7 -/
def betaBound (p : ℕ) : ℝ := (1 + ((p : ℝ) - 1) * (1 / Real.sqrt p)) / p

/-- Step 2 of Theorem 7: products with a covariant part pass the test with probability at most q * betaBound -/
theorem product_bound (hp2 : p ≠ 2) {φ : Matrix (ZMod p) (ZMod p) ℂ} (hφ : φ.PosSemidef) (htr : φ.trace = 1)
    {N : Matrix (AB p) (AB p) ℂ} {q : ℝ} (hN : IsChoi N q) (hq : 0 ≤ q) (hc : Cov N) :
    (K p * (φ ⊗ₖ N)).trace.re ≤ q * betaBound p := by
  have pp := p_pos (p := p)
  set a : ZMod p → ZMod p → ℝ := fun c k => (ev (uvec p c k) φ).re with ha
  set g : ZMod p → ZMod p → ℝ := fun c k => (ev (tvec p c k) N).re with hg
  have val : (K p * (φ ⊗ₖ N)).trace.re = ∑ c, ∑ k, a c k * g c k := by
    rw [K_value, Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← (ev_re (uvec p c k) hφ).2, ← (ev_re (tvec p c k) hN.psd).2, ← Complex.ofReal_mul, Complex.ofReal_re]
  have best : ∀ c, ∃ k, ∀ l, a c l ≤ a c k := fun c => Finite.exists_max (a c)
  choose k hk using best
  have each : ∀ c, ∑ l, a c l * g c l ≤ a c (k c) * (q / p) := fun c => by
    calc ∑ l, a c l * g c l ≤ ∑ l, a c (k c) * g c l :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hk c l) (ev_re _ hN.psd).1
      _ = a c (k c) * ∑ l, g c l := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (data_factor hN hc c) (ev_re _ hφ).1
  rw [val]
  calc ∑ c, ∑ l, a c l * g c l ≤ ∑ c, a c (k c) * (q / p) := Finset.sum_le_sum fun c _ => each c
    _ = (∑ c, a c (k c)) * (q / p) := by rw [Finset.sum_mul]
    _ ≤ (1 + ((p : ℝ) - 1) * (1 / Real.sqrt p)) * (q / p) :=
        mul_le_mul_of_nonneg_right (weight_factor hp2 hφ htr k) (by positivity)
    _ = q * betaBound p := by rw [betaBound]; ring

/-- **Theorem 7, lower bound.** Every classical-weight layer with dephasing-covariant parts is at trace distance
at least 1 - betaBound p from V_p -/
theorem separation (hp2 : p ≠ 2) {σ : Matrix (ZMod p × AB p) (ZMod p × AB p) ℂ} (hσ : ClassicalWeight Cov σ) :
    1 - betaBound p ≤ traceDist (J p) σ := by
  obtain ⟨Y, _, φ, N, q, φpsd, φtr, choi, qsum, _, parts, rfl⟩ := hσ
  have hA : (Fintype.card (ZMod p) : ℝ) ≠ 0 := by rw [ZMod.card]; exact (p_pos (p := p)).ne'
  have trN : ∀ y, (N y).trace = (q y : ℂ) := fun y => by
    have : (N y).trace = ∑ i : ZMod p, ∑ b, N y (i, b) (i, b) := by simp [Matrix.trace, Fintype.sum_prod_type]
    rw [this]
    simp_rw [(choi y).trace_out, ite_true]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ hA]
  have hq : ∀ y, 0 ≤ q y := fun y => by
    have h := (choi y).psd.trace_nonneg
    rw [trN] at h
    exact_mod_cast h
  have σpsd : (∑ y, φ y ⊗ₖ N y).PosSemidef :=
    Matrix.posSemidef_sum _ fun y _ => (φpsd y).kronecker (choi y).psd
  have σtr : (∑ y, φ y ⊗ₖ N y).trace = 1 := by
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_kronecker, φtr, trN, one_mul]
    rw [← Complex.ofReal_sum, qsum, Complex.ofReal_one]
  refine le_trans ?_ (test_le_traceDist J_psd.isHermitian σpsd.isHermitian (J_trace.trans σtr.symm) K_psd one_sub_K_psd)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, K_J_trace, Complex.one_re, Finset.mul_sum, Matrix.trace_sum,
    Complex.re_sum]
  have : ∑ y, (K p * (φ y ⊗ₖ N y)).trace.re ≤ ∑ y, q y * betaBound p :=
    Finset.sum_le_sum fun y _ => product_bound hp2 (φpsd y) (φtr y) (choi y) (hq y) (parts y)
  rw [← Finset.sum_mul, qsum, one_mul] at this
  linarith


/-- **Theorem 7, the bound tends to 1** -/
theorem betaBound_tendsto : Filter.Tendsto betaBound Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Filter.Tendsto (fun n : ℕ => Real.sqrt (1 / (n : ℝ))) Filter.atTop (nhds 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at this
    exact this
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have := mul_nonneg (sub_nonneg.2 this) (by positivity : 0 ≤ 1 / Real.sqrt (n : ℝ))
    rw [betaBound]; positivity
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hs : 0 ≤ 1 / Real.sqrt (n : ℝ) := by positivity
    rw [betaBound, Real.sqrt_div zero_le_one, Real.sqrt_one, add_div]
    refine add_le_add le_rfl ?_
    rw [div_le_iff₀ hn0]
    nlinarith

/-- **Theorem 7, Delta = 0**: V_p is a classical-weight layer (measure the weight, apply T_{ck}) -/
def J_classical : ClassicalWeight (fun _ => True) (J p) where
  Y := ZMod p × ZMod p
  fin := inferInstance
  φ ck := ketbra (uvec p ck.1 ck.2)
  N ck := ((1 / (p : ℝ) ^ 2 : ℝ) : ℂ) • ketbra (tvec p ck.1 ck.2)
  q _ := 1 / (p : ℝ) ^ 2
  φ_psd _ := ketbra_psd _
  φ_trace ck := by
    have hp := p_ne (p := p)
    have : ∀ x, uvec p ck.1 ck.2 x * star (uvec p ck.1 ck.2 x) = 1 / (p : ℂ) := fun x => by
      rw [uvec, star_div₀, show star (((Real.sqrt p : ℝ) : ℂ)) = (Real.sqrt p : ℝ) from Complex.conj_ofReal _,
        div_mul_div_comm, sqrt_sq, ← e_neg, ← e_add, add_neg_cancel, e_zero]
    simp only [Matrix.trace, Matrix.diag_apply, ketbra, vecMulVec_apply, Pi.star_apply, this]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; field_simp
  choi ck := by
    have hp := p_ne (p := p)
    refine ⟨(ketbra_psd _).smul (by exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2)), fun i j => ?_⟩
    have one : ∀ y : ZMod p, e y * star (e y) = 1 := fun y => by rw [← e_neg, ← e_add, add_neg_cancel, e_zero]
    simp only [Matrix.smul_apply, ketbra, vecMulVec_apply, Pi.star_apply, tvec, smul_eq_mul, Fintype.sum_prod_type, ZMod.card]
    by_cases h : i = j
    · subst h
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
      have : ∀ s : ZMod p, e (ck.2 * i + ck.1 * s) / (p : ℂ) * star (e (ck.2 * i + ck.1 * s) / (p : ℂ)) = 1 / (p : ℂ) ^ 2 :=
        fun s => by rw [star_div₀, show star ((p : ℂ)) = p by simp, div_mul_div_comm, one, sq]
      simp only [ite_true, this]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; push_cast; field_simp
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases hb : b = i
      · subst hb; simp [h]
      · simp [hb]
  q_sum := by
    have hp := (p_pos (p := p)).ne'
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]; push_cast; field_simp
  povm := by
    have hp := p_ne (p := p)
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, ketbra, vecMulVec_apply, Pi.star_apply, uvec, smul_eq_mul, ZMod.card]
    have term : ∀ ck : ZMod p × ZMod p, ((1 / (p : ℝ) ^ 2 : ℝ) : ℂ) * (e (-(ck.2 * x + ck.1 * x ^ 2)) / (Real.sqrt p : ℝ) *
        star (e (-(ck.2 * y + ck.1 * y ^ 2)) / ((Real.sqrt p : ℝ) : ℂ)))
        = 1 / (p : ℂ) ^ 3 * (e ((y ^ 2 - x ^ 2) * ck.1) * e ((y - x) * ck.2)) := fun ck => by
      have e1 : e ((y ^ 2 - x ^ 2) * ck.1) * e ((y - x) * ck.2)
          = e (-(ck.2 * x + ck.1 * x ^ 2)) * star (e (-(ck.2 * y + ck.1 * y ^ 2))) := by
        rw [← e_neg, ← e_add, ← e_add]; congr 1; ring
      rw [e1, star_div₀, show star (((Real.sqrt p : ℝ) : ℂ)) = (Real.sqrt p : ℝ) from Complex.conj_ofReal _,
        div_mul_div_comm, sqrt_sq]
      push_cast; field_simp
    simp_rw [term]
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, sum_e, sum_e]
    by_cases h : x = y
    · subst h; simp; field_simp
    · have : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm h)
      simp [this, h]
  parts _ := trivial
  eq := by
    rw [J]
    exact Finset.sum_congr rfl fun ck _ => (Matrix.kronecker_smul _ _ _).symm

/-- V_p is covariant for every weight matrix ρ (linear extension of `J_cov`) -/
theorem J_cov_weight (ρ : Matrix (ZMod p) (ZMod p) ℂ) :
    Cov (fun u v => ∑ x, ∑ x', ρ x x' * J p (x, u) (x', v)) := by
  refine cov_of_entries (fun i a b hab => ?_) (fun i j a hij => ?_)
  · exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun x' _ => by
      exact (congrArg (ρ x x' * ·) ((J_cov (p := p) x x').same_input (i := i) hab)).trans (mul_zero _)
  · exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun x' _ => by
      exact (congrArg (ρ x x' * ·) ((J_cov (p := p) x x').same_output (a := a) hij)).trans (mul_zero _)
end Unbiased

/-! ### Theorem 8: the new step, symmetry survives a measurement of the other uses -/

/-- ω is the Choi state of a device on (other systems R) @ (one use A' @ B). If the device is symmetric at this use,
then the state of this use stays covariant after any operator E is applied to the other systems and they are traced out -/
theorem conditioned_cov {R : Type*} [Fintype R] (ω : Matrix (R × (A × B)) (R × (A × B)) ℂ)
    (sym : ∀ r r', Cov (fun u v => ω (r, u) (r', v))) (E : Matrix R R ℂ) :
    Cov (fun u v => ∑ r, ∑ r', E r' r * ω (r, u) (r', v)) := by
  refine cov_of_entries (fun i a b hab => ?_) (fun i j a hij => ?_)
  · exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun x' _ => by
      exact (congrArg (E x' x * ·) ((sym x x').same_input (i := i) hab)).trans (mul_zero _)
  · exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun x' _ => by
      exact (congrArg (E x' x * ·) ((sym x x').same_output (a := a) hij)).trans (mul_zero _)

/-! ### Theorem 6: the small layer, qubit weight, 2 -> 3 -/
section Small

abbrev AB₆ := Fin 2 × Fin 3

/-- weight vector of outcome y (complex conjugated) -/
def mvec (y : Fin 4) : Fin 2 → ℂ := ![1 / Real.sqrt 2, star (Complex.I ^ (y : ℕ)) / Real.sqrt 2]

/-- normalized Choi vector of T_y : |0> -> (i^y |0> + i^-y |1>)/sqrt 2, |1> -> |2> -/
def t6 (y : Fin 4) : AB₆ → ℂ := fun u =>
  !![Complex.I ^ (y : ℕ) / 2, star (Complex.I ^ (y : ℕ)) / 2, 0; 0, 0, 1 / Real.sqrt 2] u.1 u.2

def J₆ : Matrix (Fin 2 × AB₆) (Fin 2 × AB₆) ℂ := ∑ y : Fin 4, (1 / 4 : ℂ) • (ketbra (mvec y) ⊗ₖ ketbra (t6 y))

/-- the witness |1u><0w| + |0v><1w| + h.c. with u = (0,0), v = (0,1), w = (1,2) -/
def W₆ : Matrix (Fin 2 × AB₆) (Fin 2 × AB₆) ℂ := fun x y =>
  if (x, y) = ((1, 0, 0), (0, 1, 2)) ∨ (x, y) = ((0, 1, 2), (1, 0, 0)) ∨
     (x, y) = ((0, 0, 1), (1, 1, 2)) ∨ (x, y) = ((1, 1, 2), (0, 0, 1)) then 1 else 0

theorem W₆_trace (X : Matrix (Fin 2 × AB₆) (Fin 2 × AB₆) ℂ) : (W₆ * X).trace =
    X (0, 1, 2) (1, 0, 0) + X (1, 0, 0) (0, 1, 2) + X (1, 1, 2) (0, 0, 1) + X (0, 0, 1) (1, 1, 2) := by
  simp [Matrix.trace, Matrix.mul_apply, W₆, Fintype.sum_prod_type, Fin.sum_univ_succ]
  ring

theorem W₆_herm : W₆ᴴ = W₆ := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
    simp [Matrix.conjTranspose_apply, W₆]

theorem W₆_cube : W₆ * W₆ * W₆ = W₆ := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
    simp [Matrix.mul_apply, W₆, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- for a Hermitian W with W³ = W, (1 ± W)/2 is a test -/
theorem half_psd {n : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℂ} (h : Wᴴ = W) (h3 : W * W * W = W) :
    ((1 / 2 : ℂ) • (1 + W)).PosSemidef := by
  have e : (1 / 2 : ℂ) • (1 + W) = (1 / 4 : ℂ) • ((1 + W)ᴴ * (1 + W)) + (1 / 4 : ℂ) • ((1 - W * W)ᴴ * (1 - W * W)) := by
    have h4 : W * W * (W * W) = W * W := by rw [← Matrix.mul_assoc, h3]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul, h,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h4]
    module
  have q : (0 : ℂ) ≤ 1 / 4 := Complex.le_def.2 ⟨by norm_num, by norm_num⟩
  rw [e]
  exact ((Matrix.posSemidef_conjTranspose_mul_self _).smul q).add ((Matrix.posSemidef_conjTranspose_mul_self _).smul q)

theorem exists_phase (w : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ z * w = ‖w‖ := by
  by_cases h0 : w = 0
  · exact ⟨1, by simp, by simp [h0]⟩
  · refine ⟨star w / ‖w‖, ?_, ?_⟩
    · simp [h0]
    · have : (‖w‖ : ℂ) ≠ 0 := by simpa using h0
      have e := Complex.normSq_eq_conj_mul_self (z := w)
      rw [Complex.normSq_eq_norm_sq] at e
      rw [div_mul_eq_mul_div, div_eq_iff this, ← starRingEnd_apply, ← e]; push_cast; ring

/-- an off-diagonal entry of a qubit state has modulus at most 1/2 -/
theorem offdiag_le {φ : Matrix (Fin 2) (Fin 2) ℂ} (h : φ.PosSemidef) (tr : φ.trace = 1) : ‖φ 0 1‖ ≤ 1 / 2 := by
  obtain ⟨z, hz, hz'⟩ := exists_phase (φ 0 1)
  have p := (Complex.le_def.1 (ev_nonneg ![star z, -1] h)).1
  have c : φ 1 0 = star (φ 0 1) := (h.isHermitian.apply 1 0).symm
  have zz : z * star z = 1 := by
    have := Complex.mul_conj z
    rw [Complex.normSq_eq_norm_sq, hz] at this; simpa using this
  have hz2 : star z * star (φ 0 1) = ‖φ 0 1‖ := by
    have := congrArg star hz'; rw [star_mul, mul_comm] at this; simpa using this
  have val : ev ![star z, -1] φ = φ 0 0 + φ 1 1 - 2 * ‖φ 0 1‖ := by
    simp only [ev, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, c,
      star_star, star_neg, star_one]
    linear_combination (φ 0 0) * zz - hz' - hz2
  have t : φ 0 0 + φ 1 1 = 1 := by simpa [Matrix.trace, Fin.sum_univ_two] using tr
  rw [val, t] at p
  simp at p
  linarith

/-- the two coherences of a covariant part are together at most q/2 -/
theorem coherence_le {N : Matrix AB₆ AB₆ ℂ} {q : ℝ} (hN : IsChoi N q) (hc : Cov N) :
    ‖N (0, 0) (1, 2)‖ + ‖N (0, 1) (1, 2)‖ ≤ q / 2 := by
  obtain ⟨z, hz, h1⟩ := exists_phase (N (0, 0) (1, 2))
  obtain ⟨w, hw, h2⟩ := exists_phase (N (0, 1) (1, 2))
  have unit : ∀ z : ℂ, ‖z‖ = 1 → z * star z = 1 := fun z hz => by
    have := Complex.mul_conj z
    rw [Complex.normSq_eq_norm_sq, hz] at this; simpa using this
  have h1' : star z * N (1, 2) (0, 0) = ‖N (0, 0) (1, 2)‖ := by
    rw [← hN.psd.isHermitian.apply (1, 2) (0, 0)]
    have := congrArg star h1; rw [star_mul, mul_comm] at this; simpa using this
  have h2' : star w * N (1, 2) (0, 1) = ‖N (0, 1) (1, 2)‖ := by
    rw [← hN.psd.isHermitian.apply (1, 2) (0, 1)]
    have := congrArg star h2; rw [star_mul, mul_comm] at this; simpa using this
  have z1 : N (0, 0) (0, 1) = 0 := hc.same_input (by decide)
  have z2 : N (0, 1) (0, 0) = 0 := hc.same_input (by decide)
  set v : AB₆ → ℂ := fun u => !![star z, star w, 0; 0, 0, -1] u.1 u.2 with hv
  have val : ev v N = N (0, 0) (0, 0) + N (0, 1) (0, 1) + N (1, 2) (1, 2)
      - 2 * ‖N (0, 0) (1, 2)‖ - 2 * ‖N (0, 1) (1, 2)‖ := by
    simp only [ev, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Pi.star_apply, hv]
    simp [z1, z2]
    simp only [← starRingEnd_apply] at *
    linear_combination (N (0, 0) (0, 0)) * unit z hz + (N (0, 1) (0, 1)) * unit w hw - h1 - h1' - h2 - h2'
  have p := (Complex.le_def.1 (ev_nonneg v hN.psd)).1
  rw [val] at p
  simp at p
  have diag : ∀ u, 0 ≤ (N u u).re := fun u => (Complex.le_def.1 (hN.psd.diag_nonneg (i := u))).1
  have r0 := congrArg Complex.re (hN.trace_out 0 0)
  have r1 := congrArg Complex.re (hN.trace_out 1 1)
  simp [Fin.sum_univ_three] at r0 r1
  have := diag (0, 2); have := diag (1, 0); have := diag (1, 1)
  linarith

theorem W₆_product {φ : Matrix (Fin 2) (Fin 2) ℂ} (hφ : φ.PosSemidef) (tr : φ.trace = 1)
    {N : Matrix AB₆ AB₆ ℂ} {q : ℝ} (hN : IsChoi N q) (hc : Cov N) : (W₆ * (φ ⊗ₖ N)).trace.re ≤ q / 2 := by
  have o := offdiag_le hφ tr
  have c := coherence_le hN hc
  have o' : ‖φ 1 0‖ = ‖φ 0 1‖ := by rw [← hφ.isHermitian.apply 1 0, norm_star]
  have c1 : ‖N (1, 2) (0, 0)‖ = ‖N (0, 0) (1, 2)‖ := by rw [← hN.psd.isHermitian.apply (1, 2) (0, 0), norm_star]
  have c2 : ‖N (1, 2) (0, 1)‖ = ‖N (0, 1) (1, 2)‖ := by rw [← hN.psd.isHermitian.apply (1, 2) (0, 1), norm_star]
  rw [W₆_trace]
  simp only [kroneckerMap_apply]
  refine (Complex.re_le_norm _).trans ?_
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, o', c1, c2]
  nlinarith [norm_nonneg (N (0, 0) (1, 2)), norm_nonneg (N (0, 1) (1, 2)), norm_nonneg (φ 0 1)]

theorem J₆_psd : J₆.PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ => ((ketbra_psd _).kronecker (ketbra_psd _)).smul
    (Complex.le_def.2 ⟨by norm_num, by norm_num⟩)

theorem sqrt2_mul : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℝ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp

theorem inv_sqrt2_mul : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, sqrt2_mul]; norm_num

theorem J₆_apply (x x' : Fin 2) (u v : AB₆) : J₆ (x, u) (x', v)
    = ∑ y : Fin 4, 1 / 4 * ((mvec y x * star (mvec y x')) * (t6 y u * star (t6 y v))) := by
  simp only [J₆, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, ketbra, vecMulVec_apply, Pi.star_apply, smul_eq_mul]

theorem inv_sqrt2_sq : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2 = 1 / 2 := by rw [sq, inv_sqrt2_mul]
theorem inv_sqrt2_cube : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 3 = 1 / 2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [pow_succ, inv_sqrt2_sq]
theorem inv_sqrt2_four : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 4 = 1 / 4 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, inv_sqrt2_sq]; norm_num
theorem I_cube : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
theorem I_four : Complex.I ^ 4 = 1 := Complex.I_pow_four

theorem J₆_trace : J₆.trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, J₆_apply,
    Fin.sum_univ_four]
  simp [mvec, t6, Complex.conj_ofReal, I_cube]
  ring_nf
  simp only [inv_sqrt2_sq, inv_sqrt2_four, Complex.I_sq, I_four]
  norm_num

theorem J₆_witness : (W₆ * J₆).trace = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  rw [W₆_trace]
  simp only [J₆_apply, Fin.sum_univ_four]
  simp [mvec, t6, Complex.conj_ofReal, I_cube]
  ring_nf
  simp only [inv_sqrt2_sq, inv_sqrt2_cube, Complex.I_sq, I_four]
  ring_nf

/-- **Theorem 6, covariance** for every weight -/
theorem J₆_cov (x x' : Fin 2) : Cov (fun u v => J₆ (x, u) (x', v)) := by
  refine cov_of_entries (fun i a b hab => ?_) (fun i j a hij => ?_)
  · simp only [J₆_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      first
        | exact absurd rfl hab
        | (fin_cases x <;> fin_cases x' <;> simp [mvec, t6, Complex.conj_ofReal, I_cube] <;> ring_nf <;>
             simp [Complex.I_sq, I_four] <;> ring)
  · simp only [J₆_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> fin_cases a <;>
      first
        | exact absurd rfl hij
        | simp [t6]

/-- **Theorem 6, lower bound**: (sqrt 2 - 1)/4 -/
theorem separation₆ {σ : Matrix (Fin 2 × AB₆) (Fin 2 × AB₆) ℂ} (hσ : ClassicalWeight Cov σ) :
    (Real.sqrt 2 - 1) / 4 ≤ traceDist J₆ σ := by
  obtain ⟨Y, _, φ, N, q, φpsd, φtr, choi, qsum, _, parts, rfl⟩ := hσ
  have trN : ∀ y, (N y).trace = (q y : ℂ) := fun y => by
    have : (N y).trace = ∑ i : Fin 2, ∑ b, N y (i, b) (i, b) := by simp [Matrix.trace, Fintype.sum_prod_type]
    rw [this]
    simp_rw [(choi y).trace_out, ite_true]
    simp
    ring
  have σpsd : (∑ y, φ y ⊗ₖ N y).PosSemidef :=
    Matrix.posSemidef_sum _ fun y _ => (φpsd y).kronecker (choi y).psd
  have σtr : (∑ y, φ y ⊗ₖ N y).trace = 1 := by
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_kronecker, φtr, trN, one_mul]
    rw [← Complex.ofReal_sum, qsum, Complex.ofReal_one]
  have h1 : 1 - (1 / 2 : ℂ) • (1 + W₆) = (1 / 2 : ℂ) • (1 + -W₆) := by module
  have test2 : (1 - (1 / 2 : ℂ) • (1 + W₆)).PosSemidef := by
    rw [h1]
    exact half_psd (by rw [Matrix.conjTranspose_neg, W₆_herm]) (by simp [W₆_cube])
  refine le_trans ?_ (test_le_traceDist J₆_psd.isHermitian σpsd.isHermitian (J₆_trace.trans σtr.symm)
    (half_psd W₆_herm W₆_cube) test2)
  have b : (W₆ * ∑ y, φ y ⊗ₖ N y).trace.re ≤ 1 / 2 := by
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    calc ∑ y, (W₆ * (φ y ⊗ₖ N y)).trace.re ≤ ∑ y, q y / 2 :=
          Finset.sum_le_sum fun y _ => W₆_product (φpsd y) (φtr y) (choi y) (parts y)
      _ = 1 / 2 := by rw [← Finset.sum_div, qsum]
  have e1 : ((1 / 2 : ℂ) • (1 + W₆) * (J₆ - ∑ y, φ y ⊗ₖ N y)).trace
      = (1 / 2 : ℂ) * ((W₆ * J₆).trace - (W₆ * ∑ y, φ y ⊗ₖ N y).trace) := by
    rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_sub, J₆_trace, σtr,
      Matrix.mul_sub, Matrix.trace_sub, smul_eq_mul]
    ring
  have s2 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num), one_mul, Real.mul_self_sqrt (by norm_num)]
  rw [e1, J₆_witness, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.sub_re,
    Complex.ofReal_re, s2]
  linarith

/-- **Theorem 6, Delta = 0**: the small layer is a classical-weight layer -/
def J₆_classical : ClassicalWeight (fun _ => True) J₆ where
  Y := Fin 4
  fin := inferInstance
  φ y := ketbra (mvec y)
  N y := (1 / 4 : ℂ) • ketbra (t6 y)
  q _ := 1 / 4
  φ_psd _ := ketbra_psd _
  φ_trace y := by
    simp only [Matrix.trace, Matrix.diag_apply, ketbra, vecMulVec_apply, Pi.star_apply, Fin.sum_univ_two]
    fin_cases y <;> simp [mvec, Complex.conj_ofReal, I_cube] <;> ring_nf <;>
      simp only [inv_sqrt2_sq, Complex.I_sq] <;> norm_num
  choi y := by
    refine ⟨(ketbra_psd _).smul (Complex.le_def.2 ⟨by norm_num, by norm_num⟩), fun i j => ?_⟩
    simp only [Matrix.smul_apply, ketbra, vecMulVec_apply, Pi.star_apply, Fin.sum_univ_three, smul_eq_mul]
    fin_cases y <;> fin_cases i <;> fin_cases j <;> simp [t6, Complex.conj_ofReal, I_cube] <;> ring_nf <;>
      (try simp only [inv_sqrt2_sq, Complex.I_sq]) <;> norm_num
  q_sum := by simp
  povm := by
    ext x x'
    simp only [Matrix.sum_apply, Matrix.smul_apply, ketbra, vecMulVec_apply, Pi.star_apply, Fin.sum_univ_four, smul_eq_mul]
    fin_cases x <;> fin_cases x' <;> simp [mvec, Complex.conj_ofReal, I_cube] <;> ring_nf <;>
      (try simp only [inv_sqrt2_sq, Complex.I_sq]) <;> norm_num
  parts _ := trivial
  eq := by
    rw [J₆]
    exact Finset.sum_congr rfl fun y _ => (Matrix.kronecker_smul _ _ _).symm

end Small

/-! ### Theorem 1: the matrix of the optimal average -/
section Average
variable {a b : ℕ}

/-- all-ones matrix minus the identity -/
def off (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun i j => if i = j then 0 else 1

/-- the entrywise multiplier M_l: populations 1, coherences l, forbidden entries 0 -/
def mult (a b : ℕ) (l : ℝ) : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ := 1 + (l : ℂ) • (off a ⊗ₖ off b)

/-- M_l is the multiplier described in the note -/
theorem mult_entry (l : ℝ) (i j : Fin a) (x y : Fin b) : mult a b l (i, x) (j, y) =
    if i = j ∧ x = y then 1 else if i ≠ j ∧ x ≠ y then (l : ℂ) else 0 := by
  by_cases h1 : i = j <;> by_cases h2 : x = y <;>
    simp [mult, off, Matrix.add_apply, Matrix.one_apply, kroneckerMap_apply, h1, h2]

/-- the all-ones matrix is positive, and so is n - (all ones) -/
theorem ones_psd (n : ℕ) : (1 + off n).PosSemidef := by
  have : 1 + off n = ketbra (fun _ : Fin n => (1 : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [off, ketbra, vecMulVec_apply, Matrix.one_apply, h]
  rw [this]; exact ketbra_psd _

theorem ones_sq (n : ℕ) : (1 + off n) * (1 + off n) = (n : ℂ) • (1 + off n) := by
  have : ∀ i j, (1 + off n) i j = 1 := fun i j => by by_cases h : i = j <;> simp [off, Matrix.one_apply, h]
  ext i j; rw [Matrix.mul_apply, Matrix.smul_apply]; simp [this]

theorem compl_psd {n : ℕ} (hn : 0 < n) : (((n : ℂ) - 1) • (1 : Matrix (Fin n) (Fin n) ℂ) - off n).PosSemidef := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set X := ((n : ℂ) - 1) • (1 : Matrix (Fin n) (Fin n) ℂ) - off n with hX
  have e : X = (n : ℂ) • 1 - (1 + off n) := by rw [hX]; module
  have herm : Xᴴ = X := by
    rw [e, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, (ones_psd n).isHermitian.eq]; simp
  have sq : Xᴴ * X = (n : ℂ) • X := by
    rw [herm, e, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, ones_sq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    module
  have : X = (1 / (n : ℂ)) • (Xᴴ * X) := by rw [sq, smul_smul]; field_simp; simp
  rw [this]
  refine (Matrix.posSemidef_conjTranspose_mul_self _).smul ?_
  rw [show (1 / (n : ℂ)) = ((1 / (n : ℝ) : ℝ) : ℂ) by push_cast; rfl]
  exact Complex.zero_le_real.2 (by positivity)

/-- **Theorem 1, criterion**: for 0 ≤ l the multiplier is positive iff l (a - 1) ≤ 1 and l (b - 1) ≤ 1 -/
theorem mult_psd_iff (ha : 2 ≤ a) (hb : 2 ≤ b) {l : ℝ} (hl : 0 ≤ l) :
    (mult a b l).PosSemidef ↔ l * (a - 1) ≤ 1 ∧ l * (b - 1) ≤ 1 := by
  have a0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have a1 : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have b1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  constructor
  · intro h
    have key : ∀ (v : Fin a × Fin b → ℂ) (m : ℝ), mult a b l *ᵥ v = (m : ℂ) • v → (∃ u, v u ≠ 0) → 0 ≤ m := by
      rintro v m hv ⟨u, hu⟩
      have p := ev_nonneg v h
      have n0 : (0 : ℝ) < ∑ u, ‖v u‖ ^ 2 :=
        Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨u, Finset.mem_univ u, by positivity⟩
      have e : ev v (mult a b l) = ((m * ∑ u, ‖v u‖ ^ 2 : ℝ) : ℂ) := by
        rw [ev, hv, dotProduct_smul, dotProduct, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Pi.star_apply, ← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [e] at p
      have : 0 ≤ m * ∑ u, ‖v u‖ ^ 2 := by exact_mod_cast p
      exact nonneg_of_mul_nonneg_left this n0
    have s1 : ∀ (n : ℕ) (i : Fin n), ∑ j, off n i j = (n : ℂ) - 1 := fun n i => by
      have : ∀ j, off n i j = 1 - if i = j then 1 else 0 := fun j => by by_cases h : i = j <;> simp [off, h]
      simp_rw [this, Finset.sum_sub_distrib]; simp
    have s2 : ∀ (n : ℕ) (x y i : Fin n), x ≠ y →
        ∑ j, off n i j * ((if j = x then 1 else 0) - if j = y then 1 else 0) = -((if i = x then 1 else 0) - if i = y then 1 else 0) :=
      fun n x y i hxy => by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, off]
        by_cases h1 : i = x <;> by_cases h2 : i = y <;> simp_all
    constructor
    · have x : Fin b := ⟨0, by omega⟩
      have hxy : (⟨0, by omega⟩ : Fin b) ≠ ⟨1, by omega⟩ := by simp
      have := key (fun u => (if u.2 = ⟨0, by omega⟩ then 1 else 0) - if u.2 = ⟨1, by omega⟩ then 1 else 0) (1 - l * (a - 1))
        (by
          ext ⟨i, y⟩
          rw [mult, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
          simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, smul_eq_mul]
          simp_rw [mul_assoc, ← Finset.mul_sum, s2 b _ _ y hxy, ← Finset.sum_mul, s1]
          push_cast; ring)
        ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩
      linarith
    · have hxy : (⟨0, by omega⟩ : Fin a) ≠ ⟨1, by omega⟩ := by simp
      have := key (fun u => (if u.1 = ⟨0, by omega⟩ then 1 else 0) - if u.1 = ⟨1, by omega⟩ then 1 else 0) (1 - l * (b - 1))
        (by
          ext ⟨i, y⟩
          rw [mult, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
          simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, smul_eq_mul]
          have r : ∀ (j : Fin a) (z : Fin b), off a i j * off b y z *
              ((if j = ⟨0, by omega⟩ then 1 else 0) - if j = ⟨1, by omega⟩ then 1 else 0)
              = off a i j * ((if j = ⟨0, by omega⟩ then 1 else 0) - if j = ⟨1, by omega⟩ then 1 else 0) * off b y z :=
            fun j z => by ring
          simp_rw [r, ← Finset.mul_sum, s1, ← Finset.sum_mul, s2 a _ _ i hxy]
          push_cast; ring)
        ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩
      linarith
  · rintro ⟨h1, h2⟩
    have e : mult a b l
        = (((1 + l * (a - 1) * (b - 1)) / (a * b) : ℝ) : ℂ) • ((1 + off a) ⊗ₖ (1 + off b))
        + (((1 - l * (a - 1)) / (a * b) : ℝ) : ℂ) • ((1 + off a) ⊗ₖ (((b : ℂ) - 1) • 1 - off b))
        + (((1 - l * (b - 1)) / (a * b) : ℝ) : ℂ) • ((((a : ℂ) - 1) • 1 - off a) ⊗ₖ (1 + off b))
        + (((1 + l) / (a * b) : ℝ) : ℂ) • ((((a : ℂ) - 1) • 1 - off a) ⊗ₖ (((b : ℂ) - 1) • 1 - off b)) := by
      have a' : (a : ℂ) ≠ 0 := by exact_mod_cast a0.ne'
      have b' : (b : ℂ) ≠ 0 := by exact_mod_cast b0.ne'
      ext ⟨i, x⟩ ⟨j, y⟩
      by_cases h1 : i = j <;> by_cases h2 : x = y <;>
        simp [mult, off, Matrix.one_apply, kroneckerMap_apply, h1, h2] <;> field_simp <;> ring
    have nn : ∀ r : ℝ, 0 ≤ r → (0 : ℂ) ≤ (r : ℂ) := fun r hr => Complex.zero_le_real.2 hr
    have la : 0 ≤ l * (a - 1) * (b - 1) := mul_nonneg (mul_nonneg hl (by linarith)) (by linarith)
    rw [e]
    exact ((((ones_psd a).kronecker (ones_psd b)).smul (nn _ (by positivity))).add
      (((ones_psd a).kronecker (compl_psd (by omega))).smul (nn _ (div_nonneg (by linarith) (by positivity))))).add
      (((compl_psd (by omega)).kronecker (ones_psd b)).smul (nn _ (div_nonneg (by linarith) (by positivity)))) |>.add
      (((compl_psd (by omega)).kronecker (compl_psd (by omega))).smul (nn _ (by positivity)))
end Average

/-! ### Proposition 10: covariant networks with a diagonal readout are classical -/

/-- a linear map f that commutes with dephasing, read by a diagonal observable, only sees the diagonal of its input -/
theorem diagonal_readout {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (f : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (cov : ∀ X, f (diagonal fun i => X i i) = diagonal fun i => f X i i) (o : n → ℂ) (X : Matrix m m ℂ) :
    (diagonal o * f X).trace = (diagonal o * f (diagonal fun i => X i i)).trace := by
  rw [cov]; simp [Matrix.trace, Matrix.diagonal_mul]

/-! ### The definitions are not empty -/

/-- there is a classical-weight layer with covariant parts (the fully depolarizing one), so the lower bounds
`separation` and `separation₆` are not statements about the empty set -/
def depolarizing [Nonempty P] [Nonempty A] [Nonempty B] : ClassicalWeight (P := P) (A := A) (B := B) Cov
    ((((1 / Fintype.card P : ℝ) : ℂ) • (1 : Matrix P P ℂ)) ⊗ₖ
      (((1 / (Fintype.card A * Fintype.card B) : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ))) where
  Y := Unit
  fin := inferInstance
  φ _ := ((1 / Fintype.card P : ℝ) : ℂ) • 1
  N _ := ((1 / (Fintype.card A * Fintype.card B) : ℝ) : ℂ) • 1
  q _ := 1
  φ_psd _ := Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by positivity))
  φ_trace _ := by
    have : (Fintype.card P : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]; push_cast; field_simp
  choi _ := by
    refine ⟨Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by positivity)), fun i j => ?_⟩
    have h1 : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have h2 : (Fintype.card B : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    by_cases h : i = j
    · simp [h]
    · simp [h, Matrix.one_apply]
  q_sum := by simp
  povm := by simp
  parts _ := cov_of_entries (fun i a b h => by simp [Matrix.one_apply, h]) (fun i j a h => by simp [Matrix.one_apply, h])
  eq := by simp

/-! ### Axioms behind the main statements: only the three standard axioms of Lean -/
#print axioms separation
#print axioms J_classical
#print axioms J_cov_weight
#print axioms betaBound_tendsto
#print axioms separation₆
#print axioms J₆_classical
#print axioms J₆_cov
#print axioms mult_psd_iff
#print axioms conditioned_cov
#print axioms diagonal_readout
#print axioms depolarizing

end Qcat
