/-
Created on Friday Sep 18, 2026

Corollary 10 of the paper with the finite-use bound: every device that is symmetric at every use has average error
at least 1 - betaBound p - (1 - 1/p)/sqrt n on the layers V_p.
Proof: measure each use in the orthonormal vectors t_ck (and their complement) and test the weight with u_ck, instead of
inverting a general measurement. The movement of the weight is controlled as in the sharing theorem, with the constant
sqrt((d - 1)/d) of a rank-one projector against a traceless matrix.
-/
import QcatSharing

open Matrix Finset
open scoped ComplexOrder Kronecker BigOperators

noncomputable section
namespace Qcat

/-! ### A rank-one projector against a traceless matrix -/
section Rank
variable {n : Type} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false

theorem trace_sq_nonneg {Y : Matrix n n ℂ} (h : Y.IsHermitian) : 0 ≤ (Y * Y).trace.re := by
  have : (Yᴴ * Y).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Y
  rw [h.eq] at this
  exact trace_re_nonneg this

theorem ketbra_herm (v : n → ℂ) : (ketbra v).IsHermitian := (ketbra_psd v).isHermitian

/-- ketbra v is a projector of trace 1 when v is a unit vector -/
theorem ketbra_sq {v : n → ℂ} (hv : star v ⬝ᵥ v = 1) : ketbra v * ketbra v = ketbra v := by
  rw [ketbra, Matrix.vecMulVec_mul_vecMulVec, hv, one_smul]

theorem ketbra_trace {v : n → ℂ} (hv : star v ⬝ᵥ v = 1) : (ketbra v).trace = 1 := by
  rw [ketbra, Matrix.trace_vecMulVec, dotProduct_comm, hv]

/-- <v|X|v> ≤ sqrt((d - 1)/d) |X|_2 for a unit vector v and a traceless Hermitian X, in the linearized form
a (mu s + |X|_2^2/(mu s))/2, a = sqrt((d - 1)/d) -/
theorem ketbra_traceless {v : n → ℂ} (hv : star v ⬝ᵥ v = 1) {X : Matrix n n ℂ} (hX : X.IsHermitian) (h0 : X.trace = 0)
    {μ s : ℝ} (hμ : 0 < μ) (hs : 0 < s) :
    (ketbra v * X).trace.re ≤ Real.sqrt (1 - 1 / Fintype.card n) * (μ * s + (X * X).trace.re / (μ * s)) / 2 := by
  have : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : star v ⬝ᵥ v = 0 := by simp [dotProduct]
    rw [this] at hv; exact zero_ne_one hv
  have d1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 Fintype.card_ne_zero
  set d : ℝ := (Fintype.card n : ℝ) with hd
  have d0 : 0 < d := by linarith
  have dC : ((Fintype.card n : ℕ) : ℂ) = ((d : ℝ) : ℂ) := by rw [hd, Complex.ofReal_natCast]
  set A : Matrix n n ℂ := ketbra v - ((1 / d : ℝ) : ℂ) • 1 with hA
  have Ah : A.IsHermitian := (ketbra_herm v).sub (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; congr 1)
  -- Tr A² = 1 - 1/d
  have AA : (A * A).trace.re = 1 - 1 / d := by
    have e : (A * A).trace = (ketbra v * ketbra v).trace - ((2 / d : ℝ) : ℂ) * (ketbra v).trace
        + (((1 / d) ^ 2 : ℝ) : ℂ) * (1 : Matrix n n ℂ).trace := by
      simp only [hA, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        Matrix.trace_sub, Matrix.trace_smul, smul_smul, smul_eq_mul]
      push_cast; ring
    rw [e, ketbra_sq hv, ketbra_trace hv, Matrix.trace_one, dC]
    have k : (1 : ℂ) - ((2 / d : ℝ) : ℂ) * 1 + (((1 / d) ^ 2 : ℝ) : ℂ) * ((d : ℝ) : ℂ) = ((1 - 2 / d + (1 / d) ^ 2 * d : ℝ) : ℂ) := by
      push_cast; ring
    rw [k, Complex.ofReal_re]; field_simp; ring
  -- the test sees only the traceless part
  have AX : (ketbra v * X).trace = (A * X).trace := by
    rw [hA, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, h0, smul_zero, sub_zero]
  rw [AX]
  set a : ℝ := Real.sqrt (1 - 1 / d) with ha
  have a2 : a * a = 1 - 1 / d := Real.mul_self_sqrt (by
    have : 1 / d ≤ 1 := by rw [div_le_one d0]; exact d1
    linarith)
  set x : ℝ := (X * X).trace.re with hx
  set b : ℝ := (A * X).trace.re with hb
  have XA : (X * A).trace = (A * X).trace := Matrix.trace_mul_comm _ _
  -- Cauchy-Schwarz from 0 ≤ Tr (A - τ X)²
  have quad : ∀ τ : ℝ, 2 * τ * b ≤ (1 - 1 / d) + τ ^ 2 * x := fun τ => by
    have Yh : (A - (τ : ℂ) • X).IsHermitian := Ah.sub (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hX.eq]; congr 1)
    have h := trace_sq_nonneg Yh
    have e : ((A - (τ : ℂ) • X) * (A - (τ : ℂ) • X)).trace
        = (A * A).trace - ((2 * τ : ℝ) : ℂ) * (A * X).trace + ((τ ^ 2 : ℝ) : ℂ) * (X * X).trace := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        smul_smul, smul_eq_mul, XA]
      push_cast; ring
    rw [e] at h
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, AA] at h
    linarith
  have x0 : 0 ≤ x := trace_sq_nonneg hX
  rcases (Real.sqrt_nonneg (1 - 1 / d)).eq_or_lt with ha0 | ha0
  · -- d = 1: then b ≤ 0
    have a00 : a = 0 := ha0.symm
    have one : 1 - 1 / d = 0 := by rw [← a2, a00, mul_zero]
    have : b ≤ 0 := by
      by_contra hb0
      push_neg at hb0
      rcases x0.eq_or_lt with hx0 | hx0
      · have := quad 1; rw [one, ← hx0] at this; linarith
      · have h := quad (b / x)
        rw [one] at h
        have e : 2 * (b / x) * b = 2 * (b * b / x) := by ring
        have e2 : (b / x) ^ 2 * x = b * b / x := by field_simp
        rw [e, e2] at h
        have : 0 < b * b / x := by positivity
        linarith
    rw [a00, zero_mul, zero_div]; exact this
  · -- τ = a/(μ s)
    have ms : 0 < μ * s := mul_pos hμ hs
    set m := μ * s with hm
    have h := quad (a / m)
    rw [← a2] at h
    have e : 2 * (a / m) * b = (a * (2 * b)) / m := by ring
    have e2 : a * a + (a / m) ^ 2 * x = (a * (a * m + a * x / m)) / m := by field_simp
    rw [e, e2] at h
    have key : a * (2 * b) ≤ a * (a * m + a * x / m) := by
      have := mul_le_mul_of_nonneg_right h ms.le
      rwa [div_mul_cancel₀ _ ms.ne', div_mul_cancel₀ _ ms.ne'] at this
    have := le_of_mul_le_mul_left key ha0
    calc b ≤ (a * m + a * x / m) / 2 := by linarith
      _ = a * (m + x / m) / 2 := by ring
end Rank

/-! ### Tests on the weight that are adapted to the measurement -/
section Test
variable {P A B Y : Type} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype Y] {S : Submodule ℂ (Matrix (A × B) (A × B) ℂ)}

/-- the trace of G @ E against W, through the operator left on the weight -/
theorem kron_left (G : Matrix P P ℂ) (E : Matrix (A × B) (A × B) ℂ) (W : Matrix (P × (A × B)) (P × (A × B)) ℂ) :
    ((G ⊗ₖ E) * W).trace = (G * left E W).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, left, slice, Fintype.sum_prod_type (f := fun x : P × (A × B) => _),
    kroneckerMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

/-- the test passes a rank-one projector or nothing: G y is ketbra of a unit vector, or 0 -/
def Rank1 (G : Matrix P P ℂ) : Prop := G = 0 ∨ ∃ v : P → ℂ, star v ⬝ᵥ v = 1 ∧ G = ketbra v

theorem Rank1.bound {G : Matrix P P ℂ} (hG : Rank1 G) {X : Matrix P P ℂ} (hX : X.IsHermitian) (h0 : X.trace = 0)
    {μ s : ℝ} (hμ : 0 < μ) (hs : 0 < s) :
    (G * X).trace.re ≤ Real.sqrt (1 - 1 / Fintype.card P) * (μ * s + (X * X).trace.re / (μ * s)) / 2 := by
  rcases hG with rfl | ⟨v, hv, rfl⟩
  · simp only [Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    have := trace_sq_nonneg hX
    positivity
  · exact ketbra_traceless hv hX h0 hμ hs

variable (E : Y → Matrix (A × B) (A × B) ℂ) (G : Y → Matrix P P ℂ)

/-- the test K = sum_y G_y @ E_y -/
def test : Matrix (P × (A × B)) (P × (A × B)) ℂ := ∑ y, G y ⊗ₖ E y

variable {E G}

/-- one use: the test on a use exceeds the test on a classical-weight form by the movement of the weight -/
theorem test_one (hG : ∀ y, Rank1 (G y)) {W : Matrix (P × (A × B)) (P × (A × B)) ℂ} (hW : W.PosSemidef)
    (hc : CausalUse W) (hS : ∀ r r', slice W r r' ∈ S) (hl : ∀ y, (left (E y) W).PosSemidef)
    (hsum : ∑ y, left (E y) W = trSnd W) {μ : ℝ} (hμ : 0 < μ) :
    ∃ σ, CW S (trSnd W) σ ∧ (test E G * W).trace.re ≤ (test E G * σ).trace.re + Real.sqrt (1 - 1 / Fintype.card P)
      * (μ * (trSnd W).trace.re + (∑ y, energy (left (E y) W) - energy (trSnd W)) / μ) / 2 := by
  set Q := trSnd W with hQ
  have Qpsd : Q.PosSemidef := trSnd_psd hW
  set t := Q.trace.re with ht
  set L := fun y => left (E y) W with hL
  set a := Real.sqrt (1 - 1 / Fintype.card P) with ha
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  rcases (trace_re_nonneg Qpsd).eq_or_lt with h0 | h0
  · have Q0 : Q = 0 := psd_zero Qpsd h0.symm
    have W0 : W = 0 := psd_zero hW (by rw [← trSnd_trace, ← hQ, ← ht]; exact h0.symm)
    refine ⟨0, by rw [Q0]; exact CW.zero, ?_⟩
    have L0 : ∀ y, L y = 0 := fun y => by
      ext r r'; simp [hL, left, slice, W0, Matrix.trace, Matrix.mul_apply]
    have e1 : ∀ y, energy (left (E y) W) = 0 := fun y => by
      have := L0 y; simp only [hL] at this; rw [this]; simp [energy]
    rw [Finset.sum_congr rfl fun y _ => e1 y]
    simp [Q0, energy, ht, W0]
  -- the averaged channel of this use, as in round_one
  set N : Matrix (A × B) (A × B) ℂ := ((1 / t : ℝ) : ℂ) • ∑ r, slice W r r with hN
  have tC : (t : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have Qtr : Q.trace = (t : ℂ) := (trace_ofReal Qpsd).symm
  have Nap : ∀ c d, N c d = ((1 / t : ℝ) : ℂ) * ∑ r, W (r, c) (r, d) := fun c d => by
    rw [hN, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]; rfl
  have Nchoi : IsChoi N 1 := by
    refine ⟨?_, fun i j => ?_⟩
    · refine Matrix.PosSemidef.smul (Matrix.posSemidef_sum _ fun r _ => ?_) (Complex.zero_le_real.2 (by positivity))
      exact hW.submatrix (fun c => (r, c))
    · simp_rw [Nap]
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [hc _ _ i j]
      split_ifs
      · rw [← Finset.sum_div]
        have : ∑ r, trSnd W r r = (t : ℂ) := Qtr
        rw [this]; push_cast; field_simp
      · simp
  have NS : N ∈ S := S.smul_mem _ (S.sum_mem fun r _ => hS r r)
  refine ⟨Q ⊗ₖ N, ⟨Unit, inferInstance, fun _ => Q, fun _ => N, fun _ => Qpsd, fun _ => Nchoi, fun _ => NS, by simp, by simp⟩, ?_⟩
  set s := fun y => (L y).trace.re with hs
  have s0 : ∀ y, 0 ≤ s y := fun y => trace_re_nonneg (hl y)
  have ssum : ∑ y, s y = t := by
    rw [ht, ← hsum, Matrix.trace_sum, Complex.re_sum]
  have Ltr : ∀ y, (L y).trace = (s y : ℂ) := fun y => (trace_ofReal (hl y)).symm
  have EN : ∀ y, (E y * N).trace = ((s y / t : ℝ) : ℂ) := fun y => by
    have : (L y).trace = (E y * ∑ r, slice W r r).trace := by
      rw [Finset.mul_sum, Matrix.trace_sum]; rfl
    rw [hN, Matrix.mul_smul, Matrix.trace_smul, ← this, Ltr, smul_eq_mul, ← Complex.ofReal_mul]; congr 1; ring
  set Z := fun y => L y - ((s y / t : ℝ) : ℂ) • Q with hZ
  -- the difference of the two tests is a sum of tests of the weight against traceless matrices
  have dec : (test E G * W).trace - (test E G * (Q ⊗ₖ N)).trace = ∑ y, (G y * Z y).trace := by
    rw [test, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [kron_left, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, EN, hZ]
    simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hL]
    ring
  have QQ : (Q * Q).trace.re = t * energy Q := by rw [energy, ← ht, mul_div_cancel₀ _ h0.ne']
  have Zbound : ∀ y, (G y * Z y).trace.re ≤ a * (μ * s y + (energy (L y) - 2 * (L y * Q).trace.re / t + s y * energy Q / t) / μ) / 2 := by
    intro y
    have Zh : (Z y).IsHermitian := by
      refine (hl y).isHermitian.sub ?_
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Qpsd.isHermitian.eq]; congr 1
    rcases (s0 y).eq_or_lt with h | h
    · have l0 : L y = 0 := psd_zero (hl y) h.symm
      have z0 : Z y = 0 := by simp only [hZ, l0, ← h]; simp
      rw [z0, l0, ← h]; simp [energy]
    · have Z0 : (Z y).trace = 0 := by
        simp only [hZ, Matrix.trace_sub, Matrix.trace_smul, Ltr, Qtr, smul_eq_mul, ← Complex.ofReal_mul]
        rw [div_mul_cancel₀ _ h0.ne', sub_self]
      refine ((hG y).bound Zh Z0 hμ h).trans (le_of_eq ?_)
      have zz : (Z y * Z y).trace.re = s y * (energy (L y) - 2 * (L y * Q).trace.re / t + s y * energy Q / t) := by
        have c1 : (Q * L y).trace = (L y * Q).trace := Matrix.trace_mul_comm _ _
        have e1 : (L y * L y).trace.re = s y * energy (L y) := by rw [energy]; show _ = s y * (_ / s y); rw [mul_div_cancel₀ _ h.ne']
        have : (Z y * Z y).trace = (L y * L y).trace - ((2 * (s y / t) : ℝ) : ℂ) * (L y * Q).trace + (((s y / t) ^ 2 : ℝ) : ℂ) * (Q * Q).trace := by
          simp only [hZ, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, c1]
          push_cast; ring
        rw [this, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, e1, QQ]
        field_simp
      rw [zz]; field_simp <;> ring
  have total := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => Zbound y
  have re := congrArg Complex.re dec
  rw [Complex.sub_re, Complex.re_sum] at re
  have cross : ∑ y, (L y * Q).trace.re = t * energy Q := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hsum, QQ]
  have t0 := h0.ne'
  have m0 := hμ.ne'
  have value : ∑ y, a * (μ * s y + (energy (L y) - 2 * (L y * Q).trace.re / t + s y * energy Q / t) / μ) / 2
      = a * (μ * t + (∑ y, energy (L y) - energy Q) / μ) / 2 := by
    rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ssum, ← Finset.sum_div,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, cross, ← Finset.sum_div, ← Finset.sum_mul, ssum]
    have k : t * energy Q / t = energy Q := by rw [mul_div_assoc, mul_comm, div_mul_cancel₀ _ t0]
    have k2 : 2 * (t * energy Q) / t = 2 * energy Q := by rw [mul_div_assoc, k]
    rw [k, k2]; ring
  rw [value] at total
  linarith

/-- all the uses: the tests on the uses exceed the tests on classical-weight forms by the total movement of the weight -/
theorem test_all (hG : ∀ y, Rank1 (G y)) (hE : ∀ y, (E y).PosSemidef) (hEs : ∑ y, E y = 1) {μ : ℝ} (hμ : 0 < μ) :
    ∀ (n : ℕ) (ω : Matrix (P × Uses (A × B) n) (P × Uses (A × B) n) ℂ), ω.PosSemidef → Device S n ω →
    ∃ σ : Fin n → Matrix (P × (A × B)) (P × (A × B)) ℂ, (∀ j, CW S (trSnd ω) (σ j)) ∧
      ∑ j, (test E G * marg n ω j).trace.re ≤ ∑ j, (test E G * σ j).trace.re + Real.sqrt (1 - 1 / Fintype.card P)
        * (μ * n * (trSnd ω).trace.re + ((trSnd ω).trace.re - energy (trSnd ω)) / μ) / 2
  | 0, ω, hω, _ => by
    refine ⟨fun j => j.elim0, fun j => j.elim0, ?_⟩
    have := energy_le (trSnd_psd hω)
    have : 0 ≤ ((trSnd ω).trace.re - energy (trSnd ω)) / μ := div_nonneg (by linarith) hμ.le
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, mul_zero, zero_mul, zero_add]
    have := Real.sqrt_nonneg (1 - 1 / Fintype.card P)
    positivity
  | n + 1, ω, hω, hd => by
    let W : Matrix (P × (A × B)) (P × (A × B)) ℂ := firstUse (U := Uses (A × B) n) ω
    let cnd : Y → Matrix (P × Uses (A × B) n) (P × Uses (A × B) n) ℂ := fun y => cond (U := Uses (A × B) n) (E y) ω
    have Wpsd : W.PosSemidef := firstUse_psd (U := Uses (A × B) n) hω
    have cpsd : ∀ y, (cnd y).PosSemidef := fun y => cond_psd (U := Uses (A × B) n) hω (hE y)
    have lft : ∀ y, left (E y) W = trSnd (cnd y) := fun y => left_firstUse (U := Uses (A × B) n) (E y) ω
    have tW : trSnd W = trSnd ω := by
      ext r r'
      show ∑ c : A × B, ∑ u : Uses (A × B) n, ω (r, c, u) (r', c, u) = ∑ z : (A × B) × Uses (A × B) n, ω (r, z) (r', z)
      exact (Fintype.sum_prod_type (fun z : (A × B) × Uses (A × B) n => ω (r, z) (r', z))).symm
    have one : ∑ y, cnd y = cond (U := Uses (A × B) n) 1 ω := by
      rw [← hEs]; exact (cond_sum (U := Uses (A × B) n) E ω).symm
    have tone : trSnd (cond (U := Uses (A × B) n) 1 ω) = trSnd W := by
      rw [← left_firstUse (U := Uses (A × B) n)]
      ext r r'
      show ((1 : Matrix (A × B) (A × B) ℂ) * slice W r r').trace = _
      rw [Matrix.one_mul]; rfl
    have tsum : ∑ y, trSnd (cnd y) = trSnd W := by rw [← trSnd_sum, one, tone]
    have WS : ∀ r r', slice W r r' ∈ S := fun r r' => by
      have : slice W r r' = ∑ u : Uses (A × B) n, (fun c d => ω (r, c, u) (r', d, u) : Matrix (A × B) (A × B) ℂ) := by
        refine Matrix.ext fun c d => ?_
        exact (Matrix.sum_apply c d Finset.univ (fun u : Uses (A × B) n => (fun c d => ω (r, c, u) (r', d, u) : Matrix (A × B) (A × B) ℂ))).symm
      rw [this]; exact S.sum_mem fun u _ => hd.2.1 r r' u u
    obtain ⟨σ₁, h1, b1⟩ := test_one (S := S) hG Wpsd hd.1 WS (fun y => by rw [lft]; exact trSnd_psd (cpsd y))
      (by rw [← tsum]; exact Finset.sum_congr rfl fun y _ => lft y) hμ
    have ih := fun y => test_all hG hE hEs hμ n (cnd y) (cpsd y) (hd.cond (E y))
    choose σ hσ hs using ih
    refine ⟨Fin.cons σ₁ fun j => ∑ y, σ y j, ?_, ?_⟩
    · refine Fin.cases ?_ fun j => ?_
      · rw [← tW]; exact h1
      · rw [← tW, ← tsum]; exact CW.sum fun y => hσ y j
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have mj : ∀ j, (test E G * marg n (cond (U := Uses (A × B) n) 1 ω) j).trace.re
          = ∑ y, (test E G * marg n (cnd y) j).trace.re := fun j => by
        rw [← one, marg_sum, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      have sj : ∀ j, (test E G * ∑ y, σ y j).trace.re = ∑ y, (test E G * σ y j).trace.re := fun j => by
        rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      show (test E G * W).trace.re + ∑ j, (test E G * marg n (cond (U := Uses (A × B) n) 1 ω) j).trace.re ≤ _
      simp_rw [mj, sj]
      rw [Finset.sum_comm, Finset.sum_comm (f := fun j y => (test E G * σ y j).trace.re)]
      have rest := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hs y
      rw [Finset.sum_add_distrib] at rest
      have e1 : ∑ y, energy (left (E y) W) = ∑ y, energy (trSnd (cnd y)) := Finset.sum_congr rfl fun y _ => by rw [lft]
      have e2 : ∑ y, (trSnd (cnd y)).trace.re = (trSnd W).trace.re := by rw [← Complex.re_sum, ← Matrix.trace_sum, tsum]
      set a := Real.sqrt (1 - 1 / Fintype.card P)
      have value : ∑ y, a * (μ * n * (trSnd (cnd y)).trace.re + ((trSnd (cnd y)).trace.re - energy (trSnd (cnd y))) / μ) / 2
          + a * (μ * (trSnd W).trace.re + (∑ y, energy (left (E y) W) - energy (trSnd W)) / μ) / 2
          = a * (μ * ((n + 1 : ℕ) : ℝ) * (trSnd ω).trace.re + ((trSnd ω).trace.re - energy (trSnd ω)) / μ) / 2 := by
        rw [e1, ← tW, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
          Finset.sum_sub_distrib, e2]
        push_cast; ring
      linarith

end Test

/-! ### The layers V_p -/
section Vp
variable {p : ℕ} [Fact p.Prime]

theorem tvec_inner (c k c' k' : ZMod p) :
    star (tvec p c k) ⬝ᵥ tvec p c' k' = if c = c' ∧ k = k' then 1 else 0 := by
  have hp := p_ne (p := p)
  have expand : star (tvec p c k) ⬝ᵥ tvec p c' k'
      = 1 / (p : ℂ) ^ 2 * ((∑ i : ZMod p, e ((k' - k) * i)) * ∑ s : ZMod p, e ((c' - c) * s)) := by
    simp only [dotProduct, Pi.star_apply, tvec, Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [ite_true]
    have : star (e (k * i + c * s)) * e (k' * i + c' * s) = e ((k' - k) * i) * e ((c' - c) * s) := by
      rw [← e_neg, ← e_add, ← e_add]; congr 1; ring
    rw [star_div₀, show star ((p : ℂ)) = p by simp, ← this]
    field_simp
  rw [expand]
  simp only [sum_e, sub_eq_zero]
  by_cases h1 : k' = k <;> by_cases h2 : c' = c
  · simp only [h1, h2, ite_true, and_self]; field_simp
  · simp only [h1, h2, ite_true, ite_false, mul_zero]; rw [if_neg (fun h => h2 h.1.symm)]
  · simp only [h1, h2, ite_true, ite_false, zero_mul, mul_zero]; rw [if_neg (fun h => h1 h.2.symm)]
  · simp only [h1, h2, ite_false, zero_mul, mul_zero]; rw [if_neg (fun h => h1 h.2.symm)]

theorem uvec_unit (c k : ZMod p) : star (uvec p c k) ⬝ᵥ uvec p c k = 1 := by
  have hp := p_ne (p := p)
  have pp := p_pos (p := p)
  simp only [dotProduct, Pi.star_apply, uvec]
  have : ∀ x : ZMod p, star (e (-(k * x + c * x ^ 2)) / ((Real.sqrt p : ℝ) : ℂ)) * (e (-(k * x + c * x ^ 2)) / ((Real.sqrt p : ℝ) : ℂ))
      = 1 / p := fun x => by
    rw [star_div₀, ← e_neg, div_mul_div_comm, ← e_add, neg_add_cancel, e_zero]
    simp only [Complex.star_def, Complex.conj_ofReal]
    rw [sqrt_sq]
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; field_simp

/-- the projector onto the vectors t_ck -/
def tproj (p : ℕ) [Fact p.Prime] : Matrix (AB p) (AB p) ℂ := ∑ ck : ZMod p × ZMod p, ketbra (tvec p ck.1 ck.2)

theorem tproj_sq : tproj p * tproj p = tproj p := by
  rw [tproj, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun ck _ => ?_
  rw [Finset.sum_eq_single ck]
  · rw [ketbra, Matrix.vecMulVec_mul_vecMulVec, tvec_inner]; simp
  · intro ck' _ h
    rw [ketbra, ketbra, Matrix.vecMulVec_mul_vecMulVec, tvec_inner]
    have : ¬ (ck.1 = ck'.1 ∧ ck.2 = ck'.2) := fun k => h (Prod.ext k.1 k.2).symm
    simp [this]
  · simp

theorem tproj_herm : (tproj p).IsHermitian := (Matrix.posSemidef_sum _ fun ck _ => ketbra_psd (tvec p ck.1 ck.2)).isHermitian

theorem one_sub_tproj_psd : (1 - tproj p).PosSemidef := by
  have h : (1 - tproj p) = (1 - tproj p)ᴴ * (1 - tproj p) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, tproj_herm.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, tproj_sq]; abel
  rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self _

/-- the measurement of a use: the vectors t_ck and their complement -/
def meas (p : ℕ) [Fact p.Prime] : Option (ZMod p × ZMod p) → Matrix (AB p) (AB p) ℂ
  | none => 1 - tproj p
  | some ck => ketbra (tvec p ck.1 ck.2)

/-- the test on the weight that goes with it -/
def wtest (p : ℕ) [Fact p.Prime] : Option (ZMod p × ZMod p) → Matrix (ZMod p) (ZMod p) ℂ
  | none => 0
  | some ck => ketbra (uvec p ck.1 ck.2)

theorem test_eq_K : test (meas p) (wtest p) = K p := by
  rw [test, Fintype.sum_option, K]
  simp [meas, wtest]

theorem meas_psd : ∀ y, (meas p y).PosSemidef
  | none => one_sub_tproj_psd
  | some ck => ketbra_psd _

theorem meas_sum : ∑ y, meas p y = 1 := by
  rw [Fintype.sum_option]; simp [meas, tproj]

theorem wtest_rank1 : ∀ y, Rank1 (wtest p y)
  | none => Or.inl rfl
  | some ck => Or.inr ⟨_, uvec_unit ck.1 ck.2, rfl⟩

/-- the test on a classical-weight layer with covariant parts, as in the proof of Theorem 7 -/
theorem K_classical (hp2 : p ≠ 2) {σ : Matrix (ZMod p × AB p) (ZMod p × AB p) ℂ} (hσ : ClassicalWeight Cov σ) :
    (K p * σ).trace.re ≤ betaBound p := by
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
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  have : ∑ y, (K p * (φ y ⊗ₖ N y)).trace.re ≤ ∑ y, q y * betaBound p :=
    Finset.sum_le_sum fun y _ => product_bound hp2 (φpsd y) (φtr y) (choi y) (hq y) (parts y)
  rwa [← Finset.sum_mul, qsum, one_mul] at this

end Vp

theorem marg_trace {P C : Type} [Fintype P] [DecidableEq P] [Fintype C] [DecidableEq C] :
    ∀ (n : ℕ) (ω : Matrix (P × Uses C n) (P × Uses C n) ℂ) (j : Fin n), (marg n ω j).trace = ω.trace
  | 0, _, j => j.elim0
  | n + 1, ω, j => by
    refine Fin.cases ?_ (fun j => ?_) j
    · show ∑ x : P × C, ∑ u : Uses C n, ω (x.1, x.2, u) (x.1, x.2, u) = ∑ z : P × (C × Uses C n), ω z z
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type]
    · show (marg n (cond 1 ω) j).trace = _
      rw [marg_trace n (cond 1 ω) j]
      show ∑ x : P × Uses C n, ∑ c, ∑ d, (1 : Matrix C C ℂ) d c * ω (x.1, c, x.2) (x.1, d, x.2) = ∑ z : P × (C × Uses C n), ω z z
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- **Corollary 10, finite form.** For the layers V_p (p an odd prime), every device that holds one weight and is symmetric at
every use has average error at least 1 - betaBound p - (1 - 1/p)/sqrt n -/
theorem symmetric_devices_fail_fast {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n : ℕ} (hn : 0 < n)
    {ω : Matrix (ZMod p × Uses (AB p) n) (ZMod p × Uses (AB p) n) ℂ} (hω : ω.PosSemidef)
    (hd : Device (covariant (ZMod p) (ZMod p × ZMod p)) n ω) (hm : trSnd ω = ((1 / Fintype.card (ZMod p) : ℝ) : ℂ) • 1) :
    1 - betaBound p - (1 - 1 / (p : ℝ)) / Real.sqrt n ≤ (∑ j, traceDist (J p) (marg n ω j)) / n := by
  have pp := p_pos (p := p)
  have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  set d : ℝ := (Fintype.card (ZMod p) : ℝ) with hdP
  have dp : d = p := by rw [hdP, ZMod.card]
  set r : ℝ := (1 - 1 / d) / n with hr
  have r0 : 0 < r := by
    have : 1 / d ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by rw [dp]; exact p2)
    exact div_pos (by linarith) n0
  have μ0 : 0 < Real.sqrt r := Real.sqrt_pos.2 r0
  obtain ⟨σ, h1, h3⟩ := test_all (S := covariant (ZMod p) (ZMod p × ZMod p)) wtest_rank1 meas_psd meas_sum μ0 n ω hω hd
  rw [test_eq_K] at h3
  have trω : ω.trace = 1 := by
    have d0 : d ≠ 0 := by rw [dp]; exact pp.ne'
    rw [← trSnd_trace, hm, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, ← Complex.ofReal_natCast, ← hdP, ← Complex.ofReal_mul,
      one_div_mul_cancel d0, Complex.ofReal_one]
  have tr1 : (trSnd ω).trace.re = 1 := by rw [trSnd_trace, trω, Complex.one_re]
  have en : energy (trSnd ω) = 1 / d := by
    rw [energy, tr1, div_one, hm, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, ← hdP]
    field_simp
  rw [tr1, en, ← hdP] at h3
  -- each classical-weight form passes the test with probability at most betaBound
  have each : ∀ j, (K p * σ j).trace.re ≤ betaBound p := fun j => by
    obtain ⟨hσ⟩ := CW.normalize (S := covariant (ZMod p) (ZMod p × ZMod p)) (by rw [← hm]; exact h1 j)
    exact K_classical hp2 hσ
  have sumβ : ∑ j, (K p * σ j).trace.re ≤ n * betaBound p := by
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => each j
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
  -- the value of the movement term at mu = sqrt r
  have c0 : 0 < 1 - 1 / d := by
    have : 1 / d ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by rw [dp]; exact p2)
    linarith
  have value : Real.sqrt (1 - 1 / d) * (Real.sqrt r * n * 1 + (1 - 1 / d) / Real.sqrt r) / 2 = n * ((1 - 1 / d) / Real.sqrt n) := by
    have sn : 0 < Real.sqrt n := Real.sqrt_pos.2 n0
    have sc : 0 < Real.sqrt (1 - 1 / d) := Real.sqrt_pos.2 c0
    have e2 : Real.sqrt r = Real.sqrt (1 - 1 / d) / Real.sqrt n := by rw [hr, Real.sqrt_div' _ n0.le]
    rw [e2]
    have hc : 1 - 1 / d = Real.sqrt (1 - 1 / d) * Real.sqrt (1 - 1 / d) := (Real.mul_self_sqrt c0.le).symm
    have hn : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt n0.le).symm
    set y := Real.sqrt (1 - 1 / d)
    set z := Real.sqrt (n : ℝ)
    rw [hc, hn]
    field_simp
    ring
  rw [value] at h3
  -- the test bounds the trace distance of every use from below
  have low : ∀ j, 1 - (K p * marg n ω j).trace.re ≤ traceDist (J p) (marg n ω j) := fun j => by
    have tr : (J p).trace = (marg n ω j).trace := by rw [marg_trace, trω, J_trace]
    have := test_le_traceDist J_psd.isHermitian (marg_psd hω j).isHermitian tr K_psd one_sub_K_psd
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, K_J_trace, Complex.one_re] at this
    exact this
  have sumlow := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => low j
  rw [Finset.sum_sub_distrib] at sumlow
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at sumlow
  rw [le_div_iff₀ n0]
  rw [dp] at h3
  have : (1 - betaBound p - (1 - 1 / (p : ℝ)) / Real.sqrt n) * n
      = n - n * betaBound p - n * ((1 - 1 / (p : ℝ)) / Real.sqrt n) := by ring
  rw [this]
  linarith

#print axioms symmetric_devices_fail_fast

end Qcat
