/-
Created on Thursday Dec 17, 2026

The sharing theorem (Weight_Tying_Theorem.md, Theorem 1) and its symmetric version (Equivariant_Sharing.md, Theorem 8)
Proof without entropies: orthogonal increments in the Hilbert-Schmidt norm and an explicit measurement
-/
import Qcat

open Matrix Finset
open scoped ComplexOrder Kronecker BigOperators

noncomputable section
namespace Qcat

/-! ### Trace norm as a base norm -/
section Norm
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- the trace norm of the Hermitian matrix X is at most c: X = P - Q with P, Q ≥ 0 and Tr (P + Q) ≤ c -/
def TN (X : Matrix n n ℂ) (c : ℝ) : Prop :=
  ∃ P Q : Matrix n n ℂ, P.PosSemidef ∧ Q.PosSemidef ∧ X = P - Q ∧ P.trace.re + Q.trace.re ≤ c

omit [DecidableEq n] in
theorem TN.mono {X : Matrix n n ℂ} {c d : ℝ} (h : TN X c) (hcd : c ≤ d) : TN X d := by
  obtain ⟨P, Q, hP, hQ, e, t⟩ := h; exact ⟨P, Q, hP, hQ, e, t.trans hcd⟩

omit [DecidableEq n] in
theorem TN.add {X Y : Matrix n n ℂ} {c d : ℝ} (h : TN X c) (k : TN Y d) : TN (X + Y) (c + d) := by
  obtain ⟨P, Q, hP, hQ, rfl, t⟩ := h; obtain ⟨P', Q', hP', hQ', rfl, t'⟩ := k
  refine ⟨P + P', Q + Q', hP.add hP', hQ.add hQ', by abel, ?_⟩
  simp only [Matrix.trace_add, Complex.add_re]; linarith

omit [DecidableEq n] in
theorem TN.zero : TN (0 : Matrix n n ℂ) 0 := ⟨0, 0, .zero, .zero, by simp, by simp⟩

omit [DecidableEq n] in
theorem TN.sum {ι : Type*} (s : Finset ι) {X : ι → Matrix n n ℂ} {c : ι → ℝ} (h : ∀ i ∈ s, TN (X i) (c i)) :
    TN (∑ i ∈ s, X i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TN.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [DecidableEq n] in
theorem TN.smul {X : Matrix n n ℂ} {c r : ℝ} (h : TN X c) (hr : 0 ≤ r) : TN ((r : ℂ) • X) (r * c) := by
  obtain ⟨P, Q, hP, hQ, rfl, t⟩ := h
  refine ⟨(r : ℂ) • P, (r : ℂ) • Q, hP.smul (Complex.zero_le_real.2 hr), hQ.smul (Complex.zero_le_real.2 hr), smul_sub _ _ _, ?_⟩
  simp only [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  nlinarith

omit [DecidableEq n] [DecidableEq m] in
theorem trace_re_nonneg {P : Matrix n n ℂ} (h : P.PosSemidef) : 0 ≤ P.trace.re := (Complex.le_def.1 h.trace_nonneg).1

omit [DecidableEq n] in
theorem trace_ofReal {P : Matrix n n ℂ} (h : P.PosSemidef) : ((P.trace.re : ℝ) : ℂ) = P.trace :=
  Complex.ext rfl (by simpa using (Complex.le_def.1 h.trace_nonneg).2)

/-- product of trace norms -/
theorem TN.kronecker {X : Matrix n n ℂ} {Y : Matrix m m ℂ} {c d : ℝ} (h : TN X c) (k : TN Y d) (hc : 0 ≤ c) :
    TN (X ⊗ₖ Y) (c * d) := by
  obtain ⟨P, Q, hP, hQ, rfl, t⟩ := h; obtain ⟨P', Q', hP', hQ', rfl, t'⟩ := k
  refine ⟨P ⊗ₖ P' + Q ⊗ₖ Q', P ⊗ₖ Q' + Q ⊗ₖ P', (hP.kronecker hP').add (hQ.kronecker hQ'),
    (hP.kronecker hQ').add (hQ.kronecker hP'), ?_, ?_⟩
  · ext ⟨i, a⟩ ⟨j, b⟩; simp only [kroneckerMap_apply, Matrix.add_apply, Matrix.sub_apply]; ring
  · have a1 := trace_re_nonneg hP; have a2 := trace_re_nonneg hQ
    have a3 := trace_re_nonneg hP'; have a4 := trace_re_nonneg hQ'
    simp only [Matrix.trace_add, Matrix.trace_kronecker, Complex.add_re]
    rw [← trace_ofReal hP, ← trace_ofReal hQ, ← trace_ofReal hP', ← trace_ofReal hQ']
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]
    calc _ = (P.trace.re + Q.trace.re) * (P'.trace.re + Q'.trace.re) := by ring
      _ ≤ c * d := mul_le_mul t t' (by linarith) hc

/-- spectral data of a Hermitian matrix -/
theorem spectral {X : Matrix n n ℂ} (h : X.IsHermitian) : ∃ U : Matrix n n ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    X = U * diagonal (fun i => (h.eigenvalues i : ℂ)) * Uᴴ := by
  refine ⟨(h.eigenvectorUnitary : Matrix n n ℂ), ?_, ?_, ?_⟩
  · simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff' (A := (h.eigenvectorUnitary : Matrix n n ℂ))).1 h.eigenvectorUnitary.2
  · simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff (A := (h.eigenvectorUnitary : Matrix n n ℂ))).1 h.eigenvectorUnitary.2
  · simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using h.spectral_theorem

theorem diag_psd {d : n → ℝ} (h : ∀ i, 0 ≤ d i) : (diagonal fun i => (d i : ℂ)).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.2 (h i)

/-- the sum of |eigenvalues| is a valid trace norm bound ... -/
theorem TN_eigenvalues {X : Matrix n n ℂ} (h : X.IsHermitian) : TN X (∑ i, |h.eigenvalues i|) := by
  obtain ⟨U, hU, _, e⟩ := spectral h
  have tr : ∀ d : n → ℝ, (U * diagonal (fun i => (d i : ℂ)) * Uᴴ).trace.re = ∑ i, d i := fun d => by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re]
  refine ⟨U * diagonal (fun i => ((max (h.eigenvalues i) 0 : ℝ) : ℂ)) * Uᴴ,
    U * diagonal (fun i => ((max (-h.eigenvalues i) 0 : ℝ) : ℂ)) * Uᴴ,
    (diag_psd fun _ => le_max_right _ _).mul_mul_conjTranspose_same U,
    (diag_psd fun _ => le_max_right _ _).mul_mul_conjTranspose_same U, ?_, ?_⟩
  · rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    conv_lhs => rw [e]
    congr 3; funext i
    rw [← Complex.ofReal_sub]; congr 1
    rcases le_total 0 (h.eigenvalues i) with k | k
    · rw [max_eq_left k, max_eq_right (by linarith)]; ring
    · rw [max_eq_right k, max_eq_left (by linarith)]; ring
  · rw [tr, tr, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => le_of_eq ?_
    rcases le_total 0 (h.eigenvalues i) with k | k
    · rw [max_eq_left k, max_eq_right (by linarith), abs_of_nonneg k, add_zero]
    · rw [max_eq_right k, max_eq_left (by linarith), abs_of_nonpos k, zero_add]

/-- ... and the smallest one -/
theorem eigenvalues_le_TN {X : Matrix n n ℂ} (h : X.IsHermitian) {c : ℝ} (hc : TN X c) : ∑ i, |h.eigenvalues i| ≤ c := by
  obtain ⟨P, Q, hP, hQ, e, t⟩ := hc
  obtain ⟨U, hU, hU', s⟩ := spectral h
  have d : Uᴴ * X * U = diagonal (fun i => (h.eigenvalues i : ℂ)) := by
    conv_lhs => rw [s]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one]
  have ev : ∀ i, h.eigenvalues i = ((Uᴴ * P * U) i i).re - ((Uᴴ * Q * U) i i).re := fun i => by
    have split : ∀ Y, Y = P - Q → Uᴴ * Y * U = Uᴴ * P * U - Uᴴ * Q * U := by
      rintro _ rfl; rw [Matrix.mul_sub, Matrix.sub_mul]
    have := congrArg Complex.re (congrFun (congrFun ((split X e).symm.trans d) i) i)
    simpa using this.symm
  have nn : ∀ {M : Matrix n n ℂ}, M.PosSemidef → ∀ i, 0 ≤ ((Uᴴ * M * U) i i).re := fun hM i =>
    (Complex.le_def.1 ((hM.conjTranspose_mul_mul_same U).diag_nonneg (i := i))).1
  have tr : ∀ M : Matrix n n ℂ, ∑ i, ((Uᴴ * M * U) i i).re = M.trace.re := fun M => by
    rw [← Complex.re_sum]
    show (Uᴴ * M * U).trace.re = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  calc ∑ i, |h.eigenvalues i| ≤ ∑ i, (((Uᴴ * P * U) i i).re + ((Uᴴ * Q * U) i i).re) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have p := nn hP i; have q := nn hQ i
        rw [ev, abs_le]; constructor <;> linarith
    _ = P.trace.re + Q.trace.re := by rw [Finset.sum_add_distrib, tr, tr]
    _ ≤ c := t

theorem traceDist_le {X Y : Matrix n n ℂ} {c : ℝ} (h : TN (X - Y) c) (hc : 0 ≤ c) : traceDist X Y ≤ c / 2 := by
  unfold traceDist
  split_ifs with k
  · have := eigenvalues_le_TN k h; linarith
  · linarith

theorem TN_traceDist {X Y : Matrix n n ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) : TN (X - Y) (2 * traceDist X Y) := by
  have h := hX.sub hY
  refine (TN_eigenvalues h).mono (le_of_eq ?_)
  simp only [traceDist, h, ↓reduceDIte]; ring

/-- trace norm ≤ sqrt(d) * Hilbert-Schmidt norm, in the linearized form used below -/
theorem TN_hilbertSchmidt {X : Matrix n n ℂ} (h : X.IsHermitian) {μ : ℝ} (hμ : 0 < μ) {s : ℝ} (hs : 0 < s) :
    TN X (Real.sqrt (Fintype.card n) * (μ * s + (X * X).trace.re / (μ * s)) / 2) := by
  refine (TN_eigenvalues h).mono ?_
  obtain ⟨U, hU, _, e⟩ := spectral h
  have sq : (X * X).trace.re = ∑ i, h.eigenvalues i ^ 2 := by
    have : X * X = U * diagonal (fun i => ((h.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [e]
      rw [show U * diagonal (fun i => (h.eigenvalues i : ℂ)) * Uᴴ * (U * diagonal (fun i => (h.eigenvalues i : ℂ)) * Uᴴ)
        = U * (diagonal (fun i => (h.eigenvalues i : ℂ)) * (Uᴴ * U) * diagonal (fun i => (h.eigenvalues i : ℂ))) * Uᴴ by
          simp only [Matrix.mul_assoc], hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      congr 3; funext i; push_cast; ring
    rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [sq]
  set S := ∑ i, h.eigenvalues i ^ 2
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have cs : (∑ i, |h.eigenvalues i|) ^ 2 ≤ Fintype.card n * S := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |h.eigenvalues i|)
    simpa [sq_abs, S] using this
  have ms : 0 < μ * s := mul_pos hμ hs
  have r0 := Real.sqrt_nonneg (Fintype.card n : ℝ)
  have amgm : Real.sqrt S ≤ (μ * s + S / (μ * s)) / 2 := by
    have k : S / (μ * s) * (μ * s) = S := by field_simp
    have q := Real.sq_sqrt S0
    have : 0 ≤ S / (μ * s) := by positivity
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg (μ * s - S / (μ * s))]
  calc ∑ i, |h.eigenvalues i| ≤ Real.sqrt (Fintype.card n * S) := Real.le_sqrt_of_sq_le cs
    _ = Real.sqrt (Fintype.card n) * Real.sqrt S := Real.sqrt_mul (by positivity) _
    _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left amgm r0
end Norm

/-! ### An explicit measurement that can be inverted with factor 2 D - 1 in every dimension D -/

/-- a measurement E with a linear reconstruction X = sum_y Tr(E_y X) F_y whose dual operators have trace norm ≤ κ -/
structure Frame (n : Type) [Fintype n] [DecidableEq n] (κ : ℝ) where
  Y : Type
  fin : Fintype Y
  E : Y → Matrix n n ℂ
  F : Y → Matrix n n ℂ
  E_psd : ∀ y, (E y).PosSemidef
  E_sum : ∑ y, E y = 1
  F_norm : ∀ y, TN (F y) κ
  recon : ∀ X : Matrix n n ℂ, X = ∑ y, (E y * X).trace • F y

attribute [instance] Frame.fin

section PhaseFrame
variable {n : Type} [Fintype n] [DecidableEq n]

abbrev e4 (x : ZMod 4) : ℂ := ZMod.stdAddChar x

theorem e4_neg (x : ZMod 4) : e4 (-x) = star (e4 x) := by simpa using AddChar.map_neg_eq_conj (ZMod.stdAddChar (N := 4)) x
theorem e4_add (x y : ZMod 4) : e4 (x + y) = e4 x * e4 y := AddChar.map_add_eq_mul _ _ _

theorem e4_sum {ι : Type*} (s : Finset ι) (g : ι → ZMod 4) : e4 (∑ i ∈ s, g i) = ∏ i ∈ s, e4 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, e4_add, ih]

theorem sum_e4 (a : ZMod 4) : ∑ x : ZMod 4, e4 (a * x) = if a = 0 then 4 else 0 := by
  have := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := 4)) a (ZMod.isPrimitive_stdAddChar 4)
  have h : ∑ x : ZMod 4, e4 (a * x) = ∑ x, ZMod.stdAddChar (x * a) := Finset.sum_congr rfl fun x _ => by rw [mul_comm]
  rw [h]; refine this.trans ?_; split_ifs <;> simp

/-- the fourth moments of random phases 1, i, -1, -i -/
theorem phase_moment (i j k l : n) : ∑ f : n → ZMod 4, e4 (f i - f j + f k - f l)
    = if (i = j ∧ k = l) ∨ (i = l ∧ j = k) then (4 : ℂ) ^ Fintype.card n else 0 := by
  set c : n → ZMod 4 := fun m => (if m = i then 1 else 0) - (if m = j then 1 else 0) + (if m = k then 1 else 0) - (if m = l then 1 else 0) with hc
  have h1 : ∀ f : n → ZMod 4, e4 (f i - f j + f k - f l) = ∏ m, e4 (c m * f m) := fun f => by
    rw [← e4_sum]
    congr 1
    simp [hc, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h2 : ∑ f : n → ZMod 4, ∏ m, e4 (c m * f m) = ∏ m, ∑ a : ZMod 4, e4 (c m * a) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp_rw [h1, h2, sum_e4]
  split_ifs with h
  · have : ∀ m, c m = 0 := fun m => by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hc]
    simp [this]
  · have : ∃ m, c m ≠ 0 := by
      push Not at h
      by_cases hij : i = j
      · subst hij
        have hkl := h.1 rfl
        refine ⟨k, ?_⟩
        simp only [hc, sub_self, zero_add, ite_true, hkl, ite_false, sub_zero]; decide
      · by_cases hil : i = l
        · subst hil
          have hjk := h.2 rfl
          refine ⟨j, ?_⟩
          simp only [hc, Ne.symm hij, hjk, ite_true, ite_false]; decide
        · refine ⟨i, ?_⟩
          by_cases hik : i = k
          · simp only [hc, hij, hil, ← hik, ite_true, ite_false]; decide
          · simp only [hc, hij, hil, hik, ite_true, ite_false]; decide
    obtain ⟨m, hm⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])

/-- projector on the vector with phases f -/
def phaseProj (f : n → ZMod 4) : Matrix n n ℂ := ketbra fun i => e4 (f i) / Real.sqrt (Fintype.card n)

variable [Nonempty n]

theorem cardC_ne : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
theorem cardR_pos : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos

theorem phaseProj_apply (f : n → ZMod 4) (i j : n) : phaseProj f i j = e4 (f i - f j) / Fintype.card n := by
  have s : ((Real.sqrt (Fintype.card n) : ℝ) : ℂ) * (Real.sqrt (Fintype.card n) : ℝ) = Fintype.card n := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
  rw [phaseProj, ketbra, vecMulVec_apply, Pi.star_apply, star_div₀,
    show star (((Real.sqrt (Fintype.card n) : ℝ) : ℂ)) = (Real.sqrt (Fintype.card n) : ℝ) from Complex.conj_ofReal _,
    div_mul_div_comm, s, ← e4_neg, ← e4_add, sub_eq_add_neg]

theorem phaseProj_trace (f : n → ZMod 4) : (phaseProj f).trace = 1 := by
  have := cardC_ne (n := n)
  simp only [Matrix.trace, Matrix.diag_apply, phaseProj_apply, sub_self, AddChar.map_zero_eq_one]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

/-- averaging over the phases: X + Tr X - diag X -/
theorem phase_average (X : Matrix n n ℂ) : ∑ f : n → ZMod 4, (phaseProj f * X).trace • phaseProj f
    = ((4 : ℂ) ^ Fintype.card n / (Fintype.card n) ^ 2) • (X + X.trace • 1 - diagonal fun i => X i i) := by
  have hn := cardC_ne (n := n)
  ext k l
  have step : ∀ f : n → ZMod 4, ((phaseProj f * X).trace • phaseProj f) k l
      = ∑ i, ∑ j, X j i / (Fintype.card n : ℂ) ^ 2 * e4 (f i - f j + f k - f l) := fun f => by
    simp only [Matrix.smul_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, phaseProj_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show f i - f j + f k - f l = (f i - f j) + (f k - f l) by ring, e4_add]; field_simp
  rw [Matrix.sum_apply]
  simp_rw [step]
  rw [Finset.sum_comm]
  have swap : ∀ i, ∑ f : n → ZMod 4, ∑ j, X j i / (Fintype.card n : ℂ) ^ 2 * e4 (f i - f j + f k - f l)
      = ∑ j, X j i / (Fintype.card n : ℂ) ^ 2 * (if (i = j ∧ k = l) ∨ (i = l ∧ j = k) then (4 : ℂ) ^ Fintype.card n else 0) := fun i => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, phase_moment]
  simp_rw [swap]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hkl : k = l
  · subst hkl
    have : ∀ i j : n, (if (i = j ∧ k = k) ∨ (i = k ∧ j = k) then (4 : ℂ) ^ Fintype.card n else 0) = if i = j then (4 : ℂ) ^ Fintype.card n else 0 := by
      intro i j; by_cases h : i = j
      · simp [h]
      · have : ¬ (i = k ∧ j = k) := fun h' => h (h'.1.trans h'.2.symm)
        simp [h, this]
    have in1 : ∀ i : n, ∑ j, X j i / (Fintype.card n : ℂ) ^ 2 * (if (i = j ∧ k = k) ∨ (i = k ∧ j = k) then (4 : ℂ) ^ Fintype.card n else 0)
        = X i i * ((4 : ℂ) ^ Fintype.card n / (Fintype.card n : ℂ) ^ 2) := fun i => by
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hj; rw [this]; simp [Ne.symm hj]
      · simp
    rw [Finset.sum_congr rfl fun i _ => in1 i]
    simp only [ite_true]
    rw [← Finset.sum_mul, Matrix.trace]; simp only [Matrix.diag_apply]; ring
  · have : ∀ i j : n, (if (i = j ∧ k = l) ∨ (i = l ∧ j = k) then (4 : ℂ) ^ Fintype.card n else 0)
        = if j = k then (if i = l then (4 : ℂ) ^ Fintype.card n else 0) else 0 := by
      intro i j; by_cases h1 : i = l <;> by_cases h2 : j = k <;> simp [hkl, h1, h2]
    have in1 : ∀ i : n, ∑ j, X j i / (Fintype.card n : ℂ) ^ 2 * (if (i = j ∧ k = l) ∨ (i = l ∧ j = k) then (4 : ℂ) ^ Fintype.card n else 0)
        = X k i / (Fintype.card n : ℂ) ^ 2 * (if i = l then (4 : ℂ) ^ Fintype.card n else 0) := fun i => by
      rw [Finset.sum_eq_single k]
      · rw [this]; simp
      · intro j _ hj; rw [this]; simp [hj]
      · simp
    rw [Finset.sum_congr rfl fun i _ => in1 i]
    simp only [hkl, ite_false]
    rw [Finset.sum_eq_single l (fun i _ hi => by simp [hi]) (by simp)]
    simp; ring

/-- the projector on a basis vector -/
def basisProj (i : n) : Matrix n n ℂ := diagonal fun j => if j = i then 1 else 0

/-- random phases with probability D/(2D-1), computational basis otherwise -/
def phaseFrame : Frame n (2 * Fintype.card n - 1) := by
  classical
  have hn := cardC_ne (n := n)
  have hp := cardR_pos (n := n)
  have h1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
  have hk : (0 : ℝ) < 2 * Fintype.card n - 1 := by linarith
  have hkC : (2 * (Fintype.card n : ℂ) - 1) ≠ 0 := by
    have := hk.ne'; intro h; apply this; exact_mod_cast h
  have hkC' : ((Fintype.card n : ℂ) * 2 - 1) ≠ 0 := by rwa [mul_comm]
  have h4 : (4 : ℂ) ^ Fintype.card n ≠ 0 := pow_ne_zero _ (by norm_num)
  refine
  { Y := (n → ZMod 4) ⊕ n
    fin := inferInstance
    E := Sum.elim (fun f => (((Fintype.card n : ℝ) ^ 2 / ((2 * Fintype.card n - 1) * 4 ^ Fintype.card n) : ℝ) : ℂ) • phaseProj f)
      (fun i => ((((Fintype.card n : ℝ) - 1) / (2 * Fintype.card n - 1) : ℝ) : ℂ) • basisProj i)
    F := Sum.elim (fun f => (((2 * Fintype.card n - 1 : ℝ)) : ℂ) • phaseProj f)
      (fun i => (((2 * Fintype.card n - 1) / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • (basisProj i - 1))
    E_psd := ?_, E_sum := ?_, F_norm := ?_, recon := ?_ }
  · rintro (f | i)
    · exact (ketbra_psd _).smul (Complex.zero_le_real.2 (by positivity))
    · refine Matrix.PosSemidef.smul (Matrix.PosSemidef.diagonal fun j => ?_) (Complex.zero_le_real.2 (div_nonneg (by linarith) hk.le))
      dsimp only; split_ifs <;> simp
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.smul_sum]
    have a : ∑ f : n → ZMod 4, phaseProj f = ((4 : ℂ) ^ Fintype.card n / Fintype.card n) • 1 := by
      ext k l
      rw [Matrix.sum_apply]
      have : ∀ f : n → ZMod 4, phaseProj f k l = 1 / (Fintype.card n : ℂ) * e4 (f k - f l + f k - f k) := fun f => by
        rw [phaseProj_apply, add_sub_cancel_right]; ring
      simp_rw [this]
      rw [← Finset.mul_sum, phase_moment, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases h : k = l
      · simp [h]; ring
      · simp [h, Ne.symm h]
    have b : ∑ i : n, basisProj i = (1 : Matrix n n ℂ) := by
      ext k l
      rw [Matrix.sum_apply]
      simp only [basisProj, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases h : k = l <;> simp [h]
    rw [a, b, smul_smul, ← add_smul]
    convert one_smul ℂ (1 : Matrix n n ℂ) using 2
    push_cast; field_simp
    try ring
  · rintro (f | i)
    · refine ⟨_, 0, (ketbra_psd _).smul (Complex.zero_le_real.2 hk.le), .zero, (sub_zero _).symm, ?_⟩
      have := phaseProj_trace f
      rw [phaseProj] at this
      rw [Matrix.trace_smul, this, smul_eq_mul, mul_one, Complex.ofReal_re]; simp
    · rcases h1.eq_or_lt with h | h
      · have z : (((2 * Fintype.card n - 1) / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • (basisProj i - 1 : Matrix n n ℂ) = 0 := by
          rw [← h]; simp
        simp only [Sum.elim_inr]
        rw [z]; exact TN.zero.mono hk.le
      · have hm : 0 < (Fintype.card n : ℝ) - 1 := by linarith
        refine ⟨0, (((2 * Fintype.card n - 1) / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • (1 - basisProj i), .zero, ?_, ?_, ?_⟩
        · refine Matrix.PosSemidef.smul ?_ (Complex.zero_le_real.2 (by positivity))
          have : (1 : Matrix n n ℂ) - basisProj i = diagonal fun j => if j = i then 0 else 1 := by
            ext k l; by_cases h : k = l <;> by_cases h' : k = i <;> simp_all [basisProj, Matrix.one_apply, Matrix.diagonal_apply]
          rw [this]
          refine Matrix.PosSemidef.diagonal fun j => ?_
          dsimp only; split_ifs <;> simp
        · simp only [Sum.elim_inr]; rw [zero_sub, ← smul_neg, neg_sub]
        · have t : (1 - basisProj i : Matrix n n ℂ).trace = (((Fintype.card n : ℝ) - 1 : ℝ) : ℂ) := by
            rw [Matrix.trace_sub, Matrix.trace_one, basisProj, Matrix.trace_diagonal]; simp
          rw [Matrix.trace_smul, t, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re, div_mul_cancel₀ _ hm.ne']; simp
  · intro X
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.smul_mul, Matrix.trace_smul, smul_smul, smul_eq_mul]
    have a : ∑ f : n → ZMod 4, (((((Fintype.card n : ℝ) ^ 2 / ((2 * Fintype.card n - 1) * 4 ^ Fintype.card n) : ℝ) : ℂ) * (phaseProj f * X).trace)
        * (((2 * Fintype.card n - 1 : ℝ)) : ℂ)) • phaseProj f = X + X.trace • 1 - diagonal fun i => X i i := by
      have : ∀ f : n → ZMod 4, (((((Fintype.card n : ℝ) ^ 2 / ((2 * Fintype.card n - 1) * 4 ^ Fintype.card n) : ℝ) : ℂ) * (phaseProj f * X).trace)
        * (((2 * Fintype.card n - 1 : ℝ)) : ℂ)) • phaseProj f
          = ((Fintype.card n : ℂ) ^ 2 / 4 ^ Fintype.card n) • ((phaseProj f * X).trace • phaseProj f) := fun f => by
        rw [smul_smul]; congr 1; push_cast; field_simp
      simp_rw [this]
      rw [← Finset.smul_sum, phase_average, smul_smul]
      convert one_smul ℂ _ using 2
      field_simp
    have t : ∀ i : n, (basisProj i * X).trace = X i i := fun i => by
      simp [basisProj, Matrix.trace, Matrix.diagonal_mul]
    have b : ∑ i : n, (((((Fintype.card n : ℝ) - 1) / (2 * Fintype.card n - 1) : ℝ) : ℂ) * (basisProj i * X).trace
        * (((2 * Fintype.card n - 1) / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ)) • (basisProj i - 1 : Matrix n n ℂ)
        = (diagonal fun i => X i i) - X.trace • 1 := by
      rcases h1.eq_or_lt with h | h
      · have c1 : Fintype.card n = 1 := by exact_mod_cast h.symm
        have : Subsingleton n := Fintype.card_le_one_iff_subsingleton.1 c1.le
        ext k l
        obtain rfl := Subsingleton.elim k l
        have u : (Finset.univ : Finset n) = {k} := by ext z; simp [Subsingleton.elim z k]
        simp [← h, Matrix.trace, u]
      · have hm : ((Fintype.card n : ℂ) - 1) ≠ 0 := by
          have : (Fintype.card n : ℝ) - 1 ≠ 0 := by linarith
          intro h'; apply this; exact_mod_cast h'
        have : ∀ i : n, (((((Fintype.card n : ℝ) - 1) / (2 * Fintype.card n - 1) : ℝ) : ℂ) * (basisProj i * X).trace
            * (((2 * Fintype.card n - 1) / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ)) • (basisProj i - 1 : Matrix n n ℂ)
            = X i i • basisProj i - X i i • 1 := fun i => by
          rw [t, ← smul_sub]; congr 1; push_cast; field_simp
        simp_rw [this]
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
        congr 1
        ext k l
        rw [Matrix.sum_apply]
        by_cases h : k = l <;> simp [basisProj, Matrix.diagonal_apply, h]
    rw [a, b]; abel
end PhaseFrame

/-! ### Causal devices that use one weight n times -/

/-- n uses: the labels (c_1, (c_2, (..., ()))) of n copies of C = data x output -/
@[reducible] def Uses (C : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => C × Uses C n

instance Uses.fintype (C : Type) [Fintype C] : ∀ n, Fintype (Uses C n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => @instFintypeProd _ _ _ (Uses.fintype C n)

instance Uses.decEq (C : Type) [DecidableEq C] : ∀ n, DecidableEq (Uses C n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => @instDecidableEqProd _ _ _ (Uses.decEq C n)

section Device
variable {R R' C U P A B : Type} [Fintype R] [DecidableEq R] [Fintype R'] [DecidableEq R'] [Fintype C] [DecidableEq C]
  [Fintype U] [DecidableEq U] [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- partial trace over the second factor -/
def trSnd (W : Matrix (R × U) (R × U) ℂ) : Matrix R R ℂ := fun r r' => ∑ u, W (r, u) (r', u)

/-- the first use: trace out the later ones -/
def firstUse (ω : Matrix (R × (C × U)) (R × (C × U)) ℂ) : Matrix (R × C) (R × C) ℂ :=
  fun x y => ∑ u, ω (x.1, x.2, u) (y.1, y.2, u)

/-- apply the operator E to the first use and trace it out -/
def cond (E : Matrix C C ℂ) (ω : Matrix (R × (C × U)) (R × (C × U)) ℂ) : Matrix (R × U) (R × U) ℂ :=
  fun x y => ∑ c, ∑ d, E d c * ω (x.1, c, x.2) (y.1, d, y.2)

/-- regard the first use as part of the side system -/
def assoc (ω : Matrix (R × (C × U)) (R × (C × U)) ℂ) : Matrix ((R × C) × U) ((R × C) × U) ℂ :=
  fun x y => ω (x.1.1, x.1.2, x.2) (y.1.1, y.1.2, y.2)

/-- the output of a use is produced by a channel: without its output, the input is maximally mixed and independent
of everything that was there before -/
def CausalUse (W : Matrix (R × (A × B)) (R × (A × B)) ℂ) : Prop :=
  ∀ r r' i j, ∑ b, W (r, i, b) (r', j, b) = if i = j then trSnd W r r' / Fintype.card A else 0

/-- the Choi state of a causal device with side system R and n uses, all of whose uses obey the linear law S
(S = everything: no law; S = covariant matrices: symmetric at every use) -/
def Device (S : Submodule ℂ (Matrix (A × B) (A × B) ℂ)) : ∀ (n : ℕ) {R : Type} [Fintype R],
    Matrix (R × Uses (A × B) n) (R × Uses (A × B) n) ℂ → Prop
  | 0, _, _, _ => True
  | n + 1, _, _, ω => CausalUse (firstUse ω) ∧ (∀ r r' u u', (fun c d => ω (r, c, u) (r', d, u')) ∈ S) ∧ Device S n (assoc ω)

/-- the joint state of the weight and of use j -/
def marg : ∀ (n : ℕ), Matrix (P × Uses C n) (P × Uses C n) ℂ → Fin n → Matrix (P × C) (P × C) ℂ
  | 0, _ => fun j => j.elim0
  | n + 1, ω => Fin.cons (firstUse ω) (marg n (cond 1 ω))

/-- a linear operation on the side system -/
def side (L : R' → R' → R → R → ℂ) (ω : Matrix (R × U) (R × U) ℂ) : Matrix (R' × U) (R' × U) ℂ :=
  fun x y => ∑ r, ∑ r', L x.1 y.1 r r' * ω (r, x.2) (r', y.2)

theorem firstUse_side (L : R' → R' → R → R → ℂ) (ω : Matrix (R × (C × U)) (R × (C × U)) ℂ) :
    firstUse (side L ω) = side L (firstUse ω) := by
  ext ⟨r, c⟩ ⟨r', d⟩
  simp only [firstUse, side, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_comm

theorem trSnd_side (L : R' → R' → R → R → ℂ) (W : Matrix (R × U) (R × U) ℂ) (r r' : R') :
    trSnd (side L W) r r' = ∑ s, ∑ s', L r r' s s' * trSnd W s s' := by
  simp only [trSnd, side, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_comm

theorem CausalUse.side {W : Matrix (R × (A × B)) (R × (A × B)) ℂ} (h : CausalUse W) (L : R' → R' → R → R → ℂ) :
    CausalUse (Qcat.side L W) := by
  intro r r' i j
  rw [trSnd_side]
  simp only [Qcat.side]
  rw [Finset.sum_comm]
  have : ∀ s, ∑ b, ∑ s', L r r' s s' * W (s, i, b) (s', j, b)
      = ∑ s', L r r' s s' * (if i = j then trSnd W s s' / Fintype.card A else 0) := fun s => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s' _ => by rw [← Finset.mul_sum, h]
  rw [Finset.sum_congr rfl fun s _ => this s]
  split_ifs
  · simp only [Finset.sum_div, mul_div_assoc]
  · simp

theorem slice_side (S : Submodule ℂ (Matrix C C ℂ)) {ω : Matrix (R × (C × U)) (R × (C × U)) ℂ}
    (h : ∀ r r' u u', (fun c d => ω (r, c, u) (r', d, u')) ∈ S) (L : R' → R' → R → R → ℂ) (r r' : R') (u u' : U) :
    (fun c d => side L ω (r, c, u) (r', d, u')) ∈ S := by
  have : (fun c d => side L ω (r, c, u) (r', d, u'))
      = ∑ s, ∑ s', L r r' s s' • (fun c d => ω (s, c, u) (s', d, u') : Matrix C C ℂ) := by
    funext c d
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_apply, Finset.sum_apply]; rfl
  rw [this]
  exact S.sum_mem fun s _ => S.sum_mem fun s' _ => S.smul_mem _ (h s s' u u')

theorem assoc_side (L : R' → R' → R → R → ℂ) (ω : Matrix (R × (C × U)) (R × (C × U)) ℂ) :
    assoc (side L ω) = side (fun x y z w => if x.2 = z.2 ∧ y.2 = w.2 then L x.1 y.1 z.1 w.1 else 0) (assoc ω) := by
  ext ⟨⟨r, c⟩, u⟩ ⟨⟨r', d⟩, u'⟩
  show ∑ s, ∑ s', L r r' s s' * ω (s, c, u) (s', d, u') = ∑ z : R × C, ∑ w : R × C, _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single c (fun c' _ hc => by simp [Ne.symm hc]) (by simp), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [Finset.sum_eq_single d (fun d' _ hd => by simp [Ne.symm hd]) (by simp)]
  simp [assoc]

/-- operations on the side system do not spoil causality or the law -/
theorem Device.side {S : Submodule ℂ (Matrix (A × B) (A × B) ℂ)} : ∀ (n : ℕ) {R R' : Type} [Fintype R] [Fintype R']
    (L : R' → R' → R → R → ℂ) (ω : Matrix (R × Uses (A × B) n) (R × Uses (A × B) n) ℂ), Device S n ω → Device S n (Qcat.side L ω)
  | 0, _, _, _, _, _, _, _ => trivial
  | n + 1, R, R', _, _, L, ω, ⟨h1, h2, h3⟩ => by
    classical
    refine ⟨?_, slice_side (U := Uses (A × B) n) S h2 L, ?_⟩
    · have := firstUse_side (U := Uses (A × B) n) L ω
      exact this ▸ h1.side L
    · have := assoc_side (U := Uses (A × B) n) L ω
      exact this ▸ Device.side n _ _ h3

theorem cond_eq_side (E : Matrix C C ℂ) (ω : Matrix (R × (C × U)) (R × (C × U)) ℂ) :
    cond E ω = side (fun x y z w => if x = z.1 ∧ y = w.1 then E w.2 z.2 else 0) (assoc ω) := by
  ext ⟨r, u⟩ ⟨r', u'⟩
  show ∑ c, ∑ d, E d c * ω (r, c, u) (r', d, u') = ∑ z : R × C, ∑ w : R × C, _
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r (fun s _ hs => by simp [Ne.symm hs]) (by simp)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single r' (fun s _ hs => by simp [Ne.symm hs]) (by simp)]
  simp [assoc]

theorem Device.cond {S : Submodule ℂ (Matrix (A × B) (A × B) ℂ)} {n : ℕ} {ω : Matrix (P × Uses (A × B) (n + 1)) (P × Uses (A × B) (n + 1)) ℂ}
    (h : Device S (n + 1) ω) (E : Matrix (A × B) (A × B) ℂ) : Device S n (Qcat.cond (U := Uses (A × B) n) E ω) := by
  have := cond_eq_side (U := Uses (A × B) n) E ω
  exact this ▸ Device.side n _ _ h.2.2

omit [DecidableEq R] [DecidableEq C] [DecidableEq U] in
theorem firstUse_psd {ω : Matrix (R × (C × U)) (R × (C × U)) ℂ} (h : ω.PosSemidef) : (firstUse ω).PosSemidef := by
  have : firstUse ω = ∑ u, ω.submatrix (fun x : R × C => (x.1, x.2, u)) (fun x => (x.1, x.2, u)) := by
    ext x y; simp [firstUse, Matrix.sum_apply]
  rw [this]; exact Matrix.posSemidef_sum _ fun u _ => h.submatrix _

theorem cond_psd {ω : Matrix (R × (C × U)) (R × (C × U)) ℂ} (h : ω.PosSemidef) {E : Matrix C C ℂ} (hE : E.PosSemidef) :
    (cond E ω).PosSemidef := by
  obtain ⟨K, rfl⟩ := exists_sqrt hE
  obtain ⟨M, rfl⟩ := exists_sqrt h
  let N : Matrix (C × (R × (C × U))) (R × U) ℂ := fun kz x => ∑ c, star (K kz.1 c) * M kz.2 (x.1, c, x.2)
  have : cond (Kᴴ * K) (Mᴴ * M) = Nᴴ * N := by
    ext ⟨r, u⟩ ⟨r', u'⟩
    have l : ∀ c d : C, (Kᴴ * K) d c * (Mᴴ * M) (r, c, u) (r', d, u')
        = ∑ k, ∑ z, K k c * star (M z (r, c, u)) * (star (K k d) * M z (r', d, u')) := fun c d => by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]; ring
    have rr : ∀ k z, star (N (k, z) (r, u)) * N (k, z) (r', u')
        = ∑ c, ∑ d, K k c * star (M z (r, c, u)) * (star (K k d) * M z (r', d, u')) := fun k z => by
      show star (∑ c, star (K k c) * M z (r, c, u)) * (∑ d, star (K k d) * M z (r', d, u')) = _
      rw [star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [star_mul', star_star]
    have right : (Nᴴ * N) (r, u) (r', u') = ∑ k, ∑ z, star (N (k, z) (r, u)) * N (k, z) (r', u') := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]; rfl
    rw [right]
    show ∑ c, ∑ d, (Kᴴ * K) d c * (Mᴴ * M) (r, c, u) (r', d, u') = _
    calc _ = ∑ c, ∑ d, ∑ k, ∑ z, K k c * star (M z (r, c, u)) * (star (K k d) * M z (r', d, u')) :=
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => l c d
      _ = ∑ c, ∑ k, ∑ d, ∑ z, K k c * star (M z (r, c, u)) * (star (K k d) * M z (r', d, u')) :=
          Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ k, ∑ c, ∑ d, ∑ z, K k c * star (M z (r, c, u)) * (star (K k d) * M z (r', d, u')) := Finset.sum_comm
      _ = ∑ k, ∑ c, ∑ z, ∑ d, K k c * star (M z (r, c, u)) * (star (K k d) * M z (r', d, u')) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ k, ∑ z, ∑ c, ∑ d, K k c * star (M z (r, c, u)) * (star (K k d) * M z (r', d, u')) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => (rr k z).symm
  rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self _

/-! ### Mixtures of classical-weight form, not normalized -/

/-- sigma = sum_y rho_y @ N_y with rho_y ≥ 0, sum_y rho_y = R and channels N_y that obey the law S -/
def CW (S : Submodule ℂ (Matrix (A × B) (A × B) ℂ)) (Q : Matrix P P ℂ) (σ : Matrix (P × (A × B)) (P × (A × B)) ℂ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (ρ : Y → Matrix P P ℂ) (N : Y → Matrix (A × B) (A × B) ℂ), (∀ y, (ρ y).PosSemidef) ∧
    (∀ y, IsChoi (N y) 1) ∧ (∀ y, N y ∈ S) ∧ ∑ y, ρ y = Q ∧ σ = ∑ y, ρ y ⊗ₖ N y

variable {S : Submodule ℂ (Matrix (A × B) (A × B) ℂ)}

theorem CW.zero : CW (P := P) S 0 0 := ⟨Empty, inferInstance, fun _ => 0, fun _ => 0, nofun, nofun, nofun, by simp, by simp⟩

theorem CW.sum {ι : Type} [Fintype ι] {Q : ι → Matrix P P ℂ} {σ : ι → Matrix (P × (A × B)) (P × (A × B)) ℂ}
    (h : ∀ i, CW S (Q i) (σ i)) : CW S (∑ i, Q i) (∑ i, σ i) := by
  choose Y fin ρ N h1 h2 h3 h4 h5 using h
  refine ⟨Σ i, Y i, inferInstance, fun x => ρ x.1 x.2, fun x => N x.1 x.2, fun x => h1 _ _, fun x => h2 _ _, fun x => h3 _ _, ?_, ?_⟩
  · rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun i _ => h4 i
  · rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun i _ => h5 i

theorem CW.smul {Q : Matrix P P ℂ} {σ : Matrix (P × (A × B)) (P × (A × B)) ℂ} (h : CW S Q σ) {r : ℝ} (hr : 0 ≤ r) :
    CW S ((r : ℂ) • Q) ((r : ℂ) • σ) := by
  obtain ⟨Y, _, ρ, N, h1, h2, h3, rfl, rfl⟩ := h
  refine ⟨Y, inferInstance, fun y => (r : ℂ) • ρ y, N, fun y => (h1 y).smul (Complex.zero_le_real.2 hr), h2, h3, ?_, ?_⟩
  · rw [Finset.smul_sum]
  · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun y _ => (Matrix.smul_kronecker _ _ _).symm

/-! ### Marginals -/

theorem cond_sum {Y : Type} [Fintype Y] (E : Y → Matrix C C ℂ) (ω : Matrix (R × (C × U)) (R × (C × U)) ℂ) :
    cond (∑ y, E y) ω = ∑ y, cond (E y) ω := by
  ext x z
  rw [Matrix.sum_apply]
  show ∑ c, ∑ d, (∑ y, E y) d c * ω (x.1, c, x.2) (z.1, d, z.2) = ∑ y, ∑ c, ∑ d, E y d c * ω (x.1, c, x.2) (z.1, d, z.2)
  calc _ = ∑ c, ∑ d, ∑ y, E y d c * ω (x.1, c, x.2) (z.1, d, z.2) :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [Matrix.sum_apply, Finset.sum_mul]
    _ = ∑ c, ∑ y, ∑ d, E y d c * ω (x.1, c, x.2) (z.1, d, z.2) := Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem trSnd_sum {Y : Type} [Fintype Y] (W : Y → Matrix (R × U) (R × U) ℂ) : trSnd (∑ y, W y) = ∑ y, trSnd (W y) := by
  ext r r'; simp only [trSnd, Matrix.sum_apply]; exact Finset.sum_comm

theorem trSnd_trace (W : Matrix (R × U) (R × U) ℂ) : (trSnd W).trace = W.trace := by
  simp [trSnd, Matrix.trace, Fintype.sum_prod_type]

theorem trSnd_psd {W : Matrix (R × U) (R × U) ℂ} (h : W.PosSemidef) : (trSnd W).PosSemidef := by
  have : trSnd W = ∑ u, W.submatrix (fun r : R => (r, u)) (fun r => (r, u)) := by
    ext x y; simp [trSnd, Matrix.sum_apply]
  rw [this]; exact Matrix.posSemidef_sum _ fun u _ => h.submatrix _

theorem marg_sum {Y : Type} [Fintype Y] : ∀ (n : ℕ) (ω : Y → Matrix (P × Uses C n) (P × Uses C n) ℂ) (j : Fin n),
    marg n (∑ y, ω y) j = ∑ y, marg n (ω y) j
  | 0, _, j => j.elim0
  | n + 1, ω, j => by
    refine Fin.cases ?_ (fun j => ?_) j
    · show firstUse (U := Uses C n) (∑ y, ω y) = ∑ y, firstUse (U := Uses C n) (ω y)
      ext x z
      simp only [firstUse, Matrix.sum_apply]
      exact Finset.sum_comm
    · show marg n (cond (U := Uses C n) 1 (∑ y, ω y)) j = ∑ y, marg n (cond (U := Uses C n) 1 (ω y)) j
      rw [← marg_sum n]
      congr 1
      ext x z
      simp only [cond, Matrix.sum_apply, Finset.mul_sum]
      calc _ = ∑ c, ∑ y, ∑ d, (1 : Matrix C C ℂ) d c * ω y (x.1, c, x.2) (z.1, d, z.2) :=
            Finset.sum_congr rfl fun c _ => Finset.sum_comm
        _ = _ := Finset.sum_comm

/-! ### One use: rounding to classical-weight form -/

/-- energy Tr(Q²)/Tr(Q) -/
def energy (Q : Matrix P P ℂ) : ℝ := (Q * Q).trace.re / Q.trace.re

/-- the block of W at (r, r') -/
def slice (W : Matrix (R × C) (R × C) ℂ) (r r' : R) : Matrix C C ℂ := fun c d => W (r, c) (r', d)

theorem slice_apply (W : Matrix (R × C) (R × C) ℂ) (r r' : R) (c d : C) : slice W r r' c d = W (r, c) (r', d) := rfl

/-- the operator left on the side system by the effect E on the use -/
def left (E : Matrix C C ℂ) (W : Matrix (R × C) (R × C) ℂ) : Matrix R R ℂ := fun r r' => (E * slice W r r').trace

theorem left_firstUse (E : Matrix C C ℂ) (ω : Matrix (R × (C × U)) (R × (C × U)) ℂ) : left E (firstUse ω) = trSnd (cond E ω) := by
  ext r r'
  calc _ = ∑ d, ∑ c, E d c * ∑ u, ω (r, c, u) (r', d, u) := rfl
    _ = ∑ d, ∑ c, ∑ u, E d c * ω (r, c, u) (r', d, u) :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => Finset.mul_sum _ _ _
    _ = ∑ c, ∑ d, ∑ u, E d c * ω (r, c, u) (r', d, u) := Finset.sum_comm
    _ = ∑ c, ∑ u, ∑ d, E d c * ω (r, c, u) (r', d, u) := Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem psd_zero {M : Matrix R R ℂ} (h : M.PosSemidef) (t : M.trace.re = 0) : M = 0 :=
  h.trace_eq_zero_iff.1 (by rw [← trace_ofReal h, t]; simp)

/-- a use that is measured with an invertible measurement is close to classical-weight form, up to the gain of energy -/
theorem round_one {κ : ℝ} (hκ : 0 ≤ κ) (fr : Frame (A × B) κ) {W : Matrix (P × (A × B)) (P × (A × B)) ℂ} (hW : W.PosSemidef)
    (hc : CausalUse W) (hS : ∀ r r', slice W r r' ∈ S) (hl : ∀ y, (left (fr.E y) W).PosSemidef)
    (hsum : ∑ y, left (fr.E y) W = trSnd W) {μ : ℝ} (hμ : 0 < μ) :
    ∃ σ, CW S (trSnd W) σ ∧ TN (W - σ) (κ * Real.sqrt (Fintype.card P)
      * (μ * (trSnd W).trace.re + (∑ y, energy (left (fr.E y) W) - energy (trSnd W)) / μ) / 2) := by
  set Q := trSnd W with hQ
  have Qpsd : Q.PosSemidef := trSnd_psd hW
  set t := Q.trace.re with ht
  set L := fun y => left (fr.E y) W with hL
  rcases (trace_re_nonneg Qpsd).eq_or_lt with h0 | h0
  · have Q0 : Q = 0 := psd_zero Qpsd h0.symm
    have W0 : W = 0 := psd_zero hW (by rw [← trSnd_trace, ← hQ, ← ht]; exact h0.symm)
    have L0 : ∀ y, L y = 0 := fun y => by
      ext r r'; simp [hL, left, slice, W0, Matrix.trace, Matrix.mul_apply]
    refine ⟨0, by rw [Q0]; exact CW.zero, ?_⟩
    have : (κ * Real.sqrt (Fintype.card P) * (μ * t + (∑ y, energy (left (fr.E y) W) - energy Q) / μ) / 2) = 0 := by
      have e1 : ∀ y, energy (left (fr.E y) W) = 0 := fun y => by
        have := L0 y; simp only [hL] at this; rw [this]; simp [energy]
      rw [Finset.sum_congr rfl fun y _ => e1 y]
      simp [Q0, energy, ht]
    rw [this, W0, sub_zero]; exact TN.zero
  -- the averaged channel of this use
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
  have EN : ∀ y, (fr.E y * N).trace = ((s y / t : ℝ) : ℂ) := fun y => by
    have : (L y).trace = (fr.E y * ∑ r, slice W r r).trace := by
      rw [Finset.mul_sum, Matrix.trace_sum]; rfl
    rw [hN, Matrix.mul_smul, Matrix.trace_smul, ← this, Ltr, smul_eq_mul, ← Complex.ofReal_mul]; congr 1; ring
  set Z := fun y => L y - ((s y / t : ℝ) : ℂ) • Q with hZ
  have dec : W - Q ⊗ₖ N = ∑ y, Z y ⊗ₖ fr.F y := by
    ext ⟨r, c⟩ ⟨r', d⟩
    have a := congrFun (congrFun (fr.recon (slice W r r')) c) d
    have b := congrFun (congrFun (fr.recon N) c) d
    rw [Matrix.sum_apply] at a b
    rw [slice_apply] at a
    rw [Matrix.sub_apply, kroneckerMap_apply, a, b, Matrix.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Matrix.smul_apply, kroneckerMap_apply, hZ, Matrix.sub_apply, smul_eq_mul, EN, hL, left]
    ring
  have QQ : (Q * Q).trace.re = t * energy Q := by rw [energy, ← ht, mul_div_cancel₀ _ h0.ne']
  have Zbound : ∀ y, TN (Z y) (Real.sqrt (Fintype.card P) * (μ * s y + (energy (L y) - 2 * (L y * Q).trace.re / t + s y * energy Q / t) / μ) / 2) := by
    intro y
    have Zh : (Z y).IsHermitian := by
      refine (hl y).isHermitian.sub ?_
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Qpsd.isHermitian.eq]; congr 1
    rcases (s0 y).eq_or_lt with h | h
    · have l0 : L y = 0 := psd_zero (hl y) h.symm
      have z0 : Z y = 0 := by simp only [hZ, l0, ← h]; simp
      rw [z0, l0, ← h]; simpa [energy] using (TN.zero (n := P))
    · refine (TN_hilbertSchmidt Zh hμ h).mono (le_of_eq ?_)
      have zz : (Z y * Z y).trace.re = s y * (energy (L y) - 2 * (L y * Q).trace.re / t + s y * energy Q / t) := by
        have c1 : (Q * L y).trace = (L y * Q).trace := Matrix.trace_mul_comm _ _
        have e1 : (L y * L y).trace.re = s y * energy (L y) := by rw [energy]; show _ = s y * (_ / s y); rw [mul_div_cancel₀ _ h.ne']
        have : (Z y * Z y).trace = (L y * L y).trace - ((2 * (s y / t) : ℝ) : ℂ) * (L y * Q).trace + (((s y / t) ^ 2 : ℝ) : ℂ) * (Q * Q).trace := by
          simp only [hZ, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, c1]
          push_cast; ring
        rw [this, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, e1, QQ]
        field_simp
      rw [zz]; field_simp
  rw [dec]
  have nonneg : ∀ y, 0 ≤ Real.sqrt (Fintype.card P) * (μ * s y + (energy (L y) - 2 * (L y * Q).trace.re / t + s y * energy Q / t) / μ) / 2 := fun y => by
    obtain ⟨p, q, hp, hq, _, h⟩ := Zbound y
    exact (add_nonneg (trace_re_nonneg hp) (trace_re_nonneg hq)).trans h
  refine (TN.sum Finset.univ fun y _ => (Zbound y).kronecker (fr.F_norm y) (nonneg y)).mono (le_of_eq ?_)
  have cross : ∑ y, (L y * Q).trace.re = t * energy Q := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hsum, QQ]
  have t0 := h0.ne'
  have m0 := hμ.ne'
  rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ssum, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, cross, ← Finset.sum_div, ← Finset.sum_mul, ssum]
  have k : t * energy Q / t = energy Q := by rw [mul_div_assoc, mul_comm, div_mul_cancel₀ _ t0]
  have k2 : 2 * (t * energy Q) / t = 2 * energy Q := by rw [mul_div_assoc, k]
  rw [k, k2]
  show _ = κ * Real.sqrt (Fintype.card P) * (μ * t + (∑ y, energy (L y) - energy Q) / μ) / 2
  ring

/-! ### All the uses -/

theorem energy_le {Q : Matrix P P ℂ} (h : Q.PosSemidef) : energy Q ≤ Q.trace.re := by
  have t0 := trace_re_nonneg h
  rcases t0.eq_or_lt with h0 | h0
  · rw [energy, ← h0]; simp
  · rw [energy, div_le_iff₀ h0]
    obtain ⟨U, hU, _, e⟩ := spectral h.isHermitian
    have sq : (Q * Q).trace.re = ∑ i, h.isHermitian.eigenvalues i ^ 2 := by
      have e2 : Q * Q = U * diagonal (fun i => ((h.isHermitian.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
        conv_lhs => rw [e]
        rw [show U * diagonal (fun i => (h.isHermitian.eigenvalues i : ℂ)) * Uᴴ * (U * diagonal (fun i => (h.isHermitian.eigenvalues i : ℂ)) * Uᴴ)
          = U * (diagonal (fun i => (h.isHermitian.eigenvalues i : ℂ)) * (Uᴴ * U) * diagonal (fun i => (h.isHermitian.eigenvalues i : ℂ))) * Uᴴ by
            simp only [Matrix.mul_assoc], hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        congr 3; funext i; push_cast; ring
      rw [e2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re]
    have tr : Q.trace.re = ∑ i, h.isHermitian.eigenvalues i := by
      have := congrArg Complex.re h.isHermitian.trace_eq_sum_eigenvalues
      rw [this, Complex.re_sum]; rfl
    rw [sq, tr, ← _root_.sq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => h.eigenvalues_nonneg i

/-- for every device there are classical-weight forms sigma_j, with the same weight marginal and parts that obey S, such that
the uses are close to them on average (mu is optimized at the end) -/
theorem round_all {κ : ℝ} (hκ : 0 ≤ κ) (fr : Frame (A × B) κ) {μ : ℝ} (hμ : 0 < μ) :
    ∀ (n : ℕ) (ω : Matrix (P × Uses (A × B) n) (P × Uses (A × B) n) ℂ), ω.PosSemidef → Device S n ω →
    ∃ (σ : Fin n → Matrix (P × (A × B)) (P × (A × B)) ℂ) (b : Fin n → ℝ), (∀ j, CW S (trSnd ω) (σ j)) ∧
      (∀ j, TN (marg n ω j - σ j) (b j)) ∧
      ∑ j, b j ≤ κ * Real.sqrt (Fintype.card P) * (μ * n * (trSnd ω).trace.re + ((trSnd ω).trace.re - energy (trSnd ω)) / μ) / 2
  | 0, ω, hω, _ => by
    refine ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ?_⟩
    have := energy_le (trSnd_psd hω)
    have : 0 ≤ ((trSnd ω).trace.re - energy (trSnd ω)) / μ := div_nonneg (by linarith) hμ.le
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, mul_zero, zero_mul, zero_add]
    positivity
  | n + 1, ω, hω, hd => by
    let W : Matrix (P × (A × B)) (P × (A × B)) ℂ := firstUse (U := Uses (A × B) n) ω
    let cnd : fr.Y → Matrix (P × Uses (A × B) n) (P × Uses (A × B) n) ℂ := fun y => cond (U := Uses (A × B) n) (fr.E y) ω
    have Wpsd : W.PosSemidef := firstUse_psd (U := Uses (A × B) n) hω
    have cpsd : ∀ y, (cnd y).PosSemidef := fun y => cond_psd (U := Uses (A × B) n) hω (fr.E_psd y)
    have lft : ∀ y, left (fr.E y) W = trSnd (cnd y) := fun y => left_firstUse (U := Uses (A × B) n) (fr.E y) ω
    have tW : trSnd W = trSnd ω := by
      ext r r'
      show ∑ c : A × B, ∑ u : Uses (A × B) n, ω (r, c, u) (r', c, u) = ∑ z : (A × B) × Uses (A × B) n, ω (r, z) (r', z)
      exact (Fintype.sum_prod_type (fun z : (A × B) × Uses (A × B) n => ω (r, z) (r', z))).symm
    have one : ∑ y, cnd y = cond (U := Uses (A × B) n) 1 ω := by
      rw [← fr.E_sum]; exact (cond_sum (U := Uses (A × B) n) fr.E ω).symm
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
    obtain ⟨σ₁, h1, b1⟩ := round_one hκ fr Wpsd hd.1 WS (fun y => by rw [lft]; exact trSnd_psd (cpsd y))
      (by rw [← tsum]; exact Finset.sum_congr rfl fun y _ => lft y) hμ
    have ih := fun y => round_all hκ fr hμ n (cnd y) (cpsd y) (hd.cond (fr.E y))
    choose σ b hσ hb hs using ih
    refine ⟨Fin.cons σ₁ fun j => ∑ y, σ y j, Fin.cons (κ * Real.sqrt (Fintype.card P)
      * (μ * (trSnd W).trace.re + (∑ y, energy (left (fr.E y) W) - energy (trSnd W)) / μ) / 2) fun j => ∑ y, b y j, ?_, ?_, ?_⟩
    · refine Fin.cases ?_ fun j => ?_
      · rw [← tW]; exact h1
      · rw [← tW, ← tsum]; exact CW.sum fun y => hσ y j
    · refine Fin.cases ?_ fun j => ?_
      · exact b1
      · show TN (marg n (cond (U := Uses (A × B) n) 1 ω) j - ∑ y, σ y j) (∑ y, b y j)
        rw [← one, marg_sum, ← Finset.sum_sub_distrib]
        exact TN.sum _ fun y _ => hb y j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [Finset.sum_comm]
      have e1 : ∑ y, energy (left (fr.E y) W) = ∑ y, energy (trSnd (cnd y)) := Finset.sum_congr rfl fun y _ => by rw [lft]
      have e2 : ∑ y, (trSnd (cnd y)).trace.re = (trSnd W).trace.re := by rw [← Complex.re_sum, ← Matrix.trace_sum, tsum]
      refine (add_le_add le_rfl (Finset.sum_le_sum fun y _ => hs y)).trans (le_of_eq ?_)
      rw [e1, ← tW, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, e2]
      push_cast; ring

/-- from the unnormalized form to `ClassicalWeight` -/
theorem CW.normalize [Nonempty P] {σ : Matrix (P × (A × B)) (P × (A × B)) ℂ} (h : CW S (((1 / Fintype.card P : ℝ) : ℂ) • 1) σ) :
    Nonempty (ClassicalWeight (· ∈ S) σ) := by
  obtain ⟨Y, _, ρ, N, h1, h2, h3, h4, rfl⟩ := h
  have pc : (Fintype.card P : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have pr : (0 : ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
  set q : Y → ℝ := fun y => (ρ y).trace.re with hq
  have q0 : ∀ y, 0 ≤ q y := fun y => trace_re_nonneg (h1 y)
  have qt : ∀ y, (ρ y).trace = (q y : ℂ) := fun y => (trace_ofReal (h1 y)).symm
  set φ : Y → Matrix P P ℂ := fun y => if q y = 0 then ((1 / Fintype.card P : ℝ) : ℂ) • 1 else ((1 / q y : ℝ) : ℂ) • ρ y with hφ
  have back : ∀ y, ((q y : ℝ) : ℂ) • φ y = ρ y := fun y => by
    by_cases h : q y = 0
    · simp only [hφ, h, ite_true, Complex.ofReal_zero, zero_smul]; exact (psd_zero (h1 y) h).symm
    · simp only [hφ, h, ite_false, smul_smul, ← Complex.ofReal_mul]; rw [mul_one_div_cancel h]; simp
  refine ⟨{ Y := Y, fin := inferInstance, φ := φ, N := fun y => ((q y : ℝ) : ℂ) • N y, q := q, φ_psd := ?_, φ_trace := ?_, choi := ?_, q_sum := ?_, povm := ?_, parts := ?_, eq := ?_ }⟩
  · intro y
    by_cases h : q y = 0
    · simp only [hφ, h, ite_true]; exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by positivity))
    · simp only [hφ, h, ite_false]; exact (h1 y).smul (Complex.zero_le_real.2 (one_div_nonneg.2 (q0 y)))
  · intro y
    by_cases h : q y = 0
    · simp only [hφ, h, ite_true]; rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]; push_cast; field_simp
    · simp only [hφ, h, ite_false]; rw [Matrix.trace_smul, qt, smul_eq_mul, ← Complex.ofReal_mul, one_div_mul_cancel h, Complex.ofReal_one]
  · intro y
    refine ⟨(h2 y).psd.smul (Complex.zero_le_real.2 (q0 y)), fun i j => ?_⟩
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, (h2 y).trace_out]
    split_ifs
    · rw [← Complex.ofReal_mul]; congr 1; ring
    · simp
  · have := congrArg (fun M => (Matrix.trace M).re) h4
    simp only [Matrix.trace_sum, Complex.re_sum, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at this
    rw [show ∑ y, q y = _ from this, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re, one_div_mul_cancel pr.ne']
  · rw [← h4]; exact Finset.sum_congr rfl fun y _ => back y
  · exact fun y => S.smul_mem _ (h3 y)
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.kronecker_smul, ← Matrix.smul_kronecker, back]

theorem marg_psd : ∀ {n : ℕ} {ω : Matrix (P × Uses C n) (P × Uses C n) ℂ}, ω.PosSemidef → ∀ j, (marg n ω j).PosSemidef
  | 0, _, _, j => j.elim0
  | n + 1, ω, h, j => by
    refine Fin.cases ?_ (fun j => ?_) j
    · exact firstUse_psd (U := Uses C n) h
    · exact marg_psd (cond_psd (U := Uses C n) h .one) j

/-- **The sharing theorem, lower bound** (WT Theorem 1 for S = everything, Theorem 8 for S = covariant matrices).
Let a causal device obey the law S at every use. Then some classical-weight layer with parts in S is as close to the target J as
the average use of the device, up to (D - 1/2) sqrt((d_P - 1)/n), D = d_A d_B. No entropy is used in the proof -/
theorem sharing_lower [Nonempty A] [Nonempty B] (hP : 2 ≤ Fintype.card P) {n : ℕ} (hn : 0 < n)
    {ω : Matrix (P × Uses (A × B) n) (P × Uses (A × B) n) ℂ} (hω : ω.PosSemidef) (hd : Device S n ω)
    (hm : trSnd ω = ((1 / Fintype.card P : ℝ) : ℂ) • 1) {J : Matrix (P × (A × B)) (P × (A × B)) ℂ} (hJ : J.IsHermitian) :
    ∃ σ, Nonempty (ClassicalWeight (· ∈ S) σ) ∧ traceDist J σ ≤ (∑ j, traceDist J (marg n ω j)) / n
      + (Fintype.card A * Fintype.card B - 1 / 2) * Real.sqrt ((Fintype.card P - 1) / n) := by
  have : Nonempty P := Fintype.card_pos_iff.1 (by omega)
  set d : ℝ := (Fintype.card P : ℝ) with hdP
  have d2 : (2 : ℝ) ≤ d := by rw [hdP]; exact_mod_cast hP
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have D1 : (1 : ℝ) ≤ Fintype.card (A × B) := by exact_mod_cast Fintype.card_pos (α := A × B)
  set κ : ℝ := 2 * (Fintype.card (A × B) : ℝ) - 1 with hκ
  have κ0 : 0 ≤ κ := by linarith
  set r : ℝ := (1 - 1 / d) / n with hr
  have r0 : 0 < r := by
    have : 1 / d ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) d2
    exact div_pos (by linarith) n0
  have μ0 : 0 < Real.sqrt r := Real.sqrt_pos.2 r0
  obtain ⟨σ, b, h1, h2, h3⟩ := round_all (S := S) κ0 phaseFrame μ0 n ω hω hd
  have tr1 : (trSnd ω).trace.re = 1 := by
    rw [hm, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re,
      one_div_mul_cancel (by linarith)]
  have en : energy (trSnd ω) = 1 / d := by
    rw [energy, tr1, div_one, hm, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, ← hdP]
    field_simp
  rw [tr1, en] at h3
  have value : κ * Real.sqrt d * (Real.sqrt r * n * 1 + (1 - 1 / d) / Real.sqrt r) / 2 = n * (κ * Real.sqrt ((d - 1) / n)) := by
    have q := Real.mul_self_sqrt r0.le
    have e1 : (1 - 1 / d) / Real.sqrt r = n * Real.sqrt r := by
      rw [div_eq_iff μ0.ne', mul_assoc, q, hr]; field_simp
    have e2 : Real.sqrt ((d - 1) / n) = Real.sqrt d * Real.sqrt r := by
      rw [← Real.sqrt_mul (by linarith)]; congr 1; rw [hr]; field_simp
    rw [e1, e2]; ring
  rw [← hdP, value] at h3
  have inv0 : (0 : ℝ) ≤ 1 / n := by positivity
  refine ⟨((1 / n : ℝ) : ℂ) • ∑ j, σ j, CW.normalize ?_, ?_⟩
  · have := (CW.sum h1).smul inv0
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hm] at this
    convert this using 1
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
    congr 1
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast; field_simp
    rw [hdP, Complex.ofReal_natCast]
  have mh := marg_psd hω
  have dec : J - ((1 / n : ℝ) : ℂ) • ∑ j, σ j = ((1 / n : ℝ) : ℂ) • ∑ j, ((J - marg n ω j) + (marg n ω j - σ j)) := by
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [sub_add_sub_cancel, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; push_cast; rw [one_div_mul_cancel this, one_smul]
  have td0 : ∀ j, 0 ≤ traceDist J (marg n ω j) := fun j => by
    unfold traceDist; split_ifs
    · exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
    · exact le_rfl
  have tn := (TN.sum Finset.univ fun j _ => (TN_traceDist hJ (mh j).isHermitian).add (h2 j)).smul inv0
  rw [← dec, Finset.sum_add_distrib] at tn
  have le : 1 / (n : ℝ) * (∑ j, 2 * traceDist J (marg n ω j) + ∑ j, b j)
      ≤ 2 * ((∑ j, traceDist J (marg n ω j)) / n) + κ * Real.sqrt ((d - 1) / n) := by
    have h := mul_le_mul_of_nonneg_left h3 inv0
    have c : (1 / (n : ℝ)) * (n * (κ * Real.sqrt ((d - 1) / n))) = κ * Real.sqrt ((d - 1) / n) := by field_simp
    rw [c] at h
    rw [mul_add, ← Finset.mul_sum]
    refine add_le_add (le_of_eq ?_) h
    ring
  have tn' := TN.mono tn le
  have pos : 0 ≤ 2 * ((∑ j, traceDist J (marg n ω j)) / n) + κ * Real.sqrt ((d - 1) / n) := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => td0 j
    positivity
  refine (traceDist_le tn' pos).trans (le_of_eq ?_)
  rw [hκ, Fintype.card_prod]; push_cast; ring

/-! ### Upper bound: measure the weight once, then use the outcome -/

/-- n copies of a channel N -/
def copies (N : Matrix C C ℂ) : ∀ n, Matrix (Uses C n) (Uses C n) ℂ
  | 0 => fun _ _ => 1
  | n + 1 => fun x y => N x.1 y.1 * copies N n x.2 y.2

theorem copies_trace {N : Matrix C C ℂ} (h : N.trace = 1) : ∀ n, ∑ u, copies N n u u = 1
  | 0 => by show ∑ _u : Unit, (1 : ℂ) = 1; simp
  | n + 1 => by
    show ∑ u : C × Uses C n, N u.1 u.1 * copies N n u.2 u.2 = 1
    rw [Fintype.sum_prod_type]
    simp only
    rw [← Finset.sum_mul_sum, copies_trace h n, mul_one]; exact h

/-- side state times n copies -/
def prodState (ρ : Matrix R R ℂ) (N : Matrix C C ℂ) (n : ℕ) : Matrix (R × Uses C n) (R × Uses C n) ℂ :=
  fun x y => ρ x.1 y.1 * copies N n x.2 y.2

theorem copies_psd {N : Matrix C C ℂ} (h : N.PosSemidef) : ∀ n, (copies N n).PosSemidef
  | 0 => by
    have : copies N 0 = ketbra (fun _ => 1) := by ext x y; simp [copies, ketbra, vecMulVec_apply]
    rw [this]; exact ketbra_psd _
  | n + 1 => h.kronecker (copies_psd h n)

theorem prodState_device {N : Matrix (A × B) (A × B) ℂ} (hN : IsChoi N 1) (hS : N ∈ S) (tr : N.trace = 1) :
    ∀ (n : ℕ) {R : Type} [Fintype R] (ρ : Matrix R R ℂ), Device S n (prodState ρ N n)
  | 0, _, _, _ => trivial
  | n + 1, R, _, ρ => by
    classical
    have f : firstUse (U := Uses (A × B) n) (prodState ρ N (n + 1)) = ρ ⊗ₖ N := by
      ext ⟨r, c⟩ ⟨r', d⟩
      show ∑ u, ρ r r' * (N c d * copies N n u u) = ρ r r' * N c d
      rw [← Finset.mul_sum, ← Finset.mul_sum, copies_trace tr, mul_one]
    refine ⟨?_, fun r r' u u' => ?_, ?_⟩
    · rw [f]
      intro r r' i j
      have t : trSnd (ρ ⊗ₖ N) r r' = ρ r r' := by
        show ∑ c, ρ r r' * N c c = _
        rw [← Finset.mul_sum]; show ρ r r' * N.trace = _; rw [tr, mul_one]
      rw [t]
      show ∑ b, ρ r r' * N (i, b) (j, b) = _
      rw [← Finset.mul_sum, hN.trace_out]
      split_ifs
      · push_cast; ring
      · simp
    · have : (fun c d => prodState ρ N (n + 1) (r, c, u) (r', d, u')) = (ρ r r' * copies N n u u') • N := by
        funext c d
        show ρ r r' * (N c d * copies N n u u') = (ρ r r' * copies N n u u') * N c d
        ring
      rw [this]; exact S.smul_mem _ hS
    · have : assoc (U := Uses (A × B) n) (prodState ρ N (n + 1)) = prodState (ρ ⊗ₖ N) N n := by
        ext ⟨⟨r, c⟩, u⟩ ⟨⟨r', d⟩, u'⟩
        show ρ r r' * (N c d * copies N n u u') = (ρ r r' * N c d) * copies N n u u'
        ring
      exact this ▸ prodState_device hN hS tr n _

theorem prodState_marg {N : Matrix C C ℂ} (tr : N.trace = 1) (ρ : Matrix P P ℂ) : ∀ (n : ℕ) (j : Fin n), marg n (prodState ρ N n) j = ρ ⊗ₖ N
  | 0, j => j.elim0
  | n + 1, j => by
    refine Fin.cases ?_ (fun j => ?_) j
    · show firstUse (U := Uses C n) (prodState ρ N (n + 1)) = _
      ext ⟨r, c⟩ ⟨r', d⟩
      show ∑ u, ρ r r' * (N c d * copies N n u u) = ρ r r' * N c d
      rw [← Finset.mul_sum, ← Finset.mul_sum, copies_trace tr, mul_one]
    · show marg n (cond (U := Uses C n) 1 (prodState ρ N (n + 1))) j = _
      have : cond (U := Uses C n) 1 (prodState ρ N (n + 1)) = prodState ρ N n := by
        ext ⟨r, u⟩ ⟨r', u'⟩
        show ∑ c, ∑ d, (1 : Matrix C C ℂ) d c * (ρ r r' * (N c d * copies N n u u')) = ρ r r' * copies N n u u'
        have : ∀ c, ∑ d, (1 : Matrix C C ℂ) d c * (ρ r r' * (N c d * copies N n u u')) = N c c * (ρ r r' * copies N n u u') := fun c => by
          rw [Finset.sum_eq_single c (fun d _ h => by simp [Matrix.one_apply, h]) (by simp)]; simp; ring
        rw [Finset.sum_congr rfl fun c _ => this c, ← Finset.sum_mul]
        show N.trace * _ = _
        rw [tr, one_mul]
      rw [this]; exact prodState_marg tr ρ n j

theorem Device.add : ∀ (n : ℕ) {R : Type} [Fintype R] {ω ω' : Matrix (R × Uses (A × B) n) (R × Uses (A × B) n) ℂ},
    Device S n ω → Device S n ω' → Device S n (ω + ω')
  | 0, _, _, _, _, _, _ => trivial
  | n + 1, R, _, ω, ω', ⟨h1, h2, h3⟩, ⟨k1, k2, k3⟩ => by
    refine ⟨?_, fun r r' u u' => S.add_mem (h2 r r' u u') (k2 r r' u u'), Device.add n h3 k3⟩
    have f : ∀ x y, firstUse (U := Uses (A × B) n) (ω + ω') x y = firstUse (U := Uses (A × B) n) ω x y + firstUse (U := Uses (A × B) n) ω' x y :=
      fun x y => Finset.sum_add_distrib
    intro r r' i j
    have t : trSnd (firstUse (U := Uses (A × B) n) (ω + ω')) r r'
        = trSnd (firstUse (U := Uses (A × B) n) ω) r r' + trSnd (firstUse (U := Uses (A × B) n) ω') r r' := by
      show ∑ c, _ = ∑ c, _ + ∑ c, _
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => f _ _
    rw [t, Finset.sum_congr rfl fun b _ => f (r, i, b) (r', j, b), Finset.sum_add_distrib, h1, k1]
    split_ifs
    · ring
    · simp

theorem Device.zero : ∀ (n : ℕ) {R : Type} [Fintype R], Device S n (0 : Matrix (R × Uses (A × B) n) (R × Uses (A × B) n) ℂ)
  | 0, _, _ => trivial
  | n + 1, R, _ => by
    refine ⟨fun r r' i j => ?_, fun _ _ _ _ => S.zero_mem, Device.zero n⟩
    have f : ∀ x y, firstUse (U := Uses (A × B) n) (0 : Matrix (R × Uses (A × B) (n + 1)) (R × Uses (A × B) (n + 1)) ℂ) x y = 0 :=
      fun x y => Finset.sum_const_zero
    have t : trSnd (firstUse (U := Uses (A × B) n) (0 : Matrix (R × Uses (A × B) (n + 1)) (R × Uses (A × B) (n + 1)) ℂ)) r r' = 0 :=
      Finset.sum_eq_zero fun c _ => f _ _
    rw [t, Finset.sum_eq_zero fun b _ => f _ _]; simp

theorem Device.sum {Y : Type} (s : Finset Y) {n : ℕ} {R : Type} [Fintype R] {ω : Y → Matrix (R × Uses (A × B) n) (R × Uses (A × B) n) ℂ}
    (h : ∀ y ∈ s, Device S n (ω y)) : Device S n (∑ y ∈ s, ω y) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Device.zero n
  | insert y s hy ih =>
    rw [Finset.sum_insert hy]
    exact Device.add n (h y (Finset.mem_insert_self _ _)) (ih fun z hz => h z (Finset.mem_insert_of_mem hz))

/-- **The sharing theorem, upper bound**: a classical-weight layer with parts in S is shared any number of times without error by a
device that obeys S at every use -/
theorem sharing_upper {σ : Matrix (P × (A × B)) (P × (A × B)) ℂ} [Nonempty A] (hσ : ClassicalWeight (· ∈ S) σ) (n : ℕ) :
    ∃ ω : Matrix (P × Uses (A × B) n) (P × Uses (A × B) n) ℂ, ω.PosSemidef ∧ Device S n ω ∧
      trSnd ω = ((1 / Fintype.card P : ℝ) : ℂ) • 1 ∧ ∀ j, marg n ω j = σ := by
  classical
  obtain ⟨Y, _, φ, N, q, h1, h2, h3, h4, h5, h6, rfl⟩ := hσ
  have hA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have trN : ∀ y, (N y).trace = (q y : ℂ) := fun y => by
    have : (N y).trace = ∑ i : A, ∑ b, N y (i, b) (i, b) := by simp [Matrix.trace, Fintype.sum_prod_type]
    rw [this]
    simp_rw [(h3 y).trace_out, ite_true]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_div_cancel₀ _ hA]
  have q0 : ∀ y, 0 ≤ q y := fun y => by
    have h := (h3 y).psd.trace_nonneg; rw [trN] at h; exact_mod_cast h
  set s : Finset Y := Finset.univ.filter fun y => q y ≠ 0 with hs
  have mem : ∀ y ∈ s, q y ≠ 0 := fun y hy => (Finset.mem_filter.1 hy).2
  have out : ∀ y, y ∉ s → q y = 0 := fun y hy => by by_contra h; exact hy (Finset.mem_filter.2 ⟨Finset.mem_univ y, h⟩)
  set M : Y → Matrix (A × B) (A × B) ℂ := fun y => ((1 / q y : ℝ) : ℂ) • N y with hM
  have Mtr : ∀ y ∈ s, (M y).trace = 1 := fun y hy => by
    rw [hM]; simp only; rw [Matrix.trace_smul, trN, smul_eq_mul, ← Complex.ofReal_mul, one_div_mul_cancel (mem y hy), Complex.ofReal_one]
  have Mch : ∀ y ∈ s, IsChoi (M y) 1 := fun y hy => by
    refine ⟨(h3 y).psd.smul (Complex.zero_le_real.2 (one_div_nonneg.2 (q0 y))), fun i j => ?_⟩
    simp only [hM, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, (h3 y).trace_out]
    split_ifs
    · rw [← Complex.ofReal_mul]; congr 1; have := mem y hy; field_simp
    · simp
  have back : ∀ y ∈ s, (((q y : ℝ) : ℂ) • φ y) ⊗ₖ M y = φ y ⊗ₖ N y := fun y hy => by
    rw [hM]; simp only
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel (mem y hy)]; simp
  have ext_sum : ∀ {T : Type} [AddCommMonoid T] (f : Y → T), (∀ y, q y = 0 → f y = 0) → ∑ y ∈ s, f y = ∑ y, f y := fun f hf =>
    Finset.sum_subset (Finset.subset_univ s) fun y _ hy => hf y (out y hy)
  refine ⟨∑ y ∈ s, prodState (((q y : ℝ) : ℂ) • φ y) (M y) n, ?_, ?_, ?_, fun j => ?_⟩
  · exact Matrix.posSemidef_sum _ fun y hy => ((h1 y).smul (Complex.zero_le_real.2 (q0 y))).kronecker (copies_psd (Mch y hy).psd n)
  · exact Device.sum s fun y hy => prodState_device (Mch y hy) (S.smul_mem _ (h6 y)) (Mtr y hy) n _
  · rw [← h5, ← ext_sum _ (fun y h => by rw [h]; simp)]
    ext r r'
    show ∑ u, (∑ y ∈ s, prodState (((q y : ℝ) : ℂ) • φ y) (M y) n) (r, u) (r', u) = _
    rw [Finset.sum_congr rfl fun u _ => Matrix.sum_apply _ _ _ _, Finset.sum_comm, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun y hy => ?_
    show ∑ u, (((q y : ℝ) : ℂ) • φ y) r r' * copies (M y) n u u = _
    rw [← Finset.mul_sum, copies_trace (Mtr y hy), mul_one]
  · have m1 : marg n (∑ y ∈ s, prodState (((q y : ℝ) : ℂ) • φ y) (M y) n) j = ∑ y ∈ s, marg n (prodState (((q y : ℝ) : ℂ) • φ y) (M y) n) j := by
      rw [← Finset.sum_coe_sort s, marg_sum, Finset.sum_coe_sort s (fun y => marg n (prodState (((q y : ℝ) : ℂ) • φ y) (M y) n) j)]
    rw [m1, ← ext_sum _ (fun y h => by
      have : N y = 0 := psd_zero (h3 y).psd (by rw [trN, h]; simp)
      rw [this]; simp)]
    exact Finset.sum_congr rfl fun y hy => by rw [prodState_marg (Mtr y hy), back y hy]

/-- the covariant matrices are a linear law -/
def covariant (A B : Type) [DecidableEq A] [DecidableEq B] : Submodule ℂ (Matrix (A × B) (A × B) ℂ) where
  carrier := {N | Cov N}
  zero_mem' := cov_of_entries (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  add_mem' h k := cov_of_entries (fun i a b hab => by rw [Matrix.add_apply, h.same_input hab, k.same_input hab, add_zero])
    (fun i j a hij => by rw [Matrix.add_apply, h.same_output hij, k.same_output hij, add_zero])
  smul_mem' c N h := cov_of_entries (fun i a b hab => by rw [Matrix.smul_apply, h.same_input hab, smul_zero])
    (fun i j a hij => by rw [Matrix.smul_apply, h.same_output hij, smul_zero])

end Device

/-- **Corollary 9.** For the layers V_p (p an odd prime), every device that holds one weight and is symmetric at every use has average
error at least 1 - betaBound p - (p³ - 1/2) sqrt((p - 1)/n) -/
theorem symmetric_devices_fail {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n : ℕ} (hn : 0 < n)
    {ω : Matrix (ZMod p × Uses (AB p) n) (ZMod p × Uses (AB p) n) ℂ} (hω : ω.PosSemidef)
    (hd : Device (covariant (ZMod p) (ZMod p × ZMod p)) n ω) (hm : trSnd ω = ((1 / Fintype.card (ZMod p) : ℝ) : ℂ) • 1) :
    1 - betaBound p - ((p : ℝ) ^ 3 - 1 / 2) * Real.sqrt ((p - 1) / n) ≤ (∑ j, traceDist (J p) (marg n ω j)) / n := by
  obtain ⟨σ, ⟨hσ⟩, h⟩ := sharing_lower (S := covariant (ZMod p) (ZMod p × ZMod p)) (by rw [ZMod.card]; exact (Fact.out : p.Prime).two_le) hn hω hd hm
    (J_psd (p := p)).isHermitian
  have k := separation hp2 hσ
  simp only [ZMod.card, Fintype.card_prod] at h
  push_cast at h
  have e : (p : ℝ) * (p * p) = p ^ 3 := by ring
  rw [e] at h
  linarith

/-- ... while a device without the symmetry requirement shares V_p any number of times without error -/
theorem devices_succeed {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ∃ ω : Matrix (ZMod p × Uses (AB p) n) (ZMod p × Uses (AB p) n) ℂ, ω.PosSemidef ∧ Device ⊤ n ω ∧
      trSnd ω = ((1 / Fintype.card (ZMod p) : ℝ) : ℂ) • 1 ∧ ∀ j, marg n ω j = J p := by
  have h : ClassicalWeight (· ∈ (⊤ : Submodule ℂ (Matrix (AB p) (AB p) ℂ))) (J p) := by
    have k := J_classical (p := p)
    exact { Y := k.Y, fin := k.fin, φ := k.φ, N := k.N, q := k.q, φ_psd := k.φ_psd, φ_trace := k.φ_trace, choi := k.choi,
            q_sum := k.q_sum, povm := k.povm, parts := fun _ => Submodule.mem_top, eq := k.eq }
  exact sharing_upper h n

#print axioms sharing_lower
#print axioms sharing_upper
#print axioms symmetric_devices_fail
#print axioms devices_succeed

end Qcat
