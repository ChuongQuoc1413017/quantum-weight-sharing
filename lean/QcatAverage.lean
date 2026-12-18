/-
Created on Thursday Dec 17, 2026

Equivariant_Sharing.md: Theorem 1 (optimality of the average), Corollary 2 (no group), Theorem 4 (price of equivariant sharing),
Theorem 6 (exact value)
-/
import QcatSharing

open Matrix Finset
open scoped ComplexOrder Kronecker BigOperators

noncomputable section
namespace Qcat

/-! ### Theorem 1, optimality -/

/-- in a positive matrix a zero on the diagonal forces a zero row -/
theorem psd_row_zero {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} (h : M.PosSemidef) {u : n} (hu : M u u = 0) (v : n) :
    M u v = 0 := by
  obtain ⟨C, rfl⟩ := exists_sqrt h
  have z : ∀ k, C k u = 0 := fun k => by
    rw [Matrix.mul_apply] at hu
    have s : ∑ k, ‖C k u‖ ^ 2 = 0 := by
      have e : ((∑ k, ‖C k u‖ ^ 2 : ℝ) : ℂ) = 0 := by
        rw [← hu, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.conjTranspose_apply, ← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      exact_mod_cast e
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖C k u‖).1 s k (Finset.mem_univ k)
    simpa using this
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [Matrix.conjTranspose_apply, z]; simp

section Optimal
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- the matrix unit |u><v| -/
def unit (u v : A × B) : Matrix (A × B) (A × B) ℂ := fun s t => if s = u ∧ t = v then 1 else 0

/-- the Choi matrix of a map on matrices: the map is completely positive iff it is positive -/
def choiMap (Φ : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ) : Matrix ((A × B) × (A × B)) ((A × B) × (A × B)) ℂ :=
  fun x y => Φ (unit x.1 y.1) x.2 y.2

/-- an average with visibility l: completely positive, turns every channel into a covariant one,
and f ↦ l f + (1 - l) f ∘ dephasing on covariant channels -/
structure Average (Φ : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ) (l : ℝ) : Prop where
  cp : (choiMap Φ).PosSemidef
  cov : ∀ N, IsChoi N 1 → Cov (Φ N)
  vis : ∀ N, IsChoi N 1 → Cov N → Φ N = (l : ℂ) • N + ((1 - l : ℝ) : ℂ) • dephIn N

variable [Nonempty A] [Nonempty B]

/-- perturbations of the depolarizing channel -/
theorem choi_perturb {H : Matrix (A × B) (A × B) ℂ} (h : (1 + H).PosSemidef) (t : ∀ i j, ∑ b, H (i, b) (j, b) = 0) :
    IsChoi (((1 / (Fintype.card A * Fintype.card B) : ℝ) : ℂ) • (1 + H)) 1 := by
  have h1 : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h2 : (Fintype.card B : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨h.smul (Complex.zero_le_real.2 (by positivity)), fun i j => ?_⟩
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, t, add_zero]
  by_cases hij : i = j
  · subst hij; simp; field_simp
  · simp [hij, Matrix.one_apply]

/-- Phi sends traceless perturbations to covariant matrices, and scales the covariant ones -/
theorem Average.perturb {Φ : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ} {l : ℝ} (hΦ : Average Φ l)
    {H : Matrix (A × B) (A × B) ℂ} (h : (1 + H).PosSemidef) (t : ∀ i j, ∑ b, H (i, b) (j, b) = 0) :
    Φ H ∈ covariant A B ∧ (Cov H → Φ H = (l : ℂ) • H + ((1 - l : ℝ) : ℂ) • dephIn H) := by
  have h1 : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h2 : (Fintype.card B : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set c : ℂ := ((1 / (Fintype.card A * Fintype.card B) : ℝ) : ℂ) with hc
  have c0 : c ≠ 0 := by rw [hc]; push_cast; exact one_div_ne_zero (mul_ne_zero h1 h2)
  have i0 : IsChoi (c • (1 + (0 : Matrix (A × B) (A × B) ℂ))) 1 := choi_perturb (by rw [add_zero]; exact .one) (by simp)
  have i1 : IsChoi (c • (1 + H)) 1 := choi_perturb h t
  have cone : Cov (1 : Matrix (A × B) (A × B) ℂ) :=
    cov_of_entries (fun i a b h => by simp [Matrix.one_apply, h]) (fun i j a h => by simp [Matrix.one_apply, h])
  have m1 : (1 : Matrix (A × B) (A × B) ℂ) ∈ covariant A B := cone
  have back : ∀ X Y : Matrix (A × B) (A × B) ℂ, c • X = c • Y → X = Y := fun X Y e => by
    have := congrArg (fun M => c⁻¹ • M) e; simpa [smul_smul, inv_mul_cancel₀ c0] using this
  have dlin : ∀ X Y : Matrix (A × B) (A × B) ℂ, dephIn (c • (X + Y)) = c • (dephIn X + dephIn Y) := fun X Y => by
    ext u v; by_cases e : u.1 = v.1 <;> simp [dephIn, e]
  have done_ : dephIn (1 : Matrix (A × B) (A × B) ℂ) = 1 := by
    ext u v; by_cases e : u = v
    · subst e; simp [dephIn]
    · simp [dephIn, Matrix.one_apply, e]
  have dz : dephIn (0 : Matrix (A × B) (A × B) ℂ) = 0 := by ext u v; simp [dephIn]
  have one_fix : Φ 1 = 1 := by
    have := hΦ.vis _ i0 (by rw [add_zero]; exact (covariant A B).smul_mem c m1)
    rw [dlin, done_, dz, add_zero, map_smul, smul_comm _ c, smul_comm _ c, ← smul_add, ← add_smul] at this
    have := back _ _ this
    rw [this, ← Complex.ofReal_add]; simp
  refine ⟨?_, fun hH => ?_⟩
  · have k : Φ (c • (1 + H)) ∈ covariant A B := hΦ.cov _ i1
    have e : Φ H = c⁻¹ • Φ (c • (1 + H)) - 1 := by
      rw [map_smul, smul_smul, inv_mul_cancel₀ c0, one_smul, map_add, one_fix]; abel
    rw [e]; exact (covariant A B).sub_mem ((covariant A B).smul_mem _ k) m1
  · have := hΦ.vis _ i1 ((covariant A B).smul_mem c ((covariant A B).add_mem m1 hH))
    rw [dlin, done_, map_smul, smul_comm _ c, smul_comm _ c, ← smul_add] at this
    have := back _ _ this
    rw [map_add, one_fix] at this
    have e : Φ H = (1 + Φ H) - 1 := by abel
    rw [e, this]
    have s : ((l : ℂ) • (1 : Matrix (A × B) (A × B) ℂ)) + ((1 - l : ℝ) : ℂ) • 1 = 1 := by
      rw [← add_smul, ← Complex.ofReal_add]; simp
    calc _ = ((l : ℂ) • (1 : Matrix (A × B) (A × B) ℂ)) + ((1 - l : ℝ) : ℂ) • 1 + ((l : ℂ) • H + ((1 - l : ℝ) : ℂ) • dephIn H) - 1 := by
          rw [smul_add, smul_add]; abel
      _ = _ := by rw [s]; abel

omit [Nonempty A] [Nonempty B] in
theorem unit_diag (u : A × B) : (unit u u).PosSemidef := by
  have : unit u u = ketbra (fun s => if s = u then 1 else 0) := by
    ext s t; by_cases h1 : s = u <;> by_cases h2 : t = u <;> simp [unit, ketbra, vecMulVec_apply, h1, h2]
  rw [this]; exact ketbra_psd _

omit [Nonempty A] [Nonempty B] in
theorem one_split (u v : A × B) (huv : u ≠ v) : (1 : Matrix (A × B) (A × B) ℂ) - unit u u - unit v v
    = diagonal fun s => if s = u ∨ s = v then 0 else 1 := by
  ext s t
  by_cases e : s = t
  · subst e
    by_cases h1 : s = u
    · subst h1; simp [unit, huv]
    · by_cases h2 : s = v <;> simp [unit, h1, h2]
      subst h2; simp [huv.symm] at *
  · have a1 : ¬ (s = u ∧ t = u) := fun h => e (h.1.trans h.2.symm)
    have a2 : ¬ (s = v ∧ t = v) := fun h => e (h.1.trans h.2.symm)
    simp [unit, Matrix.one_apply, e, a1, a2]

omit [Nonempty A] [Nonempty B] in
/-- 1 + z |u><v| + h.c. is positive for a phase z -/
theorem pair_psd {u v : A × B} (huv : u ≠ v) {z : ℂ} (hz : z * star z = 1) : (unit u u + unit v v + (z • unit u v + star z • unit v u)).PosSemidef := by
  have : unit u u + unit v v + (z • unit u v + star z • unit v u) = ketbra (fun s => if s = u then z else if s = v then 1 else 0) := by
    ext s t
    by_cases h1 : s = u <;> by_cases h2 : t = u <;> by_cases h3 : s = v <;> by_cases h4 : t = v <;>
      simp_all [unit, ketbra, vecMulVec_apply]
  rw [this]; exact ketbra_psd _

omit [Nonempty A] [Nonempty B] in
theorem rest_psd (p : A × B → Prop) [DecidablePred p] : (diagonal fun s => if p s then 0 else 1 : Matrix (A × B) (A × B) ℂ).PosSemidef :=
  Matrix.PosSemidef.diagonal fun s => by dsimp only; split_ifs <;> simp

omit [Nonempty A] [Nonempty B] in
/-- from the two real directions to the matrix unit -/
theorem complex_span {Φ : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ} (X Y : Matrix (A × B) (A × B) ℂ) (T : Submodule ℂ (Matrix (A × B) (A × B) ℂ))
    (h1 : Φ ((1 : ℂ) • X + star (1 : ℂ) • Y) ∈ T) (h2 : Φ (Complex.I • X + star Complex.I • Y) ∈ T) : Φ X ∈ T := by
  have e : X = (1 / 2 : ℂ) • (((1 : ℂ) • X + star (1 : ℂ) • Y) - Complex.I • (Complex.I • X + star Complex.I • Y)) := by
    have s : star Complex.I = -Complex.I := Complex.conj_I
    rw [s, star_one, smul_add, smul_smul, smul_smul, Complex.I_mul_I, mul_neg, Complex.I_mul_I]
    module
  rw [e, map_smul, map_sub, map_smul]
  exact T.smul_mem _ (T.sub_mem h1 (T.smul_mem _ h2))

/-- the value of the average on the matrix units, at the same entry, is the multiplier of Theorem 1 -/
theorem Average.entry {Φ : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ} {l : ℝ} (hΦ : Average Φ l) (hB : 2 ≤ Fintype.card B)
    (i j : A) (x y : B) : Φ (unit (i, x) (j, y)) (i, x) (j, y)
      = if i = j ∧ x = y then 1 else if i ≠ j ∧ x ≠ y then (l : ℂ) else 0 := by
  have I1 : (1 : ℂ) * star 1 = 1 := by simp
  have I2 : Complex.I * star Complex.I = 1 := by
    rw [show star Complex.I = -Complex.I from Complex.conj_I]; rw [mul_neg, Complex.I_mul_I]; ring
  have other : ∀ x : B, ∃ y, y ≠ x := fun x => by
    have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.1 hB
    exact exists_ne x
  -- perturbations with one pair
  have pair : ∀ {u v : A × B}, u ≠ v → ∀ z : ℂ, z * star z = 1 → (1 + (z • unit u v + star z • unit v u)).PosSemidef := by
    intro u v huv z hz
    have e : (1 : Matrix (A × B) (A × B) ℂ) + (z • unit u v + star z • unit v u)
        = (1 - unit u u - unit v v) + (unit u u + unit v v + (z • unit u v + star z • unit v u)) := by abel
    rw [e, one_split u v huv]; exact (rest_psd _).add (pair_psd huv hz)
  -- populations
  have pop : ∀ (i : A) (x y : B), x ≠ y → Φ (unit (i, x) (i, x)) - unit (i, x) (i, x) = Φ (unit (i, y) (i, y)) - unit (i, y) (i, y) := by
    intro i x y hxy
    have ne : (i, x) ≠ (i, y) := by simp [hxy]
    have p : (1 + (unit (i, x) (i, x) - unit (i, y) (i, y))).PosSemidef := by
      have e : (1 : Matrix (A × B) (A × B) ℂ) + (unit (i, x) (i, x) - unit (i, y) (i, y))
          = (1 - unit (i, x) (i, x) - unit (i, y) (i, y)) + (unit (i, x) (i, x) + unit (i, x) (i, x)) := by abel
      rw [e, one_split _ _ ne]; exact (rest_psd _).add ((unit_diag _).add (unit_diag _))
    have t : ∀ k m, ∑ b, (unit (i, x) (i, x) - unit (i, y) (i, y)) (k, b) (m, b) = (0 : ℂ) := by
      intro k m
      by_cases h1 : k = i <;> by_cases h2 : m = i <;> simp [unit, h1, h2]
    have c : Cov (unit (i, x) (i, x) - unit (i, y) (i, y)) := cov_of_entries
      (fun k a b hab => by
        have q1 : ¬ ((k = i ∧ a = x) ∧ (k = i ∧ b = x)) := fun h => hab (h.1.2.trans h.2.2.symm)
        have q2 : ¬ ((k = i ∧ a = y) ∧ (k = i ∧ b = y)) := fun h => hab (h.1.2.trans h.2.2.symm)
        simp only [Matrix.sub_apply, unit, Prod.mk.injEq, q1, q2, ite_false, sub_zero])
      (fun k m a hkm => by
        have q1 : ¬ ((k = i ∧ a = x) ∧ (m = i ∧ a = x)) := fun h => hkm (h.1.1.trans h.2.1.symm)
        have q2 : ¬ ((k = i ∧ a = y) ∧ (m = i ∧ a = y)) := fun h => hkm (h.1.1.trans h.2.1.symm)
        simp only [Matrix.sub_apply, unit, Prod.mk.injEq, q1, q2, ite_false, sub_zero])
    have d : dephIn (unit (i, x) (i, x) - unit (i, y) (i, y)) = unit (i, x) (i, x) - unit (i, y) (i, y) := by
      ext ⟨k, a⟩ ⟨m, b⟩
      by_cases h1 : k = i <;> by_cases h2 : m = i <;> by_cases h3 : k = m <;> simp_all [dephIn, unit]
    have k := (hΦ.perturb p t).2 c
    rw [d, ← add_smul, ← Complex.ofReal_add, map_sub] at k
    simp only [add_sub_cancel, Complex.ofReal_one, one_smul] at k
    rw [sub_eq_sub_iff_sub_eq_sub]; exact k
  have diag_nonneg : ∀ (u s : A × B), 0 ≤ Φ (unit u u) s s := fun u s => hΦ.cp.diag_nonneg (i := (u, s))
  have w_nonneg : ∀ (i : A) (x : B) (s : A × B), 0 ≤ (Φ (unit (i, x) (i, x)) - unit (i, x) (i, x)) s s := by
    intro i x s
    by_cases h : s = (i, x)
    · obtain ⟨y, hy⟩ := other x
      rw [pop i x y hy.symm, Matrix.sub_apply]
      have : unit (i, y) (i, y) s s = 0 := by subst h; simp [unit, hy.symm]
      rw [this, sub_zero]; exact diag_nonneg _ _
    · rw [Matrix.sub_apply]
      have : unit (i, x) (i, x) s s = 0 := by simp [unit, h]
      rw [this, sub_zero]; exact diag_nonneg _ _
  have w_sum : ∀ (x : B), ∑ i : A, (Φ (unit (i, x) (i, x)) - unit (i, x) (i, x)) = 0 := by
    intro x
    have h1 : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    set c : ℂ := ((1 / Fintype.card A : ℝ) : ℂ) with hc
    have c0 : c ≠ 0 := by rw [hc]; push_cast; exact one_div_ne_zero h1
    set T : Matrix (A × B) (A × B) ℂ := ∑ i : A, unit (i, x) (i, x) with hT
    have Tap : ∀ k m a b, T (k, a) (m, b) = if k = m ∧ a = x ∧ b = x then 1 else 0 := fun k m a b => by
      rw [hT, Matrix.sum_apply, Finset.sum_eq_single k (fun i _ hi => by simp [unit, Ne.symm hi]) (by simp)]
      by_cases h1 : k = m <;> by_cases h2 : a = x <;> by_cases h3 : b = x <;> simp [unit, h1, h2, h3, Ne.symm]
    have ch : IsChoi (c • T) 1 := by
      refine ⟨(Matrix.posSemidef_sum _ fun i _ => unit_diag _).smul (Complex.zero_le_real.2 (by positivity)), fun k m => ?_⟩
      simp only [Matrix.smul_apply, Tap, smul_eq_mul]
      by_cases h : k = m
      · simp [h, hc]
      · simp [h]
    have cv : Cov T := cov_of_entries (fun k a b hab => by
        rw [Tap, ite_eq_right]; exact fun h => hab (h.2.1.trans h.2.2.symm)) (fun k m a hkm => by rw [Tap, ite_eq_right]; exact fun h => hkm h.1)
    have d : dephIn (c • T) = c • T := by
      ext ⟨k, a⟩ ⟨m, b⟩
      by_cases h : k = m
      · simp [dephIn, h]
      · simp [dephIn, h, Tap]
    have v := hΦ.vis _ ch ((covariant A B).smul_mem c cv)
    rw [d, ← add_smul, ← Complex.ofReal_add, map_smul] at v
    simp only [add_sub_cancel, Complex.ofReal_one, one_smul] at v
    have v' : Φ T = T := by
      have := congrArg (fun M => c⁻¹ • M) v; simpa [smul_smul, inv_mul_cancel₀ c0] using this
    rw [Finset.sum_sub_distrib, ← map_sum, ← hT, v', sub_self]
  have w_zero : ∀ (i : A) (x : B) (s : A × B), Φ (unit (i, x) (i, x)) s s = unit (i, x) (i, x) s s := by
    intro i x s
    have t := congrFun (congrFun (w_sum x) s) s
    rw [Matrix.sum_apply] at t
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => w_nonneg i x s).1 t i (Finset.mem_univ i)
    rw [Matrix.sub_apply] at this; exact sub_eq_zero.1 this
  by_cases hij : i = j <;> by_cases hxy : x = y
  · subst hij hxy; rw [w_zero]; simp [unit]
  · -- same input, different outputs: forbidden
    subst hij
    have ne : (i, x) ≠ (i, y) := by simp [hxy]
    have t : ∀ z : ℂ, ∀ k m, ∑ b, (z • unit (i, x) (i, y) + star z • unit (i, y) (i, x)) (k, b) (m, b) = (0 : ℂ) := fun z k m => by
      refine Finset.sum_eq_zero fun b _ => ?_
      have q1 : ¬ ((k = i ∧ b = x) ∧ (m = i ∧ b = y)) := fun h => hxy (h.1.2.symm.trans h.2.2)
      have q2 : ¬ ((k = i ∧ b = y) ∧ (m = i ∧ b = x)) := fun h => hxy (h.2.2.symm.trans h.1.2)
      simp only [Matrix.add_apply, Matrix.smul_apply, unit, Prod.mk.injEq, q1, q2, ite_false, smul_zero, add_zero]
    have m : Φ (unit (i, x) (i, y)) ∈ covariant A B := complex_span _ (unit (i, y) (i, x)) _
      (hΦ.perturb (pair ne 1 I1) (t 1)).1 (hΦ.perturb (pair ne Complex.I I2) (t Complex.I)).1
    simpa [hxy] using Cov.same_input (N := Φ (unit (i, x) (i, y))) m hxy
  · -- different inputs, same output: forbidden
    subst hxy
    obtain ⟨y, hy⟩ := other x
    have ne1 : (i, x) ≠ (j, x) := by simp [hij]
    have ne2 : (i, y) ≠ (j, y) := by simp [hij]
    have m : Φ (unit (i, x) (j, x) - unit (i, y) (j, y)) ∈ covariant A B := by
      have p : ∀ z : ℂ, z * star z = 1 → (1 + (z • (unit (i, x) (j, x) - unit (i, y) (j, y)) + star z • (unit (j, x) (i, x) - unit (j, y) (i, y)))).PosSemidef := by
        intro z hz
        have hz' : -z * star (-z) = 1 := by rw [star_neg]; linear_combination hz
        have e : (1 : Matrix (A × B) (A × B) ℂ) + (z • (unit (i, x) (j, x) - unit (i, y) (j, y)) + star z • (unit (j, x) (i, x) - unit (j, y) (i, y)))
            = (diagonal fun s => if s.2 = x ∧ (s.1 = i ∨ s.1 = j) ∨ s.2 = y ∧ (s.1 = i ∨ s.1 = j) then 0 else 1)
              + (unit (i, x) (i, x) + unit (j, x) (j, x) + (z • unit (i, x) (j, x) + star z • unit (j, x) (i, x)))
              + (unit (i, y) (i, y) + unit (j, y) (j, y) + (-z • unit (i, y) (j, y) + star (-z) • unit (j, y) (i, y))) := by
          have d : (1 : Matrix (A × B) (A × B) ℂ) = (diagonal fun s => if s.2 = x ∧ (s.1 = i ∨ s.1 = j) ∨ s.2 = y ∧ (s.1 = i ∨ s.1 = j) then 0 else 1)
              + (unit (i, x) (i, x) + unit (j, x) (j, x)) + (unit (i, y) (i, y) + unit (j, y) (j, y)) := by
            ext ⟨k, a⟩ ⟨m, b⟩
            by_cases e : (k, a) = (m, b)
            · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ e
              by_cases h1 : k = i <;> by_cases h2 : k = j <;> by_cases h3 : a = x <;> by_cases h4 : a = y <;> simp_all [unit]
            · have q : ∀ u : A × B, unit u u (k, a) (m, b) = 0 := fun u => ite_eq_right fun h => e (h.1.trans h.2.symm)
              rw [Matrix.one_apply, ite_eq_right e]
              simp only [Matrix.add_apply, q, Matrix.diagonal_apply, ite_eq_right e, add_zero]
          conv_lhs => rw [d]
          rw [star_neg]; module
        rw [e]; exact ((rest_psd _).add (pair_psd ne1 hz)).add (pair_psd ne2 hz')
      have t : ∀ z : ℂ, ∀ k m, ∑ b, (z • (unit (i, x) (j, x) - unit (i, y) (j, y)) + star z • (unit (j, x) (i, x) - unit (j, y) (i, y))) (k, b) (m, b) = (0 : ℂ) := by
        intro z k m
        have s : ∀ (k' m' : A), ∑ b, (unit (k', x) (m', x) - unit (k', y) (m', y)) (k, b) (m, b) = (0 : ℂ) := fun k' m' => by
          by_cases h1 : k = k' <;> by_cases h2 : m = m' <;> simp [unit, h1, h2]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, s, s]; simp
      exact complex_span _ (unit (j, x) (i, x) - unit (j, y) (i, y)) _ (hΦ.perturb (p 1 I1) (t 1)).1 (hΦ.perturb (p Complex.I I2) (t Complex.I)).1
    have e := Cov.same_output (N := Φ (unit (i, x) (j, x) - unit (i, y) (j, y))) m (a := x) hij
    rw [map_sub, Matrix.sub_apply, sub_eq_zero] at e
    have z : Φ (unit (i, y) (i, y)) (i, x) (i, x) = 0 := by rw [w_zero]; simp [unit, hy.symm]
    have r : Φ (unit (i, y) (j, y)) (i, x) (j, x) = 0 := psd_row_zero hΦ.cp (u := ((i, y), (i, x))) z ((j, y), (j, x))
    rw [e]; simpa [hij] using r
  · -- coherences
    have ne : (i, x) ≠ (j, y) := by simp [hij]
    have t : ∀ z : ℂ, ∀ k m, ∑ b, (z • unit (i, x) (j, y) + star z • unit (j, y) (i, x)) (k, b) (m, b) = (0 : ℂ) := fun z k m => by
      refine Finset.sum_eq_zero fun b _ => ?_
      have q1 : ¬ ((k = i ∧ b = x) ∧ (m = j ∧ b = y)) := fun h => hxy (h.1.2.symm.trans h.2.2)
      have q2 : ¬ ((k = j ∧ b = y) ∧ (m = i ∧ b = x)) := fun h => hxy (h.2.2.symm.trans h.1.2)
      simp only [Matrix.add_apply, Matrix.smul_apply, unit, Prod.mk.injEq, q1, q2, ite_false, smul_zero, add_zero]
    have cu : ∀ {i j : A} {x y : B}, i ≠ j → x ≠ y → unit (i, x) (j, y) ∈ covariant A B := fun {i j x y} hij hxy => cov_of_entries
      (fun k a b _ => by simp only [unit, Prod.mk.injEq]; rw [ite_eq_right]; exact fun h => hij (h.1.1.symm.trans h.2.1))
      (fun k m a _ => by simp only [unit, Prod.mk.injEq]; rw [ite_eq_right]; exact fun h => hxy (h.1.2.symm.trans h.2.2))
    have du : ∀ {i j : A} {x y : B}, i ≠ j → dephIn (unit (i, x) (j, y)) = 0 := fun {i j x y} hij => by
      ext ⟨k, a⟩ ⟨m, b⟩
      by_cases h : k = m
      · subst h
        have : ¬ ((k = i ∧ a = x) ∧ (k = j ∧ b = y)) := fun h => hij (h.1.1.symm.trans h.2.1)
        simp [dephIn, unit, this]
      · simp [dephIn, h]
    have val : ∀ z : ℂ, z * star z = 1 → Φ (z • unit (i, x) (j, y) + star z • unit (j, y) (i, x))
        = (l : ℂ) • (z • unit (i, x) (j, y) + star z • unit (j, y) (i, x)) := fun z hz => by
      have d : dephIn (z • unit (i, x) (j, y) + star z • unit (j, y) (i, x)) = 0 := by
        have a1 := du (x := x) (y := y) hij; have a2 := du (x := y) (y := x) (Ne.symm hij)
        ext u v
        have b1 := congrFun (congrFun a1 u) v; have b2 := congrFun (congrFun a2 u) v
        simp only [dephIn, Matrix.zero_apply] at b1 b2 ⊢
        by_cases h : u.1 = v.1
        · simp only [h, ite_true] at b1 b2 ⊢
          rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, b1, b2]; simp
        · simp [h]
      have := (hΦ.perturb (pair ne z hz) (t z)).2 ((covariant A B).add_mem ((covariant A B).smul_mem z (cu hij hxy))
        ((covariant A B).smul_mem (star z) (cu (Ne.symm hij) (Ne.symm hxy))))
      rw [this, d, smul_zero, add_zero]
    have s : star Complex.I = -Complex.I := Complex.conj_I
    have e : unit (i, x) (j, y) = (1 / 2 : ℂ) • (((1 : ℂ) • unit (i, x) (j, y) + star (1 : ℂ) • unit (j, y) (i, x))
        - Complex.I • (Complex.I • unit (i, x) (j, y) + star Complex.I • unit (j, y) (i, x))) := by
      rw [s, star_one, smul_add, smul_smul, smul_smul, Complex.I_mul_I, mul_neg, Complex.I_mul_I]; module
    have f : Φ (unit (i, x) (j, y)) = (l : ℂ) • unit (i, x) (j, y) := by
      conv_lhs => rw [e]
      rw [map_smul, map_sub, map_smul, val 1 I1, val Complex.I I2]
      conv_rhs => rw [e]
      rw [smul_comm (l : ℂ) (1 / 2 : ℂ), smul_sub (l : ℂ), smul_comm Complex.I (l : ℂ)]
    rw [f]; simp [unit, hij, hxy]
end Optimal

/-- **Theorem 1, optimality.** An average with visibility l ≥ 0 exists only if l (a - 1) ≤ 1 and l (b - 1) ≤ 1 -/
theorem average_optimal {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {l : ℝ} (hl : 0 ≤ l)
    {Φ : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ →ₗ[ℂ] Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ} (hΦ : Average Φ l) :
    l * (a - 1) ≤ 1 ∧ l * (b - 1) ≤ 1 := by
  have : Nonempty (Fin a) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  rw [← mult_psd_iff ha hb hl]
  have e : mult a b l = (choiMap Φ).submatrix (fun u => (u, u)) (fun u => (u, u)) := by
    ext ⟨i, x⟩ ⟨j, y⟩
    rw [mult_entry]
    exact (hΦ.entry (by simpa using hb) i j x y).symm
  rw [e]; exact hΦ.cp.submatrix _

/-- **Theorem 1, existence.** Entrywise multiplication by M_l is an average with visibility l whenever l (a - 1) ≤ 1 and l (b - 1) ≤ 1.
It also maps channels to channels -/
theorem average_exists {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {l : ℝ} (hl : 0 ≤ l) (h : l * (a - 1) ≤ 1 ∧ l * (b - 1) ≤ 1) :
    ∃ Φ : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ →ₗ[ℂ] Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ,
      Average Φ l ∧ ∀ N, IsChoi N 1 → IsChoi (Φ N) 1 := by
  have M := (mult_psd_iff ha hb hl).2 h
  let Φ : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ →ₗ[ℂ] Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ :=
    { toFun := fun N => N ⊙ mult a b l
      map_add' := fun X Y => by ext i j; simp [Matrix.hadamard_apply, add_mul]
      map_smul' := fun c X => by ext i j; simp [Matrix.hadamard_apply, mul_assoc] }
  have ap : ∀ N u v, Φ N u v = N u v * mult a b l u v := fun _ _ _ => rfl
  refine ⟨Φ, ⟨?_, fun N _ => ?_, fun N _ hc => ?_⟩, fun N hN => ⟨hN.psd.hadamard M, fun i j => ?_⟩⟩
  · let C : Matrix (Fin a × Fin b) ((Fin a × Fin b) × (Fin a × Fin b)) ℂ := fun u x => if u = x.1 ∧ x.2 = x.1 then 1 else 0
    have : choiMap Φ = Cᴴ * mult a b l * C := by
      ext ⟨x, s⟩ ⟨y, t⟩
      show unit x y s t * mult a b l s t = _
      rw [Matrix.mul_apply, Finset.sum_eq_single y (fun u _ hu => by simp [C, hu]) (by simp), Matrix.mul_apply,
        Finset.sum_eq_single x (fun u _ hu => by rw [Matrix.conjTranspose_apply]; simp [C, hu]) (by simp), Matrix.conjTranspose_apply]
      by_cases h1 : s = x <;> by_cases h2 : t = y <;> simp [C, unit, h1, h2]
    rw [this]; exact M.conjTranspose_mul_mul_same _
  · exact cov_of_entries (fun i x y h => by rw [ap, mult_entry]; simp [h]) (fun i j x h => by rw [ap, mult_entry]; simp [h])
  · ext ⟨i, x⟩ ⟨j, y⟩
    rw [ap, mult_entry, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, dephIn, smul_eq_mul, smul_eq_mul]
    by_cases h1 : i = j <;> by_cases h2 : x = y
    · simp [h1, h2]; ring
    · subst h1; simp [h2, hc.same_input (i := i) h2]
    · subst h2; simp [h1, hc.same_output (a := x) h1]
    · simp [h1, h2]; ring
  · rw [← hN.trace_out i j]
    by_cases h1 : i = j
    · subst h1; exact Finset.sum_congr rfl fun x _ => by rw [ap, mult_entry]; simp
    · rw [hN.trace_out i j, ite_eq_right h1]
      exact Finset.sum_eq_zero fun x _ => by rw [ap, mult_entry]; simp [h1]

/-! ### Groups: twirling, Corollary 2 and Theorem 4(a) -/
section Groups
variable {A B P G : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P] [Fintype G] [Group G]

/-- a finite group acting by unitaries on input and output (projective representations allowed): on Choi matrices the action is
N ↦ (U_g @ V_g) N (U_g @ V_g)ᴴ, and these maps compose like the group -/
structure Action (A B G : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype G] [Group G] where
  U : G → Matrix A A ℂ
  V : G → Matrix B B ℂ
  hU : ∀ g, U g * (U g)ᴴ = 1
  hV : ∀ g, (V g)ᴴ * V g = 1
  comp : ∀ g h (N : Matrix (A × B) (A × B) ℂ), (U g ⊗ₖ V g) * ((U h ⊗ₖ V h) * N * (U h ⊗ₖ V h)ᴴ) * (U g ⊗ₖ V g)ᴴ
    = (U (g * h) ⊗ₖ V (g * h)) * N * (U (g * h) ⊗ₖ V (g * h))ᴴ

/-- the action on Choi matrices -/
def Action.act (T : Action A B G) (g : G) (N : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  (T.U g ⊗ₖ T.V g) * N * (T.U g ⊗ₖ T.V g)ᴴ

/-- group equivariance -/
def Action.Inv (T : Action A B G) (N : Matrix (A × B) (A × B) ℂ) : Prop := ∀ g, T.act g N = N

theorem card_inv_mul : ((1 / Fintype.card G : ℝ) : ℂ) * (Fintype.card G : ℂ) = 1 := by
  have : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast; field_simp

/-- the twirl -/
def Action.twirl (T : Action A B G) : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ where
  toFun N := ((1 / Fintype.card G : ℝ) : ℂ) • ∑ g, T.act g N
  map_add' X Y := by
    simp only [Action.act, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
  map_smul' c X := by
    simp only [Action.act, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, RingHom.id_apply]
    rw [smul_comm]

theorem Action.twirl_apply (T : Action A B G) (N : Matrix (A × B) (A × B) ℂ) :
    T.twirl N = ((1 / Fintype.card G : ℝ) : ℂ) • ∑ g, T.act g N := rfl

theorem Action.twirl_inv (T : Action A B G) (N : Matrix (A × B) (A × B) ℂ) : T.Inv (T.twirl N) := fun g => by
  have : T.act g (T.twirl N) = ((1 / Fintype.card G : ℝ) : ℂ) • ∑ h, T.act (g * h) N := by
    rw [Action.twirl_apply, Action.act, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
    exact congrArg (fun M : Matrix (A × B) (A × B) ℂ => ((1 / Fintype.card G : ℝ) : ℂ) • M) (Finset.sum_congr rfl fun h _ => T.comp g h N)
  rw [this, Action.twirl_apply]
  exact congrArg (fun M : Matrix (A × B) (A × B) ℂ => ((1 / Fintype.card G : ℝ) : ℂ) • M)
    (Equiv.sum_comp (Equiv.mulLeft g) fun h => T.act h N)

theorem Action.twirl_fix (T : Action A B G) {N : Matrix (A × B) (A × B) ℂ} (h : T.Inv N) : T.twirl N = N := by
  rw [Action.twirl_apply, Finset.sum_congr rfl fun g _ => h g, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    card_inv_mul, one_smul]

set_option maxHeartbeats 2000000 in
theorem Action.act_choi (T : Action A B G) (g : G) {N : Matrix (A × B) (A × B) ℂ} {q : ℝ} (h : IsChoi N q) : IsChoi (T.act g N) q := by
  refine ⟨h.psd.mul_mul_conjTranspose_same _, fun i j => ?_⟩
  have v : ∀ c d : B, ∑ b, T.V g b c * star (T.V g b d) = if d = c then 1 else 0 := fun c d => by
    have := congrFun (congrFun (T.hV g) d) c
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]; exact Finset.sum_congr rfl fun b _ => by rw [Matrix.conjTranspose_apply]; ring
  have e : ∀ b, T.act g N (i, b) (j, b)
      = ∑ k, ∑ m, T.U g i k * star (T.U g j m) * ∑ c, ∑ d, (T.V g b c * star (T.V g b d)) * N (k, c) (m, d) := fun b => by
    have s1 : T.act g N (i, b) (j, b) = ∑ m, ∑ d, (∑ k, ∑ c, T.U g i k * T.V g b c * N (k, c) (m, d)) * star (T.U g j m * T.V g b d) := by
      rw [Action.act, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun d _ => ?_
      rw [Matrix.mul_apply, Fintype.sum_prod_type]; rfl
    rw [s1]
    calc _ = ∑ m, ∑ d, ∑ k, ∑ c, T.U g i k * star (T.U g j m) * ((T.V g b c * star (T.V g b d)) * N (k, c) (m, d)) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun d _ => by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [star_mul']; ring
      _ = ∑ m, ∑ k, ∑ d, ∑ c, T.U g i k * star (T.U g j m) * ((T.V g b c * star (T.V g b d)) * N (k, c) (m, d)) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = ∑ k, ∑ m, ∑ d, ∑ c, T.U g i k * star (T.U g j m) * ((T.V g b c * star (T.V g b d)) * N (k, c) (m, d)) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by
          rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]
  have inner : ∀ k m, ∑ b, ∑ c, ∑ d, (T.V g b c * star (T.V g b d)) * N (k, c) (m, d) = if k = m then ((q / Fintype.card A : ℝ) : ℂ) else 0 := fun k m => by
    rw [← h.trace_out k m, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single c]
    · rw [← Finset.sum_mul, v]; simp
    · intro d _ hd; rw [← Finset.sum_mul, v]; simp [hd]
    · simp
  have u := congrFun (congrFun (T.hU g) i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at u
  rw [Finset.sum_congr rfl fun b _ => e b]
  calc _ = ∑ k, ∑ m, T.U g i k * star (T.U g j m) * ∑ b, ∑ c, ∑ d, (T.V g b c * star (T.V g b d)) * N (k, c) (m, d) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
    _ = ∑ k, T.U g i k * star (T.U g j k) * ((q / Fintype.card A : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · rw [inner]; simp
        · intro m _ hm; rw [inner]; simp [Ne.symm hm]
        · simp
    _ = _ := by
        rw [← Finset.sum_mul]
        have : ∑ k, T.U g i k * star (T.U g j k) = if i = j then 1 else 0 := by
          rw [← u]; exact Finset.sum_congr rfl fun k _ => by rw [Matrix.conjTranspose_apply]
        rw [this]; split_ifs <;> simp

theorem Action.twirl_choi (T : Action A B G) {N : Matrix (A × B) (A × B) ℂ} {q : ℝ} (h : IsChoi N q) : IsChoi (T.twirl N) q := by
  refine ⟨(Matrix.posSemidef_sum _ fun g _ => (T.act_choi g h).psd).smul (Complex.zero_le_real.2 (by positivity)), fun i j => ?_⟩
  simp only [Action.twirl_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl fun g _ => (T.act_choi g h).trace_out i j, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_assoc, card_inv_mul, one_mul]

theorem Action.twirl_cp (T : Action A B G) : (choiMap T.twirl).PosSemidef := by
  have : choiMap T.twirl = ((1 / Fintype.card G : ℝ) : ℂ) • ∑ g, ketbra (fun x : (A × B) × (A × B) => (T.U g ⊗ₖ T.V g) x.2 x.1) := by
    ext x y
    rw [choiMap, Action.twirl_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Action.act, Matrix.mul_apply, Finset.sum_eq_single y.1]
    · rw [Matrix.mul_apply, Finset.sum_eq_single x.1]
      · simp [unit, ketbra, vecMulVec_apply, Matrix.conjTranspose_apply]
      · intro s _ hs; simp [unit, hs]
      · simp
    · intro s _ hs
      rw [Matrix.mul_apply, Finset.sum_eq_zero fun t _ => by simp [unit, hs], zero_mul]
    · simp
  rw [this]
  exact (Matrix.posSemidef_sum _ fun g _ => ketbra_psd _).smul (Complex.zero_le_real.2 (by positivity))

/-- **Corollary 2**: if max(a, b) ≥ 3, no finite group action has the dephasing-covariant channels as its equivariant channels -/
theorem no_group {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h3 : 3 ≤ a ∨ 3 ≤ b) (T : Action (Fin a) (Fin b) G) :
    ¬ ∀ N : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ, IsChoi N 1 → (Cov N ↔ T.Inv N) := by
  intro h
  have hΦ : Average T.twirl 1 := ⟨T.twirl_cp, fun N hN => (h _ (T.twirl_choi hN)).2 (T.twirl_inv N), fun N hN hc => by
    rw [T.twirl_fix ((h N hN).1 hc)]; simp⟩
  obtain ⟨p, q⟩ := average_optimal ha hb zero_le_one hΦ
  rcases h3 with k | k
  · have : (3 : ℝ) ≤ a := by exact_mod_cast k
    linarith
  · have : (3 : ℝ) ≤ b := by exact_mod_cast k
    linarith

/-- **Theorem 4(a)**: for a finite group, demanding equivariant parts costs nothing -/
theorem group_price (T : Action A B G) {J σ : Matrix (P × (A × B)) (P × (A × B)) ℂ} (hJ : J.IsHermitian)
    (sym : ∀ g, ((1 : Matrix P P ℂ) ⊗ₖ (T.U g ⊗ₖ T.V g)) * J * ((1 : Matrix P P ℂ) ⊗ₖ (T.U g ⊗ₖ T.V g))ᴴ = J)
    (hσ : ClassicalWeight (fun _ => True) σ) : ∃ σ', Nonempty (ClassicalWeight T.Inv σ') ∧ traceDist J σ' ≤ traceDist J σ := by
  obtain ⟨Y, _, φ, N, q, h1, h2, h3, h4, h5, _, rfl⟩ := hσ
  have σh : (∑ y, φ y ⊗ₖ N y).IsHermitian := (Matrix.posSemidef_sum _ fun y _ => (h1 y).kronecker (h3 y).psd).isHermitian
  refine ⟨∑ y, φ y ⊗ₖ T.twirl (N y), ⟨⟨Y, inferInstance, φ, fun y => T.twirl (N y), q, h1, h2, fun y => T.twirl_choi (h3 y), h4, h5,
    fun y => T.twirl_inv _, rfl⟩⟩, ?_⟩
  set W : G → Matrix (P × (A × B)) (P × (A × B)) ℂ := fun g => (1 : Matrix P P ℂ) ⊗ₖ (T.U g ⊗ₖ T.V g) with hW
  have WW : ∀ g, (W g)ᴴ * W g = 1 := fun g => by
    have u : (T.U g)ᴴ * T.U g = 1 := mul_eq_one_comm.1 (T.hU g)
    rw [hW]; simp only
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, u, T.hV]
    simp
  have conj : ∀ {X : Matrix (P × (A × B)) (P × (A × B)) ℂ} {c : ℝ}, TN X c → ∀ g, TN (W g * X * (W g)ᴴ) c := by
    rintro X c ⟨R, Q, hR, hQ, rfl, t⟩ g
    have tr : ∀ M, (W g * M * (W g)ᴴ).trace = M.trace := fun M => by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, WW, Matrix.one_mul]
    exact ⟨_, _, hR.mul_mul_conjTranspose_same _, hQ.mul_mul_conjTranspose_same _, by rw [Matrix.mul_sub, Matrix.sub_mul], by rw [tr, tr]; exact t⟩
  have each : ∀ g, W g * (∑ y, φ y ⊗ₖ N y) * (W g)ᴴ = ∑ y, φ y ⊗ₖ T.act g (N y) := fun g => by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hW]; simp only
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]; rfl
  have dec : J - ∑ y, φ y ⊗ₖ T.twirl (N y) = ((1 / Fintype.card G : ℝ) : ℂ) • ∑ g, W g * (J - ∑ y, φ y ⊗ₖ N y) * (W g)ᴴ := by
    have s : ∀ g, W g * (J - ∑ y, φ y ⊗ₖ N y) * (W g)ᴴ = J - ∑ y, φ y ⊗ₖ T.act g (N y) := fun g => by
      rw [Matrix.mul_sub, Matrix.sub_mul, each, sym g]
    rw [Finset.sum_congr rfl fun g _ => s g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_sub, smul_smul,
      card_inv_mul, one_smul, Finset.sum_comm, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    ext ⟨r, c⟩ ⟨r', d⟩
    simp only [kroneckerMap_apply, Action.twirl_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by ring
  have t := (TN.sum Finset.univ fun g _ => conj (TN_traceDist hJ σh) g).smul (by positivity : (0 : ℝ) ≤ 1 / Fintype.card G)
  rw [← dec, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at t
  have c : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have v : 1 / (Fintype.card G : ℝ) * (Fintype.card G * (2 * traceDist J (∑ y, φ y ⊗ₖ N y))) = 2 * traceDist J (∑ y, φ y ⊗ₖ N y) := by field_simp
  rw [v] at t
  have nn : 0 ≤ traceDist J (∑ y, φ y ⊗ₖ N y) := by
    unfold traceDist; split_ifs
    · exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
    · exact le_rfl
  refine (traceDist_le t (by positivity)).trans (le_of_eq (by ring))
end Groups

/-! ### Theorem 4(b): the price of equivariant sharing without a group -/

theorem TN.hadamard {n : Type*} [Fintype n] [DecidableEq n] {X M : Matrix n n ℂ} {c : ℝ} (h : TN X c) (hM : M.PosSemidef) (d : ∀ i, M i i = 1) :
    TN (X ⊙ M) c := by
  obtain ⟨P, Q, hP, hQ, rfl, t⟩ := h
  have tr : ∀ R : Matrix n n ℂ, (R ⊙ M).trace = R.trace := fun R => by simp [Matrix.trace, Matrix.hadamard_apply, d]
  exact ⟨_, _, hP.hadamard hM, hQ.hadamard hM, by ext i j; simp [Matrix.hadamard_apply, sub_mul], by rw [tr, tr]; exact t⟩

/-- the layer with dephased input -/
def dephLayer {P A B : Type} [DecidableEq A] (J : Matrix (P × (A × B)) (P × (A × B)) ℂ) : Matrix (P × (A × B)) (P × (A × B)) ℂ :=
  fun x y => if x.2.1 = y.2.1 then J x y else 0

/-- **Theorem 4(b)**: Delta_M ≤ Delta + (1 - l) kappa, where l (a - 1) ≤ 1, l (b - 1) ≤ 1 (the best choice is l = 1/(d - 1)) and
kappa is the distance between the layer and the layer with dephased input -/
theorem monoid_price {P : Type} [Fintype P] [DecidableEq P] {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1)
    (la : l * (a - 1) ≤ 1) (lb : l * (b - 1) ≤ 1) {J σ : Matrix (P × (Fin a × Fin b)) (P × (Fin a × Fin b)) ℂ} (hJ : J.IsHermitian)
    (cov : ∀ x x', Cov (fun u v => J (x, u) (x', v))) (hσ : ClassicalWeight (fun _ => True) σ) :
    ∃ σ', Nonempty (ClassicalWeight Cov σ') ∧ traceDist J σ' ≤ traceDist J σ + (1 - l) * traceDist J (dephLayer J) := by
  obtain ⟨Y, _, φ, N, q, h1, h2, h3, h4, h5, _, rfl⟩ := hσ
  have Mpsd : (mult a b l).PosSemidef := (mult_psd_iff ha hb l0).2 ⟨la, lb⟩
  have σh : (∑ y, φ y ⊗ₖ N y).IsHermitian := (Matrix.posSemidef_sum _ fun y _ => (h1 y).kronecker (h3 y).psd).isHermitian
  have Jdh : (dephLayer J).IsHermitian := by
    ext x y
    rw [Matrix.conjTranspose_apply, dephLayer, dephLayer]
    by_cases h : x.2.1 = y.2.1
    · simp only [h, ite_true]; exact hJ.apply x y
    · simp [h, Ne.symm h]
  refine ⟨∑ y, φ y ⊗ₖ (N y ⊙ mult a b l), ⟨⟨Y, inferInstance, φ, fun y => N y ⊙ mult a b l, q, h1, h2, fun y => ⟨(h3 y).psd.hadamard Mpsd, fun i j => ?_⟩,
    h4, h5, fun y => ?_, rfl⟩⟩, ?_⟩
  · rw [← (h3 y).trace_out i j]
    by_cases h : i = j
    · subst h; exact Finset.sum_congr rfl fun x _ => by rw [Matrix.hadamard_apply, mult_entry]; simp
    · rw [(h3 y).trace_out i j, ite_eq_right h]
      exact Finset.sum_eq_zero fun x _ => by rw [Matrix.hadamard_apply, mult_entry]; simp [h]
  · exact cov_of_entries (fun i x z h => by rw [Matrix.hadamard_apply, mult_entry]; simp [h]) (fun i j x h => by rw [Matrix.hadamard_apply, mult_entry]; simp [h])
  set M : Matrix (P × (Fin a × Fin b)) (P × (Fin a × Fin b)) ℂ := (mult a b l).submatrix Prod.snd Prod.snd with hM
  have MM : M.PosSemidef := Mpsd.submatrix _
  have Md : ∀ x, M x x = 1 := fun x => by rw [hM, Matrix.submatrix_apply]; obtain ⟨_, i, x⟩ := x; rw [mult_entry]; simp
  have dec : J - ∑ y, φ y ⊗ₖ (N y ⊙ mult a b l) = (J - ∑ y, φ y ⊗ₖ N y) ⊙ M + ((1 - l : ℝ) : ℂ) • (J - dephLayer J) := by
    ext ⟨r, i, x⟩ ⟨r', j, z⟩
    have s1 : (∑ y, φ y ⊗ₖ (N y ⊙ mult a b l)) (r, i, x) (r', j, z) = (∑ y, φ y ⊗ₖ N y) (r, i, x) (r', j, z) * mult a b l (i, x) (j, z) := by
      rw [Matrix.sum_apply, Matrix.sum_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by simp only [kroneckerMap_apply, Matrix.hadamard_apply]; ring
    rw [Matrix.sub_apply, s1, Matrix.add_apply, Matrix.hadamard_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply, hM, Matrix.submatrix_apply, mult_entry,
      smul_eq_mul, dephLayer]
    by_cases h : i = j <;> by_cases k : x = z
    · simp [h, k]
    · have e : J (r, i, x) (r', i, z) = 0 := (cov r r').same_input k
      subst h; simp [k, e]
    · have e : J (r, i, x) (r', j, x) = 0 := (cov r r').same_output h
      subst k; simp [h, e]
    · simp [h, k]; ring
  have t := ((TN_traceDist hJ σh).hadamard MM Md).add ((TN_traceDist hJ Jdh).smul (by linarith : (0 : ℝ) ≤ 1 - l))
  rw [← dec] at t
  have nn : ∀ X Y : Matrix (P × (Fin a × Fin b)) (P × (Fin a × Fin b)) ℂ, 0 ≤ traceDist X Y := fun X Y => by
    unfold traceDist; split_ifs
    · exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
    · exact le_rfl
  have p1 := nn J (∑ y, φ y ⊗ₖ N y); have p2 := nn J (dephLayer J)
  have p3 : 0 ≤ (1 - l) * traceDist J (dephLayer J) := mul_nonneg (by linarith) p2
  refine (traceDist_le t (by nlinarith)).trans (le_of_eq (by ring))

/-! ### Theorem 6, upper bound: the explicit equivariant competitor -/
section Competitor

/-- the two halves of the covariant part y: level 0 with level 2, level 1 with level 2 -/
def half₀ (y : Fin 4) : AB₆ → ℂ := fun u => !![Complex.I ^ (y : ℕ) / 2, 0, 0; 0, 0, 1 / 2] u.1 u.2
def half₁ (y : Fin 4) : AB₆ → ℂ := fun u => !![0, star (Complex.I ^ (y : ℕ)) / 2, 0; 0, 0, 1 / 2] u.1 u.2

def part₆ (y : Fin 4) : Matrix AB₆ AB₆ ℂ := ketbra (half₀ y) + ketbra (half₁ y)

theorem part₆_apply (y : Fin 4) (u v : AB₆) : part₆ y u v = half₀ y u * star (half₀ y v) + half₁ y u * star (half₁ y v) := rfl

theorem unit_phase (y : Fin 4) : Complex.I ^ (y : ℕ) * star (Complex.I ^ (y : ℕ)) = 1 := by
  rw [star_pow, ← mul_pow, show star Complex.I = -Complex.I from Complex.conj_I, mul_neg, Complex.I_mul_I]; simp

def σ₆ : Matrix (Fin 2 × AB₆) (Fin 2 × AB₆) ℂ := ∑ y : Fin 4, ketbra (mvec y) ⊗ₖ ((1 / 4 : ℂ) • part₆ y)

theorem part₆_choi (y : Fin 4) : IsChoi ((1 / 4 : ℂ) • part₆ y) (1 / 4) := by
  have p := unit_phase y
  refine ⟨((ketbra_psd _).add (ketbra_psd _)).smul (Complex.le_def.2 ⟨by norm_num, by norm_num⟩), fun i j => ?_⟩
  simp only [Matrix.smul_apply, part₆_apply, smul_eq_mul, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [half₀, half₁] <;> (try simp only [← starRingEnd_apply] at p) <;>
    (try simp only [map_pow, Complex.conj_I] at p ⊢) <;> first | linear_combination (1 / 8 : ℂ) * p | norm_num

theorem part₆_cov (y : Fin 4) : Cov ((1 / 4 : ℂ) • part₆ y) := by
  refine (covariant (Fin 2) (Fin 3)).smul_mem _ (cov_of_entries (fun i a b hab => ?_) (fun i j a hij => ?_))
  · rw [part₆_apply]
    fin_cases i <;> fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | simp [half₀, half₁]
  · rw [part₆_apply]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> first | exact absurd rfl hij | simp [half₀, half₁]

def σ₆_classical : ClassicalWeight Cov σ₆ where
  Y := Fin 4
  fin := inferInstance
  φ y := ketbra (mvec y)
  N y := (1 / 4 : ℂ) • part₆ y
  q _ := 1 / 4
  φ_psd := J₆_classical.φ_psd
  φ_trace := J₆_classical.φ_trace
  choi := part₆_choi
  q_sum := by simp
  povm := J₆_classical.povm
  parts := part₆_cov
  eq := rfl

theorem σ₆_apply (x x' : Fin 2) (u v : AB₆) : σ₆ (x, u) (x', v)
    = ∑ y : Fin 4, 1 / 4 * ((mvec y x * star (mvec y x')) * (half₀ y u * star (half₀ y v) + half₁ y u * star (half₁ y v))) := by
  rw [σ₆, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [kroneckerMap_apply, Matrix.smul_apply, part₆_apply, smul_eq_mul]
  show mvec y x * star (mvec y x') * _ = _
  ring

set_option maxHeartbeats 4000000 in
theorem diff₆ : J₆ - σ₆ = (((Real.sqrt 2 - 1) / 8 : ℝ) : ℂ) • W₆ := by
  have s2 : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
    have h : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      have := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num); exact_mod_cast this.ne'
    rw [inv_eq_iff_eq_inv, eq_comm, inv_div, div_eq_iff h, sqrt2_mul]
  have r2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by rw [sq, sqrt2_mul]
  have r3 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 3 = 2 * ((Real.sqrt 2 : ℝ) : ℂ) := by rw [pow_succ, r2]
  have r4 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, r2]; norm_num
  ext ⟨x, i, a⟩ ⟨x', j, b⟩
  rw [Matrix.sub_apply, J₆_apply, σ₆_apply, Matrix.smul_apply, ← Finset.sum_sub_distrib, Fin.sum_univ_four]
  fin_cases x <;> fin_cases x' <;> fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [mvec, t6, half₀, half₁, W₆, Complex.conj_ofReal, I_cube, s2] <;> ring_nf <;>
    (try simp only [r2, r3, r4, Complex.I_sq, I_cube, I_four]) <;> (try ring_nf) <;>
    (try (simp only [s2]; ring_nf)) <;> (try (simp only [r2, r3, r4]; ring_nf))

theorem TN_W₆ : TN W₆ 4 := by
  have h := W₆_herm; have h3 := W₆_cube
  have h4 : W₆ * W₆ * (W₆ * W₆) = W₆ * W₆ := by rw [← Matrix.mul_assoc, h3]
  have h5 : W₆ * (W₆ * W₆) = W₆ := by rw [← Matrix.mul_assoc, h3]
  have q : (0 : ℂ) ≤ 1 / 4 := Complex.le_def.2 ⟨by norm_num, by norm_num⟩
  have e1 : (1 / 2 : ℂ) • (W₆ * W₆ + W₆) = (1 / 4 : ℂ) • ((W₆ * W₆ + W₆)ᴴ * (W₆ * W₆ + W₆)) := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, h, Matrix.add_mul, Matrix.mul_add, h3, h4, h5]; module
  have e2 : (1 / 2 : ℂ) • (W₆ * W₆ - W₆) = (1 / 4 : ℂ) • ((W₆ * W₆ - W₆)ᴴ * (W₆ * W₆ - W₆)) := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, h, Matrix.sub_mul, Matrix.mul_sub, h3, h4, h5]; module
  refine ⟨(1 / 2 : ℂ) • (W₆ * W₆ + W₆), (1 / 2 : ℂ) • (W₆ * W₆ - W₆), ?_, ?_, by module, ?_⟩
  · rw [e1]; exact (Matrix.posSemidef_conjTranspose_mul_self _).smul q
  · rw [e2]; exact (Matrix.posSemidef_conjTranspose_mul_self _).smul q
  · have t : (W₆ * W₆).trace = 4 := by rw [W₆_trace]; simp [W₆]; norm_num
    rw [← Complex.add_re, ← Matrix.trace_add, ← smul_add, show W₆ * W₆ + W₆ + (W₆ * W₆ - W₆) = (2 : ℂ) • (W₆ * W₆) by module, smul_smul,
      Matrix.trace_smul, t]
    norm_num

/-- **Theorem 6, exact value**: the bound (sqrt 2 - 1)/4 is reached by a classical-weight layer with covariant parts -/
theorem separation₆_exact : traceDist J₆ σ₆ = (Real.sqrt 2 - 1) / 4 := by
  refine le_antisymm ?_ (separation₆ σ₆_classical)
  have s : (0 : ℝ) ≤ (Real.sqrt 2 - 1) / 8 := by
    have : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
    linarith
  have t := TN_W₆.smul s
  rw [← diff₆] at t
  exact (traceDist_le t (by linarith)).trans (le_of_eq (by ring))
end Competitor

#print axioms separation₆_exact
#print axioms average_optimal
#print axioms average_exists
#print axioms no_group
#print axioms group_price
#print axioms monoid_price

end Qcat
