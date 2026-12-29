/-
"How many points can a rotation separate?", Section 5 (Theorem 1.4) for a set `S` of mass
distributions that has what the masses of the primitive idempotents of `H₃(K)` have: `IdemMass`.

The upper bound is the Chebyshev bound with `k = 3`. For the lower bound the paper lists the
eigenvalues of the Gram matrix `Γ₃` of an explicit pair; here `Γ₃ - B₃` is shown to be positive
semidefinite by writing its quadratic form as a sum of two squares with nonnegative coefficients.
-/
import RotationSeparation.Limit

namespace RotationSeparation

open MeasureTheory Finset

/-- The mass `w` on the plane `ω₁₂` and `1 - w` at `0`. -/
def massPair (w : ℝ) : Pl → ℝ := fun v => if v = (2, 0) then w else 0

/-- The mass `1/3` on each of the three planes `ω_ij`, and none at `0`. -/
noncomputable def massStar : Pl → ℝ := fun v => if v.2 = 0 then 1 / 3 else 0

/-- What the masses of the primitive idempotents of `H₃(K)` have. (F3) of the paper: a primitive
idempotent with the diagonal `a` has the mass `3 a_i a_j` in the block `J_ij`. And Lemma 8.5: the
distributions `massPair w`, `0 ≤ w ≤ 3/4`, and `massStar` occur. -/
structure IdemMass (K : Alg) (S : Set (Pl → ℝ)) : Prop extends MassSet K S where
  block : ∀ m ∈ S, ∃ a : Fin 3 → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧
    ∀ k, ∑ s, m (k, s) = 3 * a (k + 1) * a (k + 2)
  pair : ∀ w ∈ Set.Icc (0 : ℝ) (3 / 4), massPair w ∈ S
  star : massStar ∈ S

variable {K : Alg} {S : Set (Pl → ℝ)}

lemma sum_massPair (w : ℝ) (f : Pl → ℝ) : ∑ v, massPair w v * f v = w * f (2, 0) := by
  rw [Finset.sum_eq_single (2, 0)]
  · simp [massPair]
  · intro v _ hv; simp [massPair, hv]
  · simp

lemma sum_massPair_one (w : ℝ) : ∑ v, massPair w v = w := by
  simpa using sum_massPair w fun _ => 1

lemma sum_massStar (f : Pl → ℝ) :
    ∑ v, massStar v * f v = 1 / 3 * (f (0, 0) + f (1, 0) + f (2, 0)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, massStar]
  simp only [↓reduceIte, Fin.isValue, one_ne_zero, Fin.reduceEq, zero_mul, add_zero]
  ring

lemma sum_massStar_one : ∑ v, massStar v = 1 := by
  have := sum_massStar fun _ => 1
  simp only [mul_one] at this
  rw [this]; norm_num

lemma mem_planes_zero (K : Alg) (k : Fin 3) : (k, 0) ∈ planes K := by
  cases K <;> revert k <;> decide

lemma isMass_pair (K : Alg) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) : IsMass K (massPair w) where
  nonneg v := by unfold massPair; split <;> simp [hw.1]
  supp v hv := by
    refine ite_eq_right fun h => hv ?_
    rw [h]; exact mem_planes_zero K 2
  sum_le := by rw [sum_massPair_one]; exact hw.2

lemma isMass_star (K : Alg) : IsMass K massStar where
  nonneg v := by unfold massStar; split <;> norm_num
  supp v hv := by
    refine ite_eq_right fun h => hv ?_
    obtain ⟨k, s⟩ := v
    simp only at h; rw [h]; exact mem_planes_zero K k
  sum_le := by rw [sum_massStar_one]

/-! ### The reference rotation -/

/-- The torus element of the reference rotation `r_φ`: the coordinates
`(t₀, t₁, t₂, t₃) = (0, φ, -φ, 0)`. -/
def tref (φ : ℝ) : Fin 4 → ℝ := ![0, φ, -φ, 0]

lemma tref_mem (K : Alg) (φ : ℝ) : tref φ ∈ torus K := by
  cases K
  · exact ⟨rfl, by simp [tref]⟩
  · rfl
  · trivial

lemma ang_tref (φ : ℝ) :
    ang (0, 0) (tref φ) = -φ ∧ ang (1, 0) (tref φ) = -φ ∧ ang (2, 0) (tref φ) = 2 * φ := by
  obtain ⟨h1, h2, h3, -⟩ := ang_values (tref φ)
  rw [h1, h2, h3]
  simp only [tref, Matrix.cons_val]
  refine ⟨by ring, by ring, by ring⟩

/-- The defect of `exp(φ, -φ, 0)` is `Δ_φ`. -/
theorem defT_tref (K : Alg) (φ : ℝ) : defT K (tref φ) = Dref K.d φ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := ang_values (tref φ)
  simp only [tref, Matrix.cons_val] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have e3 : φ - -φ = 2 * φ := by ring
  rw [defT_eq, Dref]
  cases K with
  | C =>
    rw [planes_C, sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [tref, h1, h2, h3, e3]
    norm_num [Alg.d, Alg.h, Alg.n]; ring
  | H =>
    rw [planes_H, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [tref, h1, h2, h3, h4, h5, h6, e3]
    norm_num [Alg.d, Alg.h, Alg.n]; ring
  | O =>
    rw [planes_O, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, Fin.sum_univ_four]
    simp only [tref, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, e3]
    norm_num [Alg.d, Alg.h, Alg.n]; ring

/-- The Toeplitz matrix of `(1 - w) δ_0 + w/2 (δ_{2φ} + δ_{-2φ})`. -/
lemma toep_pair {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) (φ : ℝ) {k : ℕ} (i j : Fin k) :
    toep k (nu (massPair w) (tref φ)) i j =
      1 - w + w * Real.cos (((i : ℝ) - j) * (2 * φ)) := by
  rw [toep_nu_apply (isMass_pair .C hw), sum_massPair, sum_massPair_one, (ang_tref φ).2.2]

/-- The Toeplitz matrix of `(δ_φ + δ_{-φ}) / 3 + (δ_{2φ} + δ_{-2φ}) / 6`. -/
lemma toep_star (φ : ℝ) {k : ℕ} (i j : Fin k) :
    toep k (nu massStar (tref φ)) i j =
      2 / 3 * Real.cos (((i : ℝ) - j) * φ) + 1 / 3 * Real.cos (((i : ℝ) - j) * (2 * φ)) := by
  rw [toep_nu_apply (isMass_star .C), sum_massStar, sum_massStar_one, (ang_tref φ).1,
    (ang_tref φ).2.1, (ang_tref φ).2.2, mul_neg, Real.cos_neg]
  ring

/-! ### Three points -/

/-- The mass on `± 2φ` for which the Chebyshev vector is an eigenvector: `(1 + ρ) / (ρ² + 2)` with
`ρ = 2 cos² φ`. -/
noncomputable def wthree (φ : ℝ) : ℝ :=
  (1 + 2 * Real.cos φ ^ 2) / ((2 * Real.cos φ ^ 2) ^ 2 + 2)

lemma wthree_mem (φ : ℝ) : wthree φ ∈ Set.Icc (0 : ℝ) (3 / 4) := by
  unfold wthree
  set ρ := 2 * Real.cos φ ^ 2
  have h0 : 0 ≤ ρ := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (3 * ρ - 2)]

/-- The explicit pair of Section 5 reaches `B₃`. -/
lemma B_le_lamMin_pair {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 3)) :
    B 2 φ ≤ lamMin (toep 3 (nu (massPair (wthree φ)) (tref φ))) := by
  have hpi := Real.pi_pos
  have hφ' : φ ∈ Set.Icc 0 (Real.pi / 2) := ⟨hφ.1, by linarith [hφ.2]⟩
  have hw := wthree_mem φ
  have hw1 : wthree φ ∈ Set.Icc (0 : ℝ) 1 := ⟨hw.1, hw.2.trans (by norm_num)⟩
  rw [le_lamMin_iff (isHermitian_toep _ _) (by norm_num)]
  intro c
  have hc2 : 1 / 2 ≤ Real.cos φ := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hφ.1 (by linarith) hφ.2
  have hc1 := Real.cos_le_one φ
  set ρ := 2 * Real.cos φ ^ 2 with hρ
  have hρ1 : 1 / 2 ≤ ρ := by rw [hρ]; nlinarith
  have hρ2 : ρ ≤ 2 := by rw [hρ]; nlinarith
  have hwe : wthree φ = (1 + ρ) / (ρ ^ 2 + 2) := rfl
  have hB : B 2 φ = (2 - ρ) ^ 2 / (ρ ^ 2 + 2) := by
    rw [B_two hφ', show Real.sin φ ^ 4 = (Real.sin φ ^ 2) ^ 2 by ring, Real.sin_sq,
      show Real.cos φ ^ 2 = ρ / 2 by rw [hρ]; ring,
      show Real.cos φ ^ 4 = (ρ / 2) ^ 2 by rw [hρ]; ring]
    field_simp; ring
  have e1 : Real.cos (2 * φ) = ρ - 1 := by rw [Real.cos_two_mul]
  have e2 : Real.cos (2 * (2 * φ)) = 2 * (ρ - 1) ^ 2 - 1 := by rw [Real.cos_two_mul, e1]
  have m1 : wthree φ * (ρ ^ 2 + 2) = 1 + ρ := by rw [hwe]; field_simp
  have hD : 0 < ρ ^ 2 + 2 := by positivity
  set w := wthree φ
  set n1 := 1 - w + w * (ρ - 1) with hn1
  set n2 := 1 - w + w * (2 * (ρ - 1) ^ 2 - 1) with hn2
  have f1 : n1 = ρ * (2 * ρ - 1) / (ρ ^ 2 + 2) := by
    rw [eq_div_iff hD.ne', hn1]; linear_combination (ρ - 2) * m1
  have f2 : n2 = (2 * ρ - 1) * (ρ ^ 2 - 2) / (ρ ^ 2 + 2) := by
    rw [eq_div_iff hD.ne', hn2]; linear_combination (2 * (ρ - 1) ^ 2 - 2) * m1
  have hq : c ⬝ᵥ (Matrix.mulVec (toep 3 (nu (massPair w) (tref φ))) c) =
      c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + 2 * n1 * (c 0 * c 1 + c 1 * c 2) + 2 * n2 * (c 0 * c 2) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, toep_pair hw1]
    have a1 : Real.cos ((0 - 1) * (2 * φ)) = ρ - 1 := by
      rw [show (0 - 1) * (2 * φ) = -(2 * φ) by ring, Real.cos_neg, e1]
    have a2 : Real.cos ((0 - 2) * (2 * φ)) = 2 * (ρ - 1) ^ 2 - 1 := by
      rw [show (0 - 2) * (2 * φ) = -(2 * (2 * φ)) by ring, Real.cos_neg, e2]
    have a3 : Real.cos ((1 - 0) * (2 * φ)) = ρ - 1 := by rw [sub_zero, one_mul, e1]
    have a4 : Real.cos ((1 - 2) * (2 * φ)) = ρ - 1 := by
      rw [show (1 - 2) * (2 * φ) = -(2 * φ) by ring, Real.cos_neg, e1]
    have a5 : Real.cos ((2 - 0) * (2 * φ)) = 2 * (ρ - 1) ^ 2 - 1 := by rw [sub_zero, e2]
    have a6 : Real.cos ((2 - 1) * (2 * φ)) = ρ - 1 := by
      rw [show (2 - 1) * (2 * φ) = 2 * φ by ring, e1]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      sub_self, zero_mul, Real.cos_zero, a1, a2, a3, a4, a5, a6, ← hn1, ← hn2]
    ring
  rw [hq, hB, f1, f2]
  have hcc : c ⬝ᵥ c = c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three]; ring
  rw [hcc, ← sub_nonneg]
  have : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 +
      2 * (ρ * (2 * ρ - 1) / (ρ ^ 2 + 2)) * (c 0 * c 1 + c 1 * c 2) +
      2 * ((2 * ρ - 1) * (ρ ^ 2 - 2) / (ρ ^ 2 + 2)) * (c 0 * c 2) -
      (2 - ρ) ^ 2 / (ρ ^ 2 + 2) * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) =
      (2 * ρ - 1) / (2 * (ρ ^ 2 + 2)) *
        ((4 - ρ ^ 2) * (c 0 - c 2) ^ 2 + (ρ * (c 0 + c 2) + 2 * c 1) ^ 2) := by
    field_simp; ring
  rw [this]
  have h1 : 0 ≤ 4 - ρ ^ 2 := by nlinarith
  have h2 : 0 ≤ 2 * ρ - 1 := by linarith
  positivity

lemma B_two_eq {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    B 2 φ = 2 * (1 - Real.cos φ ^ 2) ^ 2 / (1 + 2 * Real.cos φ ^ 4) := by
  rw [B_two hφ, show Real.sin φ ^ 4 = (Real.sin φ ^ 2) ^ 2 by ring, Real.sin_sq]

lemma cos_ge_half_iff {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    1 / 2 ≤ Real.cos φ ↔ φ ≤ Real.pi / 3 := by
  have hpi := Real.pi_pos
  rw [← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos.le_iff_ge ⟨by positivity, by linarith⟩ ⟨hφ.1, by linarith [hφ.2]⟩

/-- **Theorem 1.4, second sentence**: the minimum of `1` and `B₃` is `B₃` exactly for
`φ ≤ π/3`. -/
theorem B_two_le_one_iff {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    B 2 φ ≤ 1 ↔ φ ≤ Real.pi / 3 := by
  have hc : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  rw [B_two_eq hφ, ← cos_ge_half_iff hφ, div_le_one (by positivity)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

lemma one_le_B_two_iff {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    1 ≤ B 2 φ ↔ Real.pi / 3 ≤ φ := by
  have hpi := Real.pi_pos
  have hc : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have h1 : Real.pi / 3 ≤ φ ↔ Real.cos φ ≤ 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact (Real.strictAntiOn_cos.le_iff_ge ⟨hφ.1, by linarith [hφ.2]⟩
      ⟨by positivity, by linarith⟩).symm
  rw [B_two_eq hφ, h1, le_div_iff₀ (by positivity)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- `Δ_{π/3} = (d + 3) / (3 d + 2)`. -/
theorem Dref_pi_div_three (d : ℕ) : Dref d (Real.pi / 3) = (d + 3) / (3 * d + 2) := by
  have : (3 * d + 2 : ℝ) ≠ 0 := by positivity
  rw [Dref_eq, Real.cos_pi_div_three]; field_simp; ring

/-- **Theorem 1.4 (Three points)** for a set `S` of mass distributions with the properties of
those of the primitive idempotents: `Λ₃(L) = min{1, B₃(L)}` for `L = Δ_φ`, `φ ∈ [0, π/2]`. -/
theorem IdemMass.three_points (hS : IdemMass K S) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    LamS K S 3 (Dref K.d φ) = min 1 (B 2 φ) := by
  have hpi := Real.pi_pos
  refine le_antisymm (le_min (hS.toMassSet.LamS_le_one (by norm_num) (Dref_nonneg _ _))
    (hS.toMassSet.chebyshev (n := 2) (by norm_num) hφ)) ?_
  have key : ∀ ψ ∈ Set.Icc 0 (Real.pi / 3), ψ ≤ φ → B 2 ψ ≤ LamS K S 3 (Dref K.d φ) := by
    intro ψ hψ h
    refine (B_le_lamMin_pair hψ).trans (hS.toMassSet.le_LamS (by norm_num) (tref_mem K ψ)
      (hS.pair _ (wthree_mem ψ)) ?_)
    rw [defT_tref]
    exact (strictMonoOn_Dref K.d).monotoneOn ⟨hψ.1, by linarith [hψ.2]⟩ hφ h
  rcases le_total φ (Real.pi / 3) with h | h
  · exact (min_le_right _ _).trans (key φ ⟨hφ.1, h⟩ le_rfl)
  · refine (min_le_left _ _).trans (le_trans ?_ (key (Real.pi / 3) ⟨by positivity, le_rfl⟩ h))
    exact (one_le_B_two_iff ⟨by positivity, by linarith⟩).2 le_rfl

/-- **Theorem 1.4, last statement**: `Δ_{π/3} = (d + 3) / (3 d + 2)` is the least defect at which
three points can be orthonormal. -/
theorem IdemMass.least_defect_three (hS : IdemMass K S) :
    IsLeast {L | ∃ t ∈ torus K, ∃ m ∈ S, defT K t = L ∧ toep 3 (nu m t) = 1}
      (((K.d : ℝ) + 3) / (3 * K.d + 2)) := by
  have hpi := Real.pi_pos
  have h3 : Real.pi / 3 ∈ Set.Icc 0 (Real.pi / 2) := ⟨by positivity, by linarith⟩
  rw [← Dref_pi_div_three]
  constructor
  · refine ⟨tref (Real.pi / 3), tref_mem K _, massPair (wthree (Real.pi / 3)),
      hS.pair _ (wthree_mem _), defT_tref K _, ?_⟩
    have hw := wthree_mem (Real.pi / 3)
    have hwe : wthree (Real.pi / 3) = 2 / 3 := by
      rw [wthree, Real.cos_pi_div_three]; norm_num
    rw [hwe] at hw ⊢
    ext i j
    rw [toep_pair ⟨hw.1, hw.2.trans (by norm_num)⟩]
    have e1 : Real.cos (2 * (Real.pi / 3)) = -1 / 2 := by
      rw [Real.cos_two_mul, Real.cos_pi_div_three]; norm_num
    have e2 : Real.cos (2 * (2 * (Real.pi / 3))) = -1 / 2 := by
      rw [Real.cos_two_mul, e1]; norm_num
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply] <;>
      first
      | (rw [e1]; norm_num)
      | (rw [e2]; norm_num)
  · rintro L ⟨t, -, m, hm, rfl, h1⟩
    by_contra hlt
    push Not at hlt
    have hr : defT K t ∈ Set.Icc 0 (Dref K.d (Real.pi / 2)) := by
      refine ⟨defT_nonneg K t, hlt.le.trans ?_⟩
      exact (strictMonoOn_Dref K.d).monotoneOn h3 ⟨by positivity, le_rfl⟩ h3.2
    obtain ⟨hp, he⟩ := phiL_spec hr
    have h2 := lamMin_nu_le_B (n := 2) (hS.mass m hm) (by norm_num) hp he.ge
    rw [h1, lamMin_one (by norm_num), one_le_B_two_iff hp] at h2
    have := (strictMonoOn_Dref K.d).monotoneOn h3 hp h2
    rw [he] at this
    exact absurd hlt (not_lt.2 this)

end RotationSeparation
