/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Definition 5.23, the last sentence: on a small chart the logarithm of `F₄` is the principal matrix
logarithm.

The principal logarithm of an orthogonal operator without the eigenvalue `-1` is the skew operator
`X` with this exponential and with eigenvalues in the open interval from `-πi` to `πi`, that is with
operator norm less than `π`. It is unique: if `X` and `Z` are two such operators, then `Z` is a
polynomial in `exp Z = exp X`, so it commutes with `X`; hence `exp (Z - X) = 1`, and a skew operator
of norm less than `2π` with this exponential is zero.
-/
import AlbertPairChannels.LogPolynomial

namespace AlbertPairChannels

open Finset J
open NormedSpace (exp)
open scoped RealInnerProductSpace

section general

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- A skew operator of norm less than `2π` whose exponential is the identity is zero. -/
lemma skew_eq_zero_of_exp {Z : H →L[ℝ] H} (hs : ∀ x y, ⟪Z x, y⟫ = -⟪x, Z y⟫)
    (hn : ‖Z‖ < 2 * Real.pi) (h : exp Z = 1) : Z = 0 := by
  let S : H →ₗ[ℝ] H := -(Z.toLinearMap ∘ₗ Z.toLinearMap)
  have hS : ∀ x, S x = -Z (Z x) := fun _ => rfl
  have hSs : S.IsSymmetric := fun x y => by
    rw [hS, hS, inner_neg_left, inner_neg_right, hs, hs x, neg_neg]
  let b := hSs.eigenvectorBasis rfl
  refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun i => ?_)
  rw [b.coe_toBasis]
  change Z (b i) = 0
  by_contra h0
  have h1 : ⟪b i, b i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]
  have hb : Z (Z (b i)) = -(‖Z (b i)‖ ^ 2) • b i := by
    have h2 : S (b i) = hSs.eigenvalues rfl i • b i := hSs.apply_eigenvectorBasis rfl i
    rw [hS, neg_eq_iff_eq_neg, ← neg_smul] at h2
    have h3 := hs (b i) (Z (b i))
    rw [h2, real_inner_smul_right, h1, real_inner_self_eq_norm_sq] at h3
    rw [h2, h3]
    congr 1; ring
  have hθ : ‖Z (b i)‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h2 := exp_apply_eigen hθ hb
  rw [h] at h2
  have h3 := congrArg (fun x => ⟪b i, x⟫) h2
  have h4 : ⟪b i, Z (b i)⟫ = 0 := by
    have h5 := hs (b i) (b i)
    rw [real_inner_comm] at h5
    linarith
  simp only [one_apply_eq_self, inner_add_right, real_inner_smul_right, h4, h1] at h3
  have h5 := Z.le_opNorm (b i)
  rw [b.norm_eq_one, mul_one] at h5
  have h6 := (Real.cos_eq_one_iff_of_lt_of_lt (x := ‖Z (b i)‖)
    (by linarith [norm_nonneg (Z (b i)), Real.pi_pos]) (h5.trans_lt hn)).1 (by linarith)
  exact hθ h6

/-- Two skew operators of norm less than `π` with the same exponential are equal. -/
theorem skew_log_unique {X Z : H →L[ℝ] H} (hX : ∀ x y, ⟪X x, y⟫ = -⟪x, X y⟫)
    (hZ : ∀ x y, ⟪Z x, y⟫ = -⟪x, Z y⟫) (hXn : ‖X‖ < Real.pi) (hZn : ‖Z‖ < Real.pi)
    (h : exp X = exp Z) : X = Z := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ (H →L[ℝ] H)
  obtain ⟨p, hp⟩ := skew_mem_adjoin hZ hZn
  have h1 : Commute X.toLinearMap Z.toLinearMap := by
    rw [hp, ← h]
    refine Polynomial.induction_on' (motive := fun p => Commute X.toLinearMap
      (Polynomial.aeval (exp X).toLinearMap p)) p (fun p q hp hq => ?_) fun n r => ?_
    · rw [map_add]; exact hp.add_right hq
    · rw [Polynomial.aeval_monomial]
      refine (Algebra.commute_algebraMap_right r _).mul_right (Commute.pow_right ?_ n)
      have h2 : Commute X (exp X) := (Commute.refl X).exp_right
      exact LinearMap.ext fun x => congrArg (fun A : H →L[ℝ] H => A x) h2.eq
  have h2 : Commute X Z :=
    ContinuousLinearMap.ext fun x => LinearMap.congr_fun h1.eq x
  have h3 : exp (X - Z) = 1 := by
    rw [sub_eq_add_neg, NormedSpace.exp_add_of_commute h2.neg_right, h,
      ← NormedSpace.exp_add_of_commute (Commute.refl Z).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  refine sub_eq_zero.1 (skew_eq_zero_of_exp (fun x y => ?_) ?_ h3)
  · change ⟪X x - Z x, y⟫ = -⟪x, X y - Z y⟫
    rw [inner_sub_left, inner_sub_right, hX, hZ]; ring
  · linarith [norm_sub_le X Z]

end general

/-- **Definition 5.23**, the last sentence: let `B` be a chart of the logarithm whose elements have
norm less than `π`, that is with weights in `(-π, π)`. On the image of `B` the logarithm of `F₄` is
the principal matrix logarithm, the only skew operator `X` of norm less than `π` with
`exp X = g`. -/
theorem logF_principal {B : Set (J →L[ℝ] J)} (hB : IsLogChart B) (hn : ∀ Z ∈ B, ‖Z‖ < Real.pi)
    {g : F4} (h : ∃ Z ∈ B, exp Z = F4.toCLM g) :
    ((∀ x y, ⟪logF B g x, y⟫ = -⟪x, logF B g y⟫) ∧ ‖logF B g‖ < Real.pi ∧
      exp (logF B g) = F4.toCLM g) ∧
    ∀ X : J →L[ℝ] J, (∀ x y, ⟪X x, y⟫ = -⟪x, X y⟫) → ‖X‖ < Real.pi → exp X = F4.toCLM g →
      X = logF B g := by
  obtain ⟨Z, hZ, h1⟩ := h
  have h2 : ∀ x y, ⟪Z x, y⟫ = -⟪x, Z y⟫ := fun x y =>
    DerJ.inner_left (D := Z.toLinearMap) (hB.mem_derC hZ) x y
  rw [logF_eq hB hZ h1.symm]
  exact ⟨⟨h2, hn Z hZ, h1⟩, fun X hX hXn hXe =>
    skew_log_unique hX h2 hXn (hn Z hZ) (hXe.trans h1.symm)⟩

/-- **Definition 5.23**: there are charts whose elements have norm less than `π`. -/
theorem exists_logChart_principal : ∃ B, IsLogChart B ∧ ∀ Z ∈ B, ‖Z‖ < Real.pi := by
  obtain ⟨r, hr, h⟩ := exists_logChart
  exact ⟨_, h (min r Real.pi) (lt_min hr Real.pi_pos) (min_le_left _ _), fun Z hZ =>
    (mem_ball_zero_iff.1 hZ.1).trans_le (min_le_right _ _)⟩

end AlbertPairChannels
