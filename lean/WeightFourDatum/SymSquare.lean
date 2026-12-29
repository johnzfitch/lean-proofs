/-
"The Weight-Four Datum", Section 2.2, for Lemma 2.2: symmetric operators on `𝔣₄`.

An element of `Sym² 𝔣₄` is written as a symmetric operator `S` on `𝔣₄`. The file shows that a
nonzero `S` with `-∑_C ad T_C S ad T_C = ν S` has `ν = 18`, `5` or `-2` (`symSq_eq_zero`). The
Casimir operator is `36 - 2 ν` there, so its values are `0`, `26`, `40`.

The paper takes this from the decomposition of `Sym² 𝔣₄` into irreducibles. Here it comes from two
identities for traces in `Quartic.lean`. The first (`trace_casimir`) is a contraction of
`bil_identity`, and it shows that the contraction `∑ S(T_C) T_C` is zero unless `ν` is `18` or `5`.
The second is `12 tr Z⁴ = (tr Z²)²` for a derivation `Z` (`quartic`), and it gives `ν = -2` if the
contraction is zero.
-/
import WeightFourDatum.Quartic

namespace WeightFourDatum

noncomputable section

open Albert
open LinearMap (trace)

attribute [local instance 100] LieRing.ofAssociativeRing

section

variable {κ : Type*} [Fintype κ] (t : OrthonormalBasis κ ℝ f4)

/-! ### Symmetric operators on `𝔣₄` -/

/-- Moving a map with a transpose from one factor to the other in a sum over an orthonormal
basis. -/
lemma sum_transpose {W : Type*} [AddCommGroup W] [Module ℝ W] (B : f4 →ₗ[ℝ] f4 →ₗ[ℝ] W)
    {A A' : Module.End ℝ f4} (h : ∀ X Y, (inner ℝ (A X) Y : ℝ) = inner ℝ X (A' Y)) :
    ∑ c, B (A (t c)) (t c) = ∑ c, B (t c) (A' (t c)) := by
  have h1 : ∀ X, X = ∑ d, (inner ℝ (t d) X : ℝ) • t d := fun X => by
    conv_lhs => rw [← t.sum_repr X]
    simp only [t.repr_apply_apply]
  have h2 : ∀ c, B (A (t c)) (t c) = ∑ d, (inner ℝ (t d) (A (t c)) : ℝ) • B (t d) (t c) :=
    fun c => by
      conv_lhs => rw [h1 (A (t c)), map_sum, LinearMap.sum_apply]
      simp only [map_smul, LinearMap.smul_apply]
  have h3 : ∀ c, B (t c) (A' (t c)) = ∑ d, (inner ℝ (t d) (A' (t c)) : ℝ) • B (t c) (t d) :=
    fun c => by
      conv_lhs => rw [h1 (A' (t c)), map_sum]
      simp only [map_smul]
  rw [Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_congr rfl fun c _ => h3 c, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [real_inner_comm, h]

lemma sum_transpose_lie {W : Type*} [AddCommGroup W] [Module ℝ W] (B : f4 →ₗ[ℝ] f4 →ₗ[ℝ] W)
    (Z : f4) : ∑ c, B ⁅Z, t c⁆ (t c) = -∑ c, B (t c) ⁅Z, t c⁆ := by
  have h := sum_transpose t B (A := LieAlgebra.ad ℝ f4 Z) (A' := -LieAlgebra.ad ℝ f4 Z)
    fun X Y => by
      rw [LieAlgebra.ad_apply, LinearMap.neg_apply, LieAlgebra.ad_apply, ← lie_skew, inner_neg_left,
        inner_neg_right, inner_lie]
  simpa only [LinearMap.neg_apply, LieAlgebra.ad_apply, map_neg, Finset.sum_neg_distrib] using h

variable {S S' : Module.End ℝ f4} (hS : ∀ X Y, (inner ℝ (S X) Y : ℝ) = inner ℝ X (S Y))

variable (S) in
/-- `∑_C S(T_C) T_C`, the contraction of `S` to an endomorphism of the Albert algebra. -/
def con : Module.End ℝ Albert := ∑ c, ev (S (t c)) * ev (t c)

/-- The bilinear map `(X, Y) ↦ P(X) Q(Y)` to endomorphisms of the Albert algebra. -/
def mm (P Q : f4 →ₗ[ℝ] Module.End ℝ Albert) : f4 →ₗ[ℝ] f4 →ₗ[ℝ] Module.End ℝ Albert :=
  (LinearMap.mul ℝ (Module.End ℝ Albert)).compl₁₂ P Q

lemma mm_apply (P Q : f4 →ₗ[ℝ] Module.End ℝ Albert) (X Y : f4) : mm P Q X Y = P X * Q Y := rfl

lemma tr_con (x : Albert) : tr (con t S x) = 0 := by
  rw [con, LinearMap.sum_apply, map_sum]
  exact Finset.sum_eq_zero fun c _ => tr_ev _ _

lemma trace_con : trace ℝ Albert (con t S) = -(6 * trace ℝ f4 S) := by
  rw [con, map_sum, LinearMap.trace_eq_sum_inner S t, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [real_inner_comm, inner_f4]; ring

/-- `∑_C [T_C, X] T_C = 9 X`. -/
lemma sum_lie_mul (X : f4) : ∑ c, ev ⁅t c, X⁆ * ev (t c) = (9 : ℝ) • ev X := by
  have h : ∑ c, ev ⁅t c, X⁆ * ev (t c) = cas t (ev X) - ev X * ∑ c, ev (t c) * ev (t c) := by
    rw [cas, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [ev_lie, sub_mul, mul_assoc (ev X)]
  rw [h, cas_ev, ev_mul_casimir]; module

/-- `∑_C T_C [T_C, X] = -9 X`. -/
lemma sum_mul_lie (X : f4) : ∑ c, ev (t c) * ev ⁅t c, X⁆ = (-9 : ℝ) • ev X := by
  have h : ∑ c, ev (t c) * ev ⁅t c, X⁆ = (∑ c, ev (t c) * ev (t c)) * ev X - cas t (ev X) := by
    rw [cas, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [ev_lie, mul_sub, mul_assoc, mul_assoc]
  rw [h, cas_ev, casimir_mul_ev]; module

/-- The contraction of `S` under `M ↦ ∑_C T_C M T_C`, with `S' = -∑_C ad T_C S ad T_C`. -/
lemma cas_con (hS' : ∀ X, ∑ c, ⁅t c, S ⁅t c, X⁆⁆ = -S' X) :
    cas t (con t S) = (6 : ℝ) • con t S - con t S' := by
  have h1 : ∀ c b, ev (t c) * (ev (S (t b)) * ev (t b)) * ev (t c) =
      ev ⁅t c, S (t b)⁆ * ev (t c) * ev (t b) - ev ⁅t c, S (t b)⁆ * ev ⁅t c, t b⁆ +
        ev (S (t b)) * (ev (t c) * ev (t c) * ev (t b)) -
          ev (S (t b)) * (ev (t c) * ev ⁅t c, t b⁆) := fun c b => by
    simp only [ev_lie, sub_mul, mul_sub, mul_assoc]; abel
  have h2 : ∀ c, ∑ b, ev ⁅t c, S (t b)⁆ * ev ⁅t c, t b⁆ =
      -∑ b, ev ⁅t c, S ⁅t c, t b⁆⁆ * ev (t b) := fun c => by
    have h := sum_transpose_lie t (mm (ev ∘ₗ LieAlgebra.ad ℝ f4 (t c) ∘ₗ S) ev) (t c)
    simp only [mm_apply, LinearMap.comp_apply, LieAlgebra.ad_apply] at h
    rw [h, neg_neg]
  have h3 : ∑ c, ∑ b, ev ⁅t c, S (t b)⁆ * ev ⁅t c, t b⁆ = con t S' := by
    rw [Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_neg_distrib, Finset.sum_comm, con,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, ← map_sum, hS', map_neg, neg_mul, neg_neg]
  have h4 : cas t (con t S) = ∑ c, ∑ b, ev (t c) * (ev (S (t b)) * ev (t b)) * ev (t c) :=
    Finset.sum_congr rfl fun c _ => by rw [con, Finset.mul_sum, Finset.sum_mul]
  have h5 : ∑ c, ∑ b, ev ⁅t c, S (t b)⁆ * ev (t c) * ev (t b) = (9 : ℝ) • con t S := by
    rw [Finset.sum_comm, con, Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul, sum_lie_mul, smul_mul_assoc]
  have h6 : ∑ c, ∑ b, ev (S (t b)) * (ev (t c) * ev (t c) * ev (t b)) = (-12 : ℝ) • con t S := by
    rw [Finset.sum_comm, con, Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => by
      rw [← Finset.mul_sum, ← Finset.sum_mul, casimir_mul_ev, mul_smul_comm]
  have h7 : ∑ c, ∑ b, ev (S (t b)) * (ev (t c) * ev ⁅t c, t b⁆) = (-9 : ℝ) • con t S := by
    rw [Finset.sum_comm, con, Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [← Finset.mul_sum, sum_mul_lie, mul_smul_comm]
  rw [h4]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, h3, h5, h6, h7]
  module

include hS in
lemma con_eq : con t S = ∑ c, ev (t c) * ev (S (t c)) := sum_transpose t (mm ev ev) hS

include hS in
lemma con_symm (x y : Albert) : (inner ℝ (con t S x) y : ℝ) = inner ℝ x (con t S y) := by
  conv_rhs => rw [con_eq t hS]
  rw [con, LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun c _ => by
    simp only [Module.End.mul_apply, ev_skew, neg_neg]

lemma con_sub_smul (r : ℝ) : con t (S' - r • S) = con t S' - r • con t S := by
  rw [con, con, con, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, sub_mul, smul_mul_assoc]

include hS in
/-- A contraction that is orthogonal to all products of two derivations is zero. -/
lemma con_eq_zero (h1 : ∀ X Y : f4, trace ℝ Albert (ev X * ev Y * con t S) = 0) :
    con t S = 0 := by
  have h2 : trace ℝ Albert (con t S * con t S) = 0 := by
    conv_lhs => rw [con, Finset.sum_mul, map_sum]
    exact Finset.sum_eq_zero fun c _ => h1 _ _
  let e := unitBasis Oct.stdBasis
  rw [LinearMap.trace_eq_sum_inner _ e] at h2
  have h3 : ∀ j, (inner ℝ (e j) ((con t S * con t S) (e j)) : ℝ) =
      inner ℝ (con t S (e j)) (con t S (e j)) := fun j => (con_symm t hS _ _).symm
  rw [Finset.sum_congr rfl fun j _ => h3 j,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ => real_inner_self_nonneg] at h2
  exact e.toBasis.ext fun j => by
    rw [OrthonormalBasis.coe_toBasis]
    exact inner_self_eq_zero.1 (h2 j (Finset.mem_univ j))

include hS in
/-- For a symmetric `S` with trace zero and `S' = -∑_C ad T_C S ad T_C`, the contraction of
`S' - 5 S` is zero. -/
theorem con_five (hsym : ∀ X Y, (inner ℝ (S' X) Y : ℝ) = inner ℝ X (S' Y))
    (hS' : ∀ X, ∑ c, ⁅t c, S ⁅t c, X⁆⁆ = -S' X) (htr : trace ℝ f4 S = 0) :
    con t (S' - (5 : ℝ) • S) = 0 := by
  refine con_eq_zero t (fun X Y => ?_) fun X Y => ?_
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hS, hsym]
  have h := trace_casimir t X Y (con t S) (tr_con t)
  rw [cas_con t hS', trace_con, htr, ← trace_ev_comm X Y (con_symm t hS), mul_sub, map_sub,
    mul_smul_comm, map_smul, smul_eq_mul] at h
  rw [con_sub_smul, mul_sub, map_sub, mul_smul_comm, map_smul, smul_eq_mul]
  linarith

include hS in
/-- For a symmetric `S` with contraction zero, `-∑_C ad T_C S ad T_C = -2 S`. This is where the
quartic identity enters. -/
theorem eq_of_con_eq_zero (hsym' : ∀ X Y, (inner ℝ (S' X) Y : ℝ) = inner ℝ X (S' Y))
    (hS' : ∀ X, ∑ c, ⁅t c, S ⁅t c, X⁆⁆ = -S' X) (h0 : con t S = 0) : S' = (-2 : ℝ) • S := by
  have h0' := con_eq t hS
  rw [h0] at h0'
  have hsym : (S' + (2 : ℝ) • S).IsSymmetric := fun X Y => by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hS, hsym']
  suffices h : S' + (2 : ℝ) • S = 0 by
    linear_combination (norm := module) h
  refine hsym.inner_map_self_eq_zero.1 fun Z => ?_
  have hc : ∀ X Y : f4, trace ℝ Albert (ev X * ev Y) = -(6 * inner ℝ X Y) := fun X Y => by
    rw [inner_f4]; ring
  have a1 : ∑ c, trace ℝ Albert (ev Z * ev Z * (ev (S (t c)) * ev (t c))) = 0 := by
    rw [← map_sum, ← Finset.mul_sum]; change trace ℝ Albert (ev Z * ev Z * con t S) = 0
    rw [h0, mul_zero, map_zero]
  have a2 : ∑ c, trace ℝ Albert (ev Z * ev Z * (ev (t c) * ev (S (t c)))) = 0 := by
    rw [← map_sum, ← Finset.mul_sum, ← h0', mul_zero, map_zero]
  have a3 : ∑ c, trace ℝ Albert (ev (S (t c)) * ev (t c)) = 0 := by
    rw [← map_sum]; change trace ℝ Albert (con t S) = 0
    rw [h0, map_zero]
  have a4 : ∑ c, trace ℝ Albert (ev Z * ev (S (t c))) * trace ℝ Albert (ev Z * ev (t c)) =
      36 * inner ℝ (S Z) Z := by
    rw [← sum_inner_mul_inner' t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [hc, hc, hS]; ring
  -- the quartic identity
  have a5 : ∑ c, trace ℝ Albert (ev Z * ev (S (t c)) * (ev Z * ev (t c))) =
      6 * inner ℝ (S Z) Z := by
    have h := Finset.sum_congr rfl fun c (_ : c ∈ Finset.univ) => quartic_polar Z (S (t c)) (t c)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, a1, a2, a3, a4] at h
    linarith
  -- the eigenvalue
  have a6 : inner ℝ (S' Z) Z = ∑ c, inner ℝ ⁅Z, S (t c)⁆ ⁅Z, t c⁆ := by
    have h1 : inner ℝ (S' Z) Z = ∑ c, inner ℝ ⁅Z, t c⁆ (S ⁅Z, t c⁆) := by
      have h := congrArg (fun X => (inner ℝ X Z : ℝ)) (hS' Z)
      simp only [sum_inner, inner_neg_left] at h
      rw [← neg_neg (inner ℝ (S' Z) Z), ← h, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← lie_skew, inner_neg_left, neg_neg, inner_lie, ← lie_skew Z (t c), map_neg,
        inner_neg_left, inner_neg_right, hS, neg_neg]
    have h2 := sum_transpose_lie t ((innerₗ f4).compl₂ (S ∘ₗ LieAlgebra.ad ℝ f4 Z)) Z
    simp only [LinearMap.compl₂_apply, innerₗ_apply_apply, LinearMap.comp_apply,
      LieAlgebra.ad_apply] at h2
    rw [h1, h2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← hS, ← inner_lie, ← lie_skew, inner_neg_left, neg_neg]
  have a7 : ∀ c, (inner ℝ ⁅Z, S (t c)⁆ ⁅Z, t c⁆ : ℝ) =
      -(6⁻¹ * (2 * trace ℝ Albert (ev Z * ev (S (t c)) * (ev Z * ev (t c))) -
        trace ℝ Albert (ev Z * ev Z * (ev (S (t c)) * ev (t c))) -
          trace ℝ Albert (ev Z * ev Z * (ev (t c) * ev (S (t c)))))) := fun c => by
    have b1 : trace ℝ Albert (ev Z * (ev (S (t c)) * (ev (t c) * ev Z))) =
        trace ℝ Albert (ev Z * (ev Z * (ev (S (t c)) * ev (t c)))) := by
      have h : ev Z * (ev (S (t c)) * (ev (t c) * ev Z)) =
          ev Z * ev (S (t c)) * ev (t c) * ev Z := by simp only [mul_assoc]
      rw [h, LinearMap.trace_mul_comm]; simp only [mul_assoc]
    have b2 : trace ℝ Albert (ev (S (t c)) * (ev Z * (ev Z * ev (t c)))) =
        trace ℝ Albert (ev Z * (ev Z * (ev (t c) * ev (S (t c))))) := by
      rw [LinearMap.trace_mul_comm]; simp only [mul_assoc]
    have b3 : trace ℝ Albert (ev (S (t c)) * (ev Z * (ev (t c) * ev Z))) =
        trace ℝ Albert (ev Z * (ev (S (t c)) * (ev Z * ev (t c)))) := by
      have h : ev (S (t c)) * (ev Z * (ev (t c) * ev Z)) =
          ev (S (t c)) * ev Z * ev (t c) * ev Z := by simp only [mul_assoc]
      rw [h, LinearMap.trace_mul_comm]; simp only [mul_assoc]
    rw [inner_f4]
    simp only [ev_lie, mul_sub, sub_mul, map_sub, mul_assoc, b1, b2, b3]
    ring
  rw [Finset.sum_congr rfl fun c _ => a7 c, Finset.sum_neg_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, a1, a2, a5] at a6
  rw [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, real_inner_smul_left]
  linarith

include hS in
/-- `tr(-∑_C ad T_C S ad T_C) = 18 tr S`. -/
lemma trace_eighteen (hS' : ∀ X, ∑ c, ⁅t c, S ⁅t c, X⁆⁆ = -S' X) :
    trace ℝ f4 S' = 18 * trace ℝ f4 S := by
  have h1 : ∀ c, ∑ b, (inner ℝ ⁅t c, S ⁅t c, t b⁆⁆ (t b) : ℝ) =
      ∑ b, inner ℝ (S (t b)) ⁅t c, ⁅t c, t b⁆⁆ := fun c => by
    have h := sum_transpose_lie t ((innerₗ f4).compl₂ (S ∘ₗ LieAlgebra.ad ℝ f4 (t c))) (t c)
    simp only [LinearMap.compl₂_apply, innerₗ_apply_apply, LinearMap.comp_apply,
      LieAlgebra.ad_apply] at h
    rw [← neg_inj, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    rw [← Finset.sum_neg_distrib] at h
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_)
      (h.trans (Finset.sum_congr rfl fun b _ => ?_))
    · rw [← lie_skew, inner_neg_left, neg_neg, inner_lie, real_inner_comm]
    · rw [hS]
  have h2 : ∑ b, (inner ℝ (∑ c, ⁅t c, S ⁅t c, t b⁆⁆) (t b) : ℝ) =
      ∑ b, inner ℝ (S (t b)) (∑ c, ⁅t c, ⁅t c, t b⁆⁆) := by
    simp only [sum_inner, inner_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_comm]
  simp only [hS', sum_lie_lie, inner_neg_left, inner_neg_right, real_inner_smul_right,
    Finset.sum_neg_distrib, ← Finset.mul_sum] at h2
  have h3 : ∀ R : Module.End ℝ f4, trace ℝ f4 R = ∑ b, (inner ℝ (R (t b)) (t b) : ℝ) :=
    fun R => by
      rw [LinearMap.trace_eq_sum_inner _ t]
      exact Finset.sum_congr rfl fun b _ => real_inner_comm _ _
  rw [h3, h3]
  linarith

include hS in
/-- Main step for Lemma 2.2: a nonzero symmetric operator `S` with
`-∑_C ad T_C S ad T_C = ν S` has `ν = 18`, `5` or `-2`. -/
theorem symSq_eq_zero {ν : ℝ} (hν : ∀ X, ∑ c, ⁅t c, S ⁅t c, X⁆⁆ = -(ν • S X)) (h18 : ν ≠ 18)
    (h5 : ν ≠ 5) (h2 : ν ≠ -2) : S = 0 := by
  have hsym : ∀ X Y, (inner ℝ ((ν • S) X) Y : ℝ) = inner ℝ X ((ν • S) Y) := fun X Y => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, hS]
  have h1 : trace ℝ f4 S = 0 := by
    have h := trace_eighteen t hS (S' := ν • S) hν
    rw [map_smul, smul_eq_mul] at h
    have h4 : (ν - 18) * trace ℝ f4 S = 0 := by linarith
    exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 h18)
  have h3 := con_five t hS hsym hν h1
  rw [con_sub_smul] at h3
  have h4 : con t (ν • S) = ν • con t S := by
    have h := con_sub_smul t (S := S) (S' := 0) (-ν)
    rw [show (0 : Module.End ℝ f4) - -ν • S = ν • S by module] at h
    have h' : con t 0 = 0 := by simp [con]
    rw [h, h']; module
  have h6 : (ν - 5) • con t S = 0 := by rw [sub_smul, ← h4, h3]
  have h7 := eq_of_con_eq_zero t hS hsym hν ((smul_eq_zero.1 h6).resolve_left (sub_ne_zero.2 h5))
  have h8 : (ν + 2) • S = 0 := by linear_combination (norm := module) h7
  exact (smul_eq_zero.1 h8).resolve_left fun h => h2 (by linarith)

end

end

end WeightFourDatum
