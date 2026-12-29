/-
"The Weight-Four Datum", Section 2.2: what is proved of Lemmas 2.1 and 2.2, about the summands of
dimension 1053 in `𝔣₄ ⊗ V`, `Λ³V` and `Sym² 𝔣₄`.

The cross operator is `Δ = ½ (C₂ - 30)` with the Casimir operator `C₂` of `𝔣₄ ⊗ V`
(`cross_eq_casimir`), and `Ω = ½ (C₂ - 36)` on `Λ³V`. So `C₂ = 32` on both channels **1053**, and
`𝒪` is an isomorphism of `𝔣₄`-modules between them (`same1053`). The paper compares the highest
weights instead.

The values of `C₂` on `𝔣₄ ⊗ V` are `12`, `24`, `32`. On `Sym² 𝔣₄` they are `0`, `26`, `40`
(`SymSquare.lean`). An invariant map commutes with `C₂`, hence `Hom(Sym² 𝔣₄, 𝔣₄ ⊗ V) = 0`
(`symSq_hom_eq_zero`). The paper compares the lists of irreducible summands instead.
-/
import WeightFourDatum.Domain
import WeightFourDatum.SymSquare

namespace WeightFourDatum

noncomputable section

open Albert
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The Casimir operator on `𝔣₄ ⊗ V` and on `Sym² 𝔣₄` -/

/-- The action of the Lie algebra `𝔣₄` on `𝔣₄ ⊗ V`. -/
def lieT (Z : f4) : Module.End ℝ T :=
  TensorProduct.map (LieAlgebra.ad ℝ f4 Z) LinearMap.id + TensorProduct.map LinearMap.id (actV Z)

@[simp] lemma lieT_tmul (Z X : f4) (c : V) :
    lieT Z (X ⊗ₜ[ℝ] c) = ⁅Z, X⁆ ⊗ₜ[ℝ] c + X ⊗ₜ[ℝ] act Z c := rfl

/-- Lemma 3.2: with the Casimir operator `C₂ = -∑_C T_C T_C` on `𝔣₄ ⊗ V`, the cross operator is
`Δ = ½ (C₂ - 30)`, that is `½ (C₂ - C₂(52) - C₂(26))`. -/
theorem cross_eq_casimir {κ : Type*} [Fintype κ] (t : OrthonormalBasis κ ℝ f4) :
    cross = (2⁻¹ : ℝ) • (-∑ c, lieT (t c) * lieT (t c) - (30 : ℝ) • 1) := by
  refine TensorProduct.ext' fun X d => ?_
  have h1 : ∀ c, (lieT (t c) * lieT (t c)) (X ⊗ₜ[ℝ] d) = ⁅t c, ⁅t c, X⁆⁆ ⊗ₜ[ℝ] d +
      (2 : ℝ) • (⁅t c, X⁆ ⊗ₜ[ℝ] act (t c) d) + X ⊗ₜ[ℝ] act (t c) (act (t c) d) := fun c => by
    rw [Module.End.mul_apply, lieT_tmul, map_add, lieT_tmul, lieT_tmul]; module
  have h2 : ∑ c, act (t c) (act (t c) d : V) = (-12 : ℝ) • d := Subtype.ext (by
    have h := sum_ev_ev_apply t (d : Albert)
    rw [d.2, mul_zero, zero_smul, add_zero] at h
    rw [AddSubmonoidClass.coe_finsetSum]; exact h)
  have h3 : cross (X ⊗ₜ[ℝ] d) = -∑ c, ⁅t c, X⁆ ⊗ₜ[ℝ] act (t c) d := by
    rw [cross_eq t, LinearMap.neg_apply, LinearMap.sum_apply]; rfl
  rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply,
    Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← TensorProduct.sum_tmul, sum_lie_lie, ← TensorProduct.tmul_sum, h2, ← Finset.smul_sum, h3,
    TensorProduct.neg_tmul, TensorProduct.tmul_smul, LinearMap.smul_apply, Module.End.one_apply,
    ← TensorProduct.smul_tmul']
  module

/-- The value of the Casimir operator `C₂ = -∑_C T_C T_C` on the three channels of `𝔣₄ ⊗ V`:
`12`, `24`, `32`. -/
theorem casimir_channels {κ : Type*} [Fintype κ] (t : OrthonormalBasis κ ℝ f4) :
    (∀ u ∈ Ch26, (-∑ c, lieT (t c) * lieT (t c)) u = (12 : ℝ) • u) ∧
      (∀ u ∈ Ch273, (-∑ c, lieT (t c) * lieT (t c)) u = (24 : ℝ) • u) ∧
        ∀ u ∈ Ch1053, (-∑ c, lieT (t c) * lieT (t c)) u = (32 : ℝ) • u := by
  have h : -∑ c, lieT (t c) * lieT (t c) = (2 : ℝ) • cross + (30 : ℝ) • 1 := by
    rw [cross_eq_casimir t]; module
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩ <;>
    rw [h, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply]
  · rw [mem_Ch26.1 hu]; module
  · rw [mem_Ch273.1 hu]; module
  · rw [mem_Ch1053.1 hu]; module

/-- The action of the Lie algebra `𝔣₄` on `Λ³V`. -/
def lieL (Z : f4) : Module.End ℝ (⋀[ℝ]^3 V) := der3 (actV Z)

/-- `𝒪` commutes with the action of `𝔣₄`. -/
theorem ObL_lieL (Z : f4) (x : ⋀[ℝ]^3 V) : ObL (lieL Z x) = lieT Z (ObL x) := by
  have h : ObL ∘ₗ lieL Z = lieT Z ∘ₗ ObL := wedge_ext fun a b c => by
    simp only [LinearMap.comp_apply, lieL, der3_wedge, map_add, ObL_wedge, Ob, lieT_tmul, lie_dd,
      actV_apply, coe_act, TensorProduct.add_tmul]
    abel
  exact LinearMap.congr_fun h x

lemma lieT_skew (Z : f4) (u w : T) : (inner ℝ (lieT Z u) w : ℝ) = -inner ℝ u (lieT Z w) := by
  have h : LinearMap.adjoint (lieT Z) = -lieT Z := ext_T fun X Y d u => by
    rw [LinearMap.adjoint_inner_left, LinearMap.neg_apply, inner_neg_left, lieT_tmul, lieT_tmul,
      inner_add_left, inner_add_right, TensorProduct.inner_tmul, TensorProduct.inner_tmul,
      TensorProduct.inner_tmul, TensorProduct.inner_tmul]
    have h1 : (inner ℝ (act Z (d : Albert)) u : ℝ) = -inner ℝ d (act Z (u : Albert)) :=
      ev_skew Z (d : Albert) u
    have h2 : (inner ℝ ⁅Z, X⁆ Y : ℝ) = -inner ℝ X ⁅Z, Y⁆ := by
      rw [← lie_skew, inner_neg_left, inner_lie]
    rw [h1, h2]; ring
  rw [← LinearMap.adjoint_inner_right, h, LinearMap.neg_apply, inner_neg_right]

lemma lieL_skew (Z : f4) (x y : ⋀[ℝ]^3 V) :
    (inner ℝ (lieL Z x) y : ℝ) = -inner ℝ x (lieL Z y) := by
  have hZ : ∀ a b : V, (inner ℝ (actV Z a) b : ℝ) = -inner ℝ a (actV Z b) :=
    fun a b => ev_skew Z a b
  have h : LinearMap.adjoint (lieL Z) = -lieL Z := ext_wedge fun a b c a' b' c' => by
    rw [LinearMap.adjoint_inner_left, LinearMap.neg_apply, inner_neg_left]
    simp only [lieL, der3_wedge, inner_add_left, inner_add_right, inner_wedge, hZ]
    ring
  rw [← LinearMap.adjoint_inner_right, h, LinearMap.neg_apply, inner_neg_right]

/-- The action of `𝔣₄` commutes with the cross operator. -/
theorem lieT_cross (Z : f4) (u : T) : lieT Z (cross u) = cross (lieT Z u) := by
  have h : lieT Z * cross = cross * lieT Z := ext_T fun X Y d u => by
    rw [Module.End.mul_apply, Module.End.mul_apply, lieT_skew, lieT_tmul, lieT_tmul, map_add,
      inner_add_left, inner_add_right]
    simp only [inner_cross, ev_lie_apply, coe_act, inner_sub_left, inner_sub_right]
    have h1 := ev_skew Z (ev Y d) (ev X (u : Albert))
    have h2 := ev_skew Z (ev X d) (ev Y (u : Albert))
    linarith
  exact LinearMap.congr_fun h u

/-- The action of `𝔣₄` commutes with `Ω`. -/
theorem lieL_Om (Z : f4) (x : ⋀[ℝ]^3 V) : lieL Z (Om x) = Om (lieL Z x) := by
  have h : ∀ x y : ⋀[ℝ]^3 V, (inner ℝ (Om x) y : ℝ) = -4 * inner ℝ (ObL x) (ObL y) :=
    fun x y => by
      rw [← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, adjoint_ObL_comp,
        LinearMap.smul_apply, real_inner_smul_left]
      ring
  refine ext_inner_right ℝ fun y => ?_
  rw [lieL_skew, h, h, ObL_lieL, ObL_lieL, lieT_skew]
  ring

/-- Lemma 2.1, the consequence: the channel **1053** of `Λ³V` and the channel **1053** of `𝔣₄ ⊗ V`
are isomorphic `𝔣₄`-modules, both with `C₂ = 32`. Both are invariant subspaces, and `𝒪` restricts to
an isomorphism that commutes with the action. That they are irreducible is proved in
`Irreducible.lean`; that the highest weight is `ω₁ + ω₄` in the library `AlbertModules`. -/
theorem same1053 : (∀ Z, ∀ x ∈ La1053, lieL Z x ∈ La1053) ∧ (∀ Z, ∀ u ∈ Ch1053, lieT Z u ∈ Ch1053) ∧
    ∃ f : La1053 ≃ₗ[ℝ] Ch1053, (∀ x, (f x : T) = ObL x) ∧
      ∀ (Z : f4) (x y : La1053), (y : ⋀[ℝ]^3 V) = lieL Z x → (f y : T) = lieT Z (f x) := by
  refine ⟨fun Z x hx => ?_, fun Z u hu => ?_, ?_⟩
  · rw [mem_La1053] at hx ⊢; rw [← lieL_Om, hx, map_smul]
  · rw [mem_Ch1053] at hu ⊢; rw [← lieT_cross, hu]
  have hm : ∀ x ∈ La1053, ObL x ∈ Ch1053 := fun x hx => by
    rw [← map_ObL_channels.2.1]; exact ⟨x, hx, rfl⟩
  have hinj : Function.Injective (ObL.restrict hm) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : ObL x = 0 := congrArg Subtype.val hx
    exact Subtype.ext (inj_ObL (by norm_num) (mem_La1053.1 x.2) h1)
  have hsurj : Function.Surjective (ObL.restrict hm) := fun u => by
    obtain ⟨x, hx, h⟩ : (u : T) ∈ La1053.map ObL := by
      rw [map_ObL_channels.2.1]; exact u.2
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩
  exact ⟨LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩, fun x => rfl, fun Z x y h => by
    change ObL y = lieT Z (ObL x)
    rw [h, ObL_lieL]⟩

/-- Lemma 2.2, the consequence: `Hom(Sym² 𝔣₄, 𝔣₄ ⊗ V) = 0`. A symmetric bilinear map
`B : 𝔣₄ × 𝔣₄ → 𝔣₄ ⊗ V` that commutes with the action of `𝔣₄` is zero. -/
theorem symSq_hom_eq_zero (B : f4 →ₗ[ℝ] f4 →ₗ[ℝ] T) (hB : ∀ X Y, B X Y = B Y X)
    (h : ∀ Z X Y, lieT Z (B X Y) = B ⁅Z, X⁆ Y + B X ⁅Z, Y⁆) : B = 0 := by
  let t := stdOrthonormalBasis ℝ f4
  -- the Casimir operator
  have h1 : ∀ X Y, ∑ c, B ⁅t c, X⁆ ⁅t c, Y⁆ = (3 : ℝ) • B X Y - cross (B X Y) := fun X Y => by
    have h2 : ∀ c, (lieT (t c) * lieT (t c)) (B X Y) = B ⁅t c, ⁅t c, X⁆⁆ Y +
        (2 : ℝ) • B ⁅t c, X⁆ ⁅t c, Y⁆ + B X ⁅t c, ⁅t c, Y⁆⁆ := fun c => by
      rw [Module.End.mul_apply, h, map_add, h, h]; module
    have h3 := LinearMap.congr_fun (cross_eq_casimir t) (B X Y)
    rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply,
      Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← LinearMap.sum_apply, ← map_sum, ← map_sum, sum_lie_lie, sum_lie_lie, ← Finset.smul_sum]
      at h3
    simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
      Module.End.one_apply] at h3
    rw [h3]; module
  -- the components in an eigenspace
  have h2 : ∀ (l : ℝ) (u : T), cross u = l • u → l ≠ -15 → l ≠ -2 → l ≠ 5 → ∀ X Y,
      (inner ℝ (B X Y) u : ℝ) = 0 := fun l u hu n1 n2 n3 => by
    let S : Module.End ℝ f4 := ∑ c, (LinearMap.toSpanSingleton ℝ f4 (t c)) ∘ₗ
      (innerₗ T u) ∘ₗ B.flip (t c)
    have hSd : ∀ X, S X = ∑ c, (inner ℝ u (B X (t c)) : ℝ) • t c := fun X => by
      simp only [S, LinearMap.sum_apply]; rfl
    have hS : ∀ X Y, (inner ℝ (S X) Y : ℝ) = inner ℝ (B X Y) u := fun X Y => by
      conv_rhs => rw [← t.sum_repr Y, map_sum, sum_inner]
      rw [hSd, sum_inner]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_smul, real_inner_smul_left, real_inner_smul_left, t.repr_apply_apply,
        real_inner_comm u, mul_comm]
    have hsym : ∀ X Y, (inner ℝ (S X) Y : ℝ) = inner ℝ X (S Y) := fun X Y => by
      rw [hS, real_inner_comm (S Y) X, hS, hB]
    have hν : ∀ X, ∑ c, ⁅t c, S ⁅t c, X⁆⁆ = -((3 - l) • S X) := fun X => by
      refine ext_inner_right ℝ fun Y => ?_
      have h3 : ∀ c, (inner ℝ ⁅t c, S ⁅t c, X⁆⁆ Y : ℝ) = -inner ℝ (B ⁅t c, X⁆ ⁅t c, Y⁆) u :=
        fun c => by rw [← lie_skew, inner_neg_left, inner_lie, hS]
      rw [sum_inner, Finset.sum_congr rfl fun c _ => h3 c, Finset.sum_neg_distrib, ← sum_inner, h1,
        inner_sub_left, cross_symm, hu, inner_neg_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, hS]
      ring
    have h4 := symSq_eq_zero t hsym hν (fun h => n1 (by linarith)) (fun h => n2 (by linarith))
      (fun h => n3 (by linarith))
    intro X Y
    rw [← hS, h4, LinearMap.zero_apply, inner_zero_left]
  refine LinearMap.ext₂ fun X Y => ?_
  have h3 := Pi_sum (B X Y)
  have h4 : (inner ℝ (B X Y) (B X Y) : ℝ) = 0 := by
    conv_lhs => rw [← h3, inner_add_left, inner_add_left, h3]
    rw [real_inner_comm, real_inner_comm (B X Y) (Pi273 _), real_inner_comm (B X Y) (Pi1053 _),
      h2 _ _ (mem_Ch26.1 (isProj_Pi26.map_mem _)) (by norm_num) (by norm_num) (by norm_num),
      h2 _ _ (mem_Ch273.1 (isProj_Pi273.map_mem _)) (by norm_num) (by norm_num) (by norm_num),
      h2 1 _ (by rw [one_smul]; exact mem_Ch1053.1 (isProj_Pi1053.map_mem _)) (by norm_num)
        (by norm_num) (by norm_num)]
    norm_num
  exact inner_self_eq_zero.1 h4

end

end WeightFourDatum
