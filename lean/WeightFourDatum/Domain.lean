/-
"The Weight-Four Datum", Lemma 3.2 on `Λ³V`, Theorem 5.3, the last statement of Theorem 5.5,
Remark 5.2 and Proposition H.1.

`Ω` is the total pairwise cross-Casimir operator of `Λ³V`,
`Ω(a ∧ b ∧ c) = -∑_C (T_C a ∧ T_C b ∧ c + T_C a ∧ b ∧ T_C c + a ∧ T_C b ∧ T_C c)`; it equals
`½ (C₂ - 36)` (`Om_eq`). Proposition H.1 is `𝒪* 𝒪 = -¼ Ω` (`adjoint_ObL_comp`). Written out on
`a ∧ b ∧ c` and `a' ∧ b' ∧ c'` it is a formal consequence of `T(a, T_C b) = 2 ⟨D_{a,b}, T_C⟩` and of
the symmetries of `⟨D_{a,b}, D_{c,d}⟩`; the constant `κ₀ = ¾` of the paper is not needed. Then
`Δ 𝒪 = 𝒪 (Ω + 3)` and `Ω (Ω + 2)(Ω + 6) = 0`, and the eigenspaces of `Ω` for `-6`, `-2`, `0` have
the dimensions 273, 1053, 1274.
-/
import WeightFourDatum.Exterior

namespace WeightFourDatum

noncomputable section

open Albert LinearMap Module.End
open Module (finrank)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The operator `Ω` -/

/-- The total pairwise cross-Casimir operator of `Λ³V`,
`Ω(a ∧ b ∧ c) = -∑_C (T_C a ∧ T_C b ∧ c + T_C a ∧ b ∧ T_C c + a ∧ T_C b ∧ T_C c)`. -/
def Om : Module.End ℝ (⋀[ℝ]^3 V) := -∑ i, pair3 (actV (stdOrthonormalBasis ℝ f4 i))

/-- `Ω = ½ (C₂ - 36)`, where `C₂ = -∑_C T_C²` is the Casimir operator of `Λ³V`. -/
theorem Om_eq : Om = (2⁻¹ : ℝ) • (-∑ i, der3 (actV (stdOrthonormalBasis ℝ f4 i)) *
    der3 (actV (stdOrthonormalBasis ℝ f4 i)) - (36 : ℝ) • 1) := by
  let t := stdOrthonormalBasis ℝ f4
  have h : ∑ i, der3 (actV (stdOrthonormalBasis ℝ f4 i) * actV (stdOrthonormalBasis ℝ f4 i)) =
      (-36 : ℝ) • 1 := by
    change ∑ i, der3 (actV (t i) * actV (t i)) = (-36 : ℝ) • 1
    refine wedge_ext fun a b c => ?_
    have h1 : ∀ x : V, ∑ i, (actV (t i) * actV (t i)) x = (-12 : ℝ) • x := fun x => by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      have := sum_ev_ev_apply t (x : Albert)
      rw [x.2, mul_zero, zero_smul, add_zero] at this
      exact this
    have ha : ∀ s : Finset (Fin (finrank ℝ f4)), ∀ g : Fin (finrank ℝ f4) → V,
        ∑ i ∈ s, wedge (g i) b c = wedge (∑ i ∈ s, g i) b c := by
      intro s g
      induction s using Finset.cons_induction with
      | empty => simpa using (wedge_smul_left 0 0 b c).symm
      | cons i s hi h => rw [Finset.sum_cons, Finset.sum_cons, h, wedge_add_left]
    have hb : ∀ s : Finset (Fin (finrank ℝ f4)), ∀ g : Fin (finrank ℝ f4) → V,
        ∑ i ∈ s, wedge a (g i) c = wedge a (∑ i ∈ s, g i) c := by
      intro s g
      induction s using Finset.cons_induction with
      | empty => simpa using (wedge_smul_mid 0 a 0 c).symm
      | cons i s hi h => rw [Finset.sum_cons, Finset.sum_cons, h, wedge_add_mid]
    have hc : ∀ s : Finset (Fin (finrank ℝ f4)), ∀ g : Fin (finrank ℝ f4) → V,
        ∑ i ∈ s, wedge a b (g i) = wedge a b (∑ i ∈ s, g i) := by
      intro s g
      induction s using Finset.cons_induction with
      | empty => simpa using (wedge_smul_right 0 a b 0).symm
      | cons i s hi h => rw [Finset.sum_cons, Finset.sum_cons, h, wedge_add_right]
    rw [LinearMap.sum_apply]
    simp only [der3_wedge, Finset.sum_add_distrib, ha, hb, hc, h1, wedge_smul_left, wedge_smul_mid,
      wedge_smul_right, LinearMap.smul_apply, Module.End.one_apply]
    module
  simp only [der3_sq, Finset.sum_add_distrib, h, ← Finset.smul_sum]
  rw [Om]
  module

lemma sum_ev_mul (x y z w : V) : ∑ i,
    ((inner ℝ (actV (stdOrthonormalBasis ℝ f4 i) x) y : ℝ) *
        inner ℝ (actV (stdOrthonormalBasis ℝ f4 i) z) w -
      (inner ℝ (actV (stdOrthonormalBasis ℝ f4 i) x) w : ℝ) *
        inner ℝ (actV (stdOrthonormalBasis ℝ f4 i) z) y) =
      4 * inner ℝ (dd (x : Albert) z) (dd (y : Albert) w) := by
  have h : ∀ y w : V, ∑ i, (inner ℝ (actV (stdOrthonormalBasis ℝ f4 i) x) y : ℝ) *
      inner ℝ (actV (stdOrthonormalBasis ℝ f4 i) z) w =
        4 * inner ℝ (dd (y : Albert) x) (dd (w : Albert) z) := fun y w => by
    rw [← sum_inner_ev_mul (stdOrthonormalBasis ℝ f4)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [real_inner_comm, real_inner_comm w]; rfl
  rw [Finset.sum_sub_distrib, h, h]
  simp only [inner_dd_dd]
  rw [mul_comm (w : Albert) y, mul_comm (y : Albert) z, mul_comm (x : Albert) w,
    mul_comm (x : Albert) y, real_inner_comm ((w : Albert) * x), mul_comm (w : Albert) z,
    real_inner_comm ((y : Albert) * x)]
  ring

/-- Proposition H.1 between two decomposable elements. -/
lemma inner_Om_wedge (a b c a' b' c' : V) :
    (inner ℝ (Om (wedge a b c)) (wedge a' b' c') : ℝ) =
      -(4 * inner ℝ (Ob a b c) (Ob a' b' c')) := by
  let P : V → V → V → V → Fin (finrank ℝ f4) → ℝ := fun x y z w i =>
    (inner ℝ (actV (stdOrthonormalBasis ℝ f4 i) x) y : ℝ) *
        inner ℝ (actV (stdOrthonormalBasis ℝ f4 i) z) w -
      (inner ℝ (actV (stdOrthonormalBasis ℝ f4 i) x) w : ℝ) *
        inner ℝ (actV (stdOrthonormalBasis ℝ f4 i) z) y
  have hP : ∀ x y z w, ∑ i, P x y z w i = 4 * inner ℝ (dd (x : Albert) z) (dd (y : Albert) w) :=
    sum_ev_mul
  have h : ∀ i, (inner ℝ (pair3 (actV (stdOrthonormalBasis ℝ f4 i)) (wedge a b c))
      (wedge a' b' c') : ℝ) =
      inner ℝ c c' * P a a' b b' i - inner ℝ c b' * P a a' b c' i + inner ℝ c a' * P a b' b c' i +
      (inner ℝ b b' * P a a' c c' i - inner ℝ b c' * P a a' c b' i -
        inner ℝ b a' * P a b' c c' i) +
      (inner ℝ a a' * P b b' c c' i - inner ℝ a b' * P b a' c c' i +
        inner ℝ a c' * P b a' c b' i) := fun i => by
    simp only [pair3_wedge, inner_add_left, inner_wedge, P]
    ring
  rw [Om, LinearMap.neg_apply, LinearMap.sum_apply, inner_neg_left, sum_inner,
    Finset.sum_congr rfl fun i _ => h i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hP]
  simp only [Ob, inner_add_left, inner_add_right, TensorProduct.inner_tmul,
    dd_swap (a : Albert) c, dd_swap (a' : Albert) c', inner_neg_left, inner_neg_right]
  ring

/-- Two operators on `Λ³V` with the same matrix entries between decomposable elements agree. -/
lemma ext_wedge {f g : Module.End ℝ (⋀[ℝ]^3 V)} (h : ∀ a b c a' b' c',
    (inner ℝ (f (wedge a b c)) (wedge a' b' c') : ℝ) =
      inner ℝ (g (wedge a b c)) (wedge a' b' c')) : f = g :=
  wedge_ext fun a b c => ext_inner_right ℝ fun x => by
    have h1 : innerₗ _ (f (wedge a b c)) = innerₗ _ (g (wedge a b c)) :=
      wedge_ext fun a' b' c' => h a b c a' b' c'
    exact LinearMap.congr_fun h1 x

/-- Proposition H.1 as an identity of operators: `𝒪* 𝒪 = -¼ Ω`. -/
theorem adjoint_ObL_comp : LinearMap.adjoint ObL ∘ₗ ObL = (-4⁻¹ : ℝ) • Om :=
  ext_wedge fun a b c a' b' c' => by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.smul_apply, inner_smul_left,
      inner_Om_wedge, ObL_wedge, ObL_wedge, RCLike.conj_to_real]
    ring

/-- Proposition H.1: `‖𝒪 ξ‖² = -¼ ⟨ξ, Ω ξ⟩` for `ξ` in `Λ³V`. -/
theorem norm_ObL_sq (x : ⋀[ℝ]^3 V) : ‖ObL x‖ ^ 2 = -(4⁻¹ * inner ℝ x (Om x)) := by
  have h := LinearMap.congr_fun adjoint_ObL_comp x
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, h,
    LinearMap.smul_apply, inner_smul_right]
  ring

/-! ### `𝒪 𝒪*` and the spectrum of `Ω` -/

/-- `𝒪*(X ⊗ d) = ¼ ∑ᵢ X eᵢ ∧ eᵢ ∧ d`, the `eᵢ` being replaced by their traceless parts. -/
lemma adjoint_ObL_tmul {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Albert) (X : f4) (d : V) :
    LinearMap.adjoint ObL (X ⊗ₜ[ℝ] d) =
      (4⁻¹ : ℝ) • ∑ i, wedge (act X (e i)) (traceless (e i)) d := by
  refine ext_inner_right ℝ fun x => ?_
  suffices h : innerₗ _ (LinearMap.adjoint ObL (X ⊗ₜ[ℝ] d)) =
      innerₗ _ ((4⁻¹ : ℝ) • ∑ i, wedge (act X (e i)) (traceless (e i)) d) from
    LinearMap.congr_fun h x
  refine wedge_ext fun a b c => ?_
  have h1 : ∀ i, ∀ u : V, (inner ℝ (traceless (e i)) u : ℝ) = inner ℝ (u : Albert) (e i) :=
    fun i u => by
      change (inner ℝ (traceless (e i) : Albert) (u : Albert) : ℝ) = _
      rw [coe_traceless, inner_sub_left, inner_smul_left, inner_one, u.2, mul_zero, sub_zero,
        real_inner_comm]
  have h2 : ∀ i, ∀ u : V, (inner ℝ (act X (e i)) u : ℝ) = -inner ℝ (ev X (u : Albert)) (e i) :=
    fun i u => by rw [inner_act, ev_skew, real_inner_comm]
  have h3 : ∀ u v : V, ∑ i, (inner ℝ (act X (e i)) u : ℝ) * inner ℝ (traceless (e i)) v =
      2 * inner ℝ (dd (u : Albert) v) X := fun u v => by
    simp only [h1, h2, neg_mul, Finset.sum_neg_distrib]
    rw [sum_inner_mul_inner', inner_dd, ev_skew]
    ring
  have h4 : ∀ i, (inner ℝ (wedge (act X (e i)) (traceless (e i)) d) (wedge a b c) : ℝ) =
      inner ℝ d c * (inner ℝ (act X (e i)) a * inner ℝ (traceless (e i)) b) -
      inner ℝ d c * (inner ℝ (act X (e i)) b * inner ℝ (traceless (e i)) a) -
      inner ℝ d b * (inner ℝ (act X (e i)) a * inner ℝ (traceless (e i)) c) +
      inner ℝ d b * (inner ℝ (act X (e i)) c * inner ℝ (traceless (e i)) a) +
      inner ℝ d a * (inner ℝ (act X (e i)) b * inner ℝ (traceless (e i)) c) -
      inner ℝ d a * (inner ℝ (act X (e i)) c * inner ℝ (traceless (e i)) b) := fun i => by
    rw [inner_wedge]; ring
  rw [innerₗ_apply_apply, innerₗ_apply_apply, LinearMap.adjoint_inner_left, ObL_wedge,
    inner_smul_left, sum_inner, Finset.sum_congr rfl fun i _ => h4 i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h3, Ob,
    inner_add_right, TensorProduct.inner_tmul, RCLike.conj_to_real]
  rw [dd_swap (b : Albert) a, dd_swap (c : Albert) a, dd_swap (c : Albert) b]
  simp only [inner_neg_right, real_inner_comm X]
  ring

/-- `𝒪 𝒪* = ¾ - ½ N`. -/
theorem ObL_comp_adjoint :
    ObL ∘ₗ LinearMap.adjoint ObL = (3 * 4⁻¹ : ℝ) • 1 - (2⁻¹ : ℝ) • crossN := by
  refine TensorProduct.ext' fun X d => ?_
  let e := unitBasis Oct.stdBasis
  rw [LinearMap.comp_apply, adjoint_ObL_tmul e, map_smul, map_sum]
  simp only [ObL_wedge, sum_Ob e, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
  module

lemma cross_ObL_apply (x : ⋀[ℝ]^3 V) : cross (ObL x) = ObL (Om x) + (3 : ℝ) • ObL x := by
  have hq : q (ObL x) = 0 := LinearMap.congr_fun q_comp_ObL x
  have h1 := LinearMap.congr_fun ObL_comp_adjoint (ObL x)
  have h2 := LinearMap.congr_fun adjoint_ObL_comp x
  rw [LinearMap.comp_apply] at h1 h2
  rw [h2] at h1
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, crossN,
    LinearMap.add_apply, qq_apply_eq_zero hq, map_smul] at h1
  linear_combination (norm := module) (4 : ℝ) • h1

/-- `Δ 𝒪 = 𝒪 (Ω + 3)`. -/
theorem cross_comp_ObL : cross ∘ₗ ObL = ObL ∘ₗ (Om + (3 : ℝ) • 1) := LinearMap.ext fun x => by
  rw [LinearMap.comp_apply, cross_ObL_apply, LinearMap.comp_apply, LinearMap.add_apply, map_add,
    LinearMap.smul_apply, map_smul, Module.End.one_apply]

lemma mem_ker_ObL {x : ⋀[ℝ]^3 V} : ObL x = 0 ↔ Om x = 0 := by
  constructor
  · intro h
    have h2 := LinearMap.congr_fun adjoint_ObL_comp x
    rw [LinearMap.comp_apply, h, map_zero, LinearMap.smul_apply, eq_comm, smul_eq_zero] at h2
    exact h2.resolve_left (by norm_num)
  · intro h
    have h2 := norm_ObL_sq x
    rw [h, inner_zero_right, mul_zero, neg_zero] at h2
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

lemma ObL_Om_Om (x : ⋀[ℝ]^3 V) : ObL (Om (Om x)) = (-8 : ℝ) • ObL (Om x) - (12 : ℝ) • ObL x := by
  have h := cross_sq_of_ker (LinearMap.congr_fun q_comp_ObL x)
  rw [cross_ObL_apply, map_add, map_smul, cross_ObL_apply, cross_ObL_apply] at h
  linear_combination (norm := module) h

/-- Lemma 3.2 on `Λ³V`: `Ω (Ω + 2)(Ω + 6) = 0`. -/
theorem Om_cubic : Om * (Om + (2 : ℝ) • 1) * (Om + (6 : ℝ) • 1) = 0 := LinearMap.ext fun x => by
  rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.zero_apply, ← mem_ker_ObL]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_add, map_smul,
    ObL_Om_Om]
  module

/-- Remark 5.2: `Π₂₇₃ 𝒪 = ¼ (1 - Δ) 𝒪 = 𝒪 Ω(Ω + 2)/24`. -/
theorem domain_form : Pi273 ∘ₗ ObL = (4 : ℝ)⁻¹ • ((1 - cross) ∘ₗ ObL) ∧
    Pi273 ∘ₗ ObL = (24 : ℝ)⁻¹ • (ObL ∘ₗ (Om * (Om + (2 : ℝ) • 1))) := by
  have h : ∀ x, Pi273 (ObL x) = (4 : ℝ)⁻¹ • (ObL x - cross (ObL x)) := fun x =>
    (projectors_ker (LinearMap.congr_fun q_comp_ObL x)).2.1
  constructor
  · exact LinearMap.ext h
  · refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, h, cross_ObL_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Module.End.mul_apply]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_add, map_smul,
      ObL_Om_Om]
    module

/-! ### The channels of `Λ³V` -/

/-- The channel **273** of `Λ³V`: the eigenspace of `Ω` for `-6`. -/
def La273 : Submodule ℝ (⋀[ℝ]^3 V) := eigenspace Om (-6)

/-- The channel **1053** of `Λ³V`: the eigenspace of `Ω` for `-2`. -/
def La1053 : Submodule ℝ (⋀[ℝ]^3 V) := eigenspace Om (-2)

/-- The channel **1274** of `Λ³V`: the eigenspace of `Ω` for `0`. -/
def La1274 : Submodule ℝ (⋀[ℝ]^3 V) := eigenspace Om 0

lemma mem_La273 {x : ⋀[ℝ]^3 V} : x ∈ La273 ↔ Om x = (-6 : ℝ) • x := mem_eigenspace_iff
lemma mem_La1053 {x : ⋀[ℝ]^3 V} : x ∈ La1053 ↔ Om x = (-2 : ℝ) • x := mem_eigenspace_iff
lemma mem_La1274 {x : ⋀[ℝ]^3 V} : x ∈ La1274 ↔ Om x = 0 := by
  rw [La1274, mem_eigenspace_iff, zero_smul]

/-- The kernel of `𝒪` is the channel **1274**. -/
theorem ker_ObL : LinearMap.ker ObL = La1274 := by
  ext x; rw [LinearMap.mem_ker, mem_ker_ObL, mem_La1274]

/-- The values in Proposition H.1: `‖𝒪 ξ‖²` is `3/2 ‖ξ‖²` on **273**, `1/2 ‖ξ‖²` on **1053** and `0`
on **1274**. -/
theorem norm_ObL_channels (x : ⋀[ℝ]^3 V) : (x ∈ La273 → ‖ObL x‖ ^ 2 = 3 / 2 * ‖x‖ ^ 2) ∧
    (x ∈ La1053 → ‖ObL x‖ ^ 2 = 1 / 2 * ‖x‖ ^ 2) ∧ (x ∈ La1274 → ‖ObL x‖ ^ 2 = 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [norm_ObL_sq, mem_La273.1 h, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  · rw [norm_ObL_sq, mem_La1053.1 h, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  · rw [norm_ObL_sq, mem_La1274.1 h, inner_zero_right, mul_zero, neg_zero]

/-- `Λ³V` is the sum of the three channels. -/
theorem sup_La : La273 ⊔ La1053 ⊔ La1274 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have h3 : Om (Om (Om x)) = (-8 : ℝ) • Om (Om x) - (12 : ℝ) • Om x := by
    have h := LinearMap.congr_fun Om_cubic x
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.one_apply, map_add, map_smul, LinearMap.zero_apply] at h
    linear_combination (norm := module) h
  have h : x = (24 : ℝ)⁻¹ • (Om (Om x) + (2 : ℝ) • Om x) +
      (-8 : ℝ)⁻¹ • (Om (Om x) + (6 : ℝ) • Om x) +
      (12 : ℝ)⁻¹ • (Om (Om x) + (8 : ℝ) • Om x + (12 : ℝ) • x) := by module
  rw [h]
  refine Submodule.add_mem_sup (Submodule.add_mem_sup ?_ ?_) ?_
  · rw [mem_La273]; simp only [map_smul, map_add, h3]; module
  · rw [mem_La1053]; simp only [map_smul, map_add, h3]; module
  · rw [mem_La1274]; simp only [map_smul, map_add, h3]; module

lemma map_ObL {r s : ℝ} (hs : s = r + 3) :
    (eigenspace Om r).map ObL ≤ eigenspace cross s := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : Om x = r • x := mem_eigenspace_iff.1 hx
  rw [mem_eigenspace_iff, cross_ObL_apply, hx', map_smul, hs, add_smul]

lemma map_adjoint {r s : ℝ} (hs : s = r + 3) (hr : r ≠ -12) :
    (eigenspace cross s).map (LinearMap.adjoint ObL) ≤ eigenspace Om r := by
  rintro _ ⟨t, ht, rfl⟩
  have ht' : cross t = s • t := mem_eigenspace_iff.1 ht
  have hq : q t = 0 := by
    have h1 := LinearMap.congr_fun q_cross t
    rw [LinearMap.comp_apply, ht', map_smul, LinearMap.smul_apply, ← sub_eq_zero, ← sub_smul] at h1
    exact (smul_eq_zero.1 h1).resolve_left fun h => hr (by linarith)
  have h1 := LinearMap.congr_fun ObL_comp_adjoint t
  have h2 := LinearMap.congr_fun adjoint_ObL_comp (LinearMap.adjoint ObL t)
  rw [LinearMap.comp_apply] at h1 h2
  rw [h1] at h2
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, crossN,
    LinearMap.add_apply, qq_apply_eq_zero hq, ht', map_smul, map_sub, map_add, map_zero] at h2
  rw [mem_eigenspace_iff]
  subst hs
  linear_combination (norm := module) (4 : ℝ) • h2

lemma inj_adjoint {s : ℝ} (hs : s ≠ 3) (hs' : s ≠ -9) {t : T} (ht : cross t = s • t)
    (h : LinearMap.adjoint ObL t = 0) : t = 0 := by
  have hq : q t = 0 := by
    have h1 := LinearMap.congr_fun q_cross t
    rw [LinearMap.comp_apply, ht, map_smul, LinearMap.smul_apply, ← sub_eq_zero, ← sub_smul] at h1
    exact (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hs')
  have h1 := LinearMap.congr_fun ObL_comp_adjoint t
  rw [LinearMap.comp_apply, h, map_zero] at h1
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, crossN,
    LinearMap.add_apply, qq_apply_eq_zero hq, ht, add_zero] at h1
  have h2 : (3 - s) • t = 0 := by linear_combination (norm := module) (-4 : ℝ) • h1
  exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hs.symm)

lemma inj_ObL {r : ℝ} (hr : r ≠ 0) {x : ⋀[ℝ]^3 V} (hx : Om x = r • x) (h : ObL x = 0) : x = 0 := by
  rw [mem_ker_ObL, hx] at h
  exact (smul_eq_zero.1 h).resolve_left hr

lemma finrank_map_of_injOn {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] {f : A →ₗ[ℝ] B} {p : Submodule ℝ A} (h : Set.InjOn f p) :
    finrank ℝ (p.map f) = finrank ℝ p := by
  have h1 : p.map f = LinearMap.range (f ∘ₗ p.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [h1]
  exact LinearMap.finrank_range_of_inj fun x y hxy => Subtype.ext (h x.2 y.2 hxy)

lemma finrank_eigen {r s : ℝ} (hs : s = r + 3) (hr : r ≠ -12) (hr' : r ≠ 0) :
    finrank ℝ (eigenspace Om r) = finrank ℝ (eigenspace cross s) := by
  refine le_antisymm ?_ ?_
  · have h : Set.InjOn ObL (eigenspace Om r) := fun x hx y hy hxy => by
      have h1 := inj_ObL hr' (mem_eigenspace_iff.1 (sub_mem hx hy)) (by
        rw [map_sub, hxy, sub_self])
      exact sub_eq_zero.1 h1
    rw [← finrank_map_of_injOn h]
    exact Submodule.finrank_mono (map_ObL hs)
  · have h : Set.InjOn (LinearMap.adjoint ObL) (eigenspace cross s) := fun x hx y hy hxy => by
      have h1 := inj_adjoint (s := s) (fun h => hr' (by linarith)) (fun h => hr (by linarith))
        (mem_eigenspace_iff.1 (sub_mem hx hy)) (by rw [map_sub, hxy, sub_self])
      exact sub_eq_zero.1 h1
    rw [← finrank_map_of_injOn h]
    exact Submodule.finrank_mono (map_adjoint hs hr)

/-- The eigenspaces of `Ω` have the dimensions 273, 1053, 1274. -/
theorem finrank_La : finrank ℝ La273 = 273 ∧ finrank ℝ La1053 = 1053 ∧
    finrank ℝ La1274 = 1274 :=
  ⟨(finrank_eigen (s := -3) (by norm_num) (by norm_num) (by norm_num)).trans finrank_channels.2.1,
    (finrank_eigen (s := 1) (by norm_num) (by norm_num) (by norm_num)).trans finrank_channels.2.2,
    by rw [← ker_ObL, finrank_ker_ObL]⟩

/-- Theorem 5.3: `𝒪` maps the channel **273** of `Λ³V` onto the channel **273** of `𝔣₄ ⊗ V`, the
channel **1053** onto the channel **1053**, and kills the channel **1274**. By `norm_ObL_channels`
it is `√(3/2)` and `√(1/2)` times an isometry on the first two. -/
theorem map_ObL_channels : La273.map ObL = Ch273 ∧ La1053.map ObL = Ch1053 ∧
    La1274.map ObL = ⊥ := by
  have h : ∀ {r s : ℝ}, s = r + 3 → r ≠ -12 → r ≠ 0 →
      (eigenspace Om r).map ObL = eigenspace cross s := fun {r s} hs hr hr' => by
    have h : Set.InjOn ObL (eigenspace Om r) := fun x hx y hy hxy => by
      have h1 := inj_ObL hr' (mem_eigenspace_iff.1 (sub_mem hx hy)) (by
        rw [map_sub, hxy, sub_self])
      exact sub_eq_zero.1 h1
    refine Submodule.eq_of_le_of_finrank_eq (map_ObL hs) ?_
    rw [finrank_map_of_injOn h, finrank_eigen hs hr hr']
  refine ⟨h (by norm_num) (by norm_num) (by norm_num),
    h (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [← ker_ObL, Submodule.eq_bot_iff]
  rintro _ ⟨x, hx, rfl⟩
  exact hx

/-- Theorem 5.5, last statement: the images of `d₂₇₃ = Π₂₇₃ 𝒪` and `d₁₀₅₃ = Π₁₀₅₃ 𝒪` are the
channels **273** and **1053** of `𝔣₄ ⊗ V`. -/
theorem range_projected : LinearMap.range (Pi273 ∘ₗ ObL) = Ch273 ∧
    LinearMap.range (Pi1053 ∘ₗ ObL) = Ch1053 := by
  have h : ∀ {P : Module.End ℝ T} {S : Submodule ℝ T}, LinearMap.IsProj S P → S ≤ LinearMap.ker q →
      LinearMap.range (P ∘ₗ ObL) = S := fun {P S} hP hS => by
    refine le_antisymm ?_ fun t ht => ?_
    · rintro _ ⟨x, rfl⟩; exact hP.map_mem _
    · obtain ⟨x, hx⟩ := range_ObL.ge (hS ht)
      exact ⟨x, by rw [LinearMap.comp_apply, hx, hP.map_id t ht]⟩
  exact ⟨h isProj_Pi273 (ker_q ▸ le_sup_left), h isProj_Pi1053 (ker_q ▸ le_sup_right)⟩

end

end WeightFourDatum
