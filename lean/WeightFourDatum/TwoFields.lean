/-
"The Weight-Four Datum", Proposition 7.4, and the parts of Theorems 7.1 and 7.3 on vertex algebras.

`Λ²V` is the sum of the `52`, the image of the adjoint of `a ∧ b ↦ D_{a,b}`, and the `273`, the
kernel of `a ∧ b ↦ D_{a,b}`; `π` is the orthogonal projection onto the latter. Part (i) of the
proposition is proved for a vertex algebra in the sense of `VertexAlgebra`. Part (ii): if
`𝒪'(ξ) = 0`, then `Jξ` lies in `52 ⊗ V`, which gives `3 ξ = -⅓ Ω ξ`; but `-9` is not an eigenvalue
of `Ω`. Part (iii) follows from (i) and from the isomorphisms of Theorem 5.3.

Without the second field (`B = 0`) the identity of part (i) is the hypothesis of the vanishing
theorem, so the class of `(A_{D_{a,b}})_(0) X_c` modulo the image of `L_{-1}` is `Y'(D_{a,b} c)`.
-/
import WeightFourDatum.Domain
import WeightFourDatum.Hook
import WeightFourDatum.Vanishing
import WeightFourDatum.VertexAlgebra

namespace WeightFourDatum

noncomputable section

open Albert LinearMap
open Module (finrank)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### `Λ²V = 52 ⊕ 273` -/

/-- The adjoint of `a ∧ b ↦ D_{a,b}` is `X ↦ ¼ ∑ᵢ X eᵢ ∧ eᵢ`. -/
lemma adjoint_D2 {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Albert) (X : f4) :
    LinearMap.adjoint D2 X = (4⁻¹ : ℝ) • ∑ i, wedge2 (act X (e i)) (traceless (e i)) := by
  refine ext_inner_right ℝ fun x => ?_
  suffices h : innerₗ _ (LinearMap.adjoint D2 X) =
      innerₗ _ ((4⁻¹ : ℝ) • ∑ i, wedge2 (act X (e i)) (traceless (e i))) from
    LinearMap.congr_fun h x
  refine wedge2_ext fun a b => ?_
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
  rw [innerₗ_apply_apply, innerₗ_apply_apply, LinearMap.adjoint_inner_left, D2_wedge2,
    inner_smul_left, sum_inner]
  simp only [inner_wedge2, Finset.sum_sub_distrib, h3, RCLike.conj_to_real]
  rw [dd_swap (a : Albert) b, inner_neg_left, real_inner_comm X]
  ring

/-- `‖D_{a,b}‖² = ¾ ‖P₅₂(a ∧ b)‖²` in operator form: the constant `κ₀ = ¾` of Proposition H.1. -/
theorem D2_adjoint : D2 ∘ₗ LinearMap.adjoint D2 = (3 * 4⁻¹ : ℝ) • LinearMap.id :=
  LinearMap.ext fun X => by
    let e := unitBasis Oct.stdBasis
    rw [LinearMap.comp_apply, adjoint_D2 e, map_smul, map_sum]
    simp only [D2_wedge2, dd_traceless_right, coe_act, sum_dd_ev e]
    rw [smul_smul, LinearMap.smul_apply, LinearMap.id_apply, mul_comm]

lemma D2_surjective : Function.Surjective D2 := fun X =>
  ⟨(3 * 4⁻¹ : ℝ)⁻¹ • LinearMap.adjoint D2 X, by
    rw [map_smul, ← LinearMap.comp_apply, D2_adjoint, LinearMap.smul_apply, smul_smul,
      inv_mul_cancel₀ (by norm_num), one_smul]; rfl⟩

/-- The `273` of `Λ²V`: the kernel of `a ∧ b ↦ D_{a,b}`. -/
def W273 : Submodule ℝ (⋀[ℝ]^2 V) := LinearMap.ker D2

/-- `dim ker (a ∧ b ↦ D_{a,b}) = 273`. -/
theorem finrank_W273 : finrank ℝ W273 = 273 := by
  have h := LinearMap.finrank_range_add_finrank_ker D2
  rw [LinearMap.range_eq_top.2 D2_surjective, finrank_top, finrank_f4, exteriorPower.finrank_eq,
    finrank_V, show Nat.choose 26 2 = 325 from rfl] at h
  change finrank ℝ (LinearMap.ker D2) = 273
  omega

/-- The projection `π : Λ²V → 273`. -/
def pi273 : ⋀[ℝ]^2 V →ₗ[ℝ] W273 :=
  LinearMap.codRestrict W273 (LinearMap.id - (4 * 3⁻¹ : ℝ) • (LinearMap.adjoint D2 ∘ₗ D2))
    fun x => by
      have h := LinearMap.congr_fun D2_adjoint (D2 x)
      rw [LinearMap.comp_apply] at h
      rw [W273, LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.smul_apply, map_smul,
        LinearMap.comp_apply, h, LinearMap.smul_apply, smul_smul]
      norm_num

lemma coe_pi273 (x : ⋀[ℝ]^2 V) : (pi273 x : ⋀[ℝ]^2 V) =
    x - (4 * 3⁻¹ : ℝ) • LinearMap.adjoint D2 (D2 x) := rfl

/-- `π` is the orthogonal projection onto the `273`. -/
theorem pi273_eq (x : ⋀[ℝ]^2 V) : pi273 x = W273.orthogonalProjectionOnto x := by
  refine Subtype.ext ?_
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (pi273 x).2 fun w hw => ?_).symm
  rw [coe_pi273, sub_sub_cancel, inner_smul_left, LinearMap.adjoint_inner_left,
    LinearMap.mem_ker.1 hw, inner_zero_right, mul_zero]

/-- The action of `F₄` on `Λ²V`. -/
def F4.on2 (g : F4) : Module.End ℝ (⋀[ℝ]^2 V) := exteriorPower.map 2 (F4.onV g)

lemma F4.on2_wedge2 (g : F4) (a b : V) :
    F4.on2 g (wedge2 a b) = wedge2 (F4.onV g a) (F4.onV g b) := by
  rw [F4.on2, wedge2, exteriorPower.map_apply_ιMulti]
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

lemma F4.inner_on2 (g : F4) (x y : ⋀[ℝ]^2 V) :
    (inner ℝ (F4.on2 g x) (F4.on2 g y) : ℝ) = inner ℝ x y := by
  have h : (innerₗ (⋀[ℝ]^2 V)).compl₁₂ (F4.on2 g) (F4.on2 g) = innerₗ (⋀[ℝ]^2 V) :=
    wedge2_ext fun a b => wedge2_ext fun a' b' => by
      rw [LinearMap.compl₁₂_apply, innerₗ_apply_apply, innerₗ_apply_apply, F4.on2_wedge2,
        F4.on2_wedge2, inner_wedge2, inner_wedge2]
      have h1 : ∀ u v : V, (inner ℝ (F4.onV g u) (F4.onV g v) : ℝ) = inner ℝ u v :=
        fun u v => F4.inner_map g u v
      simp only [h1]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

lemma D2_on2 (g : F4) (x : ⋀[ℝ]^2 V) : D2 (F4.on2 g x) = F4.onF g (D2 x) := by
  have h : D2 ∘ₗ F4.on2 g = F4.onF g ∘ₗ D2 := wedge2_ext fun a b => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, F4.on2_wedge2, D2_wedge2, D2_wedge2,
      F4.onF_dd]; rfl
  exact LinearMap.congr_fun h x

/-- `π` is equivariant. -/
theorem pi273_on2 (g : F4) (x : ⋀[ℝ]^2 V) :
    (pi273 (F4.on2 g x) : ⋀[ℝ]^2 V) = F4.on2 g (pi273 x : ⋀[ℝ]^2 V) := by
  have h : ∀ X : f4, LinearMap.adjoint D2 (F4.onF g X) = F4.on2 g (LinearMap.adjoint D2 X) :=
    fun X => by
      refine ext_inner_right ℝ fun y => ?_
      obtain ⟨z, rfl⟩ : ∃ z, F4.on2 g z = y := by
        refine LinearMap.surjective_of_injective (f := F4.on2 g) (fun u v huv => ?_) y
        rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), ← F4.inner_on2 g, map_sub, huv,
          sub_self, inner_zero_right]
      rw [F4.inner_on2, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left, D2_on2,
        F4.inner_onF]
  rw [coe_pi273, coe_pi273, D2_on2, h, map_sub, map_smul]

/-! ### Proposition 7.4 -/

/-- `𝒪'(a, b, c) = π(a ∧ b) ⊗ c + π(b ∧ c) ⊗ a + π(c ∧ a) ⊗ b`. -/
def Ob' (a b c : V) : W273 ⊗[ℝ] V :=
  pi273 (wedge2 a b) ⊗ₜ[ℝ] c + pi273 (wedge2 b c) ⊗ₜ[ℝ] a + pi273 (wedge2 c a) ⊗ₜ[ℝ] b

/-- `𝒪'` as a linear map on `Λ³V`. -/
def ObL' : ⋀[ℝ]^3 V →ₗ[ℝ] W273 ⊗[ℝ] V := TensorProduct.map pi273 LinearMap.id ∘ₗ J3

@[simp] lemma ObL'_wedge (a b c : V) : ObL' (wedge a b c) = Ob' a b c := by
  rw [ObL', LinearMap.comp_apply, J3_wedge, map_add, map_add]; rfl

lemma mul3_adjoint (t : T) :
    mul3 (TensorProduct.map (LinearMap.adjoint D2) LinearMap.id t) = LinearMap.adjoint ObL t := by
  have h : mul3 ∘ₗ TensorProduct.map (LinearMap.adjoint D2) LinearMap.id =
      LinearMap.adjoint ObL := TensorProduct.ext' fun X d => by
    let e := unitBasis Oct.stdBasis
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, adjoint_D2 e, adjoint_ObL_tmul e,
      ← TensorProduct.smul_tmul', map_smul, TensorProduct.sum_tmul, map_sum]
    simp only [LinearMap.id_apply, mul3_tmul]
  exact LinearMap.congr_fun h t

/-- The decomposition of `Jξ` into its parts in `52 ⊗ V` and `273 ⊗ V`. -/
lemma J3_eq (x : ⋀[ℝ]^3 V) : J3 x = TensorProduct.map W273.subtype LinearMap.id (ObL' x) +
    (4 * 3⁻¹ : ℝ) • TensorProduct.map (LinearMap.adjoint D2) LinearMap.id (ObL x) := by
  have h1 : ∀ (u : ⋀[ℝ]^2 V) (c : V), u ⊗ₜ[ℝ] c = (pi273 u : ⋀[ℝ]^2 V) ⊗ₜ[ℝ] c +
      (4 * 3⁻¹ : ℝ) • LinearMap.adjoint D2 (D2 u) ⊗ₜ[ℝ] c := fun u c => by
    rw [TensorProduct.smul_tmul', ← TensorProduct.add_tmul, coe_pi273, sub_add_cancel]
  have h : LinearMap.id = TensorProduct.map W273.subtype LinearMap.id ∘ₗ
      TensorProduct.map pi273 (LinearMap.id : V →ₗ[ℝ] V) +
      (4 * 3⁻¹ : ℝ) • (TensorProduct.map (LinearMap.adjoint D2) LinearMap.id ∘ₗ B) :=
    TensorProduct.ext' h1
  have h2 := LinearMap.congr_fun h (J3 x)
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    B_J3] at h2
  exact h2

/-- Proposition 7.4 (ii), first part: `𝒪'` is injective on `Λ³V`. -/
theorem ObL'_injective : Function.Injective ObL' := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h1 := congrArg mul3 (J3_eq x)
  rw [hx, map_zero, zero_add, mul3_J3, map_smul, mul3_adjoint, ← LinearMap.comp_apply,
    adjoint_ObL_comp, LinearMap.smul_apply] at h1
  have h2 : Om x = (-9 : ℝ) • x := by linear_combination (norm := module) (3 : ℝ) • h1
  have h3 := LinearMap.congr_fun Om_cubic x
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, map_add, map_smul, LinearMap.zero_apply, h2] at h3
  have h4 : (-189 : ℝ) • x = 0 := by rw [← h3]; module
  exact (smul_eq_zero.1 h4).resolve_left (by norm_num)

section TwoFields

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [VertexAlgebra U]

open VertexAlgebra

/-- The space `U / L_{-1} U`. -/
abbrev Quot (U : Type*) [AddCommGroup U] [Module ℝ U] [VertexAlgebra U] : Type _ :=
  U ⧸ LinearMap.range (transl : U →ₗ[ℝ] U)

/-- For linear maps `A : E → U` and `X : V → U`, the map `u ⊗ c ↦ [(A u)_(0) X_c]` with values in
`U / L_{-1} U`. -/
def classMap {E : Type*} [AddCommGroup E] [Module ℝ E] (A : E →ₗ[ℝ] U) (X : V →ₗ[ℝ] U) :
    E ⊗[ℝ] V →ₗ[ℝ] Quot U :=
  TensorProduct.lift ((((prod 0 : U →ₗ[ℝ] U →ₗ[ℝ] U).compl₁₂ A X)).compr₂
    (LinearMap.range (transl : U →ₗ[ℝ] U)).mkQ)

@[simp] lemma classMap_tmul {E : Type*} [AddCommGroup E] [Module ℝ E] (A : E →ₗ[ℝ] U)
    (X : V →ₗ[ℝ] U) (u : E) (c : V) :
    classMap A X (u ⊗ₜ[ℝ] c) = Submodule.Quotient.mk (prod 0 (A u) (X c)) := rfl

/-- Proposition 7.4 (i): if `X_a(0) X_b - A_{D_{a,b}} - B_{π(a ∧ b)}` lies in `L_{-1} U` for all
`a, b` in `V`, then `Y_A ∘ 𝒪 + Y_B ∘ 𝒪' = 0` on `Λ³V`. The action of `F₄` on `U` is not used. -/
theorem two_fields (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U) (B' : W273 →ₗ[ℝ] U)
    (h : ∀ a b : V, prod 0 (X a) (X b) - A (dd (a : Albert) b) - B' (pi273 (wedge2 a b)) ∈
      LinearMap.range (transl : U →ₗ[ℝ] U)) :
    classMap A X ∘ₗ ObL + classMap B' X ∘ₗ ObL' = 0 := by
  have h1 : ∀ a b c : V, prod 0 (prod 0 (X a) (X b)) (X c) =
      prod 0 (A (dd (a : Albert) b)) (X c) + prod 0 (B' (pi273 (wedge2 a b))) (X c) :=
    fun a b c => by
      obtain ⟨u, hu⟩ := h a b
      have h2 := transl_prod_zero u (X c)
      rw [hu, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply] at h2
      linear_combination (norm := module) h2
  refine wedge_ext fun a b c => ?_
  have h2 := jacobi_mod (X a) (X b) (X c)
  rw [h1, h1, h1] at h2
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, ObL_wedge, ObL'_wedge, Ob,
    Ob', LinearMap.zero_apply]
  simp only [map_add, classMap_tmul]
  rw [← (Submodule.Quotient.mk_eq_zero _).2 h2]
  simp only [Submodule.Quotient.mk_add]
  abel

/-- Proposition 7.4 (ii), second part: `Y_B ∘ 𝒪'` is zero on the `1274`. -/
theorem two_fields_1274 (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U) (B' : W273 →ₗ[ℝ] U)
    (h : ∀ a b : V, prod 0 (X a) (X b) - A (dd (a : Albert) b) - B' (pi273 (wedge2 a b)) ∈
      LinearMap.range (transl : U →ₗ[ℝ] U)) (x : ⋀[ℝ]^3 V) (hx : x ∈ La1274) :
    classMap B' X (ObL' x) = 0 := by
  have h1 := LinearMap.congr_fun (two_fields X A B' h) x
  rw [← ker_ObL, LinearMap.mem_ker] at hx
  rwa [LinearMap.add_apply, LinearMap.comp_apply, hx, map_zero, zero_add] at h1

/-- Proposition 7.4 (iii): for `R = 273` and `R = 1053`, `Y_A` is zero on `R ⊂ 𝔣₄ ⊗ V` if and only
if `Y_B` is zero on `𝒪'(R)`, where on the right `R` is the summand of `Λ³V`. -/
theorem two_fields_iff (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U) (B' : W273 →ₗ[ℝ] U)
    (h : ∀ a b : V, prod 0 (X a) (X b) - A (dd (a : Albert) b) - B' (pi273 (wedge2 a b)) ∈
      LinearMap.range (transl : U →ₗ[ℝ] U)) :
    ((∀ t ∈ Ch273, classMap A X t = 0) ↔ ∀ s ∈ La273.map ObL', classMap B' X s = 0) ∧
      ((∀ t ∈ Ch1053, classMap A X t = 0) ↔ ∀ s ∈ La1053.map ObL', classMap B' X s = 0) := by
  have h1 : ∀ x, classMap A X (ObL x) = -classMap B' X (ObL' x) := fun x =>
    eq_neg_of_add_eq_zero_left (LinearMap.congr_fun (two_fields X A B' h) x)
  have key : ∀ (S : Submodule ℝ (⋀[ℝ]^3 V)) (R : Submodule ℝ T), S.map ObL = R →
      ((∀ t ∈ R, classMap A X t = 0) ↔ ∀ s ∈ S.map ObL', classMap B' X s = 0) := by
    rintro S _ rfl
    constructor
    · rintro h2 _ ⟨x, hx, rfl⟩
      have h3 := h2 _ ⟨x, hx, rfl⟩
      rwa [h1, neg_eq_zero] at h3
    · rintro h2 _ ⟨x, hx, rfl⟩
      rw [h1, h2 _ ⟨x, hx, rfl⟩, neg_zero]
  exact ⟨key _ _ map_ObL_channels.1, key _ _ map_ObL_channels.2.1⟩

/-- The last statement of Theorem 7.3, with the hypothesis written out: if
`X_a(0) X_b - A_{D_{a,b}}` lies in `L_{-1} U` for all `a, b` in `V`, then the class of
`(A_D)_(0) X_c` in `U / L_{-1} U` is zero on `273 ⊕ 1053` and equals `Y'(D c)` for a unique linear
`Y' : V → U / L_{-1} U`. -/
theorem datum_vanishing (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U)
    (h : ∀ a b : V, prod 0 (X a) (X b) - A (dd (a : Albert) b) ∈
      LinearMap.range (transl : U →ₗ[ℝ] U)) :
    (∀ t ∈ Ch273 ⊔ Ch1053, classMap A X t = 0) ∧ ∃! Y' : V →ₗ[ℝ] Quot U, ∀ (D : f4) (c : V),
      (Submodule.Quotient.mk (prod 0 (A D) (X c)) : Quot U) = Y' (act D c) := by
  have h1 := two_fields X A 0 (by simpa using h)
  have h2 : ∀ x, classMap A X (ObL x) = 0 := fun x => by
    have h3 := LinearMap.congr_fun h1 x
    have h4 : classMap (0 : W273 →ₗ[ℝ] U) X = 0 := TensorProduct.ext' fun u c => by simp
    simpa [h4] using h3
  constructor
  · intro t ht
    rw [← ker_q, ← range_ObL] at ht
    obtain ⟨x, rfl⟩ := ht
    exact h2 x
  · obtain ⟨Y', hY, hu⟩ := exists_unique_factor (classMap A X) fun a b c => by
      have h3 := h2 (wedge a b c)
      rwa [ObL_wedge, Ob, map_add, map_add] at h3
    refine ⟨Y', fun D c => ?_, fun Z hZ => hu Z (TensorProduct.ext' fun D c => hZ D c)⟩
    exact LinearMap.congr_fun hY (D ⊗ₜ[ℝ] c)

end TwoFields

/-! ### The cyclic sum -/

/-- The operator `a ∧ b ⊗ c ↦ a ∧ b ⊗ c + b ∧ c ⊗ a + c ∧ a ⊗ b` of Theorem 7.1. -/
def cyc : Module.End ℝ ((⋀[ℝ]^2 V) ⊗[ℝ] V) := J3 ∘ₗ mul3

/-- In Theorem 7.1: the cyclic sum acts as `3` on the alternating part and as `0` on the hook
part of `Λ²V ⊗ V`, and `Λ²V ⊗ V` is the direct sum of the two. -/
theorem cyc_eigen : (∀ x ∈ LinearMap.range alt, cyc x = (3 : ℝ) • x) ∧ (∀ x ∈ hook, cyc x = 0) ∧
    IsCompl (LinearMap.range alt) hook := by
  have h3 : ∀ x, cyc x = (3 : ℝ) • alt x := fun x => by
    rw [alt, LinearMap.smul_apply, smul_smul]; norm_num; rfl
  refine ⟨?_, fun x hx => ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [h3, ← Module.End.mul_apply, alt_sq]
  · rw [cyc, LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero]
  · rw [← range_one_sub_alt]
    have := LinearMap.IsIdempotentElem.isCompl alt_sq
    rwa [LinearMap.IsIdempotentElem.ker_eq_range alt_sq] at this

end

end WeightFourDatum
