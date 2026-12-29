/-
"The Weight-Four Datum", Theorem 7.2: the hook part of `D_{a,b} ⊗ c` has all of `𝔣₄ ⊗ V` as image.

`B : Λ²V ⊗ V → 𝔣₄ ⊗ V` is the linear map with `B(a ∧ b ⊗ c) = D_{a,b} ⊗ c`. The projection of
`Λ²V ⊗ V` onto its alternating part is `alt = ⅓ J m`, where `m(a ∧ b ⊗ c) = a ∧ b ∧ c` and
`J(a ∧ b ∧ c) = a ∧ b ⊗ c + b ∧ c ⊗ a + c ∧ a ⊗ b`; the hook part is `ker m`, the image of
`1 - alt`.

The paper gets the image of the hook part from Schur's lemma and the energies on one triple. Here,
with an orthonormal basis `eᵢ`,

  `∑ᵢ (D_{X eᵢ, eᵢ} ⊗ d + D_{d, eᵢ} ⊗ X eᵢ) = (3 + N)(X ⊗ d)`,

each summand is a sum of two values of the hook part, and `N` is `3/2`, `-3/2`, `1/2` on the three
channels, so `3 + N` is invertible.
-/
import WeightFourDatum.Exterior

namespace WeightFourDatum

noncomputable section

open Albert LinearMap
open Module (finrank)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### `Λ²V` -/

/-- An alternating bilinear function given by a formula. -/
def liftAlt2 {W M : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup M] [Module ℝ M]
    (f : W → W → M) (h1 : ∀ a a' b, f (a + a') b = f a b + f a' b)
    (h2 : ∀ (r : ℝ) a b, f (r • a) b = r • f a b)
    (h3 : ∀ a b, f b a = -f a b) (h4 : ∀ a, f a a = 0) : W [⋀^Fin 2]→ₗ[ℝ] M :=
  have h1' : ∀ a b b', f a (b + b') = f a b + f a b' := fun a b b' => by
    rw [h3 (b + b'), h1, h3 b, h3 b', neg_add]
  have h2' : ∀ (r : ℝ) a b, f a (r • b) = r • f a b := fun r a b => by
    rw [h3 (r • b), h2, h3 b, smul_neg]
  { MultilinearMap.mk' (fun v : Fin 2 → W => f (v 0) (v 1))
      (fun v i x y => by
        fin_cases i
        · simpa using h1 x y (v 1)
        · simpa using h1' (v 0) x y)
      (fun v i r x => by
        fin_cases i
        · simpa using h2 r x (v 1)
        · simpa using h2' r (v 0) x) with
    map_eq_zero_of_eq' := fun v i j h hij => by
      change f (v 0) (v 1) = 0
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | (simp only [Fin.zero_eta, Fin.mk_one] at h
           rw [h]
           exact h4 _) }

/-- The element `a ∧ b` of `Λ²V`. -/
def wedge2 (a b : V) : ⋀[ℝ]^2 V := exteriorPower.ιMulti ℝ 2 ![a, b]

/-- The linear map on `Λ²V` with prescribed values on the `a ∧ b`. -/
def lift2 {M : Type*} [AddCommGroup M] [Module ℝ M] (f : V → V → M)
    (h1 : ∀ a a' b, f (a + a') b = f a b + f a' b)
    (h2 : ∀ (r : ℝ) a b, f (r • a) b = r • f a b)
    (h3 : ∀ a b, f b a = -f a b) (h4 : ∀ a, f a a = 0) : ⋀[ℝ]^2 V →ₗ[ℝ] M :=
  exteriorPower.alternatingMapLinearEquiv (liftAlt2 f h1 h2 h3 h4)

@[simp] lemma lift2_apply {M : Type*} [AddCommGroup M] [Module ℝ M] (f : V → V → M)
    (h1 h2 h3 h4) (a b : V) : lift2 f h1 h2 h3 h4 (wedge2 a b) = f a b := by
  rw [lift2, wedge2, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]; rfl

lemma span_wedge2 : Submodule.span ℝ {x | ∃ a b : V, x = wedge2 a b} = ⊤ := by
  rw [← exteriorPower.ιMulti_span]
  congr 1
  ext x
  constructor
  · rintro ⟨a, b, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v 0, v 1, by
      rw [wedge2]; exact congrArg _ (funext fun i => by fin_cases i <;> rfl)⟩

/-- Two linear maps on `Λ²V` that agree on the elements `a ∧ b` are equal. -/
lemma wedge2_ext {M : Type*} [AddCommGroup M] [Module ℝ M] {f g : ⋀[ℝ]^2 V →ₗ[ℝ] M}
    (h : ∀ a b, f (wedge2 a b) = g (wedge2 a b)) : f = g :=
  LinearMap.ext_on span_wedge2 (by rintro _ ⟨a, b, rfl⟩; exact h a b)

lemma wedge2_swap (a b : V) : wedge2 b a = -wedge2 a b := by
  have h := (exteriorPower.ιMulti ℝ 2).map_swap ![a, b] (i := 0) (j := 1) (by decide)
  rw [show ![a, b] ∘ Equiv.swap (0 : Fin 2) 1 = ![b, a] from
    funext fun i => by fin_cases i <;> rfl] at h
  exact h

lemma wedge2_self (a : V) : wedge2 a a = 0 :=
  (exteriorPower.ιMulti ℝ 2).map_eq_zero_of_eq ![a, a] (i := 0) (j := 1) rfl (by decide)

lemma wedge2_add_left (a a' b : V) : wedge2 (a + a') b = wedge2 a b + wedge2 a' b :=
  (exteriorPower.ιMulti ℝ 2).map_vecCons_add ![b] a a'

lemma wedge2_smul_left (r : ℝ) (a b : V) : wedge2 (r • a) b = r • wedge2 a b :=
  (exteriorPower.ιMulti ℝ 2).map_vecCons_smul ![b] r a

lemma inner_wedge2 (a b a' b' : V) : (inner ℝ (wedge2 a b) (wedge2 a' b') : ℝ) =
    inner ℝ a a' * inner ℝ b b' - inner ℝ a b' * inner ℝ b a' := by
  rw [wedge2, wedge2, exteriorPower.inner_ιMulti_ιMulti, Matrix.det_fin_two]
  simp
  ring

/-- The map `Λ²V → 𝔣₄`, `a ∧ b ↦ D_{a,b}`. -/
def D2 : ⋀[ℝ]^2 V →ₗ[ℝ] f4 :=
  lift2 (fun a b => dd (a : Albert) b)
    (fun _ _ _ => by simp only [Submodule.coe_add, map_add, LinearMap.add_apply])
    (fun _ _ _ => by simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply])
    (fun _ _ => dd_swap _ _) (fun _ => dd_self _)

@[simp] lemma D2_wedge2 (a b : V) : D2 (wedge2 a b) = dd (a : Albert) b := lift2_apply ..

/-! ### `Λ²V ⊗ V` and `Λ³V` -/

lemma pair_ext {M : Type*} [AddCommGroup M] [Module ℝ M] {f g : (⋀[ℝ]^2 V) ⊗[ℝ] V →ₗ[ℝ] M}
    (h : ∀ a b c, f (wedge2 a b ⊗ₜ[ℝ] c) = g (wedge2 a b ⊗ₜ[ℝ] c)) : f = g := by
  refine TensorProduct.ext ?_
  exact wedge2_ext fun a b => LinearMap.ext fun c => h a b c

/-- The map `m : Λ²V ⊗ V → Λ³V`, `a ∧ b ⊗ c ↦ a ∧ b ∧ c`. -/
def mul3 : (⋀[ℝ]^2 V) ⊗[ℝ] V →ₗ[ℝ] ⋀[ℝ]^3 V :=
  TensorProduct.lift <| lift2
    (fun a b =>
      { toFun := fun c => wedge a b c
        map_add' := fun c c' => wedge_add_right a b c c'
        map_smul' := fun r c => wedge_smul_right r a b c })
    (fun a a' b => LinearMap.ext fun c => wedge_add_left a a' b c)
    (fun r a b => LinearMap.ext fun c => wedge_smul_left r a b c)
    (fun a b => LinearMap.ext fun c => wedge_swap a b c)
    (fun a => LinearMap.ext fun c => wedge_self a c)

@[simp] lemma mul3_tmul (a b c : V) : mul3 (wedge2 a b ⊗ₜ[ℝ] c) = wedge a b c := by
  rw [mul3, TensorProduct.lift.tmul, lift2_apply]; rfl

/-- The map `J : Λ³V → Λ²V ⊗ V`, `a ∧ b ∧ c ↦ a ∧ b ⊗ c + b ∧ c ⊗ a + c ∧ a ⊗ b`. -/
def J3 : ⋀[ℝ]^3 V →ₗ[ℝ] (⋀[ℝ]^2 V) ⊗[ℝ] V :=
  liftWedge (fun a b c => wedge2 a b ⊗ₜ[ℝ] c + wedge2 b c ⊗ₜ[ℝ] a + wedge2 c a ⊗ₜ[ℝ] b)
    (fun a a' b c => by
      rw [wedge2_swap (a + a') c, wedge2_add_left, wedge2_add_left, wedge2_swap a c,
        wedge2_swap a' c]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.neg_tmul]
      abel)
    (fun r a b c => by
      rw [wedge2_swap (r • a) c, wedge2_smul_left, wedge2_smul_left, wedge2_swap a c]
      simp only [TensorProduct.tmul_smul, TensorProduct.neg_tmul, TensorProduct.smul_tmul',
        smul_add, smul_neg])
    (fun a b c => by abel)
    (fun a c => by rw [wedge2_self, wedge2_swap a c, TensorProduct.zero_tmul,
      TensorProduct.neg_tmul]; abel)

@[simp] lemma J3_wedge (a b c : V) : J3 (wedge a b c) =
    wedge2 a b ⊗ₜ[ℝ] c + wedge2 b c ⊗ₜ[ℝ] a + wedge2 c a ⊗ₜ[ℝ] b := liftWedge_apply ..

/-- `m J = 3`. -/
lemma mul3_J3 (x : ⋀[ℝ]^3 V) : mul3 (J3 x) = (3 : ℝ) • x := by
  have h : mul3 ∘ₗ J3 = (3 : ℝ) • LinearMap.id := wedge_ext fun a b c => by
    rw [LinearMap.comp_apply, J3_wedge, map_add, map_add, mul3_tmul, mul3_tmul, mul3_tmul,
      wedge_rotate a b c, wedge_rotate b c a, wedge_rotate a b c, LinearMap.smul_apply,
      LinearMap.id_apply]
    module
  exact LinearMap.congr_fun h x

/-- The projection of `Λ²V ⊗ V` onto its alternating part,
`a ∧ b ⊗ c ↦ ⅓ (a ∧ b ⊗ c + b ∧ c ⊗ a + c ∧ a ⊗ b)`. -/
def alt : Module.End ℝ ((⋀[ℝ]^2 V) ⊗[ℝ] V) := (3⁻¹ : ℝ) • (J3 ∘ₗ mul3)

/-- The hook part of `Λ²V ⊗ V`: the kernel of `a ∧ b ⊗ c ↦ a ∧ b ∧ c`. -/
def hook : Submodule ℝ ((⋀[ℝ]^2 V) ⊗[ℝ] V) := LinearMap.ker mul3

lemma alt_sq : IsIdempotentElem alt := LinearMap.ext fun x => by
  rw [Module.End.mul_apply]
  simp only [alt, LinearMap.smul_apply, LinearMap.comp_apply, map_smul, mul3_J3]
  module

lemma range_one_sub_alt : LinearMap.range (1 - alt) = hook := by
  refine le_antisymm ?_ fun x hx => ⟨x, ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [hook, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, map_sub, alt,
      LinearMap.smul_apply, LinearMap.comp_apply, map_smul, mul3_J3, smul_smul]
    norm_num
  · rw [LinearMap.sub_apply, Module.End.one_apply, alt, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.mem_ker.1 hx, map_zero, smul_zero, sub_zero]

/-! ### Theorem 7.2 -/

/-- The symbol, `σ(a, b, c) = D_{a,b} ⊗ c` in the paper, as a linear map on `Λ²V ⊗ V`. -/
def B : (⋀[ℝ]^2 V) ⊗[ℝ] V →ₗ[ℝ] T := TensorProduct.map D2 LinearMap.id

@[simp] lemma B_tmul (a b c : V) : B (wedge2 a b ⊗ₜ[ℝ] c) = dd (a : Albert) b ⊗ₜ[ℝ] c := by
  rw [B, TensorProduct.map_tmul, D2_wedge2]; rfl

/-- The alternating part of the symbol. -/
def BLambda : (⋀[ℝ]^2 V) ⊗[ℝ] V →ₗ[ℝ] T := B ∘ₗ alt

/-- The hook part of the symbol. -/
def Bhook : (⋀[ℝ]^2 V) ⊗[ℝ] V →ₗ[ℝ] T := B ∘ₗ (1 - alt)

lemma B_J3 (x : ⋀[ℝ]^3 V) : B (J3 x) = ObL x := by
  have h : B ∘ₗ J3 = ObL := wedge_ext fun a b c => by
    rw [LinearMap.comp_apply, J3_wedge, map_add, map_add, B_tmul, B_tmul, B_tmul, ObL_wedge, Ob]
  exact LinearMap.congr_fun h x

lemma BLambda_eq : BLambda = (3⁻¹ : ℝ) • (ObL ∘ₗ mul3) := LinearMap.ext fun x => by
  rw [BLambda, LinearMap.comp_apply, alt, LinearMap.smul_apply, map_smul, LinearMap.comp_apply,
    B_J3]; rfl

/-- `σ^Λ(a, b, c) = ⅓ 𝒪(a, b, c)`. -/
theorem BLambda_tmul (a b c : V) : BLambda (wedge2 a b ⊗ₜ[ℝ] c) = (3⁻¹ : ℝ) • Ob a b c := by
  rw [BLambda_eq, LinearMap.smul_apply, LinearMap.comp_apply, mul3_tmul, ObL_wedge]

/-- `σ^hook(a, b, c) = D_{a,b} ⊗ c - ⅓ 𝒪(a, b, c)`. -/
theorem Bhook_tmul (a b c : V) : Bhook (wedge2 a b ⊗ₜ[ℝ] c) =
    dd (a : Albert) b ⊗ₜ[ℝ] c - (3⁻¹ : ℝ) • Ob a b c := by
  rw [← BLambda_tmul, BLambda, Bhook, LinearMap.comp_apply, LinearMap.sub_apply, map_sub,
    Module.End.one_apply, B_tmul]; rfl

theorem B_eq : B = Bhook + BLambda := by
  rw [Bhook, BLambda, LinearMap.comp_sub]
  exact (sub_add_cancel _ _).symm

/-- Theorem 7.2, alternating part: `im σ^Λ = im 𝒪 = 273 ⊕ 1053`. -/
theorem range_BLambda : LinearMap.range BLambda = LinearMap.range ObL ∧
    LinearMap.range BLambda = Ch273 ⊔ Ch1053 := by
  have h : LinearMap.range BLambda = LinearMap.range ObL := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [BLambda_eq]
      exact ⟨(3⁻¹ : ℝ) • mul3 x, by rw [map_smul]; rfl⟩
    · rintro _ ⟨x, rfl⟩
      refine ⟨J3 x, ?_⟩
      rw [BLambda_eq, LinearMap.smul_apply, LinearMap.comp_apply, mul3_J3, map_smul, smul_smul]
      norm_num
  exact ⟨h, by rw [h, range_ObL, ker_q]⟩

lemma hook_pair (a b c : V) : dd (a : Albert) b ⊗ₜ[ℝ] c + dd (c : Albert) b ⊗ₜ[ℝ] a ∈
    LinearMap.range Bhook := by
  refine ⟨wedge2 a b ⊗ₜ[ℝ] c + wedge2 c b ⊗ₜ[ℝ] a, ?_⟩
  have h : Ob c b a = -Ob a b c := by rw [← Ob_rotate a b c, Ob_swap c b a, neg_neg]
  rw [map_add, Bhook_tmul, Bhook_tmul, h]
  module

lemma three_add_crossN (t : T) : (3 : ℝ) • t + crossN t ∈ LinearMap.range Bhook := by
  induction t using TensorProduct.inductionOn with
  | tmul X d =>
    let e := unitBasis Oct.stdBasis
    have h : (3 : ℝ) • X ⊗ₜ[ℝ] d + crossN (X ⊗ₜ[ℝ] d) =
        ∑ i, (dd (act X (e i) : Albert) (traceless (e i)) ⊗ₜ[ℝ] d +
          dd (d : Albert) (traceless (e i)) ⊗ₜ[ℝ] act X (e i)) := by
      simp only [dd_traceless_right, coe_act, Finset.sum_add_distrib, ← crossN_tmul e,
        ← TensorProduct.sum_tmul, sum_dd_ev, TensorProduct.smul_tmul']
    rw [h]
    exact sum_mem fun i _ => hook_pair _ _ _
  | add x y hx hy =>
    have := add_mem hx hy
    rwa [show (3 : ℝ) • x + crossN x + ((3 : ℝ) • y + crossN y) =
      (3 : ℝ) • (x + y) + crossN (x + y) by rw [map_add]; module] at this

/-- Theorem 7.2, hook part: `im σ^hook = 26 ⊕ 273 ⊕ 1053`, which is all of `𝔣₄ ⊗ V`. -/
theorem range_Bhook : LinearMap.range Bhook = ⊤ := by
  have h : ∀ (r : ℝ) (t : T), 3 + r ≠ 0 → crossN t = r • t → t ∈ LinearMap.range Bhook :=
    fun r t hr h => by
      have h1 := three_add_crossN t
      rw [h, ← add_smul] at h1
      have h2 := Submodule.smul_mem _ (3 + r)⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hr, one_smul] at h2
  have hker : ∀ t ∈ LinearMap.ker q, crossN t = (2⁻¹ : ℝ) • cross t := fun t ht => by
    rw [crossN, LinearMap.smul_apply, LinearMap.add_apply, qq_apply_eq_zero ht, add_zero]
  refine eq_top_iff.2 fun t _ => ?_
  rw [← Pi_sum t]
  refine add_mem (add_mem ?_ ?_) ?_
  · have h1 := isProj_Pi26.map_mem t
    have h2 := isProj_Pi26.map_id _ h1
    rw [Pi26_eq, LinearMap.smul_apply, ← Pi26_eq] at h2
    refine h (3 / 2) _ (by norm_num) ?_
    rw [crossN, LinearMap.smul_apply, LinearMap.add_apply, mem_Ch26.1 h1]
    linear_combination (norm := module) (6 : ℝ) • h2
  · have h1 := isProj_Pi273.map_mem t
    refine h (-(3 / 2)) _ (by norm_num) ?_
    rw [hker _ (by rw [ker_q]; exact Submodule.mem_sup_left h1), mem_Ch273.1 h1]
    module
  · have h1 := isProj_Pi1053.map_mem t
    refine h (1 / 2) _ (by norm_num) ?_
    rw [hker _ (by rw [ker_q]; exact Submodule.mem_sup_right h1), mem_Ch1053.1 h1]
    module

/-- The image of the hook part of `Λ²V ⊗ V` under the symbol is all of `𝔣₄ ⊗ V`. -/
theorem map_hook : hook.map B = ⊤ := by
  rw [← range_one_sub_alt, ← LinearMap.range_comp]; exact range_Bhook

end

end WeightFourDatum
