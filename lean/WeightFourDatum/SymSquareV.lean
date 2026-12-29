/-
"The Weight-Four Datum", Lemma 4.1: the decomposition `Sym²V = 1 ⊕ 26 ⊕ 324`.

The symmetric tensors in `V ⊗ V` are the sum of the line of `t₀ = ∑ vᵢ ⊗ vᵢ`, of the image of `V`
under `c ↦ ∑ vᵢ ⊗ (vᵢ * c)`, and of the space `S324` of the symmetric tensors that are killed by the
form `⟨a, b⟩` and by the product `a * b` (`sym_decomp`). The dimension of `S324` is 324
(`finrank_S324`), it is invariant under `F₄`, and the Casimir operator is `26` on it
(`casimir_S324`). That `S324` is irreducible is proved in the library `AlbertModules`.
-/
import WeightFourDatum.EquivariantMaps
import Mathlib.LinearAlgebra.Trace

namespace WeightFourDatum

noncomputable section

open Albert
open LinearMap (trace)
open Module (finrank)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The exchange of the two factors of `V ⊗ V`. -/
def swapV : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V := (TensorProduct.comm ℝ V V).toLinearMap

@[simp] lemma swapV_tmul (a b : V) : swapV (a ⊗ₜ[ℝ] b) = b ⊗ₜ[ℝ] a := rfl

/-- The form `⟨a, b⟩` as a linear map on `V ⊗ V`. -/
def formV : V ⊗[ℝ] V →ₗ[ℝ] ℝ := TensorProduct.lift (innerₗ V)

@[simp] lemma formV_tmul (a b : V) : formV (a ⊗ₜ[ℝ] b) = inner ℝ a b := rfl

/-- The product `a * b` as a linear map on `V ⊗ V`. -/
def mulV : V ⊗[ℝ] V →ₗ[ℝ] V := TensorProduct.lift starV

@[simp] lemma mulV_tmul (a b : V) : mulV (a ⊗ₜ[ℝ] b) = starV a b := rfl

/-- The invariant tensor `t₀ = ∑ vᵢ ⊗ vᵢ`. -/
def tens0 : V ⊗[ℝ] V := ∑ i, stdOrthonormalBasis ℝ V i ⊗ₜ[ℝ] stdOrthonormalBasis ℝ V i

/-- The map `c ↦ ∑ vᵢ ⊗ (vᵢ * c)` from `V` to `V ⊗ V`. -/
def tens26 : V →ₗ[ℝ] V ⊗[ℝ] V :=
  ∑ i, TensorProduct.mk ℝ V V (stdOrthonormalBasis ℝ V i) ∘ₗ starV (stdOrthonormalBasis ℝ V i)

lemma tens26_apply (c : V) : tens26 c =
    ∑ i, stdOrthonormalBasis ℝ V i ⊗ₜ[ℝ] starV (stdOrthonormalBasis ℝ V i) c := by
  rw [tens26, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.comp_apply, TensorProduct.mk_apply]

/-- The summand of dimension 324 of `Sym²V`: the symmetric tensors that are killed by `⟨a, b⟩` and
by `a * b`. -/
def S324 : Submodule ℝ (V ⊗[ℝ] V) :=
  LinearMap.ker (swapV - LinearMap.id) ⊓ LinearMap.ker formV ⊓ LinearMap.ker mulV

lemma mem_S324 {x : V ⊗[ℝ] V} : x ∈ S324 ↔ swapV x = x ∧ formV x = 0 ∧ mulV x = 0 := by
  rw [S324, Submodule.mem_inf, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
    LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, and_assoc]

lemma formV_swapV (x : V ⊗[ℝ] V) : formV (swapV x) = formV x := by
  have h : formV ∘ₗ swapV = formV := TensorProduct.ext' fun a b => by
    rw [LinearMap.comp_apply, swapV_tmul, formV_tmul, formV_tmul, real_inner_comm]
  exact LinearMap.congr_fun h x

lemma mulV_swapV (x : V ⊗[ℝ] V) : mulV (swapV x) = mulV x := by
  have h : mulV ∘ₗ swapV = mulV := TensorProduct.ext' fun a b => by
    rw [LinearMap.comp_apply, swapV_tmul, mulV_tmul, mulV_tmul, starV_comm]
  exact LinearMap.congr_fun h x

lemma swapV_swapV (x : V ⊗[ℝ] V) : swapV (swapV x) = x := by
  have h : swapV ∘ₗ swapV = LinearMap.id := TensorProduct.ext' fun a b => rfl
  exact LinearMap.congr_fun h x

lemma tens0_props : swapV tens0 = tens0 ∧ formV tens0 = 26 ∧ mulV tens0 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [tens0, map_sum]; rfl
  · rw [tens0, map_sum]
    simp only [formV_tmul, real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one, one_pow,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, finrank_V]
    norm_num
  · rw [tens0, map_sum]
    exact sum_starV _

lemma tens26_props (c : V) : swapV (tens26 c) = tens26 c ∧ formV (tens26 c) = 0 ∧
    mulV (tens26 c) = (7 / 3 : ℝ) • c := by
  rw [tens26_apply]
  refine ⟨?_, ?_, ?_⟩
  · have h := sum_adj (stdOrthonormalBasis ℝ V) (TensorProduct.mk ℝ V V) (F := starV c)
      (G := starV c) fun x y => starV_symm _ _ _
    simp only [TensorProduct.mk_apply] at h
    simp only [map_sum, swapV_tmul, starV_comm _ c]
    exact h.symm
  · rw [map_sum]
    have h : ∀ i, formV (stdOrthonormalBasis ℝ V i ⊗ₜ[ℝ] starV (stdOrthonormalBasis ℝ V i) c) =
        inner ℝ (starV (stdOrthonormalBasis ℝ V i) (stdOrthonormalBasis ℝ V i)) c := fun i => by
      rw [formV_tmul, starV_symm]
    rw [Finset.sum_congr rfl fun i _ => h i, ← sum_inner, sum_starV, inner_zero_left]
  · rw [map_sum]
    exact sum_starV_starV _ c

/-- The projection onto `S324`. -/
def P324 : Module.End ℝ (V ⊗[ℝ] V) := (2⁻¹ : ℝ) • (LinearMap.id + swapV) -
  (26⁻¹ : ℝ) • (LinearMap.toSpanSingleton ℝ (V ⊗[ℝ] V) tens0 ∘ₗ formV) -
    (3 / 7 : ℝ) • (tens26 ∘ₗ mulV)

lemma P324_apply (x : V ⊗[ℝ] V) : P324 x = (2⁻¹ : ℝ) • (x + swapV x) -
    (26⁻¹ * formV x : ℝ) • tens0 - (3 / 7 : ℝ) • tens26 (mulV x) := by
  rw [mul_smul]; rfl

lemma isProj_P324 : LinearMap.IsProj S324 P324 where
  map_mem x := by
    obtain ⟨h1, h2, h3⟩ := tens0_props
    obtain ⟨h4, h5, h6⟩ := tens26_props (mulV x)
    rw [mem_S324, P324_apply]
    simp only [map_sub, map_smul, map_add, swapV_swapV, formV_swapV, mulV_swapV, h1, h2, h3, h4, h5,
      h6, smul_eq_mul]
    refine ⟨by module, by ring, by module⟩
  map_id x hx := by
    obtain ⟨h1, h2, h3⟩ := mem_S324.1 hx
    rw [P324_apply, h1, h2, h3, map_zero]; module

/-- `Sym²V = 1 ⊕ 26 ⊕ 324`: a symmetric tensor is a multiple of `t₀`, plus `∑ vᵢ ⊗ (vᵢ * c)` for a
`c` in `V`, plus an element of `S324`. -/
theorem sym_decomp {x : V ⊗[ℝ] V} (hx : swapV x = x) : ∃ u ∈ S324,
    x = (26⁻¹ * formV x : ℝ) • tens0 + tens26 ((3 / 7 : ℝ) • mulV x) + u :=
  ⟨P324 x, isProj_P324.map_mem x, by rw [P324_apply, hx, map_smul]; module⟩

/-- `dim S324 = 324`. -/
theorem finrank_S324 : finrank ℝ S324 = 324 := by
  have h1 : trace ℝ (V ⊗[ℝ] V) swapV = 26 := by
    let v := stdOrthonormalBasis ℝ V
    rw [LinearMap.trace_eq_sum_inner _ (v.tensorProduct v), Fintype.sum_prod_type]
    have h2 : ∀ i j, (inner ℝ ((v.tensorProduct v) (i, j)) (swapV ((v.tensorProduct v) (i, j))) :
        ℝ) = if i = j then 1 else 0 := fun i j => by
      rw [OrthonormalBasis.tensorProduct_apply, swapV_tmul, TensorProduct.inner_tmul,
        v.inner_eq_ite, v.inner_eq_ite]
      by_cases h : i = j
      · simp [h]
      · simp [h]
    simp only [h2, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, finrank_V]
    norm_num
  have h2 : trace ℝ (V ⊗[ℝ] V) (LinearMap.toSpanSingleton ℝ (V ⊗[ℝ] V) tens0 ∘ₗ formV) = 26 := by
    rw [LinearMap.trace_comp_comm', show formV ∘ₗ LinearMap.toSpanSingleton ℝ (V ⊗[ℝ] V) tens0 =
      (26 : ℝ) • LinearMap.id from LinearMap.ext fun r => by
        rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_smul, tens0_props.2.1,
          LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, smul_eq_mul, mul_comm],
      map_smul, LinearMap.trace_id]
    simp
  have h3 : trace ℝ (V ⊗[ℝ] V) (tens26 ∘ₗ mulV) = 26 * (7 / 3) := by
    rw [LinearMap.trace_comp_comm', show mulV ∘ₗ tens26 = (7 / 3 : ℝ) • LinearMap.id from
      LinearMap.ext fun c => (tens26_props c).2.2, map_smul, LinearMap.trace_id, finrank_V]
    norm_num
  have h4 : trace ℝ (V ⊗[ℝ] V) P324 = 324 := by
    rw [P324, map_sub, map_sub, map_smul, map_smul, map_smul, map_add, LinearMap.trace_id, h1, h2,
      h3, Module.finrank_tensorProduct, finrank_V]
    norm_num
  rw [isProj_P324.trace] at h4
  exact_mod_cast h4

/-! ### The action of `𝔣₄` and `F₄` -/

/-- The action of `𝔣₄` on `V ⊗ V`. -/
def lie2 (Z : f4) : Module.End ℝ (V ⊗[ℝ] V) :=
  TensorProduct.map (actV Z) LinearMap.id + TensorProduct.map LinearMap.id (actV Z)

@[simp] lemma lie2_tmul (Z : f4) (a b : V) :
    lie2 Z (a ⊗ₜ[ℝ] b) = act Z a ⊗ₜ[ℝ] b + a ⊗ₜ[ℝ] act Z b := rfl

/-- The representation of `F₄` on `V ⊗ V`. -/
def onVV : Representation ℝ F4 (V ⊗[ℝ] V) := F4.onV.tprod F4.onV

@[simp] lemma onVV_tmul (g : F4) (a b : V) :
    onVV g (a ⊗ₜ[ℝ] b) = F4.onV g a ⊗ₜ[ℝ] F4.onV g b := rfl

/-- `S324` is invariant under `F₄`. -/
theorem onVV_S324 (g : F4) {x : V ⊗[ℝ] V} (hx : x ∈ S324) : onVV g x ∈ S324 := by
  have h1 : swapV ∘ₗ onVV g = onVV g ∘ₗ swapV := TensorProduct.ext' fun a b => rfl
  have h2 : formV ∘ₗ onVV g = formV := TensorProduct.ext' fun a b => by
    rw [LinearMap.comp_apply, onVV_tmul, formV_tmul, formV_tmul]
    exact F4.inner_map g a b
  have h3 : mulV ∘ₗ onVV g = F4.onV g ∘ₗ mulV := TensorProduct.ext' fun a b => by
    rw [LinearMap.comp_apply, onVV_tmul, mulV_tmul, LinearMap.comp_apply, mulV_tmul, onV_starV]
  obtain ⟨e1, e2, e3⟩ := mem_S324.1 hx
  refine mem_S324.2 ⟨?_, ?_, ?_⟩
  · rw [← LinearMap.comp_apply, h1, LinearMap.comp_apply, e1]
  · rw [← LinearMap.comp_apply, h2, e2]
  · rw [← LinearMap.comp_apply, h3, LinearMap.comp_apply, e3, map_zero]

/-- `S324` is invariant under `𝔣₄`, and the Casimir operator `C₂ = -∑_C T_C T_C` is `26` on it. -/
theorem casimir_S324 {κ : Type*} [Fintype κ] (t : OrthonormalBasis κ ℝ f4) :
    (∀ Z, ∀ x ∈ S324, lie2 Z x ∈ S324) ∧
      ∀ x ∈ S324, (-∑ c, lie2 (t c) * lie2 (t c)) x = (26 : ℝ) • x := by
  have hinv : ∀ Z, ∀ x ∈ S324, lie2 Z x ∈ S324 := fun Z x hx => by
    have h1 : swapV ∘ₗ lie2 Z = lie2 Z ∘ₗ swapV := TensorProduct.ext' fun a b => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, lie2_tmul, map_add, swapV_tmul, swapV_tmul,
        swapV_tmul, lie2_tmul, add_comm]
    have h2 : formV ∘ₗ lie2 Z = 0 := TensorProduct.ext' fun a b => by
      rw [LinearMap.comp_apply, lie2_tmul, map_add, formV_tmul, formV_tmul]
      have h := ev_skew Z (a : Albert) b
      change (inner ℝ (ev Z (a : Albert)) (b : Albert) : ℝ) + inner ℝ (a : Albert) (ev Z b) = 0
      rw [h, neg_add_cancel]
    have h3 : mulV ∘ₗ lie2 Z = actV Z ∘ₗ mulV := TensorProduct.ext' fun a b => by
      rw [LinearMap.comp_apply, lie2_tmul, map_add, mulV_tmul, mulV_tmul, LinearMap.comp_apply,
        mulV_tmul, actV_apply, act_starV]
    obtain ⟨e1, e2, e3⟩ := mem_S324.1 hx
    refine mem_S324.2 ⟨?_, ?_, ?_⟩
    · rw [← LinearMap.comp_apply, h1, LinearMap.comp_apply, e1]
    · rw [← LinearMap.comp_apply, h2, LinearMap.zero_apply]
    · rw [← LinearMap.comp_apply, h3, LinearMap.comp_apply, e3, map_zero]
  refine ⟨hinv, fun x hx => ?_⟩
  -- the sum `K = ∑ T_C ⊗ T_C`, for which `C₂ = 24 - 2 K`
  let K : Module.End ℝ (V ⊗[ℝ] V) := ∑ c, TensorProduct.map (actV (t c)) (actV (t c))
  have hK : ∀ y, (-∑ c, lie2 (t c) * lie2 (t c)) y = (24 : ℝ) • y - (2 : ℝ) • K y := fun y => by
    have h : -∑ c, lie2 (t c) * lie2 (t c) = (24 : ℝ) • LinearMap.id - (2 : ℝ) • K :=
      TensorProduct.ext' fun a b => by
        have h1 : ∀ c, (lie2 (t c) * lie2 (t c)) (a ⊗ₜ[ℝ] b) =
            act (t c) (act (t c) a : V) ⊗ₜ[ℝ] b + (2 : ℝ) • (act (t c) a ⊗ₜ[ℝ] act (t c) b) +
              a ⊗ₜ[ℝ] act (t c) (act (t c) b : V) := fun c => by
          rw [Module.End.mul_apply, lie2_tmul, map_add, lie2_tmul, lie2_tmul]; module
        have h2 : K (a ⊗ₜ[ℝ] b) = ∑ c, act (t c) a ⊗ₜ[ℝ] act (t c) b := by
          rw [LinearMap.sum_apply]; rfl
        rw [LinearMap.neg_apply, LinearMap.sum_apply, Finset.sum_congr rfl fun c _ => h1 c,
          Finset.sum_add_distrib, Finset.sum_add_distrib, ← TensorProduct.sum_tmul,
          ← TensorProduct.tmul_sum, sum_act_act', sum_act_act', ← Finset.smul_sum, ← h2,
          TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', LinearMap.sub_apply,
          LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply]
        module
    exact LinearMap.congr_fun h y
  -- `P K = -P` on `V ⊗ V`
  have hP : ∀ y, P324 (K y) = -P324 y := fun y => by
    have h : P324 ∘ₗ K = -P324 := TensorProduct.ext' fun a b => by
      let β : V →ₗ[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V := (TensorProduct.mk ℝ V V).compr₂ P324
      have h0 : ∀ y, P324 (swapV y) = P324 y := fun y => by
        rw [P324_apply, P324_apply, swapV_swapV, formV_swapV, mulV_swapV, add_comm]
      have h1 : P324 tens0 = 0 := by
        rw [P324_apply, tens0_props.1, tens0_props.2.1, tens0_props.2.2, map_zero]
        module
      have h2 : ∀ c, P324 (tens26 c) = 0 := fun c => by
        rw [P324_apply, (tens26_props c).1, (tens26_props c).2.1, (tens26_props c).2.2, map_smul]
        module
      have h3 := sum_sym (stdOrthonormalBasis ℝ V) t β
        (fun a b => (h0 (b ⊗ₜ[ℝ] a)).symm ▸ rfl)
        (by rw [← h1, tens0, map_sum]; rfl)
        (fun c => by rw [← h2 c, tens26_apply, map_sum]; rfl) a b
      rw [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
      exact h3
    exact LinearMap.congr_fun h y
  have h1 : K x ∈ S324 := by
    have h2 : (-∑ c, lie2 (t c) * lie2 (t c)) x ∈ S324 := by
      rw [LinearMap.neg_apply, LinearMap.sum_apply]
      exact S324.neg_mem (S324.sum_mem fun c _ => hinv _ _ (hinv _ _ hx))
    rw [hK] at h2
    have h3 := S324.smul_mem (2⁻¹ : ℝ) (S324.sub_mem (S324.smul_mem (24 : ℝ) hx) h2)
    rwa [sub_sub_cancel, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h3
  have h2 := hP x
  rw [isProj_P324.map_id _ h1, isProj_P324.map_id _ hx] at h2
  rw [hK, h2]
  module

end

end WeightFourDatum
