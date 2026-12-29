/-
"The Triple Coincidence at c = 26", Proposition 5.2 (i): the parts that concern the action of `F₄`
on `J₀`.

* If a Euclidean space `E` with an action of `F₄` by isometries is isomorphic to `J₀` as a module,
  then it is isometric to it up to scale, so the image of `F₄` is conjugate to the standard one
  (`isometry_of_equiv`).
* The conjugates of the image of `F₄` in `O(J₀)` are the points of `O(J₀) / (F₄ × {±1})`
  (`conjugates_eq_iff`).
* The tangent representation `𝔰𝔬(J₀) / 𝔣₄` is irreducible of dimension `325 - 52 = 273`
  (`tangent_273`).

That every nontrivial continuous homomorphism from `F₄` to `O(26)` makes the space isomorphic to
`J₀` is proved in `Homomorphisms.lean` (`real_rep_unique`, `exists_isometry`).
-/
import TripleCoincidence.CubicInvariant
import AlbertPairChannels.Ledger

namespace TripleCoincidence

open AlbertPairChannels AlbertPairChannels.J
open Module (finrank)
open Representation (IntertwiningMap)
open LinearMap (adjoint)
open scoped RealInnerProductSpace TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Proposition 5.2** (i), the invariant metric: if a Euclidean space with an action of `F₄` by
isometries is isomorphic to `J₀` as a module, then there is an isometry that commutes with the
actions. So the image of `F₄` in `O(E)` is conjugate to the image in `O(J₀)`. -/
theorem isometry_of_equiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (π : F4 → E ≃ₗᵢ[ℝ] E) (e : V ≃ₗ[ℝ] E) (he : ∀ g x, e (F4.onV g x) = π g (e x)) :
    ∃ f : V ≃ₗᵢ[ℝ] E, ∃ c > (0 : ℝ), (∀ x, e x = c • f x) ∧
      ∀ g x, f (F4.onV g x) = π g (f x) := by
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => ⟪e x, e y⟫)
    (fun x y z => by rw [map_add, inner_add_left])
    (fun r x y => by rw [map_smul, real_inner_smul_left]; rfl)
    (fun x y z => by rw [map_add, inner_add_right])
    (fun r x y => by rw [map_smul, real_inner_smul_right]; rfl)
  obtain ⟨c, hc⟩ := bilinear_eq (B := B) fun g x y => by
    change ⟪e (F4.onV g x), e (F4.onV g y)⟫ = ⟪e x, e y⟫
    rw [he, he, LinearIsometryEquiv.inner_map_map]
  have hB : ∀ x y, ⟪e x, e y⟫ = c * ⟪x, y⟫ := fun x y => hc x y
  have hpos : 0 < c := by
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have h1 : 0 < ⟪e x, e x⟫ := real_inner_self_pos.2 (e.map_ne_zero_iff.2 hx)
    rw [hB] at h1
    exact pos_of_mul_pos_left h1 (real_inner_self_nonneg)
  have hs : 0 < √c := Real.sqrt_pos.2 hpos
  let u : ℝˣ := Units.mk0 _ (inv_ne_zero hs.ne')
  let f : V ≃ₗᵢ[ℝ] E := ⟨e.trans (LinearEquiv.smulOfUnit u), fun x => by
    change ‖(√c)⁻¹ • e x‖ = ‖x‖
    rw [@norm_eq_sqrt_real_inner E, @norm_eq_sqrt_real_inner V, real_inner_smul_left,
      real_inner_smul_right, hB]
    congr 1
    have h1 : (√c)⁻¹ * ((√c)⁻¹ * c) = 1 := by
      nth_rw 3 [← Real.mul_self_sqrt hpos.le]
      rw [← mul_assoc (√c)⁻¹ (√c), inv_mul_cancel₀ hs.ne', one_mul, inv_mul_cancel₀ hs.ne']
    rw [← mul_assoc, ← mul_assoc, mul_assoc (√c)⁻¹, h1, one_mul]⟩
  have hf : ∀ x, f x = (√c)⁻¹ • e x := fun x => rfl
  exact ⟨f, √c, hs, fun x => by rw [hf, smul_smul, mul_inv_cancel₀ hs.ne', one_smul],
    fun g x => by rw [hf, hf, he, map_smul]⟩

/-- The homomorphism `F₄ → O(J₀)`. -/
noncomputable def toO : F4 →* (V ≃ₗᵢ[ℝ] V) where
  toFun := F4.onV
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `F₄` acts faithfully on `J₀`. -/
theorem toO_injective : Function.Injective toO := fun g h H => F4.ext fun z => by
  rw [eq_tr_add z, F4.map_add, F4.map_add, F4.map_smul, F4.map_smul, F4.map_one, F4.map_one]
  exact congrArg (fun w : V => (tr z / 3) • (1 : J) + (w : J))
    (congrArg (fun q : V ≃ₗᵢ[ℝ] V => q (pi0 z)) H)

/-- **Proposition 5.2** (i): two elements of `O(J₀)` give the same conjugate of the image of `F₄`
if and only if they differ by an element of `F₄ × {±1}`. So the set of the conjugates is
`O(26) / (F₄ × {±1})`. -/
theorem conjugates_eq_iff (h k : V ≃ₗᵢ[ℝ] V) :
    toO.range.map (MulAut.conj h).toMonoidHom = toO.range.map (MulAut.conj k).toMonoidHom ↔
      ∃ g : F4, (∀ x, k x = h (F4.onV g x)) ∨ ∀ x, k x = -h (F4.onV g x) := by
  have ap : ∀ (h T : V ≃ₗᵢ[ℝ] V) x, MulAut.conj h T x = h (T (h⁻¹ x)) := fun _ _ _ => rfl
  have inv : ∀ (h : V ≃ₗᵢ[ℝ] V) x, h⁻¹ (h x) = x := fun h x => h.symm_apply_apply x
  constructor
  · intro H
    have h1 : ∀ g : F4, ∃ g' : F4, ∀ x, (h⁻¹ * k) (F4.onV g x) = F4.onV g' ((h⁻¹ * k) x) := by
      intro g
      have h2 : MulAut.conj k (toO g) ∈ toO.range.map (MulAut.conj h).toMonoidHom :=
        H ▸ ⟨toO g, ⟨g, rfl⟩, rfl⟩
      obtain ⟨_, ⟨g', rfl⟩, hg⟩ := h2
      refine ⟨g', fun x => ?_⟩
      have h3 : h (F4.onV g' (h⁻¹ (k x))) = k (F4.onV g (k⁻¹ (k x))) :=
        congrArg (fun T : V ≃ₗᵢ[ℝ] V => T (k x)) hg
      rw [inv] at h3
      change h⁻¹ (k _) = F4.onV g' (h⁻¹ (k x))
      rw [← h3, inv]
    obtain ⟨g, hg⟩ := normalizer_iff.1 h1
    have h4 : ∀ x, k x = h ((h⁻¹ * k) x) := fun x => (h.apply_symm_apply (k x)).symm
    refine ⟨g, hg.imp (fun h5 x => ?_) fun h5 x => ?_⟩
    · rw [h4, h5]
    · rw [h4, h5, map_neg]
  · rintro ⟨g, hg⟩
    have h1 : ∀ T : V ≃ₗᵢ[ℝ] V, MulAut.conj k (toO g⁻¹ * T * toO g) = MulAut.conj h T := by
      intro T
      refine LinearIsometryEquiv.ext fun x => ?_
      obtain ⟨y, rfl⟩ := k.surjective x
      rw [ap, ap, inv]
      change k (F4.onV g⁻¹ (T (F4.onV g y))) = _
      rcases hg with hg | hg
      · rw [hg, F4.onV_apply_inv, hg, inv]
      · rw [hg, F4.onV_apply_inv, hg, map_neg h⁻¹, inv, map_neg, map_neg]
    apply le_antisymm
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨toO (g⁻¹ * a * g), ⟨_, rfl⟩, by
        rw [map_mul toO, map_mul toO]; exact h1 _⟩
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨toO (g * a * g⁻¹), ⟨_, rfl⟩, ?_⟩
      change MulAut.conj h _ = MulAut.conj k _
      rw [← h1, ← map_mul, ← map_mul]
      congr 2
      group

/-! ### The tangent representation -/

/-- The Lie algebra `𝔰𝔬(J₀)` of the skew-symmetric maps. -/
noncomputable def soV : Submodule ℝ (Module.End ℝ V) where
  carrier := {T | ∀ x y, ⟪T x, y⟫ = -⟪x, T y⟫}
  zero_mem' x y := by simp
  add_mem' {S T} hS hT x y := by
    rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, hS, hT]; ring
  smul_mem' r T hT x y := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, hT]
    ring

lemma mem_soV {T : Module.End ℝ V} : T ∈ soV ↔ ∀ x y, ⟪T x, y⟫ = -⟪x, T y⟫ := Iff.rfl

/-- The derivations as skew-symmetric maps of `J₀`. -/
noncomputable def derSo : DerJ →ₗ[ℝ] soV where
  toFun D := ⟨derV D, fun x y => DerJ.inner_left D.2 (x : J) y⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma derSo_injective : Function.Injective derSo := fun D F h => by
  refine Subtype.ext (LinearMap.ext fun z => ?_)
  have h1 : ∀ D : DerJ, D.1 z = ((derSo D).1 (pi0 z) : J) := fun D => by
    conv_lhs => rw [eq_tr_add z, map_add, map_smul, DerJ.map_one D.2, smul_zero, zero_add]
    rfl
  rw [h1, h1, h]

/-- The action of `F₄` on `𝔰𝔬(J₀)`, `T ↦ g T g⁻¹`. -/
noncomputable def rhoSo : Representation ℝ F4 soV where
  toFun g :=
    { toFun := fun T => ⟨(F4.onV g).toLinearEquiv.toLinearMap ∘ₗ T.1 ∘ₗ
          (F4.onV g⁻¹).toLinearEquiv.toLinearMap, fun x y => by
        change ⟪F4.onV g (T.1 (F4.onV g⁻¹ x)), y⟫ = -⟪x, F4.onV g (T.1 (F4.onV g⁻¹ y))⟫
        have h : ∀ x y, ⟪F4.onV g x, y⟫ = ⟪x, F4.onV g⁻¹ y⟫ := fun x y =>
          F4.inner_map_left g (x : J) y
        rw [h, T.2, real_inner_comm, ← h, real_inner_comm]⟩
      map_add' := fun S T => Subtype.ext (LinearMap.ext fun x => map_add (F4.onV g) _ _)
      map_smul' := fun r T => Subtype.ext (LinearMap.ext fun x => map_smul (F4.onV g) r _) }
  map_one' := rfl
  map_mul' _ _ := rfl

lemma rhoSo_apply (g : F4) (T : soV) (x : V) :
    (rhoSo g T).1 x = F4.onV g (T.1 (F4.onV g⁻¹ x)) := rfl

lemma derSo_map (g : F4) (D : DerJ) : derSo (rhoD g D) = rhoSo g (derSo D) := rfl

lemma range_le (g : F4) :
    LinearMap.range derSo ≤ (LinearMap.range derSo).comap (rhoSo g) := by
  rintro _ ⟨D, rfl⟩
  exact ⟨rhoD g D, rfl⟩

/-- The action of `F₄` on the tangent space `𝔰𝔬(J₀) / 𝔣₄`. -/
noncomputable def rhoSoQ : Representation ℝ F4 (soV ⧸ LinearMap.range derSo) where
  toFun g := (LinearMap.range derSo).mapQ _ (rhoSo g) (range_le g)
  map_one' := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨A, rfl⟩ := (LinearMap.range derSo).mkQ_surjective x
    rfl
  map_mul' g h := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨A, rfl⟩ := (LinearMap.range derSo).mkQ_surjective x
    rfl

lemma inner_swap_tmul (θ : V ⊗[ℝ] V) (x y : V) : ⟪swapT θ, x ⊗ₜ[ℝ] y⟫ = ⟪θ, y ⊗ₜ[ℝ] x⟫ := by
  rw [inner_swapT, swapT_tmul]

lemma alt_eq {θ : V ⊗[ℝ] V} (h : swapT θ = -θ) : PiAlt θ = θ := by
  change (1 / 2 : ℝ) • (θ - swapT θ) = θ
  rw [h]; module

lemma swap_R3 {θ : V ⊗[ℝ] V} (h : θ ∈ (R 3).toSubmodule) : swapT θ = -θ := by
  have h1 : PiAlt θ - Pi52 θ = θ := mem_R.1 h
  have h2 : swapT (Pi52 θ) = -Pi52 θ := LinearMap.congr_fun s3 θ
  have h3 : swapT (PiAlt θ) = -PiAlt θ := by
    change swapT ((1 / 2 : ℝ) • (θ - swapT θ)) = -((1 / 2 : ℝ) • (θ - swapT θ))
    have h4 : swapT (swapT θ) = θ := LinearMap.congr_fun swapT_mul_self θ
    rw [map_smul, map_sub, h4]; module
  rw [← h1, map_sub, h2, h3]; abel

/-- An antisymmetric tensor as a skew-symmetric map. -/
noncomputable def toSo : (R 3).toSubmodule →ₗ[ℝ] soV where
  toFun θ := ⟨tensorHom V V θ.1, fun x y => by
    rw [inner_tensorHom, real_inner_comm _ x, inner_tensorHom, ← inner_swap_tmul θ.1 x y,
      swap_R3 θ.2, inner_neg_left, neg_neg]⟩
  map_add' θ η := Subtype.ext (map_add (tensorHom V V) _ _)
  map_smul' r θ := Subtype.ext (map_smul (tensorHom V V) r _)

lemma toSo_map (g : F4) (θ : (R 3).toSubmodule) : toSo (rhoR 3 g θ) = rhoSo g (toSo θ) := by
  refine Subtype.ext (LinearMap.ext fun x => ?_)
  rw [rhoSo_apply]
  have h := tensorHom_map rhoV rhoV_ortho g θ.1 (F4.onV g⁻¹ x)
  rw [rhoV_apply, F4.onV_apply_inv] at h
  exact h

lemma tensorHom_adjoint_brT (D : DerJ) : tensorHom V V (adjoint brT D) = (-3 : ℝ) • derV D :=
  LinearMap.ext fun x => ext_inner_right ℝ fun y => by
    rw [inner_tensorHom, inner_adjoint_brT, LinearMap.smul_apply, real_inner_smul_left]

lemma toSo_bijective :
    Function.Bijective ((LinearMap.range derSo).mkQ ∘ₗ toSo) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun θ h => ?_
    obtain ⟨D, hD⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
    have h1 : (θ : V ⊗[ℝ] V) = -(1 / 3 : ℝ) • adjoint brT D := by
      apply (tensorHom V V).injective
      rw [map_smul, tensorHom_adjoint_brT, smul_smul]
      norm_num
      exact (congrArg Subtype.val hD).symm
    have h2 : Pi52 (θ : V ⊗[ℝ] V) = θ := by
      rw [h1]
      change (1 / 9 : ℝ) • adjoint brT (brT (-(1 / 3 : ℝ) • adjoint brT D)) = _
      have h3 : brT (adjoint brT D) = (9 : ℝ) • D := LinearMap.congr_fun brT_adjoint D
      rw [map_smul, h3, map_smul, map_smul]; module
    have h4 : PiAlt (θ : V ⊗[ℝ] V) - Pi52 (θ : V ⊗[ℝ] V) = θ := mem_R.1 θ.2
    rw [h2, alt_eq (swap_R3 θ.2), sub_self] at h4
    exact Subtype.ext h4.symm
  · intro x
    obtain ⟨T, rfl⟩ := (LinearMap.range derSo).mkQ_surjective x
    set θ : V ⊗[ℝ] V := (tensorHom V V).symm T.1 with hθ
    have h1 : tensorHom V V θ = T.1 := (tensorHom V V).apply_symm_apply _
    have h2 : swapT θ = -θ := by
      refine (tensorHom V V).injective (LinearMap.ext fun x => ext_inner_right ℝ fun y => ?_)
      rw [inner_tensorHom, inner_swap_tmul, ← inner_tensorHom, h1, map_neg, h1, T.2,
        LinearMap.neg_apply, inner_neg_left, real_inner_comm]
    have h3 : Pr 3 θ ∈ (R 3).toSubmodule := mem_R.2 (by
      have := LinearMap.congr_fun (Pr_mul 3 3) θ
      rwa [ite_eq_left rfl] at this)
    refine ⟨⟨Pr 3 θ, h3⟩, (Submodule.Quotient.eq _).2 ⟨(1 / 3 : ℝ) • brT θ, Subtype.ext ?_⟩⟩
    change (1 / 3 : ℝ) • derV (brT θ) = tensorHom V V (PiAlt θ - Pi52 θ) - T.1
    have h5 : Pi52 θ = (1 / 9 : ℝ) • adjoint brT (brT θ) := rfl
    rw [alt_eq h2, map_sub, h1, h5, map_smul, tensorHom_adjoint_brT]
    module

/-- **Proposition 5.2** (i), the tangent representation: `𝔰𝔬(J₀) / 𝔣₄` is isomorphic as an
`F₄`-module to the constituent `R₂₇₃` of `J₀ ⊗ J₀`, which is irreducible, and its dimension is
`325 - 52 = 273`. -/
theorem tangent_273 :
    (∃ e : (R 3).toSubmodule ≃ₗ[ℝ] (soV ⧸ LinearMap.range derSo),
      ∀ g θ, e (rhoR 3 g θ) = rhoSoQ g (e θ)) ∧ (rhoR 3).IsIrreducible ∧
    finrank ℝ soV = 325 ∧ finrank ℝ (LinearMap.range derSo) = 52 ∧
    finrank ℝ (soV ⧸ LinearMap.range derSo) = 273 := by
  let e := LinearEquiv.ofBijective _ toSo_bijective
  have h1 : finrank ℝ (soV ⧸ LinearMap.range derSo) = 273 := by
    rw [← e.finrank_eq, finrank_R]; rfl
  have h2 : finrank ℝ (LinearMap.range derSo) = 52 := by
    rw [LinearMap.finrank_range_of_inj derSo_injective, finrank_DerJ]
  refine ⟨⟨e, fun g θ => ?_⟩, ledger_irreducible 3, ?_, h2, h1⟩
  · change (LinearMap.range derSo).mkQ (toSo (rhoR 3 g θ)) =
      (LinearMap.range derSo).mkQ (rhoSo g (toSo θ))
    rw [toSo_map]
  · have := (LinearMap.range derSo).finrank_quotient_add_finrank
    rw [h1, h2] at this; exact this.symm

end TripleCoincidence
