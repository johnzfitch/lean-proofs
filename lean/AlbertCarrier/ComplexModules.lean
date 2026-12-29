/-
"The Albert-Griess Carrier", Section 2, over the complex numbers.

The paper's modules are complex. `V`, `𝔣₄` and the `273` are real forms here, and the complex module
is `ℂ ⊗ M` (`cRep`). An equivariant `ℂ`-linear map `ℂ ⊗ M → ℂ ⊗ N` is `f₁ + i f₂` on `M` with
equivariant real maps `f₁, f₂ : M → N` (`exists_parts`). This carries (10) over to `ℂ`
(`hom_complex`).

`irreducible_cRep`: if `M` is irreducible and every equivariant endomorphism of `M` is a real
scalar, then `ℂ ⊗ M` is irreducible. For an invariant subspace `S` of `ℂ ⊗ M` that is not zero, the
real parts of its vectors fill `M`. If `S` contained no vector `1 ⊗ m`, `m ≠ 0`, then `S` would be
the graph `{1 ⊗ m + i ⊗ J m}` of an equivariant `J`, so `J = r` and `(1 + r i) ⊗ m` would lie in
`S`, and with it `1 ⊗ m`. This gives the irreducibility of the complex modules `26`, `52`, `273` and
`1053` in (7), (8) and (11) (`irreducible_complex`).
-/
import AlbertCarrier.Hom273
import WeightFourDatum.SchurForm
import WeightFourDatum.Irreducible
import Mathlib.LinearAlgebra.Complex.Module

namespace AlbertCarrier

noncomputable section

open WeightFourDatum WeightFourDatum.Albert Representation
open Module (finrank)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The complex module `ℂ ⊗ M` -/

section General

variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {ρ : Representation ℝ F4 M} {σ : Representation ℝ F4 N}

/-- The complex representation of `F₄` on `ℂ ⊗ M`. -/
def cRep (ρ : Representation ℝ F4 M) : Representation ℂ F4 (ℂ ⊗[ℝ] M) where
  toFun g := (ρ g).baseChange ℂ
  map_one' := by rw [map_one, LinearMap.baseChange_one]
  map_mul' g h := by rw [map_mul, LinearMap.baseChange_mul]

@[simp] lemma cRep_tmul (g : F4) (z : ℂ) (x : M) : cRep ρ g (z ⊗ₜ[ℝ] x) = z ⊗ₜ[ℝ] ρ g x := rfl

/-- The real part of a vector of `ℂ ⊗ M`. -/
def reP : ℂ ⊗[ℝ] M →ₗ[ℝ] M := (TensorProduct.lid ℝ M).toLinearMap ∘ₗ Complex.reLm.rTensor M

/-- The imaginary part of a vector of `ℂ ⊗ M`. -/
def imP : ℂ ⊗[ℝ] M →ₗ[ℝ] M := (TensorProduct.lid ℝ M).toLinearMap ∘ₗ Complex.imLm.rTensor M

@[simp] lemma reP_tmul (z : ℂ) (x : M) : reP (z ⊗ₜ[ℝ] x) = z.re • x := rfl
@[simp] lemma imP_tmul (z : ℂ) (x : M) : imP (z ⊗ₜ[ℝ] x) = z.im • x := rfl

lemma eq_reP_imP (t : ℂ ⊗[ℝ] M) : t = 1 ⊗ₜ[ℝ] reP t + Complex.I ⊗ₜ[ℝ] imP t := by
  induction t using TensorProduct.inductionOn with
  | tmul z m =>
    rw [reP_tmul, imP_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
    congr 1
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  | add s t hs ht =>
    rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
    linear_combination (norm := abel) hs + ht

lemma reP_cRep (g : F4) (t : ℂ ⊗[ℝ] M) : reP (cRep ρ g t) = ρ g (reP t) := by
  induction t using TensorProduct.inductionOn with
  | tmul z m => rw [cRep_tmul, reP_tmul, reP_tmul, map_smul]
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]

lemma imP_cRep (g : F4) (t : ℂ ⊗[ℝ] M) : imP (cRep ρ g t) = ρ g (imP t) := by
  induction t using TensorProduct.inductionOn with
  | tmul z m => rw [cRep_tmul, imP_tmul, imP_tmul, map_smul]
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]

lemma smul_one_tmul (z : ℂ) (m : M) : z • ((1 : ℂ) ⊗ₜ[ℝ] m) = z ⊗ₜ[ℝ] m := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- An equivariant map of the complex modules is `f₁ + i f₂` with equivariant real maps. -/
theorem exists_parts (F : (cRep ρ).IntertwiningMap (cRep σ)) :
    ∃ f₁ f₂ : ρ.IntertwiningMap σ, ∀ (z : ℂ) (m : M),
      F (z ⊗ₜ[ℝ] m) = z ⊗ₜ[ℝ] f₁ m + (z * Complex.I) ⊗ₜ[ℝ] f₂ m := by
  let i : M →ₗ[ℝ] ℂ ⊗[ℝ] N := F.toLinearMap.restrictScalars ℝ ∘ₗ TensorProduct.mk ℝ ℂ M 1
  have hi : ∀ g m, i (ρ g m) = cRep σ g (i m) := fun g m => F.isIntertwining _ _ g (1 ⊗ₜ[ℝ] m)
  refine ⟨⟨reP ∘ₗ i, fun g => LinearMap.ext fun m => ?_⟩,
    ⟨imP ∘ₗ i, fun g => LinearMap.ext fun m => ?_⟩, fun z m => ?_⟩
  · exact (congrArg reP (hi g m)).trans (reP_cRep g _)
  · exact (congrArg imP (hi g m)).trans (imP_cRep g _)
  · have h1 : F (1 ⊗ₜ[ℝ] m) = 1 ⊗ₜ[ℝ] reP (i m) + Complex.I ⊗ₜ[ℝ] imP (i m) := eq_reP_imP (i m)
    rw [← smul_one_tmul z m, map_smul, h1, smul_add, smul_one_tmul, TensorProduct.smul_tmul',
      smul_eq_mul]
    rfl

/-- If every equivariant real map `M → N` is zero, then so is every equivariant complex map. -/
theorem cHom_eq_zero (h : ∀ f : ρ.IntertwiningMap σ, f = 0)
    (F : (cRep ρ).IntertwiningMap (cRep σ)) : F = 0 := by
  obtain ⟨f₁, f₂, hF⟩ := exists_parts F
  refine IntertwiningMap.ext (LinearMap.ext fun t => ?_)
  change F t = 0
  induction t using TensorProduct.inductionOn with
  | tmul z m =>
    rw [hF, h f₁, h f₂]
    change z ⊗ₜ[ℝ] (0 : N) + (z * Complex.I) ⊗ₜ[ℝ] (0 : N) = 0
    rw [TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
  | add s t hs ht => rw [map_add, hs, ht, add_zero]

/-- The complex extension of an equivariant real map. -/
def cMap (f : ρ.IntertwiningMap σ) : (cRep ρ).IntertwiningMap (cRep σ) where
  toLinearMap := f.toLinearMap.baseChange ℂ
  isIntertwining' g := by
    refine TensorProduct.AlgebraTensorModule.ext fun z m => ?_
    change z ⊗ₜ[ℝ] f (ρ g m) = z ⊗ₜ[ℝ] σ g (f m)
    rw [f.isIntertwining]

@[simp] lemma cMap_tmul (f : ρ.IntertwiningMap σ) (z : ℂ) (m : M) :
    cMap f (z ⊗ₜ[ℝ] m) = z ⊗ₜ[ℝ] f m := rfl

/-- If the equivariant real maps `M → N` are the real multiples of `φ`, then the equivariant complex
maps are the complex multiples of the extension of `φ`. -/
theorem cHom_eq_smul {φ : ρ.IntertwiningMap σ} (h : ∀ f : ρ.IntertwiningMap σ, ∃ r : ℝ, f = r • φ)
    (F : (cRep ρ).IntertwiningMap (cRep σ)) : ∃ z : ℂ, F = z • cMap φ := by
  obtain ⟨f₁, f₂, hF⟩ := exists_parts F
  obtain ⟨r, rfl⟩ := h f₁
  obtain ⟨s, rfl⟩ := h f₂
  refine ⟨r + s * Complex.I, IntertwiningMap.ext (LinearMap.ext fun t => ?_)⟩
  change F t = ((r : ℂ) + s * Complex.I) • cMap φ t
  induction t using TensorProduct.inductionOn with
  | tmul z m =>
    rw [hF, cMap_tmul]
    change z ⊗ₜ[ℝ] (r • φ m) + (z * Complex.I) ⊗ₜ[ℝ] (s • φ m) = _
    rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul', ← TensorProduct.add_tmul, TensorProduct.smul_tmul']
    congr 1
    rw [Complex.real_smul, Complex.real_smul, smul_eq_mul]
    ring
  | add s t hs ht => rw [map_add, map_add, hs, ht, smul_add]

lemma cMap_ne_zero {φ : ρ.IntertwiningMap σ} (h : φ ≠ 0) : cMap φ ≠ 0 := fun h0 => h <| by
  refine IntertwiningMap.ext (LinearMap.ext fun m => ?_)
  have h1 : cMap φ (1 ⊗ₜ[ℝ] m) = 0 := DFunLike.congr_fun h0 _
  have h2 := congrArg reP h1
  rwa [cMap_tmul, reP_tmul, Complex.one_re, one_smul, map_zero] at h2

/-- If `M` is irreducible and all its equivariant endomorphisms are real scalars, then the complex
module `ℂ ⊗ M` is irreducible. -/
theorem irreducible_cRep (h1 : ρ.IsIrreducible)
    (h2 : ∀ f : ρ.IntertwiningMap ρ, ∃ r : ℝ, ∀ x, f x = r • x) : (cRep ρ).IsIrreducible := by
  have hbt : ∀ W : Submodule ℝ M, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤ := fun W hW =>
    (h1.eq_bot_or_eq_top ⟨W, hW⟩).imp (congrArg Subrepresentation.toSubmodule)
      (congrArg Subrepresentation.toSubmodule)
  have hne : ∃ m : M, m ≠ 0 := by
    by_contra h
    have h0 : ∀ m : M, m = 0 := by simpa using h
    exact (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤) <| Subrepresentation.toSubmodule_injective <|
      le_antisymm bot_le fun x _ => (Submodule.mem_bot ℝ).2 (h0 x)
  obtain ⟨m0, hm0⟩ := hne
  have key : ∀ S : Submodule ℂ (ℂ ⊗[ℝ] M), (∀ g, ∀ t ∈ S, cRep ρ g t ∈ S) → S = ⊥ ∨ S = ⊤ := by
    intro S hS
    refine or_iff_not_imp_left.2 fun hS0 => ?_
    -- the vectors `m` with `1 ⊗ m ∈ S`
    let K : Submodule ℝ M := (S.restrictScalars ℝ).comap (TensorProduct.mk ℝ ℂ M 1)
    have hK : ∀ m, m ∈ K ↔ (1 : ℂ) ⊗ₜ[ℝ] m ∈ S := fun m => Iff.rfl
    rcases hbt K fun g m hm => hS g _ hm with hK0 | hK1
    swap
    · refine eq_top_iff.2 fun t _ => ?_
      rw [eq_reP_imP t, ← smul_one_tmul Complex.I]
      have h : ∀ m, (1 : ℂ) ⊗ₜ[ℝ] m ∈ S := fun m => (hK m).1 (by rw [hK1]; trivial)
      exact add_mem (h _) (S.smul_mem _ (h _))
    exfalso
    have hK0' : ∀ m, (1 : ℂ) ⊗ₜ[ℝ] m ∈ S → m = 0 := fun m hm => by
      have h := (hK m).2 hm
      rwa [hK0, Submodule.mem_bot] at h
    -- the real part is injective on `S` and onto
    have hinj : ∀ t ∈ S, reP t = 0 → t = 0 := fun t ht h => by
      have h3 := eq_reP_imP t
      rw [h, TensorProduct.tmul_zero, zero_add] at h3
      have h4 : (1 : ℂ) ⊗ₜ[ℝ] imP t ∈ S := by
        have h5 := S.smul_mem (-Complex.I) ht
        rwa [h3, TensorProduct.smul_tmul', smul_eq_mul, neg_mul, Complex.I_mul_I, neg_neg] at h5
      rw [h3, hK0' _ h4, TensorProduct.tmul_zero]
    have hR : (S.restrictScalars ℝ).map reP = ⊤ := by
      refine (hbt _ ?_).resolve_left fun h => hS0 ?_
      · rintro g _ ⟨t, ht, rfl⟩
        exact ⟨cRep ρ g t, hS g t ht, reP_cRep g t⟩
      · refine (Submodule.eq_bot_iff _).2 fun t ht => hinj t ht ?_
        have h3 : reP t ∈ (S.restrictScalars ℝ).map reP := ⟨t, ht, rfl⟩
        rwa [h, Submodule.mem_bot] at h3
    let e : S.restrictScalars ℝ ≃ₗ[ℝ] M := LinearEquiv.ofBijective
      (reP ∘ₗ (S.restrictScalars ℝ).subtype) ⟨(injective_iff_map_eq_zero _).2 fun t ht =>
        Subtype.ext (hinj t t.2 ht), fun m => by
          obtain ⟨t, ht, htm⟩ := hR.ge (Submodule.mem_top (x := m))
          exact ⟨⟨t, ht⟩, htm⟩⟩
    have he : ∀ m, reP (e.symm m : ℂ ⊗[ℝ] M) = m := fun m => e.apply_symm_apply m
    -- `S` is the graph of `J`
    let J : ρ.IntertwiningMap ρ :=
      { toLinearMap := imP ∘ₗ (S.restrictScalars ℝ).subtype ∘ₗ e.symm.toLinearMap
        isIntertwining' := fun g => LinearMap.ext fun m => by
          change imP (e.symm (ρ g m) : ℂ ⊗[ℝ] M) = ρ g (imP (e.symm m : ℂ ⊗[ℝ] M))
          rw [← imP_cRep]
          refine congrArg imP (sub_eq_zero.1 (hinj _
            (sub_mem (e.symm (ρ g m)).2 (hS g _ (e.symm m).2)) ?_))
          rw [map_sub, reP_cRep, he, he, sub_self] }
    obtain ⟨r, hr⟩ := h2 J
    have h3 : (1 + r * Complex.I) ⊗ₜ[ℝ] m0 ∈ S := by
      have h4 := eq_reP_imP (e.symm m0 : ℂ ⊗[ℝ] M)
      have h5 : imP (e.symm m0 : ℂ ⊗[ℝ] M) = r • m0 := hr m0
      rw [he, h5, TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.add_tmul,
        Complex.real_smul] at h4
      rw [← h4]
      exact (e.symm m0).2
    have h0 : (1 + r * Complex.I : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp at this
    refine hm0 (hK0' m0 ?_)
    have h6 := S.smul_mem (1 + r * Complex.I)⁻¹ h3
    rwa [TensorProduct.smul_tmul', smul_eq_mul, inv_mul_cancel₀ h0] at h6
  have hnt : Nontrivial (Subrepresentation (cRep ρ)) := by
    refine ⟨⊥, ⊤, fun h => hm0 ?_⟩
    have h3 : (1 : ℂ) ⊗ₜ[ℝ] m0 ∈ (⊥ : Subrepresentation (cRep ρ)).toSubmodule := by
      rw [h]; exact Submodule.mem_top
    have h4 := congrArg reP ((Submodule.mem_bot ℂ).1 h3)
    rwa [reP_tmul, Complex.one_re, one_smul, map_zero] at h4
  exact { eq_bot_or_eq_top := fun W => (key W.toSubmodule W.apply_mem_toSubmodule).imp
            (fun h => Subrepresentation.toSubmodule_injective h)
            fun h => Subrepresentation.toSubmodule_injective h }

/-- If all equivariant endomorphisms of `N` are scalars, then so are those of an isomorphic
module. -/
lemma end_scalar_of_equiv (e : M ≃ₗ[ℝ] N) (he : ∀ g x, e (ρ g x) = σ g (e x))
    (h : ∀ f : σ.IntertwiningMap σ, ∃ r : ℝ, ∀ x, f x = r • x) (f : ρ.IntertwiningMap ρ) :
    ∃ r : ℝ, ∀ x, f x = r • x := by
  have he' : ∀ g y, e.symm (σ g y) = ρ g (e.symm y) := fun g y => by
    rw [LinearEquiv.symm_apply_eq, he, e.apply_symm_apply]
  obtain ⟨r, hr⟩ := h
    { toLinearMap := e.toLinearMap ∘ₗ f.toLinearMap ∘ₗ e.symm.toLinearMap
      isIntertwining' := fun g => LinearMap.ext fun y => by
        change e (f (e.symm (σ g y))) = σ g (e (f (e.symm y)))
        rw [he', f.isIntertwining, he] }
  refine ⟨r, fun x => e.injective ?_⟩
  have h1 : e (f (e.symm (e x))) = r • e x := hr (e x)
  rw [e.symm_apply_apply] at h1
  rw [h1, map_smul]

end General

/-! ### (10) over `ℂ` -/

/-- (10): for the complex modules, `Hom_{F₄}(𝔣₄ ⊗ V, 𝔣₄) = 0`, and the spaces
`Hom_{F₄}(273 ⊗ V, 𝔣₄)` and `Hom_{F₄}(273, 𝔣₄ ⊗ V)` have dimension 1 over `ℂ`. -/
theorem hom_complex : (∀ F : (cRep F4.onT).IntertwiningMap (cRep F4.onF), F = 0) ∧
    finrank ℂ ((cRep (on273.tprod F4.onV)).IntertwiningMap (cRep F4.onF)) = 1 ∧
    finrank ℂ ((cRep on273).IntertwiningMap (cRep F4.onT)) = 1 :=
  ⟨cHom_eq_zero hom_T_f4,
    finrank_eq_one (cMap phi) (cMap_ne_zero phi_ne_zero) fun F =>
      (cHom_eq_smul hom_273_f4 F).imp fun _ h => h.symm,
    finrank_eq_one (cMap Phi) (cMap_ne_zero Phi_ne_zero) fun F =>
      (cHom_eq_smul hom_273_T F).imp fun _ h => h.symm⟩

/-! ### Irreducibility over `ℂ` -/

/-- Every equivariant endomorphism of a channel of `𝔣₄ ⊗ V` is a scalar. -/
lemma end_channel (r : ℝ) (P : Module.End ℝ T)
    (hP : LinearMap.IsProj (repT r).toSubmodule P)
    (hP' : P ∈ Submodule.span ℝ {Pi26, Pi273, Pi1053})
    (hr : (repT r).toSubmodule = Ch26 ∨ (repT r).toSubmodule = Ch273 ∨
      (repT r).toSubmodule = Ch1053)
    (f : (repT r).toRepresentation.IntertwiningMap (repT r).toRepresentation) :
    ∃ s : ℝ, ∀ x, f x = s • x := by
  let Q : T →ₗ[ℝ] (repT r).toSubmodule := LinearMap.codRestrict _ P hP.map_mem
  have hQ : ∀ g t, Q (F4.onT g t) = (repT r).toRepresentation g (Q t) := fun g t =>
    Subtype.ext ((commutant P).2 hP' g t)
  obtain ⟨s, hs⟩ := scalar_on hr (Φ := (repT r).toSubmodule.subtype ∘ₗ f.toLinearMap ∘ₗ Q)
    fun g t => by
      change ((f (Q (F4.onT g t)) : (repT r).toSubmodule) : T) = F4.onT g (f (Q t) : T)
      rw [hQ, f.isIntertwining]; rfl
  refine ⟨s, fun x => Subtype.ext ?_⟩
  have h1 : ((f (Q (x : T)) : (repT r).toSubmodule) : T) = s • (x : T) := hs x x.2
  rwa [show Q (x : T) = x from Subtype.ext (hP.map_id _ x.2)] at h1

/-- Every equivariant endomorphism of `V` is a scalar. -/
lemma end_V (f : F4.onV.IntertwiningMap F4.onV) : ∃ s : ℝ, ∀ x, f x = s • x := by
  have h0 : ∀ v, q (LinearMap.adjoint q v) = (12 : ℝ) • v := fun v =>
    LinearMap.congr_fun q_adjoint_q v
  have h1 : ∀ t, LinearMap.adjoint q (q t) = (12 : ℝ) • Pi26 t := fun t => by
    change qq t = _
    rw [Pi26_eq, LinearMap.smul_apply, smul_smul]; norm_num
  have h2 : ∀ g v, LinearMap.adjoint q (F4.onV g v) = F4.onT g (LinearMap.adjoint q v) :=
    adjoint_equivariant isometric_onT isometric_onV F4.qMap
  obtain ⟨s, hs⟩ := scalar_on (.inl rfl)
    (Φ := LinearMap.adjoint q ∘ₗ f.toLinearMap ∘ₗ q) fun g t => by
      change LinearMap.adjoint q (f (q (F4.onT g t))) = F4.onT g (LinearMap.adjoint q (f (q t)))
      rw [F4.q_onT, f.isIntertwining, h2]
  refine ⟨12⁻¹ * s, fun v => ?_⟩
  have h3 : LinearMap.adjoint q v ∈ Ch26 := by
    obtain ⟨t, rfl⟩ := q_surjective v
    rw [h1]; exact Submodule.smul_mem _ _ (isProj_Pi26.map_mem t)
  have h4 : LinearMap.adjoint q (f (q (LinearMap.adjoint q v))) = s • LinearMap.adjoint q v :=
    hs _ h3
  have h5 := congrArg q h4
  rw [h0 v, map_smul f, map_smul, map_smul, h0, map_smul q, h0] at h5
  have h6 : (144 : ℝ) • f v = (144 : ℝ) • ((12⁻¹ * s) • v) := by
    linear_combination (norm := module) h5
  exact smul_right_injective _ (by norm_num : (144 : ℝ) ≠ 0) h6

/-- Every equivariant endomorphism of the `273` in `Λ²V` is a scalar. -/
lemma end_273 (f : on273.IntertwiningMap on273) : ∃ s : ℝ, ∀ x, f x = s • x := by
  obtain ⟨s, hs⟩ := hom_273_T (Phi.comp f)
  refine ⟨s, fun x => Phi_injective ?_⟩
  rw [map_smul]
  exact DFunLike.congr_fun hs x

/-- The complex modules are irreducible: `V = 26` and `𝔣₄ = 52`; the summand `273` of `Λ²V` in (11);
the summands `26`, `273` and `1053` of `𝔣₄ ⊗ V` in (7); and the summands `273` and `1053` of `Λ³V`
in (8). -/
theorem irreducible_complex : (cRep F4.onV).IsIrreducible ∧ (cRep F4.onF).IsIrreducible ∧
    (cRep on273).IsIrreducible ∧
    ((cRep (repT (-9)).toRepresentation).IsIrreducible ∧
      (cRep (repT (-3)).toRepresentation).IsIrreducible ∧
      (cRep (repT 1).toRepresentation).IsIrreducible) ∧
    (cRep (repL (-6)).toRepresentation).IsIrreducible ∧
      (cRep (repL (-2)).toRepresentation).IsIrreducible := by
  obtain ⟨φ, ψ, -, -, -, hφ, hψ⟩ := schur_form
  have h2 := end_channel (-3) Pi273 isProj_Pi273 mem_span273 (.inr (.inl rfl))
  have h3 := end_channel 1 Pi1053 isProj_Pi1053 mem_span1053 (.inr (.inr rfl))
  refine ⟨irreducible_cRep irreducible_V end_V, irreducible_cRep irreducible_f4 end_f4,
    irreducible_cRep irreducible_273 end_273,
    ⟨irreducible_cRep irreducible_channels.1
        (end_channel (-9) Pi26 isProj_Pi26 mem_span26 (.inl rfl)),
      irreducible_cRep irreducible_channels.2.1 h2, irreducible_cRep irreducible_channels.2.2 h3⟩,
    irreducible_cRep irreducible_La.1 (end_scalar_of_equiv
      (σ := (repT (-3)).toRepresentation) φ.toLinearEquiv (fun g x => ?_) h2),
    irreducible_cRep irreducible_La.2 (end_scalar_of_equiv
      (σ := (repT 1).toRepresentation) ψ.toLinearEquiv (fun g x => ?_) h3)⟩
  · exact Subtype.ext (hφ g x _ rfl)
  · exact Subtype.ext (hψ g x _ rfl)

end

end AlbertCarrier
