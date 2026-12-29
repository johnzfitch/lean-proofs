/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Corollaries 3.4, 3.5, 3.6 and Propositions 4.8, 4.10, 4.11: the counts that follow from
Theorem 3.2, the normalized value returns `A_R` and the structure maps `B_R` of Appendix A.

`A_R` is defined by `⟨A_R(θ, z), w⟩ = ⟨θ, Π_R (z ⊗ w)⟩`. Under the identification of `V ⊗ V` with
the endomorphisms of `V` it is the evaluation of `θ`, regarded as an endomorphism, at `z`.
-/
import AlbertPairChannels.Ledger

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J TensorProduct Representation
open LinearMap (adjoint)
open scoped RealInnerProductSpace

/-! ### The forms of the projectors -/

lemma inner_Pi1 (x y z w : V) :
    ⟪Pi1 (x ⊗ₜ y), z ⊗ₜ[ℝ] w⟫ = ⟪x, y⟫ / 26 * ⟪z, w⟫ := by
  rw [Pi1_apply, real_inner_smul_left, inner_delta_tmul, inner_delta_tmul, div_mul_div_comm,
    sqrt26]; ring

lemma inner_Pi26 (x y z w : V) :
    ⟪Pi26 (x ⊗ₜ y), z ⊗ₜ[ℝ] w⟫ = 3 / 14 * ⟪vm (crossT (x ⊗ₜ y)) z, w⟫ := by
  rw [Pi26, LinearMap.smul_apply, LinearMap.comp_apply, real_inner_smul_left,
    LinearMap.adjoint_inner_left, crossT_eq z w, real_inner_smul_right, vm_comm _ z, inner_vm]
  ring

lemma inner_Pi52 (x y z w : V) :
    ⟪Pi52 (x ⊗ₜ y), z ⊗ₜ[ℝ] w⟫ = -(1 / 3) * ⟪derV (brT (x ⊗ₜ y)) z, w⟫ := by
  rw [Pi52, LinearMap.smul_apply, LinearMap.comp_apply, real_inner_smul_left, inner_adjoint_brT]
  ring

lemma Pi273_tmul (x y : V) :
    Pi273 (x ⊗ₜ y) = (1 / 2 : ℝ) • (x ⊗ₜ y - y ⊗ₜ x) - Pi52 (x ⊗ₜ y) := by
  rw [Pi273, PiAlt, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    Module.End.one_apply, swapT_tmul]

lemma Pi324_tmul (x y : V) : Pi324 (x ⊗ₜ y) =
    (1 / 2 : ℝ) • (x ⊗ₜ y + y ⊗ₜ x) - Pi1 (x ⊗ₜ y) - Pi26 (x ⊗ₜ y) := by
  rw [Pi324, PiSym, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.add_apply, Module.End.one_apply, swapT_tmul]

lemma inner_Pi273 (x y z w : V) : ⟪Pi273 (x ⊗ₜ y), z ⊗ₜ[ℝ] w⟫ =
    ⟪(1 / 2 : ℝ) • (⟪x, z⟫ • y - ⟪y, z⟫ • x) + (1 / 3 : ℝ) • derV (brT (x ⊗ₜ y)) z, w⟫ := by
  rw [Pi273_tmul]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_tmul, inner_Pi52]
  ring

lemma inner_Pi324 (x y z w : V) : ⟪Pi324 (x ⊗ₜ y), z ⊗ₜ[ℝ] w⟫ =
    ⟪(1 / 2 : ℝ) • (⟪x, z⟫ • y + ⟪y, z⟫ • x) - (⟪x, y⟫ / 26) • z -
      (3 / 14 : ℝ) • vm (crossT (x ⊗ₜ y)) z, w⟫ := by
  rw [Pi324_tmul]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_tmul, inner_Pi1,
    inner_Pi26]

/-! ### The value returns -/

/-- The projection of `V ⊗ V` on a constituent. -/
noncomputable def projR (i : Fin 5) : IntertwiningMap rhoVV (rhoR i) :=
  ⟨(PrI i).toLinearMap.codRestrict (R i).toSubmodule fun θ => ⟨θ, rfl⟩, fun g =>
    LinearMap.ext fun θ => Subtype.ext (IntertwiningMap.isIntertwining _ _ (PrI i) g θ)⟩

@[simp] lemma coe_projR (i : Fin 5) (θ : V ⊗[ℝ] V) : (projR i θ : V ⊗[ℝ] V) = Pr i θ :=
  PrI_apply i θ

/-- The inclusion of a constituent in `V ⊗ V`. -/
noncomputable def inclR (i : Fin 5) : IntertwiningMap (rhoR i) rhoVV :=
  ⟨(R i).toSubmodule.subtype, fun _ => rfl⟩

@[simp] lemma inclR_apply (i : Fin 5) (θ : (R i).toSubmodule) : inclR i θ = θ := rfl

/-- The normalized value return `A_R : R ⊗ V → V`. -/
noncomputable def AR (i : Fin 5) : IntertwiningMap ((rhoR i).tprod rhoV) rhoV :=
  (homCurry (rhoR i) rhoV rhoV rhoV_ortho).symm (inclR i)

/-- The normalization of Appendix A: `⟨A_R(θ, z), w⟩ = ⟨θ, Π_R (z ⊗ w)⟩`. -/
theorem inner_AR (i : Fin 5) (θ : (R i).toSubmodule) (z w : V) :
    ⟪AR i (θ ⊗ₜ z), w⟫ = ⟪(θ : V ⊗[ℝ] V), Pr i (z ⊗ₜ w)⟫ := by
  rw [← inner_homCurry rhoV_ortho, AR, LinearEquiv.apply_symm_apply, ← Pr_symm, inclR_apply,
    mem_R.1 θ.2]

lemma inner_AR_tmul (i : Fin 5) (x y z w : V) :
    ⟪AR i (projR i (x ⊗ₜ y) ⊗ₜ z), w⟫ = ⟪Pr i (x ⊗ₜ y), z ⊗ₜ w⟫ := by
  rw [inner_AR, coe_projR, ← Pr_symm]
  have h := mem_R.1 (Pr_mem_R i (x ⊗ₜ y))
  rw [h]

section returns

variable (x y z : V)

/-- **Proposition 4.10**, `A₁(Π₁ (x ⊗ y), z) = (⟨x, y⟩ / 26) z`. -/
theorem return_one : AR 0 (projR 0 (x ⊗ₜ y) ⊗ₜ z) = (⟪x, y⟫ / 26) • z :=
  ext_inner_right ℝ fun w => by
    rw [inner_AR_tmul, real_inner_smul_left]; exact inner_Pi1 x y z w

/-- **Proposition 4.10**, `A₂₆(Π₂₆ (x ⊗ y), z) = (3/14) (a ∘ z - ⟨a, z⟩ e / 3)` with
`a = Π_V (x × y)`. -/
theorem return_shape : (AR 1 (projR 1 (x ⊗ₜ y) ⊗ₜ z) : J) = (3 / 14 : ℝ) •
    ((pi0 (cross (x : J) y) : J) * z - (1 / 3 * ⟪pi0 (cross (x : J) y), z⟫) • (1 : J)) := by
  have h : AR 1 (projR 1 (x ⊗ₜ y) ⊗ₜ z) = (3 / 14 : ℝ) • vm (crossT (x ⊗ₜ y)) z :=
    ext_inner_right ℝ fun w => by
      rw [inner_AR_tmul, real_inner_smul_left]; exact inner_Pi26 x y z w
  rw [h, Submodule.coe_smul, coe_vm, crossT_tmul]; module

/-- **Proposition 4.10**, `A₅₂(Π₅₂ (x ⊗ y), z) = -(1/3) D z` with `D = [L_x, L_y]`. -/
theorem return_rotation :
    (AR 2 (projR 2 (x ⊗ₜ y) ⊗ₜ z) : J) = -(1 / 3 : ℝ) • br (x : J) y z := by
  have h : AR 2 (projR 2 (x ⊗ₜ y) ⊗ₜ z) = -(1 / 3 : ℝ) • derV (brT (x ⊗ₜ y)) z :=
    ext_inner_right ℝ fun w => by
      rw [inner_AR_tmul, real_inner_smul_left]; exact inner_Pi52 x y z w
  rw [h]; rfl

/-- **Proposition 4.10**,
`A₂₇₃(Π₂₇₃ (x ⊗ y), z) = (⟨x, z⟩ y - ⟨y, z⟩ x) / 2 + (1/3) D z`. -/
theorem return_273 : (AR 3 (projR 3 (x ⊗ₜ y) ⊗ₜ z) : J) =
    (1 / 2 : ℝ) • (⟪x, z⟫ • (y : J) - ⟪y, z⟫ • (x : J)) + (1 / 3 : ℝ) • br (x : J) y z := by
  have h : AR 3 (projR 3 (x ⊗ₜ y) ⊗ₜ z) =
      (1 / 2 : ℝ) • (⟪x, z⟫ • y - ⟪y, z⟫ • x) + (1 / 3 : ℝ) • derV (brT (x ⊗ₜ y)) z :=
    ext_inner_right ℝ fun w => by rw [inner_AR_tmul]; exact inner_Pi273 x y z w
  rw [h]; rfl

/-- **Proposition 4.10**, `A₃₂₄(Π₃₂₄ (x ⊗ y), z) = (⟨x, z⟩ y + ⟨y, z⟩ x) / 2 - (⟨x, y⟩ / 26) z
- (3/14) (a ∘ z - ⟨a, z⟩ e / 3)`. -/
theorem return_324 : (AR 4 (projR 4 (x ⊗ₜ y) ⊗ₜ z) : J) =
    (1 / 2 : ℝ) • (⟪x, z⟫ • (y : J) + ⟪y, z⟫ • (x : J)) - (⟪x, y⟫ / 26) • (z : J) -
      (3 / 14 : ℝ) • ((pi0 (cross (x : J) y) : J) * z -
        (1 / 3 * ⟪pi0 (cross (x : J) y), z⟫) • (1 : J)) := by
  have h : AR 4 (projR 4 (x ⊗ₜ y) ⊗ₜ z) =
      (1 / 2 : ℝ) • (⟪x, z⟫ • y + ⟪y, z⟫ • x) - (⟪x, y⟫ / 26) • z -
        (3 / 14 : ℝ) • vm (crossT (x ⊗ₜ y)) z :=
    ext_inner_right ℝ fun w => by rw [inner_AR_tmul]; exact inner_Pi324 x y z w
  rw [h]
  simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, coe_vm, crossT_tmul]
  module

/-- **Proposition 4.10**, the value `a = Π_V (x × y) = 2 x ∘ y - (2/3) ⟨x, y⟩ e`. -/
theorem coe_pi0_cross : (pi0 (cross (x : J) y) : J) =
    (2 : ℝ) • ((x : J) * y) - (2 / 3 * ⟪x, y⟫) • (1 : J) := by
  rw [← crossT_tmul, crossT_eq, Submodule.coe_smul, coe_vm]; module

end returns

/-! ### Corollary 3.5 -/

/-- The trilinear map `(θ, z) ↦ A(Π_R θ, z)` for an equivariant `A : R ⊗ V → V`. -/
noncomputable def channel (i : Fin 5) (A : IntertwiningMap ((rhoR i).tprod rhoV) rhoV) :
    IntertwiningMap (rhoVV.tprod rhoV) rhoV :=
  ⟨A.toLinearMap ∘ₗ (projR i).toLinearMap.rTensor V, fun g => by
    refine TensorProduct.ext' fun θ z => ?_
    change A (projR i (rhoVV g θ) ⊗ₜ rhoV g z) = rhoV g (A (projR i θ ⊗ₜ z))
    rw [IntertwiningMap.isIntertwining _ _ (projR i)]
    exact IntertwiningMap.isIntertwining _ _ A g (projR i θ ⊗ₜ z)⟩

@[simp] lemma channel_tmul (i : Fin 5) (A : IntertwiningMap ((rhoR i).tprod rhoV) rhoV)
    (θ : V ⊗[ℝ] V) (z : V) : channel i A (θ ⊗ₜ z) = A (projR i θ ⊗ₜ z) := rfl

/-- Every equivariant `R ⊗ V → V` is a multiple of the normalized `A_R`. -/
theorem AR_unique (i : Fin 5) (A : IntertwiningMap ((rhoR i).tprod rhoV) rhoV) :
    ∃ c : ℝ, A = c • AR i := by
  obtain ⟨c, hc⟩ := PrI_splitting.exists_coeff finrank_endVV_le
    ((homCurry (rhoR i) rhoV rhoV rhoV_ortho A).comp (projR i))
  refine ⟨c i, (homCurry (rhoR i) rhoV rhoV rhoV_ortho).injective (IntertwiningMap.ext
    (LinearMap.ext fun θ => ?_))⟩
  have h := hc i θ.1
  have h1 : projR i (PrI i θ.1) = θ := Subtype.ext (by
    rw [coe_projR, PrI_apply, mem_R.1 θ.2, mem_R.1 θ.2])
  rw [IntertwiningMap.comp_apply, h1, PrI_apply, mem_R.1 θ.2] at h
  rw [map_smul, AR, LinearEquiv.apply_symm_apply]
  exact h

lemma AR_ne_zero (i : Fin 5) : AR i ≠ 0 := by
  intro h
  have h1 : inclR i = 0 := by
    rw [← (homCurry (rhoR i) rhoV rhoV rhoV_ortho).apply_symm_apply (inclR i)]
    exact (congrArg _ h).trans (map_zero _)
  refine PrI_splitting.ne i (IntertwiningMap.ext (LinearMap.ext fun θ => ?_))
  exact congrArg (fun f : IntertwiningMap (rhoR i) rhoVV => f ⟨PrI i θ, ⟨θ, rfl⟩⟩) h1

/-- The space of the equivariant maps `R ⊗ V → V` has dimension `1`. -/
theorem finrank_return (i : Fin 5) :
    Module.finrank ℝ (IntertwiningMap ((rhoR i).tprod rhoV) rhoV) = 1 :=
  finrank_eq_one (AR i) (AR_ne_zero i) fun A => by
    obtain ⟨c, hc⟩ := AR_unique i A; exact ⟨c, hc.symm⟩

/-- **Corollary 3.5.** Let `A_R : R ⊗ V → V` be nonzero equivariant maps, one for each constituent.
Every equivariant trilinear `Φ : V ⊗ V ⊗ V → V` has a unique expression
`Φ(x, y, z) = ∑ c_R A_R(Π_R (x ⊗ y), z)`. -/
theorem five_channels (A : ∀ i, IntertwiningMap ((rhoR i).tprod rhoV) rhoV) (hA : ∀ i, A i ≠ 0)
    (Φ : IntertwiningMap (rhoVV.tprod rhoV) rhoV) :
    ∃! c : Fin 5 → ℝ, ∀ x y z : V,
      Φ ((x ⊗ₜ y) ⊗ₜ z) = ∑ i, c i • A i (projR i (x ⊗ₜ y) ⊗ₜ z) := by
  choose a ha using fun i => AR_unique i (A i)
  have ha0 : ∀ i, a i ≠ 0 := fun i h => hA i (by rw [ha i, h, zero_smul])
  let F := homCurry rhoVV rhoV rhoV rhoV_ortho
  -- the channels are multiples of the projectors
  have hF : ∀ (Ψ : IntertwiningMap (rhoVV.tprod rhoV) rhoV) (c : Fin 5 → ℝ),
      (∀ x y z : V, Ψ ((x ⊗ₜ y) ⊗ₜ z) = ∑ i, c i • A i (projR i (x ⊗ₜ y) ⊗ₜ z)) ↔
        F Ψ = ∑ i, (c i * a i) • PrI i := by
    intro Ψ c
    have key : ∀ x y z w : V, ⟪(∑ i, (c i * a i) • PrI i) (x ⊗ₜ y), z ⊗ₜ[ℝ] w⟫ =
        ⟪∑ i, c i • A i (projR i (x ⊗ₜ y) ⊗ₜ z), w⟫ := fun x y z w => by
      rw [IntertwiningMap.sum_apply, sum_inner, sum_inner]
      refine sum_congr rfl fun i _ => ?_
      rw [IntertwiningMap.smul_apply, real_inner_smul_left, real_inner_smul_left, ha i,
        IntertwiningMap.smul_apply, real_inner_smul_left, inner_AR_tmul, PrI_apply]
      ring
    constructor
    · intro h
      refine IntertwiningMap.ext (ext_form fun x y z w => ?_)
      change ⟪F Ψ (x ⊗ₜ y), z ⊗ₜ[ℝ] w⟫ = ⟪(∑ i, (c i * a i) • PrI i) (x ⊗ₜ y), z ⊗ₜ[ℝ] w⟫
      rw [inner_homCurry rhoV_ortho, h, key]
    · intro h x y z
      refine ext_inner_right ℝ fun w => ?_
      rw [← key, ← h, inner_homCurry rhoV_ortho]
  let b := PrI_splitting.basis finrank_endVV_le
  have hb : ∀ c : Fin 5 → ℝ, ∑ i, c i • PrI i = ∑ i, c i • b i := fun c => by
    simp only [b, IsSplitting.basis_apply]
  refine ⟨fun i => b.repr (F Φ) i / a i, (hF Φ _).2 ?_, fun c hc => funext fun i => ?_⟩
  · have h : ∀ i, b.repr (F Φ) i / a i * a i = b.repr (F Φ) i := fun i =>
      div_mul_cancel₀ _ (ha0 i)
    simp only [h]
    rw [hb fun i => b.repr (F Φ) i, b.sum_repr]
  · rw [eq_div_iff (ha0 i), (hF Φ c).1 hc, hb fun i => c i * a i, b.repr_sum_self]

/-- **Corollary 3.5**: `dim Hom(V ⊗ V ⊗ V, V) = 5`. -/
theorem finrank_trilinear : Module.finrank ℝ (IntertwiningMap (rhoVV.tprod rhoV) rhoV) = 5 := by
  rw [(homCurry rhoVV rhoV rhoV rhoV_ortho).finrank_eq, finrank_endVV]

/-! ### Corollary 3.6 -/

/-- **Corollary 3.6**: `dim (V ⊗ V ⊗ V ⊗ V)^{F₄} = 5`. -/
theorem finrank_quartic : Module.finrank ℝ (rhoVV.tprod rhoVV).invariants = 5 := by
  rw [← (homInvariants rhoVV rhoVV rhoVV_ortho).finrank_eq, finrank_endVV]

/-- **Corollary 3.6, the basis**: every invariant form in four arguments on `V` is a unique
combination of the five forms `I_R(x, y, z, w) = ⟨Π_R (x ⊗ y), Π_R (z ⊗ w)⟩`. -/
theorem quartic_basis (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hT : ∀ (g : F4) x y z w, T (F4.onV g x) (F4.onV g y) (F4.onV g z) (F4.onV g w) = T x y z w) :
    ∃! c : Fin 5 → ℝ, ∀ x y z w,
      T x y z w = ∑ i, c i * ⟪Pr i (x ⊗ₜ y), Pr i (z ⊗ₜ[ℝ] w)⟫ := by
  -- the endomorphism of `V ⊗ V` with the form `T`
  let T' : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V →ₗ[ℝ] ℝ :=
    TensorProduct.lift (T.compr₂ (TensorProduct.lift.equiv (RingHom.id ℝ) V V ℝ).toLinearMap)
  have hT' : ∀ x y z w, T' (x ⊗ₜ y) (z ⊗ₜ w) = T x y z w := fun _ _ _ _ => rfl
  obtain ⟨f, hf⟩ : ∃ f : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V, ∀ θ η, ⟪f θ, η⟫ = T' θ η :=
    ⟨(InnerProductSpace.toDual ℝ (V ⊗[ℝ] V)).symm.toLinearEquiv.toLinearMap ∘ₗ
      LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ T',
      fun θ η => InnerProductSpace.toDual_symm_apply⟩
  let F : IntertwiningMap rhoVV rhoVV := ⟨f, fun g => ext_form fun x y z w => by
    have h1 : z ⊗ₜ[ℝ] w = rhoVV g (F4.onV g⁻¹ z ⊗ₜ F4.onV g⁻¹ w) := by
      rw [rhoVV_tmul, F4.onV_apply_inv, F4.onV_apply_inv]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, rhoVV_ortho, hf, hf, rhoVV_tmul,
      rhoVV_tmul, hT', hT', hT]⟩
  have hF : ∀ c : Fin 5 → ℝ, (∀ x y z w,
      T x y z w = ∑ i, c i * ⟪Pr i (x ⊗ₜ y), Pr i (z ⊗ₜ[ℝ] w)⟫) ↔ F = ∑ i, c i • PrI i := by
    intro c
    have key : ∀ x y z w : V, ⟪(∑ i, c i • PrI i) (x ⊗ₜ y), z ⊗ₜ[ℝ] w⟫ =
        ∑ i, c i * ⟪Pr i (x ⊗ₜ y), Pr i (z ⊗ₜ[ℝ] w)⟫ := fun x y z w => by
      rw [IntertwiningMap.sum_apply, sum_inner]
      refine sum_congr rfl fun i _ => ?_
      rw [IntertwiningMap.smul_apply, real_inner_smul_left, PrI_apply, ← Pr_symm,
        mem_R.1 (Pr_mem_R i _)]
    constructor
    · intro h
      refine IntertwiningMap.ext (ext_form fun x y z w => ?_)
      exact (hf _ _).trans ((h x y z w).trans (key x y z w).symm)
    · intro h x y z w
      rw [← key, ← h]; exact (hT' x y z w).symm.trans (hf (x ⊗ₜ y) (z ⊗ₜ w)).symm
  let b := PrI_splitting.basis finrank_endVV_le
  have hb : ∀ c : Fin 5 → ℝ, ∑ i, c i • PrI i = ∑ i, c i • b i := fun c => by
    simp only [b, IsSplitting.basis_apply]
  refine ⟨fun i => b.repr F i, (hF _).2 ?_, fun c hc => funext fun i => ?_⟩
  · rw [hb fun i => b.repr F i, b.sum_repr]
  · rw [(hF c).1 hc, hb c, b.repr_sum_self]

/-! ### The normalized identifications of Appendix A -/

/-- The trivial representation. -/
noncomputable def rho1 : Representation ℝ F4 ℝ := Representation.trivial ℝ F4 ℝ

lemma rho1_apply (g : F4) (r : ℝ) : rho1 g r = r := rfl

lemma sqrt328 : √(3 / 28 : ℝ) * √(3 / 28) = 3 / 28 := Real.mul_self_sqrt (by norm_num)

lemma crossT_adjoint_apply (x : V) : crossT (adjoint crossT x) = (28 / 3 : ℝ) • x :=
  LinearMap.congr_fun crossT_adjoint x

lemma brT_adjoint_apply (D : DerJ) : brT (adjoint brT D) = (9 : ℝ) • D :=
  LinearMap.congr_fun brT_adjoint D

/-- `r ↦ r δ`, the equivalence of `ℝ` with `R₁`. -/
noncomputable def e1 : rho1.Equiv (rhoR 0) :=
  Representation.Equiv.mk
    { toFun := fun r => ⟨r • delta, mem_R.2 (by
        change ⟪delta, r • delta⟫ • delta = r • delta
        rw [real_inner_smul_right, inner_delta_delta, mul_one])⟩
      map_add' := fun r s => Subtype.ext (add_smul r s delta)
      map_smul' := fun r s => Subtype.ext (mul_smul r s delta)
      invFun := fun θ => ⟪delta, (θ : V ⊗[ℝ] V)⟫
      left_inv := fun r => by
        change ⟪delta, r • delta⟫ = r
        rw [real_inner_smul_right, inner_delta_delta, mul_one]
      right_inv := fun θ => Subtype.ext (mem_R.1 θ.2) }
    fun g => LinearMap.ext fun r => Subtype.ext (by
      change r • delta = rhoVV g (r • delta)
      rw [map_smul, rhoVV_delta])

/-- `ι₂₆ = √(3/28) C*`, the equivalence of `V` with `R₂₆`. -/
noncomputable def e26 : rhoV.Equiv (rhoR 1) :=
  Representation.Equiv.mk
    { toFun := fun x => ⟨√(3 / 28 : ℝ) • adjoint crossT x, mem_R.2 (by
        change (3 / 28 : ℝ) • adjoint crossT (crossT (√(3 / 28 : ℝ) • adjoint crossT x)) = _
        rw [map_smul, crossT_adjoint_apply, map_smul, map_smul, smul_comm, smul_smul, smul_smul]
        congr 1; ring)⟩
      map_add' := fun x y => Subtype.ext (by
        change √(3 / 28 : ℝ) • adjoint crossT (x + y) = √(3 / 28 : ℝ) • adjoint crossT x +
          √(3 / 28 : ℝ) • adjoint crossT y
        rw [map_add, smul_add])
      map_smul' := fun r x => Subtype.ext (by
        change √(3 / 28 : ℝ) • adjoint crossT (r • x) = r • √(3 / 28 : ℝ) • adjoint crossT x
        rw [map_smul, smul_comm])
      invFun := fun θ => √(3 / 28 : ℝ) • crossT θ.1
      left_inv := fun x => by
        change √(3 / 28 : ℝ) • crossT (√(3 / 28 : ℝ) • adjoint crossT x) = x
        rw [map_smul, crossT_adjoint_apply, smul_smul, smul_smul, sqrt328]; norm_num
      right_inv := fun θ => Subtype.ext (by
        change √(3 / 28 : ℝ) • adjoint crossT (√(3 / 28 : ℝ) • crossT θ.1) = θ.1
        rw [map_smul, smul_smul, sqrt328]; exact mem_R.1 θ.2) }
    fun g => LinearMap.ext fun x => Subtype.ext (by
      change √(3 / 28 : ℝ) • adjI rhoVV_ortho rhoV_ortho crossI (rhoV g x) =
        rhoVV g (√(3 / 28 : ℝ) • adjoint crossT x)
      rw [IntertwiningMap.isIntertwining, map_smul]; rfl)

/-- `ι₅₂ = β* / 3`, the equivalence of `Der(J)` with `R₅₂`. -/
noncomputable def e52 : rhoD.Equiv (rhoR 2) :=
  Representation.Equiv.mk
    { toFun := fun D => ⟨(1 / 3 : ℝ) • adjoint brT D, mem_R.2 (by
        change (1 / 9 : ℝ) • adjoint brT (brT ((1 / 3 : ℝ) • adjoint brT D)) = _
        rw [map_smul, brT_adjoint_apply, map_smul, map_smul, smul_smul, smul_smul]
        norm_num)⟩
      map_add' := fun x y => Subtype.ext (by
        change (1 / 3 : ℝ) • adjoint brT (x + y) = (1 / 3 : ℝ) • adjoint brT x +
          (1 / 3 : ℝ) • adjoint brT y
        rw [map_add, smul_add])
      map_smul' := fun r x => Subtype.ext (by
        change (1 / 3 : ℝ) • adjoint brT (r • x) = r • (1 / 3 : ℝ) • adjoint brT x
        rw [map_smul, smul_comm])
      invFun := fun θ => (1 / 3 : ℝ) • brT θ.1
      left_inv := fun x => by
        change (1 / 3 : ℝ) • brT ((1 / 3 : ℝ) • adjoint brT x) = x
        rw [map_smul, brT_adjoint_apply, smul_smul, smul_smul]; norm_num
      right_inv := fun θ => Subtype.ext (by
        change (1 / 3 : ℝ) • adjoint brT ((1 / 3 : ℝ) • brT θ.1) = θ.1
        rw [map_smul, smul_smul]
        refine Eq.trans ?_ (mem_R.1 θ.2)
        change _ = (1 / 9 : ℝ) • adjoint brT (brT θ.1)
        norm_num) }
    fun g => LinearMap.ext fun x => Subtype.ext (by
      change (1 / 3 : ℝ) • adjI rhoVV_ortho rhoD_ortho brI (rhoD g x) =
        rhoVV g ((1 / 3 : ℝ) • adjoint brT x)
      rw [IntertwiningMap.isIntertwining, map_smul]; rfl)

/-- The three identifications are isometries. -/
theorem e_isometry : (∀ r s : ℝ, ⟪(e1 r).1, (e1 s).1⟫ = r * s) ∧
    (∀ x y : V, ⟪(e26 x).1, (e26 y).1⟫ = ⟪x, y⟫) ∧
    ∀ D E : DerJ, ⟪(e52 D).1, (e52 E).1⟫ = ⟪D, E⟫ := by
  refine ⟨fun r s => ?_, fun x y => ?_, fun D E => ?_⟩
  · change ⟪r • delta, s • delta⟫ = r * s
    rw [real_inner_smul_left, real_inner_smul_right, inner_delta_delta]; ring
  · change ⟪√(3 / 28 : ℝ) • adjoint crossT x, √(3 / 28 : ℝ) • adjoint crossT y⟫ = _
    rw [real_inner_smul_left, real_inner_smul_right, LinearMap.adjoint_inner_left,
      crossT_adjoint_apply, real_inner_smul_right, ← mul_assoc, sqrt328]; ring
  · change ⟪(1 / 3 : ℝ) • adjoint brT D, (1 / 3 : ℝ) • adjoint brT E⟫ = _
    rw [real_inner_smul_left, real_inner_smul_right, LinearMap.adjoint_inner_left,
      brT_adjoint_apply, real_inner_smul_right]; ring

/-- The normalized structure map `B₁(θ) = ⟨δ, θ⟩ I / √27` on `R₁`. -/
noncomputable def Biso1 (θ : (R 0).toSubmodule) : Module.End ℝ J :=
  (1 / √27 * ⟪delta, (θ : V ⊗[ℝ] V)⟫) • LinearMap.id

/-- The normalized structure map `B₂₆(θ) = L_{ι₂₆⁻¹ θ} / √3` on `R₂₆`. -/
noncomputable def Biso26 (θ : (R 1).toSubmodule) : Module.End ℝ J :=
  (1 / √3 : ℝ) • L (e26.symm θ : J)

/-- The normalized structure map `B₅₂(θ) = ι₅₂⁻¹ θ` on `R₅₂`. -/
noncomputable def Biso52 (θ : (R 2).toSubmodule) : Module.End ℝ J := (e52.symm θ).1

lemma e26_symm_apply (θ : (R 1).toSubmodule) : e26.symm θ = √(3 / 28 : ℝ) • crossT θ.1 := rfl
lemma e52_symm_apply (θ : (R 2).toSubmodule) : e52.symm θ = (1 / 3 : ℝ) • brT θ.1 := rfl

lemma crossT_Pi26 (θ : V ⊗[ℝ] V) : crossT (Pi26 θ) = crossT θ := by
  rw [Pi26, LinearMap.smul_apply, map_smul, LinearMap.comp_apply, crossT_adjoint_apply, smul_smul]
  norm_num

lemma brT_Pi52 (θ : V ⊗[ℝ] V) : brT (Pi52 θ) = brT θ := by
  rw [Pi52, LinearMap.smul_apply, map_smul, LinearMap.comp_apply, brT_adjoint_apply, smul_smul]
  norm_num

section bridge

variable (x y z : V)

/-- **Proposition 4.11**: `B₁(Π₁ (x ⊗ y)) = (⟨x, y⟩ / √702) I`. -/
theorem Biso1_tmul : Biso1 (projR 0 (x ⊗ₜ y)) = (⟪x, y⟫ / √702) • LinearMap.id := by
  have h : ⟪delta, Pr 0 (x ⊗ₜ y)⟫ = ⟪x, y⟫ / √26 := by
    change ⟪delta, ⟪delta, x ⊗ₜ y⟫ • delta⟫ = _
    rw [real_inner_smul_right, inner_delta_delta, mul_one, inner_delta_tmul]
  have h2 : √(702 : ℝ) = √27 * √26 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [Biso1, coe_projR, h, h2]
  congr 1
  rw [div_mul_div_comm, one_mul]

/-- **Proposition 4.11**: `B₂₆(Π₂₆ (x ⊗ y)) = L_a / √28` with `a = Π_V (x × y)`. -/
theorem Biso26_tmul :
    Biso26 (projR 1 (x ⊗ₜ y)) = (1 / √28 : ℝ) • L (pi0 (cross (x : J) y) : J) := by
  have h : crossT (Pr 1 (x ⊗ₜ y)) = pi0 (cross (x : J) y) := crossT_Pi26 _
  rw [Biso26, e26_symm_apply, coe_projR, h, Submodule.coe_smul, map_smul, smul_smul]
  congr 1
  rw [Real.sqrt_div (by norm_num)]
  have : √(3 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp

/-- **Proposition 4.11**: `B₅₂(Π₅₂ (x ⊗ y)) = D / 3` with `D = [L_x, L_y]`. -/
theorem Biso52_tmul : Biso52 (projR 2 (x ⊗ₜ y)) = (1 / 3 : ℝ) • br (x : J) y := by
  have h : brT (Pr 2 (x ⊗ₜ y)) = brT (x ⊗ₜ y) := brT_Pi52 _
  rw [Biso52, e52_symm_apply, coe_projR, h]; rfl

/-- **Proposition 4.11**: `A₁(Π₁ Θ, z) = √(27/26) B₁(Π₁ Θ) z`. -/
theorem bridge_one : (AR 0 (projR 0 (x ⊗ₜ y) ⊗ₜ z) : J) =
    √(27 / 26 : ℝ) • Biso1 (projR 0 (x ⊗ₜ y)) z := by
  have h2 : √(702 : ℝ) = √27 * √26 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h3 : √(27 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have h4 := sqrt26
  have h5 := sqrt26_ne
  rw [return_one, Biso1_tmul, LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
    Submodule.coe_smul, h2, Real.sqrt_div (by norm_num)]
  congr 1
  rw [div_mul_div_comm, div_eq_div_iff (by norm_num) (mul_ne_zero h5 (mul_ne_zero h3 h5))]
  linear_combination ⟪x, y⟫ * √27 * h4

/-- **Proposition 4.11**: `A₅₂(Π₅₂ Θ, z) = -B₅₂(Π₅₂ Θ) z`. -/
theorem bridge_rotation : (AR 2 (projR 2 (x ⊗ₜ y) ⊗ₜ z) : J) =
    -Biso52 (projR 2 (x ⊗ₜ y)) z := by
  rw [return_rotation, Biso52_tmul, LinearMap.smul_apply, neg_smul]

/-- **Proposition 4.11**: `A₂₆(Π₂₆ Θ, z) = (3/√7) Π_V (B₂₆(Π₂₆ Θ) z)`. -/
theorem bridge_shape : AR 1 (projR 1 (x ⊗ₜ y) ⊗ₜ z) =
    (3 / √7 : ℝ) • pi0 (Biso26 (projR 1 (x ⊗ₜ y)) z) := by
  have h2 : √(28 : ℝ) = 2 * √7 := by
    rw [show (28 : ℝ) = 2 ^ 2 * 7 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h3 : √(7 : ℝ) * √7 = 7 := Real.mul_self_sqrt (by norm_num)
  have h4 : √(7 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  refine Subtype.ext ?_
  rw [return_shape, Biso26_tmul, LinearMap.smul_apply, map_smul, smul_smul, h2]
  have h5 : (pi0 (L (pi0 (cross (x : J) y) : J) z) : J) =
      (pi0 (cross (x : J) y) : J) * z - (1 / 3 * ⟪pi0 (cross (x : J) y), z⟫) • (1 : J) := by
    change (vm (pi0 (cross (x : J) y)) z : J) = _
    rw [coe_vm]; module
  rw [Submodule.coe_smul, h5]
  congr 1
  rw [div_mul_div_comm, show √(7 : ℝ) * (2 * √7) = 2 * (√7 * √7) by ring, h3]; norm_num

end bridge

/-! ### Proposition 4.8 -/

lemma tensorHom_swap (θ : V ⊗[ℝ] V) :
    tensorHom V V (swapT θ) = adjoint (tensorHom V V θ) := by
  refine LinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [inner_tensorHom, LinearMap.adjoint_inner_left, real_inner_comm (tensorHom V V θ y) x,
    inner_tensorHom, inner_swapT, swapT_tmul]

lemma trace_tensorHom (θ : V ⊗[ℝ] V) :
    LinearMap.trace ℝ V (tensorHom V V θ) = √26 * ⟪delta, θ⟫ := by
  rw [LinearMap.trace_eq_sum_inner _ bV, delta, real_inner_smul_left, sum_inner, ← mul_assoc,
    mul_one_div_cancel sqrt26_ne, one_mul]
  exact sum_congr rfl fun i _ => by rw [real_inner_comm, inner_tensorHom, real_inner_comm]

/-- **Proposition 4.8**, `Sym(V) = R₁ ⊕ R₂₆ ⊕ R₃₂₄` under the identification of `V ⊗ V` with
`End(V)`: the sum on the right corresponds to the self-adjoint endomorphisms. -/
theorem envelope_sym (θ : V ⊗[ℝ] V) :
    θ ∈ (R 0).toSubmodule ⊔ (R 1).toSubmodule ⊔ (R 4).toSubmodule ↔
      adjoint (tensorHom V V θ) = tensorHom V V θ := by
  rw [← sym_split, mem_Sym2V, ← tensorHom_swap, (tensorHom V V).injective.eq_iff]

/-- **Proposition 4.8**, `𝔰𝔬(V) = R₅₂ ⊕ R₂₇₃`: the sum on the right corresponds to the skew
endomorphisms. -/
theorem envelope_so (θ : V ⊗[ℝ] V) :
    θ ∈ (R 2).toSubmodule ⊔ (R 3).toSubmodule ↔
      adjoint (tensorHom V V θ) = -tensorHom V V θ := by
  rw [← alt_split, mem_Alt2V, ← tensorHom_swap, ← map_neg, (tensorHom V V).injective.eq_iff]

/-- **Proposition 4.8**, `𝔰𝔩(V) = R₂₆ ⊕ R₅₂ ⊕ R₂₇₃ ⊕ R₃₂₄`: the sum on the right corresponds to the
endomorphisms with trace zero. For `𝔤𝔩(V)` the statement is `ledger_isInternal`. -/
theorem envelope_sl (θ : V ⊗[ℝ] V) :
    θ ∈ (R 1).toSubmodule ⊔ (R 2).toSubmodule ⊔ (R 3).toSubmodule ⊔ (R 4).toSubmodule ↔
      LinearMap.trace ℝ V (tensorHom V V θ) = 0 := by
  have h0 : LinearMap.trace ℝ V (tensorHom V V θ) = 0 ↔ Pr 0 θ = 0 := by
    rw [trace_tensorHom, mul_eq_zero, or_iff_right sqrt26_ne]
    change _ ↔ ⟪delta, θ⟫ • delta = 0
    rw [smul_eq_zero, or_iff_left fun h => ?_]
    have := inner_delta_delta
    rw [h, inner_zero_left] at this
    exact zero_ne_one this
  rw [h0]
  constructor
  · intro h
    have h1 : (R 1).toSubmodule ⊔ (R 2).toSubmodule ⊔ (R 3).toSubmodule ⊔ (R 4).toSubmodule ≤
        LinearMap.ker (Pr 0) := by
      refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_ <;> intro η hη <;>
        rw [LinearMap.mem_ker, ← mem_R.1 hη, ← PrI_apply, ← PrI_apply] <;>
        exact PrI_splitting.apply_ne (by decide) η
    exact h1 h
  · intro h
    rw [← sum_Pr_apply θ, h, zero_add]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup (Submodule.add_mem_sup (Pr_mem_R 1 θ)
      (Pr_mem_R 2 θ)) (Pr_mem_R 3 θ)) (Pr_mem_R 4 θ)

/-! ### Corollary 3.4 -/

/-- Every equivariant map `V ⊗ V → V` is a multiple of `C`. -/
theorem hom_VV_V (t : IntertwiningMap rhoVV rhoV) : ∃ c : ℝ, t = c • crossI := by
  obtain ⟨c, hc⟩ := PrI_splitting.exists_coeff finrank_endVV_le
    ((adjI rhoVV_ortho rhoV_ortho t).comp crossI)
  refine ⟨c 1 * (3 / 28), ?_⟩
  -- `t* = c' C*`
  have h1 : ∀ x : V, adjoint t.toLinearMap x = (c 1 * (3 / 28)) • adjoint crossT x := by
    intro x
    have h := hc 1 ((3 / 28 : ℝ) • adjoint crossT x)
    have h2 : PrI 1 ((3 / 28 : ℝ) • adjoint crossT x) = (3 / 28 : ℝ) • adjoint crossT x := by
      rw [PrI_apply]
      change (3 / 28 : ℝ) • adjoint crossT (crossT ((3 / 28 : ℝ) • adjoint crossT x)) = _
      rw [map_smul, crossT_adjoint_apply, smul_smul]; norm_num
    rw [h2] at h
    change adjoint t.toLinearMap (crossT ((3 / 28 : ℝ) • adjoint crossT x)) = _ at h
    rw [map_smul, crossT_adjoint_apply, smul_smul, smul_smul] at h
    norm_num at h
    rw [h]
  refine IntertwiningMap.ext (LinearMap.ext fun θ => ext_inner_right ℝ fun x => ?_)
  rw [← LinearMap.adjoint_inner_right, h1, real_inner_smul_right, LinearMap.adjoint_inner_right,
    ← real_inner_smul_left]
  rfl

/-- **Corollary 3.4.** Every invariant trilinear form on `V` is a multiple of `d_N`. -/
theorem trilinear_scalar (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hT : ∀ (g : F4) x y z, T (F4.onV g x) (F4.onV g y) (F4.onV g z) = T x y z) :
    ∃ c : ℝ, ∀ x y z, T x y z = c * dN (x : J) y z := by
  obtain ⟨t, ht⟩ : ∃ t : V ⊗[ℝ] V →ₗ[ℝ] V, ∀ x y z, ⟪t (x ⊗ₜ y), z⟫ = T x y z :=
    ⟨(InnerProductSpace.toDual ℝ V).symm.toLinearEquiv.toLinearMap ∘ₗ
      LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ TensorProduct.lift T,
      fun x y z => InnerProductSpace.toDual_symm_apply⟩
  obtain ⟨c, hc⟩ := hom_VV_V ⟨t, fun g => TensorProduct.ext' fun x y =>
    ext_inner_right ℝ fun z => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, rhoVV_tmul, ht, rhoV_apply,
        ← F4.onV_apply_inv g z, hT, (F4.onV g).inner_map_map, ht]⟩
  refine ⟨6 * c, fun x y z => ?_⟩
  have h := congrArg (fun f : IntertwiningMap rhoVV rhoV => ⟪f (x ⊗ₜ y), z⟫) hc
  have h1 : ⟪t (x ⊗ₜ y), z⟫ = ⟪c • crossT (x ⊗ₜ y), z⟫ := h
  rw [ht, crossT_eq, real_inner_smul_left, real_inner_smul_left] at h1
  have h2 := d_eq x y z
  rw [dV] at h2
  rw [h1, h2]; ring

/-- **Corollary 3.4**: `dim Hom(ℝ, V ⊗ V ⊗ V) = 1`. -/
theorem finrank_hom_one : Module.finrank ℝ (IntertwiningMap rho1 (rhoVV.tprod rhoV)) = 1 := by
  have h1 : IntertwiningMap rhoVV rhoV ≃ₗ[ℝ] (rhoVV.tprod rhoV).invariants :=
    homInvariants rhoVV rhoV rhoVV_ortho
  have h2 : IntertwiningMap rho1 (rhoVV.tprod rhoV) ≃ₗ[ℝ] (rhoVV.tprod rhoV).invariants :=
    { toFun := fun f => ⟨f 1, fun g => (IntertwiningMap.isIntertwining _ _ f g 1).symm⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun θ => ⟨LinearMap.toSpanSingleton ℝ _ θ.1, fun g => LinearMap.ext fun r => by
        change r • θ.1 = (rhoVV.tprod rhoV) g (r • θ.1)
        rw [map_smul, θ.2 g]⟩
      left_inv := fun f => IntertwiningMap.ext (LinearMap.ext fun r => by
        change r • f 1 = f r
        rw [← map_smul, smul_eq_mul, mul_one])
      right_inv := fun θ => Subtype.ext (one_smul ℝ θ.1) }
  rw [h2.finrank_eq, ← h1.finrank_eq]
  refine finrank_eq_one crossI ?_ fun t => ?_
  · intro h
    have h3 := crossT_adjoint
    have h4 : crossT = 0 := congrArg IntertwiningMap.toLinearMap h
    rw [h4, LinearMap.zero_comp] at h3
    have h5 := congrArg (LinearMap.trace ℝ V) h3
    rw [map_zero, map_smul, LinearMap.trace_id, finrank_V] at h5
    norm_num at h5
  · obtain ⟨c, hc⟩ := hom_VV_V t; exact ⟨c, hc.symm⟩

/-- **Corollary 3.4**: every invariant trilinear form on `V` is symmetric. -/
theorem trilinear_symm (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hT : ∀ (g : F4) x y z, T (F4.onV g x) (F4.onV g y) (F4.onV g z) = T x y z) (x y z : V) :
    T x y z = T y x z ∧ T x y z = T y z x := by
  obtain ⟨c, hc⟩ := trilinear_scalar T hT
  rw [hc, hc, hc, dN_comm (y : J) x z, dN_rotate (x : J) y z, and_self]

/-- **Corollary 3.4**: there is no nonzero antisymmetric invariant trilinear form on `V`. -/
theorem trilinear_alt (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hT : ∀ (g : F4) x y z, T (F4.onV g x) (F4.onV g y) (F4.onV g z) = T x y z)
    (ha : ∀ x y z, T x y z = -T y x z) : T = 0 := by
  refine LinearMap.ext₂ fun x y => LinearMap.ext fun z => ?_
  have h1 := (trilinear_symm T hT x y z).1
  have h2 := ha x y z
  change T x y z = 0
  linarith

end AlbertPairChannels
