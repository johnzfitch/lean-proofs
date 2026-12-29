/-
The kernel operators on the weighted spaces of the papers.

* `T_K` on `L²([ε,Y], y^{k-2} dy)` with kernel `(y+y')^{-k}` (`opK`);
* `T_α` on `L²([a,b], e^{-αt} dt)` with kernel `(2 cosh((t-s)/2))^{-k}` (`opA`), the deformation
  family of "The Measure Deformation Bridge", Definition 4.1.

A substitution `f ↦ r · (f ∘ φ)` with a positive weight `r` carries each of these spaces
isometrically onto `L²([a,b], dt)` and the operator to `Top k α a b`, the operator with kernel
`e^{-αt/2} (2 cosh((t-s)/2))^{-k} e^{-αs/2}` (`α = 1` for `T_K`). So the eigenvalues are
`sigma k α a b`, and the number of zeros of the eigenfunctions is the same.
-/
import EichlerKernel.Filter
import Mathlib.MeasureTheory.Function.JacobianOneDim

namespace EichlerKernel

open MeasureTheory Filter Topology Function Finset
open scoped InnerProductSpace

/-! ### Unitary equivalence -/

/-- A list of eigenvalues is carried over by a unitary equivalence. -/
theorem EigenSeq.transfer {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] {T : H →L[ℝ] H} {T' : H' →L[ℝ] H'}
    {σ : ℕ → ℝ} {ψ : ℕ → H'} (h : EigenSeq T' σ ψ) (U : H ≃ₗᵢ[ℝ] H')
    (hU : ∀ u, U (T u) = T' (U u)) : EigenSeq T σ (U.symm ∘ ψ) where
  orth := h.orth.comp_linearIsometryEquiv U.symm
  eig n := U.injective (by simp [hU, h.eig])
  anti := h.anti
  pos := h.pos
  norm_le n u hu := by
    have h1 := h.norm_le n (U u) fun i hi => by
      have h2 := hu i hi
      rw [← U.inner_map_map] at h2
      simpa using h2
    rwa [← hU, U.norm_map, U.norm_map] at h1

/-! ### Substitutions -/

/-- The measure `ν` is the image under `φ` of `r² μ`, so that `f ↦ r · (f ∘ φ)` maps `L²(ν)`
isometrically onto `L²(μ)`. -/
structure IsSubst (μ ν : Measure ℝ) (φ r : ℝ → ℝ) : Prop where
  emb : MeasurableEmbedding φ
  meas : Measurable r
  pos : ∀ t, 0 < r t
  map_eq : ν = Measure.map φ (μ.withDensity fun t => ENNReal.ofReal (r t ^ 2))

/-- `(U f)(t) = r(t) f(φ(t))`. -/
def substFun (φ r f : ℝ → ℝ) (t : ℝ) : ℝ := r t * f (φ t)

namespace IsSubst

variable {μ ν : Measure ℝ} {φ r : ℝ → ℝ}

lemma meas_sq (h : IsSubst μ ν φ r) : Measurable fun t => ENNReal.ofReal (r t ^ 2) :=
  (h.meas.pow_const 2).ennreal_ofReal

lemma ae_iff (h : IsSubst μ ν φ r) {p : ℝ → Prop} : (∀ᵐ y ∂ν, p y) ↔ ∀ᵐ t ∂μ, p (φ t) := by
  rw [h.map_eq, h.emb.ae_map_iff, ae_withDensity_iff' h.meas_sq.aemeasurable]
  refine Filter.eventually_congr (.of_forall fun t => ?_)
  have := h.pos t
  simp [this.ne']

lemma integral_eq (h : IsSubst μ ν φ r) (f : ℝ → ℝ) :
    ∫ y, f y ∂ν = ∫ t, r t ^ 2 * f (φ t) ∂μ := by
  rw [h.map_eq, h.emb.integral_map, integral_withDensity_eq_integral_toReal_smul₀
    h.meas_sq.aemeasurable (.of_forall fun t => by simp)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

lemma integrable_iff (h : IsSubst μ ν φ r) {f : ℝ → ℝ} :
    Integrable f ν ↔ Integrable (fun t => r t ^ 2 * f (φ t)) μ := by
  rw [h.map_eq, h.emb.integrable_map_iff, integrable_withDensity_iff_integrable_smul₀'
    h.meas_sq.aemeasurable (.of_forall fun t => by simp)]
  refine integrable_congr (.of_forall fun t => ?_)
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, Function.comp]

lemma aesm_iff (h : IsSubst μ ν φ r) {f : ℝ → ℝ} :
    AEStronglyMeasurable f ν ↔ AEStronglyMeasurable (substFun φ r f) μ := by
  have hac : μ.withDensity (fun t => ENNReal.ofReal (r t ^ 2)) ≪ μ :=
    withDensity_absolutelyContinuous _ _
  have hac' : μ ≪ μ.withDensity (fun t => ENNReal.ofReal (r t ^ 2)) := by
    refine withDensity_absolutelyContinuous' h.meas_sq.aemeasurable (.of_forall fun t => ?_)
    have := h.pos t
    simp [this.ne']
  rw [h.map_eq, h.emb.aestronglyMeasurable_map_iff]
  constructor
  · intro h1
    exact h.meas.aestronglyMeasurable.mul (h1.mono_ac hac')
  · intro h1
    refine ((h.meas.inv.aestronglyMeasurable.mul h1).congr (.of_forall fun t => ?_)).mono_ac hac
    have := (h.pos t).ne'
    simp only [substFun, Pi.mul_apply, Pi.inv_apply, Function.comp]
    field_simp

theorem memLp_iff (h : IsSubst μ ν φ r) {f : ℝ → ℝ} :
    MemLp f 2 ν ↔ MemLp (substFun φ r f) 2 μ := by
  have h1 : ∀ {f : ℝ → ℝ}, AEStronglyMeasurable f ν →
      (MemLp f 2 ν ↔ MemLp (substFun φ r f) 2 μ) := by
    intro f hf
    rw [memLp_two_iff_integrable_sq hf, memLp_two_iff_integrable_sq (h.aesm_iff.1 hf),
      h.integrable_iff]
    refine integrable_congr (.of_forall fun t => ?_)
    simp only [substFun]
    ring
  exact ⟨fun hf => (h1 hf.aestronglyMeasurable).1 hf, fun hf =>
    (h1 (h.aesm_iff.2 hf.aestronglyMeasurable)).2 hf⟩

theorem integral_mul (h : IsSubst μ ν φ r) (f g : ℝ → ℝ) :
    ∫ t, substFun φ r f t * substFun φ r g t ∂μ = ∫ y, f y * g y ∂ν := by
  rw [h.integral_eq]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [substFun]
  ring

/-- The inverse substitution. -/
noncomputable def invFun (φ r g : ℝ → ℝ) : ℝ → ℝ := extend φ (fun t => (r t)⁻¹ * g t) 0

lemma subst_invFun (h : IsSubst μ ν φ r) (g : ℝ → ℝ) : substFun φ r (invFun φ r g) = g := by
  funext t
  rw [substFun, invFun, h.emb.injective.extend_apply, mul_inv_cancel_left₀ (h.pos t).ne']

/-- The substitution as a linear isometry. -/
noncomputable def isometry (h : IsSubst μ ν φ r) : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun f := (h.memLp_iff.1 (Lp.memLp f)).toLp (substFun φ r f)
  map_add' f g := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [h.ae_iff.1 (Lp.coeFn_add f g)] with t ht
    simp only [substFun, Pi.add_apply, ht, mul_add]
  map_smul' c f := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards [h.ae_iff.1 (Lp.coeFn_smul c f)] with t ht
    simp only [substFun, Pi.smul_apply, ht, smul_eq_mul, mul_left_comm]
  norm_map' f := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    change ‖(h.memLp_iff.1 (Lp.memLp f)).toLp (substFun φ r f)‖ ^ 2 = _
    rw [norm_sq_toLp, norm_sq_eq_integral]
    simpa only [sq] using h.integral_mul f f

lemma isometry_surjective (h : IsSubst μ ν φ r) : Surjective h.isometry := fun g => by
  have hg : MemLp (invFun φ r g) 2 ν := by
    rw [h.memLp_iff, h.subst_invFun]; exact Lp.memLp g
  refine ⟨hg.toLp _, Lp.ext ?_⟩
  refine ((h.memLp_iff.1 (Lp.memLp (hg.toLp _))).coeFn_toLp).trans ?_
  filter_upwards [h.ae_iff.1 hg.coeFn_toLp] with t ht
  rw [substFun, ht]
  exact congrFun (h.subst_invFun g) t

/-- **The unitary map** `(U f)(t) = r(t) f(φ(t))` of `L²(ν)` onto `L²(μ)`. -/
noncomputable def equiv (h : IsSubst μ ν φ r) : Lp ℝ 2 ν ≃ₗᵢ[ℝ] Lp ℝ 2 μ :=
  LinearIsometryEquiv.ofSurjective h.isometry h.isometry_surjective

theorem equiv_ae (h : IsSubst μ ν φ r) (f : Lp ℝ 2 ν) : h.equiv f =ᵐ[μ] substFun φ r f :=
  (h.memLp_iff.1 (Lp.memLp f)).coeFn_toLp

/-- The substitution carries the kernel operator of `K'` to the one of
`r(t) K'(φ(t), φ(s)) r(s)`. -/
theorem equiv_intOp [SFinite μ] [SFinite ν] (h : IsSubst μ ν φ r) {K K' : ℝ → ℝ → ℝ}
    (hK' : SqKer ν K') (hK : SqKer μ K) (hKK : ∀ t s, K t s = r t * K' (φ t) (φ s) * r s)
    (u : Lp ℝ 2 ν) : h.equiv (intOp ν K' u) = intOp μ K (h.equiv u) := by
  refine Lp.ext ?_
  filter_upwards [h.equiv_ae (intOp ν K' u), h.ae_iff.1 (intOp_ae hK' u),
    intOp_ae hK (h.equiv u)] with t h1 h2 h3
  rw [h1, h3, substFun, h2, h.integral_eq, integral_congr_mul (h.equiv_ae u), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [substFun, hKK]
  ring

end IsSubst

/-! ### Zeros after a substitution -/

/-- If `f(φ(t))` is `g(t)` up to a positive factor, for `φ` increasing and onto, then `f` has the
zeros and the signs of `g`. -/
lemma HasNodes.of_subst {f g φ χ r : ℝ → ℝ} {a b a' b' : ℝ} {n : ℕ} (h : HasNodes g a b n)
    (hφ : ∀ y ∈ Set.Icc a' b', φ y ∈ Set.Icc a b) (hφm : StrictMonoOn φ (Set.Icc a' b'))
    (hχ : ∀ t ∈ Set.Ioo a b, χ t ∈ Set.Ioo a' b' ∧ φ (χ t) = t) (hr : ∀ y ∈ Set.Icc a' b', 0 < r y)
    (hf : ∀ y ∈ Set.Icc a' b', f y = r y * g (φ y)) : HasNodes f a' b' n := by
  classical
  obtain ⟨S, s', hS, h1, h3, h2⟩ := h
  have hinj : Set.InjOn χ S := fun x hx y hy hxy => by
    rw [← (hχ x (h1 x hx).1).2, ← (hχ y (h1 y hy).1).2, hxy]
  have hmem : ∀ y ∈ Set.Icc a' b', (y ∈ S.image χ ↔ φ y ∈ S) := by
    intro y hy
    rw [mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; rwa [(hχ x (h1 x hx).1).2]
    · intro hx
      have h4 := hχ _ (h1 _ hx).1
      exact ⟨_, hx, hφm.injOn (Set.Ioo_subset_Icc_self h4.1) hy h4.2⟩
  refine ⟨S.image χ, s', by rw [card_image_of_injOn hinj, hS], ?_, h3, fun y hy hyS => ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    have h4 := hχ x (h1 x hx).1
    refine ⟨h4.1, ?_⟩
    rw [hf _ (Set.Ioo_subset_Icc_self h4.1), h4.2, (h1 x hx).2, mul_zero]
  · have h5 : sgn (S.image χ) y = sgn S (φ y) := by
      rw [sgn, sgn]
      congr 1
      rw [filter_image, card_image_of_injOn (hinj.mono (coe_subset.2 (filter_subset _ _)))]
      congr 1
      refine filter_congr fun x hx => ?_
      have h4 := hχ x (h1 x hx).1
      rw [← hφm.lt_iff_lt (Set.Ioo_subset_Icc_self h4.1) hy, h4.2]
    have h6 := h2 (φ y) (hφ y hy) (fun h => hyS ((hmem y hy).2 h))
    rw [h5, hf y hy]
    have := mul_pos (hr y hy) h6
    calc 0 < _ := this
      _ = _ := by ring

end EichlerKernel
