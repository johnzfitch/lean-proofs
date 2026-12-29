/-
"The Householder Seam is the Self-Cup of the Tautological Class", Lemma 4.1: `q([u]) = H(u)` is a
smooth embedding of the real projective space in the space of matrices.

The file puts the usual manifold structure on `ℝP^d`, given by the affine charts
`[u] ↦ (u_j / u_i)_{j ≠ i}`, and proves that `q` is a smooth embedding in the sense of Mathlib's
`Manifold.IsSmoothEmbedding`: a topological embedding that is, in suitable charts, the inclusion
`e ↦ (e, 0)` near every point. The statement holds for every class `C^n`, `n ≤ ω`.

The paper shows that the differential of `q` is injective at `[e₁]` and moves the point by the
orthogonal group. Here the local form is obtained from a left inverse: in the `i`-th chart the point
`[u]` is recovered from `M = H(u)` by `u_j / u_i = (I - M)_{ji} / (I - M)_{ii}`, which is analytic
near `H(u)`. If `r ∘ g = id` near `e₀`, the map `y ↦ y - g(r(y)) + Dg(r(y))` has the derivative `id`
at `g(e₀)`, so by the inverse function theorem it is a chart, and it maps `g(e)` to `Dg(e)`
(`isImmersionAt_of_leftInverse`).
-/
import HouseholderSeam.Projective
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

namespace HouseholderSeam

noncomputable section

open Set Topology Manifold ContDiff Module

/-! ### Immersions from left inverses -/

section LeftInverse

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- If a map `f : M → F` is in a chart `φ` given by a function `g` that is analytic at `φ(x)` and
has a left inverse `r` that is analytic at `f(x)`, then `f` is an immersion at `x`. The complement
is `ℝ^{dim F - dim E}`. -/
theorem isImmersionAt_of_leftInverse (n : ℕ∞ω) {f : M → F} {x : M} (hf : ContinuousAt f x)
    {φ : OpenPartialHomeomorph M E} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M)
    (hx : x ∈ φ.source) {g : E → F} (hg : ContDiffAt ℝ ω g (φ x))
    (hgf : ∀ e ∈ φ.target, f (φ.symm e) = g e) {r : F → E} (hr : ContDiffAt ℝ ω r (f x))
    (hrg : ∀ e ∈ φ.target, r (g e) = e) :
    IsImmersionAtOfComplement (Fin (finrank ℝ F - finrank ℝ E) → ℝ) 𝓘(ℝ, E) 𝓘(ℝ, F) n f x := by
  have := FiniteDimensional.complete ℝ F
  have ht : φ x ∈ φ.target := φ.map_source hx
  have hfx : f x = g (φ x) := by rw [← hgf _ ht, φ.left_inv hx]
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  rw [hfx] at hr
  set Dg := fderiv ℝ g (φ x)
  set Dr := fderiv ℝ r (g (φ x))
  have hDg : HasFDerivAt g Dg (φ x) := (hg.differentiableAt hω).hasFDerivAt
  have hDr : HasFDerivAt r Dr (g (φ x)) := (hr.differentiableAt hω).hasFDerivAt
  have hid : Dr.comp Dg = ContinuousLinearMap.id ℝ E := by
    refine (hDr.comp (φ x) hDg).unique ((hasFDerivAt_id (φ x)).congr_of_eventuallyEq ?_)
    filter_upwards [φ.open_target.mem_nhds ht] with e he using hrg e he
  have hid' : ∀ e, Dr (Dg e) = e := fun e => congrArg (fun T : E →L[ℝ] E => T e) hid
  -- the complement is the kernel of the derivative of the left inverse
  let K : Submodule ℝ F := LinearMap.ker (Dr : F →ₗ[ℝ] E)
  let P : F →L[ℝ] K := (ContinuousLinearMap.id ℝ F - Dg.comp Dr).codRestrict K fun v => by
    change Dr (v - Dg (Dr v)) = 0
    rw [map_sub, hid', sub_self]
  let L : (E × K) ≃L[ℝ] F := ContinuousLinearEquiv.equivOfInverse (Dg.coprod K.subtypeL)
    (Dr.prod P) (fun p => by
      have hp : Dr p.2.1 = 0 := p.2.2
      have h1 : Dr (Dg p.1 + p.2.1) = p.1 := by rw [map_add, hid', hp, add_zero]
      refine Prod.ext h1 (Subtype.ext ?_)
      change Dg p.1 + p.2.1 - Dg (Dr (Dg p.1 + p.2.1)) = p.2.1
      rw [h1, add_sub_cancel_left]) fun v => by
      change Dg (Dr v) + (v - Dg (Dr v)) = v
      rw [add_sub_cancel]
  -- the chart on the target
  let Ψ : F → F := fun y => y - g (r y) + Dg (r y)
  have hr0 : r (g (φ x)) = φ x := hrg _ ht
  have hΨ : ContDiffAt ℝ ω Ψ (g (φ x)) := by
    refine (contDiffAt_id.sub ?_).add (Dg.contDiff.contDiffAt.comp _ hr)
    exact ContDiffAt.comp _ (by rw [hr0]; exact hg) hr
  have hDΨ : HasFDerivAt Ψ ((ContinuousLinearEquiv.refl ℝ F : F ≃L[ℝ] F) : F →L[ℝ] F)
      (g (φ x)) := by
    have h1 : HasFDerivAt (fun y => g (r y)) (Dg.comp Dr) (g (φ x)) :=
      HasFDerivAt.comp _ (by rw [hr0]; exact hDg) hDr
    have h2 : HasFDerivAt (fun y => Dg (r y)) (Dg.comp Dr) (g (φ x)) :=
      Dg.hasFDerivAt.comp _ hDr
    refine (((hasFDerivAt_id _).sub h1).add h2).congr_fderiv ?_
    ext v; simp
  let e₀ := hΨ.toOpenPartialHomeomorph Ψ hDΨ hω
  have he₀ : g (φ x) ∈ e₀.source := hΨ.mem_toOpenPartialHomeomorph_source hDΨ hω
  let ψ := e₀.restrContDiff ℝ ω (by simp)
  have hψ : g (φ x) ∈ ψ.source := by
    refine ⟨he₀, hΨ, ?_⟩
    refine e₀.contDiffAt_symm (e₀.map_source he₀) (f₀' := ContinuousLinearEquiv.refl ℝ F) ?_ ?_
    · rw [e₀.left_inv he₀]; exact hDΨ
    · rw [e₀.left_inv he₀]; exact hΨ
  have hψm : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) n F := by
    refine StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ ?_
    refine mem_groupoid_of_pregroupoid.2 ⟨?_, ?_⟩
    · have h : ContDiffOn ℝ n ψ ψ.source :=
        (e₀.contDiffOn_restrContDiff_source ℝ (n := ω) (by simp)).of_le le_top
      simpa [contDiffPregroupoid, contDiffGroupoid] using h
    · have h : ContDiffOn ℝ n ψ.symm ψ.target :=
        (e₀.contDiffOn_restrContDiff_target ℝ (n := ω) (by simp)).of_le le_top
      simpa [contDiffPregroupoid, contDiffGroupoid] using h
  have hdim : finrank ℝ K = finrank ℝ (Fin (finrank ℝ F - finrank ℝ E) → ℝ) := by
    have h1 := L.toLinearEquiv.finrank_eq
    rw [finrank_prod] at h1
    rw [finrank_fin_fun]; omega
  refine IsImmersionAtOfComplement.trans_F ?_ (ContinuousLinearEquiv.ofFinrankEq hdim)
  refine IsImmersionAtOfComplement.mk_of_continuousAt hf L φ ψ hx (by rw [hfx]; exact hψ) hφ hψm ?_
  intro e he
  have he' : e ∈ φ.target := by simpa using he
  change Ψ (f (φ.symm e)) = Dg e + ((0 : K) : F)
  rw [hgf e he']
  change g e - g (r (g e)) + Dg (r (g e)) = _
  rw [hrg e he', sub_self, zero_add, Submodule.coe_zero, add_zero]

end LeftInverse

/-! ### The affine charts -/

variable {d : ℕ}

/-- The vector with the `i`-th coordinate `1` and the other coordinates `w`. -/
def ins (i : Fin (d + 1)) (w : Fin d → ℝ) : Fin (d + 1) → ℝ := i.insertNth 1 w

@[simp] lemma ins_same (i : Fin (d + 1)) (w : Fin d → ℝ) : ins i w i = 1 := by simp [ins]

@[simp] lemma ins_succAbove (i : Fin (d + 1)) (w : Fin d → ℝ) (k : Fin d) :
    ins i w (i.succAbove k) = w k := by simp [ins]

lemma ins_ne_zero (i : Fin (d + 1)) (w : Fin d → ℝ) : ins i w ≠ 0 := fun h => by
  have := congrFun h i
  rw [ins_same] at this; exact one_ne_zero this

lemma contDiff_ins (i : Fin (d + 1)) {n : ℕ∞ω} : ContDiff ℝ n (ins i : (Fin d → ℝ) → _) := by
  refine contDiff_pi.2 fun j => ?_
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · simpa using contDiff_const
  · simpa using contDiff_apply ℝ _ k

lemma continuous_ins (i : Fin (d + 1)) : Continuous (ins i : (Fin d → ℝ) → _) :=
  (contDiff_ins (n := 0) i).continuous

/-- The set of the lines `[u]` with `u_i ≠ 0`. -/
def affSource (i : Fin (d + 1)) : Set (RP (d + 1)) := {p | q p ∈ chart i}

lemma mk_mem_affSource {i : Fin (d + 1)} {u : Fin (d + 1) → ℝ} (hu : u ≠ 0) :
    Projectivization.mk ℝ u hu ∈ affSource i ↔ u i ≠ 0 := mk_mem_chart hu i

lemma isOpen_affSource (i : Fin (d + 1)) : IsOpen (affSource i) :=
  ((isCover_chart _).isOpen i).preimage continuous_q

/-- The affine coordinates `[u] ↦ (u_j / u_i)_{j ≠ i}`. -/
def affCoord (i : Fin (d + 1)) : RP (d + 1) → Fin d → ℝ :=
  Projectivization.lift (fun u k => u.1 (i.succAbove k) / u.1 i) fun a b t h => by
    have ht : t ≠ 0 := by
      rintro rfl; rw [zero_smul] at h; exact a.2 h
    funext k
    rw [h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ ht]

lemma affCoord_mk (i : Fin (d + 1)) {u : Fin (d + 1) → ℝ} (hu : u ≠ 0) (k : Fin d) :
    affCoord i (Projectivization.mk ℝ u hu) k = u (i.succAbove k) / u i := rfl

lemma ins_affCoord {i : Fin (d + 1)} {u : Fin (d + 1) → ℝ} (hu : u ≠ 0) (hi : u i ≠ 0) :
    ins i (affCoord i (Projectivization.mk ℝ u hu)) = (u i)⁻¹ • u := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · rw [ins_same, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hi]
  · rw [ins_succAbove, affCoord_mk, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- The `i`-th affine chart of `ℝP^d`, `[u] ↦ (u_j / u_i)_{j ≠ i}` on `u_i ≠ 0`. -/
def aff (i : Fin (d + 1)) : OpenPartialHomeomorph (RP (d + 1)) (Fin d → ℝ) where
  toFun := affCoord i
  invFun w := Projectivization.mk ℝ (ins i w) (ins_ne_zero i w)
  source := affSource i
  target := univ
  map_source' _ _ := trivial
  map_target' w _ := (mk_mem_affSource _).2 (by rw [ins_same]; exact one_ne_zero)
  left_inv' p hp := by
    induction p using Projectivization.ind with | _ u hu
    have hi := (mk_mem_affSource hu).1 hp
    refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ hu).2 ⟨(u i)⁻¹, ?_⟩
    exact (ins_affCoord hu hi).symm
  right_inv' w _ := by
    funext k
    rw [affCoord_mk, ins_same, ins_succAbove, div_one]
  open_source := isOpen_affSource i
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine (isQuotientMap_mk.continuousOn_isOpen_iff (isOpen_affSource i)).2 ?_
    refine continuousOn_pi.2 fun k => ContinuousOn.div ?_ ?_ fun u hu => ?_
    · exact ((continuous_apply _).comp continuous_subtype_val).continuousOn
    · exact ((continuous_apply _).comp continuous_subtype_val).continuousOn
    · exact (mk_mem_affSource u.2).1 hu
  continuousOn_invFun := by
    refine (isQuotientMap_mk.continuous.comp
      ((continuous_ins i).subtype_mk (ins_ne_zero i))).continuousOn

lemma exists_mem_affSource (p : RP (d + 1)) : ∃ i, p ∈ affSource i := (isCover_chart _).exists_mem _

/-- The manifold structure of `ℝP^d`, given by the affine charts. -/
instance : ChartedSpace (Fin d → ℝ) (RP (d + 1)) where
  atlas := range aff
  chartAt p := aff (exists_mem_affSource p).choose
  mem_chart_source p := (exists_mem_affSource p).choose_spec
  chart_mem_atlas _ := mem_range_self _

/-- The transition maps between the affine charts are analytic. -/
instance (n : ℕ∞ω) : IsManifold 𝓘(ℝ, Fin d → ℝ) n (RP (d + 1)) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  have h1 : ContDiffOn ℝ n (fun w k => ins i w (j.succAbove k) / ins i w j)
      {w : Fin d → ℝ | ins i w j ≠ 0} := by
    refine contDiffOn_pi.2 fun k => ContDiffOn.div ?_ ?_ fun w hw => hw
    · exact ((contDiff_apply ℝ _ _).comp (contDiff_ins i)).contDiffOn
    · exact ((contDiff_apply ℝ _ _).comp (contDiff_ins i)).contDiffOn
  refine h1.mono fun w hw => ?_
  have h2 : Projectivization.mk ℝ (ins i w) (ins_ne_zero i w) ∈ affSource j := by
    have h3 := hw.1
    exact h3.2
  exact (mk_mem_affSource _).1 h2

/-! ### The embedding -/

/-- `q([u]) = H(u)` as a map to the space `ℝ^{m × m}` of matrices. -/
def qMat (p : RP (d + 1)) : Fin (d + 1) → Fin (d + 1) → ℝ := (q p).1

/-- `H(u)` in the `i`-th affine chart. -/
def gAff (i : Fin (d + 1)) (w : Fin d → ℝ) : Fin (d + 1) → Fin (d + 1) → ℝ :=
  hou (ins i w)

lemma contDiff_gAff (i : Fin (d + 1)) {n : ℕ∞ω} : ContDiff ℝ n (gAff i : (Fin d → ℝ) → _) := by
  have hc : ∀ j, ContDiff ℝ n fun w : Fin d → ℝ => ins i w j := fun j =>
    (contDiff_apply ℝ _ j).comp (contDiff_ins i)
  refine contDiff_pi.2 fun j => contDiff_pi.2 fun k => ?_
  have h : (fun w : Fin d → ℝ => gAff i w j k) = fun w => (1 : Matrix _ _ ℝ) j k -
      2 / (∑ l, ins i w l * ins i w l) * (ins i w j * ins i w k) := by
    funext w; simp [gAff, hou, Matrix.vecMulVec_apply, dotProduct]
  rw [h]
  refine contDiff_const.sub (ContDiff.mul ?_ ((hc j).mul (hc k)))
  exact contDiff_const.div (ContDiff.sum fun l _ => (hc l).mul (hc l)) fun w =>
    (dot_self_pos (ins_ne_zero i w)).ne'

/-- The left inverse `M ↦ ((I - M)_{ji} / (I - M)_{ii})_{j ≠ i}` of `q` in the `i`-th chart. -/
def rAff (i : Fin (d + 1)) (M : Fin (d + 1) → Fin (d + 1) → ℝ) : Fin d → ℝ :=
  fun k => ((1 : Matrix _ _ ℝ) (i.succAbove k) i - M (i.succAbove k) i) /
    ((1 : Matrix _ _ ℝ) i i - M i i)

lemma rAff_gAff (i : Fin (d + 1)) (w : Fin d → ℝ) : rAff i (gAff i w) = w := by
  have h := dot_self_pos (ins_ne_zero i w)
  have h1 : ∀ j, (1 : Matrix _ _ ℝ) j i - gAff i w j i =
      2 / (ins i w ⬝ᵥ ins i w) * ins i w j := fun j => by
    simp [gAff, hou, Matrix.vecMulVec_apply]
  funext k
  rw [rAff, h1, h1, ins_same, ins_succAbove, mul_one]
  field_simp

/-- **Lemma 4.1**: `q : ℝP^d → Refl_{d+1}`, `q([u]) = H(u)`, is a smooth embedding in the space of
matrices: with the manifold structure of the affine charts it is a `C^n` embedding for every
`n ≤ ω`, in particular for `n = ∞`. -/
theorem isSmoothEmbedding_q (d : ℕ) (n : ℕ∞ω) :
    IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin (d + 1) → Fin (d + 1) → ℝ) n
      (qMat : RP (d + 1) → _) := by
  have hemb : IsEmbedding (qMat : RP (d + 1) → Fin (d + 1) → Fin (d + 1) → ℝ) :=
    (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : Refl (d + 1) → _)).comp
      (qHomeo (d + 1)).isEmbedding
  suffices h : IsImmersionOfComplement (Fin (finrank ℝ (Fin (d + 1) → Fin (d + 1) → ℝ) -
      finrank ℝ (Fin d → ℝ)) → ℝ) 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin (d + 1) → Fin (d + 1) → ℝ) n
      (qMat : RP (d + 1) → _) from ⟨h.isImmersion, hemb⟩
  intro p
  obtain ⟨i, hi⟩ := exists_mem_affSource p
  refine isImmersionAt_of_leftInverse n hemb.continuous.continuousAt (φ := aff i)
    (IsManifold.subset_maximalAtlas (mem_range_self i)) hi (contDiff_gAff i).contDiffAt
    (fun e _ => rfl) (r := rAff i) ?_ fun e _ => rAff_gAff i e
  refine contDiffAt_pi.2 fun k => ContDiffAt.div ?_ ?_ ?_
  · exact contDiffAt_const.sub (contDiff_apply_apply _ _ _).contDiffAt
  · exact contDiffAt_const.sub (contDiff_apply_apply _ _ _).contDiffAt
  · rw [Matrix.one_apply_eq, sub_ne_zero]
    exact fun h => hi h.symm

end

end HouseholderSeam
