/-
"The Householder Seam is the Self-Cup of the Tautological Class", Lemmas 5.1 and 6.1: the axis line
of the reflector is the tautological line bundle, and the unit vectors in it form the double cover
`S^{m-1} → ℝP^{m-1}`.

* `axis_q`: the fibre of `q^*ℓ` over a line `p ∈ ℝP^{m-1}` is the line `p` itself, so `q^*ℓ` is the
  tautological line bundle;
* `axisTriv`, `axisTriv_transition`: the total space `{(H, v) : v ∈ ker(H + I)}` is a locally
  trivial line bundle over the space of reflectors; it is trivial over the chart `V_i`, by the frame
  `û^{(i)}`, and the change of frames is `ε_{ij} = sign(u_i u_j)`;
* `signTriv`, `isCoveringMap_ax`, `pivotHomeo`: the bundle of the unit `-1` eigenvectors is the
  double cover `S^{m-1} → Refl m`, `x ↦ H(x)`;
* `w1_eq_zero_of_frame`: a bundle with a global continuous frame has `w₁ = 0`, for instance the
  trivial bundle, which contains the axis line (the caution after Lemma 6.1).
-/
import HouseholderSeam.Bundle
import HouseholderSeam.Projective
import Mathlib.Topology.Covering.Basic

namespace HouseholderSeam

noncomputable section

open Matrix Set Topology Bundle

variable {m : ℕ}

/-- **Lemma 5.1**: `q^*ℓ` is the tautological line bundle: its fibre over the line `p` is `p`. -/
theorem axis_q (p : RP m) : axis m (q p) = p.submodule := by
  induction p using Projectivization.ind with | _ u hu
  rw [q_mk, axis_mk hu, Projectivization.submodule_mk]

lemma mem_axis_iff {H : Refl m} {v : Fin m → ℝ} : v ∈ axis m H ↔ H.1 *ᵥ v = -v := by
  rw [axis, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, add_eq_zero_iff_eq_neg]

/-- On the chart `V_i` a vector of the axis line is the multiple `(v · û^{(i)}) û^{(i)}`. -/
lemma eq_smul_sec {i : Fin m} {H : Refl m} (hH : H ∈ chart i) {v : Fin m → ℝ}
    (hv : v ∈ axis m H) : (v ⬝ᵥ sec i H) • sec i H = v := by
  have hs := sec_spec hH
  have hne : sec i H ≠ 0 := fun h => by
    have := hs.1; rw [h, zero_dotProduct] at this; exact zero_ne_one this
  rw [axis, hs.2.2, ker_hou_add_one hne, Submodule.mem_span_singleton] at hv
  obtain ⟨c, rfl⟩ := hv
  rw [smul_dotProduct, hs.1, smul_eq_mul, mul_one]

lemma sec_mem_axis {i : Fin m} {H : Refl m} (hH : H ∈ chart i) : sec i H ∈ axis m H :=
  mem_axis_iff.2 (sec_spec hH).2.1

/-! ### The line bundle -/

/-- The total space of the axis line, as a subspace of `Refl m × ℝ^m`. -/
abbrev AxisTotal (m : ℕ) : Type := {e : Refl m × (Fin m → ℝ) // e.2 ∈ axis m e.1}

/-- The projection of the axis line to the space of reflectors. -/
def axisProj (e : AxisTotal m) : Refl m := e.1.1

/-- **Lemma 6.1**: the trivialization of the axis line over the chart `V_i`, by the frame
`û^{(i)}`. -/
def axisTriv (i : Fin m) : Trivialization ℝ (axisProj : AxisTotal m → Refl m) where
  toFun e := (e.1.1, e.1.2 ⬝ᵥ sec i e.1.1)
  invFun p := open Classical in
    if h : p.1 ∈ chart i then ⟨(p.1, p.2 • sec i p.1), (axis m p.1).smul_mem _ (sec_mem_axis h)⟩
    else ⟨(p.1, 0), (axis m p.1).zero_mem⟩
  source := {e | axisProj e ∈ chart i}
  target := chart i ×ˢ univ
  map_source' e he := ⟨he, trivial⟩
  map_target' p hp := by
    rw [dite_eq_left hp.1]; exact hp.1
  left_inv' e he := by
    have he' : e.1.1 ∈ chart i := he
    rw [dite_eq_left he']
    exact Subtype.ext (Prod.ext rfl (eq_smul_sec he' e.2))
  right_inv' p hp := by
    rw [dite_eq_left hp.1]
    refine Prod.ext rfl ?_
    change (p.2 • sec i p.1) ⬝ᵥ sec i p.1 = p.2
    rw [smul_dotProduct, (sec_spec hp.1).1, smul_eq_mul, mul_one]
  open_source := ((isCover_chart m).isOpen i).preimage
    (continuous_fst.comp continuous_subtype_val)
  open_target := ((isCover_chart m).isOpen i).prod isOpen_univ
  continuousOn_toFun := by
    have h1 : Continuous fun e : AxisTotal m => e.1.1 := continuous_fst.comp continuous_subtype_val
    have h2 : Continuous fun e : AxisTotal m => e.1.2 := continuous_snd.comp continuous_subtype_val
    have h3 : ContinuousOn (fun e : AxisTotal m => sec i e.1.1) {e | axisProj e ∈ chart i} :=
      (continuousOn_sec i).comp h1.continuousOn fun _ h => h
    refine h1.continuousOn.prodMk (continuousOn_finsetSum _ fun k _ => ?_)
    exact (continuousOn_pi.1 h2.continuousOn k).mul (continuousOn_pi.1 h3 k)
  continuousOn_invFun := by
    refine continuousOn_iff_continuous_domRestrict.2 (IsInducing.subtypeVal.continuous_iff.2 ?_)
    have h3 : Continuous fun p : (chart i ×ˢ univ : Set (Refl m × ℝ)) => sec i p.1.1 :=
      (continuousOn_sec i).comp_continuous (continuous_fst.comp continuous_subtype_val)
        fun p => p.2.1
    refine ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).smul h3)).congr fun p => ?_
    simp only [Function.comp, Set.domRestrict_apply]
    rw [dite_eq_left p.2.1]
    rfl
  baseSet := chart i
  open_baseSet := (isCover_chart m).isOpen i
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- **Lemma 6.1**: the change of trivialization from `V_i` to `V_j` is the multiplication by the
pivot sign `ε_{ij} = sign(u_i u_j)`. -/
theorem axisTriv_transition {i j : Fin m} (e : AxisTotal m) (hi : axisProj e ∈ chart i)
    (hj : axisProj e ∈ chart j) :
    (axisTriv j e).2 = pm (pivot i j (axisProj e)) * (axisTriv i e).2 := by
  change e.1.2 ⬝ᵥ sec j (axisProj e) =
    pm (pivot i j (axisProj e)) * (e.1.2 ⬝ᵥ sec i (axisProj e))
  rw [sec_transition hi hj, dotProduct_smul, smul_eq_mul]

/-! ### The double cover -/

/-- `û^{(i)}(H(x)) = sign(x_i) x` on the sphere. -/
lemma sec_ax {x : Sph m} {i : Fin m} (hx : x.1 i ≠ 0) :
    sec i (ax x) = pm (sb (x.1 i)) • x.1.ofLp := by
  rw [ax, sec_mk x.ne_zero hx, x.dot, Real.sqrt_one, inv_one, one_smul, pm_sb hx]

/-- The `i`-th coordinate of `û^{(i)}` is positive. -/
lemma sec_pos {i : Fin m} {H : Refl m} (hH : H ∈ chart i) : 0 < sec i H i := by
  obtain ⟨x, rfl⟩ := surjective_ax H
  have hx := (ax_mem_chart x i).1 hH
  rw [sec_ax hx, Pi.smul_apply, smul_eq_mul, pm_sb_mul]
  exact abs_pos.2 hx

lemma sb_pm_mul (t : ZMod 2) {r : ℝ} (hr : 0 < r) : sb (pm t * r) = t := by
  rcases z2_cases t with rfl | rfl
  · rw [pm_zero, one_mul, sb_of_pos hr]
  · rw [pm_one, sb_of_neg (by linarith)]

/-- The unit vector `(-1)^t û^{(i)}(H)`. -/
def signedSec (i : Fin m) (p : Refl m × ZMod 2) (h : p.1 ∈ chart i) : Sph m :=
  Sph.mk (pm p.2 • sec i p.1) (by
    rw [smul_dotProduct, dotProduct_smul, (sec_spec h).1, smul_eq_mul, smul_eq_mul, mul_one,
      pm_mul_self])

lemma ax_signedSec (i : Fin m) (p : Refl m × ZMod 2) (h : p.1 ∈ chart i) :
    ax (signedSec i p h) = p.1 :=
  Subtype.ext ((hou_smul (pm_ne_zero _) _).trans (sec_spec h).2.2.symm)

/-- The trivialization of `S^{m-1} → Refl m` over the chart `V_i`: `x` corresponds to `H(x)` and the
sign of `x_i`. -/
def signTriv (i : Fin m) : Trivialization (ZMod 2) (ax : Sph m → Refl m) where
  toFun x := (ax x, sb (x.1 i))
  invFun p := open Classical in
    if h : p.1 ∈ chart i then signedSec i p h else (surjective_ax p.1).choose
  source := ax ⁻¹' chart i
  target := chart i ×ˢ univ
  map_source' x hx := ⟨hx, trivial⟩
  map_target' p hp := by
    rw [dite_eq_left hp.1, mem_preimage, ax_signedSec]; exact hp.1
  left_inv' x hx := by
    have hx' : ax x ∈ chart i := hx
    rw [dite_eq_left hx']
    refine Subtype.ext (WithLp.ofLp_injective 2 ?_)
    change pm (sb (x.1 i)) • sec i (ax x) = x.1.ofLp
    rw [sec_ax ((ax_mem_chart x i).1 hx), smul_smul, pm_mul_self, one_smul]
  right_inv' p hp := by
    rw [dite_eq_left hp.1]
    refine Prod.ext (ax_signedSec i p hp.1) ?_
    change sb (pm p.2 * sec i p.1 i) = p.2
    exact sb_pm_mul _ (sec_pos hp.1)
  open_source := ((isCover_chart m).isOpen i).preimage continuous_ax
  open_target := ((isCover_chart m).isOpen i).prod isOpen_univ
  continuousOn_toFun := by
    refine continuous_ax.continuousOn.prodMk (continuousOn_sb.comp ?_ fun x hx => ?_)
    · exact ((continuous_apply i).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).continuousOn
    · exact (ax_mem_chart x i).1 hx
  continuousOn_invFun := by
    refine continuousOn_iff_continuous_domRestrict.2 (IsInducing.subtypeVal.continuous_iff.2 ?_)
    have h3 : Continuous fun p : (chart i ×ˢ univ : Set (Refl m × ZMod 2)) => sec i p.1.1 :=
      (continuousOn_sec i).comp_continuous (continuous_fst.comp continuous_subtype_val)
        fun p => p.2.1
    have h4 : Continuous fun p : (chart i ×ˢ univ : Set (Refl m × ZMod 2)) => pm p.1.2 :=
      (continuous_of_discreteTopology (f := pm)).comp (continuous_snd.comp continuous_subtype_val)
    refine ((PiLp.continuous_toLp 2 _).comp (h4.smul h3)).congr fun p => ?_
    simp only [Function.comp, Set.domRestrict_apply]
    rw [dite_eq_left p.2.1]
    rfl
  baseSet := chart i
  open_baseSet := (isCover_chart m).isOpen i
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- **Lemma 6.1**: `S^{m-1} → Refl m ≅ ℝP^{m-1}`, `x ↦ H(x)`, is a covering map; its fibres are the
pairs `{x, -x}` by `ax_eq_iff`, so it is a double cover. -/
theorem isCoveringMap_ax : IsCoveringMap (ax : Sph m → Refl m) := fun H => by
  obtain ⟨i, hi⟩ := (isCover_chart m).exists_mem H
  exact (IsEvenlyCovered.of_trivialization (t := signTriv i) hi).to_isEvenlyCovered_preimage

/-- The bundle of the pivot signs: the pairs `(H, v)` of a reflector and a unit vector `v` with
`Hv = -v`. -/
abbrev PivotTotal (m : ℕ) : Type :=
  {e : Refl m × (Fin m → ℝ) // e.1.1 *ᵥ e.2 = -e.2 ∧ e.2 ⬝ᵥ e.2 = 1}

/-- **Lemma 6.1**: the bundle of the unit `-1` eigenvectors is the sphere `S^{m-1}`, with the
projection `x ↦ H(x)`. -/
def pivotHomeo (m : ℕ) : PivotTotal m ≃ₜ Sph m where
  toFun e := Sph.mk e.1.2 e.2.2
  invFun x := ⟨(ax x, x.1.ofLp), mem_axis_iff.1 (by
    rw [ax, axis_mk]; exact Submodule.mem_span_singleton_self _), x.dot⟩
  left_inv e := by
    obtain ⟨⟨H, v⟩, h1, h2⟩ := e
    refine Subtype.ext (Prod.ext ?_ rfl)
    obtain ⟨u, hu, rfl⟩ := H.exists_mk
    have h3 : v ∈ axis m (Refl.mk u hu) := mem_axis_iff.2 h1
    rw [axis_mk hu, Submodule.mem_span_singleton] at h3
    obtain ⟨c, rfl⟩ := h3
    refine Subtype.ext (hou_smul (fun h => ?_) u)
    simp [h] at h2
  right_inv _ := rfl
  continuous_toFun := ((PiLp.continuous_toLp 2 _).comp
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (continuous_ax.prodMk
    ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).subtype_mk _

/-- The projection of `PivotTotal m` corresponds to `x ↦ H(x)`. -/
theorem ax_pivotHomeo (e : PivotTotal m) : ax (pivotHomeo m e) = e.1.1 := by
  have h := congrArg (fun e : PivotTotal m => e.1.1) ((pivotHomeo m).left_inv e)
  exact h

/-! ### Bundles with a global frame -/

section Global

universe u

variable {X : Type u} [TopologicalSpace X] {n : Type} [Fintype n] [DecidableEq n] {N : ℕ}
  {E : X → Submodule ℝ (Fin N → ℝ)}

/-- A bundle with a global continuous orthonormal frame has `w₁ = 0`. -/
theorem w1_eq_zero_of_frame (F : Framing E n) {Q : X → Matrix (Fin N) n ℝ} (hc : Continuous Q)
    (hQ : ∀ x, (Q x)ᵀ * Q x = 1) (hE : ∀ x, LinearMap.range (Q x).mulVecLin = E x) :
    F.w1 = 0 := by
  let F' : Framing E n := ⟨PUnit, fun _ => univ, ⟨fun _ => isOpen_univ, fun _ => ⟨⟨⟩, trivial⟩⟩,
    fun _ => Q, fun _ => hc.continuousOn, fun _ x _ => hQ x, fun _ x _ => hE x⟩
  rw [F.w1_eq F']
  refine H1.mk_eq_zero_iff.2 ⟨PUnit, fun _ => univ, id, F'.cover, fun _ => subset_rfl, ?_⟩
  refine (isCob1_zero _).congr fun i j x hi hj => pm_injective ?_
  change pm 0 = pm (F'.toOBundle.bit i j x)
  rw [F'.toOBundle.pm_bit (i := i) (j := j) hi hj, pm_zero]
  change (1 : ℝ) = ((Q x)ᵀ * Q x).det
  rw [hQ, det_one]

/-- The caution after **Lemma 6.1**: the trivial bundle `Refl m × ℝ^m` contains the axis line, and
it has `w₁ = 0`. -/
theorem w1_trivial (F : Framing (fun _ : Refl m => (⊤ : Submodule ℝ (Fin m → ℝ))) (Fin m)) :
    F.w1 = 0 ∧ ∀ H, axis m H ≤ ⊤ :=
  ⟨w1_eq_zero_of_frame F (Q := fun _ => 1) continuous_const (fun _ => by simp) fun _ => by
    rw [mulVecLin_one, LinearMap.range_id], fun _ => le_top⟩

/-- The reflectors, applied to a fixed frame `Q₀` of `ℝ^m`, give a global frame `H Q₀`, so the
transported frame bundle has `w₁ = 0` (the content of Remark 6.1). -/
theorem w1_transported_frame {Q₀ : Matrix (Fin m) (Fin m) ℝ} (hQ : Q₀ᵀ * Q₀ = 1)
    (F : Framing (fun H : Refl m => LinearMap.range (H.1 * Q₀).mulVecLin) (Fin m)) : F.w1 = 0 := by
  refine w1_eq_zero_of_frame F (Q := fun H => H.1 * Q₀)
    (continuous_reflVal.matrix_mul continuous_const) (fun H => ?_) fun _ => rfl
  obtain ⟨u, hu, rfl⟩ := H.exists_mk
  change (hou u * Q₀)ᵀ * (hou u * Q₀) = 1
  rw [transpose_mul, hou_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (hou u), hou_mul_self,
    Matrix.one_mul, hQ]

end Global

end

end HouseholderSeam
