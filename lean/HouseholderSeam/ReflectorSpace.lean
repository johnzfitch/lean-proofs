/-
"The Householder Seam is the Self-Cup of the Tautological Class", Sections 4 to 6: the space of
Householder reflectors, its pivot charts and the pivot-sign cocycle.

`Refl m` is the reflector locus of Definition 4.1 with the topology of matrices. The chart `V_i` is
read off the matrix: `[u]` has `u_i ≠ 0` iff the entry `H_{ii}` is not `1`. The same holds for the
sign of `u_i u_j`, which is the sign of `(I - H)_{ij}`. The file proves

* that these signs, as elements of `ℤ/2`, are a locally constant cocycle (`isCocycle1_pivot`);
* that the sections `û^{(i)} = sign(u_i) u/‖u‖` are continuous on `V_i` and differ on `V_i ∩ V_j` by
  the factor `sign(u_i u_j)` (`sec_mk`, `sec_transition`; Lemma 6.1);
* that `S^{m-1} → Refl m`, `x ↦ H(x)`, is a quotient map with fibres `{x, -x}` (`isQuotientMap_ax`,
  `ax_eq_iff`).
-/
import HouseholderSeam.Cech
import HouseholderSeam.Reflector
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Basic.Real.Sign
import Mathlib.Topology.Instances.Matrix

namespace HouseholderSeam

open Matrix Set Topology

variable {m : ℕ}

/-! ### Signs as elements of `ℤ/2` -/

/-- The sign bit of a real number: `1` for negative numbers. -/
noncomputable def sb (t : ℝ) : ZMod 2 := if t < 0 then 1 else 0

/-- The character `x ↦ (-1)^x` of `ℤ/2`. -/
def pm (x : ZMod 2) : ℝ := (-1) ^ x.val

lemma z2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
lemma z2_add_self : ∀ x : ZMod 2, x + x = 0 := by decide

lemma pm_zero : pm 0 = 1 := by simp [pm]
lemma pm_one : pm 1 = -1 := by simp [pm, ZMod.val_one]

lemma pm_add (x y : ZMod 2) : pm (x + y) = pm x * pm y := by
  rcases z2_cases x with rfl | rfl <;> rcases z2_cases y with rfl | rfl <;>
    simp [z2_add_self, pm_zero, pm_one]

lemma pm_mul_self (x : ZMod 2) : pm x * pm x = 1 := by rw [← pm_add, z2_add_self, pm_zero]

lemma pm_ne_zero (x : ZMod 2) : pm x ≠ 0 := left_ne_zero_of_mul_eq_one (pm_mul_self x)

lemma pm_injective : Function.Injective pm := by
  intro x y h
  rcases z2_cases x with rfl | rfl <;> rcases z2_cases y with rfl | rfl <;>
    first | rfl | (rw [pm_zero, pm_one] at h; norm_num at h)

lemma sb_of_neg {t : ℝ} (ht : t < 0) : sb t = 1 := ite_eq_left ht
lemma sb_of_nonneg {t : ℝ} (ht : 0 ≤ t) : sb t = 0 := ite_eq_right (not_lt.2 ht)
lemma sb_of_pos {t : ℝ} (ht : 0 < t) : sb t = 0 := sb_of_nonneg ht.le

lemma sb_mul {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) : sb (s * t) = sb s + sb t := by
  rcases lt_or_gt_of_ne hs with hs | hs <;> rcases lt_or_gt_of_ne ht with ht | ht
  · rw [sb_of_neg hs, sb_of_neg ht, sb_of_pos (mul_pos_of_neg_of_neg hs ht), z2_add_self]
  · rw [sb_of_neg hs, sb_of_pos ht, sb_of_neg (mul_neg_of_neg_of_pos hs ht), add_zero]
  · rw [sb_of_pos hs, sb_of_neg ht, sb_of_neg (mul_neg_of_pos_of_neg hs ht), zero_add]
  · rw [sb_of_pos hs, sb_of_pos ht, sb_of_pos (mul_pos hs ht), add_zero]

lemma sb_neg {t : ℝ} (ht : t ≠ 0) : sb (-t) = sb t + 1 := by
  rcases lt_or_gt_of_ne ht with h | h
  · rw [sb_of_neg h, sb_of_pos (neg_pos.2 h), z2_add_self]
  · rw [sb_of_pos h, sb_of_neg (neg_neg_of_pos h), zero_add]

lemma pm_sb {t : ℝ} (ht : t ≠ 0) : pm (sb t) = Real.sign t := by
  rcases lt_or_gt_of_ne ht with h | h
  · rw [sb_of_neg h, Real.sign_of_neg h, pm_one]
  · rw [sb_of_pos h, Real.sign_of_pos h, pm_zero]

lemma pm_sb_mul (t : ℝ) : pm (sb t) * t = |t| := by
  rcases lt_or_ge t 0 with h | h
  · rw [sb_of_neg h, pm_one, abs_of_neg h, neg_one_mul]
  · rw [sb_of_nonneg h, pm_zero, abs_of_nonneg h, one_mul]

/-- The sign is locally constant away from zero. -/
lemma continuousOn_sb : ContinuousOn sb {t | t ≠ 0} := by
  intro t ht
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_or_gt_of_ne ht with h | h
  · refine continuousAt_const.congr (f := fun _ => 1) ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    exact (sb_of_neg hs).symm
  · refine continuousAt_const.congr (f := fun _ => 0) ?_
    filter_upwards [Ioi_mem_nhds h] with s hs
    exact (sb_of_pos hs).symm

/-! ### The space of reflectors -/

/-- **Definition 4.1**: the reflector locus `{H(u) : u ≠ 0} ⊂ O(m)`, with the topology of matrices.
-/
def Refl (m : ℕ) : Type := {H : Matrix (Fin m) (Fin m) ℝ // ∃ u, u ≠ 0 ∧ H = hou u}

instance : TopologicalSpace (Refl m) := inferInstanceAs (TopologicalSpace (Subtype _))
instance : T2Space (Refl m) := inferInstanceAs (T2Space (Subtype _))

/-- The reflector of a nonzero vector, as a point of `Refl m`. -/
noncomputable def Refl.mk (u : Fin m → ℝ) (hu : u ≠ 0) : Refl m := ⟨hou u, u, hu, rfl⟩

lemma Refl.exists_mk (H : Refl m) : ∃ u hu, H = Refl.mk u hu := by
  obtain ⟨_, u, hu, rfl⟩ := H
  exact ⟨u, hu, rfl⟩

lemma Refl.mk_eq_iff {u v : Fin m → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    Refl.mk u hu = Refl.mk v hv ↔ ∃ c : ℝ, c ≠ 0 ∧ v = c • u := by
  rw [← hou_eq_iff hu hv]; exact Subtype.ext_iff

lemma continuous_reflVal : Continuous (Subtype.val : Refl m → Matrix (Fin m) (Fin m) ℝ) :=
  continuous_subtype_val

lemma continuous_hou {X : Type*} [TopologicalSpace X] {u : X → Fin m → ℝ} (hu : Continuous u)
    (h0 : ∀ x, u x ≠ 0) : Continuous fun x => hou (u x) := by
  refine Continuous.sub continuous_const (Continuous.fun_smul ?_ ?_)
  · exact continuous_const.div (Continuous.dotProduct hu hu) fun x => (dot_self_pos (h0 x)).ne'
  · exact Continuous.matrix_vecMulVec hu hu

lemma Refl.continuous_mk {X : Type*} [TopologicalSpace X] {u : X → Fin m → ℝ} (hu : Continuous u)
    (h0 : ∀ x, u x ≠ 0) : Continuous fun x => Refl.mk (u x) (h0 x) :=
  Continuous.subtype_mk (continuous_hou hu h0) _

/-- The entry `(I - H)_{ij}`, which is `2u_iu_j/uᵀu` for `H = H(u)`. -/
def off (H : Refl m) (i j : Fin m) : ℝ := (1 - H.1) i j

lemma off_mk {u : Fin m → ℝ} (hu : u ≠ 0) (i j : Fin m) :
    off (Refl.mk u hu) i j = 2 / (u ⬝ᵥ u) * (u i * u j) := one_sub_hou_apply u i j

lemma continuous_off (i j : Fin m) : Continuous fun H : Refl m => off H i j :=
  (continuous_const.sub continuous_reflVal).matrix_elem i j

/-- The chart `V_i = {[u] : u_i ≠ 0}` of Lemma 6.1, read off the reflector: `H_{ii} ≠ 1`. -/
def chart (i : Fin m) : Set (Refl m) := {H | H.1 i i ≠ 1}

lemma mem_chart_iff {H : Refl m} {i : Fin m} : H ∈ chart i ↔ off H i i ≠ 0 := by
  rw [off, Matrix.sub_apply, one_apply_eq, sub_ne_zero]; exact ne_comm

lemma mk_mem_chart {u : Fin m → ℝ} (hu : u ≠ 0) (i : Fin m) :
    Refl.mk u hu ∈ chart i ↔ u i ≠ 0 := by
  rw [mem_chart_iff, off_mk]
  simp [(dot_self_pos hu).ne']

/-- The pivot sign `ε_{ij} = sign(u_i u_j)` of Lemma 6.1, as an element of `ℤ/2`: it is the sign bit
of `(I - H)_{ij} = 2u_iu_j/uᵀu`. -/
noncomputable def pivot (i j : Fin m) (H : Refl m) : ZMod 2 := sb (off H i j)

lemma pivot_mk {u : Fin m → ℝ} (hu : u ≠ 0) {i j : Fin m} (hi : u i ≠ 0) (hj : u j ≠ 0) :
    pivot i j (Refl.mk u hu) = sb (u i) + sb (u j) := by
  have h : (0 : ℝ) < 2 / (u ⬝ᵥ u) := div_pos two_pos (dot_self_pos hu)
  rw [pivot, off_mk, sb_mul h.ne' (mul_ne_zero hi hj), sb_of_pos h, zero_add, sb_mul hi hj]

/-- `(-1)^{ε_{ij}} = sign(u_i u_j)`. -/
lemma pm_pivot_mk {u : Fin m → ℝ} (hu : u ≠ 0) {i j : Fin m} (hi : u i ≠ 0) (hj : u j ≠ 0) :
    pm (pivot i j (Refl.mk u hu)) = Real.sign (u i * u j) := by
  rw [pivot_mk hu hi hj, ← sb_mul hi hj, pm_sb (mul_ne_zero hi hj)]

/-- The charts are an open cover. -/
theorem isCover_chart (m : ℕ) : IsCover (chart : Fin m → Set (Refl m)) := by
  refine ⟨fun i => ?_, fun H => ?_⟩
  · have : (chart i : Set (Refl m)) = (fun H => off H i i) ⁻¹' {0}ᶜ := by
      ext H; exact mem_chart_iff
    rw [this]
    exact isOpen_compl_singleton.preimage (continuous_off i i)
  · obtain ⟨u, hu, rfl⟩ := H.exists_mk
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    exact ⟨i, (mk_mem_chart hu i).2 hi⟩

/-- **Lemma 6.1**: the pivot signs are a locally constant cocycle on the cover by the charts. -/
theorem isCocycle1_pivot (m : ℕ) : IsCocycle1 (chart : Fin m → Set (Refl m)) pivot := by
  refine ⟨fun i j => ?_, fun i j l H hi hj hl => ?_⟩
  · refine continuousOn_sb.comp (continuous_off i j).continuousOn fun H hH => ?_
    obtain ⟨u, hu, rfl⟩ := H.exists_mk
    have hi := (mk_mem_chart hu i).1 hH.1
    have hj := (mk_mem_chart hu j).1 hH.2
    change off _ i j ≠ 0
    rw [off_mk]
    exact mul_ne_zero (div_pos two_pos (dot_self_pos hu)).ne' (mul_ne_zero hi hj)
  · obtain ⟨u, hu, rfl⟩ := H.exists_mk
    rw [mk_mem_chart] at hi hj hl
    rw [pivot_mk hu hi hj, pivot_mk hu hj hl, pivot_mk hu hi hl]
    generalize sb (u i) = p
    generalize sb (u j) = q
    generalize sb (u l) = r
    revert p q r; decide

/-! ### The local unit axis vectors -/

/-- The unit axis vector `û^{(i)}` over the chart `V_i`: the `i`-th column of `(I - H)/2 = ûûᵀ`,
normalized. See `sec_mk` for the formula of the paper. -/
noncomputable def sec (i : Fin m) (H : Refl m) : Fin m → ℝ :=
  fun j => off H j i / 2 / √(off H i i / 2)

/-- `û^{(i)} = sign(u_i) u/‖u‖`. -/
theorem sec_mk {u : Fin m → ℝ} (hu : u ≠ 0) {i : Fin m} (hi : u i ≠ 0) :
    sec i (Refl.mk u hu) = Real.sign (u i) • (√(u ⬝ᵥ u))⁻¹ • u := by
  have h := dot_self_pos hu
  have h1 : √(off (Refl.mk u hu) i i / 2) = |u i| / √(u ⬝ᵥ u) := by
    rw [off_mk, show 2 / (u ⬝ᵥ u) * (u i * u i) / 2 = u i ^ 2 / (u ⬝ᵥ u) by ring,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have h2 : √(u ⬝ᵥ u) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have h3 : √(u ⬝ᵥ u) * √(u ⬝ᵥ u) = u ⬝ᵥ u := Real.mul_self_sqrt h.le
  have h4 := pm_ne_zero (sb (u i))
  have h5 := pm_mul_self (sb (u i))
  ext j
  rw [sec, h1, off_mk, ← pm_sb hi, ← pm_sb_mul]
  simp only [Pi.smul_apply, smul_eq_mul]
  generalize √(u ⬝ᵥ u) = s at h2 h3
  rw [← h3]
  field_simp
  linear_combination -u j * h5

lemma continuousOn_sec (i : Fin m) : ContinuousOn (sec i) (chart i) := by
  refine continuousOn_pi.2 fun j => ContinuousOn.div ?_ ?_ fun H hH => ?_
  · exact ((continuous_off j i).div_const 2).continuousOn
  · exact ((continuous_off i i).div_const 2).sqrt.continuousOn
  · obtain ⟨u, hu, rfl⟩ := H.exists_mk
    have hi := (mk_mem_chart hu i).1 hH
    have h := dot_self_pos hu
    rw [off_mk]
    refine (Real.sqrt_pos.2 ?_).ne'
    have : 0 < u i * u i := mul_self_pos.2 hi
    positivity

/-- On `V_i` the vector `û^{(i)}` is a unit `-1` eigenvector of `H`, and `H = I - 2ûûᵀ`. -/
theorem sec_spec {i : Fin m} {H : Refl m} (hH : H ∈ chart i) :
    sec i H ⬝ᵥ sec i H = 1 ∧ H.1 *ᵥ sec i H = -sec i H ∧ H.1 = hou (sec i H) := by
  obtain ⟨u, hu, rfl⟩ := H.exists_mk
  have hi := (mk_mem_chart hu i).1 hH
  have h := dot_self_pos hu
  rw [sec_mk hu hi, ← pm_sb hi, smul_smul]
  have hc : pm (sb (u i)) * (√(u ⬝ᵥ u))⁻¹ ≠ 0 :=
    mul_ne_zero (pm_ne_zero _) (inv_ne_zero (Real.sqrt_pos.2 h).ne')
  refine ⟨?_, ?_, (hou_smul hc u).symm⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h3 : √(u ⬝ᵥ u) * √(u ⬝ᵥ u) = u ⬝ᵥ u := Real.mul_self_sqrt h.le
    have h2 := (Real.sqrt_pos.2 h).ne'
    have h5 := pm_mul_self (sb (u i))
    generalize √(u ⬝ᵥ u) = s at h2 h3
    rw [← h3]
    field_simp
    linear_combination h5
  · change hou u *ᵥ _ = _
    have : (pm (sb (u i)) * (√(u ⬝ᵥ u))⁻¹) • u ∈ LinearMap.ker (hou u + 1).mulVecLin := by
      rw [ker_hou_add_one hu]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
    rwa [LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, ← eq_neg_iff_add_eq_zero]
      at this

/-- **Lemma 6.1**: on `V_i ∩ V_j` the local axis vectors satisfy `û^{(j)} = ε_{ij} û^{(i)}` with
`ε_{ij} = sign(u_i u_j)`. -/
theorem sec_transition {i j : Fin m} {H : Refl m} (hi : H ∈ chart i) (hj : H ∈ chart j) :
    sec j H = pm (pivot i j H) • sec i H := by
  obtain ⟨u, hu, rfl⟩ := H.exists_mk
  rw [mk_mem_chart] at hi hj
  rw [sec_mk hu hi, sec_mk hu hj, pivot_mk hu hi hj, pm_add, ← pm_sb hi, ← pm_sb hj,
    smul_smul (pm _ * pm _), show pm (sb (u i)) * pm (sb (u j)) * pm (sb (u i)) = pm (sb (u j)) by
      linear_combination pm (sb (u j)) * pm_mul_self (sb (u i))]

/-! ### The sphere of unit vectors over the space of reflectors -/

/-- The unit sphere `S^{m-1}` in `ℝ^m`. -/
abbrev Sph (m : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1

lemma Sph.dot (x : Sph m) : x.1.ofLp ⬝ᵥ x.1.ofLp = 1 := by
  have h : ‖x.1‖ = 1 := by simp
  have h2 := EuclideanSpace.inner_eq_star_dotProduct x.1 x.1
  rw [star_trivial, real_inner_self_eq_norm_sq, h, one_pow] at h2
  exact h2.symm

lemma Sph.ne_zero (x : Sph m) : x.1.ofLp ≠ 0 := fun h => by
  have := x.dot; rw [h, zero_dotProduct] at this; exact zero_ne_one this

/-- A unit vector as a point of the sphere. -/
def Sph.mk (u : Fin m → ℝ) (hu : u ⬝ᵥ u = 1) : Sph m :=
  ⟨WithLp.toLp 2 u, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, ← hu]
    simp [dotProduct, sq]⟩

/-- The map `S^{m-1} → Refl m`, `x ↦ H(x)`. -/
noncomputable def ax (x : Sph m) : Refl m := Refl.mk x.1.ofLp x.ne_zero

lemma continuous_ax : Continuous (ax : Sph m → Refl m) :=
  Refl.continuous_mk ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val) _

lemma ax_mem_chart (x : Sph m) (i : Fin m) : ax x ∈ chart i ↔ x.1 i ≠ 0 := mk_mem_chart _ i

lemma pivot_ax {x : Sph m} {i j : Fin m} (hi : x.1 i ≠ 0) (hj : x.1 j ≠ 0) :
    pivot i j (ax x) = sb (x.1 i) + sb (x.1 j) := pivot_mk _ hi hj

lemma ax_neg (x : Sph m) : ax (-x) = ax x := Subtype.ext (hou_neg _)

/-- The fibres of `S^{m-1} → Refl m` are the pairs `{x, -x}`. -/
theorem ax_eq_iff {x y : Sph m} : ax x = ax y ↔ y = x ∨ y = -x := by
  constructor
  · intro h
    obtain ⟨c, hc, h⟩ := (Refl.mk_eq_iff _ _).1 h
    have h1 := y.dot
    rw [h, smul_dotProduct, dotProduct_smul, x.dot, smul_eq_mul, smul_eq_mul, mul_one] at h1
    rcases mul_self_eq_one_iff.1 h1 with rfl | rfl
    · left; ext i; simpa using congrFun h i
    · right; ext i; simpa using congrFun h i
  · rintro (rfl | rfl)
    · rfl
    · exact (ax_neg x).symm

lemma surjective_ax : Function.Surjective (ax : Sph m → Refl m) := by
  intro H
  obtain ⟨u, hu, rfl⟩ := H.exists_mk
  have h := dot_self_pos hu
  refine ⟨Sph.mk ((√(u ⬝ᵥ u))⁻¹ • u) ?_, ?_⟩
  · exact (((unit_eigenvector_iff hu _).2 (Or.inl rfl)).2)
  · exact Subtype.ext (hou_smul (inv_ne_zero (Real.sqrt_pos.2 h).ne') u)

instance : CompactSpace (Refl m) := surjective_ax.compactSpace continuous_ax

/-- `S^{m-1} → Refl m` is a quotient map: a continuous surjection from a compact space to a
Hausdorff space. -/
theorem isQuotientMap_ax : IsQuotientMap (ax : Sph m → Refl m) :=
  continuous_ax.isClosedMap.isQuotientMap continuous_ax surjective_ax

lemma ax_sec {i : Fin m} {H : Refl m} (hH : H ∈ chart i) :
    ax (Sph.mk (sec i H) (sec_spec hH).1) = H := Subtype.ext (sec_spec hH).2.2.symm

end HouseholderSeam
