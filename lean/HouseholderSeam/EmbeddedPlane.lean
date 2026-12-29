/-
"The Householder Seam is the Self-Cup of the Tautological Class", the example after
Corollary 10.1: a projective plane that is embedded in `ℝP⁴` in another way than as a linear plane,
and on which the classes `a` and `a²` are zero.

For `x² + y² + z² = 1` the paper takes the map `[x, y, z] ↦ (xy, xz, y² - z², 2yz)` from `ℝP²`
to `ℝ⁴` and regards `ℝ⁴` as an affine chart of `ℝP⁴`. Here the point of `ℝP⁴` is
`[x² + y² + z² : xy : xz : y² - z² : 2yz]`, for every vector `(x, y, z) ≠ 0`, and the chart is the
set of the points with first coordinate `1`. The file proves that this map is continuous and
injective, so it is an embedding of the closed nonorientable surface `ℝP²`, and that `a` and `a²`
pull back to zero along it. The reason is the one in the paper: on the chart the point has the
nonzero vector with first coordinate `1` as a continuous representative (`map_vector`).
-/
import HouseholderSeam.ProjectivePlanes

namespace HouseholderSeam

open Matrix Topology

/-- The vector `(x² + y² + z², xy, xz, y² - z², 2yz)` for `v = (x, y, z)`. -/
def embVec (v : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2, v 0 * v 1, v 0 * v 2, v 1 ^ 2 - v 2 ^ 2, 2 * (v 1 * v 2)]

lemma embVec_smul (c : ℝ) (v : Fin 3 → ℝ) : embVec (c • v) = c ^ 2 • embVec v := by
  ext i
  fin_cases i <;> simp [embVec] <;> ring

lemma embVec_zero_pos {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < embVec v 0 := by
  have h : embVec v 0 = v ⬝ᵥ v := by
    simp only [embVec, dotProduct, Fin.sum_univ_three, cons_val_zero]; ring
  rw [h]; exact dot_self_pos hv

lemma continuous_embVec : Continuous embVec := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (by fun_prop : Continuous fun v : Fin 3 → ℝ => v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)
  · exact (by fun_prop : Continuous fun v : Fin 3 → ℝ => v 0 * v 1)
  · exact (by fun_prop : Continuous fun v : Fin 3 → ℝ => v 0 * v 2)
  · exact (by fun_prop : Continuous fun v : Fin 3 → ℝ => v 1 ^ 2 - v 2 ^ 2)
  · exact (by fun_prop : Continuous fun v : Fin 3 → ℝ => 2 * (v 1 * v 2))

/-- The affine coordinates `(1, xy, xz, y² - z², 2yz) / (x² + y² + z²)` of the image of the point
`[x, y, z]`. -/
noncomputable def embAff : RP 3 → Fin 5 → ℝ :=
  Projectivization.lift (fun v => (embVec v.1 0)⁻¹ • embVec v.1) (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ t h
    have ht : t ≠ 0 := by
      rintro rfl
      exact ha (by simpa using h)
    simp only at h
    subst h
    rw [embVec_smul, Pi.smul_apply, smul_eq_mul, smul_smul]
    congr 1
    field_simp)

lemma embAff_mk (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    embAff (Projectivization.mk ℝ v hv) = (embVec v 0)⁻¹ • embVec v := rfl

/-- The paper's formula: for `x² + y² + z² = 1` the affine coordinates of the image of `[x, y, z]`
are `(xy, xz, y² - z², 2yz)`, after the first coordinate `1`. -/
theorem embAff_mk_of_unit (v : Fin 3 → ℝ) (hv : v ≠ 0) (h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    embAff (Projectivization.mk ℝ v hv) =
      ![1, v 0 * v 1, v 0 * v 2, v 1 ^ 2 - v 2 ^ 2, 2 * (v 1 * v 2)] := by
  have h0 : embVec v 0 = 1 := h
  rw [embAff_mk, h0, inv_one, one_smul, embVec, h]

/-- The image lies in the affine chart: the first coordinate is `1`. -/
lemma embAff_zero (p : RP 3) : embAff p 0 = 1 := by
  induction p using Projectivization.ind with | h v hv =>
  rw [embAff_mk, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ (embVec_zero_pos hv).ne']

lemma embAff_ne_zero (p : RP 3) : embAff p ≠ 0 := fun h => by
  have h1 := embAff_zero p
  rw [h] at h1
  exact zero_ne_one h1

lemma continuous_embAff : Continuous embAff := by
  refine isQuotientMap_mk.continuous_iff.2 ?_
  have hc : Continuous fun v : {u : Fin 3 → ℝ // u ≠ 0} => embVec v.1 :=
    continuous_embVec.comp continuous_subtype_val
  exact (((continuous_apply 0).comp hc).inv₀ fun v => (embVec_zero_pos v.2).ne').smul hc

/-- The map `[x, y, z] ↦ [x² + y² + z² : xy : xz : y² - z² : 2yz]` from `ℝP²` to `ℝP⁴`. -/
noncomputable def embPlane : C(RP 3, RP 5) :=
  ⟨fun p => Projectivization.mk ℝ (embAff p) (embAff_ne_zero p),
    isQuotientMap_mk.continuous.comp (continuous_embAff.subtype_mk embAff_ne_zero)⟩

lemma embPlane_mk (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    embPlane (Projectivization.mk ℝ v hv) =
      Projectivization.mk ℝ (embVec v) fun h => (embVec_zero_pos hv).ne' (by rw [h]; rfl) :=
  (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨_, rfl⟩

/-- If the images of `(x, y, z)` and `(x', y', z')` are proportional, the two vectors are
proportional. -/
lemma embVec_core {a x y z x' y' z' : ℝ} (hN : 0 < x ^ 2 + y ^ 2 + z ^ 2)
    (hN' : 0 < x' ^ 2 + y' ^ 2 + z' ^ 2)
    (h0 : a * (x' ^ 2 + y' ^ 2 + z' ^ 2) = x ^ 2 + y ^ 2 + z ^ 2) (h1 : a * (x' * y') = x * y)
    (h2 : a * (x' * z') = x * z) (h3 : a * (y' ^ 2 - z' ^ 2) = y ^ 2 - z ^ 2)
    (h4 : a * (2 * (y' * z')) = 2 * (y * z)) :
    (x * x' + y * y' + z * z') * x = (x ^ 2 + y ^ 2 + z ^ 2) * x' ∧
      (x * x' + y * y' + z * z') * y = (x ^ 2 + y ^ 2 + z ^ 2) * y' ∧
      (x * x' + y * y' + z * z') * z = (x ^ 2 + y ^ 2 + z ^ 2) * z' := by
  have ha : 0 ≤ a := by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) hN'
    linarith
  have hS : y ^ 2 + z ^ 2 = a * (y' ^ 2 + z' ^ 2) := by
    refine (sq_eq_sq₀ (by positivity) (mul_nonneg ha (by positivity))).1 ?_
    linear_combination (-(y ^ 2 - z ^ 2 + a * (y' ^ 2 - z' ^ 2))) * h3 -
      (2 * (y * z) + a * (2 * (y' * z'))) * h4
  have e11 : y ^ 2 = a * y' ^ 2 := by linear_combination (1 / 2 : ℝ) * hS - (1 / 2 : ℝ) * h3
  have e22 : z ^ 2 = a * z' ^ 2 := by linear_combination (1 / 2 : ℝ) * hS + (1 / 2 : ℝ) * h3
  have e00 : x ^ 2 = a * x' ^ 2 := by linear_combination -h0 - hS
  refine ⟨?_, ?_, ?_⟩
  · linear_combination x' * e00 - y' * h1 - z' * h2 + x' * h0
  · linear_combination -x' * h1 + y' * e11 - (1 / 2 : ℝ) * z' * h4 + y' * h0
  · linear_combination -x' * h2 - (1 / 2 : ℝ) * y' * h4 + z' * e22 + z' * h0

/-- The map is injective. -/
theorem embPlane_injective : Function.Injective embPlane := by
  intro p p' h
  induction p using Projectivization.ind with | h v hv =>
  induction p' using Projectivization.ind with | h v' hv' =>
  rw [embPlane_mk, embPlane_mk, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have hN := embVec_zero_pos hv
  obtain ⟨e0, e1, e2⟩ := embVec_core hN (embVec_zero_pos hv') (congrFun ha 0) (congrFun ha 1)
    (congrFun ha 2) (congrFun ha 3) (congrFun ha 4)
  symm
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨(v 0 * v' 0 + v 1 * v' 1 + v 2 * v' 2) / embVec v 0, ?_⟩
  ext j
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hN.ne', mul_comm (v' j)]
  fin_cases j
  · exact e0
  · exact e1
  · exact e2

/-- The map is an embedding. -/
theorem isEmbedding_embPlane : IsEmbedding embPlane :=
  have : T2Space (RP 5) := (qHomeo 5).symm.t2Space
  (embPlane.continuous.isClosedEmbedding embPlane_injective).isEmbedding

/-- The class `a` is zero on the embedded plane. -/
theorem map_embPlane_aRP : H1.map embPlane (aRP 5) = 0 := by
  have h : (qHomeo 5 : C(RP 5, Refl 5)).comp embPlane =
      reflFamily continuous_embAff embAff_ne_zero := rfl
  rw [aRP, ← H1.map_comp, h, map_vector]

/-- The example after **Corollary 10.1**: a projective plane that is embedded in another way need
not be an example. The map `[x, y, z] ↦ [x² + y² + z² : xy : xz : y² - z² : 2yz]` is an embedding
of `ℝP²` in `ℝP⁴`, its image lies in the affine chart of the points `[1 : u₁ : u₂ : u₃ : u₄]`,
and the classes `a` and `a²` are zero on it, although `ℝP²` is a closed surface that is not
orientable. -/
theorem embedded_plane :
    IsEmbedding embPlane ∧
    (∀ p, ∃ (u : Fin 5 → ℝ) (hu : u ≠ 0), u 0 = 1 ∧ embPlane p = Projectivization.mk ℝ u hu) ∧
    H1.map embPlane (aRP 5) = 0 ∧ H2.map embPlane (aRP 5).sq = 0 ∧
    IsClosedSurface (RP 3) ∧ ¬ IsClosedOrientableSurface (RP 3) :=
  ⟨isEmbedding_embPlane, fun p => ⟨embAff p, embAff_ne_zero p, embAff_zero p, rfl⟩,
    map_embPlane_aRP, by rw [← H1.sq_map, map_embPlane_aRP, H1.sq_zero], isClosedSurface_RP3,
    not_isClosedOrientableSurface_RP3⟩

end HouseholderSeam
