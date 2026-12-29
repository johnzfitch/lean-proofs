/-
"The Shadow Line", Definition 7.1 and Proposition 7.1: the Reeb flow on the circle fibres over
`ℂHⁿ`, and the foliation of a horosphere by horocycles (Proposition 1.1, Lemma 3.1 (3)).

The anti-de Sitter space `H₁^{2n+1}` is the set of the `z` with `form z z = -1`, and the Reeb flow
is `z ↦ e^{it} z`. It is a one-parameter group of maps of `H₁` that preserve the form
(`reeb_global`). It preserves the volume (`reeb_volume`), and each orbit is a fibre of
`H₁ → ℂHⁿ` with the period `2π` (`reeb_periodic`).

The volume of a subset `A` of `H₁` is, up to the constant factor `2n + 2`, the Lebesgue measure of
the cone `{s z : z ∈ A, 0 < s ≤ 1}`; this is the usual definition of the measure of a level set of
a quadratic form, and it needs no volume form.
-/
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import ShadowLine.Equidistant
import ShadowLine.HelixHorocycle

namespace ShadowLine

open Complex ComplexConjugate MeasureTheory Matrix

/-! ### The Reeb flow -/

section Reeb

variable {n : ℕ}

/-- **Definition 7.1**: the anti-de Sitter space `H₁^{2n+1}` in `ℂ^{1,n}`. -/
def adS (n : ℕ) : Set (Fin (n + 1) → ℂ) := {z | form z z = -1}

/-- The flow of the Reeb field `z ↦ iz` on the circle fibres of `H₁^{2n+1} → ℂHⁿ`. -/
noncomputable def reeb (t : ℝ) (z : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ := cexp (t * I) • z

lemma reeb_form (t : ℝ) (z w : Fin (n + 1) → ℂ) : form (reeb t z) (reeb t w) = form z w := by
  rw [reeb, reeb, form_smul_left, form_smul_right, ← mul_assoc, conj_mul', norm_exp_ofReal_mul_I]
  simp

/-- **Proposition 7.1** (1): the Reeb flow is defined on `H₁^{2n+1}` for all times. It is a
one-parameter group, it is the flow of the field `z ↦ iz`, and it preserves the form, so it consists
of isometries of the metric that the form induces. -/
theorem reeb_global : (∀ t, ∀ z ∈ adS n, reeb t z ∈ adS n) ∧
    (∀ z : Fin (n + 1) → ℂ, reeb 0 z = z) ∧
    (∀ s t (z : Fin (n + 1) → ℂ), reeb (s + t) z = reeb s (reeb t z)) ∧
    (∀ t (z : Fin (n + 1) → ℂ), HasDerivAt (fun t => reeb t z) (I • reeb t z) t) ∧
    ∀ t (z w : Fin (n + 1) → ℂ), form (reeb t z) (reeb t w) = form z w := by
  refine ⟨fun t z hz => (reeb_form t z z).trans hz, fun z => by simp [reeb], fun s t z => ?_,
    fun t z => ?_, reeb_form⟩
  · rw [reeb, reeb, reeb, smul_smul, ← exp_add, ofReal_add, add_mul]
  · have h1 : HasDerivAt (fun t : ℝ => cexp (t * I)) (I * cexp (t * I)) t := by
      have h2 := ((ofRealCLM.hasDerivAt (x := t)).mul_const I).cexp
      refine h2.congr_deriv ?_
      simp [mul_comm]
    exact (h1.smul_const z).congr_deriv (by rw [reeb, smul_smul])

/-- The Lebesgue measure of the cone over a subset of `H₁^{2n+1}`. Up to a constant factor this is
the volume of the subset. -/
noncomputable def coneVolume (A : Set (Fin (n + 1) → ℂ)) : ENNReal :=
  volume {w | ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∃ z ∈ A, w = (s : ℂ) • z}

lemma measurePreserving_reeb (t : ℝ) :
    MeasurePreserving (reeb t : (Fin (n + 1) → ℂ) → Fin (n + 1) → ℂ) := by
  have h1 : MeasurePreserving fun z : ℂ => cexp (t * I) * z := by
    have h2 := (rotation (Circle.exp t)).measurePreserving
    have h3 : (rotation (Circle.exp t) : ℂ → ℂ) = fun z : ℂ => cexp (t * I) * z := by
      funext z; rw [rotation_apply, Circle.coe_exp]
    rwa [h3] at h2
  exact volume_preserving_pi (fun _ : Fin (n + 1) => h1)

lemma reeb_neg (t : ℝ) (z : Fin (n + 1) → ℂ) : reeb (-t) (reeb t z) = z := by
  rw [← reeb_global.2.2.1, neg_add_cancel, reeb_global.2.1]

/-- **Proposition 7.1** (2): the Reeb flow preserves the volume of `H₁^{2n+1}`. -/
theorem reeb_volume (t : ℝ) (A : Set (Fin (n + 1) → ℂ)) :
    coneVolume (reeb t '' A) = coneVolume A := by
  have hn : ∀ z : Fin (n + 1) → ℂ, reeb t (reeb (-t) z) = z := fun z => by
    simpa using reeb_neg (-t) z
  let e : (Fin (n + 1) → ℂ) ≃ᵐ (Fin (n + 1) → ℂ) :=
    { toFun := reeb t
      invFun := reeb (-t)
      left_inv := reeb_neg t
      right_inv := hn
      measurable_toFun := (measurePreserving_reeb t).measurable
      measurable_invFun := (measurePreserving_reeb (-t)).measurable }
  have he : MeasurePreserving e := measurePreserving_reeb t
  rw [coneVolume, coneVolume, ← he.measure_preimage_equiv]
  congr 1
  ext w
  have hr : ∀ (s : ℂ) (z : Fin (n + 1) → ℂ), reeb t (s • z) = s • reeb t z := fun s z =>
    smul_comm _ _ _
  constructor
  · rintro ⟨s, h0, h1, _, ⟨z, hz, rfl⟩, h⟩
    refine ⟨s, h0, h1, z, hz, e.injective (Eq.trans h ?_)⟩
    exact (hr s z).symm
  · rintro ⟨s, h0, h1, z, hz, rfl⟩
    exact ⟨s, h0, h1, _, ⟨z, hz, rfl⟩, hr s z⟩

/-- **Proposition 7.1** (3): every orbit of the Reeb flow is a circle, traversed once in the time
`2π`, and it is the fibre of `H₁^{2n+1} → ℂHⁿ`: two points of `H₁` lie on the same orbit if and only
if they have the distance zero in `ℂHⁿ`. -/
theorem reeb_periodic {z : Fin (n + 1) → ℂ} (hz : z ∈ adS n) :
    (∀ s t, reeb s z = reeb t z ↔ ∃ k : ℤ, s = t + k * (2 * Real.pi)) ∧
    ∀ w ∈ adS n, (∃ t, w = reeb t z) ↔ hdist z w = 0 := by
  have hz0 : z ≠ 0 := fun h => by
    have h1 : form z z = -1 := hz
    rw [h] at h1; simp [form] at h1
  refine ⟨fun s t => ?_, fun w hw => ?_⟩
  · rw [reeb, reeb, smul_left_inj hz0, exp_eq_exp_iff_exists_int]
    refine exists_congr fun k => ⟨fun h => ?_, fun h => by rw [h]; push_cast; ring⟩
    have h1 := congrArg Complex.im h
    simpa using h1
  · constructor
    · rintro ⟨t, rfl⟩
      have h1 : ‖form z (reeb t z)‖ = 1 := by
        rw [reeb, form_smul_right, show form z z = -1 from hz, norm_mul, norm_exp_ofReal_mul_I]
        simp
      rw [hdist, h1, ← Real.cosh_zero, Real.arcosh_cosh le_rfl]
    · intro h
      have h1 : ‖form z w‖ = 1 := by rw [← cosh_hdist hz hw, h, Real.cosh_zero]
      have h2 : w + form z w • z = 0 := by
        refine eq_zero_of_null hz ?_ ?_
        · rw [form_add_right, form_smul_right, show form z z = -1 from hz]; ring
        · have h3 : conj (form z w) * form z w = 1 := by rw [conj_mul', h1]; simp
          rw [form_add_left, form_add_right, form_add_right, form_smul_left, form_smul_left,
            form_smul_right, form_smul_right, show form z z = -1 from hz,
            show form w w = -1 from hw, ← form_conj z w]
          linear_combination h3
      obtain ⟨t, ht⟩ := (norm_eq_one_iff (-form z w)).1 (by rw [norm_neg, h1])
      exact ⟨t, by rw [reeb, ht, neg_smul]; exact eq_neg_of_add_eq_zero_left h2⟩

end Reeb

/-! ### The horocycles of a horosphere -/

section Horosphere

variable {m : ℕ}

lemma siegel_add (U U' W W' : ℂ) (Z Z' : Fin (m + 1) → ℂ) :
    siegel U Z W + siegel U' Z' W' = siegel (U + U') (Z + Z') (W + W') := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · simp only [siegel, Pi.add_apply, Fin.cons_zero]; ring
  · simp only [siegel, Pi.add_apply, Fin.cons_zero, Fin.cons_succ]; ring
  · simp only [siegel, Pi.add_apply, Fin.cons_succ]

/-- The generator of the centre of the Heisenberg group: `v ↦ -i ⟨p_∞, v⟩ p_∞`. -/
noncomputable def centreGen (m : ℕ) : Matrix (Fin (m + 2 + 1)) (Fin (m + 2 + 1)) ℂ :=
  LinearMap.toMatrix'
    { toFun := fun v => (-I * form pInf v) • pInf
      map_add' := fun v w => by rw [form_add_right]; module
      map_smul' := fun c v => by rw [form_smul_right, RingHom.id_apply]; module }

lemma centreGen_mulVec (v : Fin (m + 2 + 1) → ℂ) :
    centreGen m *ᵥ v = (-I * form pInf v) • pInf := by
  rw [centreGen, LinearMap.toMatrix'_mulVec]; rfl

/-- **Proposition 1.1** and **Lemma 3.1** (3): the horosphere at the height `t` is foliated by
horocycles. The orbits `s ↦ (t, ζ, v + s)` of the centre of the Heisenberg group are horocycles with
the centre `p_∞`, they lie on the horosphere, and through each point of the horosphere passes
exactly one of them. -/
theorem horosphere_foliation (t : ℝ) :
    (∀ (ζ : Fin (m + 1) → ℂ) (v : ℝ), IsHorocycle pInf (fun s : ℝ => lift t ζ (v + s)) ∧
      ∀ s, lift t ζ (v + s) ∈ horosphere pInf (Real.log 2 - t)) ∧
    ∀ z ∈ horosphere (pInf : Fin (m + 2 + 1) → ℂ) (Real.log 2 - t),
      ∃! ζ : Fin (m + 1) → ℂ, ∃ (c : ℂ) (s : ℝ), ‖c‖ = 1 ∧ z = c • lift t ζ s := by
  refine ⟨fun ζ v => ⟨?_, fun s => (mem_horosphere_iff _ _ _ _).2 (by ring)⟩, fun z hz => ?_⟩
  · have hN2 : ∀ v : Fin (m + 2 + 1) → ℂ, centreGen m *ᵥ centreGen m *ᵥ v = 0 := fun v => by
      rw [centreGen_mulVec, centreGen_mulVec, form_smul_right, pInf_null.2]; simp
    have hNl : ∀ s : ℝ, form pInf (lift t ζ (v + s)) ≠ 0 := fun s => by
      rw [form_pInf]; simp
    refine isHorocycle_unip (N := centreGen m) ?_ ?_ ?_ pInf_null.1 pInf_null.2 ?_ ?_
    · refine Matrix.ext_of_mulVec_single fun i => ?_
      rw [pow_succ, sq, ← mulVec_mulVec, ← mulVec_mulVec, hN2, zero_mulVec]
    · intro h
      have h1 := centreGen_mulVec (lift t ζ (v + 0))
      rw [h, zero_mulVec, eq_comm, smul_eq_zero] at h1
      rcases h1 with h1 | h1
      · exact hNl 0 (by simpa using h1)
      · exact pInf_null.1 h1
    · intro v w
      rw [centreGen_mulVec, centreGen_mulVec, form_smul_left, form_smul_right, map_mul, map_neg,
        conj_I, form_conj]
      ring
    · rw [centreGen_mulVec, pInf_null.2]; simp
    · intro s
      refine ⟨1, norm_one, ?_⟩
      rw [one_smul, unip_mulVec, hN2, smul_zero, add_zero, centreGen_mulVec, form_pInf, lift, lift,
        pInf, siegel_smul, siegel_smul, siegel_smul, siegel_smul, siegel_add]
      congr 1
      · rw [ucoord, ucoord]; push_cast; ring
      · rw [smul_zero, smul_zero, add_zero]
      · ring
  · obtain ⟨c, t', ζ, v, hc, rfl⟩ := exists_coords hz.1
    have h1 : t' = t := by
      have h2 := hz.2
      rw [form_smul_right, norm_mul, hc, one_mul] at h2
      have h3 := (mem_horosphere_iff t' ζ v (Real.log 2 - t)).1 ⟨lift_point _ _ _, h2⟩
      linarith
    subst h1
    refine ⟨ζ, ⟨c, v, hc, rfl⟩, ?_⟩
    rintro ζ' ⟨c', s, hc', h⟩
    exact (coords_unique hc hc' h).2.1.symm

end Horosphere

end ShadowLine
