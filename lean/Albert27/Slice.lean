/-
"Albert 27", Sections 2 and 3: Definition 2.1, Proposition 2.2, Theorem 2.4 and Theorem 3.1.

`J = ℝe ⊕ V` is the unitization of a carrier. The groups are `Aut(J)`, the identity component
`Str₀(J)` of the group of norm isometries and the identity component `Str(J)°` of the group of norm
similarities. We prove that `Str₀(J)` acts transitively on the slice `M = {x ∈ Ω : N(x) = 1}` with
isotropy group `Aut(J) ∩ Str₀(J)` at the unit, that the tangent space of `M` at the unit is `V`, and
that `Str(J)° ≅ ℝ_{>0} × Str₀(J)`.

The paper quotes the transitivity of the structure group on the cone. Here the operators
`U_a = 2L_a² - L_{a∘a}`, `a = Σ λᵢ^{t/2} pᵢ`, give a curve of norm isometries from 1 to an operator
that maps the unit to `x = Σ λᵢpᵢ`. That the isotropy group consists of automorphisms follows from
`N(1+tz) = 1 + t tr z + t² S(z) + t³ N(z)`. That `Str₀(J)` preserves the cone follows because the
cone is open and closed in `{N = 1}`.
-/
import Albert27.Cone
import Albert27.Envelope
import Albert27.GroupTopology
import Albert27.Reconstruction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.GroupTheory.GroupAction.Quotient

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)

noncomputable section

attribute [local instance] glTop

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-! ### The groups -/

section Groups

variable {E : EiconalAlgebra ℝ V}

variable (E) in
/-- The group of norm isometries `{g ∈ GL(J) : N(gz) = N(z)}`. -/
def normGroup : Subgroup (E.J ≃ₗ[ℝ] E.J) where
  carrier := {g | ∀ z, E.norm (g z) = E.norm z}
  mul_mem' {g h} hg hh z := (hg (h z)).trans (hh z)
  one_mem' _ := rfl
  inv_mem' {g} hg z := by
    have h := hg (g.symm z)
    rw [g.apply_symm_apply] at h
    exact h.symm

lemma mem_normGroup {g : E.J ≃ₗ[ℝ] E.J} : g ∈ normGroup E ↔ ∀ z, E.norm (g z) = E.norm z := Iff.rfl

lemma norm_one : E.norm 1 = 1 := by simp [EiconalAlgebra.norm, MetricAlgebra.C, MetricAlgebra.c]

lemma norm_smul (a : ℝ) (z : E.J) : E.norm (a • z) = a ^ 3 * E.norm z := by
  simp only [EiconalAlgebra.norm, J.smul_re, J.smul_im, MetricAlgebra.C, MetricAlgebra.c, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The multiplier of a norm similarity is not 0. -/
lemma multiplier_ne_zero {g : E.J ≃ₗ[ℝ] E.J} {c : ℝ} (h : ∀ z, E.norm (g z) = c * E.norm z) :
    c ≠ 0 := by
  rintro rfl
  have h1 := h (g.symm 1)
  rw [g.apply_symm_apply, norm_one, zero_mul] at h1
  exact one_ne_zero h1

variable (E) in
/-- The group of norm similarities `{g ∈ GL(J) : N(gz) = χ(g)N(z)}`. The multiplier is
`χ(g) = N(g1)`. -/
def simGroup : Subgroup (E.J ≃ₗ[ℝ] E.J) where
  carrier := {g | ∃ c, ∀ z, E.norm (g z) = c * E.norm z}
  mul_mem' {g h} := by
    rintro ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c * d, fun z => (hc (h z)).trans (by rw [hd, mul_assoc])⟩
  one_mem' := ⟨1, fun z => (one_mul _).symm⟩
  inv_mem' {g} := by
    rintro ⟨c, hc⟩
    refine ⟨c⁻¹, fun z => ?_⟩
    have h := hc (g.symm z)
    rw [g.apply_symm_apply] at h
    change E.norm (g.symm z) = _
    rw [h, inv_mul_cancel_left₀ (multiplier_ne_zero hc)]

lemma multiplier_eq {g : E.J ≃ₗ[ℝ] E.J} (hg : g ∈ simGroup E) (z : E.J) :
    E.norm (g z) = E.norm (g 1) * E.norm z := by
  obtain ⟨c, hc⟩ := hg
  rw [hc, hc 1, norm_one, mul_one]

lemma multiplier_ne {g : E.J ≃ₗ[ℝ] E.J} (hg : g ∈ simGroup E) : E.norm (g 1) ≠ 0 :=
  multiplier_ne_zero (multiplier_eq hg)

lemma normGroup_le : normGroup E ≤ simGroup E := fun _ hg => ⟨1, fun z => by rw [hg, one_mul]⟩

variable (E) in
/-- Definition 2.1: `Str₀(J)`, the identity component of the group of norm isometries. For the
Albert algebra the paper calls it `E₆₍₋₂₆₎`. -/
def str0 : Subgroup (E.J ≃ₗ[ℝ] E.J) := idComp (normGroup E)

variable (E) in
/-- Definition 2.1: `Str(J)°`, the identity component of the group of norm similarities. -/
def strComp : Subgroup (E.J ≃ₗ[ℝ] E.J) := idComp (simGroup E)

lemma str0_le : str0 E ≤ normGroup E := idComp_le _

lemma strComp_le : strComp E ≤ simGroup E := idComp_le _

lemma str0_le_strComp : str0 E ≤ strComp E := idComp_mono normGroup_le

variable (E) in
/-- The determinant-one slice `M = {x ∈ Ω : N(x) = 1}`. -/
def slice : Set E.J := {x | x ∈ cone E ∧ E.norm x = 1}

/-! ### Continuity of the norm -/

lemma norm_formula (z : E.J) : E.norm z = J.reL E z ^ 3 -
    J.reL E z / 2 * E.B (J.imL E z) (J.imL E z) +
      3⁻¹ * E.B (E.mul (J.imL E z) (J.imL E z)) (J.imL E z) := rfl

lemma continuous_norm_comp [FiniteDimensional ℝ V] {X : Type*} [TopologicalSpace X] {f : X → E.J}
    (hf : WCont f) : Continuous fun t => E.norm (f t) := by
  have h1 : Continuous fun t => J.reL E (f t) := hf _
  have h2 : WCont fun t => J.imL E (f t) := hf.map _
  have h3 := h2.form h2 E.B
  have h4 := (h2.bilin h2 E.mul).form h2 E.B
  simp only [norm_formula]
  exact ((h1.pow 3).sub ((h1.div_const 2).mul h3)).add (continuous_const.mul h4)

lemma wcont_gl (z : E.J) : WCont fun g : E.J ≃ₗ[ℝ] E.J => g z := fun φ => continuous_entry φ z

/-! ### The isotropy group of the unit -/

lemma norm_one_add (t : ℝ) (z : E.J) :
    E.norm (1 + t • z) = 1 + t * E.tr z + t ^ 2 * E.quadTrace z + t ^ 3 * E.norm z := by
  simp only [EiconalAlgebra.norm, quadTrace, tr_apply, J.add_re, J.one_re, J.smul_re, J.add_im,
    J.one_im, J.smul_im, zero_add, map_smul, LinearMap.smul_apply, smul_eq_mul, MetricAlgebra.C,
    MetricAlgebra.c]
  ring

/-- A norm isometry that fixes the unit preserves the trace and the quadratic trace. -/
lemma tr_eq_of_fix {g : E.J ≃ₗ[ℝ] E.J} (hg : g ∈ normGroup E) (h1 : g 1 = 1) (z : E.J) :
    E.tr (g z) = E.tr z ∧ E.quadTrace (g z) = E.quadTrace z := by
  have key : ∀ t : ℝ, t * E.tr (g z) + t ^ 2 * E.quadTrace (g z) =
      t * E.tr z + t ^ 2 * E.quadTrace z := fun t => by
    have h := hg (1 + t • z)
    rw [map_add, map_smul, h1, norm_one_add, norm_one_add, hg z] at h
    linear_combination h
  have k1 := key 1
  have k2 := key (-1)
  constructor
  · linear_combination (1 / 2 : ℝ) * k1 - (1 / 2 : ℝ) * k2
  · linear_combination (1 / 2 : ℝ) * k1 + (1 / 2 : ℝ) * k2

end Groups

section Carrier

variable {E : EiconalAlgebra ℝ V} (hE : IsCarrier E)

include hE

/-- `{g : N ∘ g = N, g1 = 1} = Aut(J)`. -/
theorem IsCarrier.fix_one_iff {g : E.J ≃ₗ[ℝ] E.J} :
    g ∈ normGroup E ∧ g 1 = 1 ↔ g ∈ JAut E := by
  constructor
  · rintro ⟨hg, h1⟩
    have hre : ∀ z, (g z).re = z.re := fun z => by
      have := (tr_eq_of_fix hg h1 z).1
      rw [tr_apply, tr_apply] at this
      linarith
    have hq : ∀ z, E.B (g z).im (g z).im = E.B z.im z.im := fun z => by
      have := (tr_eq_of_fix hg h1 z).2
      rw [quadTrace, quadTrace, hre] at this
      linarith
    let G : V →ₗ[ℝ] V := J.imL E ∘ₗ g.toLinearMap ∘ₗ J.ofV E
    have hG : ∀ x, g (J.ofV E x) = J.ofV E (G x) := fun x => by
      ext
      · rw [hre, J.ofV_re, J.ofV_re]
      · rfl
    have hB : ∀ x, E.B (G x) (G x) = E.B x x := fun x => hq (J.ofV E x)
    have hB' : ∀ x y, E.B (G x) (G y) = E.B x y := fun x y => by
      have h := hB (x + y)
      simp only [map_add, LinearMap.add_apply] at h
      rw [hB, hB] at h
      linarith [E.symm (G y) (G x), E.symm y x]
    have hN : ∀ x, E.norm (J.ofV E x) = E.C x := fun x => by simp [EiconalAlgebra.norm]
    have hC : ∀ x, E.C (G x) = E.C x := fun x => by
      rw [← hN, ← hG, hg, hN]
    have hc : ∀ x y z, E.c (G x) (G y) (G z) = E.c x y z := fun x y z => by
      rw [tensor_polar, tensor_polar x]
      simp only [← map_add, hC]
    have hs : ∀ v, ∃ u, G u = v := fun v => by
      refine ⟨(g.symm (J.ofV E v)).im, ?_⟩
      have h : g.symm (J.ofV E v) = J.ofV E (g.symm (J.ofV E v)).im := by
        ext
        · rw [← hre, g.apply_symm_apply, J.ofV_re, J.ofV_re]
        · rfl
      have h2 := hG (g.symm (J.ofV E v)).im
      rw [← h, g.apply_symm_apply] at h2
      exact (J.ofV_injective h2).symm
    have hm : ∀ x y, G (E.mul x y) = E.mul (G x) (G y) := fun x y => by
      rw [← sub_eq_zero]
      refine hE.nondeg.1 _ fun v => ?_
      obtain ⟨u, rfl⟩ := hs v
      rw [map_sub, LinearMap.sub_apply, hB']
      change E.c x y u - E.c (G x) (G y) (G u) = 0
      rw [hc, sub_self]
    have hg' : ∀ z, g z = ⟨z.re, G z.im⟩ := fun z => by
      conv_lhs => rw [J.eq_add z, map_add, map_smul, h1, hG]
      ext <;> simp
    intro z w
    rw [hg', hg' z, hg' w]
    ext
    · simp only [J.mul_re, hB']
    · simp only [J.mul_im, map_add, map_smul, hm]
  · intro hg
    refine ⟨fun z => ?_, jaut_one hg⟩
    obtain ⟨φ, hφ⟩ := hE.extendHom_surjective ⟨g, hg⟩
    have h : g z = ⟨z.re, φ.1 z.im⟩ := by
      rw [← extend_apply (E := E) φ.1 z]
      exact congrArg (fun ψ : JAut E => ψ.1 z) hφ.symm
    rw [h]
    simp only [EiconalAlgebra.norm]
    rw [Aut.form φ.2, Aut.cubic φ.2]

lemma IsCarrier.jaut_le : JAut E ≤ normGroup E := fun _ hg => (hE.fix_one_iff.2 hg).1

/-! ### Transitivity on the slice -/

omit hE in
/-- The entries of `U_{a(t)}` are continuous in `t`. -/
lemma continuous_scale {X : Type*} [TopologicalSpace X] (f : Frame E) {a₁ a₂ a₃ : X → ℝ}
    (c₁ : Continuous a₁) (c₂ : Continuous a₂) (c₃ : Continuous a₃) (h₁ : ∀ t, a₁ t ≠ 0)
    (h₂ : ∀ t, a₂ t ≠ 0) (h₃ : ∀ t, a₃ t ≠ 0) :
    Continuous fun t => scaleE f (h₁ t) (h₂ t) (h₃ t) := by
  refine continuous_gl.2 fun φ z => ?_
  obtain ⟨x₁, x₂, x₃, u, hu, v, hv, w, hw, rfl⟩ := exists_pv f z
  simp only [scaleE_apply]
  rw [funext fun t => congrArg φ (scaleJ_pv (a₁ t) (a₂ t) (a₃ t) x₁ x₂ x₃ hu hv hw)]
  simp only [pv, diagJ, map_add, map_smul, smul_eq_mul]
  fun_prop

omit hE in
/-- For `λ₁λ₂λ₃ = 1` and `λᵢ > 0` some element of `Str₀(J)` maps the unit to `Σ λᵢpᵢ`. -/
lemma exists_str0 (f : Frame E) {l₁ l₂ l₃ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂) (h₃ : 0 < l₃)
    (h : l₁ * l₂ * l₃ = 1) : ∃ g ∈ str0 E, g 1 = diagJ f l₁ l₂ l₃ := by
  let a : ℝ → ℝ → ℝ := fun l t => Real.exp (t * (Real.log l / 2))
  have ha : ∀ l t, a l t ≠ 0 := fun l t => (Real.exp_pos _).ne'
  have hc : ∀ l, Continuous (a l) := fun l => by fun_prop
  let γ : ℝ → E.J ≃ₗ[ℝ] E.J := fun t => scaleE f (ha l₁ t) (ha l₂ t) (ha l₃ t)
  have hs : ∀ l, 0 < l → a l 1 ^ 2 = l := fun l hl => by
    change Real.exp (1 * (Real.log l / 2)) ^ 2 = l
    rw [← Real.exp_nat_mul]
    conv_rhs => rw [← Real.exp_log hl]
    congr 1
    push_cast; ring
  refine ⟨γ 1, curve_mem_idComp (γ := γ) (continuous_scale f (hc _) (hc _) (hc _) _ _ _) ?_
    (fun t => ?_) 1, ?_⟩
  · refine LinearEquiv.ext fun z => ?_
    change scaleJ f (a l₁ 0) (a l₂ 0) (a l₃ 0) z = z
    have h0 : ∀ l, a l 0 = 1 := fun l => by
      change Real.exp (0 * _) = 1
      rw [zero_mul, Real.exp_zero]
    rw [h0, h0, h0, scaleJ_one]
  · intro z
    change E.norm (scaleJ f (a l₁ t) (a l₂ t) (a l₃ t) z) = _
    have h1 : a l₁ t * a l₂ t * a l₃ t = 1 := by
      change Real.exp _ * Real.exp _ * Real.exp _ = 1
      have h2 : Real.log l₁ + Real.log l₂ + Real.log l₃ = 0 := by
        rw [← Real.log_mul h₁.ne' h₂.ne', ← Real.log_mul (mul_pos h₁ h₂).ne' h₃.ne', h,
          Real.log_one]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
      congr 1
      linear_combination t / 2 * h2
    rw [norm_scaleJ, h1, one_pow, one_mul]
  · change scaleJ f (a l₁ 1) (a l₂ 1) (a l₃ 1) 1 = _
    rw [scaleJ_apply_one, hs _ h₁, hs _ h₂, hs _ h₃]

/-- `Str₀(J)` acts transitively on the slice. -/
theorem IsCarrier.str0_transitive {x : E.J} (hx : x ∈ slice E) : ∃ g ∈ str0 E, g 1 = x := by
  obtain ⟨hc, hN⟩ := hx
  obtain ⟨f, l₁, l₂, l₃, rfl⟩ := hE.exists_diagJ x
  obtain ⟨h₁, h₂, h₃⟩ := (hE.diagJ_mem_cone f _ _ _).1 hc
  rw [norm_diagJ] at hN
  exact exists_str0 f h₁ h₂ h₃ hN

/-- `Str₀(J)` preserves the cone. -/
theorem IsCarrier.str0_cone {g : E.J ≃ₗ[ℝ] E.J} (hg : g ∈ str0 E) {x : E.J} (hx : x ∈ cone E) :
    g x ∈ cone E := by
  have := hE.finite
  have hN : ∀ h ∈ str0 E, 0 < E.norm (h x) := fun h hh => by
    rw [str0_le hh]; exact ((hE.mem_cone_iff x).1 hx).2.2
  have c1 : Continuous fun h : E.J ≃ₗ[ℝ] E.J => E.tr (h x) := continuous_entry _ x
  have c2 : Continuous fun h : E.J ≃ₗ[ℝ] E.J => E.quadTrace (h x) := by
    simp only [quadTrace_eq]
    exact continuous_const.mul ((c1.pow 2).sub ((wcont_gl x).form (wcont_gl x) E.traceForm))
  have key : ∀ h ∈ str0 E, ¬ (0 < E.tr (h x) ∧ 0 < E.quadTrace (h x)) →
      E.tr (h x) < 0 ∨ E.quadTrace (h x) < 0 := fun h hh hn => by
    by_contra h0
    rw [not_or, not_lt, not_lt] at h0
    have := (hE.mem_cone_iff _).1 (hE.mem_cone_of_nonneg h0.1 h0.2 (hN h hh))
    exact hn ⟨this.1, this.2.1⟩
  by_contra hgx
  have hg' : ¬ (0 < E.tr (g x) ∧ 0 < E.quadTrace (g x)) := fun h =>
    hgx ((hE.mem_cone_iff _).2 ⟨h.1, h.2, hN g hg⟩)
  obtain ⟨h, -, h1, h2⟩ := isPreconnected_idComp (normGroup E)
    {h | 0 < E.tr (h x) ∧ 0 < E.quadTrace (h x)} {h | E.tr (h x) < 0 ∨ E.quadTrace (h x) < 0}
    ((isOpen_lt continuous_const c1).inter (isOpen_lt continuous_const c2))
    ((isOpen_lt c1 continuous_const).union (isOpen_lt c2 continuous_const))
    (fun h hh => by
      by_cases h0 : 0 < E.tr (h x) ∧ 0 < E.quadTrace (h x)
      · exact Or.inl h0
      · exact Or.inr (key h hh h0))
    ⟨1, (idComp (normGroup E)).one_mem, by
      have := (hE.mem_cone_iff x).1 hx
      exact ⟨this.1, this.2.1⟩⟩
    ⟨g, hg, key g hg hg'⟩
  rcases h2 with h2 | h2
  · exact absurd h1.1 (not_lt.2 h2.le)
  · exact absurd h1.2 (not_lt.2 h2.le)

/-- The slice is the orbit of the unit under `Str₀(J)`. -/
theorem IsCarrier.orbit_eq_slice : MulAction.orbit (str0 E) (1 : E.J) = slice E := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨hE.str0_cone g.2 hE.one_mem_cone, (str0_le g.2 1).trans norm_one⟩
  · intro hx
    obtain ⟨g, hg, h⟩ := hE.str0_transitive hx
    exact ⟨⟨g, hg⟩, h⟩

/-- The isotropy group `K` of the unit in `G = Str₀(J)` is `Aut(J) ∩ G`. -/
theorem IsCarrier.isotropy_eq :
    MulAction.stabilizer (str0 E) (1 : E.J) = (JAut E).subgroupOf (str0 E) := by
  ext g
  rw [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff, ← hE.fix_one_iff]
  exact ⟨fun h => ⟨str0_le g.2, h⟩, fun h => h.2⟩

/-- `M ≅ G/K` for `G = Str₀(J)` and `K = Aut(J) ∩ G`, as sets with an action of `G`. -/
theorem IsCarrier.slice_equiv : ∃ Φ : (str0 E ⧸ (JAut E).subgroupOf (str0 E)) ≃ slice E,
    (∀ g : str0 E, (Φ (g : str0 E ⧸ (JAut E).subgroupOf (str0 E)) : E.J) = g.1 1) ∧
      ∀ (g : str0 E) (x : str0 E ⧸ (JAut E).subgroupOf (str0 E)),
        (Φ (g • x) : E.J) = g.1 (Φ x) := by
  rw [← hE.isotropy_eq, ← hE.orbit_eq_slice]
  refine ⟨(MulAction.orbitEquivQuotientStabilizer (str0 E) (1 : E.J)).symm, fun g => ?_,
    fun g x => ?_⟩
  · rw [MulAction.orbitEquivQuotientStabilizer_symm_apply]; rfl
  · obtain ⟨h, rfl⟩ := Quotient.exists_rep x
    change ((MulAction.orbitEquivQuotientStabilizer (str0 E) (1 : E.J)).symm
      ((g * h : str0 E) : str0 E ⧸ MulAction.stabilizer (str0 E) (1 : E.J)) : E.J) =
      g.1 ((MulAction.orbitEquivQuotientStabilizer (str0 E) (1 : E.J)).symm
        (h : str0 E ⧸ MulAction.stabilizer (str0 E) (1 : E.J)))
    rw [MulAction.orbitEquivQuotientStabilizer_symm_apply,
      MulAction.orbitEquivQuotientStabilizer_symm_apply]
    rfl

/-- If `Aut(J)` is connected, it is contained in `Str₀(J)`. -/
theorem IsCarrier.jaut_le_str0 (h : IsPreconnected (JAut E : Set (E.J ≃ₗ[ℝ] E.J))) :
    JAut E ≤ str0 E :=
  subset_idComp h (JAut E).one_mem hE.jaut_le

/-! ### Tangent spaces -/

omit hE in
private lemma wderiv_diag (f : Frame E) (l₁ l₂ l₃ : ℝ) :
    WDeriv (fun t => diagJ f (Real.exp (t * l₁)) (Real.exp (t * l₂)) (Real.exp (t * l₃)))
      (diagJ f l₁ l₂ l₃) 0 := fun φ => by
  have h : ∀ l : ℝ, HasDerivAt (fun t : ℝ => Real.exp (t * l)) l 0 := fun l => by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const l).exp
    simpa using this
  simp only [diagJ, map_add, map_smul, smul_eq_mul]
  exact (((h l₁).mul_const _).add ((h l₂).mul_const _)).add ((h l₃).mul_const _)

/-- The tangent space of the cone at the unit is `J`. -/
theorem IsCarrier.tangent_cone : tangentAt (cone E) 1 = Set.univ := by
  refine Set.eq_univ_of_forall fun v => ?_
  obtain ⟨f, l₁, l₂, l₃, rfl⟩ := hE.exists_diagJ v
  refine ⟨_, ?_, fun t => ?_, wderiv_diag f l₁ l₂ l₃⟩
  · simp only [zero_mul, Real.exp_zero]; exact diagJ_one f
  · exact (hE.diagJ_mem_cone f _ _ _).2 ⟨Real.exp_pos _, Real.exp_pos _, Real.exp_pos _⟩

/-- The tangent space of the slice at the unit is the kernel of the trace. -/
theorem IsCarrier.tangent_slice : tangentAt (slice E) 1 = {v | E.tr v = 0} := by
  have := hE.finite
  ext v
  constructor
  · rintro ⟨γ, h0, h1, h2⟩
    have d1 : HasDerivAt (fun t => J.reL E (γ t)) (J.reL E v) 0 := h2 _
    have d2 : WDeriv (fun t => J.imL E (γ t)) (J.imL E v) 0 := h2.map _
    have d3 := d2.form d2 E.B
    have d4 := (d2.bilin d2 E.mul).form d2 E.B
    have d5 := ((d1.pow 3).sub ((d1.div_const 2).mul d3)).add (d4.const_mul 3⁻¹)
    have e0 : J.imL E (γ 0) = 0 := by rw [h0]; rfl
    have e1 : J.reL E (γ 0) = 1 := by rw [h0]; rfl
    have d6 : HasDerivAt (fun t => E.norm (γ t)) (E.tr v) 0 := by
      refine (d5.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      · simp only [e0, e1, map_zero, LinearMap.zero_apply, tr_apply, J.reL_apply]
        norm_num
      · exact norm_formula _
    have d7 : (fun t => E.norm (γ t)) = fun _ => 1 := funext fun t => (h1 t).2
    rw [d7] at d6
    exact d6.unique (hasDerivAt_const _ _)
  · intro hv
    obtain ⟨f, l₁, l₂, l₃, rfl⟩ := hE.exists_diagJ v
    have hv' : l₁ + l₂ + l₃ = 0 := by rw [← tr_diagJ f]; exact hv
    refine ⟨_, ?_, fun t => ⟨?_, ?_⟩, wderiv_diag f l₁ l₂ l₃⟩
    · simp only [zero_mul, Real.exp_zero]; exact diagJ_one f
    · exact (hE.diagJ_mem_cone f _ _ _).2 ⟨Real.exp_pos _, Real.exp_pos _, Real.exp_pos _⟩
    · rw [norm_diagJ, ← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add, hv', mul_zero,
        Real.exp_zero]

omit hE in
lemma ker_tr : LinearMap.ker (E.tr) = LinearMap.range (J.ofV E) := by
  ext v
  rw [LinearMap.mem_ker, tr_apply]
  constructor
  · intro h
    exact ⟨v.im, J.ext (by rw [J.ofV_re]; linarith) rfl⟩
  · rintro ⟨x, rfl⟩
    rw [J.ofV_re, mul_zero]

end Carrier

end

end Albert27
