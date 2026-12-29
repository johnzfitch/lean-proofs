/-
"Albert 27", Section 2: the symmetric cone of the unitization of a carrier.

`J = ℝe ⊕ V` is the unitization of a carrier `V`. The cone `Ω` is the set of the `x` for which the
multiplication `L_x` is positive definite for the trace form. We show that `Ω` consists of the
`Σ λᵢpᵢ` with a frame `p₁, p₂, p₃` and `λᵢ > 0`, that it is the set of squares of the elements with
`N ≠ 0`, and that it is given by the inequalities `tr > 0`, `S > 0`, `N > 0`.

The quadratic operator `U_a = 2L_a² - L_{a∘a}` of a diagonal element `a = Σ aᵢpᵢ` multiplies the
Peirce component `(i,j)` by `aᵢaⱼ`. Hence `N(U_a z) = N(a)² N(z)`. This replaces the quotation of
the transitivity of the structure group on the cone in the proof of Theorem 2.4.
-/
import Albert27.PeirceCoord
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}

/-! ### Diagonal elements -/

section Diagonal

variable (f : Frame E)

lemma pv_zero (l₁ l₂ l₃ : ℝ) : pv f l₁ l₂ l₃ 0 0 0 = diagJ f l₁ l₂ l₃ := by
  rw [pv, add_zero, add_zero, map_zero, add_zero]

lemma diagJ_re (l₁ l₂ l₃ : ℝ) : (diagJ f l₁ l₂ l₃).re = (l₁ + l₂ + l₃) / 3 := by
  rw [← pv_zero, pv_re]

lemma diagJ_im (l₁ l₂ l₃ : ℝ) : (diagJ f l₁ l₂ l₃).im = diag f l₁ l₂ l₃ := by
  rw [← pv_zero, pv_im, add_zero, add_zero, add_zero]

lemma diagJ_one : diagJ f 1 1 1 = 1 := by
  ext
  · rw [diagJ_re, J.one_re]; norm_num
  · rw [diagJ_im, J.one_im, diag, one_smul, one_smul, one_smul, f.sum, smul_zero]

lemma diagJ_mul_diagJ (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    diagJ f a₁ a₂ a₃ * diagJ f b₁ b₂ b₃ = diagJ f (a₁ * b₁) (a₂ * b₂) (a₃ * b₃) := by
  rw [← pv_zero f b₁, diagJ_mul _ _ _ _ _ _ f.U.zero_mem f.rot.U.zero_mem f.rot.rot.U.zero_mem,
    smul_zero, smul_zero, smul_zero, pv_zero]

lemma tr_diagJ (l₁ l₂ l₃ : ℝ) : E.tr (diagJ f l₁ l₂ l₃) = l₁ + l₂ + l₃ := by
  rw [tr_apply, diagJ_re]; ring

lemma norm_diagJ (l₁ l₂ l₃ : ℝ) : E.norm (diagJ f l₁ l₂ l₃) = l₁ * l₂ * l₃ := by
  rw [← pv_zero, norm_pv _ _ _ f.U.zero_mem f.rot.U.zero_mem f.rot.rot.U.zero_mem]
  simp [MetricAlgebra.c]

lemma quadTrace_eq (z : E.J) : E.quadTrace z = 2⁻¹ * (E.tr z ^ 2 - E.traceForm z z) := by
  rw [quadTrace, tr_apply, traceForm_apply]; ring

lemma quadTrace_diagJ (l₁ l₂ l₃ : ℝ) :
    E.quadTrace (diagJ f l₁ l₂ l₃) = l₁ * l₂ + l₂ * l₃ + l₁ * l₃ := by
  rw [quadTrace_eq, tr_diagJ, ← pv_zero, traceForm_pv _ _ _ _ _ _ f.U.zero_mem f.rot.U.zero_mem
    f.rot.rot.U.zero_mem f.U.zero_mem f.rot.U.zero_mem f.rot.rot.U.zero_mem]
  simp only [map_zero]; ring

/-- The operator `U_a = 2L_a² - L_{a∘a}` for `a = Σ aᵢpᵢ`. -/
def scaleJ (a₁ a₂ a₃ : ℝ) : E.J →ₗ[ℝ] E.J :=
  (2 : ℝ) • (LinearMap.mulLeft ℝ (diagJ f a₁ a₂ a₃) ∘ₗ LinearMap.mulLeft ℝ (diagJ f a₁ a₂ a₃)) -
    LinearMap.mulLeft ℝ (diagJ f a₁ a₂ a₃ * diagJ f a₁ a₂ a₃)

lemma scaleJ_apply (a₁ a₂ a₃ : ℝ) (z : E.J) : scaleJ f a₁ a₂ a₃ z =
    (2 : ℝ) • (diagJ f a₁ a₂ a₃ * (diagJ f a₁ a₂ a₃ * z)) -
      diagJ f a₁ a₂ a₃ * diagJ f a₁ a₂ a₃ * z := rfl

variable {f} in
lemma scaleJ_pv (a₁ a₂ a₃ x₁ x₂ x₃ : ℝ) {u v w : V} (hu : u ∈ f.U) (hv : v ∈ f.rot.U)
    (hw : w ∈ f.rot.rot.U) : scaleJ f a₁ a₂ a₃ (pv f x₁ x₂ x₃ u v w) =
      pv f (a₁ ^ 2 * x₁) (a₂ ^ 2 * x₂) (a₃ ^ 2 * x₃) ((a₁ * a₂) • u) ((a₂ * a₃) • v)
        ((a₁ * a₃) • w) := by
  rw [scaleJ_apply, diagJ_mul_diagJ, diagJ_mul _ _ _ _ _ _ hu hv hw, diagJ_mul _ _ _ _ _ _ hu hv hw,
    diagJ_mul _ _ _ _ _ _ (f.U.smul_mem _ hu) (f.rot.U.smul_mem _ hv)
      (f.rot.rot.U.smul_mem _ hw)]
  simp only [pv, diagJ, map_add, map_smul]
  module

/-- `N(U_a z) = N(a)² N(z)` for a diagonal element `a`. -/
theorem norm_scaleJ (a₁ a₂ a₃ : ℝ) (z : E.J) :
    E.norm (scaleJ f a₁ a₂ a₃ z) = (a₁ * a₂ * a₃) ^ 2 * E.norm z := by
  obtain ⟨x₁, x₂, x₃, u, hu, v, hv, w, hw, rfl⟩ := exists_pv f z
  rw [scaleJ_pv _ _ _ _ _ _ hu hv hw, norm_pv _ _ _ hu hv hw, norm_pv _ _ _ (f.U.smul_mem _ hu)
    (f.rot.U.smul_mem _ hv) (f.rot.rot.U.smul_mem _ hw)]
  simp only [MetricAlgebra.c, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

lemma scaleJ_scaleJ (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) (z : E.J) :
    scaleJ f a₁ a₂ a₃ (scaleJ f b₁ b₂ b₃ z) = scaleJ f (a₁ * b₁) (a₂ * b₂) (a₃ * b₃) z := by
  obtain ⟨x₁, x₂, x₃, u, hu, v, hv, w, hw, rfl⟩ := exists_pv f z
  rw [scaleJ_pv _ _ _ _ _ _ hu hv hw, scaleJ_pv _ _ _ _ _ _ hu hv hw, scaleJ_pv _ _ _ _ _ _
    (f.U.smul_mem _ hu) (f.rot.U.smul_mem _ hv) (f.rot.rot.U.smul_mem _ hw)]
  simp only [smul_smul]
  congr 1
  · ring
  · ring
  · ring
  · congr 1; ring
  · congr 1; ring
  · congr 1; ring

lemma scaleJ_one (z : E.J) : scaleJ f 1 1 1 z = z := by
  rw [scaleJ_apply, diagJ_one, one_mul, one_mul, one_mul, one_mul]; module

/-- `U_a 1 = a²`. -/
lemma scaleJ_apply_one (a₁ a₂ a₃ : ℝ) :
    scaleJ f a₁ a₂ a₃ 1 = diagJ f (a₁ ^ 2) (a₂ ^ 2) (a₃ ^ 2) := by
  rw [scaleJ_apply, mul_one, mul_one, diagJ_mul_diagJ, sq, sq, sq]; module

/-- `U_a` as an invertible operator, for `a = Σ aᵢpᵢ` with `aᵢ ≠ 0`. -/
def scaleE {a₁ a₂ a₃ : ℝ} (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) (h₃ : a₃ ≠ 0) : E.J ≃ₗ[ℝ] E.J :=
  { scaleJ f a₁ a₂ a₃ with
    invFun := scaleJ f a₁⁻¹ a₂⁻¹ a₃⁻¹
    left_inv := fun z => by
      change scaleJ f a₁⁻¹ a₂⁻¹ a₃⁻¹ (scaleJ f a₁ a₂ a₃ z) = z
      rw [scaleJ_scaleJ, inv_mul_cancel₀ h₁, inv_mul_cancel₀ h₂, inv_mul_cancel₀ h₃, scaleJ_one]
    right_inv := fun z => by
      change scaleJ f a₁ a₂ a₃ (scaleJ f a₁⁻¹ a₂⁻¹ a₃⁻¹ z) = z
      rw [scaleJ_scaleJ, mul_inv_cancel₀ h₁, mul_inv_cancel₀ h₂, mul_inv_cancel₀ h₃, scaleJ_one] }

lemma scaleE_apply {a₁ a₂ a₃ : ℝ} (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) (h₃ : a₃ ≠ 0) (z : E.J) :
    scaleE f h₁ h₂ h₃ z = scaleJ f a₁ a₂ a₃ z := rfl

end Diagonal

/-! ### The cone -/

variable (E) in
/-- The symmetric cone `Ω` of `J`: the elements `x` for which `L_x` is positive definite for the
trace form. -/
def cone : Set E.J := {x | ∀ y, y ≠ 0 → 0 < E.traceForm (x * y) y}

variable (hE : IsCarrier E)

include hE

/-- Every element of `J` is `Σ λᵢpᵢ` for a frame `p₁, p₂, p₃`. -/
theorem IsCarrier.exists_diagJ (z : E.J) : ∃ (f : Frame E) (l₁ l₂ l₃ : ℝ),
    z = diagJ f l₁ l₂ l₃ := by
  obtain ⟨f, r, s, t, h, hz⟩ := hE.spectral z.im
  refine ⟨f, z.re + r, z.re + s, z.re + t, ?_⟩
  ext
  · rw [diagJ_re]; linear_combination -(1 / 3 : ℝ) * h
  · have hc : f.c = -f.a - f.b := by
      rw [← sub_eq_zero, ← f.sum]; abel
    rw [diagJ_im, hz, diag, diag, hc]; module

/-- `Σ λᵢpᵢ` lies in the cone if and only if `λᵢ > 0`. -/
theorem IsCarrier.diagJ_mem_cone (f : Frame E) (l₁ l₂ l₃ : ℝ) :
    diagJ f l₁ l₂ l₃ ∈ cone E ↔ 0 < l₁ ∧ 0 < l₂ ∧ 0 < l₃ := by
  have key : ∀ x₁ x₂ x₃ : ℝ, ∀ u ∈ f.U, ∀ v ∈ f.rot.U, ∀ w ∈ f.rot.rot.U,
      E.traceForm (diagJ f l₁ l₂ l₃ * pv f x₁ x₂ x₃ u v w) (pv f x₁ x₂ x₃ u v w) =
        l₁ * x₁ ^ 2 + l₂ * x₂ ^ 2 + l₃ * x₃ ^ 2 + (l₁ + l₂) / 2 * E.B u u +
          (l₂ + l₃) / 2 * E.B v v + (l₁ + l₃) / 2 * E.B w w := fun x₁ x₂ x₃ u hu v hv w hw => by
    rw [diagJ_mul _ _ _ _ _ _ hu hv hw, traceForm_pv _ _ _ _ _ _ (f.U.smul_mem _ hu)
      (f.rot.U.smul_mem _ hv) (f.rot.rot.U.smul_mem _ hw) hu hv hw]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro h
    have h1 : ∀ x₁ x₂ x₃ : ℝ, x₁ + x₂ + x₃ ≠ 0 → 0 < l₁ * x₁ ^ 2 + l₂ * x₂ ^ 2 + l₃ * x₃ ^ 2 :=
      fun x₁ x₂ x₃ hx => by
        have h2 := h (pv f x₁ x₂ x₃ 0 0 0) fun h0 => hx (by
          have := congrArg J.re h0
          rw [pv_re, J.zero_re] at this
          linarith)
        rw [key _ _ _ 0 f.U.zero_mem 0 f.rot.U.zero_mem 0 f.rot.rot.U.zero_mem] at h2
        simpa using h2
    refine ⟨?_, ?_, ?_⟩
    · simpa using h1 1 0 0 (by norm_num)
    · simpa using h1 0 1 0 (by norm_num)
    · simpa using h1 0 0 1 (by norm_num)
  · rintro ⟨h₁, h₂, h₃⟩ y hy
    obtain ⟨x₁, x₂, x₃, u, hu, v, hv, w, hw, rfl⟩ := exists_pv f y
    rw [key _ _ _ u hu v hv w hw]
    have e₁ := mul_nonneg h₁.le (sq_nonneg x₁)
    have e₂ := mul_nonneg h₂.le (sq_nonneg x₂)
    have e₃ := mul_nonneg h₃.le (sq_nonneg x₃)
    have e₄ := mul_nonneg (by linarith : 0 ≤ (l₁ + l₂) / 2) (hE.nonneg u)
    have e₅ := mul_nonneg (by linarith : 0 ≤ (l₂ + l₃) / 2) (hE.nonneg v)
    have e₆ := mul_nonneg (by linarith : 0 ≤ (l₁ + l₃) / 2) (hE.nonneg w)
    by_contra h
    have z₁ : l₁ * x₁ ^ 2 = 0 := by linarith
    have z₂ : l₂ * x₂ ^ 2 = 0 := by linarith
    have z₃ : l₃ * x₃ ^ 2 = 0 := by linarith
    have z₄ : (l₁ + l₂) / 2 * E.B u u = 0 := by linarith
    have z₅ : (l₂ + l₃) / 2 * E.B v v = 0 := by linarith
    have z₆ : (l₁ + l₃) / 2 * E.B w w = 0 := by linarith
    have y₁ : x₁ = 0 := by
      rcases mul_eq_zero.1 z₁ with h | h
      · exact absurd h h₁.ne'
      · exact pow_eq_zero_iff two_ne_zero |>.1 h
    have y₂ : x₂ = 0 := by
      rcases mul_eq_zero.1 z₂ with h | h
      · exact absurd h h₂.ne'
      · exact pow_eq_zero_iff two_ne_zero |>.1 h
    have y₃ : x₃ = 0 := by
      rcases mul_eq_zero.1 z₃ with h | h
      · exact absurd h h₃.ne'
      · exact pow_eq_zero_iff two_ne_zero |>.1 h
    have y₄ : u = 0 := hE.eq_zero ((mul_eq_zero.1 z₄).resolve_left (by linarith))
    have y₅ : v = 0 := hE.eq_zero ((mul_eq_zero.1 z₅).resolve_left (by linarith))
    have y₆ : w = 0 := hE.eq_zero ((mul_eq_zero.1 z₆).resolve_left (by linarith))
    refine hy ?_
    rw [y₁, y₂, y₃, y₄, y₅, y₆, pv_zero]
    simp [diagJ]

omit hE in
private lemma root_pos {l₁ l₂ l₃ : ℝ} (h1 : 0 ≤ l₁ + l₂ + l₃) (h2 : 0 ≤ l₁ * l₂ + l₂ * l₃ + l₁ * l₃)
    (h3 : 0 < l₁ * l₂ * l₃) : 0 < l₁ := by
  by_contra h
  have h0 : l₁ ≤ 0 := not_lt.1 h
  have e : l₁ * l₁ ^ 2 - (l₁ + l₂ + l₃) * l₁ ^ 2 + (l₁ * l₂ + l₂ * l₃ + l₁ * l₃) * l₁ -
      l₁ * l₂ * l₃ = 0 := by ring
  have e1 := mul_nonneg h1 (sq_nonneg l₁)
  have e2 := mul_nonpos_of_nonneg_of_nonpos h2 h0
  have e3 := mul_nonpos_of_nonpos_of_nonneg h0 (sq_nonneg l₁)
  linarith

/-- An element with `N > 0`, `tr ≥ 0` and `S ≥ 0` lies in the cone. -/
lemma IsCarrier.mem_cone_of_nonneg {z : E.J} (h1 : 0 ≤ E.tr z) (h2 : 0 ≤ E.quadTrace z)
    (h3 : 0 < E.norm z) : z ∈ cone E := by
  obtain ⟨f, l₁, l₂, l₃, rfl⟩ := hE.exists_diagJ z
  rw [tr_diagJ] at h1
  rw [quadTrace_diagJ] at h2
  rw [norm_diagJ] at h3
  exact (hE.diagJ_mem_cone f _ _ _).2 ⟨root_pos h1 h2 h3,
    root_pos (l₂ := l₃) (l₃ := l₁) (by linarith) (by linarith) (by linarith),
    root_pos (l₂ := l₁) (l₃ := l₂) (by linarith) (by linarith) (by linarith)⟩

/-- The cone is given by three polynomial inequalities: `tr z > 0`, `S(z) > 0`, `N(z) > 0`. In
particular it is open. -/
theorem IsCarrier.mem_cone_iff (z : E.J) :
    z ∈ cone E ↔ 0 < E.tr z ∧ 0 < E.quadTrace z ∧ 0 < E.norm z := by
  refine ⟨fun h => ?_, fun h => hE.mem_cone_of_nonneg h.1.le h.2.1.le h.2.2⟩
  obtain ⟨f, l₁, l₂, l₃, rfl⟩ := hE.exists_diagJ z
  obtain ⟨h₁, h₂, h₃⟩ := (hE.diagJ_mem_cone f _ _ _).1 h
  rw [tr_diagJ, quadTrace_diagJ, norm_diagJ]
  exact ⟨by linarith, by nlinarith [mul_pos h₁ h₂, mul_pos h₂ h₃, mul_pos h₁ h₃],
    mul_pos (mul_pos h₁ h₂) h₃⟩

/-- The cone is the set of the `Σ λᵢpᵢ` with a frame `p₁, p₂, p₃` and `λᵢ > 0`. -/
theorem IsCarrier.cone_eq_frames : cone E = {z | ∃ (f : Frame E) (l₁ l₂ l₃ : ℝ),
    0 < l₁ ∧ 0 < l₂ ∧ 0 < l₃ ∧ z = diagJ f l₁ l₂ l₃} := by
  ext z
  constructor
  · intro h
    obtain ⟨f, l₁, l₂, l₃, rfl⟩ := hE.exists_diagJ z
    obtain ⟨h₁, h₂, h₃⟩ := (hE.diagJ_mem_cone f _ _ _).1 h
    exact ⟨f, l₁, l₂, l₃, h₁, h₂, h₃, rfl⟩
  · rintro ⟨f, l₁, l₂, l₃, h₁, h₂, h₃, rfl⟩
    exact (hE.diagJ_mem_cone f _ _ _).2 ⟨h₁, h₂, h₃⟩

/-- The cone is the set of the squares of the elements with `N ≠ 0`. -/
theorem IsCarrier.cone_eq_squares : cone E = {z | ∃ y : E.J, E.norm y ≠ 0 ∧ z = y * y} := by
  rw [hE.cone_eq_frames]
  ext z
  constructor
  · rintro ⟨f, l₁, l₂, l₃, h₁, h₂, h₃, rfl⟩
    refine ⟨diagJ f (√l₁) (√l₂) (√l₃), ?_, ?_⟩
    · rw [norm_diagJ]
      exact (mul_pos (mul_pos (Real.sqrt_pos.2 h₁) (Real.sqrt_pos.2 h₂)) (Real.sqrt_pos.2 h₃)).ne'
    · rw [diagJ_mul_diagJ, Real.mul_self_sqrt h₁.le, Real.mul_self_sqrt h₂.le,
        Real.mul_self_sqrt h₃.le]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨f, l₁, l₂, l₃, rfl⟩ := hE.exists_diagJ y
    rw [norm_diagJ] at hy
    have h₁ : l₁ ≠ 0 := fun h => hy (by rw [h]; ring)
    have h₂ : l₂ ≠ 0 := fun h => hy (by rw [h]; ring)
    have h₃ : l₃ ≠ 0 := fun h => hy (by rw [h]; ring)
    exact ⟨f, _, _, _, mul_self_pos.2 h₁, mul_self_pos.2 h₂, mul_self_pos.2 h₃,
      diagJ_mul_diagJ f _ _ _ _ _ _⟩

lemma IsCarrier.one_mem_cone : (1 : E.J) ∈ cone E := by
  obtain ⟨f, -⟩ := hE.exists_diagJ 1
  rw [← diagJ_one f]
  exact (hE.diagJ_mem_cone f _ _ _).2 ⟨one_pos, one_pos, one_pos⟩

end

end Albert27
