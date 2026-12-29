/-
"Albert 27", Lemma 2.1, Lemma 4.1, Theorem 4.2 and Corollary 4.3: the determinant on the trace-zero
space and the Cartan–Albert cubic `Φ = 3√6 N|_V`.

All statements hold for every carrier, so for the trace-zero part of `H₃(𝔸)` with `𝔸 = ℝ, ℂ, ℍ, 𝕆`.
Gradients and Laplacians are taken along lines: `IsGrad E F x g` says that `t ↦ F(x + t y)` has the
derivative `q(g, y)` at 0 for every `y`, and `lap` is the sum of the second derivatives along an
orthonormal basis. The orbit statements follow from the spectral theorem and the transitivity on
frames in `Spectral.lean`. The equality set `Φ = 1` is found without the spectral theorem: there
`|x⋆x - x/√6|² = 0`.
-/
import Albert27.Tangent
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)

section Real

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}

/-! ### The determinant -/

/-- Lemma 2.1, first part: `N(a1 + x) = a³ - (a/2) q(x,x) + N(x)` and
`q_J(u,u) = tr(u∘u) = 3a² + q(x,x)`. -/
theorem norm_add (a : ℝ) (x : V) :
    E.norm (a • (1 : E.J) + J.ofV E x) = a ^ 3 - a / 2 * E.B x x + E.C x ∧
      E.tr ((a • (1 : E.J) + J.ofV E x) * (a • (1 : E.J) + J.ofV E x)) = 3 * a ^ 2 + E.B x x := by
  constructor
  · simp [EiconalAlgebra.norm]
  · simp [EiconalAlgebra.tr]; ring

/-- Lemma 2.1: the derivative of `N` at the unit is the trace. -/
theorem hasDerivAt_norm_one (z : E.J) :
    HasDerivAt (fun t : ℝ => E.norm (1 + t • z)) (E.tr z) 0 := by
  have h : (fun t : ℝ => E.norm (1 + t • z)) = fun t => (1 + t * z.re) ^ 3 -
      (1 + t * z.re) / 2 * (t ^ 2 * E.B z.im z.im) + t ^ 3 * E.C z.im := by
    funext t
    simp only [EiconalAlgebra.norm, J.add_re, J.one_re, J.smul_re, J.add_im, J.one_im, J.smul_im,
      zero_add, map_smul, LinearMap.smul_apply, smul_eq_mul, MetricAlgebra.C, MetricAlgebra.c]
    ring
  rw [h]
  have h1 : HasDerivAt (fun t : ℝ => 1 + t * z.re) z.re 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const z.re).const_add 1
  have h2 := h1.fun_pow 3
  have h3 := (h1.div_const 2).fun_mul
    (((hasDerivAt_id (0 : ℝ)).fun_pow 2).mul_const (E.B z.im z.im))
  have h4 := ((hasDerivAt_id (0 : ℝ)).fun_pow 3).mul_const (E.C z.im)
  refine ((h2.fun_sub h3).fun_add h4).congr_deriv ?_
  simp [EiconalAlgebra.tr]

/-! ### Gradient and Laplacian -/

/-- `g` is the gradient of `F` at `x` for the metric `q`, taken along lines. -/
def IsGrad (E : EiconalAlgebra ℝ V) (F : V → ℝ) (x g : V) : Prop :=
  ∀ y, HasDerivAt (fun t : ℝ => F (x + t • y)) (E.B g y) 0

/-- The Laplacian of `F` at `x`: the sum of the second derivatives along the vectors of a basis. It
is used for orthonormal bases. -/
noncomputable def lap {ι : Type*} [Fintype ι] (b : Basis ι ℝ V) (F : V → ℝ) (x : V) : ℝ :=
  ∑ i, iteratedDeriv 2 (fun t : ℝ => F (x + t • b i)) 0

/-- Lemma 4.1, first formula: `(dN)_x(y) = d(x,x,y)`. -/
theorem hasDerivAt_cubic (x y : V) :
    HasDerivAt (fun t : ℝ => E.C (x + t • y)) (E.c x x y) 0 := by
  have h : (fun t : ℝ => E.C (x + t • y)) = fun t => E.C x + t * E.c x x y + t ^ 2 * E.c x y y +
      t ^ 3 * E.C y := funext fun t => E.C_add_smul x y t
  rw [h]
  have h1 := (((hasDerivAt_id (0 : ℝ)).mul_const (E.c x x y)).const_add (E.C x)).fun_add
    (((hasDerivAt_id (0 : ℝ)).fun_pow 2).mul_const (E.c x y y))
  have h2 := h1.fun_add (((hasDerivAt_id (0 : ℝ)).fun_pow 3).mul_const (E.C y))
  refine h2.congr_deriv ?_
  simp

lemma iteratedDeriv_cubic (x y : V) :
    iteratedDeriv 2 (fun t : ℝ => E.C (x + t • y)) 0 = 2 * E.c x y y := by
  have h : (fun t : ℝ => E.C (x + t • y)) = fun t => E.C x + t * E.c x x y + t ^ 2 * E.c x y y +
      t ^ 3 * E.C y := funext fun t => E.C_add_smul x y t
  have h1 : deriv (fun t : ℝ => E.C (x + t • y)) = fun t => E.c x x y + 2 * t * E.c x y y +
      3 * t ^ 2 * E.C y := by
    rw [h]
    funext t
    have h1 := (((hasDerivAt_id t).mul_const (E.c x x y)).const_add (E.C x)).fun_add
      (((hasDerivAt_id t).fun_pow 2).mul_const (E.c x y y))
    have h2 := h1.fun_add (((hasDerivAt_id t).fun_pow 3).mul_const (E.C y))
    exact (h2.congr_deriv (by simp)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (E.c x y y)).const_add (E.c x x y)
  have h2 := h1.fun_add ((((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_mul 3).mul_const (E.C y))
  exact (h2.congr_deriv (by simp)).deriv

/-- Lemma 4.1, second formula: `∇(N|_V)(x) = x * x`. -/
theorem isGrad_cubic (x : V) : IsGrad E E.C x (E.mul x x) := fun y => hasDerivAt_cubic x y

/-- Lemma 4.1, third formula: `d(x,x,x) = 3 N(x)`. -/
theorem tensor_self (x : V) : E.c x x x = 3 * E.C x := by rw [MetricAlgebra.C]; ring

/-- The gradient is unique. -/
lemma IsGrad.unique (hB : E.B.Nondegenerate) {F : V → ℝ} {x g g' : V} (h : IsGrad E F x g)
    (h' : IsGrad E F x g') : g = g' := eq_of_form hB fun y => (h y).unique (h' y)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ V}

/-- Lemma 4.1, last formula: the cubic tensor is traceless, `Σ_j d(x, e_j, e_j) = 0`. -/
theorem IsCarrier.tensor_trace (hE : IsCarrier E) (hb : IsONB E b) (x : V) :
    ∑ i, E.c x (b i) (b i) = 0 := by
  rw [← hE.trace_zero x, hb.trace]; rfl

/-- Lemma 2.1, last part: `N` is harmonic on `V`. -/
theorem IsCarrier.lap_cubic (hE : IsCarrier E) (hb : IsONB E b) (x : V) : lap b E.C x = 0 := by
  simp only [lap, iteratedDeriv_cubic]
  rw [← Finset.mul_sum, hE.tensor_trace hb, mul_zero]

/-! ### Corollary 4.3 -/

/-- Corollary 4.3, equation (10): `(x*x)*x = ⅙ q(x,x) x`. -/
theorem eiconal_cubed (x : V) : E.mul (E.mul x x) x = (1 / 6 * E.B x x) • x := by
  rw [E.comm, E.eiconal]; norm_num

/-- Corollary 4.3, equation (11), the polarized eiconal identity. -/
theorem eiconal_polarized (x y z : V) :
    E.mul (E.mul x y) z + E.mul (E.mul y z) x + E.mul (E.mul z x) y =
      (1 / 6 : ℝ) • (E.B x y • z + E.B y z • x + E.B z x • y) := by
  have h := E.polarized x y z
  rw [E.comm (E.mul x y), E.comm (E.mul y z), E.comm (E.mul z x)]
  linear_combination (norm := module) h

/-- Corollary 4.3 in index form, in an orthonormal basis, with `d_{ijk} = d(e_i, e_j, e_k)`. -/
theorem eiconal_index (hb : IsONB E b) (i j k l : ι) :
    ∑ m, (E.c (b i) (b j) (b m) * E.c (b k) (b l) (b m) +
        E.c (b i) (b k) (b m) * E.c (b j) (b l) (b m) +
        E.c (b i) (b l) (b m) * E.c (b j) (b k) (b m)) =
      1 / 6 * (E.B (b i) (b j) * E.B (b k) (b l) + E.B (b i) (b k) * E.B (b j) (b l) +
        E.B (b i) (b l) * E.B (b j) (b k)) := by
  have key : ∀ u v u' v' : V, ∑ m, E.c u v (b m) * E.c u' v' (b m) =
      E.B (E.mul (E.mul u v) u') v' := fun u v u' v' => by
    have h := MetricAlgebra.sum_form hb.nondeg b (E.mul u v) (E.mul u' v')
    rw [hb.dualBasis] at h
    rw [E.assoc_form]; exact h
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, key, key, key]
  have h := congrArg (fun v => E.B v (b l)) (eiconal_polarized (E := E) (b i) (b j) (b k))
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
  have e : E.B (E.mul (E.mul (b i) (b l)) (b j)) (b k) =
      E.B (E.mul (E.mul (b j) (b k)) (b i)) (b l) := by
    rw [E.assoc_form, E.symm (E.mul (b i) (b l)), ← E.assoc_form]
  rw [e, E.comm (b i) (b k)]
  rw [E.symm (b k) (b i)] at h
  linear_combination h

/-! ### Theorem 4.2 -/

/-- The Cartan–Albert cubic `Φ = 3√6 N|_V`. -/
noncomputable def cartan (E : EiconalAlgebra ℝ V) (x : V) : ℝ := 3 * √6 * E.C x

omit [Fintype ι] [DecidableEq ι] in
lemma cartan_neg (x : V) : cartan E (-x) = -cartan E x := by
  simp only [cartan, MetricAlgebra.C, MetricAlgebra.c, map_neg, LinearMap.neg_apply]; ring

lemma sqrt_six_sq : √6 * √6 = (6 : ℝ) := Real.mul_self_sqrt (by norm_num)

/-- Theorem 4.2 (i): `q(x*x, x*x) = ⅙ q(x,x)²`; the gradient of `Φ` at `x` is `3√6 x*x`, with
`|∇Φ(x)|² = 9 |x|⁴`; and `ΔΦ = 0`. -/
theorem IsCarrier.cartan_munzner (hE : IsCarrier E) (hb : IsONB E b) (x : V) :
    E.B (E.mul x x) (E.mul x x) = 1 / 6 * E.B x x ^ 2 ∧
      (∃ g, IsGrad E (cartan E) x g ∧ E.B g g = 9 * E.B x x ^ 2) ∧ lap b (cartan E) x = 0 := by
  refine ⟨by rw [E.form_sq_sq]; norm_num, ⟨(3 * √6) • E.mul x x, fun y => ?_, ?_⟩, ?_⟩
  · have h := (hasDerivAt_cubic (E := E) x y).const_mul (3 * √6)
    rw [map_smul, LinearMap.smul_apply]
    exact h
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, E.form_sq_sq]
    linear_combination 9 * 6⁻¹ * E.B x x ^ 2 * sqrt_six_sq
  · have h : ∀ i, iteratedDeriv 2 (fun t : ℝ => cartan E (x + t • b i)) 0 =
        3 * √6 * iteratedDeriv 2 (fun t : ℝ => E.C (x + t • b i)) 0 := fun i => by
      exact iteratedDeriv_const_mul_field (n := 2) (3 * √6) (fun t : ℝ => E.C (x + t • b i))
    simp only [lap, h]
    rw [← Finset.mul_sum]
    have := hE.lap_cubic hb x
    rw [lap] at this
    rw [this, mul_zero]

/-- The point `x(θ) = √(2/3) Σ_j cos(θ + 2πj/3) e_{j+1}` of the diagonal circle of a frame. -/
noncomputable def circle (f : Frame E) (θ : ℝ) : V :=
  diag f (√(2 / 3) * Real.cos θ) (√(2 / 3) * Real.cos (θ + 2 * Real.pi / 3))
    (√(2 / 3) * Real.cos (θ + 4 * Real.pi / 3))

lemma cos_two (θ : ℝ) : Real.cos (θ + 2 * Real.pi / 3) =
    -(1 / 2) * Real.cos θ - √3 / 2 * Real.sin θ := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [Real.cos_add, h, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  ring

lemma cos_four (θ : ℝ) : Real.cos (θ + 4 * Real.pi / 3) =
    -(1 / 2) * Real.cos θ + √3 / 2 * Real.sin θ := by
  have h : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
  rw [Real.cos_add, h, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- Theorem 4.2 (ii): `x(θ)` is the diagonal element of the frame with the entries
`√(2/3) cos(θ + 2πj/3)`; it has length 1 and `Φ(x(θ)) = cos 3θ`. -/
theorem cartan_circle (f : Frame E) (θ : ℝ) :
    J.ofV E (circle f θ) = √(2 / 3) • (Real.cos θ • idemOf E f.a +
        Real.cos (θ + 2 * Real.pi / 3) • idemOf E f.b +
        Real.cos (θ + 4 * Real.pi / 3) • idemOf E f.c) ∧
      E.B (circle f θ) (circle f θ) = 1 ∧ cartan E (circle f θ) = Real.cos (3 * θ) := by
  have h0 : √(2 / 3) * Real.cos θ + √(2 / 3) * Real.cos (θ + 2 * Real.pi / 3) +
      √(2 / 3) * Real.cos (θ + 4 * Real.pi / 3) = 0 := by rw [cos_two, cos_four]; ring
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h2 : √(2 / 3) * √(2 / 3) = (2 / 3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hs := Real.sin_sq_add_cos_sq θ
  have h6 : √6 = 3 * √(2 / 3) := by
    rw [show (6 : ℝ) = 3 ^ 2 * (2 / 3) by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · rw [circle, ofV_diag f h0]; module
  · rw [circle, (form_diag f h0).1, cos_two, cos_four]
    linear_combination (3 / 2 : ℝ) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) * h2 + hs +
      √(2 / 3) ^ 2 / 2 * Real.sin θ ^ 2 * h3
  · rw [cartan, circle, (form_diag f h0).2, cos_two, cos_four, h6, Real.cos_three_mul]
    have h4 : √(2 / 3) ^ 4 = (4 / 9 : ℝ) := by
      rw [show √(2 / 3) ^ 4 = (√(2 / 3) * √(2 / 3)) ^ 2 by ring, h2]; norm_num
    linear_combination (9 * Real.cos θ * (Real.cos θ ^ 2 / 4 - √3 ^ 2 / 4 * Real.sin θ ^ 2)) * h4 -
      Real.cos θ * Real.sin θ ^ 2 * h3 - 3 * Real.cos θ * hs

end Real

end Albert27
