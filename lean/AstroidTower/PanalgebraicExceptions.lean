/-
"The Astroid Tower", Proposition 8.2 (panalgebraic boundary): curves that are not panalgebraic.
The clothoid is in `PanalgebraicClothoid.lean`, and the Euler curve is in `EulerCurve.lean`.

* `not_panalgebraic_of_cosh_cos`: no function with `α e^y + β e^{-y} = γ cos (x - x₀)` on an
  interval, `γ ≠ 0`, is panalgebraic. Special cases are the hypertrigonometric *Lemniskatrix* `sinh
  y = cos x`, the catenary of equal resistance `y = -log (cos x)`, and the Mercator-Sumner lines,
  which are the images of the circles on the sphere in Mercator's map. The circles around a pole are
  an exception: their images are lines `y = const` (`panalgebraic_sumner_pole`).
* `not_panalgebraic_of_exp_exp`: no function with `p e^{λx} + q e^{κy} = r` on an interval, all
  constants non-zero, is panalgebraic. Special cases are the curves of the addition and subtraction
  logarithms.

The idea. The relation between `x` and `y` defines one variable as an analytic function of the
other on a connected open set that is invariant under a shift by a period of the exponential
function, although the inverse function, a logarithm or an arc cosine, has branch points outside of
it. A polynomial relation `F (x, y, y') = 0` continues to this set, and the shift removes the
shifted variable (`eval_coeff_eqOn`). What is left is a relation between the other variable and
`y'`, and `y'` or its square is a non-constant periodic function of that variable. Such a relation
does not exist (`eq_zero_of_periodic`). The irreducibility of `F` is not used, only `F ≠ 0`.
-/
import AstroidTower.Panalgebraic
import AstroidTower.PanalgebraicExamples
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

namespace AstroidTower

open MvPolynomial Set Filter Topology

/-! ### The complement of a countable set, and non-constant functions -/

lemma infinite_image_of_ne {U : Set ℂ} (hU : IsPreconnected U) (hUo : IsOpen U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) {z z' : ℂ} (hz : z ∈ U) (hz' : z' ∈ U) (h : f z ≠ f z') :
    (f '' U).Infinite := by
  rcases hf.is_constant_or_isOpen hU with ⟨w, hw⟩ | ho
  · exact absurd ((hw z hz).trans (hw z' hz').symm) h
  · exact infinite_of_mem_nhds (f z) ((ho U subset_rfl hUo).mem_nhds ⟨z, hz, rfl⟩)

lemma isPreconnected_compl_of_countable {S : Set ℂ} (hS : S.Countable) : IsPreconnected Sᶜ :=
  (hS.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact_mod_cast one_lt_two)).isPreconnected

/-- The solutions of `e^{cz} ∈ T` for a finite set `T` are countable. -/
lemma countable_exp_mul {c : ℂ} (hc : c ≠ 0) {T : Set ℂ} (hT : T.Finite) :
    {z : ℂ | Complex.exp (c * z) ∈ T}.Countable :=
  (hT.countable.preimage_cexp).preimage (mul_right_injective₀ hc)

/-! ### The functions `α e^z + β e^{-z}` -/

/-- `α e^z + β e^{-z}` for real `α`, `β` and complex `z`. -/
noncomputable def expSum (α β : ℝ) (z : ℂ) : ℂ :=
  α * Complex.exp z + β * Complex.exp (-z)

/-- `α e^u + β e^{-u}` for real `u`. -/
noncomputable def expSumR (α β u : ℝ) : ℝ := α * Real.exp u + β * Real.exp (-u)

lemma expSum_ofReal (α β u : ℝ) : expSum α β u = (expSumR α β u : ℝ) := by
  simp [expSum, expSumR]

lemma expSum_periodic (α β : ℝ) (z : ℂ) :
    expSum α β (z + 2 * Real.pi * Complex.I) = expSum α β z := by
  rw [expSum, expSum, Complex.exp_periodic z, neg_add, ← sub_eq_add_neg,
    Complex.exp_periodic.sub_eq (-z)]

lemma expSum_re (α β : ℝ) (z : ℂ) :
    (expSum α β z).re = expSumR α β z.re * Real.cos z.im := by
  simp only [expSum, expSumR, Complex.add_re, Complex.re_ofReal_mul, Complex.exp_re, Complex.neg_re,
    Complex.neg_im, Real.cos_neg]
  ring

lemma expSum_im (α β : ℝ) (z : ℂ) :
    (expSum α β z).im = expSumR α (-β) z.re * Real.sin z.im := by
  simp only [expSum, expSumR, Complex.add_im, Complex.im_ofReal_mul, Complex.exp_im, Complex.neg_re,
    Complex.neg_im, Real.sin_neg]
  ring

lemma expSum_ne_zero {α β : ℝ} {z : ℂ} (h1 : expSumR α β z.re ≠ 0) (h2 : expSumR α (-β) z.re ≠ 0) :
    expSum α β z ≠ 0 := by
  intro h
  have e1 := expSum_re α β z
  have e2 := expSum_im α β z
  rw [h, Complex.zero_re] at e1
  rw [h, Complex.zero_im] at e2
  have c := (mul_eq_zero.1 e1.symm).resolve_left h1
  have s := (mul_eq_zero.1 e2.symm).resolve_left h2
  have := Real.sin_sq_add_cos_sq z.im
  rw [c, s] at this
  norm_num at this

lemma analyticOnNhd_expSum (α β : ℝ) (U : Set ℂ) : AnalyticOnNhd ℂ (expSum α β) U :=
  fun _ _ => ((analyticAt_const.mul analyticAt_cexp).add
    (analyticAt_const.mul (analyticAt_id.neg.cexp')))

lemma continuous_expSumR (α β : ℝ) : Continuous (expSumR α β) := by
  unfold expSumR; fun_prop

/-- On a strip where `|α e^u + β e^{-u}| < |g|` and `α e^u - β e^{-u} ≠ 0`, the function
`q = (α e^z + β e^{-z}) / g` is real only where `|q| < 1`. So `1 - q²` avoids the branch cut. -/
lemma one_sub_sq_mem {α β g : ℝ} (hg : g ≠ 0) {z : ℂ} (h1 : expSumR α (-β) z.re ≠ 0)
    (h2 : |expSumR α β z.re| < |g|) : 1 - (expSum α β z / g) ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hcon
  simp only [not_or, not_lt, not_not] at hcon
  obtain ⟨hre, him⟩ := hcon
  have er : (expSum α β z / g).re = expSumR α β z.re * Real.cos z.im / g := by
    rw [Complex.div_ofReal_re, expSum_re]
  have ei : (expSum α β z / g).im = expSumR α (-β) z.re * Real.sin z.im / g := by
    rw [Complex.div_ofReal_im, expSum_im]
  set q := expSum α β z / g
  have h3 : q.re * q.im = 0 := by
    have : (1 - q ^ 2).im = -(2 * (q.re * q.im)) := by
      rw [pow_two, Complex.sub_im, Complex.mul_im, Complex.one_im]; ring
    linarith
  have h4 : 1 ≤ q.re ^ 2 - q.im ^ 2 := by
    have : (1 - q ^ 2).re = 1 - (q.re ^ 2 - q.im ^ 2) := by
      rw [pow_two, Complex.sub_re, Complex.mul_re, Complex.one_re]; ring
    linarith
  have h5 : q.im = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · rw [h] at h4; nlinarith [sq_nonneg q.im]
    · exact h
  have h6 : Real.sin z.im = 0 := by
    rw [ei] at h5
    exact (mul_eq_zero.1 ((div_eq_zero_iff.1 h5).resolve_right hg)).resolve_left h1
  have h7 : Real.cos z.im ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq z.im
    rw [h6] at this
    linarith
  have h8 : q.re ^ 2 = expSumR α β z.re ^ 2 / g ^ 2 := by
    rw [er, div_pow, mul_pow, h7, mul_one]
  have h9 : expSumR α β z.re ^ 2 < g ^ 2 := sq_lt_sq.2 h2
  have h10 : expSumR α β z.re ^ 2 / g ^ 2 < 1 :=
    (div_lt_one (lt_of_le_of_lt (sq_nonneg _) h9)).2 h9
  rw [h5] at h4
  linarith

/-! ### The arc cosine -/

/-- The branch `-i log (w + i √(1 - w²))` of the arc cosine. -/
noncomputable def carccos (w : ℂ) : ℂ :=
  -Complex.I * Complex.log (w + Complex.I * (1 - w ^ 2) ^ (2⁻¹ : ℂ))

lemma analyticAt_sqrt {w : ℂ} (hw : 1 - w ^ 2 ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun w : ℂ => (1 - w ^ 2) ^ (2⁻¹ : ℂ)) w :=
  (analyticAt_const.sub (analyticAt_id.pow 2)).cpow analyticAt_const hw

lemma analyticAt_carccos {w : ℂ} (hw : 1 - w ^ 2 ∈ Complex.slitPlane) :
    AnalyticAt ℂ carccos w := by
  refine analyticAt_const.mul ((analyticAt_id.add
    (analyticAt_const.mul (analyticAt_sqrt hw))).clog ?_)
  set s := (1 - w ^ 2) ^ (2⁻¹ : ℂ) with hs
  have hs2 : s ^ 2 = 1 - w ^ 2 := Complex.cpow_ofNat_inv_pow _ 2
  change w + Complex.I * s ∈ Complex.slitPlane
  by_contra hcon
  rw [Complex.mem_slitPlane_iff_not_le_zero, not_not] at hcon
  obtain ⟨r, hr⟩ : ∃ r : ℝ, w + Complex.I * s = r :=
    ⟨(w + Complex.I * s).re, by
      refine Complex.ext rfl ?_
      rw [Complex.ofReal_im]
      exact (Complex.le_def.1 hcon).2⟩
  have h1 : (r : ℂ) ^ 2 - 2 * r * w + 1 = 0 := by
    have e : Complex.I * s = r - w := by rw [← hr]; ring
    have e2 : (Complex.I * s) ^ 2 = (r - w) ^ 2 := by rw [e]
    rw [mul_pow, Complex.I_sq, hs2] at e2
    linear_combination -e2
  have hr0 : r ≠ 0 := by
    rintro rfl
    norm_num at h1
  have h2 : w = ((r ^ 2 + 1) / (2 * r) : ℝ) := by
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
    push_cast
    rw [eq_div_iff (mul_ne_zero two_ne_zero this)]
    linear_combination -h1
  have h3 : 1 - w ^ 2 = ((1 - ((r ^ 2 + 1) / (2 * r)) ^ 2 : ℝ) : ℂ) := by
    rw [h2]; push_cast; ring
  rw [h3, Complex.ofReal_mem_slitPlane, div_pow, sub_pos,
    div_lt_one (by positivity)] at hw
  nlinarith [sq_nonneg (r ^ 2 - 1)]

lemma sqrt_cos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) :
    (1 - (Real.cos θ : ℂ) ^ 2) ^ (2⁻¹ : ℂ) = Real.sin θ := by
  have e : 1 - (Real.cos θ : ℂ) ^ 2 = (Real.sin θ : ℂ) ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ
    have h2 : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by exact_mod_cast this
    linear_combination -h2
  rw [e]
  refine Complex.sq_cpow_two_inv ?_
  rw [Complex.ofReal_re]
  exact Real.sin_pos_of_pos_of_lt_pi h0 h1

lemma carccos_cos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) : carccos (Real.cos θ) = θ := by
  have e : (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) = Complex.exp (θ * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have him : (θ * Complex.I : ℂ).im = θ := by simp
  rw [carccos, sqrt_cos h0 h1, e,
    Complex.log_exp (by rw [him]; linarith) (by rw [him]; exact h1.le)]
  linear_combination -(θ : ℂ) * Complex.I_sq

/-! ### The family `α e^y + β e^{-y} = γ cos (x - x₀)` -/

/-- The phase and the sign of the cosine can be chosen so that a given point with `sin ≠ 0` lies in
the first half period. -/
lemma exists_phase {γ x₀ x₁ : ℝ} (hγ : γ ≠ 0) (h : Real.sin (x₁ - x₀) ≠ 0) :
    ∃ c g : ℝ, g ≠ 0 ∧ (∀ x, γ * Real.cos (x - x₀) = g * Real.cos (x - c)) ∧
      0 < x₁ - c ∧ x₁ - c < Real.pi := by
  set k := ⌊(x₁ - x₀) / Real.pi⌋ with hk
  have hpi := Real.pi_pos
  have h1 : (k : ℝ) * Real.pi ≤ x₁ - x₀ := (le_div_iff₀ hpi).1 (Int.floor_le _)
  have h2 : x₁ - x₀ < (k + 1) * Real.pi := (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one _)
  have hs : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by
    rw [← mul_zpow]; norm_num
  refine ⟨x₀ + k * Real.pi, γ * (-1) ^ k, mul_ne_zero hγ (zpow_ne_zero _ (by norm_num)),
    fun x => ?_, ?_, by linarith⟩
  · rw [← sub_sub, Real.cos_sub_int_mul_pi]
    linear_combination (-γ * Real.cos (x - x₀)) * hs
  · refine lt_of_le_of_ne (by linarith) fun h3 => h ?_
    have : x₁ - x₀ = k * Real.pi := by linarith
    rw [this]
    exact Real.sin_int_mul_pi k

section cosh_cos

variable {α β g c a b : ℝ} {y : ℝ → ℝ}

/-- Differentiation of `α e^y + β e^{-y} = g cos (x - c)`. -/
lemma cosh_cos_deriv (hy : ∀ x ∈ Ioo a b, DifferentiableAt ℝ y x)
    (h : ∀ x ∈ Ioo a b, expSumR α β (y x) = g * Real.cos (x - c)) :
    ∀ x ∈ Ioo a b, expSumR α (-β) (y x) * deriv y x = -(g * Real.sin (x - c)) := by
  intro x hx
  have h1 := (hy x hx).hasDerivAt
  have h2 : HasDerivAt (fun x => expSumR α β (y x))
      (α * (Real.exp (y x) * deriv y x) + β * (Real.exp (-y x) * -deriv y x)) x :=
    (h1.exp.const_mul α).add (h1.neg.exp.const_mul β)
  have h3 : HasDerivAt (fun x => g * Real.cos (x - c)) (g * (-Real.sin (x - c) * 1)) x :=
    (((hasDerivAt_id x).sub_const c).cos).const_mul g
  have h4 : (fun x => expSumR α β (y x)) =ᶠ[𝓝 x] fun x => g * Real.cos (x - c) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) h
  have h5 := h2.unique (h3.congr_of_eventuallyEq h4)
  rw [expSumR]
  linear_combination h5

/-- `(α e^u - β e^{-u})² = (α e^u + β e^{-u})² - 4αβ`. -/
lemma expSumR_sq (α β u : ℝ) : expSumR α (-β) u ^ 2 = expSumR α β u ^ 2 - 4 * α * β := by
  have h : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  rw [expSumR, expSumR]
  linear_combination (-4 * α * β) * h

/-- **The first step.** From a relation between `x`, `y` and `y'` one gets a relation between `y'`
and `x` alone, near a point `x₁`. -/
lemma cosh_cos_remove (hg : g ≠ 0) (hy : ∀ x ∈ Ioo a b, DifferentiableAt ℝ y x)
    (h : ∀ x ∈ Ioo a b, expSumR α β (y x) = g * Real.cos (x - c)) {x₁ : ℝ} (hx₁ : x₁ ∈ Ioo a b)
    (h0 : 0 < x₁ - c) (hpi : x₁ - c < Real.pi) (hcos : Real.cos (x₁ - c) ≠ 0)
    {F : MvPolynomial (Fin 3) ℝ} (hF : F ≠ 0)
    (hFy : ∀ x ∈ Ioo a b, eval ![x, y x, deriv y x] F = 0) :
    ∃ G : MvPolynomial (Fin 2) ℂ, G ≠ 0 ∧
      ∀ᶠ x : ℝ in 𝓝 x₁, eval ![((deriv y x : ℝ) : ℂ), (x : ℂ)] G = 0 := by
  have hD := cosh_cos_deriv hy h
  have hsin : 0 < Real.sin (x₁ - c) := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have hDy : expSumR α (-β) (y x₁) * deriv y x₁ ≠ 0 := by
    rw [hD x₁ hx₁]
    exact neg_ne_zero.2 (mul_ne_zero hg hsin.ne')
  have hD1 : expSumR α (-β) (y x₁) ≠ 0 := left_ne_zero_of_mul hDy
  have hP1 : expSumR α β (y x₁) ≠ 0 := by
    rw [h x₁ hx₁]; exact mul_ne_zero hg hcos
  have hQ1 : |expSumR α β (y x₁)| < |g| := by
    rw [h x₁ hx₁, abs_mul]
    have h1 : |Real.cos (x₁ - c)| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one]
      have := Real.sin_sq_add_cos_sq (x₁ - c)
      nlinarith [pow_pos hsin 2]
    exact mul_lt_of_lt_one_right (abs_pos.2 hg) h1
  -- a strip around `y x₁`
  obtain ⟨ε, hε, hstrip⟩ : ∃ ε > 0, ∀ u, |u - y x₁| < ε → expSumR α (-β) u ≠ 0 ∧
      expSumR α β u ≠ 0 ∧ |expSumR α β u| < |g| := by
    have e1 := (continuous_expSumR α (-β)).continuousAt.eventually_ne hD1
    have e2 := (continuous_expSumR α β).continuousAt.eventually_ne hP1
    have e3 : ∀ᶠ u in 𝓝 (y x₁), |expSumR α β u| < |g| :=
      (continuous_expSumR α β).abs.continuousAt.eventually_lt continuousAt_const hQ1
    obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and e3))
    exact ⟨ε, hε, fun u hu => hh hu⟩
  set U : Set ℂ := Complex.reLm ⁻¹' Metric.ball (y x₁) ε with hU
  have hUo : IsOpen U := Metric.isOpen_ball.preimage Complex.continuous_re
  have hUc : IsPreconnected U := ((convex_ball _ _).linear_preimage Complex.reLm).isPreconnected
  have hmem : ∀ z ∈ U, expSumR α (-β) z.re ≠ 0 ∧ expSumR α β z.re ≠ 0 ∧
      |expSumR α β z.re| < |g| := fun z hz => hstrip z.re hz
  have hyU : ((y x₁ : ℝ) : ℂ) ∈ U := Metric.mem_ball_self hε
  -- the functions `y'` and `x` of `y`
  set Z : ℂ → ℂ := fun w =>
    -(g * (1 - (expSum α β w / g) ^ 2) ^ (2⁻¹ : ℂ)) / expSum α (-β) w with hZ
  set X : ℂ → ℂ := fun w => c + carccos (expSum α β w / g) with hX
  have hq : ∀ w, AnalyticAt ℂ (fun w => expSum α β w / g) w := fun w =>
    (analyticOnNhd_expSum α β univ w (mem_univ w)).div_const
  have hZa : AnalyticOnNhd ℂ Z U := by
    intro w hw
    obtain ⟨m1, m2, m3⟩ := hmem w hw
    refine AnalyticAt.div (analyticAt_const.mul ?_).neg
      (analyticOnNhd_expSum α (-β) univ w (mem_univ w))
      (expSum_ne_zero m1 (by rwa [neg_neg]))
    exact AnalyticAt.comp (f := fun w => expSum α β w / g)
      (analyticAt_sqrt (one_sub_sq_mem hg m1 m3)) (hq w)
  have hXa : AnalyticOnNhd ℂ X U := by
    intro w hw
    obtain ⟨m1, m2, m3⟩ := hmem w hw
    exact analyticAt_const.add (AnalyticAt.comp (f := fun w => expSum α β w / g)
      (analyticAt_carccos (one_sub_sq_mem hg m1 m3)) (hq w))
  -- the values on the curve
  have hval : ∀ᶠ x : ℝ in 𝓝 x₁, x ∈ Ioo a b ∧ Z (y x) = (deriv y x : ℝ) ∧ X (y x) = x := by
    have e1 : ∀ᶠ x in 𝓝 x₁, x ∈ Ioo a b := isOpen_Ioo.mem_nhds hx₁
    have e2 : ∀ᶠ x in 𝓝 x₁, 0 < x - c :=
      continuousAt_const.eventually_lt (by fun_prop : ContinuousAt (fun x => x - c) x₁) h0
    have e3 : ∀ᶠ x in 𝓝 x₁, x - c < Real.pi :=
      ContinuousAt.eventually_lt (by fun_prop : ContinuousAt (fun x => x - c) x₁)
        continuousAt_const hpi
    have e4 : ∀ᶠ x in 𝓝 x₁, expSumR α (-β) (y x) ≠ 0 :=
      ((continuous_expSumR α (-β)).continuousAt.comp
        (hy x₁ hx₁).continuousAt).eventually_ne hD1
    filter_upwards [e1, e2, e3, e4] with x x1 x2 x3 x4
    have e5 : expSum α β (y x) / g = (Real.cos (x - c) : ℝ) := by
      have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg
      rw [expSum_ofReal, h x x1, div_eq_iff hgc]
      push_cast; ring
    refine ⟨x1, ?_, ?_⟩
    · have x4c : ((expSumR α (-β) (y x) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast x4
      simp only [hZ]
      rw [e5, sqrt_cos x2 x3, expSum_ofReal, div_eq_iff x4c]
      have := hD x x1
      have h2 : ((expSumR α (-β) (y x) : ℝ) : ℂ) * (deriv y x : ℝ) =
          -((g : ℂ) * (Real.sin (x - c) : ℝ)) := by exact_mod_cast this
      linear_combination -h2
    · simp only [hX]
      rw [e5, carccos_cos x2 x3]
      push_cast; ring
  -- the relation with `y` as the first variable
  have hσ : Function.Injective (![2, 0, 1] : Fin 3 → Fin 3) := by decide
  set F' : MvPolynomial (Fin 3) ℂ := rename ![2, 0, 1] (map Complex.ofRealHom F) with hF'
  have hF'0 : F' ≠ 0 := by
    rw [hF', Ne, map_eq_zero_iff _ (rename_injective _ hσ)]
    exact map_ofReal_ne_zero hF
  have hrel : ∀ x ∈ Ioo a b,
      eval (Fin.cons ((y x : ℝ) : ℂ) ![((deriv y x : ℝ) : ℂ), (x : ℂ)] : Fin 3 → ℂ) F' = 0 := by
    intro x hx
    have e : (Fin.cons ((y x : ℝ) : ℂ) ![((deriv y x : ℝ) : ℂ), (x : ℂ)] : Fin 3 → ℂ) ∘
        ![2, 0, 1] = fun i => ((![x, y x, deriv y x] i : ℝ) : ℂ) := by
      funext i; fin_cases i <;> rfl
    rw [hF', eval_rename, e, eval_cast, hFy x hx, Complex.ofReal_zero]
  have hy1 : deriv y x₁ ≠ 0 := right_ne_zero_of_mul hDy
  have hfreq : ∃ᶠ w in 𝓝[≠] ((y x₁ : ℝ) : ℂ),
      eval (Fin.cons w ![Z w, X w] : Fin 3 → ℂ) F' = 0 := by
    refine frequently_of_eventually (hy x₁ hx₁).hasDerivAt hy1 ?_
    filter_upwards [hval] with x hx
    rw [hx.2.1, hx.2.2]
    exact hrel x hx.1
  obtain ⟨i, hi⟩ := exists_coeff_ne_zero hF'0
  have hper : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hUp : ∀ w ∈ U, w + 2 * Real.pi * Complex.I ∈ U := by
    intro w hw
    have e : (w + 2 * Real.pi * Complex.I).re = w.re := by simp
    change (w + 2 * Real.pi * Complex.I).re ∈ Metric.ball (y x₁) ε
    rw [e]
    exact hw
  have hrem := eval_coeff_eqOn hUc hUo subset_rfl ⟨_, hyU⟩ hper hUp (s := fun w => ![Z w, X w])
    (fun j => by fin_cases j; exacts [hZa, hXa])
    (fun w _ => by simp only [hZ, hX, expSum_periodic]) hyU hfreq i
  refine ⟨_, hi, ?_⟩
  have e1 : ∀ᶠ x in 𝓝 x₁, ((y x : ℝ) : ℂ) ∈ U :=
    (Complex.continuous_ofReal.continuousAt.comp (hy x₁ hx₁).continuousAt).eventually
      (hUo.mem_nhds hyU)
  filter_upwards [hval, e1] with x hx hxU
  have := hrem _ hxU
  rwa [hx.2.1, hx.2.2] at this

/-- The function `g² sin² (z - c) / (g² cos² (z - c) - δ)`, which is `y'²` on the curves. -/
noncomputable def slopeSq (g c δ : ℝ) (z : ℂ) : ℂ :=
  g ^ 2 * Complex.sin (z - c) ^ 2 / (g ^ 2 * Complex.cos (z - c) ^ 2 - δ)

/-- The zeros of `g² cos² (z - c) - δ` are countable. -/
lemma countable_zeros (hg : g ≠ 0) (δ : ℝ) :
    {z : ℂ | (g : ℂ) ^ 2 * Complex.cos (z - c) ^ 2 - δ = 0}.Countable := by
  have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg
  -- `t = e^{2i(z-c)}` satisfies `g² (t + 1)² = 4 δ t`
  set p : Polynomial ℂ := Polynomial.C ((g : ℂ) ^ 2) * (Polynomial.X + 1) ^ 2 -
    Polynomial.C (4 * (δ : ℂ)) * Polynomial.X with hp
  have hp0 : p ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp [hp, hgc] at this
  have hT : {t : ℂ | p.IsRoot t}.Finite := Polynomial.finite_setOfPred_isRoot hp0
  have h1 : {w : ℂ | Complex.exp (2 * Complex.I * w) ∈ {t : ℂ | p.IsRoot t}}.Countable :=
    countable_exp_mul (mul_ne_zero two_ne_zero Complex.I_ne_zero) hT
  refine (h1.preimage (sub_left_injective (b := (c : ℂ)))).mono fun z hz => ?_
  change Polynomial.eval _ p = 0
  have hz' : (g : ℂ) ^ 2 * Complex.cos (z - c) ^ 2 - δ = 0 := hz
  set w := z - (c : ℂ)
  have e1 : 2 * Complex.cos w * Complex.exp (Complex.I * w) =
      Complex.exp (2 * Complex.I * w) + 1 := by
    rw [Complex.two_cos, add_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; ring
    · rw [show -w * Complex.I + Complex.I * w = 0 by ring, Complex.exp_zero]
  have e2 : Complex.exp (Complex.I * w) ^ 2 = Complex.exp (2 * Complex.I * w) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp only [hp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  rw [← e1, ← e2]
  linear_combination (4 * Complex.exp (Complex.I * w) ^ 2) * hz'

/-- **The second step.** There is no relation between `x` and `y'` alone. -/
lemma cosh_cos_no_relation (hg : g ≠ 0) (hy : ∀ x ∈ Ioo a b, DifferentiableAt ℝ y x)
    (h : ∀ x ∈ Ioo a b, expSumR α β (y x) = g * Real.cos (x - c)) {x₁ : ℝ} (hx₁ : x₁ ∈ Ioo a b)
    (hsin : Real.sin (x₁ - c) ≠ 0) {G : MvPolynomial (Fin 2) ℂ} (hG : G ≠ 0) :
    ¬ ∀ᶠ x : ℝ in 𝓝 x₁, eval ![((deriv y x : ℝ) : ℂ), (x : ℂ)] G = 0 := by
  intro hGy
  have hD := cosh_cos_deriv hy h
  have hDy : expSumR α (-β) (y x₁) * deriv y x₁ ≠ 0 := by
    rw [hD x₁ hx₁]
    exact neg_ne_zero.2 (mul_ne_zero hg hsin)
  have hD1 : expSumR α (-β) (y x₁) ≠ 0 := left_ne_zero_of_mul hDy
  have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg
  obtain ⟨N, hN, hNG⟩ := exists_sq_relation hG
  refine hN ?_
  set B : ℂ → ℂ := fun z => (g : ℂ) ^ 2 * Complex.cos (z - c) ^ 2 - (4 * α * β : ℝ) with hB
  have hBan : ∀ z, AnalyticAt ℂ B z := fun z =>
    (by simp only [hB]; fun_prop : Differentiable ℂ B).analyticAt z
  have hBx : ∀ x ∈ Ioo a b, B x = ((expSumR α (-β) (y x) ^ 2 : ℝ) : ℂ) := by
    intro x hx
    rw [expSumR_sq, h x hx, hB]
    push_cast; ring
  set U : Set ℂ := {z | B z = 0}ᶜ with hU
  have hUo : IsOpen U :=
    (isClosed_eq (continuous_iff_continuousAt.2 fun z => (hBan z).continuousAt)
      continuous_const).isOpen_compl
  have hUp : IsPreconnected U := isPreconnected_compl_of_countable (countable_zeros hg _)
  have hx₁U : (x₁ : ℂ) ∈ U := by
    change B x₁ ≠ 0
    rw [hBx x₁ hx₁]
    exact_mod_cast pow_ne_zero 2 hD1
  have hsq : ∀ x ∈ Ioo a b, expSumR α (-β) (y x) ≠ 0 →
      ((deriv y x : ℝ) : ℂ) ^ 2 = slopeSq g c (4 * α * β) x := by
    intro x hx hne
    have e1 : B x ≠ 0 := by
      rw [hBx x hx]; exact_mod_cast pow_ne_zero 2 hne
    have e2 : slopeSq g c (4 * α * β) x = (g : ℂ) ^ 2 * Complex.sin (x - c) ^ 2 / B x := rfl
    rw [e2, eq_div_iff e1, hBx x hx]
    have := hD x hx
    have e3 : (deriv y x) ^ 2 * expSumR α (-β) (y x) ^ 2 = g ^ 2 * Real.sin (x - c) ^ 2 := by
      linear_combination (expSumR α (-β) (y x) * deriv y x - g * Real.sin (x - c)) * this
    exact_mod_cast e3
  have hc0 : (c : ℂ) ∈ U := by
    intro h0
    have h1 : (g : ℂ) ^ 2 = (4 * α * β : ℝ) := by
      have : B c = 0 := h0
      simp only [hB, sub_self, Complex.cos_zero, one_pow, mul_one] at this
      linear_combination this
    have h2 : g ^ 2 = 4 * α * β := by exact_mod_cast h1
    have h3 := expSumR_sq α β (y x₁)
    rw [h x₁ hx₁] at h3
    have h4 : 0 < expSumR α (-β) (y x₁) ^ 2 := by positivity
    have h5 := Real.sin_sq_add_cos_sq (x₁ - c)
    nlinarith [mul_nonneg (sq_nonneg g) (sq_nonneg (Real.sin (x₁ - c)))]
  have hfan : AnalyticOnNhd ℂ (slopeSq g c (4 * α * β)) U := fun z hz =>
    ((by fun_prop : Differentiable ℂ fun z : ℂ =>
      (g : ℂ) ^ 2 * Complex.sin (z - c) ^ 2).analyticAt z).div (hBan z) hz
  have hv0 : slopeSq g c (4 * α * β) c = 0 := by simp [slopeSq]
  have hv1 : slopeSq g c (4 * α * β) x₁ ≠ 0 := by
    rw [← hsq x₁ hx₁ hD1]
    exact pow_ne_zero 2 (by exact_mod_cast right_ne_zero_of_mul hDy)
  have hcosp : ∀ z : ℂ, Complex.cos (z + 2 * Real.pi - c) = Complex.cos (z - c) := fun z => by
    rw [add_sub_right_comm, Complex.cos_add_two_pi]
  have hsinp : ∀ z : ℂ, Complex.sin (z + 2 * Real.pi - c) = Complex.sin (z - c) := fun z => by
    rw [add_sub_right_comm, Complex.sin_add_two_pi]
  refine eq_zero_of_periodic hUp hUo (c := 2 * Real.pi)
    (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) (fun z hz => ?_) hfan
    (fun z _ => by rw [slopeSq, slopeSq, hcosp, hsinp])
    (infinite_image_of_ne hUp hUo hfan hx₁U hc0 (by rw [hv0]; exact hv1)) hx₁U ?_
  · change B _ ≠ 0
    simp only [hB, hcosp]
    exact hz
  · refine frequently_of_eventually (g := fun x => x) (hasDerivAt_id x₁) one_ne_zero
      (p := fun z => eval ![z, slopeSq g c (4 * α * β) z] N = 0) ?_
    have e4 : ∀ᶠ x in 𝓝 x₁, expSumR α (-β) (y x) ≠ 0 :=
      ((continuous_expSumR α (-β)).continuousAt.comp
        (hy x₁ hx₁).continuousAt).eventually_ne hD1
    filter_upwards [hGy, e4, isOpen_Ioo.mem_nhds hx₁] with x h1 h2 h3
    rw [← hsq x h3 h2]
    exact hNG _ _ h1

end cosh_cos

/-- An interval contains a point where `sin (2 (x - x₀)) ≠ 0`. -/
lemma exists_sin_two_mul_ne_zero {a b : ℝ} (hab : a < b) (x₀ : ℝ) :
    ∃ x ∈ Ioo a b, Real.sin (2 * (x - x₀)) ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  obtain ⟨m, hm⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 hab
  have h1 : HasDerivAt (fun x => Real.sin (2 * (x - x₀)))
      (Real.cos (2 * (m - x₀)) * (2 * 1)) m :=
    ((((hasDerivAt_id m).sub_const x₀).const_mul 2)).sin
  have h2 : (fun x => Real.sin (2 * (x - x₀))) =ᶠ[𝓝 m] fun _ => 0 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hm) hcon
  have h3 := h1.unique ((hasDerivAt_const m (0 : ℝ)).congr_of_eventuallyEq h2)
  have h4 := Real.sin_sq_add_cos_sq (2 * (m - x₀))
  rw [hcon m hm] at h4
  nlinarith

/-- A function with `α e^y + β e^{-y} = γ cos (x - x₀)`, `γ ≠ 0`, on an interval satisfies no
equation `F (x, y, y') = 0` with a polynomial `F ≠ 0`. -/
theorem no_relation_of_cosh_cos {α β γ x₀ a b : ℝ} {y : ℝ → ℝ} (hab : a < b) (hγ : γ ≠ 0)
    (hy : ∀ x ∈ Ioo a b, DifferentiableAt ℝ y x)
    (h : ∀ x ∈ Ioo a b,
      α * Real.exp (y x) + β * Real.exp (-y x) = γ * Real.cos (x - x₀))
    {F : MvPolynomial (Fin 3) ℝ} (hF : F ≠ 0) :
    ¬ ∀ x ∈ Ioo a b, eval ![x, y x, deriv y x] F = 0 := by
  intro hFy
  obtain ⟨x₁, hx₁, hs⟩ := exists_sin_two_mul_ne_zero hab x₀
  rw [Real.sin_two_mul] at hs
  have hsin : Real.sin (x₁ - x₀) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hs)
  have hcos : Real.cos (x₁ - x₀) ≠ 0 := right_ne_zero_of_mul hs
  obtain ⟨c, g, hg, hcg, h0, hpi⟩ := exists_phase hγ hsin
  have h' : ∀ x ∈ Ioo a b, expSumR α β (y x) = g * Real.cos (x - c) := fun x hx =>
    (h x hx).trans (hcg x)
  have hcos' : Real.cos (x₁ - c) ≠ 0 := by
    intro h1
    have := hcg x₁
    rw [h1, mul_zero] at this
    exact mul_ne_zero hγ hcos this
  obtain ⟨G, hG, hGy⟩ := cosh_cos_remove hg hy h' hx₁ h0 hpi hcos' hF hFy
  exact cosh_cos_no_relation hg hy h' hx₁ (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne' hG hGy

/-- The change of the scale in a polynomial. -/
lemma eval_scale (s : ℝ) (F : MvPolynomial (Fin 3) ℝ) (u v w : ℝ) :
    eval ![u, v, w] (aeval (![C s * X 0, C s * X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) ℝ) F) =
      eval ![s * u, s * v, w] F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]
    congr 1
    fin_cases i <;> simp

/-- **Proposition 8.2, exceptions.** Let `s > 0` and `γ ≠ 0`. A function with
`α e^{y/s} + β e^{-y/s} = γ cos ((x - x₀)/s)` on an interval is not panalgebraic there. -/
theorem not_panalgebraic_of_cosh_cos {α β γ x₀ s a b : ℝ} {y : ℝ → ℝ} (hab : a < b) (hγ : γ ≠ 0)
    (hs : 0 < s) (h : ∀ x ∈ Ioo a b,
      α * Real.exp (y x / s) + β * Real.exp (-(y x / s)) = γ * Real.cos ((x - x₀) / s)) :
    ¬ Panalgebraic y a b := by
  rintro ⟨hy, F, hF, hFy⟩
  have hmem : ∀ t ∈ Ioo (a / s) (b / s), s * t ∈ Ioo a b := fun t ht =>
    ⟨by have := (div_lt_iff₀ hs).1 ht.1; linarith, by have := (lt_div_iff₀ hs).1 ht.2; linarith⟩
  -- the curve scaled by `1 / s`
  set Y : ℝ → ℝ := fun t => y (s * t) / s with hY
  have hYd : ∀ t ∈ Ioo (a / s) (b / s), HasDerivAt Y (deriv y (s * t)) t := by
    intro t ht
    have h1 := (hy _ (hmem t ht)).hasDerivAt
    have h2 : HasDerivAt (fun t => s * t) s t := by simpa using (hasDerivAt_id t).const_mul s
    have h3 := (h1.comp t h2).div_const s
    rwa [mul_div_cancel_right₀ _ hs.ne'] at h3
  set φ : Fin 3 → MvPolynomial (Fin 3) ℝ := ![C s * X 0, C s * X 1, X 2] with hφ
  have hev : ∀ u v w : ℝ, eval ![u, v, w] (aeval φ F) = eval ![s * u, s * v, w] F :=
    eval_scale s F
  have hF' : aeval φ F ≠ 0 := by
    intro h0
    refine hF.ne_zero (MvPolynomial.funext fun v => ?_)
    have h1 := hev (v 0 / s) (v 1 / s) (v 2)
    rw [h0, map_zero, mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne'] at h1
    rw [map_zero, h1]
    congr 2
    funext i
    fin_cases i <;> rfl
  refine no_relation_of_cosh_cos (div_lt_div_of_pos_right hab hs) hγ (x₀ := x₀ / s) (α := α)
    (β := β) (y := Y) (fun t ht => (hYd t ht).differentiableAt) (fun t ht => ?_) hF' fun t ht => ?_
  · have h1 := h _ (hmem t ht)
    rw [h1, sub_div, mul_div_cancel_left₀ _ hs.ne']
  · rw [hev, (hYd t ht).deriv, hY, mul_div_cancel₀ _ hs.ne']
    exact hFy _ (hmem t ht)

/-- **Proposition 8.2, the hypertrigonometric *Lemniskatrix*.** No function with `sinh y = cos x` on
an interval is panalgebraic there. -/
theorem not_panalgebraic_lemniskatrix {a b : ℝ} {y : ℝ → ℝ} (hab : a < b)
    (h : ∀ x ∈ Ioo a b, Real.sinh (y x) = Real.cos x) : ¬ Panalgebraic y a b := by
  refine not_panalgebraic_of_cosh_cos (α := 1 / 2) (β := -(1 / 2)) (γ := 1) (x₀ := 0) (s := 1) hab
    one_ne_zero one_pos fun x hx => ?_
  rw [sub_zero, div_one, div_one, one_mul, ← h x hx, Real.sinh_eq]
  ring

/-- **Proposition 8.2, the catenary of equal resistance.** The curve `y = -s log (cos (x/s))` is not
panalgebraic on any interval on which `cos (x/s) > 0`. -/
theorem not_panalgebraic_catenary {a b s : ℝ} (hab : a < b) (hs : 0 < s)
    (h : ∀ x ∈ Ioo a b, 0 < Real.cos (x / s)) :
    ¬ Panalgebraic (fun x => -s * Real.log (Real.cos (x / s))) a b := by
  refine not_panalgebraic_of_cosh_cos (α := 0) (β := 1) (γ := 1) (x₀ := 0) (s := s) hab
    one_ne_zero hs fun x hx => ?_
  have e : -(-s * Real.log (Real.cos (x / s)) / s) = Real.log (Real.cos (x / s)) := by
    field_simp
  rw [e, Real.exp_log (h x hx), sub_zero]
  ring

/-- The ordinate `log (tan (π/4 + φ/2))` of the latitude `φ` in Mercator's map of the unit sphere.
-/
noncomputable def mercator (φ : ℝ) : ℝ := Real.log (Real.tan (Real.pi / 4 + φ / 2))

lemma tan_quarter {φ : ℝ} (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.tan (Real.pi / 4 + φ / 2) = (1 + Real.sin φ) / Real.cos φ := by
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ
  have hc' : 0 < Real.cos (Real.pi / 4 + φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩
  have e1 : Real.cos φ = 2 * Real.sin (Real.pi / 4 + φ / 2) * Real.cos (Real.pi / 4 + φ / 2) := by
    rw [← Real.sin_two_mul, show 2 * (Real.pi / 4 + φ / 2) = φ + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two]
  have e2 : 1 + Real.sin φ = 2 * Real.sin (Real.pi / 4 + φ / 2) ^ 2 := by
    have h1 : Real.cos (2 * (Real.pi / 4 + φ / 2)) = -Real.sin φ := by
      rw [show 2 * (Real.pi / 4 + φ / 2) = φ + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
    rw [Real.cos_two_mul, Real.cos_sq'] at h1
    linarith
  rw [Real.tan_eq_sin_div_cos, e2, div_eq_div_iff hc'.ne' hc.ne', e1]
  ring

/-- **Proposition 8.2, the Mercator-Sumner lines.** On the unit sphere the circle with the centre
at latitude `δ` and longitude `x₀` and with the angular radius `ζ` consists of the points of
latitude `φ` and longitude `x` with `cos ζ = sin δ sin φ + cos δ cos φ cos (x - x₀)`. If the centre
is not a pole, no arc of its image in Mercator's map, as a graph over the longitude, is
panalgebraic. (For a pole see `panalgebraic_sumner_pole`.) -/
theorem not_panalgebraic_sumner {δ ζ x₀ a b : ℝ} {φ : ℝ → ℝ} (hab : a < b)
    (hδ : Real.cos δ ≠ 0) (hφ : ∀ x ∈ Ioo a b, φ x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (h : ∀ x ∈ Ioo a b, Real.cos ζ =
      Real.sin δ * Real.sin (φ x) + Real.cos δ * Real.cos (φ x) * Real.cos (x - x₀)) :
    ¬ Panalgebraic (fun x => mercator (φ x)) a b := by
  refine not_panalgebraic_of_cosh_cos (α := (Real.cos ζ - Real.sin δ) / 2)
    (β := (Real.cos ζ + Real.sin δ) / 2) (γ := Real.cos δ) (x₀ := x₀) (s := 1) hab hδ one_pos
    fun x hx => ?_
  have hc : 0 < Real.cos (φ x) := Real.cos_pos_of_mem_Ioo (hφ x hx)
  have hsc := Real.sin_sq_add_cos_sq (φ x)
  have hs1 : 0 < 1 + Real.sin (φ x) := by nlinarith [pow_pos hc 2, Real.sin_le_one (φ x)]
  have e1 : Real.exp (mercator (φ x)) = (1 + Real.sin (φ x)) / Real.cos (φ x) := by
    rw [mercator, tan_quarter (hφ x hx), Real.exp_log (div_pos hs1 hc)]
  have e2 : Real.exp (-mercator (φ x)) = (1 - Real.sin (φ x)) / Real.cos (φ x) := by
    rw [Real.exp_neg, e1, inv_div, div_eq_div_iff hs1.ne' hc.ne']
    linear_combination hsc
  rw [div_one, div_one, e1, e2]
  have h1 := h x hx
  field_simp
  linear_combination 2 * h1

/-- A horizontal line is panalgebraic. -/
lemma panalgebraic_of_eq_const {y : ℝ → ℝ} {a b k : ℝ} (h : ∀ x ∈ Ioo a b, y x = k) :
    Panalgebraic y a b := by
  have hF : Irreducible (X 1 - C k : MvPolynomial (Fin 2) ℝ) := by
    have h1 : (X 1 - C k : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := by
      rw [sub_eq_add_neg, ← map_neg, totalDegree_add_eq_left_of_totalDegree_lt, totalDegree_X]
      rw [totalDegree_X, totalDegree_C]
      exact one_pos
    refine irreducible_of_totalDegree_eq_one h1 fun r hr => isUnit_iff_ne_zero.2 ?_
    rintro rfl
    have h2 : (X 1 - C k : MvPolynomial (Fin 2) ℝ) = 0 :=
      MvPolynomial.ext _ _ fun i => by
        rw [zero_dvd_iff.1 (hr i), AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    rw [h2, totalDegree_zero] at h1
    exact zero_ne_one h1
  refine panalgebraic_of_algebraic (fun x hx => ?_) hF fun x hx => ?_
  · exact (differentiableAt_const k).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds hx) h)
  · rw [map_sub, eval_X, eval_C, ← h x hx]
    exact sub_self _

/-- **Proposition 8.2, the Mercator-Sumner lines around a pole.** If the centre of the circle is a
pole, its image is a line `y = const`, which is panalgebraic. So the condition `cos δ ≠ 0` in
`not_panalgebraic_sumner` is needed. -/
theorem panalgebraic_sumner_pole {δ ζ x₀ a b : ℝ} {φ : ℝ → ℝ} (hδ : Real.cos δ = 0)
    (hφ : ∀ x ∈ Ioo a b, φ x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (h : ∀ x ∈ Ioo a b, Real.cos ζ =
      Real.sin δ * Real.sin (φ x) + Real.cos δ * Real.cos (φ x) * Real.cos (x - x₀)) :
    Panalgebraic (fun x => mercator (φ x)) a b := by
  have hs : Real.sin δ ^ 2 = 1 := by rw [Real.sin_sq, hδ]; norm_num
  refine panalgebraic_of_eq_const (k := mercator (Real.arcsin (Real.sin δ * Real.cos ζ)))
    fun x hx => ?_
  have h1 := h x hx
  rw [hδ, zero_mul, zero_mul, add_zero] at h1
  have h2 : Real.sin δ * Real.cos ζ = Real.sin (φ x) := by
    rw [h1, ← mul_assoc, ← pow_two, hs, one_mul]
  rw [h2, Real.arcsin_sin (hφ x hx).1.le (hφ x hx).2.le]

/-! ### The family `p e^{λx} + q e^{κy} = r` -/

/-- The function `ρ - σ e^{lz}` of period `2πi/l` avoids the negative real axis on a connected open
set that contains a given real point where it is positive, and an open part of which is invariant
under the period. -/
lemma exists_region {ρ σ l t₁ : ℝ} (hρ : 0 < ρ) (hσ : σ ≠ 0) (hl : l ≠ 0)
    (ht : 0 < ρ - σ * Real.exp (l * t₁)) :
    ∃ U V : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ IsOpen V ∧ V ⊆ U ∧ V.Nonempty ∧
      (∀ z ∈ V, z + 2 * Real.pi * Complex.I / l ∈ V) ∧ (t₁ : ℂ) ∈ U ∧
      ∀ z ∈ U, (ρ : ℂ) - σ * Complex.exp (l * z) ∈ Complex.slitPlane := by
  have hσ' : 0 < |σ| := abs_pos.2 hσ
  set L := Real.log (ρ / |σ|) with hL
  have hre : ∀ z : ℂ, ((ρ : ℂ) - σ * Complex.exp (l * z)).re =
      ρ - σ * (Real.exp (l * z.re) * Real.cos (l * z.im)) := fun z => by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.exp_re,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have him : ∀ z : ℂ, ((ρ : ℂ) - σ * Complex.exp (l * z)).im =
      -(σ * (Real.exp (l * z.re) * Real.sin (l * z.im))) := fun z => by
    rw [Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.exp_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, zero_sub]
  -- the half plane
  set U₁ : Set ℂ := (l • Complex.reLm) ⁻¹' Iio L with hU₁
  have mem₁ : ∀ z : ℂ, z ∈ U₁ ↔ l * z.re < L := fun z => Iff.rfl
  have ho₁ : IsOpen U₁ := isOpen_Iio.preimage (continuous_const.mul Complex.continuous_re)
  have hc₁ : IsPreconnected U₁ := ((convex_Iio L).linear_preimage _).isPreconnected
  have hs₁ : ∀ z ∈ U₁, (ρ : ℂ) - σ * Complex.exp (l * z) ∈ Complex.slitPlane := by
    intro z hz
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    have h1 : Real.exp (l * z.re) < ρ / |σ| :=
      (Real.lt_log_iff_exp_lt (div_pos hρ hσ')).1 ((mem₁ z).1 hz)
    rw [lt_div_iff₀ hσ'] at h1
    have h2 : σ * (Real.exp (l * z.re) * Real.cos (l * z.im)) ≤ Real.exp (l * z.re) * |σ| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have := Real.abs_cos_le_one (l * z.im)
      have h3 := mul_le_mul_of_nonneg_left this (mul_nonneg hσ'.le (Real.exp_pos (l * z.re)).le)
      linarith
    rw [hre]
    linarith
  have hn₁ : (((L - 1) / l : ℝ) : ℂ) ∈ U₁ := by
    rw [mem₁, Complex.ofReal_re, mul_div_cancel₀ _ hl]
    linarith
  have hp₁ : ∀ z ∈ U₁, z + 2 * Real.pi * Complex.I / l ∈ U₁ := by
    intro z hz
    have e : (z + 2 * Real.pi * Complex.I / l).re = z.re := by
      rw [Complex.add_re, Complex.div_ofReal_re]; simp
    rw [mem₁, e]
    exact hz
  rcases lt_or_gt_of_ne hσ with hneg | hpos
  · -- `σ < 0`: add the strip `|l Im z| < π`
    set U₂ : Set ℂ := (l • Complex.imLm) ⁻¹' Ioo (-Real.pi) Real.pi with hU₂
    have mem₂ : ∀ z : ℂ, z ∈ U₂ ↔ -Real.pi < l * z.im ∧ l * z.im < Real.pi := fun z => Iff.rfl
    have ho₂ : IsOpen U₂ := isOpen_Ioo.preimage (continuous_const.mul Complex.continuous_im)
    have hc₂ : IsPreconnected U₂ := ((convex_Ioo _ _).linear_preimage _).isPreconnected
    have hreal : ∀ t : ℝ, (t : ℂ) ∈ U₂ := fun t => by
      rw [mem₂, Complex.ofReal_im, mul_zero]
      exact ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
    refine ⟨U₁ ∪ U₂, U₁, ho₁.union ho₂, IsPreconnected.union _ hn₁ (hreal _) hc₁ hc₂, ho₁,
      subset_union_left, ⟨_, hn₁⟩, hp₁, Or.inr (hreal t₁), ?_⟩
    rintro z (hz | hz)
    · exact hs₁ z hz
    · obtain ⟨h1, h2⟩ := (mem₂ z).1 hz
      rw [Complex.mem_slitPlane_iff]
      by_cases h3 : Real.sin (l * z.im) = 0
      · left
        rw [Real.sin_eq_zero_iff_of_lt_of_lt h1 h2] at h3
        rw [hre, h3, Real.cos_zero, mul_one]
        nlinarith [Real.exp_pos (l * z.re)]
      · right
        rw [him]
        exact neg_ne_zero.2 (mul_ne_zero hσ (mul_ne_zero (Real.exp_pos _).ne' h3))
  · -- `σ > 0`: the half plane is enough
    refine ⟨U₁, U₁, ho₁, hc₁, ho₁, subset_rfl, ⟨_, hn₁⟩, hp₁, ?_, hs₁⟩
    rw [mem₁, Complex.ofReal_re, hL, Real.lt_log_iff_exp_lt (div_pos hρ hσ'), abs_of_pos hpos,
      lt_div_iff₀ hpos]
    linarith

lemma exp_shift {l : ℝ} (hl : l ≠ 0) (z : ℂ) :
    Complex.exp (l * (z + 2 * Real.pi * Complex.I / l)) = Complex.exp (l * z) := by
  have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  rw [mul_add, mul_div_cancel₀ _ hlc, Complex.exp_periodic]

/-- **The first step.** Removal of `t` from a relation between `t`, `m⁻¹ log (ρ - σ e^{lt})` and a
periodic function of `t`. -/
lemma log_remove {ρ σ l m t₁ : ℝ} (hρ : 0 < ρ) (hσ : σ ≠ 0) (hl : l ≠ 0)
    (ht : 0 < ρ - σ * Real.exp (l * t₁)) {D : ℂ → ℂ}
    (hD : ∀ z : ℂ, (ρ : ℂ) - σ * Complex.exp (l * z) ∈ Complex.slitPlane → AnalyticAt ℂ D z)
    (hDp : ∀ z, D (z + 2 * Real.pi * Complex.I / l) = D z)
    {H : MvPolynomial (Fin 3) ℂ} (hH : H ≠ 0)
    (h : ∃ᶠ z in 𝓝[≠] (t₁ : ℂ), eval (Fin.cons z
      ![(m : ℂ)⁻¹ * Complex.log (ρ - σ * Complex.exp (l * z)), D z] : Fin 3 → ℂ) H = 0) :
    ∃ G : MvPolynomial (Fin 2) ℂ, G ≠ 0 ∧ ∀ᶠ z in 𝓝 (t₁ : ℂ),
      eval ![(m : ℂ)⁻¹ * Complex.log (ρ - σ * Complex.exp (l * z)), D z] G = 0 := by
  obtain ⟨U, V, hUo, hU, hV, hVU, hVn, hVp, htU, hUs⟩ := exists_region hρ hσ hl ht
  obtain ⟨i, hi⟩ := exists_coeff_ne_zero hH
  have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  refine ⟨_, hi, Filter.eventually_of_mem (hUo.mem_nhds htU) ?_⟩
  refine eval_coeff_eqOn hU hV hVU hVn (div_ne_zero Complex.two_pi_I_ne_zero hlc) hVp
    (s := fun z => ![(m : ℂ)⁻¹ * Complex.log (ρ - σ * Complex.exp (l * z)), D z])
    (fun j => ?_) (fun z _ => by simp only [exp_shift hl, hDp]) htU h i
  fin_cases j
  · intro z hz
    exact analyticAt_const.mul ((analyticAt_const.sub
      (analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp')).clog (hUs z hz))
  · exact fun z hz => hD z (hUs z hz)

section exp_exp

variable {p q r l k a b : ℝ} {y : ℝ → ℝ}

/-- Differentiation of `p e^{lx} + q e^{ky} = r`. -/
lemma exp_exp_deriv (hy : ∀ x ∈ Ioo a b, DifferentiableAt ℝ y x)
    (h : ∀ x ∈ Ioo a b, p * Real.exp (l * x) + q * Real.exp (k * y x) = r) :
    ∀ x ∈ Ioo a b, p * l * Real.exp (l * x) + q * k * Real.exp (k * y x) * deriv y x = 0 := by
  intro x hx
  have h1 := (hy x hx).hasDerivAt
  have h2 : HasDerivAt (fun x => p * Real.exp (l * x) + q * Real.exp (k * y x))
      (p * (Real.exp (l * x) * (l * 1)) + q * (Real.exp (k * y x) * (k * deriv y x))) x :=
    (((hasDerivAt_id x).const_mul l).exp.const_mul p).add ((h1.const_mul k).exp.const_mul q)
  have h3 : (fun x => p * Real.exp (l * x) + q * Real.exp (k * y x)) =ᶠ[𝓝 x] fun _ => r :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) h
  have h4 := h2.unique ((hasDerivAt_const x r).congr_of_eventuallyEq h3)
  linear_combination h4

lemma inv_mul_log_exp {m : ℝ} (hm : m ≠ 0) {w : ℂ} (v : ℝ) (hw : w = (Real.exp (m * v) : ℝ)) :
    (m : ℂ)⁻¹ * Complex.log w = v := by
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  rw [hw, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.ofReal_mul,
    inv_mul_cancel_left₀ hmc]

/-- The case `r / q > 0`: `x` is removed first. -/
lemma exp_exp_case_one (hab : a < b) (hp : p ≠ 0) (hq : q ≠ 0) (hl : l ≠ 0) (hk : k ≠ 0)
    (hrq : 0 < r / q) (hy : ∀ x ∈ Ioo a b, DifferentiableAt ℝ y x)
    (h : ∀ x ∈ Ioo a b, p * Real.exp (l * x) + q * Real.exp (k * y x) = r)
    {F : MvPolynomial (Fin 3) ℝ} (hF : F ≠ 0) :
    ¬ ∀ x ∈ Ioo a b, eval ![x, y x, deriv y x] F = 0 := by
  intro hFy
  have hder := exp_exp_deriv hy h
  obtain ⟨x₁, hx₁⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 hab
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hw : ∀ x ∈ Ioo a b, r / q - p / q * Real.exp (l * x) = Real.exp (k * y x) := by
    intro x hx
    have := h x hx
    field_simp
    linarith
  have hwc : ∀ x ∈ Ioo a b, ((r / q : ℝ) : ℂ) - (p / q : ℝ) * Complex.exp (l * x) =
      (Real.exp (k * y x) : ℝ) := by
    intro x hx
    rw [← hw x hx]; push_cast; rfl
  -- `y'` as a function of `x`, and as a function of `y`
  set D : ℂ → ℂ := fun z => -(l / k : ℝ) * ((p / q : ℝ) * Complex.exp (l * z)) /
    ((r / q : ℝ) - (p / q : ℝ) * Complex.exp (l * z)) with hD
  set E : ℂ → ℂ := fun w => -(l / k : ℝ) * ((r / q : ℝ) * Complex.exp (-(k * w)) - 1) with hE
  have hy' : ∀ x ∈ Ioo a b, deriv y x =
      -(l / k) * (p / q * Real.exp (l * x)) / Real.exp (k * y x) := by
    intro x hx
    have h1 := hder x hx
    have h2 := (Real.exp_pos (k * y x)).ne'
    rw [eq_div_iff h2]
    field_simp
    linear_combination h1
  have hDx : ∀ x ∈ Ioo a b, D x = (deriv y x : ℝ) := by
    intro x hx
    simp only [hD]
    rw [hwc x hx, hy' x hx]
    push_cast; rfl
  have hEx : ∀ x ∈ Ioo a b, E (y x) = (deriv y x : ℝ) := by
    intro x hx
    have h1 : deriv y x = -(l / k) * (r / q * Real.exp (-(k * y x)) - 1) := by
      have h2 := (Real.exp_pos (k * y x)).ne'
      have h3 : p / q * Real.exp (l * x) = r / q - Real.exp (k * y x) := by linarith [hw x hx]
      have h4 : Real.exp (-(k * y x)) * Real.exp (k * y x) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [hy' x hx, div_eq_iff h2, h3]
      linear_combination (l / k * (r / q)) * h4
    simp only [hE]
    rw [h1]
    push_cast; rfl
  have hy1 : ∀ x ∈ Ioo a b, deriv y x ≠ 0 := by
    intro x hx
    rw [hy' x hx]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 (div_ne_zero hl hk))
      (mul_ne_zero (div_ne_zero hp hq) (Real.exp_pos _).ne')) (Real.exp_pos _).ne'
  obtain ⟨G, hG, hGz⟩ := log_remove (m := k) hrq (div_ne_zero hp hq) hl
    (by rw [hw x₁ hx₁]; exact Real.exp_pos _) (D := D)
    (fun z hz => (analyticAt_const.mul (analyticAt_const.mul
      (analyticAt_const.mul analyticAt_id).cexp')).div (analyticAt_const.sub
      (analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp'))
      (Complex.slitPlane_ne_zero hz))
    (fun z => by simp only [hD, exp_shift hl]) (map_ofReal_ne_zero hF)
    (frequently_of_eventually (g := fun x => x) (hasDerivAt_id x₁) one_ne_zero
      (p := fun z => eval (Fin.cons z ![(k : ℂ)⁻¹ * Complex.log ((r / q : ℝ) -
        (p / q : ℝ) * Complex.exp (l * z)), D z] : Fin 3 → ℂ) (map Complex.ofRealHom F) = 0)
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx₁) fun x hx => by
        rw [inv_mul_log_exp hk (y x) (hwc x hx), hDx x hx]
        have e : (Fin.cons (x : ℂ) ![((y x : ℝ) : ℂ), ((deriv y x : ℝ) : ℂ)] : Fin 3 → ℂ) =
            fun i => ((![x, y x, deriv y x] i : ℝ) : ℂ) := by
          funext i; fin_cases i <;> rfl
        rw [e, eval_cast, hFy x hx, Complex.ofReal_zero]))
  have hrel : ∀ᶠ x : ℝ in 𝓝 x₁, eval ![((y x : ℝ) : ℂ), E (y x)] G = 0 := by
    have h1 := Complex.continuous_ofReal.continuousAt.eventually hGz
    filter_upwards [h1, isOpen_Ioo.mem_nhds hx₁] with x h2 hx
    rwa [inv_mul_log_exp hk (y x) (hwc x hx), hDx x hx, ← hEx x hx] at h2
  have hEan : AnalyticOnNhd ℂ E univ := fun z _ =>
    analyticAt_const.mul ((analyticAt_const.mul
      (analyticAt_const.mul analyticAt_id).neg.cexp').sub analyticAt_const)
  refine hG (eq_zero_of_periodic isPreconnected_univ isOpen_univ
    (div_ne_zero Complex.two_pi_I_ne_zero hkc) (fun _ _ => mem_univ _) hEan (fun z _ => ?_)
    (infinite_image_of_ne isPreconnected_univ isOpen_univ hEan (mem_univ 0)
      (mem_univ ((Real.log 2 / k : ℝ) : ℂ)) ?_) (mem_univ ((y x₁ : ℝ) : ℂ))
    (frequently_of_eventually (hy x₁ hx₁).hasDerivAt (hy1 x₁ hx₁)
      (p := fun z => eval ![z, E z] G = 0) hrel))
  · simp only [hE, Complex.exp_neg, exp_shift hk]
  · have e1 : E 0 = ((-(l / k) * (r / q - 1) : ℝ) : ℂ) := by
      simp only [hE, mul_zero, neg_zero, Complex.exp_zero, mul_one]; push_cast; rfl
    have e2 : E ((Real.log 2 / k : ℝ) : ℂ) = ((-(l / k) * (r / q * 2⁻¹ - 1) : ℝ) : ℂ) := by
      have h1 : Complex.exp (-(k * ((Real.log 2 / k : ℝ) : ℂ))) = ((2⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hk, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
          Real.exp_neg, Real.exp_log two_pos]
      simp only [hE]
      rw [h1]; push_cast; rfl
    rw [e1, e2, Ne, Complex.ofReal_inj]
    intro h1
    have h2 := mul_left_cancel₀ (neg_ne_zero.2 (div_ne_zero hl hk)) h1
    linarith

/-- The case `r / p > 0`: `y` is removed first. -/
lemma exp_exp_case_two (hab : a < b) (hp : p ≠ 0) (hq : q ≠ 0) (hl : l ≠ 0) (hk : k ≠ 0)
    (hrp : 0 < r / p) (hy : ∀ x ∈ Ioo a b, DifferentiableAt ℝ y x)
    (h : ∀ x ∈ Ioo a b, p * Real.exp (l * x) + q * Real.exp (k * y x) = r)
    {F : MvPolynomial (Fin 3) ℝ} (hF : F ≠ 0) :
    ¬ ∀ x ∈ Ioo a b, eval ![x, y x, deriv y x] F = 0 := by
  intro hFy
  have hder := exp_exp_deriv hy h
  obtain ⟨x₁, hx₁⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 hab
  have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  have hqpc : ((q / p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast div_ne_zero hq hp
  have hw : ∀ x ∈ Ioo a b, r / p - q / p * Real.exp (k * y x) = Real.exp (l * x) := by
    intro x hx
    have := h x hx
    field_simp
    linarith
  have hwc : ∀ x ∈ Ioo a b, ((r / p : ℝ) : ℂ) - (q / p : ℝ) * Complex.exp (k * (y x : ℝ)) =
      (Real.exp (l * x) : ℝ) := by
    intro x hx
    rw [← hw x hx]; push_cast; rfl
  -- `y'` as a function of `y`, and as a function of `x`
  set D : ℂ → ℂ := fun z => -(l / k : ℝ) * ((r / p : ℝ) - (q / p : ℝ) * Complex.exp (k * z)) /
    ((q / p : ℝ) * Complex.exp (k * z)) with hD
  set E : ℂ → ℂ := fun z => -(l / k : ℝ) * Complex.exp (l * z) /
    ((r / p : ℝ) - Complex.exp (l * z)) with hE
  have hy' : ∀ x ∈ Ioo a b, deriv y x =
      -(l / k) * Real.exp (l * x) / (q / p * Real.exp (k * y x)) := by
    intro x hx
    have h1 := hder x hx
    have h2 := (Real.exp_pos (k * y x)).ne'
    rw [eq_div_iff (mul_ne_zero (div_ne_zero hq hp) h2)]
    field_simp
    linear_combination h1
  have hDx : ∀ x ∈ Ioo a b, D (y x : ℝ) = (deriv y x : ℝ) := by
    intro x hx
    simp only [hD]
    rw [hwc x hx, hy' x hx]
    push_cast; rfl
  have hEx : ∀ x ∈ Ioo a b, E x = (deriv y x : ℝ) := by
    intro x hx
    have h1 : q / p * Real.exp (k * y x) = r / p - Real.exp (l * x) := by linarith [hw x hx]
    simp only [hE]
    rw [hy' x hx, h1]
    push_cast; rfl
  have hy1 : ∀ x ∈ Ioo a b, deriv y x ≠ 0 := by
    intro x hx
    rw [hy' x hx]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 (div_ne_zero hl hk)) (Real.exp_pos _).ne')
      (mul_ne_zero (div_ne_zero hq hp) (Real.exp_pos _).ne')
  have hσ : Function.Injective (![1, 0, 2] : Fin 3 → Fin 3) := by decide
  have hF' : rename (![1, 0, 2] : Fin 3 → Fin 3) (map Complex.ofRealHom F) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (rename_injective _ hσ)]
    exact map_ofReal_ne_zero hF
  obtain ⟨G, hG, hGz⟩ := log_remove (m := l) (t₁ := y x₁) hrp (div_ne_zero hq hp) hk
    (by rw [hw x₁ hx₁]; exact Real.exp_pos _) (D := D)
    (fun z _ => (analyticAt_const.mul (analyticAt_const.sub (analyticAt_const.mul
      (analyticAt_const.mul analyticAt_id).cexp'))).div (analyticAt_const.mul
      (analyticAt_const.mul analyticAt_id).cexp') (mul_ne_zero hqpc (Complex.exp_ne_zero _)))
    (fun z => by simp only [hD, exp_shift hk]) hF'
    (frequently_of_eventually (hy x₁ hx₁).hasDerivAt (hy1 x₁ hx₁)
      (p := fun z => eval (Fin.cons z ![(l : ℂ)⁻¹ * Complex.log ((r / p : ℝ) -
        (q / p : ℝ) * Complex.exp (k * z)), D z] : Fin 3 → ℂ)
        (rename ![1, 0, 2] (map Complex.ofRealHom F)) = 0)
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx₁) fun x hx => by
        rw [inv_mul_log_exp hl x (hwc x hx), hDx x hx]
        have e : (Fin.cons ((y x : ℝ) : ℂ) ![(x : ℂ), ((deriv y x : ℝ) : ℂ)] : Fin 3 → ℂ) ∘
            ![1, 0, 2] = fun i => ((![x, y x, deriv y x] i : ℝ) : ℂ) := by
          funext i; fin_cases i <;> rfl
        rw [eval_rename, e, eval_cast, hFy x hx, Complex.ofReal_zero]))
  have hrel : ∀ᶠ x : ℝ in 𝓝 x₁, eval ![(x : ℂ), E x] G = 0 := by
    have h1 := (Complex.continuous_ofReal.continuousAt.comp
      (hy x₁ hx₁).continuousAt).eventually hGz
    filter_upwards [h1, isOpen_Ioo.mem_nhds hx₁] with x h2 hx
    simp only [Function.comp_apply] at h2
    rwa [inv_mul_log_exp hl x (hwc x hx), hDx x hx, ← hEx x hx] at h2
  set U : Set ℂ := {z | Complex.exp (l * z) ∈ ({((r / p : ℝ) : ℂ)} : Set ℂ)}ᶜ with hU
  have hUp : IsPreconnected U :=
    isPreconnected_compl_of_countable (countable_exp_mul hlc (finite_singleton _))
  have hUo : IsOpen U :=
    (isClosed_singleton.preimage (by fun_prop : Continuous fun z : ℂ =>
      Complex.exp (l * z))).isOpen_compl
  have memU : ∀ z : ℂ, z ∈ U ↔ Complex.exp (l * z) ≠ (r / p : ℝ) := fun z => Iff.rfl
  have hEan : AnalyticOnNhd ℂ E U := fun z hz =>
    (analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp').div (analyticAt_const.sub
      (analyticAt_const.mul analyticAt_id).cexp') (sub_ne_zero.2 (Ne.symm ((memU z).1 hz)))
  have hpt : ∀ u : ℝ, 0 < u → Complex.exp (l * ((Real.log u / l : ℝ) : ℂ)) = (u : ℝ) := by
    intro u hu
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hl, ← Complex.ofReal_exp, Real.exp_log hu]
  have hEv : ∀ u : ℝ, 0 < u → E ((Real.log u / l : ℝ) : ℂ) =
      ((-(l / k) * u / (r / p - u) : ℝ) : ℂ) := by
    intro u hu
    simp only [hE]
    rw [hpt u hu]; push_cast; rfl
  refine hG (eq_zero_of_periodic hUp hUo (div_ne_zero Complex.two_pi_I_ne_zero hlc)
    (fun z hz => ?_) hEan (fun z _ => by simp only [hE, exp_shift hl])
    (infinite_image_of_ne hUp hUo hEan (z := ((Real.log (r / p / 2) / l : ℝ) : ℂ))
      (z' := ((Real.log (r / p / 3) / l : ℝ) : ℂ)) ?_ ?_ ?_) (z₀ := (x₁ : ℂ)) ?_
    (frequently_of_eventually (g := fun x => x) (hasDerivAt_id x₁) one_ne_zero
      (p := fun z => eval ![z, E z] G = 0) hrel))
  · rw [memU, exp_shift hl]; exact hz
  · rw [memU, hpt _ (by positivity), Ne, Complex.ofReal_inj]; intro h1; linarith
  · rw [memU, hpt _ (by positivity), Ne, Complex.ofReal_inj]; intro h1; linarith
  · rw [hEv _ (by positivity), hEv _ (by positivity), Ne, Complex.ofReal_inj]
    have hne := hrp.ne'
    have hlk := div_ne_zero hl hk
    have e1 : -(l / k) * (r / p / 2) / (r / p - r / p / 2) = -(l / k) := by
      rw [div_eq_iff (by intro h1; exact hne (by linarith))]; ring
    have e2 : -(l / k) * (r / p / 3) / (r / p - r / p / 3) = -(l / k) / 2 := by
      rw [div_eq_iff (by intro h1; exact hne (by linarith))]; ring
    rw [e1, e2]
    intro h1
    exact hlk (by linarith)
  · rw [memU, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Ne, Complex.ofReal_inj]
    intro h1
    have h2 := hw x₁ hx₁
    have h3 : q / p * Real.exp (k * y x₁) ≠ 0 :=
      mul_ne_zero (div_ne_zero hq hp) (Real.exp_pos _).ne'
    exact h3 (by linarith)

end exp_exp

/-- **Proposition 8.2, exceptions.** Let `p, q, r, l, k` be non-zero. A function with
`p e^{lx} + q e^{ky} = r` on an interval is not panalgebraic there. -/
theorem not_panalgebraic_of_exp_exp {p q r l k a b : ℝ} {y : ℝ → ℝ} (hab : a < b) (hp : p ≠ 0)
    (hq : q ≠ 0) (hr : r ≠ 0) (hl : l ≠ 0) (hk : k ≠ 0)
    (h : ∀ x ∈ Ioo a b, p * Real.exp (l * x) + q * Real.exp (k * y x) = r) :
    ¬ Panalgebraic y a b := by
  rintro ⟨hy, F, hF, hFy⟩
  rcases lt_or_gt_of_ne (div_ne_zero hr hq) with h1 | h1
  · rcases lt_or_gt_of_ne (div_ne_zero hr hp) with h2 | h2
    · -- both quotients negative is impossible
      obtain ⟨x, hx⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 hab
      have h3 := h x hx
      have e1 := Real.exp_pos (l * x)
      have e2 := Real.exp_pos (k * y x)
      rcases div_neg_iff.1 h1 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;>
        rcases div_neg_iff.1 h2 with ⟨h6, h7⟩ | ⟨h6, h7⟩
      · linarith [mul_neg_of_neg_of_pos h7 e1, mul_neg_of_neg_of_pos h5 e2]
      · linarith
      · linarith
      · linarith [mul_pos h7 e1, mul_pos h5 e2]
    · exact exp_exp_case_two hab hp hq hl hk h2 hy h hF.ne_zero hFy
  · exact exp_exp_case_one hab hp hq hl hk h1 hy h hF.ne_zero hFy

/-- **Proposition 8.2, the addition and subtraction logarithms.** For a base `B > 0`, `B ≠ 1` and
non-zero `u`, `v`, `m` the curve `y = log_B (u + v B^{mx})` is not panalgebraic on any interval
where the logarithm is defined. For `u = v = 1` this is the curve of the addition logarithms, for
`(u, v) = (1, -1)` and `(-1, 1)` that of the subtraction logarithms; `m = -1` covers the form
`log_B (1 ± B^{-x})`. -/
theorem not_panalgebraic_gauss_log {B u v m a b : ℝ} (hab : a < b) (hB : 0 < B) (hB1 : B ≠ 1)
    (hu : u ≠ 0) (hv : v ≠ 0) (hm : m ≠ 0) (h : ∀ x ∈ Ioo a b, 0 < u + v * B ^ (m * x)) :
    ¬ Panalgebraic (fun x => Real.logb B (u + v * B ^ (m * x))) a b := by
  have hL : Real.log B ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hB hB1
  refine not_panalgebraic_of_exp_exp (p := -v) (q := 1) (r := u) (l := Real.log B * m)
    (k := Real.log B) hab (neg_ne_zero.2 hv) one_ne_zero hu (mul_ne_zero hL hm) hL fun x hx => ?_
  rw [Real.logb, mul_div_cancel₀ _ hL, Real.exp_log (h x hx), Real.rpow_def_of_pos hB, mul_assoc]
  ring

end AstroidTower
