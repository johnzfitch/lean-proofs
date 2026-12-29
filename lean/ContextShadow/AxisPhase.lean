/-
"Every Context Casts a Shadow", Proposition 4.11, continued from `Sessions.lean`: the integrand on
the vertical path `x + it` for a shadow `g(τ) = Σ_{n≥1} b_n e^{2πinτ}`.

At `x = 0` every term of the integrand is a fixed coefficient times a positive real function of `t`,
for arbitrary complex `b_n` (`axis_expansion`).

For a single term the gain on the axis is in the phase and not in the size of `F''`: `|F''|` is
largest at `x = 0`. On a vertical path the factor `e^{2πinx}` is
constant, and the three terms that the product rule gives for `F''` have the same phase at `x = 0`,
where the modulus of the kernel is largest too. So for `k ≥ 0` and `b_n ≥ 0` the second derivative
is largest at `x = 0`, for every `t` (`norm_second_deriv_le_axis`), and strictly larger there than
at any `x ≠ 0` if `k > 0` (`norm_second_deriv_lt_axis`). In particular this holds for
`g = e^{2πinτ}` (`single_second_deriv_lt_axis`). For other coefficients the file proves only the
bound by the absolute values of the terms (`norm_second_deriv_le`).
-/
import ContextShadow.Integrand

namespace ContextShadow

open Complex MeasureTheory Set Filter Topology ComplexConjugate
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {k : ℝ} {b : ℕ → ℂ} {g : ℂ → ℂ}

/-! ### The terms on the axis -/

/-- **Proposition 4.11, the terms at `x = 0`.** For `g(τ) = Σ_{n≥1} b_n e^{2πinτ}` with arbitrary
complex coefficients the integrand `conj(g(it)) i^{1-k} (t+y)^{-k}` is the sum of the fixed
coefficients `conj(b_n) i^{1-k}` times the positive functions `e^{-2πnt} (t+y)^{-k}`. -/
theorem axis_expansion (k : ℝ) (h : IsQSeries b g) {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    (∀ n : ℕ, 0 < Real.exp (-(2 * Real.pi * (n + 1 : ℕ) * t)) * (t + y) ^ (-k)) ∧
    HasSum (fun n : ℕ => conj (b n) * I ^ (1 - (k : ℂ)) *
        ((Real.exp (-(2 * Real.pi * (n + 1 : ℕ) * t)) * (t + y) ^ (-k) : ℝ) : ℂ))
      (conj (g (t * I)) * I ^ (1 - (k : ℂ)) * (((t + y) ^ (-k) : ℝ) : ℂ)) := by
  have hty : 0 < t + y := by linarith
  refine ⟨fun n => by positivity, ?_⟩
  have h1 := h (t * I) (by simpa using ht)
  have h2 := (h1.map (starRingEnd ℂ) continuous_conj).mul_right
    (I ^ (1 - (k : ℂ)) * (((t + y) ^ (-k) : ℝ) : ℂ))
  convert h2 using 1
  · funext n
    have h3 : 2 * (Real.pi : ℂ) * I * (n + 1 : ℕ) * (t * I) =
        ((-(2 * Real.pi * (n + 1 : ℕ) * t) : ℝ) : ℂ) := by
      push_cast
      linear_combination (2 * Real.pi * (n + 1) * t : ℂ) * I_mul_I
    simp only [Function.comp_apply, map_mul]
    rw [h3, ← ofReal_exp, conj_ofReal, ofReal_mul]
    ring
  · ring

/-! ### The second derivative on a vertical path -/

/-- The integrand `conj(g(-z̄)) (z+iy)^{-k}` of the period integral at `iy`, on the vertical path
`z = x + it`. -/
noncomputable def vertIntegrand (k : ℝ) (g : ℂ → ℂ) (y x t : ℝ) : ℂ :=
  conj (g (((-x : ℝ) : ℂ) + t * I)) * ((x : ℂ) + ((t + y : ℝ) : ℂ) * I) ^ (-(k : ℂ))

lemma vertIntegrand_eq_form (k : ℝ) (g : ℂ → ℂ) (y x t : ℝ) :
    vertIntegrand k g y x t = form k g (y * I) (x + t * I) := by
  have h1 : -conj ((x : ℂ) + t * I) = ((-x : ℝ) : ℂ) + t * I := by simp; ring
  have h2 : (x : ℂ) + t * I + y * I = (x : ℂ) + ((t + y : ℝ) : ℂ) * I := by push_cast; ring
  rw [form, h1, h2, vertIntegrand]

lemma hasDerivAt_conj_vert {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f upperHalfPlaneSet) (x : ℝ) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => conj (f (x + t * I))) (-I * conj (deriv f (x + t * I))) t := by
  have h1 : ((x : ℂ) + t * I) ∈ upperHalfPlaneSet := by rw [mem_uhp]; simpa using ht
  have h2 := (hf.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds h1)).hasDerivAt
  have h3 : HasDerivAt (fun t : ℝ => (x : ℂ) + t * I) I t := by
    simpa using ((ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (x : ℂ)
  refine (HasDerivAt.star (h2.scomp t h3)).congr_deriv ?_
  change conj (I • deriv f (x + t * I)) = _
  rw [smul_eq_mul, map_mul, conj_I]

lemma hasDerivAt_vert_cpow (p : ℂ) (x : ℝ) {t y : ℝ} (h : 0 < t + y) :
    HasDerivAt (fun t : ℝ => ((x : ℂ) + ((t + y : ℝ) : ℂ) * I) ^ p)
      (p * I * ((x : ℂ) + ((t + y : ℝ) : ℂ) * I) ^ (p - 1)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (x : ℂ) + ((t + y : ℝ) : ℂ) * I) I t := by
    simpa using ((((hasDerivAt_id t).add_const y).ofReal_comp).mul_const I).const_add (x : ℂ)
  have h2 : (x : ℂ) + ((t + y : ℝ) : ℂ) * I ∈ slitPlane := Or.inr (by simpa using h.ne')
  have h3 := (hasDerivAt_id _).cpow_const (c := p) (x := (x : ℂ) + ((t + y : ℝ) : ℂ) * I) h2
  refine (h3.scomp t h1).congr_deriv ?_
  simp only [id_eq, smul_eq_mul, mul_one]
  ring

/-- The second derivative of the integrand on the path `x + it`. -/
lemma iteratedDeriv_vertIntegrand (k : ℝ) (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (x : ℝ)
    {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    iteratedDeriv 2 (vertIntegrand k g y x) t =
      -(conj (iteratedDeriv 2 g (((-x : ℝ) : ℂ) + t * I)) *
          ((x : ℂ) + ((t + y : ℝ) : ℂ) * I) ^ (-(k : ℂ)) +
        2 * k * (conj (iteratedDeriv 1 g (((-x : ℝ) : ℂ) + t * I)) *
          ((x : ℂ) + ((t + y : ℝ) : ℂ) * I) ^ (-(k : ℂ) - 1)) +
        k * (k + 1) * (conj (iteratedDeriv 0 g (((-x : ℝ) : ℂ) + t * I)) *
          ((x : ℂ) + ((t + y : ℝ) : ℂ) * I) ^ (-(k : ℂ) - 1 - 1))) := by
  have hg' : DifferentiableOn ℂ (deriv g) upperHalfPlaneSet := hg.deriv isOpen_upperHalfPlaneSet
  have hI := I_mul_I
  have h1 : ∀ s : ℝ, 0 < s → HasDerivAt (vertIntegrand k g y x)
      (-I * (conj (deriv g (((-x : ℝ) : ℂ) + s * I)) *
          ((x : ℂ) + ((s + y : ℝ) : ℂ) * I) ^ (-(k : ℂ)) +
        k * (conj (g (((-x : ℝ) : ℂ) + s * I)) *
          ((x : ℂ) + ((s + y : ℝ) : ℂ) * I) ^ (-(k : ℂ) - 1)))) s :=
    fun s hs => ((hasDerivAt_conj_vert hg (-x) hs).mul
      (hasDerivAt_vert_cpow (-(k : ℂ)) x (by linarith : 0 < s + y))).congr_deriv (by ring)
  have hty : 0 < t + y := by linarith
  have h2 := (((hasDerivAt_conj_vert hg' (-x) ht).mul (hasDerivAt_vert_cpow (-(k : ℂ)) x hty)).add
    (((hasDerivAt_conj_vert hg (-x) ht).mul
      (hasDerivAt_vert_cpow (-(k : ℂ) - 1) x hty)).const_mul (k : ℂ))).const_mul (-I)
  have h3 : deriv (vertIntegrand k g y x) =ᶠ[𝓝 t] fun s =>
      -I * (conj (deriv g (((-x : ℝ) : ℂ) + s * I)) *
          ((x : ℂ) + ((s + y : ℝ) : ℂ) * I) ^ (-(k : ℂ)) +
        k * (conj (g (((-x : ℝ) : ℂ) + s * I)) *
          ((x : ℂ) + ((s + y : ℝ) : ℂ) * I) ^ (-(k : ℂ) - 1))) := by
    filter_upwards [lt_mem_nhds ht] with s hs using (h1 s hs).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h3.deriv_eq]
  refine h2.deriv.trans ?_
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero]
  set A₀ := conj (g (((-x : ℝ) : ℂ) + t * I))
  set A₁ := conj (deriv g (((-x : ℝ) : ℂ) + t * I))
  set A₂ := conj (deriv (deriv g) (((-x : ℝ) : ℂ) + t * I))
  set Z₀ := ((x : ℂ) + ((t + y : ℝ) : ℂ) * I) ^ (-(k : ℂ))
  set Z₁ := ((x : ℂ) + ((t + y : ℝ) : ℂ) * I) ^ (-(k : ℂ) - 1)
  set Z₂ := ((x : ℂ) + ((t + y : ℝ) : ℂ) * I) ^ (-(k : ℂ) - 1 - 1)
  linear_combination (A₂ * Z₀ + 2 * k * (A₁ * Z₁) + k * (k + 1) * (A₀ * Z₂)) * hI

/-- The sum `Σ_{n≥1} |b_n| (2πn)^j e^{-2πnt}` of the absolute values of the terms. -/
noncomputable def absSeries (b : ℕ → ℂ) (j : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, ‖b n‖ * (2 * Real.pi * (n + 1 : ℕ)) ^ j * Real.exp (-(2 * Real.pi * (n + 1 : ℕ) * t))

/-- The bound of `|F''(t)|` by the absolute values of the terms, with `r = |x + i(t+y)|`. -/
noncomputable def absSecond (k : ℝ) (b : ℕ → ℂ) (t r : ℝ) : ℝ :=
  absSeries b 2 t * r ^ (-k) + 2 * k * (absSeries b 1 t * r ^ (-k - 1)) +
    k * (k + 1) * (absSeries b 0 t * r ^ (-k - 1 - 1))

lemma absSeries_nonneg (b : ℕ → ℂ) (j : ℕ) (t : ℝ) : 0 ≤ absSeries b j t :=
  tsum_nonneg fun n => by positivity

lemma norm_qterm_deriv (b : ℕ → ℂ) (j n : ℕ) (x t : ℝ) :
    ‖b n * (2 * Real.pi * I * (n + 1 : ℕ)) ^ j * exp (2 * Real.pi * I * (n + 1 : ℕ) *
      (x + t * I))‖ = ‖b n‖ * (2 * Real.pi * (n + 1 : ℕ)) ^ j *
        Real.exp (-(2 * Real.pi * (n + 1 : ℕ) * t)) := by
  have h1 := norm_qterm (fun n => b n * (2 * Real.pi * I * (n + 1 : ℕ)) ^ j) n (x + t * I)
  have h2 : ((x : ℂ) + t * I).im = t := by simp
  have h3 : ‖2 * (Real.pi : ℂ) * I * ((n + 1 : ℕ) : ℂ)‖ = 2 * Real.pi * (n + 1 : ℕ) := by
    rw [norm_mul, norm_mul, norm_mul, norm_I, norm_natCast, norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  rw [h2] at h1
  simp only [norm_mul, norm_pow, h3] at h1 ⊢
  simpa only [norm_mul] using h1

lemma IsQSeries.summable_abs (h : IsQSeries b g) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => ‖b n‖ * (2 * Real.pi * (n + 1 : ℕ)) ^ j *
      Real.exp (-(2 * Real.pi * (n + 1 : ℕ) * t)) := by
  have h1 := (h.iteratedDeriv j ((0 : ℝ) + t * I) (by simpa using ht)).summable.norm
  exact h1.congr fun n => norm_qterm_deriv b j n 0 t

lemma IsQSeries.norm_iteratedDeriv_le (h : IsQSeries b g) (j : ℕ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖_root_.iteratedDeriv j g (x + t * I)‖ ≤ absSeries b j t := by
  have h1 := h.iteratedDeriv j (x + t * I) (by simpa using ht)
  rw [← h1.tsum_eq]
  refine (norm_tsum_le_tsum_norm h1.summable.norm).trans (le_of_eq ?_)
  exact tsum_congr fun n => norm_qterm_deriv b j n x t

/-- For coefficients `b_n ≥ 0` the derivatives on the axis are `i^j` times the sums of the absolute
values. -/
lemma IsQSeries.iteratedDeriv_axis {β : ℕ → ℝ} (hβ : ∀ n, 0 ≤ β n)
    (h : IsQSeries (fun n => (β n : ℂ)) g) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    _root_.iteratedDeriv j g (t * I) = I ^ j * (absSeries (fun n => (β n : ℂ)) j t : ℂ) := by
  have h1 := h.iteratedDeriv j (t * I) (by simpa using ht)
  rw [← h1.tsum_eq, absSeries, ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have h3 : 2 * (Real.pi : ℂ) * I * (n + 1 : ℕ) * (t * I) =
      ((-(2 * Real.pi * (n + 1 : ℕ) * t) : ℝ) : ℂ) := by
    push_cast
    linear_combination (2 * Real.pi * (n + 1) * t : ℂ) * I_mul_I
  rw [h3, ← ofReal_exp, norm_real, Real.norm_of_nonneg (hβ n)]
  push_cast
  rw [show 2 * (Real.pi : ℂ) * I * (n + 1) = I * (2 * Real.pi * (n + 1)) by ring, mul_pow]
  ring

/-- **The bound on every vertical path.** For `k ≥ 0` and arbitrary coefficients,
`|F''(t)| ≤ r^{-k} Σ_n |b_n| ((2πn)² + 2k(2πn)/r + k(k+1)/r²) e^{-2πnt}` with
`r = |x + i(t+y)|`. -/
theorem norm_second_deriv_le (hk : 0 ≤ k) (hg : DifferentiableOn ℂ g upperHalfPlaneSet)
    (h : IsQSeries b g) (x : ℝ) {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    ‖iteratedDeriv 2 (vertIntegrand k g y x) t‖ ≤
      absSecond k b t ‖(x : ℂ) + ((t + y : ℝ) : ℂ) * I‖ := by
  have e1 : (-(k : ℂ) - 1) = ((-k - 1 : ℝ) : ℂ) := by push_cast; ring
  have e2 : (-(k : ℂ) - 1 - 1) = ((-k - 1 - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [iteratedDeriv_vertIntegrand k hg x ht hy, norm_neg, absSecond]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul, RCLike.norm_conj, ← ofReal_neg, norm_cpow_real]
    exact mul_le_mul_of_nonneg_right (h.norm_iteratedDeriv_le 2 (-x) ht)
      (Real.rpow_nonneg (norm_nonneg _) _)
  · rw [norm_mul, norm_mul (conj _), RCLike.norm_conj, e1, norm_cpow_real, norm_mul, norm_real,
      Real.norm_of_nonneg hk, RCLike.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.norm_iteratedDeriv_le 1 (-x) ht)
      (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity)
  · have e3 : ‖(k : ℂ) * (k + 1)‖ = k * (k + 1) := by
      rw [show (k : ℂ) * (k + 1) = ((k * (k + 1) : ℝ) : ℂ) by push_cast; ring, norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, norm_mul (conj _), RCLike.norm_conj, e2, norm_cpow_real, e3]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.norm_iteratedDeriv_le 0 (-x) ht)
      (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity)

/-- On the axis and for `b_n ≥ 0` the bound is an equality. -/
theorem norm_second_deriv_axis (hk : 0 ≤ k) (hg : DifferentiableOn ℂ g upperHalfPlaneSet)
    {β : ℕ → ℝ} (hβ : ∀ n, 0 ≤ β n) (h : IsQSeries (fun n => (β n : ℂ)) g) {t y : ℝ} (ht : 0 < t)
    (hy : 0 ≤ y) : ‖iteratedDeriv 2 (vertIntegrand k g y 0) t‖ =
      absSecond k (fun n => (β n : ℂ)) t (t + y) := by
  have hr : 0 < t + y := by linarith
  have hx : ((-0 : ℝ) : ℂ) + (t : ℂ) * I = t * I := by simp
  have hI1 : I ^ (-(k : ℂ) - 1) = I ^ (-(k : ℂ)) * I⁻¹ := by
    rw [cpow_sub _ _ I_ne_zero, cpow_one, div_eq_mul_inv]
  have hI2 : I ^ (-(k : ℂ) - 1 - 1) = I ^ (-(k : ℂ)) * I⁻¹ * I⁻¹ := by
    rw [cpow_sub _ _ I_ne_zero, cpow_one, hI1, div_eq_mul_inv]
  have hz : ∀ p : ℝ, (((0 : ℝ) : ℂ) + ((t + y : ℝ) : ℂ) * I) ^ (p : ℂ) =
      (((t + y) ^ p : ℝ) : ℂ) * I ^ (p : ℂ) := fun p => by
    rw [ofReal_zero, zero_add, ofReal_mul_cpow hr I_ne_zero, ofReal_cpow hr.le]
  have z0 := hz (-k)
  have z1 := hz (-k - 1)
  have z2 := hz (-k - 1 - 1)
  have e0 : ((-k : ℝ) : ℂ) = -(k : ℂ) := by push_cast; ring
  have e1 : ((-k - 1 : ℝ) : ℂ) = -(k : ℂ) - 1 := by push_cast; ring
  have e2 : ((-k - 1 - 1 : ℝ) : ℂ) = -(k : ℂ) - 1 - 1 := by push_cast; ring
  rw [e0] at z0
  rw [e1, hI1] at z1
  rw [e2, hI2] at z2
  have hN : ‖I ^ (-(k : ℂ))‖ = 1 := by
    rw [← ofReal_neg, norm_cpow_real, norm_I, Real.one_rpow]
  rw [iteratedDeriv_vertIntegrand k hg 0 ht hy, hx, z0, z1, z2, h.iteratedDeriv_axis hβ 2 ht,
    h.iteratedDeriv_axis hβ 1 ht, h.iteratedDeriv_axis hβ 0 ht]
  set S₀ := absSeries (fun n => (β n : ℂ)) 0 t with hS₀
  set S₁ := absSeries (fun n => (β n : ℂ)) 1 t with hS₁
  set S₂ := absSeries (fun n => (β n : ℂ)) 2 t with hS₂
  set J := I ^ (-(k : ℂ)) with hJ
  have h1 : 0 ≤ absSecond k (fun n => (β n : ℂ)) t (t + y) := by
    have a0 := absSeries_nonneg (fun n => (β n : ℂ)) 0 t
    have a1 := absSeries_nonneg (fun n => (β n : ℂ)) 1 t
    have a2 := absSeries_nonneg (fun n => (β n : ℂ)) 2 t
    rw [absSecond]
    positivity
  have key : -(conj (I ^ 2 * (S₂ : ℂ)) * ((((t + y) ^ (-k) : ℝ) : ℂ) * J) +
      2 * k * (conj (I ^ 1 * (S₁ : ℂ)) * ((((t + y) ^ (-k - 1) : ℝ) : ℂ) * (J * I⁻¹))) +
      k * (k + 1) * (conj (I ^ 0 * (S₀ : ℂ)) *
        ((((t + y) ^ (-k - 1 - 1) : ℝ) : ℂ) * (J * I⁻¹ * I⁻¹)))) =
      J * ((absSecond k (fun n => (β n : ℂ)) t (t + y) : ℝ) : ℂ) := by
    rw [absSecond, ← hS₀, ← hS₁, ← hS₂]
    simp only [map_mul, map_pow, conj_I, conj_ofReal, inv_I]
    push_cast
    linear_combination (-(S₂ : ℂ) * (((t + y) ^ (-k) : ℝ) : ℂ) * J -
      2 * k * S₁ * (((t + y) ^ (-k - 1) : ℝ) : ℂ) * J -
      k * (k + 1) * S₀ * (((t + y) ^ (-k - 1 - 1) : ℝ) : ℂ) * J) * I_mul_I
  rw [key, norm_mul, hN, one_mul, norm_real, Real.norm_of_nonneg h1]

lemma norm_vert (x : ℝ) (r : ℝ) :
    r ≤ ‖(x : ℂ) + (r : ℂ) * I‖ ∧ (x ≠ 0 → r < ‖(x : ℂ) + (r : ℂ) * I‖) := by
  have h1 : ‖(x : ℂ) + (r : ℂ) * I‖ = Real.sqrt (x ^ 2 + r ^ 2) := norm_add_mul_I x r
  rw [h1]
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), fun hx => Real.lt_sqrt_of_sq_lt (by
    have : 0 < x ^ 2 := by positivity
    linarith)⟩

/-- **Proposition 4.11, the size of the second derivative.** Let `k ≥ 0` and let
`g(τ) = Σ_{n≥1} b_n e^{2πinτ}` with `b_n ≥ 0`. For every `t > 0` the second derivative in `t` of the
integrand on the path `x + it` is largest at `x = 0`. -/
theorem norm_second_deriv_le_axis (hk : 0 ≤ k) (hg : DifferentiableOn ℂ g upperHalfPlaneSet)
    {β : ℕ → ℝ} (hβ : ∀ n, 0 ≤ β n) (h : IsQSeries (fun n => (β n : ℂ)) g) (x : ℝ) {t y : ℝ}
    (ht : 0 < t) (hy : 0 ≤ y) :
    ‖iteratedDeriv 2 (vertIntegrand k g y x) t‖ ≤
      ‖iteratedDeriv 2 (vertIntegrand k g y 0) t‖ := by
  have hr : 0 < t + y := by linarith
  refine (norm_second_deriv_le hk hg h x ht hy).trans ?_
  rw [norm_second_deriv_axis hk hg hβ h ht hy, absSecond, absSecond]
  have h1 := (norm_vert x (t + y)).1
  have a0 := absSeries_nonneg (fun n => (β n : ℂ)) 0 t
  have a1 := absSeries_nonneg (fun n => (β n : ℂ)) 1 t
  have a2 := absSeries_nonneg (fun n => (β n : ℂ)) 2 t
  have m : ∀ p : ℝ, p ≤ 0 → ‖(x : ℂ) + ((t + y : ℝ) : ℂ) * I‖ ^ p ≤ (t + y) ^ p :=
    fun p hp => Real.rpow_le_rpow_of_nonpos hr h1 hp
  have m0 := m (-k) (by linarith)
  have m1 := m (-k - 1) (by linarith)
  have m2 := m (-k - 1 - 1) (by linarith)
  gcongr

/-- **Proposition 4.11, the strict inequality.** For `k > 0`, `x ≠ 0` and coefficients `b_n ≥ 0`
that are not all zero the second derivative at `x` is smaller than at `x = 0`, for every `t > 0`. -/
theorem norm_second_deriv_lt_axis (hk : 0 < k) (hg : DifferentiableOn ℂ g upperHalfPlaneSet)
    {β : ℕ → ℝ} (hβ : ∀ n, 0 ≤ β n) (h : IsQSeries (fun n => (β n : ℂ)) g) {m : ℕ} (hm : 0 < β m)
    {x : ℝ} (hx : x ≠ 0) {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    ‖iteratedDeriv 2 (vertIntegrand k g y x) t‖ <
      ‖iteratedDeriv 2 (vertIntegrand k g y 0) t‖ := by
  have hr : 0 < t + y := by linarith
  refine (norm_second_deriv_le hk.le hg h x ht hy).trans_lt ?_
  rw [norm_second_deriv_axis hk.le hg hβ h ht hy, absSecond, absSecond]
  have h1 := (norm_vert x (t + y)).2 hx
  have a : ∀ j, 0 < absSeries (fun n => (β n : ℂ)) j t := fun j =>
    (h.summable_abs j ht).tsum_pos (fun n => by positivity) m (by
      have : 0 < ‖(β m : ℂ)‖ := by rwa [norm_real, Real.norm_of_nonneg hm.le]
      have := Real.pi_pos
      positivity)
  have q : ∀ p : ℝ, p < 0 → ‖(x : ℂ) + ((t + y : ℝ) : ℂ) * I‖ ^ p < (t + y) ^ p :=
    fun p hp => Real.rpow_lt_rpow_of_neg hr h1 hp
  have a0 := a 0
  have a1 := a 1
  have a2 := a 2
  have m0 := q (-k) (by linarith)
  have m1 := q (-k - 1) (by linarith)
  have m2 := q (-k - 1 - 1) (by linarith)
  gcongr

/-- **Proposition 4.11, the last sentence.** The strict inequality for one Fourier term
`g(τ) = e^{2πi(m+1)τ}`. -/
theorem single_second_deriv_lt_axis (hk : 0 < k) (m : ℕ) {x : ℝ} (hx : x ≠ 0) {t y : ℝ}
    (ht : 0 < t) (hy : 0 ≤ y) :
    ‖iteratedDeriv 2
        (vertIntegrand k (fun τ => exp (2 * Real.pi * I * (m + 1 : ℕ) * τ)) y x) t‖ <
      ‖iteratedDeriv 2
        (vertIntegrand k (fun τ => exp (2 * Real.pi * I * (m + 1 : ℕ) * τ)) y 0) t‖ := by
  refine norm_second_deriv_lt_axis (β := fun n => if n = m then 1 else 0) (m := m) hk
    (by fun_prop) (fun n => by split_ifs <;> norm_num) (fun τ _ => ?_) (by simp) hx ht hy
  have h1 := hasSum_single (f := fun n : ℕ => (((if n = m then 1 else 0 : ℝ)) : ℂ) *
    exp (2 * Real.pi * I * (n + 1 : ℕ) * τ)) m (fun n hn => by simp [hn])
  simpa using h1

end ContextShadow
