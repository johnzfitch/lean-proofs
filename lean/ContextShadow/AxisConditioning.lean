/-
"Every Context Casts a Shadow", Proposition 4.11, continued from `AxisPhase.lean`: whole series
`g(τ) = Σ_{n≥1} b_n e^{2πinτ}` with arbitrary complex coefficients. The paper compares the size of
`F''` for a single term only, and says that it makes no such comparison for a whole cusp form.

* On every path `x + it` with `x ≠ 0` the first nonzero term dominates for large `t`, and `|F''(t)|`
  is then smaller than on the axis (`second_deriv_axis_larger_eventually`). How large `t` must be
  depends on `x`. For small `t` this fails: see `AxisSize.lean`.
* What the axis gives is in the conditioning. If the shadow has constant sign on the axis, the
  terms of the quadrature sum do not cancel there (`axis_no_cancellation`,
  `axis_no_cancellation_integral`). On a path `x + it` with `x ≠ 0` the phase of the integrand is
  constant on no segment, for every nonzero shadow and `k ≠ 0`, so the integral is smaller than the
  integral of the absolute value (`integrand_phase_not_const`, `offaxis_cancellation`).

The proof for `x ≠ 0`: if the phase were constant on a segment, it would be constant for all `t > 0`
by analyticity. For large `t` the integrand is its first term, up to a factor `1 + O(e^{-2πt})`, and
the phase of the kernel `(x + i(t+y))^{-k}` differs from its limit by `kx/(t+y)`, to first order.
-/
import ContextShadow.AxisPhase
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit

namespace ContextShadow

open Complex MeasureTheory Set Filter Topology ComplexConjugate
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {k : ℝ} {b : ℕ → ℂ} {g : ℂ → ℂ}

/-! ### The integrand as a real analytic function of `t` -/

lemma analyticAt_vertIntegrand (k : ℝ) (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (x : ℝ)
    {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) : AnalyticAt ℝ (vertIntegrand k g y x) t := by
  have h1 : DifferentiableOn ℂ (fun z : ℂ => conj (g (-conj z)) * (z + y * I) ^ (-(k : ℂ)))
      upperHalfPlaneSet := by
    refine (differentiableOn_conj_neg hg).mul fun z hz => ?_
    have hz : 0 < z.im := hz
    have h2 : z + y * I ∈ slitPlane := Or.inr (by simp; linarith)
    exact ((differentiableAt_id.add_const _).cpow_const h2).differentiableWithinAt
  have hz : ((x : ℂ) + t * I) ∈ upperHalfPlaneSet := by rw [mem_uhp]; simpa using ht
  have h3 : AnalyticAt ℝ (fun z : ℂ => conj (g (-conj z)) * (z + y * I) ^ (-(k : ℂ)))
      ((x : ℂ) + t * I) :=
    (h1.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).restrictScalars
  have h4 : AnalyticAt ℝ (fun t : ℝ => (x : ℂ) + t * I) t := by
    have : AnalyticAt ℝ (fun t : ℝ => (t : ℂ)) t := ofRealCLM.analyticAt t
    fun_prop
  refine (h3.comp_of_eq h4 rfl).congr (Eventually.of_forall fun s => ?_)
  have h5 : -conj ((x : ℂ) + s * I) = ((-x : ℝ) : ℂ) + s * I := by simp; ring
  have h6 : (x : ℂ) + s * I + y * I = (x : ℂ) + ((s + y : ℝ) : ℂ) * I := by push_cast; ring
  simp only [Function.comp_apply, vertIntegrand, h5, h6]

lemma iteratedDeriv_vert_add (k : ℝ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (c : ℂ) (x : ℝ) {t y : ℝ} (ht : 0 < t)
    (hy : 0 ≤ y) (n : ℕ) :
    iteratedDeriv n (vertIntegrand k (fun τ => c * f τ + g τ) y x) t =
      conj c * iteratedDeriv n (vertIntegrand k f y x) t +
        iteratedDeriv n (vertIntegrand k g y x) t := by
  have h1 : vertIntegrand k (fun τ => c * f τ + g τ) y x =
      (fun t => conj c * vertIntegrand k f y x t) + vertIntegrand k g y x := by
    funext s
    simp only [vertIntegrand, Pi.add_apply, map_add, map_mul]
    ring
  have h2 := (analyticAt_vertIntegrand k hf x ht hy).contDiffAt (n := n)
  rw [h1, iteratedDeriv_add (contDiffAt_const.mul h2)
    (analyticAt_vertIntegrand k hg x ht hy).contDiffAt, iteratedDeriv_const_mul_field]

/-! ### The first term of the series -/

/-- A nonzero series is its first nonzero term plus a series that begins later. -/
lemma IsQSeries.first (h : IsQSeries b g) (hb : ∃ n, b n ≠ 0) :
    ∃ (m : ℕ) (b' : ℕ → ℂ) (g' : ℂ → ℂ), b m ≠ 0 ∧ (∀ n ≤ m, b' n = 0) ∧ IsQSeries b' g' ∧
      ∀ τ, g τ = b m * exp (2 * Real.pi * I * (m + 1 : ℕ) * τ) + g' τ := by
  classical
  refine ⟨Nat.find hb, Function.update b (Nat.find hb) 0,
    fun τ => g τ - b (Nat.find hb) * exp (2 * Real.pi * I * (Nat.find hb + 1 : ℕ) * τ),
    Nat.find_spec hb, fun n hn => ?_, fun τ hτ => ?_, fun τ => by ring⟩
  · rcases hn.eq_or_lt with rfl | hn
    · simp
    · rw [Function.update_of_ne hn.ne]
      exact not_not.1 (Nat.find_min hb hn)
  · have h1 := (h τ hτ).update (Nat.find hb) 0
    rw [zero_sub, neg_add_eq_sub] at h1
    convert h1 using 1
    funext n
    by_cases hn : n = Nat.find hb
    · subst hn; simp
    · rw [Function.update_of_ne hn, Function.update_of_ne hn]

lemma absSeries_tail (h : IsQSeries b g) {m : ℕ} (hb : ∀ n ≤ m, b n = 0) (j : ℕ) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) : absSeries b j t ≤
      absSeries b j s * Real.exp (-(2 * Real.pi * (m + 2 : ℕ) * (t - s))) := by
  rw [absSeries, absSeries, ← tsum_mul_right]
  refine (h.summable_abs j (hs.trans_le hst)).tsum_le_tsum (fun n => ?_)
    ((h.summable_abs j hs).mul_right _)
  rcases le_or_gt n m with hn | hn
  · simp [hb n hn]
  rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h1 : ((m + 2 : ℕ) : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (by omega : m + 2 ≤ n + 1)
  have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hst)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * Real.pi)
  linarith

lemma absSeries_single (m j : ℕ) (t : ℝ) :
    absSeries (fun n => if n = m then 1 else 0) j t =
      (2 * Real.pi * (m + 1 : ℕ)) ^ j * Real.exp (-(2 * Real.pi * (m + 1 : ℕ) * t)) := by
  rw [absSeries, tsum_eq_single m (fun n hn => by simp [hn])]
  simp

lemma isQSeries_single (m : ℕ) : IsQSeries (fun n => if n = m then 1 else 0)
    (fun τ => exp (2 * Real.pi * I * (m + 1 : ℕ) * τ)) := by
  intro τ _
  have h1 := hasSum_single (f := fun n : ℕ => (if n = m then (1 : ℂ) else 0) *
    exp (2 * Real.pi * I * (n + 1 : ℕ) * τ)) m (fun n hn => by simp [hn])
  simpa using h1


/-! ### Large `t` -/

lemma absSecond_anti (hk : 0 ≤ k) (b : ℕ → ℂ) (t : ℝ) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    absSecond k b t s ≤ absSecond k b t r := by
  have a0 := absSeries_nonneg b 0 t
  have a1 := absSeries_nonneg b 1 t
  have a2 := absSeries_nonneg b 2 t
  have m0 := Real.rpow_le_rpow_of_nonpos hr hrs (by linarith : -k ≤ 0)
  have m1 := Real.rpow_le_rpow_of_nonpos hr hrs (by linarith : -k - 1 ≤ 0)
  have m2 := Real.rpow_le_rpow_of_nonpos hr hrs (by linarith : -k - 1 - 1 ≤ 0)
  rw [absSecond, absSecond]
  gcongr

/-- The series of the later terms is smaller than the first term by the factor `e^{-2πt}`. -/
lemma absSecond_tail (hk : 0 ≤ k) (h : IsQSeries b g) {m : ℕ} (hb : ∀ n ≤ m, b n = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t r : ℝ, 1 ≤ t → 1 ≤ r →
      absSecond k b t r ≤ K * Real.exp (-(2 * Real.pi * (m + 2 : ℕ) * t)) := by
  set A : ℝ := absSeries b 2 1 + 2 * k * absSeries b 1 1 + k * (k + 1) * absSeries b 0 1 with hA
  have a0 := absSeries_nonneg b 0 1
  have a1 := absSeries_nonneg b 1 1
  have a2 := absSeries_nonneg b 2 1
  refine ⟨A * Real.exp (2 * Real.pi * (m + 2 : ℕ)), by positivity, fun t r ht hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have e : ∀ j, absSeries b j t ≤ absSeries b j 1 *
      Real.exp (-(2 * Real.pi * (m + 2 : ℕ) * (t - 1))) := fun j =>
    absSeries_tail h hb j one_pos ht
  set E := Real.exp (-(2 * Real.pi * (m + 2 : ℕ) * (t - 1))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hEe : E = Real.exp (2 * Real.pi * (m + 2 : ℕ)) *
      Real.exp (-(2 * Real.pi * (m + 2 : ℕ) * t)) := by
    rw [hE, ← Real.exp_add]; congr 1; ring
  have p : ∀ q : ℝ, q ≤ 0 → r ^ q ≤ 1 := fun q hq => Real.rpow_le_one_of_one_le_of_nonpos hr hq
  have p0 := p (-k) (by linarith)
  have p1 := p (-k - 1) (by linarith)
  have p2 := p (-k - 1 - 1) (by linarith)
  have q : ∀ (j : ℕ) (e : ℝ), r ^ e ≤ 1 → absSeries b j t * r ^ e ≤ absSeries b j 1 * E :=
    fun j e' he => (mul_le_of_le_one_right (absSeries_nonneg b j t) he).trans (e j)
  calc absSecond k b t r ≤ absSeries b 2 1 * E + 2 * k * (absSeries b 1 1 * E) +
        k * (k + 1) * (absSeries b 0 1 * E) :=
        add_le_add (add_le_add (q 2 _ p0) (mul_le_mul_of_nonneg_left (q 1 _ p1) (by positivity)))
          (mul_le_mul_of_nonneg_left (q 0 _ p2) (by positivity))
    _ = A * E := by rw [hA]; ring
    _ = _ := by rw [hEe]; ring

/-- The kernel is larger on the axis by at least a multiple of `r^{-k-2}`. -/
lemma rpow_sub_rpow_norm (hk : 0 < k) {x : ℝ} (hx : x ≠ 0) : ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, |x| ≤ r →
    c * r ^ (-(k + 2)) ≤ r ^ (-k) - ‖(x : ℂ) + (r : ℂ) * I‖ ^ (-k) := by
  have hx2 : 0 < x ^ 2 := by positivity
  refine ⟨k * x ^ 2 / 4 / (1 + k / 4), by positivity, fun r hr => ?_⟩
  have hr0 : 0 < r := (abs_pos.2 hx).trans_le hr
  set s := x ^ 2 / r ^ 2 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by positivity)]
    exact sq_le_sq.2 (by rwa [abs_of_pos hr0])
  have h1 : ‖(x : ℂ) + (r : ℂ) * I‖ ^ (-k) = r ^ (-k) * (1 + s) ^ (-(k / 2)) := by
    rw [norm_add_mul_I, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    have : x ^ 2 + r ^ 2 = r ^ 2 * (1 + s) := by rw [hs]; field_simp; ring
    rw [this, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast r 2,
      ← Real.rpow_mul hr0.le]
    congr 2 <;> push_cast <;> ring
  have h2 : s / 2 ≤ Real.log (1 + s) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by linarith))
    have : 1 - (1 + s)⁻¹ = s / (1 + s) := by field_simp; ring
    rw [this]
    exact div_le_div_of_nonneg_left hs0.le (by linarith) (by linarith)
  have h3 : (1 + s) ^ (-(k / 2)) ≤ (1 + k * s / 4)⁻¹ := by
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_log (by positivity : 0 < (1 + k * s / 4)⁻¹),
      Real.exp_le_exp, Real.log_inv]
    have h4 : Real.log (1 + k * s / 4) ≤ k * s / 4 := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + k * s / 4)
      linarith
    nlinarith
  have h5 : k * s / 4 / (1 + k / 4) ≤ 1 - (1 + k * s / 4)⁻¹ := by
    have : 1 - (1 + k * s / 4)⁻¹ = k * s / 4 / (1 + k * s / 4) := by field_simp; ring
    rw [this]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    nlinarith
  have h6 : r ^ (-(k + 2)) = r ^ (-k) * (r ^ 2)⁻¹ := by
    rw [neg_add, Real.rpow_add hr0, Real.rpow_neg hr0.le 2]
    norm_num
  have h7 : 0 < r ^ (-k) := Real.rpow_pos_of_pos hr0 _
  rw [h1, h6]
  calc _ = r ^ (-k) * (k * s / 4 / (1 + k / 4)) := by rw [hs]; field_simp
    _ ≤ r ^ (-k) * (1 - (1 + s) ^ (-(k / 2))) :=
      mul_le_mul_of_nonneg_left (h5.trans (by linarith)) h7.le
    _ = _ := by ring

/-- The sum of the series is holomorphic. -/
lemma IsQSeries.holo (h : IsQSeries b g) : DifferentiableOn ℂ g upperHalfPlaneSet := by
  intro τ hτ
  have hτ : 0 < τ.im := hτ
  set F : ℕ → ℂ → ℂ := fun n z => b n * exp (2 * Real.pi * I * (n + 1 : ℕ) * z) with hF
  set U : Set ℂ := {z | τ.im / 2 < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_im
  have hτU : τ ∈ U := by simp only [hU, mem_ofPred_eq]; linarith
  have hpos : (0 : ℝ) < (((τ.im / 2 : ℝ) : ℂ) * I).im := by simpa using hτ
  have hle : ∀ n z, z ∈ U → ‖F n z‖ ≤ ‖F n (((τ.im / 2 : ℝ) : ℂ) * I)‖ := by
    intro n z hz
    have hz : τ.im / 2 < z.im := hz
    simp only [hF]
    rw [norm_qterm, norm_qterm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have h1 : (((τ.im / 2 : ℝ) : ℂ) * I).im = τ.im / 2 := by simp
    rw [h1, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hz.le (by positivity)
  have h1 := differentiableOn_tsum_of_summable_norm (h _ hpos).summable.norm
    (fun n => fun z _ => by fun_prop) hUo hle
  refine DifferentiableAt.differentiableWithinAt ?_
  refine (h1.differentiableAt (hUo.mem_nhds hτU)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hτ] with w hw using (h w hw).tsum_eq.symm

/-- **Beyond Proposition 4.11, large `t`.** Let `g(τ) = Σ_{n≥1} b_n e^{2πinτ}` be any nonzero series
that converges on the upper half-plane, with complex coefficients, and let `k > 0`, `y ≥ 0` and
`x ≠ 0`. Then `|F''(t)|` is larger at `x = 0` than at `x` for all `t ≥ T`, where `T` depends on the
series, `k`, `y` and `x`. For small `t` this fails (`second_deriv_axis_smaller`). -/
theorem second_deriv_axis_larger_eventually (hk : 0 < k) {x y : ℝ} (hy : 0 ≤ y) (hx : x ≠ 0)
    (h : IsQSeries b g) (hb : ∃ n, b n ≠ 0) : ∀ᶠ t : ℝ in atTop,
      ‖iteratedDeriv 2 (vertIntegrand k g y x) t‖ <
        ‖iteratedDeriv 2 (vertIntegrand k g y 0) t‖ := by
  obtain ⟨m, b', g', hm, hb', h', hg⟩ := h.first hb
  have hs := isQSeries_single m
  have hsβ : IsQSeries (fun n => (((if n = m then 1 else 0 : ℝ)) : ℂ))
      (fun τ => exp (2 * Real.pi * I * (m + 1 : ℕ) * τ)) := by
    convert hs using 2 with n
    split_ifs <;> simp
  obtain ⟨K, hK, htail⟩ := absSecond_tail hk.le h' hb'
  obtain ⟨c, hc, hker⟩ := rpow_sub_rpow_norm hk hx
  have hbm : 0 < ‖b m‖ := norm_pos_iff.2 hm
  set ω : ℝ := 2 * Real.pi * (m + 1 : ℕ) with hω
  have hω0 : 0 < ω := by have := Real.pi_pos; positivity
  -- the comparison of the polynomial factor with `e^{-2πt}`
  have hlim : Tendsto (fun t : ℝ => 2 * K * Real.exp (2 * Real.pi * y) *
      ((t + y) ^ (k + 2) * Real.exp (-(2 * Real.pi) * (t + y)))) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k + 2) (2 * Real.pi)
      (by positivity)).comp (tendsto_atTop_add_const_right atTop y tendsto_id)
    simpa using h1.const_mul (2 * K * Real.exp (2 * Real.pi * y))
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop |x|,
    hlim.eventually (gt_mem_nhds (by positivity : 0 < ‖b m‖ * (ω ^ 2 * c)))] with t ht1 htx hlt
  have ht : 0 < t := by linarith
  have hr : 0 < t + y := by linarith
  have hr1 : 1 ≤ t + y := by linarith
  have hge := (norm_vert x (t + y)).1
  set ρ := ‖(x : ℂ) + ((t + y : ℝ) : ℂ) * I‖ with hρ
  have hsplit : ∀ x' : ℝ, iteratedDeriv 2 (vertIntegrand k g y x') t =
      conj (b m) * iteratedDeriv 2
        (vertIntegrand k (fun τ => exp (2 * Real.pi * I * (m + 1 : ℕ) * τ)) y x') t +
        iteratedDeriv 2 (vertIntegrand k g' y x') t := fun x' => by
    have hg' : g = fun τ => b m * exp (2 * Real.pi * I * (m + 1 : ℕ) * τ) + g' τ := funext hg
    rw [hg']
    exact iteratedDeriv_vert_add k (by fun_prop) h'.holo (b m) x' ht hy 2
  set Δ : ℕ → ℂ := fun n => if n = m then 1 else 0 with hΔ
  -- the two estimates
  have e1 : ‖iteratedDeriv 2 (vertIntegrand k g y x) t‖ ≤
      ‖b m‖ * absSecond k Δ t ρ + absSecond k b' t (t + y) := by
    rw [hsplit x]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (norm_second_deriv_le hk.le (by fun_prop) hs x ht hy)
        hbm.le
    · exact (norm_second_deriv_le hk.le h'.holo h' x ht hy).trans
        (absSecond_anti hk.le b' t hr hge)
  have e2 : ‖b m‖ * absSecond k Δ t (t + y) - absSecond k b' t (t + y) ≤
      ‖iteratedDeriv 2 (vertIntegrand k g y 0) t‖ := by
    have h1 := norm_second_deriv_axis hk.le (by fun_prop) (fun n => by split_ifs <;> norm_num)
      hsβ ht hy
    have h2 : (fun n => (((if n = m then 1 else 0 : ℝ)) : ℂ)) = Δ := by
      funext n; rw [hΔ]; simp only; split_ifs <;> simp
    rw [h2] at h1
    have h3 := norm_second_deriv_le hk.le h'.holo h' 0 ht hy
    rw [show ‖((0 : ℝ) : ℂ) + ((t + y : ℝ) : ℂ) * I‖ = t + y by
      rw [ofReal_zero, zero_add, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg hr.le]] at h3
    rw [hsplit 0]
    have h4 := norm_sub_le_norm_add (conj (b m) * iteratedDeriv 2
        (vertIntegrand k (fun τ => exp (2 * Real.pi * I * (m + 1 : ℕ) * τ)) y 0) t)
      (iteratedDeriv 2 (vertIntegrand k g' y 0) t)
    rw [norm_mul, RCLike.norm_conj, h1] at h4
    linarith
  -- the difference of the main terms
  have e3 : ω ^ 2 * Real.exp (-(ω * t)) * (c * (t + y) ^ (-(k + 2))) ≤
      absSecond k Δ t (t + y) - absSecond k Δ t ρ := by
    have h1 := hker (t + y) (by linarith)
    have p1 := Real.rpow_le_rpow_of_nonpos hr hge (by linarith : -k - 1 ≤ 0)
    have p2 := Real.rpow_le_rpow_of_nonpos hr hge (by linarith : -k - 1 - 1 ≤ 0)
    rw [absSecond, absSecond, hΔ, absSeries_single, absSeries_single, absSeries_single, ← hω]
    have q1 : 0 ≤ 2 * k * (ω ^ 1 * Real.exp (-(ω * t)) * ((t + y) ^ (-k - 1) - ρ ^ (-k - 1))) :=
      by have := sub_nonneg.2 p1; positivity
    have q2 : 0 ≤ k * (k + 1) * (ω ^ 0 * Real.exp (-(ω * t)) *
        ((t + y) ^ (-k - 1 - 1) - ρ ^ (-k - 1 - 1))) := by
      have := sub_nonneg.2 p2; positivity
    have q3 := mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ ω ^ 2 * Real.exp (-(ω * t)))
    linarith
  have e4 : 2 * absSecond k b' t (t + y) <
      ‖b m‖ * (ω ^ 2 * Real.exp (-(ω * t)) * (c * (t + y) ^ (-(k + 2)))) := by
    have hE : Real.exp (-(2 * Real.pi * (m + 2 : ℕ) * t)) =
        Real.exp (-(ω * t)) * (Real.exp (2 * Real.pi * y) *
          Real.exp (-(2 * Real.pi) * (t + y))) := by
      rw [← Real.exp_add, ← Real.exp_add, hω]; congr 1; push_cast; ring
    have hP : (t + y) ^ (k + 2) * (t + y) ^ (-(k + 2)) = 1 := by
      rw [← Real.rpow_add hr]; simp
    have hP0 : 0 < (t + y) ^ (-(k + 2)) := Real.rpow_pos_of_pos hr _
    have h1 := htail t (t + y) ht1 hr1
    have h2 := mul_lt_mul_of_pos_right hlt
      (mul_pos (Real.exp_pos (-(ω * t))) hP0)
    calc 2 * absSecond k b' t (t + y)
        ≤ 2 * (K * Real.exp (-(2 * Real.pi * (m + 2 : ℕ) * t))) := by linarith
      _ = 2 * K * Real.exp (2 * Real.pi * y) * ((t + y) ^ (k + 2) *
            Real.exp (-(2 * Real.pi) * (t + y))) *
            (Real.exp (-(ω * t)) * (t + y) ^ (-(k + 2))) := by
          rw [hE]
          linear_combination (-(2 * K * Real.exp (-(ω * t)) * Real.exp (2 * Real.pi * y) *
            Real.exp (-(2 * Real.pi) * (t + y)))) * hP
      _ < _ := h2
      _ = _ := by ring
  have e5 := mul_le_mul_of_nonneg_left e3 hbm.le
  linarith


/-! ### The phase off the axis -/

lemma vertIntegrand_eq_scaled (k : ℝ) (g : ℂ → ℂ) (x : ℝ) {t y : ℝ} (hr : 0 < t + y) :
    vertIntegrand k g y x t = (((t + y) ^ (-k) : ℝ) : ℂ) * (conj (g (((-x : ℝ) : ℂ) + t * I)) *
      ((x : ℂ) * (((t + y)⁻¹ : ℝ) : ℂ) + I) ^ (-(k : ℂ))) := by
  have hne : ((t + y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h1 : (x : ℂ) + ((t + y : ℝ) : ℂ) * I =
      ((t + y : ℝ) : ℂ) * ((x : ℂ) * (((t + y)⁻¹ : ℝ) : ℂ) + I) := by
    rw [ofReal_inv]; field_simp
  have h2 : (x : ℂ) * (((t + y)⁻¹ : ℝ) : ℂ) + I ≠ 0 := fun h => by
    have := congrArg im h
    simp at this
  rw [vertIntegrand, h1, ofReal_mul_cpow hr h2, ← ofReal_neg, ofReal_cpow hr.le]
  ring

lemma hasDerivAt_phase (k x : ℝ) :
    HasDerivAt (fun s : ℝ => ((x : ℂ) * (s : ℂ) + I) ^ (-(k : ℂ)))
      (I * (k * x) * I ^ (-(k : ℂ))) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => (x : ℂ) * (s : ℂ) + I) (x : ℂ) 0 := by
    simpa using ((ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (x : ℂ)).add_const I
  have h2 : (x : ℂ) * ((0 : ℝ) : ℂ) + I ∈ slitPlane := Or.inr (by simp)
  have h3 := (hasDerivAt_id _).cpow_const (c := -(k : ℂ)) (x := (x : ℂ) * ((0 : ℝ) : ℂ) + I) h2
  refine (h3.scomp (0 : ℝ) h1).congr_deriv ?_
  simp only [id_eq, smul_eq_mul, mul_one, ofReal_zero, mul_zero, zero_add]
  rw [cpow_sub _ _ I_ne_zero, cpow_one, div_eq_mul_inv, inv_I]
  ring

/-- **The phase of the integrand is constant on no segment of a path `x + it` with `x ≠ 0`**, for
every nonzero shadow and `k ≠ 0`. For the kernel alone this is `kernel_phase_const_iff`. -/
theorem integrand_phase_not_const (hk : k ≠ 0) {x y : ℝ} (hy : 0 ≤ y) (hx : x ≠ 0)
    (h : IsQSeries b g) (hb : ∃ n, b n ≠ 0) {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) {u : ℂ}
    (hu : u ≠ 0) : ¬ ∀ t ∈ Icc ε Y, (u * vertIntegrand k g y x t).im = 0 := by
  intro h0
  -- the identity theorem
  have h1 : ∀ t : ℝ, 0 < t → (u * vertIntegrand k g y x t).im = 0 := by
    have ha : AnalyticOnNhd ℝ (fun t => (u * vertIntegrand k g y x t).im) (Ioi 0) := fun t ht =>
      (imCLM.analyticAt _).comp
        (analyticAt_const.mul (analyticAt_vertIntegrand k h.holo x ht hy))
    have hm : (ε + Y) / 2 ∈ Ioi (0 : ℝ) := by rw [mem_Ioi]; linarith
    have hev : (fun t => (u * vertIntegrand k g y x t).im) =ᶠ[𝓝 ((ε + Y) / 2)] 0 := by
      filter_upwards [Ioo_mem_nhds (by linarith : ε < (ε + Y) / 2)
        (by linarith : (ε + Y) / 2 < Y)] with t ht using h0 t (Ioo_subset_Icc_self ht)
    exact fun t ht => ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_Ioi hm hev ht
  obtain ⟨m, b', g', hm, hb', h', hg⟩ := h.first hb
  set ω : ℝ := 2 * Real.pi * (m + 1 : ℕ) with hω
  set c : ℂ := conj (b m) * exp (2 * Real.pi * (m + 1 : ℕ) * x * I) with hc
  have hc0 : c ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hm) (exp_ne_zero _)
  set φ : ℝ → ℂ := fun s => ((x : ℂ) * (s : ℂ) + I) ^ (-(k : ℂ)) with hφ
  set R : ℝ → ℂ := fun t => conj (g' (((-x : ℝ) : ℂ) + t * I)) * Real.exp (ω * t) with hR
  -- the equation without the positive factors
  have h2 : ∀ t : ℝ, 0 < t → (u * ((c + R t) * φ (t + y)⁻¹)).im = 0 := by
    intro t ht
    have hr : 0 < t + y := by linarith
    have e1 : conj (g (((-x : ℝ) : ℂ) + t * I)) * Real.exp (ω * t) = c + R t := by
      rw [hg, map_add, map_mul, add_mul, hR, hc, mul_assoc, ← exp_conj, ofReal_exp, ← exp_add]
      congr 3
      · simp only [map_mul, map_add, map_ofNat, conj_ofReal, conj_I, map_natCast, hω]
        push_cast
        linear_combination (2 * Real.pi * (m + 1) * t : ℂ) * I_mul_I
      · exact (ofReal_exp _).symm
    have e2 := h1 t ht
    rw [vertIntegrand_eq_scaled k g x hr] at e2
    have e3 : u * ((c + R t) * φ (t + y)⁻¹) = (((t + y) ^ k * Real.exp (ω * t) : ℝ) : ℂ) *
        (u * ((((t + y) ^ (-k) : ℝ) : ℂ) * (conj (g (((-x : ℝ) : ℂ) + t * I)) *
          ((x : ℂ) * (((t + y)⁻¹ : ℝ) : ℂ) + I) ^ (-(k : ℂ))))) := by
      have e4 : (((t + y) ^ k : ℝ) : ℂ) * (((t + y) ^ (-k) : ℝ) : ℂ) = 1 := by
        rw [← ofReal_mul, ← Real.rpow_add hr]; simp
      rw [← e1, hφ, ofReal_mul]
      linear_combination (-(u * (conj (g (((-x : ℝ) : ℂ) + t * I)) * Real.exp (ω * t) *
        ((x : ℂ) * (((t + y)⁻¹ : ℝ) : ℂ) + I) ^ (-(k : ℂ))))) * e4
    rw [e3, im_ofReal_mul, e2, mul_zero]
  -- the later terms
  have h3 : Tendsto (fun t : ℝ => (t + y) * ‖R t‖) atTop (𝓝 0) := by
    have hK := absSeries_nonneg b' 0 1
    set K := absSeries b' 0 1 * Real.exp (2 * Real.pi * (m + 2 : ℕ) + 2 * Real.pi * y) with hKdef
    have hlim : Tendsto (fun t : ℝ => K * ((t + y) ^ (1 : ℝ) *
        Real.exp (-(2 * Real.pi) * (t + y)))) atTop (𝓝 0) := by
      have h4 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (2 * Real.pi)
        (by positivity)).comp (tendsto_atTop_add_const_right atTop y tendsto_id)
      simpa using h4.const_mul K
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop 0] with t ht
      have : 0 < t + y := by linarith
      positivity
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have hr : 0 < t + y := by linarith
      have h4 := h'.norm_iteratedDeriv_le 0 (-x) (by linarith : 0 < t)
      rw [iteratedDeriv_zero] at h4
      have h5 := h4.trans (absSeries_tail h' hb' 0 one_pos ht)
      rw [hR]
      simp only
      rw [norm_mul, RCLike.norm_conj, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.rpow_one]
      calc (t + y) * (‖g' (((-x : ℝ) : ℂ) + t * I)‖ * Real.exp (ω * t))
          ≤ (t + y) * (absSeries b' 0 1 * Real.exp (-(2 * Real.pi * (m + 2 : ℕ) * (t - 1))) *
              Real.exp (ω * t)) := by gcongr
        _ = _ := by
          rw [mul_assoc (absSeries b' 0 1), ← Real.exp_add, hKdef, mul_left_comm (_ * _),
            mul_assoc (absSeries b' 0 1), ← Real.exp_add, hω]
          congr 3
          push_cast; ring
  have hinv : Tendsto (fun t : ℝ => (t + y)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop y tendsto_id)) ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have : 0 < t + y := by linarith
    exact (inv_pos.2 this).ne'
  have hφd := hasDerivAt_phase k x
  have hφ0 : φ 0 = I ^ (-(k : ℂ)) := by simp [hφ]
  have hφc : Tendsto (fun t : ℝ => φ (t + y)⁻¹) atTop (𝓝 (φ 0)) :=
    hφd.continuousAt.tendsto.comp (hinv.mono_right nhdsWithin_le_nhds)
  have hR0 : Tendsto R atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun t =>
      norm_nonneg _) ?_ h3)
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  -- the limit of the equation
  have h4 : (u * (c * φ 0)).im = 0 := by
    have h5 : Tendsto (fun t => (u * ((c + R t) * φ (t + y)⁻¹)).im) atTop
        (𝓝 (u * ((c + 0) * φ 0)).im) :=
      (continuous_im.tendsto _).comp (((hR0.const_add c).mul hφc).const_mul u)
    rw [add_zero] at h5
    refine tendsto_nhds_unique h5 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with t ht using (h2 t ht).symm
  -- the next order
  have h6 : (u * (c * (I * (k * x) * I ^ (-(k : ℂ))))).im = 0 := by
    have h7 : Tendsto (fun t : ℝ => slope φ 0 (t + y)⁻¹) atTop
        (𝓝 (I * (k * x) * I ^ (-(k : ℂ)))) :=
      (hasDerivAt_iff_tendsto_slope.1 hφd).comp hinv
    have h8 : Tendsto (fun t : ℝ => ((t + y : ℝ) : ℂ) * R t) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 (h3.congr' ?_)
      filter_upwards [eventually_ge_atTop 1] with t ht
      rw [norm_mul ((t + y : ℝ) : ℂ), norm_real, Real.norm_of_nonneg (by linarith)]
    have h9 : Tendsto (fun t => (u * (c * slope φ 0 (t + y)⁻¹ +
        ((t + y : ℝ) : ℂ) * R t * φ (t + y)⁻¹)).im) atTop
        (𝓝 (u * (c * (I * (k * x) * I ^ (-(k : ℂ))) + 0 * φ 0)).im) :=
      (continuous_im.tendsto _).comp (((h7.const_mul c).add (h8.mul hφc)).const_mul u)
    rw [zero_mul, add_zero] at h9
    refine tendsto_nhds_unique h9 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hr : 0 < t + y := by linarith
    have e1 : u * (c * slope φ 0 (t + y)⁻¹ + ((t + y : ℝ) : ℂ) * R t * φ (t + y)⁻¹) =
        ((t + y : ℝ) : ℂ) * (u * ((c + R t) * φ (t + y)⁻¹) - u * (c * φ 0)) := by
      rw [slope_def_module, sub_zero, inv_inv, real_smul]
      ring
    rw [e1, im_ofReal_mul, sub_im, h2 t ht, h4]
    ring
  have h7 : u * (c * (I * (k * x) * I ^ (-(k : ℂ)))) =
      ((k * x : ℝ) : ℂ) * (I * (u * (c * φ 0))) := by rw [hφ0]; push_cast; ring
  rw [h7, im_ofReal_mul, I_mul_im] at h6
  have h8 : (u * (c * φ 0)).re = 0 := (mul_eq_zero.1 h6).resolve_left (mul_ne_zero hk hx)
  have h9 : u * (c * φ 0) = 0 := Complex.ext h8 h4
  have h10 : φ 0 ≠ 0 := by rw [hφ0, cpow_ne_zero_iff_of_exponent_ne_zero (by simpa using hk)]; simp
  exact mul_ne_zero hu (mul_ne_zero hc0 h10) h9

/-! ### Conditioning -/

/-- **On the axis nothing cancels for a shadow of constant sign.** If `g(it) = r(t) ζ` with
`r(t) ≥ 0`, then for all nodes `t_j > 0` and all weights `w_j ≥ 0` the absolute value of the
quadrature sum `Σ_j w_j F(t_j)` is the sum of the absolute values of its terms, so its condition
number is one. For `ζ = 1` and `b_n ≥ 0` this is `same_phase`. The hypothesis on the sign is needed:
`axis_cancellation_of_sign_change`. -/
theorem axis_no_cancellation {y : ℝ} {ζ : ℂ} {r : ℝ → ℝ} (hy : 0 ≤ y)
    (hr : ∀ t, 0 < t → 0 ≤ r t) (hg : ∀ t : ℝ, 0 < t → g (t * I) = r t * ζ)
    {J : Type*} (s : Finset J) {t w : J → ℝ} (ht : ∀ j ∈ s, 0 < t j) (hw : ∀ j ∈ s, 0 ≤ w j) :
    ‖∑ j ∈ s, (w j : ℂ) * vertIntegrand k g y 0 (t j)‖ =
      ∑ j ∈ s, w j * ‖vertIntegrand k g y 0 (t j)‖ := by
  have h1 : ∀ j ∈ s, vertIntegrand k g y 0 (t j) =
      ((r (t j) * (t j + y) ^ (-k) : ℝ) : ℂ) * (conj ζ * I ^ (-(k : ℂ))) := fun j hj => by
    have h2 : ((-0 : ℝ) : ℂ) + (t j : ℂ) * I = t j * I := by simp
    rw [vertIntegrand_eq_scaled k g 0 (by linarith [ht j hj]), h2, hg _ (ht j hj), map_mul,
      conj_ofReal, ofReal_zero, zero_mul, zero_add]
    push_cast; ring
  have h2 : ∀ j ∈ s, 0 ≤ r (t j) * (t j + y) ^ (-k) := fun j hj =>
    mul_nonneg (hr _ (ht j hj)) (Real.rpow_nonneg (by linarith [ht j hj]) _)
  have h3 : ∑ j ∈ s, (w j : ℂ) * vertIntegrand k g y 0 (t j) =
      ((∑ j ∈ s, w j * (r (t j) * (t j + y) ^ (-k)) : ℝ) : ℂ) * (conj ζ * I ^ (-(k : ℂ))) := by
    rw [ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h1 j hj, ofReal_mul (w j), mul_assoc]
  rw [h3, norm_mul, norm_real, Real.norm_of_nonneg
    (Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) (h2 j hj)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h1 j hj, norm_mul ((r (t j) * (t j + y) ^ (-k) : ℝ) : ℂ), norm_real,
    Real.norm_of_nonneg (h2 j hj), mul_assoc]

/-- The same for the integral over `[ε, Y]`. -/
theorem axis_no_cancellation_integral {y : ℝ} {ζ : ℂ} {r : ℝ → ℝ} (hy : 0 ≤ y)
    (hr : ∀ t, 0 < t → 0 ≤ r t) (hg : ∀ t : ℝ, 0 < t → g (t * I) = r t * ζ)
    {ε Y : ℝ} (hε : 0 < ε) (hY : ε ≤ Y) :
    ‖∫ t in ε..Y, vertIntegrand k g y 0 t‖ = ∫ t in ε..Y, ‖vertIntegrand k g y 0 t‖ := by
  have h1 : ∀ t ∈ uIcc ε Y, vertIntegrand k g y 0 t =
      ((r t * (t + y) ^ (-k) : ℝ) : ℂ) * (conj ζ * I ^ (-(k : ℂ))) := fun t ht => by
    rw [uIcc_of_le hY] at ht
    have ht0 : 0 < t := hε.trans_le ht.1
    have h2 : ((-0 : ℝ) : ℂ) + (t : ℂ) * I = t * I := by simp
    rw [vertIntegrand_eq_scaled k g 0 (by linarith), h2, hg _ ht0, map_mul,
      conj_ofReal, ofReal_zero, zero_mul, zero_add]
    push_cast; ring
  have h2 : ∀ t ∈ uIcc ε Y, 0 ≤ r t * (t + y) ^ (-k) := fun t ht => by
    rw [uIcc_of_le hY] at ht
    have ht0 : 0 < t := hε.trans_le ht.1
    exact mul_nonneg (hr _ ht0) (Real.rpow_nonneg (by linarith) _)
  have h3 : ∀ t ∈ uIcc ε Y, ‖vertIntegrand k g y 0 t‖ =
      r t * (t + y) ^ (-k) * ‖conj ζ * I ^ (-(k : ℂ))‖ := fun t ht => by
    rw [h1 t ht, norm_mul, norm_real, Real.norm_of_nonneg (h2 t ht)]
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h3,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, norm_mul,
    intervalIntegral.integral_ofReal, norm_real, Real.norm_of_nonneg]
  exact intervalIntegral.integral_nonneg hY fun t ht => h2 t (by rwa [uIcc_of_le hY])

/-- **Off the axis something always cancels.** For every nonzero shadow `g = Σ_{n≥1} b_n e^{2πinτ}`,
`k ≠ 0` and `x ≠ 0`, the absolute value of the integral over `[ε, Y]` on the path `x + it` is
smaller than the integral of the absolute value. So the condition number of the integral is larger
than one on every path other than the axis. By how much is not stated. -/
theorem offaxis_cancellation (hk : k ≠ 0) {x y : ℝ} (hy : 0 ≤ y) (hx : x ≠ 0)
    (h : IsQSeries b g) (hb : ∃ n, b n ≠ 0) {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) :
    ‖∫ t in ε..Y, vertIntegrand k g y x t‖ < ∫ t in ε..Y, ‖vertIntegrand k g y x t‖ := by
  have hc : ContinuousOn (vertIntegrand k g y x) (Icc ε Y) := fun t ht =>
    (analyticAt_vertIntegrand k h.holo x (hε.trans_le ht.1) hy).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (vertIntegrand k g y x) volume ε Y :=
    hc.intervalIntegrable_of_Icc hY.le
  obtain ⟨u, hu, h1⟩ := Complex.exists_norm_eq_mul_self (∫ t in ε..Y, vertIntegrand k g y x t)
  have hu0 : u ≠ 0 := fun h0 => by rw [h0, norm_zero] at hu; exact zero_ne_one hu
  have h2 : ‖∫ t in ε..Y, vertIntegrand k g y x t‖ =
      ∫ t in ε..Y, (u * vertIntegrand k g y x t).re := by
    have h3 := congrArg re h1
    rw [ofReal_re, ← intervalIntegral.integral_const_mul] at h3
    rw [h3]
    exact (reCLM.intervalIntegral_comp_comm (hi.const_mul u)).symm
  have hle : ∀ t, (u * vertIntegrand k g y x t).re ≤ ‖vertIntegrand k g y x t‖ := fun t =>
    (re_le_norm _).trans (by rw [norm_mul, hu, one_mul])
  rw [h2]
  by_contra hlt
  refine integrand_phase_not_const hk hy hx h hb hε hY hu0 fun t ht => ?_
  by_contra him
  refine hlt (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hY
    (continuous_re.comp_continuousOn (continuousOn_const.mul hc)) hc.norm
    (fun t _ => hle t) ⟨t, ht, ?_⟩)
  have h4 : ‖u * vertIntegrand k g y x t‖ = ‖vertIntegrand k g y x t‖ := by
    rw [norm_mul, hu, one_mul]
  rw [← h4]
  exact lt_of_le_of_ne (re_le_norm _) fun h5 => him (re_eq_norm.1 h5).2.symm

end ContextShadow
