/-
"Scoped Spectral Memory", Appendix C: a rate for `σ_n ≈ σ̂(nπ/L)` at a fixed `n` and a large `L`.

The paper says that the error is `O(L⁻²)`, because both numbers lie in the same short interval
below `σ̂(0)`. This is proved here: with `M₂ = ∫ u² (2cosh(u/2))^{-k} du`, where `M₂/2` is the `C`
of the paper,

  `σ̂(0) - M₂/2 · ((n+1)π/L)² ≤ σ_n < σ̂(0)`   (`sigma_sandwich`),

and `σ̂(nπ/L)` satisfies the same bounds, with `≤` on the right, since it is `σ̂(0)` for `n = 0`
(`symb_sandwich`). So the difference is at most `M₂/2 · ((n+1)π/L)²`, which is `O(L⁻²)`
(`sigma_symb_rate`). Not in the paper: the order `L⁻²` cannot be improved, since
`σ̂(0) - σ_n ≥ c/L²` for all `L ≥ 1`, with `c = (2cosh(1/2))^{-k}/12` (`rate_sharp`); for `n = 0`
this is the difference itself.

The lower bound for `σ_n` is the min-max principle with the test functions `sin(jπt/L)`,
`j = 1, …, n+1`. They vanish at both ends, so the extension by zero has a square-integrable
derivative, and the loss at the two ends is of the second order.
-/
import ScopedMemory.ShiftForm
import ScopedMemory.Level
import RecencyOperator.Sines

namespace ScopedMemory

open MeasureTheory EichlerKernel Filter Topology Function Set
open scoped Interval
open RecencyOperator (nsin freq freq_pos freq_strictMono continuous_nsin isL2Basis_nsin)

variable {k L : ℝ}

/-! ### Combinations of sines -/

lemma integral_sum_sq {n : ℕ} {μ : Measure ℝ} {g : Fin n → ℝ → ℝ}
    (hi : ∀ i j, Integrable (fun t => g i t * g j t) μ)
    (ho : ∀ i j, ∫ t, g i t * g j t ∂μ = if i = j then 1 else 0) (a : Fin n → ℝ) :
    ∫ t, (∑ i, a i * g i t) ^ 2 ∂μ = ∑ i, a i ^ 2 := by
  have h1 : ∀ t, (∑ i, a i * g i t) ^ 2 = ∑ i, ∑ j, a i * a j * (g i t * g j t) := fun t => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hi i j).const_mul _]
  simp_rw [integral_const_mul, ho]
  simp [sq]

lemma cosN_succ (L : ℝ) (j : ℕ) (t : ℝ) :
    cosN L (j + 1) t = √(2 / L) * Real.cos (freq L (j + 1) * t) := by
  rw [cosN, cosW, ite_eq_right (Nat.succ_ne_zero j), ← Real.sqrt_inv, inv_div, cosL, freq]

lemma hasDerivAt_nsin (L : ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (nsin L j) (freq L (j + 1) * cosN L (j + 1) t) t := by
  have h1 := (((hasDerivAt_id t).const_mul (freq L (j + 1))).sin).const_mul √(2 / L)
  rw [cosN_succ]
  convert! h1 using 1
  simp only [id]; ring

lemma nsin_zero (L : ℝ) (j : ℕ) : nsin L j 0 = 0 := by simp [nsin]

lemma nsin_length (hL : 0 < L) (j : ℕ) : nsin L j L = 0 := by
  rw [nsin, RecencyOperator.sin_freq_mul_length hL, mul_zero]

/-- A function that vanishes at `0` and at `L`, extended by zero, is the integral of its derivative,
extended by zero. -/
lemma indicator_sub_eq_integral (hL : 0 < L) {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hc : Continuous f') (h0 : f 0 = 0) (h1 : f L = 0) (s t : ℝ) :
    (Ioc 0 L).indicator f t - (Ioc 0 L).indicator f s =
      ∫ r in s..t, (Ioc 0 L).indicator f' r := by
  have hi := (Nice.indicator hc L).int
  have key : ∀ t, (Ioc 0 L).indicator f t = ∫ r in (0 : ℝ)..t, (Ioc 0 L).indicator f' r := by
    have hzero : ∀ a b, (∀ r ∈ Ι a b, r ∉ Ioc 0 L) →
        ∫ r in a..b, (Ioc 0 L).indicator f' r = 0 := fun a b h => by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => 0)
        (.of_forall fun r hr => indicator_of_notMem (h r hr) _)]
      simp
    have hin : ∀ b, 0 ≤ b → b ≤ L → ∫ r in (0 : ℝ)..b, (Ioc 0 L).indicator f' r = f b := by
      intro b hb hbL
      rw [intervalIntegral.integral_congr_ae (g := f') (.of_forall fun r hr => ?_),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
          (hc.intervalIntegrable _ _), h0, sub_zero]
      rw [uIoc_of_le hb] at hr
      exact indicator_of_mem (show r ∈ Ioc 0 L from ⟨hr.1, hr.2.trans hbL⟩) _
    intro t
    rcases le_or_gt t 0 with ht | ht
    · rw [indicator_of_notMem fun h => absurd h.1 (not_lt.2 ht), hzero]
      intro r hr h
      rw [uIoc_of_ge ht] at hr
      exact absurd h.1 (not_lt.2 hr.2)
    · rcases le_or_gt t L with htL | htL
      · rw [indicator_of_mem (show t ∈ Ioc 0 L from ⟨ht, htL⟩), hin t ht.le htL]
      · rw [indicator_of_notMem fun h => absurd h.2 (not_le.2 htL),
          ← intervalIntegral.integral_add_adjacent_intervals (b := L) hi.intervalIntegrable
            hi.intervalIntegrable, hin L hL.le le_rfl, h1, hzero, add_zero]
        intro r hr h
        rw [uIoc_of_le htL.le] at hr
        exact absurd h.2 (not_le.2 hr.1)
  rw [key t, key s, intervalIntegral.integral_interval_sub_left hi.intervalIntegrable
    hi.intervalIntegrable]

/-- The form on `(0, L]` is the form on the line of the function extended by zero. -/
lemma qform_line (k L : ℝ) (f : ℝ → ℝ) :
    qform (lebI 0 L) (aKer k 0) f = qform volume (ptKer k) ((Ioc 0 L).indicator f) := by
  have h := qform_indicator (S' := univ) measurableSet_Ioc (subset_univ (Ioc 0 L)) (ptKer k) f
  rw [Measure.restrict_univ] at h
  rw [h, aKer_zero_eq]

lemma integral_line_sq (L : ℝ) (f : ℝ → ℝ) :
    ∫ t, (Ioc 0 L).indicator f t ^ 2 = ∫ t, f t ^ 2 ∂(lebI 0 L) := by
  have h := integral_indicator_sq (S' := univ) measurableSet_Ioc (subset_univ (Ioc 0 L)) f
  rwa [Measure.restrict_univ] at h

/-! ### The two bounds -/

/-- **The eigenvalues for a long span**: `σ̂(0) - M₂/2 · ((n+1)π/L)² ≤ σ_n < σ̂(0)`, for every span
`L > 0`. -/
theorem sigma_sandwich (hk : 0 < k) (hL : 0 < L) (n : ℕ) :
    symb k 0 - moment2 k / 2 * ((n + 1) * Real.pi / L) ^ 2 ≤ sigma k 0 0 L n ∧
      sigma k 0 0 L n < symb k 0 := by
  refine ⟨?_, sigma_lt_symb hk hL n⟩
  have hμ := intervalMeasure_volume hL
  have hm : ∀ j, MemLp (nsin L j) 2 (lebI 0 L) := fun j => hμ.memLp (continuous_nsin L j)
  refine (eigenSeq_sigma hk hL 0).le_of_family (fun i : Fin (n + 1) => (hm i).toLp _)
    fun x hx => ?_
  set f : ℝ → ℝ := fun t => ∑ i : Fin (n + 1), x i * nsin L i t with hf
  set f' : ℝ → ℝ := fun t =>
    ∑ i : Fin (n + 1), x i * freq L (i + 1) * cosN L (i + 1) t with hf'
  have hfc : Continuous f := by fun_prop
  have hfc' : Continuous f' := by fun_prop
  have hfm : MemLp f 2 (lebI 0 L) := hμ.memLp hfc
  have e : (∑ i : Fin (n + 1), x i • (hm i).toLp (nsin L i) : Lp ℝ 2 (lebI 0 L)) = hfm.toLp f :=
    Lp.ext ((coeFn_sum_smul x _ fun i => (hm i).coeFn_toLp).trans hfm.coeFn_toLp.symm)
  have hd : ∀ t, HasDerivAt f (f' t) t := fun t => by
    refine HasDerivAt.fun_sum fun i _ => ?_
    simpa only [mul_assoc] using (hasDerivAt_nsin L i t).const_mul (x i)
  -- the two norms
  have hE : ∫ t, f t ^ 2 ∂(lebI 0 L) = ∑ i, x i ^ 2 :=
    integral_sum_sq (g := fun i : Fin (n + 1) => nsin L i)
      (fun i j => hμ.integrable (by fun_prop)) (fun i j => by
        rw [(isL2Basis_nsin hL).ortho]
        simp [Fin.ext_iff]) x
  have hE' : ∫ t, f' t ^ 2 ∂(lebI 0 L) = ∑ i : Fin (n + 1), (x i * freq L (i + 1)) ^ 2 :=
    integral_sum_sq (g := fun i : Fin (n + 1) => cosN L (i + 1))
      (fun i j => hμ.integrable (by fun_prop)) (fun i j => by
        rw [integral_cosN_mul hL]
        simp [Fin.ext_iff]) fun i => x i * freq L (i + 1)
  have hpos : 0 < ∑ i, x i ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h => hx ?_
    rw [eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h
    funext i
    exact pow_eq_zero_iff two_ne_zero |>.1 (h i (Finset.mem_univ i))
  have hle : ∑ i : Fin (n + 1), (x i * freq L (i + 1)) ^ 2 ≤
      freq L (n + 1) ^ 2 * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (freq_pos hL i).le ?_ 2) (sq_nonneg _)
    exact (freq_strictMono hL).monotone (by have := i.2; omega)
  -- the form
  have hS := shiftSq_le (Nice.indicator hfc' L) (indicator_sub_eq_integral hL hd hfc'
    (by simp [hf, nsin_zero]) (by simp [hf, nsin_length hL]))
  have hq := qform_ge hk (Nice.indicator hfc L) hS
  rw [integral_line_sq, integral_line_sq, hE, hE', ← qform_line] at hq
  rw [e]
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := norm_sq_toLp hfm
    rw [h, norm_zero, zero_pow two_ne_zero, hE] at h1
    exact hpos.ne h1
  · rw [norm_sq_toLp, hE, EichlerKernel.Top, inner_intOp_toLp_self (sqKer_aKer k 0 0 L)]
    refine le_trans ?_ hq
    have h1 : freq L (n + 1) = (n + 1) * Real.pi / L := by rw [freq]; push_cast; rfl
    rw [h1] at hle
    have h2 := mul_le_mul_of_nonneg_left hle (half_pos (moment2_pos hk)).le
    linarith

/-- **A rate for `σ_n ≈ σ̂(nπ/L)`** (Appendix C): the difference is at most `M₂/2 · ((n+1)π/L)²`,
for every span `L > 0`. -/
theorem sigma_symb_rate (hk : 0 < k) (hL : 0 < L) (n : ℕ) :
    |sigma k 0 0 L n - symb k (n * Real.pi / L)| ≤
      moment2 k / 2 * ((n + 1) * Real.pi / L) ^ 2 := by
  obtain ⟨h1, h2⟩ := sigma_sandwich hk hL n
  obtain ⟨h3, h4⟩ := symb_sandwich hk (n * Real.pi / L)
  have h5 : moment2 k / 2 * (n * Real.pi / L) ^ 2 ≤
      moment2 k / 2 * ((n + 1) * Real.pi / L) ^ 2 := by
    have := (moment2_pos hk).le
    have := Real.pi_pos.le
    gcongr
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- The rate for the quotient, for spans with `M₂ ((n+1)π/L)² ≤ σ̂(0)`. -/
theorem sigma_symb_rate_div (hk : 0 < k) (hL : 0 < L) (n : ℕ)
    (h : moment2 k * ((n + 1) * Real.pi / L) ^ 2 ≤ symb k 0) :
    |sigma k 0 0 L n / symb k (n * Real.pi / L) - 1| ≤
      moment2 k / symb k 0 * ((n + 1) * Real.pi / L) ^ 2 := by
  have h1 := sigma_symb_rate hk hL n
  have h0 := symb_pos hk 0
  have h2 := symb_pos hk (n * Real.pi / L)
  have h3 : symb k 0 / 2 ≤ symb k (n * Real.pi / L) := by
    have h4 := (symb_sandwich hk (n * Real.pi / L)).1
    have h5 : moment2 k / 2 * (n * Real.pi / L) ^ 2 ≤
        moment2 k / 2 * ((n + 1) * Real.pi / L) ^ 2 := by
      have := (moment2_pos hk).le
      have := Real.pi_pos.le
      gcongr
      linarith
    linarith
  rw [div_sub_one h2.ne', abs_div, abs_of_pos h2, div_le_iff₀ h2]
  refine h1.trans ?_
  have h6 : moment2 k / symb k 0 * ((n + 1) * Real.pi / L) ^ 2 * (symb k 0 / 2) =
      moment2 k / 2 * ((n + 1) * Real.pi / L) ^ 2 := by
    field_simp
  rw [← h6]
  exact mul_le_mul_of_nonneg_left h3
    (mul_nonneg (div_pos (moment2_pos hk) h0).le (sq_nonneg _))

/-- **`σ_n = σ̂(nπ/L) + O(L⁻²)`**, for the difference and for the quotient. -/
theorem sigma_symb_isBigO (hk : 0 < k) (n : ℕ) :
    (∃ C, ∀ L > 0, |sigma k 0 0 L n - symb k (n * Real.pi / L)| ≤ C / L ^ 2) ∧
      ∃ C, ∃ L₀ > 0, ∀ L ≥ L₀, |sigma k 0 0 L n / symb k (n * Real.pi / L) - 1| ≤ C / L ^ 2 := by
  have h0 := symb_pos hk 0
  have hM := moment2_pos hk
  have hπ := Real.pi_pos
  refine ⟨⟨moment2 k / 2 * ((n + 1) * Real.pi) ^ 2, fun L hL => ?_⟩,
    ⟨moment2 k / symb k 0 * ((n + 1) * Real.pi) ^ 2,
      √(moment2 k / symb k 0) * ((n + 1) * Real.pi), by positivity, fun L hL => ?_⟩⟩
  · refine (sigma_symb_rate hk hL n).trans (le_of_eq ?_)
    rw [div_pow]; ring
  · have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
    refine (sigma_symb_rate_div hk hL0 n ?_).trans (le_of_eq ?_)
    · have h1 := pow_le_pow_left₀ (by positivity) hL 2
      rw [mul_pow, Real.sq_sqrt (div_pos hM h0).le, div_mul_eq_mul_div, div_le_iff₀ h0] at h1
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    · rw [div_pow]; ring

/-- **The rate for a scope** (Appendix C): `|σ_n^{(ℓ)} - σ̂(nπ/L_ℓ)| ≤ M₂/2 · ((n+1)π/L_ℓ)²`. -/
theorem Scope.sigma_rate (s : Scope) (n : ℕ) :
    |s.σ n - symb s.k (n * Real.pi / s.L)| ≤
      moment2 s.k / 2 * ((n + 1) * Real.pi / s.L) ^ 2 := by
  have h := sigma_zero_eq s.k_pos s.neg_L_lt n
  rw [zero_sub, neg_neg] at h
  have h1 := sigma_symb_rate s.k_pos s.L_pos n
  rw [← h] at h1
  exact h1

/-! ### The order cannot be improved -/

/-- The kernel is decreasing in `|u|`. -/
lemma ptFun_le_of_abs_le (hk : 0 ≤ k) {u v : ℝ} (h : |u| ≤ |v|) : ptFun k v ≤ ptFun k u := by
  refine Real.rpow_le_rpow_of_nonpos (two_cosh_pos _)
    (mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.2 ?_) zero_le_two) (neg_nonpos.2 hk)
  rw [abs_div, abs_div]
  exact div_le_div_of_nonneg_right h (abs_nonneg _)

/-- For a function that vanishes outside of `(0, L]`, `‖F(· + u) - F‖² ≥ u²/(2L²) ‖F‖²` if
`0 < u ≤ L`: after `⌈L/u⌉` steps the shifted function is orthogonal to `F`. -/
theorem shiftSq_ge {F : ℝ → ℝ} (hF : Nice F) (hs : ∀ t, t ∉ Ioc 0 L → F t = 0) {u : ℝ} (hu : 0 < u)
    (huL : u ≤ L) : u ^ 2 / (2 * L ^ 2) * (∫ t, F t ^ 2) ≤ shiftSq F u := by
  have hL : 0 < L := hu.trans_le huL
  set E := ∫ t, F t ^ 2 with hE
  set m := ⌈L / u⌉₊ with hm
  have h1 : L ≤ m * u := (div_le_iff₀ hu).1 (Nat.le_ceil _)
  have h2 : m * u ≤ 2 * L := by
    have := (Nat.ceil_lt_add_one (div_pos hL hu).le).le
    rw [← hm] at this
    calc (m : ℝ) * u ≤ (L / u + 1) * u := mul_le_mul_of_nonneg_right this hu.le
      _ = L + u := by field_simp
      _ ≤ 2 * L := by linarith
  have h3 : shiftSq F (m * u) = 2 * E := by
    rw [shiftSq_eq hF]
    have : ∀ t, F (t + m * u) * F t = 0 := fun t => by
      by_cases ht : t ∈ Ioc 0 L
      · rw [hs (t + m * u) fun h => ?_, zero_mul]
        have := h.2; have := ht.1; linarith
      · rw [hs t ht, mul_zero]
    simp [this, hE]
  have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_shiftSq_nat_mul hF m u) 2
  rw [mul_pow, Real.sq_sqrt (shiftSq_nonneg _ _), Real.sq_sqrt (shiftSq_nonneg _ _), h3] at h4
  have h5 : (m : ℝ) ^ 2 * u ^ 2 ≤ 4 * L ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h2 2
    calc (m : ℝ) ^ 2 * u ^ 2 = (m * u) ^ 2 := by ring
      _ ≤ (2 * L) ^ 2 := this
      _ = _ := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg u)
  have h7 := mul_le_mul_of_nonneg_right h5 (shiftSq_nonneg F u)
  linarith

/-- An eigenfunction, extended by zero: the difference between `σ̂(0)` and the eigenvalue. -/
lemma defect_psiFun (hk : 0 < k) (hL : 0 < L) (n : ℕ) :
    defect k ((Ioc 0 L).indicator (psiFun k 0 0 L n)) = symb k 0 - sigma k 0 0 L n := by
  have hc : Continuous (psiFun k 0 0 L n) := continuous_psiFun hL n
  have h1 : ∫ s, psiFun k 0 0 L n s ^ 2 ∂(lebI 0 L) = 1 := by
    have := psiFun_orthonormal (α := 0) hk hL n n
    simpa [sq] using this
  have h2 : qform (lebI 0 L) (aKer k 0) (psiFun k 0 0 L n) = sigma k 0 0 L n := by
    rw [qform]
    simp_rw [psiFun_eq hk hL n, mul_assoc, ← sq]
    rw [integral_const_mul, h1, mul_one]
  have h3 := qform_eq hk (Nice.indicator hc L)
  rw [← qform_line, h2, integral_line_sq, h1] at h3
  linarith

/-- **The order `L⁻²` is exact**: `σ̂(0) - σ_n ≥ c/L²` for every `n` and every `L ≥ 1`, with
`c = (2cosh(1/2))^{-k}/12`. For `n = 0` the left side is `σ̂(nπ/L) - σ_n`. -/
theorem rate_sharp (hk : 0 < k) : ∃ c > 0, ∀ L ≥ 1, ∀ n,
    c / L ^ 2 ≤ symb k 0 - sigma k 0 0 L n := by
  refine ⟨ptFun k 1 / 12, div_pos (ptFun_pos _ _) (by norm_num), fun L hL n => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have hc : Continuous (psiFun k 0 0 L 0) := continuous_psiFun hL0 0
  have hF := Nice.indicator hc L
  set F := (Ioc 0 L).indicator (psiFun k 0 0 L 0) with hFdef
  have hE : ∫ t, F t ^ 2 = 1 := by
    rw [hFdef, integral_line_sq]
    have := psiFun_orthonormal (α := 0) hk hL0 0 0
    simpa [sq] using this
  have hi := integrable_ptFun_mul_shiftSq hk hF
  have h1 : ∫ u in Ioc (0 : ℝ) 1, ptFun k 1 / (2 * L ^ 2) * u ^ 2 ≤
      ∫ u, ptFun k u * shiftSq F u := by
    refine le_trans ?_ (setIntegral_le_integral (s := Ioc (0 : ℝ) 1) hi
      (.of_forall fun u => mul_nonneg (ptFun_pos _ _).le (shiftSq_nonneg _ _)))
    refine setIntegral_mono_on ?_ hi.integrableOn measurableSet_Ioc fun u hu => ?_
    · have h2 : Continuous fun u : ℝ => ptFun k 1 / (2 * L ^ 2) * u ^ 2 := by fun_prop
      exact h2.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · have h2 := shiftSq_ge hF (fun t ht => indicator_of_notMem ht _) hu.1 (hu.2.trans hL)
      rw [hE, mul_one] at h2
      have h3 : ptFun k 1 ≤ ptFun k u := ptFun_le_of_abs_le hk.le (by
        rw [abs_of_pos hu.1, abs_one]; exact hu.2)
      calc ptFun k 1 / (2 * L ^ 2) * u ^ 2 = ptFun k 1 * (u ^ 2 / (2 * L ^ 2)) := by ring
        _ ≤ ptFun k u * shiftSq F u :=
          mul_le_mul h3 h2 (by positivity) (ptFun_pos _ _).le
  rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one, integral_pow] at h1
  have h4 := defect_psiFun hk hL0 0
  rw [← hFdef, defect] at h4
  have h5 := (sigma_strictAnti hk hL0 0).antitone (Nat.zero_le n)
  have h6 : ptFun k 1 / 12 / L ^ 2 =
      ptFun k 1 / (2 * L ^ 2) * ((1 ^ (2 + 1) - 0 ^ (2 + 1)) / ((2 : ℕ) + 1)) / 2 := by
    push_cast; field_simp; ring
  rw [h6]
  linarith

end ScopedMemory
