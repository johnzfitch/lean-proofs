/-
"The Measure Deformation Bridge", Section 1.2: how fast the symbol `σ̂(ξ) = |Γ(k/2+iξ)|²/Γ(k)`
decays, and the Plancherel density of `SL(2,ℝ)/SO(2)`.

* `symbol_decay`: `σ̂(ξ) / (|ξ|^{k-1} e^{-π|ξ|}) → 2π/Γ(k)` as `|ξ| → ∞`.
* `plancherel_density`, `plancherel_strictMono`: with `c(ξ) = Γ(iξ)/(√π Γ(1/2+iξ))` the density
  `|c(ξ)|^{-2}` is `π ξ tanh(πξ)`, which increases for `ξ ≥ 0`.

Mathlib has no Stirling formula for the complex Gamma function. The proof compares `|Γ(c+iξ)|²` with
`|Γ(1/2+iξ)|² = π/cosh(πξ)`: in Euler's product the logarithm of the quotient is a sum of
differences of `log(x²+ξ²)`, which is a telescoping sum up to an error of at most
`C ∑_j 1/(j²+ξ²)`.
-/
import EichlerKernel.Symbol
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

namespace MeasureDeformation

open Filter Topology Complex Finset
open EichlerKernel (symb)

/-! ### Comparison of `Γ(c+iξ)` with `Γ(1/2+iξ)` -/

/-- `log((x+s)² + ξ²)` to first order in `s`. -/
lemma log_sq_taylor {x s ξ : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hξ : 1 ≤ ξ) :
    |Real.log ((x + s) ^ 2 + ξ ^ 2) - Real.log (x ^ 2 + ξ ^ 2) - 2 * x * s / (x ^ 2 + ξ ^ 2)| ≤
      (4 * s ^ 2 + s ^ 4) / (x ^ 2 + ξ ^ 2) := by
  have hD : 1 ≤ x ^ 2 + ξ ^ 2 := by nlinarith
  set D := x ^ 2 + ξ ^ 2 with hDdef
  have hD0 : 0 < D := by linarith
  set u := (2 * x * s + s ^ 2) / D with hu
  have hu0 : 0 ≤ u := by positivity
  have h1 : Real.log ((x + s) ^ 2 + ξ ^ 2) - Real.log D = Real.log (1 + u) := by
    rw [← Real.log_div (by positivity) hD0.ne']
    congr 1
    rw [hu]; field_simp; rw [hDdef]; ring
  have h2 : Real.log (1 + u) ≤ u := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + u by linarith); linarith
  have h3 : u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg hu0)
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg hu0 3]
  have h4 : u ^ 2 / 2 ≤ (4 * s ^ 2 + s ^ 4) / D := by
    rw [hu, div_pow, div_div, div_le_div_iff₀ (by positivity) hD0]
    have h5 : (2 * x * s + s ^ 2) ^ 2 ≤ (4 * s ^ 2 + s ^ 4) * (D * 2) := by
      have h6 : x ^ 2 ≤ D := by rw [hDdef]; nlinarith
      nlinarith [sq_nonneg (2 * x * s - s ^ 2), mul_le_mul_of_nonneg_right h6 (sq_nonneg s),
        mul_le_mul_of_nonneg_left hD (sq_nonneg (s ^ 2))]
    nlinarith
  have h6 : u - 2 * x * s / D = s ^ 2 / D := by rw [hu]; ring
  have h7 : s ^ 2 / D ≤ (4 * s ^ 2 + s ^ 4) / D := by
    gcongr; nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]
  have h8 : 0 ≤ s ^ 2 / D := by positivity
  rw [h1, abs_le]
  constructor <;> linarith

/-- The constant in the estimate below. -/
noncomputable def decayC (c : ℝ) : ℝ := (4 * c ^ 2 + c ^ 4) + 17 / 16 + |c - 1 / 2| * 5

lemma log_sq_step {c x ξ : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hξ : 1 ≤ ξ) :
    |Real.log ((x + c) ^ 2 + ξ ^ 2) - Real.log ((x + 1 / 2) ^ 2 + ξ ^ 2) -
      (c - 1 / 2) * (Real.log ((x + 1) ^ 2 + ξ ^ 2) - Real.log (x ^ 2 + ξ ^ 2))| ≤
        decayC c * (1 / (x ^ 2 + ξ ^ 2)) := by
  have h1 := log_sq_taylor hx hc hξ
  have h2 := log_sq_taylor hx (show (0 : ℝ) ≤ 1 / 2 by norm_num) hξ
  have h3 := log_sq_taylor hx zero_le_one hξ
  have hD : 0 < x ^ 2 + ξ ^ 2 := by nlinarith
  set D := x ^ 2 + ξ ^ 2
  set A := Real.log ((x + c) ^ 2 + ξ ^ 2) - Real.log D - 2 * x * c / D
  set B := Real.log ((x + 1 / 2) ^ 2 + ξ ^ 2) - Real.log D - 2 * x * (1 / 2) / D
  set C := Real.log ((x + 1) ^ 2 + ξ ^ 2) - Real.log D - 2 * x * 1 / D
  have h : Real.log ((x + c) ^ 2 + ξ ^ 2) - Real.log ((x + 1 / 2) ^ 2 + ξ ^ 2) -
      (c - 1 / 2) * (Real.log ((x + 1) ^ 2 + ξ ^ 2) - Real.log D) = A - B - (c - 1 / 2) * C := by
    simp only [A, B, C]; ring
  rw [h]
  calc |A - B - (c - 1 / 2) * C| ≤ |A| + |B| + |c - 1 / 2| * |C| := by
        rw [← abs_mul]
        exact (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
    _ ≤ (4 * c ^ 2 + c ^ 4) / D + (4 * (1 / 2) ^ 2 + (1 / 2) ^ 4) / D +
        |c - 1 / 2| * ((4 * 1 ^ 2 + 1 ^ 4) / D) := by gcongr
    _ = decayC c * (1 / D) := by rw [decayC]; ring

lemma summable_inv_sq_add {ξ : ℝ} (hξ : 1 ≤ ξ) :
    Summable fun j : ℕ => 1 / ((j : ℝ) ^ 2 + ξ ^ 2) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).2 one_lt_two
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    ((summable_nat_add_iff 1).2 h |>.mul_left 2)
  push_cast
  rw [mul_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith [sq_nonneg ((j : ℝ) - 1)]

lemma tendsto_tsum_inv_sq_add :
    Tendsto (fun ξ : ℝ => ∑' j : ℕ, 1 / ((j : ℝ) ^ 2 + ξ ^ 2)) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (ξ : ℝ) (j : ℕ) => 1 / ((j : ℝ) ^ 2 + ξ ^ 2)) (g := fun _ => (0 : ℝ))
    (summable_inv_sq_add le_rfl) (fun j => ?_) ?_
  · simpa using h
  · simp_rw [one_div]
    exact (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)).inv_tendsto_atTop
  · filter_upwards [eventually_ge_atTop 1] with ξ hξ j
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr

/-- The logarithm of `|n^s n! / (s(s+1)⋯(s+n))|²`. -/
lemma log_norm_GammaSeq {c : ℝ} (hc : 0 < c) (ξ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    Real.log (‖GammaSeq (c + ξ * I) n‖ ^ 2) = 2 * c * Real.log n +
      2 * Real.log n.factorial - ∑ j ∈ range (n + 1), Real.log ((j + c) ^ 2 + ξ ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.bot_lt
  have h1 : ∀ j : ℕ, ‖(c + ξ * I + j : ℂ)‖ ^ 2 = (j + c) ^ 2 + ξ ^ 2 := fun j => by
    rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring
  have h2 : ∀ j : ℕ, 0 < (j + c) ^ 2 + ξ ^ 2 := fun j => by positivity
  have h3 : ‖(n : ℂ) ^ (c + ξ * I : ℂ)‖ = (n : ℝ) ^ c := by
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn0]; simp
  rw [GammaSeq, norm_div, norm_mul, h3, norm_natCast, norm_prod, div_pow, mul_pow, ← prod_pow]
  simp_rw [h1]
  rw [Real.log_div (by positivity) (prod_pos fun j _ => h2 j).ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_rpow hn0,
    Real.log_prod fun j _ => (h2 j).ne']
  push_cast; ring

/-- `|Γ(c+iξ)|² / |Γ(1/2+iξ)|²` is `ξ^{2c-1}` up to a factor that tends to 1. -/
lemma log_Gamma_ratio {c ξ : ℝ} (hc : 0 < c) (hξ : 1 ≤ ξ) :
    |Real.log (‖Gamma (c + ξ * I)‖ ^ 2) - Real.log (‖Gamma ((1 / 2 : ℝ) + ξ * I)‖ ^ 2) -
      (2 * c - 1) * Real.log ξ| ≤ decayC c * ∑' j : ℕ, 1 / ((j : ℝ) ^ 2 + ξ ^ 2) := by
  have hξ0 : 0 < ξ := by linarith
  have hlim : ∀ {a : ℝ}, 0 < a → Tendsto (fun n => Real.log (‖GammaSeq (a + ξ * I) n‖ ^ 2)) atTop
      (𝓝 (Real.log (‖Gamma (a + ξ * I)‖ ^ 2))) := fun {a} ha =>
    ((GammaSeq_tendsto_Gamma _).norm.pow 2).log
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (EichlerKernel.Gamma_ne ha ξ)))
  have h0 : Tendsto (fun n : ℕ => Real.log (((n : ℝ) + 1) ^ 2 + ξ ^ 2) - 2 * Real.log n) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ 2 + (ξ / n) ^ 2) atTop (𝓝 1) := by
      have h2 := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).pow 2
      have h3 := (tendsto_const_div_atTop_nhds_zero_nat ξ).pow 2
      simpa using h2.add h3
    have h2 := h1.log one_ne_zero
    rw [Real.log_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.bot_lt
    rw [show (1 + 1 / (n : ℝ)) ^ 2 + (ξ / n) ^ 2 = (((n : ℝ) + 1) ^ 2 + ξ ^ 2) / n ^ 2 by
      field_simp, Real.log_div (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have h1 := (((hlim hc).sub (hlim (a := 1 / 2) (by norm_num))).sub_const
    ((2 * c - 1) * Real.log ξ)).add (h0.const_mul (c - 1 / 2))
  rw [mul_zero, add_zero] at h1
  refine le_of_tendsto h1.abs ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have h2 : ∑ j ∈ range (n + 1), (Real.log (((j : ℝ) + 1) ^ 2 + ξ ^ 2) -
      Real.log ((j : ℝ) ^ 2 + ξ ^ 2)) = Real.log (((n : ℝ) + 1) ^ 2 + ξ ^ 2) - 2 * Real.log ξ := by
    have := sum_range_sub (fun j : ℕ => Real.log ((j : ℝ) ^ 2 + ξ ^ 2)) (n + 1)
    push_cast at this
    rw [this, zero_pow two_ne_zero, zero_add, Real.log_pow]
    norm_num
  rw [log_norm_GammaSeq hc ξ hn, log_norm_GammaSeq (by norm_num) ξ hn]
  have h3 : ∀ j : ℕ, 0 ≤ (j : ℝ) := fun j => j.cast_nonneg
  have h4 : (2 * c * Real.log n + 2 * Real.log n.factorial -
      ∑ j ∈ range (n + 1), Real.log ((j + c) ^ 2 + ξ ^ 2)) -
      (2 * (1 / 2) * Real.log n + 2 * Real.log n.factorial -
      ∑ j ∈ range (n + 1), Real.log ((j + 1 / 2) ^ 2 + ξ ^ 2)) - (2 * c - 1) * Real.log ξ +
      (c - 1 / 2) * (Real.log (((n : ℝ) + 1) ^ 2 + ξ ^ 2) - 2 * Real.log n) =
      -∑ j ∈ range (n + 1), (Real.log ((j + c) ^ 2 + ξ ^ 2) - Real.log ((j + 1 / 2) ^ 2 + ξ ^ 2) -
        (c - 1 / 2) * (Real.log (((j : ℝ) + 1) ^ 2 + ξ ^ 2) - Real.log ((j : ℝ) ^ 2 + ξ ^ 2))) := by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, h2]; ring
  rw [h4, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ =>
    log_sq_step hc.le (h3 j) hξ).trans ?_)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ((summable_inv_sq_add hξ).sum_le_tsum _
    fun j _ => by positivity) ?_
  rw [decayC]; positivity

/-! ### The decay -/

/-- `|Γ(1/2+iξ)|² = π / cosh(πξ)`. -/
lemma norm_Gamma_half (ξ : ℝ) :
    ‖Gamma ((1 / 2 : ℝ) + ξ * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * ξ) := by
  have h := Gamma_mul_Gamma_one_sub ((1 / 2 : ℝ) + ξ * I : ℂ)
  have h1 : (1 - ((1 / 2 : ℝ) + ξ * I) : ℂ) = (starRingEnd ℂ) ((1 / 2 : ℝ) + ξ * I) := by
    apply Complex.ext <;> simp; norm_num
  have h2 : (Real.pi * ((1 / 2 : ℝ) + ξ * I) : ℂ) = Real.pi / 2 - (-(Real.pi * ξ : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h1, Gamma_conj, mul_conj, normSq_eq_norm_sq, h2, sin_pi_div_two_sub, cos_mul_I, cosh_neg] at h
  exact_mod_cast h

/-- **The decay of the symbol** (Section 1.2): `σ̂(ξ) = |Γ(k/2+iξ)|²/Γ(k)` decays like
`|ξ|^{k-1} e^{-π|ξ|}`. The quotient tends to `2π/Γ(k)` as `|ξ| → ∞`. -/
theorem symbol_decay {k : ℝ} (hk : 0 < k) :
    Tendsto (fun ξ : ℝ => symb k ξ / (|ξ| ^ (k - 1) * Real.exp (-(Real.pi * |ξ|))))
      (cocompact ℝ) (𝓝 (2 * Real.pi / Real.Gamma k)) := by
  have hG := Real.Gamma_pos_of_pos hk
  have h1 : Tendsto (fun ξ : ℝ => symb k ξ / (|ξ| ^ (k - 1) * Real.exp (-(Real.pi * |ξ|)))) atTop
      (𝓝 (2 * Real.pi / Real.Gamma k)) := by
    have h2 : Tendsto (fun ξ : ℝ => Real.log (‖Gamma ((k / 2 : ℝ) + ξ * I)‖ ^ 2) -
        Real.log (‖Gamma ((1 / 2 : ℝ) + ξ * I)‖ ^ 2) - (2 * (k / 2) - 1) * Real.log ξ) atTop
        (𝓝 0) := by
      have h4 := tendsto_tsum_inv_sq_add.const_mul (decayC (k / 2))
      rw [mul_zero] at h4
      refine squeeze_zero_norm' ?_ h4
      filter_upwards [eventually_ge_atTop 1] with ξ hξ
      exact log_Gamma_ratio (half_pos hk) hξ
    have h3 : Tendsto (fun ξ : ℝ => 2 / (1 + Real.exp (-(2 * Real.pi * ξ)))) atTop (𝓝 2) := by
      have h4 : Tendsto (fun ξ : ℝ => Real.exp (-(2 * Real.pi * ξ))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * Real.pi))
      have h5 := (tendsto_const_nhds (x := (2 : ℝ)) (f := atTop)).div (h4.const_add 1)
        (by norm_num)
      rwa [add_zero, div_one] at h5
    have h5 := ((Real.continuous_exp.tendsto 0).comp h2).mul (h3.mul_const (Real.pi / Real.Gamma k))
    rw [Real.exp_zero, one_mul, show 2 * (Real.pi / Real.Gamma k) = 2 * Real.pi / Real.Gamma k by
      ring] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with ξ hξ
    have hξ0 : 0 < ξ := by linarith
    have hA : 0 < ‖Gamma ((k / 2 : ℝ) + ξ * I)‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 (EichlerKernel.Gamma_ne (by positivity) ξ)) 2
    have hB : 0 < ‖Gamma ((1 / 2 : ℝ) + ξ * I)‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 (EichlerKernel.Gamma_ne (by norm_num) ξ)) 2
    have h6 : Real.exp (Real.pi * ξ) * Real.exp (-(Real.pi * ξ)) = 1 := by
      rw [← Real.exp_add]; simp
    have h7 : Real.exp (-(2 * Real.pi * ξ)) = Real.exp (-(Real.pi * ξ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h8 := Real.exp_pos (-(Real.pi * ξ))
    have hp := Real.rpow_pos_of_pos hξ0 (k - 1)
    simp only [Function.comp]
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hA, Real.exp_log hB, mul_comm (2 * (k / 2) - 1),
      ← Real.rpow_def_of_pos hξ0, show 2 * (k / 2) - 1 = k - 1 by ring, abs_of_pos hξ0,
      norm_Gamma_half, Real.cosh_eq, h7, symb]
    have h9 : Real.exp (Real.pi * ξ) = (Real.exp (-(Real.pi * ξ)))⁻¹ := eq_inv_of_mul_eq_one_left h6
    rw [h9]
    push_cast
    have := Real.pi_pos
    field_simp
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  refine ⟨?_, h1⟩
  refine (h1.comp tendsto_neg_atBot_atTop).congr fun ξ => ?_
  simp only [Function.comp, abs_neg, EichlerKernel.symb_neg]

/-! ### The Plancherel density -/

/-- The Harish-Chandra `c`-function of `SL(2,ℝ)/SO(2)`, `c(ξ) = Γ(iξ) / (√π Γ(1/2+iξ))`. The paper
does not print the formula. -/
noncomputable def cFun (ξ : ℝ) : ℂ :=
  Gamma (ξ * I) / ((√Real.pi : ℝ) * Gamma ((1 / 2 : ℝ) + ξ * I))

/-- **The Plancherel density** (Section 1.2): `|c(ξ)|^{-2} = π ξ tanh(πξ)`. -/
theorem plancherel_density {ξ : ℝ} (hξ : ξ ≠ 0) :
    (‖cFun ξ‖ ^ 2)⁻¹ = Real.pi * (ξ * Real.tanh (Real.pi * ξ)) := by
  have h : ‖Gamma (ξ * I)‖ ^ 2 * (ξ * Real.sinh (Real.pi * ξ)) = Real.pi := by
    have hz : (-(ξ * I) : ℂ) ≠ 0 := by simp [hξ]
    have h := Gamma_mul_Gamma_one_sub (ξ * I : ℂ)
    have h1 : (1 - ξ * I : ℂ) = -(ξ * I) + 1 := by ring
    have h2 : (-(ξ * I) : ℂ) = (starRingEnd ℂ) (ξ * I) := by simp
    have h3 : (Real.pi * (ξ * I) : ℂ) = ((Real.pi * ξ : ℝ) : ℂ) * I := by push_cast; ring
    have hs : Real.sinh (Real.pi * ξ) ≠ 0 := by
      rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero Real.pi_ne_zero hξ
    have hs' : (sinh ((Real.pi * ξ : ℝ) : ℂ)) ≠ 0 := by
      rw [← ofReal_sinh]; exact ofReal_ne_zero.2 hs
    rw [h1, Gamma_add_one _ hz, mul_left_comm, h2, Gamma_conj, mul_conj, normSq_eq_norm_sq, ← h2,
      h3, sin_mul_I, eq_div_iff (mul_ne_zero hs' I_ne_zero)] at h
    have h4 : (‖Gamma (ξ * I)‖ ^ 2 * (ξ * Real.sinh (Real.pi * ξ)) : ℂ) = Real.pi := by
      rw [← h]; push_cast
      linear_combination ((‖Gamma (ξ * I)‖ ^ 2 * ξ * sinh (Real.pi * ξ) : ℂ)) * I_sq
    exact_mod_cast h4
  have hc := Real.cosh_pos (Real.pi * ξ)
  have h0 : ‖Gamma (ξ * I)‖ ^ 2 ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at h; exact Real.pi_ne_zero h.symm
  rw [cFun, norm_div, norm_mul, div_pow, mul_pow, norm_Gamma_half, norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt Real.pi_pos.le, Real.tanh_eq_sinh_div_cosh, inv_div]
  rw [div_eq_iff h0]
  field_simp
  linear_combination -h

/-- The density `ξ tanh(πξ)` increases for `ξ ≥ 0` (Section 1.2), unlike the symbol. -/
theorem plancherel_strictMono :
    StrictMonoOn (fun ξ : ℝ => ξ * Real.tanh (Real.pi * ξ)) (Set.Ici 0) := by
  have h0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.tanh x := fun x hx => by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 hx) (Real.cosh_pos x).le
  intro x hx y hy h
  have hx0 : 0 ≤ x := hx
  have h1 : Real.tanh (Real.pi * x) < Real.tanh (Real.pi * y) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      div_lt_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _), ← sub_pos]
    have h2 := Real.sinh_sub (Real.pi * y) (Real.pi * x)
    have h3 : 0 < Real.sinh (Real.pi * y - Real.pi * x) := by
      rw [Real.sinh_pos_iff, ← mul_sub]
      exact mul_pos Real.pi_pos (sub_pos.2 h)
    linarith
  exact mul_lt_mul'' h h1 hx0 (h0 _ (mul_nonneg Real.pi_pos.le hx0))

end MeasureDeformation
