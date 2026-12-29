/-
The weighted Wirtinger inequality: if `G` vanishes at both ends of `[ε, Y]`, then
`λ_1 ∫ y^{-k} G² dy ≤ ∫ y^{2-k} (G')² dy`, with the same `λ_1 = (k-1)²/4 + π²/L²` as in the gap
inequality. Applied to the primitive `G` of `(R - mean R) y^{k-2}` it gives another proof of the gap
inequality. It is not used in the other files.

In the variable `t` it says `(β² + π²/L²) ∫ v² ≤ ∫ (v' - β v)²` for `v(0) = v(L) = 0`. The mixed
term integrates to zero, and `∫ v'² ≥ (π/L)² ∫ v²` follows by comparing the cosine coefficients of
`v'` with the sine coefficients of `v`.
-/
import RecencyOperator.Gap

namespace RecencyOperator

open Real Set MeasureTheory

variable {L : ℝ} {v : ℝ → ℝ}

/-- The cosine coefficients of `v'` are `n π / L` times the sine coefficients of `v`. -/
lemma rcoeff_deriv (hL : 0 < L) (hv : AbsolutelyContinuousOnInterval v 0 L) (h0 : v 0 = 0)
    (h1 : v L = 0) (n : ℕ) : rcoeff 0 L (deriv v) (n + 1) ^ 2 =
      freq L (n + 1) ^ 2 * (∫ t, v t * nsin L n t ∂lebI L) ^ 2 := by
  have h2 := integral_mul_deriv hL.le
    (ac_of_hasDerivAt hL.le (hasDerivAt_mode 0 hL (n + 1)) (by fun_prop)) hv
  rw [h0, h1, mul_zero, mul_zero, sub_zero, zero_sub] at h2
  have h3 : ∫ t, deriv v t * mode 0 L (n + 1) t ∂lebI L =
      freq L (n + 1) * ∫ t, v t * sin (freq L (n + 1) * t) ∂lebI L := by
    simp_rw [mul_comm (deriv v _)]
    rw [h2, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [(hasDerivAt_mode 0 hL (n + 1) t).deriv, dmode]; ring
  have h4 : ∫ t, v t * nsin L n t ∂lebI L =
      √(2 / L) * ∫ t, v t * sin (freq L (n + 1) * t) ∂lebI L := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun t => by simp only [nsin]; ring)
  rw [rcoeff, integral_mul_nmode, h3, h4, mul_pow, mul_pow, mul_pow, inv_pow,
    sq_sqrt (integral_mode_sq_pos 0 hL (n + 1)).le, sq_sqrt (by positivity),
    integral_mode_sq 0 hL (Nat.succ_ne_zero n)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div, add_zero,
    mul_one, inv_div]
  ring

/-- Wirtinger's inequality: `(π/L)² ∫ v² ≤ ∫ v'²` if `v(0) = v(L) = 0`. -/
theorem wirtinger (hL : 0 < L) (hv : AbsolutelyContinuousOnInterval v 0 L) (h0 : v 0 = 0)
    (h1 : v L = 0) (hd : MemLp (deriv v) 2 (lebI L)) :
    freq L 1 ^ 2 * ∫ t, v t ^ 2 ∂lebI L ≤ ∫ t, deriv v t ^ 2 ∂lebI L := by
  refine hasSum_tail_le (r := 1) (fun n => sq_nonneg _) (fun n => ?_)
    (((isL2Basis_nsin hL).hasSum_sq (ac_memLp hL.le hv)).mul_left _)
    ((isL2Basis_nmode 0 hL).hasSum_sq hd)
  have h2 := rcoeff_deriv hL hv h0 h1 n
  rw [rcoeff] at h2
  rw [h2]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (freq_pos hL 0).le ?_ 2) (sq_nonneg _)
  exact (freq_strictMono hL).monotone (Nat.le_add_left 1 n)

/-- `(β² + π²/L²) ∫ v² ≤ ∫ (v' - β v)²` if `v(0) = v(L) = 0`. -/
theorem wirtinger_shift (β : ℝ) (hL : 0 < L) (hv : AbsolutelyContinuousOnInterval v 0 L)
    (h0 : v 0 = 0) (h1 : v L = 0) (hd : MemLp (deriv v) 2 (lebI L)) :
    (β ^ 2 + freq L 1 ^ 2) * ∫ t, v t ^ 2 ∂lebI L ≤ ∫ t, (deriv v t - β * v t) ^ 2 ∂lebI L := by
  have hm := ac_memLp hL.le hv
  have h2 := integral_mul_deriv hL.le hv hv
  rw [h0, h1, mul_zero, sub_zero, zero_sub] at h2
  have h3 : ∫ t, v t * deriv v t ∂lebI L = 0 := by
    have e : ∫ t, deriv v t * v t ∂lebI L = ∫ t, v t * deriv v t ∂lebI L :=
      integral_congr_ae (.of_forall fun t => mul_comm _ _)
    linarith
  have e : ∀ t, (deriv v t - β * v t) ^ 2 =
      deriv v t ^ 2 + (β ^ 2 * v t ^ 2 + -2 * β * (v t * deriv v t)) := fun t => by ring
  simp_rw [e]
  have h4 : Integrable (fun t => β ^ 2 * v t ^ 2 + -2 * β * (v t * deriv v t)) (lebI L) :=
    (hm.integrable_sq.const_mul _).add ((integrable_mul hm hd).const_mul _)
  rw [integral_add hd.integrable_sq h4,
    integral_add (hm.integrable_sq.const_mul _) ((integrable_mul hm hd).const_mul _),
    integral_const_mul, integral_const_mul, h3]
  linarith [wirtinger hL hv h0 h1 hd]

/-- **The weighted Wirtinger inequality.** If `G` is absolutely continuous on `[ε, Y]` with
`∫ y^{2-k} (G')² dy < ∞` and `G(ε) = G(Y) = 0`, then
`λ_1 ∫ y^{-k} G² dy ≤ ∫ y^{2-k} (G')² dy`. -/
theorem weighted_wirtinger {k ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) {G : ℝ → ℝ}
    (hG : AbsolutelyContinuousOnInterval G ε Y)
    (hi : IntervalIntegrable (fun y => y ^ (2 - k) * deriv G y ^ 2) volume ε Y) (h0 : G ε = 0)
    (h1 : G Y = 0) : lam k (log (Y / ε)) 1 * ∫ y in ε..Y, y ^ (-k) * G y ^ 2 ≤
      ∫ y in ε..Y, y ^ (2 - k) * deriv G y ^ 2 := by
  have hL := span_pos hε hY
  -- `G` in the weight `2 - k`
  have hF : FormDom (2 - k) ε Y G := ⟨hG, by simpa only [Real.norm_eq_abs, sq_abs] using hi⟩
  have hv := ac_liou (k := 2 - k) hε hY hG
  have hae := deriv_liou_ae (k := 2 - k) hε hY hG
  have hm := hF.memLp hε hY
  rw [muP_eq hε hY, memLp_liou hε measurableSet_Ioc] at hm
  have hd : MemLp (deriv (liou (2 - k) ε G)) 2 (lebI (log (Y / ε))) := by
    have h2 := hm.add ((ac_memLp hL.le hv).const_mul (shift (2 - k)))
    refine h2.ae_eq ?_
    filter_upwards [hae] with t ht
    simp only [Pi.add_apply]; rw [← ht]; ring
  have h2 := wirtinger_shift (shift (2 - k)) hL hv (by rw [liou, dil_zero, h0, mul_zero])
    (by rw [liou, dil_span hε hY, h1, mul_zero]) hd
  have e1 : ∫ t, liou (2 - k) ε G t ^ 2 ∂lebI (log (Y / ε)) = ∫ y in ε..Y, y ^ (-k) * G y ^ 2 := by
    have h3 := integral_liou_mul_liou (k := 2 - k) hε
      (measurableSet_Ioc (a := 0) (b := log (Y / ε))) G G
    simp_rw [← sq] at h3
    rw [h3, ← muP_eq hε hY, integral_muP hε hY]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [show 2 - k - 2 = -k by ring, mul_comm]
  have e2 : ∫ t, (deriv (liou (2 - k) ε G) t - shift (2 - k) * liou (2 - k) ε G t) ^ 2
      ∂lebI (log (Y / ε)) = ∫ y in ε..Y, y ^ (2 - k) * deriv G y ^ 2 := by
    have h3 := integral_liou_mul_liou (k := 2 - k) hε
      (measurableSet_Ioc (a := 0) (b := log (Y / ε))) (fun y => y * deriv G y)
      (fun y => y * deriv G y)
    simp_rw [← sq] at h3
    have h4 := energy_eq (k := 2 - k) hε hY G
    rw [muP_eq hε hY, ← h3] at h4
    refine Eq.trans (integral_congr_ae (hae.mono fun t ht => by simp only [ht])) (h4.symm.trans ?_)
    simp only [energy, Real.norm_eq_abs, sq_abs]
  rw [e1, e2] at h2
  convert! h2 using 2
  rw [lam_of_ne_zero k _ one_ne_zero, shift, freq]
  push_cast; ring

end RecencyOperator
