/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", Section 4: convergence of the
Jacobi fraction with `d_n = z + a + b + 2n + 1` and `γ_n = (a+n+1)(b+n+1)` for `Re z > 0`, real `z`
included. The rest of the cut plane is in `JCutPlane.lean`. The paper cites the convergence from
DLMF 13.5.

The solution `V(a+1,b+1) B_n - z V(a,b) A_n = γ₀ ⋯ γ_{n-1} V(a+n+1,b+n+1)/zⁿ` is small compared
with `√(|γ₀ ⋯ γ_{n-1}|)` by its integral, because `|t/(z+t)| < 1`, and the partial denominators
dominate, `|d_{n+1}| ≥ √|γ_n| + √|γ_{n+1}| + Re z/2` for large `n`. So `dominated` applies.
-/
import NAKFractions.GaussSum
import NAKFractions.JFraction
import NAKFractions.Perturbed

namespace NAKFractions

open Finset Filter Topology Complex MeasureTheory

/-! ### The coefficients -/

/-- `b_n = √|γ_n|`. -/
noncomputable def jb (a b : ℂ) (n : ℕ) : ℝ := √‖jg a b n‖

lemma jg_ne_zero {a b : ℂ} (h : Adm a b) (n : ℕ) : jg a b n ≠ 0 :=
  neg_ne_zero.2 (mul_ne_zero (add_ne h.re n) (h.ne n))

lemma jb_pos {a b : ℂ} (h : Adm a b) (n : ℕ) : 0 < jb a b n :=
  Real.sqrt_pos.2 (norm_pos_iff.2 (jg_ne_zero h n))

lemma jb_sq (a b : ℂ) (n : ℕ) : ‖jg a b n‖ = jb a b n ^ 2 := (Real.sq_sqrt (norm_nonneg _)).symm

lemma jb_le (a b : ℂ) (n : ℕ) : jb a b n ≤ (‖a + n + 1‖ + ‖b + n + 1‖) / 2 := by
  rw [jb, jg, norm_neg, norm_mul]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [sq_nonneg (‖a + n + 1‖ - ‖b + n + 1‖)]

/-- `|a + n + 1| ≤ Re a + n + 1 + ε` for large `n`. -/
lemma norm_add_le_eventually (a : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ‖a + n + 1‖ ≤ a.re + n + 1 + ε := by
  filter_upwards [eventually_ge_atTop ⌈|a.re| + a.im ^ 2 / ε⌉₊] with n hn
  have h1 : |a.re| + a.im ^ 2 / ε ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h2 := neg_abs_le a.re
  have h3 : 0 ≤ a.im ^ 2 / ε := by positivity
  have h4 : a.im ^ 2 / ε * ε = a.im ^ 2 := div_mul_cancel₀ _ hε.ne'
  have h5 : a.im ^ 2 / ε ≤ a.re + n + 1 := by linarith
  have h6 := mul_le_mul_of_nonneg_right h5 hε.le
  refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp only [add_re, natCast_re, one_re, add_im, natCast_im, one_im, add_zero]
  nlinarith [sq_nonneg ε]

/-- `b_n + b_{n+1} + Re z/2 ≤ |d_{n+1}|` for large `n`. -/
lemma jb_add_le (a b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    ∀ᶠ n in atTop, jb a b n + jb a b (n + 1) + z.re / 2 ≤ ‖jd a b z (n + 1)‖ := by
  have hε : 0 < z.re / 4 := by linarith
  have h1 := norm_add_le_eventually a hε
  have h2 := norm_add_le_eventually b hε
  filter_upwards [h1, h2, (tendsto_add_atTop_nat 1).eventually h1,
    (tendsto_add_atTop_nat 1).eventually h2] with n a1 a2 a3 a4
  have b1 := jb_le a b n
  have b2 := jb_le a b (n + 1)
  have h3 := re_le_norm (jd a b z (n + 1))
  have h4 : (jd a b z (n + 1)).re = z.re + a.re + b.re + 2 * (n + 1 : ℕ) + 1 := by
    rw [jd]; simp
  rw [h4] at h3
  push_cast at a3 a4 b2 h3
  linarith

lemma not_summable_jb {a b : ℂ} (h : Adm a b) : ¬ Summable fun n => 1 / jb a b n := by
  intro hs
  set C := (‖a‖ + ‖b‖) / 2 + 1 with hC
  have hC1 : 1 ≤ C := by have := norm_nonneg a; have := norm_nonneg b; linarith
  have h1 : ∀ n : ℕ, jb a b n ≤ C * (n + 1) := by
    intro n
    have e : ∀ w : ℂ, ‖w + n + 1‖ ≤ ‖w‖ + n + 1 := fun w => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]
      have := norm_add_le w (n : ℂ)
      rw [norm_natCast] at this
      linarith
    have h2 := jb_le a b n
    have h3 := e a
    have h4 := e b
    have h5 : 0 ≤ (C - 1) * n := mul_nonneg (by linarith) n.cast_nonneg
    have h6 : jb a b n ≤ C + n := by linarith
    linarith
  have h2 : Summable fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hs.mul_left C)
    have h3 := jb_pos h n
    rw [mul_one_div, div_le_div_iff₀ (by positivity) h3, one_mul]
    push_cast
    exact h1 n
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h2)

/-! ### The small solution for `Re z > 0` -/

/-- `V(a+1,b+1) B_n - z V(a,b) A_n`. -/
noncomputable def jS (a b z : ℂ) (n : ℕ) : ℂ :=
  kerV (a + 1) (b + 1) z * jB a b z n - z * kerV a b z * jA a b z n

lemma jA_rec (a b z : ℂ) (n : ℕ) :
    jA a b z (n + 2) = jd a b z (n + 1) * jA a b z (n + 1) + jg a b n * jA a b z n :=
  num_add_two n

lemma jB_rec (a b z : ℂ) (n : ℕ) :
    jB a b z (n + 2) = jd a b z (n + 1) * jB a b z (n + 1) + jg a b n * jB a b z n :=
  den_add_two n

lemma jS_rec (a b z : ℂ) (n : ℕ) :
    jS a b z (n + 2) = jd a b z (n + 1) * jS a b z (n + 1) + jg a b n * jS a b z n := by
  rw [jS, jS, jS, jA_rec, jB_rec]; ring

/-- `(V(a+1,b+1) B_n - z V(a,b) A_n) zⁿ = γ₀ ⋯ γ_{n-1} V(a+n+1,b+n+1)`. -/
lemma jS_eq {a b z : ℂ} (ha : -1 < a.re) (hz : z ∈ slitPlane) (n : ℕ) :
    jS a b z n * z ^ n = (∏ i ∈ range n, -jg a b i) * kerV (a + n + 1) (b + n + 1) z := by
  induction n using Nat.twoStepInduction with
  | zero => simp [jS, jA, jB]
  | one =>
    have h := kerV_three_term ha b hz
    simp only [jS, jA, jB, den_one, num_one, prod_range_one, jd, jg]
    push_cast
    rw [show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring]
    linear_combination -h
  | more n h1 h2 =>
    have ha' : -1 < (a + n + 1).re := by
      rw [add_re, add_re, natCast_re, one_re]; linarith [n.cast_nonneg (α := ℝ)]
    have h := kerV_three_term ha' (b + n + 1) hz
    rw [jS_rec, prod_range_succ, prod_range_succ]
    rw [prod_range_succ] at h2
    have e1 : a + ((n + 1 : ℕ) : ℂ) + 1 = a + n + 1 + 1 := by push_cast; ring
    have e2 : b + ((n + 1 : ℕ) : ℂ) + 1 = b + n + 1 + 1 := by push_cast; ring
    have e3 : a + ((n + 2 : ℕ) : ℂ) + 1 = a + n + 1 + 2 := by push_cast; ring
    have e4 : b + ((n + 2 : ℕ) : ℂ) + 1 = b + n + 1 + 2 := by push_cast; ring
    rw [e1, e2] at h2
    rw [e3, e4]
    have e5 : jd a b z (n + 1) = z + (a + n + 1) + (b + n + 1) + 1 := by
      rw [jd]; push_cast; ring
    have e6 : jg a b (n + 1) = -((a + n + 1 + 1) * (b + n + 1 + 1)) := by
      rw [jg]; push_cast; ring
    rw [e5, e6]
    linear_combination (z * (z + (a + n + 1) + (b + n + 1) + 1)) * h2 +
      z ^ 2 * jg a b n * h1 + (∏ i ∈ range n, -jg a b i) * jg a b n * h

/-- `|t/(z+t)|ⁿ ≤ t/(n Re z)`. -/
lemma ratio_pow_le {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    (t / ‖z + t‖) ^ n ≤ t / (n * z.re) := by
  have h1 : t + z.re ≤ ‖z + t‖ := by
    refine le_trans (le_of_eq ?_) (re_le_norm _)
    rw [add_re, ofReal_re]; ring
  have h0 : 0 < t + z.re := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : t / ‖z + t‖ ≤ t / (t + z.re) := div_le_div_of_nonneg_left ht.le h0 h1
  refine (pow_le_pow_left₀ (by positivity) h2 n).trans ?_
  have h3 := one_add_mul_le_pow (a := z.re / t) (by have := div_pos hz ht; linarith) n
  have h4 : t / (t + z.re) = (1 + z.re / t)⁻¹ := by field_simp
  rw [h4, inv_pow]
  have h5 : n * z.re / t ≤ (1 + z.re / t) ^ n := by
    refine le_trans (le_of_eq ?_) (le_trans (by linarith : n * (z.re / t) ≤ _) h3)
    ring
  calc ((1 + z.re / t) ^ n)⁻¹ ≤ (n * z.re / t)⁻¹ := inv_anti₀ (by positivity) h5
    _ = _ := inv_div _ _

/-- `|V(a+n+1,b+n+1)| ≤ M |z|ⁿ |Γ(a+1)| / (n |Γ(a+n+1)|)` for `Re z > 0`. -/
lemma norm_kerV_le {a : ℂ} (ha : -1 < a.re) (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 1 ≤ n →
      ‖kerV (a + n + 1) (b + n + 1) z‖ * ‖Gamma (a + n + 1)‖ ≤ M / n * ‖z‖ ^ n := by
  have hzs : z ∈ slitPlane := Or.inl hz
  have hz0 : z ≠ 0 := slitPlane_ne_zero hzs
  have ha2 : 0 < (a + 2).re := by
    rw [add_re, show (2 : ℂ).re = 2 by simp]; linarith
  have hi := (integrableOn_ker ha2 (b + 1) hzs).norm
  refine ⟨1 / z.re * ∫ t in Set.Ioi (0 : ℝ), ‖ker (a + 2) (b + 1) z t‖,
    mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _), fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have han : 0 < (a + n + 1).re := by
    rw [add_re, add_re, natCast_re, one_re]; linarith
  have hG := Gamma_ne_zero_of_re_pos han
  rw [kerV_eq han _ hzs, kerI, norm_mul, norm_inv, mul_assoc, mul_comm ‖∫ _ in _, _‖, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hG), one_mul]
  have h1 : ‖∫ t in Set.Ioi (0 : ℝ), ker (a + n + 1) (b + n + 1) z t‖ ≤
      ∫ t in Set.Ioi (0 : ℝ), ‖z‖ ^ n / (n * z.re) * ‖ker (a + 2) (b + 1) z t‖ := by
    refine norm_integral_le_of_norm_le (Integrable.const_mul hi _) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    have ht1 : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hw := slitPlane_ne_zero (one_add_div_mem hzs ht0.le)
    have e1 : ker (a + n + 1) (b + n + 1) z t =
        ker (a + 1) (b + 1) z t * (z ^ n * (t / (z + t)) ^ n) := by
      have e2 : (t / (z + t) : ℂ) = t / z * (1 + t / z)⁻¹ := by
        have h3 : z + t ≠ 0 := fun h => hw (by field_simp; rw [h, mul_zero])
        field_simp
      rw [e2, ker, ker, show a + n + 1 - 1 = a + 1 - 1 + n by ring, cpow_add _ _ ht1, cpow_natCast,
        show -(b + n + 1) = -(b + 1) + -(n : ℂ) by ring, cpow_add _ _ hw, cpow_neg _ (n : ℂ),
        cpow_natCast, mul_pow, div_pow, inv_pow]
      field_simp
    have e3 : ‖ker (a + 1) (b + 1) z t‖ * t = ‖ker (a + 2) (b + 1) z t‖ := by
      have : ker (a + 2) (b + 1) z t = ker (a + 1) (b + 1) z t * t := by
        rw [ker, ker, show a + 2 - 1 = a + 1 - 1 + 1 by ring, cpow_add _ _ ht1, cpow_one]; ring
      rw [this, norm_mul, norm_real, Real.norm_of_nonneg ht0.le]
    rw [e1, norm_mul, norm_mul, norm_pow, norm_pow, norm_div, norm_real,
      Real.norm_of_nonneg ht0.le, ← e3]
    calc _ ≤ ‖ker (a + 1) (b + 1) z t‖ * (‖z‖ ^ n * (t / (n * z.re))) := by
          gcongr
          exact ratio_pow_le hz ht0 hn
      _ = _ := by ring
  refine h1.trans (le_of_eq ?_)
  rw [integral_const_mul]
  field_simp

/-- `(V(a+1,b+1) B_n - z V(a,b) A_n)/(b₀ ⋯ b_{n-1}) → 0` for `Re z > 0`. -/
lemma tendsto_jS {a b z : ℂ} (h : Adm a b) (hz : 0 < z.re) :
    Tendsto (fun n => ‖jS a b z n‖ / bprod (jb a b) n) atTop (𝓝 0) := by
  have hzs : z ∈ slitPlane := Or.inl hz
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (slitPlane_ne_zero hzs)
  obtain ⟨M, hM, hker⟩ := norm_kerV_le h.re b hz
  obtain ⟨C, hC, hg⟩ := h.growth
  have ha1 : 0 < (a + 1).re := by rw [add_re, one_re]; linarith [h.re]
  have hG : 0 < ‖Gamma (a + 1)‖ := norm_pos_iff.2 (Gamma_ne_zero_of_re_pos ha1)
  set f : ℕ → ℝ := fun n => ‖jS a b z n‖ / bprod (jb a b) n with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => div_nonneg (norm_nonneg _) (bprod_pos (jb_pos h) n).le
  -- the square is at most `const / n`
  have key : ∀ n : ℕ, 1 ≤ n → f n ^ 2 ≤ 2 * C * (M / ‖Gamma (a + 1)‖) ^ 2 * (1 / n) := by
    intro n hn
    have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set X := ∏ i ∈ range n, ‖a + i + 1‖ with hX
    set Y := ∏ i ∈ range n, ‖b + i + 1‖ with hY
    have hX0 : 0 < X := prod_pos fun i _ => norm_pos_iff.2 (add_ne h.re i)
    have hY0 : 0 < Y := prod_pos fun i _ => norm_pos_iff.2 (h.ne i)
    have e1 : bprod (jb a b) n ^ 2 = X * Y := by
      rw [bprod, ← prod_pow, hX, hY, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [← jb_sq, jg, norm_neg, norm_mul]
    have e2 : ‖∏ i ∈ range n, -jg a b i‖ = X * Y := by
      rw [norm_prod, hX, hY, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [norm_neg, jg, norm_neg, norm_mul]
    have e3 : ‖Gamma (a + n + 1)‖ = X * ‖Gamma (a + 1)‖ := by
      rw [show a + n + 1 = a + 1 + n by ring, Gamma_add_nat ha1, norm_mul, norm_prod, hX]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      congr 1; ring
    have h1 := congr_arg norm (jS_eq (b := b) h.re hzs n)
    rw [norm_mul, norm_mul, norm_pow, e2] at h1
    have h2 := hker n hn
    rw [e3] at h2
    have h3 : ‖jS a b z n‖ ≤ Y * (M / ‖Gamma (a + 1)‖ * (1 / n)) := by
      have hzn : 0 < ‖z‖ ^ n := pow_pos hz0 n
      refine le_of_mul_le_mul_right ?_ (mul_pos hzn hG)
      calc ‖jS a b z n‖ * (‖z‖ ^ n * ‖Gamma (a + 1)‖)
          = ‖jS a b z n‖ * ‖z‖ ^ n * ‖Gamma (a + 1)‖ := by ring
        _ = Y * (‖kerV (a + n + 1) (b + n + 1) z‖ * (X * ‖Gamma (a + 1)‖)) := by rw [h1]; ring
        _ ≤ Y * (M / n * ‖z‖ ^ n) := mul_le_mul_of_nonneg_left h2 hY0.le
        _ = _ := by field_simp
    have h4 : f n ^ 2 ≤ Y / X * (M / ‖Gamma (a + 1)‖ * (1 / n)) ^ 2 := by
      simp only [hf]
      rw [div_pow, e1, div_le_iff₀ (mul_pos hX0 hY0)]
      refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (le_of_eq ?_)
      field_simp
    have h5 : Y / X ≤ C * (n + 1) := (div_le_iff₀ hX0).2 (hg n)
    have h6 : (n : ℝ) + 1 ≤ 2 * n := by linarith
    calc f n ^ 2 ≤ Y / X * (M / ‖Gamma (a + 1)‖ * (1 / n)) ^ 2 := h4
      _ ≤ C * (2 * n) * (M / ‖Gamma (a + 1)‖ * (1 / n)) ^ 2 := by
          gcongr
          exact h5.trans (by gcongr)
      _ = _ := by field_simp
  have h1 : Tendsto (fun n : ℕ => 2 * C * (M / ‖Gamma (a + 1)‖) ^ 2 * (1 / (n : ℝ))) atTop
      (𝓝 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (2 * C * (M / ‖Gamma (a + 1)‖) ^ 2)
    rwa [mul_zero] at this
  have h2 : Tendsto (fun n => f n ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n => sq_nonneg _)
      ((eventually_ge_atTop 1).mono key) h1
  have h3 := h2.sqrt
  rw [Real.sqrt_zero] at h3
  exact h3.congr fun n => Real.sqrt_sq (hf0 n)

/-- Convergence for `Re z > 0`. -/
theorem proj_right {a b z : ℂ} (h : Adm a b) (hz : 0 < z.re)
    (hV : kerV a b z ≠ 0 ∨ kerV (a + 1) (b + 1) z ≠ 0) : Proj a b z := by
  have hzs : z ∈ slitPlane := Or.inl hz
  have hz0 : z ≠ 0 := slitPlane_ne_zero hzs
  have hδ : 0 < z.re / 2 := by linarith
  have hS0 : jS a b z 0 = kerV (a + 1) (b + 1) z := by simp [jS, jA, jB]
  have hS1 : jS a b z 1 = kerV (a + 1) (b + 1) z * jd a b z 0 - z * kerV a b z := by
    simp [jS, jA, jB]
  by_cases hV0 : kerV a b z = 0
  · -- the denominators are small
    have hV1 : kerV (a + 1) (b + 1) z ≠ 0 := by
      rcases hV with h1 | h1
      · exact absurd hV0 h1
      · exact h1
    obtain ⟨h1, h2⟩ := dominated (jb_pos h) (jb_sq a b) hδ (jb_add_le a b hz)
      (not_summable_jb h) (jS_rec a b z) (jA_rec a b z)
      (by rw [hS0, show jA a b z 0 = 0 from rfl, show jA a b z 1 = 1 from rfl]; simpa using hV1)
      (tendsto_jS h hz)
    refine ⟨fun n => jA a b z n / kerV (a + 1) (b + 1) z, ?_, ?_, ?_⟩
    · filter_upwards [h1] with n hn using div_ne_zero hn hV1
    · refine (tendsto_const_nhds (x := kerV (a + 1) (b + 1) z)).congr' ?_
      filter_upwards [h1] with n hn
      field_simp
    · rw [hV0, mul_zero]
      refine h2.congr fun n => ?_
      rw [jS, hV0, mul_zero, zero_mul, sub_zero, div_div_eq_mul_div, mul_comm]
  · obtain ⟨h1, h2⟩ := dominated (jb_pos h) (jb_sq a b) hδ (jb_add_le a b hz)
      (not_summable_jb h) (jS_rec a b z) (jB_rec a b z)
      (by
        rw [hS0, hS1, show jB a b z 0 = 1 from rfl, show jB a b z 1 = jd a b z 0 from rfl]
        have : (kerV (a + 1) (b + 1) z * jd a b z 0 - z * kerV a b z) * 1 -
          kerV (a + 1) (b + 1) z * jd a b z 0 = -(z * kerV a b z) := by ring
        rw [this]
        exact neg_ne_zero.2 (mul_ne_zero hz0 hV0))
      (tendsto_jS h hz)
    have hc : z * kerV a b z ≠ 0 := mul_ne_zero hz0 hV0
    refine ⟨fun n => jB a b z n / (z * kerV a b z), ?_, ?_, ?_⟩
    · filter_upwards [h1] with n hn using div_ne_zero hn hc
    · have h3 := h2.const_sub (kerV (a + 1) (b + 1) z)
      rw [sub_zero] at h3
      refine h3.congr' ?_
      filter_upwards [h1] with n hn
      rw [jS]
      field_simp
      ring
    · refine (tendsto_const_nhds (x := z * kerV a b z)).congr' ?_
      filter_upwards [h1] with n hn
      field_simp

end NAKFractions
