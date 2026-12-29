/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", proof of Theorem 3.2: the rate at
which the Gauss fraction converges at `z = 1`.

The paper finds the error `n^{-2 Re δ} = n^{-1/2}`, `δ = c - a - b`, from Stirling's formula and the
sum of the differences `B_n/X_n - B_{n-1}/X_{n-1}`. Here the error is written with the two closed
solutions `F_n`, `H_n` of the recurrence (`KAxis.lean`):
`A_n/B_n - F₁/F₀ = r_n (H₁F₀ - H₀F₁)/(F₀(r_n H₀ - F₀))`, `r_n = F_{n+1}/H_{n+1}`. The quotient `r_n`
is `Γ(δ)` times two Gamma quotients of the form `Γ(a+m)/Γ(a+δ+m) ∼ m^{-δ}`, `m ∼ n/2`. This relation
follows from Euler's limit formula for the Gamma function. So the leading term of the error is found
with its constant.
-/
import NAKFractions.KAxis
import Mathlib.Analysis.Asymptotics.Theta

namespace NAKFractions

open Finset Complex Filter Topology Asymptotics

/-! ### Quotients of Gamma functions -/

/-- `Γ(a+n+1)/(n^a n!) → 1` for `Re a > 0`. -/
lemma tendsto_Gamma_div_factorial {a : ℂ} (ha : 0 < a.re) :
    Tendsto (fun n : ℕ => Gamma (a + (n + 1 : ℕ)) / ((n : ℂ) ^ a * n.factorial)) atTop
      (𝓝 1) := by
  have h0 := Gamma_ne_zero_of_re_pos ha
  have h1 := (tendsto_const_nhds (x := Gamma a)).div (GammaSeq_tendsto_Gamma a) h0
  rw [div_self h0] at h1
  refine h1.congr fun n => ?_
  simp only [Pi.div_apply]
  rw [GammaSeq, Gamma_add_nat ha, div_div_eq_mul_div]
  ring

/-- `Γ(a+m)/Γ(a+d+m) ∼ m^{-d}`. -/
lemma tendsto_Gamma_quotient {a d : ℂ} (ha : 0 < a.re) (hd : 0 < (a + d).re) :
    Tendsto (fun m : ℕ => Gamma (a + m) / Gamma (a + d + m) * (m : ℂ) ^ d) atTop (𝓝 1) := by
  have h1 := (tendsto_Gamma_div_factorial ha).div (tendsto_Gamma_div_factorial hd) one_ne_zero
  have t : Tendsto (fun m : ℕ => ((m : ℂ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have h2 : Tendsto (fun m : ℕ => ((a + d) * (m : ℂ)⁻¹ + 1) / (a * (m : ℂ)⁻¹ + 1)) atTop
      (𝓝 (((a + d) * 0 + 1) / (a * 0 + 1))) :=
    ((t.const_mul _).add_const 1).div ((t.const_mul _).add_const 1) (by simp)
  have h3 := h1.mul h2
  rw [div_one, mul_zero, mul_zero, zero_add, div_one, mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have e1 := Gamma_add_nat_succ ha m
  have e2 := Gamma_add_nat_succ hd m
  have n1 := ne_zero_add ha m
  have n2 := ne_zero_add hd m
  have g2 := Gamma_add_nat_ne_zero hd m
  have hf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have p1 : (m : ℂ) ^ a ≠ 0 := by simp [cpow_eq_zero_iff, hm']
  have p2 : (m : ℂ) ^ d ≠ 0 := by simp [cpow_eq_zero_iff, hm']
  have n3 : a * (m : ℂ)⁻¹ + 1 ≠ 0 := by
    intro h
    apply n1
    have h' : (a * (m : ℂ)⁻¹ + 1) * m = a + m := by field_simp
    rw [← h', h, zero_mul]
  simp only [Pi.div_apply]
  rw [e1, e2, cpow_add _ _ hm']
  field_simp

/-- If `m_n/(n/2) → 1`, then `(n/2)^d/m_n^d → 1`. -/
lemma tendsto_cpow_quotient {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (h : Tendsto (fun n : ℕ => ((n : ℝ) / 2) / m n) atTop (𝓝 1)) (d : ℂ) :
    Tendsto (fun n : ℕ => ((n : ℂ) / 2) ^ d / (m n : ℂ) ^ d) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => ((((n : ℝ) / 2) / m n : ℝ) : ℂ) ^ d) atTop (𝓝 (1 ^ d)) :=
    ((continuousAt_ofReal_cpow_const 1 d (Or.inr one_ne_zero)).tendsto.comp h).trans
      (by simp)
  rw [one_cpow] at h1
  refine h1.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0] with n hn
  have h2 : (0 : ℝ) < m n := by exact_mod_cast hn
  rw [div_eq_mul_inv, ofReal_mul, mul_cpow_ofReal_nonneg (by positivity) (by positivity),
    ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg h2.le]; exact Real.pi_pos.ne),
    div_eq_mul_inv]
  push_cast
  rfl

lemma tendsto_half_div (j : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) / 2) / ((n + j) / 2 : ℕ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (((n + j) / 2 : ℕ) : ℝ) / ((n : ℝ) / 2)) atTop (𝓝 1) := by
    have t : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    have l : Tendsto (fun n : ℕ => 1 - 1 * (n : ℝ)⁻¹) atTop (𝓝 (1 - 1 * 0)) :=
      (t.const_mul _).const_sub _
    have u : Tendsto (fun n : ℕ => 1 + j * (n : ℝ)⁻¹) atTop (𝓝 (1 + j * 0)) :=
      (t.const_mul _).const_add _
    rw [mul_zero, sub_zero] at l
    rw [mul_zero, add_zero] at u
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l u ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h2 : n ≤ 2 * ((n + j) / 2) + 1 := by omega
      have h3 : (n : ℝ) ≤ 2 * ((n + j) / 2 : ℕ) + 1 := by exact_mod_cast h2
      rw [le_div_iff₀ (by positivity)]
      field_simp
      linarith
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h2 : 2 * ((n + j) / 2) ≤ n + j := by omega
      have h3 : 2 * (((n + j) / 2 : ℕ) : ℝ) ≤ n + j := by exact_mod_cast h2
      rw [div_le_iff₀ (by positivity)]
      field_simp
      linarith
  have h2 := h1.inv₀ one_ne_zero
  rw [inv_one] at h2
  exact h2.congr fun n => inv_div _ _

/-! ### The error of the convergents -/

/-- The error of the convergents, in the situation of `tendsto_of_minimal`:
`A_n/B_n - F₁/F₀ = r_n (H₁F₀ - H₀F₁)/(F₀ (r_n H₀ - F₀))` with `r_n = F_{n+1}/H_{n+1}`. -/
theorem approx_error {α F H : ℕ → ℂ} (hF : ∀ n, F n = F (n + 1) - α (n + 1) * F (n + 2))
    (hH : ∀ n, H n = H (n + 1) - α (n + 1) * H (n + 2)) (hα : ∀ n, α (n + 1) ≠ 0)
    (hH0 : ∀ n, H n ≠ 0) (hF0 : F 0 ≠ 0) (n : ℕ)
    (hn : F (n + 1) / H (n + 1) * H 0 - F 0 ≠ 0)
    (hB : den (fun _ => 1) (fun n => -α (n + 1)) n ≠ 0) :
    num (fun _ => 1) (fun n => -α (n + 1)) n / den (fun _ => 1) (fun n => -α (n + 1)) n -
      F 1 / F 0 = F (n + 1) / H (n + 1) * (H 1 * F 0 - H 0 * F 1) /
        (F 0 * (F (n + 1) / H (n + 1) * H 0 - F 0)) := by
  set A := num (fun _ => (1 : ℂ)) (fun n => -α (n + 1))
  set B := den (fun _ => (1 : ℂ)) (fun n => -α (n + 1))
  set Q : ℕ → ℂ := fun n => ∏ i ∈ range n, α (i + 1) with hQ
  have hQ0 : ∀ n, Q n ≠ 0 := fun n => prod_ne_zero_iff.2 fun i _ => hα i
  have key : ∀ Z : ℕ → ℂ, (∀ n, Z n = Z (n + 1) - α (n + 1) * Z (n + 2)) →
      ∀ n, Q n * Z (n + 1) = Z 1 * B n - Z 0 * A n := by
    intro Z hZ n
    induction n using Nat.twoStepInduction with
    | zero => simp [Q, A, B]
    | one =>
      have := hZ 0
      simp only [Q, A, B, prod_range_one, zero_add, num_one, den_one] at this ⊢
      linear_combination this
    | more n h1 h2 =>
      have e1 : A (n + 2) = A (n + 1) - α (n + 1) * A n := by
        simp only [A]; rw [num_add_two]; ring
      have e2 : B (n + 2) = B (n + 1) - α (n + 1) * B n := by
        simp only [B]; rw [den_add_two]; ring
      have e3 : Q (n + 1) = Q n * α (n + 1) := prod_range_succ _ _
      have e4 : Q (n + 2) = Q (n + 1) * α (n + 2) := prod_range_succ _ _
      have e6 : Q (n + 2) * Z (n + 2 + 1) = Q (n + 1) * Z (n + 2) - Q (n + 1) * Z (n + 1) := by
        rw [e4]
        linear_combination Q (n + 1) * hZ (n + 1)
      rw [e1, e2, e6, h2, e3]
      linear_combination (-α (n + 1)) * h1
  have kF := key F hF n
  have kH := key H hH n
  set r := F (n + 1) / H (n + 1) with hr
  have hFr : F (n + 1) = r * H (n + 1) := (div_mul_cancel₀ _ (hH0 _)).symm
  rw [hFr] at kF
  rw [div_sub_div _ _ hB hF0, div_eq_div_iff (mul_ne_zero hB hF0) (mul_ne_zero hF0 hn)]
  linear_combination (-(F 0 * F 0)) * kF + r * F 0 * F 0 * kH

section Gauss

variable {a b c : ℂ}

/-- The constant of the leading term of the error, `-cδ Γ(c-a) Γ(c-b)/((c-a) Γ(a) Γ(b+1))` with
`δ = c - a - b`. -/
noncomputable def gaussRate (a b c : ℂ) : ℂ :=
  -(c * (c - a - b) * Gamma (c - a) * Gamma (c - b) / ((c - a) * Gamma a * Gamma (b + 1)))

lemma gaussRate_ne_zero (ha : 0 < a.re) (hb : 0 < b.re) (hc : a.re + b.re < c.re) :
    gaussRate a b c ≠ 0 := by
  have hcb : 0 < (c - b).re := by rw [sub_re]; linarith
  have hca : 0 < (c - a).re := by rw [sub_re]; linarith
  have hd : 0 < (c - a - b).re := by rw [sub_re, sub_re]; linarith
  have hc0 : 0 < c.re := by linarith
  have h : ∀ {w : ℂ}, 0 < w.re → w ≠ 0 := fun hw h => by simp [h] at hw
  refine neg_ne_zero.2 (div_ne_zero ?_ ?_)
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (h hc0) (h hd)) (Gamma_ne_zero_of_re_pos hca))
      (Gamma_ne_zero_of_re_pos hcb)
  · exact mul_ne_zero (mul_ne_zero (h hca) (Gamma_ne_zero_of_re_pos ha))
      (Gamma_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith))

/-- `F_n/H_n ∼ Γ(δ) (n/2)^{-2δ}`. -/
lemma tendsto_gauss_quotient (ha : 0 < a.re) (hb : 0 < b.re) (hc : a.re + b.re < c.re) :
    Tendsto (fun n : ℕ => gaussF a b c (n + 1) / gaussH a b c (n + 1) *
      ((n : ℂ) / 2) ^ (2 * (c - a - b))) atTop (𝓝 (Gamma (c - a - b))) := by
  have hcb : 0 < (a + (c - a - b)).re := by simp only [add_re, sub_re]; linarith
  have hca : 0 < (b + (c - a - b)).re := by simp only [add_re, sub_re]; linarith
  have hc0 : 0 < c.re := by linarith
  have t : ∀ j, Tendsto (fun n : ℕ => (n + j) / 2) atTop atTop := fun j =>
    (Nat.tendsto_div_const_atTop two_ne_zero).comp (tendsto_add_atTop_nat j)
  have h1 := (tendsto_Gamma_quotient ha hcb).comp (t 1)
  have h2 := (tendsto_Gamma_quotient hb hca).comp (t 2)
  have h3 := tendsto_cpow_quotient (t 1) (tendsto_half_div 1) (c - a - b)
  have h4 := tendsto_cpow_quotient (t 2) (tendsto_half_div 2) (c - a - b)
  have h5 := ((h1.mul h2).mul (h3.mul h4)).const_mul (Gamma (c - a - b))
  rw [mul_one, mul_one, mul_one] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n1 := Gamma_add_nat_ne_zero hc0 (n + 1)
  have hn0 : (n : ℂ) / 2 ≠ 0 := div_ne_zero (by exact_mod_cast hn.ne') two_ne_zero
  have m1 : (((n + 1) / 2 : ℕ) : ℂ) ≠ 0 := by
    have : 0 < (n + 1) / 2 := by omega
    exact_mod_cast this.ne'
  have m2 : (((n + 2) / 2 : ℕ) : ℂ) ≠ 0 := by
    have : 0 < (n + 2) / 2 := by omega
    exact_mod_cast this.ne'
  have p1 : (((n + 1) / 2 : ℕ) : ℂ) ^ (c - a - b) ≠ 0 := fun h =>
    m1 (cpow_eq_zero_iff _ _ |>.1 h).1
  have p2 : (((n + 2) / 2 : ℕ) : ℂ) ^ (c - a - b) ≠ 0 := fun h =>
    m2 (cpow_eq_zero_iff _ _ |>.1 h).1
  have g1 := Gamma_add_nat_ne_zero hcb ((n + 1) / 2)
  have g2 := Gamma_add_nat_ne_zero hca ((n + 2) / 2)
  have g3 := Gamma_add_nat_ne_zero ha ((n + 1) / 2)
  have g4 := Gamma_add_nat_ne_zero hb ((n + 2) / 2)
  simp only [Function.comp, gaussF, gaussH]
  rw [show n + 1 + 1 = n + 2 by ring, two_mul (c - a - b), cpow_add _ _ hn0,
    show c - b = a + (c - a - b) by ring]
  have e : c - a = b + (c - a - b) := by ring
  generalize c - a - b = d at *
  rw [e]
  field_simp

/-- **The rate for Gauss's fraction at `z = 1`**: for `Re a > 0`, `Re b > 0` and
`δ = c - a - b`, `Re δ > 0`,
`(A_n/B_n - c/(c-a)) (n/2)^{2δ} → -cδ Γ(c-a) Γ(c-b)/((c-a) Γ(a) Γ(b+1))`, and this constant is not
zero (`gaussRate_ne_zero`). The value `c/(c-a)` is the ratio in (13), by `gauss_ratio`. -/
theorem gauss_fraction_rate (ha : 0 < a.re) (hb : 0 < b.re) (hc : a.re + b.re < c.re) :
    Tendsto (fun n : ℕ => (num (fun _ => 1) (fun n => -gaussCoeff a b c (n + 1)) n /
      den (fun _ => 1) (fun n => -gaussCoeff a b c (n + 1)) n - c / (c - a)) *
        ((n : ℂ) / 2) ^ (2 * (c - a - b))) atTop (𝓝 (gaussRate a b c)) := by
  have hcb : 0 < (c - b).re := by rw [sub_re]; linarith
  have hca : 0 < (c - a).re := by rw [sub_re]; linarith
  have hd : 0 < (c - a - b).re := by rw [sub_re, sub_re]; linarith
  have hc0 : 0 < c.re := by linarith
  have h0 : ∀ {w : ℂ}, 0 < w.re → w ≠ 0 := fun hw h => by simp [h] at hw
  set F := gaussF a b c with hF
  set H := gaussH a b c with hH
  have hH0 : ∀ n, H n ≠ 0 := fun n => div_ne_zero (Gamma_add_nat_ne_zero hc0 n)
    (mul_ne_zero (Gamma_add_nat_ne_zero ha _) (Gamma_add_nat_ne_zero hb _))
  have hF0 : F 0 ≠ 0 := div_ne_zero
    (mul_ne_zero (Gamma_add_nat_ne_zero hc0 0) (Gamma_ne_zero_of_re_pos hd))
    (mul_ne_zero (Gamma_add_nat_ne_zero hca _) (Gamma_add_nat_ne_zero hcb _))
  have hr : Tendsto (fun n => F (n + 1) / H (n + 1)) atTop (𝓝 0) :=
    (tendsto_gaussF_div_gaussH ha hb hc).comp (tendsto_add_atTop_nat 1)
  have l1 : Tendsto (fun n => F (n + 1) / H (n + 1) * H 0 - F 0) atTop (𝓝 (0 * H 0 - F 0)) :=
    (hr.mul_const _).sub_const _
  have hne : 0 * H 0 - F 0 ≠ 0 := by simpa using hF0
  have e0 : F 1 / F 0 = c / (c - a) := by
    have e1 := gaussF_even a b c 0
    have e2 := gaussF_odd a b c 0
    simp only [mul_zero, Nat.cast_zero, add_zero, zero_add, Nat.cast_one] at e1 e2
    have g1 := Gamma_ne_zero_of_re_pos hc0
    have g2 := Gamma_ne_zero_of_re_pos hd
    have g3 := Gamma_ne_zero_of_re_pos hca
    have g4 := Gamma_ne_zero_of_re_pos hcb
    have g5 := h0 hca
    rw [hF, e1, e2, Gamma_add_one _ (h0 hc0), Gamma_add_one _ (h0 hca)]
    field_simp
  have key := (tendsto_gauss_quotient ha hb hc).mul
    ((tendsto_const_nhds (x := H 1 * F 0 - H 0 * F 1)).div (l1.const_mul (F 0))
      (mul_ne_zero hF0 hne))
  have ev : ∀ᶠ n in atTop, F (n + 1) / H (n + 1) * H 0 - F 0 ≠ 0 := l1.eventually_ne hne
  have hval : Gamma (c - a - b) * ((H 1 * F 0 - H 0 * F 1) / (F 0 * (0 * H 0 - F 0))) =
      gaussRate a b c := by
    have e1 := gaussF_even a b c 0
    have e2 := gaussF_odd a b c 0
    have e3 := gaussH_even a b c 0
    have e4 := gaussH_odd a b c 0
    simp only [mul_zero, Nat.cast_zero, add_zero, zero_add, Nat.cast_one] at e1 e2 e3 e4
    have g1 := Gamma_ne_zero_of_re_pos hc0
    have g2 := Gamma_ne_zero_of_re_pos hd
    have g3 := Gamma_ne_zero_of_re_pos hca
    have g4 := Gamma_ne_zero_of_re_pos hcb
    have g5 := h0 hca
    have g6 := Gamma_ne_zero_of_re_pos ha
    have g7 := Gamma_ne_zero_of_re_pos hb
    have g8 := h0 hb
    rw [hF, hH, gaussRate, e1, e2, e3, e4, Gamma_add_one _ (h0 hc0), Gamma_add_one _ (h0 hca),
      Gamma_add_one _ (h0 hb)]
    field_simp
    ring
  rw [hval] at key
  refine key.congr' ?_
  filter_upwards [ev, (gauss_fraction ha hb hc).1] with n hn hB
  have := approx_error (gaussF_rec ha hb hc) (gaussH_rec ha hb hc) (gaussCoeff_ne_zero ha hb hc)
    hH0 hF0 n hn hB
  simp only [Pi.div_apply]
  rw [← e0, this]
  ring

/-- The error of Gauss's fraction at `z = 1` is of the exact order `n^{-2 Re δ}` with
`δ = c - a - b`. -/
theorem gauss_fraction_theta (ha : 0 < a.re) (hb : 0 < b.re) (hc : a.re + b.re < c.re) :
    (fun n : ℕ => ‖num (fun _ => 1) (fun n => -gaussCoeff a b c (n + 1)) n /
      den (fun _ => 1) (fun n => -gaussCoeff a b c (n + 1)) n - c / (c - a)‖) =Θ[atTop]
        fun n : ℕ => (n : ℝ) ^ (-(2 * (c - a - b).re)) := by
  rw [isTheta_norm_left]
  have h1 := ((isEquivalent_const_iff_tendsto (gaussRate_ne_zero ha hb hc)).2
    (gauss_fraction_rate ha hb hc)).isTheta.trans
      (isTheta_const_const (gaussRate_ne_zero ha hb hc) (one_ne_zero (α := ℝ)))
  have h2 : (fun n : ℕ => (((n : ℂ) / 2) ^ (2 * (c - a - b)))⁻¹) =Θ[atTop]
      fun n : ℕ => (n : ℝ) ^ (-(2 * (c - a - b).re)) := by
    have h3 : (0 : ℝ) < (1 / 2) ^ (-(2 * (c - a - b).re)) := by positivity
    refine IsTheta.trans ?_ (isTheta_const_mul_left h3.ne' |>.2 isTheta_rfl)
    rw [← isTheta_norm_left]
    refine EventuallyEq.trans_isTheta ?_ isTheta_rfl
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h4 : ((n : ℂ) / 2) = ((1 / 2 * n : ℝ) : ℂ) := by push_cast; ring
    rw [norm_inv, h4, norm_cpow_eq_rpow_re_of_pos (by positivity), ← Real.mul_rpow (by positivity)
      hn'.le, Real.rpow_neg (by positivity)]
    simp
  refine EventuallyEq.trans_isTheta ?_ ((h1.mul h2).trans (by simpa using isTheta_rfl))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℂ) / 2 ≠ 0 := div_ne_zero (by exact_mod_cast hn.ne') two_ne_zero
  have h5 : ((n : ℂ) / 2) ^ (2 * (c - a - b)) ≠ 0 := fun h => hn0 (cpow_eq_zero_iff _ _ |>.1 h).1
  rw [mul_inv_cancel_right₀ h5]

end Gauss

/-! ### Theorem 3.2 -/

/-- **Theorem 3.2**, the rate in the proof, with the constant: for real `ξ` the error
`A_n/B_n - (7/4 + iξ)` times `(n/2)^{1/2+2iξ}` tends to
`-(7/4+iξ)(1/4+iξ) Γ(1+2iξ)/(Γ(3/4+iξ) Γ(7/4-iξ))`, which is not zero. -/
theorem K_fraction_error (ξ : ℝ) :
    -((7 / 4 + I * ξ) * (1 / 4 + I * ξ) * Gamma (1 + 2 * I * ξ) /
        (Gamma (3 / 4 + I * ξ) * Gamma (7 / 4 - I * ξ))) ≠ 0 ∧
      Tendsto (fun n : ℕ => (num (fun _ => 1) (fun n => -gammaK ξ (n + 1)) n /
        den (fun _ => 1) (fun n => -gammaK ξ (n + 1)) n - (7 / 4 + I * ξ)) *
          ((n : ℂ) / 2) ^ (1 / 2 + 2 * I * ξ)) atTop
        (𝓝 (-((7 / 4 + I * ξ) * (1 / 4 + I * ξ) * Gamma (1 + 2 * I * ξ) /
          (Gamma (3 / 4 + I * ξ) * Gamma (7 / 4 - I * ξ))))) := by
  have ha : 0 < (3 / 4 + I * ξ : ℂ).re := by simp
  have hb : 0 < (3 / 4 - I * ξ : ℂ).re := by simp
  have hc : (3 / 4 + I * ξ : ℂ).re + (3 / 4 - I * ξ : ℂ).re < (7 / 4 + I * ξ : ℂ).re := by
    simp; norm_num
  have e : gaussRate (3 / 4 + I * ξ) (3 / 4 - I * ξ) (7 / 4 + I * ξ) =
      -((7 / 4 + I * ξ) * (1 / 4 + I * ξ) * Gamma (1 + 2 * I * ξ) /
        (Gamma (3 / 4 + I * ξ) * Gamma (7 / 4 - I * ξ))) := by
    rw [gaussRate, show (7 / 4 + I * ξ - (3 / 4 + I * ξ) : ℂ) = 1 by ring, Gamma_one, one_mul,
      mul_one, show (1 - (3 / 4 - I * ξ) : ℂ) = 1 / 4 + I * ξ by ring,
      show (7 / 4 + I * ξ - (3 / 4 - I * ξ) : ℂ) = 1 + 2 * I * ξ by ring,
      show (3 / 4 - I * ξ + 1 : ℂ) = 7 / 4 - I * ξ by ring]
  have h := gauss_fraction_rate ha hb hc
  rw [e, show (7 / 4 + I * ξ - (3 / 4 + I * ξ) : ℂ) = 1 by ring, div_one,
    show (2 * (1 - (3 / 4 - I * ξ)) : ℂ) = 1 / 2 + 2 * I * ξ by ring] at h
  exact ⟨e ▸ gaussRate_ne_zero ha hb hc, h⟩

/-- **Theorem 3.2**, the rate in the proof: for real `ξ` the error `|A_n/B_n - (7/4 + iξ)|` is of
the exact order `n^{-1/2}`. -/
theorem K_fraction_rate (ξ : ℝ) :
    (fun n : ℕ => ‖num (fun _ => 1) (fun n => -gammaK ξ (n + 1)) n /
      den (fun _ => 1) (fun n => -gammaK ξ (n + 1)) n - (7 / 4 + I * ξ)‖) =Θ[atTop]
        fun n : ℕ => (n : ℝ) ^ (-(1 / 2) : ℝ) := by
  have ha : 0 < (3 / 4 + I * ξ : ℂ).re := by simp
  have hb : 0 < (3 / 4 - I * ξ : ℂ).re := by simp
  have hc : (3 / 4 + I * ξ : ℂ).re + (3 / 4 - I * ξ : ℂ).re < (7 / 4 + I * ξ : ℂ).re := by
    simp; norm_num
  have h := gauss_fraction_theta ha hb hc
  rw [show (7 / 4 + I * ξ - (3 / 4 + I * ξ) : ℂ) = 1 by ring, div_one,
    show 2 * (1 - (3 / 4 - I * ξ) : ℂ).re = 1 / 2 by simp; norm_num] at h
  exact h

end NAKFractions
