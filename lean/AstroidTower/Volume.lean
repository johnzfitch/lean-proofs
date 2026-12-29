/-
"The Astroid Tower", Section 3: the volume of the bodies `∑ |x_i|^r ≤ 1` for every `r > 0`
(Dirichlet's formula), the volume tower (Proposition 3.2) with the ratio of the first rung to the
ball, and the volume recurrence of Remark 3.1.

Mathlib has Dirichlet's formula for `r ≥ 1`, where the body is the ball of a norm. For all `r > 0`
the proof here writes `exp (-∑ |x_i|^r)` as an integral of `e^{-s}` over `s ≥ ∑ |x_i|^r`, exchanges
the integrals and uses that the body scales. The numerators of the ratio come from the recurrence
`R (n + 2) = 3 R n / ((3n + 2)(3n + 4))` instead of the count of factors of `3` in the paper.
-/
import AstroidTower.Envelope
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace AstroidTower

open MeasureTheory Set Real
open scoped Nat ENNReal Pointwise

/-- The body `|x₁|^r + ⋯ + |x_n|^r ≤ 1` in `ℝⁿ`. -/
def lameBody (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) := {x | ∑ i, |x i| ^ r ≤ 1}

/-! ### Dirichlet's formula -/

lemma measurable_rpow_sum (n : ℕ) (r : ℝ) :
    Measurable fun x : Fin n → ℝ => ∑ i, |x i| ^ r := by fun_prop

/-- The body scales: `{∑ |x_i|^r ≤ s}` has volume `s^(n/r)` times that of the unit body. -/
lemma volume_level {n : ℕ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    volume {x : Fin n → ℝ | ∑ i, |x i| ^ r ≤ s} =
      ENNReal.ofReal (s ^ ((n : ℝ) / r)) * volume (lameBody n r) := by
  have ht : 0 < s ^ (1 / r) := Real.rpow_pos_of_pos hs _
  have e : {x : Fin n → ℝ | ∑ i, |x i| ^ r ≤ s} = s ^ (1 / r) • lameBody n r := by
    rw [← preimage_smul_inv₀ ht.ne']
    ext x
    simp only [lameBody, mem_ofPred_eq, mem_preimage, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_inv, abs_of_pos ht]
    have h1 : ∀ i, ((s ^ (1 / r))⁻¹ * |x i|) ^ r = s⁻¹ * |x i| ^ r := fun i => by
      rw [Real.mul_rpow (by positivity) (abs_nonneg _), Real.inv_rpow ht.le,
        ← Real.rpow_mul hs.le, one_div_mul_cancel hr.ne', Real.rpow_one]
    simp only [h1]
    rw [← Finset.mul_sum, inv_mul_le_iff₀ hs, mul_one]
  rw [e, Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
  congr 3; ring

lemma lintegral_exp_neg_level {c : ℝ} :
    ∫⁻ s, (Ici c).indicator (fun s => ENNReal.ofReal (exp (-s))) s = ENNReal.ofReal (exp (-c)) := by
  rw [lintegral_indicator measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi c)
      (ae_of_all _ fun s => (exp_pos _).le), integral_exp_neg_Ioi]

/-- `∫ exp (-∑ |x_i|^r) = Γ(n/r + 1) · vol`. -/
lemma lintegral_exp_neg_sum {n : ℕ} {r : ℝ} (hr : 0 < r) :
    ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (exp (-∑ i, |x i| ^ r)) =
      ENNReal.ofReal (Gamma (n / r + 1)) * volume (lameBody n r) := by
  have hm := measurable_rpow_sum n r
  have hms : MeasurableSet {z : (Fin n → ℝ) × ℝ | ∑ i, |z.1 i| ^ r ≤ z.2} :=
    measurableSet_le (hm.comp measurable_fst) measurable_snd
  have h0 : ∀ x : Fin n → ℝ, 0 ≤ ∑ i, |x i| ^ r := fun x => by positivity
  have hG : (0 : ℝ) < n / r + 1 := by positivity
  calc ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (exp (-∑ i, |x i| ^ r))
      = ∫⁻ x : Fin n → ℝ, ∫⁻ s, (Ici (∑ i, |x i| ^ r)).indicator
          (fun s => ENNReal.ofReal (exp (-s))) s := by simp only [lintegral_exp_neg_level]
    _ = ∫⁻ s, ∫⁻ x : Fin n → ℝ, (Ici (∑ i, |x i| ^ r)).indicator
          (fun s => ENNReal.ofReal (exp (-s))) s := by
        refine lintegral_lintegral_swap ?_
        have : (Function.uncurry fun (x : Fin n → ℝ) (s : ℝ) => (Ici (∑ i, |x i| ^ r)).indicator
            (fun s => ENNReal.ofReal (exp (-s))) s) =
            {z : (Fin n → ℝ) × ℝ | ∑ i, |z.1 i| ^ r ≤ z.2}.indicator
              (fun z => ENNReal.ofReal (exp (-z.2))) := by
          ext ⟨x, s⟩
          simp only [Function.uncurry, indicator, mem_Ici, mem_ofPred_eq]
        rw [this]
        exact ((by fun_prop : Measurable fun z : (Fin n → ℝ) × ℝ =>
          ENNReal.ofReal (exp (-z.2))).indicator hms).aemeasurable
    _ = ∫⁻ s, (Ici (0 : ℝ)).indicator (fun s => ENNReal.ofReal (exp (-s)) *
          volume {x : Fin n → ℝ | ∑ i, |x i| ^ r ≤ s}) s := by
        refine lintegral_congr fun s => ?_
        have e : (fun x : Fin n → ℝ => (Ici (∑ i, |x i| ^ r)).indicator
            (fun s => ENNReal.ofReal (exp (-s))) s) =
            {x : Fin n → ℝ | ∑ i, |x i| ^ r ≤ s}.indicator
              (fun _ => ENNReal.ofReal (exp (-s))) := by
          ext x; simp only [indicator, mem_Ici, mem_ofPred_eq]
        rw [e, lintegral_indicator_const (measurableSet_le hm measurable_const)]
        by_cases hs : 0 ≤ s
        · rw [indicator_of_mem (mem_Ici.2 hs)]
        · rw [indicator_of_notMem (by simpa using hs)]
          have : {x : Fin n → ℝ | ∑ i, |x i| ^ r ≤ s} = ∅ := by
            ext x
            simpa using lt_of_lt_of_le (not_le.1 hs) (h0 x)
          rw [this, measure_empty, mul_zero]
    _ = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (exp (-s) * s ^ ((n / r + 1) - 1)) *
          volume (lameBody n r) := by
        rw [lintegral_indicator measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm]
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        rw [volume_level hr hs, ← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le,
          add_sub_cancel_right]
    _ = ENNReal.ofReal (Gamma (n / r + 1)) * volume (lameBody n r) := by
        rw [lintegral_mul_const _ (by fun_prop), Real.Gamma_eq_integral hG,
          ofReal_integral_eq_lintegral_ofReal (Real.GammaIntegral_convergent hG)]
        exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs =>
          mul_nonneg (exp_pos _).le (Real.rpow_nonneg (le_of_lt hs) _))

/-- Dirichlet's formula for every `r > 0`: the body `∑ |x_i|^r ≤ 1` in `ℝⁿ` has volume
`(2 Γ(1 + 1/r))ⁿ / Γ(1 + n/r)`. -/
theorem volume_lameBody (n : ℕ) {r : ℝ} (hr : 0 < r) :
    volume (lameBody n r) =
      ENNReal.ofReal ((2 * Gamma (1 + 1 / r)) ^ n / Gamma (1 + n / r)) := by
  have hG : (0 : ℝ) < n / r + 1 := by positivity
  have hG1 : 0 < Gamma (1 / r + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h1 : ∫ x : Fin n → ℝ, exp (-∑ i, |x i| ^ r) = (2 * Gamma (1 / r + 1)) ^ n := by
    simp_rw [← Finset.sum_neg_distrib, exp_sum]
    rw [integral_fintype_prod_volume_eq_pow fun x : ℝ => exp (-|x| ^ r),
      integral_comp_abs (f := fun x => exp (-x ^ r)), integral_exp_neg_rpow hr, Fintype.card_fin]
  have hi : Integrable fun x : Fin n → ℝ => exp (-∑ i, |x i| ^ r) := by
    by_contra h
    rw [integral_undef h] at h1
    exact absurd h1 (by positivity)
  have h2 := lintegral_exp_neg_sum (n := n) hr
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun s => (exp_pos _).le), h1] at h2
  rw [add_comm 1 (1 / r), add_comm 1 ((n : ℝ) / r), ENNReal.ofReal_div_of_pos
    (Real.Gamma_pos_of_pos hG), h2, mul_comm, ENNReal.mul_div_cancel_right]
  · exact (ENNReal.ofReal_pos.2 (Real.Gamma_pos_of_pos hG)).ne'
  · exact ENNReal.ofReal_ne_top

/-! ### Proposition 3.2 -/

/-- The volume `V_n^{(k)}` of the body `|x₁|^{p_k} + ⋯ + |x_n|^{p_k} ≤ 1`. -/
noncomputable def V (n k : ℕ) : ℝ := volume.real (lameBody n (p k))

lemma one_div_p' (k n : ℕ) : (n : ℝ) / p k = (2 * k + 1) * n / 2 := by
  rw [p]; field_simp

/-- **Proposition 3.2** (volume tower), as a Lebesgue measure:
`V_n^{(k)} = ((2k+1)!!/2^k)ⁿ · π^(n/2) / Γ((2k+1) n/2 + 1)`. -/
theorem volume_tower (n k : ℕ) :
    volume (lameBody n (p k)) = ENNReal.ofReal (((2 * k + 1)‼ / 2 ^ k : ℝ) ^ n *
      (π ^ ((n : ℝ) / 2) / Gamma ((2 * k + 1) * n / 2 + 1))) := by
  rw [volume_lameBody n (p_pos k), one_div_p, one_div_p', add_comm 1 ((2 * (k : ℝ) + 1) * n / 2)]
  congr 1
  have h1 : (1 : ℝ) + (k + 1 / 2) = k + 1 + 1 / 2 := by ring
  have h2 : (π : ℝ) ^ ((n : ℝ) / 2) = √π ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul pi_pos.le]; congr 1; ring
  have h3 : 2 * (((2 * k + 1)‼ : ℝ) * √π / 2 ^ (k + 1)) = ((2 * k + 1)‼ : ℝ) / 2 ^ k * √π := by
    rw [pow_succ]; field_simp
  rw [h1, Real.Gamma_nat_add_one_add_half, h2, h3, mul_pow, mul_div_assoc]

/-- **Proposition 3.2** (volume tower), as a real number. -/
theorem V_eq (n k : ℕ) : V n k = ((2 * k + 1)‼ / 2 ^ k : ℝ) ^ n *
    (π ^ ((n : ℝ) / 2) / Gamma ((2 * k + 1) * n / 2 + 1)) := by
  have : 0 < Gamma ((2 * k + 1) * n / 2 + 1 : ℝ) := Real.Gamma_pos_of_pos (by positivity)
  rw [V, Measure.real, volume_tower, ENNReal.toReal_ofReal (by positivity)]

/-- At `k = 0` the body is the unit ball, with volume `π^(n/2) / Γ(n/2 + 1)`. -/
theorem V_zero (n : ℕ) : lameBody n (p 0) = {x | ∑ i, x i ^ 2 ≤ 1} ∧
    V n 0 = π ^ ((n : ℝ) / 2) / Gamma (n / 2 + 1) := by
  constructor
  · ext x
    have : ∀ i, |x i| ^ p 0 = x i ^ 2 := fun i => by
      rw [p_values.1, Real.rpow_ofNat, sq_abs]
    simp only [lameBody, mem_ofPred_eq, this]
  · rw [V_eq]; simp

/-- The area enclosed by the astroid, `(k, n) = (1, 2)`, is `3π/8`. -/
theorem V_astroid : V 2 1 = 3 * π / 8 := by
  have h : (3 : ℕ)‼ = 3 := rfl
  have h2 : Gamma ((2 * (1 : ℕ) + 1) * (2 : ℕ) / 2 + 1) = 6 := by
    rw [show ((2 * (1 : ℕ) + 1) * (2 : ℕ) / 2 + 1 : ℝ) = (3 : ℕ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [V_eq, h2]
  norm_num [h]; ring

/-! ### The recurrence of Remark 3.1 -/

/-- `Γ(x + m + 1) = Γ(x + 1) ∏_{j < m} (x + j + 1)`. -/
lemma Gamma_add_nat_prod {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    Gamma (x + m + 1) = Gamma (x + 1) * ∏ j ∈ Finset.range m, (x + j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (by positivity), mul_comm]

/-- **Remark 3.1**, the recurrence in steps of two: `V_{n+2}^{(k)} / V_n^{(k)}` is
`((2k+1)!!/2^k)² π` over a product of `2k + 1` factors. -/
theorem V_recurrence (n k : ℕ) : V (n + 2) k / V n k =
    ((2 * k + 1)‼ / 2 ^ k : ℝ) ^ 2 * π /
      ∏ j ∈ Finset.range (2 * k + 1), (((2 * k + 1) * n / 2 : ℝ) + j + 1) := by
  have hG : 0 < Gamma ((2 * k + 1) * n / 2 + 1 : ℝ) := Real.Gamma_pos_of_pos (by positivity)
  have e : ((2 * k + 1) * ((n + 2 : ℕ) : ℝ) / 2 + 1 : ℝ) =
      (2 * k + 1) * n / 2 + (2 * k + 1 : ℕ) + 1 := by push_cast; ring
  have e2 : (π : ℝ) ^ (((n + 2 : ℕ) : ℝ) / 2) = π ^ ((n : ℝ) / 2) * π := by
    rw [show ((n + 2 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 + 1 by push_cast; ring,
      Real.rpow_add pi_pos, Real.rpow_one]
  have hP : 0 < ∏ j ∈ Finset.range (2 * k + 1), (((2 * k + 1) * n / 2 : ℝ) + j + 1) :=
    Finset.prod_pos fun j _ => by positivity
  have hd : (0 : ℝ) < (2 * k + 1)‼ := by exact_mod_cast Nat.doubleFactorial_pos _
  have hπ : 0 < π ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos pi_pos _
  rw [V_eq, V_eq, e, Gamma_add_nat_prod (by positivity), e2, pow_add]
  field_simp

/-! ### The ratio of the first rung to the ball -/

/-- The rational number `R n = 3ⁿ / ((n+2)(n+4)⋯(3n))`. -/
def ratio (n : ℕ) : ℚ := 3 ^ n / ∏ j ∈ Finset.range n, ((n : ℚ) + 2 * (j + 1))

/-- The denominators, in steps of two: `D (n + 2) = (3n + 2)(3n + 4) D n`. -/
def ratioDen : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => (3 * n + 2) * (3 * n + 4) * ratioDen n

lemma ratioDen_pos : ∀ n, 0 < ratioDen n
  | 0 => one_pos
  | 1 => one_pos
  | n + 2 => Nat.mul_pos (by positivity) (ratioDen_pos n)

lemma ratioDen_coprime : ∀ n, Nat.Coprime 3 (ratioDen n)
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have h : ∀ a, a % 3 ≠ 0 → Nat.Coprime 3 a := fun a ha =>
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 fun hd => ha (Nat.mod_eq_zero_of_dvd hd)
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (h _ (by omega)) (h _ (by omega)))
      (ratioDen_coprime n)

lemma ratio_step (n : ℕ) : ratio (n + 2) = ratio n * 3 / ((3 * n + 2) * (3 * n + 4)) := by
  have h : ∀ m : ℕ, (0 : ℚ) < ∏ j ∈ Finset.range m, ((n : ℚ) + 2 * (j + 1)) := fun m =>
    Finset.prod_pos fun j _ => by positivity
  have e : (∏ j ∈ Finset.range (n + 2), (((n + 2 : ℕ) : ℚ) + 2 * (j + 1))) * (n + 2) =
      (∏ j ∈ Finset.range n, ((n : ℚ) + 2 * (j + 1))) *
        ((3 * n + 2) * (3 * n + 4) * (3 * (n + 2))) := by
    have e1 : ∀ j : ℕ, ((n + 2 : ℕ) : ℚ) + 2 * (j + 1) = n + 2 * (((j + 1 : ℕ) : ℚ) + 1) := by
      intro j; push_cast; ring
    have e2 := Finset.prod_range_succ' (fun j : ℕ => (n : ℚ) + 2 * ((j : ℚ) + 1)) (n + 2)
    simp only [e1]
    have e3 : (n : ℚ) + 2 * (((0 : ℕ) : ℚ) + 1) = n + 2 := by push_cast; ring
    rw [e3] at e2
    rw [← e2, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    push_cast; ring
  have h2 : (0 : ℚ) < n + 2 := by positivity
  have e' : ∏ j ∈ Finset.range (n + 2), (((n + 2 : ℕ) : ℚ) + 2 * (j + 1)) =
      (∏ j ∈ Finset.range n, ((n : ℚ) + 2 * (j + 1))) * ((3 * n + 2) * (3 * n + 4) * 3) := by
    apply mul_right_cancel₀ h2.ne'
    rw [e]; ring
  have := h n
  rw [ratio, ratio, e', pow_add]
  field_simp

lemma ratio_eq : ∀ n, ratio n = ((3 ^ (n / 2) : ℕ) : ℚ) / (ratioDen n : ℕ)
  | 0 => by norm_num [ratio, ratioDen]
  | 1 => by norm_num [ratio, ratioDen]
  | n + 2 => by
    have h : (0 : ℚ) < ratioDen n := by exact_mod_cast ratioDen_pos n
    rw [ratio_step, ratio_eq n, ratioDen, Nat.add_div_right _ two_pos]
    push_cast
    rw [pow_succ]
    field_simp

/-- **Proposition 3.2**, the ratio: `V_n^{(1)} / V_n^{(0)}` is the rational number
`3ⁿ / ((n+2)(n+4)⋯(3n))`. -/
theorem V_ratio (n : ℕ) : V n 1 / V n 0 = ratio n := by
  have hπ : 0 < π ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos pi_pos _
  have hG : 0 < Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hP : 0 < ∏ j ∈ Finset.range n, ((n : ℝ) / 2 + j + 1) :=
    Finset.prod_pos fun j _ => by positivity
  have h3 : (3 : ℕ)‼ = 3 := rfl
  have e : ((2 * (1 : ℕ) + 1) * n / 2 + 1 : ℝ) = (n : ℝ) / 2 + n + 1 := by push_cast; ring
  have e2 : (∏ j ∈ Finset.range n, ((n : ℝ) + 2 * (j + 1))) =
      2 ^ n * ∏ j ∈ Finset.range n, ((n : ℝ) / 2 + j + 1) := by
    conv_rhs => rw [← Finset.card_range n, ← Finset.prod_const, Finset.card_range]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by ring
  rw [(V_zero n).2, V_eq, e, Gamma_add_nat_prod (by positivity), ratio]
  push_cast
  rw [e2]
  norm_num [h3]
  rw [div_pow]
  field_simp

/-- **Proposition 3.2**, the numerators: in lowest terms the ratio has numerator `3^⌊n/2⌋`, for
every `n`. -/
theorem ratio_num (n : ℕ) : (ratio n).num = 3 ^ (n / 2) := by
  rw [ratio_eq]
  have h := Rat.num_div_eq_of_coprime (a := ((3 ^ (n / 2) : ℕ) : ℤ)) (b := (ratioDen n : ℤ))
    (by exact_mod_cast ratioDen_pos n)
    (by simpa using Nat.Coprime.pow_left (n / 2) (ratioDen_coprime n))
  rw [Int.cast_natCast, Int.cast_natCast] at h
  rw [h]; push_cast; rfl

/-- The first values of the ratio, as listed in Proposition 3.2. -/
theorem ratio_values : ratio 1 = 1 ∧ ratio 2 = 3 / 8 ∧ ratio 3 = 3 / 35 ∧ ratio 4 = 9 / 640 ∧
    ratio 5 = 9 / 5005 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · rw [ratio_eq]; norm_num [ratioDen]

end AstroidTower
