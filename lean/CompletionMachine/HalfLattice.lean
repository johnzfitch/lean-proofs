/-
"Ramanujan's Completion Machine", Section 11, the half-lattice face: the half-lattice projector
`P_χ(τ) = ∑_{n ≥ 1} χ(n) q^{n²}`, the unary theta series `Θ_χ(τ) = ∑_{n ∈ ℤ} n χ(n) q^{n²}`, and
Lemma 11.1, which writes the first as an Eichler integral of the second.

`χ` is any odd bounded function on `ℤ`. Odd Dirichlet characters are the case of the paper; neither
the primitivity of `χ` nor its multiplicativity is used. The proof is the one of the paper: the
series is integrated term by term along the vertical ray.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.DirichletCharacter.Bounds

namespace CompletionMachine

open Complex MeasureTheory Set

/-- `q^{n²} = e^{2πi n² τ}`. -/
noncomputable def qSq (n : ℤ) (τ : ℂ) : ℂ := cexp (2 * Real.pi * I * (n : ℂ) ^ 2 * τ)

/-- The half-lattice projector `P_χ(τ) = ∑_{n ≥ 1} χ(n) q^{n²}`. -/
noncomputable def halfLattice (χ : ℤ → ℂ) (τ : ℂ) : ℂ := ∑' n : ℕ, χ (n + 1) * qSq (n + 1) τ

/-- The unary theta series `Θ_χ(τ) = ∑_{n ∈ ℤ} n χ(n) q^{n²}`. -/
noncomputable def unaryTheta (χ : ℤ → ℂ) (τ : ℂ) : ℂ := ∑' n : ℤ, n * χ n * qSq n τ

lemma norm_qSq (n : ℤ) (τ : ℂ) : ‖qSq n τ‖ = Real.exp (-(2 * Real.pi * (n : ℝ) ^ 2 * τ.im)) := by
  rw [qSq, Complex.norm_exp]
  congr 1
  rw [show 2 * (Real.pi : ℂ) * I * (n : ℂ) ^ 2 * τ =
    ((2 * Real.pi * (n : ℝ) ^ 2 : ℝ) : ℂ) * (I * τ) by push_cast; ring, re_ofReal_mul]
  simp

lemma qSq_neg (n : ℤ) (τ : ℂ) : qSq (-n) τ = qSq n τ := by
  rw [qSq, qSq, Int.cast_neg, neg_sq]

/-- On the vertical ray above `τ`: `q^{n²}` at `τ + it` is `e^{-2πn²t}` times its value at `τ`. -/
lemma qSq_ray (n : ℤ) (τ : ℂ) (t : ℝ) :
    qSq n (τ + t * I) = qSq n τ * (Real.exp (-(2 * Real.pi * (n : ℝ) ^ 2 * t)) : ℝ) := by
  rw [qSq, qSq, ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination 2 * (Real.pi : ℂ) * (n : ℂ) ^ 2 * t * I_mul_I

lemma summable_succ_mul_exp {y : ℝ} (hy : 0 < y) :
    Summable fun n : ℕ => ((n : ℝ) + 1) * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) ^ 2 * y)) := by
  have hr : 0 < 2 * Real.pi * y := by positivity
  have h := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul 1 hr)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h
  rw [pow_one]
  push_cast
  gcongr
  have h1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith

section

variable {χ : ℤ → ℂ} {C : ℝ}

lemma norm_theta_term_le (hχ : ∀ n, ‖χ n‖ ≤ C) (n : ℕ) (τ : ℂ) :
    ‖((n + 1 : ℤ) : ℂ) * χ (n + 1) * qSq (n + 1) τ‖ ≤
      C * (((n : ℝ) + 1) * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) ^ 2 * τ.im))) := by
  have h : ‖((n + 1 : ℤ) : ℂ)‖ = (n : ℝ) + 1 := by
    rw [Complex.norm_intCast]; push_cast; exact abs_of_nonneg (by positivity)
  rw [norm_mul, norm_mul, norm_qSq, h]
  push_cast
  calc _ = ‖χ (n + 1)‖ * (((n : ℝ) + 1) *
        Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) ^ 2 * τ.im))) := by ring
    _ ≤ _ := by gcongr; exact hχ _

lemma summable_theta_term (hχ : ∀ n, ‖χ n‖ ≤ C) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℕ => ((n + 1 : ℤ) : ℂ) * χ (n + 1) * qSq (n + 1) τ :=
  Summable.of_norm_bounded ((summable_succ_mul_exp hτ).mul_left C)
    fun n => norm_theta_term_le hχ n τ

/-- The terms of `P_χ` are absolutely summable on the upper half-plane. -/
lemma summable_halfLattice (hχ : ∀ n, ‖χ n‖ ≤ C) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℕ => ‖χ (n + 1) * qSq (n + 1) τ‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_succ_mul_exp hτ).mul_left C)
  refine le_trans ?_ (norm_theta_term_le hχ n τ)
  rw [mul_assoc, norm_mul ((n + 1 : ℤ) : ℂ)]
  refine le_mul_of_one_le_left (norm_nonneg _) ?_
  rw [Complex.norm_intCast]; push_cast
  rw [abs_of_nonneg (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- For odd `χ` the terms of `n` and `-n` agree, so `Θ_χ(τ) = 2 ∑_{n ≥ 1} n χ(n) q^{n²}`. -/
theorem unaryTheta_eq (hodd : ∀ n, χ (-n) = -χ n) (hχ : ∀ n, ‖χ n‖ ≤ C) {τ : ℂ} (hτ : 0 < τ.im) :
    unaryTheta χ τ = 2 * ∑' n : ℕ, ((n + 1 : ℤ) : ℂ) * χ (n + 1) * qSq (n + 1) τ := by
  have h1 := summable_theta_term hχ hτ
  have h2 : ∀ n : ℕ, ((-(n + 1) : ℤ) : ℂ) * χ (-(n + 1)) * qSq (-(n + 1)) τ =
      ((n + 1 : ℤ) : ℂ) * χ (n + 1) * qSq (n + 1) τ := fun n => by
    rw [hodd, qSq_neg, Int.cast_neg]; ring
  rw [unaryTheta, tsum_of_add_one_of_neg_add_one (f := fun n : ℤ => (n : ℂ) * χ n * qSq n τ) h1
    ((summable_congr h2).2 h1), tsum_congr h2]
  simp only [Int.cast_zero, zero_mul, add_zero]
  ring

lemma gauss_ray (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2) : ℝ) *
      Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) ^ 2 * t)) = (√2 * ((n : ℝ) + 1))⁻¹ := by
  have hr : 0 < 2 * Real.pi * ((n : ℝ) + 1) ^ 2 := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (by norm_num) hr
  rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, Real.Gamma_one_half_eq,
    ← Real.sqrt_eq_rpow] at h
  rw [h, ← Real.sqrt_mul (by positivity), show 1 / (2 * Real.pi * ((n : ℝ) + 1) ^ 2) * Real.pi =
    ((2 : ℝ) * ((n : ℝ) + 1) ^ 2)⁻¹ by field_simp, Real.sqrt_inv, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by positivity)]

lemma integrableOn_gauss_ray (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ (-(1 / 2) : ℝ) *
      Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) ^ 2 * t))) (Ioi 0) :=
  .of_integral_ne_zero (by rw [gauss_ray]; positivity)

lemma I_cpow_sq : (I ^ (-(1 / 2) : ℂ)) * (I ^ (-(1 / 2) : ℂ)) * I = 1 := by
  rw [← cpow_add _ _ I_ne_zero, show (-(1 / 2) + -(1 / 2) : ℂ) = -1 by ring, cpow_neg_one,
    inv_mul_cancel₀ I_ne_zero]

/-- **Lemma 11.1** (Half-lattice projector as Eichler integral). For `τ` in the upper half-plane,
`P_χ(τ) = (i^{-1/2} / √2) ∫_τ^{i∞} Θ_χ(z) (z - τ)^{-1/2} dz`
along the vertical ray `z = τ + it`, on the principal branch. Here `χ` is an odd bounded function on
`ℤ`. -/
theorem halfLattice_eq_eichler (hodd : ∀ n, χ (-n) = -χ n) (hχ : ∀ n, ‖χ n‖ ≤ C) {τ : ℂ}
    (hτ : 0 < τ.im) :
    halfLattice χ τ = I ^ (-(1 / 2) : ℂ) / (√2 : ℝ) *
      ∫ t in Ioi (0 : ℝ), unaryTheta χ (τ + t * I) * (t * I) ^ (-(1 / 2) : ℂ) * I := by
  set c : ℕ → ℂ := fun n => ((n + 1 : ℤ) : ℂ) * χ (n + 1) * qSq (n + 1) τ with hc
  set g : ℕ → ℝ → ℝ := fun n t => t ^ (-(1 / 2) : ℝ) *
      Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) ^ 2 * t)) with hg
  have hint : ∀ n, Integrable (fun t => c n * (g n t : ℂ)) (volume.restrict (Ioi 0)) :=
    fun n => ((integrableOn_gauss_ray n).ofReal (𝕜 := ℂ)).const_mul (c n)
  have hnorm : ∀ n, ∫ t in Ioi (0 : ℝ), ‖c n * (g n t : ℂ)‖ =
      ‖χ (n + 1) * qSq (n + 1) τ‖ * (√2)⁻¹ := fun n => by
    have h1 : ∀ t ∈ Ioi (0 : ℝ), ‖c n * (g n t : ℂ)‖ = ‖c n‖ * g n t := fun t ht => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg]
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_nonneg _)
    rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul, gauss_ray, hc]
    have h2 : ‖((n + 1 : ℤ) : ℂ)‖ = (n : ℝ) + 1 := by
      rw [Complex.norm_intCast]; push_cast; exact abs_of_nonneg (by positivity)
    have h3 : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [mul_assoc, norm_mul ((n + 1 : ℤ) : ℂ), h2]
    field_simp
  have hsum := integral_tsum_of_summable_integral_norm hint
    ((summable_congr hnorm).2 ((summable_halfLattice hχ hτ).mul_right _))
  have hterm : ∀ n, ∫ t in Ioi (0 : ℝ), c n * (g n t : ℂ) =
      χ (n + 1) * qSq (n + 1) τ * ((√2 : ℝ) : ℂ)⁻¹ := fun n => by
    have h1 : ∫ t in Ioi (0 : ℝ), (g n t : ℂ) = (((√2 * ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) := by
      rw [← gauss_ray]; exact integral_ofReal
    rw [integral_const_mul, h1, hc]
    have h3 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    push_cast
    field_simp
  have hcongr : ∀ t ∈ Ioi (0 : ℝ), unaryTheta χ (τ + t * I) * (t * I) ^ (-(1 / 2) : ℂ) * I =
      2 * (I ^ (-(1 / 2) : ℂ) * I) * ∑' n, c n * (g n t : ℂ) := fun t ht => by
    have ht0 : (0 : ℝ) < t := ht
    have h1 : 0 < (τ + t * I).im := by
      rw [add_im, mul_I_im, ofReal_re]; positivity
    have h2 : ((t : ℂ) * I) ^ (-(1 / 2) : ℂ) =
        ((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * I ^ (-(1 / 2) : ℂ) := by
      rw [ofReal_cpow ht0.le,
        cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 ht0.ne') I_ne_zero),
        log_ofReal_mul ht0 I_ne_zero, ofReal_log ht0.le, add_mul, Complex.exp_add,
        ← cpow_def_of_ne_zero (ofReal_ne_zero.2 ht0.ne'), ← cpow_def_of_ne_zero I_ne_zero]
      push_cast; rfl
    have h3 : ∀ n : ℕ, c n * (g n t : ℂ) = ((n + 1 : ℤ) : ℂ) * χ (n + 1) * qSq (n + 1) (τ + t * I) *
        ((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := fun n => by
      rw [qSq_ray, hc, hg]; push_cast; ring
    rw [unaryTheta_eq hodd hχ h1, h2, tsum_congr h3, tsum_mul_right]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, ← hsum,
    tsum_congr hterm, tsum_mul_right, halfLattice]
  have h2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h3 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  field_simp
  linear_combination (∑' n : ℕ, χ (n + 1) * qSq (n + 1) τ) * h2 -
    2 * (∑' n : ℕ, χ (n + 1) * qSq (n + 1) τ) * I_cpow_sq

/-- The half-lattice projector is invariant under `τ ↦ τ + b`, `b ∈ ℤ`. This is the case `c = 0` of
the transformation law. -/
theorem halfLattice_add_int (χ : ℤ → ℂ) (τ : ℂ) (b : ℤ) :
    halfLattice χ (τ + b) = halfLattice χ τ := by
  refine tsum_congr fun n => congrArg _ ?_
  rw [qSq, qSq, mul_add, Complex.exp_add]
  have h : cexp (2 * Real.pi * I * ((n + 1 : ℤ) : ℂ) ^ 2 * b) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨(n + 1) ^ 2 * b, by push_cast; ring⟩
  rw [h, mul_one]

end

/-- **Lemma 11.1** for an odd Dirichlet character `χ` modulo `f`. -/
theorem dirichlet_halfLattice_eq_eichler {f : ℕ} (χ : DirichletCharacter ℂ f) (hodd : χ.Odd) {τ : ℂ}
    (hτ : 0 < τ.im) :
    halfLattice (fun n => χ n) τ = I ^ (-(1 / 2) : ℂ) / (√2 : ℝ) *
      ∫ t in Ioi (0 : ℝ), unaryTheta (fun n => χ n) (τ + t * I) * (t * I) ^ (-(1 / 2) : ℂ) * I := by
  refine halfLattice_eq_eichler (C := 1) (fun n => ?_) (fun n => χ.norm_le_one _) hτ
  rw [Int.cast_neg, ← neg_one_mul, map_mul, hodd, neg_one_mul]

end CompletionMachine
