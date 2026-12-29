/-
Approximation by polynomials of a function that is analytic in an ellipse around `[-1, 1]`.

If `F` is analytic on the ellipse with foci `±1` and sum of the half-axes `ρ > 1`, and `|F| ≤ M` on
its boundary, the partial sum of the Chebyshev series of degree below `n` differs from `F` on
`[-1, 1]` by at most `2 M ρ^{1-n} / (ρ - 1)`. The coefficients are the Fourier coefficients of
`F(cos θ)`, and they are bounded by moving the circle `|w| = 1` in `F((w + w⁻¹)/2)` to `|w| = ρ`.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace EichlerKernel

open MeasureTheory Filter Topology Function Finset

variable {F : ℂ → ℂ} {ρ M : ℝ}

instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The Laurent coefficients on the circle `|w| = 1` are at most `M ρ^{-j}`. -/
lemma laurent_bound (hρ : 1 < ρ)
    (hd : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ ≤ ρ → DifferentiableAt ℂ F ((w + w⁻¹) / 2))
    (hM : ∀ w : ℂ, ‖w‖ = ρ → ‖F ((w + w⁻¹) / 2)‖ ≤ M) (j : ℕ) :
    ‖(1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..2 * Real.pi,
      Complex.exp (-(j * θ * Complex.I)) * F (Complex.cos θ)‖ ≤ M * ρ⁻¹ ^ j := by
  have hρ0 : 0 < ρ := by linarith
  set h : ℂ → ℂ := fun w => w⁻¹ ^ j * F ((w + w⁻¹) / 2) with hh
  have hdh : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ ≤ ρ → DifferentiableAt ℂ h w := by
    intro w h1 h2
    have hw : w ≠ 0 := by rintro rfl; rw [norm_zero] at h1; linarith
    have h3 : DifferentiableAt ℂ (fun w : ℂ => (w + w⁻¹) / 2) w :=
      (differentiableAt_id.add (differentiableAt_inv hw)).div_const 2
    exact ((differentiableAt_inv hw).pow j).mul ((hd w h1 h2).comp w h3)
  open Complex in
  have hshift := circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    (c := 0) one_pos hρ.le (f := h) (s := ∅) Set.countable_empty (fun w hw => by
      have h1 : ‖w‖ ≤ ρ := by simpa using hw.1
      have h2 : 1 ≤ ‖w‖ := by simpa using hw.2
      exact (hdh w h2 h1).continuousAt.continuousWithinAt) (fun w hw => by
      have h1 : ‖w‖ < ρ := by simpa using hw.1.1
      have h2 : 1 < ‖w‖ := by simpa using hw.1.2
      exact hdh w h2.le h1.le)
  have h1 : (∮ z in C(0, 1), (z - 0)⁻¹ • h z) = Complex.I * ∫ θ in (0 : ℝ)..2 * Real.pi,
      Complex.exp (-(j * θ * Complex.I)) * F (Complex.cos θ) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h2 : circleMap 0 1 θ = Complex.exp (θ * Complex.I) := by simp [circleMap]
    have h3 : (Complex.exp (θ * Complex.I))⁻¹ = Complex.exp (-(θ * Complex.I)) :=
      (Complex.exp_neg _).symm
    simp only [deriv_circleMap, smul_eq_mul, sub_zero, hh, h2]
    have h4 : (Complex.exp (θ * Complex.I) + (Complex.exp (θ * Complex.I))⁻¹) / 2 =
        Complex.cos θ := by rw [h3, Complex.cos]; ring_nf
    rw [h4, h3, ← Complex.exp_nat_mul]
    have h5 : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [show ((j : ℂ) * -(θ * Complex.I)) = -(j * θ * Complex.I) by ring]
    linear_combination (Complex.I * Complex.exp (-(j * θ * Complex.I)) * F (Complex.cos θ)) * h5
  have h2 : ‖∮ z in C(0, ρ), (z - 0)⁻¹ • h z‖ ≤ 2 * Real.pi * ρ * (ρ⁻¹ * (ρ⁻¹ ^ j * M)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hρ0.le fun z hz => ?_
    have hz1 : ‖z‖ = ρ := by simpa using hz
    rw [sub_zero, norm_smul, norm_inv, hz1, hh, norm_mul, norm_pow, norm_inv, hz1]
    gcongr
    exact hM z hz1
  rw [hshift, h1, norm_mul, Complex.norm_I, one_mul] at h2
  rw [norm_mul]
  have h3 : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h3]
  calc 1 / (2 * Real.pi) * _ ≤ 1 / (2 * Real.pi) * (2 * Real.pi * ρ * (ρ⁻¹ * (ρ⁻¹ ^ j * M))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = M * ρ⁻¹ ^ j := by field_simp

/-- **The Chebyshev series** of a function that is analytic in an ellipse, with the geometric bound
of the coefficients. -/
theorem hasSum_chebyshev (hρ : 1 < ρ)
    (hd : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ ≤ ρ → DifferentiableAt ℂ F ((w + w⁻¹) / 2))
    (hM : ∀ w : ℂ, ‖w‖ = ρ → ‖F ((w + w⁻¹) / 2)‖ ≤ M) :
    ∃ c : ℕ → ℂ, (∀ j, ‖c j‖ ≤ M * ρ⁻¹ ^ j) ∧ ∀ θ : ℝ,
      HasSum (fun j : ℕ => 2 * c j * Complex.cos (j * θ)) (F (Complex.cos θ) + c 0) := by
  have hT : ∀ (n : ℤ) (x : ℝ), fourier n (x : AddCircle (2 * Real.pi)) =
      Complex.exp (n * x * Complex.I) := by
    intro n x
    rw [fourier_coe_apply]
    congr 1
    have := Real.pi_pos.ne'
    push_cast
    field_simp
  have hnorm : ∀ x : AddCircle (2 * Real.pi), ‖(fourier 1 x : ℂ)‖ = 1 := fun x => by
    rw [fourier_apply]; exact Circle.norm_coe _
  let f : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun x => F (((fourier 1 x : ℂ) + (fourier 1 x : ℂ)⁻¹) / 2), by
      refine continuous_iff_continuousAt.2 fun x => ?_
      have h1 := hd _ (hnorm x).ge ((hnorm x).le.trans hρ.le)
      have h0 : (fourier 1 x : ℂ) ≠ 0 := fun h => by
        have := hnorm x; rw [h, norm_zero] at this; exact zero_ne_one this
      refine ContinuousAt.comp (g := F) (f := fun x : AddCircle (2 * Real.pi) =>
        ((fourier 1 x : ℂ) + (fourier 1 x : ℂ)⁻¹) / 2) h1.continuousAt ?_
      have h2 : ContinuousAt (fun x : AddCircle (2 * Real.pi) => (fourier 1 x : ℂ)) x :=
        (fourier 1).continuous.continuousAt
      exact (h2.add (h2.inv₀ h0)).div_const 2⟩
  have hfx : ∀ θ : ℝ, f (θ : AddCircle (2 * Real.pi)) = F (Complex.cos θ) := by
    intro θ
    change F (((fourier 1 (θ : AddCircle (2 * Real.pi)) : ℂ) + (fourier 1 (θ :
      AddCircle (2 * Real.pi)) : ℂ)⁻¹) / 2) = _
    rw [hT, ← Complex.exp_neg, Complex.cos]
    congr 2
    push_cast
    ring_nf
  have hcoef : ∀ j : ℕ, ‖fourierCoeff f j‖ ≤ M * ρ⁻¹ ^ j := by
    intro j
    have h1 := laurent_bound hρ hd hM j
    rw [fourierCoeff_eq_intervalIntegral f j 0, zero_add]
    refine le_of_eq_of_le ?_ h1
    congr 1
    rw [Complex.real_smul]
    push_cast
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [hT, hfx, smul_eq_mul]
    congr 2
    push_cast; ring
  have hfneg : ∀ x, f (-x) = f x := by
    intro x
    change F (((fourier 1 (-x) : ℂ) + (fourier 1 (-x) : ℂ)⁻¹) / 2) =
      F (((fourier 1 x : ℂ) + (fourier 1 x : ℂ)⁻¹) / 2)
    have h1 : (fourier 1 (-x) : ℂ) = (fourier 1 x : ℂ)⁻¹ := by
      rw [fourier_one, fourier_one, AddCircle.toCircle_neg, Circle.coe_inv]
    rw [h1, inv_inv, add_comm]
  have heven : ∀ n : ℤ, fourierCoeff f (-n) = fourierCoeff f n := by
    intro n
    rw [fourierCoeff, fourierCoeff, ← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun x => ?_)
    beta_reduce
    rw [hfneg]
    congr 1
    rw [fourier_apply, fourier_apply]
    congr 2
    simp
  have hsumm : Summable (fourierCoeff f) := by
    have h1 : Summable fun j : ℕ => M * ρ⁻¹ ^ j :=
      (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hρ)).mul_left M
    refine Summable.of_nat_of_neg (Summable.of_norm_bounded h1 hcoef)
      (Summable.of_norm_bounded h1 fun j => ?_)
    rw [heven]; exact hcoef j
  refine ⟨fun j => fourierCoeff f j, hcoef, fun θ => ?_⟩
  have h1 := (has_pointwise_sum_fourier_series_of_summable hsumm
    (θ : AddCircle (2 * Real.pi))).nat_add_neg
  rw [hfx, hT] at h1
  simp only [Int.cast_zero, zero_mul, Complex.exp_zero, smul_eq_mul, mul_one] at h1
  refine h1.congr_fun fun j => ?_
  rw [heven, hT, hT, Complex.cos]
  push_cast
  rw [show -(j : ℂ) * θ * Complex.I = -(j * θ) * Complex.I by ring]
  ring

/-- **Approximation by polynomials**: for `n ≥ 1` there is a combination of the Chebyshev
polynomials of degree below `n` that differs from `f` on `[-1,1]` by at most
`2 M ρ^{1-n} / (ρ - 1)`. -/
theorem exists_chebyshev_approx (hρ : 1 < ρ)
    (hd : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ ≤ ρ → DifferentiableAt ℂ F ((w + w⁻¹) / 2))
    (hM : ∀ w : ℂ, ‖w‖ = ρ → ‖F ((w + w⁻¹) / 2)‖ ≤ M) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (-1 : ℝ) 1, F x = f x) {n : ℕ} (hn : n ≠ 0) :
    ∃ c : ℕ → ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |f x - ∑ j ∈ range n, c j * (Polynomial.Chebyshev.T ℝ j).eval x| ≤
        2 * M * ρ * ρ⁻¹ ^ n / (ρ - 1) := by
  obtain ⟨c, hc, hsum⟩ := hasSum_chebyshev hρ hd hM
  refine ⟨fun j => if j = 0 then (c 0).re else 2 * (c j).re, fun x hx => ?_⟩
  set θ := Real.arccos x with hθ
  have hxθ : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  have h1 := hsum θ
  rw [← Complex.ofReal_cos, hxθ, hf x hx] at h1
  have hT : ∀ j : ℕ, (Polynomial.Chebyshev.T ℝ j).eval x = Real.cos (j * θ) := fun j => by
    rw [← hxθ, Polynomial.Chebyshev.T_real_cos]; simp
  have h2 : HasSum (fun j : ℕ => 2 * (c j).re * Real.cos (j * θ)) (f x + (c 0).re) := by
    have h3 := Complex.hasSum_re h1
    simp only [Complex.add_re, Complex.ofReal_re] at h3
    refine h3.congr_fun fun j => ?_
    have h4 : (2 * c j * Complex.cos (j * θ)) = c j * ((2 * Real.cos (j * θ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h4, Complex.re_mul_ofReal]; ring
  -- the finite sum
  have h3 : ∑ j ∈ range n, (if j = 0 then (c 0).re else 2 * (c j).re) *
      (Polynomial.Chebyshev.T ℝ j).eval x =
      ∑ j ∈ range n, 2 * (c j).re * Real.cos (j * θ) - (c 0).re := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [sum_range_succ', sum_range_succ']
    simp only [hT]
    simp
    ring
  have h4 := (hasSum_nat_add_iff' (f := fun j : ℕ => 2 * (c j).re * Real.cos (j * θ)) n).2 h2
  have hq : 0 < ρ⁻¹ := by positivity
  have hq1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have h5 : HasSum (fun j : ℕ => 2 * M * ρ⁻¹ ^ n * ρ⁻¹ ^ j) (2 * M * ρ⁻¹ ^ n * (1 - ρ⁻¹)⁻¹) :=
    (hasSum_geometric_of_lt_one hq.le hq1).mul_left _
  have h6 : ∀ j : ℕ, ‖2 * (c (j + n)).re * Real.cos (((j + n : ℕ) : ℝ) * θ)‖ ≤
      2 * M * ρ⁻¹ ^ n * ρ⁻¹ ^ j := by
    intro j
    rw [norm_mul, norm_mul, Real.norm_of_nonneg zero_le_two, Real.norm_eq_abs, Real.norm_eq_abs]
    have h7 : |(c (j + n)).re| ≤ M * ρ⁻¹ ^ (j + n) := (Complex.abs_re_le_norm _).trans (hc _)
    calc 2 * |(c (j + n)).re| * |Real.cos _| ≤ 2 * |(c (j + n)).re| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ ≤ 2 * (M * ρ⁻¹ ^ (j + n)) := by linarith
      _ = _ := by rw [pow_add]; ring
  have h8 := h4.norm_le_of_bounded h5 h6
  rw [Real.norm_eq_abs] at h8
  calc _ = |f x + (c 0).re - ∑ j ∈ range n, 2 * (c j).re * Real.cos (j * θ)| := by
        rw [h3]; congr 1; ring
    _ ≤ _ := h8
    _ = _ := by
        have : ρ - 1 ≠ 0 := by linarith
        have : ρ ≠ 0 := by linarith
        field_simp

end EichlerKernel
