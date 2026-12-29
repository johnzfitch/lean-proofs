/-
"Research Note: The Transformer as Harmonic Completion Solver", Section 2.5: for `k > 1` the
Eichler kernel `(y + y')^{-k}` is, up to a constant, the weight-`k` Bergman kernel on the upper
half-plane restricted to the imaginary axis.

`A²_k(ℍ)` is the space of holomorphic functions `F` with `∫ |F|² (Im z)^{k-2} dx dy < ∞`
(`InBergman` in `ClassicalFoundations`, where it is proved that `(z + iy)^{-k}` lies in the space
and reproduces the value at `iy`). This file writes down the kernel
`K(z,w) = ((k-1)/4π) ((z - w̄)/2i)^{-k}` for all `z`, `w` in the upper half-plane, and proves that
it is the Bergman kernel: `K(·,w)` lies in the space, it reproduces the value at `w`, and it is the
only function with these two properties. A horizontal translation moves `w` to the imaginary axis.
-/
import ClassicalFoundations.Bergman

namespace HarmonicCompletion

open Complex Set Filter Topology ComplexConjugate MeasureTheory ContextShadow ClassicalFoundations
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {k : ℝ} {F : ℂ → ℂ} {z w : ℂ}

/-- The Bergman kernel `K(z,w) = ((k-1)/4π) ((z - w̄)/2i)^{-k}` of weight `k`. The number
`(z - w̄)/2i` has the real part `(Im z + Im w)/2 > 0`, and the power is the principal branch. -/
noncomputable def bergKer (k : ℝ) (z w : ℂ) : ℂ :=
  (((k - 1) / (4 * Real.pi) : ℝ) : ℂ) * ((z - conj w) / (2 * I)) ^ (-(k : ℂ))

lemma base_re (z w : ℂ) : ((z - conj w) / (2 * I)).re = (z.im + w.im) / 2 := by
  have h : (z - conj w) / (2 * I) = -(I * (z - conj w)) / 2 := by
    field_simp; linear_combination (z - conj w) * I_sq
  rw [h, div_ofNat_re]
  simp

/-- `(ζ/2i)^{-k} = 2^k i^k ζ^{-k}` for `Im ζ > 0`: the arguments do not wrap around. -/
lemma cpow_div_two_I (k : ℝ) {ζ : ℂ} (hζ : 0 < ζ.im) :
    (ζ / (2 * I)) ^ (-(k : ℂ)) = ((2 ^ k : ℝ) : ℂ) * I ^ (k : ℂ) * ζ ^ (-(k : ℂ)) := by
  have h0 : ζ ≠ 0 := fun h => by simp [h] at hζ
  set η : ℂ := ζ / I with hη
  have hη0 : η ≠ 0 := div_ne_zero h0 I_ne_zero
  have hre : 0 < η.re := by
    have : η = -(I * ζ) := by rw [hη]; field_simp; linear_combination I_sq
    rw [this]; simpa using hζ
  have h1 : log (I * η) = log I + log η := by
    refine (log_mul_eq_add_log_iff I_ne_zero hη0).2 ?_
    have h2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
    rw [arg_I]
    constructor <;> linarith [Real.pi_pos]
  have h2 : I * η = ζ := mul_div_cancel₀ _ I_ne_zero
  have h3 : ζ ^ (-(k : ℂ)) = I ^ (-(k : ℂ)) * η ^ (-(k : ℂ)) := by
    rw [← h2, cpow_def_of_ne_zero (by rw [h2]; exact h0), h1, cpow_def_of_ne_zero I_ne_zero,
      cpow_def_of_ne_zero hη0, ← exp_add, add_mul]
  have h4 : ζ / (2 * I) = ((1 / 2 : ℝ) : ℂ) * η := by rw [hη]; push_cast; field_simp
  have h5 : I ^ (k : ℂ) * I ^ (-(k : ℂ)) = 1 := by
    rw [← cpow_add _ _ I_ne_zero]; simp
  have h6 : (((1 / 2 : ℝ) : ℂ)) ^ (-(k : ℂ)) = ((2 ^ k : ℝ) : ℂ) := by
    rw [← ofReal_neg, ← ofReal_cpow (by norm_num), one_div, Real.inv_rpow two_pos.le,
      Real.rpow_neg two_pos.le, inv_inv]
  rw [h3, h4, ofReal_mul_cpow (by norm_num) hη0, h6]
  linear_combination (-((2 ^ k : ℝ) : ℂ) * η ^ (-(k : ℂ))) * h5

/-- `K(z,w)` is a multiple of the function `(z - Re w + i Im w)^{-k}` of `ClassicalFoundations`. -/
lemma bergKer_eq_kerF (hz : 0 < z.im) (hw : 0 < w.im) (k : ℝ) :
    bergKer k z w = ((bergC k)⁻¹ : ℝ) * I ^ (k : ℂ) * kerF k w.im (z + (-w.re : ℝ)) := by
  have h1 : z - conj w = z + (-w.re : ℝ) + w.im * I := by
    conv_lhs => rw [← re_add_im w]
    simp only [map_add, map_mul, conj_ofReal, conj_I]
    push_cast; ring
  have h2 : 0 < (z - conj w).im := by simpa using add_pos hz hw
  have h3 : (k - 1) / (4 * Real.pi) * 2 ^ k = (bergC k)⁻¹ := by
    rw [bergC, Real.rpow_neg two_pos.le]
    field_simp
  rw [bergKer, cpow_div_two_I k h2, kerF, ← h1, ← h3]
  push_cast; ring

/-- `K(w,z)` is the complex conjugate of `K(z,w)`. -/
theorem bergKer_conj (hz : 0 < z.im) (hw : 0 < w.im) (k : ℝ) :
    conj (bergKer k z w) = bergKer k w z := by
  have h1 : (w - conj z) / (2 * I) = conj ((z - conj w) / (2 * I)) := by
    simp only [map_div₀, map_sub, conj_conj, map_mul, conj_I, map_ofNat]
    rw [← neg_div_neg_eq]; ring_nf
  have h2 : 0 < ((z - conj w) / (2 * I)).re := by rw [base_re]; linarith
  have h3 : arg ((z - conj w) / (2 * I)) ≠ Real.pi := fun h => by
    have := abs_arg_lt_pi_div_two_iff.2 (Or.inl h2)
    rw [h, abs_of_pos Real.pi_pos] at this
    linarith [Real.pi_pos]
  rw [bergKer, bergKer, h1, map_mul, conj_ofReal, conj_cpow _ _ h3]
  simp

/-- **The kernel functions lie in the space**: `K(·,w) ∈ A²_k(ℍ)` for `k > 1` and `Im w > 0`. -/
theorem bergKer_inBergman (hk : 1 < k) (hw : 0 < w.im) : InBergman k fun z => bergKer k z w := by
  obtain ⟨h1, -⟩ := (inBergman_kerF hk hw).translate (-w.re)
  have h2 : InBergman k fun z =>
      ((bergC k)⁻¹ : ℝ) * I ^ (k : ℂ) * kerF k w.im (z + (-w.re : ℝ)) :=
    ⟨h1.holo.const_mul _, h1.memLp.const_mul _⟩
  refine ⟨h2.holo.congr fun z hz => bergKer_eq_kerF hz hw k, h2.memLp.ae_eq ?_⟩
  filter_upwards [bergMeasure_ae_mem k] with z hz using (bergKer_eq_kerF hz hw k).symm

/-- **The reproducing property**: for `k > 1`, `F ∈ A²_k(ℍ)` and `Im w > 0`,
`F(w) = ∫ conj(K(z,w)) F(z) (Im z)^{k-2} dx dy`. The measure `bergMeasure k` is
`(Im z)^{k-2} dx dy` on the upper half-plane. -/
theorem bergKer_reproduces (hk : 1 < k) (hF : InBergman k F) (hw : 0 < w.im) :
    ∫ z, conj (bergKer k z w) * F z ∂bergMeasure k = F w := by
  have hC := bergC_pos hk
  -- the translate of `F` that moves `w` to `i Im w`
  obtain ⟨h1, -⟩ := hF.translate w.re
  have h2 := integral_kerF_mul hk hw h1.holo h1.memLp
  have h3 : (w.im : ℂ) * I + w.re = w := by rw [add_comm]; exact re_add_im w
  rw [h3] at h2
  have h4 : ∫ z, conj (kerF k w.im (z + (-w.re : ℝ))) * F z ∂bergMeasure k =
      ∫ z, conj (kerF k w.im z) * F (z + w.re) ∂bergMeasure k := by
    rw [← (measurePreserving_berg k w.re).integral_comp (measurableEmbedding_addRight (w.re : ℂ))
      fun z => conj (kerF k w.im (z + (-w.re : ℝ))) * F z]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp
  have h5 : ∀ᵐ z ∂bergMeasure k, conj (bergKer k z w) * F z =
      (((bergC k)⁻¹ : ℝ) * conj (I ^ (k : ℂ))) *
        (conj (kerF k w.im (z + (-w.re : ℝ))) * F z) := by
    filter_upwards [bergMeasure_ae_mem k] with z hz
    rw [bergKer_eq_kerF hz hw, map_mul, map_mul, conj_ofReal]; ring
  have h6 : conj (I ^ (k : ℂ)) * I ^ (k : ℂ) = 1 := by
    rw [conj_mul', norm_I_cpow]; simp
  have h7 : (((bergC k)⁻¹ : ℝ) : ℂ) * bergC k = 1 := by
    rw [← ofReal_mul, inv_mul_cancel₀ hC.ne', ofReal_one]
  rw [integral_congr_ae h5, integral_const_mul, h4, h2]
  linear_combination (((bergC k)⁻¹ : ℝ) * (bergC k : ℂ) * F w) * h6 + F w * h7

/-- **Uniqueness.** A function `K'(z,w)` such that every `K'(·,w)` lies in `A²_k(ℍ)` and reproduces
the values at `w` is the kernel `K`. So `bergKer k` is the Bergman kernel of `A²_k(ℍ)`. -/
theorem bergKer_unique (hk : 1 < k) {K' : ℂ → ℂ → ℂ}
    (h1 : ∀ w : ℂ, 0 < w.im → InBergman k fun z => K' z w)
    (h2 : ∀ F, InBergman k F → ∀ w : ℂ, 0 < w.im →
      ∫ z, conj (K' z w) * F z ∂bergMeasure k = F w) (hz : 0 < z.im) (hw : 0 < w.im) :
    K' z w = bergKer k z w := by
  have h3 := bergKer_reproduces hk (h1 w hw) hz
  have h4 := congrArg conj (h2 _ (bergKer_inBergman hk hz) w hw)
  rw [bergKer_conj hw hz, ← integral_conj] at h4
  rw [← h4, ← h3]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  simp only [map_mul, conj_conj, mul_comm]

/-- **Section 2.5: the Eichler kernel is the Bergman kernel on the imaginary axis**, up to a
constant: `K(iy, iy') = ((k-1) 2^k / 4π) (y + y')^{-k}` for `y, y' > 0`. -/
theorem bergKer_axis (k : ℝ) {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    bergKer k (y * I) (y' * I) =
      (((k - 1) / (4 * Real.pi) * 2 ^ k * (y + y') ^ (-k) : ℝ) : ℂ) := by
  have h0 : 0 < y + y' := add_pos hy hy'
  have h1 : ((y : ℂ) * I - conj ((y' : ℂ) * I)) / (2 * I) = ((1 / 2 * (y + y') : ℝ) : ℂ) := by
    simp only [map_mul, conj_ofReal, conj_I]
    push_cast; field_simp; ring
  have h2 : (1 / 2 * (y + y')) ^ (-k) = 2 ^ k * (y + y') ^ (-k) := by
    rw [Real.mul_rpow (by norm_num) h0.le, one_div, Real.inv_rpow two_pos.le,
      Real.rpow_neg two_pos.le, inv_inv]
  rw [bergKer, h1, ← ofReal_neg, ← ofReal_cpow (by positivity), h2, ← ofReal_mul, mul_assoc]

end HarmonicCompletion
