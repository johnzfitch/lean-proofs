/-
"Shadow Tokens: Mathematical Proofs", Remark 7.2: the comparison with the Matérn kernels. The
spectral density of a Matérn kernel decays polynomially, while the symbol
`σ̂(ξ) = |Γ(k/2 + iξ)|² / Γ(k)` of the operator `T_PT` decays exponentially.

The Matérn covariance function is defined here by the usual formula with the modified Bessel
function `K_ν`, which Mathlib does not have; `besselK` is its integral representation. The
spectral density is a theorem: after the substitution `s = (z/2) e^u` the covariance function is a
mixture of Gaussians, and the Fourier transform of a Gaussian is in Mathlib. The comparison follows
from the asymptotic formula for `σ̂` in `Asymptotics.lean`.
-/
import EichlerKernel.Symbol
import ShadowTokens.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Gamma

namespace ShadowTokens

open MeasureTheory Filter Topology Set EichlerKernel

/-! ### The Matérn covariance function -/

/-- The modified Bessel function of the second kind,
`K_ν(z) = ∫_0^∞ e^{-z cosh u} cosh(νu) du` for `z > 0`. -/
noncomputable def besselK (ν z : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.exp (-(z * Real.cosh u)) * Real.cosh (ν * u)

/-- The Matérn covariance function with smoothness `ν` and length scale `ℓ` and variance `1`:
`M(t) = 2^{1-ν} Γ(ν)⁻¹ z^ν K_ν(z)` with `z = √(2ν) |t| / ℓ`, and `M(0) = 1`. -/
noncomputable def maternFun (ν ℓ t : ℝ) : ℝ :=
  if t = 0 then 1 else 2 ^ (1 - ν) / Real.Gamma ν * (√(2 * ν) * |t| / ℓ) ^ ν *
    besselK ν (√(2 * ν) * |t| / ℓ)

/-- The spectral density of the Matérn covariance function,
`S(ξ) = 2√π Γ(ν + 1/2) (2ν)^ν / (Γ(ν) ℓ^{2ν}) · (2ν/ℓ² + ξ²)^{-(ν + 1/2)}`. -/
noncomputable def maternDensity (ν ℓ ξ : ℝ) : ℝ :=
  2 * √Real.pi * Real.Gamma (ν + 1 / 2) * (2 * ν) ^ ν / (Real.Gamma ν * ℓ ^ (2 * ν)) *
    (2 * ν / ℓ ^ 2 + ξ ^ 2) ^ (-(ν + 1 / 2))

variable {ν ℓ : ℝ}

lemma image_mul_exp {c : ℝ} (hc : 0 < c) : (fun u => c * Real.exp u) '' univ = Ioi 0 := by
  ext s
  simp only [image_univ, mem_range, mem_Ioi]
  refine ⟨fun ⟨u, hu⟩ => hu ▸ by positivity, fun hs => ⟨Real.log (s / c), ?_⟩⟩
  rw [Real.exp_log (by positivity)]; field_simp

/-- The substitution `s = c e^u` on the half-line. -/
lemma integral_comp_mul_exp {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ) :
    (IntegrableOn g (Ioi 0) → Integrable fun u => c * Real.exp u * g (c * Real.exp u)) ∧
    ∫ s in Ioi (0 : ℝ), g s = ∫ u, c * Real.exp u * g (c * Real.exp u) := by
  have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt (fun u => c * Real.exp u) (c * Real.exp x)
    univ x := fun x _ => ((Real.hasDerivAt_exp x).const_mul c).hasDerivWithinAt
  have hi : InjOn (fun u => c * Real.exp u) univ :=
    fun x _ y _ h => Real.exp_injective (mul_left_cancel₀ hc.ne' h)
  have e : ∀ u, |c * Real.exp u| • g (c * Real.exp u) = c * Real.exp u * g (c * Real.exp u) :=
    fun u => by rw [abs_of_pos (by positivity), smul_eq_mul]
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hi g
  have h' := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd hi g
  simp only [image_mul_exp hc, setIntegral_univ, integrableOn_univ, e] at h h'
  exact ⟨h'.1, h⟩

/-- `∫_0^∞ s^{ν-1} e^{-s - z²/(4s)} ds = 2 (z/2)^ν K_ν(z)`. -/
lemma integral_eq_besselK (hν : 0 < ν) {z : ℝ} (hz : 0 < z) :
    ∫ s in Ioi (0 : ℝ), s ^ (ν - 1) * Real.exp (-s) * Real.exp (-(z ^ 2 / (4 * s))) =
      2 * (z / 2) ^ ν * besselK ν z := by
  have hz2 : 0 < z / 2 := by positivity
  have h1 : ∀ u : ℝ, z / 2 * Real.exp u * ((z / 2 * Real.exp u) ^ (ν - 1) *
      Real.exp (-(z / 2 * Real.exp u)) * Real.exp (-(z ^ 2 / (4 * (z / 2 * Real.exp u))))) =
      (z / 2) ^ ν * (Real.exp (ν * u) * Real.exp (-(z * Real.cosh u))) := by
    intro u
    have h0 : 0 < z / 2 * Real.exp u := by positivity
    have h2 : z / 2 * Real.exp u * (z / 2 * Real.exp u) ^ (ν - 1) =
        (z / 2) ^ ν * Real.exp (ν * u) := by
      rw [Real.rpow_sub_one h0.ne', mul_div_cancel₀ _ h0.ne', Real.mul_rpow hz2.le
        (Real.exp_pos u).le, ← Real.exp_mul, mul_comm u]
    have h3 : z ^ 2 / (4 * (z / 2 * Real.exp u)) = z / 2 * Real.exp (-u) := by
      rw [Real.exp_neg]; field_simp; ring
    rw [h3, ← mul_assoc, ← mul_assoc, h2, mul_assoc _ (Real.exp (-(z / 2 * Real.exp u))),
      ← Real.exp_add, Real.cosh_eq, mul_assoc]
    congr 3; ring
  obtain ⟨h2, h3⟩ := integral_comp_mul_exp hz2
    fun s => s ^ (ν - 1) * Real.exp (-s) * Real.exp (-(z ^ 2 / (4 * s)))
  simp only [h1] at h2 h3
  have h4 : IntegrableOn (fun s : ℝ => s ^ (ν - 1) * Real.exp (-s) *
      Real.exp (-(z ^ 2 / (4 * s)))) (Ioi 0) := by
    have h5 := Real.GammaIntegral_convergent hν
    refine h5.mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
    have hs0 : (0 : ℝ) < s := hs
    rw [Real.norm_of_nonneg (by positivity), mul_comm (Real.exp (-s))]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  have h5 : Integrable fun u : ℝ => Real.exp (ν * u) * Real.exp (-(z * Real.cosh u)) :=
    ((h2 h4).const_mul ((z / 2) ^ ν)⁻¹).congr (.of_forall fun u => by
      simp only; rw [inv_mul_cancel_left₀ (by positivity)])
  -- the integral over the line is twice the integral of the even part over the half-line
  have h6 : ∫ u : ℝ, Real.exp (ν * u) * Real.exp (-(z * Real.cosh u)) = 2 * besselK ν z := by
    have h7 : ∫ u : ℝ, Real.exp (-(ν * u)) * Real.exp (-(z * Real.cosh u)) =
        ∫ u : ℝ, Real.exp (ν * u) * Real.exp (-(z * Real.cosh u)) := by
      rw [← integral_neg_eq_self]
      simp
    have h8 : Integrable fun u : ℝ => Real.exp (-(ν * u)) * Real.exp (-(z * Real.cosh u)) :=
      h5.comp_neg.congr (.of_forall fun u => by simp)
    have h9 := integral_add h5 h8
    rw [h7, ← two_mul] at h9
    have h10 := integral_comp_abs (f := fun u : ℝ =>
      Real.exp (-(z * Real.cosh u)) * Real.cosh (ν * u))
    have h11 : ∀ u : ℝ, Real.exp (ν * u) * Real.exp (-(z * Real.cosh u)) +
        Real.exp (-(ν * u)) * Real.exp (-(z * Real.cosh u)) =
        2 * (Real.exp (-(z * Real.cosh |u|)) * Real.cosh (ν * |u|)) := by
      intro u
      have : Real.cosh (ν * |u|) = Real.cosh (ν * u) := by
        rw [← Real.cosh_abs (ν * |u|), ← Real.cosh_abs (ν * u), abs_mul, abs_mul, abs_abs]
      rw [Real.cosh_abs, this, Real.cosh_eq (ν * u)]; ring
    simp only [h11] at h9
    rw [integral_const_mul, h10] at h9
    exact (mul_left_cancel₀ two_ne_zero h9).symm
  rw [h3, integral_const_mul, h6]; ring

/-- The Matérn covariance function is a mixture of Gaussians. -/
lemma maternFun_eq (hν : 0 < ν) (hℓ : 0 < ℓ) (t : ℝ) :
    maternFun ν ℓ t = (Real.Gamma ν)⁻¹ * ∫ s in Ioi (0 : ℝ),
      s ^ (ν - 1) * Real.exp (-s) * Real.exp (-(ν / (2 * ℓ ^ 2 * s)) * t ^ 2) := by
  have hG := Real.Gamma_pos_of_pos hν
  rw [maternFun]
  split_ifs with ht
  · have : ∫ s in Ioi (0 : ℝ), s ^ (ν - 1) * Real.exp (-s) *
        Real.exp (-(ν / (2 * ℓ ^ 2 * s)) * t ^ 2) = Real.Gamma ν := by
      rw [Real.Gamma_eq_integral hν]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      change _ * Real.exp (-(ν / (2 * ℓ ^ 2 * s)) * t ^ 2) = _
      rw [ht, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one, mul_comm]
    rw [this, inv_mul_cancel₀ hG.ne']
  · have h0 : 0 < |t| := abs_pos.2 ht
    have hz : 0 < √(2 * ν) * |t| / ℓ := by positivity
    have h1 : ∫ s in Ioi (0 : ℝ), s ^ (ν - 1) * Real.exp (-s) *
        Real.exp (-(ν / (2 * ℓ ^ 2 * s)) * t ^ 2) = ∫ s in Ioi (0 : ℝ), s ^ (ν - 1) *
          Real.exp (-s) * Real.exp (-((√(2 * ν) * |t| / ℓ) ^ 2 / (4 * s))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs0 : (0 : ℝ) < s := hs
      congr 2
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs]
      field_simp; ring
    rw [h1, integral_eq_besselK hν hz, Real.div_rpow hz.le two_pos.le, Real.rpow_sub two_pos,
      Real.rpow_one]
    ring

/-- The Gaussian integral that gives the spectral density of one Gaussian of the mixture. -/
lemma integral_gaussian_exp {b : ℝ} (hb : 0 < b) (ξ : ℝ) :
    ∫ t : ℝ, (Real.exp (-b * t ^ 2) : ℂ) * Complex.exp (-(ξ * t) * Complex.I) =
      ((√(Real.pi / b) * Real.exp (-(ξ ^ 2 / (4 * b))) : ℝ) : ℂ) := by
  have h := fourierIntegral_gaussian (b := (b : ℂ)) (by simpa using hb) (-ξ : ℂ)
  have h1 : (Real.pi / b : ℂ) ^ (1 / 2 : ℂ) = (√(Real.pi / b) : ℝ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]; push_cast; rfl
  have h2 : Complex.exp (-(-ξ : ℂ) ^ 2 / (4 * b)) = (Real.exp (-(ξ ^ 2 / (4 * b))) : ℝ) := by
    push_cast; congr 1; ring
  rw [h1, h2, ← Complex.ofReal_mul] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [mul_comm]; push_cast; congr 2; ring

/-- **The spectral density of the Matérn covariance function**: its Fourier transform
`∫ M(t) e^{-iξt} dt` is `maternDensity ν ℓ ξ`. -/
theorem integral_maternFun_exp (hν : 0 < ν) (hℓ : 0 < ℓ) (ξ : ℝ) :
    ∫ t : ℝ, (maternFun ν ℓ t : ℂ) * Complex.exp (-(ξ * t) * Complex.I) =
      (maternDensity ν ℓ ξ : ℂ) := by
  have hG := Real.Gamma_pos_of_pos hν
  set F : ℝ → ℝ → ℂ := fun s t => ((s ^ (ν - 1) * Real.exp (-s) : ℝ) : ℂ) *
    ((Real.exp (-(ν / (2 * ℓ ^ 2 * s)) * t ^ 2) : ℂ) * Complex.exp (-(ξ * t) * Complex.I)) with hF
  have hnorm : ∀ s ∈ Ioi (0 : ℝ), ∀ t, ‖F s t‖ =
      s ^ (ν - 1) * Real.exp (-s) * Real.exp (-(ν / (2 * ℓ ^ 2 * s)) * t ^ 2) := by
    intro s hs t
    have hs0 : (0 : ℝ) < s := hs
    have h1 : ‖Complex.exp (-(ξ * t) * Complex.I)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [hF]; simp only
    rw [norm_mul, norm_mul, h1, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hsq : ∀ s ∈ Ioi (0 : ℝ), √(Real.pi / (ν / (2 * ℓ ^ 2 * s))) =
      √(2 * Real.pi * ℓ ^ 2 / ν) * s ^ (1 / 2 : ℝ) := by
    intro s hs
    have hs0 : (0 : ℝ) < s := hs
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  have hpow : ∀ s ∈ Ioi (0 : ℝ), s ^ (ν - 1) * s ^ (1 / 2 : ℝ) = s ^ (ν + 1 / 2 - 1) := by
    intro s hs
    rw [← Real.rpow_add hs]; congr 1; ring
  -- the double integral converges absolutely
  have hint : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hm : AEStronglyMeasurable (Function.uncurry F)
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      rw [hF]; fun_prop
    rw [integrable_prod_iff hm]
    constructor
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
      have hs0 : (0 : ℝ) < s := hs
      have h1 : Integrable fun t : ℝ => s ^ (ν - 1) * Real.exp (-s) *
          Real.exp (-(ν / (2 * ℓ ^ 2 * s)) * t ^ 2) :=
        (integrable_exp_neg_mul_sq (by positivity)).const_mul _
      refine h1.mono' (by rw [hF]; fun_prop) (Eventually.of_forall fun t => ?_)
      exact (hnorm s hs t).le
    · have h1 := (Real.GammaIntegral_convergent (by positivity : 0 < ν + 1 / 2)).const_mul
        (√(2 * Real.pi * ℓ ^ 2 / ν))
      refine h1.congr ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
      simp only [Function.uncurry]
      simp_rw [hnorm s hs]
      rw [integral_const_mul, integral_gaussian, hsq s hs, ← hpow s hs]; ring
  have h1 : ∀ t : ℝ, (maternFun ν ℓ t : ℂ) * Complex.exp (-(ξ * t) * Complex.I) =
      ((Real.Gamma ν)⁻¹ : ℝ) * ∫ s in Ioi (0 : ℝ), F s t := by
    intro t
    rw [maternFun_eq hν hℓ, Complex.ofReal_mul, mul_assoc, ← integral_complex_ofReal,
      ← integral_mul_const]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [hF]; push_cast; ring
  simp_rw [h1]
  rw [integral_const_mul, ← integral_integral_swap hint]
  have h2 : ∀ s ∈ Ioi (0 : ℝ), ∫ t, F s t = ((√(2 * Real.pi * ℓ ^ 2 / ν) *
      (s ^ (ν + 1 / 2 - 1) * Real.exp (-((1 + ℓ ^ 2 * ξ ^ 2 / (2 * ν)) * s))) : ℝ) : ℂ) := by
    intro s hs
    have hs0 : (0 : ℝ) < s := hs
    have hb : 0 < ν / (2 * ℓ ^ 2 * s) := by positivity
    simp only [hF]
    rw [integral_const_mul, integral_gaussian_exp hb, ← Complex.ofReal_mul, hsq s hs, ← hpow s hs]
    congr 1
    have h3 : Real.exp (-((1 + ℓ ^ 2 * ξ ^ 2 / (2 * ν)) * s)) =
        Real.exp (-s) * Real.exp (-(ξ ^ 2 / (4 * (ν / (2 * ℓ ^ 2 * s))))) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [h3]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_complex_ofReal, integral_const_mul,
    laplace (by positivity) (by positivity), ← Complex.ofReal_mul]
  congr 1
  rw [maternDensity]
  have h4 : 1 + ℓ ^ 2 * ξ ^ 2 / (2 * ν) = (2 * ν / ℓ ^ 2 + ξ ^ 2) * (2 * ν / ℓ ^ 2)⁻¹ := by
    field_simp
  have h5 : √(2 * Real.pi * ℓ ^ 2 / ν) * ((2 * ν / ℓ ^ 2)⁻¹) ^ (-(ν + 1 / 2)) =
      2 * √Real.pi * (2 * ν) ^ ν / ℓ ^ (2 * ν) := by
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      Real.rpow_add (by positivity), ← Real.sqrt_eq_rpow, Real.div_rpow (by positivity)
      (by positivity), ← Real.rpow_natCast ℓ 2, ← Real.rpow_mul hℓ.le, mul_left_comm,
      ← Real.sqrt_mul (by positivity)]
    push_cast
    rw [show 2 * Real.pi * ℓ ^ (2 : ℝ) / ν * (2 * ν / ℓ ^ (2 : ℝ)) = 2 ^ 2 * Real.pi by
      have : ℓ ^ (2 : ℝ) ≠ 0 := by positivity
      field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq two_pos.le]
    ring
  rw [h4, Real.mul_rpow (by positivity) (by positivity)]
  calc _ = (√(2 * Real.pi * ℓ ^ 2 / ν) * ((2 * ν / ℓ ^ 2)⁻¹) ^ (-(ν + 1 / 2))) *
        (Real.Gamma ν)⁻¹ * Real.Gamma (ν + 1 / 2) *
          (2 * ν / ℓ ^ 2 + ξ ^ 2) ^ (-(ν + 1 / 2)) := by ring
    _ = _ := by rw [h5]; field_simp

/-! ### The comparison -/

lemma maternDensity_pos (hν : 0 < ν) (hℓ : 0 < ℓ) (ξ : ℝ) : 0 < maternDensity ν ℓ ξ := by
  have h1 := Real.Gamma_pos_of_pos hν
  have h2 := Real.Gamma_pos_of_pos (by positivity : 0 < ν + 1 / 2)
  rw [maternDensity]; positivity

/-- **Remark 7.2**, "Matérn spectral densities decay polynomially": `S(ξ) ~ C |ξ|^{-(2ν+1)}` as
`|ξ| → ∞`, with `C = 2√π Γ(ν + 1/2) (2ν)^ν / (Γ(ν) ℓ^{2ν}) > 0`. -/
theorem maternDensity_isEquivalent (hν : 0 < ν) (hℓ : 0 < ℓ) :
    Asymptotics.IsEquivalent (cocompact ℝ) (maternDensity ν ℓ) fun ξ =>
      2 * √Real.pi * Real.Gamma (ν + 1 / 2) * (2 * ν) ^ ν / (Real.Gamma ν * ℓ ^ (2 * ν)) *
        |ξ| ^ (-(2 * ν + 1)) := by
  have h1 := Real.Gamma_pos_of_pos hν
  have h2 := Real.Gamma_pos_of_pos (by positivity : 0 < ν + 1 / 2)
  have hne : ∀ᶠ ξ : ℝ in cocompact ℝ, 0 < |ξ| :=
    (tendsto_norm_cocompact_atTop (E := ℝ)).eventually_gt_atTop 0
  have hC : 0 < 2 * √Real.pi * Real.Gamma (ν + 1 / 2) * (2 * ν) ^ ν /
      (Real.Gamma ν * ℓ ^ (2 * ν)) := by positivity
  refine (Asymptotics.isEquivalent_iff_tendsto_one (hne.mono fun ξ hξ => by positivity)).2 ?_
  have h3 : Tendsto (fun ξ : ℝ => (2 * ν / ℓ ^ 2) * (|ξ| ^ 2)⁻¹ + 1) (cocompact ℝ)
      (𝓝 ((2 * ν / ℓ ^ 2) * 0 + 1)) :=
    ((tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_norm_cocompact_atTop (E := ℝ)))).const_mul _).add_const _
  rw [mul_zero, zero_add] at h3
  have h4 := (h3.rpow_const (p := -(ν + 1 / 2)) (Or.inl one_ne_zero))
  rw [Real.one_rpow] at h4
  refine h4.congr' (hne.mono fun ξ hξ => ?_)
  have hξ' : ξ ≠ 0 := abs_pos.1 hξ
  simp only [Pi.div_apply, maternDensity]
  rw [mul_div_mul_left _ _ hC.ne', show (2 * ν / ℓ ^ 2) * (|ξ| ^ 2)⁻¹ + 1 =
    (2 * ν / ℓ ^ 2 + ξ ^ 2) / |ξ| ^ (2 : ℝ) by rw [Real.rpow_two, sq_abs]; field_simp,
    Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hξ.le]
  congr 2; ring

/-- The symbol decays faster than every power: `σ̂(ξ) (c + ξ²)^s → 0` as `|ξ| → ∞`. -/
theorem symb_mul_rpow_tendsto_zero {k : ℝ} (hk : 0 < k) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    Tendsto (fun ξ => symb k ξ * (c + ξ ^ 2) ^ s) (cocompact ℝ) (𝓝 0) := by
  have hne : ∀ᶠ ξ : ℝ in cocompact ℝ, 0 < |ξ| :=
    (tendsto_norm_cocompact_atTop (E := ℝ)).eventually_gt_atTop 0
  have hG := Real.Gamma_pos_of_pos hk
  have h1 : Asymptotics.IsEquivalent (cocompact ℝ) (fun ξ => symb k ξ * (|ξ| ^ (2 : ℝ)) ^ s)
      fun ξ => 2 * Real.pi * (Real.Gamma k)⁻¹ * |ξ| ^ (k - 1) * Real.exp (-(Real.pi * |ξ|)) *
        (|ξ| ^ (2 : ℝ)) ^ s :=
    (symbol_isEquivalent hk).mul Asymptotics.IsEquivalent.refl
  have h2 : Tendsto (fun ξ : ℝ => symb k ξ * (|ξ| ^ (2 : ℝ)) ^ s) (cocompact ℝ) (𝓝 0) := by
    refine h1.symm.tendsto_nhds ?_
    have h3 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k - 1 + 2 * s) Real.pi
      Real.pi_pos).comp (tendsto_norm_cocompact_atTop (E := ℝ))).const_mul
        (2 * Real.pi * (Real.Gamma k)⁻¹)
    rw [mul_zero] at h3
    refine h3.congr' (hne.mono fun ξ hξ => ?_)
    simp only [Function.comp_apply, Real.norm_eq_abs]
    rw [Real.rpow_add hξ, Real.rpow_mul hξ.le]; ring_nf
  have h3 : Tendsto (fun ξ : ℝ => (c * (|ξ| ^ 2)⁻¹ + 1) ^ s) (cocompact ℝ) (𝓝 1) := by
    have h3 : Tendsto (fun ξ : ℝ => c * (|ξ| ^ 2)⁻¹ + 1) (cocompact ℝ) (𝓝 (c * 0 + 1)) :=
      ((tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
        (tendsto_norm_cocompact_atTop (E := ℝ)))).const_mul _).add_const _
    rw [mul_zero, zero_add] at h3
    simpa using h3.rpow_const (p := s) (Or.inl one_ne_zero)
  have h4 := h2.mul h3
  rw [zero_mul] at h4
  refine h4.congr' (hne.mono fun ξ hξ => ?_)
  have hξ' : ξ ≠ 0 := abs_pos.1 hξ
  rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
  congr 2
  rw [Real.rpow_two, sq_abs]; field_simp

/-- **Remark 7.2**, the comparison: the spectral density `σ̂` of the kernel of `T_PT` divided by the
spectral density of any Matérn covariance function tends to `0` as `|ξ| → ∞`. -/
theorem symb_div_maternDensity_tendsto_zero {k : ℝ} (hk : 0 < k) (hν : 0 < ν) (hℓ : 0 < ℓ) :
    Tendsto (fun ξ => symb k ξ / maternDensity ν ℓ ξ) (cocompact ℝ) (𝓝 0) := by
  have h1 := Real.Gamma_pos_of_pos hν
  have h2 := Real.Gamma_pos_of_pos (by positivity : 0 < ν + 1 / 2)
  have h3 := (symb_mul_rpow_tendsto_zero hk (by positivity : 0 < 2 * ν / ℓ ^ 2)
    (ν + 1 / 2)).mul_const (2 * √Real.pi * Real.Gamma (ν + 1 / 2) * (2 * ν) ^ ν /
      (Real.Gamma ν * ℓ ^ (2 * ν)))⁻¹
  rw [zero_mul] at h3
  refine h3.congr fun ξ => ?_
  rw [maternDensity, Real.rpow_neg (by positivity)]
  field_simp

/-- **Remark 7.2, "the Matérn bridge fails".** Let `ν, ℓ > 0`. The spectral density `σ̂` of the
kernel of `T_PT` is bounded by a multiple of the spectral density `S` of the Matérn covariance
function, and no multiple `C S` with `C > 0` is a lower bound for `σ̂`. So the two densities are not
comparable, and the kernel `(2 cosh(u/2))^{-k}` is not a multiple of a Matérn covariance function,
for any smoothness and any length scale. -/
theorem matern_comparison {k : ℝ} (hk : 0 < k) (hν : 0 < ν) (hℓ : 0 < ℓ) :
    (∃ C, ∀ ξ, symb k ξ ≤ C * maternDensity ν ℓ ξ) ∧
      (∀ C > 0, ∃ᶠ ξ in cocompact ℝ, symb k ξ < C * maternDensity ν ℓ ξ) ∧
      ∀ c : ℝ, ∃ u, ptFun k u ≠ c * maternFun ν ℓ u := by
  have h0 := symb_div_maternDensity_tendsto_zero hk hν hℓ
  have hlt : ∀ C > 0, ∀ᶠ ξ in cocompact ℝ, symb k ξ < C * maternDensity ν ℓ ξ := fun C hC =>
    (h0.eventually (gt_mem_nhds hC)).mono fun ξ hξ =>
      (div_lt_iff₀ (maternDensity_pos hν hℓ ξ)).1 hξ
  have hcont : Continuous fun ξ => maternDensity ν ℓ ξ := by
    unfold maternDensity
    refine continuous_const.mul ((by fun_prop : Continuous fun ξ : ℝ =>
      2 * ν / ℓ ^ 2 + ξ ^ 2).rpow_const fun ξ => Or.inl (by positivity))
  refine ⟨?_, fun C hC => (hlt C hC).frequently, fun c => ?_⟩
  · -- on a compact set both densities are bounded and `S` is bounded below
    obtain ⟨K, hK, hK1⟩ := mem_cocompact.1 (hlt 1 one_pos)
    obtain ⟨m, hm, hm1⟩ : ∃ m > 0, ∀ ξ ∈ K, m ≤ maternDensity ν ℓ ξ := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨1, one_pos, fun ξ h => h.elim⟩
      · obtain ⟨x, -, hx⟩ := hK.exists_isMinOn hne hcont.continuousOn
        exact ⟨_, maternDensity_pos hν hℓ x, fun ξ hξ => hx hξ⟩
    have hs := symb_pos hk 0
    refine ⟨max 1 (symb k 0 / m), fun ξ => ?_⟩
    have hS := maternDensity_pos hν hℓ ξ
    by_cases hξ : ξ ∈ K
    · calc symb k ξ ≤ symb k 0 := symb_le_zero hk ξ
        _ = symb k 0 / m * m := by field_simp
        _ ≤ symb k 0 / m * maternDensity ν ℓ ξ := by gcongr; exact hm1 ξ hξ
        _ ≤ _ := by gcongr; exact le_max_right _ _
    · have h1 : symb k ξ < 1 * maternDensity ν ℓ ξ := hK1 hξ
      exact h1.le.trans (by gcongr; exact le_max_left _ _)
  · by_contra! hc
    have h1 : ∀ ξ : ℝ, symb k ξ = c * maternDensity ν ℓ ξ := by
      intro ξ
      have h2 := integral_ptFun_exp hk ξ
      simp_rw [hc, Complex.ofReal_mul, mul_assoc] at h2
      rw [integral_const_mul, integral_maternFun_exp hν hℓ] at h2
      exact_mod_cast h2.symm
    have hc0 : 0 < c := by
      have h2 := symb_pos hk 0
      rw [h1] at h2
      exact pos_of_mul_pos_left h2 (maternDensity_pos hν hℓ 0).le
    obtain ⟨ξ, hξ⟩ := (hlt c hc0).exists
    exact hξ.ne (h1 ξ)

end ShadowTokens
