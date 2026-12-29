/-
"Two Apparatuses", Section 4.1: the three factors of the Iwasawa decomposition in the oscillator
representation, as operators on `L²(ℝ)`: `ω(N)` is multiplication by a chirp, `ω(A)` is dilation,
and `ω(K)` interpolates between the identity and `e^{-iπ/4}` times the Fourier transform.

The first two formulas are known on Gaussians (`Differential.lean`). They pass to `L²(ℝ)` because a
convergent sequence in `L²` has a subsequence that converges almost everywhere. For the third, the
Fourier transform of `L²(ℝ)` is the unitary extension of the integral, and it is compared with
`ω(k̃_{π/2})` on the Gaussians.
-/
import TwoApparatuses.Differential
import TwoApparatuses.KTypes
import Mathlib.Analysis.Fourier.LpSpace

namespace TwoApparatuses

open Complex MeasureTheory Filter Topology ComplexConjugate ThreeModels
open scoped Real InnerProductSpace UpperHalfPlane FourierTransform SchwartzMap

variable {a : ℝ}

/-- An operator on `L²(ℝ)` that is `f ↦ c · f ∘ φ` on Gaussians is this operator on `L²(ℝ)`. -/
lemma ae_of_gauss (ha : 0 < a) (T : L2R →L[ℂ] L2R) {c : ℝ → ℂ} {φ : ℝ → ℝ}
    (hφ : QuasiMeasurePreserving φ volume volume)
    (h : ∀ w, T (gvec ha UpperHalfPlane.I w) =ᵐ[volume]
      fun t => c t * gauss a UpperHalfPlane.I w (φ t)) (f : L2R) :
    T f =ᵐ[volume] fun t => c t * f (φ t) := by
  have hs : ∀ g ∈ Submodule.span ℂ (Set.range (gvec ha UpperHalfPlane.I)),
      T g =ᵐ[volume] fun t => c t * g (φ t) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨w, rfl⟩ := hg
      filter_upwards [h w, hφ.ae (memLp_gauss ha UpperHalfPlane.I w).coeFn_toLp] with t h1 h2
      rw [h1, gvec, h2]
    | zero =>
      rw [map_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 volume, hφ.ae (Lp.coeFn_zero ℂ 2 volume)] with t h1 h2
      rw [h1, h2]; simp
    | add g g' _ _ h1 h2 =>
      rw [map_add]
      filter_upwards [h1, h2, Lp.coeFn_add (T g) (T g'), hφ.ae (Lp.coeFn_add g g')]
        with t e1 e2 e3 e4
      rw [e3, e4, Pi.add_apply, Pi.add_apply, e1, e2, mul_add]
    | smul r g _ h1 =>
      rw [map_smul]
      filter_upwards [h1, Lp.coeFn_smul r (T g), hφ.ae (Lp.coeFn_smul r g)] with t e1 e3 e4
      rw [e3, e4, Pi.smul_apply, Pi.smul_apply, e1, smul_eq_mul, smul_eq_mul, mul_left_comm]
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (dense_gvec_I ha f)
  obtain ⟨n, hn, h1⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae'
  obtain ⟨m, hm, h2⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((T.continuous.tendsto f).comp hlim).comp hn)).exists_seq_tendsto_ae'
  have h3 : ∀ᵐ t, ∀ k, T (u k) t = c t * u k (φ t) := ae_all_iff.2 fun k => hs _ (hu k)
  filter_upwards [hφ.ae h1, h2, h3] with t e1 e2 e3
  refine tendsto_nhds_unique e2 ?_
  simp only [Function.comp_apply, e3]
  exact (e1.comp hm).const_mul (c t)

/-- **`ω(N)` is multiplication by a chirp**: `(ω(ñ(b)) f)(t) = e^{-iπhbt²} f(t)`, `h > 0`. -/
theorem weil_nUp {h : ℝ} (hh : 0 < h) (b : ℝ) (f : L2R) :
    weil (a := 2 * π * h) (by positivity) (Mp.nUp b) f =ᵐ[volume]
      fun t => exp (-(I * π * h * b * t ^ 2)) * f t := by
  have ha : 0 < 2 * π * h := by positivity
  refine ae_of_gauss ha (weil ha (Mp.nUp b)).toContinuousLinearEquiv.toContinuousLinearMap
    (φ := id) (QuasiMeasurePreserving.id _) (fun w => ?_) f
  filter_upwards [weil_ae ha (Mp.nUp b) UpperHalfPlane.I w] with t h1
  change weil ha (Mp.nUp b) (gvec ha UpperHalfPlane.I w) t = _
  rw [h1, weilGauss_nUp]
  congr 2
  push_cast; ring

/-- **`ω(A)` is dilation**: `(ω(diag(r, 1/r)) f)(t) = r^{1/2} f(rt)`, `r = e^s`, for the lift
`ã(e^{2s})` in the identity component. -/
theorem weil_aUp (ha : 0 < a) (s : ℝ) (f : L2R) :
    weil ha (Mp.aUp (Real.exp (2 * s)) (Real.exp_pos _)) f =ᵐ[volume]
      fun t => (√(Real.exp s) : ℂ) * f (Real.exp s * t) := by
  have hs : (Real.exp s) ≠ 0 := (Real.exp_pos s).ne'
  have hφ : QuasiMeasurePreserving (fun t : ℝ => Real.exp s * t) volume volume := by
    refine ⟨measurable_const_mul _, ?_⟩
    rw [Real.map_volume_mul_left hs]
    exact Measure.smul_absolutelyContinuous
  refine ae_of_gauss ha (weil ha (Mp.aUp (Real.exp (2 * s))
    (Real.exp_pos _))).toContinuousLinearEquiv.toContinuousLinearMap hφ (fun w => ?_) f
  filter_upwards [weil_ae ha (Mp.aUp (Real.exp (2 * s)) (Real.exp_pos _)) UpperHalfPlane.I w]
    with t h1
  change weil ha _ (gvec ha UpperHalfPlane.I w) t = _
  rw [h1, weilGauss_aUp, ← Real.exp_half]
  push_cast; rfl

/-! ### The Fourier transform -/

/-- On `L¹ ∩ L²` the Fourier transform of `L²(ℝ)` is the Fourier integral. -/
lemma fourier_toLp {g : ℝ → ℂ} (h1 : Integrable g) (h2 : MemLp g 2) (h3 : MemLp (𝓕 g) 2) :
    𝓕 (h2.toLp g) = h3.toLp (𝓕 g) := by
  have hd := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := (volume : Measure ℝ))
    (p := 2) ENNReal.ofNat_ne_top
  refine hd.eq_of_inner_right ℂ ?_
  rintro φ
  change ⟪φ.toLp 2 volume, _⟫_ℂ = ⟪φ.toLp 2 volume, _⟫_ℂ
  have e1 : φ.toLp 2 volume = 𝓕 ((𝓕⁻ φ).toLp 2 volume) := by
    rw [SchwartzMap.toLp_fourier_eq, FourierTransform.fourier_fourierInv_eq]
  have e2 : ⟪φ.toLp 2 volume, 𝓕 (h2.toLp g)⟫_ℂ = ∫ t, conj ((𝓕⁻ φ) t) * g t := by
    rw [e1, Lp.inner_fourier_eq, SchwartzMap.toLp, inner_toLp]
  have e3 : ⟪φ.toLp 2 volume, h3.toLp (𝓕 g)⟫_ℂ = ∫ t, conj (φ t) * 𝓕 g t := by
    rw [SchwartzMap.toLp, inner_toLp]
  rw [e2, e3]
  have e4 : ∫ ξ, innerSL ℂ (𝓕⁻ (⇑φ) ξ) (g ξ) = ∫ x, innerSL ℂ (φ x) (𝓕 g x) := by
    simpa [Real.fourierInv_eq, Real.fourier_eq, VectorFourier.fourierIntegral,
      mul_comm] using!
      VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ) (L := -(innerₗ ℝ))
        (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        Real.continuous_fourierChar (by
          simp only [LinearMap.neg_apply, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
          fun_prop) φ.integrable h1
  simp only [innerSL_apply_apply, RCLike.inner_apply] at e4
  rw [SchwartzMap.fourierInv_coe]
  simpa only [mul_comm] using e4

/-- **`ω(K)` at the angle `π/2` is the Fourier transform**: for `h = 1`,
`ω(k̃_{π/2}) f = e^{-iπ/4} 𝓕 f`. -/
theorem weil_kUp_fourier (f : L2R) :
    weil (a := 2 * π) (by positivity) (Mp.kUp (π / 2)) f = exp (-(π / 4) * I) • 𝓕 f := by
  have ha : 0 < 2 * π := by positivity
  have hF : ∀ w : ℂ, 𝓕 (gauss (2 * π) UpperHalfPlane.I w) = fun x : ℝ =>
      exp (w ^ 2 / (4 * π)) * gauss (2 * π) UpperHalfPlane.I (-I * w) x := fun w => by
    funext x
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [Real.fourier_eq', gauss_I, ← exp_add]
    have h1 : ∀ t : ℝ, exp ((-2 * π * ⟪t, x⟫_ℝ : ℝ) * I) • gauss (2 * π) UpperHalfPlane.I w t =
        exp (-(π : ℂ) * t ^ 2 + (w - 2 * π * x * I) * t + 0) := fun t => by
      rw [gauss_I, smul_eq_mul, ← exp_add]
      congr 1
      simp only [RCLike.inner_apply, conj_trivial]
      push_cast; ring
    simp only [h1]
    rw [integral_cexp_quadratic (by simpa using Real.pi_pos), neg_neg, div_self hπ, one_cpow,
      one_mul]
    congr 1
    push_cast
    field_simp
    linear_combination (4 * π ^ 2 * x ^ 2 : ℂ) * I_sq
  have h : (weil ha (Mp.kUp (π / 2))).toContinuousLinearEquiv.toContinuousLinearMap =
      exp (-(π / 4) * I) • (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap
      := by
    refine ext_gvec ha fun w => ?_
    change weil ha (Mp.kUp (π / 2)) (gvec ha UpperHalfPlane.I w) =
      exp (-(π / 4) * I) • 𝓕 (gvec ha UpperHalfPlane.I w)
    have h1 : Integrable (gauss (2 * π) UpperHalfPlane.I w) := by
      have := integrable_cexp_quadratic (b := (π : ℂ)) (by simpa using Real.pi_pos) w 0
      refine this.congr (.of_forall fun t => ?_)
      simp only [gauss_I]
      congr 1; push_cast; ring
    have h3 : MemLp (𝓕 (gauss (2 * π) UpperHalfPlane.I w)) 2 := by
      rw [hF]
      exact (memLp_gauss ha _ _).const_mul _
    have h4 : h3.toLp _ = exp (w ^ 2 / (4 * π)) • gvec ha UpperHalfPlane.I (-I * w) := by
      rw [gvec, ← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (.of_forall fun x => by rw [hF]; rfl)
    have h5 : exp (-((π / 2 : ℝ) : ℂ) * I) = -I := by
      rw [neg_mul, exp_neg]
      push_cast
      rw [exp_pi_div_two_mul_I, inv_I]
    rw [weil_kUp_gvec, h5, gvec, gvec, fourier_toLp h1 (memLp_gauss ha _ w) h3, h4, gvec,
      smul_smul]
    congr 3
    · push_cast; ring
    · rw [neg_sq, I_sq]
      push_cast
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
      ring
  exact congrArg (fun T : L2R →L[ℂ] L2R => T f) h

/-- **Remark 4.1.** The ALiBi weight `e^{-md}` is the Mellin character `y^m` at `y = e^{-d}`. -/
theorem alibi_mellin (m d : ℝ) : Real.exp (-(m * d)) = Real.exp (-d) ^ m := by
  rw [← Real.exp_mul]; ring_nf

/-- Remark 4.2: for `ω > 0` the function `e^{iωz}` is an inner function on `ℍ`: it is holomorphic
and bounded by `1` there, and it has modulus `1` on `ℝ`. -/
theorem rope_inner {l : ℝ} (hl : 0 < l) : (Differentiable ℂ fun z : ℂ => exp (I * l * z)) ∧
    (∀ z : ℂ, 0 < z.im → ‖exp (I * l * z)‖ < 1) ∧ ∀ x : ℝ, ‖exp (I * l * x)‖ = 1 := by
  refine ⟨by fun_prop, fun z hz => ?_, fun x => ?_⟩
  · rw [norm_exp, Real.exp_lt_one_iff]
    have h : (I * l * z).re = -(l * z.im) := by simp [mul_re, mul_im]
    rw [h]
    exact neg_neg_of_pos (mul_pos hl hz)
  · rw [norm_exp]
    simp [mul_re, mul_im]

end TwoApparatuses
