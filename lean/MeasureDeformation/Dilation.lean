/-
"The Measure Deformation Bridge", Section 1.2: the symbol `σ̂(ξ) = |Γ(k/2+iξ)|²/Γ(k)` is the
spectral density of the dilation subgroup in the lowest-weight vector of the weight-`k` discrete
series. This file treats the Laplace model, for every `k > 0`. The model on holomorphic functions,
`k > 1`, is in `LowestWeight.lean`.

The Laplace model is `L²((0,∞), s^{k-1} ds)`. The function `f` stands for the holomorphic function
`F(τ) = ∫_0^∞ s^{k-1} f(s) e^{iτs} ds` on the upper half-plane.

* `dil k u` is the unitary operator `(π(u) f)(s) = e^{ku/2} f(e^u s)`. `dil_add` and
  `dil_continuous` say that these operators are a continuous one-parameter group.
* `lapVec` is the vector `e^{-s}`. The operators of the Lie algebra satisfy the relations of
  `sl(2, ℝ)` (`lap_relations`), the rotations act on `e^{-s}` by the weight `k`, and the lowering
  operator annihilates it (`lapVec_weight`).
* `inner_dil_lapVec`: `⟨v, π(u) v⟩ = Γ(k) (2cosh(u/2))^{-k}`, one Gamma integral.
* `dilation_spectral_measure`, `dil_spectral_measure`: there is exactly one finite measure `μ` on
  the line with `∫ e^{iuξ} dμ(ξ) = ⟨v, π(u) v⟩ / ⟨v, v⟩` for all `u`, and it is
  `(2^k/2π) σ̂(ξ) dξ`.

In the variable `t = log s` the dilations are translations, and `Γ(k/2 - iξ)` is the Fourier
transform of the vector `e^{kt/2} exp(-e^t)`. This is where `|Γ(k/2+iξ)|²` comes from. The proof
here uses the Fourier transform of `(2cosh(u/2))^{-k}` from `EichlerKernel`, the inversion formula,
and the theorem that a finite measure is determined by its characteristic function.
-/
import EichlerKernel.Symbol
import MeasureDeformation.Liouville
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

namespace MeasureDeformation

open MeasureTheory Filter Topology Set
open EichlerKernel (ptFun symb two_cosh_pos)
open scoped InnerProductSpace ComplexConjugate

/-! ### The Laplace model and the dilations -/

/-- The Hilbert space `L²((0,∞), s^{k-1} ds)` of the Laplace model, with complex values. The measure
is the Petersson measure for `k + 1`. -/
abbrev LapSpace (k : ℝ) : Type := Lp ℂ 2 (petersson (k + 1))

/-- The translation `g ↦ g(· + u)` on `L²(ℝ)`. -/
noncomputable def shiftL (u : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun t : ℝ => t + u) (measurePreserving_add_right volume u)

lemma shiftL_ae (u : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    shiftL u g =ᵐ[volume] fun t => g (t + u) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_add_right volume u)

lemma shiftL_shiftL (u u' : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    shiftL u (shiftL u' g) = shiftL (u + u') g := by
  refine Lp.ext ?_
  have h := (measurePreserving_add_right volume u).quasiMeasurePreserving.ae (shiftL_ae u' g)
  filter_upwards [shiftL_ae u (shiftL u' g), shiftL_ae (u + u') g, h] with t h1 h2 h3
  rw [h1, h2, h3, add_assoc]

lemma shiftL_zero (g : Lp ℂ 2 (volume : Measure ℝ)) : shiftL 0 g = g := by
  refine Lp.ext ?_
  filter_upwards [shiftL_ae 0 g] with t h
  rw [h, add_zero]

/-- The translations as unitary operators. -/
noncomputable def shiftU (u : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearIsometryEquiv.ofSurjective (shiftL u) fun g =>
    ⟨shiftL (-u) g, by rw [shiftL_shiftL, add_neg_cancel, shiftL_zero]⟩

/-- The dilation `(π(u) f)(s) = e^{ku/2} f(e^u s)`, a unitary operator on `L²((0,∞), s^{k-1} ds)`.
It is defined as a translation in the variable `t = log s`; the formula is `dil_apply`. -/
noncomputable def dil (k u : ℝ) : LapSpace k ≃ₗᵢ[ℂ] LapSpace k :=
  (lioU ℂ (k + 1)).trans ((shiftU u).trans (lioU ℂ (k + 1)).symm)

/-- `(π(u) f)(s) = e^{ku/2} f(e^u s)`. -/
theorem dil_apply (k u : ℝ) (f : LapSpace k) :
    dil k u f =ᵐ[petersson (k + 1)] fun s => (Real.exp (k * u / 2) : ℂ) * f (Real.exp u * s) := by
  refine (lioU_symm_apply (k + 1) (shiftL u (lioU ℂ (k + 1) f))).trans ?_
  rw [EventuallyEq, ae_petersson]
  have h := (measurePreserving_add_right volume u).quasiMeasurePreserving.ae
    (lioU_apply (k + 1) f)
  filter_upwards [shiftL_ae u (lioU ℂ (k + 1) f), h] with t h1 h2
  rw [Real.log_exp, h1, h2, smul_smul, ← Real.exp_add, Complex.real_smul, add_comm t u,
    Real.exp_add u t]
  congr 3; ring

/-- The dilations are a one-parameter group. -/
theorem dil_add (k u u' : ℝ) (f : LapSpace k) : dil k (u + u') f = dil k u (dil k u' f) := by
  change (lioU ℂ (k + 1)).symm (shiftL (u + u') (lioU ℂ (k + 1) f)) =
    (lioU ℂ (k + 1)).symm (shiftL u (lioU ℂ (k + 1)
      ((lioU ℂ (k + 1)).symm (shiftL u' (lioU ℂ (k + 1) f)))))
  rw [LinearIsometryEquiv.apply_symm_apply, shiftL_shiftL]

/-- The group of the dilations is strongly continuous. -/
theorem dil_continuous (k : ℝ) (f : LapSpace k) : Continuous fun u => dil k u f := by
  refine (lioU ℂ (k + 1)).symm.continuous.comp ?_
  exact Continuous.compMeasurePreservingLp (f := fun _ : ℝ => lioU ℂ (k + 1) f)
    (g := fun u : ℝ => (⟨fun t => t + u, by fun_prop⟩ : C(ℝ, ℝ))) continuous_const
    (ContinuousMap.continuous_of_continuous_uncurry _ (by dsimp [Function.uncurry]; fun_prop))
    (fun u => measurePreserving_add_right volume u) (by simp)

/-! ### The lowest-weight vector -/

lemma integral_lap (k : ℝ) (f : ℝ → ℂ) :
    ∫ s, f s ∂petersson (k + 1) = ∫ s in Ioi 0, ((s ^ (k - 1) : ℝ) : ℂ) * f s := by
  rw [integral_petersson_eq]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  rw [Complex.real_smul]
  congr 3; ring

/-- `∫_0^∞ s^{k-1} e^{-rs} ds = Γ(k) r^{-k}`. -/
lemma integral_lap_exp {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    ∫ s in Ioi (0 : ℝ), s ^ (k - 1) * Real.exp (-(r * s)) = Real.Gamma k * r ^ (-k) := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hk hr, one_div, Real.inv_rpow hr.le,
    Real.rpow_neg hr.le, mul_comm]

lemma memLp_lapVec {k : ℝ} (hk : 0 < k) :
    MemLp (fun s : ℝ => (Real.exp (-s) : ℂ)) 2 (petersson (k + 1)) := by
  have hm : AEStronglyMeasurable (fun s : ℝ => (Real.exp (-s) : ℂ)) (petersson (k + 1)) :=
    (by fun_prop : Continuous fun s : ℝ => (Real.exp (-s) : ℂ)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm, petersson,
    integrable_withDensity_iff_integrable_smul₀' (by fun_prop) (.of_forall fun _ => by simp)]
  have h1 := Real.GammaIntegral_convergent hk
  have h2 : IntegrableOn (fun s : ℝ => s ^ (k - 1) * Real.exp (-(2 * s))) (Ioi 0) := by
    by_contra h
    have h3 := integral_lap_exp hk two_pos
    rw [integral_undef h] at h3
    exact (mul_pos (Real.Gamma_pos_of_pos hk) (Real.rpow_pos_of_pos two_pos _)).ne h3
  refine IntegrableOn.congr_fun h2 (fun s hs => ?_) measurableSet_Ioi
  have hs : 0 < s := hs
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hs.le _), Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 2 <;> push_cast <;> ring

/-- The lowest-weight vector of the Laplace model, `v(s) = e^{-s}`. -/
noncomputable def lapVec {k : ℝ} (hk : 0 < k) : LapSpace k := (memLp_lapVec hk).toLp _

/-- `e^{ku/2} (1 + e^u)^{-k} = (2cosh(u/2))^{-k}`. -/
lemma exp_mul_rpow (k u : ℝ) :
    Real.exp (k * u / 2) * (1 + Real.exp u) ^ (-k) = ptFun k u := by
  have h1 : 1 + Real.exp u = Real.exp (u / 2) * (2 * Real.cosh (u / 2)) := by
    rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero, mul_add, ← Real.exp_add, ← Real.exp_add]
    simp [add_comm]
  rw [h1, Real.mul_rpow (Real.exp_pos _).le (two_cosh_pos _).le, ← Real.exp_mul, ← mul_assoc,
    ← Real.exp_add, show k * u / 2 + u / 2 * -k = 0 by ring, Real.exp_zero, one_mul, ptFun]

/-- **The matrix coefficient of the dilations in the lowest-weight vector**, in the Laplace model
and for every `k > 0`: `⟨v, π(u) v⟩ = Γ(k) (2cosh(u/2))^{-k}`. In particular
`‖v‖² = Γ(k) 2^{-k}`. -/
theorem inner_dil_lapVec {k : ℝ} (hk : 0 < k) (u : ℝ) :
    ⟪lapVec hk, dil k u (lapVec hk)⟫_ℂ =
      ((Real.Gamma k * (2 * Real.cosh (u / 2)) ^ (-k) : ℝ) : ℂ) := by
  have hv := (memLp_lapVec hk).coeFn_toLp
  have hv' : ∀ᵐ s ∂petersson (k + 1), (lapVec hk : ℝ → ℂ) (Real.exp u * s) =
      (Real.exp (-(Real.exp u * s)) : ℂ) := by
    rw [ae_petersson]
    have h := (measurePreserving_add_right volume u).quasiMeasurePreserving.ae
      ((ae_petersson (k + 1)).1 hv)
    filter_upwards [h] with t ht
    rw [← Real.exp_add, add_comm u t]
    exact ht
  rw [L2.inner_def]
  have h1 : ∫ s, ⟪(lapVec hk : ℝ → ℂ) s, (dil k u (lapVec hk) : ℝ → ℂ) s⟫_ℂ ∂petersson (k + 1) =
      ∫ s, ((Real.exp (k * u / 2) * Real.exp (-((1 + Real.exp u) * s)) : ℝ) : ℂ)
        ∂petersson (k + 1) := by
    refine integral_congr_ae ?_
    filter_upwards [hv, hv', dil_apply k u (lapVec hk)] with s h2 h3 h4
    rw [h4, h3, lapVec, h2, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, mul_assoc, ← Real.exp_add]
    congr 3; ring
  rw [h1, integral_lap]
  have h2 : ∫ s in Ioi (0 : ℝ), ((s ^ (k - 1) : ℝ) : ℂ) *
      ((Real.exp (k * u / 2) * Real.exp (-((1 + Real.exp u) * s)) : ℝ) : ℂ) =
      ((Real.exp (k * u / 2) * ∫ s in Ioi (0 : ℝ), s ^ (k - 1) *
        Real.exp (-((1 + Real.exp u) * s)) : ℝ) : ℂ) := by
    rw [← integral_const_mul, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [← Complex.ofReal_mul]
    congr 1; ring
  rw [h2, integral_lap_exp hk (by positivity)]
  have h3 := exp_mul_rpow k u
  rw [ptFun] at h3
  rw [← h3]
  congr 1; ring

/-! ### The Lie algebra in the Laplace model -/

/-- The operator of `H = (1, 0; 0, -1)` in the Laplace model, `f ↦ -(2 s f' + k f)`. On holomorphic
functions it is `F ↦ 2τF' + kF`. It is `-2` times the generator of the dilations. -/
noncomputable def lapH (k : ℝ) (f : ℝ → ℂ) (s : ℝ) : ℂ := -(2 * s * deriv f s + k * f s)

/-- The operator of `E = (0, 1; 0, 0)` in the Laplace model, `f ↦ i s f`. On holomorphic functions
it is `F ↦ F'`. -/
noncomputable def lapE (f : ℝ → ℂ) (s : ℝ) : ℂ := Complex.I * s * f s

/-- The operator of `F = (0, 0; 1, 0)` in the Laplace model, `f ↦ i (s f'' + k f')`. On holomorphic
functions it is `F ↦ -(τ²F' + kτF)`. -/
noncomputable def lapF (k : ℝ) (f : ℝ → ℂ) (s : ℝ) : ℂ :=
  Complex.I * (s * deriv (deriv f) s + k * deriv f s)

/-- **The Lie algebra in the Laplace model.** For a smooth function `f` the three operators satisfy
`[H, E] = -2E`, `[H, F] = 2F`, `[E, F] = -H`, the relations of `sl(2, ℝ)` for a right action. -/
theorem lap_relations (k : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ 3 f) (s : ℝ) :
    lapH k (lapE f) s - lapE (lapH k f) s = -(2 * lapE f s) ∧
    lapH k (lapF k f) s - lapF k (lapH k f) s = 2 * lapF k f s ∧
    lapE (lapF k f) s - lapF k (lapE f) s = -lapH k f s := by
  have d0 : ∀ s, HasDerivAt f (deriv f s) s := fun s =>
    (hf.differentiable (by norm_num) s).hasDerivAt
  have hf1 : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv (n := 2).1 hf).2.2
  have d1 : ∀ s, HasDerivAt (deriv f) (deriv (deriv f) s) s := fun s =>
    (hf1.differentiable (by norm_num) s).hasDerivAt
  have hf2 : ContDiff ℝ 1 (deriv (deriv f)) := (contDiff_succ_iff_deriv (n := 1).1 hf1).2.2
  have d2 : ∀ s, HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) s) s := fun s =>
    (hf2.differentiable (by norm_num) s).hasDerivAt
  have hs : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := fun s =>
    Complex.ofRealCLM.hasDerivAt
  have eE : ∀ s, HasDerivAt (lapE f) (Complex.I * f s + Complex.I * s * deriv f s) s := fun s =>
    (((hs s).const_mul Complex.I).mul (d0 s)).congr_deriv (by ring)
  have eE' : deriv (lapE f) = fun s : ℝ => Complex.I * f s + Complex.I * s * deriv f s :=
    funext fun s => (eE s).deriv
  have eE2 : ∀ s, HasDerivAt (deriv (lapE f))
      (2 * Complex.I * deriv f s + Complex.I * s * deriv (deriv f) s) s := fun s => by
    rw [eE']
    exact (((d0 s).const_mul Complex.I).add (((hs s).const_mul Complex.I).mul (d1 s))).congr_deriv
      (by ring)
  have eH : ∀ s, HasDerivAt (lapH k f)
      (-((2 + k) * deriv f s + 2 * s * deriv (deriv f) s)) s := fun s =>
    ((((hs s).const_mul 2).mul (d1 s)).add ((d0 s).const_mul (k : ℂ))).neg.congr_deriv (by ring)
  have eH' : deriv (lapH k f) = fun s : ℝ => -((2 + k) * deriv f s + 2 * s * deriv (deriv f) s) :=
    funext fun s => (eH s).deriv
  have eH2 : ∀ s, HasDerivAt (deriv (lapH k f))
      (-((4 + k) * deriv (deriv f) s + 2 * s * deriv (deriv (deriv f)) s)) s := fun s => by
    rw [eH']
    exact (((d1 s).const_mul (2 + k : ℂ)).add (((hs s).const_mul 2).mul (d2 s))).neg.congr_deriv
      (by ring)
  have eF : ∀ s, HasDerivAt (lapF k f)
      (Complex.I * ((1 + k) * deriv (deriv f) s + s * deriv (deriv (deriv f)) s)) s := fun s =>
    ((((hs s).mul (d2 s)).add ((d1 s).const_mul (k : ℂ))).const_mul Complex.I).congr_deriv (by ring)
  refine ⟨?_, ?_, ?_⟩
  · rw [lapH, (eE s).deriv]; simp only [lapE, lapH]; ring
  · have e : lapF k (lapH k f) s = Complex.I *
        (s * (-((4 + k) * deriv (deriv f) s + 2 * s * deriv (deriv (deriv f)) s)) +
          k * (-((2 + k) * deriv f s + 2 * s * deriv (deriv f) s))) := by
      rw [lapF, (eH2 s).deriv, (eH s).deriv]
    rw [e, lapH, (eF s).deriv]; simp only [lapF]; ring
  · rw [lapF, (eE2 s).deriv, (eE s).deriv]; simp only [lapE, lapF, lapH]
    linear_combination (-(2 * s * deriv f s + k * f s)) * Complex.I_sq

/-- **`e^{-s}` is the lowest-weight vector** of the Laplace model, of weight `k`: the generator
`E - F` of the rotations acts on it by `ik`, and the lowering operator `½(H + i(E + F))` annihilates
it. The third formula says that the dilations `π(u)` are generated by `-H/2`. -/
theorem lapVec_weight (k s : ℝ) :
    (lapE (fun s => (Real.exp (-s) : ℂ)) s - lapF k (fun s => (Real.exp (-s) : ℂ)) s =
      Complex.I * k * Real.exp (-s)) ∧
    (lapH k (fun s => (Real.exp (-s) : ℂ)) s + Complex.I *
      (lapE (fun s => (Real.exp (-s) : ℂ)) s + lapF k (fun s => (Real.exp (-s) : ℂ)) s) = 0) ∧
    ∀ {f : ℝ → ℂ}, DifferentiableAt ℝ f s →
      HasDerivAt (fun u : ℝ => (Real.exp (k * u / 2) : ℂ) * f (Real.exp u * s))
        (-(lapH k f s) / 2) 0 := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (Real.exp (-s) : ℂ)) (-(Real.exp (-s) : ℂ)) s :=
    fun s => by
      have := ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).ofReal_comp
      refine this.congr_deriv ?_
      push_cast; ring
  have h2 : deriv (fun s : ℝ => (Real.exp (-s) : ℂ)) = fun s => -(Real.exp (-s) : ℂ) :=
    funext fun s => (h1 s).deriv
  have h3 : deriv (deriv fun s : ℝ => (Real.exp (-s) : ℂ)) s = Real.exp (-s) := by
    rw [h2]
    exact (h1 s).neg.deriv.trans (neg_neg _)
  refine ⟨?_, ?_, fun {f} hf => ?_⟩
  · rw [lapE, lapF, h3, h2]; ring
  · rw [lapH, lapE, lapF, h3, h2]
    linear_combination ((2 * s - k) * (Real.exp (-s) : ℂ)) * Complex.I_sq
  · have e1 : HasDerivAt (fun u : ℝ => (Real.exp (k * u / 2) : ℂ)) (k / 2 : ℂ) 0 := by
      have : HasDerivAt (fun u : ℝ => Real.exp (k * u / 2)) (Real.exp (k * 0 / 2) * (k / 2)) 0 := by
        refine (HasDerivAt.exp ?_)
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul k).div_const 2
      refine this.ofReal_comp.congr_deriv ?_
      simp
    have e2 : HasDerivAt (fun u : ℝ => Real.exp u * s) s 0 := by
      simpa using (Real.hasDerivAt_exp 0).mul_const s
    have e3 : HasDerivAt f (deriv f s) (Real.exp 0 * s) := by
      rw [Real.exp_zero, one_mul]; exact hf.hasDerivAt
    refine (e1.mul (e3.scomp (0 : ℝ) e2)).congr_deriv ?_
    simp only [Function.comp, mul_zero, zero_div, Real.exp_zero, one_mul, Complex.ofReal_one, lapH,
      Complex.real_smul]
    ring

/-! ### The spectral measure -/

lemma continuous_symb {k : ℝ} (hk : 0 < k) : Continuous (symb k) := by
  have h1 : ∀ s : ℝ, (k / 2 + s * Complex.I : ℂ).re = k / 2 := fun s => by
    simp [← Complex.ofReal_ofNat]
  refine ((continuous_iff_continuousAt.2 fun s => ?_).norm.pow 2).div_const _
  refine ContinuousAt.comp (f := fun s : ℝ => (k / 2 + s * Complex.I : ℂ))
    (Complex.differentiableAt_Gamma _ fun m h => ?_).continuousAt (by fun_prop)
  have h3 := h1 s
  rw [h, Complex.neg_re, Complex.natCast_re] at h3
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  linarith

lemma integrable_symb {k : ℝ} (hk : 0 < k) : Integrable (symb k) := by
  have h1 : Integrable fun ξ : ℝ => Real.exp (-(Real.log 2) * |ξ|) := by
    have h2 : IntegrableOn (fun ξ : ℝ => Real.exp (-(Real.log 2) * |ξ|)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := -Real.log 2) (by simp [Real.log_pos]) 0).congr_fun
        (fun x hx => by simp only; rw [abs_of_pos hx]) measurableSet_Ioi
    have h3 := h2.comp_neg
    simp only [abs_neg, Set.neg_Ioi, neg_zero] at h3
    rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ))]
    exact h3.union ((integrableOn_Ici_iff_integrableOn_Ioi).2 h2)
  refine ((h1.const_mul (2 ^ (k / 2))).mul_const (symb k 0)).mono'
    (continuous_symb hk).aestronglyMeasurable (.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (EichlerKernel.symb_pos hk ξ).le]
  refine (EichlerKernel.symb_le_two_rpow hk ξ).trans (le_of_eq ?_)
  rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_def_of_pos two_pos (-|ξ|)]
  congr 3; ring

/-- The inversion formula: `(2cosh(u/2))^{-k} = (1/2π) ∫ σ̂(ξ) e^{iuξ} dξ`. -/
theorem ptFun_eq_integral {k : ℝ} (hk : 0 < k) (u : ℝ) : (ptFun k u : ℂ) =
    (1 / (2 * Real.pi) : ℝ) * ∫ ξ : ℝ, Complex.exp (u * ξ * Complex.I) * (symb k ξ : ℂ) := by
  have hF : ∀ v, FourierTransform.fourier (fun u => (ptFun k u : ℂ)) v =
      (symb k (2 * Real.pi * v) : ℂ) := fun v => by
    rw [Real.fourier_real_eq_integral_exp_smul, ← EichlerKernel.integral_ptFun_exp hk]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [smul_eq_mul]
    rw [mul_comm]
    congr 2; push_cast; ring
  have hFi : Integrable (FourierTransform.fourier fun u => (ptFun k u : ℂ)) := by
    rw [show FourierTransform.fourier (fun u => (ptFun k u : ℂ)) = _ from funext hF]
    exact ((integrable_symb hk).comp_mul_left' Real.two_pi_pos.ne').ofReal
  have h1 := (EichlerKernel.integrable_ptFun hk).ofReal.fourierInv_fourier_eq hFi (v := u)
    (Complex.continuous_ofReal.comp (EichlerKernel.continuous_ptFun k)).continuousAt
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h1
  have h3 := Measure.integral_comp_mul_left
    (fun ξ : ℝ => Complex.exp (u * ξ * Complex.I) * (symb k ξ : ℂ)) (2 * Real.pi)
  rw [abs_of_pos (by positivity), Complex.real_smul] at h3
  rw [one_div, ← h3]
  refine h1.symm.trans (integral_congr_ae (.of_forall fun v => ?_))
  simp only [hF, smul_eq_mul]
  congr 2; push_cast; ring

/-- The measure `(2^k/2π) σ̂(ξ) dξ`. -/
noncomputable def dilMeasure (k : ℝ) : Measure ℝ :=
  volume.withDensity fun ξ => ENNReal.ofReal (2 ^ k / (2 * Real.pi) * symb k ξ)

lemma isFiniteMeasure_dilMeasure {k : ℝ} (hk : 0 < k) : IsFiniteMeasure (dilMeasure k) :=
  isFiniteMeasure_withDensity_ofReal ((integrable_symb hk).const_mul _).2

lemma charFun_dilMeasure {k : ℝ} (hk : 0 < k) (u : ℝ) :
    charFun (dilMeasure k) u = ((Real.cosh (u / 2) ^ (-k) : ℝ) : ℂ) := by
  rw [charFun_apply_real, dilMeasure, integral_withDensity_eq_integral_toReal_smul₀
    ((continuous_symb hk).measurable.const_mul _).ennreal_ofReal.aemeasurable
    (.of_forall fun _ => by simp)]
  have h1 : ∀ ξ : ℝ, (ENNReal.ofReal (2 ^ k / (2 * Real.pi) * symb k ξ)).toReal •
      Complex.exp (u * ξ * Complex.I) =
      ((2 ^ k / (2 * Real.pi) : ℝ) : ℂ) * (Complex.exp (u * ξ * Complex.I) * (symb k ξ : ℂ)) :=
    fun ξ => by
      rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (EichlerKernel.symb_pos hk ξ).le),
        Complex.real_smul]
      push_cast; ring
  simp_rw [h1]
  rw [integral_const_mul]
  have h2 := ptFun_eq_integral hk u
  have h3 : ((2 ^ k / (2 * Real.pi) : ℝ) : ℂ) = ((2 ^ k : ℝ) : ℂ) * (1 / (2 * Real.pi) : ℝ) := by
    rw [← Complex.ofReal_mul]; congr 1; ring
  rw [h3, mul_assoc, ← h2, ← Complex.ofReal_mul, ptFun,
    Real.mul_rpow two_pos.le (Real.cosh_pos _).le, ← mul_assoc, ← Real.rpow_add two_pos]
  simp

/-- **The spectral measure**: there is exactly one finite measure `μ` on `ℝ` with
`∫ e^{iuξ} dμ(ξ) = cosh(u/2)^{-k}` for all `u`, and it is `(2^k/2π) σ̂(ξ) dξ`, where
`σ̂(ξ) = |Γ(k/2+iξ)|²/Γ(k)`. -/
theorem dilation_spectral_measure {k : ℝ} (hk : 0 < k) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∀ u : ℝ, ∫ ξ, Complex.exp (u * ξ * Complex.I) ∂μ = ((Real.cosh (u / 2) ^ (-k) : ℝ) : ℂ)) ↔
      μ = dilMeasure k := by
  have := isFiniteMeasure_dilMeasure hk
  simp_rw [← charFun_apply_real, ← charFun_dilMeasure hk]
  exact ⟨fun h => Measure.ext_of_charFun (funext h), fun h u => by rw [h]⟩

/-- **Section 1.2: the symbol is the spectral density of the dilations in the lowest-weight
vector**, in the Laplace model `L²((0,∞), s^{k-1} ds)`, for every `k > 0`. A finite measure `μ`
satisfies `⟨v, π(u) v⟩ = ‖v‖² ∫ e^{iuξ} dμ(ξ)` for all `u`, with `v = e^{-s}` and
`(π(u) f)(s) = e^{ku/2} f(e^u s)`, if and only if `μ = (2^k/2π) σ̂(ξ) dξ`. -/
theorem dil_spectral_measure {k : ℝ} (hk : 0 < k) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∀ u : ℝ, ⟪lapVec hk, dil k u (lapVec hk)⟫_ℂ =
      ((‖lapVec hk‖ ^ 2 : ℝ) : ℂ) * ∫ ξ, Complex.exp (u * ξ * Complex.I) ∂μ) ↔
      μ = dilMeasure k := by
  rw [← dilation_spectral_measure hk μ]
  have h0 := Real.Gamma_pos_of_pos hk
  have hn : ((‖lapVec hk‖ ^ 2 : ℝ) : ℂ) = ((Real.Gamma k * 2 ^ (-k) : ℝ) : ℂ) := by
    have h1 := inner_dil_lapVec hk 0
    have h2 : dil k 0 (lapVec hk) = lapVec hk := by
      change (lioU ℂ (k + 1)).symm (shiftL 0 (lioU ℂ (k + 1) (lapVec hk))) = _
      rw [shiftL_zero, LinearIsometryEquiv.symm_apply_apply]
    rw [h2, inner_self_eq_norm_sq_to_K, zero_div, Real.cosh_zero, mul_one] at h1
    rw [← h1]; push_cast; rfl
  refine forall_congr' fun u => ?_
  have hc : ((Real.Gamma k * 2 ^ (-k) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  rw [inner_dil_lapVec hk, hn, Real.mul_rpow two_pos.le (Real.cosh_pos _).le, ← mul_assoc,
    Complex.ofReal_mul (Real.Gamma k * 2 ^ (-k)), mul_right_inj' hc, eq_comm]

end MeasureDeformation
