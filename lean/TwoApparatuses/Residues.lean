/-
"Two Apparatuses", Theorem 6.6: the residue term. The paper defines `𝓡_{θ,Φ}(X)` as the contribution
of the poles of `Φ̂(s) X^s ζ(s) P_θ(s)` that lie to the right of the line `Re s = σ`, `-1 < σ < 0`,
where `P_θ(s) = Σ sin(2πnθ) n^{-s}`, and gives it explicitly. This file computes the residues.

`P_θ` is Mathlib's `sinZeta`, an entire function. Its values `P_θ(1) = π(1/2-θ)` and
`P_θ(0) = (1/2) cot πθ` come from `Γ(s) P_θ(s) = ∫_0^∞ κ(t) t^{s-1} dt`, `Re s > 0`, with
`κ(t) = Σ_n sin(2πnθ) e^{-nt} = (1/2) sin(2πθ)/(cosh t - cos 2πθ)`. The continuation of `Φ̂` to
`Re s > -1` is `Φ(0) Γ(s)` plus the transform of `Φ(t) - Φ(0) e^{-t}`. The functional equation of
`ζ(s) P_θ(s)` in the paper's proof is derived from Mathlib's at the end of the file.
-/
import TwoApparatuses.Bessel
import TwoApparatuses.TestFunctions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.LSeries.HurwitzZeta
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace TwoApparatuses

open Complex MeasureTheory Set Filter Topology SchwartzMap HurwitzZeta
open scoped Real

/-! ### The continuation of a Mellin transform -/

/-- The function `f(t) - f(0) e^{-t}`. -/
noncomputable def subExp (f : ℝ → ℂ) (t : ℝ) : ℂ := f t - f 0 * (Real.exp (-t) : ℂ)

section Continuation

variable {f : ℝ → ℂ}

lemma subExp_isBigO (hO : ∀ r : ℝ, f =O[atTop] fun t => t ^ (-r)) (r : ℝ) :
    subExp f =O[atTop] fun t => t ^ (-r) := by
  refine (hO r).sub (Asymptotics.IsBigO.const_mul_left ?_ _)
  have h := (isLittleO_exp_neg_mul_rpow_atTop one_pos (-r)).isBigO
  refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_bound 1 (.of_forall fun t => ?_)) h
  rw [norm_real]; simp

lemma subExp_isBigO_zero (hf : Differentiable ℝ f) :
    subExp f =O[𝓝[>] 0] fun t => t ^ (-(-1 : ℝ)) := by
  have hd : DifferentiableAt ℝ (subExp f) 0 := by
    unfold subExp
    have h1 : Differentiable ℝ fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ) := fun t =>
      ((Real.differentiable_exp.comp differentiable_neg) t).hasDerivAt.ofReal_comp.differentiableAt
    exact (hf 0).sub ((h1 0).const_mul _)
  have h0 : subExp f 0 = 0 := by simp [subExp]
  have h2 := hd.isBigO_sub
  rw [h0] at h2
  refine (h2.mono nhdsWithin_le_nhds).congr' (.of_forall fun t => by simp) ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp

lemma continuous_subExp (hf : Differentiable ℝ f) : Continuous (subExp f) := by
  have := hf.continuous
  unfold subExp
  fun_prop

/-- The Mellin transform of `f(t) - f(0) e^{-t}` is holomorphic for `Re s > -1`. -/
lemma differentiableAt_mellin_subExp (hf : Differentiable ℝ f)
    (hO : ∀ r : ℝ, f =O[atTop] fun t => t ^ (-r)) {s : ℂ} (hs : -1 < s.re) :
    DifferentiableAt ℂ (mellin (subExp f)) s :=
  mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1)
    ((continuous_subExp hf).locallyIntegrable.locallyIntegrableOn _)
    (subExp_isBigO hO _) (lt_add_one _) (subExp_isBigO_zero hf) hs

/-- `f̂(s) = f(0) Γ(s) + (f - f(0) e^{-t})^(s)` for `Re s > 0`. -/
lemma mellin_eq_continuation (hf : Differentiable ℝ f)
    (hO : ∀ r : ℝ, f =O[atTop] fun t => t ^ (-r)) {s : ℂ} (hs : 0 < s.re) :
    mellin f s = f 0 * Gamma s + mellin (subExp f) s := by
  have h1 : MellinConvergent (subExp f) s :=
    mellinConvergent_of_isBigO_rpow (a := s.re + 1)
      ((continuous_subExp hf).locallyIntegrable.locallyIntegrableOn _)
      (subExp_isBigO hO _) (lt_add_one _) (subExp_isBigO_zero hf) (by linarith)
  have h2 : HasMellin (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) s (Gamma s) := by
    refine ⟨?_, ?_⟩
    · have := GammaIntegral_convergent hs
      refine this.congr (.of_forall fun t => ?_)
      simp only [smul_eq_mul]; ring
    · rw [Gamma_eq_integral hs, GammaIntegral_eq_mellin]
  have h3 := (hasMellin_add (h2.1.const_smul (f 0)) h1).2
  have h4 := (hasMellin_const_smul h2.1 (f 0)).2
  have h5 : (fun t => f 0 • ((Real.exp (-t) : ℝ) : ℂ) + subExp f t) = f := by
    funext t; simp [subExp]
  rw [h5, h4, h2.2] at h3
  exact h3

end Continuation

/-! ### The function `P_θ` -/

variable {θ : ℝ}

/-- `κ(t) = (1/2) sin(2πθ)/(cosh t - cos 2πθ)`. -/
noncomputable def kap (θ t : ℝ) : ℝ :=
  Real.sin (2 * π * θ) / (2 * (Real.cosh t - Real.cos (2 * π * θ)))

lemma cos_lt_one (h0 : 0 < θ) (h1 : θ < 1) : Real.cos (2 * π * θ) < 1 := by
  have hπ := Real.pi_pos
  refine lt_of_le_of_ne (Real.cos_le_one _) fun h => ?_
  rw [Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith) (by nlinarith)] at h
  exact absurd h (by positivity)

lemma kap_den_pos (h0 : 0 < θ) (h1 : θ < 1) (t : ℝ) :
    0 < Real.cosh t - Real.cos (2 * π * θ) := by
  linarith [cos_lt_one h0 h1, Real.one_le_cosh t]

/-- `q = e^{2πiθ - t}`. -/
noncomputable def qt (θ t : ℝ) : ℂ := exp (2 * π * θ * I - t)

lemma qt_re (θ t : ℝ) : (qt θ t).re = Real.exp (-t) * Real.cos (2 * π * θ) := by
  rw [qt, exp_re]; simp

lemma qt_im (θ t : ℝ) : (qt θ t).im = Real.exp (-t) * Real.sin (2 * π * θ) := by
  rw [qt, exp_im]; simp

/-- `κ(t) = Im (1/(1-q))`. -/
lemma im_inv_one_sub_qt (h0 : 0 < θ) (h1 : θ < 1) (t : ℝ) : ((1 - qt θ t)⁻¹).im = kap θ t := by
  have hd := kap_den_pos h0 h1 t
  have h2 : normSq (1 - qt θ t) =
      2 * Real.exp (-t) * (Real.cosh t - Real.cos (2 * π * θ)) := by
    rw [normSq_apply, sub_re, sub_im, one_re, one_im, qt_re, qt_im, Real.cosh_eq]
    have e1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    linear_combination Real.exp (-t) ^ 2 * Real.sin_sq_add_cos_sq (2 * π * θ) - e1
  rw [inv_im, h2, sub_im, one_im, qt_im, kap]
  have := (Real.exp_pos (-t)).ne'
  field_simp
  ring

lemma norm_qt (θ t : ℝ) : ‖qt θ t‖ = Real.exp (-t) := by
  rw [qt, norm_exp]; simp

/-- `Σ_n sin(2πnθ) e^{-nt} = κ(t)` for `t > 0`. -/
lemma hasSum_kap (h0 : 0 < θ) (h1 : θ < 1) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => ((Real.sin (2 * π * θ * n) : ℝ) : ℂ) * (Real.exp (-(n : ℝ) * t) : ℝ))
      (kap θ t : ℂ) := by
  have h2 : ‖qt θ t‖ < 1 := by rw [norm_qt, Real.exp_lt_one_iff]; linarith
  have h3 := (hasSum_geometric_of_norm_lt_one h2).mapL imCLM
  simp only [imCLM_apply, im_inv_one_sub_qt h0 h1] at h3
  have h4 : ∀ n : ℕ, (qt θ t ^ n).im = Real.sin (2 * π * θ * n) * Real.exp (-(n : ℝ) * t) := by
    intro n
    have e1 : qt θ t ^ n = exp (((2 * π * θ * n : ℝ) : ℂ) * I - ((n * t : ℝ) : ℂ)) := by
      rw [qt, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [e1, exp_im]
    simp [mul_comm]
  simp only [h4] at h3
  exact_mod_cast h3

lemma differentiable_kap (h0 : 0 < θ) (h1 : θ < 1) :
    Differentiable ℝ fun t => (kap θ t : ℂ) := by
  have h2 : Differentiable ℝ (kap θ) := by
    unfold kap
    exact (differentiable_const _).div
      ((Real.differentiable_cosh.sub_const _).const_mul 2)
      fun t => (mul_pos two_pos (kap_den_pos h0 h1 t)).ne'
  exact fun t => (h2 t).hasDerivAt.ofReal_comp.differentiableAt

lemma kap_isBigO (h0 : 0 < θ) (h1 : θ < 1) (r : ℝ) :
    (fun t => (kap θ t : ℂ)) =O[atTop] fun t => t ^ (-r) := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop one_pos (-r)).isBigO
  refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_bound 2 ?_) h
  filter_upwards [eventually_ge_atTop (Real.log 4)] with t ht
  have hd := kap_den_pos h0 h1 t
  have h2 : 4 ≤ Real.exp t := by rwa [← Real.log_le_iff_le_exp (by norm_num)]
  have h3 : Real.exp t / 4 ≤ Real.cosh t - Real.cos (2 * π * θ) := by
    rw [Real.cosh_eq]
    have := Real.cos_le_one (2 * π * θ)
    have := Real.exp_pos (-t)
    linarith
  rw [norm_real, kap, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (Real.cosh t - _)),
    Real.norm_of_nonneg (Real.exp_pos _).le, div_le_iff₀ (by positivity)]
  have h4 : Real.exp (-1 * t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h5 : ‖Real.sin (2 * π * θ)‖ ≤ 1 := Real.abs_sin_le_one _
  nlinarith [mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-1 * t)).le]

/-- `Γ(s) P_θ(s) = ∫_0^∞ κ(t) t^{s-1} dt` for `Re s > 0`. -/
lemma Gamma_mul_sinZeta (h0 : 0 < θ) (h1 : θ < 1) {s : ℂ} (hs : 0 < s.re) :
    Gamma s * sinZeta θ s = mellin (fun t => (kap θ t : ℂ)) s := by
  -- the series, for `Re s > 1`
  have hser : ∀ s : ℂ, 1 < s.re →
      Gamma s * sinZeta θ s = mellin (fun t => (kap θ t : ℂ)) s := by
    intro s hs
    have h2 := hasSum_mellin (a := fun n : ℕ => ((Real.sin (2 * π * θ * n) : ℝ) : ℂ))
      (p := fun n => (n : ℝ)) (F := fun t => (kap θ t : ℂ)) (s := s) (fun n => ?_) (by linarith)
      (fun t ht => hasSum_kap h0 h1 ht) ?_
    · have h3 := (hasSum_nat_sinZeta θ hs).mul_left (Gamma s)
      refine h3.unique (h2.congr_fun fun n => ?_)
      push_cast; ring
    · rcases Nat.eq_zero_or_pos n with h | h
      · left; simp [h]
      · right; exact_mod_cast h
    · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
        (Real.summable_one_div_nat_rpow.2 hs)
      rw [norm_real]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  -- both sides are holomorphic for `Re s > 0`
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have hc : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have a1 : AnalyticOnNhd ℂ (fun s => Gamma s * sinZeta θ s) {s : ℂ | 0 < s.re} := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) ho
    refine ((differentiableAt_Gamma s fun m h => ?_).mul
      (differentiableAt_sinZeta θ s)).differentiableWithinAt
    have hs' : 0 < s.re := hs
    rw [h] at hs'
    simp at hs'
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have a2 : AnalyticOnNhd ℂ (mellin fun t => (kap θ t : ℂ)) {s : ℂ | 0 < s.re} := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) ho
    refine (mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := 0)
      ((differentiable_kap h0 h1).continuous.locallyIntegrable.locallyIntegrableOn _)
      (kap_isBigO h0 h1 _) (lt_add_one _) ?_ hs).differentiableWithinAt
    have := ((differentiable_kap h0 h1).continuous.tendsto 0).isBigO_one ℝ
    refine (this.mono nhdsWithin_le_nhds).congr_right fun t => by simp
  refine a1.eqOn_of_preconnected_of_eventuallyEq a2 hc (z₀ := 2) (by simp) ?_ hs
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (by simp : (2 : ℂ) ∈ {s : ℂ | 1 < s.re})] with s hs
  exact hser s hs

/-- `P_θ(1) = π(1/2 - θ)` for `0 < θ < 1`. -/
theorem sinZeta_one (h0 : 0 < θ) (h1 : θ < 1) : sinZeta θ 1 = π * (1 / 2 - θ) := by
  have hπ := Real.pi_pos
  have h2 := Gamma_mul_sinZeta h0 h1 (s := 1) (by simp)
  rw [Gamma_one, one_mul, mellin] at h2
  simp only [sub_self, cpow_zero, one_smul] at h2
  rw [h2, integral_complex_ofReal]
  -- the primitive `Im log (1 - q)`
  have hre : ∀ t : ℝ, 0 ≤ t → 0 < (1 - qt θ t).re := fun t ht => by
    rw [sub_re, one_re, qt_re]
    have e1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have e2 := cos_lt_one h0 h1
    have e3 := Real.exp_pos (-t)
    rcases le_or_gt (Real.cos (2 * π * θ)) 0 with h | h <;> nlinarith
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ => (log (1 - qt θ t)).im) (kap θ t) t := by
    intro t ht
    have o : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have e1 : HasDerivAt (fun t : ℝ => 1 - qt θ t) (qt θ t) t := by
      refine (((o.const_sub (2 * π * θ * I)).cexp).const_sub 1).congr_deriv ?_
      rw [qt]; ring
    have hs : 1 - qt θ t ∈ slitPlane := Or.inl (hre t ht)
    have e2 : HasDerivAt (fun t : ℝ => log (1 - qt θ t)) (qt θ t / (1 - qt θ t)) t :=
      e1.clog_real hs
    have e3 := (imCLM.hasFDerivAt.comp_hasDerivAt t e2)
    refine e3.congr_deriv ?_
    rw [imCLM_apply, ← im_inv_one_sub_qt h0 h1]
    have hne : 1 - qt θ t ≠ 0 := slitPlane_ne_zero hs
    have e4 : qt θ t / (1 - qt θ t) = (1 - qt θ t)⁻¹ - 1 := by field_simp; ring
    rw [e4, sub_im, one_im, sub_zero]
  have hlim : Tendsto (fun t : ℝ => (log (1 - qt θ t)).im) atTop (𝓝 0) := by
    have e1 : Tendsto (fun t : ℝ => qt θ t) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_qt]
      exact Real.tendsto_exp_neg_atTop_nhds_zero
    have e2 : Tendsto (fun t : ℝ => log (1 - qt θ t)) atTop (𝓝 (log (1 - 0))) :=
      (continuousAt_clog (by simp)).tendsto.comp (e1.const_sub 1)
    have e3 := (continuous_im.tendsto _).comp e2
    rw [sub_zero, log_one, zero_im] at e3
    exact e3
  have hint : IntegrableOn (kap θ) (Ioi 0) := by
    have h3 := mellinConvergent_of_isBigO_rpow (a := 2) (b := 0) (s := 1)
      ((differentiable_kap h0 h1).continuous.locallyIntegrable.locallyIntegrableOn (Ioi 0))
      (kap_isBigO h0 h1 _) (by norm_num) (by
        have := ((differentiable_kap h0 h1).continuous.tendsto 0).isBigO_one ℝ
        exact (this.mono nhdsWithin_le_nhds).congr_right fun t => by simp) (by simp)
    rw [MellinConvergent] at h3
    simp only [sub_self, cpow_zero, one_smul] at h3
    exact h3.re
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim]
  -- `1 - e^{2πiθ} = 2 sin(πθ) e^{i(πθ - π/2)}`
  have h4 : 1 - qt θ 0 = ((2 * Real.sin (π * θ) : ℝ) : ℂ) *
      exp (((π * θ - π / 2 : ℝ) : ℂ) * I) := by
    refine Complex.ext ?_ ?_
    · rw [sub_re, one_re, qt_re, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_sub_pi_div_two]
      have := Real.cos_two_mul (π * θ)
      have := Real.sin_sq_add_cos_sq (π * θ)
      rw [mul_assoc, neg_zero, Real.exp_zero]
      nlinarith
    · rw [sub_im, one_im, qt_im, im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_sub_pi_div_two]
      rw [mul_assoc 2 π θ, Real.sin_two_mul, neg_zero, Real.exp_zero]
      ring
  have h5 : 0 < Real.sin (π * θ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  rw [log_im, h4, arg_real_mul _ (by positivity), arg_exp_mul_I,
    (toIocMod_eq_self Real.two_pi_pos).2 ⟨by nlinarith, by nlinarith⟩]
  push_cast; ring

/-- `P_θ(0) = (1/2) cot(πθ)` for `0 < θ < 1`. -/
theorem sinZeta_zero' (h0 : 0 < θ) (h1 : θ < 1) : sinZeta θ 0 = 1 / 2 * Real.cot (π * θ) := by
  have hπ := Real.pi_pos
  set F : ℝ → ℂ := fun t => (kap θ t : ℂ) with hF
  have h5 : 0 < Real.sin (π * θ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hF0 : F 0 = 1 / 2 * Real.cot (π * θ) := by
    have e1 : kap θ 0 = 1 / 2 * Real.cot (π * θ) := by
      rw [kap, Real.cosh_zero, mul_assoc 2 π θ, Real.cos_two_mul, Real.sin_two_mul,
        Real.cot_eq_cos_div_sin]
      have e2 : 2 * (1 - (2 * Real.cos (π * θ) ^ 2 - 1)) = 4 * Real.sin (π * θ) ^ 2 := by
        linear_combination -4 * Real.sin_sq_add_cos_sq (π * θ)
      rw [e2]
      field_simp
      ring
    rw [hF]; simp only; rw [e1]; push_cast; rfl
  have h2 : ∀ x : ℝ, 0 < x → sinZeta θ x = F 0 + (Gamma x)⁻¹ * mellin (subExp F) x := by
    intro x hx
    have hx' : 0 < (x : ℂ).re := by simpa using hx
    have e1 := Gamma_mul_sinZeta h0 h1 hx'
    rw [mellin_eq_continuation (differentiable_kap h0 h1) (kap_isBigO h0 h1) hx'] at e1
    have e2 : Gamma (x : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos hx'
    field_simp
    linear_combination e1
  have t0 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have t1 : Tendsto (fun x : ℝ => sinZeta θ x) (𝓝[>] 0) (𝓝 (sinZeta θ 0)) :=
    ((differentiableAt_sinZeta θ).continuous.tendsto 0).comp t0
  have t2 : Tendsto (fun x : ℝ => F 0 + (Gamma x)⁻¹ * mellin (subExp F) x) (𝓝[>] 0)
      (𝓝 (F 0 + (Gamma 0)⁻¹ * mellin (subExp F) 0)) :=
    ((((differentiable_one_div_Gamma.continuous.tendsto 0).comp t0).mul
      (((differentiableAt_mellin_subExp (differentiable_kap h0 h1) (kap_isBigO h0 h1)
        (s := 0) (by simp)).continuousAt.tendsto).comp t0)).const_add _)
  have t3 := tendsto_nhds_unique t1 (t2.congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx using (h2 x hx).symm))
  rw [t3, Gamma_zero, inv_zero, zero_mul, add_zero, hF0]

/-! ### The residues -/

/-- **Theorem 6.6, the residue term.** Let `f` be a Mellin-Schwartz function with limit `c` at `0+`,
`0 < θ < 1` and `X > 0`. The Mellin transform of `f` continues to a function `M` that is
holomorphic for `Re s > -1`, `s ≠ 0`. With `P_θ(s) = Σ sin(2πnθ) n^{-s}`, continued to an entire
function, the function `G(s) = M(s) X^s ζ(s) P_θ(s)` is holomorphic for `Re s > -1` outside the
points `1` and `0`, where it has the residues `πX(1/2-θ) f̂(1)` and `-(1/4) cot(πθ) c`. Their sum is
the residue term `𝓡_{θ,f}(X)` of `voronoi`. -/
theorem voronoi_residues (h0 : 0 < θ) (h1 : θ < 1) {X : ℝ} (hX : 0 < X) {f : ℝ → ℂ}
    (hf : IsMellinSchwartz f) {c : ℂ} (hc : Tendsto f (𝓝[>] 0) (𝓝 c)) : ∃ M : ℂ → ℂ,
    (∀ s : ℂ, 0 < s.re → M s = mellin f s) ∧
    (∀ s : ℂ, -1 < s.re → s ≠ 0 → DifferentiableAt ℂ M s) ∧
    (∀ s : ℂ, 1 < s.re →
      HasSum (fun n : ℕ => Real.sin (2 * π * θ * n) / (n : ℂ) ^ s) (sinZeta θ s)) ∧
    (∀ s : ℂ, -1 < s.re → s ≠ 0 → s ≠ 1 →
      DifferentiableAt ℂ (fun s => M s * (X : ℂ) ^ s * riemannZeta s * sinZeta θ s) s) ∧
    Tendsto (fun s => (s - 1) * (M s * (X : ℂ) ^ s * riemannZeta s * sinZeta θ s)) (𝓝[≠] 1)
      (𝓝 (π * X * (1 / 2 - θ) * mellin f 1)) ∧
    Tendsto (fun s => (s - 0) * (M s * (X : ℂ) ^ s * riemannZeta s * sinZeta θ s)) (𝓝[≠] 0)
      (𝓝 (-(1 / 4 * Real.cot (π * θ) * c))) := by
  obtain ⟨φ, hφ⟩ := hf
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hφd : Differentiable ℝ φ := φ.differentiable
  have hφO : ∀ r : ℝ, φ =O[atTop] fun t => t ^ (-r) := fun r => by
    have h := (φ.isBigO_cocompact_rpow (-r)).mono atTop_le_cocompact
    refine h.congr' (.of_forall fun _ => rfl) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_of_nonneg ht]
  have hφ0 : φ 0 = c := by
    refine tendsto_nhds_unique ((φ.continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
      (hc.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht using hφ t ht
  have hM : mellin f = mellin φ := funext fun w =>
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp only [hφ t ht]
  set M : ℂ → ℂ := fun s => c * Gamma s + mellin (subExp φ) s with hMdef
  have hM1 : ∀ s : ℂ, 0 < s.re → M s = mellin f s := fun s hs => by
    rw [hM, mellin_eq_continuation hφd hφO hs, hφ0]
  have hM2 : ∀ s : ℂ, -1 < s.re → s ≠ 0 → DifferentiableAt ℂ M s := by
    intro s hs hs0
    refine ((differentiableAt_Gamma s fun m h => ?_).const_mul c).add
      (differentiableAt_mellin_subExp hφd hφO hs)
    rcases Nat.eq_zero_or_pos m with hm | hm
    · exact hs0 (by rw [h, hm]; simp)
    · rw [h, neg_re, natCast_re] at hs
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
  have hP := differentiableAt_sinZeta (θ : UnitAddCircle)
  have hXs : Differentiable ℂ fun s : ℂ => (X : ℂ) ^ s := fun s =>
    differentiableAt_id.const_cpow (Or.inl hX')
  refine ⟨M, hM1, hM2, fun s hs => hasSum_nat_sinZeta θ hs, fun s hs hs0 hs1 =>
    (((hM2 s hs hs0).mul (hXs s)).mul (differentiableAt_riemannZeta hs1)).mul (hP s), ?_, ?_⟩
  · have t1 : Tendsto (fun s => (s - 1) * riemannZeta s * (M s * (X : ℂ) ^ s * sinZeta θ s))
        (𝓝[≠] 1) (𝓝 (1 * (M 1 * (X : ℂ) ^ (1 : ℂ) * sinZeta θ 1))) :=
      riemannZeta_residue_one.mul ((((hM2 1 (by simp) one_ne_zero).mul (hXs 1)).mul
        (hP 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [hM1 1 (by simp), sinZeta_one h0 h1, cpow_one, one_mul] at t1
    have e : (π : ℂ) * X * (1 / 2 - θ) * mellin f 1 = mellin f 1 * X * (π * (1 / 2 - θ)) := by ring
    rw [e]
    exact t1.congr fun s => by ring
  · have t0 : Tendsto (fun s => s * M s) (𝓝[≠] 0) (𝓝 (c * 1 + 0 * mellin (subExp φ) 0)) := by
      have a1 := tendsto_self_mul_Gamma_nhds_zero.const_mul c
      have a2 : Tendsto (fun s : ℂ => s * mellin (subExp φ) s) (𝓝[≠] 0)
          (𝓝 (0 * mellin (subExp φ) 0)) :=
        (continuousAt_id.tendsto.mul (differentiableAt_mellin_subExp hφd hφO (s := 0)
          (by simp)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      exact (a1.add a2).congr fun s => by simp only [hMdef]; ring
    have t1 : Tendsto (fun s => s * M s * ((X : ℂ) ^ s * riemannZeta s * sinZeta θ s))
        (𝓝[≠] 0) (𝓝 ((c * 1 + 0 * mellin (subExp φ) 0) *
          ((X : ℂ) ^ (0 : ℂ) * riemannZeta 0 * sinZeta θ 0))) :=
      t0.mul ((((hXs 0).mul (differentiableAt_riemannZeta zero_ne_one)).mul
        (hP 0)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [cpow_zero, riemannZeta_zero, sinZeta_zero' h0 h1] at t1
    have e : -(1 / 4 * (Real.cot (π * θ) : ℂ) * c) = (c * 1 + 0 * mellin (subExp φ) 0) *
        (1 * (-1 / 2) * (1 / 2 * (Real.cot (π * θ) : ℂ))) := by ring
    rw [e]
    exact t1.congr fun s => by ring

/-! ### The functional equation -/

/-- The functional equations in the proof of **Theorem 6.6**, for every complex `s` that is not an
integer, with the Hurwitz zeta function `ζ(s,θ)`:

  `P_θ(s) = (2π)^s/(4 Γ(s) sin(πs/2)) [ζ(1-s,θ) - ζ(1-s,1-θ)]`,
  `ζ(s) P_θ(s) = (1/2) W(1-s) ζ(1-s) [ζ(1-s,θ) - ζ(1-s,1-θ)]`,

where `W(u) = 2^{1-2u} π^{1-2u} Γ(u)/Γ(1-u)` is the multiplier of the Weyl-Hankel operator. The
proof of `voronoi` does not use them. -/
theorem sinZeta_functional (θ : ℝ) {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    sinZeta θ s = (2 * π) ^ s / (4 * Gamma s * sin (π * s / 2)) *
      (hurwitzZeta θ (1 - s) - hurwitzZeta (1 - θ : ℝ) (1 - s)) ∧
    riemannZeta s * sinZeta θ s = 1 / 2 * W (1 - s) * riemannZeta (1 - s) *
      (hurwitzZeta θ (1 - s) - hurwitzZeta (1 - θ : ℝ) (1 - s)) := by
  have hn : ∀ n : ℕ, s ≠ -n := fun n => by simpa using hs (-n)
  have hn' : ∀ n : ℕ, 1 - s ≠ -n := fun n h => hs (1 + n) (by push_cast; linear_combination -h)
  have h1 : ((1 - θ : ℝ) : UnitAddCircle) = -(θ : UnitAddCircle) := by
    rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub]
  have h2 : hurwitzZeta θ (1 - s) - hurwitzZeta (1 - θ : ℝ) (1 - s) =
      2 * (2 * (2 * π) ^ (-s) * Gamma s * sin (π * s / 2) * sinZeta θ s) := by
    rw [h1, hurwitzZeta, hurwitzZeta, hurwitzZetaEven_neg, hurwitzZetaOdd_neg,
      ← hurwitzZetaOdd_one_sub _ hn]
    ring
  have hG : Gamma s ≠ 0 := Gamma_ne_zero hn
  have hG' : Gamma (1 - s) ≠ 0 := Gamma_ne_zero hn'
  have hsin : sin (π * s / 2) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k h
    refine hs (2 * k) ?_
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp at h
    linear_combination h
  have hp : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hpow : (2 * π : ℂ) ^ s * (2 * π : ℂ) ^ (-s) = 1 := by
    rw [← cpow_add _ _ hp, add_neg_cancel, cpow_zero]
  have h3 : sinZeta θ s = (2 * π) ^ s / (4 * Gamma s * sin (π * s / 2)) *
      (hurwitzZeta θ (1 - s) - hurwitzZeta (1 - θ : ℝ) (1 - s)) := by
    rw [h2]
    field_simp
    linear_combination -4 * sinZeta θ s * hpow
  refine ⟨h3, ?_⟩
  have h4 := riemannZeta_one_sub (s := 1 - s) hn' fun h =>
    hs 0 (by push_cast; linear_combination -h)
  rw [sub_sub_cancel, show π * (1 - s) / 2 = π / 2 - π * s / 2 by ring,
    Complex.cos_pi_div_two_sub] at h4
  have h5 : W (1 - s) = (2 * π) ^ (2 * s - 1) * Gamma (1 - s) / Gamma s := by
    have h6 : (2 * π : ℂ) ^ (2 * s - 1) = 2 ^ (2 * s - 1) * π ^ (2 * s - 1) := by
      have := mul_cpow_ofReal_nonneg (a := 2) (b := π) zero_le_two Real.pi_pos.le (2 * s - 1)
      simpa using this
    rw [W, h6, sub_sub_cancel, show 1 - 2 * (1 - s) = 2 * s - 1 by ring]
  have h7 : (2 * π : ℂ) ^ (-(1 - s)) * (2 * π) ^ s = (2 * π) ^ (2 * s - 1) := by
    rw [← cpow_add _ _ hp]; congr 1; ring
  rw [h3, h5, h4, ← h7]
  field_simp
  ring

end TwoApparatuses
