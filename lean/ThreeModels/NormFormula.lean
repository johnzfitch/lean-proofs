/-
"Three Models, One Forcing", Theorem 7.3(3): functions `F(z) = ∫_0^∞ φ(n) e^{2πinz} dn` on the upper
half-plane, the action of the Eichler operator on them, and the invariant norm.

For each height `y` the function `x ↦ F(x+iy)` is the inverse Fourier transform of
`φ(n) e^{-2πny}`, `n > 0`, so Plancherel's theorem gives `∫ |F|² dx = ∫ |φ(n)|² e^{-4πny} dn`. The
integral over `y` with the weight `y^{k-2}` is a Gamma integral. The Eichler operator acts on each
frequency as in Theorem 4.6.
-/
import ThreeModels.EichlerSymbol
import ThreeModels.MatrixCoefficient
import ThreeModels.MellinModel

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology ComplexConjugate
open scoped FourierTransform

/-- The spectral functions of Theorem 7.3(3): `φ` is measurable on `(0,∞)` and
`∫_0^∞ |φ(n)|² n^{1-k} dn < ∞`. -/
def InPhi (k : ℝ) (φ : ℝ → ℂ) : Prop :=
  AEStronglyMeasurable φ (volume.restrict (Ioi 0)) ∧
    IntegrableOn (fun n => ‖φ n‖ ^ 2 * n ^ (1 - k)) (Ioi 0)

/-- `F(z) = ∫_0^∞ φ(n) e^{2πinz} dn`. -/
noncomputable def synth (φ : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ n in Ioi (0 : ℝ), φ n * exp (2 * Real.pi * I * n * z)

lemma aesm_dens (φ : ℝ → ℂ) (g : ℝ → ℝ) (hφ : AEStronglyMeasurable φ (volume.restrict (Ioi 0)))
    (hg : ContinuousOn g (Ioi 0)) :
    AEStronglyMeasurable (fun n => ‖φ n‖ * g n) (volume.restrict (Ioi 0)) :=
  hφ.norm.mul (hg.aestronglyMeasurable measurableSet_Ioi)

/-- `∫_0^∞ |φ(n)| n^q e^{-cn} dn < ∞` for `2q + k > 0` and `c > 0`. -/
lemma integrableOn_phi {k : ℝ} {φ : ℝ → ℂ} (hφ : InPhi k φ) {q c : ℝ} (hq : 0 < 2 * q + k)
    (hc : 0 < c) : IntegrableOn (fun n => ‖φ n‖ * (n ^ q * Real.exp (-(c * n)))) (Ioi 0) := by
  have h1 := integrableOn_rpow_exp (x := 2 * q + k) (r := 2 * c) hq (by positivity)
  refine (Integrable.add hφ.2 h1).mono' (aesm_dens φ _ hφ.1 ?_) ?_
  · exact (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)).mul (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with n hn
    have hn : 0 < n := hn
    rw [Real.norm_of_nonneg (by positivity)]
    set a := ‖φ n‖ * n ^ ((1 - k) / 2) with ha
    set b := n ^ (q + (k - 1) / 2) * Real.exp (-(c * n)) with hb
    have e1 : ‖φ n‖ * (n ^ q * Real.exp (-(c * n))) = a * b := by
      rw [ha, hb, show q = (1 - k) / 2 + (q + (k - 1) / 2) by ring, Real.rpow_add hn]
      ring_nf
    have e2 : a ^ 2 = ‖φ n‖ ^ 2 * n ^ (1 - k) := by
      rw [ha, mul_pow, ← Real.rpow_natCast (n ^ ((1 - k) / 2)), ← Real.rpow_mul hn.le]
      congr 2; push_cast; ring
    have e3 : b ^ 2 = n ^ (2 * q + k - 1) * Real.exp (-(2 * c * n)) := by
      rw [hb, mul_pow, ← Real.rpow_natCast (n ^ (q + (k - 1) / 2)), ← Real.rpow_mul hn.le,
        ← Real.exp_nat_mul]
      congr 2 <;> push_cast <;> ring
    rw [e1, Pi.add_apply, ← e2, ← e3]
    nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

lemma norm_mode (n : ℝ) (z : ℂ) :
    ‖exp (2 * Real.pi * I * n * z)‖ = Real.exp (-(2 * Real.pi * z.im * n)) := by
  rw [norm_exp]
  congr 1
  simp only [mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im]
  ring

lemma aesm_mode {φ : ℝ → ℂ} (hφ : AEStronglyMeasurable φ (volume.restrict (Ioi 0))) (z : ℂ) :
    AEStronglyMeasurable (fun n : ℝ => φ n * exp (2 * Real.pi * I * n * z))
      (volume.restrict (Ioi 0)) :=
  hφ.mul (by fun_prop : Continuous fun n : ℝ => exp (2 * Real.pi * I * n * z)).aestronglyMeasurable

/-- The integral that defines `F(z)` converges absolutely on the upper half-plane. -/
theorem integrableOn_synth {k : ℝ} (hk : 0 < k) {φ : ℝ → ℂ} (hφ : InPhi k φ) {z : ℂ}
    (hz : 0 < z.im) :
    IntegrableOn (fun n : ℝ => φ n * exp (2 * Real.pi * I * n * z)) (Ioi 0) := by
  have h1 := integrableOn_phi hφ (q := 0) (c := 2 * Real.pi * z.im) (by linarith) (by positivity)
  refine h1.mono' (aesm_mode hφ.1 z) (.of_forall fun n => ?_)
  rw [norm_mul, norm_mode, Real.rpow_zero, one_mul]

/-- `F` is holomorphic on the upper half-plane. -/
theorem differentiableOn_synth {k : ℝ} (hk : 0 < k) {φ : ℝ → ℂ} (hφ : InPhi k φ) :
    DifferentiableOn ℂ (synth φ) {z | 0 < z.im} := by
  intro z₀ hz₀
  have hz₀ : 0 < z₀.im := hz₀
  have h1 := integrableOn_phi hφ (q := 1) (c := Real.pi * z₀.im) (by linarith) (by positivity)
  have hnhds : {z : ℂ | z₀.im / 2 < z.im} ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const continuous_im).mem_nhds (half_lt_self hz₀)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun z (n : ℝ) => φ n * exp (2 * Real.pi * I * n * z))
    (F' := fun z (n : ℝ) => φ n * (exp (2 * Real.pi * I * n * z) * (2 * Real.pi * I * n)))
    (bound := fun n => 2 * Real.pi *
      (‖φ n‖ * (n ^ (1 : ℝ) * Real.exp (-(Real.pi * z₀.im * n)))))
    hnhds (.of_forall fun z => aesm_mode hφ.1 z) (integrableOn_synth hk hφ hz₀) ?_ ?_
    (h1.const_mul _) ?_).2.differentiableAt.differentiableWithinAt
  · exact hφ.1.mul (by fun_prop : Continuous fun n : ℝ => exp (2 * Real.pi * I * n * z₀) *
      (2 * Real.pi * I * n)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with n hn z hz
    have hn : 0 < n := hn
    have hz : z₀.im / 2 < z.im := hz
    have h2 : ‖(2 * Real.pi * I * n : ℂ)‖ = 2 * Real.pi * n := by
      rw [norm_mul, norm_mul, norm_mul, norm_I, norm_real, norm_real, Real.norm_of_nonneg hn.le,
        Real.norm_of_nonneg Real.pi_pos.le]
      norm_num
    rw [norm_mul, norm_mul, norm_mode, h2, Real.rpow_one]
    have h3 : Real.exp (-(2 * Real.pi * z.im * n)) ≤ Real.exp (-(Real.pi * z₀.im * n)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have := mul_pos Real.pi_pos hn
      nlinarith
    calc ‖φ n‖ * (Real.exp (-(2 * Real.pi * z.im * n)) * (2 * Real.pi * n))
        ≤ ‖φ n‖ * (Real.exp (-(Real.pi * z₀.im * n)) * (2 * Real.pi * n)) := by gcongr
      _ = _ := by ring
  · refine .of_forall fun n z _ => ?_
    have h2 : HasDerivAt (fun z : ℂ => 2 * Real.pi * I * n * z) (2 * Real.pi * I * n) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * Real.pi * I * n : ℂ)
    exact h2.cexp.const_mul _

/-! ### The norm -/

/-- The function `n ↦ φ(n) e^{-2πny}` on `n > 0`, extended by zero. -/
noncomputable def heightFn (φ : ℝ → ℂ) (y : ℝ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator fun n : ℝ => φ n * exp (2 * Real.pi * I * n * (y * I))

lemma norm_sq_heightFn (φ : ℝ → ℂ) (y : ℝ) :
    (fun n => ‖heightFn φ y n‖ ^ 2) = (Ioi (0 : ℝ)).indicator
      (fun n => ‖φ n‖ ^ 2 * Real.exp (-(4 * Real.pi * y * n))) := by
  funext n
  by_cases hn : n ∈ Ioi (0 : ℝ)
  · rw [heightFn, indicator_of_mem hn, indicator_of_mem hn, norm_mul, norm_mode, mul_pow,
      ← Real.exp_nat_mul]
    congr 2
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    push_cast; ring
  · rw [heightFn, indicator_of_notMem hn, indicator_of_notMem hn, norm_zero]; norm_num

/-- At the height `y` the function `x ↦ F(x+iy)` is the inverse Fourier transform of
`φ(n) e^{-2πny}`, `n > 0`, in `L²(ℝ)`. -/
lemma height_ae {k : ℝ} (hk : 0 < k) {φ : ℝ → ℂ} (hφ : InPhi k φ) {y : ℝ} (hy : 0 < y)
    (hφ2 : IntegrableOn (fun n => ‖φ n‖ ^ 2 * Real.exp (-(4 * Real.pi * y * n))) (Ioi 0)) :
    ∃ h : MemLp (heightFn φ y) 2 volume,
      ft.symm (h.toLp (heightFn φ y)) =ᵐ[volume] fun x => synth φ (pt (x, y)) := by
  have hz : 0 < ((y : ℂ) * I).im := by simpa using hy
  have g1 : Integrable (heightFn φ y) :=
    (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_synth hk hφ hz)
  have g2 : MemLp (heightFn φ y) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm g1.aestronglyMeasurable, norm_sq_heightFn]
    exact (integrable_indicator_iff measurableSet_Ioi).2 hφ2
  have hF : ∀ x : ℝ, 𝓕⁻ (heightFn φ y) x = synth φ (pt (x, y)) := by
    intro x
    rw [Real.fourierInv_eq', synth, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun n => ?_)
    simp only
    by_cases hn : n ∈ Ioi (0 : ℝ)
    · rw [heightFn, indicator_of_mem hn, indicator_of_mem hn, smul_eq_mul, mul_left_comm,
        ← exp_add]
      congr 2
      simp only [pt, RCLike.inner_apply, conj_trivial]
      push_cast; ring
    · rw [heightFn, indicator_of_notMem hn, indicator_of_notMem hn, smul_zero]
  exact ⟨g2, (ft_symm_toLp_ae g1 g2).trans (.of_forall hF)⟩

/-- **Plancherel at the height `y`**: `∫ |F(x+iy)|² dx = ∫_0^∞ |φ(n)|² e^{-4πny} dn`. -/
theorem plancherel_height {k : ℝ} (hk : 0 < k) {φ : ℝ → ℂ} (hφ : InPhi k φ) {y : ℝ} (hy : 0 < y)
    (hφ2 : IntegrableOn (fun n => ‖φ n‖ ^ 2 * Real.exp (-(4 * Real.pi * y * n))) (Ioi 0)) :
    Integrable (fun x : ℝ => ‖synth φ (pt (x, y))‖ ^ 2) ∧
    ∫ x : ℝ, ‖synth φ (pt (x, y))‖ ^ 2 =
      ∫ n in Ioi (0 : ℝ), ‖φ n‖ ^ 2 * Real.exp (-(4 * Real.pi * y * n)) := by
  obtain ⟨g2, h1⟩ := height_ae hk hφ hy hφ2
  have h2 : MemLp (fun x => synth φ (pt (x, y))) 2 volume := (Lp.memLp _).ae_eq h1
  refine ⟨(memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2, ?_⟩
  rw [integral_norm_sq_L2 h2]
  have h3 : h2.toLp _ = ft.symm (g2.toLp (heightFn φ y)) := Lp.ext (h2.coeFn_toLp.trans h1.symm)
  rw [h3, LinearIsometryEquiv.norm_map, ← integral_norm_sq_L2 g2, norm_sq_heightFn,
    integral_indicator measurableSet_Ioi]

/-- The Gamma integral over `y`:
`∫_0^∞ e^{-4πny} y^{k-2} dy = Γ(k-1) (4πn)^{1-k}`. -/
lemma integral_height {k n : ℝ} (hk : 1 < k) (hn : 0 < n) :
    ∫ y in Ioi (0 : ℝ), y ^ (k - 2) * Real.exp (-(4 * Real.pi * n * y)) =
      Real.Gamma (k - 1) * (4 * Real.pi * n) ^ (1 - k) := by
  have h := integral_mode hk (n := 2 * n) (by positivity)
  rw [show 2 * Real.pi * (2 * n) = 4 * Real.pi * n by ring] at h
  rw [h]; ring

/-- **Theorem 7.3(3), the norm, for every `k > 1`**: if `∫_0^∞ |φ(n)|² n^{1-k} dn < ∞`, then
`F(z) = ∫_0^∞ φ(n) e^{2πinz} dn` is in `D_k` and
`∫_ℍ |F|² y^{k-2} dx dy = Γ(k-1) ∫_0^∞ (4πn)^{1-k} |φ(n)|² dn`. -/
theorem norm_synth {k : ℝ} (hk : 1 < k) {φ : ℝ → ℂ} (hφ : InPhi k φ) :
    InD k (synth φ) ∧
    ∫ p in uhp, ‖synth φ (pt p)‖ ^ 2 * p.2 ^ (k - 2) =
      Real.Gamma (k - 1) * ∫ n in Ioi (0 : ℝ), (4 * Real.pi * n) ^ (1 - k) * ‖φ n‖ ^ 2 := by
  have hk0 : 0 < k := by linarith
  set μ : Measure ℝ := volume.restrict (Ioi 0) with hμ
  set H : ℝ × ℝ → ℝ := fun p =>
    ‖φ p.1‖ ^ 2 * (p.2 ^ (k - 2) * Real.exp (-(4 * Real.pi * p.1 * p.2))) with hH
  have hHm : AEStronglyMeasurable H (μ.prod μ) := by
    refine ((hφ.1.norm.pow 2).comp_fst).mul ?_
    have : Measurable fun p : ℝ × ℝ =>
      p.2 ^ (k - 2) * Real.exp (-(4 * Real.pi * p.1 * p.2)) := by fun_prop
    exact this.aestronglyMeasurable
  have hin : ∀ n ∈ Ioi (0 : ℝ), ∫ y, H (n, y) ∂μ =
      Real.Gamma (k - 1) * ((4 * Real.pi * n) ^ (1 - k) * ‖φ n‖ ^ 2) := by
    intro n hn
    simp only [hH]
    rw [integral_const_mul, integral_height hk hn]
    ring
  have hsc : ∀ n ∈ Ioi (0 : ℝ), (4 * Real.pi * n) ^ (1 - k) * ‖φ n‖ ^ 2 =
      (4 * Real.pi) ^ (1 - k) * (‖φ n‖ ^ 2 * n ^ (1 - k)) := by
    intro n hn
    have hn : 0 < n := hn
    rw [Real.mul_rpow (by positivity) hn.le]; ring
  have hHi : Integrable H (μ.prod μ) := by
    rw [integrable_prod_iff hHm]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with n hn
      have hn : 0 < n := hn
      have h := integrableOn_mode hk (n := 2 * n) (by positivity)
      rw [show 2 * Real.pi * (2 * n) = 4 * Real.pi * n by ring] at h
      exact h.const_mul (‖φ n‖ ^ 2)
    · refine IntegrableOn.congr_fun ((hφ.2.const_mul ((4 * Real.pi) ^ (1 - k))).const_mul
        (Real.Gamma (k - 1))) ?_ measurableSet_Ioi
      intro n hn
      have h1 : ∫ y, ‖H (n, y)‖ ∂μ = ∫ y, H (n, y) ∂μ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
        have hy : 0 < y := hy
        exact Real.norm_of_nonneg (by simp only [hH]; positivity)
      simp only
      rw [h1, hin n hn, hsc n hn]
  have hsl : ∀ᵐ y ∂μ, IntegrableOn
      (fun n => ‖φ n‖ ^ 2 * Real.exp (-(4 * Real.pi * y * n))) (Ioi 0) := by
    filter_upwards [hHi.prod_left_ae, ae_restrict_mem measurableSet_Ioi] with y h1 hy
    have hy : 0 < y := hy
    have h2 := h1.const_mul ((y ^ (k - 2))⁻¹)
    refine Integrable.congr h2 (.of_forall fun n => ?_)
    have h3 : y ^ (k - 2) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
    simp only [hH]
    rw [show 4 * Real.pi * n * y = 4 * Real.pi * y * n by ring]
    field_simp
  have hhol := differentiableOn_synth hk0 hφ
  have hFm : AEStronglyMeasurable (fun p : ℝ × ℝ => ‖synth φ (pt p)‖ ^ 2 * p.2 ^ (k - 2))
      ((volume : Measure ℝ).prod μ) := by
    rw [hμ, ← volume_uhp]
    refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_uhp)
    have h1 : ContinuousOn (fun p => synth φ (pt p)) uhp :=
      hhol.continuousOn.comp continuous_pt.continuousOn fun p hp =>
        show 0 < (pt p).im by rw [pt_im]; exact hp
    exact (h1.norm.pow 2).mul (continuousOn_dens k)
  have hx : ∀ᵐ y ∂μ, ∫ x : ℝ, ‖synth φ (pt (x, y))‖ ^ 2 * y ^ (k - 2) = ∫ n, H (n, y) ∂μ := by
    filter_upwards [hsl, ae_restrict_mem measurableSet_Ioi] with y h1 hy
    rw [integral_mul_const, (plancherel_height hk0 hφ hy h1).2, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun n => ?_)
    simp only [hH]
    rw [show 4 * Real.pi * n * y = 4 * Real.pi * y * n by ring]
    ring
  have hFi : Integrable (fun p : ℝ × ℝ => ‖synth φ (pt p)‖ ^ 2 * p.2 ^ (k - 2))
      ((volume : Measure ℝ).prod μ) := by
    rw [integrable_prod_iff' hFm]
    constructor
    · filter_upwards [hsl, ae_restrict_mem measurableSet_Ioi] with y h1 hy
      exact (plancherel_height hk0 hφ hy h1).1.mul_const _
    · refine hHi.integral_prod_right.congr ?_
      filter_upwards [hx, ae_restrict_mem measurableSet_Ioi] with y h1 hy
      have hy : 0 < y := hy
      rw [← h1]
      refine integral_congr_ae (.of_forall fun x => ?_)
      exact (Real.norm_of_nonneg (by positivity)).symm
  refine ⟨⟨hhol, by rw [IntegrableOn, volume_uhp]; exact hFi⟩, ?_⟩
  rw [volume_uhp, integral_prod_symm _ hFi, integral_congr_ae hx,
    ← integral_prod_symm _ hHi, integral_prod _ hHi, setIntegral_congr_fun measurableSet_Ioi hin,
    integral_const_mul]

/-- `Γ(k-1) (4πn)^{1-k} = (2i)^{1-k} σ(k,n)`. -/
lemma height_eq_sigma {k n : ℝ} (hn : 0 < n) :
    ((Real.Gamma (k - 1) * (4 * Real.pi * n) ^ (1 - k) : ℝ) : ℂ) =
      (2 * I) ^ (1 - (k : ℂ)) * sigma k n := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have h1 : (2 * I : ℂ) ^ (1 - (k : ℂ)) = ((2 : ℝ) ^ (1 - k) : ℝ) * I ^ (1 - (k : ℂ)) := by
    have h := mul_I_cpow h2 (1 - (k : ℂ))
    rw [show ((2 : ℝ) : ℂ) = 2 by norm_num] at h
    rw [h, ofReal_cpow h2.le]
    push_cast; rfl
  have h3 : I ^ (1 - (k : ℂ)) * I ^ ((k : ℂ) - 1) = 1 := by
    rw [← cpow_add _ _ I_ne_zero]; simp
  rw [h1, sigma, show 4 * Real.pi * n = 2 * (2 * Real.pi * n) by ring,
    Real.mul_rpow h2.le (by positivity)]
  push_cast
  linear_combination -((Real.Gamma (k - 1) : ℂ) * ((2 : ℝ) ^ (1 - k) : ℝ) *
    ((2 * Real.pi * n) ^ (1 - k) : ℝ)) * h3

/-- **Theorem 7.3(3), the norm in terms of the symbol**, for every `k > 1`:
`∫_ℍ |F|² y^{k-2} dx dy = (2i)^{1-k} ∫_0^∞ σ(k,n) |φ(n)|² dn`. -/
theorem norm_eq_sigma {k : ℝ} (hk : 1 < k) {φ : ℝ → ℂ} (hφ : InPhi k φ) :
    ((∫ p in uhp, ‖synth φ (pt p)‖ ^ 2 * p.2 ^ (k - 2) : ℝ) : ℂ) =
      (2 * I) ^ (1 - (k : ℂ)) *
        ∫ n in Ioi (0 : ℝ), sigma k n * ((‖φ n‖ ^ 2 : ℝ) : ℂ) := by
  rw [(norm_synth hk hφ).2, ← integral_const_mul, ← integral_complex_ofReal,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun n hn => ?_
  rw [← mul_assoc ((2 * I : ℂ) ^ _), ← height_eq_sigma hn, ← ofReal_mul]
  congr 1; ring

/-- **Theorem 7.3(3), the display**, `k = 3/2`:
`∫_ℍ |F|² y^{-1/2} dx dy = (2i)^{-1/2} ∫_0^∞ σ(3/2,n) |φ(n)|² dn`. -/
theorem norm_three_halves {φ : ℝ → ℂ} (hφ : InPhi (3 / 2) φ) :
    ((∫ p in uhp, ‖synth φ (pt p)‖ ^ 2 * p.2 ^ (-1 / 2 : ℝ) : ℝ) : ℂ) =
      (2 * I) ^ (-1 / 2 : ℂ) *
        ∫ n in Ioi (0 : ℝ), sigma (3 / 2) n * ((‖φ n‖ ^ 2 : ℝ) : ℂ) := by
  have h := norm_eq_sigma (by norm_num) hφ
  rwa [show (3 / 2 - 2 : ℝ) = -1 / 2 by norm_num,
    show (1 - ((3 / 2 : ℝ) : ℂ)) = -1 / 2 by push_cast; norm_num] at h

/-! ### The Eichler operator -/

/-- **Theorem 7.3(3), the Eichler operator**, for every `k > 1`: if
`∫_0^∞ |φ(n)| n^{1-k} e^{-2πn Im τ} dn < ∞`, then the Eichler integral of
`F(z) = ∫_0^∞ φ(n) e^{2πinz} dn` at `τ` converges absolutely, and it is
`∫_0^∞ σ(k,n) φ(n) e^{2πinτ} dn`. -/
theorem eichler_synth_of {k : ℝ} (hk : 1 < k) {φ : ℝ → ℂ}
    (hm : AEStronglyMeasurable φ (volume.restrict (Ioi 0))) {τ : ℂ}
    (h : IntegrableOn (fun n => ‖φ n‖ * (n ^ (1 - k) * Real.exp (-(2 * Real.pi * τ.im * n))))
      (Ioi 0)) :
    IntegrableOn (fun t : ℝ => synth φ (τ + t * I) * (t * I) ^ ((k : ℂ) - 2) * I) (Ioi 0) ∧
    eichler k (synth φ) τ = synth (fun n => sigma k n * φ n) τ := by
  set μ : Measure ℝ := volume.restrict (Ioi 0) with hμ
  set H : ℝ × ℝ → ℂ := fun p => φ p.1 * (exp (2 * Real.pi * I * p.1 * τ) * I ^ ((k : ℂ) - 1) *
    ((p.2 ^ (k - 2) * Real.exp (-(2 * Real.pi * p.1 * p.2)) : ℝ) : ℂ)) with hH
  have hG : 0 < Real.Gamma (k - 1) := Real.Gamma_pos_of_pos (by linarith)
  have hI : ‖I ^ ((k : ℂ) - 1)‖ = 1 := by
    rw [cpow_def_of_ne_zero I_ne_zero, log_I, norm_exp]
    simp
  have hHm : AEStronglyMeasurable H (μ.prod μ) := by
    refine hm.comp_fst.mul ?_
    have : Measurable fun p : ℝ × ℝ => exp (2 * Real.pi * I * p.1 * τ) * I ^ ((k : ℂ) - 1) *
        ((p.2 ^ (k - 2) * Real.exp (-(2 * Real.pi * p.1 * p.2)) : ℝ) : ℂ) := by fun_prop
    exact this.aestronglyMeasurable
  have hHn : ∀ n : ℝ, ∀ t ∈ Ioi (0 : ℝ), ‖H (n, t)‖ =
      ‖φ n‖ * Real.exp (-(2 * Real.pi * τ.im * n)) *
        (t ^ (k - 2) * Real.exp (-(2 * Real.pi * n * t))) := by
    intro n t ht
    have ht : 0 < t := ht
    simp only [hH]
    rw [norm_mul, norm_mul, norm_mul, norm_mode, hI, norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  have hHi : Integrable H (μ.prod μ) := by
    rw [integrable_prod_iff hHm]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with n hn
      have h1 : Integrable (fun t => ((t ^ (k - 2) * Real.exp (-(2 * Real.pi * n * t)) : ℝ) : ℂ))
        μ := (integrableOn_mode hk hn).ofReal
      exact (h1.const_mul (exp (2 * Real.pi * I * n * τ) * I ^ ((k : ℂ) - 1))).const_mul (φ n)
    · refine IntegrableOn.congr_fun (h.const_mul ((2 * Real.pi) ^ (1 - k) * Real.Gamma (k - 1)))
        ?_ measurableSet_Ioi
      intro n hn
      have hn' : 0 < n := hn
      simp only
      rw [setIntegral_congr_fun measurableSet_Ioi (hHn n), integral_const_mul,
        integral_mode hk hn, Real.mul_rpow (by positivity) hn'.le]
      ring
  have hray : ∀ t ∈ Ioi (0 : ℝ), synth φ (τ + t * I) * (t * I) ^ ((k : ℂ) - 2) * I =
      ∫ n, H (n, t) ∂μ := by
    intro t ht
    rw [synth, mul_assoc, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun n => ?_)
    simp only [hH]
    rw [← mode_ray k n τ ht]
    ring
  refine ⟨IntegrableOn.congr_fun hHi.integral_prod_right (fun t ht => (hray t ht).symm)
    measurableSet_Ioi, ?_⟩
  rw [eichler, setIntegral_congr_fun measurableSet_Ioi hray, ← integral_prod_symm _ hHi,
    integral_prod _ hHi, synth]
  refine setIntegral_congr_fun measurableSet_Ioi fun n hn => ?_
  simp only [hH]
  rw [integral_const_mul, integral_const_mul, integral_complex_ofReal, integral_mode hk hn, sigma]
  push_cast
  ring

/-- **Theorem 7.3(3), the Eichler operator on `D_k`, `1 < k < 2`**, in particular `k = 3/2`: for
every `φ` with `∫_0^∞ |φ(n)|² n^{1-k} dn < ∞` the Eichler integral of
`F(z) = ∫_0^∞ φ(n) e^{2πinz} dn` converges absolutely at every point of the upper half-plane, and
the operator multiplies `φ(n)` by `σ(k,n)`. -/
theorem eichler_synth {k : ℝ} (hk : 1 < k) (hk2 : k < 2) {φ : ℝ → ℂ} (hφ : InPhi k φ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    IntegrableOn (fun t : ℝ => synth φ (τ + t * I) * (t * I) ^ ((k : ℂ) - 2) * I) (Ioi 0) ∧
    eichler k (synth φ) τ = synth (fun n => sigma k n * φ n) τ :=
  eichler_synth_of hk hφ.1 (integrableOn_phi hφ (by linarith) (by positivity))

end ThreeModels
