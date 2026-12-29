/-
"Three Models, One Forcing", Theorem 5.9 and Theorem 7.3(2): the representation `D_k`, `k = m/2`, of
`Mp₂(ℝ)` on holomorphic functions with finite norm, its `K̃`-finite vectors, and the identification
of the kernel of `𝒥_0` at `s = 3/4` with `D_{3/2}`.

The paper identifies the kernel by the fact that a lowest-weight module of weight `k > 0` is
irreducible and determined by `k`. Here the isomorphism is written down: it is the boundary value of
a holomorphic function at `∞` (see `HasBval`).
-/
import ThreeModels.LowestWeight

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology ComplexConjugate Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I I_re I_im re im re_add_im
open scoped MatrixGroups Manifold NNReal

/-- The point `i` of the upper half-plane. -/
local notation "𝐢" => UpperHalfPlane.I

/-! ### The boundary value of `F_j` -/

lemma tendsto_div_add (c : ℂ) :
    Tendsto (fun τ : ℍ => (τ : ℂ) / (τ + c)) infH (𝓝 1) := by
  have h1 : Tendsto (fun τ : ℍ => ‖(τ : ℂ) + c‖) infH atTop := by
    refine tendsto_atTop_mono (fun τ => ?_)
      (tendsto_atTop_add_const_right _ (-‖c‖) tendsto_norm_infH)
    have := norm_sub_le ((τ : ℂ) + c) c
    rw [add_sub_cancel_right] at this
    linarith
  have h2 : Tendsto (fun τ : ℍ => 1 - c / ((τ : ℂ) + c)) infH (𝓝 (1 - 0)) := by
    refine Tendsto.sub tendsto_const_nhds (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
    simp only [norm_div]
    exact h1.const_div_atTop _
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [h1.eventually_gt_atTop 0] with τ hτ
  have h3 := norm_pos_iff.1 hτ
  field_simp
  ring

/-- **The boundary value of `F_j`** is the vector of `K̃`-type `m/2 + 2j` of the principal series
with `s = k/2 = m/4`. -/
theorem hasBval_lowV (m : ℤ) (j : ℕ) : HasBval m (lowV m j) (vec (m / 4) (m + 4 * j)) := by
  intro g
  obtain ⟨x', y, θ, hy, hθ⟩ : ∃ (x' y θ : ℝ) (hy : 0 < y),
      g = Mp.nUp x' * Mp.aUp y hy * Mp.kUp θ := by
    obtain ⟨θ, hθ⟩ := Mp.iwasawa g
    exact ⟨_, _, θ, _, hθ⟩
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  set T : ℍ → ℍ := fun τ => (Mp.aUp y⁻¹ (inv_pos.2 hy)).mat • (Mp.nUp x').mat • τ with hT
  have hTc : ∀ τ, ((T τ : ℍ) : ℂ) = (τ + x') / y := fun τ => by
    rw [hT, Mp.aUp_act, Mp.nUp_act]; push_cast; ring
  have e1 : ∀ τ, lrep m g (lowV m j) τ = exp ((((m + 4 * j : ℤ) / 2 : ℝ) : ℂ) * θ * I) *
      (((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ) ^ m * lowV m j (T τ)) := by
    intro τ
    rw [hθ, lrep_mul, lrep_kUp_lowV]
    unfold lrep
    rw [slash_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    change lrep m (Mp.nUp x' * Mp.aUp y hy) (lowV m j) τ = _
    rw [lrep_mul, lrep_nUp, lrep_aUp]
  have h1 : Tendsto (fun τ => disc (T τ)) infH (𝓝 1) := by
    have h2 := (tendsto_div_add (x' + y * I)).sub
      ((tendsto_zero_iff_norm_tendsto_zero.2 (?_ : Tendsto (fun τ : ℍ =>
        ‖(y * I - x' : ℂ) / (τ + (x' + y * I))‖) infH (𝓝 0))))
    · rw [sub_zero] at h2
      refine h2.congr fun τ => ?_
      have h3 := add_I_ne (T τ)
      rw [hTc] at h3
      have h4 : (τ : ℂ) + (x' + y * I) ≠ 0 := fun h => h3 (by
        field_simp; linear_combination h)
      rw [disc, hTc, ← sub_div]
      rw [div_eq_div_iff h4 h3]
      field_simp
      ring
    · have h3 := (tendsto_div_add (x' + y * I)).norm
      have h4 := (tendsto_norm_infH).inv_tendsto_atTop
      have h5 := (h3.mul h4).const_mul ‖(y * I - x' : ℂ)‖
      rw [norm_one, one_mul, mul_zero] at h5
      refine h5.congr' ?_
      filter_upwards [tendsto_norm_infH.eventually_gt_atTop 0] with τ hτ
      simp only [Pi.inv_apply, norm_div]
      field_simp
  have h2 : Tendsto (fun τ : ℍ => (τ : ℂ) ^ (1 / 2 : ℂ) / qrt (T τ)) infH
      (𝓝 ((y ^ (1 / 2 : ℝ) : ℝ) : ℂ)) := by
    have h3 : Tendsto (fun τ : ℍ => (τ : ℂ) / (T τ + I)) infH (𝓝 y) := by
      have h4 := (tendsto_div_add (x' + y * I)).const_mul (y : ℂ)
      rw [mul_one] at h4
      refine h4.congr fun τ => ?_
      have h5 := add_I_ne (T τ)
      rw [hTc] at h5 ⊢
      have h6 : (τ : ℂ) + (x' + y * I) ≠ 0 := fun h => h5 (by
        field_simp; linear_combination h)
      rw [← mul_div_assoc, div_eq_div_iff h6 h5]
      field_simp
      ring
    have h7 := (continuousAt_cpow_const (b := (1 / 2 : ℂ))
      (ofReal_mem_slitPlane.2 hy)).tendsto.comp h3
    have h8 : ((y : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((y ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [ofReal_cpow hy.le]; push_cast; rfl
    rw [h8] at h7
    refine h7.congr fun τ => ?_
    have h9 : 0 < ((T τ : ℍ) : ℂ).im := (T τ).im_pos
    rw [qrt, sqrt_div τ.im_pos (by rw [add_im, I_im]; linarith)]
    rfl
  have h3 := ((h1.pow j).mul (h2.zpow₀ m (Or.inl (ofReal_ne_zero.2
    (Real.rpow_pos_of_pos hy _).ne')))).const_mul
      (exp ((((m + 4 * j : ℤ) / 2 : ℝ) : ℂ) * θ * I) * ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ) ^ m)
  have h4 : vec (m / 4) (m + 4 * j) g = exp ((((m + 4 * j : ℤ) / 2 : ℝ) : ℂ) * θ * I) *
      ((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ) ^ m * (1 ^ j * ((y ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ m) := by
    have h5 : (y : ℂ) ^ ((m : ℂ) / 4) =
        (((y ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * ((y ^ (1 / 2 : ℝ) : ℝ) : ℂ)) ^ m := by
      rw [← ofReal_mul, ← Real.rpow_add hy, ← cpow_intCast, ofReal_rpow_cpow hy]
      congr 1; push_cast; ring
    conv_lhs => rw [hθ]
    rw [vec_nak, h5, mul_zpow]
    ring
  rw [h4]
  refine h3.congr fun τ => ?_
  rw [e1, lowV, div_zpow, zpow_neg]
  ring

/-! ### The space `D_k` -/

/-- The space `D_k`, `k = m/2`: holomorphic functions on the upper half-plane with
`∫ |F|² y^k dμ < ∞`, where `dμ = y^{-2} dx dy` is the invariant measure. -/
def InDH (m : ℤ) (F : ℍ → ℂ) : Prop :=
  MDiff F ∧ Integrable fun τ : ℍ => ‖F τ‖ ^ 2 * τ.im ^ (m / 2 : ℝ)

/-- An integral over `ℍ` with the invariant measure, in the coordinates `x`, `y`. -/
lemma integral_uhp (G : ℂ → ℝ) :
    (Integrable (fun τ : ℍ => G τ) ↔ IntegrableOn (fun p => (1 / p.2) ^ 2 * G (pt p)) uhp) ∧
    ∫ τ : ℍ, G τ = ∫ p in uhp, (1 / p.2) ^ 2 * G (pt p) := by
  have hm : Measurable fun z : ℍ => (1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2 := by
    refine (Measurable.const_div ?_ _).pow_const _
    exact (Complex.measurable_im.comp measurable_coe).subtype_mk
  have hr : range ((↑) : ℍ → ℂ) = {z | 0 < z.im} := range_coe
  have hmp := measurableEmbedding_coe.map_comap (volume : Measure ℂ)
  have e1 := Complex.volume_preserving_equiv_real_prod.symm
  have e2 : Complex.measurableEquivRealProd.symm ⁻¹' {z | 0 < z.im} = uhp := by
    ext p; simp [uhp]
  have e3 : ∀ p, Complex.measurableEquivRealProd.symm p = pt p := fun p => by
    apply Complex.ext <;> simp [pt]
  have e4 : ∀ τ : ℍ, ((1 / NNReal.mk τ.im τ.im_pos.le : ℝ≥0) ^ 2) • G τ =
      (fun z : ℂ => (1 / z.im) ^ 2 * G z) τ := fun τ => by
    rw [NNReal.smul_def]; push_cast; rfl
  constructor
  · rw [volume_def, integrable_withDensity_iff_integrable_smul hm]
    simp only [e4]
    rw [← Function.comp_def (fun z : ℂ => (1 / z.im) ^ 2 * G z) ((↑) : ℍ → ℂ),
      ← measurableEmbedding_coe.integrable_map_iff, hmp, hr, ← e2]
    rw [← IntegrableOn, ← e1.integrableOn_comp_preimage
      (Complex.measurableEquivRealProd.symm.measurableEmbedding)]
    refine integrableOn_congr_fun (fun p _ => ?_) (by rw [e2]; exact measurableSet_uhp)
    simp only [Function.comp_apply, e3]
    rw [show (pt p).im = p.2 from pt_im p]
  · rw [volume_def, integral_withDensity_eq_integral_smul hm]
    simp only [e4]
    rw [← measurableEmbedding_coe.integral_map (fun z : ℂ => (1 / z.im) ^ 2 * G z), hmp, hr,
      ← e2, ← e1.setIntegral_preimage_emb
      (Complex.measurableEquivRealProd.symm.measurableEmbedding)]
    refine setIntegral_congr_fun (by rw [e2]; exact measurableSet_uhp) (fun p _ => ?_)
    simp only [e3]
    rw [show (pt p).im = p.2 from pt_im p]

/-- For functions of a complex variable `InDH m` is the condition `InD (m/2)` of
`MatrixCoefficient`, and the two norms agree. -/
theorem inDH_iff (m : ℤ) (F : ℂ → ℂ) :
    (InDH m (fun τ : ℍ => F τ) ↔ InD (m / 2) F) ∧
    ∫ τ : ℍ, ‖F τ‖ ^ 2 * τ.im ^ (m / 2 : ℝ) =
      ∫ p in uhp, ‖F (pt p)‖ ^ 2 * p.2 ^ ((m / 2 : ℝ) - 2) := by
  have h := integral_uhp fun z => ‖F z‖ ^ 2 * z.im ^ (m / 2 : ℝ)
  have h1 : ∀ p ∈ uhp, (1 / p.2) ^ 2 * (‖F (pt p)‖ ^ 2 * (pt p).im ^ (m / 2 : ℝ)) =
      ‖F (pt p)‖ ^ 2 * p.2 ^ ((m / 2 : ℝ) - 2) := by
    intro p hp
    have hp : 0 < p.2 := hp
    rw [pt_im, Real.rpow_sub hp, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    field_simp
  refine ⟨and_congr ?_ ?_, h.2.trans (setIntegral_congr_fun measurableSet_uhp h1)⟩
  · rw [UpperHalfPlane.mdifferentiable_iff]
    refine differentiableOn_congr fun z hz => ?_
    simp only [Function.comp_apply]
    rw [ofComplex_apply_of_im_pos hz]
  · exact h.1.trans (integrableOn_congr_fun h1 measurableSet_uhp)

lemma im_act_eq (g : Mp) (τ : ℍ) : (g.mat • τ : ℍ).im = τ.im / ‖g.root τ‖ ^ 4 := by
  have h1 : (g.mat • τ : ℍ).im = τ.im / normSq (jac g.mat τ) := by
    have h := UpperHalfPlane.im_smul_eq_div_normSq (g.mat : GL (Fin 2) ℝ) τ
    have hd : (g.mat : GL (Fin 2) ℝ).det.val = 1 := by simp
    rw [hd, abs_one, one_mul] at h
    exact h
  rw [h1, ← g.sq, normSq_eq_norm_sq, norm_pow, ← pow_mul]

/-- **The slash action of weight `m/2` preserves `D_{m/2}` and its norm.** -/
theorem slash_inDH (m : ℤ) (g : Mp) {F : ℍ → ℂ} (hF : InDH m F) :
    InDH m (slash m g F) ∧ ∫ τ : ℍ, ‖slash m g F τ‖ ^ 2 * τ.im ^ (m / 2 : ℝ) =
      ∫ τ : ℍ, ‖F τ‖ ^ 2 * τ.im ^ (m / 2 : ℝ) := by
  have h1 : ∀ τ : ℍ, ‖slash m g F τ‖ ^ 2 * τ.im ^ (m / 2 : ℝ) =
      (fun τ : ℍ => ‖F τ‖ ^ 2 * τ.im ^ (m / 2 : ℝ)) ((g.mat : GL (Fin 2) ℝ) • τ) := by
    intro τ
    have hr : 0 < ‖g.root τ‖ := norm_pos_iff.2 (g.root_ne_zero τ)
    have h2 : (‖g.root τ‖ ^ 4) ^ (m / 2 : ℝ) = (‖g.root τ‖ ^ m) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← zpow_natCast, ← zpow_mul,
        ← Real.rpow_intCast]
      congr 1; push_cast; ring
    change _ = ‖F (g.mat • τ)‖ ^ 2 * (g.mat • τ : ℍ).im ^ (m / 2 : ℝ)
    rw [im_act_eq, Real.div_rpow τ.im_pos.le (by positivity), h2, slash, norm_mul, norm_zpow,
      zpow_neg]
    field_simp
  have hp := measurePreserving_smul (g.mat : GL (Fin 2) ℝ) (volume : Measure ℍ)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hr := UpperHalfPlane.mdifferentiable_iff.1 g.holo
    have h2 := UpperHalfPlane.mdifferentiable_iff.1 (hF.1.comp (mdiff_act g.mat))
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact fun z hz => (DifferentiableWithinAt.zpow (hr z hz)
      (Or.inl (g.root_ne_zero _))).fun_mul (h2 z hz)
  · simp only [h1]
    exact (hp.integrable_comp_emb (measurableEmbedding_const_smul _)
      (g := fun τ : ℍ => ‖F τ‖ ^ 2 * τ.im ^ (m / 2 : ℝ))).2 hF.2
  · simp only [h1]
    exact integral_smul_eq_self (μ := (volume : Measure ℍ))
      (fun τ : ℍ => ‖F τ‖ ^ 2 * τ.im ^ (m / 2 : ℝ))

/-- **The left action preserves `D_{m/2}` and its norm.** -/
theorem lrep_inDH (m : ℤ) (g : Mp) {F : ℍ → ℂ} (hF : InDH m F) :
    InDH m (lrep m g F) ∧ ∫ τ : ℍ, ‖lrep m g F τ‖ ^ 2 * τ.im ^ (m / 2 : ℝ) =
      ∫ τ : ℍ, ‖F τ‖ ^ 2 * τ.im ^ (m / 2 : ℝ) := slash_inDH m _ hF

/-- The disc coordinate is in the unit disc. -/
lemma norm_disc_lt (τ : ℍ) : ‖disc τ‖ < 1 := by
  have h1 : 0 < ((τ : ℍ) : ℂ).im := τ.im_pos
  rw [disc, norm_div, div_lt_one (norm_pos_iff.2 (add_I_ne τ))]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, add_re, add_im, I_re, I_im]
  nlinarith

/-- `F_j` is in `D_{m/2}` for `m/2 > 1`. -/
theorem lowV_inDH {m : ℤ} (hm : 2 < m) (j : ℕ) : InDH m (lowV m j) := by
  have hk : (1 : ℝ) < m / 2 := by
    have : (2 : ℝ) < m := by exact_mod_cast hm
    linarith
  have h0 : InDH m (lowV m 0) := by
    have h := (inDH_iff m (lowF (m / 2))).1.2 (lowF_inD hk)
    refine (congrArg (InDH m) (funext fun τ => ?_)).mpr h
    rw [lowV, pow_zero, one_mul, lowF, qrt, ← cpow_mul_int]
    congr 1; push_cast; ring
  have hd : MDiff disc := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have h : DifferentiableOn ℂ (fun z : ℂ => (z - I) / (z + I)) {z | 0 < z.im} := fun z hz =>
      ((differentiableAt_id.sub_const I).div (differentiableAt_id.add_const I)
        (add_I_ne ⟨z, hz⟩)).differentiableWithinAt
    refine h.congr fun z hz => ?_
    simp only [Function.comp_apply, disc]
    rw [ofComplex_apply_of_im_pos hz]
  have h1 : ∀ τ, lowV m j τ = disc τ ^ j * lowV m 0 τ := fun τ => by simp [lowV]
  have h2 : MDiff (lowV m j) := by
    rw [funext h1]
    exact (hd.pow j).mul h0.1
  refine ⟨h2, h0.2.mono' ?_ (.of_forall fun τ => ?_)⟩
  · have c1 : Continuous (lowV m j) := h2.continuous
    refine Continuous.aestronglyMeasurable ((c1.norm.pow 2).mul ?_)
    exact UpperHalfPlane.continuous_im.rpow_const fun τ => Or.inl τ.im_pos.ne'
  · rw [Real.norm_of_nonneg (by have := τ.im_pos; positivity), h1, norm_mul, norm_pow]
    have h3 : ‖disc τ‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_disc_lt τ).le
    have h4 := norm_nonneg (lowV m 0 τ)
    have h5 : ‖disc τ‖ ^ j * ‖lowV m 0 τ‖ ≤ ‖lowV m 0 τ‖ := mul_le_of_le_one_left h4 h3
    have h6 : 0 ≤ τ.im ^ (m / 2 : ℝ) := Real.rpow_nonneg τ.im_pos.le _
    gcongr

/-! ### The `K̃`-finite vectors -/

/-- The point `i(1+w)/(1-w)` of the upper half-plane, for `|w| < 1`. -/
lemma cay_im {w : ℂ} (hw : ‖w‖ < 1) : 0 < (I * (1 + w) / (1 - w)).im := by
  have h0 : 1 - w ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h] at hw; simp at hw
  have h1 := normSq_pos.2 h0
  have h2 : w.re * w.re + w.im * w.im < 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  rw [div_im, ← sub_div]
  refine div_pos ?_ h1
  simp only [mul_im, mul_re, I_re, I_im, add_re, add_im, one_re, one_im, sub_re, sub_im]
  nlinarith

lemma disc_injective : Function.Injective disc := by
  intro τ τ' h
  have h1 := add_I_ne τ
  have h2 := add_I_ne τ'
  rw [disc, disc, div_eq_div_iff h1 h2] at h
  ext
  have h3 : (2 * I : ℂ) * (τ - τ') = 0 := by linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero I_ne_zero))

lemma iteratedDeriv_comp_mul_left (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    iteratedDeriv n (fun w => f (c * w)) = fun w => c ^ n * iteratedDeriv n f (c * w) := by
  induction n with
  | zero => funext w; simp
  | succ n ih =>
    funext w
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ, deriv_const_mul_field,
      deriv_comp_mul_left c (iteratedDeriv n f) w, smul_eq_mul]
    ring

/-- **The holomorphic functions of a fixed `K̃`-type.** A holomorphic function `F ≠ 0` on the upper
half-plane with `k̃(θ)·F = e^{iκθ} F` for all `θ` has `κ = m/2 + 2j` with an integer `j ≥ 0`, and it
is a multiple of `F_j`. -/
theorem eq_smul_lowV {m : ℤ} {F : ℍ → ℂ} (hF : MDiff F) (h0 : F ≠ 0) {κ : ℝ}
    (hK : ∀ θ, lrep m (Mp.kUp θ) F = exp (κ * θ * I) • F) :
    ∃ j : ℕ, κ = m / 2 + 2 * j ∧ ∃ c : ℂ, F = c • lowV m j := by
  set G : ℍ → ℂ := fun τ => F τ * qrt τ ^ m with hG
  have hGK : ∀ (θ : ℝ) (τ : ℍ),
      G ((Mp.kUp θ).mat • τ) = exp (((κ - m / 2 : ℝ) : ℂ) * θ * I) * G τ := by
    intro θ τ
    have h1 := congrFun (hK θ) τ
    rw [lrep_kUp, slash, Pi.smul_apply, smul_eq_mul, zpow_neg] at h1
    have h2 := zpow_ne_zero m ((Mp.kUp θ).root_ne_zero τ)
    have h3 : F ((Mp.kUp θ).mat • τ) = (Mp.kUp θ).root τ ^ m * (exp (κ * θ * I) * F τ) := by
      rw [← h1]; field_simp
    have h4 : exp (((κ - m / 2 : ℝ) : ℂ) * θ * I) =
        exp (κ * θ * I) * exp (-(θ / 2 : ℂ) * I) ^ m := by
      rw [← exp_int_mul, ← exp_add]; congr 1; push_cast; ring
    have h5 : (Mp.kUp θ).root τ ^ m * qrt ((Mp.kUp θ).mat • τ) ^ m =
        exp (-(θ / 2 : ℂ) * I) ^ m * qrt τ ^ m := by
      rw [← mul_zpow, qrt_kUp, mul_zpow]
    simp only [hG]
    rw [h3, h4]
    linear_combination exp (κ * θ * I) * F τ * h5
  set g : ℂ → ℂ := fun w => (G ∘ ofComplex) (I * (1 + w) / (1 - w)) with hg
  have hcay : ∀ w : ℂ, ‖w‖ < 1 → disc (ofComplex (I * (1 + w) / (1 - w))) = w := by
    intro w hw
    have h1 : 1 - w ≠ 0 := fun h => by
      rw [← sub_eq_zero.1 h] at hw; simp at hw
    rw [disc, ofComplex_apply_of_im_pos (cay_im hw)]
    have h2 : I * (1 + w) / (1 - w) + I = 2 * I / (1 - w) := by field_simp; ring
    have h3 : I * (1 + w) / (1 - w) - I = 2 * I * w / (1 - w) := by field_simp; ring
    change (I * (1 + w) / (1 - w) - I) / (I * (1 + w) / (1 - w) + I) = w
    have hI := I_ne_zero
    rw [h2, h3]
    field_simp
  have hgd : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    have h1 : DifferentiableOn ℂ (G ∘ ofComplex) {z | 0 < z.im} := by
      have a1 := UpperHalfPlane.mdifferentiable_iff.1 hF
      have a2 := UpperHalfPlane.mdifferentiable_iff.1 mdiff_qrt
      exact fun z hz => (a1 z hz).fun_mul
        (DifferentiableWithinAt.zpow (a2 z hz) (Or.inl (qrt_ne _)))
    refine h1.comp (fun w hw => ?_) fun w hw => cay_im (by simpa using hw)
    have hw : ‖w‖ < 1 := by simpa using hw
    have h2 : 1 - w ≠ 0 := fun h => by
      rw [← sub_eq_zero.1 h] at hw; simp at hw
    exact (((differentiableAt_id.const_add 1).const_mul I).fun_div
      (differentiableAt_id.const_sub 1) h2).differentiableWithinAt
  have hgK : ∀ (θ : ℝ) (w : ℂ), ‖w‖ < 1 →
      g (exp (((2 * θ : ℝ) : ℂ) * I) * w) = exp (((κ - m / 2 : ℝ) : ℂ) * θ * I) * g w := by
    intro θ w hw
    have hw' : ‖exp (((2 * θ : ℝ) : ℂ) * I) * w‖ < 1 := by
      rwa [norm_mul, norm_exp_ofReal_mul_I, one_mul]
    simp only [hg, Function.comp_apply]
    rw [← hGK]
    congr 1
    apply disc_injective
    rw [hcay _ hw', disc_kUp, hcay _ hw]
  have hD : ∀ (n : ℕ), iteratedDeriv n g 0 ≠ 0 → κ - m / 2 = 2 * n := by
    intro n hn
    by_contra hne
    have hne' : κ - m / 2 - 2 * n ≠ 0 := sub_ne_zero.2 hne
    set θ : ℝ := Real.pi / (κ - m / 2 - 2 * n) with hθ
    have h1 : (fun w => g (exp (((2 * θ : ℝ) : ℂ) * I) * w)) =ᶠ[𝓝 0]
        fun w => exp (((κ - m / 2 : ℝ) : ℂ) * θ * I) * g w := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw
      exact hgK θ w (by simpa using hw)
    have h2 := h1.iteratedDeriv_eq n
    rw [iteratedDeriv_comp_mul_left, iteratedDeriv_const_mul_field] at h2
    simp only [mul_zero] at h2
    have h3 := mul_right_cancel₀ hn h2
    have h4 : exp (((κ - m / 2 : ℝ) : ℂ) * θ * I) =
        exp (((2 * θ : ℝ) : ℂ) * I) ^ n * exp (Real.pi * I) := by
      rw [← exp_nat_mul, ← exp_add]
      congr 1
      have h5 : (κ - m / 2) * θ = n * (2 * θ) + Real.pi := by
        have h6 : (κ - m / 2 - 2 * n) * θ = Real.pi := mul_div_cancel₀ _ hne'
        linear_combination h6
      have h6 : (((κ - m / 2) * θ : ℝ) : ℂ) = ((n * (2 * θ) + Real.pi : ℝ) : ℂ) := by rw [h5]
      push_cast at h6 ⊢
      linear_combination I * h6
    rw [h4, exp_pi_mul_I] at h3
    have h5 := pow_ne_zero n (exp_ne_zero (((2 * θ : ℝ) : ℂ) * I))
    exact h5 (by linear_combination h3 / 2)
  have hFg : ∀ τ : ℍ, F τ = g (disc τ) * qrt τ ^ (-m) := by
    intro τ
    have h1 : ofComplex (I * (1 + disc τ) / (1 - disc τ)) = τ := by
      apply disc_injective
      rw [hcay _ (norm_disc_lt τ)]
    simp only [hg, Function.comp_apply, h1, hG]
    rw [mul_assoc, ← zpow_add₀ (qrt_ne τ), add_neg_cancel, zpow_zero, mul_one]
  have hsum : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun n : ℕ =>
      ((n.factorial : ℂ))⁻¹ • (w - 0) ^ n • iteratedDeriv n g 0) (g w) := fun w hw =>
    Complex.hasSum_taylorSeries_on_ball hgd (by simpa using hw)
  obtain ⟨N, hN⟩ : ∃ N, iteratedDeriv N g 0 ≠ 0 := by
    by_contra h
    push Not at h
    refine h0 (funext fun τ => ?_)
    have h1 := hsum _ (norm_disc_lt τ)
    simp only [h, smul_zero] at h1
    rw [hFg, h1.unique hasSum_zero, zero_mul]; rfl
  refine ⟨N, by linear_combination hD N hN, ((N.factorial : ℂ))⁻¹ * iteratedDeriv N g 0,
    funext fun τ => ?_⟩
  have h1 := hsum _ (norm_disc_lt τ)
  have h2 : HasSum (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (disc τ - 0) ^ n • iteratedDeriv n g 0)
      (((N.factorial : ℂ))⁻¹ • (disc τ - 0) ^ N • iteratedDeriv N g 0) := by
    refine hasSum_single N fun n hn => ?_
    have h3 : iteratedDeriv n g 0 = 0 := by
      by_contra h3
      have h4 := (hD n h3).symm.trans (hD N hN)
      exact hn (by exact_mod_cast mul_left_cancel₀ two_ne_zero h4)
    rw [h3, smul_zero, smul_zero]
  rw [hFg, h1.unique h2, Pi.smul_apply, lowV]
  simp only [smul_eq_mul, sub_zero]
  ring

/-- The `K̃`-finite vectors of `D_{m/2}`: the finite sums of vectors of `D_{m/2}` that have a
`K̃`-type. -/
def DK (m : ℤ) : Submodule ℂ (ℍ → ℂ) :=
  Submodule.span ℂ {F | InDH m F ∧ ∃ κ : ℝ, ∀ θ, lrep m (Mp.kUp θ) F = exp (κ * θ * I) • F}

/-- **The `K̃`-finite vectors of `D_k`**, `k = m/2 > 1`, are the combinations of the functions
`F_j`, `j ≥ 0`. The function `F_j` has the `K̃`-type `k + 2j`, so the `K̃`-types of `D_k` are
`k, k+2, k+4, …`, each once. -/
theorem DK_eq {m : ℤ} (hm : 2 < m) : DK m = Submodule.span ℂ (range (lowV m)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro F ⟨hF, κ, hK⟩
    rcases eq_or_ne F 0 with rfl | h0
    · exact Submodule.zero_mem _
    · obtain ⟨j, -, c, rfl⟩ := eq_smul_lowV hF.1 h0 hK
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rintro _ ⟨j, rfl⟩
    exact ⟨lowV_inDH hm j, _, fun θ => lrep_kUp_lowV m j θ⟩

/-! ### Theorem 7.3(2) -/

/-- The `K̃`-finite part of the kernel of `𝒥_0` on `π_{3/4,3/2}`. -/
def kerJ : Set (Mp → ℂ) :=
  {v | InPS (3 / 4) (((3 : ℤ) : ℝ) / 2) v ∧ KFinite v ∧ jacquet 0 v = 0}

/-- **Theorem 7.3(2): the kernel is `D_{3/2}`.** The boundary value at `∞` is a linear bijection of
the `K̃`-finite vectors of `D_{3/2}` onto the `K̃`-finite part of the kernel of `𝒥_0` on
`π_{3/4,3/2}`: every `K̃`-finite `F` in `D_{3/2}` has a boundary value, it is in the kernel, and
every `K̃`-finite vector of the kernel is the boundary value of exactly one such `F`. The bijection
sends `F_j` to the vector of `K̃`-type `3/2 + 2j`. By `HasBval.lrep` the boundary value of `h·F` is
the right translate by `h` of the boundary value of `F`, for every `h` in `Mp₂(ℝ)`. -/
theorem kernel_eq_lowest_weight :
    ∃ Φ : DK 3 →ₗ[ℂ] (Mp → ℂ), (∀ F : DK 3, HasBval 3 F (Φ F)) ∧ Function.Injective Φ ∧
      range Φ = kerJ ∧
      ∀ (j : ℕ) (h : lowV 3 j ∈ DK 3), Φ ⟨lowV 3 j, h⟩ = vec (3 / 4) (3 + 4 * j) := by
  have hv : ∀ j : ℕ, HasBval 3 (lowV 3 j) (vec (3 / 4) (3 + 4 * j)) := fun j => by
    have := hasBval_lowV 3 j
    push_cast at this ⊢
    exact this
  have hex : ∀ F ∈ DK 3, ∃ v, HasBval 3 F v ∧
      v ∈ Submodule.span ℂ (range fun j : ℕ => vec (3 / 4) (3 + 4 * j)) := by
    intro F hF
    rw [DK_eq (by norm_num)] at hF
    induction hF using Submodule.span_induction with
    | mem F h =>
      obtain ⟨j, rfl⟩ := h
      exact ⟨_, hv j, Submodule.subset_span ⟨j, rfl⟩⟩
    | zero =>
      refine ⟨0, ?_, Submodule.zero_mem _⟩
      have := (hv 0).smul 0
      rwa [zero_smul, zero_smul] at this
    | add F G _ _ h1 h2 =>
      obtain ⟨v, h1, h1'⟩ := h1
      obtain ⟨w, h2, h2'⟩ := h2
      exact ⟨v + w, h1.add h2, Submodule.add_mem _ h1' h2'⟩
    | smul c F _ h1 =>
      obtain ⟨v, h1, h1'⟩ := h1
      exact ⟨c • v, h1.smul c, Submodule.smul_mem _ c h1'⟩
  choose! φ hφ hφ' using hex
  let Φ : DK 3 →ₗ[ℂ] (Mp → ℂ) :=
    { toFun := fun F => φ F
      map_add' := fun F G => (hφ _ (F + G).2).unique ((hφ _ F.2).add (hφ _ G.2))
      map_smul' := fun c F => (hφ _ (c • F).2).unique ((hφ _ F.2).smul c) }
  have hΦ : ∀ F : DK 3, HasBval 3 F (Φ F) := fun F => hφ _ F.2
  have hΦj : ∀ (j : ℕ) (h : lowV 3 j ∈ DK 3), Φ ⟨lowV 3 j, h⟩ = vec (3 / 4) (3 + 4 * j) :=
    fun j h => (hΦ _).unique (hv j)
  have hmem : ∀ j, lowV 3 j ∈ DK 3 := fun j => by
    rw [DK_eq (by norm_num)]; exact Submodule.subset_span ⟨j, rfl⟩
  have hli : LinearIndependent ℂ fun j : ℕ => vec (3 / 4) (3 + 4 * (j : ℤ)) :=
    (linearIndependent_vec (3 / 4)).comp (fun j : ℕ => 3 + 4 * (j : ℤ))
      fun i j h => by simpa using h
  refine ⟨Φ, hΦ, ?_, ?_, hΦj⟩
  · refine (injective_iff_map_eq_zero Φ).2 fun F hF => ?_
    obtain ⟨F, hF'⟩ := F
    have h1 := hF'
    rw [DK_eq (by norm_num)] at h1
    obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h1
    have h2 : (⟨a.sum fun j x => x • lowV 3 j, hF'⟩ : DK 3) =
        a.sum fun j x => x • (⟨lowV 3 j, hmem j⟩ : DK 3) := by
      refine Subtype.ext ?_
      simp only [Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul]
    rw [h2, Finsupp.sum, map_sum] at hF
    simp only [map_smul, hΦj] at hF
    have h3 := linearIndependent_iff'.1 hli a.support a hF
    have h4 : a = 0 := by
      ext j
      by_contra hj
      exact hj (h3 j (Finsupp.mem_support_iff.2 hj))
    refine Subtype.ext ?_
    change (a.sum fun j x => x • lowV 3 j) = 0
    rw [h4, Finsupp.sum_zero_index]
  · rw [kerJ, ker_jacquet_zero]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨F, rfl⟩
      exact hφ' _ F.2
    · have h1 : Submodule.span ℂ (range fun j : ℕ => vec (3 / 4) (3 + 4 * j)) ≤
          LinearMap.range Φ := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨j, rfl⟩
        exact ⟨⟨lowV 3 j, hmem j⟩, hΦj j _⟩
      exact fun v hv => h1 hv

end ThreeModels
