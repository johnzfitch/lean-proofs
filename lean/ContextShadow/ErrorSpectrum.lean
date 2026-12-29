/-
"Every Context Casts a Shadow", Theorem 5.6, Corollaries 5.7 and 5.8 and Proposition 6.7: the
error of the reconstruction in the eigenbasis of the recency operator `L_k` with Neumann
conditions.

The eigenbasis, its eigenvalues and the energy identity `E(R) = Σ λ_n |c_n|²` are theorems of the
library `RecencyOperator`. This file states the consequences for errors with values in a
finite-dimensional Euclidean space `E`, which covers `ℝ^d` and the complex values of the quadrature
residual. The boundary terms of Corollary 5.8(i) and the trace of Proposition 6.7 are bounded by one
Sobolev inequality with explicit constants.
-/
import RecencyOperator.Isolation

namespace ContextShadow

open Real Set MeasureTheory RecencyOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Norms and coefficients -/

/-- The squared norm `‖R‖² = ∫_ε^Y ‖R(y)‖² y^{k-2} dy` of `L²(dμ_k)`. -/
noncomputable def normSq (k ε Y : ℝ) (R : ℝ → E) : ℝ := ∫ y in ε..Y, ‖R y‖ ^ 2 * y ^ (k - 2)

/-- The coefficient `c_n = ∫ φ_n R dμ_k` on the normalized eigenfunction `φ_n` of `L_k`. -/
noncomputable def coef (k ε Y : ℝ) (R : ℝ → E) (n : ℕ) : E :=
  ∫ y in ε..Y, y ^ (k - 2) • phi k ε Y n y • R y

/-- `L_k R = -y^{2-k} (y^k R')'` for functions with values in `E`, as a function of `R'`. -/
noncomputable def recOp (k : ℝ) (R' : ℝ → E) (y : ℝ) : E :=
  -(y ^ (2 - k) • deriv (fun z => z ^ k • R' z) y)

/-- `R ∈ H²(X_{ε,Y})` with derivative `R'`: `y^k R'` is absolutely continuous and `L_k R` is square
integrable. No condition is imposed at the endpoints. -/
structure H2Dom (k ε Y : ℝ) (R R' : ℝ → E) : Prop where
  hasDeriv : ∀ y ∈ Icc ε Y, HasDerivWithinAt R (R' y) (Icc ε Y) y
  ac : AbsolutelyContinuousOnInterval (fun y => y ^ k • R' y) ε Y
  sq : MemLp (recOp k R') 2 (muP k ε Y)

/-- The squared graph norm `‖R‖² + E(R) + ‖L_k R‖²` of Lemma 5.5. -/
noncomputable def graphNormSq (k ε Y : ℝ) (R R' : ℝ → E) : ℝ :=
  normSq k ε Y R + energy k ε Y R + normSq k ε Y (recOp k R')

variable {k ε Y : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma normSq_nonneg (hε : 0 < ε) (hY : ε < Y) (R : ℝ → E) : 0 ≤ normSq k ε Y R :=
  intervalIntegral.integral_nonneg hY.le fun _ hy =>
    mul_nonneg (sq_nonneg _) (rpow_nonneg (hε.le.trans hy.1) _)

omit [FiniteDimensional ℝ E] in
lemma energy_nonneg (hε : 0 < ε) (hY : ε < Y) (R : ℝ → E) : 0 ≤ energy k ε Y R :=
  intervalIntegral.integral_nonneg hY.le fun _ hy =>
    mul_nonneg (rpow_nonneg (hε.le.trans hy.1) _) (sq_nonneg _)

/-! ### Reduction to `ℝ^d` -/

/-- The coordinates in an orthonormal basis of `E`. -/
noncomputable def coords (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  (stdOrthonormalBasis ℝ E).repr

lemma deriv_coords (R : ℝ → E) (y : ℝ) :
    deriv (fun y => coords E (R y)) y = coords E (deriv R y) := by
  have h := (coords E).toContinuousLinearEquiv.comp_fderiv (f := R) (x := y)
  have h2 := congrArg (fun T : ℝ →L[ℝ] _ => T 1) h
  have h3 : (fun y => coords E (R y)) = coords E ∘ R := rfl
  rw [h3]
  simpa using h2

lemma energy_coords (R : ℝ → E) : energy k ε Y (fun y => coords E (R y)) = energy k ε Y R := by
  simp only [energy, deriv_coords, LinearIsometryEquiv.norm_map]

lemma formDom_coords {R : ℝ → E} (h : FormDom k ε Y R) :
    FormDom k ε Y fun y => coords E (R y) := by
  refine ⟨(coords E).lipschitzWith.comp_absolutelyContinuousOnInterval h.ac, ?_⟩
  simp only [deriv_coords, LinearIsometryEquiv.norm_map]
  exact h.int

lemma vcoeff_coords (R : ℝ → E) (n : ℕ) :
    vcoeff k ε Y (fun y => coords E (R y)) n = coords E (coef k ε Y R n) := by
  have h : ∀ y, y ^ (k - 2) • phi k ε Y n y • coords E (R y) =
      coords E (y ^ (k - 2) • phi k ε Y n y • R y) := fun y => by rw [map_smul, map_smul]
  rw [vcoeff, coef, intervalIntegral.integral_congr fun y _ => h y,
    intervalIntegral.intervalIntegral_eq_integral_uIoc,
    intervalIntegral.intervalIntegral_eq_integral_uIoc, map_smul]
  congr 1
  exact (coords E).toContinuousLinearEquiv.integral_comp_comm _

/-- **The energy in the eigenbasis**: `E(R) = Σ_n λ_n ‖c_n‖²` for every `R` of finite energy,
without a condition at the endpoints. -/
theorem hasSum_energy (hε : 0 < ε) (hY : ε < Y) {R : ℝ → E} (h : FormDom k ε Y R) :
    HasSum (fun n => lam k (log (Y / ε)) n * ‖coef k ε Y R n‖ ^ 2) (energy k ε Y R) := by
  have h1 := hasSum_energy_vec hε hY (formDom_coords h)
  rw [energy_coords] at h1
  simpa only [vcoeff_coords, LinearIsometryEquiv.norm_map] using h1

/-- Parseval's identity. -/
theorem hasSum_normSq (hε : 0 < ε) (hY : ε < Y) {R : ℝ → E} (h : MemLp R 2 (muP k ε Y)) :
    HasSum (fun n => ‖coef k ε Y R n‖ ^ 2) (normSq k ε Y R) := by
  have h0 : MemLp (fun y => coords E (R y)) 2 (muP k ε Y) :=
    (coords E).lipschitzWith.comp_memLp (map_zero _) h
  have h1 := (isL2Basis_phi hε hY).hasSum_sq_vec h0
  simp only [← vcoeff_eq hε hY, vcoeff_coords, LinearIsometryEquiv.norm_map] at h1
  rwa [integral_muP hε hY] at h1

/-! ### Theorem 5.6 -/

lemma tail_le {c l : ℕ → ℝ} {S Λ : ℝ} (hc : ∀ n, 0 ≤ c n) (hl : ∀ n, 0 ≤ l n) (hΛ : 0 < Λ)
    (h : HasSum (fun n => l n * c n) S) :
    Summable ({n | Λ < l n}.indicator c) ∧ ∑' n, {n | Λ < l n}.indicator c n ≤ Λ⁻¹ * S := by
  have h1 : ∀ n, {n | Λ < l n}.indicator c n ≤ Λ⁻¹ * (l n * c n) := by
    intro n
    by_cases hn : Λ < l n
    · rw [indicator_of_mem (by exact hn), inv_mul_eq_div, le_div_iff₀ hΛ, mul_comm]
      exact mul_le_mul_of_nonneg_right hn.le (hc n)
    · rw [indicator_of_notMem (by exact hn)]
      have := mul_nonneg (hl n) (hc n)
      positivity
  have h2 : ∀ n, 0 ≤ {n | Λ < l n}.indicator c n := fun n => indicator_nonneg (fun n _ => hc n) n
  have h3 := h.mul_left Λ⁻¹
  have h4 := Summable.of_nonneg_of_le h2 h1 h3.summable
  exact ⟨h4, h4.tsum_le_of_sum_le fun s => (Finset.sum_le_sum fun n _ => h1 n).trans
    (sum_le_hasSum s (fun n _ => mul_nonneg (inv_nonneg.2 hΛ.le) (mul_nonneg (hl n) (hc n))) h3)⟩

/-- **Theorem 5.6, equation (25), the first inequality.** For every `R` of finite energy on `[ε,
Y]`, with values in a finite-dimensional Euclidean space, and every `Λ > 0` `Σ_{λ_n > Λ} ‖c_n‖² ≤
Λ⁻¹ E(R)`. No condition is imposed at the endpoints. -/
theorem spectral_tail (hε : 0 < ε) (hY : ε < Y) {R : ℝ → E} (h : FormDom k ε Y R) {Λ : ℝ}
    (hΛ : 0 < Λ) :
    Summable ({n | Λ < lam k (log (Y / ε)) n}.indicator fun n => ‖coef k ε Y R n‖ ^ 2) ∧
    ∑' n, {n | Λ < lam k (log (Y / ε)) n}.indicator (fun n => ‖coef k ε Y R n‖ ^ 2) n ≤
      Λ⁻¹ * energy k ε Y R :=
  tail_le (fun _ => sq_nonneg _) (lam_nonneg hε hY) hΛ (hasSum_energy hε hY h)

/-! ### Linear functionals -/

lemma ae_deriv_functional {P : ℝ → E} (hY : ε < Y) (hP : AbsolutelyContinuousOnInterval P ε Y)
    (l : E →L[ℝ] ℝ) : ∀ᵐ y ∂volume.restrict (Ioc ε Y),
      HasDerivAt P (deriv P y) y ∧ deriv (fun y => l (P y)) y = l (deriv P y) := by
  have h1 := hP.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae h1] with y hy h2
  have h3 := (h2 (by rw [uIcc_of_le hY.le]; exact Ioc_subset_Icc_self hy)).hasDerivAt
  exact ⟨h3, (l.hasFDerivAt.comp_hasDerivAt y h3).deriv⟩

omit [FiniteDimensional ℝ E] in
lemma ac_functional {P : ℝ → E} (hP : AbsolutelyContinuousOnInterval P ε Y) (l : E →L[ℝ] ℝ) :
    AbsolutelyContinuousOnInterval (fun y => l (P y)) ε Y :=
  l.lipschitzWith.comp_absolutelyContinuousOnInterval hP

lemma H2Dom.functional (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R')
    (l : E →L[ℝ] ℝ) : H2Dom k ε Y (fun y => l (R y)) (fun y => l (R' y)) ∧
      ∀ᵐ y ∂volume.restrict (Ioc ε Y), recOp k (fun y => l (R' y)) y = l (recOp k R' y) := by
  have h1 : (fun y => y ^ k • l (R' y)) = fun y => l (y ^ k • R' y) := by
    funext y; rw [map_smul]
  have h2 : ∀ᵐ y ∂volume.restrict (Ioc ε Y),
      recOp k (fun y => l (R' y)) y = l (recOp k R' y) := by
    filter_upwards [ae_deriv_functional hY h.ac l] with y hy
    rw [recOp, recOp, h1, hy.2, map_neg, map_smul]
  refine ⟨⟨fun y hy => ?_, ?_, ?_⟩, h2⟩
  · exact l.hasFDerivAt.comp_hasDerivWithinAt y (h.hasDeriv y hy)
  · rw [h1]; exact ac_functional h.ac l
  · refine (l.comp_memLp' h.sq).ae_eq ?_
    exact (ae_muP_iff hε).2 (h2.mono fun y hy => hy.symm)

/-! ### The boundary terms -/

lemma continuousOn_rpow_Icc' (hε : 0 < ε) (p : ℝ) : ContinuousOn (fun y : ℝ => y ^ p) (Icc ε Y) :=
  fun _ hy => (continuousAt_rpow_const _ _ (Or.inl (hε.trans_le hy.1).ne')).continuousWithinAt

omit [FiniteDimensional ℝ E] in
lemma H2Dom.continuousOn (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R') :
    ContinuousOn R (Icc ε Y) ∧ ContinuousOn R' (Icc ε Y) := by
  refine ⟨fun y hy => (h.hasDeriv y hy).continuousWithinAt, ?_⟩
  have h1 := h.ac.continuousOn
  rw [uIcc_of_le hY.le] at h1
  refine ((continuousOn_rpow_Icc' hε (-k)).smul h1).congr fun y hy => ?_
  change R' y = y ^ (-k) • y ^ k • R' y
  rw [smul_smul, ← rpow_add (hε.trans_le hy.1)]
  simp

/-- Integration by parts twice, for real-valued functions. -/
lemma pip_recOp_phi (hε : 0 < ε) (hY : ε < Y) {u u' : ℝ → ℝ} (h : H2Dom k ε Y u u') (n : ℕ) :
    pip k ε Y (recOp k u') (phi k ε Y n) = lam k (log (Y / ε)) n * pip k ε Y u (phi k ε Y n) -
      (phi k ε Y n Y * (Y ^ k * u' Y) - phi k ε Y n ε * (ε ^ k * u' ε)) := by
  obtain ⟨w', hw, he⟩ := recencyDom_phi (k := k) hε hY n
  obtain ⟨hc, hc'⟩ := h.continuousOn hε hY
  have hac : AbsolutelyContinuousOnInterval u ε Y := ac_of_hasDerivWithinAt hY.le h.hasDeriv hc'
  have hP : AbsolutelyContinuousOnInterval (fun y => y ^ k * u' y) ε Y := h.ac
  have h1 := integral_mul_deriv hY.le (hw.ac_fun hε hY).1 hP
  have h2 := integral_mul_deriv hY.le hac hw.ac
  rw [hw.left, hw.right, mul_zero, mul_zero, mul_zero, mul_zero, sub_zero, zero_sub] at h2
  have h3 : ∫ y in Ioc ε Y, deriv (phi k ε Y n) y * (y ^ k * u' y) =
      ∫ y in Ioc ε Y, deriv u y * (y ^ k * w' y) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_deriv_eq hw.hasDeriv, ae_deriv_eq h.hasDeriv] with y e1 e2
    rw [e1, e2]; ring
  have h4 : pip k ε Y (recOp k u') (phi k ε Y n) =
      -∫ y in Ioc ε Y, phi k ε Y n y * deriv (fun y => y ^ k * u' y) y := by
    rw [pip, intervalIntegral.integral_of_le hY.le, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have hy0 : 0 < y := hε.trans hy.1
    have e : y ^ (2 - k) * y ^ (k - 2) = 1 := by rw [← rpow_add hy0]; simp
    simp only [recOp, smul_eq_mul]
    linear_combination (-deriv (fun z => z ^ k * u' z) y * phi k ε Y n y) * e
  have h5 : ∫ y in Ioc ε Y, u y * deriv (fun y => y ^ k * w' y) y =
      -(lam k (log (Y / ε)) n * pip k ε Y u (phi k ε Y n)) := by
    rw [pip, intervalIntegral.integral_of_le hY.le, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [he, ae_restrict_mem measurableSet_Ioc] with y e1 hy
    have hy0 : 0 < y := hε.trans hy.1
    have e : y ^ (2 - k) * y ^ (k - 2) = 1 := by rw [← rpow_add hy0]; simp
    rw [recencyOp] at e1
    linear_combination (-u y * y ^ (k - 2)) * e1 - u y * deriv (fun z => z ^ k * w' z) y * e
  rw [h4, h1, h3]
  linarith

/-- The coefficient of `l ∘ R` is `l` of the coefficient of `R`. -/
lemma coef_functional (hε : 0 < ε) (hY : ε < Y) {R : ℝ → E} (h : MemLp R 2 (muP k ε Y))
    (l : E →L[ℝ] ℝ) (n : ℕ) : l (coef k ε Y R n) = pip k ε Y (fun y => l (R y)) (phi k ε Y n) := by
  have h1 : Integrable (fun y => phi k ε Y n y • R y) (muP k ε Y) :=
    memLp_one_iff_integrable.1 (((isL2Basis_phi hε hY).memLp n).smul h)
  have h2 : coef k ε Y R n = ∫ y, phi k ε Y n y • R y ∂muP k ε Y :=
    (integral_muP_vec hε hY _).symm
  rw [h2, ← l.integral_comp_comm h1, pip_eq hε hY]
  exact integral_congr_ae (ae_of_all _ fun y => by simp [mul_comm])

lemma H2Dom.memLp (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R') :
    MemLp R 2 (muP k ε Y) := by
  have := isFiniteMeasure_muP (k := k) hε hY
  have hc := (h.continuousOn hε hY).1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine MemLp.of_bound (C := C) ?_ ((ae_muP_iff hε).2 ?_)
  · have h1 : muP k ε Y ≪ volume.restrict (Ioc ε Y) := fun s hs => by
      have h2 : ∀ᵐ y ∂volume.restrict (Ioc ε Y), y ∉ s := measure_eq_zero_iff_ae_notMem.1 hs
      exact measure_eq_zero_iff_ae_notMem.2 ((ae_muP_iff hε).2 h2)
    exact ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mono_ac h1
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hC y (Ioc_subset_Icc_self hy)

/-- **Integration by parts twice**, the first step of the proof of Corollary 5.8:
`λ_n c_n = ⟨L_k R, φ_n⟩ + [y^k R' φ_n]_ε^Y`. -/
theorem coef_recOp (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R') (n : ℕ) :
    lam k (log (Y / ε)) n • coef k ε Y R n = coef k ε Y (recOp k R') n +
      (phi k ε Y n Y • Y ^ k • R' Y - phi k ε Y n ε • ε ^ k • R' ε) := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun l => ?_
  obtain ⟨h1, h2⟩ := h.functional hε hY l
  have h3 := pip_recOp_phi hε hY h1 n
  have h4 : pip k ε Y (recOp k fun y => l (R' y)) (phi k ε Y n) =
      pip k ε Y (fun y => l (recOp k R' y)) (phi k ε Y n) := by
    rw [pip_eq hε hY, pip_eq hε hY]
    refine integral_congr_ae ?_
    filter_upwards [(ae_muP_iff hε).2 h2] with y hy
    rw [hy]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, coef_functional hε hY (h.memLp hε hY),
    coef_functional hε hY h.sq]
  rw [← h4, h3]
  ring

omit [FiniteDimensional ℝ E] in
lemma H2Dom.formDom (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R') :
    FormDom k ε Y R ∧ energy k ε Y R = ∫ y in ε..Y, y ^ k * ‖R' y‖ ^ 2 := by
  obtain ⟨-, hc⟩ := h.continuousOn hε hY
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have h1 : AbsolutelyContinuousOnInterval R ε Y := by
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := C.toNNReal) ?_
    rw [uIcc_of_le hY.le]
    refine (convex_Icc ε Y).lipschitzOnWith_of_nnnorm_hasDerivWithin_le h.hasDeriv fun t ht => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hC t ht).trans (le_coe_toNNReal C)
  have h2 : ∀ᵐ y ∂volume.restrict (Ioc ε Y), deriv R y = R' y := by
    filter_upwards [ae_mem_Ioo ε Y] with y hy
    exact ((h.hasDeriv y (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)).deriv
  have h3 : ContinuousOn (fun y => y ^ k * ‖R' y‖ ^ 2) (Icc ε Y) :=
    (continuousOn_rpow_Icc' hε k).mul (hc.norm.pow 2)
  refine ⟨⟨h1, ?_⟩, ?_⟩
  · have h4 := h3.intervalIntegrable_of_Icc (μ := volume) hY.le
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le] at h4 ⊢
    refine h4.congr ?_
    filter_upwards [h2] with y hy
    rw [hy]
  · rw [energy, intervalIntegral.integral_of_le hY.le, intervalIntegral.integral_of_le hY.le]
    refine integral_congr_ae ?_
    filter_upwards [h2] with y hy
    rw [hy]

/-- **Theorem 5.6, the Neumann case.** If moreover `R'(ε) = R'(Y) = 0` and `L_k R` is square
integrable, then `Σ_{λ_n > Λ} ‖c_n‖² ≤ Λ⁻² ‖L_k R‖²`. -/
theorem spectral_tail_neumann (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R')
    (h0 : R' ε = 0) (h1 : R' Y = 0) {Λ : ℝ} (hΛ : 0 < Λ) :
    Summable ({n | Λ < lam k (log (Y / ε)) n}.indicator fun n => ‖coef k ε Y R n‖ ^ 2) ∧
    ∑' n, {n | Λ < lam k (log (Y / ε)) n}.indicator (fun n => ‖coef k ε Y R n‖ ^ 2) n ≤
      (Λ ^ 2)⁻¹ * normSq k ε Y (recOp k R') := by
  have h2 := hasSum_normSq hε hY h.sq
  have h3 : ∀ n, ‖coef k ε Y (recOp k R') n‖ ^ 2 =
      lam k (log (Y / ε)) n ^ 2 * ‖coef k ε Y R n‖ ^ 2 := fun n => by
    have := coef_recOp hε hY h n
    rw [h0, h1, smul_zero, smul_zero, smul_zero, smul_zero, sub_zero, add_zero] at this
    rw [← this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [h3] at h2
  have h4 := tail_le (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (pow_pos hΛ 2) h2
  have h5 : {n | Λ ^ 2 < lam k (log (Y / ε)) n ^ 2} = {n | Λ < lam k (log (Y / ε)) n} := by
    ext n
    exact pow_lt_pow_iff_left₀ hΛ.le (lam_nonneg hε hY n) two_ne_zero
  rwa [h5] at h4

end ContextShadow
