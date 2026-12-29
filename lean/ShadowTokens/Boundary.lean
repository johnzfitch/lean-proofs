/-
"Shadow Tokens: Mathematical Proofs", Remark 5.3 (the domain hypothesis).

* A step shadow with a jump does not lie in the domain of `L_k`. Its coefficients are `O(1/n)` and
  the squared norm of the truncation error is `O(1/r)`.
* A shadow of class `C²` on `[ε, Y]` that need not satisfy the Neumann conditions has coefficients
  `O(1/n²)` and truncation error `O(1/r³)`.
* For a shadow of class `C²` the rate `O(1/r⁴)` holds only if the Neumann conditions hold.

For the second and the third statement `L_k v_n = λ_n v_n` is integrated against `g` by parts twice:
`λ_n ⟨g, v_n⟩ = Y^k g'(Y) v_n(Y) - ε^k g'(ε) v_n(ε) + ⟨L_k g, v_n⟩`.
-/
import ShadowTokens.Truncation
import ShadowTokens.Weights

namespace ShadowTokens

open Real MeasureTheory Set Filter Topology
open RecencyOperator hiding step truncation truncation_rate

variable {k ε Y : ℝ} {d N : ℕ}

/-! ### The step shadow -/

/-- **Remark 5.3.** A step shadow with a jump at an interior node, `y_{j-1} < y_j < y_{j+1}` and
`h_j ≠ h_{j+1}`, does not lie in the domain of `L_k`: some component does not agree almost
everywhere with a function of the domain. -/
theorem stepShadow_not_mem {y : ℕ → ℝ} (hy : IsPartition ε Y N y)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) {i j : Fin N} (hij : (j : ℕ) = i + 1)
    (h1 : y i < y (i + 1)) (h2 : y (i + 1) < y (i + 2)) (hne : h i ≠ h j) :
    ∃ l, ¬ ∃ u u', RecencyDom k ε Y u u' ∧
      (fun z => stepShadow y h z l) =ᵐ[volume.restrict (Ioc ε Y)] u := by
  obtain ⟨l, hl⟩ : ∃ l, h i l ≠ h j l := by
    by_contra! hc
    exact hne (PiLp.ext hc)
  have hj := hy.mem j
  rw [hij] at hj
  refine ⟨l, jump_not_mem (hy.mem i).1 h1 h2 hj.2.2 (fun z hz => ?_) (fun z hz => ?_) hl⟩
  · simp only [stepShadow_eq hy h i ⟨hz.1.le, hz.2⟩]
  · simp only [stepShadow_eq hy h j (z := z) (by rw [hij]; exact ⟨hz.1.le, hz.2⟩)]

/-- **Remark 5.3**, the integral over one piece: `∫_p^q v_n dμ_k = -λ_n⁻¹ [y^k v_n'(y)]_p^q` for
`n ≥ 1`. -/
theorem integral_mode_piece (hε : 0 < ε) (hY : ε < Y) {n : ℕ} (hn : n ≠ 0) {v' : ℝ → ℝ}
    (h : RecencyDom k ε Y (phi k ε Y n) v') {p q : ℝ} (hp : ε ≤ p) (hpq : p ≤ q) (hq : q ≤ Y) :
    ∫ y in p..q, phi k ε Y n y * y ^ (k - 2) =
      -(lam k (log (Y / ε)) n)⁻¹ * (q ^ k * v' q - p ^ k * v' p) :=
  integral_phi_piece hε hY hn h hp hpq hq

/-- **Remark 5.3**, the step shadow: `‖c_n‖ = O(1/n)`, and the squared norm of the truncation error
is `O(1/r)`. -/
theorem stepShadow_tail (hε : 0 < ε) (hY : ε < Y) {y : ℕ → ℝ} (hy : IsPartition ε Y N y)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, (∀ n : ℕ, n ≠ 0 → ‖robinCoeff k ε Y (stepShadow y h) n‖ ≤ C / n) ∧
      ∀ r : ℕ, 1 ≤ r → normSq k ε Y (fun z => stepShadow y h z -
        robinTrunc k ε Y (stepShadow y h) r z) ≤ C / r := by
  obtain ⟨C, h1, h2⟩ := step_remainder (k := k) hε hY (a := fun j : Fin N => y j)
    (b := fun j => y (j + 1)) hy.mem h
  refine ⟨max C (2 * C ^ 2), fun n hn => ?_, fun r hr => ?_⟩
  · rw [robinCoeff_eq]
    exact (h1 n hn).trans (by gcongr; exact le_max_left _ _)
  · rw [normSq]
    simp_rw [congrFun (sub_robinTrunc (stepShadow y h) r) _]
    exact (h2 r hr).trans (by gcongr; exact le_max_right _ _)

/-! ### Two integrations by parts -/

/-- The Wronskian identity: for `g` with the derivative `g'`, `y^k g'` absolutely continuous and
`L_k g` square-integrable, `λ_n ⟨g, v_n⟩ = Y^k g'(Y) v_n(Y) - ε^k g'(ε) v_n(ε) + ⟨L_k g, v_n⟩`. -/
theorem lam_mul_pip (hε : 0 < ε) (hY : ε < Y) {g g' : ℝ → ℝ}
    (hg : ∀ y ∈ Icc ε Y, HasDerivWithinAt g (g' y) (Icc ε Y) y)
    (hac : AbsolutelyContinuousOnInterval (fun y => y ^ k * g' y) ε Y)
    (hsq : MemLp (recencyOp k g') 2 (muP k ε Y)) (n : ℕ) :
    lam k (log (Y / ε)) n * pip k ε Y g (phi k ε Y n) =
      Y ^ k * g' Y * phi k ε Y n Y - ε ^ k * g' ε * phi k ε Y n ε +
        pip k ε Y (recencyOp k g') (phi k ε Y n) := by
  have hb := isL2Basis_phi (k := k) hε hY
  obtain ⟨v', hv, he⟩ := recencyDom_phi (k := k) hε hY n
  set φ := phi k ε Y n with hφ
  set l := lam k (log (Y / ε)) n with hl
  have hgc : ContinuousOn g' (Icc ε Y) := by
    have h1 := (ac_rpow hε hY (-k)).continuousOn.mul hac.continuousOn
    rw [uIcc_of_le hY.le] at h1
    refine h1.congr fun y hy => ?_
    have := hε.trans_le hy.1
    change g' y = y ^ (-k) * (y ^ k * g' y)
    rw [← mul_assoc, ← rpow_add this]; simp
  have hgac := ac_of_hasDerivWithinAt hY.le hg hgc
  have hφac := (hv.ac_fun hε hY).1
  have hW : AbsolutelyContinuousOnInterval
      (fun y => y ^ k * g' y * φ y - g y * (y ^ k * v' y)) ε Y :=
    (hac.mul hφac).sub (hgac.mul hv.ac)
  have hgm : MemLp g 2 (muP k ε Y) := by
    rw [muP_eq hε hY, memLp_liou hε measurableSet_Ioc]
    exact ac_memLp (span_pos hε hY).le (ac_liou hε hY hgac)
  have h1 := hW.integral_deriv_eq_sub
  rw [hv.left, hv.right] at h1
  simp only [mul_zero, sub_zero] at h1
  have h2 : ∫ y in ε..Y, deriv (fun y => y ^ k * g' y * φ y - g y * (y ^ k * v' y)) y =
      ∫ y, (l * (g y * φ y) - recencyOp k g' y * φ y) ∂muP k ε Y := by
    rw [integral_muP hε hY, intervalIntegral.integral_of_le hY.le,
      intervalIntegral.integral_of_le hY.le]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo ε Y, ae_hasDerivAt hY.le hac, ae_hasDerivAt hY.le hv.ac, he]
      with y hy h3 h4 h5
    have hy0 := hε.trans hy.1
    have h6 := hasDerivAt_of_mem_Ioo hg hy
    have h7 := hasDerivAt_of_mem_Ioo hv.hasDeriv hy
    have h8 : HasDerivAt (fun y => y ^ k * g' y * φ y - g y * (y ^ k * v' y)) _ y :=
      (h3.mul h7).sub (h6.mul h4)
    rw [h8.deriv]
    have e : y ^ (2 - k) * y ^ (k - 2) = 1 := by rw [← rpow_add hy0]; simp
    simp only [recencyOp] at h5 ⊢
    linear_combination (g y * y ^ (k - 2)) * h5 +
      (deriv (fun z => z ^ k * v' z) y * g y - deriv (fun z => z ^ k * g' z) y * φ y) * e
  rw [h2, integral_sub ((integrable_mul hgm (hb.memLp n)).const_mul l)
    (integrable_mul hsq (hb.memLp n)), integral_const_mul] at h1
  rw [pip_eq hε hY, pip_eq hε hY]
  linear_combination h1

/-- The normalized Robin modes are bounded, uniformly in `n ≥ 1`. -/
lemma nmode_sq_le (β : ℝ) {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    nmode β L n t ^ 2 ≤ 2 / L := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [nmode, div_pow, sq_sqrt (integral_mode_sq_pos β hL n).le, integral_mode_sq β hL hn,
    mode_eq β L hn, div_le_div_iff₀ (by positivity) hL]
  set x := n * π * t / L
  set c := β * L / (n * π) with hc
  have h1 : β ^ 2 * L ^ 2 / (n ^ 2 * π ^ 2) = c ^ 2 := by rw [hc]; ring
  rw [h1]
  have h2 := sin_sq_add_cos_sq x
  have h3 : (cos x + c * sin x) ^ 2 ≤ 1 + c ^ 2 := by
    nlinarith [sq_nonneg (sin x - c * cos x)]
  nlinarith

lemma phi_bound (hε : 0 < ε) (hY : ε < Y) {y : ℝ} (hy : 0 < y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → |phi k ε Y n y| ≤ C := by
  have hL := span_pos hε hY
  refine ⟨y ^ (-shift k) * √(2 / log (Y / ε)), by positivity, fun n hn => ?_⟩
  rw [phi, linv, abs_mul, abs_of_pos (rpow_pos_of_pos hy _)]
  exact mul_le_mul_of_nonneg_left (abs_le_sqrt (nmode_sq_le _ hL hn _)) (rpow_nonneg hy.le _)

lemma inv_lam_le (k : ℝ) {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : n ≠ 0) :
    (lam k L n)⁻¹ ≤ (L / π) ^ 2 / n ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h1 : n ^ 2 * π ^ 2 / L ^ 2 ≤ lam k L n := by
    rw [lam_of_ne_zero k L hn]; nlinarith [sq_nonneg (k - 1)]
  refine (inv_anti₀ (by positivity) h1).trans (le_of_eq ?_)
  rw [inv_div, div_pow, div_div, mul_comm]

/-- The coefficients are `O(1/n²)`, for a real function. -/
lemma pip_phi_le (hε : 0 < ε) (hY : ε < Y) {g g' : ℝ → ℝ}
    (hg : ∀ y ∈ Icc ε Y, HasDerivWithinAt g (g' y) (Icc ε Y) y)
    (hac : AbsolutelyContinuousOnInterval (fun y => y ^ k * g' y) ε Y)
    (hsq : MemLp (recencyOp k g') 2 (muP k ε Y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → |pip k ε Y g (phi k ε Y n)| ≤ C / n ^ 2 := by
  have hL := span_pos hε hY
  have hb := isL2Basis_phi (k := k) hε hY
  obtain ⟨A, hA, h1⟩ := phi_bound (k := k) hε hY (hε.trans hY)
  obtain ⟨B, hB, h2⟩ := phi_bound (k := k) hε hY hε
  set D := √(∫ y, recencyOp k g' y ^ 2 ∂muP k ε Y) with hD
  have h3 : ∀ n, |pip k ε Y (recencyOp k g') (phi k ε Y n)| ≤ D := fun n => by
    have h := hb.hasSum_sq hsq
    refine abs_le_sqrt ?_
    rw [pip_eq hε hY, ← h.tsum_eq]
    exact h.summable.le_tsum n fun m _ => sq_nonneg _
  set M := |Y ^ k * g' Y| * A + |ε ^ k * g' ε| * B + D with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨(log (Y / ε) / π) ^ 2 * M, by positivity, fun n hn => ?_⟩
  have hl := lam_pos k hL hn
  have h4 := lam_mul_pip hε hY hg hac hsq n
  have h5 : |lam k (log (Y / ε)) n * pip k ε Y g (phi k ε Y n)| ≤ M := by
    rw [h4]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) (h3 n))
    rw [abs_mul (Y ^ k * g' Y), abs_mul (ε ^ k * g' ε)]
    exact add_le_add (mul_le_mul_of_nonneg_left (h1 n hn) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (h2 n hn) (abs_nonneg _))
  rw [abs_mul, abs_of_pos hl, mul_comm, ← le_div_iff₀ hl] at h5
  calc |pip k ε Y g (phi k ε Y n)| ≤ (lam k (log (Y / ε)) n)⁻¹ * M := by
        rwa [inv_mul_eq_div]
    _ ≤ (log (Y / ε) / π) ^ 2 / n ^ 2 * M := by
        gcongr; exact inv_lam_le k hL hn
    _ = _ := by ring

/-- A function of class `C²` on `[ε, Y]` has a derivative `g'` for which `y^k g'` is absolutely
continuous and `L_k g` is square-integrable. The Neumann conditions are not assumed. -/
lemma contDiffOn_two (hε : 0 < ε) (hY : ε < Y) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc ε Y)) :
    (∀ y ∈ Icc ε Y, HasDerivWithinAt g (derivWithin g (Icc ε Y) y) (Icc ε Y) y) ∧
      AbsolutelyContinuousOnInterval (fun y => y ^ k * derivWithin g (Icc ε Y) y) ε Y ∧
      MemLp (recencyOp k (derivWithin g (Icc ε Y))) 2 (muP k ε Y) := by
  have hu := uniqueDiffOn_Icc hY
  have h1 : ContDiffOn ℝ 1 (derivWithin g (Icc ε Y)) (Icc ε Y) :=
    hg.derivWithin hu (by norm_num)
  have h2 : ContDiffOn ℝ 1 (fun y => y ^ k * derivWithin g (Icc ε Y) y) (Icc ε Y) :=
    (contDiffOn_rpow hε k 1).mul h1
  refine ⟨fun y hy => (hg.differentiableOn (by norm_num) y hy).hasDerivWithinAt,
    ContDiffOn.absolutelyContinuousOnInterval (by rwa [uIcc_of_le hY.le]), ?_⟩
  have h3 : ContinuousOn (fun y => -y ^ (2 - k) *
      derivWithin (fun y => y ^ k * derivWithin g (Icc ε Y) y) (Icc ε Y) y) (Icc ε Y) :=
    ((contDiffOn_rpow hε (2 - k) 0).continuousOn.neg).mul (h2.continuousOn_derivWithin hu le_rfl)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h3
  have := isFiniteMeasure_muP (k := k) hε hY
  have hac : muP k ε Y ≪ volume.restrict (Ioc ε Y) := withDensity_absolutelyContinuous _ _
  refine MemLp.ae_eq ((ae_muP_iff hε).2 ?_) (MemLp.of_bound
    (((h3.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mono_ac hac) C
    ((ae_muP_iff hε).2 ?_))
  · filter_upwards [ae_mem_Ioo ε Y] with y hy
    rw [recencyOp, derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hC y (Ioc_subset_Icc_self hy)

lemma contDiffOn_apply {g : ℝ → EuclideanSpace ℝ (Fin d)} (hg : ContDiffOn ℝ 2 g (Icc ε Y))
    (i : Fin d) : ContDiffOn ℝ 2 (fun y => g y i) (Icc ε Y) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hg

lemma memLp_of_continuousOn (hε : 0 < ε) (hY : ε < Y) {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : ContinuousOn g (Icc ε Y)) : MemLp g 2 (muP k ε Y) := by
  have := isFiniteMeasure_muP (k := k) hε hY
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hac : muP k ε Y ≪ volume.restrict (Ioc ε Y) := withDensity_absolutelyContinuous _ _
  refine MemLp.of_bound (((hg.mono Ioc_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioc).mono_ac hac) C ((ae_muP_iff hε).2 ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact hC y (Ioc_subset_Icc_self hy)

lemma robinCoeff_apply (hε : 0 < ε) (hY : ε < Y) {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : MemLp g 2 (muP k ε Y)) (n : ℕ) (i : Fin d) :
    robinCoeff k ε Y g n i = pip k ε Y (fun y => g y i) (phi k ε Y n) := by
  rw [robinCoeff_eq, vcoeff_eq hε hY, (isL2Basis_phi hε hY).coeff_apply hg, pip_eq hε hY]

lemma norm_le_sum_abs (v : EuclideanSpace ℝ (Fin d)) : ‖v‖ ≤ ∑ i, |v i| := by
  rw [EuclideanSpace.norm_eq]
  refine sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _

/-- **Remark 5.3**, a smooth shadow without the Neumann conditions: if `g` is of class `C²` on
`[ε, Y]`, then `‖c_n‖ = O(1/n²)`, and the squared norm of the truncation error is `O(1/r³)`. -/
theorem smooth_tail (hε : 0 < ε) (hY : ε < Y) {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : ContDiffOn ℝ 2 g (Icc ε Y)) :
    ∃ C : ℝ, (∀ n : ℕ, n ≠ 0 → ‖robinCoeff k ε Y g n‖ ≤ C / n ^ 2) ∧
      ∀ r : ℕ, 1 ≤ r → normSq k ε Y (fun y => g y - robinTrunc k ε Y g r y) ≤ C / r ^ 3 := by
  have hgm := memLp_of_continuousOn (k := k) hε hY hg.continuousOn
  have h1 : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≠ 0 →
      |pip k ε Y (fun y => g y i) (phi k ε Y n)| ≤ C / n ^ 2 := fun i => by
    obtain ⟨h2, h3, h4⟩ := contDiffOn_two (k := k) hε hY (contDiffOn_apply hg i)
    exact pip_phi_le hε hY h2 h3 h4
  choose C hC0 hC using h1
  set A := ∑ i, C i with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => hC0 i
  have h2 : ∀ n : ℕ, n ≠ 0 → ‖robinCoeff k ε Y g n‖ ≤ A / n ^ 2 := fun n hn => by
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine (norm_le_sum_abs _).trans ?_
    rw [hA, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [robinCoeff_apply hε hY hgm]
    exact hC i n hn
  refine ⟨max A (2 * A ^ 2), fun n hn => (h2 n hn).trans (by gcongr; exact le_max_left _ _),
    fun r hr => ?_⟩
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  refine le_of_tendsto' (truncation_parseval hε hY hgm r).tendsto_sum_nat fun M => ?_
  calc ∑ n ∈ Finset.range M, ‖robinCoeff k ε Y g (n + r)‖ ^ 2
      ≤ ∑ n ∈ Finset.range M, A ^ 2 / r ^ 2 * (1 / ((n + r : ℕ) : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun n _ => ?_
        refine (pow_le_pow_left₀ (norm_nonneg _) (h2 (n + r) (by omega)) 2).trans ?_
        have h3 : (r : ℝ) ≤ ((n + r : ℕ) : ℝ) := by push_cast; linarith [n.cast_nonneg (α := ℝ)]
        rw [div_pow, div_mul_div_comm, mul_one]
        refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
        rw [sq (((n + r : ℕ) : ℝ) ^ 2)]
        gcongr
    _ = A ^ 2 / r ^ 2 * ∑ n ∈ Finset.range M, 1 / ((n + r : ℕ) : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ A ^ 2 / r ^ 2 * (2 / r) := by
        refine mul_le_mul_of_nonneg_left ((sum_inv_sq_le hr M).trans ?_) (by positivity)
        exact sub_le_self _ (by positivity)
    _ = 2 * A ^ 2 / r ^ 3 := by rw [div_mul_div_comm]; ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-! ### The Neumann conditions are needed for the rate `O(1/r⁴)` -/

lemma phi_ends (hε : 0 < ε) (hY : ε < Y) {n : ℕ} (hn : n ≠ 0) :
    phi k ε Y n Y = Y ^ (-shift k) * (-1) ^ n /
        √(∫ s in 0..log (Y / ε), mode (shift k) (log (Y / ε)) n s ^ 2) ∧
      phi k ε Y n ε = ε ^ (-shift k) /
        √(∫ s in 0..log (Y / ε), mode (shift k) (log (Y / ε)) n s ^ 2) := by
  have hL := (span_pos hε hY).ne'
  constructor
  · rw [phi, linv, nmode, mode_eq _ _ hn, mul_div_cancel_right₀ _ hL, cos_nat_mul_pi,
      sin_nat_mul_pi]
    ring
  · rw [phi, linv, nmode, mode_eq _ _ hn, div_self hε.ne']
    simp [div_eq_mul_inv]

lemma mul_le_sum_range {f : ℕ → ℝ} {q : ℝ} (h : ∀ n, q ≤ f n + f (n + 1)) (s : ℕ) :
    s * q ≤ ∑ n ∈ Finset.range (2 * s), f n := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2 * (s + 1) = 2 * s + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    push_cast
    linarith [h (2 * s)]

/-- The boundary terms of a function whose coefficients satisfy the bound of the rate `O(1/r⁴)`
vanish. -/
lemma boundary_eq_zero (hε : 0 < ε) (hY : ε < Y) {A B C : ℝ} {a e : ℕ → ℝ}
    (ha : ∀ r : ℕ, 1 ≤ r → ∀ M, ∑ n ∈ Finset.range M, a (n + r) ^ 2 ≤ C / r ^ 4)
    (he : Summable fun n => e n ^ 2)
    (h : ∀ n, lam k (log (Y / ε)) n * a n = A * phi k ε Y n Y - B * phi k ε Y n ε + e n) :
    A = 0 ∧ B = 0 := by
  have hL := span_pos hε hY
  set L := log (Y / ε) with hLd
  set β := shift k with hβ
  set K := (k - 1) ^ 2 / 4 + π ^ 2 / L ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set A' := A * Y ^ (-β) with hA'
  set B' := B * ε ^ (-β) with hB'
  set N₁ := L / 2 * (1 + β ^ 2 * L ^ 2 / π ^ 2) with hN₁
  have hN₁0 : 0 < N₁ := by positivity
  set D := ∑' n, e n ^ 2 with hD
  have hC : 0 ≤ C := by simpa using ha 1 le_rfl 0
  -- the size of the boundary term
  have h1 : ∀ n : ℕ, n ≠ 0 → (A' * (-1) ^ n - B') ^ 2 / N₁ ≤
      (A * phi k ε Y n Y - B * phi k ε Y n ε) ^ 2 := fun n hn => by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    obtain ⟨h2, h3⟩ := phi_ends (k := k) hε hY hn
    have h4 := integral_mode_sq_pos β hL n
    rw [h2, h3, ← hLd, ← hβ]
    have e1 : A * (Y ^ (-β) * (-1) ^ n / √(∫ s in 0..L, mode β L n s ^ 2)) -
        B * (ε ^ (-β) / √(∫ s in 0..L, mode β L n s ^ 2)) =
        (A' * (-1) ^ n - B') / √(∫ s in 0..L, mode β L n s ^ 2) := by rw [hA', hB']; ring
    rw [e1, div_pow, sq_sqrt h4.le]
    refine div_le_div_of_nonneg_left (sq_nonneg _) h4 ?_
    rw [integral_mode_sq β hL hn, hN₁]
    have h5 : β ^ 2 * L ^ 2 / (n ^ 2 * π ^ 2) ≤ β ^ 2 * L ^ 2 / π ^ 2 := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      nlinarith [sq_nonneg π, pow_le_pow_left₀ zero_le_one hn1 2]
    gcongr
  -- the boundary terms of `n` and `n + 1` together
  have h2 : ∀ r : ℕ, 1 ≤ r → ∀ n, 2 * (A' ^ 2 + B' ^ 2) / N₁ ≤
      (A * phi k ε Y (n + r) Y - B * phi k ε Y (n + r) ε) ^ 2 +
        (A * phi k ε Y (n + 1 + r) Y - B * phi k ε Y (n + 1 + r) ε) ^ 2 := fun r hr n => by
    refine le_trans (le_of_eq ?_) (add_le_add (h1 (n + r) (by omega)) (h1 (n + 1 + r) (by omega)))
    rw [← add_div, show n + 1 + r = n + r + 1 by ring, pow_succ (-1 : ℝ)]
    congr 1
    have h3 : ((-1 : ℝ) ^ (n + r)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    linear_combination (-2 * A' ^ 2) * h3
  -- the upper bound
  have h3 : ∀ s : ℕ, 1 ≤ s → s * (2 * (A' ^ 2 + B' ^ 2) / N₁) ≤ 2 * K ^ 2 * 16 * C + 2 * D :=
    fun s hs => by
    refine (mul_le_sum_range (h2 (2 * s) (by omega)) s).trans ?_
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have h4 : ∀ n ∈ Finset.range (2 * s),
        (A * phi k ε Y (n + 2 * s) Y - B * phi k ε Y (n + 2 * s) ε) ^ 2 ≤
          2 * K ^ 2 * (4 * s) ^ 4 * a (n + 2 * s) ^ 2 + 2 * e (n + 2 * s) ^ 2 := fun n hn => by
      have h5 := h (n + 2 * s)
      have h6 : A * phi k ε Y (n + 2 * s) Y - B * phi k ε Y (n + 2 * s) ε =
          lam k L (n + 2 * s) * a (n + 2 * s) - e (n + 2 * s) := by linarith
      have h7 : 0 ≤ lam k L (n + 2 * s) := (lam_pos k hL (by omega)).le
      have h8 : lam k L (n + 2 * s) ≤ K * (4 * s) ^ 2 := by
        rw [lam_of_ne_zero k L (by omega), hK]
        have h9 : ((n + 2 * s : ℕ) : ℝ) ≤ 4 * s := by
          have := Finset.mem_range.1 hn
          exact_mod_cast (by omega : n + 2 * s ≤ 4 * s)
        have h10 : (1 : ℝ) ≤ (4 * s) ^ 2 := by
          have : (1 : ℝ) ≤ s := by exact_mod_cast hs
          nlinarith
        have h11 : ((n + 2 * s : ℕ) : ℝ) ^ 2 ≤ (4 * s) ^ 2 := by gcongr
        rw [add_mul]
        refine add_le_add (le_mul_of_one_le_right (by positivity) h10) ?_
        rw [div_mul_eq_mul_div, mul_comm (π ^ 2)]
        gcongr
      have h12 : lam k L (n + 2 * s) ^ 2 ≤ K ^ 2 * (4 * s) ^ 4 := by
        calc _ ≤ (K * (4 * s) ^ 2) ^ 2 := pow_le_pow_left₀ h7 h8 2
          _ = _ := by ring
      rw [h6]
      nlinarith [sq_nonneg (lam k L (n + 2 * s) * a (n + 2 * s) + e (n + 2 * s)),
        mul_le_mul_of_nonneg_right h12 (sq_nonneg (a (n + 2 * s)))]
    refine (Finset.sum_le_sum h4).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h5 := ha (2 * s) (by omega) (2 * s)
    have h6 : ∑ n ∈ Finset.range (2 * s), e (n + 2 * s) ^ 2 ≤ D := by
      have h7 := (summable_nat_add_iff (2 * s)).2 he
      refine (h7.sum_le_tsum _ fun n _ => sq_nonneg _).trans ?_
      rw [hD, ← he.sum_add_tsum_nat_add (2 * s)]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun n _ => sq_nonneg _)
    refine add_le_add ?_ (by linarith)
    calc 2 * K ^ 2 * (4 * s) ^ 4 * ∑ n ∈ Finset.range (2 * s), a (n + 2 * s) ^ 2
        ≤ 2 * K ^ 2 * (4 * s) ^ 4 * (C / ((2 * s : ℕ) : ℝ) ^ 4) := by gcongr
      _ = _ := by push_cast; field_simp; ring
  have h4 : A' ^ 2 + B' ^ 2 = 0 := by
    by_contra hne
    have h5 : 0 < 2 * (A' ^ 2 + B' ^ 2) / N₁ := by
      have : 0 < A' ^ 2 + B' ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
      positivity
    obtain ⟨s, hs⟩ := exists_nat_gt ((2 * K ^ 2 * 16 * C + 2 * D) / (2 * (A' ^ 2 + B' ^ 2) / N₁))
    rw [div_lt_iff₀ h5] at hs
    have h6 := h3 (s + 1) (by omega)
    push_cast at h6
    nlinarith
  have h5 : A' = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg A', sq_nonneg B'])
  have h6 : B' = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg A', sq_nonneg B'])
  exact ⟨(mul_eq_zero.1 h5).resolve_right (rpow_pos_of_pos (hε.trans hY) _).ne',
    (mul_eq_zero.1 h6).resolve_right (rpow_pos_of_pos hε _).ne'⟩

/-- **Remark 5.3**, last sentence: for a shadow of class `C²` on `[ε, Y]` the rate `O(1/r⁴)` holds
only if the Neumann conditions `g'(ε) = g'(Y) = 0` hold. -/
theorem neumann_of_rate (hε : 0 < ε) (hY : ε < Y) {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : ContDiffOn ℝ 2 g (Icc ε Y)) {C : ℝ}
    (hC : ∀ r : ℕ, 1 ≤ r → normSq k ε Y (fun y => g y - robinTrunc k ε Y g r y) ≤ C / r ^ 4)
    (i : Fin d) : derivWithin (fun y => g y i) (Icc ε Y) ε = 0 ∧
      derivWithin (fun y => g y i) (Icc ε Y) Y = 0 := by
  have hgm := memLp_of_continuousOn (k := k) hε hY hg.continuousOn
  obtain ⟨h2, h3, h4⟩ := contDiffOn_two (k := k) hε hY (contDiffOn_apply hg i)
  have h5 := boundary_eq_zero (k := k) (C := C) hε hY
    (a := fun n => pip k ε Y (fun y => g y i) (phi k ε Y n)) (fun r hr M => ?_)
    ((isL2Basis_phi hε hY).hasSum_sq h4).summable
    (fun n => (lam_mul_pip hε hY h2 h3 h4 n).trans (by rw [pip_eq hε hY]))
  · exact ⟨(mul_eq_zero.1 h5.2).resolve_left (rpow_pos_of_pos hε _).ne',
      (mul_eq_zero.1 h5.1).resolve_left (rpow_pos_of_pos (hε.trans hY) _).ne'⟩
  · refine le_trans ?_ (hC r hr)
    have h6 := truncation_parseval (k := k) hε hY hgm r
    refine le_trans (Finset.sum_le_sum fun n _ => ?_)
      ((h6.summable.sum_le_tsum (Finset.range M) fun n _ => sq_nonneg _).trans h6.tsum_eq.le)
    rw [← robinCoeff_apply hε hY hgm, EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun j => robinCoeff k ε Y g (n + r) j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)

end ShadowTokens
