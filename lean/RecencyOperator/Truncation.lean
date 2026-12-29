/-
Truncation of a shadow to the first `r` eigenfunctions of the recency operator `L_k`.

If `g` lies in the domain of `L_k^m`, the squared norm of the remainder is at most
`λ_r^{-2m} ‖L_k^m g‖²`, for `r ≥ 1`. For `r = 0` this is false, since `λ_0 = 0`. A function with a
jump does not lie in the domain. The coefficients of a step function are `O(1/n)`, and the squared
norm of its remainder is `O(1/r)`.
-/
import RecencyOperator.Gap

namespace RecencyOperator

open Real Set MeasureTheory

/-- `u` lies in the domain of `L_k^m`, and `w = L_k^m u`. Functions that agree almost everywhere are
not distinguished: at each step `u` agrees almost everywhere with a function `v` in the domain of
`L_k`, and `L_k v` lies in the domain of the remaining power. -/
inductive IsIter (k ε Y : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ) → Prop
  | zero {u w : ℝ → ℝ} : MemLp u 2 (muP k ε Y) → u =ᵐ[volume.restrict (Ioc ε Y)] w →
      IsIter k ε Y 0 u w
  | succ {m : ℕ} {u v v' w : ℝ → ℝ} : u =ᵐ[volume.restrict (Ioc ε Y)] v → RecencyDom k ε Y v v' →
      IsIter k ε Y m (recencyOp k v') w → IsIter k ε Y (m + 1) u w

section

variable {k ε Y : ℝ} {d : ℕ}

lemma pip_congr (hY : ε < Y) {f g : ℝ → ℝ} (h : f =ᵐ[volume.restrict (Ioc ε Y)] g)
    (w : ℝ → ℝ) : pip k ε Y f w = pip k ε Y g w := by
  rw [pip, pip, intervalIntegral.integral_of_le hY.le, intervalIntegral.integral_of_le hY.le]
  exact integral_congr_ae (h.mono fun y hy => by simp only [hy])

/-- `L_k^m` multiplies the coefficient of mode `n` by `λ_n^m`. -/
lemma IsIter.spec (hε : 0 < ε) (hY : ε < Y) {m : ℕ} {u w : ℝ → ℝ} (h : IsIter k ε Y m u w) :
    MemLp u 2 (muP k ε Y) ∧ MemLp w 2 (muP k ε Y) ∧ ∀ n,
      pip k ε Y w (phi k ε Y n) = lam k (log (Y / ε)) n ^ m * pip k ε Y u (phi k ε Y n) := by
  induction h with
  | zero h1 h2 =>
    exact ⟨h1, h1.ae_eq ((ae_muP_iff hε).2 h2), fun n => by rw [pip_congr hY h2]; simp⟩
  | succ h1 h2 _ ih =>
    refine ⟨(h2.memLp hε hY).ae_eq ((ae_muP_iff hε).2 h1.symm), ih.2.1, fun n => ?_⟩
    rw [ih.2.2 n, h2.pip_op_phi hε hY, pip_congr hY h1]; ring

/-- **Truncation error.** Let `g : [ε, Y] → ℝ^d` lie in the domain of `L_k^m` and let `r ≥ 1`. The
squared norm of `g - ∑_{n < r} c_n φ_n` is `∑_{n ≥ r} ‖c_n‖²`, and it is at most
`λ_r^{-2m} ‖L_k^m g‖²`. -/
theorem truncation (hε : 0 < ε) (hY : ε < Y) {m r : ℕ} (hr : 1 ≤ r)
    {g w : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, IsIter k ε Y m (fun y => g y i) (fun y => w y i)) :
    (∫ y in ε..Y, ‖remainder k ε Y g r y‖ ^ 2 * y ^ (k - 2) =
        ∑' n, ‖vcoeff k ε Y g (n + r)‖ ^ 2) ∧
      ∫ y in ε..Y, ‖remainder k ε Y g r y‖ ^ 2 * y ^ (k - 2) ≤
        (∫ y in ε..Y, ‖w y‖ ^ 2 * y ^ (k - 2)) / lam k (log (Y / ε)) r ^ (2 * m) := by
  have hL := span_pos hε hY
  have hb := isL2Basis_phi (k := k) hε hY
  have hg : MemLp g 2 (muP k ε Y) := memLp_piLp_iff.2 fun i => ((h i).spec hε hY).1
  have hw : MemLp w 2 (muP k ε Y) := memLp_piLp_iff.2 fun i => ((h i).spec hε hY).2.1
  have h1 := hasSum_remainder hε hY hg r
  refine ⟨h1.tsum_eq.symm, ?_⟩
  have hl := lam_pos k hL (Nat.one_le_iff_ne_zero.1 hr)
  have hc : ∀ n, vcoeff k ε Y w n = lam k (log (Y / ε)) n ^ m • vcoeff k ε Y g n := fun n => by
    ext i
    rw [vcoeff_eq hε hY, vcoeff_eq hε hY, hb.coeff_apply hw, PiLp.smul_apply, hb.coeff_apply hg,
      smul_eq_mul, ← pip_eq hε hY, ← pip_eq hε hY]
    exact ((h i).spec hε hY).2.2 n
  have h2 := hb.hasSum_sq_vec hw
  simp only [← vcoeff_eq hε hY] at h2
  rw [← integral_norm_sq_muP hε hY] at h2
  rw [le_div_iff₀ (by positivity), mul_comm]
  have h4 : ∀ n, lam k (log (Y / ε)) r ≤ lam k (log (Y / ε)) (n + r) := fun n =>
    (lam_strictMono k hL).monotone (Nat.le_add_left r n)
  refine hasSum_tail_le (r := r) (fun n => sq_nonneg _) (fun n => ?_) (h1.mul_left _) h2
  have h5 : 0 ≤ lam k (log (Y / ε)) (n + r) := hl.le.trans (h4 n)
  rw [hc, norm_smul, mul_pow, norm_pow, Real.norm_of_nonneg h5, ← pow_mul, mul_comm m 2]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le (h4 n) _) (sq_nonneg _)

/-- The rate in the truncation theorem is `O(r^{-4m})`: the squared norm of the remainder is at most
`(L / (r π))^{4m} ‖L_k^m g‖²`. -/
theorem truncation_rate (hε : 0 < ε) (hY : ε < Y) {m r : ℕ} (hr : 1 ≤ r)
    {g w : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, IsIter k ε Y m (fun y => g y i) (fun y => w y i)) :
    ∫ y in ε..Y, ‖remainder k ε Y g r y‖ ^ 2 * y ^ (k - 2) ≤
      (log (Y / ε) / (r * π)) ^ (4 * m) * ∫ y in ε..Y, ‖w y‖ ^ 2 * y ^ (k - 2) := by
  refine (truncation hε hY hr h).2.trans ?_
  have hL := span_pos hε hY
  have h0 : 0 ≤ ∫ y in ε..Y, ‖w y‖ ^ 2 * y ^ (k - 2) :=
    intervalIntegral.integral_nonneg hY.le fun y hy =>
      mul_nonneg (sq_nonneg _) (rpow_nonneg (hε.le.trans hy.1) _)
  rw [div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ h0
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : (r * π / log (Y / ε)) ^ 2 ≤ lam k (log (Y / ε)) r := by
    rw [lam_of_ne_zero k _ (by omega : r ≠ 0), div_pow, mul_pow]
    nlinarith [sq_nonneg (k - 1)]
  have h2 : 0 < r * π / log (Y / ε) := by positivity
  rw [show (log (Y / ε) / (r * π)) ^ (4 * m) = (((r * π / log (Y / ε)) ^ 2) ^ (2 * m))⁻¹ by
    rw [← pow_mul, ← inv_pow, inv_div]; congr 1; ring]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 _)

/-- For `r = 0` the bound fails: the constant function `1` has `L_k 1 = 0` and positive norm. So the
condition `r ≥ 1` is needed. -/
theorem truncation_zero (hε : 0 < ε) (hY : ε < Y) :
    IsIter k ε Y 1 (fun _ => 1) (fun _ => 0) ∧
      0 < ∫ y in ε..Y, (1 : ℝ) ^ 2 * y ^ (k - 2) ∧
      ¬ ∃ C : ℝ, ∫ y in ε..Y, (1 : ℝ) ^ 2 * y ^ (k - 2) ≤
        C * ∫ y in ε..Y, (0 : ℝ) ^ 2 * y ^ (k - 2) := by
  have h0 : 0 < ∫ y in ε..Y, (1 : ℝ) ^ 2 * y ^ (k - 2) := by
    have := pip_one_pos (k := k) hε hY
    simpa [pip] using this
  have h1 : recencyOp k (fun _ => 0) = fun _ => 0 := by
    funext y; simp [recencyOp]
  refine ⟨.succ (v := fun _ => 1) (v' := fun _ => 0) .rfl
    ⟨fun y _ => hasDerivWithinAt_const _ _ _, ?_, ?_, rfl, rfl⟩ (.zero ?_ ?_), h0, ?_⟩
  · simp only [mul_zero]
    exact ac_of_hasDerivAt hY.le (f' := fun _ => 0) (fun t => hasDerivAt_const _ _)
      continuous_const
  · rw [h1]; exact MemLp.zero'
  · rw [h1]; exact MemLp.zero'
  · rw [h1]
  · rintro ⟨C, hC⟩
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      intervalIntegral.integral_zero, mul_zero] at hC
    exact absurd h0 (not_lt.2 hC)

/-! ### Step functions -/

/-- Integrating `L_k φ_n = λ_n φ_n` over a piece `[p, q]`:
`∫_p^q φ_n dμ_k = -λ_n⁻¹ (q^k φ_n'(q) - p^k φ_n'(p))` for `n ≥ 1`. -/
theorem integral_phi_piece (hε : 0 < ε) (hY : ε < Y) {n : ℕ} (hn : n ≠ 0) {u' : ℝ → ℝ}
    (h : RecencyDom k ε Y (phi k ε Y n) u') {p q : ℝ} (hp : ε ≤ p) (hpq : p ≤ q) (hq : q ≤ Y) :
    ∫ y in p..q, phi k ε Y n y * y ^ (k - 2) =
      -(lam k (log (Y / ε)) n)⁻¹ * (q ^ k * u' q - p ^ k * u' p) := by
  obtain ⟨w', hw, he⟩ := recencyDom_phi (k := k) hε hY n
  have hl := (lam_pos k (span_pos hε hY) hn).ne'
  -- the derivative of `φ_n` is unique
  have huw : ∀ y ∈ Icc ε Y, u' y = w' y := fun y hy =>
    (uniqueDiffOn_Icc hY y hy).eq_deriv _ (h.hasDeriv y hy) (hw.hasDeriv y hy)
  have hsub : uIcc p q ⊆ uIcc ε Y := by
    rw [uIcc_of_le hpq, uIcc_of_le hY.le]; exact Icc_subset_Icc hp hq
  have h1 := (hw.ac.mono hsub).integral_deriv_eq_sub
  rw [huw q ⟨hp.trans hpq, hq⟩, huw p ⟨hp, hpq.trans hq⟩, ← h1,
    intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hp hq) he,
    ae_restrict_mem measurableSet_Ioc] with y h2 h3
  have hy : 0 < y := hε.trans_le (hp.trans h3.1.le)
  rw [recencyOp] at h2
  have e : y ^ (k - 2) * y ^ (2 - k) = 1 := by rw [← rpow_add hy]; simp
  rw [eq_comm, neg_mul, neg_eq_iff_add_eq_zero, inv_mul_eq_div, div_add' _ _ _ hl, div_eq_zero_iff]
  left
  linear_combination (-y ^ (k - 2)) * h2 - deriv (fun z => z ^ k * w' z) y * e

/-- The flux `y^k φ_n'(y)` is at most a constant times `√λ_n`. -/
lemma flux_le (hε : 0 < ε) (hY : ε < Y) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≠ 0 →
    ∃ u', RecencyDom k ε Y (phi k ε Y n) u' ∧
      ∀ y ∈ Icc ε Y, |y ^ k * u' y| ≤ C * √(lam k (log (Y / ε)) n) := by
  have hL := span_pos hε hY
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := ε) (b := Y)).exists_bound_of_continuousOn (by
    simpa [uIcc_of_le hY.le] using (ac_rpow hε hY (shift k)).continuousOn)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ε ⟨le_rfl, hY.le⟩)
  refine ⟨M * √(2 / log (Y / ε)), by positivity, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one]
  set c := shift k with hc
  set L := log (Y / ε) with hLdef
  set N := ∫ s in 0..L, mode c L (n + 1) s ^ 2 with hN
  have hN0 : 0 < N := integral_mode_sq_pos c hL (n + 1)
  have hd : RobinDom c L (nmode c L (n + 1)) (fun t => (√N)⁻¹ * dmode c L (n + 1) t) := by
    have h0 : RobinDom c L (fun _ => 0) (fun _ => 0) :=
      ⟨fun t _ => hasDerivWithinAt_const _ _ _, ac_of_hasDerivAt hL.le (f' := fun _ => 0)
        (fun t => hasDerivAt_const _ _) continuous_const, by simp, by simp, by simp⟩
    have h1 := h0.add_const_mul (robinDom_mode c hL (n + 1)) (√N)⁻¹
    simp only [zero_add] at h1
    rwa [show nmode c L (n + 1) = fun t => (√N)⁻¹ * mode c L (n + 1) t from
      funext fun t => nmode_eq c L (n + 1) t]
  obtain ⟨u', hu, he⟩ := exists_recencyDom (k := k) hε hY hd
  refine ⟨u', hu, fun y hy => ?_⟩
  have hy0 := hε.trans_le hy.1
  have h1 := dliou_eq (k := k) hε (linv k ε (nmode c L (n + 1))) u' (log (y / ε))
  rw [he, liou_linv hε, dil_log hε hy0, ← hc] at h1
  have h2 := dmode_sub_mode c hL n (log (y / ε))
  set μ := freq L (n + 1) with hμ
  have hμ0 : 0 < μ := freq_pos hL n
  have hyc : y ^ c * y ^ (-c) = 1 := by rw [← rpow_add hy0]; simp
  have h3 : y ^ k * u' y = -(y ^ c * ((√N)⁻¹ * ((μ ^ 2 + c ^ 2) / μ) * sin (μ * log (y / ε)))) := by
    rw [nmode_eq, ← hN] at h1
    linear_combination (-(y ^ k * u' y)) * hyc - y ^ c * h1 + y ^ c * (√N)⁻¹ * h2
  have hlam : lam k L (n + 1) = μ ^ 2 + c ^ 2 := by rw [lam, eig]; ring
  have hNe : N = L / 2 * ((μ ^ 2 + c ^ 2) / μ ^ 2) := by
    rw [hN, integral_mode_sq c hL n.succ_ne_zero, hμ, freq]
    have := pi_pos
    have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    simp only [Nat.succ_eq_add_one]
    field_simp
  have h4 : (√N)⁻¹ * ((μ ^ 2 + c ^ 2) / μ) = √(2 / L) * √(lam k L (n + 1)) := by
    have hq : 0 < μ ^ 2 + c ^ 2 := by positivity
    rw [hlam, ← sqrt_mul (by positivity), ← sqrt_inv,
      ← sqrt_sq (by positivity : 0 ≤ (μ ^ 2 + c ^ 2) / μ), ← sqrt_mul (by positivity), hNe]
    congr 1
    field_simp
  rw [h3, h4, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ √(2 / L) * √(lam k L (n + 1)))]
  have h5 := hM y hy
  rw [Real.norm_eq_abs] at h5
  calc |y ^ c| * (√(2 / L) * √(lam k L (n + 1)) * |sin (μ * log (y / ε))|)
      ≤ M * (√(2 / L) * √(lam k L (n + 1)) * 1) :=
        mul_le_mul h5 (mul_le_mul_of_nonneg_left (abs_sin_le_one _) (by positivity))
          (by positivity) hM0
    _ = _ := by ring

/-- The integral of `φ_n` over any piece of the interval is `O(1/n)`. -/
lemma integral_phi_le (hε : 0 < ε) (hY : ε < Y) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≠ 0 →
    ∀ p q, ε ≤ p → p ≤ q → q ≤ Y → |∫ y in p..q, phi k ε Y n y * y ^ (k - 2)| ≤ C / n := by
  have hL := span_pos hε hY
  obtain ⟨C, hC, h⟩ := flux_le (k := k) hε hY
  refine ⟨2 * C * (log (Y / ε) / π), by positivity, fun n hn p q hp hpq hq => ?_⟩
  obtain ⟨u', hu, hb⟩ := h n hn
  have hl := lam_pos k hL hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [integral_phi_piece hε hY hn hu hp hpq hq, neg_mul, abs_neg, abs_mul, abs_inv, abs_of_pos hl]
  have h1 : |q ^ k * u' q - p ^ k * u' p| ≤ 2 * C * √(lam k (log (Y / ε)) n) := by
    refine (abs_sub _ _).trans ?_
    linarith [hb q ⟨hp.trans hpq, hq⟩, hb p ⟨hp, hpq.trans hq⟩]
  have h2 : n * π / log (Y / ε) ≤ √(lam k (log (Y / ε)) n) := by
    refine le_sqrt_of_sq_le ?_
    rw [lam_of_ne_zero k _ hn, div_pow, mul_pow]
    nlinarith [sq_nonneg (k - 1)]
  have h3 : 0 < n * π / log (Y / ε) := by positivity
  calc (lam k (log (Y / ε)) n)⁻¹ * |q ^ k * u' q - p ^ k * u' p|
      ≤ (lam k (log (Y / ε)) n)⁻¹ * (2 * C * √(lam k (log (Y / ε)) n)) := by gcongr
    _ = 2 * C * (√(lam k (log (Y / ε)) n))⁻¹ := by
        have h4 := mul_self_sqrt hl.le
        have h5 : 0 < √(lam k (log (Y / ε)) n) := sqrt_pos.2 hl
        have h6 : (lam k (log (Y / ε)) n)⁻¹ =
            (√(lam k (log (Y / ε)) n))⁻¹ * (√(lam k (log (Y / ε)) n))⁻¹ := by rw [← mul_inv, h4]
        rw [h6]
        field_simp
    _ ≤ 2 * C * (n * π / log (Y / ε))⁻¹ := by gcongr
    _ = _ := by rw [inv_div]; field_simp

/-- The step function `∑_j h_j 1_{[a_j, b_j)}`. The step shadow of the papers has
`a_j = y_{j-1}` and `b_j = y_j`. -/
noncomputable def step {N : ℕ} (a b : Fin N → ℝ) (h : Fin N → EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    EuclideanSpace ℝ (Fin d) := ∑ j, (Ico (a j) (b j)).indicator (fun _ => h j) y

lemma sum_inv_sq_le {r : ℕ} (hr : 1 ≤ r) (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / ((n + r : ℕ) : ℝ) ^ 2 ≤ 2 / r - 2 / ((N + r : ℕ) : ℝ) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 : (1 : ℝ) ≤ ((N + r : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
    have h2 : ((N + 1 + r : ℕ) : ℝ) = ((N + r : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [h2]
    set x := ((N + r : ℕ) : ℝ)
    have h3 : 1 / x ^ 2 ≤ 2 / x - 2 / (x + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ x) (by linarith : 0 ≤ x - 1)]
    linarith

lemma memLp_step (hε : 0 < ε) (hY : ε < Y) {N : ℕ} (a b : Fin N → ℝ)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) : MemLp (step a b h) 2 (muP k ε Y) := by
  have := isFiniteMeasure_muP (k := k) hε hY
  exact memLp_finsetSum _ fun j _ =>
    (memLp_const (h j)).indicator measurableSet_Ico.nullMeasurableSet

/-- A function with a jump is not in the domain of `L_k`: if `f` has the value `c₁` just before `m`
and a different value `c₂` just after `m`, it does not agree almost everywhere with a function of
the domain. -/
theorem jump_not_mem {f : ℝ → ℝ} {p m q c₁ c₂ : ℝ} (hp : ε ≤ p) (hpm : p < m) (hmq : m < q)
    (hq : q ≤ Y) (h1 : ∀ y ∈ Ioo p m, f y = c₁) (h2 : ∀ y ∈ Ioo m q, f y = c₂) (hc : c₁ ≠ c₂) :
    ¬ ∃ u u', RecencyDom k ε Y u u' ∧ f =ᵐ[volume.restrict (Ioc ε Y)] u := by
  rintro ⟨u, u', hu, he⟩
  have hcont : ContinuousOn u (Icc ε Y) := fun y hy => (hu.hasDeriv y hy).continuousWithinAt
  have key : ∀ {s t c : ℝ}, ε ≤ s → s < t → t ≤ Y → (∀ y ∈ Ioo s t, f y = c) →
      ∀ y ∈ Icc s t, u y = c := fun {s t c} hs hst ht h y hy => by
    refine sub_eq_zero.1 (eqOn_zero_of_ae hst
      ((hcont.mono (Icc_subset_Icc hs ht)).sub continuousOn_const) ?_ y hy)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) he,
      ae_mem_Ioo s t] with z h3 h4
    change u z - c = 0
    rw [← h3, h z h4, sub_self]
  exact hc ((key hp hpm (hmq.le.trans hq) h1 m ⟨hpm.le, le_rfl⟩).symm.trans
    (key (hp.trans hpm.le) hmq hq h2 m ⟨le_rfl, hmq.le⟩))

/-- The coefficient of a step function: `c_n = ∑_j (∫_{a_j}^{b_j} φ_n dμ_k) h_j`. -/
theorem vcoeff_step (hε : 0 < ε) (hY : ε < Y) {N : ℕ} {a b : Fin N → ℝ}
    (hab : ∀ j, ε ≤ a j ∧ a j ≤ b j ∧ b j ≤ Y) (h : Fin N → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    vcoeff k ε Y (step a b h) n =
      ∑ j, (∫ y in a j..b j, phi k ε Y n y * y ^ (k - 2)) • h j := by
  have hc : ContinuousOn (fun y => phi k ε Y n y * y ^ (k - 2)) (Icc ε Y) := by
    refine (continuousOn_phi hε n).mul ?_
    simpa [uIcc_of_le hY.le] using (ac_rpow hε hY (k - 2)).continuousOn
  have hi : ∀ v : EuclideanSpace ℝ (Fin d),
      IntegrableOn (fun y => (phi k ε Y n y * y ^ (k - 2)) • v) (Ioc ε Y) := fun v =>
    ((hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self).smul_const v
  have e : ∀ y, y ^ (k - 2) • phi k ε Y n y • step a b h y =
      ∑ j, (Ico (a j) (b j)).indicator (fun y => (phi k ε Y n y * y ^ (k - 2)) • h j) y :=
    fun y => by
      rw [step, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hy : y ∈ Ico (a j) (b j)
      · rw [indicator_of_mem hy, indicator_of_mem hy, smul_smul, mul_comm]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, smul_zero, smul_zero]
  rw [vcoeff, intervalIntegral.integral_of_le hY.le]
  simp_rw [e]
  rw [integral_finsetSum _ fun j _ => (hi (h j)).indicator measurableSet_Ico]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨h1, h2, h3⟩ := hab j
  have h4 : (Ioc ε Y ∩ Ico (a j) (b j) : Set ℝ) =ᵐ[volume] Ioc (a j) (b j) := by
    rw [← inter_eq_right.2 (Ioc_subset_Ioc h1 h3)]
    exact Filter.EventuallyEqSet.inter .rfl Ico_ae_eq_Ioc
  rw [setIntegral_indicator measurableSet_Ico, setIntegral_congr_set h4, integral_smul_const,
    intervalIntegral.integral_of_le h2]

/-- **The step shadow.** The coefficients of a step function are `O(1/n)`, and the squared norm of
its remainder after `r` modes is `O(1/r)`. -/
theorem step_remainder (hε : 0 < ε) (hY : ε < Y) {N : ℕ} {a b : Fin N → ℝ}
    (hab : ∀ j, ε ≤ a j ∧ a j ≤ b j ∧ b j ≤ Y) (h : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, (∀ n : ℕ, n ≠ 0 → ‖vcoeff k ε Y (step a b h) n‖ ≤ C / n) ∧
      ∀ r : ℕ, 1 ≤ r → ∫ y in ε..Y, ‖remainder k ε Y (step a b h) r y‖ ^ 2 * y ^ (k - 2) ≤
        2 * C ^ 2 / r := by
  obtain ⟨C, hC, hp⟩ := integral_phi_le (k := k) hε hY
  have h1 : ∀ n : ℕ, n ≠ 0 → ‖vcoeff k ε Y (step a b h) n‖ ≤ (C * ∑ j, ‖h j‖) / n := fun n hn => by
    rw [vcoeff_step hε hY hab, mul_div_right_comm, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul]
    obtain ⟨h1, h2, h3⟩ := hab j
    exact mul_le_mul_of_nonneg_right (hp n hn _ _ h1 h2 h3) (norm_nonneg _)
  refine ⟨C * ∑ j, ‖h j‖, h1, fun r hr => ?_⟩
  set A := C * ∑ j, ‖h j‖
  refine le_of_tendsto' (hasSum_remainder hε hY (memLp_step hε hY a b h) r).tendsto_sum_nat
    fun M => ?_
  calc ∑ n ∈ Finset.range M, ‖vcoeff k ε Y (step a b h) (n + r)‖ ^ 2
      ≤ ∑ n ∈ Finset.range M, A ^ 2 * (1 / ((n + r : ℕ) : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun n _ => ?_
        refine (pow_le_pow_left₀ (norm_nonneg _) (h1 (n + r) (by omega)) 2).trans (le_of_eq ?_)
        rw [div_pow]; ring
    _ = A ^ 2 * ∑ n ∈ Finset.range M, 1 / ((n + r : ℕ) : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ A ^ 2 * (2 / r) := by
        refine mul_le_mul_of_nonneg_left ((sum_inv_sq_le hr M).trans ?_) (sq_nonneg _)
        exact sub_le_self _ (by positivity)
    _ = _ := by ring

end

end RecencyOperator
