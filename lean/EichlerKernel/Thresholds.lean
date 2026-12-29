/-
Continuity of the eigenvalues of `T_PT` in the length `L`, and the resolution thresholds.

This is part (c) of the fidelity hierarchy theorem ("Every Context", Theorem 5.9(c), and "Classical
Foundations", Theorem 5.13(c)). The asymptotic law of the thresholds is in `Counting.lean`. For
`0 < λ < σ̂(0)` there is a smallest length `L*_n(λ)` with `F_n ≥ 1/2`, it is the solution of
`σ_n(L) = λ`, and `L*_0 < L*_1 < ⋯`. Continuity is proved with an explicit modulus, by
stretching functions on `[0, L]` to `[0, rL]` and using the Lipschitz bound of the kernel.
-/
import EichlerKernel.Limits

namespace EichlerKernel

open MeasureTheory Filter Topology Function Finset
open scoped InnerProductSpace

variable {k : ℝ}

/-! ### Continuity -/

lemma hasDerivAt_ptFun (k u : ℝ) :
    HasDerivAt (ptFun k) (Real.sinh (u / 2) * -k * (2 * Real.cosh (u / 2)) ^ (-k - 1)) u := by
  have h1 : HasDerivAt (fun u : ℝ => 2 * Real.cosh (u / 2)) (Real.sinh (u / 2)) u := by
    have := ((Real.hasDerivAt_cosh (u / 2)).comp u ((hasDerivAt_id u).div_const 2)).const_mul 2
    refine this.congr_deriv ?_
    ring
  exact h1.rpow_const (Or.inl (two_cosh_pos _).ne')

/-- The derivative of the kernel is at most `k/2` times the kernel. -/
lemma norm_deriv_ptFun_le (hk : 0 < k) (x : ℝ) :
    ‖Real.sinh (x / 2) * -k * (2 * Real.cosh (x / 2)) ^ (-k - 1)‖ ≤ k / 2 * ptFun k x := by
  have hc := two_cosh_pos (x / 2)
  have h1 : |Real.sinh (x / 2)| ≤ Real.cosh (x / 2) := by
    rw [abs_le]
    have h2 := Real.exp_pos (x / 2)
    have h3 := Real.exp_pos (-(x / 2))
    rw [Real.sinh_eq, Real.cosh_eq]
    constructor <;> linarith
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hk,
    abs_of_pos (Real.rpow_pos_of_pos hc _), Real.rpow_sub_one hc.ne']
  calc |Real.sinh (x / 2)| * k * ((2 * Real.cosh (x / 2)) ^ (-k) / (2 * Real.cosh (x / 2)))
      ≤ Real.cosh (x / 2) * k * ((2 * Real.cosh (x / 2)) ^ (-k) / (2 * Real.cosh (x / 2))) := by
        have : 0 ≤ (2 * Real.cosh (x / 2)) ^ (-k) / (2 * Real.cosh (x / 2)) :=
          div_nonneg (Real.rpow_nonneg hc.le _) hc.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hk.le) this
    _ = k / 2 * ptFun k x := by
        rw [ptFun]
        have := (Real.cosh_pos (x / 2)).ne'
        field_simp

/-- The kernel is Lipschitz with constant `(k/2) 2^{-k}`. -/
lemma ptFun_lipschitz (hk : 0 < k) (u v : ℝ) :
    |ptFun k u - ptFun k v| ≤ k / 2 * 2 ^ (-k) * |u - v| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (x := v) (y := u)
    (C := k / 2 * 2 ^ (-k)) (fun x _ => (hasDerivAt_ptFun k x).hasDerivWithinAt) (fun x _ => ?_)
    convex_univ (Set.mem_univ _) (Set.mem_univ _)
  · simpa [Real.norm_eq_abs] using h
  · refine (norm_deriv_ptFun_le hk x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := ptKer_le hk.le x 0
    rwa [ptKer_eq_ptFun, sub_zero] at this

/-- Stretching from `[0, L]` to `[0, rL]`. -/
theorem sigma_stretch (hk : 0 < k) {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (n : ℕ) :
    r * (sigma k 0 0 L n - k / 2 * 2 ^ (-k) * |r - 1| * L ^ 2) ≤ sigma k 0 0 (r * L) n := by
  have hL' : 0 < r * L := mul_pos hr hL
  have hμ := intervalMeasure_volume hL
  have hμ' := intervalMeasure_volume hL'
  set C := k / 2 * 2 ^ (-k) with hC
  have hC0 : 0 ≤ C := by positivity
  refine le_sigma_of_map hμ (continuous_aKer k 0) (eigenSeq_sigma hk hL 0)
    (sqKer_aKer k 0 0 (r * L)) (eigenSeq_sigma hk hL' 0) (compMap fun t => r⁻¹ * t)
    (fun f hf => hμ'.memLp (hf.comp (by fun_prop))) fun f hf h0 h1 => ?_
  have hsub : ∀ g : ℝ → ℝ, ∫ t, g t ∂(lebI 0 (r * L)) = r * ∫ t, g (r * t) ∂(lebI 0 L) := by
    intro g
    rw [integral_lebI hL'.le, integral_lebI hL.le,
      intervalIntegral.integral_comp_mul_left g hr.ne', mul_zero, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hr.ne', one_mul]
  have hinv : ∀ t, r⁻¹ * (r * t) = t := fun t => by field_simp
  have h2 : ∫ s, compMap (fun t => r⁻¹ * t) f s ^ 2 ∂(lebI 0 (r * L)) =
      r * ∫ s, f s ^ 2 ∂(lebI 0 L) := by
    rw [hsub]; simp only [compMap_apply, hinv]
  have h3 : qform (lebI 0 (r * L)) (aKer k 0) (compMap (fun t => r⁻¹ * t) f) =
      r ^ 2 * ∫ t, (∫ s, ptFun k (r * (t - s)) * f s ∂(lebI 0 L)) * f t ∂(lebI 0 L) := by
    rw [qform, hsub, sq, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    rw [hsub]
    simp only [compMap_apply, hinv, aKer_zero, ptKer_eq_ptFun, ← mul_sub]
    ring
  rw [h2, h3]
  refine ⟨mul_pos hr h0, ?_⟩
  -- the kernel changes by at most `C |r - 1| L`
  have hK' : Continuous (uncurry fun t s : ℝ => ptFun k (r * (t - s))) :=
    (continuous_ptFun k).comp (by fun_prop)
  have hfm := hμ.memLp hf
  have hsq := hμ.sqKer hK'
  have hsq0 := hμ.sqKer (continuous_ptKer k)
  have e1 := form_eq_prod hsq hfm hfm
  have e2 := form_eq_prod hsq0 hfm hfm
  have i1 := hsq.integrable_form hfm hfm
  have i2 := hsq0.integrable_form hfm hfm
  set D := C * |r - 1| * L with hD
  have hD0 : 0 ≤ D := by positivity
  have hdiff : ∀ᵐ p ∂((lebI 0 L).prod (lebI 0 L)),
      ptKer k p.1 p.2 * (f p.1 * f p.2) - D * ((f p.1 ^ 2 + f p.2 ^ 2) / 2) ≤
        ptFun k (r * (p.1 - p.2)) * (f p.1 * f p.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ.ae_mem,
      Measure.quasiMeasurePreserving_snd.ae hμ.ae_mem] with p hp1 hp2
    have h4 := ptFun_lipschitz hk (r * (p.1 - p.2)) (p.1 - p.2)
    have h5 : |r * (p.1 - p.2) - (p.1 - p.2)| ≤ |r - 1| * L := by
      rw [show r * (p.1 - p.2) - (p.1 - p.2) = (r - 1) * (p.1 - p.2) by ring, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_le]
      constructor <;> linarith [hp1.1, hp1.2, hp2.1, hp2.2]
    have h6 : |ptFun k (r * (p.1 - p.2)) - ptFun k (p.1 - p.2)| ≤ D := by
      refine h4.trans ?_
      refine (mul_le_mul_of_nonneg_left h5 hC0).trans (le_of_eq ?_)
      rw [hD]; ring
    have h7 : |f p.1 * f p.2| ≤ (f p.1 ^ 2 + f p.2 ^ 2) / 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (f p.1 + f p.2), sq_nonneg (f p.1 - f p.2)]
    have h8 : |(ptFun k (r * (p.1 - p.2)) - ptFun k (p.1 - p.2)) * (f p.1 * f p.2)| ≤
        D * ((f p.1 ^ 2 + f p.2 ^ 2) / 2) := by
      rw [abs_mul]
      exact mul_le_mul h6 h7 (abs_nonneg _) hD0
    have h9 := (abs_le.1 h8).1
    rw [ptKer_eq_ptFun]
    linarith
  have hf2 := hfm.integrable_sq
  have i3 : Integrable (fun p : ℝ × ℝ => (f p.1 ^ 2 + f p.2 ^ 2) / 2)
      ((lebI 0 L).prod (lebI 0 L)) :=
    ((hf2.comp_fst (lebI 0 L)).add (hf2.comp_snd (lebI 0 L))).div_const 2
  have h4 := integral_mono_ae (i2.sub (i3.const_mul D)) i1 hdiff
  have hmass : (lebI 0 L).real Set.univ = L := by
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hL.le]
  have e3 : ∫ p : ℝ × ℝ, (f p.1 ^ 2 + f p.2 ^ 2) / 2 ∂((lebI 0 L).prod (lebI 0 L)) =
      L * ∫ s, f s ^ 2 ∂(lebI 0 L) := by
    rw [integral_div, integral_add (hf2.comp_fst (lebI 0 L)) (hf2.comp_snd (lebI 0 L)),
      integral_fun_fst (fun x => f x ^ 2), integral_fun_snd (fun x => f x ^ 2), hmass, smul_eq_mul]
    ring
  have h5 : ∫ p : ℝ × ℝ, (ptKer k p.1 p.2 * (f p.1 * f p.2) -
      D * ((f p.1 ^ 2 + f p.2 ^ 2) / 2)) ∂((lebI 0 L).prod (lebI 0 L)) =
      qform (lebI 0 L) (aKer k 0) f - D * (L * ∫ s, f s ^ 2 ∂(lebI 0 L)) := by
    rw [integral_sub i2 (i3.const_mul D), integral_const_mul, e3, ← e2, aKer_zero_eq]
    rfl
  have h6 : sigma k 0 0 L n * ∫ s, f s ^ 2 ∂(lebI 0 L) - D * (L * ∫ s, f s ^ 2 ∂(lebI 0 L)) ≤
      ∫ t, (∫ s, ptFun k (r * (t - s)) * f s ∂(lebI 0 L)) * f t ∂(lebI 0 L) := by
    rw [e1]
    refine le_trans ?_ h4
    refine le_trans ?_ h5.symm.le
    linarith
  calc r * (sigma k 0 0 L n - C * |r - 1| * L ^ 2) * (r * ∫ s, f s ^ 2 ∂(lebI 0 L))
      = r ^ 2 * (sigma k 0 0 L n * ∫ s, f s ^ 2 ∂(lebI 0 L) -
          D * (L * ∫ s, f s ^ 2 ∂(lebI 0 L))) := by rw [hD]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (sq_nonneg r)

/-- **`σ_n` is continuous in `L`.** -/
theorem sigma_continuousAt (hk : 0 < k) {L : ℝ} (hL : 0 < L) (n : ℕ) :
    ContinuousAt (fun L => sigma k 0 0 L n) L := by
  set C := k / 2 * 2 ^ (-k) with hC
  have h1 : Tendsto (fun M : ℝ => M / L * (sigma k 0 0 L n - C * |M / L - 1| * L ^ 2)) (𝓝 L)
      (𝓝 (sigma k 0 0 L n)) := by
    have hc : ContinuousAt
        (fun M : ℝ => M / L * (sigma k 0 0 L n - C * |M / L - 1| * L ^ 2)) L := by fun_prop
    have := hc.tendsto
    simpa [div_self hL.ne'] using this
  have h2 : Tendsto (fun M : ℝ => M / L * sigma k 0 0 L n + C * |L / M - 1| * M ^ 2) (𝓝 L)
      (𝓝 (sigma k 0 0 L n)) := by
    have hc : ContinuousAt (fun M : ℝ => M / L * sigma k 0 0 L n + C * |L / M - 1| * M ^ 2) L := by
      have : ContinuousAt (fun M : ℝ => L / M) L :=
        continuousAt_const.div continuousAt_id hL.ne'
      fun_prop
    have := hc.tendsto
    simpa [div_self hL.ne'] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [lt_mem_nhds hL] with M hM
    have := sigma_stretch hk hL (div_pos hM hL) n
    rwa [div_mul_cancel₀ _ hL.ne'] at this
  · filter_upwards [lt_mem_nhds hL] with M hM
    have := sigma_stretch hk hM (div_pos hL hM) n
    rw [div_mul_cancel₀ _ hM.ne'] at this
    have h3 := mul_le_mul_of_nonneg_left this (div_pos hM hL).le
    have h4 : M / L * (L / M * (sigma k 0 0 M n - C * |L / M - 1| * M ^ 2)) =
        sigma k 0 0 M n - C * |L / M - 1| * M ^ 2 := by field_simp
    rw [h4] at h3
    linarith

/-- **`σ_n` is strictly increasing in `L`.** -/
theorem sigma_strictMonoOn (hk : 0 < k) (n : ℕ) :
    StrictMonoOn (fun L => sigma k 0 0 L n) (Set.Ioi 0) := by
  intro L hL L' hL' h
  exact sigma_lt_of_length hk hL (by simpa using h) n

/-- The gap between two modes closes as `L → ∞`: `F_m - F_n → 0`. -/
theorem fid_sub_tendsto_zero (hk : 0 < k) {lam : ℝ} (hl : 0 < lam) (m n : ℕ) :
    Tendsto (fun L => fid (sigma k 0 0 L m) lam - fid (sigma k 0 0 L n) lam) atTop (𝓝 0) := by
  have h1 : ∀ n, Tendsto (fun L => fid (sigma k 0 0 L n) lam) atTop (𝓝 (fid (symb k 0) lam)) :=
    fun n => (sigma_tendsto_symb hk n).div ((sigma_tendsto_symb hk n).add_const lam)
      (add_pos (symb_pos hk 0) hl).ne'
  simpa using (h1 m).sub (h1 n)

/-! ### Resolution thresholds -/

lemma half_le_fid {σ lam : ℝ} (hσ : 0 < σ) (hl : 0 < lam) : 1 / 2 ≤ fid σ lam ↔ lam ≤ σ := by
  rw [fid, div_le_div_iff₀ two_pos (by positivity)]
  constructor <;> intro h <;> linarith

/-- The resolution threshold `L*_n(λ) = min {L > 0 : F_n(L, λ) ≥ 1/2}`, written as an infimum;
`Lstar_isLeast` says that the minimum is attained for `0 < λ < σ̂(0)`. For `λ ≥ σ̂(0)` no length
resolves the mode, and the value `0` is a convention. -/
noncomputable def Lstar (k lam : ℝ) (n : ℕ) : ℝ :=
  sInf {L | 0 < L ∧ 1 / 2 ≤ fid (sigma k 0 0 L n) lam}

/-- The equation `σ_n(L) = λ` has exactly one solution for `0 < λ < σ̂(0)`. -/
theorem exists_unique_length (hk : 0 < k) {lam : ℝ} (hl : 0 < lam) (hl2 : lam < symb k 0)
    (n : ℕ) : ∃! L, 0 < L ∧ sigma k 0 0 L n = lam := by
  obtain ⟨L1, h1, hL1⟩ := (((sigma_tendsto_zero_length hk n).eventually (gt_mem_nhds hl)).and
    self_mem_nhdsWithin).exists
  obtain ⟨L2, h2, hL2⟩ := (((sigma_tendsto_symb hk n).eventually (lt_mem_nhds hl2)).and
    (eventually_gt_atTop L1)).exists
  have hL1' : 0 < L1 := hL1
  obtain ⟨L, hL, hL3⟩ := intermediate_value_Icc hL2.le (fun L hL =>
    (sigma_continuousAt hk (hL1'.trans_le hL.1) n).continuousWithinAt) ⟨h1.le, h2.le⟩
  refine ⟨L, ⟨hL1'.trans_le hL.1, hL3⟩, fun L' ⟨h3, h4⟩ => ?_⟩
  exact (sigma_strictMonoOn hk n).injOn h3 (hL1'.trans_le hL.1) (h4.trans hL3.symm)

/-- **The threshold is attained**, is positive, and is the solution of `σ_n(L) = λ`. Mode `n` is
resolved exactly when `L ≥ L*_n(λ)`. -/
theorem Lstar_spec (hk : 0 < k) {lam : ℝ} (hl : 0 < lam) (hl2 : lam < symb k 0) (n : ℕ) :
    0 < Lstar k lam n ∧ sigma k 0 0 (Lstar k lam n) n = lam ∧
      ∀ L, 0 < L → (1 / 2 ≤ fid (sigma k 0 0 L n) lam ↔ Lstar k lam n ≤ L) := by
  obtain ⟨L, ⟨h0, h1⟩, -⟩ := exists_unique_length hk hl hl2 n
  have h2 : ∀ L', 0 < L' → (1 / 2 ≤ fid (sigma k 0 0 L' n) lam ↔ L ≤ L') := by
    intro L' hL'
    rw [half_le_fid (sigma_pos hk hL' 0 n) hl, ← h1]
    exact (sigma_strictMonoOn hk n).le_iff_le h0 hL'
  have h3 : {L | 0 < L ∧ 1 / 2 ≤ fid (sigma k 0 0 L n) lam} = Set.Ici L := by
    ext L'
    constructor
    · rintro ⟨h4, h5⟩; exact (h2 L' h4).1 h5
    · intro h4; exact ⟨h0.trans_le h4, (h2 L' (h0.trans_le h4)).2 h4⟩
  have h4 : Lstar k lam n = L := by rw [Lstar, h3, csInf_Ici]
  rw [h4]
  exact ⟨h0, h1, h2⟩

theorem Lstar_isLeast (hk : 0 < k) {lam : ℝ} (hl : 0 < lam) (hl2 : lam < symb k 0) (n : ℕ) :
    IsLeast {L | 0 < L ∧ 1 / 2 ≤ fid (sigma k 0 0 L n) lam} (Lstar k lam n) := by
  obtain ⟨h0, -, h2⟩ := Lstar_spec hk hl hl2 n
  exact ⟨⟨h0, (h2 _ h0).2 le_rfl⟩, fun L hL => (h2 L hL.1).1 hL.2⟩

/-- **The thresholds are strictly increasing**: `L*_0 < L*_1 < L*_2 < ⋯`. -/
theorem Lstar_strictMono (hk : 0 < k) {lam : ℝ} (hl : 0 < lam) (hl2 : lam < symb k 0) :
    StrictMono (Lstar k lam) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  obtain ⟨h0, h1, -⟩ := Lstar_spec hk hl hl2 n
  obtain ⟨h0', h1', -⟩ := Lstar_spec hk hl hl2 (n + 1)
  refine ((sigma_strictMonoOn hk n).lt_iff_lt h0 h0').1 ?_
  have := sigma_strictAnti hk h0' 0 (Nat.lt_succ_self n)
  rw [h1'] at this
  change sigma k 0 0 (Lstar k lam n) n < sigma k 0 0 (Lstar k lam (n + 1)) n
  rwa [h1]

/-- The set of resolved modes is finite, grows with `L`, and shrinks if `λ` grows. -/
theorem resolved_mono (hk : 0 < k) {L L' lam lam' : ℝ} (hL : 0 < L) (hLL : L ≤ L')
    (hl' : 0 < lam') (hll : lam' ≤ lam) :
    {n | 1 / 2 ≤ fid (sigma k 0 0 L n) lam} ⊆ {n | 1 / 2 ≤ fid (sigma k 0 0 L' n) lam'} := by
  intro n hn
  rw [Set.mem_ofPred_eq, half_le_fid (sigma_pos hk hL 0 n) (by linarith)] at hn
  rw [Set.mem_ofPred_eq, half_le_fid (sigma_pos hk (by linarith) 0 n) hl']
  exact hll.trans (hn.trans ((sigma_strictMonoOn hk n).monotoneOn hL (hL.trans_le hLL) hLL))

theorem resolved_finite (hk : 0 < k) {L lam : ℝ} (hL : 0 < L) (hl : 0 < lam) :
    {n | 1 / 2 ≤ fid (sigma k 0 0 L n) lam}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((sigma_tendsto_zero hk hL 0).eventually (gt_mem_nhds hl))
  refine (Set.finite_lt_nat N).subset fun n hn => ?_
  rw [Set.mem_ofPred_eq, half_le_fid (sigma_pos hk hL 0 n) hl] at hn
  by_contra h
  exact absurd (hN n (not_lt.1 h)) (not_lt.2 hn)

/-- **The number of resolved modes** does not decrease in `L` and does not increase in `λ`
("Every Context", Corollary 5.11). -/
theorem resolved_ncard_mono (hk : 0 < k) {L L' lam lam' : ℝ} (hL : 0 < L) (hLL : L ≤ L')
    (hl' : 0 < lam') (hll : lam' ≤ lam) :
    {n | 1 / 2 ≤ fid (sigma k 0 0 L n) lam}.ncard ≤
      {n | 1 / 2 ≤ fid (sigma k 0 0 L' n) lam'}.ncard :=
  Set.ncard_le_ncard (resolved_mono hk hL hLL hl' hll) (resolved_finite hk (hL.trans_le hLL) hl')

end EichlerKernel
