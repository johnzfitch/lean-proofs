/-
"Scoped Spectral Memory", Sections 5.1 and 5.4: what `λ` does to the modes.

For a small `λ` many modes survive and `F_0/F_1` is close to `1`. The ratio `F_0/F_1` increases with
`λ`, but it stays below `σ_0/σ_1`, a number that does not depend on `λ` and is close to `1` for a
long span. A large ratio comes from a short span, not from a large `λ`.

"Survives" is taken to mean a fidelity of at least `1/2`, as in Section 2.3(iv). Mode `0` is the
only one that reaches it exactly for `σ_1 < λ ≤ σ_0`, and for `λ > σ_0` no mode does. For
`λ ≥ σ̂(0) = Γ(k/2)²/Γ(k)` this is so at every span, and the thresholds `L*_n` of Section 2.3(iv) do
not exist.

The ratio is `F/F' = (σ/σ') (1 - (σ - σ')/(σ + λ))`, and all statements about it can be read off
from this formula. The last theorem is the approximation `σ_n ≈ σ̂(nπ/L)` of Appendix C.
-/
import ScopedMemory.Tradeoff
import EichlerKernel.Ratio
import EichlerKernel.Counting
import EichlerKernel.Decay

namespace ScopedMemory

open MeasureTheory EichlerKernel Finset Filter Topology

/-! ### The ratio of two fidelities -/

/-- `F / F' = (σ/σ') (1 - (σ - σ')/(σ + λ))` for the fidelities of two eigenvalues. -/
lemma fid_div_eq {σ σ' l : ℝ} (h' : 0 < σ') (h : 0 < σ) (hl : 0 < l) :
    fid σ l / fid σ' l = σ / σ' * (1 - (σ - σ') / (σ + l)) := by
  have h1 : σ + l ≠ 0 := by positivity
  have h2 : σ' + l ≠ 0 := by positivity
  rw [fid, fid]
  field_simp
  ring

/-- For `σ' < σ` the ratio of the fidelities is strictly increasing in `λ`. -/
lemma fid_div_strictMonoOn {σ σ' : ℝ} (h' : 0 < σ') (h : σ' < σ) :
    StrictMonoOn (fun l => fid σ l / fid σ' l) (Set.Ioi 0) := by
  intro l hl l' hl' hll
  have h0 : 0 < σ := h'.trans h
  simp only [Set.mem_Ioi] at hl hl'
  simp only [fid_div_eq h' h0 hl, fid_div_eq h' h0 hl']
  refine mul_lt_mul_of_pos_left (sub_lt_sub_left ?_ 1) (div_pos h0 h')
  exact div_lt_div_of_pos_left (sub_pos.2 h) (by linarith) (by linarith)

/-- **The two ends of the range of `λ`** (Section 5.1): the ratio of two fidelities tends to `1` as
`λ → 0`, and to `σ/σ'` as `λ → ∞`. -/
theorem fid_div_tendsto {σ σ' : ℝ} (h' : 0 < σ') (h : 0 < σ) :
    Tendsto (fun l => fid σ l / fid σ' l) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun l => fid σ l / fid σ' l) atTop (𝓝 (σ / σ')) := by
  constructor
  · have h1 : ContinuousAt (fun l => fid σ l / fid σ' l) 0 := by
      have a1 : σ + 0 ≠ 0 := by rw [add_zero]; exact h.ne'
      have a2 : σ' + 0 ≠ 0 := by rw [add_zero]; exact h'.ne'
      have a3 : σ' / (σ' + 0) ≠ 0 := div_ne_zero h'.ne' a2
      unfold fid
      fun_prop (disch := assumption)
    have h2 := h1.tendsto
    simp only [fid, add_zero, div_self h.ne', div_self h'.ne', div_one] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · have h1 : Tendsto (fun l => σ / σ' * (1 - (σ - σ') / (σ + l))) atTop
        (𝓝 (σ / σ' * (1 - 0))) :=
      ((tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ σ tendsto_id)).const_sub
        1).const_mul _
    rw [sub_zero, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with l hl
    exact (fid_div_eq h' h hl).symm

variable (s : Scope)

/-- **The ratio of two fidelities is bounded, whatever `λ` is**: `1 < F_m/F_n < σ_m/σ_n` for
`m < n`. In particular `F_0/F_1` stays below `σ_0/σ_1` (Section 5.1). -/
theorem Scope.ratio_bounds {m n : ℕ} (h : m < n) :
    1 < s.F m / s.F n ∧ s.F m / s.F n < s.σ m / s.σ n := by
  have h1 := s.eigenSeq.pos n
  have h0 := s.eigenSeq.pos m
  have h2 : s.σ n < s.σ m := sigma_strictAnti s.k_pos s.neg_L_lt 0 h
  refine ⟨(one_lt_div (s.F_pos n)).2 (s.fidelity_order h), ?_⟩
  rw [F, F, fid_div_eq h1 h0 s.lam_pos]
  refine mul_lt_of_lt_one_right (div_pos h0 h1) (sub_lt_self _ ?_)
  exact div_pos (sub_pos.2 h2) (add_pos h0 s.lam_pos)

/-- **The ratio `F_m/F_n`, `m < n`, is strictly increasing in `λ`** at a fixed weight and span
(Section 5.4). -/
theorem Scope.ratio_strictMono {s s' : Scope} (hk : s.k = s'.k) (hL : s.L = s'.L)
    (hl : s.lam < s'.lam) {m n : ℕ} (h : m < n) : s.F m / s.F n < s'.F m / s'.F n := by
  have e : ∀ n, s'.σ n = s.σ n := fun n => by rw [σ, σ, hk, hL]
  rw [F, F, F, F, e, e]
  exact fid_div_strictMonoOn (s.eigenSeq.pos n) (sigma_strictAnti s.k_pos s.neg_L_lt 0 h)
    s.lam_pos s'.lam_pos hl

/-- **At a long span the ratio is close to `1` for every `λ`.** For every weight `k` and every
`C > 1` there is a length `L₀` such that `F_0/F_1 < C` for all spans `L ≥ L₀` and all `λ`. So a
large `λ` alone does not make `F_0/F_1` large (Section 5.1). -/
theorem ratio_lt_of_long {k C : ℝ} (hk : 0 < k) (hC : 1 < C) :
    ∃ L₀ : ℝ, ∀ s : Scope, s.k = k → L₀ ≤ s.L → s.F 0 / s.F 1 < C := by
  obtain ⟨L₀, h⟩ := eventually_atTop.1 ((gapRatio_zero_tendsto hk).eventually_lt_const hC)
  refine ⟨L₀, fun s hs hL => (s.ratio_bounds Nat.zero_lt_one).2.trans ?_⟩
  have := h s.L hL
  rwa [gapRatio, ← hs] at this

/-! ### Short spans -/

/-- On a span `L ≤ 1`: `σ_1 ≤ L²` and `σ_0 ≥ c L` with `c = (2 cosh(1/2))^{-k}`. -/
lemma sigma_short {k L : ℝ} (hk : 0 < k) (hL : 0 < L) (hL1 : L ≤ 1) :
    sigma k 0 (-L) 0 1 ≤ L ^ 2 ∧ ptFun k 1 * L ≤ sigma k 0 (-L) 0 0 := by
  have hab : -L < 0 := neg_lt_zero.2 hL
  constructor
  · have hρ : 1 < 4 / L := by rw [lt_div_iff₀ hL]; linarith
    have hβ : (4 / L - (4 / L)⁻¹) * (0 - -L) / 4 ≤ 1 := by
      have h1 : 0 < (4 / L)⁻¹ * L := by positivity
      have h2 : 4 / L * L = 4 := by field_simp
      nlinarith
    have hβ0 : 0 ≤ (4 / L - (4 / L)⁻¹) * (0 - -L) / 4 := by
      have : (4 / L)⁻¹ ≤ 4 / L := (inv_le_one_of_one_le₀ hρ.le).trans hρ.le
      have := sub_nonneg.2 this
      rw [zero_sub, neg_neg]; positivity
    have h := sigma_decay hk hab hρ (hβ.trans_lt (by linarith [Real.two_le_pi])) le_rfl
    set β := (4 / L - (4 / L)⁻¹) * (0 - -L) / 4 with hβd
    have h3 : 1 ≤ 2 * Real.cos (β / 2) := by
      have h4 : Real.cos (Real.pi / 3) ≤ Real.cos (β / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
          (by linarith [Real.two_le_pi])
      rw [Real.cos_pi_div_three] at h4
      linarith
    have h5 : (2 * Real.cos (β / 2)) ^ (-k) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h3 (by linarith)
    have h6 : 0 < 4 / L - 1 := by linarith
    calc sigma k 0 (-L) 0 1 ≤ _ := h
      _ = 2 * L / (4 / L - 1) * (2 * Real.cos (β / 2)) ^ (-k) := by simp
      _ ≤ 2 * L / (4 / L - 1) * 1 := by gcongr
      _ ≤ L ^ 2 := by
        rw [mul_one, div_le_iff₀ h6]
        have : L ^ 2 * (4 / L - 1) = 4 * L - L ^ 2 := by field_simp
        rw [this]; nlinarith
  · have hμ := intervalMeasure_volume hab
    have h1 := qform_le hk hab 0 (f := fun _ => 1) (hμ.memLp continuous_const)
    have hv : ∀ c : ℝ, ∫ _t, c ∂(lebI (-L) 0) = L * c := fun c => by
      rw [integral_lebI hab.le, intervalIntegral.integral_const]; simp
    have hc : ∀ t : ℝ, Continuous fun r => aKer k 0 t r * 1 := fun t =>
      (continuous_right (continuous_aKer k 0) t).mul continuous_const
    have h2 : L * (L * ptFun k 1) ≤ qform (lebI (-L) 0) (aKer k 0) fun _ => 1 := by
      rw [qform, ← hv, ← hv]
      refine integral_mono_ae (integrable_const _) (hμ.integrable
        ((hμ.continuous_integral (continuous_aKer k 0) (integrable_const _)).mul_const 1)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [mul_one]
      refine integral_mono_ae (integrable_const _) (hμ.integrable (hc t)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [mul_one, aKer_zero, ptKer_eq_ptFun]
      refine Real.rpow_le_rpow_of_nonpos (two_cosh_pos _) ?_ (by linarith)
      have : Real.cosh ((t - r) / 2) ≤ Real.cosh (1 / 2) := Real.cosh_le_cosh.2 (by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_le]
        constructor <;> linarith [ht.1, ht.2, hr.1, hr.2])
      linarith
    simp only [one_pow, hv, mul_one] at h1
    refine le_of_mul_le_mul_left ?_ hL
    linarith

/-- **A large ratio comes from a short span.** For every weight `k`, every `λ₀ > 0` and every `C`
there is a length `L₁ > 0` such that `F_0/F_1 > C` for all spans `L ≤ L₁` and all `λ ≥ λ₀`. -/
theorem ratio_gt_of_short {k lam₀ : ℝ} (hk : 0 < k) (hl₀ : 0 < lam₀) (C : ℝ) :
    ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ s : Scope, s.k = k → lam₀ ≤ s.lam → s.L ≤ L₁ → C < s.F 0 / s.F 1 := by
  set c := ptFun k 1 with hc
  have hc0 : 0 < c := ptFun_pos k 1
  have hc1 : c ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [Real.one_le_cosh (1 / 2 : ℝ)]) (by linarith)
  have hC : 0 < |C| + 1 := by positivity
  refine ⟨min 1 (c * lam₀ / ((1 + lam₀) * (|C| + 1))), by positivity, fun s hs hl hL => ?_⟩
  have hL0 := s.L_pos
  obtain ⟨h1, h0⟩ := sigma_short hk hL0 (hL.trans (min_le_left _ _))
  have hlam := s.lam_pos
  have e : ∀ n, s.σ n = sigma k 0 (-s.L) 0 n := fun n => by rw [Scope.σ, hs]
  rw [← e] at h1 h0
  have hF1 : s.F 1 ≤ s.L ^ 2 / s.lam := by
    refine (div_le_div_of_nonneg_left (s.eigenSeq.pos 1).le hlam ?_).trans
      (div_le_div_of_nonneg_right h1 hlam.le)
    linarith [s.eigenSeq.pos 1]
  have hF0 : c * s.L / (1 + s.lam) ≤ s.F 0 := by
    refine le_trans ?_ (fid_le_fid hlam (by positivity) h0)
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have := mul_le_mul hc1 (hL.trans (min_le_left _ _)) hL0.le zero_le_one
    linarith
  have h2 := hL.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h2
  rw [lt_div_iff₀ (s.F_pos 1)]
  have h3 : (|C| + 1) * (s.L ^ 2 / s.lam) ≤ c * s.L / (1 + s.lam) := by
    rw [mul_div_assoc', div_le_div_iff₀ hlam (by positivity)]
    have h4 : s.L * (|C| + 1) * (1 + s.lam) ≤ c * s.lam := by
      have h5 : s.L * (|C| + 1) ≤ c := by
        have : 0 < s.L * (|C| + 1) := by positivity
        nlinarith
      nlinarith
    calc (|C| + 1) * s.L ^ 2 * (1 + s.lam) = s.L * (s.L * (|C| + 1) * (1 + s.lam)) := by ring
      _ ≤ s.L * (c * s.lam) := mul_le_mul_of_nonneg_left h4 hL0.le
      _ = c * s.L * s.lam := by ring
  calc C * s.F 1 < (|C| + 1) * s.F 1 :=
        mul_lt_mul_of_pos_right (by linarith [le_abs_self C]) (s.F_pos 1)
    _ ≤ (|C| + 1) * (s.L ^ 2 / s.lam) := mul_le_mul_of_nonneg_left hF1 hC.le
    _ ≤ c * s.L / (1 + s.lam) := h3
    _ ≤ s.F 0 := hF0

/-! ### How many modes survive -/

/-- Mode `n` reaches half fidelity exactly for `λ ≤ σ_n`. -/
theorem Scope.resolved_iff (n : ℕ) : 1 / 2 ≤ s.F n ↔ s.lam ≤ s.σ n :=
  half_le_fid (s.eigenSeq.pos n) s.lam_pos

/-- **When only mode `0` reaches half fidelity** (Section 5.1): mode `0` is the only one with a
fidelity of at least `1/2` exactly if `σ_1 < λ ≤ σ_0`. For a larger `λ` mode `0` is lost too. -/
theorem Scope.only_identity_iff :
    (1 / 2 ≤ s.F 0 ∧ ∀ n, n ≠ 0 → s.F n < 1 / 2) ↔ s.σ 1 < s.lam ∧ s.lam ≤ s.σ 0 := by
  rw [s.resolved_iff, and_comm]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h n hn => ?_⟩
  · have := h 1 one_ne_zero
    rwa [← not_le, s.resolved_iff, not_le] at this
  · rw [← not_le, s.resolved_iff, not_le]
    exact (s.eigenSeq.anti (Nat.one_le_iff_ne_zero.2 hn)).trans_lt h

/-- **No mode survives if `λ ≥ σ̂(0) = Γ(k/2)² / Γ(k)`**, whatever the span is. The thresholds
`L*_n` of Section 2.3(iv) and their spacing in Section 7.4 need `λ < σ̂(0)`; for `k = 2` this is
`λ < 1`. -/
theorem Scope.none_resolved (h : Real.Gamma (s.k / 2) ^ 2 / Real.Gamma s.k ≤ s.lam) (n : ℕ) :
    s.F n < 1 / 2 := by
  rw [← not_le, s.resolved_iff, not_le]
  rw [← symb_zero] at h
  exact (sigma_lt_symb s.k_pos s.neg_L_lt n).trans_le h

/-! ### Long spans -/

/-- **`σ_n ≈ σ̂(nπ/L)` for a fixed `n` and a large `L`** (Appendix C): the difference tends to `0`
and the quotient tends to `1`. -/
theorem sigma_symb_long {k : ℝ} (hk : 0 < k) (n : ℕ) :
    Tendsto (fun L => sigma k 0 (-L) 0 n - symb k (n * Real.pi / L)) atTop (𝓝 0) ∧
      Tendsto (fun L => sigma k 0 (-L) 0 n / symb k (n * Real.pi / L)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun L => sigma k 0 (-L) 0 n) atTop (𝓝 (symb k 0)) := by
    refine (sigma_tendsto_symb hk n).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [sigma_zero_eq hk (neg_lt_zero.2 hL), zero_sub, neg_neg]
  have h2 : Tendsto (fun L : ℝ => symb k (n * Real.pi / L)) atTop (𝓝 (symb k 0)) :=
    ((continuous_symb hk).tendsto 0).comp (tendsto_id.const_div_atTop _)
  have h3 := h1.sub h2
  have h4 := h1.div h2 (symb_pos hk 0).ne'
  rw [sub_self] at h3
  rw [div_self (symb_pos hk 0).ne'] at h4
  exact ⟨h3, h4⟩

end ScopedMemory
