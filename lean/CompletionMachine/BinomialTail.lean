/- Uniform estimates on the successive divided differences of (1+z)^(-1/2).
No interchange of an infinite binomial expansion with a ray integral is needed. -/
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace CompletionMachine
open Filter Topology Complex Set
noncomputable section

def binTail (j : ℕ) : ℂ → ℂ :=
  (Function.swap dslope (0 : ℂ))^[j] (fun z => (1 + z) ^ (-(1 / 2) : ℂ))

lemma binTail_succ (j : ℕ) : binTail (j + 1) = dslope (binTail j) 0 := by
  rw [binTail, Function.iterate_succ_apply']; rfl

lemma binTail_step (j : ℕ) (z : ℂ) :
    z * binTail (j + 1) z = binTail j z - binTail j 0 := by
  rw [binTail_succ]
  simpa using sub_smul_dslope (binTail j) 0 z

lemma binTail_zero_continuous (j : ℕ) : ContinuousAt (binTail j) 0 :=
  ((Complex.one_add_cpow_hasFPowerSeriesAt_zero
    (a := -(1 / 2 : ℂ))).has_fpower_series_iterate_dslope_fslope j).continuousAt

lemma binTail_ne_zero (j : ℕ) : binTail j 0 ≠ 0 := by
  have h := ((Complex.one_add_cpow_hasFPowerSeriesAt_zero
    (a := -(1 / 2 : ℂ))).has_fpower_series_iterate_dslope_fslope j).coeff_zero 1
  rw [show binTail j 0 = _ from h.symm]
  change (FormalMultilinearSeries.fslope^[j] (binomialSeries ℂ (-(1 / 2) : ℂ))).coeff 0 ≠ 0
  rw [FormalMultilinearSeries.coeff_iterate_fslope, zero_add]
  clear h
  rw [FormalMultilinearSeries.coeff, binomialSeries_apply,
    show (1 : Fin j → ℂ) = (fun _ => 1) by rfl,
    List.ofFn_const, List.prod_replicate, one_pow, smul_eq_mul, mul_one]
  induction j with
  | zero => simp
  | succ j ih =>
    have e := Ring.choose_smul_choose (-(1 / 2) : ℂ) (Nat.le_succ j)
    rw [show j.succ - j = 1 by omega, Ring.choose_one_right] at e
    intro he
    rw [he, smul_zero] at e
    have he' := (mul_eq_zero.mp e.symm).resolve_left ih
    have hh := congrArg Complex.re (sub_eq_zero.mp he')
    norm_num at hh
    linarith [Nat.cast_nonneg (α := ℝ) j]

lemma binTail_continuous (j : ℕ) {z : ℂ} (hz : -(1 / 2) ≤ z.re) :
    ContinuousAt (binTail j) z := by
  induction j with
  | zero =>
    change ContinuousAt (fun w : ℂ => (1 + w) ^ (-(1 / 2) : ℂ)) z
    exact (continuousAt_const.add continuousAt_id).cpow continuousAt_const
      (by left; simp; linarith)
  | succ j ih =>
    by_cases e : z = 0
    · rw [e]; exact binTail_zero_continuous _
    have hh : binTail (j + 1) =ᶠ[𝓝 z] fun w => w⁻¹ * (binTail j w - binTail j 0) := by
      filter_upwards [eventually_ne_nhds e] with w hw
      rw [← binTail_step, inv_mul_cancel_left₀ hw]
    exact ((continuousAt_id.inv₀ e).mul (ih.sub continuousAt_const)).congr hh.symm

lemma binTail_bound (j : ℕ) :
    ∃ C ≥ 0, ∀ z : ℂ, -(1 / 2) ≤ z.re → ‖binTail j z‖ ≤ C := by
  induction j with
  | zero =>
    refine ⟨(1 / 2 : ℝ) ^ (-(1 / 2) : ℝ), by positivity, fun z hz => ?_⟩
    have he : 1 / 2 ≤ ‖1 + z‖ := by
      apply le_trans _ (re_le_norm _)
      simp; linarith
    change ‖(1 + z) ^ (-(1 / 2) : ℂ)‖ ≤ _
    rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) he (by norm_num)
  | succ j ih =>
    obtain ⟨C, hC, hb⟩ := ih
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (binTail_zero_continuous (j + 1)) 1 one_pos
    refine ⟨1 + ‖binTail (j + 1) 0‖ + (C + ‖binTail j 0‖) / δ, by positivity, fun z hz => ?_⟩
    rcases lt_or_ge ‖z‖ δ with h|h
    · have he := hd (x := z) (by simpa using h)
      rw [dist_eq_norm] at he
      exact (norm_le_norm_sub_add _ _).trans ((add_le_add_left he.le _).trans
        (le_add_of_nonneg_right (by positivity)))
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [le_div_iff₀ hδ]
      calc
        _ ≤ ‖binTail (j + 1) z‖ * ‖z‖ := mul_le_mul_of_nonneg_left h (norm_nonneg _)
        _ = ‖binTail j z - binTail j 0‖ := by rw [mul_comm, ← norm_mul, binTail_step]
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (hb z hz) _)
end
end CompletionMachine
