/- Uniform approximation on compact subsets of the upper half-plane.
A single Taylor disk suffices for each compact set. -/
import Mathlib.Analysis.Complex.CauchyIntegral

namespace CompletionMachine
open Set Filter Topology Complex
noncomputable section

/-- The uniform closure on K, with no conditions on values outside K. -/
def approxOn (K : Set ℂ) (S : Submodule ℂ (ℂ → ℂ)) : Submodule ℂ (ℂ → ℂ) where
  carrier := {F | ∀ ε : ℝ, 0 < ε → ∃ G ∈ S, ∀ z ∈ K, dist (F z) (G z) < ε}
  zero_mem' := fun ε hε => ⟨0, zero_mem _, fun z _ => by simpa⟩
  add_mem' := by
    intro F G hF hG ε hε
    obtain ⟨A, hA, ha⟩ := hF _ (half_pos hε)
    obtain ⟨B, hB, hb⟩ := hG _ (half_pos hε)
    refine ⟨A + B, add_mem hA hB, fun z hz => ?_⟩
    exact (dist_add_add_le _ _ _ _).trans_lt
      ((add_lt_add (ha z hz) (hb z hz)).trans_eq (add_halves _))
  smul_mem' := by
    intro c F hF ε hε
    by_cases hc : c = 0
    · exact ⟨0, zero_mem _, fun z _ => by simp [hc, hε]⟩
    obtain ⟨A, hA, ha⟩ := hF _ (div_pos hε (norm_pos_iff.mpr hc))
    refine ⟨c • A, S.smul_mem c hA, fun z hz => ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, dist_smul₀, mul_comm]
    exact (lt_div_iff₀ (norm_pos_iff.mpr hc)).mp (ha z hz)

variable {K : Set ℂ} {S : Submodule ℂ (ℂ → ℂ)} {F G : ℂ → ℂ}

lemma approxOn_of_eq (hG : G ∈ S) (he : EqOn F G K) : F ∈ approxOn K S :=
  fun ε hε => ⟨G, hG, fun _ hz => by rw [he hz, dist_self]; exact hε⟩

lemma approxOn_congr (hG : G ∈ approxOn K S) (he : EqOn F G K) : F ∈ approxOn K S := by
  intro ε hε
  obtain ⟨A, hA, ha⟩ := hG ε hε
  exact ⟨A, hA, fun z hz => by rw [he hz]; exact ha z hz⟩

lemma approxOn_limit {u : ℕ → ℂ → ℂ} (hu : TendstoUniformlyOn u F atTop K)
    (h : ∀ᶠ n in atTop, u n ∈ approxOn K S) : F ∈ approxOn K S := by
  intro ε hε
  obtain ⟨n, hn, hclose⟩ := (h.and (Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos hε))).exists
  obtain ⟨A, hA, ha⟩ := hn _ (half_pos hε)
  exact ⟨A, hA, fun z hz => (dist_triangle _ (u n z) _).trans_lt
    ((add_lt_add (hclose z hz) (ha z hz)).trans_eq (add_halves _))⟩

lemma upper_disk (hK : IsCompact K) (hne : K.Nonempty) (hU : K ⊆ {z | 0 < z.im}) :
    ∃ (c : ℂ) (R : NNReal), 0 < R ∧ K ⊆ Metric.ball c (R : ℝ) ∧
      Metric.closedBall c (R : ℝ) ⊆ {z | 0 < z.im} := by
  obtain ⟨w, hw, hw'⟩ := hK.exists_isMaxOn hne
    (f := fun z => ‖z‖^2 / z.im) ((by fun_prop : ContinuousOn (fun z : ℂ => ‖z‖^2) K).div
      continuous_im.continuousOn (fun z hz => (show 0 < z.im from hU hz).ne'))
  let a := ‖w‖^2 / w.im + 1
  have hw0 : 0 < w.im := hU hw
  have ha : 0 < a := by unfold a; positivity
  let c := (a : ℂ) * I
  have hdist (z : ℂ) (hz : z ∈ K) : dist z c < a := by
    have hz0 : 0 < z.im := hU hz
    have hh : ‖z‖^2 / z.im < a :=
      lt_of_le_of_lt (hw' hz) (lt_add_one _)
    have he := (div_lt_iff₀ hz0).mp hh
    rw [dist_eq_norm]
    apply lt_of_pow_lt_pow_left₀ 2 ha.le
    have hh1 := Complex.sq_norm_sub_sq_re (z - c)
    simp [c] at hh1
    nlinarith [Complex.sq_norm_sub_sq_re z, mul_pos ha hz0]
  obtain ⟨v, hv, hv'⟩ := hK.exists_isMaxOn hne (f := fun z => dist z c) (by fun_prop)
  obtain ⟨R, hR, hRa⟩ := exists_between (hdist v hv)
  have hr : 0 < R := dist_nonneg.trans_lt hR
  refine ⟨c, ⟨R, hr.le⟩, hr, fun z hz => (hv' hz).trans_lt hR, fun z hz => ?_⟩
  have hd : dist c z ≤ R := (dist_comm _ _).trans_le (Metric.mem_closedBall.mp hz)
  rw [dist_eq_norm] at hd
  have hh := (im_le_norm _).trans hd
  simp [c] at hh
  change 0 < z.im
  linarith

/-- A closed space containing the powers about each center contains all
functions holomorphic in the upper half-plane, on any compact subset. -/
theorem approxOn_holomorphic (hK : IsCompact K) (hU : K ⊆ {z | 0 < z.im})
    (hp : ∀ (c : ℂ) (n : ℕ), (fun z => (z - c) ^ n) ∈ approxOn K S)
    (hf : DifferentiableOn ℂ F {z | 0 < z.im}) : F ∈ approxOn K S := by
  rcases K.eq_empty_or_nonempty with h|hne
  · exact approxOn_of_eq (zero_mem S) (by simp [h])
  obtain ⟨c, R, hR, h1, h2⟩ := upper_disk hK hne hU
  have hs := ((hf.mono h2).hasFPowerSeriesOnBall hR).tendstoLocallyUniformlyOn'
  rw [Metric.eball_coe] at hs
  refine approxOn_limit ((tendstoLocallyUniformlyOn_iff_forall_isCompact
    Metric.isOpen_ball).mp hs K h1 hK) (.of_forall fun n => ?_)
  let p := cauchyPowerSeries F c R
  have he : (fun y => p.partialSum n (y - c)) =
      ∑ i ∈ Finset.range n, p.coeff i • (fun y => (y - c) ^ i) := by
    funext y
    rw [Finset.sum_apply]
    unfold FormalMultilinearSeries.partialSum
    exact Finset.sum_congr rfl fun i _ => by
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, mul_comm]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hp c i)
end
end CompletionMachine
