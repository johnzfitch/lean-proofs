/- Successively rescale a Stieltjes transform along a horizontal sequence.
The convergence of every divided difference is locally uniform in the
complex argument. -/
import CompletionMachine.BinomialTail
import CompletionMachine.ProfileMoment

namespace CompletionMachine
open Filter Set Topology MeasureTheory Complex CongruenceSubgroup
noncomputable section

variable {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) (g : Gamma0 (4 * f ^ 2))

def rayDiff (r : ℝ) (z : ℂ) (t : ℝ) := (r : ℂ) - z + t * I

def moment (j : ℕ) (z : ℂ) :=
  ∫ t in Ioi (0 : ℝ), cuspProfile χ g t * rayDiff (cuspPt g.1) z t ^ j

def tailTerm (j : ℕ) (b : ℝ) (z : ℂ) (t : ℝ) :=
  cuspProfile χ g t * rayDiff (cuspPt g.1) z t ^ j *
    binTail j (b * rayDiff (cuspPt g.1) z t)

def rayTail (j : ℕ) (b : ℝ) (z : ℂ) :=
  ∫ t in Ioi (0 : ℝ), tailTerm χ g j b z t

variable (ho : χ.Odd) (hc : g.1.1 1 0 ≠ 0)
include ho hc

lemma moment_majorant (j : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ → ℝ, IntegrableOn M (Ioi 0) ∧ ∀ z : ℂ, ‖(cuspPt g.1 : ℂ) - z‖ ≤ R →
      ∀ t > 0, ‖cuspProfile χ g t * rayDiff (cuspPt g.1) z t ^ j‖ ≤ M t := by
  obtain ⟨C, hC, hb⟩ := profile_bound χ g ho hc
  let a := 2 * Real.pi
  have ha : 0 < a := by unfold a; positivity
  have h0 := exp_neg_integrableOn_Ioi 0 (b := a) ha
  have h1 : IntegrableOn (fun t : ℝ => t ^ j * Real.exp (-a * t)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := (j : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) j]) (p := 1) one_pos ha
  refine ⟨_, (((h0.const_mul (R ^ j)).add h1).const_mul (C * 2 ^ j)), fun z hz t ht => ?_⟩
  rw [norm_mul, norm_pow]
  have hd : ‖rayDiff (cuspPt g.1) z t‖ ≤ 2 * max R t := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg ht.le]
    linarith [le_max_left R t, le_max_right R t]
  have hp : (max R t) ^ j ≤ R ^ j + t ^ j := by
    rcases le_total R t with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  refine (mul_le_mul (hb t ht) (pow_le_pow_left₀ (norm_nonneg _) hd j)
      (by positivity) (by positivity)).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity))
    (by positivity)).trans_eq ?_
  dsimp [a]
  ring

lemma moment_integrable (j : ℕ) (z : ℂ) :
    IntegrableOn (fun t => cuspProfile χ g t * rayDiff (cuspPt g.1) z t ^ j) (Ioi 0) := by
  obtain ⟨M, hM, hb⟩ := moment_majorant χ g ho hc j (norm_nonneg ((cuspPt g.1 : ℂ) - z))
  exact hM.mono'
    (((profile_continuous χ g ho).mul (by unfold rayDiff; fun_prop)).aestronglyMeasurable
      measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hb z le_rfl t ht)

omit hc [NeZero f] in
lemma tail_meas (j : ℕ) (b : ℝ) (z : ℂ) (h : -(1 / 2) ≤ b * (cuspPt g.1 - z.re)) :
    AEStronglyMeasurable (tailTerm χ g j b z) (volume.restrict (Ioi 0)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  unfold tailTerm
  refine ((profile_continuous χ g ho).mul (by unfold rayDiff; fun_prop)).mul ?_
  intro t _
  exact (binTail_continuous j (z := b * rayDiff (cuspPt g.1) z t)
    (by simpa [rayDiff] using h)).comp_continuousWithinAt
    (f := fun t => (b : ℂ) * rayDiff (cuspPt g.1) z t) (by unfold rayDiff; fun_prop)

lemma tail_integrable (j : ℕ) (b : ℝ) (z : ℂ) (h : -(1 / 2) ≤ b * (cuspPt g.1 - z.re)) :
    IntegrableOn (tailTerm χ g j b z) (Ioi 0) := by
  obtain ⟨C, -, hb⟩ := binTail_bound j
  refine ((moment_integrable χ g ho hc j z).norm.mul_const C).mono'
    (tail_meas χ g ho j b z h) (.of_forall fun t => ?_)
  rw [tailTerm, norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _ (by simpa [rayDiff] using h)) (norm_nonneg _)

omit ho hc [NeZero f] in
lemma rayTail_zero (j : ℕ) (z : ℂ) :
    rayTail χ g j 0 z = moment χ g j z * binTail j 0 := by
  simp only [rayTail, tailTerm, ofReal_zero, zero_mul, moment, integral_mul_const]

lemma rayTail_step (j : ℕ) (b : ℝ) (z : ℂ) (h : -(1 / 2) ≤ b * (cuspPt g.1 - z.re)) :
    (b : ℂ) * rayTail χ g (j + 1) b z = rayTail χ g j b z - rayTail χ g j 0 z := by
  rw [rayTail, rayTail, rayTail, ← integral_const_mul,
    ← integral_sub (tail_integrable χ g ho hc j b z h)
      (tail_integrable χ g ho hc j 0 z (by norm_num))]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [tailTerm, ofReal_zero, zero_mul, pow_succ]
  linear_combination (cuspProfile χ g t * rayDiff (cuspPt g.1) z t ^ j) *
    binTail_step j ((b : ℂ) * rayDiff (cuspPt g.1) z t)

lemma rayTail_limit (j : ℕ) {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {b : α → ℝ} {z : α → ℂ} {u : ℂ} (hb : Tendsto b l (𝓝 0)) (hz : Tendsto z l (𝓝 u)) :
    Tendsto (fun a => rayTail χ g j (b a) (z a)) l (𝓝 (rayTail χ g j 0 u)) := by
  let r := cuspPt g.1
  have hhalf : ∀ᶠ a in l, -(1 / 2) ≤ b a * (r - (z a).re) :=
    (hb.mul ((tendsto_const_nhds (x := r)).sub
      (continuous_re.continuousAt.tendsto.comp hz))).eventually
        (le_mem_nhds (by rw [zero_mul]; norm_num))
  obtain ⟨M, hM, hmaj⟩ := moment_majorant χ g ho hc j
    (show 0 ≤ ‖(r : ℂ) - u‖ + 1 by positivity)
  have hR : ∀ᶠ a in l, ‖(r : ℂ) - z a‖ ≤ ‖(r : ℂ) - u‖ + 1 :=
    ((tendsto_const_nhds (x := (r : ℂ))).sub hz).norm.eventually (ge_mem_nhds (by linarith))
  obtain ⟨C, hC, hbound⟩ := binTail_bound j
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun a => tailTerm χ g j (b a) (z a)) (f := tailTerm χ g j 0 u) (fun t => M t * C)
    (hhalf.mono fun a ha => tail_meas χ g ho j _ _ ha) ?_ (hM.mul_const C) ?_
  · filter_upwards [hhalf, hR] with a ha hRa
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [tailTerm, norm_mul]
    exact mul_le_mul (hmaj _ hRa t ht) (hbound _ (by simpa [rayDiff, r] using ha))
      (norm_nonneg _) ((norm_nonneg _).trans (hmaj _ hRa t ht))
  · refine .of_forall fun t => ?_
    have hd : Tendsto (fun a => rayDiff r (z a) t) l (𝓝 (rayDiff r u t)) :=
      (tendsto_const_nhds.sub hz).add tendsto_const_nhds
    have h0 := (Complex.continuous_ofReal.continuousAt.tendsto.comp hb).mul hd
    rw [ofReal_zero, zero_mul] at h0
    simp only [tailTerm, ofReal_zero, zero_mul]
    exact (tendsto_const_nhds.mul (hd.pow j)).mul ((binTail_zero_continuous j).tendsto.comp h0)

lemma rayTail_uniform (j : ℕ) :
    TendstoLocallyUniformly (fun n : ℕ => rayTail χ g j (n : ℝ)⁻¹)
      (rayTail χ g j 0) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro z
  apply Tendsto.mono_right _ (nhds_le_uniformity (rayTail χ g j 0 z))
  exact (rayTail_limit χ g ho hc j tendsto_const_nhds tendsto_snd).prodMk_nhds
    (rayTail_limit χ g ho hc j (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.comp tendsto_fst)
      tendsto_snd)

end
end CompletionMachine
