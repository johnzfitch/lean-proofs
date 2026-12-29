/- Extract the moment polynomials from a single sequence of translates.
Their span contains every polynomial, including when the zeroth moment vanishes. -/
import CompletionMachine.RayExpansion
import CompletionMachine.CompactApproximation

namespace CompletionMachine
open Filter Set Topology MeasureTheory Complex CongruenceSubgroup
noncomputable section

variable {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) (g : Gamma0 (4 * f ^ 2))
  (ho : χ.Odd) (hc : g.1.1 1 0 ≠ 0)
  {K : Set ℂ} {S : Submodule ℂ (ℂ → ℂ)}

lemma approxOn_cancel {c : ℂ} (hc : c ≠ 0) {F : ℂ → ℂ}
    (h : c • F ∈ approxOn K S) : F ∈ approxOn K S := by
  simpa only [inv_smul_smul₀ hc] using (approxOn K S).smul_mem c⁻¹ h

include ho hc

lemma moment_approx (hK : IsCompact K)
    (hbase : ∀ᶠ n : ℕ in atTop, rayTail χ g 0 (n : ℝ)⁻¹ ∈ approxOn K S) (j : ℕ) :
    moment χ g j ∈ approxOn K S := by
  have hhalf : ∀ᶠ n : ℕ in atTop, ∀ z ∈ K,
      -(1 / 2) ≤ (n : ℝ)⁻¹ * (cuspPt g.1 - z.re) := by
    obtain ⟨R, hR⟩ := hK.bddAbove_image (f := Complex.re) continuous_re.continuousOn
    have hlim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (cuspPt g.1 - R)) atTop (𝓝 0) := by
      simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.mul_const
        (cuspPt g.1 - R)
    filter_upwards [hlim.eventually (le_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0))] with n hn
    intro z hz
    exact le_trans hn (mul_le_mul_of_nonneg_left (sub_le_sub_left (hR (mem_image_of_mem _ hz)) _)
      (by positivity))
  have get (i : ℕ) (h : ∀ᶠ n : ℕ in atTop, rayTail χ g i (n : ℝ)⁻¹ ∈ approxOn K S) :
      rayTail χ g i 0 ∈ approxOn K S :=
    approxOn_limit (tendstoLocallyUniformly_iff_forall_isCompact.mp
      (rayTail_uniform χ g ho hc i) K hK) h
  have ht : ∀ᶠ n : ℕ in atTop, rayTail χ g j (n : ℝ)⁻¹ ∈ approxOn K S := by
    induction j with
    | zero => exact hbase
    | succ i ih =>
      have h0 := get i ih
      filter_upwards [ih, hhalf, eventually_gt_atTop (0 : ℕ)] with n hn hhn hn0
      apply approxOn_cancel (F := rayTail χ g (i + 1) (n : ℝ)⁻¹)
        (show (((n : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 from
          ofReal_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr hn0.ne')))
      exact approxOn_congr (sub_mem hn h0) fun z hz =>
        rayTail_step χ g ho hc i _ z (hhn z hz)
  apply approxOn_cancel (binTail_ne_zero j)
  exact approxOn_congr (get j ht) fun z _ => by
    rw [rayTail_zero, Pi.smul_apply, smul_eq_mul, mul_comm]

def momentCoeff (c : ℂ) (j i : ℕ) : ℂ :=
  (-1 : ℂ) ^ i * (j.choose i : ℂ) * moment χ g (j - i) c

lemma expand_moment (c : ℂ) (j : ℕ) :
    moment χ g j = ∑ i ∈ Finset.range (j + 1), momentCoeff χ g c j i • (fun z => (z - c) ^ i) := by
  funext z
  let W (i : ℕ) (t : ℝ) := (cuspProfile χ g t * rayDiff (cuspPt g.1) c t ^ (j - i)) *
    ((-1 : ℂ) ^ i * (j.choose i : ℂ) * (z - c) ^ i)
  have hw (i : ℕ) : IntegrableOn (W i) (Ioi 0) :=
    (moment_integrable χ g ho hc (j - i) c).mul_const _
  have he (t : ℝ) : cuspProfile χ g t * rayDiff (cuspPt g.1) z t ^ j =
      ∑ i ∈ Finset.range (j + 1), W i t := by
    rw [show rayDiff (cuspPt g.1) z t = (-1) * (z - c) + rayDiff (cuspPt g.1) c t by
      unfold rayDiff; ring, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold W; rw [mul_pow]; ring
  rw [Finset.sum_apply, moment, setIntegral_congr_fun measurableSet_Ioi (fun t _ => he t),
    integral_finsetSum _ (fun i _ => hw i)]
  exact Finset.sum_congr rfl fun i _ => by
    unfold W momentCoeff moment
    rw [integral_mul_const, Pi.smul_apply, smul_eq_mul]; ring

lemma moment_one_ne_zero (c : ℂ) (h : moment χ g 0 c = 0) : moment χ g 1 c ≠ 0 := by
  have hm : ∫ t in Ioi (0 : ℝ), cuspProfile χ g t = 0 := by simpa [moment] using h
  have hi := profile_integrable χ g ho hc
  have ht : IntegrableOn (fun t => cuspProfile χ g t * (t : ℂ)) (Ioi 0) := by
    have ha := ((moment_integrable χ g ho hc 1 c).sub
      (hi.mul_const ((cuspPt g.1 : ℂ) - c))).mul_const (-I)
    exact ha.congr (.of_forall fun t => by dsimp [rayDiff]; ring_nf; simp [I_sq])
  have he : moment χ g 1 c =
      ((∫ t in Ioi (0 : ℝ), cuspProfile χ g t) * ((cuspPt g.1 : ℂ) - c)) +
      (∫ t in Ioi (0 : ℝ), cuspProfile χ g t * (t : ℂ)) * I := by
    rw [← integral_mul_const, ← integral_mul_const,
      ← integral_add (hi.mul_const _) (ht.mul_const _)]
    exact integral_congr_ae (.of_forall fun t => by unfold rayDiff; ring)
  rw [he, hm, zero_mul, zero_add]
  exact mul_ne_zero (theta_first_moment χ ho _) I_ne_zero

/-- Every tail of the sequence of rescaled periods suffices for uniform approximation. -/
theorem ray_approx_holomorphic (hK : IsCompact K) (hU : K ⊆ {z | 0 < z.im})
    (hbase : ∀ᶠ n : ℕ in atTop, rayTail χ g 0 (n : ℝ)⁻¹ ∈ approxOn K S)
    {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F {z | 0 < z.im}) : F ∈ approxOn K S := by
  apply approxOn_holomorphic hK hU _ hf
  intro c j
  have hm (m : ℕ) := moment_approx χ g ho hc hK hbase m
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hs (m : ℕ) : ∑ i ∈ Finset.range j, momentCoeff χ g c m i • (fun z => (z - c) ^ i)
        ∈ approxOn K S :=
      Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (ih i (Finset.mem_range.mp hi))
    by_cases he : moment χ g 0 c = 0
    · have hn : momentCoeff χ g c (j + 1) j ≠ 0 := by
        unfold momentCoeff
        rw [Nat.add_sub_cancel_left, Nat.choose_succ_self_right]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)))
          (moment_one_ne_zero χ g ho hc c he)
      have hz : momentCoeff χ g c (j + 1) (j + 1) = 0 := by simp [momentCoeff, he]
      have ha := hm (j + 1)
      rw [expand_moment χ g ho hc c, Finset.sum_range_succ, hz, zero_smul, add_zero,
        Finset.sum_range_succ] at ha
      exact approxOn_cancel hn (((approxOn K S).add_mem_iff_right (hs _)).mp ha)
    · have hn : momentCoeff χ g c j j ≠ 0 := by simp [momentCoeff, he]
      have ha := hm j
      rw [expand_moment χ g ho hc c, Finset.sum_range_succ] at ha
      exact approxOn_cancel hn (((approxOn K S).add_mem_iff_right (hs _)).mp ha)
end
end CompletionMachine
