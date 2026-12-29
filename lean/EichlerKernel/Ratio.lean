/-
The gap ratio `σ_0 / σ_1` of the deformation family as the interval grows.

Proposition 4.7 of "The Measure Deformation Bridge": on `[-L, 0]` the ratio `ρ_L(α) = σ_0 / σ_1`
is even in `α`, tends to `1` for `α = 0`, and has a limit larger than `1` for `α ≠ 0`. For `α < 0`
the eigenvalues increase to those of the operator on `L²((-∞, 0])`, whose kernel is square
integrable. Its top eigenvalue is simple because the kernel is positive (Jentzsch's theorem, proved
here for every symmetric square-integrable kernel that is positive almost everywhere, with the
Schur test).
-/
import EichlerKernel.Filter
import Mathlib.MeasureTheory.Function.LpOrder

namespace EichlerKernel

open MeasureTheory Filter Topology Function Finset
open scoped InnerProductSpace

/-! ### A positive kernel has a simple top eigenvalue -/

section Jentzsch

variable {μ : Measure ℝ} [SFinite μ] {K : ℝ → ℝ → ℝ} {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 μ}

/-- If `u` is an eigenvector for the top eigenvalue of a kernel that is nonnegative, so is `|u|`. -/
lemma abs_eigen (hK : SqKer μ K) (hpos : ∀ᵐ p ∂(μ.prod μ), 0 < K p.1 p.2)
    (he : EigenSeq (intOp μ K) σ ψ) {u : Lp ℝ 2 μ} (hu : intOp μ K u = σ 0 • u) :
    intOp μ K |u| = σ 0 • |u| := by
  have h1 : σ 0 * ‖u‖ ^ 2 ≤ ⟪intOp μ K |u|, |u|⟫_ℝ := by
    have h2 : σ 0 * ‖u‖ ^ 2 = ⟪intOp μ K u, u⟫_ℝ := by
      rw [hu, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hum := Lp.memLp u
    have hvm := Lp.memLp |u|
    rw [h2, inner_intOp hK, inner_intOp hK, form_eq_prod hK hum hum, form_eq_prod hK hvm hvm]
    refine integral_mono_ae (hK.integrable_form hum hum) (hK.integrable_form hvm hvm) ?_
    have h3 := Lp.coeFn_abs u
    filter_upwards [hpos, Measure.quasiMeasurePreserving_fst.ae h3,
      Measure.quasiMeasurePreserving_snd.ae h3] with p hp h4 h5
    rw [h4, h5, ← abs_mul]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) hp.le
  have h2 : ‖intOp μ K |u|‖ ≤ σ 0 * ‖u‖ := by
    have := he.norm_le 0 |u| (fun i hi => absurd hi (Nat.not_lt_zero i))
    rwa [norm_abs_eq_norm] at this
  have h3 : ‖intOp μ K |u| - σ 0 • |u|‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_abs_eq_norm,
      Real.norm_of_nonneg (he.pos 0).le]
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h5 := mul_le_mul_of_nonneg_left h1 (he.pos 0).le
    nlinarith
  have h4 : ‖intOp μ K |u| - σ 0 • |u|‖ = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1 h4)

/-- **Jentzsch's theorem** for square-integrable symmetric kernels: if the kernel is positive almost
everywhere, the top eigenvalue is simple. -/
theorem sigma_one_lt_of_pos (hK : SqKer μ K) (hs : ∀ t s, K t s = K s t)
    (hpos : ∀ᵐ p ∂(μ.prod μ), 0 < K p.1 p.2) (he : EigenSeq (intOp μ K) σ ψ) : σ 1 < σ 0 := by
  refine lt_of_le_of_ne (he.anti (Nat.zero_le 1)) fun h01 => ?_
  set v := |ψ 0| with hv
  have hv1 : intOp μ K v = σ 0 • v := abs_eigen hK hpos he (he.eig 0)
  have hvn : ‖v‖ = 1 := by rw [hv, norm_abs_eq_norm]; exact he.orth.1 0
  have hvm := Lp.memLp v
  have hv0 : ∀ᵐ t ∂μ, 0 ≤ v t := by
    filter_upwards [Lp.coeFn_abs (ψ 0)] with t ht
    rw [hv, ht]; exact abs_nonneg _
  have hrow : ∀ᵐ t ∂μ, ∫ s, K t s * v s ∂μ = σ 0 * v t := by
    have h1 := intOp_ae hK v
    rw [hv1] at h1
    filter_upwards [h1, Lp.coeFn_smul (σ 0) v] with t h2 h3
    rw [← h2, h3]; rfl
  have hvpos : ∀ᵐ t ∂μ, 0 < v t := by
    filter_upwards [hrow, hK.memLp_right, Measure.ae_ae_of_ae_prod hpos, hv0] with t h1 h2 h3 h4
    refine lt_of_le_of_ne h4 fun h5 => ?_
    rw [← h5, mul_zero] at h1
    have h6 : ∀ᵐ s ∂μ, 0 ≤ K t s * v s := by
      filter_upwards [h3, hv0] with s h7 h8 using mul_nonneg h7.le h8
    have h7 := (integral_eq_zero_iff_of_nonneg_ae h6 (integrable_mul_of_sq h2 hvm)).1 h1
    have h8 : v = 0 := by
      rw [Lp.eq_zero_iff_ae_eq_zero]
      filter_upwards [h7, h3] with s h9 h10
      exact (mul_eq_zero.1 h9).resolve_left h10.ne'
    rw [h8, norm_zero] at hvn
    exact zero_ne_one hvn
  have key : ∀ u : Lp ℝ 2 μ, intOp μ K u = σ 0 • u → ∃ c : ℝ, u = c • v := by
    intro u hu
    have hum := Lp.memLp u
    obtain ⟨c, hc⟩ := schur_eq hK hs hvm (hvpos.mono fun _ h => h.ne') (by
        filter_upwards [hpos, Measure.quasiMeasurePreserving_fst.ae hvpos,
          Measure.quasiMeasurePreserving_snd.ae hvpos] with p h1 h2 h3
        exact mul_pos h1 (mul_pos h2 h3)) hrow hum (hum.integrable_sq.const_mul (σ 0)) (by
        rw [integral_const_mul, ← norm_sq_eq_integral, ← inner_intOp hK, hu, real_inner_smul_left,
          real_inner_self_eq_norm_sq])
    refine ⟨c, Lp.ext ?_⟩
    filter_upwards [hc, Lp.coeFn_smul c v] with t h1 h2
    rw [h1, h2]; rfl
  obtain ⟨c, hc⟩ := key (ψ 0) (he.eig 0)
  obtain ⟨d, hd⟩ := key (ψ 1) (by rw [he.eig, h01])
  have h1 := he.inner_ne (show (0 : ℕ) ≠ 1 by norm_num)
  rw [hc, hd, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hvn,
    one_pow, mul_one] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · have := he.orth.1 0
    rw [hc, h2, zero_smul, norm_zero] at this
    exact zero_ne_one this
  · have := he.orth.1 1
    rw [hd, h2, zero_smul, norm_zero] at this
    exact zero_ne_one this

end Jentzsch

/-! ### The half-line -/

variable {k β : ℝ}

/-- Lebesgue measure on the half-line `(-∞, 0]`. -/
noncomputable abbrev halfLine : Measure ℝ := volume.restrict (Set.Iic 0)

lemma memLp_exp_half (hβ : 0 < β) : MemLp (fun t : ℝ => Real.exp (β * t / 2)) 2 halfLine := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  refine (integrableOn_exp_mul_Iic hβ 0).congr (Eventually.of_forall fun t => ?_)
  simp only
  rw [sq, ← Real.exp_add]
  congr 1; ring

/-- On the half-line the kernel with the weight `e^{β(t+s)/2}` is square integrable. -/
lemma sqKer_half (hk : 0 < k) (hβ : 0 < β) : SqKer halfLine (aKer k (-β)) := by
  have h1 := (memLp_two_iff_integrable_sq (by fun_prop)).1 (memLp_exp_half hβ)
  have h2 : MemLp (fun p : ℝ × ℝ => 2 ^ (-k) * (Real.exp (β * p.1 / 2) * Real.exp (β * p.2 / 2))) 2
      (halfLine.prod halfLine) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    refine ((h1.mul_prod h1).const_mul ((2 ^ (-k)) ^ 2)).congr
      (Eventually.of_forall fun p => ?_)
    simp only
    ring
  refine h2.mono (continuous_aKer k (-β)).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  have h3 : 0 < Real.exp (β * p.1 / 2) := Real.exp_pos _
  have h4 : 0 < Real.exp (β * p.2 / 2) := Real.exp_pos _
  have h5 : (0 : ℝ) < 2 ^ (-k) := Real.rpow_pos_of_pos two_pos _
  rw [uncurry, Real.norm_of_nonneg (aKer_pos _ _ _ _).le, Real.norm_of_nonneg (by positivity), aKer,
    neg_neg]
  have h6 := ptKer_le hk.le p.1 p.2
  calc Real.exp (β * p.1 / 2) * ptKer k p.1 p.2 * Real.exp (β * p.2 / 2)
      = ptKer k p.1 p.2 * (Real.exp (β * p.1 / 2) * Real.exp (β * p.2 / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h6 (by positivity)

lemma iUnion_square : (⋃ L : ℝ, Set.Ioc (-L) 0 ×ˢ Set.Ioc (-L) 0) =
    (Set.Iic 0 ×ˢ Set.Iic 0 : Set (ℝ × ℝ)) := by
  ext ⟨x, y⟩
  simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Ioc, Set.mem_Iic]
  constructor
  · rintro ⟨L, h1, h2⟩; exact ⟨h1.2, h2.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨max (-x) (-y) + 1, ⟨?_, h1⟩, ⟨?_, h2⟩⟩
    · linarith [le_max_left (-x) (-y)]
    · linarith [le_max_right (-x) (-y)]

/-- The form on the half-line is the limit of the forms on `[-L, 0]`. -/
lemma qform_half_tendsto {K : ℝ → ℝ → ℝ} (hK : SqKer halfLine K) {f : ℝ → ℝ}
    (hf : MemLp f 2 halfLine) :
    Tendsto (fun L => qform (lebI (-L) 0) K f) atTop (𝓝 (qform halfLine K f)) := by
  have hsub : ∀ L : ℝ, Set.Ioc (-L) 0 ⊆ Set.Iic 0 := fun L x hx => hx.2
  have h1 := hK.integrable_form hf hf
  have h2 : Tendsto (fun L : ℝ => ∫ p in Set.Ioc (-L) 0 ×ˢ Set.Ioc (-L) 0,
      K p.1 p.2 * (f p.1 * f p.2) ∂(volume.prod volume)) atTop
      (𝓝 (∫ p in ⋃ L : ℝ, Set.Ioc (-L) 0 ×ˢ Set.Ioc (-L) 0,
        K p.1 p.2 * (f p.1 * f p.2) ∂(volume.prod volume))) := by
    refine tendsto_setIntegral_of_monotone (fun L => measurableSet_Ioc.prod measurableSet_Ioc)
      (fun L L' h => ?_) ?_
    · have := Set.Ioc_subset_Ioc_left (b := (0 : ℝ)) (neg_le_neg h)
      exact Set.prod_mono this this
    · rw [iUnion_square, IntegrableOn, ← Measure.prod_restrict]
      exact h1
  rw [iUnion_square, ← Measure.prod_restrict, ← form_eq_prod hK hf hf] at h2
  refine h2.congr fun L => ?_
  have hK' : SqKer (lebI (-L) 0) K := by
    have h3 : (lebI (-L) 0).prod (lebI (-L) 0) ≤ halfLine.prod halfLine := by
      rw [Measure.prod_restrict, Measure.prod_restrict]
      exact Measure.restrict_mono (Set.prod_mono (hsub L) (hsub L)) le_rfl
    exact hK.mono_measure h3
  have hf' : MemLp f 2 (lebI (-L) 0) := hf.mono_measure (Measure.restrict_mono (hsub L) le_rfl)
  rw [qform, form_eq_prod hK' hf' hf', Measure.prod_restrict]

lemma integral_half_tendsto {f : ℝ → ℝ} (hf : Integrable f halfLine) :
    Tendsto (fun L => ∫ t, f t ∂(lebI (-L) 0)) atTop (𝓝 (∫ t, f t ∂halfLine)) := by
  have hu : (⋃ L : ℝ, Set.Ioc (-L) 0) = Set.Iic (0 : ℝ) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Iic]
    exact ⟨fun ⟨_, h⟩ => h.2, fun h => ⟨-x + 1, by linarith, h⟩⟩
  have := tendsto_setIntegral_of_monotone (μ := volume) (f := f)
    (s := fun L : ℝ => Set.Ioc (-L) 0) (fun L => measurableSet_Ioc)
    (fun L L' h => Set.Ioc_subset_Ioc_left (neg_le_neg h)) (by rw [hu]; exact hf)
  rwa [hu] at this

/-- The form is nonnegative on every interval. -/
lemma qform_nonneg (hk : 0 < k) {a b : ℝ} (hab : a < b) (α : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (lebI a b)) : 0 ≤ qform (lebI a b) (aKer k α) f := by
  rw [← inner_intOp_toLp_self (sqKer_aKer k α a b) hf]
  exact ((eigenSeq_sigma hk hab α).hasSum_form (Top_isCompact k α a b) (Top_isSymmetric k α a b)
    (fun _ => Top_injective hk hab) _).nonneg fun n =>
      mul_nonneg (sigma_pos hk hab α n).le (sq_nonneg _)

/-- The operator on the half-line has a list of eigenvalues. -/
theorem exists_eigenSeq_half (hk : 0 < k) (hβ : 0 < β) :
    ∃ s χ, EigenSeq (intOp halfLine (aKer k (-β))) s χ := by
  have hK := sqKer_half hk hβ
  refine exists_eigenSeq (intOp_isCompact hK) (intOp_isSymmetric hK (aKer_symm k (-β)))
    (fun u => ?_) fun n v => ?_
  · rw [inner_intOp hK]
    refine ge_of_tendsto (qform_half_tendsto hK (Lp.memLp u)) ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    exact qform_nonneg hk (by linarith) _ ((Lp.memLp u).mono_measure
      (Measure.restrict_mono (fun x hx => hx.2) le_rfl))
  · -- a combination of eigenfunctions on `[-1, 0]`, extended by zero
    have h10 : (-1 : ℝ) < 0 := by norm_num
    have hμ := intervalMeasure_volume h10
    have hsub : Set.Ioc (-1 : ℝ) 0 ⊆ Set.Iic 0 := fun x hx => hx.2
    have he := eigenSeq_sigma hk h10 (-β)
    have hsq := sqKer_aKer k (-β) (-1) 0
    obtain ⟨x, hx0, hx⟩ := exists_ne_zero_of_linear (Nat.lt_succ_self n) fun i (j : Fin (n + 1)) =>
      ∫ t, v i t * (Set.Ioc (-1 : ℝ) 0).indicator (psiFun k (-β) (-1) 0 j) t ∂halfLine
    set f := ecomb (lebI (-1) 0) (aKer k (-β)) (sigma k (-β) (-1) 0) (psi k (-β) (-1) 0) x with hf
    have hfc : Continuous f := continuous_ecomb hμ (continuous_aKer k (-β)) x
    have hm : MemLp (indMap (Set.Ioc (-1 : ℝ) 0) f) 2 halfLine :=
      memLp_indMap measurableSet_Ioc hsub (hμ.memLp hfc)
    have hpm : ∀ j : Fin (n + 1),
        MemLp (indMap (Set.Ioc (-1 : ℝ) 0) (psiFun k (-β) (-1) 0 j)) 2 halfLine := fun j =>
      memLp_indMap measurableSet_Ioc hsub (hμ.memLp (continuous_psiFun h10 _))
    refine ⟨hm.toLp _, fun i => ?_, fun h0 => ?_⟩
    · have h1 : ⟪v i, hm.toLp _⟫_ℝ =
          ∫ t, v i t * indMap (Set.Ioc (-1 : ℝ) 0) f t ∂halfLine := by
        rw [inner_eq_integral]
        exact integral_congr_mul hm.coeFn_toLp _
      refine h1.trans (Eq.trans ?_ (hx i))
      have h2 : ∀ t, v i t * indMap (Set.Ioc (-1 : ℝ) 0) f t =
          ∑ j, x j * (v i t * indMap (Set.Ioc (-1 : ℝ) 0) (psiFun k (-β) (-1) 0 j) t) := by
        intro t
        have h3 : f = ∑ j, x j • psiFun k (-β) (-1) 0 j := by
          funext t; simp only [hf, ecomb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rfl
        rw [h3, map_sum, Finset.sum_apply, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        ring
      simp_rw [h2]
      rw [integral_finsetSum _ fun j _ =>
        ((integrable_mul_of_sq (Lp.memLp (v i)) (hpm j)).const_mul (x j))]
      exact sum_congr rfl fun j _ => integral_const_mul _ _
    · have h1 : ⟪intOp halfLine (aKer k (-β)) (hm.toLp _), hm.toLp _⟫_ℝ = 0 := by
        rw [h0, inner_zero_left]
      rw [inner_intOp_toLp_self hK] at h1
      simp only [indMap_apply] at h1
      rw [qform_indicator measurableSet_Ioc hsub, hf, qform_ecomb hsq he] at h1
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
      have h2 : 0 < ∑ i : Fin (n + 1), sigma k (-β) (-1) 0 i * x i ^ 2 :=
        sum_pos' (fun i _ => mul_nonneg (he.pos i).le (sq_nonneg _))
          ⟨j, mem_univ j, mul_pos (he.pos j) (by have : x j ≠ 0 := hj; positivity)⟩
      exact h2.ne' h1

/-- The eigenvalues on `[-L, 0]` are at most those on the half-line. -/
lemma sigma_le_half (hk : 0 < k) (hβ : 0 < β) {s : ℕ → ℝ} {χ : ℕ → Lp ℝ 2 halfLine}
    (he : EigenSeq (intOp halfLine (aKer k (-β))) s χ) {L : ℝ} (hL : 0 < L) (n : ℕ) :
    sigma k (-β) (-L) 0 n ≤ s n := by
  have hab : -L < 0 := by linarith
  have hμ := intervalMeasure_volume hab
  have hsub : Set.Ioc (-L) 0 ⊆ Set.Iic 0 := fun x hx => hx.2
  refine le_sigma_of_map hμ (continuous_aKer k (-β)) (eigenSeq_sigma hk hab (-β))
    (sqKer_half hk hβ) he (indMap (Set.Ioc (-L) 0))
    (fun f hf => memLp_indMap measurableSet_Ioc hsub (hμ.memLp hf)) fun f _ h0 h1 => ?_
  simp only [indMap_apply]
  rw [integral_indicator_sq measurableSet_Ioc hsub, qform_indicator measurableSet_Ioc hsub]
  exact ⟨h0, h1⟩

/-- The largest value of the form: `⟨T f, f⟩ ≤ σ_0 ‖f‖²`. -/
lemma qform_le (hk : 0 < k) {a b : ℝ} (hab : a < b) (α : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (lebI a b)) :
    qform (lebI a b) (aKer k α) f ≤ sigma k α a b 0 * ∫ t, f t ^ 2 ∂(lebI a b) := by
  rw [← inner_intOp_toLp_self (sqKer_aKer k α a b) hf, ← norm_sq_toLp hf]
  exact (eigenSeq_sigma hk hab α).inner_le fun i hi => absurd hi (Nat.not_lt_zero i)

/-- The top eigenvalue on `[-L, 0]` tends to the one on the half-line. -/
lemma sigma_zero_tendsto_half (hk : 0 < k) (hβ : 0 < β) {s : ℕ → ℝ} {χ : ℕ → Lp ℝ 2 halfLine}
    (he : EigenSeq (intOp halfLine (aKer k (-β))) s χ) :
    Tendsto (fun L => sigma k (-β) (-L) 0 0) atTop (𝓝 (s 0)) := by
  have hK := sqKer_half hk hβ
  have hm := Lp.memLp (χ 0)
  have h1 := qform_half_tendsto hK hm
  have h2 := integral_half_tendsto hm.integrable_sq
  have h3 : ∫ t, χ 0 t ^ 2 ∂halfLine = 1 := by
    rw [← norm_sq_eq_integral, he.orth.1, one_pow]
  have h4 : qform halfLine (aKer k (-β)) (χ 0) = s 0 := by
    rw [qform, ← inner_intOp hK, he.eig, real_inner_smul_left, he.inner_self, mul_one]
  rw [h3] at h2
  rw [h4] at h1
  have h5 := h1.div h2 one_ne_zero
  rw [div_one] at h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h5 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0, h2.eventually (lt_mem_nhds zero_lt_one)] with L hL h6
    simp only [Pi.div_apply]
    rw [div_le_iff₀ h6]
    exact qform_le hk (by linarith) _ (hm.mono_measure
      (Measure.restrict_mono (fun x hx => hx.2) le_rfl))
  · filter_upwards [eventually_gt_atTop 0] with L hL
    exact sigma_le_half hk hβ he hL 0

/-- The gap ratio `ρ_L(α) = σ_0(α) / σ_1(α)` on `[-L, 0]`. -/
noncomputable def gapRatio (k α L : ℝ) : ℝ := sigma k α (-L) 0 0 / sigma k α (-L) 0 1

/-- The gap ratio is larger than `1` at every length. -/
theorem one_lt_gapRatio (hk : 0 < k) (α : ℝ) {L : ℝ} (hL : 0 < L) : 1 < gapRatio k α L := by
  have hab : -L < 0 := by linarith
  rw [gapRatio, one_lt_div (sigma_pos hk hab α 1)]
  exact sigma_strictAnti hk hab α Nat.zero_lt_one

/-- **"The Measure Deformation Bridge", Proposition 4.7(i)**: `ρ_L(-α) = ρ_L(α)`. -/
theorem gapRatio_neg (hk : 0 < k) (α : ℝ) {L : ℝ} (hL : 0 < L) :
    gapRatio k (-α) L = gapRatio k α L := by
  rw [gapRatio, gapRatio, sigma_reflect' hk hL α 0, sigma_reflect' hk hL α 1,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- **"The Measure Deformation Bridge", Proposition 4.7(ii), first half**: `ρ_L(0) → 1`. -/
theorem gapRatio_zero_tendsto (hk : 0 < k) : Tendsto (gapRatio k 0) atTop (𝓝 1) := by
  have h0 := symb_pos hk 0
  have h1 := (sigma_tendsto_symb hk 0).div (sigma_tendsto_symb hk 1) h0.ne'
  rw [div_self h0.ne'] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hab : -L < 0 := by linarith
  simp only [Pi.div_apply]
  rw [gapRatio, sigma_zero_eq hk hab, sigma_zero_eq hk hab, sub_neg_eq_add, zero_add]

/-- **"The Measure Deformation Bridge", Proposition 4.7(ii), second half**: for `α ≠ 0` the limit
of `ρ_L(α)` as `L → ∞` exists and is larger than `1`. -/
theorem gapRatio_tendsto (hk : 0 < k) {α : ℝ} (hα : α ≠ 0) :
    ∃ ρ, 1 < ρ ∧ Tendsto (gapRatio k α) atTop (𝓝 ρ) := by
  wlog h : α < 0 generalizing α
  · have h1 : -α < 0 := by
      have := lt_of_le_of_ne (not_lt.1 h) hα.symm
      linarith
    obtain ⟨ρ, h2, h3⟩ := this h1.ne h1
    refine ⟨ρ, h2, h3.congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with L hL
    exact gapRatio_neg hk α hL
  obtain ⟨β, rfl⟩ : ∃ β, α = -β := ⟨-α, by ring⟩
  have hβ : 0 < β := by linarith
  obtain ⟨s, χ, he⟩ := exists_eigenSeq_half hk hβ
  have hK := sqKer_half hk hβ
  have h10 : s 1 < s 0 := sigma_one_lt_of_pos hK (aKer_symm k (-β))
    (Eventually.of_forall fun p => aKer_pos k (-β) p.1 p.2) he
  have h0 := sigma_zero_tendsto_half hk hβ he
  -- the second eigenvalue is monotone and bounded
  obtain ⟨l, hl1, hl2, hl3⟩ : ∃ l, 0 < l ∧ l ≤ s 1 ∧
      Tendsto (fun L => sigma k (-β) (-L) 0 1) atTop (𝓝 l) := by
    set g : ℝ → ℝ := fun L => sigma k (-β) (-(max L 1)) 0 1 with hg
    have hpos : ∀ L : ℝ, 0 < max L 1 := fun L => lt_max_of_lt_right one_pos
    have hmono : Monotone g := fun L L' h =>
      sigma_le_of_subset hk (by have := hpos L; linarith) (neg_le_neg (max_le_max_right 1 h)) le_rfl
        (-β) 1
    have hbd : BddAbove (Set.range g) := ⟨s 1, by
      rintro _ ⟨L, rfl⟩; exact sigma_le_half hk hβ he (hpos L) 1⟩
    have ht := tendsto_atTop_ciSup hmono hbd
    refine ⟨⨆ L, g L, (sigma_pos hk (by have := hpos 0; linarith) (-β) 1).trans_le
      (le_ciSup hbd 0), ciSup_le fun L => sigma_le_half hk hβ he (hpos L) 1, ht.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with L hL
    rw [hg]; simp only [max_eq_left hL]
  exact ⟨s 0 / l, (one_lt_div hl1).2 (hl2.trans_lt h10), h0.div hl3 hl1.ne'⟩

/-- The conclusion of Proposition 4.7: for every `α ≠ 0`, `ρ_L(α) > ρ_L(0)` once `L` is large. -/
theorem gapRatio_zero_lt (hk : 0 < k) {α : ℝ} (hα : α ≠ 0) :
    ∀ᶠ L in atTop, gapRatio k 0 L < gapRatio k α L := by
  obtain ⟨ρ, h1, h2⟩ := gapRatio_tendsto hk hα
  exact (gapRatio_zero_tendsto hk).eventually_lt h2 h1

end EichlerKernel
