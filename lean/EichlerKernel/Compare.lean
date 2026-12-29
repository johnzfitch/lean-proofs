/-
Comparison of eigenvalues of different operators by the min-max principle, at the level of
functions: if a linear map `V` carries continuous functions on one interval to functions on the
other and does not decrease the Rayleigh quotient, the eigenvalues are ordered.

Applications: `σ_n(T_α)` under translation and reflection of the interval; `σ_n(T_α)` increases
strictly with `α` on an interval in `(-∞, 0]` ("The Measure Deformation Bridge", Theorem 4.2(iii)),
and with the interval; `σ_0` decreases strictly with the weight `k`.
-/
import EichlerKernel.Kernel

namespace EichlerKernel

open MeasureTheory Filter Topology Function Finset
open scoped InnerProductSpace

/-! ### The general comparison -/

/-- The quadratic form `∬ K(t,s) f(s) f(t) ds dt`. -/
noncomputable def qform (μ : Measure ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t, (∫ s, K t s * f s ∂μ) * f t ∂μ

section

variable {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {a b : ℝ} {K M : ℝ → ℝ → ℝ} {σ σ' : ℕ → ℝ}
  {ψ : ℕ → Lp ℝ 2 μ} {ψ' : ℕ → Lp ℝ 2 ν}

lemma inner_intOp_toLp_self (hK : SqKer μ K) {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    ⟪intOp μ K (hf.toLp f), hf.toLp f⟫_ℝ = qform μ K f := inner_intOp_toLp hK hf hf

omit [SFinite μ] in
lemma qform_congr {f g : ℝ → ℝ} (h : f =ᵐ[μ] g) : qform μ K f = qform μ K g := by
  refine integral_congr_ae ?_
  filter_upwards [h] with t ht
  rw [ht, integral_congr_mul h]

/-- A combination of the continuous representatives of the first eigenfunctions. -/
noncomputable def ecomb (μ : Measure ℝ) (K : ℝ → ℝ → ℝ) (σ : ℕ → ℝ) (ψ : ℕ → Lp ℝ 2 μ) {n : ℕ}
    (x : Fin n → ℝ) (t : ℝ) : ℝ := ∑ i, x i * efun μ K (σ i) (ψ i) t

omit [SFinite μ] in
lemma continuous_ecomb (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K)) {n : ℕ}
    (x : Fin n → ℝ) : Continuous (ecomb μ K σ ψ x) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_efun hμ hK _ _)

omit [SFinite μ] in
/-- A sum in `Lp` is the sum of the functions almost everywhere. -/
lemma coeFn_sum_smul {n : ℕ} (x : Fin n → ℝ) (u : Fin n → Lp ℝ 2 μ) {w : Fin n → ℝ → ℝ}
    (hw : ∀ i, u i =ᵐ[μ] w i) :
    (∑ i, x i • u i : Lp ℝ 2 μ) =ᵐ[μ] fun s => ∑ i, x i * w i s := by
  have h3 : ∀ᵐ s ∂μ, ∀ i : Fin n, (x i • u i : Lp ℝ 2 μ) s = x i * w i s :=
    ae_all_iff.2 fun i => by
      filter_upwards [Lp.coeFn_smul (x i) (u i), hw i] with s h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  filter_upwards [h3, Lp.coeFn_finsetSum univ fun i : Fin n => x i • u i] with s h4 h5
  rw [h5, Finset.sum_apply]
  exact sum_congr rfl fun i _ => h4 i

lemma ecomb_ae (hK : SqKer μ K) (he : EigenSeq (intOp μ K) σ ψ) {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, x i • ψ i : Lp ℝ 2 μ) =ᵐ[μ] ecomb μ K σ ψ x :=
  coeFn_sum_smul x _ fun i => efun_ae hK (he.pos i).ne' (he.eig i)

lemma integral_ecomb_sq (hK : SqKer μ K) (he : EigenSeq (intOp μ K) σ ψ) {n : ℕ}
    (x : Fin n → ℝ) : ∫ s, ecomb μ K σ ψ x s ^ 2 ∂μ = ∑ i, x i ^ 2 := by
  rw [← he.norm_sum_sq x, norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ecomb_ae hK he x] with s hs
  rw [hs]

lemma qform_ecomb (hK : SqKer μ K) (he : EigenSeq (intOp μ K) σ ψ) {n : ℕ} (x : Fin n → ℝ) :
    qform μ K (ecomb μ K σ ψ x) = ∑ i : Fin n, σ i * x i ^ 2 := by
  rw [← he.inner_map_sum x, inner_intOp hK]
  exact qform_congr (ecomb_ae hK he x).symm

/-- **Comparison of eigenvalues.** Let `V` be linear. If for every continuous `f ≠ 0` with
`⟨K f, f⟩ ≥ σ_n ‖f‖²` the function `V f` is not zero and satisfies `⟨M (V f), V f⟩ ≥ d ‖V f‖²`,
then the `n`-th eigenvalue of `M` is at least `d`. -/
theorem le_sigma_of_map (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (he : EigenSeq (intOp μ K) σ ψ) (hM : SqKer ν M) (he' : EigenSeq (intOp ν M) σ' ψ')
    (V : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (hV : ∀ f, Continuous f → MemLp (V f) 2 ν) {n : ℕ} {d : ℝ}
    (h : ∀ f, Continuous f → 0 < ∫ s, f s ^ 2 ∂μ → σ n * ∫ s, f s ^ 2 ∂μ ≤ qform μ K f →
      0 < ∫ s, V f s ^ 2 ∂ν ∧ d * ∫ s, V f s ^ 2 ∂ν ≤ qform ν M (V f)) : d ≤ σ' n := by
  have hsq := hμ.sqKer hK
  have hcf : ∀ i, Continuous (efun μ K (σ i) (ψ i)) := fun i => continuous_efun hμ hK _ _
  refine he'.le_of_family (fun i : Fin (n + 1) => (hV _ (hcf i)).toLp _) fun x hx => ?_
  have hg := continuous_ecomb (σ := σ) (ψ := ψ) hμ hK x
  have e : (∑ i, x i • (hV _ (hcf i)).toLp _ : Lp ℝ 2 ν) =
      (hV _ hg).toLp (V (ecomb μ K σ ψ x)) := by
    refine Lp.ext ((coeFn_sum_smul x _ fun i => (hV _ (hcf i)).coeFn_toLp).trans ?_)
    refine EventuallyEq.trans (Eventually.of_forall fun s => ?_) (hV _ hg).coeFn_toLp.symm
    have h1 : ecomb μ K σ ψ x = ∑ i, x i • efun μ K (σ i) (ψ i) := by
      funext s; simp [ecomb]
    rw [h1, map_sum]
    simp
  have h0 : 0 < ∫ s, ecomb μ K σ ψ x s ^ 2 ∂μ := by
    rw [integral_ecomb_sq hsq he]
    refine lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) fun h1 => hx ?_
    rw [eq_comm, sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h1
    funext i
    exact pow_eq_zero_iff two_ne_zero |>.1 (h1 i (mem_univ i))
  obtain ⟨h2, h3⟩ := h _ hg h0 (by
    rw [integral_ecomb_sq hsq he, qform_ecomb hsq he, mul_sum]
    exact sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (he.anti (Nat.lt_succ_iff.1 i.2)) (sq_nonneg _))
  rw [e, norm_sq_toLp, inner_intOp_toLp_self hM]
  refine ⟨fun h4 => ?_, h3⟩
  have := norm_sq_toLp (hV _ hg)
  rw [h4, norm_zero, zero_pow two_ne_zero] at this
  exact h2.ne this

/-- The strict form of `le_sigma_of_map`. -/
theorem lt_sigma_of_map (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (he : EigenSeq (intOp μ K) σ ψ) (hM : SqKer ν M) (he' : EigenSeq (intOp ν M) σ' ψ')
    (V : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (hV : ∀ f, Continuous f → MemLp (V f) 2 ν) {n : ℕ} {d : ℝ}
    (h : ∀ f, Continuous f → 0 < ∫ s, f s ^ 2 ∂μ → σ n * ∫ s, f s ^ 2 ∂μ ≤ qform μ K f →
      0 < ∫ s, V f s ^ 2 ∂ν ∧ d * ∫ s, V f s ^ 2 ∂ν < qform ν M (V f)) : d < σ' n := by
  have hsq := hμ.sqKer hK
  have hcf : ∀ i, Continuous (efun μ K (σ i) (ψ i)) := fun i => continuous_efun hμ hK _ _
  refine he'.lt_of_family (fun i : Fin (n + 1) => (hV _ (hcf i)).toLp _) fun x hx => ?_
  have hg := continuous_ecomb (σ := σ) (ψ := ψ) hμ hK x
  have e : (∑ i, x i • (hV _ (hcf i)).toLp _ : Lp ℝ 2 ν) =
      (hV _ hg).toLp (V (ecomb μ K σ ψ x)) := by
    refine Lp.ext ((coeFn_sum_smul x _ fun i => (hV _ (hcf i)).coeFn_toLp).trans ?_)
    refine EventuallyEq.trans (Eventually.of_forall fun s => ?_) (hV _ hg).coeFn_toLp.symm
    have h1 : ecomb μ K σ ψ x = ∑ i, x i • efun μ K (σ i) (ψ i) := by
      funext s; simp [ecomb]
    rw [h1, map_sum]
    simp
  have h0 : 0 < ∫ s, ecomb μ K σ ψ x s ^ 2 ∂μ := by
    rw [integral_ecomb_sq hsq he]
    refine lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) fun h1 => hx ?_
    rw [eq_comm, sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h1
    funext i
    exact pow_eq_zero_iff two_ne_zero |>.1 (h1 i (mem_univ i))
  obtain ⟨h2, h3⟩ := h _ hg h0 (by
    rw [integral_ecomb_sq hsq he, qform_ecomb hsq he, mul_sum]
    exact sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (he.anti (Nat.lt_succ_iff.1 i.2)) (sq_nonneg _))
  rw [e, norm_sq_toLp, inner_intOp_toLp_self hM]
  exact h3

end

/-! ### Linear maps on functions -/

/-- Multiplication by a function, as a linear map. -/
def mulMap (w : ℝ → ℝ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun f t := w t * f t
  map_add' f g := by funext t; simp only [Pi.add_apply]; ring
  map_smul' c f := by funext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] lemma mulMap_apply (w f : ℝ → ℝ) (t : ℝ) : mulMap w f t = w t * f t := rfl

/-- Composition with a function, as a linear map. -/
def compMap (φ : ℝ → ℝ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun f t := f (φ t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma compMap_apply (φ f : ℝ → ℝ) (t : ℝ) : compMap φ f t = f (φ t) := rfl

/-- Extension by zero from a set, as a linear map. -/
noncomputable def indMap (S : Set ℝ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun f := S.indicator f
  map_add' f g := Set.indicator_add' S f g
  map_smul' c f := Set.indicator_const_smul S c f

@[simp] lemma indMap_apply (S : Set ℝ) (f : ℝ → ℝ) : indMap S f = S.indicator f := rfl

/-! ### Dependence on `α` -/

variable {k α β a b : ℝ}

/-- **`σ_n(T_α)` is strictly increasing in `α`** on an interval in `(-∞, 0]`: Theorem 4.2(iii) of
"The Measure Deformation Bridge", where `b = 0`. -/
theorem sigma_lt_sigma_of_alpha (hk : 0 < k) (hab : a < b) (hb : b ≤ 0) (h : α < β) (n : ℕ) :
    sigma k α a b n < sigma k β a b n := by
  have hμ := intervalMeasure_volume hab
  set w : ℝ → ℝ := fun t => Real.exp ((β - α) * t / 2) with hw
  have hwc : Continuous w := by fun_prop
  refine lt_sigma_of_map hμ (continuous_aKer k α) (eigenSeq_sigma hk hab α) (sqKer_aKer k β a b)
    (eigenSeq_sigma hk hab β) (mulMap w) (fun f hf => hμ.memLp (hwc.mul hf)) fun f hf h0 h1 => ?_
  have hq : qform (lebI a b) (aKer k β) (mulMap w f) = qform (lebI a b) (aKer k α) f := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [mulMap_apply]
    rw [← mul_assoc, ← integral_mul_const, ]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [aKer, hw]
    have e1 : ∀ x, Real.exp (-α * x / 2) =
        Real.exp (-β * x / 2) * Real.exp ((β - α) * x / 2) := fun x => by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1 t, e1 s]; ring
  have hint : ∀ g : ℝ → ℝ, Continuous g → Integrable g (lebI a b) := fun g hg => hμ.integrable hg
  have hne : ∃ t ∈ Set.Ioo a b, f t ≠ 0 := by
    by_contra! hcon
    have h2 : ∫ s, f s ^ 2 ∂(lebI a b) = 0 := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
      rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0) fun s hs => by
        simp [hcon s hs]]
      simp
    exact h0.ne' h2
  obtain ⟨t, ht, hft⟩ := hne
  have hlt : ∫ s, mulMap w f s ^ 2 ∂(lebI a b) < ∫ s, f s ^ 2 ∂(lebI a b) := by
    have hi1 : Integrable (fun s => f s ^ 2) (lebI a b) := hint _ (hf.pow 2)
    have hi2 : Integrable (fun s => mulMap w f s ^ 2) (lebI a b) := hint _ ((hwc.mul hf).pow 2)
    rw [← sub_pos, ← integral_sub hi1 hi2]
    have hle : ∀ s ≤ 0, w s ≤ 1 := fun s hs =>
      Real.exp_le_one_iff.2 (by have := mul_nonneg (sub_pos.2 h).le (neg_nonneg.2 hs); linarith)
    refine hμ.integral_pos (((hf.pow 2).sub ((hwc.mul hf).pow 2)).continuousOn)
      (hint _ ((hf.pow 2).sub ((hwc.mul hf).pow 2))) ?_ (Set.Ioo_subset_Icc_self ht) ?_
    · filter_upwards [hμ.ae_mem] with s hs
      have h2 := hle s (hs.2.trans hb)
      have h3 : 0 < w s := Real.exp_pos _
      have h4 : f s ^ 2 - (w s * f s) ^ 2 = (1 - w s) * (1 + w s) * f s ^ 2 := by ring
      change 0 ≤ f s ^ 2 - (w s * f s) ^ 2
      rw [h4]
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    · have h2 : w t < 1 := Real.exp_lt_one_iff.2 (by
        have := mul_pos (sub_pos.2 h) (neg_pos.2 (ht.2.trans_le hb)); linarith)
      have h3 : 0 < w t := Real.exp_pos _
      have h4 : f t ^ 2 - (w t * f t) ^ 2 = (1 - w t) * (1 + w t) * f t ^ 2 := by ring
      change f t ^ 2 - (w t * f t) ^ 2 ≠ 0
      rw [h4]
      exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (pow_ne_zero 2 hft)
  refine ⟨?_, ?_⟩
  · refine hμ.integral_pos (t := t) ((hwc.mul hf).pow 2).continuousOn
      (hint _ ((hwc.mul hf).pow 2)) (Eventually.of_forall fun s => sq_nonneg _)
      (Set.Ioo_subset_Icc_self ht) (pow_ne_zero 2 (mul_ne_zero (Real.exp_pos _).ne' hft))
  · rw [hq]
    exact (mul_lt_mul_of_pos_left hlt (sigma_pos hk hab α n)).trans_le h1

/-! ### Translation and reflection -/

lemma integral_lebI (h : a ≤ b) (f : ℝ → ℝ) : ∫ t, f t ∂(lebI a b) = ∫ t in a..b, f t :=
  (intervalIntegral.integral_of_le h).symm

lemma sigma_translate_le (hk : 0 < k) (hab : a < b) (α c : ℝ) (n : ℕ) :
    Real.exp (-α * c) * sigma k α a b n ≤ sigma k α (a + c) (b + c) n := by
  have hab' : a + c < b + c := by linarith
  have hμ := intervalMeasure_volume hab
  have hμ' := intervalMeasure_volume hab'
  refine le_sigma_of_map hμ (continuous_aKer k α) (eigenSeq_sigma hk hab α)
    (sqKer_aKer k α (a + c) (b + c)) (eigenSeq_sigma hk hab' α) (compMap fun t => t - c)
    (fun f hf => hμ'.memLp (hf.comp (by fun_prop))) fun f hf h0 h1 => ?_
  have hsub : ∀ g : ℝ → ℝ, ∫ t, g t ∂(lebI (a + c) (b + c)) = ∫ t, g (t + c) ∂(lebI a b) := by
    intro g
    rw [integral_lebI hab'.le, integral_lebI hab.le, intervalIntegral.integral_comp_add_right]
  have h2 : ∫ s, compMap (fun t => t - c) f s ^ 2 ∂(lebI (a + c) (b + c)) =
      ∫ s, f s ^ 2 ∂(lebI a b) := by
    rw [hsub]; simp
  have h3 : qform (lebI (a + c) (b + c)) (aKer k α) (compMap (fun t => t - c) f) =
      Real.exp (-α * c) * qform (lebI a b) (aKer k α) f := by
    rw [qform, qform, hsub, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [compMap_apply, add_sub_cancel_right]
    rw [hsub, ← mul_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [add_sub_cancel_right]
    have e1 : ∀ x, Real.exp (-α * (x + c) / 2) =
        Real.exp (-α * x / 2) * Real.exp (-α * c / 2) := fun x => by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-α * c) = Real.exp (-α * c / 2) * Real.exp (-α * c / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [aKer, ptKer_add, e1, e1, e2, aKer]; ring
  rw [h2, h3, mul_assoc]
  exact ⟨h0, mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le⟩

/-- **Translation**: `σ_n(T_α)` on `[a+c, b+c]` is `e^{-αc} σ_n(T_α)` on `[a, b]`. -/
theorem sigma_translate (hk : 0 < k) (hab : a < b) (α c : ℝ) (n : ℕ) :
    sigma k α (a + c) (b + c) n = Real.exp (-α * c) * sigma k α a b n := by
  refine le_antisymm ?_ (sigma_translate_le hk hab α c n)
  have h := sigma_translate_le hk (show a + c < b + c by linarith) α (-c) n
  rw [add_neg_cancel_right, add_neg_cancel_right] at h
  have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos (-α * c)).le
  rwa [← mul_assoc, ← Real.exp_add, show -α * c + -α * -c = 0 by ring, Real.exp_zero,
    one_mul] at h2

/-- For `T_PT` only the length of the interval matters. -/
theorem sigma_zero_eq (hk : 0 < k) (hab : a < b) (n : ℕ) :
    sigma k 0 a b n = sigma k 0 0 (b - a) n := by
  have h := sigma_translate hk hab 0 (-a) n
  rw [add_neg_cancel, neg_zero, zero_mul, Real.exp_zero, one_mul] at h
  rw [← h, sub_eq_add_neg]

lemma sigma_reflect_le (hk : 0 < k) (hab : a < b) (α : ℝ) (n : ℕ) :
    Real.exp (α * (a + b)) * sigma k α a b n ≤ sigma k (-α) a b n := by
  have hμ := intervalMeasure_volume hab
  refine le_sigma_of_map hμ (continuous_aKer k α) (eigenSeq_sigma hk hab α)
    (sqKer_aKer k (-α) a b) (eigenSeq_sigma hk hab (-α)) (compMap fun t => a + b - t)
    (fun f hf => hμ.memLp (hf.comp (by fun_prop))) fun f hf h0 h1 => ?_
  have hsub : ∀ g : ℝ → ℝ, ∫ t, g t ∂(lebI a b) = ∫ t, g (a + b - t) ∂(lebI a b) := by
    intro g
    rw [integral_lebI hab.le, integral_lebI hab.le, intervalIntegral.integral_comp_sub_left]
    simp
  have h2 : ∫ s, compMap (fun t => a + b - t) f s ^ 2 ∂(lebI a b) =
      ∫ s, f s ^ 2 ∂(lebI a b) := by
    rw [hsub]; simp
  have h3 : qform (lebI a b) (aKer k (-α)) (compMap (fun t => a + b - t) f) =
      Real.exp (α * (a + b)) * qform (lebI a b) (aKer k α) f := by
    rw [qform, qform, hsub, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [compMap_apply, sub_sub_cancel]
    rw [hsub, ← mul_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [sub_sub_cancel]
    have e1 : ∀ x, Real.exp (- -α * (a + b - x) / 2) =
        Real.exp (-α * x / 2) * Real.exp (α * (a + b) / 2) := fun x => by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (α * (a + b)) = Real.exp (α * (a + b) / 2) * Real.exp (α * (a + b) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : ptKer k (a + b - t) (a + b - s) = ptKer k t s := by
      rw [ptKer_symm, ptKer, ptKer]; congr 4; ring
    rw [aKer, e3, e1, e1, e2, aKer]; ring
  rw [h2, h3, mul_assoc]
  exact ⟨h0, mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le⟩

/-- **Reflection** (Proposition 4.6 of "The Measure Deformation Bridge"), on any interval:
`σ_n(T_{-α}) = e^{α(a+b)} σ_n(T_α)`. -/
theorem sigma_reflect (hk : 0 < k) (hab : a < b) (α : ℝ) (n : ℕ) :
    sigma k (-α) a b n = Real.exp (α * (a + b)) * sigma k α a b n := by
  refine le_antisymm ?_ (sigma_reflect_le hk hab α n)
  have h := sigma_reflect_le hk hab (-α) n
  rw [neg_neg] at h
  have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos (α * (a + b))).le
  rwa [← mul_assoc, ← Real.exp_add, show α * (a + b) + -α * (a + b) = 0 by ring, Real.exp_zero,
    one_mul] at h2

/-- Reflection as printed: `σ_n(T_α) = e^{αL} σ_n(T_{-α})` on `[-L, 0]`. -/
theorem sigma_reflect' (hk : 0 < k) {L : ℝ} (hL : 0 < L) (α : ℝ) (n : ℕ) :
    sigma k α (-L) 0 n = Real.exp (α * L) * sigma k (-α) (-L) 0 n := by
  have h := sigma_reflect hk (show -L < 0 by linarith) (-α) n
  rw [neg_neg] at h
  rw [h]; congr 2; ring

/-! ### Dependence on the interval -/

lemma indicator_sq (S : Set ℝ) (f : ℝ → ℝ) (s : ℝ) :
    S.indicator f s ^ 2 = S.indicator (fun s => f s ^ 2) s := by
  by_cases h : s ∈ S <;> simp [h]

lemma mul_indicator (S : Set ℝ) (f g : ℝ → ℝ) (s : ℝ) :
    g s * S.indicator f s = S.indicator (fun s => g s * f s) s := by
  by_cases h : s ∈ S <;> simp [h]

/-- The form of a function extended by zero. -/
lemma qform_indicator {S S' : Set ℝ} (hS : MeasurableSet S) (h : S ⊆ S') (K : ℝ → ℝ → ℝ)
    (f : ℝ → ℝ) : qform (volume.restrict S') K (S.indicator f) = qform (volume.restrict S) K f := by
  have h1 : ∀ g : ℝ → ℝ, ∫ s, g s * S.indicator f s ∂(volume.restrict S') =
      ∫ s, g s * f s ∂(volume.restrict S) := by
    intro g
    simp_rw [mul_indicator S f g]
    rw [integral_indicator hS, Measure.restrict_restrict hS, Set.inter_eq_self_of_subset_left h]
  rw [qform, qform, h1]
  simp_rw [h1]

lemma integral_indicator_sq {S S' : Set ℝ} (hS : MeasurableSet S) (h : S ⊆ S') (f : ℝ → ℝ) :
    ∫ s, S.indicator f s ^ 2 ∂(volume.restrict S') = ∫ s, f s ^ 2 ∂(volume.restrict S) := by
  simp_rw [indicator_sq]
  rw [integral_indicator hS, Measure.restrict_restrict hS, Set.inter_eq_self_of_subset_left h]

lemma memLp_indMap {S S' : Set ℝ} (hS : MeasurableSet S) (h : S ⊆ S') {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict S)) : MemLp (indMap S f) 2 (volume.restrict S') := by
  rw [indMap_apply, memLp_indicator_iff_restrict hS.nullMeasurableSet, Measure.restrict_restrict hS,
    Set.inter_eq_self_of_subset_left h]
  exact hf

/-- The eigenvalues do not decrease if the interval grows. -/
theorem sigma_le_of_subset (hk : 0 < k) {a' b' : ℝ} (hab : a < b) (ha : a' ≤ a) (hb : b ≤ b')
    (α : ℝ) (n : ℕ) : sigma k α a b n ≤ sigma k α a' b' n := by
  have hab' : a' < b' := by linarith
  have hμ := intervalMeasure_volume hab
  have hsub : Set.Ioc a b ⊆ Set.Ioc a' b' := Set.Ioc_subset_Ioc ha hb
  refine le_sigma_of_map hμ (continuous_aKer k α) (eigenSeq_sigma hk hab α)
    (sqKer_aKer k α a' b') (eigenSeq_sigma hk hab' α) (indMap (Set.Ioc a b))
    (fun f hf => memLp_indMap measurableSet_Ioc hsub (hμ.memLp hf)) fun f _ h0 h1 => ?_
  simp only [indMap_apply]
  rw [integral_indicator_sq measurableSet_Ioc hsub, qform_indicator measurableSet_Ioc hsub]
  exact ⟨h0, h1⟩

/-- **The eigenvalues increase strictly with the interval.** An eigenfunction of the larger
interval cannot vanish on a subinterval, because it has finitely many zeros. -/
theorem sigma_lt_of_subset (hk : 0 < k) {a' b' : ℝ} (hab : a < b) (ha : a' ≤ a) (hb : b ≤ b')
    (hne : b - a < b' - a') (α : ℝ) (n : ℕ) : sigma k α a b n < sigma k α a' b' n := by
  have hab' : a' < b' := by linarith
  have hμ := intervalMeasure_volume hab
  have hμ' := intervalMeasure_volume hab'
  have hsub : Set.Ioc a b ⊆ Set.Ioc a' b' := Set.Ioc_subset_Ioc ha hb
  have he := eigenSeq_sigma hk hab α
  have he' := eigenSeq_sigma hk hab' α
  have hsq := sqKer_aKer k α a b
  have hf := continuous_psiFun (k := k) (α := α) hab
  have hm : ∀ i, MemLp (indMap (Set.Ioc a b) (psiFun k α a b i)) 2 (lebI a' b') := fun i =>
    memLp_indMap measurableSet_Ioc hsub (hμ.memLp (hf i))
  refine he'.lt_of_family_of_ne (Top_isSymmetric k α a' b')
    (sigma_strictAnti hk hab' α (Nat.lt_succ_self n)) (fun i : Fin (n + 1) => (hm i).toLp _)
    (fun x hx => ?_) fun x hx r hr => ?_
  all_goals
    set g := ecomb (lebI a b) (aKer k α) (sigma k α a b) (psi k α a b) x with hgdef
    have hg : Continuous g := continuous_ecomb hμ (continuous_aKer k α) x
    have hgm := memLp_indMap measurableSet_Ioc hsub (hμ.memLp hg)
    have e : (∑ i, x i • (hm i).toLp _ : Lp ℝ 2 (lebI a' b')) =
        hgm.toLp (indMap (Set.Ioc a b) g) := by
      refine Lp.ext ((coeFn_sum_smul x _ fun i => (hm i).coeFn_toLp).trans ?_)
      refine EventuallyEq.trans (Eventually.of_forall fun s => ?_) hgm.coeFn_toLp.symm
      have h1 : g = ∑ i, x i • psiFun k α a b i := by
        funext s; simp [hgdef, ecomb, psiFun]
      rw [h1, map_sum]
      simp
  · rw [e, norm_sq_toLp]
    simp only [indMap_apply]
    rw [integral_indicator_sq measurableSet_Ioc hsub]
    have h1 : qform (lebI a' b') (aKer k α) (indMap (Set.Ioc a b) g) = _ :=
      (qform_indicator measurableSet_Ioc hsub _ _).trans (qform_ecomb hsq he x)
    refine le_of_le_of_eq ?_ ((inner_intOp_toLp_self (sqKer_aKer k α a' b') hgm).trans h1).symm
    rw [integral_ecomb_sq hsq he, mul_sum]
    exact sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (he.anti (Nat.lt_succ_iff.1 i.2)) (sq_nonneg _)
  · rw [e] at hr
    have h0 : 0 < ∫ s, g s ^ 2 ∂(lebI a b) := by
      rw [integral_ecomb_sq hsq he]
      refine lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) fun h1 => hx ?_
      rw [eq_comm, sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h1
      funext i
      exact pow_eq_zero_iff two_ne_zero |>.1 (h1 i (mem_univ i))
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hr
      have h1 := norm_sq_toLp hgm
      rw [hr, norm_zero, zero_pow two_ne_zero, indMap_apply,
        integral_indicator_sq measurableSet_Ioc hsub] at h1
      exact h0.ne h1
    -- the eigenfunction vanishes almost everywhere outside `(a, b]`
    have h1 : ∀ᵐ s ∂(lebI a' b'), s ∉ Set.Ioc a b → psiFun k α a' b' n s = 0 := by
      have h2 := hgm.coeFn_toLp
      rw [hr] at h2
      filter_upwards [h2, Lp.coeFn_smul r (psi k α a' b' n), psi_ae hk hab' n] with s h3 h4 h5 h6
      rw [h4, Pi.smul_apply, smul_eq_mul, h5, indMap_apply, Set.indicator_of_notMem h6] at h3
      exact (mul_eq_zero.1 h3).resolve_left hr0
    obtain ⟨c, d, hc, hcd, hd, hdis⟩ : ∃ c d, a' ≤ c ∧ c < d ∧ d ≤ b' ∧
        ∀ s ∈ Set.Ioo c d, s ∉ Set.Ioc a b := by
      rcases ha.lt_or_eq with h | h
      · exact ⟨a', a, le_rfl, h, by linarith, fun s hs h2 => by linarith [hs.2, h2.1]⟩
      · exact ⟨b, b', by linarith, by linarith, le_rfl, fun s hs h2 => by linarith [hs.1, h2.2]⟩
    have hfin : {t ∈ Set.Icc a' b' | psiFun k α a' b' n t = 0}.Finite := by
      obtain ⟨S', s', -, h2, -, h3⟩ := psiFun_hasNodes hk hab' α n
      refine S'.finite_toSet.subset fun t ht => ?_
      by_contra hn
      have := h3 t ht.1 hn
      rw [ht.2, mul_zero] at this
      exact lt_irrefl _ this
    refine hμ'.pos c d hc hcd hd ?_
    refine measure_mono_null (fun s hs => ?_) (measure_union_null h1
      (hfin.measure_zero (lebI a' b')))
    by_cases h2 : psiFun k α a' b' n s = 0
    · exact Or.inr ⟨⟨hc.trans hs.1.le, hs.2.le.trans hd⟩, h2⟩
    · exact Or.inl fun h3 => h2 (h3 (hdis s hs))

/-- **`σ_n` of `T_PT` is strictly increasing in the length of the history.** -/
theorem sigma_lt_of_length (hk : 0 < k) {a' b' : ℝ} (hab : a < b) (h : b - a < b' - a') (n : ℕ) :
    sigma k 0 a b n < sigma k 0 a' b' n := by
  rw [sigma_zero_eq hk hab, sigma_zero_eq hk (show a' < b' by linarith)]
  exact sigma_lt_of_subset hk (by linarith) le_rfl h.le (by linarith) 0 n

/-! ### Dependence on `k` -/

lemma ptKer_lt {k k' : ℝ} (h : k < k') (t s : ℝ) : ptKer k' t s < ptKer k t s :=
  Real.rpow_lt_rpow_of_exponent_lt (by linarith [Real.one_le_cosh ((t - s) / 2)]) (by linarith)

/-- **The top eigenvalue is strictly decreasing in the weight `k`** ("Scoped Spectral Memory",
Proposition 5.1), at a fixed interval and for every `α`. -/
theorem sigma_zero_lt_of_weight {k k' : ℝ} (hk : 0 < k) (h : k < k') (hab : a < b) (α : ℝ) :
    sigma k' α a b 0 < sigma k α a b 0 := by
  have hk' : 0 < k' := hk.trans h
  have hμ := intervalMeasure_volume hab
  set f := psiFun k' α a b 0 with hf
  have hfc : Continuous f := continuous_psiFun hab 0
  have hfm := hμ.memLp hfc
  have h1 : ∫ s, f s ^ 2 ∂(lebI a b) = 1 := by
    have := psiFun_orthonormal (α := α) hk' hab 0 0
    simpa [sq] using this
  have h2 : qform (lebI a b) (aKer k' α) f = sigma k' α a b 0 := by
    rw [qform]
    simp_rw [hf, psiFun_eq hk' hab 0]
    have : ∀ t, sigma k' α a b 0 * psiFun k' α a b 0 t * psiFun k' α a b 0 t =
        sigma k' α a b 0 * f t ^ 2 := fun t => by rw [hf]; ring
    simp_rw [this]
    rw [integral_const_mul, h1, mul_one]
  have h3 : qform (lebI a b) (aKer k α) f ≤ sigma k α a b 0 := by
    have := (eigenSeq_sigma hk hab α).inner_le (n := 0) (u := hfm.toLp f)
      (fun i hi => absurd hi (Nat.not_lt_zero _))
    rwa [norm_sq_toLp, h1, mul_one, Top, inner_intOp_toLp_self (sqKer_aKer k α a b)] at this
  refine lt_of_lt_of_le ?_ h3
  rw [← h2, ← sub_pos]
  -- the difference is the form of a positive kernel at a function of constant sign
  have hc1 : ∀ q : ℝ, Continuous fun t => (∫ s, aKer q α t s * f s ∂(lebI a b)) * f t := fun q =>
    (hμ.continuous_integral (continuous_aKer q α) (hμ.integrable hfc)).mul hfc
  rw [qform, qform, ← integral_sub (hμ.integrable (hc1 k)) (hμ.integrable (hc1 k'))]
  have hker : ∀ t s, 0 < aKer k α t s - aKer k' α t s := by
    intro t s
    have e : aKer k α t s - aKer k' α t s = Real.exp (-α * t / 2) * (ptKer k t s - ptKer k' t s) *
        Real.exp (-α * s / 2) := by rw [aKer, aKer]; ring
    rw [e]
    exact mul_pos (mul_pos (Real.exp_pos _) (sub_pos.2 (ptKer_lt h t s))) (Real.exp_pos _)
  have hff : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, 0 < f s * f t := by
    intro t ht s hs
    rcases psiFun_zero_sign hk' hab α with h4 | h4
    · exact mul_pos (h4 s hs) (h4 t ht)
    · exact mul_pos_of_neg_of_neg (h4 s hs) (h4 t ht)
  have hin : ∀ t ∈ Set.Icc a b, 0 < (∫ s, aKer k α t s * f s ∂(lebI a b)) * f t -
      (∫ s, aKer k' α t s * f s ∂(lebI a b)) * f t := by
    intro t ht
    have hcts : ∀ q : ℝ, Continuous fun s => aKer q α t s * f s := fun q =>
      (continuous_right (continuous_aKer q α) t).mul hfc
    rw [← sub_mul, ← integral_sub (hμ.integrable (hcts k)) (hμ.integrable (hcts k')),
      ← integral_mul_const]
    have hpos : ∀ s ∈ Set.Icc a b, 0 < (aKer k α t s * f s - aKer k' α t s * f s) * f t := by
      intro s hs
      have := mul_pos (hker t s) (hff t ht s hs)
      calc 0 < _ := this
        _ = _ := by ring
    exact hμ.integral_pos ((((hcts k).sub (hcts k')).mul continuous_const).continuousOn)
      (hμ.integrable (((hcts k).sub (hcts k')).mul continuous_const))
      (hμ.ae_mem.mono fun s hs => (hpos s hs).le) (Set.left_mem_Icc.2 hab.le)
      (hpos a (Set.left_mem_Icc.2 hab.le)).ne'
  exact hμ.integral_pos ((hc1 k).sub (hc1 k')).continuousOn
    (hμ.integrable ((hc1 k).sub (hc1 k'))) (hμ.ae_mem.mono fun s hs => (hin s hs).le)
    (Set.left_mem_Icc.2 hab.le) (hin a (Set.left_mem_Icc.2 hab.le)).ne'

end EichlerKernel
