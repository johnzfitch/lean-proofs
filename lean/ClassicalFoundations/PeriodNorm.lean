/-
"Classical Foundations", equation (9), Propositions 4.7 and 4.15, Theorem 8.2 and equation (30).

The first paper measures the defect of a mock modular form on the recency interval. Here the norm is
the integral over the standard fundamental domain, equation (9). The equality of the two norms in
Propositions 4.7 and 4.15 follows from the pointwise identity `f|_k γ_m - f = Φ_m`. This file also
proves that the norm of `Φ_m` is finite, which the paper uses without saying so: the kernel gives
`|Φ_m(τ)| ≤ C (Im τ)^{-a}` for some `a > (k-1)/2`, and `y^{k-2-2a}` is integrable at `∞`.
-/
import ClassicalFoundations.Extension
import ContextShadow.CocycleModule
import ContextShadow.HarmonicMaass
import Mathlib.MeasureTheory.Integral.Prod

namespace ClassicalFoundations

open Complex MeasureTheory Set Filter Topology ComplexConjugate MatrixGroups ContextShadow
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {k : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {f g : ℂ → ℂ}

/-! ### The decay of the period functions -/

/-- Convergence of `∫_0^∞ |g(-a + is)| (s+1)^{-q} ds` for `q = k`, from the convergence of the
period integral at `τ = i`. -/
lemma integrableOn_shadow_ray (hk : 0 ≤ k) (hg : ContinuousOn g upperHalfPlaneSet) (a : ℝ)
    (hint : IntegrableOn (fun s : ℝ => form k g I ((a : ℂ) + s * I)) (Ioi 0)) :
    IntegrableOn (fun s : ℝ => ‖g (-conj ((a : ℂ) + s * I))‖ * (s + 1) ^ (-k)) (Ioi 0) := by
  set B : ℝ := 1 + ‖(a : ℂ)‖ with hB
  have hB1 : 1 ≤ B := by rw [hB]; linarith [norm_nonneg (a : ℂ)]
  have hmeas : AEStronglyMeasurable (fun s : ℝ => ‖g (-conj ((a : ℂ) + s * I))‖ * (s + 1) ^ (-k))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Ioi
    have hs : 0 < s := hs
    have h2 : -conj ((a : ℂ) + s * I) ∈ upperHalfPlaneSet := by simp [hs]
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ ?_)
    · exact continuous_norm.continuousAt.comp (ContinuousAt.comp
        (f := fun s : ℝ => -conj ((a : ℂ) + s * I))
        (hg.continuousAt (isOpen_upperHalfPlaneSet.mem_nhds h2)) (by fun_prop))
    · exact ContinuousAt.rpow_const (f := fun s : ℝ => s + 1) (by fun_prop)
        (Or.inl (by linarith : (0 : ℝ) < s + 1).ne')
  refine Integrable.mono' (hint.norm.const_mul (B ^ k)) hmeas ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs => ?_)
  have hs : 0 < s := hs
  have e1 : ‖((a : ℂ) + s * I + I : ℂ)‖ ≤ B * (s + 1) := by
    have : ‖((a : ℂ) + s * I + I : ℂ)‖ ≤ ‖(a : ℂ)‖ + (s + 1) := by
      refine (norm_add_le _ _).trans ?_
      have h2 : ‖(s : ℂ) * I‖ = s := by simp [abs_of_pos hs]
      have h3 := norm_add_le (a : ℂ) (s * I)
      rw [h2] at h3
      rw [norm_I]; linarith
    nlinarith [norm_nonneg (a : ℂ)]
  have e2 : 0 < ‖((a : ℂ) + s * I + I : ℂ)‖ := by
    refine norm_pos_iff.2 fun h => ?_
    have := congrArg im h
    simp at this
    linarith
  have e3 : (B * (s + 1)) ^ (-k) ≤ ‖((a : ℂ) + s * I + I : ℂ)‖ ^ (-k) :=
    Real.rpow_le_rpow_of_nonpos e2 e1 (by linarith)
  rw [Real.mul_rpow (by linarith) (by linarith), Real.rpow_neg (by linarith),
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)] at e3
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith) _)), form,
    norm_mul, RCLike.norm_conj, ← ofReal_neg, norm_cpow_real, mul_left_comm]
  exact mul_le_mul_of_nonneg_left e3 (norm_nonneg _)

/-- **The decay of the period functions.** Let `g` be a modular form of weight `2-k`, `k > 0`, and a
cusp form or `k > 1`. For every `γ ∈ Γ` there are `a > (k-1)/2` and `C` such that the period
integral of `g` is at most `C (Im τ)^{-a}` for `Im τ ≥ 1/2`. -/
theorem cocycle_decay [Γ.FiniteIndex] (hk : 0 < k)
    (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) :
    ∃ a C : ℝ, (k - 1) / 2 < a ∧ 0 ≤ C ∧
      ∀ τ : ℂ, 1 / 2 ≤ τ.im → ‖cocycle k g γ τ‖ ≤ C * τ.im ^ (-a) := by
  by_cases hc0 : γ 1 0 = 0
  · exact ⟨k, 0, by linarith, le_rfl, fun τ _ => by simp [cocycle, hc0]⟩
  set d : ℝ := (γ 1 1 / γ 1 0 : ℝ) with hd
  obtain ⟨l1, l2⟩ := h.shadowLaw hγ
  have hs := h.shadowDecay hc
  have hint : IntegrableOn (fun s : ℝ => form k g I ((d : ℂ) + s * I)) (Ioi 0) :=
    integrableOn_form_cusp hs hs l1 l2 hc0 (by simp)
  set G : ℝ → ℝ := fun s => ‖g (-conj ((d : ℂ) + s * I))‖ with hG
  have hG0 : ∀ s, 0 ≤ G s := fun s => norm_nonneg _
  have h1 : IntegrableOn (fun s => G s * (s + 1) ^ (-k)) (Ioi 0) :=
    integrableOn_shadow_ray hk.le h.holo.continuousOn d hint
  have him : ∀ s : ℝ, (-conj ((d : ℂ) + s * I)).im = s := fun s => by simp
  have hGm : ∀ p : ℝ, AEStronglyMeasurable (fun s => G s * (s + 1) ^ (-p))
      (volume.restrict (Ioi 0)) := fun p => by
    refine ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Ioi
    have hs : 0 < s := hs
    have h2 : -conj ((d : ℂ) + s * I) ∈ upperHalfPlaneSet := by rw [mem_uhp, him]; exact hs
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ ?_)
    · exact continuous_norm.continuousAt.comp (ContinuousAt.comp
        (f := fun s : ℝ => -conj ((d : ℂ) + s * I))
        (h.holo.continuousOn.continuousAt (isOpen_upperHalfPlaneSet.mem_nhds h2)) (by fun_prop))
    · exact ContinuousAt.rpow_const (f := fun s : ℝ => s + 1) (by fun_prop)
        (Or.inl (by linarith : (0 : ℝ) < s + 1).ne')
  -- the exponent
  obtain ⟨a, ha0, hak, ha1, hq⟩ : ∃ a : ℝ, 0 ≤ a ∧ a ≤ k ∧ (k - 1) / 2 < a ∧
      IntegrableOn (fun s => G s * (s + 1) ^ (-(k - a))) (Ici 1) := by
    have hm : ∀ p : ℝ, AEStronglyMeasurable (fun s => G s * (s + 1) ^ (-p))
        (volume.restrict (Ici 1)) := fun p =>
      (hGm p).mono_measure (Measure.restrict_mono (Ici_subset_Ioi.2 one_pos) le_rfl)
    rcases hc with hc | hk1
    · refine ⟨k, hk.le, le_rfl, by linarith, ?_⟩
      obtain ⟨C, c, hC, hc', hb⟩ := hc.exp_decay 1 one_pos
      simp only [atCusp_one] at hb
      have h3 : IntegrableOn (fun s : ℝ => C * Real.exp (-c * s)) (Ici 1) :=
        ((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2
          (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc') 1)).const_mul C
      refine Integrable.mono' h3 (hm _) ?_
      refine (ae_restrict_iff' measurableSet_Ici).2 (.of_forall fun s hs => ?_)
      have h4 := hb (-conj ((d : ℂ) + s * I)) (by rw [him]; exact hs)
      rw [him] at h4
      simpa [hG] using h4
    · refine ⟨3 * (k - 1) / 4, by linarith, by linarith, by linarith, ?_⟩
      obtain ⟨C, hb⟩ := h.bounded 1
      simp only [atCusp_one] at hb
      have h3 : IntegrableOn (fun s : ℝ => C * (1 + s) ^ (-(k - 3 * (k - 1) / 4))) (Ici 1) :=
        (integrable_shift_rpow one_pos (by linarith) C).mono_set
          (Ici_subset_Ioi.2 one_pos)
      refine Integrable.mono' h3 (hm _) ?_
      refine (ae_restrict_iff' measurableSet_Ici).2 (.of_forall fun s hs => ?_)
      have hs : 1 ≤ s := hs
      have h4 := hb (-conj ((d : ℂ) + s * I)) (by rw [him]; exact hs)
      have h5 : 0 ≤ (s + 1) ^ (-(k - 3 * (k - 1) / 4)) := Real.rpow_nonneg (by linarith) _
      rw [Real.norm_of_nonneg (mul_nonneg (hG0 _) h5), add_comm 1 s]
      exact mul_le_mul_of_nonneg_right h4 h5
  have h2 : IntegrableOn (fun s => G s * (s + 1) ^ (-(k - a))) (Ioi 0) := by
    have e : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := (Ioo_union_Ici_eq_Ioi one_pos).symm
    rw [e]
    refine IntegrableOn.union ?_ hq
    refine Integrable.mono' ((h1.mono_set Ioo_subset_Ioi_self).const_mul (2 ^ a))
      ((hGm _).mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun s hs => ?_)
    have hs0 : 0 < s + 1 := by linarith [hs.1]
    rw [Real.norm_of_nonneg (mul_nonneg (hG0 _) (Real.rpow_nonneg hs0.le _)), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hG0 _)
    rw [neg_sub, sub_eq_add_neg, Real.rpow_add hs0]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs0.le (by linarith [hs.2]) ha0)
      (Real.rpow_nonneg hs0.le _)
  refine ⟨a, ‖ck k‖ * (2 ^ (k - a) * ∫ s in Ioi (0 : ℝ), G s * (s + 1) ^ (-(k - a))), ha1,
    by have := setIntegral_nonneg (μ := volume) measurableSet_Ioi (s := Ioi (0 : ℝ))
        (f := fun s => G s * (s + 1) ^ (-(k - a))) fun s (hs : 0 < s) =>
          mul_nonneg (hG0 _) (Real.rpow_nonneg (by linarith) _)
       positivity, fun τ hτ => ?_⟩
  have hτ0 : 0 < τ.im := by linarith
  rw [cocycle, ite_eq_right hc0, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [rayInt, mul_right_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (h2.const_mul _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs => ?_)
  have hs : 0 < s := hs
  rw [norm_mul, norm_I, mul_one, form, norm_mul, RCLike.norm_conj, ← ofReal_neg, norm_cpow_real]
  have h3 : s + τ.im ≤ ‖(d : ℂ) + s * I + τ‖ := by
    have h4 := (le_abs_self _).trans (abs_im_le_norm ((d : ℂ) + s * I + τ))
    simpa using h4
  have h5 : ‖(d : ℂ) + s * I + τ‖ ^ (-k) ≤ 2 ^ (k - a) * τ.im ^ (-a) * (s + 1) ^ (-(k - a)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by linarith) h3 (by linarith)).trans ?_
    rw [show -k = -a + -(k - a) by ring, Real.rpow_add (by linarith), mul_comm (2 ^ (k - a)),
      mul_assoc]
    refine mul_le_mul (Real.rpow_le_rpow_of_nonpos hτ0 (by linarith) (by linarith)) ?_
      (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hτ0.le _)
    have h6 : (1 / 2 * (s + 1)) ^ (-(k - a)) = 2 ^ (k - a) * (s + 1) ^ (-(k - a)) := by
      rw [Real.mul_rpow (by norm_num) (by linarith), one_div, Real.inv_rpow (by norm_num),
        Real.rpow_neg (by norm_num), inv_inv]
    rw [← h6]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  calc _ ≤ G s * (2 ^ (k - a) * τ.im ^ (-a) * (s + 1) ^ (-(k - a))) :=
        mul_le_mul_of_nonneg_left h5 (hG0 s)
    _ = _ := by ring

/-! ### The Petersson norm over the standard fundamental domain -/

/-- The standard fundamental domain of `SL(2,ℤ)`: `|Re τ| ≤ 1/2`, `|τ| ≥ 1`. -/
def stdDomain : Set ℂ := {τ | 0 < τ.im ∧ |τ.re| ≤ 1 / 2 ∧ 1 ≤ ‖τ‖}

/-- The squared norm `∫_D |F(τ)|² y^{k-2} dx dy` of equation (9), over a set `D`. The paper takes
the standard fundamental domain. -/
noncomputable def petNormSq (k : ℝ) (D : Set ℂ) (F : ℂ → ℂ) : ℝ :=
  ∫ τ in D, ‖F τ‖ ^ 2 * τ.im ^ (k - 2)

lemma measurableSet_stdDomain : MeasurableSet stdDomain :=
  (measurableSet_lt measurable_const Complex.measurable_im).inter
    ((measurableSet_le (continuous_abs.measurable.comp Complex.measurable_re)
      measurable_const).inter
      (measurableSet_le measurable_const measurable_norm))

lemma im_of_mem_stdDomain {τ : ℂ} (h : τ ∈ stdDomain) : 1 / 2 < τ.im := by
  obtain ⟨h1, h2, h3⟩ := h
  by_contra h4
  have h5 : ‖τ‖ ^ 2 < 1 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    have := abs_le.1 h2
    nlinarith
  nlinarith

/-- `y^{-p}`, `p > 1`, is integrable over the standard fundamental domain. -/
lemma integrableOn_im_rpow {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun τ : ℂ => τ.im ^ (-p)) stdDomain := by
  have h1 : IntegrableOn (fun z : ℝ × ℝ => (1 : ℝ) * z.2 ^ (-p))
      (Icc (-(1 / 2)) (1 / 2 : ℝ) ×ˢ Ioi (1 / 2 : ℝ)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine Integrable.mul_prod (f := fun _ : ℝ => (1 : ℝ)) (g := fun y : ℝ => y ^ (-p)) ?_ ?_
    · exact integrableOn_const (by simp)
    · exact integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
  have h2 := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    measurableEquivRealProd.measurableEmbedding).2 h1
  refine h2.congr_fun (fun τ _ => by simp [measurableEquivRealProd]) ?_ |>.mono_set ?_
  · exact measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Ioi)
  · intro τ hτ
    exact ⟨abs_le.1 hτ.2.1, im_of_mem_stdDomain hτ⟩

/-- **The norm of equation (9) is finite.** Let `f` be a mock modular form of weight `k > 0` with
shadow `g`, where `g` is a cusp form or `k > 1`, and `γ_m ∈ Γ`, `m ≥ 1`. Then
`|Φ_m(τ)|² y^{k-2}` is integrable over the standard fundamental domain. -/
theorem period_norm_finite [Γ.FiniteIndex] (hk : 0 < k) (hf : IsMock k ν Γ f g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {m : ℕ} (hm : 1 ≤ m)
    (hγ : shift m ∈ Γ) :
    IntegrableOn (fun τ => ‖periodFun k g m τ‖ ^ 2 * τ.im ^ (k - 2)) stdDomain := by
  obtain ⟨a, C, ha, hC, hb⟩ := cocycle_decay hk hf.shadow hc hγ
  have h1 : IntegrableOn (fun τ : ℂ => C ^ 2 * τ.im ^ (-(2 * a - k + 2))) stdDomain :=
    (integrableOn_im_rpow (by linarith)).const_mul _
  have hsub : stdDomain ⊆ upperHalfPlaneSet := fun τ hτ => hτ.1
  refine Integrable.mono' h1 ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ ?_) measurableSet_stdDomain
    · have h2 := (cocycle_mem_module hf.shadow hc hγ).1.continuousOn.mono hsub
      refine ContinuousOn.congr (h2.norm.pow 2) fun τ _ => ?_
      rw [← cocycle_shift k g hm]; rfl
    · exact fun τ hτ => (ContinuousAt.rpow_const (f := fun τ : ℂ => τ.im)
        Complex.continuous_im.continuousAt (Or.inl (ne_of_gt hτ.1))).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_stdDomain).2 (.of_forall fun τ hτ => ?_)
    have h2 := hb τ (im_of_mem_stdDomain hτ).le
    have h0 : 0 < τ.im := hτ.1
    rw [cocycle_shift k g hm] at h2
    rw [Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (C * τ.im ^ (-a)) ^ 2 * τ.im ^ (k - 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h2 2) (by positivity)
      _ = _ := by
          rw [mul_pow, ← Real.rpow_mul_natCast h0.le, mul_assoc, ← Real.rpow_add h0]
          congr 2; push_cast; ring

/-- **Propositions 4.7 and 4.15.** Let `f` be a mock modular form of weight `k` with shadow `g`,
where `g` is a cusp form or `k > 1`, for a group that contains `γ_m`, `m ≥ 1`. Over every measurable
subset `D` of the upper half-plane, in particular over the standard fundamental domain, the squared
norm of the defect `f|_k γ_m - f` is that of `Φ_m(τ) = c_k ∫_{1/m}^{i∞} conj(g(-z̄)) (z+τ)^{-k} dz`.
So it depends on the shadow alone: two mock modular forms with the same shadow have the same
defect. -/
theorem defect_petersson [Γ.FiniteIndex] (hf : IsMock k ν Γ f g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {m : ℕ} (hm : 1 ≤ m)
    (hγ : shift m ∈ Γ) {D : Set ℂ} (hD : MeasurableSet D) (hD0 : ∀ τ ∈ D, 0 < τ.im) :
    petNormSq k D (fun τ => slash k ν f (shift m) τ - f τ) = petNormSq k D (periodFun k g m) ∧
    ∀ f' : ℂ → ℂ, IsMock k ν Γ f' g →
      petNormSq k D (fun τ => slash k ν f' (shift m) τ - f' τ) =
        petNormSq k D (fun τ => slash k ν f (shift m) τ - f τ) := by
  have key : ∀ f' : ℂ → ℂ, IsMock k ν Γ f' g →
      petNormSq k D (fun τ => slash k ν f' (shift m) τ - f' τ) =
        petNormSq k D (periodFun k g m) := fun f' hf' =>
    setIntegral_congr_fun hD fun τ hτ => by
      simp only
      rw [period_defect hf' hc hm hγ (hD0 τ hτ)]
  exact ⟨key f hf, fun f' hf' => (key f' hf').trans (key f hf).symm⟩

/-! ### Theorem 8.2 -/

/-- **Theorem 8.2.** Let `f` be holomorphic or not, let `g` be a modular form of weight `2-k`,
`F = (f, g)` and `M_g(γ,τ) = (1, φ_g(γ,τ); 0, 1)`, where `φ_g` is defined by
`(cτ+d)^{-k} φ_g(γ,τ) g(γτ) = f|_k γ (τ) - f(τ)`. Then
`D(γ,τ)^{-1} M_g(γ,τ)^{-1} F(γτ) = F(τ)` for `γ ∈ Γ` at every `τ` with `g(γτ) ≠ 0`. By the
transformation law of `g` this condition is the same as `g(τ) ≠ 0`. -/
theorem packaging_identity (hg : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ) {τ : ℂ} (hτ : 0 < τ.im) (h0 : g (act γ τ) ≠ 0) :
    vvSlash ![k, 2 - k] ![ν, fun γ => conj (ν γ)] (fun γ => !![1, packPhi k ν f g γ τ; 0, 1])
      (fun τ => ![f τ, g τ]) γ τ = ![f τ, g τ] :=
  mock_packaging hg hγ hτ fun h => h0 (by rw [hg.law γ hγ τ hτ, h, mul_zero])

/-- **Equation (30)** for the packaging of Theorem 8.2, as the paper says after Hypothesis 10.2.
With `P_γ = 1` and `Φ_γ = φ_g(γ,τ)` one has
`P_γ f(τ) = (cτ+d)^{-k} f(γτ) - (cτ+d)^{2-2k} Φ_γ g(τ)`. The paper writes it for the multiplier `1`.
In general the first term has the factor `ν(γ)^{-1}` of the slash action, and the second has the
factor `ν(γ)^{-1} conj(ν(γ))`. Hypothesis 10.2 itself, which asks for a representation `γ ↦ P_γ` for
the output of an attention layer, is not treated. -/
theorem packaging_intertwines (hg : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ) {τ : ℂ} (hτ : 0 < τ.im) (h0 : g (act γ τ) ≠ 0) :
    f τ = slash k ν f γ τ -
      (ν γ)⁻¹ * conj (ν γ) * den γ τ ^ (2 - 2 * (k : ℂ)) * packPhi k ν f g γ τ * g τ := by
  have hd := den_ne_zero γ hτ.ne'
  have hν0 : ν γ ≠ 0 := fun h => by simpa [h] using (hg.shadowLaw hγ).1
  have hk : den γ τ ^ (k : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hd)
  have h1 : den γ τ ^ (2 - 2 * (k : ℂ)) * den γ τ ^ (k : ℂ) = den γ τ ^ (((2 - k : ℝ) : ℂ)) := by
    rw [← cpow_add _ _ hd]; congr 1; push_cast; ring
  have h2 := hg.law γ hγ τ hτ
  have h3 : packPhi k ν f g γ τ * g (act γ τ) =
      ν γ * den γ τ ^ (k : ℂ) * (slash k ν f γ τ - f τ) := by
    rw [packPhi, div_mul_cancel₀ _ h0]
  rw [h2, ← h1] at h3
  have h4 : (ν γ)⁻¹ * conj (ν γ) * den γ τ ^ (2 - 2 * (k : ℂ)) * packPhi k ν f g γ τ * g τ =
      slash k ν f γ τ - f τ := by
    apply mul_left_cancel₀ (mul_ne_zero hν0 hk)
    rw [← h3]
    field_simp
  rw [h4]; ring

end ClassicalFoundations
