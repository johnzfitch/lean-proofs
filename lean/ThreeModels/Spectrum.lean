/-
"Three Models, One Forcing", Section 5, the text before Definition 5.5: the spectrum of the recency
operator `L_k` is `[(k-1)²/4, ∞)`.

`L_k` is taken as the operator `P² + (k-1)²/4` with the self-adjoint operator `P` of
Proposition 6.2; by `casimir_eq` this is `-y² ∂_y² - ky ∂_y`. The weighted Mellin transform carries
it to multiplication by `ξ² + (k-1)²/4`. For `z` outside the half-line the function
`1/(ξ² + (k-1)²/4 - z)` is bounded. For `z = (k-1)²/4 + r²` the equation `(L_k - z) f = h` has no
solution when `𝓜_k h` is the indicator function of `(r, r+1]`, because `1/(ξ-r)` is not integrable
at `r`.
-/
import ThreeModels.SelfAdjoint
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology

/-- `f` is in the domain of `L_k = P² + (k-1)²/4` and `(L_k - z) f = h`. -/
def SolvesL (k : ℝ) (z : ℂ) (f h : HA k) : Prop :=
  ∃ (h1 : f ∈ (PA k).domain) (h2 : PA k ⟨f, h1⟩ ∈ (PA k).domain),
    PA k ⟨PA k ⟨f, h1⟩, h2⟩ + ((V0R k : ℂ) - z) • f = h

lemma solvesL_iff {k : ℝ} {z : ℂ} {f h : HA k} : SolvesL k z f h ↔
    ∀ᵐ ξ : ℝ, ((ξ : ℂ) ^ 2 + V0R k - z) * Mk k f ξ = Mk k h ξ := by
  constructor
  · rintro ⟨h1, h2, rfl⟩
    rw [map_add, map_smul]
    filter_upwards [Lp.coeFn_add (Mk k (PA k ⟨PA k ⟨f, h1⟩, h2⟩)) (((V0R k : ℂ) - z) • Mk k f),
      Lp.coeFn_smul ((V0R k : ℂ) - z) (Mk k f), Mk_PA ⟨PA k ⟨f, h1⟩, h2⟩, Mk_PA ⟨f, h1⟩]
      with ξ e1 e2 e3 e4
    rw [e1, Pi.add_apply, e2, Pi.smul_apply, e3, e4, smul_eq_mul]
    ring
  · intro he
    have m2 : MemLp (fun ξ : ℝ => (ξ : ℂ) ^ 2 * Mk k f ξ) 2 volume := by
      refine ((Lp.memLp (Mk k h)).sub ((Lp.memLp (Mk k f)).const_mul ((V0R k : ℂ) - z))).ae_eq ?_
      filter_upwards [he] with ξ e
      simp only [Pi.sub_apply]
      rw [← e]; ring
    have m1 : MemLp (fun ξ : ℝ => (ξ : ℂ) * Mk k f ξ) 2 volume := by
      refine MemLp.of_le ((Lp.memLp (Mk k f)).norm.add m2.norm)
        (continuous_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
        (.of_forall fun ξ => ?_)
      simp only [Pi.add_apply, norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
      refine le_trans ?_ (le_abs_self _)
      nlinarith [norm_nonneg (Mk k f ξ), mul_nonneg (norm_nonneg (Mk k f ξ)) (sq_nonneg |ξ|),
        mul_nonneg (norm_nonneg (Mk k f ξ)) (sq_nonneg (|ξ| - 1))]
    have h1 : f ∈ (PA k).domain := mem_PA.2 m1
    have h2 : PA k ⟨f, h1⟩ ∈ (PA k).domain := by
      refine mem_PA.2 (m2.ae_eq ?_)
      filter_upwards [Mk_PA ⟨f, h1⟩] with ξ e
      rw [e]; ring
    refine ⟨h1, h2, (Mk k).injective (Lp.ext ?_)⟩
    rw [map_add, map_smul]
    filter_upwards [he, Lp.coeFn_add (Mk k (PA k ⟨PA k ⟨f, h1⟩, h2⟩)) (((V0R k : ℂ) - z) • Mk k f),
      Lp.coeFn_smul ((V0R k : ℂ) - z) (Mk k f), Mk_PA ⟨PA k ⟨f, h1⟩, h2⟩, Mk_PA ⟨f, h1⟩]
      with ξ e e1 e2 e3 e4
    rw [e1, Pi.add_apply, e2, Pi.smul_apply, e3, e4, smul_eq_mul, ← e]
    ring

/-- **Section 5, the spectrum of `L_k` is `[(k-1)²/4, ∞)`**: the equation `(L_k - z) f = h` has
exactly one solution `f` in the domain for every `h` in `L²((0,∞), y^{k-2} dy)` if and only if the
complex number `z` is not a real number `t ≥ (k-1)²/4`. -/
theorem recency_spectrum (k : ℝ) (z : ℂ) :
    (∀ h : HA k, ∃! f : HA k, SolvesL k z f h) ↔ ¬ ∃ t : ℝ, V0R k ≤ t ∧ z = t := by
  constructor
  · rintro H ⟨t, ht, rfl⟩
    set r := √(t - V0R k) with hr
    have r0 : 0 ≤ r := Real.sqrt_nonneg _
    have r2 : r ^ 2 = t - V0R k := Real.sq_sqrt (by linarith)
    set g : L2R := indicatorConstLp 2 (measurableSet_Ioc (a := r) (b := r + 1)) (by simp) 1
    obtain ⟨f, hf, -⟩ := H ((Mk k).symm g)
    have hf := solvesL_iff.1 hf
    rw [LinearIsometryEquiv.apply_symm_apply] at hf
    have i1 : IntegrableOn (fun ξ => Mk k f ξ) (Ioc r (r + 1)) :=
      ((Lp.memLp (Mk k f)).restrict _).integrable one_le_two
    have i2 : IntegrableOn (fun ξ : ℝ => (ξ - r)⁻¹) (Ioc r (r + 1)) := by
      refine (i1.norm.const_mul (2 * r + 1)).mono'
        ((measurable_id.sub_const r).inv.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hf,
        ae_restrict_of_ae (indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
          (hs := measurableSet_Ioc (a := r) (b := r + 1)) (hμs := by simp) (c := (1 : ℂ)))]
        with ξ hξ e1 e2
      rw [show g ξ = _ from e2, indicator_of_mem hξ] at e1
      have h1 : 0 < ξ - r := sub_pos.2 hξ.1
      have h2 : ((ξ : ℂ) ^ 2 + V0R k - t) = (((ξ - r) * (ξ + r) : ℝ) : ℂ) := by
        have h3 : ((r ^ 2 : ℝ) : ℂ) = ((t - V0R k : ℝ) : ℂ) := by rw [r2]
        push_cast at h3 ⊢
        linear_combination h3
      have h3 := congrArg norm e1
      rw [h2, norm_mul, norm_real, norm_one, Real.norm_of_nonneg
        (mul_nonneg h1.le (by linarith [hξ.1]))] at h3
      rw [Real.norm_of_nonneg (inv_nonneg.2 h1.le), inv_le_iff_one_le_mul₀ h1]
      have h4 : ξ + r ≤ 2 * r + 1 := by linarith [hξ.2]
      calc 1 = (ξ - r) * (ξ + r) * ‖Mk k f ξ‖ := h3.symm
        _ ≤ (ξ - r) * (2 * r + 1) * ‖Mk k f ξ‖ := by gcongr
        _ = _ := by ring
    have h5 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : r ≤ r + 1)).2 i2
    rw [intervalIntegrable_sub_inv_iff] at h5
    rcases h5 with h5 | h5
    · linarith
    · exact h5 left_mem_uIcc
  · intro hz h
    have hne : ∀ ξ : ℝ, (ξ : ℂ) ^ 2 + V0R k - z ≠ 0 := fun ξ h0 =>
      hz ⟨ξ ^ 2 + V0R k, by nlinarith [sq_nonneg ξ], by push_cast; linear_combination -h0⟩
    obtain ⟨δ, hδ, hb⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ ξ : ℝ, δ ≤ ‖(ξ : ℂ) ^ 2 + V0R k - z‖ := by
      have hre : ∀ ξ : ℝ, ((ξ : ℂ) ^ 2 + V0R k - z).re = ξ ^ 2 + V0R k - z.re := fun ξ => by
        rw [← ofReal_pow, sub_re, add_re, ofReal_re, ofReal_re]
      have him : ∀ ξ : ℝ, ((ξ : ℂ) ^ 2 + V0R k - z).im = -z.im := fun ξ => by
        rw [← ofReal_pow, sub_im, add_im, ofReal_im, ofReal_im]; ring
      rcases eq_or_ne z.im 0 with h0 | h0
      · have h1 : z.re < V0R k := by
          by_contra h1
          exact hz ⟨z.re, not_lt.1 h1, Complex.ext rfl (by rw [h0, ofReal_im])⟩
        refine ⟨V0R k - z.re, by linarith, fun ξ => ?_⟩
        refine le_trans ?_ (re_le_norm _)
        rw [hre]; nlinarith [sq_nonneg ξ]
      · refine ⟨|z.im|, abs_pos.2 h0, fun ξ => ?_⟩
        refine le_trans ?_ (abs_im_le_norm _)
        rw [him, abs_neg]
    have cb : Continuous fun ξ : ℝ => ((ξ : ℂ) ^ 2 + V0R k - z)⁻¹ :=
      Continuous.inv₀ (by fun_prop) hne
    have bb : ∀ ξ : ℝ, ‖((ξ : ℂ) ^ 2 + V0R k - z)⁻¹‖ ≤ δ⁻¹ := fun ξ => by
      rw [norm_inv]; exact inv_anti₀ hδ (hb ξ)
    refine ⟨(Mk k).symm (mulB _ cb _ bb (Mk k h)), solvesL_iff.2 ?_, fun f hf => ?_⟩
    · rw [LinearIsometryEquiv.apply_symm_apply]
      filter_upwards [mulB_ae cb bb (Mk k h)] with ξ e
      rw [e, mul_inv_cancel_left₀ (hne ξ)]
    · rw [LinearIsometryEquiv.eq_symm_apply]
      refine Lp.ext ?_
      filter_upwards [mulB_ae cb bb (Mk k h), solvesL_iff.1 hf] with ξ e1 e2
      rw [e1, ← e2, inv_mul_cancel_left₀ (hne ξ)]

end ThreeModels
