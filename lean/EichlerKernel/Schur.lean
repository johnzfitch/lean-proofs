/-
The Schur test with its remainder. If `h` is an eigenfunction of a symmetric kernel `G`, or more
generally `∫ G(t,s) h(s) ds = w(t) h(t)`, and `G(t,s) h(t) h(s) ≥ 0`, then
`∬ G(t,s) u(t) u(s) = ∫ w u² - ½ ∬ G(t,s) h(t) h(s) (u(t)/h(t) - u(s)/h(s))²`.
So the quadratic form of `G` is at most `∫ w u²`, and in the case of equality `u` is a multiple of
`h`. With `h` of constant sign this is the theorem of Jentzsch for the top eigenvalue.
-/
import EichlerKernel.Operator

namespace EichlerKernel

open MeasureTheory Filter Topology Function

variable {μ : Measure ℝ} [SFinite μ] {G : ℝ → ℝ → ℝ} {h w u : ℝ → ℝ}

/-- The term `G(t,s) h(s) u(t)² / h(t)` and its integral. -/
lemma schur_aux (hG : SqKer μ G) (hh : MemLp h 2 μ) (hh0 : ∀ᵐ t ∂μ, h t ≠ 0)
    (hGh : ∀ᵐ p ∂(μ.prod μ), 0 ≤ G p.1 p.2 * (h p.1 * h p.2))
    (hw : ∀ᵐ t ∂μ, ∫ s, G t s * h s ∂μ = w t * h t) (hu : MemLp u 2 μ)
    (hwu : Integrable (fun t => w t * u t ^ 2) μ) :
    Integrable (fun p : ℝ × ℝ => G p.1 p.2 * h p.2 * (u p.1 ^ 2 / h p.1)) (μ.prod μ) ∧
      ∫ p : ℝ × ℝ, G p.1 p.2 * h p.2 * (u p.1 ^ 2 / h p.1) ∂(μ.prod μ) =
        ∫ t, w t * u t ^ 2 ∂μ := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => G p.1 p.2 * h p.2 * (u p.1 ^ 2 / h p.1))
      (μ.prod μ) := by
    refine (hG.aestronglyMeasurable.mul hh.aestronglyMeasurable.comp_snd).mul ?_
    have : AEStronglyMeasurable (fun t => u t ^ 2 / h t) μ :=
      ((hu.aestronglyMeasurable.aemeasurable.pow_const 2).div
        hh.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    exact this.comp_fst
  have hrow : ∀ᵐ t ∂μ, ∫ s, G t s * h s * (u t ^ 2 / h t) ∂μ = w t * u t ^ 2 := by
    filter_upwards [hw, hh0] with t h1 h2
    rw [integral_mul_const, h1]; field_simp
  have hnn : ∀ᵐ t ∂μ, ∀ᵐ s ∂μ, 0 ≤ G t s * h s * (u t ^ 2 / h t) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hGh, hh0] with t h1 h2
    filter_upwards [h1] with s h3
    have : G t s * h s * (u t ^ 2 / h t) = G t s * (h t * h s) * (u t / h t) ^ 2 := by field_simp
    rw [this]
    exact mul_nonneg h3 (sq_nonneg _)
  have hi : Integrable (fun p : ℝ × ℝ => G p.1 p.2 * h p.2 * (u p.1 ^ 2 / h p.1)) (μ.prod μ) := by
    rw [integrable_prod_iff hm]
    refine ⟨?_, hwu.congr ?_⟩
    · filter_upwards [hG.memLp_right] with t ht
      exact (ht.integrable_mul hh).mul_const _
    · filter_upwards [hrow, hnn] with t h1 h2
      rw [← h1]
      refine integral_congr_ae ?_
      filter_upwards [h2] with s hs
      rw [Real.norm_of_nonneg hs]
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  exact integral_congr_ae hrow

/-- **The Schur test with its remainder.** -/
theorem schur_identity (hG : SqKer μ G) (hs : ∀ t s, G t s = G s t) (hh : MemLp h 2 μ)
    (hh0 : ∀ᵐ t ∂μ, h t ≠ 0) (hGh : ∀ᵐ p ∂(μ.prod μ), 0 ≤ G p.1 p.2 * (h p.1 * h p.2))
    (hw : ∀ᵐ t ∂μ, ∫ s, G t s * h s ∂μ = w t * h t) (hu : MemLp u 2 μ)
    (hwu : Integrable (fun t => w t * u t ^ 2) μ) :
    Integrable (fun p : ℝ × ℝ => G p.1 p.2 * (h p.1 * h p.2) *
        (u p.1 / h p.1 - u p.2 / h p.2) ^ 2) (μ.prod μ) ∧
      ∫ t, (∫ s, G t s * u s ∂μ) * u t ∂μ = ∫ t, w t * u t ^ 2 ∂μ -
        2⁻¹ * ∫ p : ℝ × ℝ, G p.1 p.2 * (h p.1 * h p.2) * (u p.1 / h p.1 - u p.2 / h p.2) ^ 2
          ∂(μ.prod μ) := by
  obtain ⟨h1, h2⟩ := schur_aux hG hh hh0 hGh hw hu hwu
  have h3 : Integrable (fun p : ℝ × ℝ =>
      G p.swap.1 p.swap.2 * h p.swap.2 * (u p.swap.1 ^ 2 / h p.swap.1)) (μ.prod μ) := h1.swap
  have h4 := integral_prod_swap (μ := μ) (ν := μ)
    fun p : ℝ × ℝ => G p.1 p.2 * h p.2 * (u p.1 ^ 2 / h p.1)
  have h5 := hG.integrable_form hu hu
  have e : (fun p : ℝ × ℝ => G p.1 p.2 * (h p.1 * h p.2) * (u p.1 / h p.1 - u p.2 / h p.2) ^ 2)
      =ᵐ[μ.prod μ] fun p => G p.1 p.2 * h p.2 * (u p.1 ^ 2 / h p.1) +
        G p.swap.1 p.swap.2 * h p.swap.2 * (u p.swap.1 ^ 2 / h p.swap.1) -
          2 * (G p.1 p.2 * (u p.1 * u p.2)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh0,
      Measure.quasiMeasurePreserving_snd.ae hh0] with p hp1 hp2
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [hs p.2 p.1]
    field_simp
    ring
  refine ⟨((h1.add h3).sub (h5.const_mul 2)).congr e.symm, ?_⟩
  have h6 : Integrable (fun p : ℝ × ℝ => G p.1 p.2 * h p.2 * (u p.1 ^ 2 / h p.1) +
      G p.swap.1 p.swap.2 * h p.swap.2 * (u p.swap.1 ^ 2 / h p.swap.1)) (μ.prod μ) := h1.add h3
  rw [integral_congr_ae e, integral_sub h6 (h5.const_mul 2), integral_add h1 h3,
    integral_const_mul, h4, h2, form_eq_prod hG hu hu]
  ring

/-- The quadratic form of the kernel is at most `∫ w u²`. -/
theorem schur_le (hG : SqKer μ G) (hs : ∀ t s, G t s = G s t) (hh : MemLp h 2 μ)
    (hh0 : ∀ᵐ t ∂μ, h t ≠ 0) (hGh : ∀ᵐ p ∂(μ.prod μ), 0 ≤ G p.1 p.2 * (h p.1 * h p.2))
    (hw : ∀ᵐ t ∂μ, ∫ s, G t s * h s ∂μ = w t * h t) (hu : MemLp u 2 μ)
    (hwu : Integrable (fun t => w t * u t ^ 2) μ) :
    ∫ t, (∫ s, G t s * u s ∂μ) * u t ∂μ ≤ ∫ t, w t * u t ^ 2 ∂μ := by
  rw [(schur_identity hG hs hh hh0 hGh hw hu hwu).2, sub_le_self_iff]
  refine mul_nonneg (by norm_num) (integral_nonneg_of_ae ?_)
  filter_upwards [hGh] with p hp using mul_nonneg hp (sq_nonneg _)

/-- The equality case: `u` is a multiple of `h`. -/
theorem schur_eq (hG : SqKer μ G) (hs : ∀ t s, G t s = G s t) (hh : MemLp h 2 μ)
    (hh0 : ∀ᵐ t ∂μ, h t ≠ 0) (hGh : ∀ᵐ p ∂(μ.prod μ), 0 < G p.1 p.2 * (h p.1 * h p.2))
    (hw : ∀ᵐ t ∂μ, ∫ s, G t s * h s ∂μ = w t * h t) (hu : MemLp u 2 μ)
    (hwu : Integrable (fun t => w t * u t ^ 2) μ)
    (heq : ∫ t, w t * u t ^ 2 ∂μ ≤ ∫ t, (∫ s, G t s * u s ∂μ) * u t ∂μ) :
    ∃ c, u =ᵐ[μ] fun t => c * h t := by
  have hGh' := hGh.mono fun p hp => hp.le
  obtain ⟨h1, h2⟩ := schur_identity hG hs hh hh0 hGh' hw hu hwu
  have hnn : 0 ≤ᵐ[μ.prod μ] fun p : ℝ × ℝ =>
      G p.1 p.2 * (h p.1 * h p.2) * (u p.1 / h p.1 - u p.2 / h p.2) ^ 2 := by
    filter_upwards [hGh'] with p hp using mul_nonneg hp (sq_nonneg _)
  have h3 : ∫ p : ℝ × ℝ, G p.1 p.2 * (h p.1 * h p.2) * (u p.1 / h p.1 - u p.2 / h p.2) ^ 2
      ∂(μ.prod μ) = 0 := by
    have := integral_nonneg_of_ae hnn
    linarith
  have h4 := (integral_eq_zero_iff_of_nonneg_ae hnn h1).1 h3
  have h5 : ∀ᵐ p ∂(μ.prod μ), u p.1 / h p.1 = u p.2 / h p.2 := by
    filter_upwards [h4, hGh] with p hp1 hp2
    have := (mul_eq_zero.1 hp1).resolve_left hp2.ne'
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  rcases eq_or_ne μ 0 with rfl | hμ
  · exact ⟨0, by simp [Filter.EventuallyEq]⟩
  have : (ae μ).NeBot := ae_neBot.2 hμ
  obtain ⟨t, ht⟩ := (Measure.ae_ae_of_ae_prod h5).exists
  refine ⟨u t / h t, ?_⟩
  filter_upwards [ht, hh0] with s h6 h7
  rw [h6]; field_simp

end EichlerKernel
