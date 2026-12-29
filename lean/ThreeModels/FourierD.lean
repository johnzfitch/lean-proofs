/-
"Three Models, One Forcing", Theorem 7.3(3), the `N`-side, for every function in `D_{3/2}`.

The theorem of Paley and Wiener (`PaleyWiener`) writes `F` as `∫_0^∞ φ(n) e^{2πinz} dn`. The
statements on the Eichler operator and on the norm are those of `NormFormula`.
-/
import ThreeModels.DiscreteSeries
import ThreeModels.PaleyWiener

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane hiding I I_re I_im re im re_add_im

/-- **Theorem 7.3(3), the description of `D_k`**, `k > 1`: `F` is in `D_k` if and only if it is
`F(z) = ∫_0^∞ φ(n) e^{2πinz} dn` on the upper half-plane, with `∫_0^∞ |φ(n)|² n^{1-k} dn < ∞`. -/
theorem inD_iff_synth {k : ℝ} (hk : 1 < k) (F : ℂ → ℂ) :
    InD k F ↔ ∃ φ, InPhi k φ ∧ ∀ z : ℂ, 0 < z.im → F z = synth φ z := by
  refine ⟨paley_wiener hk, fun ⟨φ, h1, h2⟩ => ?_⟩
  obtain ⟨h3, h4⟩ := (norm_synth hk h1).1
  refine ⟨h3.congr h2, IntegrableOn.congr_fun h4 (fun p hp => ?_) measurableSet_uhp⟩
  rw [h2 _ (by rw [pt_im]; exact hp)]

/-- The Eichler integral at `τ` depends only on the values on the upper half-plane. -/
lemma eichler_congr {k : ℝ} {F G : ℂ → ℂ} (h : ∀ z : ℂ, 0 < z.im → F z = G z) {τ : ℂ}
    (hτ : 0 < τ.im) :
    EqOn (fun t : ℝ => F (τ + t * I) * (t * I) ^ ((k : ℂ) - 2) * I)
      (fun t : ℝ => G (τ + t * I) * (t * I) ^ ((k : ℂ) - 2) * I) (Ioi 0) := by
  intro t ht
  have ht : 0 < t := ht
  simp only
  rw [h]
  simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
  linarith

/-- **Theorem 7.3(3), the `N`-side, for every `F` in `D_{3/2}`.** It is
`F(z) = ∫_0^∞ φ(n) e^{2πinz} dn`; the Eichler integral of `F` converges absolutely at every point,
and the operator multiplies `φ(n)` by `σ(3/2,n)`; and
`∫_ℍ |F|² y^{-1/2} dx dy = (2i)^{-1/2} ∫_0^∞ σ(3/2,n) |φ(n)|² dn`. The integral on the left is
written with `y^{3/2}` and the invariant measure `y^{-2} dx dy`. -/
theorem n_side {F : ℂ → ℂ} (hF : InD (3 / 2) F) :
    ∃ φ : ℝ → ℂ, InPhi (3 / 2) φ ∧ (∀ z : ℂ, 0 < z.im → F z = synth φ z) ∧
      (∀ τ : ℂ, 0 < τ.im →
        IntegrableOn (fun t : ℝ => F (τ + t * I) * (t * I) ^ (((3 / 2 : ℝ) : ℂ) - 2) * I) (Ioi 0) ∧
        eichler (3 / 2) F τ = synth (fun n => sigma (3 / 2) n * φ n) τ) ∧
      ((∫ τ : ℍ, ‖F τ‖ ^ 2 * τ.im ^ (3 / 2 : ℝ) : ℝ) : ℂ) = (2 * I) ^ (-1 / 2 : ℂ) *
        ∫ n in Ioi (0 : ℝ), sigma (3 / 2) n * ((‖φ n‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨φ, h1, h2⟩ := paley_wiener (by norm_num) hF
  refine ⟨φ, h1, h2, fun τ hτ => ?_, ?_⟩
  · have h3 := eichler_synth (by norm_num) (by norm_num) h1 hτ
    refine ⟨IntegrableOn.congr_fun h3.1 (eichler_congr h2 hτ).symm measurableSet_Ioi, ?_⟩
    rw [← h3.2, eichler, eichler]
    exact setIntegral_congr_fun measurableSet_Ioi (eichler_congr h2 hτ)
  · rw [← norm_three_halves h1]
    have h3 := (inDH_iff 3 (synth φ)).2
    rw [show (((3 : ℤ) : ℝ) / 2) = 3 / 2 by norm_num,
      show (3 / 2 - 2 : ℝ) = -1 / 2 by norm_num] at h3
    rw [← h3]
    simp only [h2 _ (UpperHalfPlane.im_pos _)]

end ThreeModels
