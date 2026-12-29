/-
"How many points can a rotation separate?", Proposition 11.3 (The real case), the part about the
measures: the measure of a real idempotent `v vᵀ` with `a = v₃²` under `r_φ`, the angle of a
rotation of defect less than `4/5`, and the Chebyshev bound. `RealLimits.lean` has the values and
limits, and `RealCase.lean` and `RealPoints.lean` connect these measures with `H₃(ℝ)`.

The measure is that of an idempotent of `H₃(ℂ)` with the diagonal `((1-a)/2, (1-a)/2, a)` under
`exp(φ, -φ, 0)`, so that the lemmas on masses apply.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import RotationSeparation.Consequences
import RotationSeparation.SixPoints

namespace RotationSeparation

open Finset MeasureTheory Polynomial Filter Topology

/-- The masses of a real idempotent with the third diagonal entry `a`. -/
noncomputable def massR (a : ℝ) : Pl → ℝ := massC ![(1 - a) / 2, (1 - a) / 2, a]

variable {a φ ψ L : ℝ} {k n : ℕ}

lemma isMass_massR (ha : a ∈ Set.Icc (0 : ℝ) 1) : IsMass .C (massR a) := by
  refine isMass_massC (fun i => ?_) ?_
  · fin_cases i
    · change 0 ≤ (1 - a) / 2; linarith [ha.2]
    · change 0 ≤ (1 - a) / 2; linarith [ha.2]
    · exact ha.1
  · change (1 - a) / 2 + (1 - a) / 2 + a = 1; ring

lemma sum_massR (a : ℝ) (f : Pl → ℝ) : ∑ w, massR a w * f w =
    3 / 2 * a * (1 - a) * f (0, 0) + 3 / 2 * a * (1 - a) * f (1, 0) +
      3 / 4 * (1 - a) ^ 2 * f (2, 0) := by
  rw [massR, sum_massC]
  simp only [Matrix.cons_val]; ring

lemma sum_massR_one (a : ℝ) : 1 - ∑ w, massR a w = (1 - 3 * a) ^ 2 / 4 := by
  have h := sum_massR a fun _ => 1
  simp only [mul_one] at h
  rw [h]; ring

/-- The measure of a real idempotent under `r_φ`:
`ν = (1/4)(1-3a)² δ₀ + (3a(1-a)/2)(δ_φ + δ_{-φ}) + (3/8)(1-a)² (δ_{2φ} + δ_{-2φ})`. -/
theorem integral_massR (ha : a ∈ Set.Icc (0 : ℝ) 1) (φ : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(nu (massR a) (tref φ)) = 1 / 4 * (1 - 3 * a) ^ 2 * f 0 +
      3 * a * (1 - a) / 2 * (f φ + f (-φ)) + 3 / 8 * (1 - a) ^ 2 * (f (2 * φ) + f (-(2 * φ))) := by
  have h := sum_massR a fun w => 1 / 2 * (f (ang w (tref φ)) + f (-ang w (tref φ)))
  have h1 : ∀ w, massR a w / 2 * (f (ang w (tref φ)) + f (-ang w (tref φ))) =
      massR a w * (1 / 2 * (f (ang w (tref φ)) + f (-ang w (tref φ)))) := fun w => by ring
  rw [integral_nu (isMass_massR ha), sum_massR_one, sum_congr rfl fun w _ => h1 w, h,
    (ang_tref φ).1, (ang_tref φ).2.1, (ang_tref φ).2.2, neg_neg]
  ring

/-- **Proposition 11.3**, the measure of a real idempotent under `r_φ`, as an identity of
measures. -/
theorem nu_massR (ha : a ∈ Set.Icc (0 : ℝ) 1) (φ : ℝ) : nu (massR a) (tref φ) =
    ENNReal.ofReal (1 / 4 * (1 - 3 * a) ^ 2) • Measure.dirac 0 +
      ENNReal.ofReal (3 * a * (1 - a) / 2) • (Measure.dirac φ + Measure.dirac (-φ)) +
      ENNReal.ofReal (3 / 8 * (1 - a) ^ 2) •
        (Measure.dirac (2 * φ) + Measure.dirac (-(2 * φ))) := by
  have hz : ∀ v ∉ planes .C, massR a v = 0 := (isMass_massR ha).supp
  have v0 : massR a (0, 0) / 2 = 3 * a * (1 - a) / 4 := by
    simp [massR, massC]; ring
  have v1 : massR a (1, 0) / 2 = 3 * a * (1 - a) / 4 := by
    simp [massR, massC]; ring
  have v2 : massR a (2, 0) / 2 = 3 / 8 * (1 - a) ^ 2 := by
    simp [massR, massC]; ring
  have h3 : ENNReal.ofReal (3 * a * (1 - a) / 2) =
      ENNReal.ofReal (3 * a * (1 - a) / 4) + ENNReal.ofReal (3 * a * (1 - a) / 4) := by
    have : 0 ≤ 3 * a * (1 - a) / 4 :=
      div_nonneg (mul_nonneg (by linarith [ha.1]) (by linarith [ha.2])) (by norm_num)
    rw [← ENNReal.ofReal_add this this]; congr 1; ring
  rw [nu, sum_massR_one, ← sum_subset (subset_univ (planes .C)) fun w _ hw => by
    rw [hz w hw, zero_div, ENNReal.ofReal_zero, zero_smul], planes_C,
    sum_insert (by decide), sum_insert (by decide), sum_singleton, v0, v1, v2, (ang_tref φ).1,
    (ang_tref φ).2.1, (ang_tref φ).2.2, neg_neg, h3, add_smul,
    show (1 - 3 * a) ^ 2 / 4 = 1 / 4 * (1 - 3 * a) ^ 2 by ring, add_comm (Measure.dirac (-φ)),
    ← add_assoc, ← add_assoc]
  simp only [smul_add]
  abel
lemma toep_massR (ha : a ∈ Set.Icc (0 : ℝ) 1) (φ : ℝ) (i j : Fin k) :
    toep k (nu (massR a) (tref φ)) i j = 1 / 4 * (1 - 3 * a) ^ 2 +
      3 * a * (1 - a) * Real.cos (((i : ℝ) - j) * φ) +
      3 / 4 * (1 - a) ^ 2 * Real.cos (((i : ℝ) - j) * (2 * φ)) := by
  rw [toep_nu_apply (isMass_massR ha), sum_massR_one,
    sum_massR a fun w => Real.cos (((i : ℝ) - j) * ang w (tref φ)), (ang_tref φ).1,
    (ang_tref φ).2.1, (ang_tref φ).2.2, mul_neg, Real.cos_neg]
  ring

/-- `Λ_k(L)` for the measures of real idempotents under the reference rotations. -/
noncomputable def LamRS (k : ℕ) (L : ℝ) : ℝ :=
  sSup {l | ∃ φ ∈ Set.Icc 0 Real.pi, ∃ a ∈ Set.Icc (0 : ℝ) 1, Dref 1 φ ≤ L ∧
    l = lamMin (toep k (nu (massR a) (tref φ)))}

/-! ### The angle of a rotation of small defect -/

lemma Dref_one (φ : ℝ) : Dref 1 φ = (6 - 2 * Real.cos φ - 4 * Real.cos φ ^ 2) / 5 := by
  rw [Dref, Real.cos_two_mul]; push_cast; ring

/-- Proposition 11.3: for `0 ≤ φ ≤ π`, `Δ(r_φ) < 4/5` exactly when `φ < π/3`, and
`Δ_{π/3} = 4/5`. -/
theorem Dref_one_lt_iff (hφ : φ ∈ Set.Icc 0 Real.pi) :
    (Dref 1 φ < 4 / 5 ↔ φ < Real.pi / 3) ∧ Dref 1 (Real.pi / 3) = 4 / 5 := by
  have hpi := Real.pi_pos
  constructor
  · have h1 : Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith⟩
    rw [← Real.strictAntiOn_cos.lt_iff_gt h1 hφ, Real.cos_pi_div_three, Dref_one]
    have h2 := Real.neg_one_le_cos φ
    constructor
    · intro h
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg (by linarith : 0 ≤ Real.cos φ + 1)
        (by linarith : 0 ≤ 1 / 2 - Real.cos φ)]
    · intro h
      nlinarith [mul_pos (by linarith : 0 < Real.cos φ + 1) (by linarith : 0 < Real.cos φ - 1 / 2)]
  · rw [Dref_one, Real.cos_pi_div_three]; norm_num

/-- For `L < 4/5` a rotation of defect at most `L` turns by at most `φ_L`. -/
lemma le_phiL_of_lt (hL : L ∈ Set.Ico (0 : ℝ) (4 / 5)) : phiL 1 L ∈ Set.Icc 0 (Real.pi / 2) ∧
    Dref 1 (phiL 1 L) = L ∧ phiL 1 L < Real.pi / 3 ∧
    ∀ φ ∈ Set.Icc 0 Real.pi, Dref 1 φ ≤ L → φ ≤ phiL 1 L := by
  have hpi := Real.pi_pos
  have h0 : Dref 1 (Real.pi / 2) = 6 / 5 := by rw [Dref_pi_div_two]; norm_num
  obtain ⟨h1, h2⟩ := phiL_spec (d := 1) (L := L) ⟨hL.1, by rw [h0]; linarith [hL.2]⟩
  have h3 : ∀ φ ∈ Set.Icc 0 Real.pi, Dref 1 φ < 4 / 5 → φ < Real.pi / 3 :=
    fun φ hφ h => (Dref_one_lt_iff hφ).1.1 h
  refine ⟨h1, h2, h3 _ ⟨h1.1, by linarith [h1.2]⟩ (by rw [h2]; exact hL.2), fun φ hφ h => ?_⟩
  have h4 := h3 φ hφ (h.trans_lt hL.2)
  exact ((strictMonoOn_Dref 1).le_iff_le ⟨hφ.1, by linarith⟩ h1).1 (h.trans h2.ge)

lemma sin_facts (h0 : 0 < φ) (h1 : φ < Real.pi / 2) :
    0 < Real.sin (φ / 2) ∧ Real.sin (φ / 2) < Real.sin φ := by
  have hpi := Real.pi_pos
  exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h1.le (by linarith)⟩

/-- The Chebyshev bound for the real measures: `φ ≤ ψ ≤ π/2` gives `λ_{n+1} ≤ B_{n+1}(ψ)`. -/
lemma lamMin_massR_le (ha : a ∈ Set.Icc (0 : ℝ) 1) (h0 : 0 ≤ φ) (h1 : φ ≤ ψ)
    (h2 : ψ ≤ Real.pi / 2) (h3 : 0 < ψ) :
    lamMin (toep (n + 1) (nu (massR a) (tref φ))) ≤ B n ψ := by
  have hpi := Real.pi_pos
  have hm := isMass_massR ha
  have := nu_prob hm (tref φ)
  refine lamMin_le_B (nu_symm _ _) h3 (by linarith) ?_
  have hs : Real.sin φ ≤ Real.sin ψ := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h2 h1
  have hs1 : 0 ≤ Real.sin (φ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs2 : Real.sin (φ / 2) ≤ Real.sin φ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hp : ∀ x, x = φ ∨ x = 2 * φ → |Real.sin (x / 2)| ≤ Real.sin ψ ∧
      |Real.sin (-x / 2)| ≤ Real.sin ψ := by
    intro x hx
    rw [neg_div, Real.sin_neg, abs_neg, and_self]
    rcases hx with rfl | rfl
    · rw [abs_of_nonneg hs1]; exact hs2.trans hs
    · rw [mul_div_cancel_left₀ _ two_ne_zero, abs_of_nonneg (hs1.trans hs2)]; exact hs
  refine ae_nu (by simpa using (hs1.trans hs2).trans hs) fun w hw => ?_
  have hw' : w = (0, 0) ∨ w = (1, 0) ∨ w = (2, 0) := by
    have h4 : w ∈ planes .C := by by_contra hc; exact hw (hm.supp w hc)
    rw [planes_C] at h4; simpa using h4
  obtain ⟨e1, e2, e3⟩ := ang_tref φ
  rcases hw' with rfl | rfl | rfl
  · rw [e1]; have := hp φ (Or.inl rfl); rw [neg_neg]; exact this.symm
  · rw [e2]; have := hp φ (Or.inl rfl); rw [neg_neg]; exact this.symm
  · rw [e3]; exact hp _ (Or.inr rfl)

lemma LamRS_nonempty (hL : 0 ≤ L) (k : ℕ) : {l | ∃ φ ∈ Set.Icc 0 Real.pi,
    ∃ a ∈ Set.Icc (0 : ℝ) 1, Dref 1 φ ≤ L ∧
      l = lamMin (toep k (nu (massR a) (tref φ)))}.Nonempty :=
  ⟨_, 0, ⟨le_rfl, Real.pi_pos.le⟩, 0, ⟨le_rfl, zero_le_one⟩, by rwa [Dref_zero], rfl⟩

lemma le_LamRS (hk : 0 < k) (hφ : φ ∈ Set.Icc 0 Real.pi) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (h : Dref 1 φ ≤ L) : lamMin (toep k (nu (massR a) (tref φ))) ≤ LamRS k L := by
  refine le_csSup ⟨1, ?_⟩ ⟨φ, hφ, a, ha, h, rfl⟩
  rintro _ ⟨φ, -, a, ha, -, rfl⟩
  have := nu_prob (isMass_massR ha) (tref φ)
  exact lamMin_toep_le_one _ hk

/-- Theorem 1.3 for the real measures and `0 ≤ L < 4/5`. -/
theorem LamRS_le_B (hL : L ∈ Set.Ico (0 : ℝ) (4 / 5)) (hn : 1 ≤ n) :
    LamRS (n + 1) L ≤ B n (phiL 1 L) := by
  obtain ⟨h1, h2, h3, h4⟩ := le_phiL_of_lt hL
  refine csSup_le (LamRS_nonempty hL.1 _) ?_
  rintro _ ⟨φ, hφ, a, ha, hd, rfl⟩
  have h5 := h4 φ hφ hd
  rcases h1.1.eq_or_lt with h0 | h0
  · have h6 : φ = 0 := le_antisymm (h5.trans h0.ge) hφ.1
    rw [← h0, B_zero, h6]
    refine (lamMin_eq_zero_of_cos (isMass_massR ha) (by omega) fun w _ => ?_).le
    have h7 : tref 0 = 0 := by funext i; fin_cases i <;> simp [tref]
    rw [h7, ang_zero_right, Real.cos_zero]
  · exact lamMin_massR_le ha hφ.1 h5 h1.2 h0

end RotationSeparation
