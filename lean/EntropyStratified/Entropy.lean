/-
"Entropy-Stratified Filesystem Reconstruction", the facts about Shannon entropy that Section 4 uses:
the chain rule, that a function of a variable adds nothing to it, and that conditioning on more
reduces entropy.

The variables are measurable functions with finitely many values on an arbitrary probability space.
Conditioning on more is Jensen's inequality for `-x log x`.
-/
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ConditionalProbability

namespace EntropyStratified

open Finset MeasureTheory ProbabilityTheory

variable {Ω β γ δ : Type*} [MeasurableSpace Ω] [Fintype β] [Fintype γ] [Fintype δ]

/-- Shannon entropy in bits, `H(f) = -∑ P(f = b) log₂ P(f = b)`. -/
noncomputable def entropy (P : Measure Ω) (f : Ω → β) : ℝ :=
  -∑ b, P.real (f ⁻¹' {b}) * Real.logb 2 (P.real (f ⁻¹' {b}))

/-- Conditional entropy in bits, `H(f | g)`: the average over the values `c` of `g` of the entropy
of `f` under the conditional probability given `g = c`. -/
noncomputable def condEntropy (P : Measure Ω) (f : Ω → β) (g : Ω → γ) : ℝ :=
  ∑ c, P.real (g ⁻¹' {c}) * entropy P[|g ⁻¹' {c}] f

lemma entropy_eq (P : Measure Ω) (f : Ω → β) :
    entropy P f = (∑ b, Real.negMulLog (P.real (f ⁻¹' {b}))) / Real.log 2 := by
  rw [entropy, sum_div, ← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [Real.negMulLog, Real.logb]; ring

lemma entropy_nonneg (P : Measure Ω) (h1 : ∀ s, P.real s ≤ 1) (f : Ω → β) : 0 ≤ entropy P f := by
  rw [entropy_eq]
  exact div_nonneg (sum_nonneg fun b _ => Real.negMulLog_nonneg measureReal_nonneg (h1 _))
    (Real.log_nonneg one_le_two)

/-- An injective change of names of the values does not change the entropy. -/
lemma entropy_comp_injective (P : Measure Ω) (f : Ω → β) {e : β → γ}
    (he : Function.Injective e) : entropy P (e ∘ f) = entropy P f := by
  classical
  rw [entropy_eq, entropy_eq]
  congr 1
  have h : ∀ c ∉ univ.image e, Real.negMulLog (P.real ((e ∘ f) ⁻¹' {c})) = 0 := by
    intro c hc
    have : (e ∘ f) ⁻¹' {c} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      exact fun h => hc (mem_image.2 ⟨f ω, mem_univ _, h⟩)
    simp [this]
  rw [← sum_subset (subset_univ (univ.image e)) fun c _ hc => h c hc,
    sum_image fun a _ b _ hab => he hab]
  refine sum_congr rfl fun b _ => ?_
  have : (e ∘ f) ⁻¹' {e b} = f ⁻¹' {b} := by
    ext ω; simp [he.eq_iff]
  rw [this]

/-- Two variables that determine each other have the same entropy. -/
lemma entropy_eq_of_comp (P : Measure Ω) {f : Ω → β} {g : Ω → γ} (φ : γ → β) (ψ : β → γ)
    (h1 : f = φ ∘ g) (h2 : g = ψ ∘ f) : entropy P f = entropy P g := by
  have e1 : entropy P (fun ω => (f ω, g ω)) = entropy P f := by
    have : (fun ω => (f ω, g ω)) = (fun b => (b, ψ b)) ∘ f := by
      ext ω <;> simp [congrFun h2 ω]
    rw [this]; exact entropy_comp_injective P f fun a b h => (Prod.ext_iff.1 h).1
  have e2 : entropy P (fun ω => (f ω, g ω)) = entropy P g := by
    have : (fun ω => (f ω, g ω)) = (fun c => (φ c, c)) ∘ g := by
      ext ω <;> simp [congrFun h1 ω]
    rw [this]; exact entropy_comp_injective P g fun a b h => (Prod.ext_iff.1 h).2
  rw [← e1, e2]

lemma measureReal_cond (P : Measure Ω) {s : Set Ω} (hs : MeasurableSet s) (t : Set Ω) :
    P[|s].real t = P.real (s ∩ t) / P.real s := by
  rw [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv, measureReal_def,
    measureReal_def, div_eq_inv_mul]

variable {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ] [MeasurableSingletonClass γ]
  [MeasurableSpace δ] [MeasurableSingletonClass δ]

omit [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ] in
/-- The law of a function `h ∘ g` is the image of the law of `g`. -/
lemma sum_fiber [DecidableEq γ] {g : Ω → β} (hg : Measurable g) (h : β → γ) (c : γ) :
    ∑ b with h b = c, P.real (g ⁻¹' {b}) = P.real ((h ∘ g) ⁻¹' {c}) := by
  rw [sum_measureReal_preimage_singleton _ fun b _ => hg (measurableSet_singleton b)]
  congr 1
  ext ω; simp

omit [Fintype γ] in
lemma sum_pair {f : Ω → β} {g : Ω → γ} (hf : Measurable f) (hg : Measurable g) (c : γ) :
    ∑ b, P.real ((fun ω => (f ω, g ω)) ⁻¹' {(b, c)}) = P.real (g ⁻¹' {c}) := by
  classical
  have hd : (↑(univ : Finset β) : Set β).PairwiseDisjoint
      fun b => (fun ω => (f ω, g ω)) ⁻¹' {(b, c)} := by
    intro a _ b _ hab
    refine Set.disjoint_left.2 fun ω ha hb => hab ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at ha hb
    exact ha.1.symm.trans hb.1
  rw [← measureReal_biUnion_finset hd fun b _ => hf.prodMk hg (measurableSet_singleton _)]
  congr 1
  ext ω; simp

omit [Fintype β] [Fintype γ] [MeasurableSpace β] [MeasurableSingletonClass β]
  [MeasurableSpace γ] [MeasurableSingletonClass γ] in
lemma pair_le (f : Ω → β) (g : Ω → γ) (b : β) (c : γ) :
    P.real ((fun ω => (f ω, g ω)) ⁻¹' {(b, c)}) ≤ P.real (g ⁻¹' {c}) :=
  measureReal_mono fun ω h => by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at h ⊢; exact h.2

omit [Fintype β] [Fintype γ] [MeasurableSpace β] [MeasurableSingletonClass β]
  [MeasurableSpace γ] [MeasurableSingletonClass γ] in
/-- `P(g = c) · (P(f = b, g = c) / P(g = c)) = P(f = b, g = c)`, also when `P(g = c) = 0`. -/
lemma mul_div_pair (f : Ω → β) (g : Ω → γ) (b : β) (c : γ) :
    P.real (g ⁻¹' {c}) * (P.real ((fun ω => (f ω, g ω)) ⁻¹' {(b, c)}) / P.real (g ⁻¹' {c})) =
      P.real ((fun ω => (f ω, g ω)) ⁻¹' {(b, c)}) := by
  rcases eq_or_ne (P.real (g ⁻¹' {c})) 0 with h | h
  · have := pair_le (P := P) f g b c
    rw [h] at this
    rw [h, le_antisymm this measureReal_nonneg]; simp
  · field_simp

omit [Fintype γ] [MeasurableSpace β] [MeasurableSingletonClass β] [IsProbabilityMeasure P] in
lemma entropy_cond {g : Ω → γ} (hg : Measurable g) (f : Ω → β) (c : γ) :
    entropy P[|g ⁻¹' {c}] f = (∑ b, Real.negMulLog
      (P.real ((fun ω => (f ω, g ω)) ⁻¹' {(b, c)}) / P.real (g ⁻¹' {c}))) / Real.log 2 := by
  rw [entropy_eq]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  rw [measureReal_cond P (hg (measurableSet_singleton c))]
  congr 3
  ext ω; simp [and_comm]

/-- The chain rule, `H(f, g) = H(g) + H(f | g)`. -/
theorem chain_rule {f : Ω → β} {g : Ω → γ} (hf : Measurable f) (hg : Measurable g) :
    entropy P (fun ω => (f ω, g ω)) = entropy P g + condEntropy P f g := by
  rw [condEntropy, entropy_eq, entropy_eq P g]
  simp_rw [entropy_cond hg f, mul_div_assoc', ← sum_div]
  rw [← add_div]
  congr 1
  rw [Fintype.sum_prod_type_right, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  have h : ∀ b, Real.negMulLog (P.real ((fun ω => (f ω, g ω)) ⁻¹' {(b, c)})) =
      P.real ((fun ω => (f ω, g ω)) ⁻¹' {(b, c)}) / P.real (g ⁻¹' {c}) *
        Real.negMulLog (P.real (g ⁻¹' {c})) + P.real (g ⁻¹' {c}) * Real.negMulLog
          (P.real ((fun ω => (f ω, g ω)) ⁻¹' {(b, c)}) / P.real (g ⁻¹' {c})) := by
    intro b
    rw [← Real.negMulLog_mul, mul_div_pair]
  simp_rw [h]
  rw [sum_add_distrib, ← sum_mul, ← sum_div, sum_pair hf hg, ← mul_sum]
  rcases eq_or_ne (P.real (g ⁻¹' {c})) 0 with h0 | h0
  · simp [h0]
  · rw [div_self h0, one_mul]

omit [MeasurableSpace β] [MeasurableSingletonClass β] in
theorem condEntropy_nonneg {g : Ω → γ} (hg : Measurable g) (f : Ω → β) :
    0 ≤ condEntropy P f g := by
  refine sum_nonneg fun c _ => mul_nonneg measureReal_nonneg (entropy_nonneg _ (fun s => ?_) f)
  rw [measureReal_cond P (hg (measurableSet_singleton c))]
  exact div_le_one_of_le₀ (measureReal_mono Set.inter_subset_left) measureReal_nonneg

/-- What is a function of `g` has no entropy left once `g` is known. -/
theorem condEntropy_comp_self {g : Ω → γ} (hg : Measurable g) (φ : γ → β) :
    condEntropy P (φ ∘ g) g = 0 := by
  have hφ : Measurable (φ ∘ g) := (measurable_of_countable φ).comp hg
  have h := chain_rule (P := P) hφ hg
  have h2 : (fun ω => ((φ ∘ g) ω, g ω)) = (fun c => (φ c, c)) ∘ g := rfl
  rw [h2, entropy_comp_injective P g fun a b h => (Prod.ext_iff.1 h).2] at h
  linarith

/-- Conditioning on more reduces entropy: `H(f | g) ≤ H(f | h(g))`. The proof is Jensen's
inequality for `x ↦ -x log x`, for each value of `h(g)`. -/
theorem condEntropy_le_comp {f : Ω → β} {g : Ω → γ} (hf : Measurable f) (hg : Measurable g)
    (h : γ → δ) : condEntropy P f g ≤ condEntropy P f (h ∘ g) := by
  classical
  have hh : Measurable (h ∘ g) := (measurable_of_countable h).comp hg
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [condEntropy, condEntropy, ← sum_fiberwise univ h]
  refine sum_le_sum fun d _ => ?_
  simp_rw [entropy_cond hg f, entropy_cond hh f, mul_div_assoc', ← sum_div, mul_sum]
  rw [div_le_div_iff_of_pos_right hlog, sum_comm]
  refine sum_le_sum fun b _ => ?_
  rcases eq_or_ne (P.real ((h ∘ g) ⁻¹' {d})) 0 with h0 | h0
  · rw [h0, zero_mul]
    refine (sum_eq_zero fun c hc => ?_).le
    have hle := single_le_sum (f := fun c => P.real (g ⁻¹' {c})) (fun c _ => measureReal_nonneg) hc
    rw [sum_fiber hg h d, h0] at hle
    rw [le_antisymm hle measureReal_nonneg, zero_mul]
  · set q := P.real ((h ∘ g) ⁻¹' {d}) with hq
    have hq0 : 0 < q := lt_of_le_of_ne measureReal_nonneg h0.symm
    have hw : ∑ c with h c = d, P.real (g ⁻¹' {c}) / q = 1 := by
      rw [← sum_div, sum_fiber hg h d, div_self h0]
    have hJ := Real.concaveOn_negMulLog.le_map_sum (t := univ.filter fun c => h c = d)
      (w := fun c => P.real (g ⁻¹' {c}) / q)
      (p := fun c => P.real ((fun ω => (f ω, g ω)) ⁻¹' {(b, c)}) / P.real (g ⁻¹' {c}))
      (fun c _ => div_nonneg measureReal_nonneg hq0.le) hw
      (fun c _ => div_nonneg measureReal_nonneg measureReal_nonneg)
    simp only [smul_eq_mul] at hJ
    have e1 : ∑ c with h c = d, P.real (g ⁻¹' {c}) / q *
        (P.real ((fun ω => (f ω, g ω)) ⁻¹' {(b, c)}) / P.real (g ⁻¹' {c})) =
        P.real ((fun ω => (f ω, (h ∘ g) ω)) ⁻¹' {(b, d)}) / q := by
      have : ∀ c, P.real (g ⁻¹' {c}) / q *
          (P.real ((fun ω => (f ω, g ω)) ⁻¹' {(b, c)}) / P.real (g ⁻¹' {c})) =
          P.real ((fun ω => (f ω, g ω)) ⁻¹' {(b, c)}) / q := by
        intro c; rw [div_mul_eq_mul_div, mul_div_pair]
      simp_rw [this]
      rw [← sum_div]
      congr 1
      rw [← measureReal_biUnion_finset ?_ fun c _ => hf.prodMk hg (measurableSet_singleton _)]
      · congr 1
        ext ω; simp [and_comm]
      · intro a _ c _ hac
        refine Set.disjoint_left.2 fun ω ha hc => hac ?_
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at ha hc
        exact ha.2.symm.trans hc.2
    rw [e1] at hJ
    calc _ = q * ∑ c with h c = d, P.real (g ⁻¹' {c}) / q * Real.negMulLog
          (P.real ((fun ω => (f ω, g ω)) ⁻¹' {(b, c)}) / P.real (g ⁻¹' {c})) := by
          rw [mul_sum]
          refine sum_congr rfl fun c _ => ?_
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hJ hq0.le

end EntropyStratified
