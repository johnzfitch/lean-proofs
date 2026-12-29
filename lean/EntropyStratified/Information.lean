/-
"Entropy-Stratified Filesystem Reconstruction", Appendix A.2: why Theorem 4.2 uses the joint entropy
and not a sum of mutual informations, and the identity behind the hardness remark.

For two independent fair bits and their sum modulo 2, the mutual information that the second bit has
with the sum grows from `0` to `1` once the first bit is known, so the sum of mutual informations is
monotone but not submodular. For questions that each reveal some of `n` independent fair bits, the
joint entropy counts the bits that are revealed.
-/
import EntropyStratified.Questions
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.UniformOn

namespace EntropyStratified

open Finset MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Mutual information -/

section
variable {β γ δ : Type*} [Fintype β] [Fintype γ] [Fintype δ]

/-- Mutual information in bits, `I(f; g) = H(f) - H(f | g)`. -/
noncomputable def mutualInfo (P : Measure Ω) (f : Ω → β) (g : Ω → γ) : ℝ :=
  entropy P f - condEntropy P f g

/-- Conditional mutual information in bits, `I(f; g | h) = H(f | h) - H(f | g, h)`. -/
noncomputable def condMutualInfo (P : Measure Ω) (f : Ω → β) (g : Ω → γ) (h : Ω → δ) : ℝ :=
  condEntropy P f h - condEntropy P f (fun ω => (g ω, h ω))

/-- `I(f; g) = H(f) + H(g) - H(f, g)`. -/
lemma mutualInfo_eq {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace β]
    [MeasurableSingletonClass β] [MeasurableSpace γ] [MeasurableSingletonClass γ] {f : Ω → β}
    {g : Ω → γ} (hf : Measurable f) (hg : Measurable g) :
    mutualInfo P f g = entropy P f + entropy P g - entropy P (fun ω => (f ω, g ω)) := by
  rw [mutualInfo, chain_rule hf hg]; ring

end

/-- The alternative that Appendix A.2 discusses, `∑_j |C_j| I(X_j; X_S)`. -/
noncomputable def sumInfo {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ k, Fintype (α k)] (size : ι → ℕ) (P : Measure Ω) (X : ∀ k, Ω → α k) (S : Finset ι) : ℝ :=
  ∑ j, size j * mutualInfo P (X j) (joint X S)

/-- Appendix A.2: the sum of mutual informations is monotone. -/
theorem sumInfo_monotone {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ∀ k, Ω → α k} (hX : ∀ k, Measurable (X k))
    (size : ι → ℕ) : Monotone (sumInfo size P X) := fun S T hST => by
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact sub_le_sub_left (condEntropy_anti hX j hST) _

/-! ### Independent fair bits -/

lemma logb_two_pow (n : ℕ) : Real.logb 2 ((1 / 2 : ℝ) ^ n) = -n := by
  rw [one_div, inv_pow, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-- A variable that takes `2^n` values with equal probabilities has entropy `n`. -/
lemma entropy_uniform {β : Type*} [Fintype β] (P : Measure Ω) (f : Ω → β) {n : ℕ}
    (hc : Fintype.card β = 2 ^ n) (h : ∀ b, P.real (f ⁻¹' {b}) = (1 / 2) ^ n) :
    entropy P f = n := by
  rw [entropy]
  simp_rw [h, logb_two_pow]
  rw [sum_const, card_univ, hc, nsmul_eq_mul]
  push_cast
  rw [mul_neg, mul_neg, neg_neg, ← mul_assoc, ← mul_pow]
  norm_num

/-- A family of independent fair bits. -/
structure IsFairBits {I : Type*} (P : Measure Ω) (B : I → Ω → Bool) : Prop where
  meas : ∀ i, Measurable (B i)
  indep : iIndepFun B P
  fair : ∀ i b, P.real (B i ⁻¹' {b}) = 1 / 2

variable {I : Type*} {P : Measure Ω} [IsProbabilityMeasure P] {B : I → Ω → Bool}

omit [IsProbabilityMeasure P] in
/-- The bits with indices in `V` take each of the `2^|V|` values with probability `2^{-|V|}`. -/
lemma IsFairBits.prob_joint (h : IsFairBits P B) (V : Finset I) (u : V → Bool) :
    P.real (joint B V ⁻¹' {u}) = (1 / 2) ^ #V := by
  classical
  let s : I → Set Bool := fun i => if hi : i ∈ V then {u ⟨i, hi⟩} else Set.univ
  have e : joint B V ⁻¹' {u} = ⋂ i ∈ V, B i ⁻¹' s i := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    constructor
    · intro hu i hi
      simp only [s, hi, dite_true, Set.mem_singleton_iff]
      exact congrFun hu ⟨i, hi⟩
    · intro hu
      funext i
      have := hu i i.2
      simp only [s, i.2, dite_true, Set.mem_singleton_iff] at this
      exact this
  rw [e, measureReal_def,
    h.indep.measure_inter_preimage_eq_mul V fun i _ => (Set.toFinite _).measurableSet,
    ENNReal.toReal_prod, prod_congr rfl fun i hi => ?_, prod_const]
  have : s i = {u ⟨i, hi⟩} := by simp [s, hi]
  rw [this, ← measureReal_def, h.fair]

omit [IsProbabilityMeasure P] in
/-- `n` independent fair bits have entropy `n`. -/
lemma IsFairBits.entropy_joint [DecidableEq I] (h : IsFairBits P B) (V : Finset I) :
    entropy P (joint B V) = #V :=
  entropy_uniform P _ (by simp) (h.prob_joint V)

/-- Independent fair bits exist, for every finite index set. -/
theorem exists_fairBits (I : Type*) [Finite I] :
    ∃ P : Measure (I → Bool), IsProbabilityMeasure P ∧ IsFairBits P fun i ω => ω i := by
  have := Fintype.ofFinite I
  let ν : Measure Bool := uniformOn Set.univ
  have hν : ∀ b, ν.real {b} = 1 / 2 := by
    intro b
    rw [measureReal_def, uniformOn_univ]
    simp
  refine ⟨Measure.pi fun _ => ν, inferInstance, fun i => measurable_pi_apply i,
    iIndepFun_pi (X := fun _ b => b) fun _ => aemeasurable_id, fun i b => ?_⟩
  rw [← hν b, measureReal_def, measureReal_def]
  congr 1
  exact (measurePreserving_eval (fun _ => ν) i).measure_preimage
    (measurableSet_singleton b).nullMeasurableSet

omit [IsProbabilityMeasure P] in
/-- Appendix A.2: if question `k` reveals the bits with indices in `U k`, then the joint entropy of
a set of questions is the number of bits they reveal, `H(X_S) = |⋃_{k ∈ S} U_k|`. So maximizing it
over `|S| = L` is the maximum coverage problem. -/
theorem entropy_coverage {ι : Type*} [DecidableEq ι] [DecidableEq I] (h : IsFairBits P B)
    (U : ι → Finset I) (S : Finset ι) :
    entropy P (joint (fun k ω => joint B (U k) ω) S) = #(S.biUnion U) := by
  rw [← h.entropy_joint]
  have hc : ∀ i : S.biUnion U, ∃ k : S, (i : I) ∈ U k := fun i => by
    obtain ⟨k, hk, hi⟩ := mem_biUnion.1 i.2
    exact ⟨⟨k, hk⟩, hi⟩
  choose c hc using hc
  let φ : (S.biUnion U → Bool) → ∀ k : S, U k → Bool := fun x k i =>
    x ⟨i, mem_biUnion.2 ⟨k, k.2, i.2⟩⟩
  let ψ : (∀ k : S, U k → Bool) → S.biUnion U → Bool := fun y i => y (c i) ⟨i, hc i⟩
  have h1 : joint (fun k ω => joint B (U k) ω) S = φ ∘ joint B (S.biUnion U) := by
    funext ω k i; rfl
  have h2 : joint B (S.biUnion U) = ψ ∘ joint (fun k ω => joint B (U k) ω) S := by
    funext ω i; rfl
  exact entropy_eq_of_comp P φ ψ h1 h2

/-! ### The XOR example -/

section xor

variable {β γ δ : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype γ]
  [MeasurableSpace γ] [MeasurableSingletonClass γ] [Fintype δ] [MeasurableSpace δ]
  [MeasurableSingletonClass δ]

/-- Conditioning on either of two variables that determine each other is the same. -/
lemma condEntropy_congr {f : Ω → β} {g : Ω → γ} {g' : Ω → δ} (hf : Measurable f)
    (hg : Measurable g) (hg' : Measurable g') (φ : γ → δ) (ψ : δ → γ) (h1 : g' = φ ∘ g)
    (h2 : g = ψ ∘ g') : condEntropy P f g = condEntropy P f g' := by
  apply le_antisymm
  · rw [h1]; exact condEntropy_le_comp hf hg φ
  · rw [h2]; exact condEntropy_le_comp hf hg' ψ

/-- The three variables `X₁`, `X₂`, `X₁ ⊕ X₂` as functions of the pair `(X₁, X₂)`. -/
def xorFun : Fin 3 → Bool × Bool → Bool := ![Prod.fst, Prod.snd, fun p => xor p.1 p.2]

lemma xorFun_injective : ∀ i j, i ≠ j →
    Function.Injective fun p => (xorFun i p, xorFun j p) := by decide

variable {X₁ X₂ : Ω → Bool}

/-- `X₁`, `X₂` are independent fair bits. -/
structure IsFairPair (P : Measure Ω) (X₁ X₂ : Ω → Bool) : Prop where
  meas₁ : Measurable X₁
  meas₂ : Measurable X₂
  indep : IndepFun X₁ X₂ P
  fair₁ : ∀ b, P.real (X₁ ⁻¹' {b}) = 1 / 2
  fair₂ : ∀ b, P.real (X₂ ⁻¹' {b}) = 1 / 2

omit [IsProbabilityMeasure P] in
lemma IsFairBits.pair (h : IsFairBits P B) {i j : I} (hij : i ≠ j) :
    IsFairPair P (B i) (B j) :=
  ⟨h.meas i, h.meas j, h.indep.indepFun hij, h.fair i, h.fair j⟩

omit [IsProbabilityMeasure P] in
lemma IsFairPair.measurable (h : IsFairPair P X₁ X₂) (i : Fin 3) :
    Measurable fun ω => xorFun i (X₁ ω, X₂ ω) :=
  (measurable_of_countable (xorFun i)).comp (h.meas₁.prodMk h.meas₂)

omit [IsProbabilityMeasure P] in
lemma IsFairPair.prob (h : IsFairPair P X₁ X₂) (p : Bool × Bool) :
    P.real ((fun ω => (X₁ ω, X₂ ω)) ⁻¹' {p}) = (1 / 2) ^ 2 := by
  have e : (fun ω => (X₁ ω, X₂ ω)) ⁻¹' {p} = X₁ ⁻¹' {p.1} ∩ X₂ ⁻¹' {p.2} := by
    ext ω; simp [Prod.ext_iff]
  rw [e, measureReal_def, h.indep.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
    (measurableSet_singleton _), ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    h.fair₁, h.fair₂, sq]

omit [IsProbabilityMeasure P] in
/-- Any two of the three bits have joint entropy `2`. -/
lemma IsFairPair.entropy_pair (h : IsFairPair P X₁ X₂) {i j : Fin 3} (hij : i ≠ j) :
    entropy P (fun ω => (xorFun i (X₁ ω, X₂ ω), xorFun j (X₁ ω, X₂ ω))) = 2 := by
  rw [show (fun ω => (xorFun i (X₁ ω, X₂ ω), xorFun j (X₁ ω, X₂ ω))) =
    (fun p => (xorFun i p, xorFun j p)) ∘ fun ω => (X₁ ω, X₂ ω) from rfl,
    entropy_comp_injective P _ (xorFun_injective i j hij),
    entropy_uniform P _ (n := 2) (by simp) h.prob]
  norm_num

/-- Each of the three bits has entropy `1`. -/
lemma IsFairPair.entropy_single (h : IsFairPair P X₁ X₂) (i : Fin 3) :
    entropy P (fun ω => xorFun i (X₁ ω, X₂ ω)) = 1 := by
  have key : ∀ b, P.real ((fun ω => xorFun i (X₁ ω, X₂ ω)) ⁻¹' {b}) = (1 / 2) ^ 1 := by
    intro b
    have := sum_fiber (P := P) (h.meas₁.prodMk h.meas₂) (xorFun i) b
    rw [show (fun ω => xorFun i (X₁ ω, X₂ ω)) = xorFun i ∘ fun ω => (X₁ ω, X₂ ω) from rfl,
      ← this]
    simp_rw [h.prob]
    have hc : ∀ (i : Fin 3) (b : Bool), #{p | xorFun i p = b} = 2 := by decide
    rw [sum_const, hc]
    norm_num
  rw [entropy_uniform P _ (n := 1) (by simp) key]
  norm_num

/-- Two different bits among `X₁`, `X₂`, `X₁ ⊕ X₂` have no mutual information. -/
lemma IsFairPair.mutualInfo_eq_zero (h : IsFairPair P X₁ X₂) {i j : Fin 3} (hij : i ≠ j) :
    mutualInfo P (fun ω => xorFun i (X₁ ω, X₂ ω)) (fun ω => xorFun j (X₁ ω, X₂ ω)) = 0 := by
  rw [mutualInfo_eq (h.measurable i) (h.measurable j), h.entropy_pair hij, h.entropy_single,
    h.entropy_single]
  norm_num

/-- Appendix A.2, the XOR example: for independent fair bits `X₁`, `X₂` and `X₃ = X₁ ⊕ X₂`,
`I(X₃; X₂) = 0`, but `I(X₃; X₂ | X₁) = 1`. -/
theorem xor_information (h : IsFairPair P X₁ X₂) :
    mutualInfo P (fun ω => xor (X₁ ω) (X₂ ω)) X₂ = 0 ∧
      condMutualInfo P (fun ω => xor (X₁ ω) (X₂ ω)) X₂ X₁ = 1 := by
  refine ⟨h.mutualInfo_eq_zero (i := 2) (j := 1) (by decide), ?_⟩
  have h1 := chain_rule (P := P) (h.measurable 2) (h.measurable 0)
  rw [h.entropy_pair (by decide), h.entropy_single] at h1
  have h2 : condEntropy P (fun ω => xor (X₁ ω) (X₂ ω)) (fun ω => (X₂ ω, X₁ ω)) = 0 :=
    condEntropy_comp_self (h.meas₂.prodMk h.meas₁) fun p => xor p.2 p.1
  have h3 : condEntropy P (fun ω => xor (X₁ ω) (X₂ ω)) X₁ = 1 := by
    change condEntropy P (fun ω => xorFun 2 (X₁ ω, X₂ ω)) (fun ω => xorFun 0 (X₁ ω, X₂ ω)) = 1
    linarith
  rw [condMutualInfo, h2, h3, sub_zero]

/-- Appendix A.2: the sum of mutual informations is not submodular. For the three questions
`X₁`, `X₂`, `X₁ ⊕ X₂` it fails whenever the third component has at least one file. -/
theorem not_submodular_sumInfo (h : IsFairPair P X₁ X₂) (size : Fin 3 → ℕ) (hs : 0 < size 2) :
    ¬ Submodular (sumInfo size P ![X₁, X₂, fun ω => xor (X₁ ω) (X₂ ω)]) := by
  have hX : (![X₁, X₂, fun ω => xor (X₁ ω) (X₂ ω)] : Fin 3 → Ω → Bool) =
      fun i ω => xorFun i (X₁ ω, X₂ ω) := by
    funext i; fin_cases i <;> rfl
  rw [hX]
  set X : Fin 3 → Ω → Bool := fun i ω => xorFun i (X₁ ω, X₂ ω) with hXd
  have m := h.measurable
  have mS := fun S => measurable_joint (X := X) m S
  have e0 : ∀ j, mutualInfo P (X j) (joint X ∅) = 0 := by
    intro j
    have h1 := chain_rule (P := P) (m j) (mS ∅)
    have h2 : (fun ω => (X j ω, joint X ∅ ω)) =
        (fun b => (b, fun i : (∅ : Finset (Fin 3)) => absurd i.2 (notMem_empty _))) ∘ X j := by
      funext ω
      exact Prod.ext rfl (funext fun i => absurd i.2 (notMem_empty _))
    have h0 : entropy P (joint X ∅) = 0 := entropy_joint_empty P X
    rw [h0, zero_add] at h1
    rw [mutualInfo, ← h1, h2, entropy_comp_injective P _ fun a b h => (Prod.ext_iff.1 h).1,
      sub_self]
  have e1 : ∀ j k, mutualInfo P (X j) (joint X {k}) = if j = k then 1 else 0 := by
    intro j k
    have : condEntropy P (X j) (joint X {k}) = condEntropy P (X j) (X k) := by
      refine condEntropy_congr (m j) (mS _) (m k) (fun x => x ⟨k, mem_singleton_self k⟩)
        (fun b _ => b) rfl ?_
      funext ω i
      simp [joint, mem_singleton.1 i.2]
    rw [mutualInfo, this, ← mutualInfo]
    split_ifs with hjk
    · rw [hjk, mutualInfo, h.entropy_single]
      have := condEntropy_comp_self (P := P) (m k) id
      rw [Function.id_comp] at this
      rw [this, sub_zero]
    · exact h.mutualInfo_eq_zero hjk
  have e2 : ∀ j, mutualInfo P (X j) (joint X (insert 1 {0})) = 1 := by
    intro j
    have := no_information (P := P) (X := X) m j (insert 1 {0})
      (fun x => xorFun j (x ⟨0, by decide⟩, x ⟨1, by decide⟩)) fun ω => rfl
    rw [mutualInfo, this, h.entropy_single, sub_zero]
  intro hsub
  have := hsub ∅ {0} (empty_subset _) 1 (by decide)
  have e3 : ∀ j, mutualInfo P (X j) (joint X (insert 1 ∅)) = if j = 1 then 1 else 0 :=
    fun j => e1 j 1
  have hs' : (0 : ℝ) < size 2 := by exact_mod_cast hs
  simp only [sumInfo, Fin.sum_univ_three, e0, e2, e1, e3] at this
  norm_num at this
  linarith

end xor

end EntropyStratified
