/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra": the
polynomial algebra behind Propositions 3.8 and 7.1.

A triple of polynomials in three variables that is permuted by the permutations of the variables has
the form `p_i = c₀ + c₁ X_i + c₂ X_i²` with symmetric `c₀, c₁, c₂` (`exists_symmetric_coeff`). This
takes the place of Solomon's theorem in the proof of Proposition 7.1. The coefficients are divided
differences: `p_i - p_j` is divisible by `X_i - X_j`.
-/
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.GroupTheory.Perm.Fin

namespace AlbertPairChannels

open MvPolynomial

/-- A polynomial that vanishes for `d i = d j` is divisible by `X_i - X_j`. -/
lemma sub_dvd {p : MvPolynomial (Fin 3) ℝ} (i j : Fin 3)
    (h : ∀ d : Fin 3 → ℝ, d i = d j → eval d p = 0) : (X i - X j : MvPolynomial (Fin 3) ℝ) ∣ p := by
  classical
  let φ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
    aeval fun k => if k = j then X i else X k
  have h1 : φ p = 0 := by
    refine MvPolynomial.funext fun d => ?_
    rw [map_zero]
    have h2 : eval d (φ p) = eval (fun k => if k = j then d i else d k) p := by
      rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval, RingHom.coe_coe, RingHom.coe_coe,
        comp_aeval_apply]
      refine congrArg (fun v => aeval v p) (_root_.funext fun k => ?_)
      split_ifs <;> simp
    rw [h2]
    refine h _ ?_
    by_cases hij : i = j <;> simp [hij]
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  have h3 : (Ideal.Quotient.mkₐ ℝ (Ideal.span {(X i - X j : MvPolynomial (Fin 3) ℝ)})).comp φ =
      Ideal.Quotient.mkₐ ℝ _ := by
    refine MvPolynomial.algHom_ext fun k => ?_
    rw [AlgHom.comp_apply, aeval_X]
    split_ifs with hk
    · rw [hk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
      exact Ideal.subset_span rfl
    · rfl
  have h4 := DFunLike.congr_fun h3 p
  rw [AlgHom.comp_apply, h1, map_zero] at h4
  exact h4.symm

lemma X_sub_X_ne {i j : Fin 3} (h : i ≠ j) : (X i - X j : MvPolynomial (Fin 3) ℝ) ≠ 0 :=
  sub_ne_zero.2 fun h' => h (X_injective h')

/-- A triple of polynomials that is permuted by the permutations of the variables is
`c₀ + c₁ X_i + c₂ X_i²` with symmetric coefficients. -/
theorem exists_symmetric_coeff (p : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (h : ∀ (σ : Equiv.Perm (Fin 3)) (d : Fin 3 → ℝ) i, eval (d ∘ σ) (p i) = eval d (p (σ i))) :
    ∃ c : Fin 3 → MvPolynomial (Fin 3) ℝ, (∀ k, (c k).IsSymmetric) ∧
      ∀ i, p i = c 0 + c 1 * X i + c 2 * X i ^ 2 := by
  have hsw : ∀ (i j : Fin 3) (d : Fin 3 → ℝ), d i = d j → eval d (p i) = eval d (p j) := by
    intro i j d hd
    have h1 := h (Equiv.swap i j) d i
    have h2 : d ∘ Equiv.swap i j = d := by
      funext l
      rw [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with h3 h4
      · rw [h3, hd]
      · rw [h4, hd]
      · rfl
    rwa [h2, Equiv.swap_apply_left] at h1
  have hdiv : ∀ i j : Fin 3, ∃ q, p i - p j = (X i - X j) * q := fun i j =>
    sub_dvd i j fun d hd => by rw [map_sub, hsw i j d hd, sub_self]
  obtain ⟨a, ha⟩ := hdiv 0 1
  obtain ⟨b, hb⟩ := hdiv 0 2
  have hab : ∃ q, a - b = (X 1 - X 2) * q := by
    refine sub_dvd 1 2 fun d hd => ?_
    -- cancel the factor by a polynomial identity for the exchange of the two variables
    have key : rename (Equiv.swap (1 : Fin 3) 2) a = b := by
      refine mul_left_cancel₀ (X_sub_X_ne (i := 0) (j := 2) (by decide)) ?_
      rw [← hb]
      refine MvPolynomial.funext fun e => ?_
      have h1 := congrArg (eval (e ∘ Equiv.swap (1 : Fin 3) 2)) ha
      rw [map_sub, h, h, map_mul, map_sub, eval_X, eval_X] at h1
      rw [map_sub, map_mul, map_sub, eval_X, eval_X, eval_rename]
      exact h1.symm
    rw [map_sub, ← key, eval_rename]
    have h2 : d ∘ Equiv.swap (1 : Fin 3) 2 = d := by
      funext l
      fin_cases l
      · rfl
      · exact hd.symm
      · exact hd
    rw [h2, sub_self]
  obtain ⟨q, hq⟩ := hab
  -- the three coefficients
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = a - q * (X 0 + X 1) := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = p 0 - c1 * X 0 - q * X 0 ^ 2 := ⟨_, rfl⟩
  have hp : ∀ i, p i = c0 + c1 * X i + q * X i ^ 2 := by
    intro i
    fin_cases i
    · change p 0 = c0 + c1 * X 0 + q * X 0 ^ 2; rw [hc0]; ring
    · change p 1 = c0 + c1 * X 1 + q * X 1 ^ 2
      rw [hc0, hc1]; linear_combination -ha
    · change p 2 = c0 + c1 * X 2 + q * X 2 ^ 2
      rw [hc0, hc1]; linear_combination -hb + (X 0 - X 2) * hq
  have hv : (X 0 - X 1 : MvPolynomial (Fin 3) ℝ) * (X 0 - X 2) * (X 1 - X 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (X_sub_X_ne (by decide)) (X_sub_X_ne (by decide)))
      (X_sub_X_ne (by decide))
  have ev : ∀ d : Fin 3 → ℝ, ∀ i, eval d (p i) =
      eval d c0 + eval d c1 * d i + eval d q * d i ^ 2 := fun d i => by
    rw [hp i]; simp only [map_add, map_mul, map_pow, eval_X]
  have hsym : ∀ (σ : Equiv.Perm (Fin 3)) (d : Fin 3 → ℝ),
      (d 0 - d 1) * (d 0 - d 2) * (d 1 - d 2) ≠ 0 → eval (d ∘ σ) q = eval d q ∧
        eval (d ∘ σ) c1 = eval d c1 ∧ eval (d ∘ σ) c0 = eval d c0 := by
    intro σ d hd
    have h01 : d 0 - d 1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hd)
    have h02 : d 0 - d 2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hd)
    have h12 : d 1 - d 2 ≠ 0 := right_ne_zero_of_mul hd
    have e : ∀ i, eval (d ∘ σ) c0 + eval (d ∘ σ) c1 * d i + eval (d ∘ σ) q * d i ^ 2 =
        eval d c0 + eval d c1 * d i + eval d q * d i ^ 2 := fun i => by
      have h1 := h σ d (σ.symm i)
      rw [ev, ev, Function.comp_apply, Equiv.apply_symm_apply] at h1
      exact h1
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have f1 : eval (d ∘ σ) c1 + eval (d ∘ σ) q * (d 0 + d 1) =
        eval d c1 + eval d q * (d 0 + d 1) := by
      refine mul_left_cancel₀ h01 ?_; linear_combination e0 - e1
    have f2 : eval (d ∘ σ) c1 + eval (d ∘ σ) q * (d 0 + d 2) =
        eval d c1 + eval d q * (d 0 + d 2) := by
      refine mul_left_cancel₀ h02 ?_; linear_combination e0 - e2
    have f3 : eval (d ∘ σ) q = eval d q := by
      refine mul_left_cancel₀ h12 ?_; linear_combination f1 - f2
    have f4 : eval (d ∘ σ) c1 = eval d c1 := by rw [f3] at f1; linarith
    exact ⟨f3, f4, by rw [f3, f4] at e0; linarith⟩
  have hsym' : ∀ c : MvPolynomial (Fin 3) ℝ, (∀ (σ : Equiv.Perm (Fin 3)) (d : Fin 3 → ℝ),
      (d 0 - d 1) * (d 0 - d 2) * (d 1 - d 2) ≠ 0 → eval (d ∘ σ) c = eval d c) →
      c.IsSymmetric := by
    intro c hc σ
    refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right hv)
    refine MvPolynomial.funext fun d => ?_
    rw [map_mul, map_sub, eval_rename, map_zero]
    simp only [map_mul, map_sub, eval_X]
    by_cases hd : (d 0 - d 1) * (d 0 - d 2) * (d 1 - d 2) = 0
    · rw [hd, mul_zero]
    · rw [hc σ d hd, sub_self, zero_mul]
  refine ⟨![c0, c1, q], fun k => ?_, hp⟩
  fin_cases k
  · exact hsym' _ fun σ d hd => (hsym σ d hd).2.2
  · exact hsym' _ fun σ d hd => (hsym σ d hd).2.1
  · exact hsym' _ fun σ d hd => (hsym σ d hd).1

/-- A symmetric polynomial is a polynomial in the elementary symmetric functions. -/
theorem exists_esymm {p : MvPolynomial (Fin 3) ℝ} (h : p.IsSymmetric) :
    ∃ g : MvPolynomial (Fin 3) ℝ, ∀ d : Fin 3 → ℝ, eval d p =
      eval ![d 0 + d 1 + d 2, d 0 * d 1 + d 0 * d 2 + d 1 * d 2, d 0 * d 1 * d 2] g := by
  obtain ⟨g, hg⟩ := esymmAlgHom_surjective (σ := Fin 3) ℝ (n := 3) (by simp) ⟨p, h⟩
  have h2 := congrArg Subtype.val hg
  rw [esymmAlgHom_apply] at h2
  exact ⟨g, fun d => by rw [← show _ = p from h2]; exact eval_esymm d g⟩
where
  eval_esymm (d : Fin 3 → ℝ) (g : MvPolynomial (Fin 3) ℝ) :
      eval d (aeval (fun i : Fin 3 => esymm (Fin 3) ℝ (i + 1)) g) =
      eval ![d 0 + d 1 + d 2, d 0 * d 1 + d 0 * d 2 + d 1 * d 2, d 0 * d 1 * d 2] g := by
    rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval, RingHom.coe_coe, RingHom.coe_coe,
      comp_aeval_apply]
    refine congrArg (fun v => aeval v g) (_root_.funext fun i => ?_)
    have e2 : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) =
        {{0, 1}, {0, 2}, {1, 2}} := by decide
    have e3 : (Finset.powersetCard 3 (Finset.univ : Finset (Fin 3))) = {{0, 1, 2}} := by decide
    fin_cases i
    · simp [Fin.sum_univ_three]
    · simp only [esymm, Fin.mk_one, Nat.reduceAdd, e2]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [add_assoc]
    · simp [esymm, e3, mul_assoc]

/-- The values of the elementary symmetric functions determine a polynomial. -/
theorem esymm_injective {g : MvPolynomial (Fin 3) ℝ} (h : ∀ d : Fin 3 → ℝ,
    eval ![d 0 + d 1 + d 2, d 0 * d 1 + d 0 * d 2 + d 1 * d 2, d 0 * d 1 * d 2] g = 0) : g = 0 := by
  refine esymmAlgHom_injective (σ := Fin 3) ℝ (n := 3) (by simp) (Subtype.ext ?_)
  rw [esymmAlgHom_apply, map_zero]
  refine MvPolynomial.funext fun d => ?_
  rw [exists_esymm.eval_esymm, h]; exact (map_zero _).symm

/-! ### The number of monomials -/

/-- The polynomials in two variables of the degrees `2` and `3` that are homogeneous of degree
`n`. -/
noncomputable abbrev WH (n : ℕ) : Submodule ℝ (MvPolynomial (Fin 2) ℝ) :=
  weightedHomogeneousSubmodule ℝ ![2, 3] n

/-- The dimension of `WH n` is the number of the pairs `(i, j)` with `2 i + 3 j = n`. -/
theorem finrank_WH (n : ℕ) : Module.finrank ℝ (WH n) =
    ((Finset.range (n + 1)).filter fun j => 3 * j ≤ n ∧ (n - 3 * j) % 2 = 0).card := by
  have hw : ∀ d : Fin 2 →₀ ℕ, Finsupp.weight ![2, 3] d = 2 * d 0 + 3 * d 1 := fun d => by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp; ring
  rw [WH, weightedHomogeneousSubmodule_eq_finsupp_supported, ← Nat.card_eq_finsetCard]
  refine (Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ
    {d : Fin 2 →₀ ℕ | Finsupp.weight ![2, 3] d = n})).trans ?_
  refine Nat.card_congr
    { toFun := fun d => ⟨d.1 1, ?_⟩
      invFun := fun j => ⟨Finsupp.equivFunOnFinite.symm ![(n - 3 * j.1) / 2, j.1], ?_⟩
      left_inv := fun d => ?_
      right_inv := fun j => rfl }
  · have h := d.2
    rw [Set.mem_ofPred_eq, hw] at h
    rw [Finset.mem_filter, Finset.mem_range]
    omega
  · have h := j.2
    rw [Finset.mem_filter, Finset.mem_range] at h
    rw [Set.mem_ofPred_eq, hw]
    change 2 * ((n - 3 * j.1) / 2) + 3 * j.1 = n
    omega
  · have h := d.2
    rw [Set.mem_ofPred_eq, hw] at h
    refine Subtype.ext (Finsupp.ext fun i => ?_)
    fin_cases i
    · change (n - 3 * d.1 1) / 2 = d.1 0
      omega
    · rfl

/-- The two numbers of monomials for Proposition 7.1 have the sum `⌊(k + 2) / 3⌋`. -/
theorem finrank_WH_add (n : ℕ) :
    Module.finrank ℝ (WH (n + 1)) + Module.finrank ℝ (WH n) = (n + 4) / 3 := by
  rw [finrank_WH, finrank_WH, ← Finset.card_range ((n + 4) / 3), ← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    omega
  · rw [Finset.disjoint_left]
    intro j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega

end AlbertPairChannels
