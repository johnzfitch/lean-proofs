/-
"Softmax Beyond the Simplex", Proposition 9.26: when a layer has a noncontextual model.

A noncontextual model of a set `R` of probe states and a set `𝓔` of effects is given as in the text
before the proposition: a measurable space `Λ`, a probability measure `μ_ρ` for each state and a
response function `ξ_E : Λ → [0,1]` for each effect, with `⟨ρ, E⟩ = ∫ ξ_E dμ_ρ`; the linear
relations among the states hold among the `μ_ρ`, those among the effects hold among the `ξ_E`, and
`ξ_e = 1`.

(a) and (b) follow the paper. In (c) the paper averages `x ↦ ⟨x, c⟩ c` over the primitive
idempotents with the invariant probability measure. Here the average is the point of least
Hilbert-Schmidt norm of the convex hull `𝒦` of these operators; `𝒦` is compact by Carathéodory's
theorem and invariant under `Aut(J)`, the least point is unique, so it is invariant, and it is a
finite convex combination.
-/
import GibbsChart.Kernels
import GibbsChart.Frameless
import GibbsChart.Variational
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real

namespace GibbsChart

open scoped InnerProductSpace Topology ENNReal
open Finset Module MeasureTheory

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]

/-! ### Noncontextual models -/

/-- A noncontextual model, over the measurable space `Λ`, of the probe states `R` and the effects
`𝓔`. A linear relation is a finite family of members with real coefficients and sum zero; the unit
`e` counts as an effect. -/
structure NoncontextualModel (R 𝓔 : Set J) (Λ : Type*) [MeasurableSpace Λ] where
  /-- the probability measure of a state -/
  μ : J → Measure Λ
  /-- the response function of an effect -/
  ξ : J → Λ → ℝ
  prob : ∀ ρ ∈ R, IsProbabilityMeasure (μ ρ)
  meas : ∀ E ∈ insert e 𝓔, Measurable (ξ E)
  mem_Icc : ∀ E ∈ insert e 𝓔, ∀ l, ξ E l ∈ Set.Icc (0 : ℝ) 1
  repr : ∀ ρ ∈ R, ∀ E ∈ insert e 𝓔, ⟪ρ, E⟫_ℝ = ∫ l, ξ E l ∂(μ ρ)
  rel_state : ∀ (n : ℕ) (x : Fin n → J) (a : Fin n → ℝ), (∀ i, x i ∈ R) → ∑ i, a i • x i = 0 →
    ∀ A, MeasurableSet A → ∑ i, a i * (μ (x i)).real A = 0
  rel_effect : ∀ (n : ℕ) (x : Fin n → J) (a : Fin n → ℝ), (∀ i, x i ∈ insert e 𝓔) →
    ∑ i, a i • x i = 0 → ∀ l, ∑ i, a i * ξ (x i) l = 0
  unit : ∀ l, ξ e l = 1

/-- The inequality of Proposition 9.26(a) for a noncontextual model: if `ρ₊ + ρ₋ = σ₊ + σ₋`, then
`⟨ρ₊ - ρ₋, c + c'⟩ + ⟨σ₊ - σ₋, c - c'⟩ ≤ 2`. -/
theorem NoncontextualModel.bound {R 𝓔 : Set J} {Λ : Type*} [MeasurableSpace Λ]
    (M : NoncontextualModel R 𝓔 Λ) {c c' ρ₁ ρ₂ σ₁ σ₂ : J} (hc : c ∈ 𝓔) (hc' : c' ∈ 𝓔)
    (h₁ : ρ₁ ∈ R) (h₂ : ρ₂ ∈ R) (h₃ : σ₁ ∈ R) (h₄ : σ₂ ∈ R) (h : ρ₁ + ρ₂ = σ₁ + σ₂) :
    ⟪ρ₁ - ρ₂, c + c'⟫_ℝ + ⟪σ₁ - σ₂, c - c'⟫_ℝ ≤ 2 := by
  have p₁ := M.prob _ h₁
  have p₂ := M.prob _ h₂
  have p₃ := M.prob _ h₃
  have p₄ := M.prob _ h₄
  have hν : M.μ ρ₁ + M.μ ρ₂ = M.μ σ₁ + M.μ σ₂ := by
    refine Measure.ext fun A hA => ?_
    have e1 := M.rel_state 4 ![ρ₁, ρ₂, σ₁, σ₂] ![1, 1, -1, -1]
      (by intro i; fin_cases i <;> assumption)
      (by simp only [Fin.sum_univ_four, Matrix.cons_val]; rw [one_smul, one_smul, h]; module) A hA
    simp only [Fin.sum_univ_four, Matrix.cons_val] at e1
    rw [← measureReal_eq_measureReal_iff, measureReal_add_apply, measureReal_add_apply]
    linarith
  have m1 := M.meas c (Set.mem_insert_of_mem _ hc)
  have m2 := M.meas c' (Set.mem_insert_of_mem _ hc')
  have b1 := M.mem_Icc c (Set.mem_insert_of_mem _ hc)
  have b2 := M.mem_Icc c' (Set.mem_insert_of_mem _ hc')
  set ξ := M.ξ c with hξ
  set ξ' := M.ξ c' with hξ'
  have hi : ∀ (ν : Measure Λ) [IsFiniteMeasure ν] (f : Λ → ℝ), Measurable f →
      (∀ l, |f l| ≤ 1) → Integrable f ν := fun ν _ f hf hb =>
    Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)
  have ib : ∀ (ν : Measure Λ) [IsFiniteMeasure ν], Integrable ξ ν := fun ν _ =>
    hi ν ξ m1 fun l => abs_le.2 ⟨by linarith [(b1 l).1], (b1 l).2⟩
  have ib' : ∀ (ν : Measure Λ) [IsFiniteMeasure ν], Integrable ξ' ν := fun ν _ =>
    hi ν ξ' m2 fun l => abs_le.2 ⟨by linarith [(b2 l).1], (b2 l).2⟩
  have hf : ∀ l, |ξ l + ξ' l - 1| ≤ 1 ∧ |ξ l - ξ' l| ≤ 1 ∧
      |ξ l + ξ' l - 1| + |ξ l - ξ' l| ≤ 1 := fun l => by
    obtain ⟨a1, a2⟩ := b1 l
    obtain ⟨a3, a4⟩ := b2 l
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    rcases abs_cases (ξ l + ξ' l - 1) with h | h <;> rcases abs_cases (ξ l - ξ' l) with h' | h' <;>
      linarith [h.1, h'.1]
  set f := fun l => ξ l + ξ' l - 1 with hf'
  set g := fun l => ξ l - ξ' l with hg'
  have mf : Measurable f := (m1.add m2).sub_const 1
  have mg : Measurable g := m1.sub m2
  have e1 : ∀ ρ ∈ R, ⟪ρ, c + c'⟫_ℝ = ∫ l, f l ∂(M.μ ρ) + 1 := fun ρ hρ => by
    have := M.prob _ hρ
    rw [inner_add_right, M.repr ρ hρ c (Set.mem_insert_of_mem _ hc),
      M.repr ρ hρ c' (Set.mem_insert_of_mem _ hc')]
    change ∫ l, ξ l ∂(M.μ ρ) + ∫ l, ξ' l ∂(M.μ ρ) = ∫ l, ((fun l => ξ l + ξ' l) l - 1) ∂(M.μ ρ) + 1
    rw [integral_sub (f := fun l => ξ l + ξ' l) ((ib _).add (ib' _)) (integrable_const _),
      integral_add (ib _) (ib' _)]
    simp
  have e2 : ∀ ρ ∈ R, ⟪ρ, c - c'⟫_ℝ = ∫ l, g l ∂(M.μ ρ) := fun ρ hρ => by
    have := M.prob _ hρ
    rw [inner_sub_right, M.repr ρ hρ c (Set.mem_insert_of_mem _ hc),
      M.repr ρ hρ c' (Set.mem_insert_of_mem _ hc')]
    exact (integral_sub (ib _) (ib' _)).symm
  -- the difference of two integrals is at most the integral of the absolute value over the sum
  have key : ∀ (ν ν' : Measure Λ) [IsFiniteMeasure ν] [IsFiniteMeasure ν'] (u : Λ → ℝ),
      Measurable u → (∀ l, |u l| ≤ 1) →
        ∫ l, u l ∂ν - ∫ l, u l ∂ν' ≤ ∫ l, |u l| ∂(ν + ν') := fun ν ν' _ _ u hu hb => by
    have i1 := hi ν u hu hb
    have i2 := hi ν' u hu hb
    rw [integral_add_measure i1.abs i2.abs]
    have t1 := (le_abs_self _).trans (abs_integral_le_integral_abs (f := u) (μ := ν))
    have t2 := (neg_le_abs _).trans (abs_integral_le_integral_abs (f := u) (μ := ν'))
    linarith
  have k1 := key (M.μ ρ₁) (M.μ ρ₂) f mf fun l => (hf l).1
  have k2 := key (M.μ σ₁) (M.μ σ₂) g mg fun l => (hf l).2.1
  rw [← hν] at k2
  have k3 : ∫ l, |f l| ∂(M.μ ρ₁ + M.μ ρ₂) + ∫ l, |g l| ∂(M.μ ρ₁ + M.μ ρ₂) ≤ 2 := by
    rw [← integral_add (hi _ f mf fun l => (hf l).1).abs (hi _ g mg fun l => (hf l).2.1).abs]
    refine (integral_mono ((hi _ f mf fun l => (hf l).1).abs.add
      (hi _ g mg fun l => (hf l).2.1).abs) (integrable_const 1) fun l => (hf l).2.2).trans_eq ?_
    rw [integral_const, smul_eq_mul, mul_one, measureReal_add_apply]
    simp; norm_num
  rw [inner_sub_left, inner_sub_left, e1 _ h₁, e1 _ h₂, e2 _ h₃, e2 _ h₄]
  linarith

/-! ### Two primitive idempotents -/

/-- `v = a p + b q` with orthogonal primitive idempotents `p, q`: for `a, b ≠ 0`, `a ≠ b`, these are
the only nonzero eigenvalues of `v`, both are simple, and `p, q` are their spectral idempotents. -/
structure TwoSpectral (v : J) (a b : ℝ) (p q : J) : Prop where
  prim₁ : IsPrim p
  prim₂ : IsPrim q
  orth : p ∘ⱼ q = 0
  eq : v = a • p + b • q

/-- The two idempotents are determined by `v`. -/
lemma TwoSpectral.unique {v p q p' q' : J} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (h : TwoSpectral v a b p q) (h' : TwoSpectral v a b p' q') : p = p' ∧ q = q' := by
  have h1 : ∀ {p q : J}, TwoSpectral v a b p q → v ∘ⱼ v = a ^ 2 • p + b ^ 2 • q := by
    intro p q h
    have e1 : q ∘ⱼ p = 0 := by rw [jcomm, h.orth]
    rw [h.eq]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, h.prim₁.sq, h.prim₂.sq,
      h.orth, e1, smul_zero, add_zero, zero_add]
    module
  have h2 : a • p + b • q = a • p' + b • q' := h.eq.symm.trans h'.eq
  have h3 : a ^ 2 • p + b ^ 2 • q = a ^ 2 • p' + b ^ 2 • q' := (h1 h).symm.trans (h1 h')
  have h4 : (a * (a - b)) • p = (a * (a - b)) • p' := by
    linear_combination (norm := module) h3 - b • h2
  have h5 : (b * (b - a)) • q = (b * (b - a)) • q' := by
    linear_combination (norm := module) h3 - a • h2
  exact ⟨smul_right_injective J (mul_ne_zero ha (sub_ne_zero.2 hab)) h4,
    smul_right_injective J (mul_ne_zero hb (sub_ne_zero.2 hab.symm)) h5⟩

variable [FiniteDimensional ℝ J] [TraceForm J]

/-- The products of `v = c + c'` and `k = c - c'` for primitive idempotents with `⟨c, c'⟩ = t`. -/
lemma two_prim_identities {c c' : J} (hc : IsPrim c) (hc' : IsPrim c') {t : ℝ}
    (ht : ⟪c, c'⟫_ℝ = t) :
    (c - c') ∘ⱼ (c - c') = (2 : ℝ) • (c + c') - (c + c') ∘ⱼ (c + c') ∧
      (c + c') ∘ⱼ ((c + c') ∘ⱼ (c + c')) =
        (2 : ℝ) • ((c + c') ∘ⱼ (c + c')) - (1 - t) • (c + c') ∧
      (c - c') ∘ⱼ ((c - c') ∘ⱼ (c - c')) = (1 - t) • (c - c') := by
  set w := c ∘ⱼ c' with hw
  have hw' : c' ∘ⱼ c = w := jcomm _ _
  have h1 : c ∘ⱼ w = (1 / 2 : ℝ) • (w + t • c) := by
    have := hc.P_apply_eq c'
    rw [P_apply, hc.sq, real_inner_comm, ht, ← hw] at this
    linear_combination (norm := module) (1 / 2 : ℝ) • this
  have h2 : c' ∘ⱼ w = (1 / 2 : ℝ) • (w + t • c') := by
    have := hc'.P_apply_eq c
    rw [P_apply, hc'.sq, ht, hw'] at this
    linear_combination (norm := module) (1 / 2 : ℝ) • this
  have hv : (c + c') ∘ⱼ (c + c') = c + c' + (2 : ℝ) • w := by
    simp only [map_add, LinearMap.add_apply, hc.sq, hc'.sq, hw', ← hw]; module
  have hk : (c - c') ∘ⱼ (c - c') = c + c' - (2 : ℝ) • w := by
    simp only [map_sub, LinearMap.sub_apply, hc.sq, hc'.sq, hw', ← hw]; module
  refine ⟨by rw [hk, hv]; module, ?_, ?_⟩
  · rw [hv]
    simp only [map_add, LinearMap.add_apply, map_smul, hc.sq, hc'.sq, hw', ← hw, h1, h2]
    module
  · rw [hk]
    simp only [map_add, map_sub, LinearMap.sub_apply, map_smul, hc.sq, hc'.sq, hw', ← hw,
      h1, h2]
    module

/-- An element whose eigenvalues are among `0, a, b`, with `tr v = a + b` and `tr v² = a² + b²`,
where `a ≠ b` are nonzero, has `a` and `b` as simple eigenvalues. -/
lemma exists_twoSpectral {v : J} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (h : v ∘ⱼ (v ∘ⱼ v) = (a + b) • (v ∘ⱼ v) - (a * b) • v) (h1 : tr v = a + b)
    (h2 : tr (v ∘ⱼ v) = a ^ 2 + b ^ 2) :
    (∃ p q, TwoSpectral v a b p q) ∧ (spec v).filter (· ≠ 0) = {a, b} := by
  classical
  obtain ⟨n, F, s, rfl⟩ := exists_frame v
  have h3 : ∀ i, s i = 0 ∨ s i = a ∨ s i = b := fun i => by
    rw [F.diag_mul, F.diag_mul, ← F.diag_smul, ← F.diag_smul, ← F.diag_sub] at h
    have e1 := congrFun (F.diag_injective h) i
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1
    have e2 : s i * ((s i - a) * (s i - b)) = 0 := by linear_combination e1
    rcases mul_eq_zero.1 e2 with e3 | e3
    · exact Or.inl e3
    · rcases mul_eq_zero.1 e3 with e4 | e4
      · exact Or.inr (Or.inl (sub_eq_zero.1 e4))
      · exact Or.inr (Or.inr (sub_eq_zero.1 e4))
  set A := univ.filter fun i => s i = a with hA
  set B := univ.filter fun i => s i = b with hB
  have h4 : ∀ f : ℝ → ℝ, f 0 = 0 → ∑ i, f (s i) = #A * f a + #B * f b := fun f hf => by
    have e1 : ∀ i, f (s i) = (if s i = a then f a else 0) + if s i = b then f b else 0 := by
      intro i
      rcases h3 i with e | e | e
      · rw [e, hf]; simp [ha.symm, hb.symm]
      · rw [e]; simp [hab]
      · rw [e]; simp [hab.symm]
    rw [sum_congr rfl fun i _ => e1 i, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const,
      sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h5 : (#A : ℝ) * a + #B * b = a + b := by
    rw [← h1, F.tr_diag]; exact (h4 id rfl).symm
  have h6 : (#A : ℝ) * a ^ 2 + #B * b ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← h2, F.diag_mul, F.tr_diag]
    refine (h4 (fun x => x ^ 2) (by simp)).symm.trans (sum_congr rfl fun i _ => ?_)
    rw [Pi.mul_apply, sq]
  have h7 : #A = 1 := by
    have e1 : ((#A : ℝ) - 1) * (a * (a - b)) = 0 := by linear_combination h6 - b * h5
    have e2 := (mul_eq_zero.1 e1).resolve_right (mul_ne_zero ha (sub_ne_zero.2 hab))
    exact_mod_cast sub_eq_zero.1 e2
  have h8 : #B = 1 := by
    have e1 : ((#B : ℝ) - 1) * (b * (b - a)) = 0 := by linear_combination h6 - a * h5
    have e2 := (mul_eq_zero.1 e1).resolve_right (mul_ne_zero hb (sub_ne_zero.2 hab.symm))
    exact_mod_cast sub_eq_zero.1 e2
  obtain ⟨i, hi⟩ := card_eq_one.1 h7
  obtain ⟨j, hj⟩ := card_eq_one.1 h8
  have hi' : ∀ k, s k = a ↔ k = i := fun k => by
    simpa [hA] using Finset.ext_iff.1 hi k
  have hj' : ∀ k, s k = b ↔ k = j := fun k => by
    simpa [hB] using Finset.ext_iff.1 hj k
  have hij : i ≠ j := fun h => hab (((hi' i).2 rfl).symm.trans ((hj' i).2 h))
  refine ⟨⟨F.c i, F.c j, F.prim i, F.prim j, F.orth i j hij, ?_⟩, ?_⟩
  swap
  · have e1 : (univ.filter fun k => s k ≠ 0) = {i, j} := by
      ext k
      rw [mem_filter, mem_insert, mem_singleton, ← hi', ← hj']
      refine ⟨fun h => (h3 k).resolve_left h.2, fun h => ⟨mem_univ _, ?_⟩⟩
      rcases h with h | h <;> rw [h] <;> assumption
    have e2 : ((univ : Finset (Fin n)).val.map s).filter (· ≠ 0) =
        (univ.filter fun k => s k ≠ 0).val.map s := Multiset.filter_map ..
    rw [spec_diag, e2, e1, insert_val_of_notMem (by simpa using hij), Multiset.map_cons,
      singleton_val, Multiset.map_singleton, (hi' i).2 rfl, (hj' j).2 rfl]
    rfl
  rw [F.diag_def, ← sum_subset (subset_univ {i, j}) fun k _ hk => ?_, sum_pair hij, (hi' i).2 rfl,
    (hj' j).2 rfl]
  simp only [mem_insert, mem_singleton, not_or] at hk
  rcases h3 k with e | e | e
  · rw [e, zero_smul]
  · exact absurd ((hi' k).1 e) hk.1
  · exact absurd ((hj' k).1 e) hk.2

/-- Proposition 9.26(a), the spectra: for primitive idempotents `c, c'` with `t = ⟨c, c'⟩ ∈ (0,1)`,
`c + c'` has the simple eigenvalues `1 ± √t` and `c - c'` the simple eigenvalues `±√(1-t)`; the
other eigenvalues are zero. -/
theorem two_prim_spectra {c c' : J} (hc : IsPrim c) (hc' : IsPrim c') (h0 : 0 < ⟪c, c'⟫_ℝ)
    (h1 : ⟪c, c'⟫_ℝ < 1) :
    ((∃ p q, TwoSpectral (c + c') (1 + √⟪c, c'⟫_ℝ) (1 - √⟪c, c'⟫_ℝ) p q) ∧
        (spec (c + c')).filter (· ≠ 0) = {1 + √⟪c, c'⟫_ℝ, 1 - √⟪c, c'⟫_ℝ}) ∧
      (∃ p q, TwoSpectral (c - c') (√(1 - ⟪c, c'⟫_ℝ)) (-√(1 - ⟪c, c'⟫_ℝ)) p q) ∧
        (spec (c - c')).filter (· ≠ 0) = {√(1 - ⟪c, c'⟫_ℝ), -√(1 - ⟪c, c'⟫_ℝ)} := by
  set t := ⟪c, c'⟫_ℝ with ht
  obtain ⟨i1, i2, i3⟩ := two_prim_identities hc hc' ht.symm
  have hs : √t ^ 2 = t := Real.sq_sqrt h0.le
  have hs0 : 0 < √t := Real.sqrt_pos.2 h0
  have hs1 : √t < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h1
  have hu : √(1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have hu0 : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith)
  have hvv : tr ((c + c') ∘ⱼ (c + c')) = 2 + 2 * t := by
    rw [← inner_eq_tr, inner_add_left, inner_add_right, inner_add_right, hc.inner_self,
      hc'.inner_self, real_inner_comm c c', ← ht]; ring
  constructor
  · refine exists_twoSpectral (by linarith) (by linarith) (by linarith) ?_ ?_ ?_
    · rw [i2]
      have e1 : (1 + √t) * (1 - √t) = 1 - t := by linear_combination -hs
      rw [e1]; congr 1; module
    · rw [tr_add, hc.tr, hc'.tr]; ring
    · rw [hvv]; linear_combination -2 * hs
  · refine exists_twoSpectral hu0.ne' (by linarith) (by linarith) ?_ ?_ ?_
    · rw [i3]
      have e1 : √(1 - t) * -√(1 - t) = -(1 - t) := by linear_combination -hu
      rw [e1]; module
    · rw [tr_sub, hc.tr, hc'.tr]; ring
    · rw [i1, tr_sub, tr_smul, tr_add, hvv, hc.tr, hc'.tr]; linear_combination -2 * hu

/-- Proposition 9.26(a): let `c, c'` be primitive idempotents with `t = ⟨c, c'⟩ ∈ (0,1)`, `ρ_±` the
spectral idempotents of `c + c'` for `1 ± √t` and `σ_±` those of `c - c'` for `±√(1-t)`. Then
`ρ₊ + ρ₋ = σ₊ + σ₋`, the left side of the inequality of `NoncontextualModel.bound` is
`2 (√t + √(1-t)) > 2`, and no noncontextual model contains the four states and the two effects. -/
theorem no_model_of_two_prim {c c' : J} (hc : IsPrim c) (hc' : IsPrim c') (h0 : 0 < ⟪c, c'⟫_ℝ)
    (h1 : ⟪c, c'⟫_ℝ < 1) {ρ₁ ρ₂ σ₁ σ₂ : J}
    (hρ : TwoSpectral (c + c') (1 + √⟪c, c'⟫_ℝ) (1 - √⟪c, c'⟫_ℝ) ρ₁ ρ₂)
    (hσ : TwoSpectral (c - c') (√(1 - ⟪c, c'⟫_ℝ)) (-√(1 - ⟪c, c'⟫_ℝ)) σ₁ σ₂) :
    ρ₁ + ρ₂ = σ₁ + σ₂ ∧
      ⟪ρ₁ - ρ₂, c + c'⟫_ℝ + ⟪σ₁ - σ₂, c - c'⟫_ℝ = 2 * (√⟪c, c'⟫_ℝ + √(1 - ⟪c, c'⟫_ℝ)) ∧
      2 < 2 * (√⟪c, c'⟫_ℝ + √(1 - ⟪c, c'⟫_ℝ)) ∧
      ∀ (R 𝓔 : Set J), ρ₁ ∈ R → ρ₂ ∈ R → σ₁ ∈ R → σ₂ ∈ R → c ∈ 𝓔 → c' ∈ 𝓔 →
        ∀ (Λ : Type*) [MeasurableSpace Λ], IsEmpty (NoncontextualModel R 𝓔 Λ) := by
  obtain ⟨i1, -, -⟩ := two_prim_identities hc hc' rfl
  set t := ⟪c, c'⟫_ℝ with ht
  have hs : √t ^ 2 = t := Real.sq_sqrt h0.le
  have hs0 : 0 < √t := Real.sqrt_pos.2 h0
  have hu : √(1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have hu0 : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith)
  have sq : ∀ {v p q : J} {a b : ℝ}, TwoSpectral v a b p q →
      v ∘ⱼ v = a ^ 2 • p + b ^ 2 • q := fun {v p q a b} h => by
    have e1 : q ∘ⱼ p = 0 := by rw [jcomm, h.orth]
    rw [h.eq]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, h.prim₁.sq, h.prim₂.sq,
      h.orth, e1, smul_zero, add_zero, zero_add]
    module
  have e1 : (1 - t) • (σ₁ + σ₂) = (1 - t) • (ρ₁ + ρ₂) := by
    have a1 : (√(1 - t) ^ 2) • σ₁ + ((-√(1 - t)) ^ 2) • σ₂ = _ := (sq hσ).symm.trans i1
    rw [sq hρ, neg_sq, hu] at a1
    have a2 : c + c' = (1 + √t) • ρ₁ + (1 - √t) • ρ₂ := hρ.eq
    rw [a2] at a1
    have a3 : (1 + √t) ^ 2 = 2 * (1 + √t) - (1 - t) := by linear_combination hs
    have a4 : (1 - √t) ^ 2 = 2 * (1 - √t) - (1 - t) := by linear_combination hs
    rw [a3, a4] at a1
    linear_combination (norm := module) a1
  have h2 : ρ₁ + ρ₂ = σ₁ + σ₂ :=
    (smul_right_injective J (by linarith : (1 - t) ≠ 0) e1).symm
  have val : ∀ {v p q : J} {a b : ℝ}, TwoSpectral v a b p q → ⟪p - q, v⟫_ℝ = a - b :=
    fun {v p q a b} h => by
      have e2 : ⟪p, q⟫_ℝ = 0 := IsIdem.inner_eq_zero h.orth
      rw [h.eq, inner_sub_left, inner_add_right, inner_add_right, inner_smul_right,
        inner_smul_right, inner_smul_right, inner_smul_right, h.prim₁.inner_self,
        h.prim₂.inner_self, real_inner_comm p q, e2]
      ring
  have h3 : ⟪ρ₁ - ρ₂, c + c'⟫_ℝ + ⟪σ₁ - σ₂, c - c'⟫_ℝ = 2 * (√t + √(1 - t)) := by
    rw [val hρ, val hσ]; ring
  have h4 : 2 < 2 * (√t + √(1 - t)) := by nlinarith [mul_pos hs0 hu0]
  refine ⟨h2, h3, h4, fun R 𝓔 r1 r2 r3 r4 c1 c2 Λ _ => ⟨fun M => ?_⟩⟩
  have := M.bound c1 c2 r1 r2 r3 r4 h2
  linarith

/-! ### Proposition 9.26(b) -/

/-- Proposition 9.26(b): for the aligned keys `k_i = κ_i c_i` with `κ_i ≠ κ_j` and `0 ≠ h ∈ J_ij`,
the effects `E_i(e) = c_i` and `E_i(exp_J(sh))` are primitive idempotents with inner product in
`(0,1)` for all small `s ≠ 0`. So two queries and four probe states give statistics without a
noncontextual model. -/
theorem no_model_aligned {ι : Type*} [Fintype ι] [LinearOrder ι] (F : Frame J ι) {κ : ι → ℝ}
    (hκ : ∀ i, 0 < κ i) (p : Pair ι) (hne : κ p.1.1 ≠ κ p.1.2) {h : J}
    (hh : h ∈ F.blk p.1.1 p.1.2) (h0 : h ≠ 0) :
    let E := fun q : J => queryEffect q (fun i => κ i • F.c i) p.1.1
    E e = F.c p.1.1 ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℝ), IsPrim (E (jexp (s • h))) ∧
        0 < ⟪E e, E (jexp (s • h))⟫_ℝ ∧ ⟪E e, E (jexp (s • h))⟫_ℝ < 1 ∧
        ∃ ρ₁ ρ₂ σ₁ σ₂ : J, IsPrim ρ₁ ∧ IsPrim ρ₂ ∧ IsPrim σ₁ ∧ IsPrim σ₂ ∧
          ∀ (Λ : Type*) [MeasurableSpace Λ], IsEmpty (NoncontextualModel {ρ₁, ρ₂, σ₁, σ₂}
            {E' | ∃ q ∈ ({e, jexp (s • h)} : Set J), ∃ i,
              E' = queryEffect q (fun i => κ i • F.c i) i} Λ) := by
  intro E
  have hE : ∀ q ∈ ocone J, E q = transporter q (F.diag κ) (F.c p.1.1) := fun q hq =>
    (queryEffect_aligned F hκ hq p.1.1).2
  have hK := F.diag_mem_ocone.2 hκ
  have hEe : E e = F.c p.1.1 := by rw [hE e e_mem_ocone, transporter_e hK]; rfl
  have hprim : ∀ s : ℝ, IsPrim (E (jexp (s • h))) := fun s =>
    (effectFrame_c F hκ ⟨_, jexp_mem_ocone (s • h)⟩).2.1 p.1.1
  refine ⟨hEe, ?_⟩
  have h1 : HasDerivAt (fun s : ℝ => E (jexp (s • h))) (Ac (F.diag κ) h (F.c p.1.1)) 0 := by
    have e1 := (hasDerivAt_UL_jexp hK h).clm_apply (hasDerivAt_const (0 : ℝ) (F.c p.1.1))
    rw [map_zero, add_zero] at e1
    exact e1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hE _ (jexp_mem_ocone _))
  have h2 : Ac (F.diag κ) h (F.c p.1.1) ≠ 0 := by
    have hα : contrast (κ p.1.1) (κ p.1.2) ≠ 0 :=
      fun h => hne ((contrast_eq_zero (hκ _) (hκ _)).1 h)
    rw [Ac_frame F hκ p hh, F.frameDer_c p.ne ((F.blk _ _).smul_mem _ hh)]
    simp [hα, h0, p.ne]
  have h3 : E (jexp ((0 : ℝ) • h)) = F.c p.1.1 := by rw [zero_smul, jexp_zero, hEe]
  have h4 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), E (jexp (s • h)) ≠ F.c p.1.1 := h1.eventually_ne h2
  have h5 : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < ⟪E e, E (jexp (s • h))⟫_ℝ := by
    have e1 : ContinuousAt (fun s : ℝ => ⟪E e, E (jexp (s • h))⟫_ℝ) 0 :=
      continuousAt_const.inner h1.continuousAt
    refine e1.eventually (lt_mem_nhds ?_)
    change 0 < ⟪E e, E (jexp ((0 : ℝ) • h))⟫_ℝ
    rw [h3, hEe, (F.prim _).inner_self]; exact one_pos
  filter_upwards [h4, h5.filter_mono nhdsWithin_le_nhds] with s hs1 hs2
  have hc : IsPrim (E e) := hEe ▸ F.prim _
  have h6 : ⟪E e, E (jexp (s • h))⟫_ℝ < 1 := by
    refine lt_of_le_of_ne ?_ fun h7 => hs1 ?_
    · refine (real_inner_le_norm _ _).trans_eq ?_
      rw [hc.norm, (hprim s).norm, one_mul]
    · rw [← hEe]; exact (hc.eq_of_inner (hprim s) h7).symm
  obtain ⟨⟨⟨ρ₁, ρ₂, hρ⟩, -⟩, ⟨σ₁, σ₂, hσ⟩, -⟩ := two_prim_spectra hc (hprim s) hs2 h6
  refine ⟨hprim s, hs2, h6, ρ₁, ρ₂, σ₁, σ₂, hρ.prim₁, hρ.prim₂, hσ.prim₁, hσ.prim₂, fun Λ _ => ?_⟩
  refine (no_model_of_two_prim hc (hprim s) hs2 h6 hρ hσ).2.2.2 {ρ₁, ρ₂, σ₁, σ₂} _ (by simp)
    (by simp) (by simp) (by simp) ?_ ?_ Λ
  · exact ⟨e, by simp, p.1.1, rfl⟩
  · exact ⟨jexp (s • h), by simp, p.1.1, rfl⟩

/-! ### The average of the operators `x ↦ ⟨x, c⟩ c` -/

/-- The convex hull of a compact set in a finite-dimensional space is compact. -/
lemma isCompact_convexHull_of_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S) : IsCompact (convexHull ℝ S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  set n := finrank ℝ E + 1 with hn
  set D : Set (Fin n → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} with hD
  have hDc : IsCompact D := by
    have e1 : IsClosed D := by
      have e2 : D = (⋂ i, {w | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by ext w; simp [hD]
      rw [e2]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := 1)) e1
      fun w hw i _ => ⟨hw.1 i, ?_⟩
    rw [← hw.2]; exact single_le_sum (fun j _ => hw.1 j) (mem_univ i)
  have h1 : IsCompact (D ×ˢ Set.univ.pi fun _ : Fin n => S) :=
    hDc.prod (isCompact_univ_pi fun _ => hS)
  have h2 : Continuous fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i := by fun_prop
  have h3 : convexHull ℝ S =
      (fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i) ''
        (D ×ˢ Set.univ.pi fun _ : Fin n => S) := by
    refine Set.Subset.antisymm (fun x hx => ?_) ?_
    · obtain ⟨ι, _, z, w, hz, hzi, hw, hw1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have e1 : Fintype.card ι ≤ Fintype.card (Fin n) := by
        rw [Fintype.card_fin]
        exact hzi.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le e1
      have e2 : ∀ i, Function.extend f w 0 (f i) = w i := fun i => f.injective.extend_apply _ _ _
      have e3 : ∀ i, Function.extend f z (fun _ => x₀) (f i) = z i :=
        fun i => f.injective.extend_apply _ _ _
      have e4 : ∀ j, j ∉ Set.range f → Function.extend f w 0 j = 0 := fun j hj =>
        Function.extend_apply' _ _ _ hj
      refine ⟨(Function.extend f w 0, Function.extend f z fun _ => x₀), ⟨⟨fun j => ?_, ?_⟩,
        fun j _ => ?_⟩, ?_⟩
      · by_cases hj : j ∈ Set.range f
        · obtain ⟨i, rfl⟩ := hj
          exact (hw i).le.trans_eq (e2 i).symm
        · exact (e4 j hj).ge
      · rw [← hw1]
        exact (Fintype.sum_of_injective f f.injective _ _ e4 fun i => (e2 i).symm).symm
      · by_cases hj : j ∈ Set.range f
        · obtain ⟨i, rfl⟩ := hj
          change Function.extend f z (fun _ => x₀) (f i) ∈ S
          rw [e3]; exact hz ⟨i, rfl⟩
        · change Function.extend f z (fun _ => x₀) j ∈ S
          rw [Function.extend_apply' _ _ _ hj]; exact hx₀
      · refine (Fintype.sum_of_injective f f.injective _ _ (fun j hj => ?_) fun i => ?_).symm
        · change Function.extend f w 0 j • _ = 0
          rw [e4 j hj, zero_smul]
        · change _ = Function.extend f w 0 (f i) • Function.extend f z (fun _ => x₀) (f i)
          rw [e2, e3]
    · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact (convex_convexHull ℝ S).sum_mem (fun i _ => hw.1 i) hw.2
        fun i _ => subset_convexHull ℝ S (hz i (Set.mem_univ i))
  rw [h3]; exact h1.image h2

omit [EuclideanJordan J] [FiniteDimensional ℝ J] [TraceForm J] in
/-- The operator `x ↦ ⟨c, x⟩ c`. -/
noncomputable def rankOne (c : J) : J →L[ℝ] J :=
  ContinuousLinearMap.smulRightL ℝ J J (innerSL ℝ c) c

omit [EuclideanJordan J] [FiniteDimensional ℝ J] [TraceForm J] in
lemma rankOne_apply (c x : J) : rankOne c x = ⟪c, x⟫_ℝ • c := rfl

omit [EuclideanJordan J] [FiniteDimensional ℝ J] [TraceForm J] in
lemma continuous_rankOne : Continuous (rankOne : J → J →L[ℝ] J) :=
  (ContinuousLinearMap.smulRightL ℝ J J).continuous₂.comp
    ((innerSL ℝ).continuous.prodMk continuous_id)

variable (J) in
/-- The convex hull of the operators `x ↦ ⟨c, x⟩ c` for primitive idempotents `c`. -/
noncomputable def primHull : Set (J →L[ℝ] J) := convexHull ℝ (rankOne '' {c : J | IsPrim c})

omit [EuclideanJordan J] [TraceForm J] in
lemma opTr_rankOne (c : J) : opTr (rankOne c) = ⟪c, c⟫_ℝ := by
  rw [opTr, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ J),
    ← (stdOrthonormalBasis ℝ J).sum_inner_mul_inner c c]
  refine sum_congr rfl fun i _ => ?_
  change ⟪_, ⟪c, _⟫_ℝ • c⟫_ℝ = _
  rw [inner_smul_right]

/-- Elements of the hull are symmetric, have trace one, and `⟨T e, e⟩ = 1`. -/
lemma primHull_props {T : J →L[ℝ] J} (hT : T ∈ primHull J) :
    (∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) ∧ opTr T = 1 ∧ ⟪T e, e⟫_ℝ = 1 := by
  let trl : (J →L[ℝ] J) →ₗ[ℝ] ℝ :=
    LinearMap.trace ℝ J ∘ₗ LinearMap.toContinuousLinearMap.symm.toLinearMap
  have h : convexHull ℝ (rankOne '' {c : J | IsPrim c}) ⊆
      {T | (∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) ∧ trl T = 1 ∧ ⟪T e, e⟫_ℝ = 1} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨c, hc, rfl⟩
      refine ⟨fun x y => ?_, ?_, ?_⟩
      · rw [rankOne_apply, rankOne_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          real_inner_comm x c, mul_comm]
      · exact (opTr_rankOne c).trans hc.inner_self
      · rw [rankOne_apply, inner_smul_left, RCLike.conj_to_real]
        exact (congrArg₂ (· * ·) hc.tr hc.tr).trans (one_mul 1)
    · rintro T ⟨h1, h2, h3⟩ T' ⟨h1', h2', h3'⟩ a b _ _ hab
      refine ⟨fun x y => ?_, ?_, ?_⟩
      · simp only [_root_.add_apply, _root_.smul_apply, inner_add_left, inner_add_right,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real, h1, h1']
      · rw [map_add, map_smul, map_smul, h2, h2', smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]
      · simp only [_root_.add_apply, _root_.smul_apply, inner_add_left,
          inner_smul_left, RCLike.conj_to_real, h3, h3']
        rw [mul_one, mul_one, hab]
  exact h hT

lemma conjRep_rankOne (g : JAut J) (c : J) : conjRep g (rankOne c) = rankOne (g.1 c) := by
  ext x
  rw [conjRep_apply, rankOne_apply, rankOne_apply, map_smul, g.inner_map_left]

lemma conjRep_primHull (g : JAut J) {T : J →L[ℝ] J} (hT : T ∈ primHull J) :
    conjRep g T ∈ primHull J := by
  have h1 : conjRep g T ∈ (conjRep g).toLinearMap '' primHull J := ⟨T, hT, rfl⟩
  rw [primHull, LinearMap.image_convexHull] at h1
  refine convexHull_mono ?_ h1
  rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  exact ⟨g.1 c, g.map_prim hc, (conjRep_rankOne g c).symm⟩

lemma hsNormSq_conjRep (g : JAut J) (T : J →L[ℝ] J) : hsNormSq (conjRep g T) = hsNormSq T := by
  have h1 : LinearMap.adjoint (conjRep g T).toLinearMap =
      (conjRep g (LinearMap.toContinuousLinearMap
        (LinearMap.adjoint T.toLinearMap))).toLinearMap := by
    symm
    rw [LinearMap.eq_adjoint_iff]
    intro x y
    change ⟪g.1 (LinearMap.adjoint T.toLinearMap (g⁻¹.1 x)), y⟫_ℝ = ⟪x, g.1 (T (g⁻¹.1 y))⟫_ℝ
    rw [g.inner_map_left, LinearMap.adjoint_inner_left, real_inner_comm (g.1 _) x, g.inner_map_left,
      real_inner_comm (g⁻¹.1 x)]
    rfl
  have h2 := opTr_conj g (LinearMap.toContinuousLinearMap (LinearMap.adjoint T.toLinearMap) * T)
  rw [conjRep_mul] at h2
  rw [hsNormSq, h1]; exact h2

/-- There is an element of the hull that commutes with `Aut(J)`: the one of least norm. -/
theorem exists_invariant_mean [Nontrivial J] :
    ∃ T ∈ primHull J, ∀ (g : JAut J) x, g.1 (T x) = T (g.1 x) := by
  have hne : (primHull J).Nonempty := by
    obtain ⟨F, -, -⟩ := exists_frame_rank (0 : J)
    exact ⟨_, subset_convexHull ℝ _ ⟨F.c ⟨0, rank_pos⟩, F.prim _, rfl⟩⟩
  have hK : IsCompact (primHull J) :=
    isCompact_convexHull_of_isCompact (isCompact_prim.image continuous_rankOne)
  obtain ⟨T, hT, hmin⟩ := hK.exists_isMinOn hne ((hsVec J).continuous.norm.continuousOn)
  refine ⟨T, hT, fun g x => ?_⟩
  have h1 := conjRep_primHull g hT
  have h2 : ‖hsVec J (conjRep g T)‖ = ‖hsVec J T‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← hsNormSq_eq, ← hsNormSq_eq, hsNormSq_conjRep]
  have h3 : (1 / 2 : ℝ) • T + (1 / 2 : ℝ) • conjRep g T ∈ primHull J :=
    convex_convexHull ℝ _ hT h1 (by norm_num) (by norm_num) (by norm_num)
  have h4 : ‖hsVec J T‖ ≤ ‖hsVec J ((1 / 2 : ℝ) • T + (1 / 2 : ℝ) • conjRep g T)‖ := hmin h3
  rw [← smul_add, map_smul, map_add, norm_smul, Real.norm_of_nonneg (by norm_num)] at h4
  have h5 := parallelogram_law_with_norm ℝ (hsVec J T) (hsVec J (conjRep g T))
  rw [h2] at h5
  have h6 : ‖hsVec J T - hsVec J (conjRep g T)‖ * ‖hsVec J T - hsVec J (conjRep g T)‖ ≤ 0 := by
    nlinarith [norm_nonneg (hsVec J T)]
  have h7 : hsVec J T = hsVec J (conjRep g T) :=
    sub_eq_zero.1 (norm_eq_zero.1 (mul_self_eq_zero.1 (le_antisymm h6 (mul_self_nonneg _))))
  have h8 := hsVec_injective h7
  conv_rhs => rw [h8]
  rw [conjRep_apply, JAut.coe_inv_apply]

/-- For a simple algebra of rank `r ≥ 2` with Peirce multiplicity `d`, an element `T` of the hull
that commutes with `Aut(J)` is given by `r T x = β x + (1 - β) (tr x / r) e` with `β = 2 / (2 + r
d)`. -/
theorem invariant_mean_eq (hJ : IsSimple J) (F : Frame J (Fin (rank J))) {k l : Fin (rank J)}
    (hkl : k ≠ l) {T : J →L[ℝ] J} (hT : T ∈ primHull J)
    (hg : ∀ (g : JAut J) x, g.1 (T x) = T (g.1 x)) (x : J) :
    let β := 2 / (2 + rank J * finrank ℝ (F.blk k l) : ℝ)
    (rank J : ℝ) • T x = β • x + ((1 - β) * (tr x / rank J)) • e := by
  intro β
  obtain ⟨hs, htr, he⟩ := primHull_props hT
  have hr2 : 2 ≤ rank J := by
    have := Finset.one_lt_card.2 ⟨k, mem_univ _, l, mem_univ _, hkl⟩
    rw [card_univ, Fintype.card_fin] at this
    exact this
  have hr0 : (0 : ℝ) < rank J := by exact_mod_cast (by omega : 0 < rank J)
  have hr1 : (rank J : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ rank J := by exact_mod_cast hr2
    linarith
  have hreal : ∀ i j : Fin (rank J), ∃ g : JAut J, ∀ m, g.1 (F.c m) = F.c (Equiv.swap i j m) :=
    fun i j => (hJ.connected F).realizes (Equiv.swap i j)
  -- fixed elements are multiples of `e`
  have h1 : T e = (1 / rank J : ℝ) • e := by
    obtain ⟨G, a, ha⟩ := exists_frame_rank (T e)
    have e1 : ∀ i j, a i = a j := fun i j => by
      obtain ⟨g, hg'⟩ := (hJ.connected G).realizes (Equiv.swap i j)
      have e2 : g.1 (T e) = T e := by rw [hg, g.map_e]
      rw [ha] at e2
      have e3 : ⟪g.1 (G.diag a), G.c j⟫_ℝ = a i := by
        rw [← Equiv.swap_apply_left i j, ← hg', g.inner_map_map, G.inner_diag_c]
      rw [e2, G.inner_diag_c] at e3
      exact e3.symm
    have i0 : Fin (rank J) := k
    have e4 : T e = a i0 • e := by
      rw [ha, ← G.diag_const]; congr 1; funext i; exact e1 i i0
    rw [e4, inner_smul_left, RCLike.conj_to_real, ← rank_eq_inner] at he
    rw [e4, eq_div_of_mul_eq hr0.ne' he]
  -- `T` is a scalar on `J₀`
  have h2 : ∀ x ∈ J0 J, T x ∈ J0 J := fun x hx => by
    rw [mem_J0] at hx ⊢
    rw [tr, hs, h1, inner_smul_right]
    change _ * tr x = 0
    rw [hx, mul_zero]
  have hsym : T.toLinearMap.IsSymmetric := hs
  have hJ0 : Nontrivial (J0 J) := by
    refine ⟨⟨⟨F.c k - F.c l, ?_⟩, 0, fun h => ?_⟩⟩
    · rw [mem_J0, tr_sub, (F.prim k).tr, (F.prim l).tr, sub_self]
    · have e1 : F.c k - F.c l = 0 := congrArg Subtype.val h
      have e2 : ⟪F.c k - F.c l, F.c k⟫_ℝ = 1 := by
        rw [inner_sub_left, (F.prim k).inner_self, F.inner_c hkl.symm, sub_zero]
      rw [e1, inner_zero_left] at e2
      exact zero_ne_one e2
  obtain ⟨b, hb⟩ : ∃ b : ℝ, Module.End.eigenspace (T.toLinearMap.restrict h2) b ≠ ⊥ := by
    by_contra hcon
    push Not at hcon
    exact not_subsingleton (J0 J)
      ((hsym.restrict_invariant h2).subsingleton_of_no_eigenvalue_finiteDimensional hcon)
  obtain ⟨⟨y, hy0⟩, hy, hyne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have hy1 : T y = b • y := congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hy)
  have hyne' : y ≠ 0 := fun h => hyne (Subtype.ext h)
  have h3 : ∃ (G : Frame J (Fin (rank J))) (i j : Fin (rank J)), i ≠ j ∧
      T (G.c i - G.c j) = b • (G.c i - G.c j) := by
    obtain ⟨G, a, rfl⟩ := exists_frame_rank y
    obtain ⟨i, j, hij⟩ : ∃ i j, a i ≠ a j := by
      by_contra hcon
      push Not at hcon
      rw [mem_J0, G.tr_diag, sum_congr rfl fun i _ => hcon i k, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hy0
      have e1 := (mul_eq_zero.1 hy0).resolve_left hr0.ne'
      refine hyne' ?_
      rw [show a = fun _ => a k from funext fun i => hcon i k, G.diag_const, e1, zero_smul]
    have hij' : i ≠ j := fun h => hij (h ▸ rfl)
    refine ⟨G, i, j, hij', ?_⟩
    obtain ⟨g, hg'⟩ := (hJ.connected G).realizes (Equiv.swap i j)
    have e1 : G.diag a - g.1 (G.diag a) = (a i - a j) • (G.c i - G.c j) := by
      rw [G.diag_def, map_sum]
      simp only [map_smul, hg']
      rw [← sum_sub_distrib, ← sum_subset (subset_univ {i, j}) fun m _ hm => ?_, sum_pair hij']
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; module
      · simp only [mem_insert, mem_singleton, not_or] at hm
        rw [Equiv.swap_apply_of_ne_of_ne hm.1 hm.2, sub_self]
    have e2 : T (G.diag a - g.1 (G.diag a)) = b • (G.diag a - g.1 (G.diag a)) := by
      rw [map_sub, ← hg, hy1, map_smul, smul_sub]
    rw [e1, map_smul, smul_comm b] at e2
    exact smul_right_injective J (sub_ne_zero.2 hij) e2
  have h4 : ∀ (G : Frame J (Fin (rank J))) i j, T (G.c i - G.c j) = b • (G.c i - G.c j) :=
    fun G i j => by
      rcases eq_or_ne i j with rfl | hij
      · simp
      obtain ⟨G', i', j', hij', h5⟩ := h3
      obtain ⟨s, hs1, hs2⟩ : ∃ s : Equiv.Perm (Fin (rank J)), s i' = i ∧ s j' = j := by
        refine ⟨Equiv.swap (Equiv.swap i' i j') j * Equiv.swap i' i, ?_, ?_⟩
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
          refine Equiv.swap_apply_of_ne_of_ne ?_ hij
          exact fun h => hij' ((Equiv.swap i' i).injective ((Equiv.swap_apply_left i' i).trans h))
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      obtain ⟨g, hg'⟩ := hJ.frameTransitive.exists_map G' (G.reindex s)
      have e1 : ∀ m, g.1 (G'.c m) = G.c (s m) := fun m => by
        rw [← Frame.map_c, hg', Frame.reindex_c]
      have e2 := congrArg g.1 h5
      rw [hg, map_smul, map_sub, e1, e1, hs1, hs2] at e2
      exact e2
  have h5 : ∀ x ∈ J0 J, T x = b • x := fun x hx => by
    obtain ⟨G, a, rfl⟩ := exists_frame_rank x
    rw [mem_J0, G.tr_diag] at hx
    have e1 : G.diag a = ∑ i, a i • (G.c i - G.c k) := by
      simp only [smul_sub, sum_sub_distrib, ← sum_smul, hx, zero_smul, sub_zero]; rfl
    rw [e1, map_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, h4, smul_comm]
  -- the formula for `T`, and `b` from the trace
  have h6 : ∀ x, T x = b • x + (tr x * ((1 / rank J - b) / rank J)) • e := fun x => by
    have e1 : x - (tr x / rank J) • e ∈ J0 J := by
      rw [mem_J0, tr_sub, tr_smul, tr_e, div_mul_cancel₀ _ hr0.ne', sub_self]
    have e2 := h5 _ e1
    rw [map_sub, map_smul, h1] at e2
    linear_combination (norm := module) e2
  have h7 : b * finrank ℝ J + (1 / rank J - b) = 1 := by
    have e1 : T = b • (1 : J →L[ℝ] J) + ((1 / rank J - b) / rank J) • rankOne e := by
      ext x
      rw [h6]
      change _ = b • x + ((1 / rank J - b) / rank J) • ⟪e, x⟫_ℝ • e
      rw [real_inner_comm, smul_smul, mul_comm (tr x)]; rfl
    have e2 : opTr T = b * finrank ℝ J + ((1 / rank J - b) / rank J) * rank J := by
      have e3 : T.toLinearMap = b • (1 : J →ₗ[ℝ] J) +
          ((1 / rank J - b) / rank J) • (rankOne (e : J)).toLinearMap := by
        rw [e1]; rfl
      rw [opTr, e3, map_add, map_smul, map_smul, LinearMap.trace_one, smul_eq_mul, smul_eq_mul]
      congr 2
      exact (opTr_rankOne e).trans rank_eq_inner.symm
    rw [htr, div_mul_cancel₀ _ hr0.ne'] at e2
    exact e2.symm
  have h8 : (finrank ℝ J : ℝ) = rank J + rank J * (rank J - 1) / 2 * finrank ℝ (F.blk k l) := by
    rw [hJ.finrank_eq F hkl, Fintype.card_fin]
    push_cast [Nat.cast_choose_two]
    ring
  have hd : (0 : ℝ) ≤ finrank ℝ (F.blk k l) := by positivity
  have h9 : (rank J : ℝ) * b = β := by
    have hne : (2 + rank J * finrank ℝ (F.blk k l) : ℝ) ≠ 0 := by positivity
    rw [h8] at h7
    rw [eq_div_iff hne]
    have e1 : ((rank J : ℝ) - 1) * (rank J * b * (2 + rank J * finrank ℝ (F.blk k l))) =
        ((rank J : ℝ) - 1) * 2 := by
      have e2 : (rank J : ℝ) * (1 / rank J) = 1 := by field_simp
      linear_combination 2 * (rank J : ℝ) * h7 - 2 * e2
    exact mul_left_cancel₀ hr1 e1
  rw [h6, smul_add, smul_smul, smul_smul, h9]
  congr 2
  rw [← h9]; field_simp

/-! ### Proposition 9.26(c) -/

section FiniteMeasure
variable {Λ : Type*} [Fintype Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]

/-- The measure with the masses `m l` on a finite set. -/
noncomputable def finMeasure (m : Λ → ℝ) : Measure Λ := ∑ l, ENNReal.ofReal (m l) • Measure.dirac l

omit [MeasurableSingletonClass Λ] in
lemma finMeasure_real {m : Λ → ℝ} (hm : ∀ l, 0 ≤ m l) {A : Set Λ} (hA : MeasurableSet A) :
    (finMeasure m).real A = ∑ l, m l * A.indicator 1 l := by
  rw [measureReal_def, finMeasure, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun l _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hm l)]
    congr 1
    by_cases h : l ∈ A <;> simp [h]
  · intro l _
    rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    by_cases h : l ∈ A <;> simp [h]

lemma integral_finMeasure {m : Λ → ℝ} (hm : ∀ l, 0 ≤ m l) (f : Λ → ℝ) :
    ∫ l, f l ∂(finMeasure m) = ∑ l, m l * f l := by
  rw [finMeasure, integral_finsetSum_measure]
  · refine sum_congr rfl fun l _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hm l), smul_eq_mul]
  · intro l _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

end FiniteMeasure

/-- Proposition 9.26(c): let `J` be simple of rank `r ≥ 2` with Peirce multiplicity `d` (the common
dimension of the blocks) and `β = 2 / (2 + r d)`. If every eigenvalue of each normalized key
`Ê_j` is at least `(1 - β) tr(Ê_j) / r`, then the effects `E_j(q)` of all queries `q ∈ Ω` and all
states have a noncontextual model over a finite set. -/
theorem exists_model {m : Type*} [Fintype m] (hJ : IsSimple J) (F : Frame J (Fin (rank J)))
    {i₀ j₀ : Fin (rank J)} (hij : i₀ ≠ j₀) {k : m → J}
    (hK : ∑ j, k j ∈ ocone J)
    (hE : ∀ j, ∀ t ∈ spec (effect k j),
      (1 - 2 / (2 + rank J * finrank ℝ (F.blk i₀ j₀) : ℝ)) * (tr (effect k j) / rank J) ≤ t) :
    ∃ n : ℕ, Nonempty
      (NoncontextualModel (state J) {E | ∃ q ∈ ocone J, ∃ j, E = queryEffect q k j} (Fin n)) := by
  have hnt : Nontrivial J := ⟨⟨F.c i₀, 0, fun h => (F.prim i₀).ne_zero h⟩⟩
  obtain ⟨T, hT, hg⟩ := exists_invariant_mean (J := J)
  have hTx := invariant_mean_eq hJ F hij hT hg
  set β := 2 / (2 + rank J * finrank ℝ (F.blk i₀ j₀) : ℝ) with hβ
  simp only at hTx
  have hβ0 : 0 < β := by positivity
  have hr0 : (0 : ℝ) < rank J := by exact_mod_cast rank_pos (J := J)
  obtain ⟨n, z, w, hz, hw, hwz⟩ : ∃ (n : ℕ) (z : Fin n → J →L[ℝ] J) (w : Fin n → ℝ),
      Set.range z ⊆ rankOne '' {c : J | IsPrim c} ∧ (∀ i, 0 < w i) ∧ ∑ i, w i • z i = T := by
    obtain ⟨Λ, _, z, w, hz, -, hw, -, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hT
    refine ⟨_, z ∘ (Fintype.equivFin Λ).symm, w ∘ (Fintype.equivFin Λ).symm, ?_, fun i => hw _, ?_⟩
    · rintro _ ⟨i, rfl⟩; exact hz ⟨_, rfl⟩
    · rw [← hwz]; exact (Fintype.equivFin Λ).symm.sum_comp fun l => w l • z l
  have hz' : ∀ l, ∃ c, IsPrim c ∧ rankOne c = z l := fun l => hz ⟨l, rfl⟩
  choose c hc hcz using hz'
  have hTs : ∀ x, T x = ∑ l, w l • ⟪c l, x⟫_ℝ • c l := fun x => by
    rw [← hwz, _root_.sum_apply]
    refine sum_congr rfl fun l _ => ?_
    rw [← hcz]; rfl
  -- the inverse of `r T`
  let S : J →ₗ[ℝ] J := β⁻¹ • (LinearMap.id - ((1 - β) / rank J) • (trL J).smulRight e)
  have hS : ∀ x, S x = β⁻¹ • (x - ((1 - β) * (tr x / rank J)) • e) := fun x => by
    simp only [S, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, trL_apply, smul_smul]
    congr 3; ring
  have hSe : S e = e := by
    rw [hS, tr_e, div_self hr0.ne', mul_one, sub_smul, one_smul, sub_sub_cancel, smul_smul,
      inv_mul_cancel₀ hβ0.ne', one_smul]
  have hTS : ∀ x, (rank J : ℝ) • T (S x) = x := fun x => by
    have e1 : tr (S x) = tr x := by
      rw [hS, tr_smul, tr_sub, tr_smul, tr_e]
      field_simp; ring
    rw [hTx, e1, hS, smul_smul, mul_inv_cancel₀ hβ0.ne', one_smul]; abel
  -- the inverse of an effect is in the cone
  have hpos : ∀ q ∈ ocone J, ∀ j, S (queryEffect q k j) ∈ cone J := fun q hq j => by
    have e1 : queryEffect q k j = (Ut ⟨q, hq⟩ ⟨_, hK⟩).1 (effect k j) :=
      (transport_effects hq hK).2.2.2 j
    have e2 : S (queryEffect q k j) = (Ut ⟨q, hq⟩ ⟨_, hK⟩).1 (S (effect k j)) := by
      rw [e1, hS, hS, JAut.tr_map, map_smul, map_sub, map_smul, JAut.map_e]
    rw [e2]
    refine JAut.map_mem_cone _ ?_
    rw [hS]
    refine smul_mem_cone (inv_pos.2 hβ0).le ?_
    obtain ⟨n, G, a, ha⟩ := exists_frame (effect k j)
    have e3 := hE j
    rw [ha, spec_diag] at e3
    rw [ha, ← G.diag_const, ← G.diag_sub, G.diag_mem_cone]
    intro i
    exact sub_nonneg.2 (e3 _ (Multiset.mem_map.2 ⟨i, mem_univ_val i, rfl⟩))
  have hsum : ∀ q ∈ ocone J, ∑ j, S (queryEffect q k j) = e := fun q hq => by
    rw [← map_sum]
    exact (congrArg S (transport_effects hq hK).2.2.1).trans hSe
  have hmass : ∀ ρ ∈ state J, ∀ l, 0 ≤ rank J * w l * ⟪ρ, c l⟫_ℝ := fun ρ hρ l =>
    mul_nonneg (mul_nonneg hr0.le (hw l).le) (inner_nonneg_of_cone hρ.1 (hc l).mem_cone)
  have hpair : ∀ ρ x : J, ∑ l, rank J * w l * ⟪ρ, c l⟫_ℝ * ⟪S x, c l⟫_ℝ = ⟪ρ, x⟫_ℝ := by
    intro ρ x
    conv_rhs => rw [← hTS x, hTs, inner_smul_right, inner_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [inner_smul_right, inner_smul_right, real_inner_comm (S x)]; ring
  have hunit : ∀ l, ⟪S e, c l⟫_ℝ = 1 := fun l => by
    rw [hSe, real_inner_comm]; exact (hc l).tr
  refine ⟨n, ⟨{
    μ := fun ρ => finMeasure fun l => rank J * w l * ⟪ρ, c l⟫_ℝ
    ξ := fun E l => ⟪S E, c l⟫_ℝ
    prob := fun ρ hρ => ⟨?_⟩
    meas := fun E _ => measurable_of_finite _
    mem_Icc := ?_
    repr := fun ρ hρ E _ => ?_
    rel_state := fun N x a hx h A hA => ?_
    rel_effect := fun N x a _ h l => ?_
    unit := hunit }⟩⟩
  · have e1 : (finMeasure fun l => rank J * w l * ⟪ρ, c l⟫_ℝ).real Set.univ = 1 := by
      rw [finMeasure_real (hmass ρ hρ) MeasurableSet.univ]
      have e2 := hpair ρ e
      simp only [hunit, mul_one] at e2
      simp only [Set.indicator_univ, Pi.one_apply, mul_one]
      rw [e2]; exact hρ.2
    rw [measureReal_def] at e1
    exact (ENNReal.toReal_eq_one_iff _).1 e1
  · rintro E (rfl | ⟨q, hq, j, rfl⟩) l
    · rw [hunit]; exact ⟨zero_le_one, le_rfl⟩
    · refine ⟨inner_nonneg_of_cone (hpos q hq j) (hc l).mem_cone, ?_⟩
      have e1 : ∑ i, ⟪S (queryEffect q k i), c l⟫_ℝ = 1 := by
        rw [← _root_.sum_inner, hsum q hq, real_inner_comm]; exact (hc l).tr
      rw [← e1]
      exact single_le_sum (f := fun i => ⟪S (queryEffect q k i), c l⟫_ℝ)
        (fun i _ => inner_nonneg_of_cone (hpos q hq i) (hc l).mem_cone) (mem_univ j)
  · rw [integral_finMeasure (hmass ρ hρ)]; exact (hpair ρ E).symm
  · simp only [fun i => finMeasure_real (hmass (x i) (hx i)) hA, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun l _ => ?_
    have e1 : ⟪∑ i, a i • x i, c l⟫_ℝ = 0 := by rw [h, inner_zero_left]
    rw [_root_.sum_inner] at e1
    simp only [inner_smul_left, RCLike.conj_to_real] at e1
    calc ∑ i, a i * (rank J * w l * ⟪x i, c l⟫_ℝ * A.indicator 1 l)
        = (rank J * w l * A.indicator 1 l) * ∑ i, a i * ⟪x i, c l⟫_ℝ := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [e1, mul_zero]
  · have e1 : ⟪S (∑ i, a i • x i), c l⟫_ℝ = 0 := by rw [h, map_zero, inner_zero_left]
    rw [map_sum, _root_.sum_inner] at e1
    simpa only [map_smul, inner_smul_left, RCLike.conj_to_real] using e1

end GibbsChart
