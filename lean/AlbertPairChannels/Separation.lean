/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Section 6: the equivariance of the compact factor (Proposition 6.1(1)) and the separation theorem
(Theorem 6.6), with an example in which its third part has content (`exists_separated_pair`).

In the example `q = exp_J(ε u)` and `K = exp_J(ε v)` with `u` diagonal and `v` off the diagonal, and
`g` is an automorphism that fixes `u` and changes the sign of `v`. If `g` commuted with the compact
factor for all small `ε`, it would commute with `[L_u, L_v]` by the small-loop expansion, while the
conjugation by `g` changes the sign of `[L_u, L_v] ≠ 0`.
-/
import AlbertPairChannels.SmallLoop
import AlbertPairChannels.Restriction
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open Filter Topology Asymptotics
open NormedSpace (exp)
open LinearMap (adjoint)
open scoped RealInnerProductSpace

/-- **Proposition 6.1(1)**: `𝒰(g q, g K) = g 𝒰(q, K) g⁻¹`. -/
theorem Uc_map (g : F4) (q K : J) : Uc (g q) (g K) = g * Uc q K * g⁻¹ := by
  by_cases h : q ∈ Om ∧ K ∈ Om
  · refine F4.ext fun y => ?_
    change _ = g (Uc q K (g⁻¹ y))
    rw [Uc_apply ((mem_Om_map g).2 h.1) ((mem_Om_map g).2 h.2), Uc_apply h.1 h.2, ← Pn_map,
      ← Ps_map, ← Ps_map, F4.apply_inv, starJ, Ps_map, starJ]
  · have h1 : ¬ (g q ∈ Om ∧ g K ∈ Om) := fun h2 =>
      h ⟨(mem_Om_map g).1 h2.1, (mem_Om_map g).1 h2.2⟩
    rw [Uc, dite_eq_right h1, Uc, dite_eq_right h, mul_one, mul_inv_cancel]

section separation

variable {q K : J} {g : F4}

/-- **Theorem 6.6(1)**: a function of the pair that is invariant under the diagonal action of `F₄`
takes the same value at `(q, K)` and `(q, g K)` if `g` fixes `q`. -/
theorem separation_invariants (hg : g q = q) {α : Type*} (f : J → J → α)
    (hf : ∀ (h : F4) (x y : J), f (h x) (h y) = f x y) : f q (g K) = f q K := by
  have h := hf g q K
  rwa [hg] at h

/-- **Theorem 6.6(2)**: if `g` fixes `q`, the compact factors of `(q, K)` and `(q, g K)` are
conjugate by `g`. So every class function takes the same value; in particular the traces of the
powers in every representation, and `‖I - 𝒰‖²` for the Frobenius norm. -/
theorem separation_class (hg : g q = q) :
    Uc q (g K) = g * Uc q K * g⁻¹ ∧
    (∀ {α : Type*} (χ : F4 → α), (∀ h u : F4, χ (h * u * h⁻¹) = χ u) →
      χ (Uc q (g K)) = χ (Uc q K)) ∧
    (∀ {W : Type*} [AddCommGroup W] [Module ℝ W] (ρ : Representation ℝ F4 W) (k : ℕ),
      LinearMap.trace ℝ W (ρ (Uc q (g K)) ^ k) = LinearMap.trace ℝ W (ρ (Uc q K) ^ k)) ∧
    LinearMap.trace ℝ J (adjoint (1 - (Uc q (g K)).1.toLinearMap) *
        (1 - (Uc q (g K)).1.toLinearMap)) =
      LinearMap.trace ℝ J (adjoint (1 - (Uc q K).1.toLinearMap) *
        (1 - (Uc q K).1.toLinearMap)) := by
  have h1 : Uc q (g K) = g * Uc q K * g⁻¹ := by
    have h := Uc_map g q K
    rwa [hg] at h
  refine ⟨h1, fun χ hχ => by rw [h1, hχ], fun ρ k => ?_, ?_⟩
  · rw [← map_pow, ← map_pow, h1, conj_pow, ρ.map_mul, ρ.map_mul, LinearMap.trace_mul_comm,
      ← mul_assoc, ← ρ.map_mul, inv_mul_cancel, map_one, one_mul]
  · have e : ∀ u : F4, adjoint (1 - u.1.toLinearMap) = 1 - (u⁻¹).1.toLinearMap := fun u => by
      symm
      rw [LinearMap.eq_adjoint_iff]
      intro x y
      change ⟪x - u⁻¹ x, y⟫ = ⟪x, y - u y⟫
      rw [inner_sub_left, inner_sub_right, F4.inner_map_left, inv_inv]
    have e2 : ∀ u : F4, adjoint (1 - u.1.toLinearMap) * (1 - u.1.toLinearMap) =
        1 - u.1.toLinearMap - (u⁻¹).1.toLinearMap + 1 := fun u => by
      have h2 : (u⁻¹).1.toLinearMap * u.1.toLinearMap = 1 :=
        LinearMap.ext fun x => F4.inv_apply u x
      rw [e, sub_mul, one_mul, mul_sub, mul_one, h2]; abel
    have e3 : ∀ u : F4, LinearMap.trace ℝ J (g * u * g⁻¹).1.toLinearMap =
        LinearMap.trace ℝ J u.1.toLinearMap := fun u => by
      have h3 : (g⁻¹).1.toLinearMap * g.1.toLinearMap = 1 :=
        LinearMap.ext fun x => F4.inv_apply g x
      change LinearMap.trace ℝ J (g.1.toLinearMap * u.1.toLinearMap * (g⁻¹).1.toLinearMap) = _
      rw [LinearMap.trace_mul_comm, ← mul_assoc, h3, one_mul]
    have e4 : (g * Uc q K * g⁻¹)⁻¹ = g * (Uc q K)⁻¹ * g⁻¹ := by group
    rw [e2, e2, h1]
    simp only [map_add, map_sub, e3, e4]

/-- **Theorem 6.6(3)**: if `g` does not commute with `U = 𝒰(q, K)`, then `U w ≠ g U g⁻¹ w` for
every `w` outside of the kernel of `U - g U g⁻¹`; this kernel is a proper linear subspace, it is
closed with empty interior, and it has measure zero for every Haar measure of `J`. -/
theorem separation_kernel (hc : ¬ Commute g (Uc q K)) {A : Module.End ℝ J}
    (hA : A = (Uc q K).1.toLinearMap - (g * Uc q K * g⁻¹).1.toLinearMap) :
    (∀ w ∉ LinearMap.ker A, Uc q K w ≠ (g * Uc q K * g⁻¹) w) ∧ LinearMap.ker A ≠ ⊤ ∧
    IsClosed (LinearMap.ker A : Set J) ∧ interior (LinearMap.ker A : Set J) = ∅ ∧
    ∀ [MeasurableSpace J] [BorelSpace J] (μ : MeasureTheory.Measure J) [μ.IsAddHaarMeasure],
      μ (LinearMap.ker A : Set J) = 0 := by
  have hA' : ∀ w, A w = Uc q K w - (g * Uc q K * g⁻¹) w := fun w => by rw [hA]; rfl
  have ht : LinearMap.ker A ≠ ⊤ := fun h => by
    refine hc ?_
    have h1 : Uc q K = g * Uc q K * g⁻¹ := F4.ext fun w => by
      have h2 : w ∈ LinearMap.ker A := by rw [h]; trivial
      rw [LinearMap.mem_ker, hA', sub_eq_zero] at h2
      exact h2
    exact (mul_inv_eq_iff_eq_mul.1 h1.symm : g * Uc q K = Uc q K * g)
  refine ⟨fun w hw h => hw ?_, ht, Submodule.closed_of_finiteDimensional _, ?_, ?_⟩
  · rw [LinearMap.mem_ker, hA', h, sub_self]
  · by_contra h
    exact ht (Submodule.eq_top_of_nonempty_interior' _ (Set.nonempty_iff_ne_empty.2 h))
  · intro _ _ μ _
    exact MeasureTheory.Measure.addHaar_submodule μ _ ht

end separation

/-! ### An example -/

lemma br_map (g : F4) (x y z : J) : br (g x) (g y) z = g (br x y (g⁻¹ z)) := by
  rw [br_apply, br_apply, F4.map_sub, F4.map_mul, F4.map_mul, F4.map_mul, F4.map_mul, F4.apply_inv]

/-- The third part of Theorem 6.6 has content: there are `q, K` in `Ω` and an automorphism `g`
that fixes `q` and does not commute with `𝒰(q, K)`. -/
theorem exists_separated_pair : ∃ q ∈ Om, ∃ K ∈ Om, ∃ g : F4, g q = q ∧ ¬ Commute g (Uc q K) := by
  obtain ⟨g, A, hg, hA⟩ := exists_sign 0
  obtain ⟨u, hu⟩ : ∃ u : V, (u : J) = E 0 - E 1 :=
    ⟨⟨E 0 - E 1, by rw [mem_V, map_sub, tr_E, tr_E, sub_self]⟩, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : V, (v : J) = cell 2 1 :=
    ⟨⟨cell 2 1, by rw [mem_V, tr_eq]; simp⟩, rfl⟩
  have gu : g (u : J) = u := by rw [hu, F4.map_sub, hg.map_E, hg.map_E]
  have gv : g (v : J) = -v := by
    rw [hv, hg.map_cell, hA, cell_smul]
    simp [sgn]
  by_contra hcon
  push Not at hcon
  have hcom : ∀ e : ℝ, Commute g (Uc (expJ (e • (u : J))) (expJ (e • (v : J)))) := fun e =>
    hcon _ (expJ_mem _) _ (expJ_mem _) g (by rw [← expJ_map, F4.map_smul, gu])
  obtain ⟨r, hr, hB⟩ := exists_logChart
  obtain ⟨B, hB⟩ : ∃ B, IsLogChart B := ⟨_, hB r hr le_rfl⟩
  have h1 := (small_loop hB u v).2.1
  set D := toC (br (u : J) v) with hD
  -- the commutator is fixed by the conjugation with `g`
  have h2 : (fun e : ℝ => (1 / 2 * e ^ 2) • (F4.toCLM g * D * F4.toCLM g⁻¹ - D)) =O[𝓝 0]
      fun e => e ^ 4 := by
    have h3 : (fun e : ℝ => F4.toCLM g * (logF B (Uc (expJ (e • (u : J))) (expJ (e • (v : J)))) -
        (1 / 2 * e ^ 2) • D) * F4.toCLM g⁻¹) =O[𝓝 0] fun e => e ^ 4 := by
      refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun e => ?_)) h1
      rw [one_mul]; exact norm_conj_le g _
    refine (h1.sub h3).congr_left fun e => ?_
    have h4 := logF_conj hB g (Uc (expJ (e • (u : J))) (expJ (e • (v : J))))
    rw [(hcom e).eq, mul_assoc, mul_inv_cancel, mul_one] at h4
    rw [mul_sub, sub_mul, ← h4, mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  have h5 : F4.toCLM g * D * F4.toCLM g⁻¹ = -D := by
    refine ContinuousLinearMap.ext fun z => ?_
    change g (br (u : J) v (g⁻¹ z)) = -br (u : J) v z
    rw [← br_map, gu, gv, br_apply, br_apply, neg_mul, mul_neg, neg_mul]
    abel
  rw [h5] at h2
  have h6 : (fun e : ℝ => e ^ 2 • D) =O[𝓝 0] fun e => e ^ 4 := by
    refine h2.neg_left.congr_left fun e => ?_
    module
  -- so the commutator is zero
  have h7 : D = 0 := by
    have h8 : (fun e : ℝ => D) =O[𝓝[≠] 0] fun e => e ^ 2 := by
      refine (((isBigO_refl (fun e : ℝ => (e ^ 2)⁻¹) (𝓝[≠] 0)).smul
        (h6.mono nhdsWithin_le_nhds)).congr' ?_ ?_)
      · filter_upwards [self_mem_nhdsWithin] with e he
        have he' : e ≠ 0 := he
        rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 he'), one_smul]
      · filter_upwards [self_mem_nhdsWithin] with e he
        have he' : e ≠ 0 := he
        rw [smul_eq_mul]; field_simp
    have h9 : Tendsto (fun e : ℝ => e ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous fun e : ℝ => e ^ 2 := by fun_prop
      have h := this.tendsto 0
      rw [zero_pow two_ne_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique tendsto_const_nhds (h8.trans_tendsto h9)
  have h10 : (br (u : J) v (E 0)).en 2 = 0 := by
    have : D (E 0) = 0 := by rw [h7]; rfl
    rw [hD, toC_apply] at this
    rw [this]; rfl
  rw [br_apply, hu, hv, mul_comm _ (E 0), sub_mul, sub_mul, E_mul_self,
    E_mul_E (by decide : (1 : Fin 3) ≠ 0), sub_zero, mul_comm _ (E 0), J.en_sub, J.en_sub,
    en_E_mul, en_E_mul, en_E_mul, en_cell_self] at h10
  simp only [en_E_mul, en_cell_self] at h10
  have h11 : (-(1 / 2) : ℝ) • (1 : Oct) = 0 := by
    rw [← h10]
    simp only [show ¬ (2 : Fin 3) = 0 by decide, show ¬ (2 : Fin 3) = 1 by decide, ite_false]
    module
  have h12 := congrArg Oct.re h11
  rw [re_smul', re_one', show (0 : Oct).re = 0 from rfl] at h12
  norm_num at h12

end AlbertPairChannels
