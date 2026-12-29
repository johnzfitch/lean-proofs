/-
"Spectral Foundations of the Bridge Theorem" (supplement to "The Measure Deformation Bridge"),
Sections 2 and 3: the identity `V_0 + λ_0 = 1/4`, the lower end of the complementary series, and the
weights that the catalogued operators reach.

* `roelcke_bridge` is Lemma 2.1.
* `bargmann_threshold` and `norm_lowering_sq` are the computations in Remark 2.3. The second one is
  the formula for the norm of the image under the lowering operator, for operators that satisfy the
  relations of `sl(2, ℝ)`. The Maass operators satisfy them (`Casimir.lean`). The classification of
  the representations is not used and not proved.
* `Step` lists the weight shifts of Remark 3.1. `reachable_iff`, `half_shift` and
  `from_three_halves` describe the weights reached by chains of them. That the operators have
  these shifts is proved in `Intertwiners.lean` and `EichlerIntegral.lean`. There are other
  operators (`conj_slash`), but they reach no other weights (`NoOther.lean`).
-/
import MeasureDeformation.Liouville
import Mathlib.Logic.Relation

namespace MeasureDeformation

/-! ### Section 2 -/

/-- Equation (2) of the supplement: `λ_0^Roelcke(k) = (k/2)(1-k/2)`. -/
noncomputable def roelcke (k : ℝ) : ℝ := k / 2 * (1 - k / 2)

/-- **Lemma 2.1**: `V_0(k) + λ_0^Roelcke(k) = 1/4` for every real `k`. At `k = 3/2` the two numbers
are `1/16` and `3/16`, in the ratio `1:3`. -/
theorem roelcke_bridge : (∀ k, V0 k + roelcke k = 1 / 4) ∧ V0 (3 / 2) = 1 / 16 ∧
    roelcke (3 / 2) = 3 / 16 ∧ roelcke (3 / 2) = 3 * V0 (3 / 2) := by
  refine ⟨fun k => ?_, ?_, ?_, ?_⟩ <;> simp only [V0, roelcke] <;> ring

/-- **Remark 2.3**, the hypothesis: `k ∈ (0,2)`, `V_0(k) < 1/4` and `λ_0^Roelcke(k) > 0` say the
same. -/
theorem threshold_range (k : ℝ) :
    (k ∈ Set.Ioo (0 : ℝ) 2 ↔ V0 k < 1 / 4) ∧ (V0 k < 1 / 4 ↔ 0 < roelcke k) := by
  have h := roelcke_bridge.1 k
  refine ⟨?_, by constructor <;> intro h1 <;> linarith⟩
  rw [V0]
  constructor
  · rintro ⟨h1, h2⟩; nlinarith
  · intro h1; constructor <;> nlinarith

/-- **Remark 2.3**: let `k ∈ (0,2)`. Among the weights `m ∈ k + 2ℤ` the number `m(m-2)` is negative
only for `m = k`. The numbers `λ - (m/2)(1-m/2) = λ + m(m-2)/4` are positive for all these `m`
exactly when `λ > λ_0^Roelcke(k)`, and at `λ = λ_0^Roelcke(k)` the number for `m = k` is zero. The
range `λ_0^Roelcke(k) < λ < 1/4` is empty only for `k = 1`. -/
theorem bargmann_threshold {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 2) :
    (∀ n : ℤ, (k + 2 * n) * (k + 2 * n - 2) < 0 ↔ n = 0) ∧
    (∀ l : ℝ, (∀ n : ℤ, 0 < l + (k + 2 * n) * (k + 2 * n - 2) / 4) ↔ roelcke k < l) ∧
    (∀ l m : ℝ, l - m / 2 * (1 - m / 2) = l + m * (m - 2) / 4) ∧
    roelcke k + k * (k - 2) / 4 = 0 ∧ (roelcke k = 1 / 4 ↔ k = 1) ∧ roelcke k ≤ 1 / 4 := by
  obtain ⟨h0, h2⟩ := hk
  have hpos : ∀ n : ℤ, n ≠ 0 → 0 < (k + 2 * n) * (k + 2 * n - 2) := fun n hn => by
    rcases lt_or_gt_of_ne hn with h | h
    · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h
      exact mul_pos (by linarith) (by linarith)
  have hk0 : k * (k - 2) < 0 := mul_neg_of_pos_of_neg h0 (by linarith)
  have h1 := roelcke_bridge.1 k
  refine ⟨fun n => ⟨fun h => ?_, ?_⟩, fun l => ⟨fun h => ?_, fun h n => ?_⟩, fun l m => by ring,
    by rw [roelcke]; ring, ?_, ?_⟩
  · by_contra hn
    exact absurd h (hpos n hn).not_gt
  · rintro rfl; simpa using hk0
  · have := h 0
    rw [roelcke]
    simp only [Int.cast_zero, mul_zero, add_zero] at this
    linarith
  · by_cases hn : n = 0
    · subst hn
      rw [roelcke] at h
      simp only [Int.cast_zero, mul_zero, add_zero]
      linarith
    · have h3 : 0 < roelcke k := mul_pos (by linarith) (by linarith)
      have := hpos n hn
      linarith
  · rw [V0] at h1
    constructor
    · intro h; nlinarith
    · rintro rfl; rw [roelcke]; norm_num
  · rw [V0] at h1; nlinarith [sq_nonneg (k - 1)]

/-- **Remark 2.3, the norm under the lowering operator.** Let `R`, `L`, `H` be linear maps of an
inner product space with `[R, L] = H`, and `⟨R u, v⟩ = -⟨u, L v⟩`, as for the raising, lowering and
weight operators in a unitary representation. (For the Maass operators the first relation is
`maass_commutator`, and the Casimir operator is the one in `maass_casimir`.) Let `v` have weight
`m`, `H v = m v`, and eigenvalue `λ` of the Casimir operator `-(H² + 2RL + 2LR)/4`. Then
`‖L v‖² = (λ + m(m-2)/4) ‖v‖²`. -/
theorem norm_lowering_sq {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {R L H : V →ₗ[𝕜] V} (hRL : ∀ v, R (L v) - L (R v) = H v)
    (hun : ∀ u v, inner 𝕜 (R u) v = -inner 𝕜 u (L v)) {m l : ℝ} {v : V}
    (hm : H v = (m : 𝕜) • v)
    (hl : -((4 : 𝕜)⁻¹ • (H (H v) + (2 : 𝕜) • R (L v) + (2 : 𝕜) • L (R v))) = (l : 𝕜) • v) :
    ‖L v‖ ^ 2 = (l + m * (m - 2) / 4) * ‖v‖ ^ 2 := by
  have h1 : R (L v) = -(((l + m * (m - 2) / 4 : ℝ) : 𝕜) • v) := by
    have h2 : L (R v) = R (L v) - (m : 𝕜) • v := by rw [← hm, ← hRL v]; abel
    rw [h2, hm, map_smul, hm] at hl
    have h3 : R (L v) = -((l : 𝕜) • v) - (4 : 𝕜)⁻¹ • ((m : 𝕜) * m - 2 * m) • v := by
      rw [← hl]; module
    rw [h3]
    push_cast
    module
  have h2 := hun (L v) v
  rw [h1, inner_neg_left, inner_smul_left, neg_inj, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, RCLike.conj_ofReal] at h2
  exact_mod_cast h2.symm

/-! ### Section 3 -/

/-- The weight shifts of the operators in Remark 3.1: raising `k → k+2`, lowering `k → k-2`, and
`k → 2-k` for the shadow operator `ξ_k`, the Bol operator and the Eichler integral. -/
inductive Step : ℝ → ℝ → Prop
  | up (k : ℝ) : Step k (k + 2)
  | down (k : ℝ) : Step k (k - 2)
  | dual (k : ℝ) : Step k (2 - k)

open Relation

lemma reachable_even (k : ℝ) (n : ℤ) : ReflTransGen Step k (k + 2 * n) := by
  induction n with
  | zero => simpa using ReflTransGen.refl
  | succ n ih =>
    refine ih.tail ?_
    have := Step.up (k + 2 * n)
    convert this using 1
    push_cast; ring
  | pred n ih =>
    refine ih.tail ?_
    have := Step.down (k + 2 * (-n : ℤ))
    convert this using 1
    push_cast; ring

/-- **Remark 3.1**: the weights reached from `k` by chains of the operators are
`(k + 2ℤ) ∪ (-k + 2ℤ)`. -/
theorem reachable_iff (k m : ℝ) :
    ReflTransGen Step k m ↔ (∃ n : ℤ, m = k + 2 * n) ∨ ∃ n : ℤ, m = -k + 2 * n := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl ⟨0, by simp⟩
    | tail _ h ih =>
      rcases h with ⟨a⟩ | ⟨a⟩ | ⟨a⟩ <;> rcases ih with ⟨n, hn⟩ | ⟨n, hn⟩
      · exact .inl ⟨n + 1, by push_cast; linarith⟩
      · exact .inr ⟨n + 1, by push_cast; linarith⟩
      · exact .inl ⟨n - 1, by push_cast; linarith⟩
      · exact .inr ⟨n - 1, by push_cast; linarith⟩
      · exact .inr ⟨1 - n, by push_cast; linarith⟩
      · exact .inl ⟨1 - n, by push_cast; linarith⟩
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact reachable_even k n
    · have h := (ReflTransGen.single (Step.dual k)).trans (reachable_even (2 - k) (n - 1))
      convert h using 1
      push_cast; ring

/-- **Remark 3.1**: `k - 1/2` is reached from `k` only when `k ∈ 1/4 + ℤ`. -/
theorem half_shift (k : ℝ) : ReflTransGen Step k (k - 1 / 2) ↔ ∃ n : ℤ, k = 1 / 4 + n := by
  rw [reachable_iff]
  constructor
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · have h1 : (4 * n : ℝ) = -1 := by linarith
      have h2 : 4 * n = -1 := by exact_mod_cast h1
      omega
    · exact ⟨n, by linarith⟩
  · rintro ⟨n, rfl⟩
    exact .inr ⟨n, by ring⟩

/-- **Remark 3.1, the consequence**: the weights reached from `3/2` are those in `1/2 + ℤ`. In
particular `1 = 3/2 - 1/2` is not reached. -/
theorem from_three_halves (m : ℝ) :
    (ReflTransGen Step (3 / 2) m ↔ ∃ n : ℤ, m = 1 / 2 + n) ∧ ¬ ReflTransGen Step (3 / 2) 1 := by
  have h : ∀ m : ℝ, ReflTransGen Step (3 / 2) m ↔ ∃ n : ℤ, m = 1 / 2 + n := by
    intro m
    rw [reachable_iff]
    constructor
    · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
      · exact ⟨2 * n + 1, by push_cast; ring⟩
      · exact ⟨2 * n - 2, by push_cast; ring⟩
    · rintro ⟨n, rfl⟩
      rcases Int.even_or_odd' n with ⟨j, rfl | rfl⟩
      · exact .inr ⟨j + 1, by push_cast; ring⟩
      · exact .inl ⟨j, by push_cast; ring⟩
  refine ⟨h m, fun h1 => ?_⟩
  obtain ⟨n, hn⟩ := (h 1).1 h1
  have h2 : (2 * n : ℝ) = 1 := by linarith
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

end MeasureDeformation
