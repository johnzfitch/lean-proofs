/-
"Beyond the Communication Map", Theorem 4.1 for a general Jordan algebra `J`, with the square roots
given as elements of `J`.

* Part (a): `tr P(a)K = tr(a² ∘ K)` for every linear functional `tr` whose form `tr(x ∘ y)` is
  associative. With `a = q^{1/2}` this is `tr S = ⟨q, K⟩`.
* Part (b): for orthogonal idempotents `E_a`, a combination `q = ∑ γ_a E_a` pairs only with the
  diagonal Peirce components of `K`.
* Part (c), first sentence: with `a = q^{1/2}`, `b = K^{1/2}`, `s = S^{1/2}` and `S = P(a)K`, the
  operator `𝒰 = P(s)⁻¹ P(a) P(b)` is an automorphism of `J`, and `P(a) P(b) = P(s) 𝒰`.

Here the square roots `a`, `b`, `s` are given. That they exist in every Euclidean Jordan algebra,
and the theorem for the cones of the paper, is in `JordanSpectral.lean` and `JordanCone.lean`.
-/
import CommunicationTransport.Jordan
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace CommunicationTransport

open Finset

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J] [IsScalarTower ℝ J J] [SMulCommClass ℝ J J]

/-! ### Part (a) -/

/-- Theorem 4.1(a) in a Jordan algebra: `tr S = ⟨a², K⟩` for `S = P(a)K`. It holds for every linear
functional `tr` with an associative form, in particular for `a = q^{1/2}` with `q` on the boundary
of the cone. The Jordan identity is not used. -/
theorem Jordan.trace_quad (tr : J →ₗ[ℝ] ℝ) (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (a K : J) :
    tr (P a K) = tr (a * a * K) := by
  rw [P_apply, map_sub, map_smul, ← htr, smul_eq_mul]; ring

/-! ### Part (b) -/

/-- The Peirce component of `K` for two orthogonal idempotents, `P(E + F) - P(E) - P(F)`. -/
def Jordan.peirce (E F : J) : Module.End ℝ J := P (E + F) - P E - P F

lemma Jordan.peirce_apply (E F K : J) :
    peirce E F K = (2 : ℝ) • (E * (F * K) + F * (E * K)) - (2 : ℝ) • (E * F * K) := by
  simp only [peirce, LinearMap.sub_apply, P_apply, add_mul, mul_add, mul_comm F E]
  module

variable {ι : Type*} {s : Finset ι} {E : ι → J} {γ : ι → ℝ}

/-- A complete system of idempotents decomposes `J`: `K = ∑_a K_aa + ∑_{a<b} K_ab`, written here
with the sum over all ordered pairs and the factor `1/2`. -/
theorem Jordan.peirce_decomposition [DecidableEq ι] (h1 : ∑ i ∈ s, E i = 1) (K : J) :
    K = ∑ i ∈ s, P (E i) K + (1 / 2 : ℝ) • ∑ i ∈ s, ∑ j ∈ s.erase i, peirce (E i) (E j) K := by
  have h2 : ∀ i, peirce (E i) (E i) K = (2 : ℝ) • P (E i) K := by
    intro i; rw [peirce_apply, P_apply]; module
  have h3 : ∑ i ∈ s, ∑ j ∈ s, peirce (E i) (E j) K = (2 : ℝ) • K := by
    simp_rw [peirce_apply, sum_sub_distrib, ← smul_sum, sum_add_distrib]
    have e1 : ∑ i ∈ s, ∑ j ∈ s, E i * (E j * K) = K := by
      simp_rw [← mul_sum, ← sum_mul, h1, one_mul]
    have e2 : ∑ i ∈ s, ∑ j ∈ s, E j * (E i * K) = K := by
      rw [sum_comm]; exact e1
    have e3 : ∑ i ∈ s, ∑ j ∈ s, E i * E j * K = K := by
      simp_rw [← sum_mul, ← mul_sum, ← sum_mul, h1, one_mul]
    rw [e1, e2, e3]; module
  have h4 : ∑ i ∈ s, ∑ j ∈ s, peirce (E i) (E j) K =
      ∑ i ∈ s, (2 : ℝ) • P (E i) K + ∑ i ∈ s, ∑ j ∈ s.erase i, peirce (E i) (E j) K := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← h2, add_sum_erase s (fun j => peirce (E i) (E j) K) hi]
  rw [h3, ← smul_sum] at h4
  have h5 := congrArg (fun x => (1 / 2 : ℝ) • x) h4
  simp only [smul_add, smul_smul] at h5
  norm_num at h5
  simpa using h5

/-- Theorem 4.1(b) in a Jordan algebra. For orthogonal idempotents `E_a` and `q = ∑ γ_a E_a`,
`⟨q, K⟩ = ∑ γ_a tr(E_a ∘ K) = ∑ γ_a ⟨E_a, K_aa⟩`, and every off-diagonal component `K_ab` pairs to
zero with `q`. -/
theorem Jordan.trace_peirce (tr : J →ₗ[ℝ] ℝ) (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hi : ∀ i ∈ s, E i * E i = E i) (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → E i * E j = 0) (K : J) :
    tr ((∑ i ∈ s, γ i • E i) * K) = ∑ i ∈ s, γ i * tr (E i * K) ∧
    tr ((∑ i ∈ s, γ i • E i) * K) = ∑ i ∈ s, γ i * tr (E i * P (E i) K) ∧
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → tr ((∑ i ∈ s, γ i • E i) * peirce (E i) (E j) K) = 0 := by
  have h1 : ∀ K, tr ((∑ i ∈ s, γ i • E i) * K) = ∑ i ∈ s, γ i * tr (E i * K) := by
    intro K; simp [sum_mul, map_sum, smul_mul_assoc]
  refine ⟨h1 K, ?_, fun i hii j hj hij => ?_⟩
  · rw [h1]
    refine sum_congr rfl fun i hii => ?_
    rw [P_apply, mul_sub, map_sub, mul_smul_comm, map_smul, ← htr, ← htr, ← htr, hi i hii, hi i hii,
      smul_eq_mul]
    ring
  · rw [h1]
    refine sum_eq_zero fun k hk => ?_
    have h2 : ∀ x y z w : J, tr (x * (y * (z * w))) = tr (x * y * z * w) := by
      intro x y z w; rw [htr, htr]
    have e1 : E k * E i * E j = 0 := by
      by_cases h : k = i
      · rw [h, hi i hii, ho i hii j hj hij]
      · rw [ho k hk i hii h, zero_mul]
    have e2 : E k * E j * E i = 0 := by
      by_cases h : k = j
      · rw [h, hi j hj, ho j hj i hii hij.symm]
      · rw [ho k hk j hj h, zero_mul]
    rw [peirce_apply, ho i hii j hj hij, zero_mul, smul_zero, sub_zero, mul_smul_comm, map_smul,
      mul_add, map_add, h2, h2, e1, e2]
    simp

/-! ### Part (c) -/

/-- An automorphism of the Jordan algebra: a bijective linear map that preserves the product. -/
def Jordan.IsAut (T : Module.End ℝ J) : Prop := Function.Bijective T ∧ ∀ x y, T (x * y) = T x * T y

/-- An element of the structure group, `P(Tx) = T P(x) T'`, that fixes the unit is an
automorphism. -/
lemma Jordan.isAut_of_quad [FiniteDimensional ℝ J] {T T' : Module.End ℝ J}
    (h : ∀ x, P (T x) = T * P x * T') (h1 : T 1 = 1) : IsAut T := by
  have h2 : T * T' = 1 := by
    have := h 1
    rwa [h1, P_one, mul_one, eq_comm] at this
  have h3 : T' * T = 1 := mul_eq_one_comm.1 h2
  have h4 : T' 1 = 1 := by
    have := LinearMap.congr_fun h3 1
    rwa [Module.End.mul_apply, h1] at this
  have h5 : ∀ x, T (x * x) = T x * T x := by
    intro x
    rw [← P_apply_one, ← P_apply_one, h, Module.End.mul_apply, h4, Module.End.mul_apply]
  refine ⟨⟨fun x y hxy => ?_, fun y => ⟨T' y, LinearMap.congr_fun h2 y⟩⟩, fun x y => ?_⟩
  · have := congrArg T' hxy
    rwa [← Module.End.mul_apply, ← Module.End.mul_apply, h3] at this
  · have h6 := h5 (x + y)
    simp only [map_add, add_mul, mul_add, h5, mul_comm y x, mul_comm (T y) (T x)] at h6
    have h7 : (2 : ℝ) • T (x * y) = (2 : ℝ) • (T x * T y) := by
      linear_combination (norm := module) h6
    exact smul_right_injective J two_ne_zero h7

variable [IsCommJordan J] [FiniteDimensional ℝ J]

/-- Theorem 4.1(c), first sentence, in a finite-dimensional Jordan algebra. Let `a`, `b`, `s` be
square roots of `q`, `K` and `S = P(a)K`, and let `s'` satisfy `P(s') = P(s)⁻¹`, as `S^{-1/2}` does.
Then `𝒰 = P(s') P(a) P(b)` is an automorphism of `J` and `P(a) P(b) = P(s) 𝒰`. -/
theorem Jordan.polar_lift {a b s s' : J} (hs : s * s = P a (b * b)) (hs' : P s' * P s = 1) :
    IsAut (P s' * P a * P b) ∧ P a * P b = P s * (P s' * P a * P b) := by
  refine ⟨isAut_of_quad (T' := P b * P a * P s') (fun x => ?_) ?_, ?_⟩
  · rw [Module.End.mul_apply, Module.End.mul_apply, fundamental_formula, fundamental_formula,
      fundamental_formula]
    simp only [mul_assoc]
  · rw [Module.End.mul_apply, Module.End.mul_apply, P_apply_one, ← hs, ← P_apply_one,
      ← Module.End.mul_apply, hs', Module.End.one_apply]
  · have h : P s * P s' = 1 := mul_eq_one_comm.1 hs'
    rw [← mul_assoc, ← mul_assoc, h, one_mul]

end CommunicationTransport
