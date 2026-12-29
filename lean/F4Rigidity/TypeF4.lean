/-
The step "identify" in the proof of Lemma 11.1 of "Eiconal Algebras in Dimension Twenty-Six", for
root systems: the root count for the root systems of Mathlib, and the Cartan matrix of type `F₄`.

`root_count` is the count without the classification: for an irreducible reduced crystallographic
root system the sum of the rank and the number of roots is not 49, 50 or 51, and if it is 52, then
the roots have the coordinates of `F₄`. From the coordinates one reads off the simple roots
`e₂ - e₃`, `e₃ - e₄`, `e₄`, `½(e₁ - e₂ - e₃ - e₄)`, whose Cartan matrix is `CartanMatrix.F₄`.
-/
import F4Rigidity.Coordinates
import F4Rigidity.RootSets
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

namespace F4Rigidity

open Module Finset

variable {ι K M N : Type*} [Finite ι] [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] (P : RootPairing ι K M N) [P.IsRootSystem] [P.IsCrystallographic]

/-- Coordinates of type `F₄` for a root system: the roots correspond to the 48 vectors `±2e_i`,
`±2e_i ± 2e_j` and `(±1,±1,±1,±1)`, which are twice the usual coordinate vectors, and the pairing
of a root `a` with the coroot of `b` is `2 X_a · X_b / X_b · X_b`. -/
def HasF4Coordinates (X : ι → Fin 4 → ℤ) : Prop :=
  Function.Injective X ∧ Set.range X = {v | IsF4Root v} ∧
    ∀ a b, P.pairingIn ℤ a b * ∑ k, X b k ^ 2 = 2 * ∑ k, X a k * X b k

/-- The root count without the classification of root systems: for an irreducible reduced
crystallographic root system the sum of the rank and the number of roots is not 49, 50 or 51. If it
is 52, then the root system has the coordinates of `F₄`. For the root system of a simple Lie algebra
this sum is the dimension of the Lie algebra. -/
theorem root_count [P.IsReduced] [P.IsIrreducible] :
    (finrank K M + Nat.card ι < 49 ∨ 52 ≤ finrank K M + Nat.card ι) ∧
      (finrank K M + Nat.card ι = 52 → ∃ X, HasF4Coordinates P X) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]
  by_cases hG : P.IsG2
  · have h1 : Nat.card ι = 12 := by
      have := RootPairing.IsG2.toEmbeddedG2 P
      exact RootPairing.EmbeddedG2.card_index_eq_twelve P
    have h2 : finrank K M = 2 := by
      have := RootPairing.IsG2.toEmbeddedG2 P
      have := finrank_eq_card_basis (RootPairing.EmbeddedG2.basis P)
      simpa using this
    rw [Nat.card_eq_fintype_card] at h1
    omega
  · have hG' : P.IsNotG2 := P.not_isG2_iff_isNotG2.1 hG
    obtain ⟨E, R, hE, hn⟩ := exists_rootSet P
    rw [← hE]
    refine ⟨?_, fun h => ?_⟩
    · by_contra h
      push Not at h
      obtain ⟨h1, h2, h3, -⟩ := R.count h.1 (by omega)
      have h4 := R.card_add_card
      omega
    · obtain ⟨X, h1, h2, h3⟩ := R.exists_coordinates h
      exact ⟨X, h1, h2, fun a b => by rw [← hn]; exact h3 a b⟩

/-! ### The simple roots of `F₄` -/

/-- The simple roots `e₂ - e₃`, `e₃ - e₄`, `e₄`, `½(e₁ - e₂ - e₃ - e₄)`, multiplied by 2. -/
def simpleRoot : Fin 4 → Fin 4 → ℤ :=
  ![![0, 2, -2, 0], ![0, 0, 2, -2], ![0, 0, 0, 2], ![1, -1, -1, -1]]

/-- The coroots, scaled by a common factor: `8 v / |v|²`. -/
def dualVec (v : Fin 4 → ℤ) : Fin 4 → ℤ := if ∑ i, v i ^ 2 = 4 then 2 • v else v

/-- The coefficients of a root in the simple roots. -/
def rootCoeff (v : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![(v 0 + v 1) / 2, (2 * v 0 + v 1 + v 2) / 2, (3 * v 0 + v 1 + v 2 + v 3) / 2, v 0]

/-- The coefficients of a coroot in the simple coroots. -/
def corootCoeff (v : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![(v 0 + v 1) / 2, (2 * v 0 + v 1 + v 2) / 2, (3 * v 0 + v 1 + v 2 + v 3) / 4, v 0 / 2]

private lemma simpleRoot_mem : ∀ i, simpleRoot i ∈ f4Roots := by decide +kernel

private lemma root_eq_sum : ∀ v ∈ f4Roots, ∀ j, v j = ∑ i, rootCoeff v i * simpleRoot i j := by
  decide +kernel

private lemma coroot_eq_sum : ∀ v ∈ f4Roots, ∀ j,
    dualVec v j = ∑ i, corootCoeff (dualVec v) i * dualVec (simpleRoot i) j := by
  decide +kernel

private lemma dualVec_eq : ∀ v ∈ f4Roots, ∀ j, (∑ i, v i ^ 2) * dualVec v j = 8 * v j := by
  decide +kernel

private lemma sum_sq_pos : ∀ v ∈ f4Roots, 0 < ∑ i, v i ^ 2 := by decide +kernel

private lemma simple_cartan : ∀ i j, CartanMatrix.F₄ i j * ∑ k, simpleRoot j k ^ 2 =
    2 * ∑ k, simpleRoot i k * simpleRoot j k := by
  decide +kernel

private lemma simple_nonpos : ∀ i j, i ≠ j → ∑ k, simpleRoot i k * simpleRoot j k ≤ 0 := by
  decide +kernel

private lemma cartan_nonpos (i j : Fin 4) (h : i ≠ j) : CartanMatrix.F₄ i j ≤ 0 := by
  by_contra! h0
  have h1 := mul_pos h0 (sum_sq_pos _ (simpleRoot_mem j))
  have h2 := simple_cartan i j
  have h3 := simple_nonpos i j h
  omega

private lemma simpleRoot_inj : ∀ i j, simpleRoot i = simpleRoot j → i = j := by decide +kernel

private lemma double_mem : ∀ k, (fun j => if j = k then 2 else 0 : Fin 4 → ℤ) ∈ f4Roots := by
  decide +kernel

omit [Finite ι] [CharZero K] [P.IsCrystallographic] in
/-- An element of the weight space that is orthogonal to all coroots is zero. -/
lemma eq_zero_of_coroot {m : M} (h : ∀ b, P.toLinearMap m (P.coroot b) = 0) : m = 0 := by
  have h1 : P.toLinearMap m = 0 := by
    refine LinearMap.ext fun n => ?_
    have hn : n ∈ Submodule.span K (Set.range P.coroot) := by
      rw [RootPairing.IsRootSystem.span_coroot_eq_top]; trivial
    induction hn using Submodule.span_induction with
    | mem n hn => obtain ⟨b, rfl⟩ := hn; exact h b
    | zero => simp
    | add _ _ _ _ h h' => rw [map_add, h, h', LinearMap.zero_apply, LinearMap.zero_apply,
        LinearMap.zero_apply, add_zero]
    | smul _ _ _ h => rw [map_smul, h, LinearMap.zero_apply, LinearMap.zero_apply, smul_zero]
  exact P.toPerfPair.injective (by rw [map_zero]; exact h1)

section Coordinates

variable {P} {X : ι → Fin 4 → ℤ} (hX : HasF4Coordinates P X)

include hX

omit [Finite ι] [CharZero K] [P.IsRootSystem] in
lemma HasF4Coordinates.mem (a : ι) : X a ∈ f4Roots := by
  rw [mem_f4Roots]
  have : X a ∈ Set.range X := ⟨a, rfl⟩
  rwa [hX.2.1] at this

omit [Finite ι] [CharZero K] [P.IsRootSystem] in
lemma HasF4Coordinates.exists_eq {v : Fin 4 → ℤ} (hv : v ∈ f4Roots) : ∃ a, X a = v := by
  have : v ∈ Set.range X := by rw [hX.2.1]; exact mem_f4Roots.1 hv
  exact this

omit [Finite ι] [CharZero K] [P.IsRootSystem] in
/-- The pairing with the coroot of `b` in terms of the vector `8 X_b / |X_b|²`. -/
lemma HasF4Coordinates.pairing_dual (a b : ι) :
    4 * P.pairingIn ℤ a b = ∑ k, X a k * dualVec (X b) k := by
  have h1 := hX.2.2 a b
  have h2 := dualVec_eq (X b) (hX.mem b)
  have h3 := sum_sq_pos (X b) (hX.mem b)
  refine mul_left_cancel₀ h3.ne' ?_
  rw [mul_sum]
  have h4 : ∀ k, (∑ i, X b i ^ 2) * (X a k * dualVec (X b) k) = 8 * (X a k * X b k) :=
    fun k => by linear_combination X a k * h2 k
  rw [sum_congr rfl fun k _ => h4 k, ← mul_sum]
  linear_combination 4 * h1

omit [Finite ι] [CharZero K] in
/-- A linear relation between coordinate vectors is one between the roots. -/
lemma HasF4Coordinates.root_eq {κ : Type*} [Fintype κ] {a : ι} {s : κ → ι} {c : κ → ℤ}
    (h : ∀ j, X a j = ∑ i, c i * X (s i) j) : P.root a = ∑ i, c i • P.root (s i) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_coroot P fun b => ?_
  have h1 : P.pairingIn ℤ a b = ∑ i, c i * P.pairingIn ℤ (s i) b := by
    refine mul_left_cancel₀ (four_ne_zero (α := ℤ)) ?_
    rw [hX.pairing_dual, mul_sum]
    have h2 : ∀ i, 4 * (c i * P.pairingIn ℤ (s i) b) =
        ∑ k, c i * X (s i) k * dualVec (X b) k := fun i => by
      rw [mul_left_comm, hX.pairing_dual, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [sum_congr rfl fun i _ => h2 i, sum_comm]
    exact sum_congr rfl fun k _ => by rw [h k, sum_mul]
  have h2 : P.pairing a b = ∑ i, (c i : K) * P.pairing (s i) b := by
    simp only [← P.algebraMap_pairingIn ℤ, eq_intCast, h1]
    push_cast; rfl
  rw [map_sub, LinearMap.sub_apply, P.root_coroot_eq_pairing, h2, map_sum, LinearMap.sum_apply,
    sub_eq_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, P.root_coroot_eq_pairing]

omit [Finite ι] [CharZero K] in
/-- A linear relation between the vectors `8 X_a / |X_a|²` is one between the coroots. -/
lemma HasF4Coordinates.coroot_eq {κ : Type*} [Fintype κ] {a : ι} {s : κ → ι} {c : κ → ℤ}
    (h : ∀ j, dualVec (X a) j = ∑ i, c i * dualVec (X (s i)) j) :
    P.coroot a = ∑ i, c i • P.coroot (s i) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_coroot P.flip fun b => ?_
  have h1 : P.pairingIn ℤ b a = ∑ i, c i * P.pairingIn ℤ b (s i) := by
    refine mul_left_cancel₀ (four_ne_zero (α := ℤ)) ?_
    rw [hX.pairing_dual, mul_sum]
    have h2 : ∀ i, 4 * (c i * P.pairingIn ℤ b (s i)) =
        ∑ k, X b k * (c i * dualVec (X (s i)) k) := fun i => by
      rw [mul_left_comm, hX.pairing_dual, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [sum_congr rfl fun i _ => h2 i, sum_comm]
    exact sum_congr rfl fun k _ => by rw [h k, mul_sum]
  have h2 : P.pairing b a = ∑ i, (c i : K) * P.pairing b (s i) := by
    simp only [← P.algebraMap_pairingIn ℤ, eq_intCast, h1]
    push_cast; rfl
  change P.toLinearMap (P.root b) (P.coroot a - ∑ i, c i • P.coroot (s i)) = 0
  rw [map_sub, P.root_coroot_eq_pairing, h2, map_sum, sub_eq_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul, P.root_coroot_eq_pairing]

omit [Finite ι] [CharZero K] [P.IsRootSystem] in
/-- The four short roots `e₁, …, e₄`. -/
lemma HasF4Coordinates.exists_frame :
    ∃ s : Fin 4 → ι, ∀ k, X (s k) = fun j => if j = k then 2 else 0 :=
  ⟨fun k => (hX.exists_eq (double_mem k)).choose,
    fun k => (hX.exists_eq (double_mem k)).choose_spec⟩

omit [Finite ι] [CharZero K] [P.IsRootSystem] in
/-- The coordinates of a root are its pairings with the coroots of `e₁, …, e₄`. -/
lemma HasF4Coordinates.pairing_frame {s : Fin 4 → ι}
    (hs : ∀ k, X (s k) = fun j => if j = k then 2 else 0) (a : ι) (k : Fin 4) :
    P.pairingIn ℤ a (s k) = X a k := by
  have h := hX.2.2 a (s k)
  rw [hs] at h
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, ite_pow] at h
  norm_num at h
  linarith

omit [Finite ι] in
/-- Every coroot is a rational combination of the coroots of `e₁, …, e₄`. -/
lemma HasF4Coordinates.four_coroot {s : Fin 4 → ι}
    (hs : ∀ k, X (s k) = fun j => if j = k then 2 else 0) (a : ι) :
    (4 : ℤ) • P.coroot a = ∑ i, dualVec (X a) i • P.coroot (s i) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_coroot P.flip fun b => ?_
  have h1 : 4 * P.pairingIn ℤ b a = ∑ i, dualVec (X a) i * P.pairingIn ℤ b (s i) := by
    rw [hX.pairing_dual]
    exact sum_congr rfl fun k _ => by rw [hX.pairing_frame hs, mul_comm]
  have h2 : 4 * P.pairing b a = ∑ i, (dualVec (X a) i : K) * P.pairing b (s i) := by
    simp only [← P.algebraMap_pairingIn ℤ, eq_intCast]
    exact_mod_cast h1
  change P.toLinearMap (P.root b)
    ((4 : ℤ) • P.coroot a - ∑ i, dualVec (X a) i • P.coroot (s i)) = 0
  rw [map_sub, map_zsmul, P.root_coroot_eq_pairing, zsmul_eq_mul, map_sum, sub_eq_zero]
  push_cast
  rw [h2]
  refine sum_congr rfl fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul, P.root_coroot_eq_pairing]

omit [Finite ι] [CharZero K] [P.IsRootSystem] in
lemma HasF4Coordinates.sum_sq_mul_dualVec (a : ι) (j : Fin 4) :
    (∑ i, X a i ^ 2) * dualVec (X a) j = 8 * X a j := dualVec_eq (X a) (hX.mem a) j

/-- A root system with the coordinates of `F₄` has a base whose Cartan matrix is Mathlib's
`CartanMatrix.F₄`. -/
theorem HasF4Coordinates.exists_base :
    ∃ (b : P.Base) (e : Fin 4 ≃ b.support), (∀ i, X (e i) = simpleRoot i) ∧
      ∀ i j, b.cartanMatrix (e i) (e j) = CartanMatrix.F₄ i j := by
  classical
  choose s hs using fun i => hX.exists_eq (simpleRoot_mem i)
  have hsi : Function.Injective s := fun i j h =>
    simpleRoot_inj i j (by rw [← hs, ← hs, h])
  have hpair : ∀ i j, P.pairingIn ℤ (s i) (s j) = CartanMatrix.F₄ i j := fun i j => by
    have h1 := hX.2.2 (s i) (s j)
    have h2 := sum_sq_pos _ (hX.mem (s j))
    rw [hs, hs] at h1
    rw [hs] at h2
    exact mul_right_cancel₀ h2.ne' (h1.trans (simple_cartan i j).symm)
  have hli : LinearIndependent K fun i => P.root (s i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have key : ∀ k, ∑ i, g i * (simpleRoot i k : K) = 0 := fun k => by
      obtain ⟨f, hf⟩ := hX.exists_eq (double_mem k)
      have h1 : ∀ i, P.pairingIn ℤ (s i) f = simpleRoot i k := fun i => by
        have h2 := hX.2.2 (s i) f
        rw [hs, hf] at h2
        simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, ite_pow] at h2
        norm_num at h2
        linarith
      have h3 := congrArg (fun m => P.toLinearMap m (P.coroot f)) hg
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_zero,
        LinearMap.zero_apply, P.root_coroot_eq_pairing, smul_eq_mul, ← P.algebraMap_pairingIn ℤ,
        h1, eq_intCast] at h3
      exact h3
    have k0 := key 0
    have k1 := key 1
    have k2 := key 2
    have k3 := key 3
    simp only [Fin.sum_univ_four, simpleRoot] at k0 k1 k2 k3
    norm_num at k0 k1 k2 k3
    have g3 : g 3 = 0 := k0
    have g0 : g 0 = 0 := by rw [g3] at k1; simpa using k1
    have g1 : g 1 = 0 := by rw [g3, g0] at k2; simpa using k2
    have g2 : g 2 = 0 := by rw [g3, g1] at k3; simpa using k3
    intro i
    fin_cases i
    exacts [g0, g1, g2, g3]
  let S : Finset ι := univ.image s
  have hS : (S : Set ι) = Set.range s := by simp [S]
  let b : P.Base := RootPairing.Base.mkOfPairwiseLEZero P (s := S)
    (by rw [hS, linearIndepOn_range_iff hsi]; exact hli)
    (by
      rw [hS]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      rw [hpair]
      exact cartan_nonpos i j fun h => hij (by rw [h]))
    (fun a => by
      rw [hX.coroot_eq (s := s) (c := corootCoeff (dualVec (X a))) fun j => by
        simp only [hs]; exact coroot_eq_sum (X a) (hX.mem a) j]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨s i, by rw [hS]; exact ⟨i, rfl⟩, rfl⟩))
    (fun a => by
      rw [hX.root_eq (s := s) (c := rootCoeff (X a)) fun j => by
        simp only [hs]; exact root_eq_sum (X a) (hX.mem a) j]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨s i, by rw [hS]; exact ⟨i, rfl⟩, rfl⟩))
  have hbS : b.support = S := RootPairing.Base.mkOfPairwiseLEZero_support ..
  let e : Fin 4 → b.support := fun i => ⟨s i, by rw [hbS]; exact mem_image_of_mem _ (mem_univ i)⟩
  have he : Function.Bijective e := by
    refine ⟨fun i j h => hsi (congrArg Subtype.val h), fun ⟨a, ha⟩ => ?_⟩
    rw [hbS] at ha
    obtain ⟨i, -, rfl⟩ := mem_image.1 ha
    exact ⟨i, rfl⟩
  exact ⟨b, Equiv.ofBijective e he, hs, fun i j => hpair i j⟩

end Coordinates

end F4Rigidity
