/-
"Eiconal Algebras in Dimension Twenty-Six", Section 9, and "The Weight-Four Datum", Section 2: the
weights of tensors of degree two and of alternating tensors of degree three.

Let `E` be an eiconal algebra over `k`, and let `b` be a split basis of `K ⊗ E`. The vectors
`bᵢ ⊗ bⱼ` span `K ⊗ (V ⊗ V)` and have the weights `wtᵢ + wtⱼ` (`weightSpan_tensor`). For an
alternating trilinear map `m` on `V` with values in a module the vectors `m(bᵢ, bⱼ, b_l)` have the
weights `wtᵢ + wtⱼ + wt_l`. The scan `scan_1274` goes through these sums. The number `(μ + 2ρ, μ)`
is 36 only if two of the indices are equal or if they are `2, 16, 25` up to order. So every stable
subspace `N ≠ 0` of the span on which the Casimir operator is 36 contains `m(b₂, b₁₆, b₂₅)`
(`mem_of_alternating`). The weight of this vector is `ω₂`.
-/
import AlbertModules.Extension
import EiconalAlgebra.SecondTensors

namespace AlbertModules

/-! ### The scan of the weights -/

/-- The number `4 (μ + 2ρ, μ)` for a function on the numbers `0, 1, 2, 3`. -/
def casZ (w : ℕ → ℤ) : ℤ := w 0 * w 0 + w 1 * w 1 + w 2 * w 2 + w 3 * w 3 +
  (22 * w 0 + 10 * w 1 + 6 * w 2 + 2 * w 3)

/-- `x` is one of the numbers 2, 16, 25. -/
def in1274 (x : ℕ) : Bool := x == 2 || x == 16 || x == 25

lemma scan_1274 : allB 26 fun i => allB 26 fun j => allB 26 fun k =>
    bif casZ (fun l => wt i l + wt j l + wt k l) == 144 then
      i == j || j == k || i == k || (in1274 i && in1274 j && in1274 k) else true := by
  decide +kernel

open EiconalAlgebra EiconalAlgebra.MetricAlgebra
open Module (Basis finrank End)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

lemma casN_eq (w : Fin 4 → ℤ) (v : ℕ → ℤ) (h : ∀ j : Fin 4, w j = v j) : casN w = casZ v := by
  simp only [casN, Fin.sum_univ_four, h, casZ, weylVec]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  change v 0 * v 0 + 2 * 11 * v 0 + (v 1 * v 1 + 2 * 5 * v 1) + (v 2 * v 2 + 2 * 3 * v 2) +
    (v 3 * v 3 + 2 * 1 * v 3) = _
  ring

lemma abs_wtV_le (i : Fin 26) (j : Fin 4) : |wtV i j| ≤ 2 := by
  have h : ∀ i : Fin 26, ∀ j : Fin 4, |wt i j| ≤ 2 := by decide +kernel
  exact h i j

section Tensor

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-! ### The module `V ⊗ V` -/

variable (k V) in
/-- The action of the operators `X` on `V ⊗ V`, as a linear map in `X`. -/
noncomputable def actL : End k V →ₗ[k] End k (V ⊗[k] V) where
  toFun := TwoTensor.act
  map_add' X Y := TensorProduct.ext' fun x y => by
    simp only [TwoTensor.act_tmul, LinearMap.add_apply, TensorProduct.add_tmul,
      TensorProduct.tmul_add]
    abel
  map_smul' a X := TensorProduct.ext' fun x y => by
    simp only [TwoTensor.act_tmul, LinearMap.smul_apply, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_add, RingHom.id_apply]

lemma actL_tmul (X : End k V) (x y : V) : actL k V X (x ⊗ₜ y) = X x ⊗ₜ y + x ⊗ₜ X y := rfl

lemma actL_apply (X : End k V) (t : V ⊗[k] V) : actL k V X t = TwoTensor.act X t := rfl

lemma actL_commutator (X Y : End k V) :
    actL k V (X * Y - Y * X) = actL k V X * actL k V Y - actL k V Y * actL k V X :=
  TensorProduct.ext' fun x y => by
    simp only [actL_tmul, LinearMap.sub_apply, Module.End.mul_apply, map_add,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel

variable (E : EiconalAlgebra k V)

/-- A linear map that respects all commutators gives a module. -/
lemma isRep_of_commutator {W : Type*} [AddCommGroup W] [Module k W] {φ : End k V →ₗ[k] End k W}
    (h : ∀ X Y, φ (X * Y - Y * X) = φ X * φ Y - φ Y * φ X) : IsRep E φ := fun _ _ _ _ => h _ _

lemma isRep_actL : IsRep E (actL k V) := isRep_of_commutator E actL_commutator

lemma isRep_id : IsRep E LinearMap.id := fun _ _ _ _ => rfl

lemma isEquivariant_mk :
    IsEquivariant E LinearMap.id LinearMap.id (actL k V) (TensorProduct.mk k V V) :=
  fun _ _ _ _ => rfl

variable {E} [CharZero k] [FiniteDimensional k V] {K : Type*} [Field K] [Algebra k K]
  {b : Basis (Fin 26) K (K ⊗[k] V)}
  (h : IsSplitBasis (E.baseChange K).toMetricAlgebra b)

/-- `x ⊗ y` in `K ⊗ (V ⊗ V)` for `x` and `y` in `K ⊗ V`. -/
noncomputable def tensorK (x y : K ⊗[k] V) : K ⊗[k] (V ⊗[k] V) :=
  extBil K (TensorProduct.mk k V V) x y

omit [CharZero k] [FiniteDimensional k V] in
lemma tensorK_tmul (a c : K) (x y : V) :
    tensorK (a ⊗ₜ[k] x) (c ⊗ₜ[k] y) = (a * c) ⊗ₜ[k] (x ⊗ₜ[k] y) := by
  rw [tensorK, extBil_tmul]; rfl

variable [CharZero K]

include h in
lemma weightSpan_ext : WeightSpan (E.baseChange K) b (extRep K LinearMap.id) ⊤ b
    fun i => wtV i := by
  rw [extRep_id]; exact weightSpan_basis h

include h in
/-- The vectors `bᵢ ⊗ bⱼ` of a split basis span `K ⊗ (V ⊗ V)`, and their weights are the sums of the
weights of the factors. -/
lemma weightSpan_tensor : WeightSpan (E.baseChange K) b (extRep K (actL k V)) ⊤
    (fun p : Fin 26 × Fin 26 => tensorK (b p.1) (b p.2)) fun p => wtV p.1 + wtV p.2 := by
  have h1 : (⊤ : Submodule k (V ⊗[k] V)) ≤ Submodule.map₂ (TensorProduct.mk k V V) ⊤ ⊤ := by
    rw [TensorProduct.map₂_mk_top_top_eq_top]
  have h3 := map₂_extend K h1
  simp only [Submodule.baseChange_top] at h3
  have h4 := ((isEquivariant_mk E).extend K).weightSpan h3 (weightSpan_ext h) (weightSpan_ext h)
  exact h4

/-! ### Alternating maps of degree three -/

variable {W : Type*} [AddCommGroup W] [Module k W] (m : V ⊗[k] V →ₗ[k] V →ₗ[k] W)

/-- `m(x, y, z)` for `x, y, z` in `K ⊗ V`. -/
noncomputable def tripleK (x y z : K ⊗[k] V) : K ⊗[k] W := extBil K m (tensorK x y) z

omit [CharZero k] [FiniteDimensional k V] [CharZero K] in
lemma tripleK_tmul (a c d : K) (x y z : V) : tripleK m (a ⊗ₜ x) (c ⊗ₜ y) (d ⊗ₜ z) =
    (a * c * d) ⊗ₜ m (x ⊗ₜ y) z := by
  rw [tripleK, tensorK_tmul, extBil_tmul]

variable {m} (h1 : ∀ x y z, m (y ⊗ₜ x) z = -m (x ⊗ₜ y) z)
  (h2 : ∀ x y z, m (y ⊗ₜ z) x = m (x ⊗ₜ y) z)

omit [CharZero k] [FiniteDimensional k V] [CharZero K] in
include h1 in
lemma tripleK_swap (x y z : K ⊗[k] V) : tripleK m y x z = -tripleK m x y z := by
  induction x with
  | add x x' h h' =>
    simp only [tripleK, tensorK, map_add, LinearMap.add_apply] at h h' ⊢; rw [h, h']; abel
  | tmul a x =>
  induction y with
  | add y y' h h' =>
    simp only [tripleK, tensorK, map_add, LinearMap.add_apply] at h h' ⊢; rw [h, h']; abel
  | tmul c y =>
  induction z with
  | add z z' h h' => simp only [tripleK, map_add] at h h' ⊢; rw [h, h']; abel
  | tmul d z => rw [tripleK_tmul, tripleK_tmul, h1, mul_comm c a, TensorProduct.tmul_neg]

omit [CharZero k] [FiniteDimensional k V] [CharZero K] in
include h2 in
lemma tripleK_rotate (x y z : K ⊗[k] V) : tripleK m y z x = tripleK m x y z := by
  induction x with
  | add x x' h h' =>
    simp only [tripleK, tensorK, map_add, LinearMap.add_apply] at h h' ⊢; rw [h, h']
  | tmul a x =>
  induction y with
  | add y y' h h' =>
    simp only [tripleK, tensorK, map_add, LinearMap.add_apply] at h h' ⊢; rw [h, h']
  | tmul c y =>
  induction z with
  | add z z' h h' =>
    simp only [tripleK, tensorK, map_add, LinearMap.add_apply] at h h' ⊢; rw [h, h']
  | tmul d z =>
    rw [tripleK_tmul, tripleK_tmul, h2, show c * d * a = a * c * d by ring]

omit [CharZero k] [FiniteDimensional k V] in
include h1 in
lemma tripleK_self (x z : K ⊗[k] V) : tripleK m x x z = 0 := by
  have h := tripleK_swap h1 x x z
  have h2 : (2 : K) • tripleK m x x z = 0 := by
    rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

omit [CharZero k] [FiniteDimensional k V] in
include h1 h2 in
lemma tripleK_self_right (x z : K ⊗[k] V) : tripleK m z x x = 0 := by
  rw [← tripleK_rotate h2, tripleK_self h1]

omit [CharZero k] [FiniteDimensional k V] in
include h1 h2 in
lemma tripleK_self_mid (x z : K ⊗[k] V) : tripleK m x z x = 0 := by
  rw [tripleK_rotate h2, tripleK_self h1]

omit [CharZero k] [FiniteDimensional k V] in
include h1 h2 in
/-- For `i, j, l` in `{2, 16, 25}` the vector `m(fᵢ, fⱼ, f_l)` is a multiple of
`m(f₂, f₁₆, f₂₅)`. -/
lemma tripleK_mem (f : Fin 26 → K ⊗[k] V) {i j l : Fin 26}
    (hi : i = 2 ∨ i = 16 ∨ i = 25) (hj : j = 2 ∨ j = 16 ∨ j = 25) (hl : l = 2 ∨ l = 16 ∨ l = 25) :
    tripleK m (f i) (f j) (f l) ∈ Submodule.span K {tripleK m (f 2) (f 16) (f 25)} := by
  generalize hs : Submodule.span K {tripleK m (f 2) (f 16) (f 25)} = S
  have h0 : tripleK m (f 2) (f 16) (f 25) ∈ S := by
    rw [← hs]; exact Submodule.mem_span_singleton_self _
  clear hs
  have hz := S.zero_mem
  have s1 := tripleK_self (K := K) h1
  have s2 := tripleK_self_right (K := K) h1 h2
  have s3 := tripleK_self_mid (K := K) h1 h2
  have r1 : tripleK m (f 16) (f 25) (f 2) = tripleK m (f 2) (f 16) (f 25) := tripleK_rotate h2 ..
  have r2 : tripleK m (f 25) (f 2) (f 16) = tripleK m (f 2) (f 16) (f 25) := by
    rw [tripleK_rotate h2, r1]
  have r3 : tripleK m (f 16) (f 2) (f 25) = -tripleK m (f 2) (f 16) (f 25) := tripleK_swap h1 ..
  have r4 : tripleK m (f 25) (f 16) (f 2) = -tripleK m (f 2) (f 16) (f 25) := by
    rw [tripleK_swap h1, r1]
  have r5 : tripleK m (f 2) (f 25) (f 16) = -tripleK m (f 2) (f 16) (f 25) := by
    rw [tripleK_swap h1, r2]
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    rcases hl with rfl | rfl | rfl <;>
    simp only [s1, s2, s3, r1, r2, r3, r4, r5, neg_mem_iff, h0, hz]

variable {φ : End k V →ₗ[k] End k W} (hm : IsEquivariant E (actL k V) LinearMap.id φ m)
  (htop : (⊤ : Submodule k W) ≤ Submodule.map₂ m ⊤ ⊤)

include h hm htop in
/-- The vectors `m(bᵢ, bⱼ, b_l)` of a split basis span `K ⊗ W`, and their weights are the sums of
the weights of the arguments. -/
lemma weightSpan_triple : WeightSpan (E.baseChange K) b (extRep K φ) ⊤
    (fun p : (Fin 26 × Fin 26) × Fin 26 => tripleK m (b p.1.1) (b p.1.2) (b p.2))
    fun p => wtV p.1.1 + wtV p.1.2 + wtV p.2 := by
  have h4 := map₂_extend K htop
  simp only [Submodule.baseChange_top] at h4
  have h5 := (hm.extend K).weightSpan h4 (weightSpan_tensor h) (weightSpan_ext h)
  exact h5

lemma eq_of_in1274 : ∀ x : Fin 26, in1274 x = true → x = 2 ∨ x = 16 ∨ x = 25 := by decide +kernel

omit [CharZero k] [FiniteDimensional k V] in
include h1 h2 in
/-- A vector `m(bᵢ, bⱼ, b_l)` of a weight `μ` with `(μ + 2ρ, μ) = 36` is a multiple of
`m(b₂, b₁₆, b₂₅)`. -/
lemma tripleK_scan (p : (Fin 26 × Fin 26) × Fin 26)
    (hp : casN (wtV p.1.1 + wtV p.1.2 + wtV p.2) = 144) :
    tripleK m (b p.1.1) (b p.1.2) (b p.2) ∈
      Submodule.span K {tripleK m (b 2) (b 16) (b 25)} := by
  obtain ⟨⟨i, j⟩, l⟩ := p
  have h0 : casZ (fun t => wt i t + wt j t + wt l t) = 144 := by
    rw [← casN_eq (wtV i + wtV j + wtV l) _ fun _ => rfl, hp]
  have h3 := allB_iff.1 (allB_iff.1 (allB_iff.1 scan_1274 i i.2) j j.2) l l.2
  rw [h0, beq_self_eq_true, Bool.cond_true] at h3
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Fin.val_inj] at h3
  change tripleK m (b i) (b j) (b l) ∈ _
  rcases h3 with ((h3 | h3) | h3) | ⟨⟨h3, h4⟩, h5⟩
  · rw [h3, tripleK_self h1]; exact Submodule.zero_mem _
  · rw [h3, tripleK_self_right h1 h2]; exact Submodule.zero_mem _
  · rw [h3, tripleK_self_mid h1 h2]; exact Submodule.zero_mem _
  · exact tripleK_mem h1 h2 b (eq_of_in1274 i h3) (eq_of_in1274 j h4) (eq_of_in1274 l h5)

include h h1 h2 hm htop in
/-- The vectors `m(bᵢ, bⱼ, b_l)` whose weight `μ` has `(μ + 2ρ, μ) = 36` are multiples of
`m(b₂, b₁₆, b₂₅)`. -/
lemma isScan_alternating : IsScan (E.baseChange K) b (extRep K φ) ⊤ 36
    (tripleK m (b 2) (b 16) (b 25)) := by
  refine (weightSpan_triple h hm htop).isScan (fun p j => ?_) fun p hp =>
    tripleK_scan h1 h2 p (by rw [hp]; norm_num)
  have h1 := abs_wtV_le p.1.1 j
  have h2 := abs_wtV_le p.1.2 j
  have h3 := abs_wtV_le p.2 j
  simp only [Pi.add_apply]
  rw [abs_le] at h1 h2 h3 ⊢
  omega

include h h1 h2 hm htop in
/-- Let `W` be spanned by the values of an alternating equivariant map `m` of degree three. A stable
subspace `N ≠ 0` of `K ⊗ W` on which the Casimir operator is 36 contains the vector
`m(b₂, b₁₆, b₂₅)` of a split basis `b`, and this vector is not zero. -/
theorem mem_of_alternating [IsAlgClosed K] (hB : (E.baseChange K).B.Nondegenerate)
    (hφ : IsRep E φ) {N : Submodule K (K ⊗[k] W)} (hN : N ≠ ⊥)
    (hst : Stable (E.baseChange K) (extRep K φ) N)
    (hc : ∀ u ∈ N, casimir hB (extRep K φ) u = (36 : K) • u) :
    tripleK m (b 2) (b 16) (b 25) ∈ N ∧ tripleK m (b 2) (b 16) (b 25) ≠ 0 :=
  (isScan_alternating h h1 h2 hm htop).mem h hB (hφ.extend K) le_top hN hst fun u hu => by
    rw [hc u hu]; norm_num

end Tensor

end AlbertModules
