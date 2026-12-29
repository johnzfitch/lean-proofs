/-
"Eiconal Algebras in Dimension Twenty-Six", equation (23): on the Albert branch the five summands of
`V ⊗ V` in `TensorSquare.lean` are irreducible modules over `ker D_c = Der(J)`.

Let `K` be an algebraic closure of `k`, `b` a split basis of `K ⊗ V` and `b'` the opposite basis.
A stable subspace `N ≠ 0` of the extension of a summand contains a top vector. By the Casimir
operator and a scan of the weights this is a multiple of `b₂ ⊗ b₂` for `324`, of `b₂ ∧ b₂₅` for
`273`, of `δ(b₂, b₃)` for `52` and of `b₂` for `26`. The same holds for `b'`, and the pairing of the
two vectors is not zero. So by `eq_bot_or_eq_of_form` every summand is irreducible over `k`. No
classification and no theorem of the highest weight is used, and `k` is any field of characteristic
zero.
-/
import AlbertModules.TensorSquare
import AlbertModules.DerModule
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace AlbertModules

/-! ### The scans -/

lemma scan_V : ∀ i : Fin 26, casN (wtV i) = 48 → i = 2 := by decide +kernel

lemma scan_324 : ∀ i j : Fin 26, casN (wtV i + wtV j) = 104 → i = 2 ∧ j = 2 := by decide +kernel

lemma scan_273 : ∀ i j : Fin 26, casN (wtV i + wtV j) = 96 →
    i = j ∨ (i = 2 ∧ j = 25) ∨ (i = 25 ∧ j = 2) := by decide +kernel

open EiconalAlgebra EiconalAlgebra.MetricAlgebra EiconalAlgebra.TwoTensor
open Module (Basis finrank End)
open scoped TensorProduct
open TensorProduct (comm)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [CharZero k]
  [FiniteDimensional k V] {E : EiconalAlgebra k V} (hB : E.B.Nondegenerate)

/-! ### Irreducible Lie submodules -/

omit [FiniteDimensional k V] in
include hB in
lemma stable_lieSubmodule (U : LieSubmodule k E.kerDefect (V ⊗[k] V)) :
    Stable E (actL k V) U.toSubmodule := fun x y t ht => by
  have h1 := U.lie_mem (x := ⟨_, delta_mem_kerDefect hB x y⟩) ht
  rw [lie_eq_act] at h1
  exact h1

include hB in
omit [FiniteDimensional k V] in
/-- A Lie submodule is irreducible if it has no stable subspaces except zero and itself. -/
lemma isIrreducible_of_stable {S : LieSubmodule k E.kerDefect (V ⊗[k] V)} (h0 : S ≠ ⊥)
    (h : ∀ U ≤ S.toSubmodule, Stable E (actL k V) U → U = ⊥ ∨ U = S.toSubmodule) :
    LieModule.IsIrreducible k E.kerDefect S := by
  refine irreducible_of h0 fun U hU hne => ?_
  rcases h U.toSubmodule hU (stable_lieSubmodule hB U) with h1 | h1
  · exact absurd ((LieSubmodule.toSubmodule_eq_bot _).1 h1) hne
  · exact h1.ge

include hB in
omit [FiniteDimensional k V] in
/-- The image of an irreducible module under an equivariant map is irreducible if it is not zero. -/
lemma isIrreducible_of_range {W : Type*} [AddCommGroup W] [Module k W]
    {φ : End k V →ₗ[k] End k W} (j : W →ₗ[k] V ⊗[k] V)
    (he : ∀ x y w, j (φ (E.delta x y) w) = actL k V (E.delta x y) (j w))
    {S : LieSubmodule k E.kerDefect (V ⊗[k] V)} (h0 : S ≠ ⊥)
    (hS : S.toSubmodule = LinearMap.range j)
    (h : ∀ U : Submodule k W, Stable E φ U → U = ⊥ ∨ U = ⊤) :
    LieModule.IsIrreducible k E.kerDefect S := by
  refine isIrreducible_of_stable hB h0 fun U hU hst => ?_
  have h2 : (U.comap j).map j = U := by
    rw [Submodule.map_comap_eq, ← hS, inf_eq_right.2 hU]
  rcases h (U.comap j) (fun x y w hw => by
    rw [Submodule.mem_comap, he]; exact hst x y _ hw) with h1 | h1
  · left; rw [← h2, h1, Submodule.map_bot]
  · right; rw [← h2, h1, hS, Submodule.map_top]

/-! ### Forms -/

section Form

variable {K : Type*} [Field K] [Algebra k K]

variable (E) in
/-- The form `B ⊗ B` on `V ⊗ V`. -/
noncomputable def formT : LinearMap.BilinForm k (V ⊗[k] V) := LinearMap.BilinForm.tmul E.B E.B

omit [CharZero k] [FiniteDimensional k V] in
lemma formT_tmul (x y z w : V) : formT E (x ⊗ₜ y) (z ⊗ₜ w) = E.B x z * E.B y w := by
  rw [formT, LinearMap.BilinForm.tmul, LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul,
    mul_comm]

omit [CharZero k] [FiniteDimensional k V] in
lemma isInvariant_formT : IsInvariant E (actL k V) (formT E) := fun x y u v => by
  have hs := fun a b => mem_so.1 (E.delta_mem x y) a b
  induction u with
  | add u u' h h' => simp only [map_add, LinearMap.add_apply, h, h', neg_add]
  | tmul a c =>
  induction v with
  | add v v' h h' => simp only [map_add, h, h', neg_add]
  | tmul d e =>
    simp only [actL_tmul, map_add, LinearMap.add_apply, formT_tmul, hs]
    ring

omit [FiniteDimensional k V] in
/-- The form `B ⊗ B` after extension of scalars. -/
lemma formT_tensorK (x y z w : K ⊗[k] V) :
    (formT E).baseChange K (tensorK x y) (tensorK z w) =
      (E.baseChange K).B x z * (E.baseChange K).B y w := by
  induction x with
  | add x x' h h' =>
    simp only [tensorK, map_add, LinearMap.add_apply] at h h' ⊢; rw [h, h', add_mul]
  | tmul a x =>
  induction y with
  | add y y' h h' =>
    simp only [tensorK, map_add, LinearMap.add_apply] at h h' ⊢; rw [h, h', mul_add]
  | tmul c y =>
  induction z with
  | add z z' h h' =>
    simp only [tensorK, map_add, LinearMap.add_apply] at h h' ⊢; rw [h, h', add_mul]
  | tmul d z =>
  induction w with
  | add w w' h h' =>
    simp only [tensorK, map_add] at h h' ⊢; rw [h, h', mul_add]
  | tmul e w =>
    rw [tensorK_tmul, tensorK_tmul, LinearMap.BilinForm.baseChange_tmul, formT_tmul,
      baseChange_B_tmul, baseChange_B_tmul]
    simp only [Algebra.smul_def, map_mul]
    ring

end Form

/-- For a split basis `b` and the opposite basis `b'`, `B(bᵢ, b'ⱼ)` is `± gram i j'`. -/
lemma form_oppBasis {K W : Type*} [Field K] [CharZero K] [AddCommGroup W] [Module K W]
    {A : MetricAlgebra K W} {b : Basis (Fin 26) K W} (h : IsSplitBasis A b) (i j : Fin 26) :
    A.B (b i) (oppBasis b j) = ((sgn j * gram i (opp j) : ℤ) : K) := by
  rw [oppBasis_apply, map_smul, ← ext_coe, h.form', smul_eq_mul, Int.cast_mul]

/-! ### The Casimir operator on the summands -/

section Casimir

variable (h0 : E.rho hB = 0) (hn : finrank k V = 26)

omit [CharZero k] in
lemma casimir_opTensor (T : End k V) :
    casimir hB (actL k V) (opTensor hB T) = opTensor hB (casimir hB (adL k V) T) :=
  (casimir_map hB (opTensor hB)
    (fun x y T => (act_opTensor hB (E.delta_mem x y) T).symm) T).symm

include h0 hn in
/-- The Casimir operator is 26 on the summand of dimension 324. -/
theorem casimir_part324 : ∀ t ∈ (part324 hB).toSubmodule,
    casimir hB (actL k V) t = (26 : k) • t := fun t ht => by
  obtain ⟨h1, h2, h3⟩ := (mem_part324 hB).1 ht
  have h4 := opTensor_tensorEnd hB t
  have hT : ∀ x y, E.B (tensorEnd hB t x) y = E.B x (tensorEnd hB t y) := fun x y => by
    rw [form_tensorEnd, h1]
  rw [← h4, con_opTensor] at h2
  rw [← h4, mul_opTensor hB (Module.finBasis k V)] at h3
  conv_lhs => rw [← h4]
  rw [casimir_opTensor, casimir_symm hB h0 hn (Module.finBasis k V) hT h3 h2, map_smul, h4]

include h0 hn in
/-- The Casimir operator is 24 on the summand of dimension 273. -/
theorem casimir_part273 : ∀ t ∈ (part273 hB).toSubmodule,
    casimir hB (actL k V) t = (24 : k) • t := fun t ht => by
  have h4 := opTensor_tensorEnd hB t
  have ht' : opTensor hB (tensorEnd hB t) ∈ part273 hB := by rw [h4]; exact ht
  obtain ⟨h1, h2⟩ := (opTensor_mem_part273 hB).1 ht'
  conv_lhs => rw [← h4]
  rw [casimir_opTensor, casimir_ker_Rstar hB h0 hn h1 h2, map_smul, h4]

end Casimir

/-! ### The summand of dimension 324 -/

section Top

variable {K : Type*} [Field K] [Algebra k K] [IsAlgClosed K] {b : Basis (Fin 26) K (K ⊗[k] V)}
  (h : IsSplitBasis (E.baseChange K).toMetricAlgebra b)
  (h0 : E.rho hB = 0) (hn : finrank k V = 26)

include h in
omit [IsAlgClosed K] in
lemma isScan_324 : IsScan (E.baseChange K) b (extRep K (actL k V)) ⊤ 26 (tensorK (b 2) (b 2)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  refine (weightSpan_tensor (E := E) h).isScan (fun p j => ?_) fun p hp => ?_
  · have h1 := abs_wtV_le p.1 j
    have h2 := abs_wtV_le p.2 j
    simp only [Pi.add_apply]
    rw [abs_le] at h1 h2 ⊢
    omega
  · obtain ⟨h2, h3⟩ := scan_324 p.1 p.2 (by rw [hp]; norm_num)
    rw [h2, h3]
    exact Submodule.mem_span_singleton_self _

include h h0 hn in
/-- Every stable subspace `N ≠ 0` of the extended summand of dimension 324 contains `b₂ ⊗ b₂`. -/
theorem mem_of_stable_324 {N : Submodule K (K ⊗[k] (V ⊗[k] V))}
    (hNS : N ≤ (part324 hB).toSubmodule.baseChange K) (hN : N ≠ ⊥)
    (hst : Stable (E.baseChange K) (extRep K (actL k V)) N) :
    tensorK (b 2) (b 2) ∈ N ∧ tensorK (b 2) (b 2) ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  refine (isScan_324 h).mem h (baseChange_nondegenerate K hB) ((isRep_actL E).extend K) le_top hN
    hst fun u hu => ?_
  rw [casimir_extend_of_eq K hB (casimir_part324 hB h0 hn) u (hNS hu), map_ofNat]
  norm_num

/-! ### The summand of dimension 273 -/

variable (k V) in
/-- The bilinear map `x, y ↦ x ⊗ y - y ⊗ x`. -/
noncomputable def wedgeT : V →ₗ[k] V →ₗ[k] V ⊗[k] V :=
  TensorProduct.mk k V V - (TensorProduct.mk k V V).flip

omit [CharZero k] [FiniteDimensional k V] in
lemma wedgeT_apply (x y : V) : wedgeT k V x y = x ⊗ₜ y - y ⊗ₜ x := rfl

omit [CharZero k] [FiniteDimensional k V] in
lemma isEquivariant_wedgeT :
    IsEquivariant E LinearMap.id LinearMap.id (actL k V) (wedgeT k V) := fun x y u v => by
  simp only [wedgeT_apply, map_sub, actL_tmul, LinearMap.id_apply]
  abel

omit [FiniteDimensional k V] in
lemma altSq_le_wedgeT :
    (altSq E.kerDefect : LieSubmodule k E.kerDefect (V ⊗[k] V)).toSubmodule ≤
      Submodule.map₂ (wedgeT k V) ⊤ ⊤ := fun t ht => by
  have h1 : ∀ s : V ⊗[k] V, s - comm k V V s ∈ Submodule.map₂ (wedgeT k V) ⊤ ⊤ := fun s => by
    induction s using TensorProduct.inductionOn with
    | tmul x y => exact Submodule.apply_mem_map₂ (wedgeT k V) (m := x) (n := y) trivial trivial
    | add s s' hs hs' =>
      rw [map_add, add_sub_add_comm]; exact add_mem hs hs'
  have h2 : t = (2⁻¹ : k) • (t - comm k V V t) := by
    rw [show comm k V V t = -t from ht]; module
  rw [h2]
  exact Submodule.smul_mem _ _ (h1 t)

variable (K) in
omit [FiniteDimensional k V] [IsAlgClosed K] [CharZero k] in
lemma extBil_wedgeT (x y : K ⊗[k] V) :
    extBil K (wedgeT k V) x y = tensorK x y - tensorK y x := by
  induction x with
  | add x x' h h' =>
    simp only [tensorK, map_add, LinearMap.add_apply] at h h' ⊢; rw [h, h']; abel
  | tmul a x =>
  induction y with
  | add y y' h h' =>
    simp only [tensorK, map_add, LinearMap.add_apply] at h h' ⊢; rw [h, h']; abel
  | tmul c y =>
    rw [extBil_tmul, tensorK_tmul, tensorK_tmul, wedgeT_apply, TensorProduct.tmul_sub,
      mul_comm c a]

include h in
omit [IsAlgClosed K] in
lemma isScan_273 : IsScan (E.baseChange K) b (extRep K (actL k V))
    ((part273 hB).toSubmodule.baseChange K) 24 (extBil K (wedgeT k V) (b 2) (b 25)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have h3 : (part273 hB).toSubmodule ≤ Submodule.map₂ (wedgeT k V) ⊤ ⊤ :=
    le_trans (fun t ht => ht.1) (altSq_le_wedgeT (E := E))
  have h4 := map₂_extend K h3
  simp only [Submodule.baseChange_top] at h4
  have h1 := ((isEquivariant_wedgeT (E := E)).extend K).weightSpan h4 (weightSpan_ext h)
    (weightSpan_ext h)
  refine h1.isScan (fun p j => ?_) fun p hp => ?_
  · have h1 := abs_wtV_le p.1 j
    have h2 := abs_wtV_le p.2 j
    simp only [Pi.add_apply]
    rw [abs_le] at h1 h2 ⊢
    omega
  · rcases scan_273 p.1 p.2 (by rw [hp]; norm_num) with h2 | ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, extBil_wedgeT K (b p.2) (b p.2), sub_self]; exact Submodule.zero_mem _
    · rw [h2, h3]; exact Submodule.mem_span_singleton_self _
    · rw [h2, h3, extBil_wedgeT K (b 25) (b 2), ← neg_sub, ← extBil_wedgeT K (b 2) (b 25)]
      exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)

include h h0 hn in
/-- Every stable subspace `N ≠ 0` of the extended summand of dimension 273 contains `b₂ ∧ b₂₅`. -/
theorem mem_of_stable_273 {N : Submodule K (K ⊗[k] (V ⊗[k] V))}
    (hNS : N ≤ (part273 hB).toSubmodule.baseChange K) (hN : N ≠ ⊥)
    (hst : Stable (E.baseChange K) (extRep K (actL k V)) N) :
    extBil K (wedgeT k V) (b 2) (b 25) ∈ N ∧ extBil K (wedgeT k V) (b 2) (b 25) ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  refine (isScan_273 hB h).mem h (baseChange_nondegenerate K hB) ((isRep_actL E).extend K) hNS hN
    hst fun u hu => ?_
  rw [casimir_extend_of_eq K hB (casimir_part273 hB h0 hn) u (hNS hu), map_ofNat]
  norm_num

/-! ### The summand of dimension 26 -/

include h in
omit [IsAlgClosed K] in
lemma isScan_V : IsScan (E.baseChange K) b (extRep K LinearMap.id) ⊤ 12 (b 2) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  refine (weightSpan_ext (E := E) h).isScan
    (fun p j => (abs_wtV_le p j).trans (by norm_num)) fun p hp => ?_
  rw [scan_V p (by rw [hp]; norm_num)]
  exact Submodule.mem_span_singleton_self _

include h h0 hn in
/-- Every stable subspace `N ≠ 0` of `K ⊗ V` contains `b₂`. -/
theorem mem_of_stable_V {N : Submodule K (K ⊗[k] V)} (hN : N ≠ ⊥)
    (hst : Stable (E.baseChange K) (extRep K LinearMap.id) N) : b 2 ∈ N ∧ b 2 ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hc : ∀ u ∈ (⊤ : Submodule k V), casimir hB LinearMap.id u = (12 : k) • u :=
    fun u _ => casimir_V hB h0 hn u
  refine (isScan_V h).mem h (baseChange_nondegenerate K hB) ((isRep_id E).extend K) le_top hN hst
    fun u hu => ?_
  rw [casimir_extend_of_eq K hB hc u (by rw [Submodule.baseChange_top]; trivial), map_ofNat]
  norm_num

end Top

section Main

variable (h0 : E.rho hB = 0) (hn : finrank k V = 26)

variable (k) in
include hB h0 hn in
lemma exists_splitBasis_closure : ∃ b : Basis (Fin 26) (AlgebraicClosure k)
    (AlgebraicClosure k ⊗[k] V),
      IsSplitBasis (E.baseChange (AlgebraicClosure k)).toMetricAlgebra b :=
  exists_splitBasis (baseChange_nondegenerate _ hB) (baseChange_rho_eq_zero _ hB h0)
    (by rw [Module.finrank_baseChange, hn])

lemma gram_values : sgn 2 * gram 2 (opp 2) ≠ 0 ∧ sgn 25 * gram 25 (opp 25) ≠ 0 ∧
    gram 2 (opp 25) = 0 := by decide +kernel

include hB h0 hn in
/-- `V` is an irreducible module on the Albert branch. -/
theorem eq_bot_or_eq_top_V (U : Submodule k V) (hU : Stable E LinearMap.id U) :
    U = ⊥ ∨ U = ⊤ := by
  let K := AlgebraicClosure k
  obtain ⟨b, h⟩ := exists_splitBasis_closure k hB h0 hn
  refine eq_bot_or_eq_of_form K (S := ⊤) (v := b 2) (v' := oppBasis b 2) (fun _ _ _ _ => trivial)
    (β := E.B) (fun x y u v => mem_so.1 (E.delta_mem x y) u v) (fun N _ hN hst => ⟨?_, ?_⟩) ?_
    le_top hU
  · exact (mem_of_stable_V hB h h0 hn hN hst).1
  · exact (mem_of_stable_V hB h.opp h0 hn hN hst).1
  · have h1 := form_oppBasis h 2 2
    change (E.baseChange K).B (b 2) (oppBasis b 2) ≠ 0
    rw [h1]
    exact Int.cast_ne_zero.2 gram_values.1

include h0 hn in
/-- The summand **26** of `V ⊗ V` in (23) is an irreducible module over `ker D_c`. -/
theorem isIrreducible_part26 : LieModule.IsIrreducible k E.kerDefect (part26 hB) := by
  refine isIrreducible_of_range hB (φ := LinearMap.id) (opTensor hB ∘ₗ E.mul) (fun x y w => ?_)
    (fun h1 => ?_) rfl (eq_bot_or_eq_top_V hB h0 hn)
  · have hX := delta_mem_kerDefect hB x y
    change _ = act _ (opTensor hB (E.mul w))
    rw [act_opTensor hB hX.1, LinearMap.comp_apply]
    refine congrArg _ (LinearMap.ext fun z => ?_)
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, mul_of_mem hB hX,
      add_sub_cancel_right]
    rfl
  · have h2 := finrank_part26 hB h0 hn
    rw [h1] at h2
    exact absurd (h2.symm.trans (finrank_bot k _)) (by norm_num)

include h0 hn in
/-- The summand of dimension 324 has no stable subspaces except zero and itself. -/
theorem eq_bot_or_eq_part324 {U : Submodule k (V ⊗[k] V)} (hU : U ≤ (part324 hB).toSubmodule)
    (hst : Stable E (actL k V) U) : U = ⊥ ∨ U = (part324 hB).toSubmodule := by
  let K := AlgebraicClosure k
  obtain ⟨b, h⟩ := exists_splitBasis_closure k hB h0 hn
  refine eq_bot_or_eq_of_form K (v := tensorK (b 2) (b 2))
    (v' := tensorK (oppBasis b 2) (oppBasis b 2)) (stable_lieSubmodule hB _) (β := formT E)
    isInvariant_formT (fun N hN h2 hst => ⟨?_, ?_⟩) ?_ hU hst
  · exact (mem_of_stable_324 hB h h0 hn hN h2 hst).1
  · exact (mem_of_stable_324 hB h.opp h0 hn hN h2 hst).1
  · rw [formT_tensorK, form_oppBasis h]
    exact mul_ne_zero (Int.cast_ne_zero.2 gram_values.1) (Int.cast_ne_zero.2 gram_values.1)

include h0 hn in
/-- The summand of dimension 273 has no stable subspaces except zero and itself. -/
theorem eq_bot_or_eq_part273 {U : Submodule k (V ⊗[k] V)} (hU : U ≤ (part273 hB).toSubmodule)
    (hst : Stable E (actL k V) U) : U = ⊥ ∨ U = (part273 hB).toSubmodule := by
  let K := AlgebraicClosure k
  obtain ⟨b, h⟩ := exists_splitBasis_closure k hB h0 hn
  refine eq_bot_or_eq_of_form K (v := extBil K (wedgeT k V) (b 2) (b 25))
    (v' := extBil K (wedgeT k V) (oppBasis b 2) (oppBasis b 25)) (stable_lieSubmodule hB _)
    (β := formT E) isInvariant_formT (fun N hN h2 hst => ⟨?_, ?_⟩) ?_ hU hst
  · exact (mem_of_stable_273 hB h h0 hn hN h2 hst).1
  · exact (mem_of_stable_273 hB h.opp h0 hn hN h2 hst).1
  · obtain ⟨g1, g2, g3⟩ := gram_values
    have e : (E.baseChange K).B (b 2) (oppBasis b 25) = 0 := by
      rw [form_oppBasis h]
      change ((sgn 25 * gram 2 (opp 25) : ℤ) : K) = 0
      rw [g3, mul_zero, Int.cast_zero]
    rw [extBil_wedgeT, extBil_wedgeT, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      formT_tensorK, formT_tensorK, formT_tensorK, formT_tensorK, e, zero_mul, mul_zero,
      sub_zero, zero_sub, sub_neg_eq_add, form_oppBasis h, form_oppBasis h, mul_comm, ← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 g2) (Int.cast_ne_zero.2 g1))

include h0 hn in
/-- The summand **324** of `Sym²V` in (23) is an irreducible module over `ker D_c`. -/
theorem isIrreducible_part324 : LieModule.IsIrreducible k E.kerDefect (part324 hB) := by
  refine isIrreducible_of_stable hB (fun h1 => ?_) fun U => eq_bot_or_eq_part324 hB h0 hn
  have h2 := finrank_part324 hB h0 hn
  rw [h1] at h2
  exact absurd (h2.symm.trans (finrank_bot k _)) (by norm_num)

include h0 hn in
/-- The summand **273** of `Λ²V` in (23) is an irreducible module over `ker D_c`. -/
theorem isIrreducible_part273 : LieModule.IsIrreducible k E.kerDefect (part273 hB) := by
  refine isIrreducible_of_stable hB (fun h1 => ?_) fun U => eq_bot_or_eq_part273 hB h0 hn
  have h2 := finrank_part273 hB h0 hn
  rw [h1] at h2
  exact absurd (h2.symm.trans (finrank_bot k _)) (by norm_num)

end Main

end AlbertModules
