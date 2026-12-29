/-
"Eiconal Algebras in Dimension Twenty-Six", Section 9, and "The Weight-Four Datum", Section 2: the
extension of scalars for the modules of `TopVector.lean`, and two criteria of irreducibility.

Let `K` be an extension of the field `k`. A module `W` over the Lie algebra of the operators
`δ(x, y)` of `E` gives the module `K ⊗ W` over the one of `K ⊗ E`. Stable subspaces, the Casimir
operator and equivariant bilinear maps extend too, and equivariant bilinear maps add weights. If `K`
is algebraically closed and every stable subspace `N ≠ 0` of `K ⊗ S` contains the same vector
`v ≠ 0`, then `S` has no stable subspaces but `0` and `S` in the following two cases: `k` is an
ordered field, for example the real numbers, and there is an invariant positive definite form
(`eq_bot_or_eq_of_pos`), or there is a second vector `v'` in all `N`, and an invariant form with
`β(v, v') ≠ 0` (`eq_bot_or_eq_of_form`).
-/
import AlbertModules.TopVector
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.BilinearMap

namespace AlbertModules

open EiconalAlgebra EiconalAlgebra.MetricAlgebra
open Module (Basis finrank End)
open scoped TensorProduct
open TensorProduct (AlgebraTensorModule.distribBaseChange)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Extension of scalars -/

section Extension

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [CharZero k] [FiniteDimensional k V] (K : Type*) [Field K] [Algebra k K]

omit [CharZero k] in
variable (k V) in
lemma isBaseChange_end : IsBaseChange K (LinearMap.baseChangeHom k K V V) :=
  have := Module.finitePresentation_of_finite k V
  Module.FinitePresentation.isBaseChange_map k V V K

/-- The extension of a linear map `φ : End V → End W` to `End (K ⊗ V) → End (K ⊗ W)`. -/
noncomputable def extRep (φ : End k V →ₗ[k] End k W) : End K (K ⊗[k] V) →ₗ[K] End K (K ⊗[k] W) :=
  (isBaseChange_end k V K).lift
    ((LinearMap.baseChangeHom k K W W) ∘ₗ φ)

omit [CharZero k] in
@[simp] lemma extRep_baseChange (φ : End k V →ₗ[k] End k W) (A : End k V) :
    extRep K φ (A.baseChange K) = (φ A).baseChange K :=
  (isBaseChange_end k V K).lift_eq _ A

omit [CharZero k] in
lemma extRep_id : extRep K (LinearMap.id : End k V →ₗ[k] End k V) = LinearMap.id :=
  (isBaseChange_end k V K).algHom_ext _ _ fun A => by
    exact extRep_baseChange K LinearMap.id A

variable (E : EiconalAlgebra k V)

omit [FiniteDimensional k V] in
lemma delta_tmul (a b : K) (x y : V) : (E.baseChange K).delta (a ⊗ₜ x) (b ⊗ₜ y) =
    (a * b) • (E.delta x y).baseChange K := by
  refine LinearMap.ext fun z => ?_
  induction z with
  | add z z' h h' => rw [map_add, h, h', map_add]
  | tmul c z =>
    simp only [delta_apply, baseChange_mul_tmul, baseChange_B_tmul, LinearMap.smul_apply,
      LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]
    have h3 : (3 : K)⁻¹ = algebraMap k K 3⁻¹ := by rw [map_inv₀, map_ofNat]
    rw [h3, TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
      TensorProduct.tmul_sub, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
    simp only [TensorProduct.smul_tmul', algebraMap_smul, Algebra.smul_def, smul_sub]
    rw [show b * (a * c) = a * b * c by ring, show a * (b * c) = a * b * c by ring,
      show algebraMap k K (E.B y z) * (b * c) * a = algebraMap k K (E.B y z) * (a * b * c) by ring,
      show algebraMap k K (E.B x z) * (a * c) * b = algebraMap k K (E.B x z) * (a * b * c) by ring]

variable {E}

omit [FiniteDimensional k V] in
/-- To prove a statement about `δ(x, y)` on `K ⊗ V` that is linear in `δ`, it is enough to prove it
for the extensions of the operators `δ(x, y)` on `V`. -/
lemma delta_induction {p : End K (K ⊗[k] V) → Prop} (h0 : ∀ x y, p ((E.delta x y).baseChange K))
    (ha : ∀ A A', p A → p A' → p (A + A')) (hs : ∀ (a : K) A, p A → p (a • A))
    (x y : K ⊗[k] V) : p ((E.baseChange K).delta x y) := by
  induction x with
  | add x x' h h' =>
    have e : (E.baseChange K).delta (x + x') y =
        (E.baseChange K).delta x y + (E.baseChange K).delta x' y := by
      rw [← deltaL_apply, map_add]; rfl
    rw [e]; exact ha _ _ h h'
  | tmul a x =>
  induction y with
  | add y y' h h' =>
    have e : ∀ z, (E.baseChange K).delta z (y + y') =
        (E.baseChange K).delta z y + (E.baseChange K).delta z y' := fun z => by
      rw [← deltaL_apply, map_add]; rfl
    rw [e]; exact ha _ _ h h'
  | tmul b y => rw [delta_tmul]; exact hs _ _ (h0 x y)

/-- The extension of a module is a module. -/
theorem IsRep.extend {φ : End k V →ₗ[k] End k W} (hφ : IsRep E φ) :
    IsRep (E.baseChange K) (extRep K φ) := fun x y z w => by
  refine delta_induction K (p := fun A => extRep K φ (A * (E.baseChange K).delta z w -
    (E.baseChange K).delta z w * A) = extRep K φ A * extRep K φ ((E.baseChange K).delta z w) -
      extRep K φ ((E.baseChange K).delta z w) * extRep K φ A) (fun x y => ?_)
    (fun A A' h h' => ?_) (fun a A h => ?_) x y
  · refine delta_induction K (p := fun A => extRep K φ ((E.delta x y).baseChange K * A -
      A * (E.delta x y).baseChange K) = extRep K φ ((E.delta x y).baseChange K) * extRep K φ A -
        extRep K φ A * extRep K φ ((E.delta x y).baseChange K)) (fun z w => ?_)
      (fun A A' h h' => ?_) (fun a A h => ?_) z w
    · have h1 : (E.delta x y).baseChange K * (E.delta z w).baseChange K -
          (E.delta z w).baseChange K * (E.delta x y).baseChange K =
          (E.delta x y * E.delta z w - E.delta z w * E.delta x y).baseChange K := by
        rw [LinearMap.baseChange_sub, LinearMap.baseChange_mul, LinearMap.baseChange_mul]
      rw [h1, extRep_baseChange, hφ, extRep_baseChange, extRep_baseChange, LinearMap.baseChange_sub,
        LinearMap.baseChange_mul, LinearMap.baseChange_mul]
    · rw [mul_add, add_mul, add_sub_add_comm, map_add, h, h', map_add, mul_add, add_mul,
        add_sub_add_comm]
    · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul, h, map_smul, mul_smul_comm,
        smul_mul_assoc, smul_sub]
  · rw [mul_add, add_mul, add_sub_add_comm, map_add, h, h', map_add, mul_add, add_mul,
      add_sub_add_comm]
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul, h, map_smul, mul_smul_comm,
      smul_mul_assoc, smul_sub]

/-- The extension of a stable subspace is stable. -/
theorem Stable.extend {φ : End k V →ₗ[k] End k W} {N : Submodule k W} (hN : Stable E φ N) :
    Stable (E.baseChange K) (extRep K φ) (N.baseChange K) := fun x y u hu => by
  refine delta_induction K (p := fun A => extRep K φ A u ∈ N.baseChange K) (fun x y => ?_)
    (fun A A' h h' => ?_) (fun a A h => ?_) x y
  · rw [extRep_baseChange]
    rw [Submodule.baseChange_eq_span] at hu ⊢
    refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv => ?_) (fun a u _ hu => ?_) hu
    · rintro _ ⟨u, hu, rfl⟩
      exact Submodule.subset_span ⟨φ (E.delta x y) u, hN x y u hu, by simp⟩
    · rw [map_add]; exact add_mem hu hv
    · rw [map_smul]; exact Submodule.smul_mem _ _ hu
  · rw [map_add]; exact add_mem h h'
  · rw [map_smul]; exact Submodule.smul_mem _ _ h

/-- The Casimir operator of the extension is the extension of the Casimir operator. -/
theorem casimir_extend (hB : E.B.Nondegenerate) (φ : End k V →ₗ[k] End k W) :
    casimir (baseChange_nondegenerate K hB) (extRep K φ) = (casimir hB φ).baseChange K := by
  let e := Module.finBasis k V
  have hB' := baseChange_nondegenerate K hB
  have hd : ∀ i, (E.baseChange K).B.dualBasis hB' (Algebra.TensorProduct.basis K e) i =
      1 ⊗ₜ E.B.dualBasis hB e i := fun i => by
    refine sub_eq_zero.1 (MetricAlgebra.eq_zero hB' fun y => ?_)
    refine basis_induction (Algebra.TensorProduct.basis K e)
      (p := fun y => (E.baseChange K).B _ y = 0) (map_zero _) (fun j => ?_)
      (fun x y h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun a x h1 => by rw [map_smul, h1, smul_zero]) y
    rw [map_sub, LinearMap.sub_apply, LinearMap.BilinForm.apply_dualBasis_left,
      Algebra.TensorProduct.basis_apply, baseChange_B_tmul,
      LinearMap.BilinForm.apply_dualBasis_left]
    rcases eq_or_ne j i with rfl | hij
    · simp
    · simp [hij]
  rw [casimir_eq hB' (Algebra.TensorProduct.basis K e), casimir, casSum, casSum]
  have h23 : (-(2 / 3) : K) = algebraMap k K (-(2 / 3)) := by
    rw [map_neg, map_div₀, map_ofNat, map_ofNat]
  have h1 : ∀ i j, extRep K φ ((E.baseChange K).delta (Algebra.TensorProduct.basis K e i)
      (Algebra.TensorProduct.basis K e j)) *
      extRep K φ ((E.baseChange K).delta ((E.baseChange K).B.dualBasis hB'
        (Algebra.TensorProduct.basis K e) i) ((E.baseChange K).B.dualBasis hB'
        (Algebra.TensorProduct.basis K e) j)) =
      (φ (E.delta (e i) (e j)) * φ (E.delta (E.B.dualBasis hB e i) (E.B.dualBasis hB e j))
        ).baseChange K := fun i j => by
    rw [hd, hd, Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.basis_apply, delta_tmul,
      delta_tmul, mul_one, one_smul, one_smul, extRep_baseChange, extRep_baseChange,
      LinearMap.baseChange_mul]
  simp only [h1]
  rw [LinearMap.baseChange_smul, h23, algebraMap_smul]
  congr 1
  have h2 : ∀ A : End k W, A.baseChange K = LinearMap.baseChangeHom k K W W A := fun A => rfl
  simp only [h2, map_sum]
  rfl

lemma casimir_extend_of_eq (hB : E.B.Nondegenerate) {φ : End k V →ₗ[k] End k W}
    {N : Submodule k W} {c : k} (hc : ∀ u ∈ N, casimir hB φ u = c • u) :
    ∀ u ∈ N.baseChange K, casimir (baseChange_nondegenerate K hB) (extRep K φ) u =
      algebraMap k K c • u := fun u hu => by
  rw [casimir_extend K hB]
  rw [Submodule.baseChange_eq_span] at hu
  refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv => ?_) (fun a u _ hu => ?_) hu
  · rintro _ ⟨u, hu, rfl⟩
    simp [hc u hu]
  · rw [map_add, hu, hv, smul_add]
  · rw [map_smul, hu, smul_comm]

end Extension

/-! ### Equivariant bilinear maps -/

section Bilinear

variable {K V W₁ W₂ W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W₁]
  [Module K W₁] [AddCommGroup W₂] [Module K W₂] [AddCommGroup W] [Module K W]

/-- The bilinear map `m` is equivariant for the operators `δ(x, y)`. -/
def IsEquivariant (E : EiconalAlgebra K V) (φ₁ : End K V →ₗ[K] End K W₁)
    (φ₂ : End K V →ₗ[K] End K W₂) (φ : End K V →ₗ[K] End K W) (m : W₁ →ₗ[K] W₂ →ₗ[K] W) : Prop :=
  ∀ x y u v, φ (E.delta x y) (m u v) =
    m (φ₁ (E.delta x y) u) v + m u (φ₂ (E.delta x y) v)

/-- The subspace `S` lies in the span of the vectors `sᵢ`, and `sᵢ` has the weight `wᵢ`. -/
def WeightSpan (E : EiconalAlgebra K V) (b : Basis (Fin 26) K V) (φ : End K V →ₗ[K] End K W)
    (S : Submodule K W) {ι : Type*} (s : ι → W) (w : ι → Fin 4 → ℤ) : Prop :=
  (∀ i, IsWeight E b φ (w i) (s i)) ∧ S ≤ Submodule.span K (Set.range s)

lemma WeightSpan.isScan {E : EiconalAlgebra K V} {b : Basis (Fin 26) K V}
    {φ : End K V →ₗ[K] End K W} {S : Submodule K W} {ι : Type} [Finite ι] {s : ι → W}
    {w : ι → Fin 4 → ℤ} (h : WeightSpan E b φ S s w) (hb : ∀ i j, |w i j| ≤ 31) {c : ℤ} {v : W}
    (hv : ∀ i, casN (w i) = 4 * c → s i ∈ Submodule.span K {v}) : IsScan E b φ S c v :=
  ⟨ι, inferInstance, s, w, h.1, h.2, hb, hv⟩

variable [CharZero K] {E : EiconalAlgebra K V} {b : Basis (Fin 26) K V}
  {φ₁ : End K V →ₗ[K] End K W₁} {φ₂ : End K V →ₗ[K] End K W₂} {φ : End K V →ₗ[K] End K W}
  {m : W₁ →ₗ[K] W₂ →ₗ[K] W}

omit [CharZero K] in
/-- Weights add. -/
lemma IsEquivariant.isWeight (hm : IsEquivariant E φ₁ φ₂ φ m) {u : W₁} {v : W₂}
    {w w' : Fin 4 → ℤ} (hu : IsWeight E b φ₁ w u) (hv : IsWeight E b φ₂ w' v) :
    IsWeight E b φ (w + w') (m u v) := fun j => by
  have h1 := hu j
  have h2 := hv j
  rw [cartan, map_smul, LinearMap.smul_apply] at h1 h2 ⊢
  rw [hm, smul_add, ← LinearMap.smul_apply, ← map_smul, h1, ← map_smul, h2, map_smul, map_smul,
    LinearMap.smul_apply, ← add_smul, Pi.add_apply, Int.cast_add, add_div]

omit [CharZero K] in
/-- Weight vectors that span two modules give weight vectors that span a third one. -/
lemma IsEquivariant.weightSpan (hm : IsEquivariant E φ₁ φ₂ φ m) {S₁ : Submodule K W₁}
    {S₂ : Submodule K W₂} {S : Submodule K W} (hS : S ≤ Submodule.map₂ m S₁ S₂) {ι₁ ι₂ : Type*}
    {s₁ : ι₁ → W₁} {w₁ : ι₁ → Fin 4 → ℤ} (h₁ : WeightSpan E b φ₁ S₁ s₁ w₁)
    {s₂ : ι₂ → W₂} {w₂ : ι₂ → Fin 4 → ℤ} (h₂ : WeightSpan E b φ₂ S₂ s₂ w₂) :
    WeightSpan E b φ S (fun p : ι₁ × ι₂ => m (s₁ p.1) (s₂ p.2)) fun p => w₁ p.1 + w₂ p.2 := by
  refine ⟨fun p => hm.isWeight (h₁.1 p.1) (h₂.1 p.2), hS.trans ?_⟩
  refine (Submodule.map₂_le_map₂ h₁.2 h₂.2).trans ?_
  rw [Submodule.map₂_span_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  exact ⟨(i, j), rfl⟩

/-- The split basis itself. -/
lemma weightSpan_basis (h : IsSplitBasis E.toMetricAlgebra b) :
    WeightSpan E b LinearMap.id ⊤ b fun i => wtV i :=
  ⟨fun i j => cartan_apply h j i, by rw [b.span_eq]⟩

end Bilinear

section BilinearExtension

variable {k V W₁ W₂ W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W₁]
  [Module k W₁] [AddCommGroup W₂] [Module k W₂] [AddCommGroup W] [Module k W] (K : Type*)
  [Field K] [Algebra k K]

/-- The extension of a bilinear map. -/
noncomputable def extBil (m : W₁ →ₗ[k] W₂ →ₗ[k] W) :
    K ⊗[k] W₁ →ₗ[K] K ⊗[k] W₂ →ₗ[K] K ⊗[k] W :=
  TensorProduct.curry (((TensorProduct.lift m).baseChange K) ∘ₗ
    (TensorProduct.AlgebraTensorModule.distribBaseChange k K W₁ W₂).symm.toLinearMap)

@[simp] lemma extBil_tmul (m : W₁ →ₗ[k] W₂ →ₗ[k] W) (a b : K) (u : W₁) (v : W₂) :
    extBil K m (a ⊗ₜ u) (b ⊗ₜ v) = (a * b) ⊗ₜ m u v := by
  simp [extBil]

lemma map₂_extend {m : W₁ →ₗ[k] W₂ →ₗ[k] W} {S₁ : Submodule k W₁} {S₂ : Submodule k W₂}
    {S : Submodule k W} (hS : S ≤ Submodule.map₂ m S₁ S₂) :
    S.baseChange K ≤ Submodule.map₂ (extBil K m) (S₁.baseChange K) (S₂.baseChange K) := by
  rw [Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨u, hu, rfl⟩
  have h1 : Submodule.map₂ m S₁ S₂ ≤ ((Submodule.map₂ (extBil K m) (S₁.baseChange K)
      (S₂.baseChange K)).restrictScalars k).comap (TensorProduct.mk k K W 1) := by
    rw [Submodule.map₂_le]
    intro x hx y hy
    change (1 : K) ⊗ₜ[k] m x y ∈ Submodule.map₂ (extBil K m) _ _
    have h2 := extBil_tmul K m 1 1 x y
    rw [mul_one] at h2
    rw [← h2]
    exact Submodule.apply_mem_map₂ _ (Submodule.tmul_mem_baseChange_of_mem 1 hx)
      (Submodule.tmul_mem_baseChange_of_mem 1 hy)
  exact h1 (hS hu)

/-- The extension of an equivariant bilinear map is equivariant. -/
lemma IsEquivariant.extend [CharZero k] [FiniteDimensional k V] {E : EiconalAlgebra k V}
    {φ₁ : End k V →ₗ[k] End k W₁} {φ₂ : End k V →ₗ[k] End k W₂} {φ : End k V →ₗ[k] End k W}
    {m : W₁ →ₗ[k] W₂ →ₗ[k] W} (hm : IsEquivariant E φ₁ φ₂ φ m) :
    IsEquivariant (E.baseChange K) (extRep K φ₁) (extRep K φ₂) (extRep K φ) (extBil K m) :=
  fun x y u v => by
    refine delta_induction K (p := fun A => extRep K φ A (extBil K m u v) =
      extBil K m (extRep K φ₁ A u) v + extBil K m u (extRep K φ₂ A v)) (fun x y => ?_)
      (fun A A' h h' => ?_) (fun a A h => ?_) x y
    · rw [extRep_baseChange, extRep_baseChange, extRep_baseChange]
      induction u with
      | add u u' h h' => simp only [map_add, LinearMap.add_apply, h, h']; abel
      | tmul a u =>
      induction v with
      | add v v' h h' => simp only [map_add, h, h']; abel
      | tmul c v => simp [hm x y u v, TensorProduct.tmul_add]
    · simp only [map_add, LinearMap.add_apply, h, h']; abel
    · simp only [map_smul, LinearMap.smul_apply, h, smul_add]

end BilinearExtension

/-! ### Two criteria of irreducibility -/

section Criteria

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W]

/-- A subspace `U` of `S` is `S` if no vector of `S` except zero is orthogonal to `U`. -/
lemma eq_of_orthogonal (β : LinearMap.BilinForm k W) {U S : Submodule k W} [FiniteDimensional k S]
    (hUS : U ≤ S) (h : ∀ v ∈ S, (∀ u ∈ U, β u v = 0) → v = 0) : U = S := by
  have hU : FiniteDimensional k U := Submodule.finiteDimensional_of_le hUS
  let f : S →ₗ[k] Module.Dual k U :=
    { toFun := fun v => (β.flip v) ∘ₗ U.subtype
      map_add' := fun x y => by ext; simp
      map_smul' := fun a x => by ext; simp }
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    refine Subtype.ext (h v v.2 fun u hu => ?_)
    exact LinearMap.congr_fun hv ⟨u, hu⟩
  refine Submodule.eq_of_le_of_finrank_le hUS ?_
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  rwa [Subspace.dual_finrank_eq] at h1

/-- The extensions of two subspaces with intersection zero have intersection zero. -/
lemma eq_zero_of_mem_baseChange (K : Type*) [Field K] [Algebra k K] {U U' : Submodule k W}
    (h : Disjoint U U') {v : K ⊗[k] W} (hv : v ∈ U.baseChange K) (hv' : v ∈ U'.baseChange K) :
    v = 0 := by
  obtain ⟨C, hC, hUC⟩ := h.symm.exists_isCompl
  let P : End k W := U.subtype ∘ₗ U.projectionOnto C hUC.symm
  have h1 : ∀ u ∈ U, P u = u := fun u hu =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hUC.symm ⟨u, hu⟩)
  have h2 : ∀ u ∈ U', P u = 0 := fun u hu =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_right hUC.symm ⟨u, hC hu⟩)
  have h3 : P.baseChange K v = v := by
    rw [Submodule.baseChange_eq_span] at hv
    refine Submodule.span_induction ?_ (map_zero _) (fun u v _ _ hu hv => by rw [map_add, hu, hv])
      (fun a u _ hu => by rw [map_smul, hu]) hv
    rintro _ ⟨u, hu, rfl⟩
    simp [h1 u hu]
  have h4 : P.baseChange K v = 0 := by
    rw [Submodule.baseChange_eq_span] at hv'
    refine Submodule.span_induction ?_ (map_zero _)
      (fun u v _ _ hu hv => by rw [map_add, hu, hv, add_zero])
      (fun a u _ hu => by rw [map_smul, hu, smul_zero]) hv'
    rintro _ ⟨u, hu, rfl⟩
    simp [h2 u hu]
  rw [← h3, h4]

variable {V : Type*} [AddCommGroup V] [Module k V] [CharZero k] [FiniteDimensional k V]
  {E : EiconalAlgebra k V} {φ : End k V →ₗ[k] End k W} (K : Type*) [Field K] [Algebra k K]

/-- The form `β` is invariant under the operators `δ(x, y)`. -/
def IsInvariant (E : EiconalAlgebra k V) (φ : End k V →ₗ[k] End k W)
    (β : LinearMap.BilinForm k W) : Prop :=
  ∀ x y u v, β (φ (E.delta x y) u) v = -β u (φ (E.delta x y) v)

omit [CharZero k] [FiniteDimensional k V] in
/-- The orthogonal complement of a stable subspace is stable. -/
lemma Stable.orthogonal {β : LinearMap.BilinForm k W} (hβ : IsInvariant E φ β)
    {U S : Submodule k W} (hU : Stable E φ U) (hS : Stable E φ S) :
    Stable E φ (S ⊓ β.orthogonal U) := fun x y v hv => by
  refine ⟨hS x y v hv.1, ?_⟩
  rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]
  intro u hu
  have h1 := hv.2
  rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff] at h1
  have h2 := hβ x y u v
  rw [h1 _ (hU x y u hu)] at h2
  exact neg_eq_zero.1 h2.symm

/-- Let `v` and `v'` be vectors that lie in every stable subspace `N ≠ 0` of `K ⊗ S`. If there is an
invariant form with `β(v, v') ≠ 0`, then `S` has no stable subspaces except zero and `S`. -/
theorem eq_bot_or_eq_of_form {S : Submodule k W} [FiniteDimensional k S] (hS : Stable E φ S)
    {β : LinearMap.BilinForm k W} (hβ : IsInvariant E φ β) {v v' : K ⊗[k] W}
    (hv : ∀ N ≤ S.baseChange K, N ≠ ⊥ → Stable (E.baseChange K) (extRep K φ) N → v ∈ N ∧ v' ∈ N)
    (h0 : LinearMap.BilinForm.baseChange K β v v' ≠ 0) {U : Submodule k W} (hUS : U ≤ S)
    (hU : Stable E φ U) : U = ⊥ ∨ U = S := by
  refine or_iff_not_imp_left.2 fun hne => eq_of_orthogonal β hUS ?_
  have hb : ∀ {N : Submodule k W}, N ≠ ⊥ → N.baseChange K ≠ ⊥ := fun hN h1 => hN <|
    Submodule.baseChange_injective (A := K) (by rw [h1, Submodule.baseChange_bot])
  let U' := S ⊓ β.orthogonal U
  have hU' : U' = ⊥ := by
    by_contra hne'
    have h1 := (hv _ (Submodule.baseChange_mono K hUS) (hb hne) (hU.extend K)).1
    have h2 := (hv _ (Submodule.baseChange_mono K inf_le_left) (hb hne')
      ((hU.orthogonal hβ hS).extend K)).2
    refine h0 ?_
    rw [Submodule.baseChange_eq_span] at h1 h2
    refine Submodule.span_induction ?_ (by simp) (fun u u' _ _ hu hu' => by
      rw [map_add, LinearMap.add_apply, hu, hu', add_zero]) (fun a u _ hu => by
      rw [map_smul, LinearMap.smul_apply, hu, smul_zero]) h1
    rintro _ ⟨u, hu, rfl⟩
    refine Submodule.span_induction ?_ (by simp) (fun u u' _ _ hu hu' => by
      rw [map_add, hu, hu', add_zero]) (fun a u _ hu => by
      rw [map_smul, hu, smul_zero]) h2
    rintro _ ⟨u', hu', rfl⟩
    have h3 : β u u' = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 hu'.2) u hu
    simp [h3]
  intro v hvS hvU
  have h1 : v ∈ U' := ⟨hvS, LinearMap.BilinForm.mem_orthogonal_iff.2 hvU⟩
  rw [hU'] at h1
  exact h1

/-- Over an ordered field: let `v` be a vector, not zero, that lies in every stable subspace
`N ≠ 0` of `K ⊗ S`. If there is an invariant positive definite form, then `S` has no stable
subspaces except zero and `S`. -/
theorem eq_bot_or_eq_of_pos [LinearOrder k] {S : Submodule k W} [FiniteDimensional k S]
    (hS : Stable E φ S) {β : LinearMap.BilinForm k W} (hβ : IsInvariant E φ β)
    (hpos : ∀ u, u ≠ 0 → 0 < β u u) {v : K ⊗[k] W}
    (hv : ∀ N ≤ S.baseChange K, N ≠ ⊥ → Stable (E.baseChange K) (extRep K φ) N →
      v ∈ N ∧ v ≠ 0)
    {U : Submodule k W} (hUS : U ≤ S) (hU : Stable E φ U) : U = ⊥ ∨ U = S := by
  refine or_iff_not_imp_left.2 fun hne => eq_of_orthogonal β hUS ?_
  have hb : ∀ {N : Submodule k W}, N ≠ ⊥ → N.baseChange K ≠ ⊥ := fun hN h1 => hN <|
    Submodule.baseChange_injective (A := K) (by rw [h1, Submodule.baseChange_bot])
  let U' := S ⊓ β.orthogonal U
  have hU' : U' = ⊥ := by
    by_contra hne'
    obtain ⟨h1, h0⟩ := hv _ (Submodule.baseChange_mono K hUS) (hb hne) (hU.extend K)
    refine h0 (eq_zero_of_mem_baseChange K (U := U) (U' := U') ?_ h1
      (hv _ (Submodule.baseChange_mono K inf_le_left) (hb hne')
        ((hU.orthogonal hβ hS).extend K)).1)
    rw [Submodule.disjoint_def]
    intro u hu hu'
    by_contra hu0
    exact (hpos u hu0).ne' ((LinearMap.BilinForm.mem_orthogonal_iff.1 hu'.2) u hu)
  intro v hvS hvU
  have h1 : v ∈ U' := ⟨hvS, LinearMap.BilinForm.mem_orthogonal_iff.2 hvU⟩
  rw [hU'] at h1
  exact h1

end Criteria

end AlbertModules
