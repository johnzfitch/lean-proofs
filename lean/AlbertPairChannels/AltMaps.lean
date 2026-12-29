/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 4.6: general facts on the spaces of the equivariant maps of two representations of a
group, used for the counts of `FaceCounts.lean`.

For orthogonal representations `dim Hom(a, b) = dim Hom(b, a)` and
`dim Hom(a ⊗ b, c) = dim Hom(a, b ⊗ c)`. If the equivariant maps `a ⊗ a → c` are the multiples of
one map, then the equivariant maps of `Λ²a` have dimension `0` or `1`, when this map is symmetric
or antisymmetric (`alt_zero`, `alt_one`).
-/
import AlbertPairChannels.FrameCounts
import EiconalAlgebra.SecondTensors

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J TensorProduct Representation
open LinearMap (adjoint)
open scoped RealInnerProductSpace

/-! ### General facts on spaces of equivariant maps -/

section general

variable {G : Type*} [Group G]

section normed

variable {A B C : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
  {a : Representation ℝ G A} {b : Representation ℝ G B} {c : Representation ℝ G C}

/-- The adjoint is a bijection of the equivariant maps `a → b` and `b → a`. -/
lemma finrank_symm (ha : IsOrtho a) (hb : IsOrtho b) :
    Module.finrank ℝ (IntertwiningMap a b) = Module.finrank ℝ (IntertwiningMap b a) := by
  let e : IntertwiningMap a b ≃ₗ[ℝ] IntertwiningMap b a :=
    { toFun := adjI ha hb
      map_add' := fun f g => IntertwiningMap.ext (map_add adjoint f.toLinearMap g.toLinearMap)
      map_smul' := fun r f => IntertwiningMap.ext (by
        change adjoint (r • f.toLinearMap) = r • adjoint f.toLinearMap
        rw [map_smulₛₗ]; rfl)
      invFun := adjI hb ha
      left_inv := fun f => IntertwiningMap.ext (LinearMap.adjoint_adjoint f.toLinearMap)
      right_inv := fun f => IntertwiningMap.ext (LinearMap.adjoint_adjoint f.toLinearMap) }
  exact e.finrank_eq

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ C] in
lemma finrank_curry (hb : IsOrtho b) : Module.finrank ℝ (IntertwiningMap (a.tprod b) c) =
    Module.finrank ℝ (IntertwiningMap a (b.tprod c)) := (homCurry a b c hb).finrank_eq

end normed

section plain

variable {A B C : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup C] [Module ℝ C]
  {a : Representation ℝ G A} {b : Representation ℝ G B} {c : Representation ℝ G C}

lemma finrank_swap : Module.finrank ℝ (IntertwiningMap (a.tprod b) c) =
    Module.finrank ℝ (IntertwiningMap (b.tprod a) c) :=
  (interLeft (Representation.TensorProduct.comm a b)).finrank_eq

lemma finrank_one_left :
    Module.finrank ℝ (IntertwiningMap ((Representation.trivial ℝ G ℝ).tprod b) c) =
      Module.finrank ℝ (IntertwiningMap b c) :=
  (interLeft (Representation.TensorProduct.lid ℝ b)).finrank_eq

end plain

/-- Enough equivariant maps on the constituents give an isomorphism with their sum. -/
lemma exists_equiv {ι : Type*} [Fintype ι] {U : ι → Type*} [∀ i, AddCommGroup (U i)]
    [∀ i, Module ℝ (U i)] [∀ i, FiniteDimensional ℝ (U i)] {σ : ∀ i, Representation ℝ G (U i)}
    {m : ι → ℕ} {A : Type*} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    {ρ : Representation ℝ G A} (c : ∀ i, Fin (m i) → IntertwiningMap ρ (σ i))
    (hc : ∀ x, (∀ i k, c i k x = 0) → x = 0)
    (hd : Module.finrank ℝ A = ∑ i, m i * Module.finrank ℝ (U i)) :
    Nonempty (ρ.Equiv (multRep σ m)) := by
  let F : A →ₗ[ℝ] ∀ i, Fin (m i) → U i :=
    LinearMap.pi fun i => LinearMap.pi fun k => (c i k).toLinearMap
  refine ⟨Representation.Equiv.mk (LinearEquiv.ofInjectiveOfFinrankEq F ?_ ?_) fun g =>
    LinearMap.ext fun x => funext fun i => funext fun k =>
      IntertwiningMap.isIntertwining _ _ (c i k) g x⟩
  · exact (injective_iff_map_eq_zero _).2 fun x hx => hc x fun i k => congrFun (congrFun hx i) k
  · rw [hd, Module.finrank_pi_fintype]
    refine sum_congr rfl fun i _ => ?_
    rw [Module.finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### Antisymmetric tensors -/

section alt

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]

variable (A) in
/-- The antisymmetric tensors in `A ⊗ A`. -/
noncomputable def altSub : Submodule ℝ (A ⊗[ℝ] A) :=
  LinearMap.ker ((TensorProduct.comm ℝ A A).toLinearMap + 1)

lemma mem_altSub {θ : A ⊗[ℝ] A} : θ ∈ altSub A ↔ TensorProduct.comm ℝ A A θ = -θ := by
  rw [altSub, LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, add_eq_zero_iff_eq_neg]
  rfl

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- `dim Λ²A = n (n - 1) / 2`. -/
lemma finrank_altSub [FiniteDimensional ℝ A] : Module.finrank ℝ (altSub A) =
    Module.finrank ℝ A * (Module.finrank ℝ A - 1) / 2 := by
  let M : EiconalAlgebra.MetricAlgebra ℝ A :=
    { B := innerₗ A
      mul := 0
      symm := fun x y => real_inner_comm y x
      comm := fun _ _ => rfl
      assoc_form := fun x y z => by
        change ⟪(0 : A), z⟫ = ⟪x, (0 : A)⟫
        rw [inner_zero_left, inner_zero_right] }
  have hB : M.B.Nondegenerate := by
    refine ⟨fun x h => inner_self_eq_zero.1 (h x), fun x h => inner_self_eq_zero.1 (h x)⟩
  rw [← EiconalAlgebra.TwoTensor.finrank_altSq (L := (⊥ : LieSubalgebra ℝ (Module.End ℝ A))) hB]
  have h : altSub A = (EiconalAlgebra.TwoTensor.altSq
      (⊥ : LieSubalgebra ℝ (Module.End ℝ A))).toSubmodule := Submodule.ext fun _ => mem_altSub
  rw [h]; rfl

variable (a : Representation ℝ G A)

/-- The antisymmetric tensors as a subrepresentation of `a ⊗ a`. -/
noncomputable def AltR : Subrepresentation (a.tprod a) where
  toSubmodule := altSub A
  apply_mem_toSubmodule g θ hθ := by
    have h := IntertwiningMap.isIntertwining _ _ (swapE a a) g θ
    refine mem_altSub.2 (h.trans ?_)
    change (a.tprod a) g (TensorProduct.comm ℝ A A θ) = _
    rw [mem_altSub.1 hθ, map_neg]

lemma comm_comm (θ : A ⊗[ℝ] A) : TensorProduct.comm ℝ A A (TensorProduct.comm ℝ A A θ) = θ :=
  (TensorProduct.comm ℝ A A).left_inv θ

/-- The projection `θ ↦ (θ - θ')/2` on the antisymmetric tensors. -/
noncomputable def toAlt : IntertwiningMap (a.tprod a) (AltR a).toRepresentation :=
  ⟨((1 / 2 : ℝ) • (LinearMap.id - (TensorProduct.comm ℝ A A).toLinearMap)).codRestrict (altSub A)
    fun θ => mem_altSub.2 (by
      change TensorProduct.comm ℝ A A ((1 / 2 : ℝ) • (θ - TensorProduct.comm ℝ A A θ)) =
        -((1 / 2 : ℝ) • (θ - TensorProduct.comm ℝ A A θ))
      rw [map_smul, map_sub, comm_comm]; module), fun g => LinearMap.ext fun θ => Subtype.ext (by
      have h := IntertwiningMap.isIntertwining _ _ (swapE a a) g θ
      change (1 / 2 : ℝ) • ((a.tprod a) g θ - swapE a a ((a.tprod a) g θ)) =
        (a.tprod a) g ((1 / 2 : ℝ) • (θ - swapE a a θ))
      rw [h, map_smul, map_sub])⟩

lemma coe_toAlt (θ : A ⊗[ℝ] A) :
    (toAlt a θ : A ⊗[ℝ] A) = (1 / 2 : ℝ) • (θ - TensorProduct.comm ℝ A A θ) := rfl

variable {a}

lemma toAlt_of_mem {θ : A ⊗[ℝ] A} (h : θ ∈ altSub A) : toAlt a θ = ⟨θ, h⟩ := Subtype.ext (by
  rw [coe_toAlt, mem_altSub.1 h]; module)

lemma toAlt_swap (θ : A ⊗[ℝ] A) : toAlt a (swapE a a θ) = -toAlt a θ := Subtype.ext (by
  change (toAlt a (TensorProduct.comm ℝ A A θ) : A ⊗[ℝ] A) = -(toAlt a θ : A ⊗[ℝ] A)
  rw [coe_toAlt, coe_toAlt, comm_comm]; module)

variable {C : Type*} [AddCommGroup C] [Module ℝ C] {c : Representation ℝ G C}

/-- If the equivariant maps `a ⊗ a → c` are the multiples of a symmetric one, then there is none on
the antisymmetric tensors. -/
lemma alt_zero {g : IntertwiningMap (a.tprod a) c} (hg : ∀ θ, g (swapE a a θ) = g θ)
    (h : ∀ f : IntertwiningMap (a.tprod a) c, ∃ r : ℝ, r • g = f)
    (f : IntertwiningMap (AltR a).toRepresentation c) : f = 0 := by
  obtain ⟨r, hr⟩ := h (f.comp (toAlt a))
  have h1 : ∀ θ, f (toAlt a θ) = r • g θ := fun θ =>
    (congrArg (fun f : IntertwiningMap (a.tprod a) c => f θ) hr).symm
  refine IntertwiningMap.ext (LinearMap.ext fun x => ?_)
  have h2 := h1 (swapE a a x.1)
  rw [toAlt_swap, map_neg, hg, ← h1, toAlt_of_mem x.2] at h2
  have h3 : (2 : ℝ) • f ⟨x.1, x.2⟩ = 0 := by
    rw [two_smul]; nth_rw 1 [← h2]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

/-- If the equivariant maps `a ⊗ a → c` are the multiples of an antisymmetric one, then they are
determined by the antisymmetric tensors. -/
lemma alt_one {g : IntertwiningMap (a.tprod a) c} (h0 : g ≠ 0)
    (hg : ∀ θ, g (swapE a a θ) = -g θ)
    (h : ∀ f : IntertwiningMap (a.tprod a) c, ∃ r : ℝ, r • g = f) :
    Module.finrank ℝ (IntertwiningMap (AltR a).toRepresentation c) = 1 := by
  let i : IntertwiningMap (AltR a).toRepresentation (a.tprod a) :=
    ⟨(altSub A).subtype, fun _ => LinearMap.ext fun _ => rfl⟩
  refine finrank_eq_one (g.comp i) (fun h1 => h0 ?_) fun f => ?_
  · refine IntertwiningMap.ext (LinearMap.ext fun θ => ?_)
    have h2 : g (toAlt a θ : A ⊗[ℝ] A) = 0 :=
      congrArg (fun f : IntertwiningMap (AltR a).toRepresentation c => f (toAlt a θ)) h1
    have h3 : g (TensorProduct.comm ℝ A A θ) = -g θ := hg θ
    rw [coe_toAlt, map_smul, map_sub, h3, sub_neg_eq_add, ← two_smul ℝ, smul_smul] at h2
    norm_num at h2
    exact h2
  · obtain ⟨r, hr⟩ := h (f.comp (toAlt a))
    refine ⟨r, IntertwiningMap.ext (LinearMap.ext fun x => ?_)⟩
    have h1 := congrArg (fun f : IntertwiningMap (a.tprod a) c => f x.1) hr
    change r • g x.1 = f (toAlt a x.1) at h1
    rw [toAlt_of_mem x.2] at h1
    exact h1

end alt

/-- The inner product as an equivariant map `a ⊗ a → ℝ`. -/
noncomputable def innA {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {a : Representation ℝ G A} (ha : IsOrtho a) :
    IntertwiningMap (a.tprod a) (Representation.trivial ℝ G ℝ) :=
  ⟨TensorProduct.lift (innerₗ A), fun g => TensorProduct.ext' fun x y => ha g x y⟩

lemma innA_swap {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {a : Representation ℝ G A} (ha : IsOrtho a) (θ : A ⊗[ℝ] A) :
    innA ha (swapE a a θ) = innA ha θ := by
  induction θ with
  | tmul x y => exact real_inner_comm x y
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

lemma innA_ne_zero {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [Nontrivial A]
    {a : Representation ℝ G A} (ha : IsOrtho a) : innA ha ≠ 0 := fun h => by
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  have h1 : innA ha (x ⊗ₜ x) = 0 :=
    congrArg (fun f : IntertwiningMap (a.tprod a) (Representation.trivial ℝ G ℝ) => f (x ⊗ₜ x)) h
  exact hx (inner_self_eq_zero.1 (h1 : ⟪x, x⟫ = 0))

end general

end AlbertPairChannels
