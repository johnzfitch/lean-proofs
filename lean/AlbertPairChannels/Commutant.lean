/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra", a step of
the proof of Theorem 3.2 given here: let `p₁, …, pₙ` be nonzero orthogonal idempotents with sum
`1` in the algebra of equivariant endomorphisms of an orthogonal representation, and let the
dimension of this algebra be at most `n`. Then the images of the `pᵢ` are irreducible, pairwise
not isomorphic, and their only equivariant endomorphisms are the real numbers.

The `pᵢ` are a basis of the algebra. An equivariant map from the image of `pᵢ` to the image of
`pⱼ` extends to an element of the algebra, which is a combination of the `pₖ`, so it is a real
number for `i = j` and zero otherwise.
-/
import AlbertPairChannels.CompactPairs

namespace AlbertPairChannels

open Representation TensorProduct Finset
open scoped RealInnerProductSpace

variable {G : Type*} [Group G]

section commutant

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {π : Representation ℝ G M} {n : ℕ}
  {p : Fin n → IntertwiningMap π π}

/-- Nonzero orthogonal idempotents with sum `1`. -/
structure IsSplitting (p : Fin n → IntertwiningMap π π) : Prop where
  mul : ∀ i j, p i * p j = if i = j then p i else 0
  sum : ∑ i, p i = 1
  ne : ∀ i, p i ≠ 0

namespace IsSplitting

lemma mul_self (h : IsSplitting p) (i : Fin n) : p i * p i = p i := by rw [h.mul, ite_eq_left rfl]

lemma apply_self (h : IsSplitting p) (i : Fin n) (x : M) : p i (p i x) = p i x :=
  congrArg (fun f : IntertwiningMap π π => f x) (h.mul_self i)

lemma apply_ne (h : IsSplitting p) {i j : Fin n} (hij : i ≠ j) (x : M) : p i (p j x) = 0 := by
  have := congrArg (fun f : IntertwiningMap π π => f x) (h.mul i j)
  rw [ite_eq_right hij] at this
  exact this

lemma sum_apply (h : IsSplitting p) (x : M) : ∑ i, p i x = x := by
  have := congrArg (fun f : IntertwiningMap π π => f x) h.sum
  rwa [IntertwiningMap.sum_apply] at this

lemma linearIndependent (h : IsSplitting p) : LinearIndependent ℝ p := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h1 := congrArg (fun f => f * p i) hc
  simp only [Finset.sum_mul, zero_mul, Algebra.smul_mul_assoc, h.mul] at h1
  rw [Finset.sum_eq_single i, ite_eq_left rfl] at h1
  · exact (smul_eq_zero.1 h1).resolve_right (h.ne i)
  · intro j _ hj; rw [ite_eq_right hj, smul_zero]
  · simp

variable [FiniteDimensional ℝ M]

lemma finrank_eq (h : IsSplitting p) (hd : Module.finrank ℝ (IntertwiningMap π π) ≤ n) :
    Module.finrank ℝ (IntertwiningMap π π) = n := by
  refine le_antisymm hd ?_
  have := h.linearIndependent.fintype_card_le_finrank
  rwa [Fintype.card_fin] at this

/-- The idempotents are a basis of the algebra. -/
noncomputable def basis (h : IsSplitting p)
    (hd : Module.finrank ℝ (IntertwiningMap π π) ≤ n) : Module.Basis (Fin n) ℝ
      (IntertwiningMap π π) :=
  basisOfLinearIndependentOfCardEqFinrank' p h.linearIndependent (by
    rw [h.finrank_eq hd, Fintype.card_fin])

lemma basis_apply (h : IsSplitting p) (hd : Module.finrank ℝ (IntertwiningMap π π) ≤ n)
    (i : Fin n) : h.basis hd i = p i := by
  rw [basis, coe_basisOfLinearIndependentOfCardEqFinrank']

lemma exists_coeff (h : IsSplitting p) (hd : Module.finrank ℝ (IntertwiningMap π π) ≤ n)
    (f : IntertwiningMap π π) : ∃ c : Fin n → ℝ, ∀ i x, f (p i x) = c i • p i x := by
  refine ⟨(h.basis hd).repr f, fun i x => ?_⟩
  have h1 := (h.basis hd).sum_repr f
  have h2 := congrArg (fun f : IntertwiningMap π π => f (p i x)) h1
  simp only [basis_apply, IntertwiningMap.sum_apply, IntertwiningMap.smul_apply] at h2
  rw [← h2, Finset.sum_eq_single i, h.apply_self]
  · intro j _ hj; rw [h.apply_ne hj, smul_zero]
  · simp

/-- An equivariant map between the images of two idempotents is a multiple of the restriction of
the identity. -/
lemma map_range (h : IsSplitting p) (hd : Module.finrank ℝ (IntertwiningMap π π) ≤ n) (i j : Fin n)
    (f : IntertwiningMap (p i).range.toRepresentation (p j).range.toRepresentation) :
    ∃ c : ℝ, ∀ x, (f x).1 = c • x.1 := by
  let F : IntertwiningMap π π :=
    ⟨(p j).range.toSubmodule.subtype ∘ₗ f.toLinearMap ∘ₗ
      (p i).toLinearMap.codRestrict (p i).range.toSubmodule (fun x => ⟨x, rfl⟩), fun g =>
        LinearMap.ext fun x => by
          have h1 : (⟨p i (π g x), ⟨_, rfl⟩⟩ : (p i).range.toSubmodule) =
              (p i).range.toRepresentation g ⟨p i x, ⟨x, rfl⟩⟩ :=
            Subtype.ext (IntertwiningMap.isIntertwining π π (p i) g x)
          have h2 := IntertwiningMap.isIntertwining _ _ f g ⟨p i x, ⟨x, rfl⟩⟩
          rw [← h1] at h2
          exact congrArg Subtype.val h2⟩
  obtain ⟨c, hc⟩ := h.exists_coeff hd F
  refine ⟨c i, fun x => ?_⟩
  obtain ⟨x, y, rfl⟩ := x
  have h3 := hc i y
  have h4 : F (p i y) = (f ⟨p i (p i y), ⟨_, rfl⟩⟩).1 := rfl
  have h5 : (⟨p i (p i y), ⟨_, rfl⟩⟩ : (p i).range.toSubmodule) = ⟨p i y, ⟨y, rfl⟩⟩ :=
    Subtype.ext (h.apply_self i y)
  rw [h4, h5] at h3
  exact h3

lemma range_hom_eq_zero (h : IsSplitting p) (hd : Module.finrank ℝ (IntertwiningMap π π) ≤ n)
    {i j : Fin n} (hij : i ≠ j)
    (f : IntertwiningMap (p i).range.toRepresentation (p j).range.toRepresentation) : f = 0 := by
  obtain ⟨c, hc⟩ := h.map_range hd i j f
  refine IntertwiningMap.ext (LinearMap.ext fun x => Subtype.ext ?_)
  change (f x).1 = 0
  obtain ⟨y, hy⟩ := (f x).2
  obtain ⟨z, hz⟩ := x.2
  have h1 : p i (f x).1 = 0 := by rw [← hy]; exact h.apply_ne hij y
  have h2 : p i x.1 = x.1 := by rw [← hz]; exact h.apply_self i z
  rw [hc, map_smul, h2] at h1
  rw [hc, h1]

lemma finrank_end (h : IsSplitting p) (hd : Module.finrank ℝ (IntertwiningMap π π) ≤ n)
    (i : Fin n) :
    Module.finrank ℝ (IntertwiningMap (p i).range.toRepresentation (p i).range.toRepresentation) =
      1 := by
  have h1 : (1 : IntertwiningMap (p i).range.toRepresentation
      (p i).range.toRepresentation) ≠ 0 := by
    intro h1
    refine h.ne i (IntertwiningMap.ext (LinearMap.ext fun x => ?_))
    exact congrArg (fun f : IntertwiningMap (p i).range.toRepresentation
      (p i).range.toRepresentation => (f ⟨p i x, ⟨x, rfl⟩⟩).1) h1
  refine finrank_eq_one 1 h1 fun f => ?_
  obtain ⟨c, hc⟩ := h.map_range hd i i f
  exact ⟨c, IntertwiningMap.ext (LinearMap.ext fun x => Subtype.ext (hc x).symm)⟩

/-- The representation is the sum of the images of the idempotents. -/
def equiv (h : IsSplitting p) : π.Equiv (multRep (fun i => (p i).range.toRepresentation)
    fun _ => 1) :=
  Representation.Equiv.mk
    { toFun := fun x i _ => ⟨p i x, ⟨x, rfl⟩⟩
      map_add' := fun x y => by funext i k; exact Subtype.ext (map_add (p i) x y)
      map_smul' := fun r x => by funext i k; exact Subtype.ext (map_smul (p i) r x)
      invFun := fun x => ∑ i, (x i 0).1
      left_inv := fun x => h.sum_apply x
      right_inv := fun x => by
        funext i k
        refine Subtype.ext ?_
        change p i (∑ j, (x j 0).1) = _
        rw [map_sum, Finset.sum_eq_single i]
        · obtain ⟨y, hy⟩ := (x i 0).2
          rw [Subsingleton.elim k 0, ← hy]; exact h.apply_self i y
        · intro j _ hj
          obtain ⟨y, hy⟩ := (x j 0).2
          rw [← hy]; exact h.apply_ne hj.symm y
        · simp } fun g => LinearMap.ext fun x => by
    funext i k; exact Subtype.ext (IntertwiningMap.isIntertwining π π (p i) g x)

end IsSplitting

end commutant

/-- The images of the idempotents are irreducible. -/
lemma IsSplitting.irreducible {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [FiniteDimensional ℝ M] {π : Representation ℝ G M} (hπ : IsOrtho π) {n : ℕ}
    {p : Fin n → IntertwiningMap π π} (h : IsSplitting p)
    (hd : Module.finrank ℝ (IntertwiningMap π π) ≤ n) (i : Fin n) :
    (p i).range.toRepresentation.IsIrreducible := by
  set S := (p i).range with hS
  have hne : (⊥ : Subrepresentation S.toRepresentation) ≠ ⊤ := fun h0 => by
    refine h.ne i (IntertwiningMap.ext (LinearMap.ext fun x => ?_))
    have h1 : (⟨p i x, ⟨x, rfl⟩⟩ : S.toSubmodule) ∈
        (⊥ : Subrepresentation S.toRepresentation) := by rw [h0]; exact Submodule.mem_top
    exact congrArg Subtype.val ((Submodule.mem_bot ℝ).1 h1)
  refine { exists_pair_ne := ⟨⊥, ⊤, hne⟩, eq_bot_or_eq_top := fun T => ?_ }
  obtain ⟨T', hT⟩ := (IsOrtho.semisimple (X := S.toSubmodule) (hπ.sub S)).exists_isCompl T
  have hc : IsCompl T.toSubmodule T'.toSubmodule := by
    refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
    · exact congrArg Subrepresentation.toSubmodule hT.inf_eq_bot
    · exact congrArg Subrepresentation.toSubmodule hT.sup_eq_top
  -- the projection on `T` along `T'` is equivariant, so it is a real number
  let q : IntertwiningMap S.toRepresentation S.toRepresentation :=
    ⟨T.toSubmodule.projection T'.toSubmodule hc, fun g => LinearMap.ext fun x => by
      have h1 := Submodule.sub_projection_mem hc x
      have h2 := Submodule.projection_apply_mem hc x
      have h3 := (Submodule.projection_apply_eq_zero_iff hc).2 (T'.apply_mem_toSubmodule g h1)
      have h4 := Submodule.projection_apply_of_mem_left hc (T.apply_mem_toSubmodule g h2)
      rw [map_sub, map_sub, h4, sub_eq_zero] at h3
      exact h3⟩
  obtain ⟨c, hq⟩ := h.map_range hd i i q
  by_cases hT0 : T = ⊥
  · exact Or.inl hT0
  right
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ T.toSubmodule, x ≠ 0 := by
    by_contra h0
    push Not at h0
    refine hT0 (Subrepresentation.toSubmodule_injective ?_)
    exact (Submodule.eq_bot_iff _).2 h0
  have h1 : (q x).1 = x.1 := congrArg Subtype.val (Submodule.projection_apply_of_mem_left hc hx)
  have hx1 : x.1 ≠ 0 := fun h0 => hx0 (Subtype.ext h0)
  have hc1 : c = 1 := by
    have h2 : (c - 1) • x.1 = 0 := by rw [sub_smul, ← hq, h1, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hx1)
  refine Subrepresentation.toSubmodule_injective ((Submodule.eq_top_iff'.2 fun y => ?_))
  have h2 : q y = y := Subtype.ext (by rw [hq, hc1, one_smul])
  rw [← h2]
  exact Submodule.projection_apply_mem hc y

end AlbertPairChannels
