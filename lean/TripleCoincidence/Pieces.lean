/-
"The Triple Coincidence at c = 26", statements in the text of Sections 6, 7 and 8.1: the Peirce
spaces of one idempotent in terms of a frame, the components of a product of two elements of the
half space, the tangent space of the Cayley plane, two characterizations of the identity, and the
associator of the Jordan product.
-/
import AlbertPairChannels.Derivations
import TripleCoincidence.Frame

namespace TripleCoincidence

open AlbertPairChannels AlbertPairChannels.J
open RotationSeparation (Oct)
open Module (finrank)
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The Peirce spaces and a frame -/

lemma edge_disjoint {e : Fin 3 → J} (he : IsFrame e) (k : Fin 3) :
    Disjoint (edge e (k + 1)) (edge e (k + 2)) := by
  rw [Submodule.disjoint_def]
  rintro x ⟨h1, h2⟩ ⟨-, h3⟩
  have h4 : ∀ i : Fin 3, i ≠ k + 1 + 1 → i ≠ k + 1 + 2 → i ≠ k + 2 + 2 → False := by
    clear h1 h2 h3; revert k; decide
  have h5 : ∀ i, e i * x = (2⁻¹ : ℝ) • x := fun i => by
    by_cases a : i = k + 1 + 1
    · rw [a]; exact h1
    by_cases b : i = k + 1 + 2
    · rw [b]; exact h2
    by_cases c : i = k + 2 + 2
    · rw [c]; exact h3
    exact (h4 i a b c).elim
  have h6 : (1 : J) * x = (3 / 2 : ℝ) • x := by
    rw [← he.sum, Finset.sum_mul, Fin.sum_univ_three, h5, h5, h5]; module
  rw [one_mul] at h6
  have h7 : (1 / 2 : ℝ) • x = 0 := by linear_combination (norm := module) (-1 : ℝ) • h6
  exact (smul_eq_zero.1 h7).resolve_left (by norm_num)

/-- **Section 6.4**: for a frame the half space of `e_k` is the direct sum of the two edges at
`e_k`. In the numbering used here `edge e k` is the edge opposite to `e_k`. -/
theorem half_eq_edges {e : Fin 3 → J} (he : IsFrame e) (k : Fin 3) :
    peirceSpace ℝ (e k) (2⁻¹) = edge e (k + 1) ⊔ edge e (k + 2) ∧
      Disjoint (edge e (k + 1)) (edge e (k + 2)) := by
  refine ⟨(Submodule.eq_of_le_of_finrank_eq (sup_le ?_ ?_) ?_).symm, edge_disjoint he k⟩
  · have h : k + 1 + 2 = k := by revert k; decide
    intro x hx
    have h1 := hx.2
    rwa [h] at h1
  · have h : k + 2 + 1 = k := by revert k; decide
    intro x hx
    have h1 := hx.1
    rwa [h] at h1
  · have h := Submodule.finrank_sup_add_finrank_inf_eq (edge e (k + 1)) (edge e (k + 2))
    rw [(edge_disjoint he k).eq_bot, finrank_bot, finrank_edge he, finrank_edge he] at h
    rw [(peirce_dims (he.prim k)).2.2.1]
    omega

/-- **Section 6.4**: for a frame the zero space of `e_k` is the direct sum of the lines of the two
other idempotents and of the opposite edge. -/
theorem zero_eq_edge {e : Fin 3 → J} (he : IsFrame e) (k : Fin 3) :
    peirceSpace ℝ (e k) 0 = Submodule.span ℝ {e (k + 1), e (k + 2)} ⊔ edge e k ∧
      Disjoint (Submodule.span ℝ {e (k + 1), e (k + 2)}) (edge e k) ∧
      LinearIndependent ℝ ![e (k + 1), e (k + 2)] := by
  have h12 : e (k + 1) * e (k + 2) = 0 := he.orth _ _ (by revert k; decide)
  have hne : ∀ i, e i ≠ 0 := fun i h => by
    have := prim_trace (he.prim i)
    rw [h, map_zero] at this
    exact zero_ne_one this
  have hli : LinearIndependent ℝ ![e (k + 1), e (k + 2)] := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    have h1 := congrArg (e (k + 1) * ·) h
    have h2 := congrArg (e (k + 2) * ·) h
    simp only [mul_add, mul_smul_comm, he.idem, h12, mul_comm (e (k + 2)) (e (k + 1)), smul_zero,
      mul_zero, add_zero, zero_add] at h1 h2
    exact ⟨(smul_eq_zero.1 h1).resolve_right (hne _), (smul_eq_zero.1 h2).resolve_right (hne _)⟩
  have hdis : Disjoint (Submodule.span ℝ {e (k + 1), e (k + 2)}) (edge e k) := by
    rw [Submodule.disjoint_def]
    intro x hx h
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hx
    have h1 : e (k + 1) * _ = _ := h.1
    have h2 : e (k + 2) * _ = _ := h.2
    simp only [mul_add, mul_smul_comm, he.idem, h12, mul_comm (e (k + 2)) (e (k + 1)), smul_zero,
      add_zero, zero_add] at h1 h2
    have h4 : a • e (k + 1) + b • e (k + 2) =
        (2⁻¹ : ℝ) • (a • e (k + 1) + b • e (k + 2)) +
          (2⁻¹ : ℝ) • (a • e (k + 1) + b • e (k + 2)) := by module
    have h5 : (2⁻¹ : ℝ) • (a • e (k + 1) + b • e (k + 2)) = 0 := by
      have h6 := congrArg (e (k + 1) * ·) h1
      have h7 := congrArg (e (k + 2) * ·) h2
      simp only [mul_add, mul_smul_comm, he.idem, h12, mul_comm (e (k + 2)) (e (k + 1)), smul_zero,
        add_zero, zero_add, smul_add] at h6 h7
      have h8 : a • e (k + 1) = 0 := by linear_combination (norm := module) (2 : ℝ) • h6
      have h9 : b • e (k + 2) = 0 := by linear_combination (norm := module) (2 : ℝ) • h7
      rw [h8, h9, add_zero, smul_zero]
    rw [h4, h5, add_zero]
  have hk : k ≠ k + 1 ∧ k ≠ k + 2 := by clear h12 hli hdis; revert k; decide
  refine ⟨(Submodule.eq_of_le_of_finrank_eq (sup_le ?_ ?_) ?_).symm, hdis, hli⟩
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact (he.orth _ _ hk.1).trans (zero_smul ℝ _).symm
    · exact (he.orth _ _ hk.2).trans (zero_smul ℝ _).symm
  · intro x hx
    exact ((frame_rules he).2.2.2.1 k x hx).trans (zero_smul ℝ x).symm
  · have h := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℝ {e (k + 1), e (k + 2)}) (edge e k)
    have h1 := finrank_span_eq_card hli
    rw [Matrix.range_cons_cons_empty, Fintype.card_fin] at h1
    rw [hdis.eq_bot, finrank_bot, finrank_edge he, h1] at h
    rw [(peirce_dims (he.prim k)).2.2.2]
    omega

/-! ### The product of two elements of the half space -/

/-- **Section 6.7**: for `u, v` in the half space of a primitive idempotent `p` the component of
`u ∘ v` along `p` is `½⟨u,v⟩`, the component along `1 - p`, the identity of `V₀(p)`, is `¼⟨u,v⟩`,
and the rest is in the 9-dimensional space `V₀(p) ∩ J₀`. -/
theorem half_mul_half_components {p : J} (hp : IsPrimitive p) {u v : J}
    (hu : u ∈ peirceSpace ℝ p (2⁻¹)) (hv : v ∈ peirceSpace ℝ p (2⁻¹)) :
    ∃ w ∈ peirceSpace ℝ p 0 ⊓ V, u * v = (⟪u, v⟫ / 2) • p + (⟪u, v⟫ / 4) • (1 - p) + w := by
  obtain ⟨h1, h2⟩ := half_mul_half_mem (k := ℝ) two_ne_zero hp.1 hu hv
  have htr : tr (u * v) = ⟪u, v⟫ := (inner_eq u v).symm
  have h3 : p * (u * v) = (⟪u, v⟫ / 2) • p := by
    rw [(peirce_dims hp).1] at h1
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
    have h4 := congrArg tr ha
    rw [map_smul, prim_trace hp, smul_eq_mul, mul_one, ← tr_assoc, (mem_peirceSpace.1 hu : _),
      smul_mul_assoc, map_smul, htr, smul_eq_mul] at h4
    rw [← ha, h4]; congr 1; ring
  refine ⟨u * v - p * (u * v) - (⟪u, v⟫ / 4) • (1 - p), ⟨?_, ?_⟩, ?_⟩
  · refine Submodule.sub_mem _ h2 (Submodule.smul_mem _ _ ?_)
    rw [mem_peirceSpace, mul_sub, mul_one, hp.1, sub_self, zero_smul]
  · rw [SetLike.mem_coe, mem_V, map_sub, map_sub, map_smul, map_sub, htr, h3, map_smul,
      prim_trace hp, tr_one]
    simp only [smul_eq_mul]; ring
  · rw [h3]; module

/-! ### The tangent space of the Cayley plane -/

/-- **Section 6.5**: the derivations move an idempotent `p` in the directions of its half space, and
in all of them. So the tangent space at `p` of the orbit `𝕆ℙ²` is `V_{1/2}(p)`. -/
theorem tangent_eq_half {p : J} (hp : p * p = p) (x : J) :
    (∃ D ∈ DerJ, D p = x) ↔ x ∈ peirceSpace ℝ p (2⁻¹) := by
  constructor
  · rintro ⟨D, hD, rfl⟩
    have h := hD p p
    rw [hp, mul_comm (D p) p] at h
    rw [mem_peirceSpace]
    linear_combination (norm := module) (-2⁻¹ : ℝ) • h
  · intro hx
    refine ⟨(4 : ℝ) • br x p, DerJ.toSubmodule.smul_mem _ (br_mem_DerJ x p), ?_⟩
    rw [LinearMap.smul_apply]
    have h : br x p p = x * (p * p) - p * (x * p) := rfl
    rw [h, hp, mul_comm x p, mem_peirceSpace.1 hx, mul_smul_comm, mem_peirceSpace.1 hx]
    module

/-! ### The identity -/

/-- **Section 7.1**: `1` is the only element with `tr x = 3` and `⟨x, x⟩ = 3`. -/
theorem one_unique (x : J) : tr x = 3 ∧ ⟪x, x⟫ = 3 ↔ x = 1 := by
  have h1 : ⟪(1 : J), (1 : J)⟫ = 3 := by rw [inner_eq, one_mul, tr_one]
  constructor
  · rintro ⟨h, h2⟩
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left, inner_sub_right,
      inner_sub_right, h2, h1, ← real_inner_comm 1 x, inner_eq x 1, mul_one, h]
    norm_num
  · rintro rfl
    exact ⟨tr_one, h1⟩

/-- **Section 7.2**: the component of `x ∘ y` along `1` is `⅓⟨x,y⟩`. This holds for all `x` and
`y`. -/
theorem mul_component_one (x y : J) : x * y - (⟪x, y⟫ / 3) • (1 : J) ∈ V := by
  rw [mem_V, map_sub, map_smul, tr_one, ← inner_eq, smul_eq_mul]; ring

/-! ### The associator -/

/-- The associator `[X,Y,Z] = (X∘Y)∘Z - X∘(Y∘Z)` of **Section 8.1**. -/
noncomputable def assoc (x y z : J) : J := x * y * z - x * (y * z)

/-- **Section 8.1**: the associator is alternating in the first and the third argument, is zero on
`(X, Y, X∘X)`, commutes with the automorphisms and has traceless values, and its full symmetrization
is zero. -/
theorem associator_facts :
    (∀ x y z, assoc x y z = -assoc z y x) ∧ (∀ x y, assoc x y x = 0) ∧
      (∀ x y, assoc x y (x * x) = 0) ∧
      (∀ (g : F4) x y z, g (assoc x y z) = assoc (g x) (g y) (g z)) ∧
      (∀ x y z, assoc x y z ∈ V) ∧
      ∀ x y z, assoc x y z + assoc y z x + assoc z x y + assoc y x z + assoc x z y +
        assoc z y x = 0 := by
  have h1 : ∀ x y z, assoc x y z = -assoc z y x := fun x y z => by
    rw [assoc, assoc, mul_comm (z * y), mul_comm z y, mul_comm z (y * x), mul_comm y x, neg_sub]
  refine ⟨h1, fun x y => ?_, fun x y => ?_, fun g x y z => ?_, fun x y z => ?_, fun x y z => ?_⟩
  · rw [assoc, mul_comm x (y * x), mul_comm y x, sub_self]
  · rw [assoc, sub_eq_zero]
    exact IsCommJordan.lmul_comm_rmul_rmul x y
  · rw [assoc, assoc, ← F4.map_mul, ← F4.map_mul, ← F4.map_mul, ← F4.map_mul]
    exact map_sub g.1 _ _
  · rw [assoc, mem_V, map_sub, tr_assoc, sub_self]
  · rw [h1 x y z, h1 y z x, h1 z x y]; abel

/-- **Section 8.1**: the Albert algebra is not associative, also on traceless elements. -/
theorem assoc_ne_zero : ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, assoc x y z ≠ 0 := by
  obtain ⟨r1, r2, r3, -⟩ := frame_rules isFrame_E
  have : Nontrivial Oct := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_Oct]; norm_num)
  obtain ⟨a, ha⟩ := exists_ne (0 : Oct)
  have hu : cell 2 a ∈ edge E 2 := by rw [edge_E]; exact ⟨a, rfl⟩
  have h0 : E 0 - E 2 ∈ V := by rw [mem_V, map_sub, tr_E, tr_E, sub_self]
  have h1 : (E 0 - E 2) * cell 2 a = (2⁻¹ : ℝ) • cell 2 a := by
    rw [sub_mul, r3 2 0 (by decide) _ hu, (frame_rules isFrame_E).2.2.2.1 2 _ hu, sub_zero]
  have h2 : (E 0 - E 2) * (E 0 - E 2) = E 0 + E 2 := by
    rw [sub_mul, mul_sub, mul_sub, r1, r1, r2 0 2 (by decide), r2 2 0 (by decide)]; abel
  refine ⟨_, h0, _, h0, cell 2 a, ?_, fun h => ?_⟩
  · rw [mem_V, tr_eq]; simp
  · rw [assoc, h1, h2, mul_smul_comm, h1, add_mul, r3 2 0 (by decide) _ hu,
      (frame_rules isFrame_E).2.2.2.1 2 _ hu] at h
    have h3 : (4⁻¹ : ℝ) • cell 2 a = 0 := by linear_combination (norm := module) h
    have h4 := congrArg (fun x : J => x.en 2) ((smul_eq_zero.1 h3).resolve_left (by norm_num))
    exact ha (by simpa using h4)

end TripleCoincidence
