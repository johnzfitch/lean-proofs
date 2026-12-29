/-
"Softmax Beyond the Simplex", Corollary 7.2 and Proposition 9.3(c), the name `F₄`. The paper calls
`Aut(H₃(𝕆))` the compact simple Lie group `F₄` of dimension 52. Mathlib has no Lie group structure
on a closed group of matrices and no classification, so the name cannot be stated. This file proves
the properties behind it that can be stated: `Aut(H₃(𝕆))` is compact and connected, and its Lie
algebra, the algebra of the derivations of `H₃(𝕆)`, has dimension 52 (`Albert.aut_structure`).

Connectedness. For a simple algebra `J` the proof that `Aut(J)` is transitive on the frames works
inside the connected component `K` of the identity: `K` is compact, so a conjugate `g a` with `g` in
`K` maximizes `⟨g a, b⟩` over `K`, and the exchange automorphisms are of the form `exp(tD)`, which
lie in `K`. So every automorphism is a product of an element of `K` and an automorphism that fixes
a given frame. For `H₃(𝕆)` the stabilizer of a frame is connected
(`Albert.isPathConnected_stabSet_diag`), so it lies in `K`.

The dimension 52 is the dimension of the derivation algebra of the model of `H₃(𝕆)` in the library
`EiconalAlgebra` (`EiconalAlgebra.four_rows_occur`), carried over by the isomorphism of the two
models.
-/
import GibbsChart.Curvature
import GibbsChart.Representation
import GibbsChart.TrialityConnected

namespace GibbsChart

open scoped InnerProductSpace
open Finset Module Albert

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The connected component of the identity in `Aut(J)` -/

section Component

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] [TraceForm J] {ι : Type*} [Fintype ι]

variable (J) in
/-- The connected component of the identity in `Aut(J)`, as a set of operators on `J`. -/
def autComp : Set (J →L[ℝ] J) := connectedComponentIn (Set.range (JAut.clm (J := J))) 1

omit [TraceForm J] in
lemma JAut.clm_mul (g h : JAut J) : (g * h).clm = g.clm * h.clm :=
  ContinuousLinearMap.ext fun _ => rfl

omit [TraceForm J] in
lemma one_mem_autComp : (1 : J →L[ℝ] J) ∈ autComp J :=
  mem_connectedComponentIn ⟨1, JAut.clm_one⟩

omit [TraceForm J] in
/-- A preconnected set of automorphisms that contains the identity lies in the component. -/
lemma subset_autComp {S : Set (J →L[ℝ] J)} (hS : IsPreconnected S) (h1 : (1 : J →L[ℝ] J) ∈ S)
    (hG : S ⊆ Set.range (JAut.clm (J := J))) : S ⊆ autComp J :=
  hS.subset_connectedComponentIn h1 hG

omit [TraceForm J] in
lemma mul_mem_autComp {A B : J →L[ℝ] J} (hA : A ∈ autComp J) (hB : B ∈ autComp J) :
    A * B ∈ autComp J := by
  have hK : IsPreconnected (autComp J) := isPreconnected_connectedComponentIn
  refine subset_autComp
    (S := (fun p : (J →L[ℝ] J) × (J →L[ℝ] J) => p.1 * p.2) '' (autComp J ×ˢ autComp J))
    ((hK.prod hK).image _ (continuous_fst.mul continuous_snd).continuousOn)
    ⟨(1, 1), ⟨one_mem_autComp, one_mem_autComp⟩, one_mul 1⟩ ?_ ⟨(A, B), ⟨hA, hB⟩, rfl⟩
  rintro _ ⟨⟨A, B⟩, ⟨hA, hB⟩, rfl⟩
  obtain ⟨g, rfl⟩ := connectedComponentIn_subset _ _ hA
  obtain ⟨h, rfl⟩ := connectedComponentIn_subset _ _ hB
  exact ⟨g * h, JAut.clm_mul g h⟩

lemma isCompact_autComp : IsCompact (autComp J) := by
  have hG := isCompact_range_clm (J := J)
  refine hG.of_isClosed_subset (closure_subset_iff_isClosed.1 ?_) (connectedComponentIn_subset _ _)
  exact subset_autComp isPreconnected_connectedComponentIn.closure (subset_closure one_mem_autComp)
    (closure_minimal (connectedComponentIn_subset _ _) hG.isClosed)

omit [TraceForm J] in
/-- The one-parameter group of a derivation lies in the component of the identity. -/
lemma expGroup_mem_autComp {D : J →ₗ[ℝ] J} (hD : D ∈ Der J) (t : ℝ) :
    (expGroup hD t).clm ∈ autComp J := by
  have : CompleteSpace J := FiniteDimensional.complete ℝ J
  have hc : Continuous fun s : ℝ => (expGroup hD s).clm := by
    have h1 : (fun s : ℝ => (expGroup hD s).clm) = fun s : ℝ => NormedSpace.exp (s • clm D) := by
      funext s
      ext x
      change opExp (s • D) x = _
      rw [opExp_apply]
      congr 2
    rw [h1]
    exact continuous_iff_continuousAt.2 fun s => (hasDerivAt_exp_smul_const (clm D) s).continuousAt
  refine subset_autComp (isPreconnected_range hc) ⟨0, ContinuousLinearMap.ext fun x => ?_⟩
    (Set.range_subset_iff.2 fun s => ⟨_, rfl⟩) ⟨t, rfl⟩
  rw [JAut.clm_apply, expGroup_apply, zero_smul, opExp_zero]
  rfl

/-- For all `a`, `b` some conjugate of `a` under the component of the identity operator-commutes
with `b`. -/
lemma exists_autComp_commute (a b : J) :
    ∃ g : JAut J, g.clm ∈ autComp J ∧ Commute (L (g.1 a)) (L b) := by
  have hc : Continuous fun A : J →L[ℝ] J => ⟪A a, b⟫_ℝ :=
    ((ContinuousLinearMap.apply ℝ J a).continuous).inner continuous_const
  obtain ⟨_, hA, hmax⟩ := (isCompact_autComp (J := J)).exists_isMaxOn ⟨1, one_mem_autComp⟩
    hc.continuousOn
  obtain ⟨g, rfl⟩ := connectedComponentIn_subset _ _ hA
  refine ⟨g, hA, LinearMap.ext fun x => ext_inner_left ℝ fun y => ?_⟩
  have hD : brL x y ∈ Der J := brL_mem_Der x y
  have h1 : HasDerivAt (fun t : ℝ => ⟪opExp (t • brL x y) (g.1 a), b⟫_ℝ)
      ⟪brL x y (g.1 a), b⟫_ℝ 0 := by
    have := (hasDerivAt_opExp_zero (brL x y) (g.1 a)).inner ℝ (hasDerivAt_const (0 : ℝ) b)
    simpa using this
  have h2 : IsLocalMax (fun t : ℝ => ⟪opExp (t • brL x y) (g.1 a), b⟫_ℝ) 0 :=
    Filter.Eventually.of_forall fun t => by
      have := hmax (mul_mem_autComp (expGroup_mem_autComp hD t) hA)
      simpa using this
  have h3 := h2.hasDerivAt_eq_zero h1
  have e1 : ⟪x ∘ⱼ (y ∘ⱼ g.1 a), b⟫_ℝ = ⟪y, g.1 a ∘ⱼ (b ∘ⱼ x)⟫_ℝ := by
    rw [inner_L, jcomm y, inner_L, jcomm x b]
  have e2 : ⟪y ∘ⱼ (x ∘ⱼ g.1 a), b⟫_ℝ = ⟪y, b ∘ⱼ (g.1 a ∘ⱼ x)⟫_ℝ := by
    rw [jcomm y, inner_L, jcomm _ b, jcomm x]
  rw [brL_apply, inner_sub_left, e1, e2] at h3
  simp only [Module.End.mul_apply]
  linarith

/-- Any two frames are conjugate under the component of the identity up to the order of their
members. -/
lemma exists_autComp_reindex (F G : Frame J ι) :
    ∃ (g : JAut J) (s : Equiv.Perm ι), g.clm ∈ autComp J ∧ G = (F.map g).reindex s := by
  classical
  let a : ι → ℝ := fun i => (Fintype.equivFin ι i : ℝ)
  have ha : Function.Injective a := fun i j h => by
    have h1 : ((Fintype.equivFin ι i : ℕ) : ℝ) = (Fintype.equivFin ι j : ℕ) := h
    exact (Fintype.equivFin ι).injective (Fin.ext (by exact_mod_cast h1))
  obtain ⟨g, hgK, hg⟩ := exists_autComp_commute (F.diag a) (G.diag a)
  rw [← F.map_diag] at hg
  obtain ⟨β, hβ⟩ := (F.map g).diag_of_commute ha hg
  obtain ⟨s, -, hs⟩ := frame_unique ha hβ
  exact ⟨g, s, hgK, hs⟩

/-- The component of the identity realizes the permutation `s` of the frame. -/
def Frame.RealizesComp (F : Frame J ι) (s : Equiv.Perm ι) : Prop :=
  ∃ g : JAut J, g.clm ∈ autComp J ∧ ∀ i, g.1 (F.c i) = F.c (s i)

omit [TraceForm J] in
lemma Frame.RealizesComp.mul {F : Frame J ι} {s t : Equiv.Perm ι} (hs : F.RealizesComp s)
    (ht : F.RealizesComp t) : F.RealizesComp (s * t) := by
  obtain ⟨g, hgK, hg⟩ := hs
  obtain ⟨h, hhK, hh⟩ := ht
  exact ⟨g * h, by rw [JAut.clm_mul]; exact mul_mem_autComp hgK hhK,
    fun i => by rw [JAut.coe_mul_apply, hh, hg]; rfl⟩

omit [TraceForm J] in
lemma Frame.realizesComp_one (F : Frame J ι) : F.RealizesComp 1 :=
  ⟨1, by rw [JAut.clm_one]; exact one_mem_autComp, fun _ => rfl⟩

lemma Frame.Linked.realizesComp [DecidableEq ι] {F : Frame J ι} {i j : ι} (h : F.Linked i j) :
    F.RealizesComp (Equiv.swap i j) := by
  obtain ⟨z, hz, hn⟩ := F.exists_blk_norm h.2
  exact ⟨_, expGroup_mem_autComp _ _, exchange_swap F h.1 hz hn⟩

/-- If the graph of a frame is connected, the component of the identity realizes every permutation
of the frame. -/
theorem Frame.Connected.realizesComp {F : Frame J ι} (h : F.Connected) (s : Equiv.Perm ι) :
    F.RealizesComp s := by
  classical
  have h1 : ∀ i j, F.RealizesComp (Equiv.swap i j) := fun i j => by
    induction h i j with
    | refl => rw [Equiv.swap_self]; exact F.realizesComp_one
    | @tail k l _ hkl ih =>
      rcases eq_or_ne i l with rfl | hil
      · rw [Equiv.swap_self]; exact F.realizesComp_one
      · rcases eq_or_ne i k with rfl | hik
        · exact hkl.realizesComp
        · have h2 := (ih.mul hkl.realizesComp).mul ih
          have h3 : Equiv.swap i k * Equiv.swap k l * Equiv.swap i k = Equiv.swap i l := by
            rw [Equiv.swap_comm i k, Equiv.swap_comm k l,
              Equiv.swap_mul_swap_mul_swap hkl.1.symm (Ne.symm hil)]
          rwa [h3] at h2
  have h2 : s ∈ Submonoid.closure {σ : Equiv.Perm ι | σ.IsSwap} := by
    rw [Equiv.Perm.mclosure_isSwap]; trivial
  induction h2 using Submonoid.closure_induction with
  | mem x hx => obtain ⟨i, j, -, rfl⟩ := hx; exact h1 i j
  | one => exact F.realizesComp_one
  | mul x y _ _ hx hy => exact hx.mul hy

/-- If `J` is simple and the stabilizer of one frame is connected, then `Aut(J)` is connected. -/
theorem IsSimple.isConnected_aut (h : IsSimple J) (F : Frame J ι)
    (hF : IsPreconnected F.stabSet) : IsConnected (Set.range (JAut.clm (J := J))) := by
  have hsub : F.stabSet ⊆ autComp J := subset_autComp hF F.one_mem_stabSet (by
    rintro A ⟨g, -, hA⟩
    exact ⟨g, ContinuousLinearMap.ext fun x => (hA x).symm⟩)
  have key : Set.range (JAut.clm (J := J)) ⊆ autComp J := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨g₁, s, h1, hs⟩ := exists_autComp_reindex F (F.map g)
    obtain ⟨g₂, h2, hg₂⟩ := (h.connected (F.map g₁)).realizesComp s
    have h3 : (g₂ * g₁)⁻¹ * g ∈ F.stab := fun i => by
      have h4 : g.1 (F.c i) = (g₂ * g₁).1 (F.c i) := by
        have h5 := congrArg (fun H => Frame.c H i) hs
        simp only [Frame.map_c, Frame.reindex_c] at h5
        rw [h5, JAut.coe_mul_apply]
        exact (hg₂ i).symm
      rw [JAut.coe_mul_apply, h4, JAut.coe_inv_apply]
    have h5 : g.clm = g₂.clm * g₁.clm * ((g₂ * g₁)⁻¹ * g).clm := by
      rw [← JAut.clm_mul, ← JAut.clm_mul, mul_inv_cancel_left]
    rw [h5]
    exact mul_mem_autComp (mul_mem_autComp h2 h1) (hsub ⟨_, h3, fun _ => rfl⟩)
  have h6 : Set.range (JAut.clm (J := J)) = autComp J :=
    Set.Subset.antisymm key (connectedComponentIn_subset _ _)
  exact ⟨⟨1, 1, JAut.clm_one⟩, h6 ▸ isPreconnected_connectedComponentIn⟩

end Component

/-! ### The group `Aut(H₃(𝕆))` -/

/-- **Corollary 7.2**, the dimension 52: the algebra of the derivations of `H₃(𝕆)`, which is the
Lie algebra of `Aut(H₃(𝕆))` by `coneLie_structure`, has dimension 52. -/
theorem Albert.finrank_Der : finrank ℝ (Der Albert) = 52 := by
  have h : finrank ℝ (EiconalAlgebra.Der ℝ (EiconalAlgebra.albertModel ℝ).J) = 52 :=
    (EiconalAlgebra.four_rows_occur ℝ).2.2.2.2.2
  let e : (EiconalAlgebra.albertModel ℝ).J ≃ₗ[ℝ] Albert := φ.toLinearEquiv
  have he : ∀ z w, e (z * w) = e z ∘ⱼ e w := fun z w => φ_mul z w
  have h1 : Der Albert = (EiconalAlgebra.Der ℝ (EiconalAlgebra.albertModel ℝ).J).toSubmodule.map
      (e.conj : Module.End ℝ _ →ₗ[ℝ] Module.End ℝ Albert) := by
    ext D
    rw [Submodule.mem_map]
    constructor
    · intro hD
      refine ⟨e.symm.conj D, fun z w => e.injective ?_, LinearMap.ext fun x => ?_⟩
      · rw [map_add, he, he]
        simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
          LinearEquiv.apply_symm_apply, he, mem_Der.1 hD]
      · simp only [LinearEquiv.coe_coe, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
          LinearEquiv.apply_symm_apply]
    · rintro ⟨D₀, hD₀, rfl⟩ x y
      obtain ⟨z, rfl⟩ := e.surjective x
      obtain ⟨w, rfl⟩ := e.surjective y
      have h2 : D₀ (z * w) = D₀ z * w + z * D₀ w := hD₀ z w
      simp only [LinearEquiv.coe_coe, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
        ← he, h2, map_add]
  have h2 := LinearEquiv.finrank_map_eq e.conj
    (EiconalAlgebra.Der ℝ (EiconalAlgebra.albertModel ℝ).J).toSubmodule
  have h3 : finrank ℝ (EiconalAlgebra.Der ℝ (EiconalAlgebra.albertModel ℝ).J).toSubmodule = 52 := h
  rw [h1]
  exact h2.trans h3

/-- **Corollary 7.2**, connectedness: the group `Aut(H₃(𝕆))` is connected. -/
theorem Albert.isConnected_aut : IsConnected (Set.range (JAut.clm (J := Albert))) :=
  isSimple.isConnected_aut diagFrame isPathConnected_stabSet_diag.isConnected.isPreconnected

/-- **Corollary 7.2**, the clause on `F₄`. The group `Aut(H₃(𝕆))` is compact and connected, its
Lie algebra is the algebra of the derivations of `H₃(𝕆)`, which has dimension 52, and it acts
transitively on the frames. -/
theorem Albert.aut_structure :
    IsCompact (Set.range (JAut.clm (J := Albert))) ∧
      IsConnected (Set.range (JAut.clm (J := Albert))) ∧
      (∀ X : Albert →ₗ[ℝ] Albert, X ∈ Der Albert ↔ ∀ t : ℝ, expE (t • X) ∈ autGroup Albert) ∧
      finrank ℝ (Der Albert) = 52 ∧ FrameTransitive Albert :=
  ⟨isCompact_range_clm, isConnected_aut, coneLie_structure.2.2.2.2.1, finrank_Der,
    isSimple.frameTransitive⟩

end GibbsChart
