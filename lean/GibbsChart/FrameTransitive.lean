/-
"Softmax Beyond the Simplex", Section 2: simple algebras and frame-transitive carriers
(Definition 2.2).

The paper quotes the following facts; they are proved here.
* `exists_aut_reindex`: in every Euclidean Jordan algebra any two frames are conjugate under
  `Aut(J)` up to the order of their members. Proof: `Aut(J)` is compact. Let `a`, `b` be diagonal in
  the two frames, with distinct eigenvalues, and let `g` maximize `⟨g a, b⟩`. The derivative along
  `exp(t [L_x, L_y]) g` vanishes, which says that `L_{ga}` and `L_b` commute, and therefore `b` is
  diagonal in the frame of `g a`.
* `IsSimple.frameTransitive`: simple algebras are frame-transitive, and all their off-diagonal
  Peirce blocks have the same dimension, which is positive if the rank is at least 2. Proof: the
  graph on a frame with an edge `ij` for `J_ij ≠ 0` is connected, and for every edge the exchange of
  Lemma 9.20 realizes the transposition `(i j)`.
* `frameTransitive_iff`: the frame-transitive algebras are the simple ones and those without
  off-diagonal blocks, which are the algebras `ℝ^r`.
-/
import GibbsChart.Exchange
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.GroupTheory.Perm.Closure

namespace GibbsChart

open scoped InnerProductSpace
open Finset

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] {ι : Type*} [Fintype ι]

/-! ### Compactness of `Aut(J)` -/

/-- The map of an automorphism as a continuous linear map. -/
noncomputable def JAut.clm (g : JAut J) : J →L[ℝ] J := GibbsChart.clm g.1.toLinearMap

@[simp] lemma JAut.clm_apply (g : JAut J) (x : J) : g.clm x = g.1 x := rfl

variable [TraceForm J]

lemma JAut.range_clm : Set.range (JAut.clm (J := J)) =
    {A : J →L[ℝ] J | (∀ x y, A (x ∘ⱼ y) = A x ∘ⱼ A y) ∧ ∀ x y, ⟪A x, A y⟫_ℝ = ⟪x, y⟫_ℝ} := by
  ext A
  constructor
  · rintro ⟨g, rfl⟩; exact ⟨g.map_mul, g.inner_map_map⟩
  · rintro ⟨h1, h2⟩
    have hinj : Function.Injective A.toLinearMap := (injective_iff_map_eq_zero _).2 fun x hx => by
      have h3 := h2 x x
      rw [show A x = 0 from hx, inner_zero_left] at h3
      exact inner_self_eq_zero.1 h3.symm
    exact ⟨⟨LinearEquiv.ofInjectiveEndo A.toLinearMap hinj, h1⟩, rfl⟩

/-- `Aut(J)` is compact. -/
theorem isCompact_range_clm : IsCompact (Set.range (JAut.clm (J := J))) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [JAut.range_clm]
    have h : ∀ x : J, Continuous fun A : J →L[ℝ] J => A x := fun x =>
      (ContinuousLinearMap.apply ℝ J x).continuous
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun y => ?_)
      (isClosed_iInter fun x => isClosed_iInter fun y => ?_)
    · exact isClosed_eq (h _) (continuous_jmul.comp ((h x).prodMk (h y)))
    · exact isClosed_eq ((h x).inner (h y)) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : J →L[ℝ] J)) (r := 1)).subset ?_
    rintro _ ⟨g, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul, JAut.clm_apply, g.norm_map]

/-- A continuous function on `Aut(J)` has a maximum. -/
lemma JAut.exists_max {f : (J →L[ℝ] J) → ℝ} (hf : Continuous f) :
    ∃ g : JAut J, ∀ h : JAut J, f h.clm ≤ f g.clm := by
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := (isCompact_range_clm (J := J)).exists_isMaxOn ⟨_, ⟨1, rfl⟩⟩
    hf.continuousOn
  exact ⟨g, fun h => hg ⟨h, rfl⟩⟩

/-! ### Any two frames are conjugate up to order -/

/-- For all `a`, `b` some conjugate of `a` operator-commutes with `b`. -/
theorem exists_aut_commute (a b : J) : ∃ g : JAut J, Commute (L (g.1 a)) (L b) := by
  have hc : Continuous fun A : J →L[ℝ] J => ⟪A a, b⟫_ℝ :=
    ((ContinuousLinearMap.apply ℝ J a).continuous).inner continuous_const
  obtain ⟨g, hg⟩ := JAut.exists_max hc
  refine ⟨g, LinearMap.ext fun x => ext_inner_left ℝ fun y => ?_⟩
  have hD : brL x y ∈ Der J := brL_mem_Der x y
  have h1 : HasDerivAt (fun t : ℝ => ⟪opExp (t • brL x y) (g.1 a), b⟫_ℝ)
      ⟪brL x y (g.1 a), b⟫_ℝ 0 := by
    have := (hasDerivAt_opExp_zero (brL x y) (g.1 a)).inner ℝ (hasDerivAt_const (0 : ℝ) b)
    simpa using this
  have h2 : IsLocalMax (fun t : ℝ => ⟪opExp (t • brL x y) (g.1 a), b⟫_ℝ) 0 :=
    Filter.Eventually.of_forall fun t => by
      have := hg (expGroup hD t * g)
      simpa using this
  have h3 := h2.hasDerivAt_eq_zero h1
  have e1 : ⟪x ∘ⱼ (y ∘ⱼ g.1 a), b⟫_ℝ = ⟪y, g.1 a ∘ⱼ (b ∘ⱼ x)⟫_ℝ := by
    rw [inner_L, jcomm y, inner_L, jcomm x b]
  have e2 : ⟪y ∘ⱼ (x ∘ⱼ g.1 a), b⟫_ℝ = ⟪y, b ∘ⱼ (g.1 a ∘ⱼ x)⟫_ℝ := by
    rw [jcomm y, inner_L, jcomm _ b, jcomm x]
  rw [brL_apply, inner_sub_left, e1, e2] at h3
  simp only [Module.End.mul_apply]
  linarith

/-- If `F.diag a` has distinct eigenvalues and `L_b` commutes with its multiplication operator, then
`b` is diagonal in the frame `F`. -/
lemma Frame.diag_of_commute (F : Frame J ι) {a : ι → ℝ} (ha : Function.Injective a) {b : J}
    (h : Commute (L (F.diag a)) (L b)) : ∃ β : ι → ℝ, b = F.diag β := by
  classical
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  refine ⟨fun i => ⟪b, F.c i⟫_ℝ, ?_⟩
  conv_lhs => rw [F.decomp b]
  rw [sum_eq_zero (s := univ (α := Pair ι)) fun p _ => ?_, add_zero]; · rfl
  set i := p.1.1
  set j := p.1.2
  have hij : i ≠ j := p.ne
  -- `b ∘ c_i` is an eigenvector of `L_{diag a}` for `a i`
  have h1 : F.diag a ∘ⱼ (b ∘ⱼ F.c i) = a i • (b ∘ⱼ F.c i) := by
    have := LinearMap.congr_fun h.eq (F.c i)
    simp only [Module.End.mul_apply] at this
    rw [this, F.diag_mul_c, map_smul]
  -- the `ij` component of `b ∘ c_i`
  have h2 : F.proj i j (b ∘ⱼ F.c i) = (1 / 2 : ℝ) • F.proj i j b := by
    rw [jcomm b, ← (Frame.mem_blk.1 (F.proj_mem hij b)).1, F.proj_apply, F.proj_apply, map_smul,
      F.c_comm j i b]
  have hcomm : ∀ v, F.proj i j (F.diag a ∘ⱼ v) = F.diag a ∘ⱼ F.proj i j v := fun v => by
    have hL : ∀ k v, F.c k ∘ⱼ (F.diag a ∘ⱼ v) = F.diag a ∘ⱼ (F.c k ∘ⱼ v) := fun k v => by
      simp only [Frame.diag, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      exact sum_congr rfl fun l _ => by rw [F.c_comm]
    rw [F.proj_apply, F.proj_apply, hL, hL, map_smul]
  have h3 := congrArg (F.proj i j) h1
  rw [hcomm, map_smul, h2, map_smul, F.diag_mul_blk hij a (F.proj_mem hij b)] at h3
  have h4 : ((a j - a i) / 4) • F.proj i j b = 0 := by linear_combination (norm := module) h3
  refine (smul_eq_zero.1 h4).resolve_left fun h5 => hij (ha ?_)
  linarith

/-- In every Euclidean Jordan algebra, any two frames are conjugate under `Aut(J)` up to the order
of their members. -/
theorem exists_aut_reindex (F G : Frame J ι) :
    ∃ (g : JAut J) (s : Equiv.Perm ι), G = (F.map g).reindex s := by
  classical
  let a : ι → ℝ := fun i => (Fintype.equivFin ι i : ℝ)
  have ha : Function.Injective a := fun i j h => by
    have h1 : ((Fintype.equivFin ι i : ℕ) : ℝ) = (Fintype.equivFin ι j : ℕ) := h
    exact (Fintype.equivFin ι).injective (Fin.ext (by exact_mod_cast h1))
  obtain ⟨g, hg⟩ := exists_aut_commute (F.diag a) (G.diag a)
  rw [← F.map_diag] at hg
  obtain ⟨β, hβ⟩ := (F.map g).diag_of_commute ha hg
  obtain ⟨s, -, hs⟩ := frame_unique ha hβ
  exact ⟨g, s, hs⟩

/-! ### Definition 2.2 and simple algebras -/

variable (J) in
/-- Definition 2.2: `Aut(J)` acts transitively on the ordered frames. -/
def FrameTransitive : Prop :=
  ∀ F G : Frame J (Fin (rank J)), ∃ g : JAut J, F.map g = G

omit [FiniteDimensional ℝ J] [TraceForm J] in
variable (J) in
/-- An algebra is simple if it is nonzero and has no ideals other than `0` and itself. -/
def IsSimple : Prop :=
  Nontrivial J ∧ ∀ I : Submodule ℝ J, (∀ x : J, ∀ y ∈ I, x ∘ⱼ y ∈ I) → I = ⊥ ∨ I = ⊤

/-- The frame-transitivity for frames with an arbitrary index type. -/
lemma FrameTransitive.exists_map (h : FrameTransitive J) (F G : Frame J ι) :
    ∃ g : JAut J, F.map g = G := by
  let u : Fin (rank J) ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_eq_rank F])
  obtain ⟨g, hg⟩ := h (F.reindex u) (G.reindex u)
  refine ⟨g, Frame.ext fun i => ?_⟩
  have := congrArg (fun H => Frame.c H (u.symm i)) hg
  simpa using this

/-- Two members of a frame are linked if the block between them is not zero. -/
def Frame.Linked (F : Frame J ι) (i j : ι) : Prop := i ≠ j ∧ F.blk i j ≠ ⊥

/-- The graph of nonzero blocks of a frame is connected. -/
def Frame.Connected (F : Frame J ι) : Prop := ∀ i j, Relation.ReflTransGen F.Linked i j

/-- An algebra in which `Aut(J)` realizes the permutations of a frame. -/
def Frame.Realizes (F : Frame J ι) (s : Equiv.Perm ι) : Prop :=
  ∃ g : JAut J, ∀ i, g.1 (F.c i) = F.c (s i)

omit [FiniteDimensional ℝ J] [TraceForm J] in
lemma Frame.Realizes.mul {F : Frame J ι} {s t : Equiv.Perm ι} (hs : F.Realizes s)
    (ht : F.Realizes t) : F.Realizes (s * t) := by
  obtain ⟨g, hg⟩ := hs
  obtain ⟨h, hh⟩ := ht
  exact ⟨g * h, fun i => by rw [JAut.coe_mul_apply, hh, hg]; rfl⟩

lemma Frame.Linked.realizes [DecidableEq ι] {F : Frame J ι} {i j : ι} (h : F.Linked i j) :
    F.Realizes (Equiv.swap i j) := by
  obtain ⟨z, hz, hn⟩ := F.exists_blk_norm h.2
  exact ⟨_, exchange_swap F h.1 hz hn⟩

/-- If the graph of a frame is connected, every permutation of the frame is induced by an
automorphism. -/
theorem Frame.Connected.realizes {F : Frame J ι} (h : F.Connected) (s : Equiv.Perm ι) :
    F.Realizes s := by
  classical
  have h1 : ∀ i j, F.Realizes (Equiv.swap i j) := fun i j => by
    induction h i j with
    | refl => rw [Equiv.swap_self]; exact ⟨1, fun k => rfl⟩
    | @tail k l _ hkl ih =>
      rcases eq_or_ne i l with rfl | hil
      · rw [Equiv.swap_self]; exact ⟨1, fun k => rfl⟩
      · rcases eq_or_ne i k with rfl | hik
        · exact hkl.realizes
        · have h2 := (ih.mul hkl.realizes).mul ih
          have h3 : Equiv.swap i k * Equiv.swap k l * Equiv.swap i k = Equiv.swap i l := by
            rw [Equiv.swap_comm i k, Equiv.swap_comm k l,
              Equiv.swap_mul_swap_mul_swap hkl.1.symm (Ne.symm hil)]
          rwa [h3] at h2
  have h2 : s ∈ Submonoid.closure {σ : Equiv.Perm ι | σ.IsSwap} := by
    rw [Equiv.Perm.mclosure_isSwap]; trivial
  induction h2 using Submonoid.closure_induction with
  | mem x hx => obtain ⟨i, j, -, rfl⟩ := hx; exact h1 i j
  | one => exact ⟨1, fun k => rfl⟩
  | mul x y _ _ hx hy => exact hx.mul hy

omit [FiniteDimensional ℝ J] [TraceForm J] in
lemma Frame.blk_reindex {κ : Type*} [Fintype κ] (F : Frame J ι) (s : κ ≃ ι) (i j : κ) :
    (F.reindex s).blk i j = F.blk (s i) (s j) := rfl

omit [FiniteDimensional ℝ J] [TraceForm J] in
/-- An automorphism maps the blocks of a frame isomorphically onto the blocks of its image. -/
noncomputable def Frame.blkMap (F : Frame J ι) (g : JAut J) (i j : ι) :
    F.blk i j ≃ₗ[ℝ] (F.map g).blk i j :=
  LinearEquiv.ofSubmodules g.1 _ _ (by
    ext v
    rw [Submodule.mem_map_equiv]
    conv_rhs => rw [← g.1.apply_symm_apply v]
    exact (F.map_blk g).symm)

omit [FiniteDimensional ℝ J] [TraceForm J] in
lemma Frame.Realizes.blkEquiv {F : Frame J ι} {s : Equiv.Perm ι} (h : F.Realizes s) (i j : ι) :
    Nonempty (F.blk i j ≃ₗ[ℝ] F.blk (s i) (s j)) := by
  obtain ⟨g, hg⟩ := h
  have h1 : F.map g = F.reindex s := Frame.ext hg
  exact ⟨(F.blkMap g i j).trans (LinearEquiv.ofEq _ _ (by rw [h1]; rfl))⟩

omit [FiniteDimensional ℝ J] [TraceForm J] in
/-- If every permutation of the frame is induced by an automorphism, all blocks have the same
dimension. -/
theorem Frame.finrank_blk_eq {F : Frame J ι} (h : ∀ s : Equiv.Perm ι, F.Realizes s)
    {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) :
    Module.finrank ℝ (F.blk i j) = Module.finrank ℝ (F.blk k l) := by
  classical
  -- a permutation with `i ↦ k`, `j ↦ l`
  let s : Equiv.Perm ι := Equiv.swap (Equiv.swap i k j) l * Equiv.swap i k
  have h1 : s i = k := by
    simp only [s, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne (fun h => hij ?_) hkl
    exact (Equiv.swap i k).injective ((Equiv.swap_apply_left i k).trans h)
  have h2 : s j = l := by simp [s]
  obtain ⟨u⟩ := (h s).blkEquiv i j
  rw [h1, h2] at u
  exact u.finrank_eq

/-! ### Ideals and the graph of a frame -/

omit [TraceForm J] in
/-- The sum of the members of a frame over a union of components is a central idempotent, and the
corresponding ideal is `V₁`. -/
lemma Frame.ideal_of_closed (F : Frame J ι) (S : ι → Prop) [DecidablePred S]
    (hS : ∀ i j, F.Linked i j → (S i ↔ S j)) (x y : J)
    (hy : y ∈ V 1 (F.diag fun i => if S i then 1 else 0)) :
    x ∘ⱼ y ∈ V 1 (F.diag fun i => if S i then 1 else 0) := by
  set a : ι → ℝ := fun i => if S i then 1 else 0 with ha
  have hI : IsIdem (F.diag a) := by
    rw [IsIdem, F.diag_mul]; congr 1; funext i; simp only [Pi.mul_apply, ha]; split_ifs <;> simp
  have h1 : L (F.diag a) ∘ₗ L (F.diag a) = L (F.diag a) := by
    refine F.linearMap_ext (fun i => ?_) fun i j hij v hv => ?_
    · rw [LinearMap.comp_apply, F.diag_mul_c, map_smul, F.diag_mul_c, smul_smul]
      simp only [ha]; split_ifs <;> simp
    · rcases eq_or_ne v 0 with rfl | hv0
      · simp
      have h2 : F.Linked i j := ⟨hij, fun h => hv0 (by rw [h] at hv; simpa using hv)⟩
      rw [LinearMap.comp_apply, F.diag_mul_blk hij a hv, map_smul, F.diag_mul_blk hij a hv,
        smul_smul]
      have h3 : a i = a j := by simp only [ha, hS i j h2]
      rw [h3]; congr 1
      simp only [ha]; split_ifs <;> norm_num
  have h2 : F.diag a ∘ⱼ x ∈ V 1 (F.diag a) := mem_V_one.2 (LinearMap.congr_fun h1 x)
  have h3 : x - F.diag a ∘ⱼ x ∈ V 0 (F.diag a) := by
    rw [mem_V_zero, map_sub]
    exact sub_eq_zero.2 (LinearMap.congr_fun h1 x).symm
  have h4 : x ∘ⱼ y = (F.diag a ∘ⱼ x) ∘ⱼ y := by
    have h5 : y ∘ⱼ (x - F.diag a ∘ⱼ x) = 0 := hI.one_mul_zero hy h3
    rw [jcomm, map_sub, LinearMap.sub_apply] at h5
    exact sub_eq_zero.1 h5
  rw [h4]
  exact hI.mul_mem (.inl h2) hy

omit [TraceForm J] in
/-- In a simple algebra the graph of every frame is connected. -/
theorem IsSimple.connected (h : IsSimple J) (F : Frame J ι) : F.Connected := by
  classical
  intro i j
  set S : ι → Prop := fun k => Relation.ReflTransGen F.Linked i k with hS
  have hsymm : ∀ k l, F.Linked k l → F.Linked l k := fun k l h =>
    ⟨h.1.symm, by rw [F.blk_comm]; exact h.2⟩
  have hcl : ∀ k l, F.Linked k l → (S k ↔ S l) := fun k l hkl =>
    ⟨fun h => h.tail hkl, fun h => h.tail (hsymm k l hkl)⟩
  rcases h.2 (V 1 (F.diag fun i => if S i then 1 else 0)) (F.ideal_of_closed S hcl) with h1 | h1
  · exfalso
    have h2 : F.c i ∈ V 1 (F.diag fun i => if S i then 1 else 0) := by
      rw [mem_V_one, F.diag_mul_c, ite_eq_left (show S i from .refl), one_smul]
    rw [h1, Submodule.mem_bot] at h2
    exact (F.prim i).ne_zero h2
  · have h2 : F.c j ∈ V 1 (F.diag fun i => if S i then 1 else 0) := by rw [h1]; trivial
    rw [mem_V_one, F.diag_mul_c] at h2
    by_contra h3
    rw [ite_eq_right (show ¬ S j from h3), zero_smul] at h2
    exact (F.prim j).ne_zero h2.symm

/-- Simple algebras are frame-transitive. -/
theorem IsSimple.frameTransitive (h : IsSimple J) : FrameTransitive J := by
  intro F G
  obtain ⟨g, s, hs⟩ := exists_aut_reindex F G
  obtain ⟨g', hg'⟩ := (h.connected (F.map g)).realizes s
  refine ⟨g' * g, Frame.ext fun i => ?_⟩
  rw [hs, Frame.reindex_c, ← hg' i]; rfl

/-- In a simple algebra all off-diagonal blocks of a frame have the same dimension `d`, the Peirce
multiplicity, and `d > 0` if there is a block. -/
theorem IsSimple.finrank_blk (h : IsSimple J) (F : Frame J ι) {i j k l : ι} (hij : i ≠ j)
    (hkl : k ≠ l) : Module.finrank ℝ (F.blk i j) = Module.finrank ℝ (F.blk k l) ∧
      0 < Module.finrank ℝ (F.blk i j) := by
  have h1 := fun {i j k l : ι} => F.finrank_blk_eq (h.connected F).realizes (i := i) (j := j)
    (k := k) (l := l)
  refine ⟨h1 hij hkl, ?_⟩
  obtain h2 | ⟨m, h2, -⟩ := Relation.ReflTransGen.cases_head (h.connected F i j)
  · exact absurd h2 hij
  · rw [h1 hij h2.1]
    exact Submodule.one_le_finrank_iff.2 h2.2

/-- If the graph of some frame is connected, the algebra is simple. -/
theorem isSimple_of_connected [Nontrivial J] (F : Frame J ι) (h : F.Connected) : IsSimple J := by
  refine ⟨inferInstance, fun I hI => ?_⟩
  by_cases h0 : I = ⊥
  · exact .inl h0
  refine .inr ?_
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨G₀, a, ha⟩ := exists_frame_rank x
  let u : ι ≃ Fin (rank J) := Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_eq_rank F])
  obtain ⟨g, s, hs⟩ := exists_aut_reindex F (G₀.reindex u)
  -- the graph of `G = G₀.reindex u` is connected as well
  set G := G₀.reindex u with hG
  have hlink : ∀ i j, F.Linked i j → G.Linked (s.symm i) (s.symm j) := fun i j hij => by
    refine ⟨fun h' => hij.1 (s.symm.injective h'), fun h' => hij.2 ?_⟩
    rw [hs, Frame.blk_reindex, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
    rw [eq_bot_iff]
    intro v hv
    have h1 := (F.map_blk g).2 hv
    rw [h', Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at h1
    rw [h1]; exact Submodule.zero_mem _
  have hconn : ∀ i j, Relation.ReflTransGen G.Linked i j := fun i j => by
    have : Relation.ReflTransGen G.Linked (s.symm (s i)) (s.symm (s j)) :=
      Relation.ReflTransGen.lift s.symm hlink _ _ (h (s i) (s j))
    simpa using this
  -- some member of `G` lies in `I`
  have hxG : x = G.diag (a ∘ u) := by
    rw [ha, hG]; simp only [Frame.diag, Frame.reindex_c, Function.comp]
    exact (Equiv.sum_comp u fun i => a i • G₀.c i).symm
  obtain ⟨i, hi⟩ : ∃ i, (a ∘ u) i ≠ 0 := by
    by_contra h'; push Not at h'
    refine hx0 ?_
    rw [hxG, show a ∘ u = fun _ => (0 : ℝ) from funext h', G.diag_const, zero_smul]
  have hci : G.c i ∈ I := by
    have h1 := hI (G.c i) x hx
    rw [hxG, G.c_mul_diag] at h1
    have h2 := I.smul_mem ((a ∘ u) i)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hi, one_smul] at h2
  -- hence all of them do
  have hall : ∀ j, G.c j ∈ I := fun j => by
    induction hconn i j with
    | refl => exact hci
    | @tail k l _ hkl ih =>
      obtain ⟨z, hz, hn⟩ := G.exists_blk_norm hkl.2
      have h1 : z ∈ I := by
        have h2 := I.smul_mem 2 (hI z _ ih)
        rw [jcomm, (Frame.mem_blk.1 hz).1, smul_smul] at h2
        simpa using h2
      have h2 := hI z z h1
      rw [G.blk_sq hkl.1 hz, hn, div_self (two_ne_zero), one_smul] at h2
      simpa using I.sub_mem h2 ih
  refine eq_top_iff.2 fun y _ => ?_
  have h1 : (e : J) ∈ I := by rw [← G.sum_eq]; exact I.sum_mem fun j _ => hall j
  simpa using hI y e h1

/-- Without off-diagonal blocks every permutation of the frame is induced by an automorphism. -/
lemma Frame.realizes_of_blk_eq_bot (F : Frame J ι) (h : ∀ i j, i ≠ j → F.blk i j = ⊥)
    (s : Equiv.Perm ι) : F.Realizes s := by
  classical
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hd : ∀ v : J, v = F.diag fun i => ⟪v, F.c i⟫_ℝ := fun v => by
    conv_lhs => rw [F.decomp v]
    rw [sum_eq_zero (s := univ (α := Pair ι)) fun p _ => ?_, add_zero]; · rfl
    have := F.proj_mem p.ne v
    rwa [h _ _ p.ne, Submodule.mem_bot] at this
  let A : J →ₗ[ℝ] J :=
    { toFun := fun v => F.diag fun i => ⟪v, F.c (s.symm i)⟫_ℝ
      map_add' := fun v w => by
        rw [← F.diag_add]; congr 1; funext i; rw [Pi.add_apply, inner_add_left]
      map_smul' := fun t v => by
        rw [RingHom.id_apply, ← F.diag_smul]; congr 1; funext i
        rw [Pi.smul_apply, inner_smul_left]; rfl }
  have hA : ∀ a : ι → ℝ, A (F.diag a) = F.diag (a ∘ s.symm) := fun a => by
    change F.diag _ = _
    congr 1; funext i; rw [F.inner_diag_c]; rfl
  have hinj : Function.Injective A := (injective_iff_map_eq_zero _).2 fun v hv => by
    rw [hd v, hA] at hv
    have h1 : ∀ i, ⟪v, F.c i⟫_ℝ = 0 := fun i => by
      have := congrArg (fun y => ⟪y, F.c (s i)⟫_ℝ) hv
      simpa [F.inner_diag_c] using this
    rw [hd v]; simp only [h1]; rw [F.diag_const, zero_smul]
  refine ⟨⟨LinearEquiv.ofInjectiveEndo A hinj, fun x y => ?_⟩, fun i => ?_⟩
  · change A (x ∘ⱼ y) = A x ∘ⱼ A y
    rw [hd x, hd y, F.diag_mul, hA, hA, hA, F.diag_mul]; rfl
  · change A (F.c i) = _
    rw [← F.diag_single, hA, ← F.diag_single]
    congr 1; funext k
    simp [Pi.single_apply, Equiv.symm_apply_eq]

/-- Definition 2.2, the characterization: the frame-transitive algebras are the simple ones and
those in which all off-diagonal Peirce blocks vanish (the algebras `ℝ^r`, see `frameless_iff`). -/
theorem frameTransitive_iff [Nontrivial J] :
    FrameTransitive J ↔ IsSimple J ∨
      ∀ (F : Frame J (Fin (rank J))) (i j : Fin (rank J)), i ≠ j → F.blk i j = ⊥ := by
  constructor
  · intro h
    obtain ⟨F, -⟩ := exists_frame_rank (0 : J)
    have hr : ∀ (F : Frame J (Fin (rank J))) s, F.Realizes s := fun F s => by
      obtain ⟨g, hg⟩ := h F (F.reindex s)
      exact ⟨g, fun i => by rw [← F.map_c, hg]; rfl⟩
    by_cases h0 : ∀ (F : Frame J (Fin (rank J))) (i j : Fin (rank J)), i ≠ j → F.blk i j = ⊥
    · exact .inr h0
    · push Not at h0
      obtain ⟨G, i, j, hij, hb⟩ := h0
      refine .inl (isSimple_of_connected G fun k l => ?_)
      rcases eq_or_ne k l with rfl | hkl
      · exact .refl
      · refine .single ⟨hkl, fun h1 => hb ?_⟩
        have := G.finrank_blk_eq (hr G) hij hkl
        rw [h1, finrank_bot] at this
        exact Submodule.finrank_eq_zero.1 this
  · rintro (h | h)
    · exact h.frameTransitive
    · intro F G
      obtain ⟨g, s, hs⟩ := exists_aut_reindex F G
      obtain ⟨g', hg'⟩ := (F.map g).realizes_of_blk_eq_bot (h _) s
      refine ⟨g' * g, Frame.ext fun i => ?_⟩
      rw [hs, Frame.reindex_c, ← hg' i]; rfl

end GibbsChart
