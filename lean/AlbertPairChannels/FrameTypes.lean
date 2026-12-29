/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Propositions 3.12, 4.6 and 4.17: the tensor products of two Peirce spaces as representations of the
pointwise stabilizer `H` of the diagonal frame (in the paper: `Spin(8)`).

The square of a Peirce space splits into the invariant line, the antisymmetric tensors and the
traceless symmetric tensors (`split_same`), and the product of two different Peirce spaces splits
into a copy of the third one and the kernel of the Jordan product (`split_two`). By the invariant
forms of `FrameForms.lean` the algebras of the equivariant endomorphisms have the dimensions three
and two, so the summands are irreducible and pairwise not isomorphic. The traceless symmetric
tensors of different Peirce spaces are not isomorphic (`hom_sym`).
-/
import AlbertPairChannels.FrameForms
import AlbertPairChannels.FrameLadder
import AlbertPairChannels.StructureAlgebra
import AlbertPairChannels.FullCarrier

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J TensorProduct Representation
open LinearMap (adjoint)
open scoped RealInnerProductSpace

/-! ### General facts -/

section general

variable {G : Type*} [Group G] {A B C D : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [InnerProductSpace ℝ C] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {a : Representation ℝ G A} {b : Representation ℝ G B} {c : Representation ℝ G C}
  {d : Representation ℝ G D}

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
/-- The tensor product of two equivariant maps. -/
noncomputable def tensI (f : IntertwiningMap a c) (g : IntertwiningMap b d) :
    IntertwiningMap (a.tprod b) (c.tprod d) :=
  ⟨TensorProduct.map f.toLinearMap g.toLinearMap, fun h => TensorProduct.ext' fun x y => by
    change f (a h x) ⊗ₜ[ℝ] g (b h y) = c h (f x) ⊗ₜ[ℝ] d h (g y)
    rw [IntertwiningMap.isIntertwining, IntertwiningMap.isIntertwining]⟩

/-- The exchange of the factors. -/
noncomputable def swapE (a : Representation ℝ G A) (b : Representation ℝ G B) :
    IntertwiningMap (a.tprod b) (b.tprod a) :=
  ⟨(TensorProduct.comm ℝ A B).toLinearMap, fun _ => TensorProduct.ext' fun _ _ => rfl⟩

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
lemma swapE_tmul (x : A) (y : B) : swapE a b (x ⊗ₜ y) = y ⊗ₜ x := rfl

lemma hom_zero_symm (ha : IsOrtho a) (hb : IsOrtho b) (h : ∀ f : IntertwiningMap a b, f = 0)
    (f : IntertwiningMap b a) : f = 0 := by
  have h1 := congrArg IntertwiningMap.toLinearMap (h (adjI hb ha f))
  rw [adjI_toLinearMap] at h1
  refine IntertwiningMap.ext ?_
  have h2 := congrArg adjoint h1
  rw [LinearMap.adjoint_adjoint] at h2
  rw [h2]; exact map_zero adjoint

/-- If the equivariant endomorphisms of the target are real numbers, then `f f*` is a number, which
is not zero for `f ≠ 0`. -/
lemma mul_adj (ha : IsOrtho a) (hb : IsOrtho b)
    (hE : ∀ g : IntertwiningMap b b, ∃ r : ℝ, ∀ x, g x = r • x) {f : IntertwiningMap a b}
    (hf : f ≠ 0) : ∃ r : ℝ, r ≠ 0 ∧ ∀ y, f (adjI ha hb f y) = r • y := by
  obtain ⟨r, hr⟩ := hE (f.comp (adjI ha hb f))
  refine ⟨r, fun h0 => hf ?_, hr⟩
  have h1 : ∀ y, adjI ha hb f y = 0 := fun y => by
    have h2 : ⟪f (adjI ha hb f y), y⟫ = 0 := by
      have := hr y
      rw [h0, zero_smul] at this
      change f (adjI ha hb f y) = 0 at this
      rw [this, inner_zero_left]
    have h3 : ⟪adjI ha hb f y, adjI ha hb f y⟫ = ⟪f (adjI ha hb f y), y⟫ :=
      LinearMap.adjoint_inner_right f.toLinearMap _ _
    rw [h2] at h3
    exact inner_self_eq_zero.1 h3
  refine IntertwiningMap.ext (LinearMap.ext fun x => ext_inner_right ℝ fun y => ?_)
  have h3 : ⟪x, adjI ha hb f y⟫ = ⟪f x, y⟫ := LinearMap.adjoint_inner_right f.toLinearMap _ _
  rw [h1, inner_zero_right] at h3
  exact h3.symm.trans (inner_zero_left _).symm

lemma finrank_le_of_span {W : Type*} [AddCommGroup W] [Module ℝ W] {n : ℕ} (v : Fin n → W)
    (h : ∀ x, x ∈ Submodule.span ℝ (Set.range v)) : Module.finrank ℝ W ≤ n := by
  rw [← finrank_top ℝ W, ← (eq_top_iff.2 fun x _ => h x : Submodule.span ℝ (Set.range v) = ⊤)]
  exact (finrank_range_le_card v).trans (by rw [Fintype.card_fin])

end general

/-! ### The Peirce spaces of the diagonal frame -/

/-- The restriction of a representation of `F₄` to the pointwise stabilizer `H` of the frame. -/
noncomputable abbrev resH {A : Type*} [AddCommGroup A] [Module ℝ A] (ρ : Representation ℝ F4 A) :
    Representation ℝ FrameAut A := ρ.comp FrameAut.subtype

/-- The restriction of an equivariant map. -/
noncomputable def resI {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    {a : Representation ℝ F4 A} {b : Representation ℝ F4 B} (f : IntertwiningMap a b) :
    IntertwiningMap (resH a) (resH b) := ⟨f.toLinearMap, fun g => f.isIntertwining' g.1⟩

lemma cell_injective (k : Fin 3) : Function.Injective (cellL k) := fun a b h => by
  have := congrArg (fun x => x.en k) h
  simpa using this

/-- The Peirce space of the entry `k`. -/
noncomputable def Oc (k : Fin 3) : Submodule ℝ J := LinearMap.range (cellL k)

/-- The entry `k` as an element of `J`. -/
noncomputable def ed (k : Fin 3) : Oct ≃ₗ[ℝ] Oc k :=
  LinearEquiv.ofInjective (cellL k) (cell_injective k)

lemma coe_ed (k : Fin 3) (a : Oct) : (ed k a : J) = cell k a := rfl

lemma inner_cell (k : Fin 3) (a b : Oct) : ⟪cell k a, cell k b⟫ = 2 * inn a b := by
  rw [inner_coord, sum_eq_zero (fun i _ => by rw [dg_cell, zero_mul]), zero_add, sum_eq_single k]
  · rw [en_cell_self, en_cell_self]
  · intro i _ hi; rw [en_cell, ite_eq_right hi, inn_zero_left]
  · simp

lemma inner_ed (k : Fin 3) (a b : Oct) : ⟪ed k a, ed k b⟫ = 2 * inn a b := inner_cell k a b

lemma finrank_Oc (k : Fin 3) : Module.finrank ℝ (Oc k) = 8 := by
  rw [← (ed k).finrank_eq, finrank_Oct]

lemma inner_E_dg (i : Fin 3) (x : J) : ⟪E i, x⟫ = x.dg i := by
  rw [inner_coord]; simp [inn_zero_left, dg_E]

/-- An automorphism that fixes the diagonal frame acts on each entry. -/
lemma map_cell_of_frame {g : F4} (hg : g ∈ FrameAut) (k : Fin 3) (a : Oct) :
    g (cell k a) = cell k ((g (cell k a)).en k) := by
  refine J.ext (fun i => ?_) fun i => ?_
  · rw [dg_cell, ← inner_E_dg, ← mem_FrameAut.1 hg i, F4.inner_map, inner_E_dg, dg_cell]
  · rw [en_cell]
    split_ifs with hi
    · rw [hi]
    · have h1 : E k * cell k a = 0 := by
        refine J.ext (fun j => ?_) fun j => ?_
        · rw [dg_E_mul]; simp
        · rw [en_E_mul, en_cell]; split_ifs <;> simp_all
      have h2 := congrArg g h1
      rw [F4.map_mul, mem_FrameAut.1 hg k, F4.map_zero] at h2
      have h3 := congrArg (fun x => x.en i) h2
      simp only [en_E_mul, ite_eq_right hi] at h3
      simpa using h3

lemma exists_isFr {g : F4} (hg : g ∈ FrameAut) : ∃ A, IsFr g A := by
  have hi : g⁻¹ ∈ FrameAut := inv_mem hg
  let A : Fin 3 → (Oct ≃ₗ[ℝ] Oct) := fun k =>
    { toFun := fun a => (g (cell k a)).en k
      map_add' := fun a b => by rw [cell_add, F4.map_add, J.en_add]
      map_smul' := fun r a => by rw [cell_smul, F4.map_smul, J.en_smul]; rfl
      invFun := fun a => (g⁻¹ (cell k a)).en k
      left_inv := fun a => by
        change (g⁻¹ (cell k ((g (cell k a)).en k))).en k = a
        rw [← map_cell_of_frame hg, F4.inv_apply, en_cell_self]
      right_inv := fun a => by
        change (g (cell k ((g⁻¹ (cell k a)).en k))).en k = a
        rw [← map_cell_of_frame hi, F4.apply_inv, en_cell_self] }
  refine ⟨A, fun x k => ?_, fun x k => ?_⟩
  · rw [← inner_E_dg, ← mem_FrameAut.1 hg k, F4.inner_map, inner_E_dg]
  · conv_lhs => rw [eq_sum_cell x]
    rw [F4.map_add, F4.map_sum, F4.map_sum, J.en_add, en_sum, en_sum,
      sum_eq_zero fun i _ => by rw [F4.map_smul, mem_FrameAut.1 hg i, J.en_smul, en_E, smul_zero],
      zero_add, sum_eq_single k]
    · rfl
    · intro i _ hik
      rw [map_cell_of_frame hg, en_cell, ite_eq_right (Ne.symm hik)]
    · simp

lemma IsFr.mem {f : F4} {A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)} (h : IsFr f A) : f ∈ FrameAut :=
  mem_FrameAut.2 h.map_E

/-- The Peirce space as a subrepresentation of `J`. -/
noncomputable def OcS (k : Fin 3) : Subrepresentation (resH rhoJ) where
  toSubmodule := Oc k
  apply_mem_toSubmodule g v hv := by
    obtain ⟨a, rfl⟩ := hv
    exact ⟨_, (map_cell_of_frame g.2 k a).symm⟩

/-- The action of `H` on the Peirce space of the entry `k`, of dimension `8`. -/
noncomputable abbrev rhoE (k : Fin 3) : Representation ℝ FrameAut (Oc k) :=
  (OcS k).toRepresentation

lemma rhoE_ed {f : F4} {A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)} (h : IsFr f A) (k : Fin 3) (a : Oct) :
    rhoE k ⟨f, h.mem⟩ (ed k a) = ed k (A k a) := Subtype.ext (h.map_cell k a)

lemma rhoJH_ortho : IsOrtho (resH rhoJ) := fun g => rhoJ_ortho g.1

lemma rhoE_ortho (k : Fin 3) : IsOrtho (rhoE k) := rhoJH_ortho.sub (OcS k)

/-- The trivial representation of `H`. -/
noncomputable def rho0 : Representation ℝ FrameAut ℝ := Representation.trivial ℝ FrameAut ℝ

lemma rho0_apply (g : FrameAut) (r : ℝ) : rho0 g r = r := rfl

lemma rho0_ortho : IsOrtho rho0 := fun _ _ _ => rfl

lemma end_rho0 (g : IntertwiningMap rho0 rho0) : ∃ r : ℝ, ∀ x, g x = r • x :=
  ⟨g 1, fun x => by
    have := map_smul g x 1
    rw [smul_eq_mul, mul_one] at this
    rw [this, smul_eq_mul, smul_eq_mul, mul_comm]⟩

/-- The equivariant endomorphisms of a Peirce space are the real numbers. -/
lemma end_rhoE (k : Fin 3) (g : IntertwiningMap (rhoE k) (rhoE k)) : ∃ r : ℝ, ∀ x, g x = r • x := by
  have h := bilin_eq k (fun a b => ⟪g (ed k a), ed k b⟫)
    (fun r a b => by rw [map_smul, map_smul, real_inner_smul_left])
    (fun a b c => by rw [map_add, inner_add_right])
    (fun r a b => by rw [map_smul, real_inner_smul_right])
    (fun f A hf a b => by
      rw [← rhoE_ed hf, ← rhoE_ed hf, IntertwiningMap.isIntertwining, rhoE_ortho])
  refine ⟨⟪g (ed k 1), ed k 1⟫ / 2, fun x => ext_inner_right ℝ fun y => ?_⟩
  obtain ⟨a, rfl⟩ := (ed k).surjective x
  obtain ⟨b, rfl⟩ := (ed k).surjective y
  rw [real_inner_smul_left, inner_ed]
  exact (h a b).trans (by ring)

/-! ### The square of a Peirce space -/

/-- The four values of a linear map between tensor products as a form in four arguments. -/
noncomputable def qf {k l m n : Fin 3} (T : Oc k ⊗[ℝ] Oc l →ₗ[ℝ] Oc m ⊗[ℝ] Oc n) :
    Oct →ₗ[ℝ] Oct →ₗ[ℝ] Oct →ₗ[ℝ] Oct →ₗ[ℝ] ℝ :=
  TensorProduct.curry (((TensorProduct.lift.equiv (RingHom.id ℝ) Oct Oct ℝ).symm.toLinearMap ∘ₗ
    (LinearMap.lcomp ℝ ℝ (TensorProduct.map (ed m).toLinearMap (ed n).toLinearMap)) ∘ₗ
    innerₗ (Oc m ⊗[ℝ] Oc n)) ∘ₗ T ∘ₗ TensorProduct.map (ed k).toLinearMap (ed l).toLinearMap)

lemma qf_apply {k l m n : Fin 3} (T : Oc k ⊗[ℝ] Oc l →ₗ[ℝ] Oc m ⊗[ℝ] Oc n) (a b c d : Oct) :
    qf T a b c d = ⟪T (ed k a ⊗ₜ ed l b), ed m c ⊗ₜ[ℝ] ed n d⟫ := rfl

/-- The inner product as an equivariant map. -/
noncomputable def innI (k : Fin 3) : IntertwiningMap ((rhoE k).tprod (rhoE k)) rho0 :=
  ⟨TensorProduct.lift (innerₗ (Oc k)), fun g => TensorProduct.ext' fun x y => rhoE_ortho k g x y⟩

lemma innI_tmul (k : Fin 3) (x y : Oc k) : innI k (x ⊗ₜ y) = ⟪x, y⟫ := rfl

lemma innI_ne_zero (k : Fin 3) : innI k ≠ 0 := fun h => by
  have h1 := congrArg (fun f : IntertwiningMap _ _ => f (ed k 1 ⊗ₜ ed k 1)) h
  have h2 : ⟪ed k 1, ed k 1⟫ = 0 := h1
  rw [inner_ed, inn_self, normSq_one'] at h2
  norm_num at h2

lemma rhoEE_ortho (k l : Fin 3) : IsOrtho ((rhoE k).tprod (rhoE l)) :=
  (rhoE_ortho k).tprod (rhoE_ortho l)

/-- `f ↦ r⁻¹ f* f` for an equivariant map with `f f* = r`. -/
noncomputable def adjProj {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {a : Representation ℝ FrameAut A} {b : Representation ℝ FrameAut B} (ha : IsOrtho a)
    (hb : IsOrtho b) (f : IntertwiningMap a b) (r : ℝ) : IntertwiningMap a a :=
  r⁻¹ • (adjI ha hb f).comp f

/-- The number `⟨·,·⟩ ⟨·,·⟩*`. -/
noncomputable def cI (k : Fin 3) : ℝ :=
  Classical.choose (mul_adj (rhoEE_ortho k k) rho0_ortho end_rho0 (innI_ne_zero k))

lemma cI_ne (k : Fin 3) : cI k ≠ 0 :=
  (Classical.choose_spec (mul_adj (rhoEE_ortho k k) rho0_ortho end_rho0 (innI_ne_zero k))).1

lemma cI_eq (k : Fin 3) (r : ℝ) :
    innI k (adjI (rhoEE_ortho k k) rho0_ortho (innI k) r) = cI k • r :=
  (Classical.choose_spec (mul_adj (rhoEE_ortho k k) rho0_ortho end_rho0 (innI_ne_zero k))).2 r

/-- The projector on the invariant line. -/
noncomputable def P1 (k : Fin 3) := adjProj (rhoEE_ortho k k) rho0_ortho (innI k) (cI k)

lemma P1_apply (k : Fin 3) (θ : Oc k ⊗[ℝ] Oc k) :
    P1 k θ = (cI k)⁻¹ • adjI (rhoEE_ortho k k) rho0_ortho (innI k) (innI k θ) := rfl

lemma innI_P1 (k : Fin 3) (θ : Oc k ⊗[ℝ] Oc k) : innI k (P1 k θ) = innI k θ := by
  rw [P1_apply, map_smul, cI_eq, smul_smul, inv_mul_cancel₀ (cI_ne k), one_smul]

lemma P1_P1 (k : Fin 3) (θ : Oc k ⊗[ℝ] Oc k) : P1 k (P1 k θ) = P1 k θ := by
  rw [P1_apply k (P1 k θ), innI_P1, ← P1_apply]

/-- The exchange of the factors of the square. -/
noncomputable abbrev swF (k : Fin 3) := swapE (rhoE k) (rhoE k)

lemma sw_sw (k : Fin 3) (θ : Oc k ⊗[ℝ] Oc k) : swF k (swF k θ) = θ := by
  have h : (swF k).toLinearMap ∘ₗ (swF k).toLinearMap = LinearMap.id :=
    TensorProduct.ext' fun x y => rfl
  exact LinearMap.congr_fun h θ

lemma innI_sw (k : Fin 3) (θ : Oc k ⊗[ℝ] Oc k) : innI k (swF k θ) = innI k θ := by
  have h : (innI k).toLinearMap ∘ₗ (swF k).toLinearMap = (innI k).toLinearMap :=
    TensorProduct.ext' fun x y => real_inner_comm x y
  exact LinearMap.congr_fun h θ

lemma inner_sw (k : Fin 3) (θ η : Oc k ⊗[ℝ] Oc k) : ⟪swF k θ, η⟫ = ⟪θ, swF k η⟫ := by
  induction θ with
  | tmul a b =>
    induction η with
    | tmul c d =>
      rw [swapE_tmul, swapE_tmul, inner_tmul, inner_tmul, mul_comm]
    | add c d hc hd => rw [map_add, inner_add_right, inner_add_right, hc, hd]
  | add a b ha hb => rw [map_add, inner_add_left, inner_add_left, ha, hb]

lemma inner_adjI (k : Fin 3) (r : ℝ) (η : Oc k ⊗[ℝ] Oc k) :
    ⟪adjI (rhoEE_ortho k k) rho0_ortho (innI k) r, η⟫ = ⟪r, innI k η⟫ :=
  LinearMap.adjoint_inner_left (innI k).toLinearMap _ _

lemma sw_P1 (k : Fin 3) (θ : Oc k ⊗[ℝ] Oc k) : swF k (P1 k θ) = P1 k θ := by
  rw [P1_apply, map_smul]
  congr 1
  refine ext_inner_right ℝ fun η => ?_
  rw [inner_sw, inner_adjI, inner_adjI, innI_sw]

lemma P1_sw (k : Fin 3) (θ : Oc k ⊗[ℝ] Oc k) : P1 k (swF k θ) = P1 k θ := by
  rw [P1_apply, innI_sw, ← P1_apply]

/-- The projector on the antisymmetric tensors. -/
noncomputable def P2 (k : Fin 3) : IntertwiningMap ((rhoE k).tprod (rhoE k))
    ((rhoE k).tprod (rhoE k)) := (1 / 2 : ℝ) • (1 - swF k)

/-- The projector on the traceless symmetric tensors. -/
noncomputable def P3 (k : Fin 3) : IntertwiningMap ((rhoE k).tprod (rhoE k))
    ((rhoE k).tprod (rhoE k)) := (1 / 2 : ℝ) • (1 + swF k) - P1 k

lemma P2_apply (k : Fin 3) (θ : Oc k ⊗[ℝ] Oc k) : P2 k θ = (1 / 2 : ℝ) • (θ - swF k θ) := rfl
lemma P3_apply (k : Fin 3) (θ : Oc k ⊗[ℝ] Oc k) :
    P3 k θ = (1 / 2 : ℝ) • (θ + swF k θ) - P1 k θ := rfl

/-- Two orthogonal units. -/
lemma exists_two_units : ∃ u : Oct, Oct.normSq u = 1 ∧ u.re = 0 := by
  obtain ⟨u, hu, h⟩ := exists_perp (n := 1) (by norm_num) ![1]
  exact ⟨u, hu, (inn_one_right u).symm.trans (h 0)⟩

/-- The three projectors are a splitting of the square of a Peirce space. -/
lemma split_same (k : Fin 3) : IsSplitting ![P1 k, P2 k, P3 k] := by
  have e1 := P1_P1 k
  have e2 := sw_P1 k
  have e3 := P1_sw k
  have e4 := sw_sw k
  obtain ⟨u, hu, hu0⟩ := exists_two_units
  have h1u : inn 1 u = 0 := by rw [inn_comm, inn_one_right, hu0]
  refine ⟨fun i j => IntertwiningMap.ext (LinearMap.ext fun θ => ?_), ?_, fun i => ?_⟩
  · have key : ∀ i j : Fin 3, (![P1 k, P2 k, P3 k] i) ((![P1 k, P2 k, P3 k] j) θ) =
        if i = j then (![P1 k, P2 k, P3 k] i) θ else 0 := by
      intro i j
      fin_cases i <;> fin_cases j
      · exact e1 θ
      · change P1 k (P2 k θ) = 0
        rw [P2_apply, map_smul, map_sub, e3, sub_self, smul_zero]
      · change P1 k (P3 k θ) = 0
        rw [P3_apply, map_sub, map_smul, map_add, e3, e1]; module
      · change P2 k (P1 k θ) = 0
        rw [P2_apply, e2, sub_self, smul_zero]
      · change P2 k (P2 k θ) = P2 k θ
        rw [P2_apply k (P2 k θ), P2_apply, map_smul, map_sub, e4]; module
      · change P2 k (P3 k θ) = 0
        rw [P2_apply, P3_apply, map_sub, map_smul, map_add, e4, e2]; module
      · change P3 k (P1 k θ) = 0
        rw [P3_apply, e2, e1]; module
      · change P3 k (P2 k θ) = 0
        rw [P3_apply, P2_apply, map_smul, map_smul, map_sub, map_sub, e4, e3]; module
      · change P3 k (P3 k θ) = P3 k θ
        rw [P3_apply k (P3 k θ), P3_apply, map_sub, map_sub, map_smul, map_smul, map_add, map_add,
          e4, e2, e3, e1]; module
    have h := key i j
    split_ifs at h ⊢ with hij
    · exact h
    · exact h
  · refine IntertwiningMap.ext (LinearMap.ext fun θ => ?_)
    rw [Fin.sum_univ_three]
    change P1 k θ + P2 k θ + P3 k θ = θ
    rw [P2_apply, P3_apply]; module
  · fin_cases i
    · intro h
      have h1 := congrArg (fun f : IntertwiningMap _ _ => innI k (f (ed k 1 ⊗ₜ ed k 1))) h
      change innI k (P1 k (ed k 1 ⊗ₜ ed k 1)) = innI k 0 at h1
      rw [innI_P1, map_zero, innI_tmul, inner_ed, inn_self, normSq_one'] at h1
      norm_num at h1
    · intro h
      have h1 : P2 k (ed k 1 ⊗ₜ ed k u) = 0 := congrArg (fun f : IntertwiningMap _ _ =>
        f (ed k 1 ⊗ₜ ed k u)) h
      have h2 : ⟪P2 k (ed k 1 ⊗ₜ ed k u), ed k 1 ⊗ₜ[ℝ] ed k u⟫ = 0 := by
        rw [h1, inner_zero_left]
      rw [P2_apply, swapE_tmul, real_inner_smul_left, inner_sub_left, inner_tmul, inner_tmul,
        inner_ed, inner_ed, inner_ed, inner_ed, inn_self, inn_self, hu, normSq_one', h1u] at h2
      norm_num at h2
    · intro h
      have h1 : P3 k (ed k 1 ⊗ₜ ed k u) = 0 := congrArg (fun f : IntertwiningMap _ _ =>
        f (ed k 1 ⊗ₜ ed k u)) h
      have h2 : ⟪P3 k (ed k 1 ⊗ₜ ed k u), ed k 1 ⊗ₜ[ℝ] ed k u⟫ = 0 := by
        rw [h1, inner_zero_left]
      rw [P3_apply, P1_apply, innI_tmul, inner_sub_left, real_inner_smul_left, inner_ed, h1u,
        mul_zero, map_zero, smul_zero, inner_zero_left, swapE_tmul, inner_add_left, inner_tmul,
        inner_tmul, inner_ed, inner_ed, inner_ed, inner_ed, inn_self, inn_self, hu, normSq_one',
        h1u] at h2
      norm_num at h2

lemma ext_quad {k l m n : Fin 3} {f g : IntertwiningMap ((rhoE k).tprod (rhoE l))
    ((rhoE m).tprod (rhoE n))} (h : ∀ a b c d, ⟪f (ed k a ⊗ₜ ed l b), ed m c ⊗ₜ[ℝ] ed n d⟫ =
      ⟪g (ed k a ⊗ₜ ed l b), ed m c ⊗ₜ[ℝ] ed n d⟫) : f = g := by
  refine IntertwiningMap.ext (TensorProduct.ext' fun x y => ?_)
  obtain ⟨a, rfl⟩ := (ed k).surjective x
  obtain ⟨b, rfl⟩ := (ed l).surjective y
  refine TensorProduct.ext_iff_inner_right.2 fun z w => ?_
  obtain ⟨c, rfl⟩ := (ed m).surjective z
  obtain ⟨d, rfl⟩ := (ed n).surjective w
  exact h a b c d

lemma quad_inv {k l m n : Fin 3} (f : IntertwiningMap ((rhoE k).tprod (rhoE l))
    ((rhoE m).tprod (rhoE n))) {g : F4} {A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)} (h : IsFr g A)
    (a b c d : Oct) : ⟪f (ed k (A k a) ⊗ₜ ed l (A l b)), ed m (A m c) ⊗ₜ[ℝ] ed n (A n d)⟫ =
      ⟪f (ed k a ⊗ₜ ed l b), ed m c ⊗ₜ[ℝ] ed n d⟫ := by
  rw [← rhoE_ed h, ← rhoE_ed h, ← rhoE_ed h, ← rhoE_ed h, ← TensorProduct.map_tmul,
    ← TensorProduct.map_tmul, ← tprod_apply, ← tprod_apply, IntertwiningMap.isIntertwining,
    rhoEE_ortho]

/-- The algebra of the equivariant endomorphisms of the square of a Peirce space has dimension at
most three. -/
lemma finrank_same_le (k : Fin 3) : Module.finrank ℝ (IntertwiningMap ((rhoE k).tprod (rhoE k))
    ((rhoE k).tprod (rhoE k))) ≤ 3 := by
  refine finrank_le_of_span ![(adjI (rhoEE_ortho k k) rho0_ortho (innI k)).comp (innI k), 1, swF k]
    fun f => ?_
  obtain ⟨α, β, γ, h⟩ := form_same k (qf f.toLinearMap) fun g A hg a b c d => quad_inv f hg a b c d
  have e : f = (α / 4) • (adjI (rhoEE_ortho k k) rho0_ortho (innI k)).comp (innI k) +
      (β / 4) • 1 + (γ / 4) • swF k := ext_quad fun a b c d => by
    refine (h a b c d).trans ?_
    change _ = ⟪(α / 4) • adjI (rhoEE_ortho k k) rho0_ortho (innI k) (innI k (ed k a ⊗ₜ ed k b)) +
      (β / 4) • (ed k a ⊗ₜ[ℝ] ed k b) + (γ / 4) • (ed k b ⊗ₜ[ℝ] ed k a), ed k c ⊗ₜ[ℝ] ed k d⟫
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, inner_adjI, inner_tmul, inner_tmul, innI_tmul, innI_tmul, inner_ed,
      inner_ed, inner_ed, inner_ed, inner_ed, inner_ed]
    change _ = α / 4 * (2 * inn c d * (2 * inn a b)) + _ + _
    ring
  rw [e]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;> refine Submodule.smul_mem _ _ ?_
  exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩,
    Submodule.subset_span ⟨2, rfl⟩]

/-! ### The product of two Peirce spaces -/

lemma cell_mul_cell' (k : Fin 3) (a b : Oct) :
    cell (k + 1) a * cell (k + 2) b = (1 / 2 : ℝ) • cell k (star (a * b)) := by
  fin_cases k
  exacts [cell_mul_cell 1 a b, cell_mul_cell 2 a b, cell_mul_cell 0 a b]

lemma mul_mem_Oc {k : Fin 3} {x y : J} (hx : x ∈ Oc (k + 1)) (hy : y ∈ Oc (k + 2)) :
    x * y ∈ Oc k := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨(1 / 2 : ℝ) • star (a * b), by
    rw [cellL_apply, cellL_apply, cellL_apply, cell_mul_cell', cell_smul]⟩

/-- The Jordan product of two Peirce spaces as an equivariant map. -/
noncomputable def mulI (k : Fin 3) :
    IntertwiningMap ((rhoE (k + 1)).tprod (rhoE (k + 2))) (rhoE k) :=
  ⟨TensorProduct.lift (LinearMap.mk₂ ℝ (fun x y => ⟨(x : J) * y, mul_mem_Oc x.2 y.2⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _))
    (fun r x y => Subtype.ext (smul_mul_assoc r (x : J) (y : J)))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _))
    (fun r x y => Subtype.ext (mul_smul_comm r (x : J) (y : J)))),
    fun g => TensorProduct.ext' fun x y => Subtype.ext (F4.map_mul g.1 (x : J) y).symm⟩

lemma mulI_tmul (k : Fin 3) (x : Oc (k + 1)) (y : Oc (k + 2)) :
    (mulI k (x ⊗ₜ y) : J) = (x : J) * y := rfl

lemma mulI_ed (k : Fin 3) (a b : Oct) :
    mulI k (ed (k + 1) a ⊗ₜ ed (k + 2) b) = (1 / 2 : ℝ) • ed k (star (a * b)) :=
  Subtype.ext (cell_mul_cell' k a b)

lemma mulI_ne_zero (k : Fin 3) : mulI k ≠ 0 := fun h => by
  have h1 : mulI k (ed (k + 1) 1 ⊗ₜ ed (k + 2) 1) = 0 :=
    congrArg (fun f : IntertwiningMap _ _ => f (ed (k + 1) 1 ⊗ₜ ed (k + 2) 1)) h
  rw [mulI_ed, mul_one_oct, star_one_oct] at h1
  have h2 := (smul_eq_zero.1 h1).resolve_left (by norm_num)
  have h3 := inner_ed k 1 1
  rw [h2, inner_zero_left, inn_self, normSq_one'] at h3
  norm_num at h3

lemma mulI_adj (k : Fin 3) : ∃ r : ℝ, r ≠ 0 ∧ ∀ y, mulI k
    (adjI (rhoEE_ortho (k + 1) (k + 2)) (rhoE_ortho k) (mulI k) y) = r • y :=
  mul_adj (rhoEE_ortho (k + 1) (k + 2)) (rhoE_ortho k) (end_rhoE k) (mulI_ne_zero k)

/-- The number `m m*`. -/
noncomputable def cM (k : Fin 3) : ℝ := Classical.choose (mulI_adj k)

lemma cM_ne (k : Fin 3) : cM k ≠ 0 := (Classical.choose_spec (mulI_adj k)).1

lemma cM_eq (k : Fin 3) (x : Oc k) :
    mulI k (adjI (rhoEE_ortho _ _) (rhoE_ortho k) (mulI k) x) = cM k • x :=
  (Classical.choose_spec (mulI_adj k)).2 x

/-- The projector on the orthogonal complement of the kernel of the product. -/
noncomputable def Q1 (k : Fin 3) := adjProj (rhoEE_ortho (k + 1) (k + 2)) (rhoE_ortho k) (mulI k)
  (cM k)

/-- The projector on the kernel of the product. -/
noncomputable def Q2 (k : Fin 3) : IntertwiningMap ((rhoE (k + 1)).tprod (rhoE (k + 2)))
    ((rhoE (k + 1)).tprod (rhoE (k + 2))) := 1 - Q1 k

lemma Q1_apply (k : Fin 3) (θ : Oc (k + 1) ⊗[ℝ] Oc (k + 2)) :
    Q1 k θ = (cM k)⁻¹ • adjI (rhoEE_ortho _ _) (rhoE_ortho k) (mulI k) (mulI k θ) := rfl

lemma Q2_apply (k : Fin 3) (θ : Oc (k + 1) ⊗[ℝ] Oc (k + 2)) : Q2 k θ = θ - Q1 k θ := rfl

lemma mulI_Q1 (k : Fin 3) (θ : Oc (k + 1) ⊗[ℝ] Oc (k + 2)) : mulI k (Q1 k θ) = mulI k θ := by
  rw [Q1_apply, map_smul, cM_eq, smul_smul, inv_mul_cancel₀ (cM_ne k), one_smul]

lemma Q1_Q1 (k : Fin 3) (θ : Oc (k + 1) ⊗[ℝ] Oc (k + 2)) : Q1 k (Q1 k θ) = Q1 k θ := by
  rw [Q1_apply k (Q1 k θ), mulI_Q1, ← Q1_apply]

/-- The two projectors are a splitting of the product of two Peirce spaces. -/
lemma split_two (k : Fin 3) : IsSplitting ![Q1 k, Q2 k] := by
  have e1 := Q1_Q1 k
  obtain ⟨u, hu, hu0⟩ := exists_two_units
  have h1u : inn 1 u = 0 := by rw [inn_comm, inn_one_right, hu0]
  refine ⟨fun i j => IntertwiningMap.ext (LinearMap.ext fun θ => ?_), ?_, fun i => ?_⟩
  · have key : ∀ i j : Fin 2, (![Q1 k, Q2 k] i) ((![Q1 k, Q2 k] j) θ) =
        if i = j then (![Q1 k, Q2 k] i) θ else 0 := by
      intro i j
      fin_cases i <;> fin_cases j
      · exact e1 θ
      · change Q1 k (Q2 k θ) = 0
        rw [Q2_apply, map_sub, e1, sub_self]
      · change Q2 k (Q1 k θ) = 0
        rw [Q2_apply, e1, sub_self]
      · change Q2 k (Q2 k θ) = Q2 k θ
        rw [Q2_apply k (Q2 k θ), Q2_apply, map_sub, e1]; module
    have h := key i j
    split_ifs at h ⊢ with hij
    · exact h
    · exact h
  · refine IntertwiningMap.ext (LinearMap.ext fun θ => ?_)
    rw [Fin.sum_univ_two]
    change Q1 k θ + Q2 k θ = θ
    rw [Q2_apply]; module
  · fin_cases i
    · intro h
      refine mulI_ne_zero k (IntertwiningMap.ext (LinearMap.ext fun θ => ?_))
      have h1 : Q1 k θ = 0 := congrArg (fun f : IntertwiningMap _ _ => f θ) h
      change mulI k θ = 0
      rw [← mulI_Q1, h1, map_zero]
    · intro h
      -- the product of `1 ⊗ u + u ⊗ 1 ` is not zero, and `1 ⊗ u - u ⊗ 1` is in the kernel
      have h1 : ∀ θ, Q1 k θ = θ := fun θ => by
        have h2 : Q2 k θ = 0 := congrArg (fun f : IntertwiningMap _ _ => f θ) h
        rw [Q2_apply, sub_eq_zero] at h2
        exact h2.symm
      have h2 := h1 (ed (k + 1) 1 ⊗ₜ ed (k + 2) u - ed (k + 1) u ⊗ₜ ed (k + 2) 1)
      rw [Q1_apply, map_sub, mulI_ed, mulI_ed, one_mul_oct, mul_one_oct, sub_self, map_zero,
        smul_zero] at h2
      have h3 : ⟪ed (k + 1) 1 ⊗ₜ[ℝ] ed (k + 2) u - ed (k + 1) u ⊗ₜ[ℝ] ed (k + 2) 1,
          ed (k + 1) 1 ⊗ₜ[ℝ] ed (k + 2) u⟫ = 0 := by rw [← h2, inner_zero_left]
      rw [inner_sub_left, inner_tmul, inner_tmul, inner_ed, inner_ed, inner_ed, inner_ed,
        inn_self, inn_self, hu, normSq_one', h1u] at h3
      norm_num at h3

/-- The polarized composition law. -/
lemma inn_mul_polar (a a' b b' : Oct) :
    inn (a * b) (a' * b') + inn (a' * b) (a * b') = 2 * (inn a a' * inn b b') := by
  have h : ∀ a b b' : Oct, inn (a * b) (a * b') = inn a a * inn b b' := fun a b b' => by
    rw [inn_mul_left', star_mul_cancel, inn_smul_right, inn_self]
  have h1 := h (a + a') b b'
  rw [add_mul, add_mul, inn_add_left, inn_add_right, inn_add_right, h, h, inn_add_left,
    inn_add_right, inn_add_right, inn_comm a' a] at h1
  linarith

/-- The algebra of the equivariant endomorphisms of the product of two different Peirce spaces has
dimension at most two. -/
lemma finrank_two_le (k : Fin 3) : Module.finrank ℝ
    (IntertwiningMap ((rhoE (k + 1)).tprod (rhoE (k + 2)))
      ((rhoE (k + 1)).tprod (rhoE (k + 2)))) ≤ 2 := by
  refine finrank_le_of_span ![(adjI (rhoEE_ortho _ _) (rhoE_ortho k) (mulI k)).comp (mulI k), 1]
    fun f => ?_
  have hk : k + 1 + 1 = k + 2 := by rw [add_assoc]; rfl
  obtain ⟨α, β, h⟩ := form_two (k + 1) (LinearMap.lflip.toLinearMap ∘ₗ qf f.toLinearMap)
    fun g A hg a a' b b' => by rw [hk]; exact quad_inv f hg a b a' b'
  have e : f = (-2 * β) • (adjI (rhoEE_ortho _ _) (rhoE_ortho k) (mulI k)).comp (mulI k) +
      ((α + 2 * β) / 4) • 1 := ext_quad fun a b c d => by
    refine (h a c b d).trans ?_
    change _ = ⟪(-2 * β) • adjI (rhoEE_ortho _ _) (rhoE_ortho k) (mulI k)
        (mulI k (ed (k + 1) a ⊗ₜ ed (k + 2) b)) +
      ((α + 2 * β) / 4) • (ed (k + 1) a ⊗ₜ[ℝ] ed (k + 2) b), ed (k + 1) c ⊗ₜ[ℝ] ed (k + 2) d⟫
    have h1 : ∀ x η, ⟪adjI (rhoEE_ortho (k + 1) (k + 2)) (rhoE_ortho k) (mulI k) x, η⟫ =
      ⟪x, mulI k η⟫ := fun x η => LinearMap.adjoint_inner_left (mulI k).toLinearMap _ _
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, mulI_ed, mulI_ed,
      real_inner_smul_left, real_inner_smul_right, inner_ed, inn_star_star, inner_tmul, inner_ed,
      inner_ed]
    linear_combination β * inn_mul_polar a c b d
  rw [e]
  refine Submodule.add_mem _ ?_ ?_ <;> refine Submodule.smul_mem _ _ ?_
  exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩]

/-! ### Squares of different Peirce spaces -/

/-- An equivariant map between the squares of two consecutive Peirce spaces is zero on the traceless
symmetric tensors. -/
lemma hom_sym (k : Fin 3) (f : IntertwiningMap ((rhoE k).tprod (rhoE k))
    ((rhoE (k + 1)).tprod (rhoE (k + 1)))) (θ : Oc k ⊗[ℝ] Oc k) : f (P3 k θ) = 0 := by
  obtain ⟨α, β, h⟩ := form_two k (qf f.toLinearMap) fun g A hg a b c d => quad_inv f hg a b c d
  refine TensorProduct.ext_iff_inner_right.2 fun z w => ?_
  obtain ⟨c, rfl⟩ := (ed (k + 1)).surjective z
  obtain ⟨d, rfl⟩ := (ed (k + 1)).surjective w
  -- the symmetrization of the form is a multiple of the inner product
  have h1 : ∀ η : Oc k ⊗[ℝ] Oc k, ⟪f (η + swF k η), ed (k + 1) c ⊗ₜ[ℝ] ed (k + 1) d⟫ =
      (α + β) * inn c d * innI k η := fun η => by
    induction η with
    | tmul x y =>
      obtain ⟨a, rfl⟩ := (ed k).surjective x
      obtain ⟨b, rfl⟩ := (ed k).surjective y
      rw [swapE_tmul, map_add, inner_add_left, innI_tmul, inner_ed]
      refine (congrArg₂ (· + ·) (h a b c d) (h b a c d)).trans ?_
      rw [inn_comm b a]
      linear_combination β * inn_mul_polar a b c d
    | add x y hx hy =>
      have e : x + y + swF k (x + y) = (x + swF k x) + (y + swF k y) := by rw [map_add]; abel
      rw [e, map_add, inner_add_left, hx, hy, map_add]; ring
  have h2 : P3 k θ = (1 / 2 : ℝ) • (P3 k θ + swF k (P3 k θ)) := by
    rw [P3_apply, map_sub, map_smul, map_add, sw_sw, sw_P1]; module
  have h3 : innI k (P3 k θ) = 0 := by
    rw [P3_apply, map_sub, map_smul, map_add, innI_sw, innI_P1, smul_eq_mul]; ring
  rw [h2, map_smul, real_inner_smul_left, h1, h3, mul_zero, mul_zero, inner_zero_left]

end AlbertPairChannels
