/-
General theory for "Softmax Beyond the Simplex": isomorphisms of Euclidean Jordan algebras, ideals,
and the decomposition into simple ideals, which the paper uses in Propositions 7.5, 7.7 and 7.14.

* The orthogonal complement of an ideal `I` is an ideal, so the component `z` of `e` in `I` is a
  central idempotent and `I = V_1(z)`.
* Take a frame and the graph with an edge `ij` for `J_ij ≠ 0`. The sum `z_a` of the members of a
  connected component is a central idempotent, the algebra `V_1(z_a)` is simple because its frame is
  connected, and `J` is the direct sum of these algebras.
* An isomorphism between direct sums of simple algebras permutes the summands. So the simple ideals
  are unique.
-/
import GibbsChart.DirectSum
import GibbsChart.Effects
import GibbsChart.FrameTransitive

namespace GibbsChart

open scoped InnerProductSpace
open Finset

/-! ### Isomorphisms -/

section Iso

variable {J K M : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [EuclideanJordan K]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [EuclideanJordan M]

variable (J K) in
/-- The isomorphisms of Jordan algebras: the linear bijections that preserve the product. The map of
`φ : JIso J K` is `φ.1`. -/
def JIso : Type _ := {φ : J ≃ₗ[ℝ] K // ∀ x y, φ (x ∘ⱼ y) = φ x ∘ⱼ φ y}

namespace JIso

lemma map_mul (φ : JIso J K) (x y : J) : φ.1 (x ∘ⱼ y) = φ.1 x ∘ⱼ φ.1 y := φ.2 x y

@[ext] lemma ext {φ ψ : JIso J K} (h : ∀ x, φ.1 x = ψ.1 x) : φ = ψ :=
  Subtype.ext (LinearEquiv.ext h)

variable (J) in
/-- The identity. -/
def refl : JIso J J := ⟨LinearEquiv.refl ℝ J, fun _ _ => rfl⟩

/-- The inverse isomorphism. -/
def symm (φ : JIso J K) : JIso K J := ⟨φ.1.symm, fun x y => φ.1.injective (by
  rw [φ.map_mul, φ.1.apply_symm_apply, φ.1.apply_symm_apply, φ.1.apply_symm_apply])⟩

/-- The composite `ψ ∘ φ`. -/
def trans (φ : JIso J K) (ψ : JIso K M) : JIso J M := ⟨φ.1.trans ψ.1, fun x y => by
  rw [LinearEquiv.trans_apply, φ.map_mul, ψ.map_mul]; rfl⟩

@[simp] lemma symm_apply_apply (φ : JIso J K) (x : J) : φ.symm.1 (φ.1 x) = x :=
  φ.1.symm_apply_apply x

@[simp] lemma apply_symm_apply (φ : JIso J K) (y : K) : φ.1 (φ.symm.1 y) = y :=
  φ.1.apply_symm_apply y

@[simp] lemma trans_apply (φ : JIso J K) (ψ : JIso K M) (x : J) :
    (φ.trans ψ).1 x = ψ.1 (φ.1 x) := rfl

/-- An automorphism as an isomorphism. -/
def ofAut (g : JAut J) : JIso J J := ⟨g.1, g.2⟩

/-- An isomorphism of `J` with itself as an automorphism. -/
def toAut (φ : JIso J J) : JAut J := ⟨φ.1, φ.2⟩

@[simp] lemma toAut_apply (φ : JIso J J) (x : J) : φ.toAut.1 x = φ.1 x := rfl

@[simp] lemma map_e (φ : JIso J K) : φ.1 e = e := by
  have h := φ.map_mul (φ.symm.1 e) e
  rw [jmul_e, apply_symm_apply, e_jmul] at h
  exact h.symm

lemma map_idem (φ : JIso J K) {c : J} (h : IsIdem c) : IsIdem (φ.1 c) := by
  have h : c ∘ⱼ c = c := h
  rw [IsIdem, ← map_mul, h]

lemma map_prim (φ : JIso J K) {c : J} (h : IsPrim c) : IsPrim (φ.1 c) := by
  refine ⟨φ.map_idem h.idem, fun h0 => h.ne_zero (by simpa using h0), fun a b ha hb hab hs => ?_⟩
  have h1 := h.indec (φ.symm.1 a) (φ.symm.1 b) (φ.symm.map_idem ha) (φ.symm.map_idem hb)
    (by rw [← map_mul, hab, map_zero]) (by rw [← map_add, hs, symm_apply_apply])
  simpa using h1

/-- An isomorphism carries the simplicity over. -/
lemma isSimple (φ : JIso J K) (h : IsSimple J) : IsSimple K := by
  have := h.1
  refine ⟨φ.1.symm.toEquiv.nontrivial, fun I hI => ?_⟩
  rcases h.2 (I.comap φ.1.toLinearMap) (fun x y hy => by
    change φ.1 (x ∘ⱼ y) ∈ I
    rw [φ.map_mul]; exact hI _ _ hy) with h1 | h1
  · refine .inl (eq_bot_iff.2 fun y hy => ?_)
    have h2 : φ.symm.1 y ∈ I.comap φ.1.toLinearMap := by
      change φ.1 (φ.symm.1 y) ∈ I
      rwa [apply_symm_apply]
    rw [h1, Submodule.mem_bot] at h2
    rw [Submodule.mem_bot, ← φ.apply_symm_apply y, h2, map_zero]
  · refine .inr (eq_top_iff.2 fun y _ => ?_)
    have h2 : φ.symm.1 y ∈ I.comap φ.1.toLinearMap := by rw [h1]; trivial
    have h3 : φ.1 (φ.symm.1 y) ∈ I := h2
    rwa [apply_symm_apply] at h3

end JIso

variable {ι : Type*} [Fintype ι]

/-- The image of a frame under an isomorphism. -/
def Frame.mapIso (F : Frame J ι) (φ : JIso J K) : Frame K ι where
  c i := φ.1 (F.c i)
  prim i := φ.map_prim (F.prim i)
  orth i j h := by rw [← φ.map_mul, F.orth i j h, map_zero]
  sum_eq := by rw [← map_sum, F.sum_eq, φ.map_e]

@[simp] lemma Frame.mapIso_c (F : Frame J ι) (φ : JIso J K) (i : ι) :
    (F.mapIso φ).c i = φ.1 (F.c i) := rfl

lemma Frame.mapIso_diag (F : Frame J ι) (φ : JIso J K) (a : ι → ℝ) :
    (F.mapIso φ).diag a = φ.1 (F.diag a) := by
  simp [Frame.diag]

/-- An isomorphism maps the blocks of a frame isomorphically onto the blocks of its image. -/
noncomputable def Frame.blkMapIso (F : Frame J ι) (φ : JIso J K) (i j : ι) :
    F.blk i j ≃ₗ[ℝ] (F.mapIso φ).blk i j :=
  LinearEquiv.ofSubmodules φ.1 _ _ (by
    ext v
    rw [Submodule.mem_map_equiv, ← φ.1.apply_symm_apply v, φ.1.symm_apply_apply]
    simp only [Frame.mem_blk, Frame.mapIso_c, ← JIso.map_mul, ← map_smul, φ.1.injective.eq_iff])

variable [FiniteDimensional ℝ J] [FiniteDimensional ℝ K] [TraceForm J] [TraceForm K]

lemma JIso.spec_map (φ : JIso J K) (x : J) : spec (φ.1 x) = spec x := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [← F.mapIso_diag, spec_diag, spec_diag]

@[simp] lemma JIso.tr_map (φ : JIso J K) (x : J) : tr (φ.1 x) = tr x := by
  rw [tr_eq_sum, φ.spec_map, tr_eq_sum]

/-- Isomorphisms preserve the canonical trace forms. -/
theorem JIso.inner_map_map (φ : JIso J K) (x y : J) : ⟪φ.1 x, φ.1 y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [inner_eq_tr, ← φ.map_mul, tr_map, ← inner_eq_tr]

lemma JIso.rank_eq (φ : JIso J K) : rank J = rank K := by
  obtain ⟨F, -⟩ := exists_frame_rank (0 : J)
  rw [← card_eq_rank (F.mapIso φ), Fintype.card_fin]

end Iso

/-! ### Ideals and central idempotents -/

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]

lemma e_ne_zero [Nontrivial J] : (e : J) ≠ 0 := fun h => by
  obtain ⟨x, hx⟩ := exists_ne (0 : J)
  exact hx (by rw [← e_jmul x, h, map_zero, LinearMap.zero_apply])

/-- An ideal of `J`. -/
def IsIdeal (I : Submodule ℝ J) : Prop := ∀ x : J, ∀ y ∈ I, x ∘ⱼ y ∈ I

/-- A central idempotent: `z ∘ z = z` and `z ∘ (x ∘ y) = (z ∘ x) ∘ y` for all `x`, `y`. -/
structure IsCentralIdem (z : J) : Prop where
  idem : IsIdem z
  mul : ∀ x y : J, z ∘ⱼ (x ∘ⱼ y) = (z ∘ⱼ x) ∘ⱼ y

lemma IsCentralIdem.mul' {z : J} (h : IsCentralIdem z) (x y : J) :
    z ∘ⱼ (x ∘ⱼ y) = x ∘ⱼ (z ∘ⱼ y) := by
  rw [jcomm x y, h.mul, jcomm]

lemma IsCentralIdem.mul_self {z : J} (h : IsCentralIdem z) (x : J) :
    z ∘ⱼ (z ∘ⱼ x) = z ∘ⱼ x := by
  rw [h.mul, show z ∘ⱼ z = z from h.idem]

/-- `V_1(z)` is an ideal for a central idempotent `z`. -/
lemma IsCentralIdem.isIdeal {z : J} (h : IsCentralIdem z) : IsIdeal (V 1 z) := fun x y hy => by
  rw [mem_V_one] at hy ⊢
  rw [h.mul', hy]

/-- An idempotent `z` is central if `V_1(z)` is an ideal. -/
lemma isCentralIdem_of_ideal {z : J} (hz : IsIdem z) (h : IsIdeal (V 1 z)) : IsCentralIdem z := by
  have h0 : z ∈ V 1 z := mem_V_one.2 hz
  have h1 : ∀ x, z ∘ⱼ x ∈ V 1 z := fun x => by rw [jcomm]; exact h x z h0
  have h2 : ∀ x, x - z ∘ⱼ x ∈ V 0 z := fun x => by
    rw [mem_V_zero, map_sub, mem_V_one.1 (h1 x), sub_self]
  refine ⟨hz, fun x y => ?_⟩
  have h3 : (x - z ∘ⱼ x) ∘ⱼ y = (x - z ∘ⱼ x) ∘ⱼ (y - z ∘ⱼ y) := by
    have : (x - z ∘ⱼ x) ∘ⱼ (z ∘ⱼ y) = 0 := by
      rw [jcomm]; exact hz.one_mul_zero (h1 y) (h2 x)
    rw [map_sub (L (x - z ∘ⱼ x)), this, sub_zero]
  have h4 : z ∘ⱼ ((x - z ∘ⱼ x) ∘ⱼ y) = 0 := by
    rw [h3]; exact mem_V_zero.1 (hz.mul_mem (.inr (h2 x)) (h2 y))
  have h5 : z ∘ⱼ ((z ∘ⱼ x) ∘ⱼ y) = (z ∘ⱼ x) ∘ⱼ y := by
    rw [jcomm (z ∘ⱼ x)]; exact mem_V_one.1 (h y _ (h1 x))
  rw [map_sub, LinearMap.sub_apply, map_sub, h5, sub_eq_zero] at h4
  exact h4

/-- Every ideal of `J` is `V_1(z)` for exactly one central idempotent `z`. -/
theorem IsIdeal.existsUnique_central [FiniteDimensional ℝ J] {I : Submodule ℝ J}
    (hI : IsIdeal I) : ∃! z : J, IsCentralIdem z ∧ I = V 1 z := by
  have h1 : IsIdeal Iᗮ := fun x y hy u hu => by
    have h2 := hy _ (hI x u hu)
    rwa [inner_L] at h2
  have h2 : ∀ x ∈ I, ∀ y ∈ Iᗮ, x ∘ⱼ y = 0 := fun x hx y hy => by
    have h3 : x ∘ⱼ y ∈ I := by rw [jcomm]; exact hI y x hx
    exact inner_self_eq_zero.1 (h1 x y hy _ h3)
  obtain ⟨z, hz, z', hz', h3⟩ := Submodule.mem_sup.1
    (show (e : J) ∈ I ⊔ Iᗮ by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial)
  have h4 : ∀ x ∈ I, z ∘ⱼ x = x := fun x hx => by
    have h5 : (z + z') ∘ⱼ x = x := by rw [h3, e_jmul]
    rwa [map_add, LinearMap.add_apply, jcomm z', h2 x hx z' hz', add_zero] at h5
  have h5 : I = V 1 z := by
    ext x
    rw [mem_V_one]
    exact ⟨h4 x, fun h => by rw [← h, jcomm]; exact hI x z hz⟩
  refine ⟨z, ⟨isCentralIdem_of_ideal (h4 z hz) (h5 ▸ hI), h5⟩, fun w hw => ?_⟩
  have h6 : z ∘ⱼ w = w := mem_V_one.1 (by rw [← h5, hw.2]; exact mem_V_one.2 hw.1.idem)
  have h7 : w ∘ⱼ z = z := mem_V_one.1 (by rw [← hw.2]; exact hz)
  rw [← h6, jcomm, h7]

/-! ### The frame of a central idempotent -/

section Component

variable {ι : Type*} [Fintype ι] (F : Frame J ι) (S : ι → Prop) [DecidablePred S]

/-- The sum of the members `c_i` of a frame with `i ∈ S`. -/
noncomputable def Frame.partSum : J := F.diag fun i => if S i then 1 else 0

lemma Frame.partSum_isIdem : IsIdem (F.partSum S) := by
  rw [IsIdem, partSum, F.diag_mul]; congr 1; funext i; simp only [Pi.mul_apply]
  split_ifs <;> simp

lemma Frame.partSum_mul_c (i : ι) : F.partSum S ∘ⱼ F.c i = if S i then F.c i else 0 := by
  rw [partSum, F.diag_mul_c]; split_ifs <;> simp

/-- The members of `F` in `S` are a frame of the algebra `V_1` of their sum. -/
noncomputable def Frame.part : Frame (Face (F.partSum_isIdem S)) {i // S i} where
  c i := Face.mk _ (F.c i) (by rw [F.partSum_mul_c, ite_eq_left i.2])
  prim i := by
    refine ⟨(Face.isIdem_incl _).1 (F.idem i), fun h => (F.prim i).ne_zero ?_,
      fun a b ha hb hab h => ?_⟩
    · exact (congrArg (Face.incl _) h).trans (map_zero _)
    · have h1 := (F.prim i).indec (Face.incl _ a) (Face.incl _ b) ((Face.isIdem_incl _).2 ha)
        ((Face.isIdem_incl _).2 hb) (by rw [← Face.incl_mul, hab, map_zero])
        (by rw [← map_add, h]; rfl)
      exact h1.imp (fun h => Face.incl_injective _ (h.trans (map_zero _).symm))
        fun h => Face.incl_injective _ (h.trans (map_zero _).symm)
  orth i j h := Face.incl_injective _ ((F.orth i j fun h' => h (Subtype.ext h')).trans
    (map_zero _).symm)
  sum_eq := Face.incl_injective _ (by
    rw [map_sum]
    change ∑ i : {i // S i}, F.c i = F.diag fun i => if S i then 1 else 0
    simp only [Frame.diag, ite_smul, one_smul, zero_smul]
    rw [← sum_filter]
    exact (sum_subtype (univ.filter S) (by simp) F.c).symm)

lemma Frame.part_c (i : {i // S i}) : Face.incl _ ((F.part S).c i) = F.c i := rfl

/-- The blocks of `F.part S` contain the blocks of `F` with both indices in `S`. -/
lemma Frame.part_linked {i j : {i // S i}} (h : F.Linked i j) : (F.part S).Linked i j := by
  obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.2
  have h1 : F.partSum S ∘ⱼ v = v := by
    rw [partSum, F.diag_mul_blk h.1 _ hv, ite_eq_left i.2, ite_eq_left j.2]
    norm_num
  refine ⟨fun h' => h.1 (congrArg Subtype.val h'), fun h' => h0 ?_⟩
  have h2 : Face.mk (F.partSum_isIdem S) v h1 ∈ (F.part S).blk i j :=
    Frame.mem_blk.2 ⟨Face.incl_injective _ (by
        rw [Face.incl_mul, Face.incl_mk, F.part_c, map_smul, Face.incl_mk]
        exact (Frame.mem_blk.1 hv).1),
      Face.incl_injective _ (by
        rw [Face.incl_mul, Face.incl_mk, F.part_c, map_smul, Face.incl_mk]
        exact (Frame.mem_blk.1 hv).2)⟩
  rw [h', Submodule.mem_bot] at h2
  exact congrArg (Face.incl _) h2

end Component

/-! ### The decomposition into simple ideals -/

variable [FiniteDimensional ℝ J] [TraceForm J]

variable (J) in
/-- A decomposition of `J` into simple ideals: pairwise orthogonal central idempotents `z_a` with
sum `e`, for which the algebras `V_1(z_a)` are simple. -/
structure SimpleDecomp (κ : Type*) [Fintype κ] where
  /-- the units of the ideals -/
  z : κ → J
  central : ∀ a, IsCentralIdem (z a)
  orth : ∀ a b, a ≠ b → z a ∘ⱼ z b = 0
  sum_eq : ∑ a, z a = e
  simple : ∀ a, IsSimple (Face (central a).idem)

/-- Every Euclidean Jordan algebra is a direct sum of simple ideals. For `J = 0` there are none. -/
theorem exists_simpleDecomp : ∃ n : ℕ, Nonempty (SimpleDecomp J (Fin n)) := by
  classical
  obtain ⟨F, -⟩ := exists_frame_rank (0 : J)
  have hsymm : ∀ i j, Relation.ReflTransGen F.Linked i j → Relation.ReflTransGen F.Linked j i := by
    intro i j h
    induction h with
    | refl => exact .refl
    | tail _ h1 ih => exact .head ⟨h1.1.symm, by rw [F.blk_comm]; exact h1.2⟩ ih
  let hs : Setoid (Fin (rank J)) :=
    { r := Relation.ReflTransGen F.Linked
      iseqv := ⟨fun _ => .refl, fun h => hsymm _ _ h, fun h1 h2 => h1.trans h2⟩ }
  let u := (Fintype.equivFin (Quotient hs)).symm
  let S : Fin (Fintype.card (Quotient hs)) → Fin (rank J) → Prop := fun a i => ⟦i⟧ = u a
  have hS : ∀ a i j, F.Linked i j → (S a i ↔ S a j) := fun a i j h => by
    change (⟦i⟧ : Quotient hs) = u a ↔ ⟦j⟧ = u a
    rw [show (⟦i⟧ : Quotient hs) = ⟦j⟧ from Quotient.sound (.single h)]
  have hc : ∀ a, IsCentralIdem (F.partSum (S a)) := fun a =>
    isCentralIdem_of_ideal (F.partSum_isIdem _) (F.ideal_of_closed (S a) (hS a))
  refine ⟨_, ⟨⟨fun a => F.partSum (S a), hc, ?_, ?_, ?_⟩⟩⟩
  · intro a b hab
    have h1 : (fun i => (if S a i then 1 else 0) * if S b i then 1 else 0 : _ → ℝ) =
        fun _ => 0 := funext fun i => by
      by_cases h1 : S a i
      · have h2 : ¬ S b i := fun h2 => hab (u.injective (h1.symm.trans h2))
        simp [h2]
      · simp [h1]
    rw [Frame.partSum, Frame.partSum, F.diag_mul]
    exact (congrArg F.diag h1).trans (by rw [F.diag_const, zero_smul])
  · simp only [Frame.partSum, Frame.diag]
    rw [sum_comm, ← F.sum_eq]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_smul, sum_eq_single (u.symm ⟦i⟧)]
    · simp [S]
    · intro b _ hb
      exact ite_eq_right fun h : ⟦i⟧ = u b => hb (by rw [h, Equiv.symm_apply_apply])
    · simp
  · intro a
    obtain ⟨i, hi⟩ := Quotient.exists_rep (u a)
    have : Nontrivial (Face (hc a).idem) :=
      ⟨(F.part (S a)).c ⟨i, hi⟩, 0, ((F.part (S a)).prim _).ne_zero⟩
    refine isSimple_of_connected (F.part (S a)) fun i j => ?_
    have h1 : ∀ k, Relation.ReflTransGen F.Linked i k → ∀ hk : S a k,
        Relation.ReflTransGen (F.part (S a)).Linked i ⟨k, hk⟩ := fun k h => by
      induction h with
      | refl => exact fun _ => .refl
      | @tail k l _ hkl ih =>
        intro hl
        exact (ih ((hS a k l hkl).2 hl)).tail (F.part_linked (S a) hkl)
    exact h1 j (Quotient.exact (i.2.trans j.2.symm)) j.2

section SimpleDecomp

variable {κ : Type*} [Fintype κ] (D : SimpleDecomp J κ)

omit [FiniteDimensional ℝ J] [TraceForm J] in
lemma SimpleDecomp.sum_mul (x : J) : ∑ a, D.z a ∘ⱼ x = x := by
  rw [← LinearMap.sum_apply, ← map_sum, D.sum_eq, e_jmul]

omit [FiniteDimensional ℝ J] [TraceForm J] in
lemma SimpleDecomp.mul_incl_ne {a b : κ} (h : a ≠ b) (y : Face (D.central b).idem) :
    D.z a ∘ⱼ Face.incl _ y = 0 := by
  rw [← Face.mul_incl _ y, (D.central a).mul, D.orth a b h, map_zero, LinearMap.zero_apply]

/-- `J` is isomorphic to the direct sum of the algebras `V_1(z_a)`, by `x ↦ (z_a ∘ x)_a`. -/
noncomputable def SimpleDecomp.iso : JIso J (PiLp 2 fun a => Face (D.central a).idem) where
  val :=
    { toFun := fun x => WithLp.toLp 2 fun a => Face.mk _ (D.z a ∘ⱼ x) ((D.central a).mul_self x)
      map_add' := fun x y => PiLp.ext fun a => Face.incl_injective _ (by simp)
      map_smul' := fun t x => PiLp.ext fun a => Face.incl_injective _ (by simp)
      invFun := fun y => ∑ a, Face.incl _ (y a)
      left_inv := fun x => D.sum_mul x
      right_inv := fun y => PiLp.ext fun a => Face.incl_injective _ (by
        change D.z a ∘ⱼ ∑ b, Face.incl _ (y b) = Face.incl _ (y a)
        rw [map_sum, sum_eq_single a, Face.mul_incl]
        · exact fun b _ h => D.mul_incl_ne h.symm _
        · simp) }
  property x y := PiLp.ext fun a => Face.incl_injective _ (by
    change D.z a ∘ⱼ (x ∘ⱼ y) = (D.z a ∘ⱼ x) ∘ⱼ (D.z a ∘ⱼ y)
    rw [(D.central a).mul, ← (D.central a).mul', (D.central a).mul, (D.central a).mul_self])

omit [FiniteDimensional ℝ J] [TraceForm J] in
lemma SimpleDecomp.incl_iso (x : J) (a : κ) : Face.incl _ (D.iso.1 x a) = D.z a ∘ⱼ x := rfl

end SimpleDecomp

/-! ### Isomorphisms between direct sums of simple algebras -/

section Pi

variable {κ κ' : Type*} [Fintype κ] [Fintype κ'] {K : κ → Type*} {K' : κ' → Type*}
  [∀ a, NormedAddCommGroup (K a)] [∀ a, InnerProductSpace ℝ (K a)] [∀ a, EuclideanJordan (K a)]
  [∀ a, NormedAddCommGroup (K' a)] [∀ a, InnerProductSpace ℝ (K' a)]
  [∀ a, EuclideanJordan (K' a)]

/-- A bijection of the index sets and isomorphisms of the summands give an isomorphism of the direct
sums. -/
noncomputable def JIso.piCongr (τ : κ ≃ κ') (f : ∀ p, JIso (K p) (K' (τ p))) :
    JIso (PiLp 2 K) (PiLp 2 K') where
  val := (WithLp.linearEquiv 2 ℝ (∀ a, K a)).trans <|
    (LinearEquiv.piCongrRight fun p => (f p).1).trans <|
    (LinearEquiv.piCongrLeft ℝ K' τ).trans (WithLp.linearEquiv 2 ℝ (∀ a, K' a)).symm
  property x y := PiLp.ext fun q => by
    obtain ⟨p, rfl⟩ := τ.surjective q
    rw [pi_mul_apply]
    have h : ∀ z : PiLp 2 K, (Equiv.piCongrLeft K' τ) (fun p => (f p).1 (z p)) (τ p) =
        (f p).1 (z p) := fun z => Equiv.piCongrLeft_apply_apply K' τ (fun p => (f p).1 (z p)) p
    exact (h (x ∘ⱼ y)).trans (((f p).map_mul _ _).trans
      (congrArg₂ (fun u v => u ∘ⱼ v) (h x) (h y)).symm)

lemma JIso.piCongr_apply (τ : κ ≃ κ') (f : ∀ p, JIso (K p) (K' (τ p))) (x : PiLp 2 K) (p : κ) :
    (JIso.piCongr τ f).1 x (τ p) = (f p).1 (x p) :=
  Equiv.piCongrLeft_apply_apply K' τ (fun p => (f p).1 (x p)) p

variable [DecidableEq κ] [DecidableEq κ']

lemma mul_single (z : PiLp 2 K) (p : κ) (x : K p) :
    z ∘ⱼ (single p x : PiLp 2 K) = single p (z p ∘ⱼ x) := by
  ext q
  rcases eq_or_ne q p with rfl | h
  · simp
  · rw [pi_mul_apply, single_ne h, single_ne h, map_zero]

omit [Fintype κ] [∀ a, InnerProductSpace ℝ (K a)] [∀ a, EuclideanJordan (K a)] in
lemma single_injective (p : κ) : Function.Injective (single p : K p → PiLp 2 K) := fun x y h => by
  have := congrArg (fun z : PiLp 2 K => z p) h
  simpa using this

lemma JIso.piCongr_single (τ : κ ≃ κ') (f : ∀ p, JIso (K p) (K' (τ p))) (p : κ) (x : K p) :
    (JIso.piCongr τ f).1 (single p x) = single (τ p) ((f p).1 x) := by
  refine PiLp.ext fun q => ?_
  obtain ⟨r, rfl⟩ := τ.surjective q
  rw [JIso.piCongr_apply]
  rcases eq_or_ne r p with rfl | h
  · rw [single_same, single_same]
  · rw [single_ne h, single_ne (τ.injective.ne h), map_zero]

omit [DecidableEq κ'] in
/-- An isomorphism between two summands extends to an automorphism of the direct sum. -/
lemma JIso.exists_extend {a b : κ} (ψ : JIso (K a) (K b)) :
    ∃ φ : JIso (PiLp 2 K) (PiLp 2 K), ∀ x, φ.1 (single a x) = single b (ψ.1 x) := by
  have h : ∀ p, ∃ f : JIso (K p) (K (Equiv.swap a b p)), ∀ (h : p = a) (x : K a),
      (single (Equiv.swap a b p) (f.1 (h ▸ x)) : PiLp 2 K) = single b (ψ.1 x) := fun p => by
    rcases eq_or_ne p a with rfl | hpa
    · have h1 : Equiv.swap p b p = b := Equiv.swap_apply_left _ _
      revert h1
      generalize Equiv.swap p b p = q
      rintro rfl
      exact ⟨ψ, fun _ _ => rfl⟩
    · have h1 : Nonempty (JIso (K p) (K (Equiv.swap a b p))) := by
        rcases eq_or_ne p b with rfl | hpb
        · rw [Equiv.swap_apply_right]; exact ⟨ψ.symm⟩
        · rw [Equiv.swap_apply_of_ne_of_ne hpa hpb]; exact ⟨JIso.refl _⟩
      exact ⟨h1.some, fun h => (hpa h).elim⟩
  choose f hf using h
  exact ⟨JIso.piCongr (Equiv.swap a b) f, fun x => by rw [JIso.piCongr_single, hf a rfl x]⟩

/-- An isomorphism between direct sums of simple algebras maps every summand isomorphically onto a
summand. -/
theorem JIso.map_single (hK : ∀ a, IsSimple (K a)) (hK' : ∀ a, IsSimple (K' a))
    (φ : JIso (PiLp 2 K) (PiLp 2 K')) (p : κ) :
    ∃ (q : κ') (f : JIso (K p) (K' q)), ∀ x, φ.1 (single p x) = single q (f.1 x) := by
  have := (hK p).1
  -- the components of `φ` on the summand
  let A : ∀ q, K p →ₗ[ℝ] K' q := fun q =>
    { toFun := fun x => φ.1 (single p x) q
      map_add' := fun x y => by rw [single_add, map_add]; rfl
      map_smul' := fun t x => by
        have : (single p (t • x) : PiLp 2 K) = t • single p x := by
          ext r; rcases eq_or_ne r p with rfl | h
          · simp
          · rw [single_ne h, PiLp.smul_apply, single_ne h, smul_zero]
        rw [this, map_smul]; rfl }
  have hA : ∀ q x, A q x = φ.1 (single p x) q := fun _ _ => rfl
  have hmul : ∀ q x y, A q (x ∘ⱼ y) = A q x ∘ⱼ A q y := fun q x y => by
    rw [hA, ← single_mul_single, φ.map_mul]; rfl
  have hker : ∀ q, LinearMap.ker (A q) = ⊥ ∨ LinearMap.ker (A q) = ⊤ := fun q =>
    (hK p).2 _ fun x y hy => by
      rw [LinearMap.mem_ker] at hy ⊢
      rw [hmul, hy, map_zero]
  have hran : ∀ q, LinearMap.range (A q) = ⊥ ∨ LinearMap.range (A q) = ⊤ := fun q =>
    (hK' q).2 _ fun y z hz => by
      obtain ⟨x, rfl⟩ := hz
      refine ⟨(φ.symm.1 (single q y)) p ∘ⱼ x, ?_⟩
      rw [hA, ← mul_single, φ.map_mul, φ.apply_symm_apply, pi_mul_apply, single_same]; rfl
  obtain ⟨q, hq⟩ : ∃ q, A q e ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : φ.1 (single p e) = 0 := PiLp.ext h
    rw [LinearEquiv.map_eq_zero_iff, ← single_zero (J := K) p] at h1
    exact e_ne_zero (single_injective p h1)
  have hinj : Function.Injective (A q) := by
    refine LinearMap.ker_eq_bot.1 ((hker q).resolve_right fun h => hq ?_)
    exact LinearMap.mem_ker.1 (by rw [h]; trivial)
  have hsur : Function.Surjective (A q) := by
    refine LinearMap.range_eq_top.1 ((hran q).resolve_left fun h => hq ?_)
    exact (Submodule.mem_bot ℝ).1 (h ▸ LinearMap.mem_range_self (A q) e)
  let f : JIso (K p) (K' q) := ⟨LinearEquiv.ofBijective (A q) ⟨hinj, hsur⟩, hmul q⟩
  refine ⟨q, f, fun x => PiLp.ext fun r => ?_⟩
  rcases eq_or_ne r q with rfl | hr
  · rw [single_same]; rfl
  -- the other components vanish
  rw [single_ne hr]
  obtain ⟨u, hu⟩ := hsur e
  have h1 : φ.1 (single p ((φ.symm.1 (single q e)) p ∘ⱼ u)) = single q e := by
    rw [← mul_single, φ.map_mul, φ.apply_symm_apply, jcomm, mul_single]
    congr 1
    rw [jmul_e]; exact hu
  set v := (φ.symm.1 (single q e)) p ∘ⱼ u with hv
  have h2 : A r v = 0 := by rw [hA, h1, single_ne hr]
  have h3 : v ≠ 0 := fun h => by
    have h4 : A q v = e := by rw [hA, h1, single_same]
    rw [h, map_zero] at h4
    have := (hK' q).1
    exact e_ne_zero h4.symm
  have h4 := (hker r).resolve_left fun h => h3 (by
    have : v ∈ LinearMap.ker (A r) := h2
    rwa [h, Submodule.mem_bot] at this)
  exact LinearMap.mem_ker.1 (show x ∈ LinearMap.ker (A r) by rw [h4]; trivial)

omit [DecidableEq κ] [DecidableEq κ'] in
/-- The decomposition into simple algebras is unique: an isomorphism between two direct sums of
simple algebras is a bijection of the summands together with isomorphisms of the summands. -/
theorem JIso.exists_equiv (hK : ∀ a, IsSimple (K a)) (hK' : ∀ a, IsSimple (K' a))
    (φ : JIso (PiLp 2 K) (PiLp 2 K')) :
    ∃ (τ : κ ≃ κ') (f : ∀ p, JIso (K p) (K' (τ p))), φ = JIso.piCongr τ f := by
  classical
  choose t f hf using φ.map_single hK hK'
  choose t' f' hf' using φ.symm.map_single hK' hK
  have h1 : ∀ p, t' (t p) = p := fun p => by
    have := (hK p).1
    by_contra h
    have h2 : φ.symm.1 (φ.1 (single p e)) = single p e := φ.symm_apply_apply _
    rw [hf, hf'] at h2
    have h3 := congrArg (fun z : PiLp 2 K => z p) h2
    simp only [single_same, single_ne (Ne.symm h)] at h3
    exact e_ne_zero h3.symm
  have h2 : ∀ q, t (t' q) = q := fun q => by
    have := (hK' q).1
    by_contra h
    have h2 : φ.1 (φ.symm.1 (single q e)) = single q e := φ.apply_symm_apply _
    rw [hf', hf] at h2
    have h3 := congrArg (fun z : PiLp 2 K' => z q) h2
    simp only [single_same, single_ne (Ne.symm h)] at h3
    exact e_ne_zero h3.symm
  refine ⟨⟨t, t', h1, h2⟩, f, JIso.ext fun x => PiLp.ext fun q => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, t p = q := ⟨t' q, h2 q⟩
  refine Eq.trans ?_ (JIso.piCongr_apply ⟨t, t', h1, h2⟩ f x p).symm
  have h3 : x = ∑ r, single r (x r) := by
    ext r
    rw [WithLp.ofLp_sum, Finset.sum_apply, sum_eq_single r, single_same]
    · exact fun b _ h => single_ne h.symm _
    · simp
  conv_lhs => rw [h3, map_sum]
  rw [WithLp.ofLp_sum, Finset.sum_apply, sum_eq_single p, hf, single_same]
  · intro b _ h
    rw [hf]
    exact single_ne (fun h' => h (by rw [← h1 b, ← h', h1])) _
  · simp

end Pi

end GibbsChart
