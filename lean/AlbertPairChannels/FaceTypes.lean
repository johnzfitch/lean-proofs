/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 4.6: the representations of the stabilizer `K` of the primitive idempotent `E 2` (in the
paper: `Spin(9)`) that occur in `V` and in `str(J)`.

They are the trivial representation, the space `W` of the traceless elements of `J₀(E 2)`, of
dimension `9`, the half-space `J_{1/2}(E 2)`, of dimension `16`, and the derivations that vanish on
`E 2`, of dimension `36`. The equivariant endomorphisms of `W` and of the half-space are the real
numbers (`tau9_real`, `tau16_real`), and there are no equivariant maps between different ones.

An equivariant map into `W` is determined by its product with the vector `w0 = E 0 - E 1`, and an
equivariant map into the derivations by the values of the derivations at `w0`, because `K` is
transitive on the lines of `W` (`to_vec`, `to_adj`). These data are invariant under the stabilizer
of the frame, so they are known from `Restriction.lean` up to a few numbers, and an element of `K`
that interchanges `E 0` and `E 1` gives the relations between them.
-/
import AlbertPairChannels.FrameCounts
import AlbertPairChannels.FaceGroup

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J TensorProduct Representation
open LinearMap (adjoint)
open scoped RealInnerProductSpace

/-! ### The four representations -/

/-- The stabilizer of the primitive idempotent `E 2`. -/
noncomputable abbrev KF : Subgroup F4 := stF (E 2)

lemma prim_E2 : IsPrimitive (E 2) := isFrame_E.prim 2

lemma frame_le_face : FrameAut ≤ KF := fun _ hg => mem_FrameAut.1 hg 2

/-- The restriction of a representation of `F₄` to the stabilizer `K` of `E 2`. -/
noncomputable abbrev resK {A : Type*} [AddCommGroup A] [Module ℝ A] (ρ : Representation ℝ F4 A) :
    Representation ℝ KF A := ρ.comp KF.subtype

/-- The traceless part of `J₀(E 2)` as a subrepresentation. -/
noncomputable def WS : Subrepresentation (resK rhoJ) where
  toSubmodule := W0 (E 2)
  apply_mem_toSubmodule g x hx := (stF_mem g.2).2.1 x hx

/-- The half-space as a subrepresentation. -/
noncomputable def HS : Subrepresentation (resK rhoJ) where
  toSubmodule := Jh (E 2)
  apply_mem_toSubmodule g x hx := (stF_mem g.2).2.2 x hx

/-- The derivations that vanish on `E 2` as a subrepresentation. -/
noncomputable def DS : Subrepresentation (resK rhoD) where
  toSubmodule := (derStab (E 2)).toSubmodule
  apply_mem_toSubmodule g D hD := by
    change g.1 (D.1 (g.1⁻¹ (E 2))) = 0
    rw [show g.1⁻¹ (E 2) = E 2 from inv_mem g.2, show D.1 (E 2) = 0 from hD, F4.map_zero]

/-- The trivial representation of `K`. -/
noncomputable def tau1 : Representation ℝ KF ℝ := Representation.trivial ℝ KF ℝ
/-- The action of `K` on `W`, of dimension `9`. -/
noncomputable abbrev tau9 : Representation ℝ KF WS.toSubmodule := WS.toRepresentation
/-- The action of `K` on the half-space, of dimension `16`. -/
noncomputable abbrev tau16 : Representation ℝ KF HS.toSubmodule := HS.toRepresentation
/-- The action of `K` on the derivations that vanish on `E 2`, of dimension `36`. -/
noncomputable abbrev tau36 : Representation ℝ KF DS.toSubmodule := DS.toRepresentation

lemma resK_ortho {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {ρ : Representation ℝ F4 A} (h : IsOrtho ρ) : IsOrtho (resK ρ) := fun g => h g.1

lemma tau1_ortho : IsOrtho tau1 := fun _ _ _ => rfl
lemma tau9_ortho : IsOrtho tau9 := (resK_ortho rhoJ_ortho).sub WS
lemma tau16_ortho : IsOrtho tau16 := (resK_ortho rhoJ_ortho).sub HS
lemma tau36_ortho : IsOrtho tau36 := (resK_ortho rhoD_ortho).sub DS

/-! ### Elements of `W` and of the half-space -/

/-- The vector `E 0 - E 1`. -/
noncomputable def w0 : WS.toSubmodule := ⟨blk 1 (-1) 0, blk_mem_W0 1 0⟩

/-- The off-diagonal elements of `W`. -/
noncomputable def c2 (z : Oct) : WS.toSubmodule :=
  ⟨cell 2 z, mem_W0.2 ⟨J.ext (fun i => by rw [dg_E_mul]; simp) fun i => by
    rw [en_E_mul, en_cell]; split_ifs <;> simp_all, by rw [tr_eq]; simp⟩⟩

lemma cell_mem_Jh {k : Fin 3} (hk : k ≠ 2) (a : Oct) : cell k a ∈ Jh (E 2) :=
  mem_Jh.2 (by
    have h := E_mul_Oc (k := k) ⟨a, rfl⟩ 2
    rwa [ite_eq_right (Ne.symm hk)] at h)

/-- The elements of the half-space with one entry. -/
noncomputable def v0 (a : Oct) : HS.toSubmodule := ⟨cell 0 a, cell_mem_Jh (by decide) a⟩
/-- The elements of the half-space with one entry. -/
noncomputable def v1 (a : Oct) : HS.toSubmodule := ⟨cell 1 a, cell_mem_Jh (by decide) a⟩

lemma coe_w0 : (w0 : J) = blk 1 (-1) 0 := rfl
lemma coe_c2 (z : Oct) : (c2 z : J) = cell 2 z := rfl
lemma coe_v0 (z : Oct) : (v0 z : J) = cell 0 z := rfl
lemma coe_v1 (z : Oct) : (v1 z : J) = cell 1 z := rfl

lemma w0_eq : (w0 : J) = E 0 - E 1 := J.ext (fun i => by
  rw [coe_w0]; fin_cases i <;> simp [blk, dg_E, sub_eq_add_neg]) fun i => by
  rw [coe_w0]; fin_cases i <;> simp [blk, en_E, sub_eq_add_neg]

lemma W_split (x : WS.toSubmodule) : ∃ (t : ℝ) (z : Oct), x = t • w0 + c2 z := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨h1, h2⟩ := mem_W0.1 hx
  obtain ⟨h3, h4, h5⟩ := mem_J0_E.1 (mem_J0.2 h1)
  refine ⟨x.dg 0, x.en 2, Subtype.ext (J.ext (fun i => ?_) fun i => ?_)⟩
  · change x.dg i = (x.dg 0 • (w0 : J) + cell 2 (x.en 2)).dg i
    rw [tr_eq, h3, add_zero] at h2
    rw [J.dg_add, J.dg_smul, dg_cell, coe_w0]
    fin_cases i
    · simp [blk]
    · simp [blk]; linarith
    · simp [blk, h3]
  · change x.en i = (x.dg 0 • (w0 : J) + cell 2 (x.en 2)).en i
    rw [J.en_add, J.en_smul, en_cell, coe_w0]
    fin_cases i
    · simp [blk, h4]
    · simp [blk, h5]
    · simp [blk]

lemma H_split (x : HS.toSubmodule) : ∃ a b : Oct, x = v0 a + v1 b := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨h1', h2⟩ := mem_Jh_E.1 hx
  refine ⟨x.en 0, x.en 1, Subtype.ext (J.ext (fun i => ?_) fun i => ?_)⟩
  · change x.dg i = (cell 0 (x.en 0) + cell 1 (x.en 1)).dg i
    rw [h1', J.dg_add, dg_cell, dg_cell, add_zero]
  · change x.en i = (cell 0 (x.en 0) + cell 1 (x.en 1)).en i
    rw [J.en_add, en_cell, en_cell]
    fin_cases i
    · simp
    · simp
    · simp [h2]

lemma inner_w0 : ⟪w0, w0⟫ = 2 := by
  change ⟪(w0 : J), w0⟫ = 2
  rw [coe_w0, inner_blk, inn_zero_left]; norm_num

lemma inner_w0_c2 (z : Oct) : ⟪w0, c2 z⟫ = 0 := by
  change ⟪(w0 : J), cell 2 z⟫ = 0
  rw [w0_eq, inner_sub_left, inner_E_dg, inner_E_dg, dg_cell, dg_cell, sub_zero]

lemma inner_c2 (a b : Oct) : ⟪c2 a, c2 b⟫ = 2 * inn a b := inner_cell 2 a b
lemma inner_v0 (a b : Oct) : ⟪v0 a, v0 b⟫ = 2 * inn a b := inner_cell 0 a b
lemma inner_v1 (a b : Oct) : ⟪v1 a, v1 b⟫ = 2 * inn a b := inner_cell 1 a b

/-! ### Elements of the stabilizer -/

/-- The rotation by a quarter turn in the plane of two orthogonal vectors. -/
lemma exists_turn {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {u v : X} (hu : u ≠ 0) (hn : ‖u‖ = ‖v‖) (h : ⟪u, v⟫ = 0) :
    ∃ T : X ≃ₗᵢ[ℝ] X, idet T = 1 ∧ T u = -v ∧ T v = u := by
  have hd : u - v ≠ 0 := fun h' => by
    rw [← sub_eq_zero.1 h'] at h
    exact hu (inner_self_eq_zero.1 h)
  have h1 : hyp (u - v) u = v := Submodule.reflection_sub hn
  have h2 : hyp (u - v) v = u := by
    nth_rw 2 [← h1]; exact Submodule.reflection_reflection _ _
  refine ⟨hyp (u - v) * hyp u, ?_, ?_, ?_⟩
  · rw [idet_mul, idet_hyp hd, idet_hyp hu]; norm_num
  · change hyp (u - v) (hyp u u) = _
    rw [hyp_self, map_neg, h1]
  · change hyp (u - v) (hyp u v) = _
    rw [hyp_of_orth h, h2]

/-- Every line of `X` contains the image of `u` under a rotation. -/
lemma exists_turn_line {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] (h2 : 2 ≤ Module.finrank ℝ X) {u : X} (hu : u ≠ 0) (y : X) :
    ∃ T : X ≃ₗᵢ[ℝ] X, idet T = 1 ∧ ∃ t : ℝ, y = t • T u := by
  by_cases hy : y = 0
  · exact ⟨1, idet_one, 0, by rw [hy, zero_smul]⟩
  have h1 : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have h3 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  obtain ⟨T, hT, hT'⟩ := exists_rotation h2 (x := u) (y := (‖u‖ / ‖y‖) • y) (by
    rw [norm_smul, norm_div, norm_norm, norm_norm, div_mul_cancel₀ _ h3])
  exact ⟨T, hT, ‖y‖ / ‖u‖, by
    rw [hT', smul_smul, div_mul_div_comm, mul_comm ‖y‖, div_self (mul_ne_zero h1 h3), one_smul]⟩

lemma w0_ne_zero : w0 ≠ 0 := fun h => by
  have h2 := inner_w0
  rw [h, inner_zero_left] at h2; norm_num at h2

/-- `K` is transitive on the lines of `W`. -/
lemma exists_move (y : WS.toSubmodule) : ∃ (g : KF) (t : ℝ), y = t • tau9 g w0 := by
  obtain ⟨T, hT, t, ht⟩ := exists_turn_line (X := W0 (E 2)) (two_le_finrank prim_E2) w0_ne_zero y
  obtain ⟨g, hg⟩ := exists_resW prim_E2 hT
  refine ⟨g, t, ht.trans ?_⟩
  rw [← hg]; rfl

/-- The rotation by a quarter turn in a plane of `W`. -/
lemma exists_quarter : ∃ r : KF, tau9 r w0 = -c2 1 ∧ tau9 r (c2 1) = w0 := by
  have hn : ‖w0‖ = ‖c2 1‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_w0, inner_c2, inn_self, normSq_one']; norm_num
  obtain ⟨T, hT, h1, h2⟩ := exists_turn (X := W0 (E 2)) w0_ne_zero hn (inner_w0_c2 1)
  obtain ⟨r, hr⟩ := exists_resW prim_E2 hT
  rw [← hr] at h1 h2
  exact ⟨r, h1, h2⟩

/-- An element of `K` that interchanges `E 0` and `E 1`. -/
lemma exists_flip : ∃ s : KF, tau9 s w0 = -w0 ∧ tau9 s (c2 1) = -c2 1 ∧
    (∀ a, ∃ b, tau16 s (v0 a) = v1 b) ∧ ∀ a, ∃ b, tau16 s (v1 a) = v0 b := by
  obtain ⟨r, hr1, hr2⟩ := exists_quarter
  have e1 : tau9 (r * r) w0 = -w0 := by
    rw [map_mul, Module.End.mul_apply, hr1, map_neg, hr2]
  have e2 : tau9 (r * r) (c2 1) = -c2 1 := by rw [map_mul, Module.End.mul_apply, hr2, hr1]
  have e3 : (r * r).1 (E 2) = E 2 := (r * r).2
  have e4 : (r * r).1 (E 0 - E 1) = E 1 - E 0 := by
    have h := congrArg Subtype.val e1
    change (r * r).1 (w0 : J) = -(w0 : J) at h
    rw [w0_eq] at h; rw [h]; abel
  have e5 : (r * r).1 (E 0 + E 1) = E 0 + E 1 := by
    have h : E 0 + E 1 = 1 - E 2 := by
      rw [← isFrame_E.sum, Fin.sum_univ_three]; abel
    rw [h, F4.map_sub, F4.map_one, e3]
  have e6 : (r * r).1 (E 0) = E 1 := by
    have h : E 0 = (1 / 2 : ℝ) • (E 0 + E 1) + (1 / 2 : ℝ) • (E 0 - E 1) := by module
    nth_rw 1 [h]
    rw [F4.map_add, F4.map_smul, F4.map_smul, e4, e5]; module
  have e7 : (r * r).1 (E 1) = E 0 := by
    have h : E 1 = (1 / 2 : ℝ) • (E 0 + E 1) - (1 / 2 : ℝ) • (E 0 - E 1) := by module
    nth_rw 1 [h]
    rw [F4.map_sub, F4.map_smul, F4.map_smul, e4, e5]; module
  refine ⟨r * r, e1, e2, fun a => ?_, fun a => ?_⟩
  · obtain ⟨x, y, hxy⟩ := H_split (tau16 (r * r) (v0 a))
    have h : E 0 * cell 0 a = 0 := by
      have h := E_mul_Oc (k := 0) (x := cell 0 a) ⟨a, rfl⟩ 0
      rwa [ite_eq_left rfl, zero_smul] at h
    have h2 := congrArg (r * r).1 h
    have h3 : (r * r).1 (cell 0 a) = cell 0 x + cell 1 y := congrArg Subtype.val hxy
    rw [F4.map_mul, e6, h3, F4.map_zero] at h2
    have h4 := congrArg (fun x => x.en 0) h2
    simp only [en_E_mul, J.en_add, en_cell, en_zero] at h4
    have h5 : x = 0 := by simpa using h4
    refine ⟨y, hxy.trans ?_⟩
    rw [h5]
    refine Subtype.ext ?_
    change cell 0 0 + cell 1 y = cell 1 y
    rw [show cell 0 (0 : Oct) = 0 from map_zero (cellL 0), zero_add]
  · obtain ⟨x, y, hxy⟩ := H_split (tau16 (r * r) (v1 a))
    have h : E 1 * cell 1 a = 0 := by
      have h := E_mul_Oc (k := 1) (x := cell 1 a) ⟨a, rfl⟩ 1
      rwa [ite_eq_left rfl, zero_smul] at h
    have h2 := congrArg (r * r).1 h
    have h3 : (r * r).1 (cell 1 a) = cell 0 x + cell 1 y := congrArg Subtype.val hxy
    rw [F4.map_mul, e7, h3, F4.map_zero] at h2
    have h4 := congrArg (fun x => x.en 1) h2
    simp only [en_E_mul, J.en_add, en_cell, en_zero] at h4
    have h5 : y = 0 := by simpa using h4
    refine ⟨x, hxy.trans ?_⟩
    rw [h5]
    refine Subtype.ext ?_
    change cell 0 x + cell 1 0 = cell 0 x
    rw [show cell 1 (0 : Oct) = 0 from map_zero (cellL 1), add_zero]

/-- The elements of the frame stabilizer, as elements of `K`. -/
lemma frame_act {f : F4} {A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)} (h : IsFr f A) : ∃ g : KF,
    tau9 g w0 = w0 ∧ (∀ z, tau9 g (c2 z) = c2 (A 2 z)) ∧ (∀ z, tau16 g (v0 z) = v0 (A 0 z)) ∧
    ∀ z, tau16 g (v1 z) = v1 (A 1 z) := by
  refine ⟨⟨f, frame_le_face h.mem⟩, Subtype.ext ?_, fun z => Subtype.ext (h.map_cell 2 z),
    fun z => Subtype.ext (h.map_cell 0 z), fun z => Subtype.ext (h.map_cell 1 z)⟩
  change f (w0 : J) = w0
  rw [w0_eq, F4.map_sub, h.map_E, h.map_E]

/-- A derivation that vanishes on `E 2` is determined by its values on `W`. -/
lemma DS_ext {D D' : DS.toSubmodule} (h : ∀ x : WS.toSubmodule, D.1.1 (x : J) = D'.1.1 (x : J)) :
    D = D' := by
  have h1 : (D - D').1 = 0 := derStab_eq_zero prim_E2 (D - D').2 fun x hx => by
    change D.1.1 x - D'.1.1 x = 0
    rw [h ⟨x, hx⟩, sub_self]
  exact sub_eq_zero.1 (Subtype.ext h1)

/-- The value of a derivation at a vector of `W`. -/
noncomputable def evW (D : DS.toSubmodule) (x : WS.toSubmodule) : WS.toSubmodule :=
  ⟨D.1.1 (x : J), (derStab_mem D.2).2.1 _ x.2⟩

lemma evW_map (g : KF) (D : DS.toSubmodule) (x : WS.toSubmodule) :
    evW (tau36 g D) (tau9 g x) = tau9 g (evW D x) := Subtype.ext (by
  change g.1 (D.1.1 (g.1⁻¹ (g.1 (x : J)))) = g.1 (D.1.1 (x : J))
  rw [F4.inv_apply])

lemma evW_add (D : DS.toSubmodule) (x y : WS.toSubmodule) : evW D (x + y) = evW D x + evW D y :=
  Subtype.ext (map_add D.1.1 (x : J) (y : J))
lemma evW_smul (D : DS.toSubmodule) (r : ℝ) (x : WS.toSubmodule) : evW D (r • x) = r • evW D x :=
  Subtype.ext (map_smul D.1.1 r (x : J))
lemma add_evW (D D' : DS.toSubmodule) (x : WS.toSubmodule) :
    evW (D + D') x = evW D x + evW D' x := rfl
lemma smul_evW (D : DS.toSubmodule) (r : ℝ) (x : WS.toSubmodule) :
    evW (r • D) x = r • evW D x := rfl

lemma inner_evW (D : DS.toSubmodule) (x y : WS.toSubmodule) : ⟪evW D x, y⟫ = -⟪x, evW D y⟫ :=
  DerJ.inner_left D.1.2 (x : J) (y : J)

lemma evW_ext {D : DS.toSubmodule} (h : ∀ x, evW D x = 0) : D = 0 :=
  DS_ext fun x => congrArg Subtype.val (h x)

/-- The element of the center that changes the sign of the half-space. -/
lemma exists_odd : ∃ z : KF, (∀ x, tau9 z x = x) ∧ (∀ x, tau16 z x = -x) ∧
    ∀ x, tau36 z x = x := by
  have h1 : ∀ x, tau9 (zF prim_E2) x = x := fun x => Subtype.ext (zF_J0 prim_E2 x.2.1)
  refine ⟨zF prim_E2, h1, fun x => Subtype.ext (zF_Jh prim_E2 x.2), fun D => ?_⟩
  refine DS_ext fun x => ?_
  have h2 := evW_map (zF prim_E2) D x
  rw [h1, h1] at h2
  exact congrArg Subtype.val h2

/-- The diagonal matrix with entries `1, -1, -1` acts on `W` and the half-space by signs. -/
lemma exists_signs : ∃ g : KF, tau9 g w0 = w0 ∧ (∀ z, tau9 g (c2 z) = -c2 z) ∧
    (∀ z, tau16 g (v0 z) = v0 z) ∧ ∀ z, tau16 g (v1 z) = -v1 z := by
  obtain ⟨f, A, hf, h⟩ := exists_sign 0
  obtain ⟨g, g1, g2, g3, g4⟩ := frame_act hf
  have e0 : ∀ z, A 0 z = z := fun z => by rw [h]; simp [sgn]
  have e1 : ∀ z, A 1 z = -z := fun z => by rw [h]; simp [sgn]
  have e2 : ∀ z, A 2 z = -z := fun z => by rw [h]; simp [sgn]
  refine ⟨g, g1, fun z => ?_, fun z => by rw [g3, e0], fun z => ?_⟩
  · rw [g2, e2]; exact Subtype.ext ((cellL 2).map_neg z)
  · rw [g4, e1]; exact Subtype.ext ((cellL 1).map_neg z)

/-! ### Equivariant maps into `W` and into the derivations -/

section maps

variable {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B]
  [InnerProductSpace ℝ B] {a : Representation ℝ KF A} {b : Representation ℝ KF B}

lemma inter_inv (f : IntertwiningMap a b) (g : KF) (x : A) : f x = b g (f (a g⁻¹ x)) := by
  rw [← IntertwiningMap.isIntertwining, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
    map_one, Module.End.one_apply]

lemma inter_tmul {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    {c : Representation ℝ KF C} (f : IntertwiningMap (a.tprod b) c) (g : KF) (x : A) (y : B) :
    f (a g x ⊗ₜ b g y) = c g (f (x ⊗ₜ y)) := by
  rw [← IntertwiningMap.isIntertwining, tprod_apply, map_tmul]

/-- An equivariant map into `W` is determined by its product with `w0`. -/
lemma to_vec (f : IntertwiningMap a tau9) (h : ∀ x, ⟪w0, f x⟫ = 0) : f = 0 := by
  refine IntertwiningMap.ext (LinearMap.ext fun x => ext_inner_left ℝ fun y => ?_)
  obtain ⟨g, t, rfl⟩ := exists_move y
  change ⟪t • tau9 g w0, f x⟫ = ⟪t • tau9 g w0, 0⟫
  rw [inter_inv f g x, real_inner_smul_left, tau9_ortho, h, mul_zero, inner_zero_right]

/-- An equivariant map into the derivations is determined by the values at `w0`. -/
lemma to_adj (f : IntertwiningMap a tau36) (h : ∀ x, evW (f x) w0 = 0) : f = 0 := by
  refine IntertwiningMap.ext (LinearMap.ext fun x => evW_ext fun y => ?_)
  obtain ⟨g, t, rfl⟩ := exists_move y
  change evW (f x) (t • tau9 g w0) = 0
  rw [inter_inv f g x, evW_smul, evW_map, h, map_zero, smul_zero]

end maps

/-- A form on `W` that is invariant under the stabilizer of the frame has two coefficients. -/
lemma form_vec (B : WS.toSubmodule →ₗ[ℝ] WS.toSubmodule →ₗ[ℝ] ℝ)
    (hinv : ∀ g, tau9 g w0 = w0 → ∀ x y, B (tau9 g x) (tau9 g y) = B x y) (e1 : B w0 w0 = 0)
    (e2 : B (c2 1) (c2 1) = 0) (x y : WS.toSubmodule) : B x y = 0 := by
  obtain ⟨g, g1, g2, -⟩ := exists_signs
  have e3 : ∀ z, B w0 (c2 z) = 0 := fun z => by
    have h := hinv g g1 w0 (c2 z)
    rw [g1, g2, map_neg] at h; linarith
  have e4 : ∀ z, B (c2 z) w0 = 0 := fun z => by
    have h := hinv g g1 (c2 z) w0
    rw [g1, g2, map_neg, LinearMap.neg_apply] at h; linarith
  have c2a : ∀ a b, c2 (a + b) = c2 a + c2 b := fun a b => Subtype.ext (cell_add 2 a b)
  have c2s : ∀ (r : ℝ) a, c2 (r • a) = r • c2 a := fun r a => Subtype.ext (cell_smul 2 r a)
  have e5 := bilin_eq 2 (fun a b => B (c2 a) (c2 b))
    (fun r a b => by rw [c2s, map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun a b c => by rw [c2a, map_add]) (fun r a b => by rw [c2s, map_smul, smul_eq_mul])
    (fun f A hf a b => by
      obtain ⟨g, g1, g2, -⟩ := frame_act hf
      rw [← g2, ← g2, hinv g g1])
  obtain ⟨t, z, rfl⟩ := W_split x
  obtain ⟨t', z', rfl⟩ := W_split y
  have e6 : ∀ a b, B (c2 a) (c2 b) = 0 := fun a b => (e5 a b).trans (by rw [e2, zero_mul])
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, e1, e3, e4, e6,
    smul_zero, add_zero]

/-- A form on the half-space that is invariant under the stabilizer of the frame has two
coefficients. -/
lemma form_spin (B : HS.toSubmodule →ₗ[ℝ] HS.toSubmodule →ₗ[ℝ] ℝ)
    (hinv : ∀ g, tau9 g w0 = w0 → ∀ x y, B (tau16 g x) (tau16 g y) = B x y)
    (e1 : B (v0 1) (v0 1) = 0) {b : Oct} (hb : inn b b ≠ 0) (e2 : B (v1 b) (v1 b) = 0)
    (x y : HS.toSubmodule) : B x y = 0 := by
  obtain ⟨g, g1, -, g3, g4⟩ := exists_signs
  have e3 : ∀ z z', B (v0 z) (v1 z') = 0 := fun z z' => by
    have h := hinv g g1 (v0 z) (v1 z')
    rw [g3, g4, map_neg] at h; linarith
  have e4 : ∀ z z', B (v1 z) (v0 z') = 0 := fun z z' => by
    have h := hinv g g1 (v1 z) (v0 z')
    rw [g3, g4, map_neg, LinearMap.neg_apply] at h; linarith
  have h0a : ∀ a b, v0 (a + b) = v0 a + v0 b := fun a b => Subtype.ext (cell_add 0 a b)
  have h0s : ∀ (r : ℝ) a, v0 (r • a) = r • v0 a := fun r a => Subtype.ext (cell_smul 0 r a)
  have h1a : ∀ a b, v1 (a + b) = v1 a + v1 b := fun a b => Subtype.ext (cell_add 1 a b)
  have h1s : ∀ (r : ℝ) a, v1 (r • a) = r • v1 a := fun r a => Subtype.ext (cell_smul 1 r a)
  have e5 := bilin_eq 0 (fun a b => B (v0 a) (v0 b))
    (fun r a b => by rw [h0s, map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun a b c => by rw [h0a, map_add]) (fun r a b => by rw [h0s, map_smul, smul_eq_mul])
    (fun f A hf a b => by
      obtain ⟨g, g1, -, g3, -⟩ := frame_act hf
      rw [← g3, ← g3, hinv g g1])
  have e6 := bilin_eq 1 (fun a b => B (v1 a) (v1 b))
    (fun r a b => by rw [h1s, map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun a b c => by rw [h1a, map_add]) (fun r a b => by rw [h1s, map_smul, smul_eq_mul])
    (fun f A hf a b => by
      obtain ⟨g, g1, -, -, g4⟩ := frame_act hf
      rw [← g4, ← g4, hinv g g1])
  have e7 : B (v1 1) (v1 1) = 0 := by
    have h := e6 b b
    change B (v1 b) (v1 b) = B (v1 1) (v1 1) * inn b b at h
    rw [e2] at h
    exact (mul_eq_zero.1 h.symm).resolve_right hb
  obtain ⟨p, q, rfl⟩ := H_split x
  obtain ⟨p', q', rfl⟩ := H_split y
  have e8 : ∀ a b, B (v0 a) (v0 b) = 0 := fun a b => (e5 a b).trans (by rw [e1, zero_mul])
  have e9 : ∀ a b, B (v1 a) (v1 b) = 0 := fun a b => (e6 a b).trans (by rw [e7, zero_mul])
  simp only [map_add, LinearMap.add_apply, e3, e4, e8, e9, add_zero]

/-- The image of `v0 1` under the interchange is not zero. -/
lemma flip_ne {s : KF} {b : Oct} (h : tau16 s (v0 1) = v1 b) : inn b b ≠ 0 := by
  have h2 := tau16_ortho s (v0 1) (v0 1)
  rw [h, inner_v1, inner_v0, inn_self 1, normSq_one'] at h2
  intro h3; rw [h3] at h2; norm_num at h2

/-- `W` has only real endomorphisms. -/
theorem tau9_real : IsReal tau9 := fun f => by
  set r : ℝ := ⟪f w0, w0⟫ / 2 with hr
  let B : WS.toSubmodule →ₗ[ℝ] WS.toSubmodule →ₗ[ℝ] ℝ :=
    innerₗ WS.toSubmodule ∘ₗ (f.toLinearMap - r • LinearMap.id)
  have hB : ∀ x y, B x y = ⟪f x, y⟫ - r * ⟪x, y⟫ := fun x y => by
    change ⟪f x - r • x, y⟫ = _
    rw [inner_sub_left, real_inner_smul_left]
  have hinv : ∀ (g : KF) x y, B (tau9 g x) (tau9 g y) = B x y := fun g x y => by
    rw [hB, hB, IntertwiningMap.isIntertwining, tau9_ortho, tau9_ortho]
  have e1 : B w0 w0 = 0 := by rw [hB, hr, inner_w0]; ring
  obtain ⟨q, q1, q2⟩ := exists_quarter
  have e2 : B (c2 1) (c2 1) = 0 := by rw [← hinv q, q2, e1]
  refine ⟨r, fun x => sub_eq_zero.1 (ext_inner_right ℝ fun y => ?_)⟩
  rw [inner_zero_left]
  exact form_vec B (fun g _ => hinv g) e1 e2 x y

/-- The half-space has only real endomorphisms. -/
theorem tau16_real : IsReal tau16 := fun f => by
  set r : ℝ := ⟪f (v0 1), v0 1⟫ / 2 with hr
  let B : HS.toSubmodule →ₗ[ℝ] HS.toSubmodule →ₗ[ℝ] ℝ :=
    innerₗ HS.toSubmodule ∘ₗ (f.toLinearMap - r • LinearMap.id)
  have hB : ∀ x y, B x y = ⟪f x, y⟫ - r * ⟪x, y⟫ := fun x y => by
    change ⟪f x - r • x, y⟫ = _
    rw [inner_sub_left, real_inner_smul_left]
  have hinv : ∀ (g : KF) x y, B (tau16 g x) (tau16 g y) = B x y := fun g x y => by
    rw [hB, hB, IntertwiningMap.isIntertwining, tau16_ortho, tau16_ortho]
  have e1 : B (v0 1) (v0 1) = 0 := by rw [hB, hr, inner_v0, inn_self, normSq_one']; ring
  obtain ⟨s, -, -, s3, -⟩ := exists_flip
  obtain ⟨b, hb⟩ := s3 1
  have e2 : B (v1 b) (v1 b) = 0 := by rw [← hb, hinv, e1]
  refine ⟨r, fun x => sub_eq_zero.1 (ext_inner_right ℝ fun y => ?_)⟩
  rw [inner_zero_left]
  exact form_spin B (fun g _ => hinv g) e1 (flip_ne hb) e2 x y

/-- There is no equivariant map from `W` to `ℝ`. -/
lemma vec_one (f : IntertwiningMap tau9 tau1) : f = 0 := by
  obtain ⟨s, s1, -⟩ := exists_flip
  have e : f w0 = 0 := by
    have h := IntertwiningMap.isIntertwining _ _ f s w0
    rw [s1, map_neg] at h
    change -f w0 = f w0 at h
    linarith
  refine IntertwiningMap.ext (LinearMap.ext fun y => ?_)
  obtain ⟨g, t, rfl⟩ := exists_move y
  change f (t • tau9 g w0) = 0
  rw [map_smul, IntertwiningMap.isIntertwining, e, map_zero, smul_zero]

/-- There is no equivariant map from `ℝ` to the derivations. -/
lemma one_adj (f : IntertwiningMap tau1 tau36) : f = 0 := by
  refine to_adj f fun r => ?_
  have hf : ∀ g : KF, tau36 g (f r) = f r := fun g =>
    (IntertwiningMap.isIntertwining _ _ f g r).symm
  obtain ⟨g, g1, g2, -⟩ := exists_signs
  refine ext_inner_right ℝ fun y => ?_
  obtain ⟨t, z, rfl⟩ := W_split y
  have h1 : ⟪evW (f r) w0, w0⟫ = 0 := by
    have h := inner_evW (f r) w0 w0
    rw [real_inner_comm (evW (f r) w0) w0] at h; linarith
  have h2 : ⟪evW (f r) w0, c2 z⟫ = 0 := by
    have h := tau9_ortho g (evW (f r) w0) (c2 z)
    rw [← evW_map, hf, g1, g2, inner_neg_right] at h; linarith
  rw [inner_add_right, real_inner_smul_right, h1, h2, inner_zero_left, mul_zero, add_zero]

/-- There is no equivariant map from `W` to the derivations. -/
lemma vec_adj (f : IntertwiningMap tau9 tau36) : f = 0 := by
  let B : WS.toSubmodule →ₗ[ℝ] WS.toSubmodule →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun x y => ⟪evW (f x) w0, y⟫) (fun x x' y => by rw [map_add, add_evW, inner_add_left])
    (fun r x y => by rw [map_smul, smul_evW, real_inner_smul_left, smul_eq_mul])
    (fun x y y' => inner_add_right _ _ _) (fun r x y => real_inner_smul_right _ _ _)
  have hinv : ∀ (g : KF), tau9 g w0 = w0 → ∀ x y, B (tau9 g x) (tau9 g y) = B x y :=
    fun g hg x y => by
      change ⟪evW (f (tau9 g x)) w0, tau9 g y⟫ = ⟪evW (f x) w0, y⟫
      nth_rw 1 [← hg]
      rw [IntertwiningMap.isIntertwining, evW_map, tau9_ortho]
  have e1 : B w0 w0 = 0 := by
    have h := inner_evW (f w0) w0 w0
    rw [real_inner_comm (evW (f w0) w0) w0] at h
    change ⟪evW (f w0) w0, w0⟫ = 0
    linarith
  have e3 : B w0 (c2 1) = 0 := by
    obtain ⟨g, g1, g2, -⟩ := exists_signs
    have h := hinv g g1 w0 (c2 1)
    rw [g1, g2, map_neg] at h; linarith
  obtain ⟨q, q1, q2⟩ := exists_quarter
  have e2 : B (c2 1) (c2 1) = 0 := by
    change ⟪evW (f (c2 1)) w0, c2 1⟫ = 0
    rw [← tau9_ortho q, ← evW_map, ← IntertwiningMap.isIntertwining, q2, q1, inner_evW,
      inner_neg_left, neg_neg, real_inner_comm]
    exact e3
  refine to_adj f fun x => ext_inner_right ℝ fun y => ?_
  rw [inner_zero_left]
  exact form_vec B hinv e1 e2 x y

end AlbertPairChannels
