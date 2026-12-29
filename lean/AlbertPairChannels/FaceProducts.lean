/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 4.6: equivariant maps of the products of two representations of the stabilizer `K` of
the primitive idempotent `E 2` (in the paper: `Spin(9)`).

For the representations `1, 9, 16, 36` of `FaceTypes.lean` the spaces of the equivariant maps
`9 ⊗ 9 → 36`, `16 ⊗ 16 → 9` and `16 ⊗ 16 → 36` have dimension one, and are spanned by the bracket
`[L_x, L_y]` and by the part in `W` of the Jordan product; there is no equivariant map `9 ⊗ 9 → 9`
(`finrank_vec_vec_adj`, `finrank_spin_spin_vec`, `finrank_spin_spin_adj`, `vec_vec_vec`).
-/
import AlbertPairChannels.FaceTypes

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J TensorProduct Representation
open LinearMap (adjoint)
open scoped RealInnerProductSpace

/-! ### Products of two representations -/

/-- The forms `⟨w0, f (x ⊗ y)⟩`. -/
noncomputable def wForm {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {a : Representation ℝ KF A} (f : IntertwiningMap (a.tprod a) tau9) : A →ₗ[ℝ] A →ₗ[ℝ] ℝ :=
  (TensorProduct.curry f.toLinearMap).compr₂ (innerₗ WS.toSubmodule w0)

lemma wForm_apply {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {a : Representation ℝ KF A} (f : IntertwiningMap (a.tprod a) tau9) (x y : A) :
    wForm f x y = ⟪w0, f (x ⊗ₜ y)⟫ := rfl

lemma wForm_inv {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {a : Representation ℝ KF A} (f : IntertwiningMap (a.tprod a) tau9) (g : KF) (x y : A) :
    wForm f (a g x) (a g y) = ⟪tau9 g⁻¹ w0, f (x ⊗ₜ y)⟫ := by
  have h := tau9_ortho g (tau9 g⁻¹ w0) (f (x ⊗ₜ y))
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h
  rw [wForm_apply, inter_tmul, h]

lemma inv_fix {g : KF} (h : tau9 g w0 = w0) : tau9 g⁻¹ w0 = w0 := by
  nth_rw 1 [← h]
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

lemma inv_flip {g : KF} (h : tau9 g w0 = -w0) : tau9 g⁻¹ w0 = -w0 := by
  have h1 : tau9 g⁻¹ (tau9 g w0) = w0 := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [h, map_neg] at h1
  exact neg_eq_iff_eq_neg.1 h1

lemma hom_eq_zero_of_tmul {A B C : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] [AddCommGroup C] [Module ℝ C] {a : Representation ℝ KF A}
    {b : Representation ℝ KF B} {c : Representation ℝ KF C} {f : IntertwiningMap (a.tprod b) c}
    (L : C →ₗ[ℝ] ℝ) (h : ∀ x y, L (f (x ⊗ₜ y)) = 0) (θ : A ⊗[ℝ] B) : L (f θ) = 0 := by
  induction θ with
  | tmul x y => exact h x y
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- There is no equivariant map `W ⊗ W → W`. -/
lemma vec_vec_vec (f : IntertwiningMap (tau9.tprod tau9) tau9) : f = 0 := by
  obtain ⟨s, s1, s2, -⟩ := exists_flip
  have hs : ∀ x y, wForm f (tau9 s x) (tau9 s y) = -wForm f x y := fun x y => by
    rw [wForm_inv, inv_flip s1, inner_neg_left]; rfl
  have e1 : wForm f w0 w0 = 0 := by
    have h := hs w0 w0
    rw [s1, map_neg, map_neg, LinearMap.neg_apply, neg_neg] at h; linarith
  have e2 : wForm f (c2 1) (c2 1) = 0 := by
    have h := hs (c2 1) (c2 1)
    rw [s2, map_neg, map_neg, LinearMap.neg_apply, neg_neg] at h; linarith
  exact to_vec f (hom_eq_zero_of_tmul (innerₗ WS.toSubmodule w0) (form_vec (wForm f)
    (fun g hg x y => by rw [wForm_inv, inv_fix hg]; rfl) e1 e2))

/-- An equivariant map of the square of the half-space into `W` is determined by one number. -/
lemma spin_spin_vec (f : IntertwiningMap (tau16.tprod tau16) tau9)
    (h : ⟪w0, f (v0 1 ⊗ₜ v0 1)⟫ = 0) : f = 0 := by
  obtain ⟨s, s1, -, s3, -⟩ := exists_flip
  obtain ⟨b, hb⟩ := s3 1
  have e2 : wForm f (v1 b) (v1 b) = 0 := by
    rw [← hb, wForm_inv, inv_flip s1, inner_neg_left, h, neg_zero]
  exact to_vec f (hom_eq_zero_of_tmul (innerₗ WS.toSubmodule w0) (form_spin (wForm f)
    (fun g hg x y => by rw [wForm_inv, inv_fix hg]; rfl) h (flip_ne hb) e2))

/-- The form `⟨f (x ⊗ y) w0, z⟩`. -/
noncomputable def dForm {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {a : Representation ℝ KF A} (f : IntertwiningMap (a.tprod a) tau36) (x y : A)
    (z : WS.toSubmodule) : ℝ := ⟪evW (f (x ⊗ₜ y)) w0, z⟫

section dform

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] {a : Representation ℝ KF A}
  (f : IntertwiningMap (a.tprod a) tau36)

lemma dForm_inv (g : KF) (x y : A) (z : WS.toSubmodule) : dForm f (a g x) (a g y) (tau9 g z) =
    ⟪evW (f (x ⊗ₜ y)) (tau9 g⁻¹ w0), z⟫ := by
  have h : tau9 g (tau9 g⁻¹ w0) = w0 := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [dForm, inter_tmul]
  nth_rw 1 [← h]
  rw [evW_map, tau9_ortho]

lemma dForm_w0 (x y : A) : dForm f x y w0 = 0 := by
  have h := inner_evW (f (x ⊗ₜ y)) w0 w0
  rw [real_inner_comm (evW (f (x ⊗ₜ y)) w0) w0] at h
  rw [dForm]; linarith

lemma dForm_add_left (x x' y : A) (z : WS.toSubmodule) :
    dForm f (x + x') y z = dForm f x y z + dForm f x' y z := by
  rw [dForm, add_tmul, map_add, add_evW, inner_add_left]; rfl
lemma dForm_smul_left (r : ℝ) (x y : A) (z : WS.toSubmodule) :
    dForm f (r • x) y z = r * dForm f x y z := by
  rw [dForm, ← smul_tmul', map_smul, smul_evW, real_inner_smul_left]; rfl
lemma dForm_add_mid (x y y' : A) (z : WS.toSubmodule) :
    dForm f x (y + y') z = dForm f x y z + dForm f x y' z := by
  rw [dForm, tmul_add, map_add, add_evW, inner_add_left]; rfl
lemma dForm_smul_mid (r : ℝ) (x y : A) (z : WS.toSubmodule) :
    dForm f x (r • y) z = r * dForm f x y z := by
  rw [dForm, tmul_smul, map_smul, smul_evW, real_inner_smul_left]; rfl
lemma dForm_add_right (x y : A) (z z' : WS.toSubmodule) :
    dForm f x y (z + z') = dForm f x y z + dForm f x y z' := inner_add_right _ _ _
lemma dForm_smul_right (r : ℝ) (x y : A) (z : WS.toSubmodule) :
    dForm f x y (r • z) = r * dForm f x y z := real_inner_smul_right _ _ _

lemma eq_zero_of_dForm (h : ∀ x y z, dForm f x y (c2 z) = 0) : f = 0 := by
  refine to_adj f fun θ => ext_inner_right ℝ fun w => ?_
  rw [inner_zero_left]
  let F : DS.toSubmodule →ₗ[ℝ] ℝ :=
    { toFun := fun D => ⟪evW D w0, w⟫
      map_add' := fun D D' => by rw [add_evW, inner_add_left]
      map_smul' := fun r D => by rw [smul_evW, real_inner_smul_left]; rfl }
  refine hom_eq_zero_of_tmul (f := f) F (fun x y => ?_) θ
  change dForm f x y w = 0
  obtain ⟨t, z, rfl⟩ := W_split w
  rw [dForm_add_right, dForm_smul_right, dForm_w0, h, mul_zero, add_zero]

end dform

lemma c2_neg (z : Oct) : c2 (-z) = -c2 z := Subtype.ext ((cellL 2).map_neg z)
lemma c2_add (a b : Oct) : c2 (a + b) = c2 a + c2 b := Subtype.ext (cell_add 2 a b)
lemma c2_smul (r : ℝ) (a : Oct) : c2 (r • a) = r • c2 a := Subtype.ext (cell_smul 2 r a)

/-- The quarter turn relates the two numbers of an equivariant map of `W ⊗ W` into the
derivations. -/
lemma vec_vec_rel (f : IntertwiningMap (tau9.tprod tau9) tau36)
    (h : dForm f w0 (c2 1) (c2 1) = 0) : dForm f (c2 1) w0 (c2 1) = 0 := by
  obtain ⟨q, q1, q2⟩ := exists_quarter
  -- `⟨f(w0 ⊗ c) w0, c⟩ = ⟨f(-c ⊗ w0) (-c), w0⟩ = - ⟨f(c ⊗ w0) w0, c⟩`
  have h7 := tau9_ortho q (evW (f (w0 ⊗ₜ c2 1)) w0) (c2 1)
  rw [← evW_map, ← inter_tmul, q1, q2, ← neg_one_smul ℝ (c2 1), ← smul_tmul', map_smul, smul_evW,
    evW_smul, smul_smul, real_inner_smul_left, inner_evW, real_inner_comm] at h7
  change -1 * -1 * -dForm f (c2 1) w0 (c2 1) = dForm f w0 (c2 1) (c2 1) at h7
  rw [h] at h7; linarith

/-- An equivariant map `W ⊗ W` into the derivations is determined by one number. -/
lemma vec_vec_adj (f : IntertwiningMap (tau9.tprod tau9) tau36)
    (h : dForm f w0 (c2 1) (c2 1) = 0) : f = 0 := by
  have hinv : ∀ g, tau9 g w0 = w0 → ∀ x y z, dForm f (tau9 g x) (tau9 g y) (tau9 g z) =
      dForm f x y z := fun g hg x y z => by rw [dForm_inv, inv_fix hg]; rfl
  obtain ⟨g, g1, g2, -⟩ := exists_signs
  have n1 : ∀ x y z, dForm f x y (-z) = -dForm f x y z := fun x y z => inner_neg_right _ _
  have n2 : ∀ x y z, dForm f x (-y) z = -dForm f x y z := fun x y z => by
    have := dForm_smul_mid f (-1) x y z
    rwa [neg_one_smul, neg_one_mul] at this
  have n3 : ∀ x y z, dForm f (-x) y z = -dForm f x y z := fun x y z => by
    have := dForm_smul_left f (-1) x y z
    rwa [neg_one_smul, neg_one_mul] at this
  have e1 : ∀ z, dForm f w0 w0 (c2 z) = 0 := fun z => by
    have h := hinv g g1 w0 w0 (c2 z)
    rw [g1, g2, n1] at h; linarith
  have e2 : ∀ x y z, dForm f (c2 x) (c2 y) (c2 z) = 0 := fun x y z => by
    have h := hinv g g1 (c2 x) (c2 y) (c2 z)
    rw [g2, g2, g2, n1, n2, n3] at h; linarith
  have e3 : ∀ y z, dForm f w0 (c2 y) (c2 z) = 0 := fun y z => by
    refine (bilin_eq 2 (fun y z => dForm f w0 (c2 y) (c2 z))
      (fun r a b => by rw [c2_smul, dForm_smul_mid]) (fun a b c => by rw [c2_add, dForm_add_right])
      (fun r a b => by rw [c2_smul, dForm_smul_right]) (fun f' A hf a b => ?_) y z).trans
        (by rw [h, zero_mul])
    obtain ⟨g, g1, g2, -⟩ := frame_act hf
    rw [← g2, ← g2]
    nth_rw 1 [← g1]
    exact hinv g g1 _ _ _
  have e4 : dForm f (c2 1) w0 (c2 1) = 0 := vec_vec_rel f h
  have e5 : ∀ y z, dForm f (c2 y) w0 (c2 z) = 0 := fun y z => by
    refine (bilin_eq 2 (fun y z => dForm f (c2 y) w0 (c2 z))
      (fun r a b => by rw [c2_smul, dForm_smul_left]) (fun a b c => by rw [c2_add, dForm_add_right])
      (fun r a b => by rw [c2_smul, dForm_smul_right]) (fun f' A hf a b => ?_) y z).trans
        (by rw [e4, zero_mul])
    obtain ⟨g, g1, g2, -⟩ := frame_act hf
    rw [← g2, ← g2]
    nth_rw 1 [← g1]
    exact hinv g g1 _ _ _
  refine eq_zero_of_dForm f fun x y z => ?_
  obtain ⟨t, u, rfl⟩ := W_split x
  obtain ⟨t', u', rfl⟩ := W_split y
  have e6 : dForm f w0 (t' • w0 + c2 u') (c2 z) = 0 := by
    rw [dForm_add_mid, dForm_smul_mid, e1, e3, mul_zero, add_zero]
  have e7 : dForm f (c2 u) (t' • w0 + c2 u') (c2 z) = 0 := by
    rw [dForm_add_mid, dForm_smul_mid, e5, e2, mul_zero, add_zero]
  rw [dForm_add_left, dForm_smul_left, e6, e7, mul_zero, add_zero]

/-- An equivariant map of the product of two different Peirce spaces into the third one is a
multiple of the Jordan product. -/
lemma hom_two (k : Fin 3) (F : IntertwiningMap ((rhoE (k + 1)).tprod (rhoE (k + 2))) (rhoE k)) :
    ∃ c : ℝ, ∀ θ, F θ = c • mulI k θ := by
  obtain ⟨r, hr⟩ := end_rhoE k (F.comp (adjI (rhoEE_ortho _ _) (rhoE_ortho k) (mulI k)))
  refine ⟨(cM k)⁻¹ * r, fun θ => ?_⟩
  have h1 : F (Q2 k θ) = 0 :=
    congrArg (fun f : IntertwiningMap (sigT (.mix k)) (sigT (.oct k)) => f ⟨Q2 k θ, ⟨θ, rfl⟩⟩)
      (sigT_hom_zero (s := .mix k) (t := .oct k) (by simp) (onRange F (Q2 k)))
  have h2 : θ = Q1 k θ + Q2 k θ := by rw [Q2_apply]; abel
  have h3 : F (adjI (rhoEE_ortho _ _) (rhoE_ortho k) (mulI k) (mulI k θ)) = r • mulI k θ := hr _
  conv_lhs => rw [h2, map_add, h1, add_zero, Q1_apply, map_smul, h3, smul_smul]

lemma inner_cell_right (x : J) (k : Fin 3) (c : Oct) : ⟪x, cell k c⟫ = 2 * inn (x.en k) c := by
  rw [inner_coord, sum_eq_zero (fun i _ => by rw [dg_cell, mul_zero]), zero_add, sum_eq_single k]
  · rw [en_cell_self]
  · intro i _ hi; rw [en_cell, ite_eq_right hi, inn_zero_right]
  · simp

/-- The inclusion of a Peirce space into the half-space. -/
noncomputable def jH (k : Fin 3) (hk : k ≠ 2) : Oc k →ₗ[ℝ] HS.toSubmodule :=
  Submodule.inclusion fun _ hx => by obtain ⟨a, rfl⟩ := hx; exact cell_mem_Jh hk a

lemma enI_map (g : FrameAut) (k : Fin 3) (x : J) : enI k (g.1 x) = rhoE k g (enI k x) :=
  IntertwiningMap.isIntertwining _ _ (enI k) g x

lemma smul_mulI_ed (k : Fin 3) (c : ℝ) (x y : Oct) :
    c • mulI k (ed (k + 1) x ⊗ₜ ed (k + 2) y) = ed k (c • (1 / 2 : ℝ) • star (x * y)) := by
  rw [mulI_ed, map_smul, map_smul]

/-- The elements of the half-space with the entry `k`. -/
noncomputable def vk (k : Fin 3) (hk : k ≠ 2) (a : Oct) : HS.toSubmodule :=
  ⟨cell k a, cell_mem_Jh hk a⟩

section triple

variable (f : IntertwiningMap (tau16.tprod tau16) tau36) {k l : Fin 3} (hk : k ≠ 2) (hl : l ≠ 2)

/-- The off-diagonal entry of `f (x ⊗ y) w0`. -/
noncomputable def dL : Oc k ⊗[ℝ] Oc l →ₗ[ℝ] Oc 2 := TensorProduct.lift (LinearMap.mk₂ ℝ
  (fun x y => enI 2 (evW (f (jH k hk x ⊗ₜ jH l hl y)) w0 : J))
  (fun x x' y => by rw [map_add, add_tmul, map_add, add_evW, Submodule.coe_add, map_add])
  (fun r x y => by
    rw [map_smul, ← smul_tmul', map_smul, smul_evW, Submodule.coe_smul, map_smul])
  (fun x y y' => by rw [map_add, tmul_add, map_add, add_evW, Submodule.coe_add, map_add])
  (fun r x y => by rw [map_smul, tmul_smul, map_smul, smul_evW, Submodule.coe_smul, map_smul]))

lemma dL_tmul (x : Oc k) (y : Oc l) : dL f hk hl (x ⊗ₜ y) =
    enI 2 (evW (f (jH k hk x ⊗ₜ jH l hl y)) w0 : J) := rfl

lemma dL_ed (x y : Oct) : dL f hk hl (ed k x ⊗ₜ ed l y) =
    ed 2 ((evW (f (vk k hk x ⊗ₜ vk l hl y)) w0 : J).en 2) := rfl

/-- The map `dL` is equivariant for the stabilizer of the frame. -/
noncomputable def dI : IntertwiningMap ((rhoE k).tprod (rhoE l)) (rhoE 2) :=
  ⟨dL f hk hl, fun g => TensorProduct.ext' fun x y => by
    let g' : KF := ⟨g.1, frame_le_face g.2⟩
    have hw : tau9 g' w0 = w0 := by
      obtain ⟨A, hA⟩ := exists_isFr g.2
      refine Subtype.ext ?_
      change g.1 (w0 : J) = w0
      rw [w0_eq, F4.map_sub, hA.map_E, hA.map_E]
    have h1 := evW_map g' (f (jH k hk x ⊗ₜ jH l hl y)) w0
    rw [← inter_tmul, hw] at h1
    change enI 2 (evW (f (tau16 g' (jH k hk x) ⊗ₜ tau16 g' (jH l hl y))) w0 : J) =
      rhoE 2 g (enI 2 (evW (f (jH k hk x ⊗ₜ jH l hl y)) w0 : J))
    rw [h1, ← enI_map]; rfl⟩

lemma dI_apply (θ : Oc k ⊗[ℝ] Oc l) : dI f hk hl θ = dL f hk hl θ := rfl

/-- The form of an equivariant map of the square of the half-space into the derivations on the
three Peirce spaces. -/
lemma spin_triple : ∃ c : ℝ, ∀ x y z, dForm f (v0 x) (v1 y) (c2 z) = c * inn (star (x * y)) z := by
  have h0 : (2 : Fin 3) + 1 ≠ 2 := by decide
  have h1 : (2 : Fin 3) + 2 ≠ 2 := by decide
  obtain ⟨c, hc⟩ := hom_two 2 (dI f h0 h1)
  refine ⟨c, fun x y z => ?_⟩
  have h2 := (hc (ed (2 + 1) x ⊗ₜ ed (2 + 2) y)).trans (smul_mulI_ed 2 c x y)
  rw [dI_apply, dL_ed] at h2
  have h3 := (ed 2).injective h2
  have h4 : vk (2 + 1) h0 x = v0 x := rfl
  have h5 : vk (2 + 2) h1 y = v1 y := rfl
  rw [h4, h5] at h3
  change ⟪(evW (f (v0 x ⊗ₜ v1 y)) w0 : J), cell 2 z⟫ = _
  rw [inner_cell_right, h3, inn_smul_left, inn_smul_left]; ring

end triple

/-- An equivariant map of the square of the half-space into the derivations is determined by one
number. -/
lemma spin_spin_adj (f : IntertwiningMap (tau16.tprod tau16) tau36)
    (h : dForm f (v0 1) (v1 1) (c2 1) = 0) : f = 0 := by
  have hinv : ∀ g, tau9 g w0 = w0 → ∀ x y z, dForm f (tau16 g x) (tau16 g y) (tau9 g z) =
      dForm f x y z := fun g hg x y z => by rw [dForm_inv, inv_fix hg]; rfl
  have n1 : ∀ x y z, dForm f x y (-z) = -dForm f x y z := fun x y z => inner_neg_right _ _
  have n2 : ∀ x y z, dForm f x (-y) z = -dForm f x y z := fun x y z => by
    have := dForm_smul_mid f (-1) x y z
    rwa [neg_one_smul, neg_one_mul] at this
  have n3 : ∀ x y z, dForm f (-x) y z = -dForm f x y z := fun x y z => by
    have := dForm_smul_left f (-1) x y z
    rwa [neg_one_smul, neg_one_mul] at this
  obtain ⟨g, g1, g2, g3, g4⟩ := exists_signs
  have e1 : ∀ x y z, dForm f (v0 x) (v0 y) (c2 z) = 0 := fun x y z => by
    have h := hinv g g1 (v0 x) (v0 y) (c2 z)
    rw [g3, g3, g2, n1] at h; linarith
  have e2 : ∀ x y z, dForm f (v1 x) (v1 y) (c2 z) = 0 := fun x y z => by
    have h := hinv g g1 (v1 x) (v1 y) (c2 z)
    rw [g4, g4, g2, n1, n2, n3] at h; linarith
  have u1 : inn (star ((1 : Oct) * 1)) 1 = 1 := by
    rw [mul_one_oct, star_one_oct, inn_self, normSq_one']
  obtain ⟨c, hc⟩ := spin_triple f
  have hc0 : c = 0 := by rw [hc, u1, mul_one] at h; exact h
  obtain ⟨d, hd⟩ := spin_triple (f.comp (swapE tau16 tau16))
  have hd' : ∀ x y z, dForm f (v1 y) (v0 x) (c2 z) = d * inn (star (x * y)) z := hd
  have hd0 : d = 0 := by
    obtain ⟨s, s1, s2, s3, s4⟩ := exists_flip
    obtain ⟨b, hb⟩ := s3 1
    obtain ⟨b', hb'⟩ := s4 1
    have h5 := dForm_inv f s (v0 1) (v1 1) (c2 1)
    rw [hb, hb', s2, inv_flip s1, n1, hd', ← neg_one_smul ℝ w0, evW_smul,
      real_inner_smul_left] at h5
    change -(d * inn (star (b' * b)) 1) = -1 * dForm f (v0 1) (v1 1) (c2 1) at h5
    rw [h, mul_zero, neg_eq_zero] at h5
    -- the product of the images is the image of the product
    have h6 : s.1 (cell 0 1 * cell 1 1) = s.1 (cell 0 1) * s.1 (cell 1 1) := F4.map_mul _ _ _
    have h7 : s.1 (cell 0 1) = cell 1 b := congrArg Subtype.val hb
    have h8 : s.1 (cell 1 1) = cell 0 b' := congrArg Subtype.val hb'
    have h9 : s.1 (cell 2 1) = -cell 2 1 := congrArg Subtype.val s2
    have p1 : cell 0 1 * cell 1 1 = (1 / 2 : ℝ) • cell 2 1 := by
      have := cell_mul_cell 0 1 1
      rwa [mul_one_oct, star_one_oct] at this
    have p2 : cell 0 b' * cell 1 b = (1 / 2 : ℝ) • cell 2 (star (b' * b)) := cell_mul_cell 0 b' b
    rw [p1, F4.map_smul, h7, h8, h9, mul_comm (cell 1 b), p2] at h6
    have h10 := smul_right_injective J (by norm_num : (1 / 2 : ℝ) ≠ 0) h6
    have h11 : star (b' * b) = -1 := by
      have := congrArg (fun x => x.en 2) h10
      simp only [J.en_neg, en_cell_self] at this
      exact this.symm
    rw [h11, inn_neg_left, inn_self, normSq_one'] at h5
    linarith
  refine eq_zero_of_dForm f fun x y z => ?_
  obtain ⟨u, v, rfl⟩ := H_split x
  obtain ⟨u', v', rfl⟩ := H_split y
  simp only [dForm_add_left, dForm_add_mid, e1, e2, hc, hd', hc0, hd0, zero_mul, add_zero]

/-! ### The three products -/

section one_dim

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- A space with an injective linear form and a nonzero vector `g` is the line of `g`. -/
lemma line_of_form (l : M →ₗ[ℝ] ℝ) (hl : ∀ f, l f = 0 → f = 0) {g : M} (hg : g ≠ 0) (f : M) :
    ∃ r : ℝ, r • g = f := by
  have h1 : l g ≠ 0 := fun h => hg (hl g h)
  refine ⟨l f / l g, sub_eq_zero.1 (hl _ ?_)⟩
  rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h1, sub_self]

lemma finrank_of_form (l : M →ₗ[ℝ] ℝ) (hl : ∀ f, l f = 0 → f = 0) {g : M} (hg : g ≠ 0) :
    Module.finrank ℝ M = 1 := finrank_eq_one g hg (line_of_form l hl hg)

end one_dim

/-- The values `⟨f (x ⊗ y) w0, z⟩` as a linear form in `f`. -/
noncomputable def dVal {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (a : Representation ℝ KF A) (x y : A) (z : WS.toSubmodule) :
    IntertwiningMap (a.tprod a) tau36 →ₗ[ℝ] ℝ where
  toFun f := dForm f x y z
  map_add' f f' := inner_add_left (evW (f (x ⊗ₜ y)) w0) (evW (f' (x ⊗ₜ y)) w0) z
  map_smul' r f := real_inner_smul_left (evW (f (x ⊗ₜ y)) w0) z r

/-- The bracket `x ⊗ y ↦ [L_x, L_y]` on a subrepresentation of `J` whose brackets vanish on
`E 2`. -/
noncomputable def brK (S : Subrepresentation (resK rhoJ))
    (hS : ∀ x ∈ S.toSubmodule, ∀ y ∈ S.toSubmodule, br x y (E 2) = 0) :
    IntertwiningMap (S.toRepresentation.tprod S.toRepresentation) tau36 :=
  ⟨TensorProduct.lift (LinearMap.mk₂ ℝ
    (fun x y => ⟨brD (x : J) (y : J), hS x x.2 y y.2⟩)
    (fun x x' y => Subtype.ext (Subtype.ext (LinearMap.ext fun z => by
      change br ((x : J) + x') y z = br (x : J) y z + br (x' : J) y z
      rw [br_apply, br_apply, br_apply, add_mul, add_mul, mul_add]; abel)))
    (fun r x y => Subtype.ext (Subtype.ext (LinearMap.ext fun z => by
      change br (r • (x : J)) y z = r • br (x : J) y z
      rw [br_apply, br_apply, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_sub])))
    (fun x y y' => Subtype.ext (Subtype.ext (LinearMap.ext fun z => by
      change br (x : J) ((y : J) + y') z = br (x : J) y z + br (x : J) y' z
      rw [br_apply, br_apply, br_apply, add_mul, add_mul, mul_add]; abel)))
    (fun r x y => Subtype.ext (Subtype.ext (LinearMap.ext fun z => by
      change br (x : J) (r • (y : J)) z = r • br (x : J) y z
      rw [br_apply, br_apply, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_sub])))),
    fun g => TensorProduct.ext' fun x y => Subtype.ext (Subtype.ext (LinearMap.ext fun z => by
      change br (g.1 (x : J)) (g.1 (y : J)) z = g.1 (br (x : J) y (g.1⁻¹ z))
      rw [br_apply, br_apply, F4.map_sub, F4.map_mul, F4.map_mul, F4.map_mul, F4.map_mul,
        F4.apply_inv]))⟩

lemma brK_tmul (S : Subrepresentation (resK rhoJ))
    (hS : ∀ x ∈ S.toSubmodule, ∀ y ∈ S.toSubmodule, br x y (E 2) = 0) (x y : S.toSubmodule) :
    (brK S hS (x ⊗ₜ y)).1 = brD (x : J) (y : J) := rfl

lemma brK_swap (S : Subrepresentation (resK rhoJ))
    (hS : ∀ x ∈ S.toSubmodule, ∀ y ∈ S.toSubmodule, br x y (E 2) = 0) :
    (brK S hS).comp (swapE S.toRepresentation S.toRepresentation) = -brK S hS :=
  IntertwiningMap.ext (TensorProduct.ext' fun x y => Subtype.ext (Subtype.ext (by
    change br (y : J) x = -br (x : J) y
    rw [br_swap])))

/-- The bracket on `W`. -/
noncomputable def brV : IntertwiningMap (tau9.tprod tau9) tau36 :=
  brK WS fun _ hx _ hy => brD_mem hx.1 hy.1

/-- The bracket on the half-space. -/
noncomputable def brH : IntertwiningMap (tau16.tprod tau16) tau36 := brK HS fun x hx y hy => by
  rw [br_apply, mul_comm y (E 2), mul_comm x (E 2), mem_Jh.1 hx, mem_Jh.1 hy, mul_smul_comm,
    mul_smul_comm, mul_comm x y, sub_self]

lemma brV_ne_zero : brV ≠ 0 := fun h => by
  have h1 : brV (w0 ⊗ₜ c2 1) = 0 := congrArg (fun f : IntertwiningMap _ _ => f (w0 ⊗ₜ c2 1)) h
  have h2 : br (w0 : J) (c2 1 : J) (w0 : J) = 0 :=
    congrArg (fun D : DS.toSubmodule => D.1.1 (w0 : J)) h1
  rw [br_W0 prim_E2 w0.2 (c2 1).2 w0.2] at h2
  have h3 : ⟪(c2 1 : J), (w0 : J)⟫ = 0 := (real_inner_comm _ _).trans (inner_w0_c2 1)
  have h4 : ⟪(w0 : J), (w0 : J)⟫ = 2 := inner_w0
  rw [h3, h4] at h2
  have h5 := congrArg (fun x => (x.en 2).re) h2
  simp [coe_c2, coe_w0, blk] at h5

lemma E_mul_cell (i k : Fin 3) (a : Oct) :
    E i * cell k a = (if i = k then 0 else 1 / 2 : ℝ) • cell k a := E_mul_Oc ⟨a, rfl⟩ i

lemma brH_ne_zero : brH ≠ 0 := fun h => by
  have h1 : brH (v0 1 ⊗ₜ v1 1) = 0 := congrArg (fun f : IntertwiningMap _ _ => f (v0 1 ⊗ₜ v1 1)) h
  have h2 : br (cell 0 1) (cell 1 1) (w0 : J) = 0 :=
    congrArg (fun D : DS.toSubmodule => D.1.1 (w0 : J)) h1
  have p1 : cell 0 1 * cell 1 1 = (1 / 2 : ℝ) • cell 2 1 := by
    have := cell_mul_cell 0 1 1
    rwa [mul_one_oct, star_one_oct] at this
  have p2 : cell 0 1 * (w0 : J) = -((1 / 2 : ℝ) • cell 0 1) := by
    rw [w0_eq, mul_comm, sub_mul, E_mul_cell, E_mul_cell]
    simp
  have p3 : cell 1 1 * (w0 : J) = (1 / 2 : ℝ) • cell 1 1 := by
    rw [w0_eq, mul_comm, sub_mul, E_mul_cell, E_mul_cell]
    simp
  rw [br_apply, p2, p3, mul_neg, mul_smul_comm, mul_smul_comm, mul_comm (cell 1 1), p1] at h2
  have h5 := congrArg (fun x => (x.en 2).re) h2
  norm_num [en_cell] at h5

/-- `dim Hom_K(9 ⊗ 9, 36) = 1`. -/
theorem finrank_vec_vec_adj : Module.finrank ℝ (IntertwiningMap (tau9.tprod tau9) tau36) = 1 :=
  finrank_of_form (dVal tau9 w0 (c2 1) (c2 1)) vec_vec_adj brV_ne_zero

/-- `dim Hom_K(16 ⊗ 16, 36) = 1`. -/
theorem finrank_spin_spin_adj :
    Module.finrank ℝ (IntertwiningMap (tau16.tprod tau16) tau36) = 1 :=
  finrank_of_form (dVal tau16 (v0 1) (v1 1) (c2 1)) spin_spin_adj brH_ne_zero

/-- The part in `W` of the Jordan product of two elements of the half-space. -/
noncomputable def mulH : IntertwiningMap (tau16.tprod tau16) tau9 :=
  (adjI tau9_ortho (resK_ortho rhoJ_ortho)
    ⟨WS.toSubmodule.subtype, fun _ => LinearMap.ext fun _ => rfl⟩).comp
    (⟨TensorProduct.lift (LinearMap.mk₂ ℝ (fun x y => (x : J) * y)
      (fun x x' y => add_mul (x : J) x' y) (fun r x y => smul_mul_assoc r (x : J) (y : J))
      (fun x y y' => mul_add (x : J) y y') (fun r x y => mul_smul_comm r (x : J) (y : J))),
      fun g => TensorProduct.ext' fun x y => (F4.map_mul g.1 (x : J) y).symm⟩ :
      IntertwiningMap (tau16.tprod tau16) (resK rhoJ))

lemma inner_mulH (x y : HS.toSubmodule) (w : WS.toSubmodule) :
    ⟪mulH (x ⊗ₜ y), w⟫ = ⟪(x : J) * y, (w : J)⟫ :=
  LinearMap.adjoint_inner_left WS.toSubmodule.subtype _ _

lemma mulH_swap : mulH.comp (swapE tau16 tau16) = mulH :=
  IntertwiningMap.ext (TensorProduct.ext' fun x y => ext_inner_right ℝ fun w => by
    change ⟪mulH (y ⊗ₜ x), w⟫ = ⟪mulH (x ⊗ₜ y), w⟫
    rw [inner_mulH, inner_mulH, mul_comm (x : J)])

lemma mulH_ne_zero : mulH ≠ 0 := fun h => by
  have h1 : mulH (v0 1 ⊗ₜ v0 1) = 0 := congrArg (fun f : IntertwiningMap _ _ => f (v0 1 ⊗ₜ v0 1)) h
  have h2 := inner_mulH (v0 1) (v0 1) w0
  rw [h1, inner_zero_left, w0_eq, inner_sub_right, real_inner_comm, real_inner_comm (E 1),
    inner_E_dg, inner_E_dg, coe_v0, dg_mul, dg_mul] at h2
  have h3 : Oct.normSq 0 = 0 := by simp [Oct.normSq]
  simp [en_cell, inn_self, normSq_one', h3] at h2

/-- `dim Hom_K(16 ⊗ 16, 9) = 1`. -/
theorem finrank_spin_spin_vec :
    Module.finrank ℝ (IntertwiningMap (tau16.tprod tau16) tau9) = 1 :=
  finrank_of_form
    { toFun := fun f => ⟪w0, f (v0 1 ⊗ₜ v0 1)⟫
      map_add' := fun _ _ => inner_add_right _ _ _
      map_smul' := fun _ _ => real_inner_smul_right _ _ _ } spin_spin_vec mulH_ne_zero

lemma map_double_sum {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (L : M →ₗ[ℝ] N) {n : ℕ} (c : Fin n → Fin n → ℝ) (m : Fin n → Fin n → M) :
    L (∑ i, ∑ j, c i j • m i j) = ∑ i, ∑ j, c i j • L (m i j) := by
  simp only [map_sum, map_smul]

/-- The bracket on `W` as a linear map into the derivations of `J`. -/
noncomputable def brL : WS.toSubmodule ⊗[ℝ] WS.toSubmodule →ₗ[ℝ] DerJ :=
  DS.toSubmodule.subtype ∘ₗ brV.toLinearMap

lemma brL_tmul (x y : WS.toSubmodule) : brL (x ⊗ₜ y) = brD (x : J) (y : J) := rfl

lemma brV_surjective : Function.Surjective brV := fun D => by
  let b := (stdOrthonormalBasis ℝ (W0 (E 2))).reindex (finCongr (finrank_peirce prim_E2).2.1)
  have h := (face_bijective prim_E2 b).2 D.1 D.2
  let v : Fin 9 → WS.toSubmodule := fun i => b i
  have h1 := map_double_sum brL (fun i j => ⟪(b i : J), D.1.1 (b j)⟫) (fun i j => v i ⊗ₜ v j)
  simp only [brL_tmul] at h1
  exact ⟨_, Subtype.ext (h1.trans h.symm)⟩

/-- The derivations that vanish on `E 2` have only real endomorphisms. -/
theorem tau36_real : IsReal tau36 := fun f => by
  obtain ⟨r, hr⟩ := line_of_form (dVal tau9 w0 (c2 1) (c2 1)) vec_vec_adj brV_ne_zero (f.comp brV)
  refine ⟨r, fun D => ?_⟩
  obtain ⟨θ, rfl⟩ := brV_surjective D
  exact (congrArg (fun f : IntertwiningMap _ _ => f θ) hr).symm

end AlbertPairChannels
