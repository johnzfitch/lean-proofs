/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra", the
representations of the pointwise stabilizer `H` of the diagonal frame (in the paper: `Spin(8)`) that
occur in Propositions 3.12, 4.6 and 4.17.

Eleven representations are defined (`Ty`): the trivial one, the derivations that vanish on the
frame, of dimension `28`, the three Peirce spaces, of dimension `8`, the traceless symmetric tensors
in the square of a Peirce space, of dimension `35`, and the kernels of the Jordan product on the
tensor products of two different Peirce spaces, of dimension `56`. They are irreducible, pairwise
not isomorphic, and their equivariant endomorphisms are the real numbers. In the paper these are the
representations `1`, `28`, `8_v, 8_s, 8_c`, `35_v, 35_s, 35_c`, `56_v, 56_s, 56_c` of `Spin(8)`.
-/
import AlbertPairChannels.FrameTypes

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J TensorProduct Representation
open LinearMap (adjoint)
open scoped RealInnerProductSpace

/-! ### Representations with only real endomorphisms -/

section general

variable {G : Type*} [Group G] {A B C : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
  {a : Representation ℝ G A} {b : Representation ℝ G B} {c : Representation ℝ G C}

/-- The only equivariant endomorphisms are the real numbers. -/
def IsReal (a : Representation ℝ G A) : Prop :=
  ∀ g : IntertwiningMap a a, ∃ r : ℝ, ∀ x, g x = r • x

omit [FiniteDimensional ℝ A] in
lemma IsReal.finrank (h : IsReal a) [Nontrivial A] :
    Module.finrank ℝ (IntertwiningMap a a) = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  refine finrank_eq_one 1 (fun h1 => hx ?_) fun g => ?_
  · exact congrArg (fun f : IntertwiningMap a a => f x) h1
  · obtain ⟨r, hr⟩ := h g
    exact ⟨r, IntertwiningMap.ext (LinearMap.ext fun x => (hr x).symm)⟩

/-- An orthogonal representation whose only equivariant endomorphisms are the real numbers is
irreducible. -/
lemma IsReal.irreducible (h : IsReal a) (ha : IsOrtho a) [Nontrivial A] : a.IsIrreducible := by
  have hne : (⊥ : Subrepresentation a) ≠ ⊤ := fun h0 => by
    obtain ⟨x, hx⟩ := exists_ne (0 : A)
    have h1 : x ∈ (⊥ : Subrepresentation a) := by rw [h0]; exact Submodule.mem_top
    exact hx ((Submodule.mem_bot ℝ).1 h1)
  refine { exists_pair_ne := ⟨⊥, ⊤, hne⟩, eq_bot_or_eq_top := fun T => ?_ }
  obtain ⟨T', hT⟩ := (IsOrtho.semisimple ha).exists_isCompl T
  have hc : IsCompl T.toSubmodule T'.toSubmodule := by
    refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
    · exact congrArg Subrepresentation.toSubmodule hT.inf_eq_bot
    · exact congrArg Subrepresentation.toSubmodule hT.sup_eq_top
  let q : IntertwiningMap a a :=
    ⟨T.toSubmodule.projection T'.toSubmodule hc, fun g => LinearMap.ext fun x => by
      have h1 := Submodule.sub_projection_mem hc x
      have h2 := Submodule.projection_apply_mem hc x
      have h3 := (Submodule.projection_apply_eq_zero_iff hc).2 (T'.apply_mem_toSubmodule g h1)
      have h4 := Submodule.projection_apply_of_mem_left hc (T.apply_mem_toSubmodule g h2)
      rw [map_sub, map_sub, h4, sub_eq_zero] at h3
      exact h3⟩
  obtain ⟨r, hq⟩ := h q
  by_cases hT0 : T = ⊥
  · exact Or.inl hT0
  right
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ T.toSubmodule, x ≠ 0 := by
    by_contra h0
    push Not at h0
    refine hT0 (Subrepresentation.toSubmodule_injective ?_)
    exact (Submodule.eq_bot_iff _).2 h0
  have h1 : q x = x := Submodule.projection_apply_of_mem_left hc hx
  have hr : r = 1 := by
    have h2 : (r - 1) • x = 0 := by rw [sub_smul, ← hq, h1, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hx0)
  refine Subrepresentation.toSubmodule_injective ((Submodule.eq_top_iff'.2 fun y => ?_))
  have h2 : q y = y := by rw [hq, hr, one_smul]
  rw [← h2]
  exact Submodule.projection_apply_mem hc y

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [FiniteDimensional ℝ C] in
lemma hom_zero_of_surj {p : IntertwiningMap a b} (hp : Function.Surjective p)
    (h : ∀ f : IntertwiningMap a c, f = 0) (f : IntertwiningMap b c) : f = 0 := by
  refine IntertwiningMap.ext (LinearMap.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := hp y
  exact congrArg (fun g : IntertwiningMap a c => g x) (h (f.comp p))

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
lemma IsReal.of_bijective (h : IsReal a) {p : IntertwiningMap a b} (hp : Function.Bijective p) :
    IsReal b := fun g => by
  let e : a.Equiv b := Representation.Equiv.mk (LinearEquiv.ofBijective p.toLinearMap hp)
    p.isIntertwining'
  obtain ⟨r, hr⟩ := h ((e.symm.toIntertwiningMap.comp g).comp p)
  refine ⟨r, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hp.2 y
  have h1 : e.symm (g (p x)) = r • x := hr x
  have h2 := congrArg e h1
  rw [Representation.Equiv.apply_symm_apply, map_smul] at h2
  exact h2

end general

/-! ### The derivations that vanish on the frame -/

/-- The derivations that vanish on the diagonal frame as a subrepresentation of `Der(J)`. -/
noncomputable def derFrS : Subrepresentation (resH rhoD) where
  toSubmodule := (derFr E).toSubmodule
  apply_mem_toSubmodule g D hD i := by
    change g.1 (D.1 (g.1⁻¹ (E i))) = 0
    rw [mem_FrameAut.1 (inv_mem g.2) i, hD i, F4.map_zero]

/-- The action of `H` on the derivations that vanish on the frame, of dimension `28`. -/
noncomputable abbrev rhoF : Representation ℝ FrameAut derFrS.toSubmodule := derFrS.toRepresentation

lemma rhoF_ortho : IsOrtho rhoF := IsOrtho.sub (fun g => rhoD_ortho g.1) derFrS

lemma E_mul_Oc {k : Fin 3} {x : J} (hx : x ∈ Oc k) (i : Fin 3) :
    E i * x = (if i = k then 0 else 1 / 2 : ℝ) • x := by
  obtain ⟨a, rfl⟩ := hx
  rw [cellL_apply]
  refine J.ext (fun j => ?_) fun j => ?_
  · rw [dg_E_mul, J.dg_smul, dg_cell]; simp
  · rw [en_E_mul, J.en_smul, en_cell]
    split_ifs <;> simp_all

lemma br_E {k : Fin 3} {x y : J} (hx : x ∈ Oc k) (hy : y ∈ Oc k) (i : Fin 3) :
    br x y (E i) = 0 := by
  rw [br_apply, mul_comm y (E i), mul_comm x (E i), E_mul_Oc hx, E_mul_Oc hy, mul_smul_comm,
    mul_smul_comm, mul_comm x y, sub_self]

/-- The bracket `x ⊗ y ↦ [L_x, L_y]` of a Peirce space. -/
noncomputable def brF (k : Fin 3) : IntertwiningMap ((rhoE k).tprod (rhoE k)) rhoF :=
  ⟨TensorProduct.lift (LinearMap.mk₂ ℝ
    (fun x y => ⟨brD (x : J) (y : J), fun i => br_E x.2 y.2 i⟩)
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

lemma brF_tmul (k : Fin 3) (x y : Oc k) (z : J) :
    (brF k (x ⊗ₜ y)).1.1 z = br (x : J) y z := rfl

lemma brF_sw (k : Fin 3) (θ : Oc k ⊗[ℝ] Oc k) : brF k (swF k θ) = -brF k θ := by
  have h : (brF k).toLinearMap ∘ₗ (swF k).toLinearMap = -(brF k).toLinearMap :=
    TensorProduct.ext' fun x y => Subtype.ext (Subtype.ext (LinearMap.ext fun z => by
      change br (y : J) x z = -br (x : J) y z
      rw [br_swap]; rfl))
  exact LinearMap.congr_fun h θ

lemma brF_P2 (k : Fin 3) (θ : Oc k ⊗[ℝ] Oc k) : brF k (P2 k θ) = brF k θ := by
  rw [P2_apply, map_smul, map_sub, brF_sw]; module

/-- The frame in the order `k + 1, k + 2, k`. -/
lemma isFrame_shift (k : Fin 3) : IsFrame fun i => E (i + (k + 1)) := by
  refine ⟨fun i => isFrame_E.prim _, fun i j hij => isFrame_E.orth _ _ fun h => hij ?_, ?_⟩
  · exact add_right_cancel h
  · exact (Equiv.sum_comp (Equiv.addRight (k + 1)) E).trans isFrame_E.sum

lemma J12_shift {k : Fin 3} {x : J} (hx : x ∈ J12 fun i => E (i + (k + 1))) : x ∈ Oc k := by
  have h0 := mem_Jh.1 hx.1
  have h1 := mem_Jh.1 hx.2
  have c1 : ∀ k i : Fin 3, i = 0 + (k + 1) ∨ i = 1 + (k + 1) ∨ i = k := by decide
  have c2 : ∀ k : Fin 3, k ≠ 0 + (k + 1) := by decide
  refine ⟨x.en k, J.ext (fun i => ?_) fun i => ?_⟩
  · rw [cellL_apply, dg_cell]
    have h2 := congrArg (fun x => x.dg i) h0
    have h3 := congrArg (fun x => x.dg i) h1
    simp only [dg_E_mul, J.dg_smul] at h2 h3
    rcases c1 k i with h | h | h
    · rw [ite_eq_left h] at h2; linarith
    · rw [ite_eq_left h] at h3; linarith
    · rw [ite_eq_right (h ▸ c2 k)] at h2; linarith
  · rw [cellL_apply, en_cell]
    have h2 := congrArg (fun x => x.en i) h0
    have h3 := congrArg (fun x => x.en i) h1
    simp only [en_E_mul, J.en_smul] at h2 h3
    have h4 : ∀ v : Oct, 0 = (1 / 2 : ℝ) • v → v = 0 := fun v hv =>
      (smul_eq_zero.1 hv.symm).resolve_left (by norm_num)
    split_ifs with hk
    · rw [hk]
    · rcases c1 k i with h | h | h
      · rw [ite_eq_left h] at h2; exact (h4 _ h2).symm
      · rw [ite_eq_left h] at h3; exact (h4 _ h3).symm
      · exact absurd h hk

/-- A derivation that vanishes on the frame and on one Peirce space is zero. -/
lemma derFr_eq_zero (k : Fin 3) {D : DerJ} (hD : D ∈ derFr E) (h : ∀ x ∈ Oc k, D.1 x = 0) :
    D = 0 := by
  obtain ⟨b, f, hf⟩ := (frame_so8 (isFrame_shift k)).1
  have h1 : f ⟨D, fun i => hD _⟩ = 0 := Subtype.ext (Matrix.ext fun i j => by
    rw [hf, h _ (J12_shift (b j).2), inner_zero_right]; rfl)
  have h2 := f.injective (h1.trans (map_zero f).symm)
  exact congrArg Subtype.val h2

lemma brF_surjective (k : Fin 3) : Function.Surjective (brF k) := by
  have h1 : LinearMap.range (brF k).toLinearMap = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro D hD
    refine Subtype.ext (derFr_eq_zero k D.2 fun x hx => ?_)
    have h2 : ∀ y ∈ Oc k, ⟪D.1.1 x, y⟫ = 0 := fun y hy => by
      have h3 := (Submodule.mem_orthogonal' _ _).1 hD _ ⟨(⟨x, hx⟩ : Oc k) ⊗ₜ (⟨y, hy⟩ : Oc k), rfl⟩
      have h4 : ⟪D.1, brD x y⟫ = 0 := h3
      rw [inner_der] at h4
      have h5 := trace_der_br D.1.2 x y
      change LinearMap.trace ℝ J (D.1.1 ∘ₗ (brD x y).1) = _ at h5
      linarith
    refine inner_self_eq_zero.1 (h2 _ ?_)
    -- `D` preserves the Peirce space
    refine J12_shift ⟨mem_Jh.2 ?_, mem_Jh.2 ?_⟩ <;>
    · have h3 := E_mul_Oc hx
      have h4 : ∀ i, E i * D.1.1 x = (if i = k then 0 else 1 / 2 : ℝ) • D.1.1 x := fun i => by
        rw [← map_smul, ← h3, D.1.2, D.2 i, zero_mul, zero_add]
      rw [h4, ite_eq_right]
      first
      | exact (show ∀ k : Fin 3, 0 + (k + 1) ≠ k by decide) k
      | exact (show ∀ k : Fin 3, 1 + (k + 1) ≠ k by decide) k
  exact LinearMap.range_eq_top.1 h1

/-! ### The eleven representations -/

/-- The names of the eleven representations. -/
inductive Ty
  | one
  | adj
  | oct (k : Fin 3)
  | sym (k : Fin 3)
  | mix (k : Fin 3)
  deriving DecidableEq, Fintype

/-- The spaces of the eleven representations. -/
def TyU : Ty → Type
  | .one => ℝ
  | .adj => derFrS.toSubmodule
  | .oct k => Oc k
  | .sym k => (P3 k).range.toSubmodule
  | .mix k => (Q2 k).range.toSubmodule

noncomputable instance : ∀ t, NormedAddCommGroup (TyU t)
  | .one => inferInstanceAs (NormedAddCommGroup ℝ)
  | .adj => inferInstanceAs (NormedAddCommGroup derFrS.toSubmodule)
  | .oct k => inferInstanceAs (NormedAddCommGroup (Oc k))
  | .sym k => inferInstanceAs (NormedAddCommGroup (P3 k).range.toSubmodule)
  | .mix k => inferInstanceAs (NormedAddCommGroup (Q2 k).range.toSubmodule)

noncomputable instance : ∀ t, InnerProductSpace ℝ (TyU t)
  | .one => inferInstanceAs (InnerProductSpace ℝ ℝ)
  | .adj => inferInstanceAs (InnerProductSpace ℝ derFrS.toSubmodule)
  | .oct k => inferInstanceAs (InnerProductSpace ℝ (Oc k))
  | .sym k => inferInstanceAs (InnerProductSpace ℝ (P3 k).range.toSubmodule)
  | .mix k => inferInstanceAs (InnerProductSpace ℝ (Q2 k).range.toSubmodule)

instance : ∀ t, FiniteDimensional ℝ (TyU t)
  | .one => inferInstanceAs (FiniteDimensional ℝ ℝ)
  | .adj => inferInstanceAs (FiniteDimensional ℝ derFrS.toSubmodule)
  | .oct k => inferInstanceAs (FiniteDimensional ℝ (Oc k))
  | .sym k => inferInstanceAs (FiniteDimensional ℝ (P3 k).range.toSubmodule)
  | .mix k => inferInstanceAs (FiniteDimensional ℝ (Q2 k).range.toSubmodule)

/-- The eleven representations. -/
noncomputable def sigT : ∀ t, Representation ℝ FrameAut (TyU t)
  | .one => rho0
  | .adj => rhoF
  | .oct k => rhoE k
  | .sym k => (P3 k).range.toRepresentation
  | .mix k => (Q2 k).range.toRepresentation

lemma sigT_ortho : ∀ t, IsOrtho (sigT t)
  | .one => rho0_ortho
  | .adj => rhoF_ortho
  | .oct k => rhoE_ortho k
  | .sym k => (rhoEE_ortho k k).sub (P3 k).range
  | .mix k => (rhoEE_ortho (k + 1) (k + 2)).sub (Q2 k).range

/-! ### The equivariant endomorphisms -/

lemma isReal_range {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [FiniteDimensional ℝ M] {π : Representation ℝ FrameAut M} {n : ℕ}
    {p : Fin n → IntertwiningMap π π} (h : IsSplitting p)
    (hd : Module.finrank ℝ (IntertwiningMap π π) ≤ n) (i : Fin n) :
    IsReal (A := (p i).range.toSubmodule) (p i).range.toRepresentation := fun g => by
  obtain ⟨c, hc⟩ := h.map_range hd i i g
  exact ⟨c, fun x => Subtype.ext (hc x)⟩

lemma range_nontrivial {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    {π : Representation ℝ FrameAut M} {p : IntertwiningMap π π} (h : p ≠ 0) :
    Nontrivial p.range.toSubmodule := by
  by_contra h0
  rw [not_nontrivial_iff_subsingleton] at h0
  refine h (IntertwiningMap.ext (LinearMap.ext fun x => ?_))
  exact congrArg Subtype.val (Subsingleton.elim (⟨p x, ⟨x, rfl⟩⟩ : p.range.toSubmodule) 0)

/-- The restriction of an equivariant map to the image of an idempotent. -/
noncomputable def onRange {M N : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] {π : Representation ℝ FrameAut M}
    {ν : Representation ℝ FrameAut N} (f : IntertwiningMap π ν) (p : IntertwiningMap π π) :
    IntertwiningMap p.range.toRepresentation ν :=
  ⟨f.toLinearMap ∘ₗ p.range.toSubmodule.subtype, fun g => LinearMap.ext fun x =>
    IntertwiningMap.isIntertwining _ _ f g x.1⟩

lemma onRange_apply {M N : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] {π : Representation ℝ FrameAut M}
    {ν : Representation ℝ FrameAut N} (f : IntertwiningMap π ν) (p : IntertwiningMap π π)
    (x : p.range.toSubmodule) : onRange f p x = f x.1 := rfl

lemma onRange_bijective {M N : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [FiniteDimensional ℝ M] [NormedAddCommGroup N] [InnerProductSpace ℝ N] [Nontrivial N]
    {π : Representation ℝ FrameAut M} (hπ : IsOrtho π)
    {ν : Representation ℝ FrameAut N} {n : ℕ}
    {p : Fin n → IntertwiningMap π π} (h : IsSplitting p)
    (hd : Module.finrank ℝ (IntertwiningMap π π) ≤ n) (i : Fin n) {f : IntertwiningMap π ν}
    (hf : Function.Surjective f) (hp : ∀ x, f (p i x) = f x) :
    Function.Bijective (onRange f (p i)) := by
  have hs : Function.Surjective (onRange f (p i)) := fun y => by
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨⟨p i x, ⟨x, rfl⟩⟩, hp x⟩
  have := h.irreducible hπ hd i
  refine ⟨(Representation.IsIrreducible.injective_or_eq_zero (onRange f (p i))).resolve_right
    fun h0 => ?_, hs⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : N)
  obtain ⟨x, rfl⟩ := hs y
  exact hy (congrArg (fun g : IntertwiningMap _ _ => g x) h0)

instance (k : Fin 3) : Nontrivial (Oc k) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_Oc]; norm_num)

lemma finrank_derFrS : Module.finrank ℝ derFrS.toSubmodule = 28 :=
  (frame_so8 isFrame_E).2.1

instance : Nontrivial derFrS.toSubmodule :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_derFrS]; norm_num)

lemma innI_surjective (k : Fin 3) : Function.Surjective (innI k) := fun r =>
  ⟨(cI k)⁻¹ • adjI (rhoEE_ortho k k) rho0_ortho (innI k) r, by
    rw [map_smul, cI_eq, smul_smul, inv_mul_cancel₀ (cI_ne k), one_smul]⟩

lemma mulI_surjective (k : Fin 3) : Function.Surjective (mulI k) := fun r =>
  ⟨(cM k)⁻¹ • adjI (rhoEE_ortho _ _) (rhoE_ortho k) (mulI k) r, by
    rw [map_smul, cM_eq, smul_smul, inv_mul_cancel₀ (cM_ne k), one_smul]⟩

/-- The invariant line of the square of a Peirce space is the trivial representation. -/
lemma innI_bij (k : Fin 3) : Function.Bijective (onRange (innI k) (P1 k)) :=
  onRange_bijective (rhoEE_ortho k k) (split_same k) (finrank_same_le k) 0 (innI_surjective k)
    (innI_P1 k)

/-- The antisymmetric tensors are the derivations that vanish on the frame. -/
lemma brF_bij (k : Fin 3) : Function.Bijective (onRange (brF k) (P2 k)) :=
  onRange_bijective (rhoEE_ortho k k) (split_same k) (finrank_same_le k) 1 (brF_surjective k)
    (brF_P2 k)

/-- The orthogonal complement of the kernel of the product is the third Peirce space. -/
lemma mulI_bij (k : Fin 3) : Function.Bijective (onRange (mulI k) (Q1 k)) :=
  onRange_bijective (rhoEE_ortho _ _) (split_two k) (finrank_two_le k) 0 (mulI_surjective k)
    (mulI_Q1 k)

instance : ∀ t, Nontrivial (TyU t)
  | .one => inferInstanceAs (Nontrivial ℝ)
  | .adj => inferInstanceAs (Nontrivial derFrS.toSubmodule)
  | .oct k => inferInstanceAs (Nontrivial (Oc k))
  | .sym k => range_nontrivial ((split_same k).ne 2)
  | .mix k => range_nontrivial ((split_two k).ne 1)

/-- The equivariant endomorphisms of the eleven representations are the real numbers. -/
theorem sigT_real : ∀ t, IsReal (sigT t)
  | .one => end_rho0
  | .adj => (isReal_range (split_same 0) (finrank_same_le 0) 1).of_bijective (brF_bij 0)
  | .oct k => end_rhoE k
  | .sym k => isReal_range (split_same k) (finrank_same_le k) 2
  | .mix k => isReal_range (split_two k) (finrank_two_le k) 1

/-- The eleven representations are irreducible. -/
theorem sigT_irreducible (t : Ty) : (sigT t).IsIrreducible :=
  (sigT_real t).irreducible (sigT_ortho t)

/-- The dimensions `1, 28, 8, 35, 56`. -/
def dT : Ty → ℕ
  | .one => 1
  | .adj => 28
  | .oct _ => 8
  | .sym _ => 35
  | .mix _ => 56

lemma sum_range {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [FiniteDimensional ℝ M] {π : Representation ℝ FrameAut M} {n : ℕ}
    {p : Fin n → IntertwiningMap π π} (h : IsSplitting p) :
    Module.finrank ℝ M = ∑ i, Module.finrank ℝ (p i).range.toSubmodule := by
  rw [h.equiv.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  refine sum_congr rfl fun i _ => ?_
  rw [Module.finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, one_smul]

theorem finrank_TyU : ∀ t, Module.finrank ℝ (TyU t) = dT t
  | .one => Module.finrank_self ℝ
  | .adj => finrank_derFrS
  | .oct k => finrank_Oc k
  | .sym k => by
    have h := sum_range (split_same k)
    have h1 := (LinearEquiv.ofBijective (onRange (innI k) (P1 k)).toLinearMap
      (innI_bij k)).finrank_eq
    have h2 := (LinearEquiv.ofBijective (onRange (brF k) (P2 k)).toLinearMap
      (brF_bij k)).finrank_eq
    rw [Module.finrank_tensorProduct, finrank_Oc, Fin.sum_univ_three] at h
    rw [Module.finrank_self] at h1
    rw [finrank_derFrS] at h2
    change 8 * 8 = Module.finrank ℝ (P1 k).range.toSubmodule +
      Module.finrank ℝ (P2 k).range.toSubmodule + Module.finrank ℝ (P3 k).range.toSubmodule at h
    change Module.finrank ℝ (P3 k).range.toSubmodule = 35
    omega
  | .mix k => by
    have h := sum_range (split_two k)
    have h1 := (LinearEquiv.ofBijective (onRange (mulI k) (Q1 k)).toLinearMap
      (mulI_bij k)).finrank_eq
    rw [Module.finrank_tensorProduct, finrank_Oc, finrank_Oc, Fin.sum_univ_two] at h
    rw [finrank_Oc] at h1
    change 8 * 8 = Module.finrank ℝ (Q1 k).range.toSubmodule +
      Module.finrank ℝ (Q2 k).range.toSubmodule at h
    change Module.finrank ℝ (Q2 k).range.toSubmodule = 56
    omega

/-! ### Different representations -/

/-- The scalar by which the element with the signs `sgn j` acts on the eleven representations. -/
def chi (j : Fin 3) : Ty → ℤ
  | .one => 1
  | .adj => 1
  | .oct k => sgn j k
  | .sym _ => 1
  | .mix k => sgn j k

lemma tensor_scalar {k l : Fin 3} {g : FrameAut} {c d : ℝ} (hc : ∀ x, rhoE k g x = c • x)
    (hd : ∀ x, rhoE l g x = d • x) (θ : Oc k ⊗[ℝ] Oc l) :
    (rhoE k).tprod (rhoE l) g θ = (c * d) • θ := by
  induction θ with
  | tmul x y => rw [tprod_apply, map_tmul, hc, hd, smul_tmul_smul]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]

/-- The three elements with entries `±1` act on the eleven representations by signs. -/
lemma exists_central (j : Fin 3) : ∃ g : FrameAut, ∀ t (x : TyU t),
    sigT t g x = (chi j t : ℝ) • x := by
  obtain ⟨f, A, hf, h⟩ := exists_sign j
  have h1 : ∀ k (x : Oc k), rhoE k ⟨f, hf.mem⟩ x = (sgn j k : ℝ) • x := fun k x => by
    obtain ⟨a, rfl⟩ := (ed k).surjective x
    rw [rhoE_ed hf, h, map_smul]
  have h2 : ∀ k, (sgn j k : ℝ) * sgn j k = 1 := by
    have : ∀ k, sgn j k * sgn j k = 1 :=
      (show ∀ j k, sgn j k * sgn j k = 1 by decide) j
    exact fun k => by exact_mod_cast this k
  have h3 : ∀ k, (sgn j (k + 1) : ℝ) * sgn j (k + 2) = sgn j k := by
    have : ∀ k, sgn j (k + 1) * sgn j (k + 2) = sgn j k :=
      (show ∀ j k, sgn j (k + 1) * sgn j (k + 2) = sgn j k by decide) j
    exact fun k => by exact_mod_cast this k
  have h4 : ∀ k (θ : Oc k ⊗[ℝ] Oc k), (rhoE k).tprod (rhoE k) ⟨f, hf.mem⟩ θ = θ := fun k θ => by
    rw [tensor_scalar (h1 k) (h1 k), h2, one_smul]
  refine ⟨⟨f, hf.mem⟩, fun t => ?_⟩
  cases t with
  | one => intro x; change x = ((1 : ℤ) : ℝ) • x; rw [Int.cast_one, one_smul]
  | adj =>
    intro x
    have h5 : rhoF ⟨f, hf.mem⟩ x = x := by
      obtain ⟨y, rfl⟩ := brF_surjective 0 x
      rw [← IntertwiningMap.isIntertwining, h4]
    refine h5.trans ?_
    change x = ((1 : ℤ) : ℝ) • x
    rw [Int.cast_one, one_smul]
  | oct k => exact h1 k
  | sym k =>
    intro x
    refine Subtype.ext ((h4 k x.1).trans ?_)
    change _ = ((1 : ℤ) : ℝ) • x.1
    rw [Int.cast_one, one_smul]
  | mix k =>
    intro x
    refine Subtype.ext ((tensor_scalar (h1 _) (h1 _) x.1).trans ?_)
    rw [h3]; rfl

lemma hom_zero_of_chi {s t : Ty} (j : Fin 3) (h : chi j s ≠ chi j t)
    (f : IntertwiningMap (sigT s) (sigT t)) : f = 0 := by
  obtain ⟨g, hg⟩ := exists_central j
  refine IntertwiningMap.ext (LinearMap.ext fun x => ?_)
  have h1 := IntertwiningMap.isIntertwining _ _ f g x
  rw [hg, hg, map_smul] at h1
  have h2 : ((chi j s : ℝ) - chi j t) • f x = 0 := by rw [sub_smul, h1, sub_self]
  exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (by exact_mod_cast h))

lemma hom_zero_of_bij {A A' B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup A']
    [Module ℝ A'] [AddCommGroup B] [Module ℝ B] {a : Representation ℝ FrameAut A}
    {a' : Representation ℝ FrameAut A'} {b : Representation ℝ FrameAut B}
    {p : IntertwiningMap a a'} (hp : Function.Bijective p)
    (h : ∀ f : IntertwiningMap a b, f = 0) (f : IntertwiningMap a' b) : f = 0 := by
  refine IntertwiningMap.ext (LinearMap.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := hp.2 y
  exact congrArg (fun g : IntertwiningMap a b => g x) (h (f.comp p))

lemma hom_zero_of_bij' {A B B' : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] [AddCommGroup B'] [Module ℝ B'] {a : Representation ℝ FrameAut A}
    {b : Representation ℝ FrameAut B} {b' : Representation ℝ FrameAut B'}
    {p : IntertwiningMap b b'} (hp : Function.Bijective p)
    (h : ∀ f : IntertwiningMap a b, f = 0) (f : IntertwiningMap a b') : f = 0 := by
  let e : b.Equiv b' := Representation.Equiv.mk (LinearEquiv.ofBijective p.toLinearMap hp)
    p.isIntertwining'
  refine IntertwiningMap.ext (LinearMap.ext fun x => ?_)
  have h1 : e.symm (f x) = 0 :=
    congrArg (fun g : IntertwiningMap a b => g x) (h (e.symm.toIntertwiningMap.comp f))
  have h2 := congrArg e h1
  rw [Representation.Equiv.apply_symm_apply, map_zero] at h2
  exact h2

lemma hom_one_adj (f : IntertwiningMap (sigT .one) (sigT .adj)) : f = 0 :=
  hom_zero_of_bij (innI_bij 0) (hom_zero_of_bij' (brF_bij 0)
    fun f => (split_same 0).range_hom_eq_zero (finrank_same_le 0) (i := 0) (j := 1) (by decide) f) f

lemma hom_one_sym (k : Fin 3) (f : IntertwiningMap (sigT .one) (sigT (.sym k))) : f = 0 :=
  hom_zero_of_bij (innI_bij k)
    (fun f => (split_same k).range_hom_eq_zero (finrank_same_le k) (i := 0) (j := 2) (by decide)
      f) f

lemma hom_adj_sym (k : Fin 3) (f : IntertwiningMap (sigT .adj) (sigT (.sym k))) : f = 0 :=
  hom_zero_of_bij (brF_bij k)
    (fun f => (split_same k).range_hom_eq_zero (finrank_same_le k) (i := 1) (j := 2) (by decide)
      f) f

lemma hom_oct_mix (k : Fin 3) (f : IntertwiningMap (sigT (.oct k)) (sigT (.mix k))) : f = 0 :=
  hom_zero_of_bij (mulI_bij k)
    (fun f => (split_two k).range_hom_eq_zero (finrank_two_le k) (i := 0) (j := 1) (by decide) f) f

lemma hom_sym_succ (k : Fin 3) (f : IntertwiningMap (sigT (.sym k)) (sigT (.sym (k + 1)))) :
    f = 0 := by
  let F : IntertwiningMap ((rhoE k).tprod (rhoE k)) ((rhoE (k + 1)).tprod (rhoE (k + 1))) :=
    ⟨(P3 (k + 1)).range.toSubmodule.subtype ∘ₗ f.toLinearMap ∘ₗ
      (P3 k).toLinearMap.codRestrict (P3 k).range.toSubmodule (fun x => ⟨x, rfl⟩), fun g =>
        LinearMap.ext fun x => by
          have h1 : (⟨P3 k ((rhoE k).tprod (rhoE k) g x), ⟨_, rfl⟩⟩ : (P3 k).range.toSubmodule) =
              (P3 k).range.toRepresentation g ⟨P3 k x, ⟨x, rfl⟩⟩ :=
            Subtype.ext (IntertwiningMap.isIntertwining _ _ (P3 k) g x)
          have h2 := IntertwiningMap.isIntertwining _ _ f g ⟨P3 k x, ⟨x, rfl⟩⟩
          exact congrArg Subtype.val ((congrArg f h1).trans h2)⟩
  refine IntertwiningMap.ext (LinearMap.ext fun x => Subtype.ext ?_)
  obtain ⟨x, y, rfl⟩ := x
  have h := hom_sym k F y
  have h1 : (⟨P3 k (P3 k y), ⟨_, rfl⟩⟩ : (P3 k).range.toSubmodule) = ⟨P3 k y, ⟨y, rfl⟩⟩ :=
    Subtype.ext ((split_same k).apply_self 2 y)
  exact (congrArg (fun z => (f z).1) h1).symm.trans h

/-- Between two different ones of the eleven representations there is no equivariant map. -/
theorem sigT_hom_zero {s t : Ty} (h : s ≠ t) (f : IntertwiningMap (sigT s) (sigT t)) : f = 0 := by
  have sy : ∀ {s t : Ty}, (∀ f : IntertwiningMap (sigT s) (sigT t), f = 0) →
      ∀ f : IntertwiningMap (sigT t) (sigT s), f = 0 := fun {s t} h =>
    hom_zero_symm (sigT_ortho s) (sigT_ortho t) h
  by_cases hc : ∃ j, chi j s ≠ chi j t
  · obtain ⟨j, hj⟩ := hc
    exact hom_zero_of_chi j hj f
  have hc : ∀ j, chi j s = chi j t := by simpa using hc
  -- the pairs with the same signs
  have key : ∀ s t : Ty, s ≠ t → (∀ j, chi j s = chi j t) →
      (s = .one ∧ t = .adj) ∨ (s = .adj ∧ t = .one) ∨
      (∃ k, s = .one ∧ t = .sym k) ∨ (∃ k, s = .sym k ∧ t = .one) ∨
      (∃ k, s = .adj ∧ t = .sym k) ∨ (∃ k, s = .sym k ∧ t = .adj) ∨
      (∃ k, s = .oct k ∧ t = .mix k) ∨ (∃ k, s = .mix k ∧ t = .oct k) ∨
      (∃ k, s = .sym k ∧ t = .sym (k + 1)) ∨ (∃ k, s = .sym (k + 1) ∧ t = .sym k) := by decide
  rcases key s t h hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ |
    ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
  exacts [hom_one_adj f, sy hom_one_adj f, hom_one_sym k f, sy (hom_one_sym k) f, hom_adj_sym k f,
    sy (hom_adj_sym k) f, hom_oct_mix k f, sy (hom_oct_mix k) f, hom_sym_succ k f,
    sy (hom_sym_succ k) f]

/-- The eleven representations are pairwise not isomorphic. -/
theorem sigT_not_iso {s t : Ty} (h : s ≠ t) : IsEmpty ((sigT s).Equiv (sigT t)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : TyU s)
  have h1 : e x = 0 := congrArg (fun f : IntertwiningMap (sigT s) (sigT t) => f x)
    (sigT_hom_zero h e.toIntertwiningMap)
  exact hx (e.injective (h1.trans (map_zero e).symm))

theorem sigT_end (t : Ty) : Module.finrank ℝ (IntertwiningMap (sigT t) (sigT t)) = 1 :=
  (sigT_real t).finrank

end AlbertPairChannels
