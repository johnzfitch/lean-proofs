/-
"Ramanujan's Completion Machine", Sections 7 and 18: the cohomology of the defect.

A group `G` acts linearly on the right on a vector space `M` of functions, `F ↦ F|g`. Here this is
an action of the opposite group, `F|g = op g • F`. The file has the defect `D_g(F) = F|g - F`,
the cocycle identity, the group `H¹(G, 𝔐)` for a `G`-stable subspace `𝔐`, the obstruction class with
its four equivalent conditions, the torsor of completions, and what happens when `𝔐` is
enlarged. Everything holds for modules over a commutative ring `K`; the paper has `K = ℂ`.
-/
import Mathlib.Algebra.Torsor.Defs
import Mathlib.Algebra.Group.Action.Opposite
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.TFAE

namespace CompletionMachine

open MulOpposite

section Basic

variable {G K M : Type*} [Group G] [CommRing K] [AddCommGroup M] [Module K M]
  [DistribMulAction Gᵐᵒᵖ M]

/-! ### The defect and the cocycle identity -/

/-- The defect of `F` under `g`: `D_g(F) = F|g - F`. The right action is written as an action of the
opposite group, `F|g = op g • F`. -/
def defect (F : M) (g : G) : M := op g • F - F

/-- A `1`-cocycle on `G` with values in a right `G`-module: `c(gh) = c(g)|h + c(h)`. -/
def IsCocycle (c : G → M) : Prop := ∀ g h, c (g * h) = op h • c g + c h

/-- **Lemma 7.1** (Defect cocycle identity). `D_{gh}(F) = D_g(F)|h + D_h(F)`. -/
theorem defect_mul (F : M) (g h : G) : defect F (g * h) = op h • defect F g + defect F h := by
  simp only [defect, op_mul, mul_smul, smul_sub]
  abel

/-- **Lemma 7.1**, second sentence: `g ↦ D_g(F)` is a `1`-cocycle. -/
theorem defect_isCocycle (F : M) : IsCocycle (G := G) (defect F) := defect_mul F

lemma defect_add (F A : M) (g : G) : defect (F + A) g = defect F g + defect A g := by
  simp only [defect, smul_add]; abel

lemma defect_neg (F : M) (g : G) : defect (-F) g = -defect F g := by
  simp only [defect, smul_neg]; abel

lemma defect_sub (F A : M) (g : G) : defect (F - A) g = defect F g - defect A g := by
  simp only [defect, smul_sub]; abel

lemma defect_zero (g : G) : defect (0 : M) g = 0 := by simp [defect]

lemma defect_eq_zero_iff {F : M} {g : G} : defect F g = 0 ↔ op g • F = F := sub_eq_zero

lemma defect_smul [SMulCommClass Gᵐᵒᵖ K M] (t : K) (F : M) (g : G) :
    defect (t • F) g = t • defect F g := by
  simp only [defect, smul_sub, smul_comm (op g) t F]

/-! ### Coefficient modules -/

/-- **Definition 7.2.** A coefficient module for `F`: a `G`-stable linear subspace that contains
`D_g(F)` for every `g ∈ G`. -/
structure IsCoefficientModule (G : Type*) {K M : Type*} [Group G] [CommRing K] [AddCommGroup M]
    [Module K M] [DistribMulAction Gᵐᵒᵖ M] (N : Submodule K M) (F : M) : Prop where
  stable : ∀ g : G, ∀ a ∈ N, op g • a ∈ N
  defect_mem : ∀ g : G, defect F g ∈ N

/-- **Definition 7.2**, second sentence: the span of the defects is a coefficient module. -/
theorem isCoefficientModule_span [SMulCommClass Gᵐᵒᵖ K M] (F : M) :
    IsCoefficientModule G (Submodule.span K (Set.range (defect (G := G) F))) F := by
  refine ⟨fun h a ha => ?_, fun g => Submodule.subset_span ⟨g, rfl⟩⟩
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    rw [show op h • defect F g = defect F (g * h) - defect F h by rw [defect_mul]; abel]
    exact sub_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul t x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx

/-- **Definition 7.2**, second sentence: the span of the defects is contained in every coefficient
module. -/
theorem span_defect_le {N : Submodule K M} {F : M} (hN : IsCoefficientModule G N F) :
    Submodule.span K (Set.range (defect (G := G) F)) ≤ N :=
  Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact hN.defect_mem g)

/-- The elements of `𝔐` that are fixed by `G`: `H⁰(G, 𝔐) = 𝔐^G`. -/
def invariants (G : Type*) {K M : Type*} [Group G] [CommRing K] [AddCommGroup M] [Module K M]
    [DistribMulAction Gᵐᵒᵖ M] [SMulCommClass Gᵐᵒᵖ K M] (N : Submodule K M) : Submodule K M where
  carrier := {b | b ∈ N ∧ ∀ g : G, op g • b = b}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun g => by rw [smul_add, ha.2, hb.2]⟩
  zero_mem' := ⟨zero_mem _, fun g => smul_zero _⟩
  smul_mem' t _ ha := ⟨Submodule.smul_mem _ _ ha.1, fun g => by rw [smul_comm, ha.2]⟩

lemma mem_invariants [SMulCommClass Gᵐᵒᵖ K M] {N : Submodule K M} {b : M} :
    b ∈ invariants G N ↔ b ∈ N ∧ ∀ g : G, op g • b = b := Iff.rfl

end Basic

section H1

variable (G : Type*) {K M : Type*} [Group G] [CommRing K] [AddCommGroup M] [Module K M]
  [DistribMulAction Gᵐᵒᵖ M] [SMulCommClass Gᵐᵒᵖ K M]

/-! ### `H¹` -/

/-- `Z¹(G, 𝔐)`: the cocycles with values in `𝔐`. -/
def Z1 (N : Submodule K M) : Submodule K (G → M) where
  carrier := {c | IsCocycle c ∧ ∀ g, c g ∈ N}
  add_mem' {a b} ha hb := by
    refine ⟨fun g h => ?_, fun g => add_mem (ha.2 g) (hb.2 g)⟩
    simp only [Pi.add_apply, ha.1 g h, hb.1 g h, smul_add]; abel
  zero_mem' := ⟨fun g h => by simp, fun g => zero_mem _⟩
  smul_mem' t a ha := by
    refine ⟨fun g h => ?_, fun g => Submodule.smul_mem _ _ (ha.2 g)⟩
    simp only [Pi.smul_apply, ha.1 g h, smul_add, smul_comm (op h) t]

/-- `B¹(G, 𝔐)`: the coboundaries `g ↦ D_g(B)` of the elements `B ∈ 𝔐`. -/
def B1 (N : Submodule K M) : Submodule K (G → M) where
  carrier := {c | ∃ b ∈ N, c = defect b}
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, funext fun g => (defect_add a b g).symm⟩
  zero_mem' := ⟨0, zero_mem _, funext fun g => (defect_zero g).symm⟩
  smul_mem' := by
    rintro t _ ⟨a, ha, rfl⟩
    exact ⟨t • a, Submodule.smul_mem _ _ ha, funext fun g => (defect_smul t a g).symm⟩

variable {G}

lemma mem_Z1 {N : Submodule K M} {c : G → M} : c ∈ Z1 G N ↔ IsCocycle c ∧ ∀ g, c g ∈ N := Iff.rfl

lemma mem_B1 {N : Submodule K M} {c : G → M} : c ∈ B1 G N ↔ ∃ b ∈ N, c = defect b := Iff.rfl

/-- The coboundaries of a `G`-stable subspace are cocycles with values in it. -/
theorem B1_le_Z1 {N : Submodule K M} (hN : ∀ g : G, ∀ a ∈ N, op g • a ∈ N) : B1 G N ≤ Z1 G N := by
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨defect_isCocycle b, fun g => sub_mem (hN g b hb) hb⟩

variable (G) in
/-- `H¹(G, 𝔐) = Z¹(G, 𝔐)/B¹(G, 𝔐)`. For a `G`-stable `𝔐` the coboundaries lie in `Z¹`
(`B1_le_Z1`). -/
abbrev H1 (N : Submodule K M) := Z1 G N ⧸ (B1 G N).submoduleOf (Z1 G N)

/-- **Theorem 7.3**(1), first formula. The defect is a `1`-cocycle with values in the coefficient
module: `D(F) ∈ Z¹(G, 𝔐)`. -/
theorem defect_mem_Z1 {N : Submodule K M} {F : M} (hF : IsCoefficientModule G N F) :
    defect F ∈ Z1 G N := ⟨defect_isCocycle F, hF.defect_mem⟩

/-- The obstruction class `Def_𝔐(F) = [D(F)] ∈ H¹(G, 𝔐)` of **Theorem 7.5**. -/
def defClass {N : Submodule K M} {F : M} (hF : IsCoefficientModule G N F) : H1 G N :=
  Submodule.Quotient.mk ⟨defect F, defect_mem_Z1 hF⟩

lemma defClass_eq_zero_iff_mem {N : Submodule K M} {F : M} (hF : IsCoefficientModule G N F) :
    defClass hF = 0 ↔ defect F ∈ B1 G N := by
  rw [defClass, Submodule.Quotient.mk_eq_zero]
  exact Iff.rfl

/-! ### Completions -/

variable (G) in
/-- `Comp_𝔐(F) = {A ∈ 𝔐 : D(A) = -D(F)}`, the set of completions of `F` in `𝔐`. -/
def Comp (N : Submodule K M) (F : M) : Set M := {A | A ∈ N ∧ ∀ g : G, defect A g = -defect F g}

omit [SMulCommClass Gᵐᵒᵖ K M] in
/-- **Theorem 7.3**(2). `A ∈ 𝔐` is a completion of `F` exactly when the completed object
`F̂ = F + A` is invariant, and `D_g(F̂) = 0` for all `g` says the same. -/
theorem mem_Comp_iff {N : Submodule K M} {F A : M} :
    A ∈ Comp G N F ↔ A ∈ N ∧ ∀ g : G, op g • (F + A) = F + A := by
  refine and_congr_right fun _ => forall_congr' fun g => ?_
  rw [← defect_eq_zero_iff, defect_add, eq_neg_iff_add_eq_zero, add_comm]

/-- **Theorem 7.5** (Defect obstruction class). For a coefficient module `𝔐` of `F` the following
are equivalent: (i) some `A ∈ 𝔐` makes `F + A` invariant; (ii) `D(F)` is a coboundary with values
in `𝔐`; (iii) the class of `D(F)` in `H¹(G, 𝔐)` is zero; (iv) `F ∈ 𝔐 + 𝓕^G`. -/
theorem obstruction_tfae {N : Submodule K M} {F : M} (hF : IsCoefficientModule G N F) :
    List.TFAE [∃ A ∈ N, ∀ g : G, op g • (F + A) = F + A,
      defect F ∈ B1 G N,
      defClass hF = 0,
      F ∈ N ⊔ invariants G (⊤ : Submodule K M)] := by
  tfae_have 1 → 2 := by
    rintro ⟨A, hA, h⟩
    refine ⟨-A, neg_mem hA, funext fun g => ?_⟩
    have := (mem_Comp_iff.2 ⟨hA, h⟩).2 g
    rw [defect_neg, this, neg_neg]
  tfae_have 2 ↔ 3 := (defClass_eq_zero_iff_mem hF).symm
  tfae_have 2 → 1 := by
    rintro ⟨B, hB, h⟩
    refine ⟨-B, neg_mem hB, fun g => ?_⟩
    rw [← defect_eq_zero_iff, defect_add, defect_neg, h, add_neg_cancel]
  tfae_have 1 → 4 := by
    rintro ⟨A, hA, h⟩
    exact Submodule.mem_sup.2 ⟨-A, neg_mem hA, F + A, ⟨trivial, h⟩, by abel⟩
  tfae_have 4 → 1 := by
    intro h
    obtain ⟨a, ha, I, hI, rfl⟩ := Submodule.mem_sup.1 h
    exact ⟨-a, neg_mem ha, fun g => by rw [show a + I + -a = I by abel]; exact hI.2 g⟩
  tfae_finish

/-- **Theorem 7.5**, (i) and (iii): a completion exists exactly when the class vanishes. -/
theorem nonempty_Comp_iff {N : Submodule K M} {F : M} (hF : IsCoefficientModule G N F) :
    (Comp G N F).Nonempty ↔ defClass hF = 0 := by
  have h : (∃ A ∈ N, ∀ g : G, op g • (F + A) = F + A) ↔ defClass hF = 0 :=
    (obstruction_tfae hF).out 1 3
  rw [← h]
  exact ⟨fun ⟨A, hA⟩ => ⟨A, mem_Comp_iff.1 hA⟩, fun ⟨A, hA, h⟩ => ⟨A, mem_Comp_iff.2 ⟨hA, h⟩⟩⟩

/-- The remark after **Theorem 7.5**: if `F ∈ 𝔐`, then the class vanishes, with the completion
`A = -F` and the completed object `0`. -/
theorem defClass_eq_zero_of_mem {N : Submodule K M} {F : M} (hF : IsCoefficientModule G N F)
    (h : F ∈ N) : -F ∈ Comp G N F ∧ F + -F = 0 ∧ defClass hF = 0 := by
  have h1 : -F ∈ Comp G N F := ⟨neg_mem h, fun g => defect_neg F g⟩
  exact ⟨h1, add_neg_cancel F, (nonempty_Comp_iff hF).1 ⟨_, h1⟩⟩

/-- The remark after **Theorem 7.5**: if an element `ε` of `G`, such as `-I`, acts as `-1`, then
`D_ε(F) = -2F`, every coefficient module contains `F`, and `0` is the only invariant element. Here
`2` has to be invertible in `K`. -/
theorem of_neg_one_mem [Invertible (2 : K)] {ε : G} (hε : ∀ a : M, op ε • a = -a) (F : M) :
    defect F ε = -((2 : K) • F) ∧
      (∀ N : Submodule K M, IsCoefficientModule G N F → F ∈ N) ∧
      invariants G (⊤ : Submodule K M) = ⊥ := by
  have key : ∀ a : M, defect a ε = -((2 : K) • a) := fun a => by
    rw [defect, hε, two_smul]; abel
  have half : ∀ a : M, a = (-⅟(2 : K)) • defect a ε := fun a => by
    rw [key, smul_neg, neg_smul, neg_neg, smul_smul, invOf_mul_self, one_smul]
  refine ⟨key F, fun N hN => ?_, (Submodule.eq_bot_iff _).2 fun b hb => ?_⟩
  · rw [half F]; exact N.smul_mem _ (hN.defect_mem ε)
  · rw [half b, defect_eq_zero_iff.2 (hb.2 ε), smul_zero]

/-- **Theorem 7.6** (Completion torsor). If the class of `F` vanishes, then `Comp_𝔐(F)` is a
torsor under `𝔐^G`, with the action `A ↦ A + B`. In Mathlib's words it is an `AddTorsor`: the
action is free and transitive (`Comp_vadd_free`, `Comp_vadd_transitive`), and the set is not
empty. -/
@[instance_reducible]
def compTorsor {N : Submodule K M} {F : M} (hF : IsCoefficientModule G N F)
    (h0 : defClass hF = 0) : AddTorsor (invariants G N) (Comp G N F) where
  vadd B A := ⟨A.1 + B.1, add_mem A.2.1 B.2.1, fun g => by
    rw [defect_add, A.2.2 g, defect_eq_zero_iff.2 (B.2.2 g), add_zero]⟩
  zero_vadd A := Subtype.ext (add_zero A.1)
  add_vadd B B' A := Subtype.ext (show A.1 + (B.1 + B'.1) = A.1 + B'.1 + B.1 by abel)
  vsub A A' := ⟨A.1 - A'.1, sub_mem A.2.1 A'.2.1, fun g => by
    rw [← defect_eq_zero_iff, defect_sub, A.2.2 g, A'.2.2 g, sub_self]⟩
  nonempty := ((nonempty_Comp_iff hF).2 h0).to_subtype
  vsub_vadd' A A' := Subtype.ext (show A'.1 + (A.1 - A'.1) = A.1 by abel)
  vadd_vsub' B A := Subtype.ext (show A.1 + B.1 - A.1 = B.1 by abel)

/-- **Theorem 7.6**, in words without the structure `AddTorsor`: the action `A ↦ A + B` of `𝔐^G`
maps `Comp_𝔐(F)` to itself, and for any two completions `A, A'` there is exactly one `B ∈ 𝔐^G`
with `A' = A + B`. -/
theorem Comp_torsor {N : Submodule K M} {F : M} :
    (∀ A ∈ Comp G N F, ∀ B ∈ invariants G N, A + B ∈ Comp G N F) ∧
      ∀ A ∈ Comp G N F, ∀ A' ∈ Comp G N F, ∃! B, B ∈ invariants G N ∧ A' = A + B := by
  refine ⟨fun A hA B hB => ⟨add_mem hA.1 hB.1, fun g => ?_⟩, fun A hA A' hA' => ?_⟩
  · rw [defect_add, hA.2 g, defect_eq_zero_iff.2 (hB.2 g), add_zero]
  · refine ⟨A' - A, ⟨⟨sub_mem hA'.1 hA.1, fun g => ?_⟩, by abel⟩, ?_⟩
    · rw [← defect_eq_zero_iff, defect_sub, hA.2 g, hA'.2 g, sub_self]
    · rintro B ⟨-, rfl⟩
      abel

end H1

section Functoriality

variable {G K M M' : Type*} [Group G] [CommRing K] [AddCommGroup M] [Module K M]
  [DistribMulAction Gᵐᵒᵖ M] [SMulCommClass Gᵐᵒᵖ K M] [AddCommGroup M'] [Module K M']
  [DistribMulAction Gᵐᵒᵖ M'] [SMulCommClass Gᵐᵒᵖ K M']

/-! ### Functoriality in the coefficient module -/

omit [SMulCommClass Gᵐᵒᵖ K M] [SMulCommClass Gᵐᵒᵖ K M'] in
lemma map_defect {Φ : M →ₗ[K] M'} (hΦ : ∀ (g : G) a, Φ (op g • a) = op g • Φ a) (F : M) (g : G) :
    Φ (defect F g) = defect (Φ F) g := by rw [defect, map_sub, hΦ, defect]

/-- A linear map `Φ` that commutes with the action and maps `𝔐` to `𝔑` induces a map on cocycles. -/
def Z1map (Φ : M →ₗ[K] M') (hΦ : ∀ (g : G) a, Φ (op g • a) = op g • Φ a) {N : Submodule K M}
    {N' : Submodule K M'} (h : ∀ a ∈ N, Φ a ∈ N') : Z1 G N →ₗ[K] Z1 G N' where
  toFun c := ⟨fun g => Φ (c.1 g), fun g k => by
    change Φ (c.1 (g * k)) = op k • Φ (c.1 g) + Φ (c.1 k)
    rw [c.2.1 g k, map_add, hΦ], fun g => h _ (c.2.2 g)⟩
  map_add' a b := Subtype.ext (funext fun g => map_add Φ _ _)
  map_smul' t a := Subtype.ext (funext fun g => map_smul Φ _ _)

/-- The map `H¹(G, 𝔐) → H¹(G, 𝔑)` induced by a linear map that commutes with the action and maps
`𝔐` to `𝔑`. -/
def H1mapHom (Φ : M →ₗ[K] M') (hΦ : ∀ (g : G) a, Φ (op g • a) = op g • Φ a) {N : Submodule K M}
    {N' : Submodule K M'} (h : ∀ a ∈ N, Φ a ∈ N') : H1 G N →ₗ[K] H1 G N' :=
  Submodule.mapQ _ _ (Z1map Φ hΦ h) (by
    rintro ⟨c, hc⟩ hb
    obtain ⟨b, hb, rfl⟩ : ∃ b ∈ N, c = defect b := hb
    exact ⟨Φ b, h b hb, funext fun g => map_defect hΦ b g⟩)

/-- The class of the defect of `F` is sent to the class of the defect of `Φ(F)`. -/
theorem H1mapHom_defClass (Φ : M →ₗ[K] M') (hΦ : ∀ (g : G) a, Φ (op g • a) = op g • Φ a)
    {N : Submodule K M} {N' : Submodule K M'} (h : ∀ a ∈ N, Φ a ∈ N') {F : M}
    (hF : IsCoefficientModule G N F) (hF' : IsCoefficientModule G N' (Φ F)) :
    H1mapHom Φ hΦ h (defClass hF) = defClass hF' :=
  congrArg Submodule.Quotient.mk (Subtype.ext (funext fun g => map_defect hΦ F g))

/-- The map `ι_* : H¹(G, 𝔐) → H¹(G, 𝔑)` induced by an inclusion `𝔐 ⊆ 𝔑`. -/
def H1map {N N' : Submodule K M} (h : N ≤ N') : H1 G N →ₗ[K] H1 G N' :=
  H1mapHom LinearMap.id (fun _ _ => rfl) h

omit [SMulCommClass Gᵐᵒᵖ K M] in
/-- A `G`-stable subspace that contains a coefficient module is a coefficient module. -/
lemma IsCoefficientModule.mono {N N' : Submodule K M} {F : M} (hF : IsCoefficientModule G N F)
    (h : N ≤ N') (hs : ∀ g : G, ∀ a ∈ N', op g • a ∈ N') : IsCoefficientModule G N' F :=
  ⟨hs, fun g => h (hF.defect_mem g)⟩

/-- **Theorem 7.8** (Functoriality in the coefficient module), first part: for `𝔐 ⊆ 𝔑` the induced
map sends `[D(F)]_𝔐` to `[D(F)]_𝔑`. -/
theorem H1map_defClass {N N' : Submodule K M} (h : N ≤ N') {F : M}
    (hF : IsCoefficientModule G N F) (hF' : IsCoefficientModule G N' F) :
    H1map h (defClass hF) = defClass hF' :=
  H1mapHom_defClass LinearMap.id (fun _ _ => rfl) h hF hF'

/-- **Theorem 7.8**, second part: if `[D(F)]_𝔐 = 0` then `[D(F)]_𝔑 = 0`. -/
theorem defClass_eq_zero_mono {N N' : Submodule K M} (h : N ≤ N') {F : M}
    (hF : IsCoefficientModule G N F) (hF' : IsCoefficientModule G N' F) (h0 : defClass hF = 0) :
    defClass hF' = 0 := by rw [← H1map_defClass h hF hF', h0, map_zero]

/-- The remark on the formal enlargement: `𝔐 + K F` is a coefficient module of `F`, and the class of
`D(F)` in it is zero, with the completion `A = -F`. -/
theorem formal_enlargement {N : Submodule K M} {F : M} (hF : IsCoefficientModule G N F) :
    ∃ hF' : IsCoefficientModule G (N ⊔ Submodule.span K {F}) F,
      defClass hF' = 0 ∧ -F ∈ Comp G (N ⊔ Submodule.span K {F}) F := by
  have hFm : F ∈ N ⊔ Submodule.span K {F} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self F)
  have hF' : IsCoefficientModule G (N ⊔ Submodule.span K {F}) F := by
    refine hF.mono le_sup_left fun g a ha => ?_
    obtain ⟨n, hn, y, hy, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [smul_add, smul_comm (op g) t F, show op g • F = defect F g + F by simp [defect]]
    exact add_mem (Submodule.mem_sup_left (hF.stable g n hn))
      (Submodule.smul_mem _ _ (add_mem (Submodule.mem_sup_left (hF.defect_mem g)) hFm))
  exact ⟨hF', (defClass_eq_zero_of_mem hF' hFm).2.2, (defClass_eq_zero_of_mem hF' hFm).1⟩

/-- **Theorem 18.1** (Successive enlargement principle), first part. For a chain `𝔐_1 ⊆ 𝔐_2 ⊆ ⋯ ⊆
𝔐_n` of `G`-stable subspaces, the first of which contains the defects, the classes `[D(F)]_{𝔐_i}`
correspond under the induced maps, and a class that vanishes in some `𝔐_i` vanishes in every later
one. (The chain is indexed by any ordered set with a smallest element.) -/
theorem successive_enlargement {ι : Type*} [Preorder ι] [OrderBot ι] {N : ι → Submodule K M}
    (hmono : Monotone N) (hs : ∀ i, ∀ g : G, ∀ a ∈ N i, op g • a ∈ N i) {F : M}
    (h1 : ∀ g : G, defect F g ∈ N ⊥) :
    ∃ hF : ∀ i, IsCoefficientModule G (N i) F,
      (∀ i j (hij : i ≤ j), H1map (hmono hij) (defClass (hF i)) = defClass (hF j)) ∧
      ∀ i j, i ≤ j → defClass (hF i) = 0 → defClass (hF j) = 0 :=
  ⟨fun i => ⟨hs i, fun g => hmono bot_le (h1 g)⟩,
    fun _ _ hij => H1map_defClass (hmono hij) _ _,
    fun _ _ hij => defClass_eq_zero_mono (hmono hij) _ _⟩

end Functoriality

section Depth

variable {G K M : Type*} [Group G] [CommRing K] [AddCommGroup M] [Module K M]
  [DistribMulAction Gᵐᵒᵖ M]

/-! ### Filtered cohomological depth -/

/-- **Remark 7.10**, the inequality `depth_coh ≤ depth_comp`. Let `W_0 ⊆ W_1 ⊆ ⋯` be `G`-stable
subspaces. If a completion `A` lies in `W_r`, then all defects of `F` lie in `W_r`. -/
theorem defect_mem_of_completion {W : ℕ → Submodule K M}
    (hs : ∀ r, ∀ g : G, ∀ a ∈ W r, op g • a ∈ W r) {N : Submodule K M} {F A : M}
    (hA : A ∈ Comp G N F) {r : ℕ} (hr : A ∈ W r) (g : G) : defect F g ∈ W r := by
  rw [← neg_neg (defect F g), ← hA.2 g]
  exact neg_mem (sub_mem (hs r g A hr) hr)

open Classical in
/-- **Remark 7.10** with the depths written out: the least `r` for which all `D_g(F)` lie in `W_r`
is at most the least degree of a completion, and that is at most the degree of any given
completion. -/
theorem depth_le {W : ℕ → Submodule K M} (hs : ∀ r, ∀ g : G, ∀ a ∈ W r, op g • a ∈ W r)
    {N : Submodule K M} {F A : M} (hA : A ∈ Comp G N F) {s : ℕ} (hAs : A ∈ W s) :
    ∃ (h1 : ∃ r, ∀ g : G, defect F g ∈ W r) (h2 : ∃ r, ∃ A' ∈ Comp G N F, A' ∈ W r)
      (h3 : ∃ r, A ∈ W r),
      Nat.find h1 ≤ Nat.find h2 ∧ Nat.find h2 ≤ Nat.find h3 := by
  refine ⟨⟨s, defect_mem_of_completion hs hA hAs⟩, ⟨s, A, hA, hAs⟩, ⟨s, hAs⟩, ?_, ?_⟩
  · obtain ⟨A', hA', hr⟩ := Nat.find_spec (⟨s, A, hA, hAs⟩ : ∃ r, ∃ A' ∈ Comp G N F, A' ∈ W r)
    exact Nat.find_min' _ (defect_mem_of_completion hs hA' hr)
  · exact Nat.find_min' _ ⟨A, hA, Nat.find_spec (⟨s, hAs⟩ : ∃ r, A ∈ W r)⟩

end Depth

end CompletionMachine
