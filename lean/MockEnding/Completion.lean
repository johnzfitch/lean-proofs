/-
"The Mock Ending Completed", Part III, Sections 4 and 5: the defect cocycle (Lemma 4.1), the
`G`-stable coefficient module `𝔐^G` and admissibility (Definition 5.1), the obstruction criterion
(Theorem 5.2), the torsor of completions (Theorem 5.3) and the trichotomy (Remark 5.4). Also the
inverse shadow of Definition 21.1.

The group `G` acts on the right on a module `𝓕` of functions, and `F|g` is written as the action of
the opposite group, `F|g = op g • F`. The ground field of the paper is replaced by any commutative
ring `K`. The cohomology is that of the library `CompletionMachine`, which has these theorems for a
`G`-stable subspace. Here they are stated for `𝔐^G`, the span of the translates of any subspace `𝔐`.
-/
import CompletionMachine.Enlargement

namespace MockEnding

open CompletionMachine MulOpposite

section Module

variable (G : Type*) {K M : Type*} [Group G] [CommRing K] [AddCommGroup M] [Module K M]
  [DistribMulAction Gᵐᵒᵖ M]

/-! ### The defect and the coefficient module -/

/-- **Lemma 4.1** (Cocycle identity). `D_{gh}(F) = D_g(F)|h + D_h(F)`, where `D_g(F) = F|g - F`. -/
theorem cocycle_identity (F : M) (g h : G) : defect F (g * h) = op h • defect F g + defect F h :=
  defect_mul F g h

/-- **Section 5**: the `G`-stable coefficient module `𝔐^G = span_K {A|g : A ∈ 𝔐, g ∈ G}` of a
subspace `𝔐`. -/
def gSpan (N : Submodule K M) : Submodule K M :=
  Submodule.span K {x | ∃ A ∈ N, ∃ g : G, x = op g • A}

variable {G}

lemma le_gSpan (N : Submodule K M) : N ≤ gSpan G N := fun A hA =>
  Submodule.subset_span ⟨A, hA, 1, by rw [op_one, one_smul]⟩

/-- `𝔐^G` is the smallest subspace that contains `𝔐` and is stable under `G`, second half. -/
theorem gSpan_le {N P : Submodule K M} (h : N ≤ P) (hP : ∀ g : G, ∀ a ∈ P, op g • a ∈ P) :
    gSpan G N ≤ P := Submodule.span_le.2 (by rintro _ ⟨A, hA, g, rfl⟩; exact hP g A (h hA))

variable [SMulCommClass Gᵐᵒᵖ K M]

/-- `𝔐^G` is stable under `G`. -/
theorem smul_mem_gSpan (N : Submodule K M) (g : G) {a : M} (ha : a ∈ gSpan G N) :
    op g • a ∈ gSpan G N := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, h, rfl⟩ := hx
    exact Submodule.subset_span ⟨A, hA, h * g, by rw [op_mul, mul_smul]⟩
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul t x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx

omit [SMulCommClass Gᵐᵒᵖ K M] in
/-- If `𝔐` is already stable under `G`, then `𝔐^G = 𝔐`. -/
theorem gSpan_eq_self {N : Submodule K M} (hN : ∀ g : G, ∀ a ∈ N, op g • a ∈ N) : gSpan G N = N :=
  le_antisymm (gSpan_le le_rfl hN) (le_gSpan N)

lemma gSpan_mono {N P : Submodule K M} (h : N ≤ P) : gSpan G N ≤ gSpan G P :=
  gSpan_le (h.trans (le_gSpan P)) fun g _ ha => smul_mem_gSpan P g ha

variable (G) in
/-- **Definition 5.1** (Admissibility). The datum with the broken object `F` is admissible relative
to `𝔐^G` if `D_g(F) ∈ 𝔐^G` for every `g ∈ G`. -/
def Admissible (N : Submodule K M) (F : M) : Prop := ∀ g : G, defect F g ∈ gSpan G N

lemma Admissible.isCoefficientModule {N : Submodule K M} {F : M} (h : Admissible G N F) :
    IsCoefficientModule G (gSpan G N) F := ⟨fun g _ ha => smul_mem_gSpan N g ha, h⟩

/-- **Section 5**: for an admissible datum `D(F)` is a `1`-cocycle with values in `𝔐^G`. -/
theorem Admissible.mem_Z1 {N : Submodule K M} {F : M} (h : Admissible G N F) :
    defect F ∈ Z1 G (gSpan G N) := defect_mem_Z1 h.isCoefficientModule

/-- The obstruction class `Def(𝔇) = [D(F)] ∈ H¹(G, 𝔐^G)` of **Theorem 5.2**. -/
def obstructionClass {N : Submodule K M} {F : M} (h : Admissible G N F) :
    H1 G (gSpan G N) :=
  defClass h.isCoefficientModule

/-! ### Theorems 5.2 and 5.3 -/

/-- **Theorem 5.2** (Theorem C, the obstruction criterion). Let the datum be admissible relative to
`𝔐^G`. A completion `F̂ = F + A` with `A ∈ 𝔐^G` and `F̂|g = F̂` for all `g ∈ G` exists if and only
if `Def(𝔇) = 0` in `H¹(G, 𝔐^G)`. -/
theorem obstruction_criterion {N : Submodule K M} {F : M} (h : Admissible G N F) :
    (∃ A ∈ gSpan G N, ∀ g : G, op g • (F + A) = F + A) ↔ obstructionClass h = 0 :=
  (obstruction_tfae h.isCoefficientModule).out 1 3

/-- **Section 5**, the remark on non-trivial data. If `F ∈ 𝔐^G`, then `A = -F` is a completion with
`F̂ = 0`, and the class vanishes. If `F ∉ 𝔐^G`, then every completion `F̂` is nonzero. -/
theorem nontrivial_datum {N : Submodule K M} {F : M} (h : Admissible G N F) :
    (F ∈ gSpan G N → -F ∈ Comp G (gSpan G N) F ∧ F + -F = 0 ∧ obstructionClass h = 0) ∧
      (F ∉ gSpan G N → ∀ A ∈ Comp G (gSpan G N) F, F + A ≠ 0) := by
  refine ⟨defClass_eq_zero_of_mem h.isCoefficientModule, fun hF A hA h0 => hF ?_⟩
  rw [eq_neg_of_add_eq_zero_left h0]
  exact neg_mem hA.1

/-- **Theorem 5.3** (Theorem D, the completion torsor). If `Def(𝔇) = 0`, then
`Comp(𝔇) = {A ∈ 𝔐^G : D(A) = -D(F)}` is a torsor over `H⁰(G, 𝔐^G) = (𝔐^G)^G`, with the action
`A ↦ A + B`. The next theorem says the same without the structure `AddTorsor`. -/
@[instance_reducible]
def completionTorsor {N : Submodule K M} {F : M} (h : Admissible G N F)
    (h0 : obstructionClass h = 0) :
    AddTorsor (invariants G (gSpan G N)) (Comp G (gSpan G N) F) :=
  compTorsor h.isCoefficientModule h0

/-- **Theorem 5.3**, written out. If `Def(𝔇) = 0`, then `Comp(𝔇)` is not empty; `A + B ∈ Comp(𝔇)`
for `A ∈ Comp(𝔇)` and `B ∈ (𝔐^G)^G`; and for any two `A, A' ∈ Comp(𝔇)` there is exactly one
`B ∈ (𝔐^G)^G` with `A' = A + B`. -/
theorem completion_torsor {N : Submodule K M} {F : M} (h : Admissible G N F)
    (h0 : obstructionClass h = 0) :
    (Comp G (gSpan G N) F).Nonempty ∧
      (∀ A ∈ Comp G (gSpan G N) F, ∀ B ∈ invariants G (gSpan G N),
        A + B ∈ Comp G (gSpan G N) F) ∧
      ∀ A ∈ Comp G (gSpan G N) F, ∀ A' ∈ Comp G (gSpan G N) F,
        ∃! B, B ∈ invariants G (gSpan G N) ∧ A' = A + B :=
  ⟨(nonempty_Comp_iff h.isCoefficientModule).2 h0, Comp_torsor.1, Comp_torsor.2⟩

/-- **Section 16**, D2: if the class vanishes, the completion is unique exactly when
`H⁰(G, 𝔐^G) = 0`. -/
theorem completion_unique_iff {N : Submodule K M} {F : M} (h : Admissible G N F)
    (h0 : obstructionClass h = 0) :
    (∃! A, A ∈ Comp G (gSpan G N) F) ↔ invariants G (gSpan G N) = ⊥ := by
  obtain ⟨⟨A, hA⟩, h1, h2⟩ := completion_torsor h h0
  constructor
  · rintro ⟨A₀, -, hu⟩
    refine (Submodule.eq_bot_iff _).2 fun B hB => ?_
    have := (hu _ (h1 A hA B hB)).trans (hu A hA).symm
    simpa using this
  · intro hb
    refine ⟨A, hA, fun A' hA' => ?_⟩
    obtain ⟨B, ⟨hB, rfl⟩, -⟩ := h2 A hA A' hA'
    rw [hb, Submodule.mem_bot] at hB
    rw [hB, add_zero]

/-! ### Remark 5.4 -/

/-- **Remark 5.4** (The trichotomy). For an admissible datum exactly one of three cases holds:
`D(F) = 0`, and then `F` is invariant; `D(F) ≠ 0` and `[D(F)] = 0`, and then `F` is not invariant
and has a completion in `𝔐^G`; `[D(F)] ≠ 0`, and then `F` has no completion in `𝔐^G`. -/
theorem trichotomy {N : Submodule K M} {F : M} (h : Admissible G N F) :
    (defect (G := G) F = 0 ∧ (∀ g : G, op g • F = F)) ∧ obstructionClass h = 0 ∨
    (defect (G := G) F ≠ 0 ∧ ¬ ∀ g : G, op g • F = F) ∧ obstructionClass h = 0 ∧
      (∃ A ∈ gSpan G N, ∀ g : G, op g • (F + A) = F + A) ∨
    (defect (G := G) F ≠ 0 ∧ ¬ ∀ g : G, op g • F = F) ∧ obstructionClass h ≠ 0 ∧
      ¬ ∃ A ∈ gSpan G N, ∀ g : G, op g • (F + A) = F + A := by
  have h1 : defect (G := G) F = 0 ↔ ∀ g : G, op g • F = F :=
    ⟨fun h g => defect_eq_zero_iff.1 (congrFun h g), fun h => funext fun g =>
      defect_eq_zero_iff.2 (h g)⟩
  rw [obstruction_criterion h, ← h1]
  by_cases h2 : defect (G := G) F = 0
  · refine .inl ⟨⟨h2, h2⟩, (obstruction_criterion h).1 ⟨0, zero_mem _, fun g => ?_⟩⟩
    rw [add_zero]; exact h1.1 h2 g
  · by_cases h3 : obstructionClass h = 0
    · exact .inr (.inl ⟨⟨h2, h2⟩, h3, h3⟩)
    · exact .inr (.inr ⟨⟨h2, h2⟩, h3, h3⟩)

end Module

/-! ### The three cases occur -/

lemma gSpan_constMod : gSpan (Multiplicative ℤ) constMod = constMod :=
  gSpan_eq_self constMod_isCoefficientModule.stable

lemma gSpan_floorMod : gSpan (Multiplicative ℤ) floorMod = floorMod :=
  gSpan_eq_self floorMod_isCoefficientModule.stable

lemma admissible_const : Admissible (Multiplicative ℤ) constMod lineId := fun g => by
  rw [gSpan_constMod]; exact constMod_isCoefficientModule.defect_mem g

lemma admissible_floor : Admissible (Multiplicative ℤ) floorMod lineId := fun g => by
  rw [gSpan_floorMod]; exact floorMod_isCoefficientModule.defect_mem g

/-- A datum with a nonzero class: `ℤ` acts on the functions on `ℝ` by translations, `F(x) = x`, and
`𝔐` is the space of the constant functions. -/
theorem obstructionClass_const_ne_zero : obstructionClass admissible_const ≠ 0 := by
  intro h
  obtain ⟨A, hA, h1⟩ := (obstruction_criterion _).2 h
  rw [gSpan_constMod] at hA
  exact constMod_class_ne_zero
    ((nonempty_Comp_iff constMod_isCoefficientModule).1 ⟨A, mem_Comp_iff.2 ⟨hA, h1⟩⟩)

/-- **Remark 5.4**: each of the three cases occurs. The group `ℤ` acts on the functions on `ℝ` by
translations. The constant `1` is invariant. The function `F(x) = x` is not invariant; it has the
completion `-⌊x⌋` relative to `ℂ ⊕ ℂ⌊x⌋`, which does not contain `F`, and no completion relative to
the constants. -/
theorem trichotomy_occurs :
    defect (G := Multiplicative ℤ) lineOne = 0 ∧ defect (G := Multiplicative ℤ) lineId ≠ 0 ∧
      (obstructionClass admissible_floor = 0 ∧ lineId ∉ gSpan (Multiplicative ℤ) floorMod) ∧
      obstructionClass admissible_const ≠ 0 := by
  refine ⟨trichotomy_cases.1, trichotomy_cases.2.1, ⟨?_, ?_⟩, obstructionClass_const_ne_zero⟩
  · refine (obstruction_criterion _).1 ⟨-lineFloor, ?_, (mem_Comp_iff.1 neg_floor_mem_Comp.1).2⟩
    rw [gSpan_floorMod]
    exact neg_floor_mem_Comp.1.1
  · rw [gSpan_floorMod]
    exact lineId_notMem_floorMod

/-! ### Definition 21.1 -/

section Inverse

variable (G : Type*) {K M : Type*} [Group G] [CommRing K] [AddCommGroup M] [Module K M]
  [DistribMulAction Gᵐᵒᵖ M] [SMulCommClass Gᵐᵒᵖ K M]

/-- **Definition 21.1** (Inverse shadow). For a `G`-module `𝔐` and a class `α ∈ H¹(G, 𝔐)`, the set
of the broken objects `F` that are admissible relative to `𝔐` and have `[D(F)] = α`. The paper
collects the data `𝔇` with the broken object `F_𝔇`; the class depends on `𝔇` only through `F_𝔇`. -/
def invShadow (N : Submodule K M) (α : H1 G N) : Set M :=
  {F | ∃ h : IsCoefficientModule G N F, defClass h = α}

variable {G}

/-- The inverse shadow of a class is empty or a coset of `𝔐 + 𝓕^G`: two broken objects that are
admissible relative to `𝔐` have the same class exactly when their difference is the sum of an
element of `𝔐` and an invariant one. The paper does not state this. -/
theorem defClass_eq_iff {N : Submodule K M} {F F' : M} (h : IsCoefficientModule G N F)
    (h' : IsCoefficientModule G N F') :
    defClass h = defClass h' ↔ F - F' ∈ N ⊔ invariants G (⊤ : Submodule K M) := by
  have h2 : IsCoefficientModule G N (F - F') :=
    ⟨h.stable, fun g => by rw [defect_sub]; exact sub_mem (h.defect_mem g) (h'.defect_mem g)⟩
  have h3 : defClass h2 = defClass h - defClass h' :=
    congrArg Submodule.Quotient.mk (Subtype.ext (funext fun g => defect_sub F F' g))
  have h4 : defClass h2 = 0 ↔ F - F' ∈ N ⊔ invariants G (⊤ : Submodule K M) :=
    (obstruction_tfae h2).out 3 4
  rw [← h4, h3, sub_eq_zero]

end Inverse

end MockEnding
