/-
"The Mock Ending Completed", Section 8 and Section 14: enlargement of the coefficient module
(Theorem 8.2(i) and (ii), and the remark after it), Principle 24.1, and the projections of Theorem
14.2. Part (iii) of Theorem 8.2 is in `Holomorphic.lean`.

For Theorem 8.2(ii) the module `𝔑 = 𝔐 ⊕ Ke` with `e|g = e - D_g(F)` is built inside `𝓕 ⊕ Ke`, which
is a `G`-module for the same formula. The construction works for every cocycle in place of `D(F)`,
and so every class of `H¹(G, 𝔐)` is killed by an enlargement of this kind.
-/
import MockEnding.Completion

namespace MockEnding

open CompletionMachine MulOpposite

section One

variable {G K M : Type*} [Group G] [CommRing K] [AddCommGroup M] [Module K M]
  [DistribMulAction Gᵐᵒᵖ M] [SMulCommClass Gᵐᵒᵖ K M]

/-! ### Theorem 8.2(i) -/

/-- **Theorem 8.2**(i) (Theorem G, enlargement functoriality). For `G`-modules `𝔐 ⊆ 𝔑` in `𝓕` the
induced map `H¹(G, 𝔐) → H¹(G, 𝔑)` sends `[D(F)]_𝔐` to `[D(F)]_𝔑`, and the image is zero exactly when
`F ∈ 𝔑 + 𝓕^G`. The first claim for a `G`-module `𝔑` that is not contained in `𝓕` is
`enlargement_one_any`. -/
theorem enlargement_one {N N' : Submodule K M} (h : N ≤ N')
    (hN' : ∀ g : G, ∀ a ∈ N', op g • a ∈ N') {F : M} (hF : IsCoefficientModule G N F) :
    H1map h (defClass hF) = defClass (hF.mono h hN') ∧
      (H1map h (defClass hF) = 0 ↔ F ∈ N' ⊔ invariants G (⊤ : Submodule K M)) := by
  have h1 := H1map_defClass h hF (hF.mono h hN')
  refine ⟨h1, ?_⟩
  rw [h1]
  exact (obstruction_tfae (hF.mono h hN')).out 3 4

/-! ### Theorem 8.2(ii) -/

/-- The space `𝓕 ⊕ Ke` for a cocycle `c`, with the right action `(a + te)|g = a|g + t(e - c(g))`.
The element `a + te` is the pair `(a, t)`. In the paper `c = D(F)`. -/
@[nolint unusedArguments]
def Ext (K : Type*) {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction Gᵐᵒᵖ M] {c : G → M}
    (_ : IsCocycle c) : Type _ := M × K

variable {c : G → M} (hc : IsCocycle c)

instance : AddCommGroup (Ext K hc) := inferInstanceAs (AddCommGroup (M × K))

instance : Module K (Ext K hc) := inferInstanceAs (Module K (M × K))

omit [CommRing K] [Module K M] [SMulCommClass Gᵐᵒᵖ K M] in
include hc in
lemma cocycle_one : c 1 = 0 := by
  have := hc 1 1
  rwa [one_mul, op_one, one_smul, right_eq_add] at this

/-- **Theorem 8.2**(ii): `𝓕 ⊕ Ke` with `e|g = e - c(g)` is a right `G`-module. This is the place
where the cocycle identity is used. -/
instance : DistribMulAction Gᵐᵒᵖ (Ext K hc) where
  smul g x := (g • x.1 - x.2 • c g.unop, x.2)
  one_smul x := Prod.ext (by
    change (1 : Gᵐᵒᵖ) • x.1 - x.2 • c 1 = x.1
    rw [cocycle_one hc, smul_zero, sub_zero, one_smul]) rfl
  mul_smul g h x := Prod.ext (by
    change (g * h) • x.1 - x.2 • c (h.unop * g.unop) =
      g • (h • x.1 - x.2 • c h.unop) - x.2 • c g.unop
    rw [hc, op_unop, smul_sub, smul_add, smul_comm g x.2, mul_smul]
    abel) rfl
  smul_zero g := Prod.ext (by
    change g • (0 : M) - (0 : K) • c g.unop = 0
    rw [smul_zero, zero_smul, sub_zero]) rfl
  smul_add g x y := Prod.ext (by
    change g • (x.1 + y.1) - (x.2 + y.2) • c g.unop =
      g • x.1 - x.2 • c g.unop + (g • y.1 - y.2 • c g.unop)
    rw [smul_add, add_smul]
    abel) rfl

instance : SMulCommClass Gᵐᵒᵖ K (Ext K hc) := ⟨fun g t x => Prod.ext (by
  change g • (t • x.1) - (t • x.2) • c g.unop = t • (g • x.1 - x.2 • c g.unop)
  rw [smul_sub, smul_comm g t, smul_assoc]) rfl⟩

/-- The new element `e`. -/
def extE : Ext K hc := ((0 : M), (1 : K))

/-- The inclusion `𝓕 → 𝓕 ⊕ Ke`. -/
def extIncl : M →ₗ[K] Ext K hc := LinearMap.inl K M K

/-- The `G`-module `𝔑 = 𝔐 ⊕ Ke`. -/
def extMod (N : Submodule K M) : Submodule K (Ext K hc) :=
  Submodule.comap (LinearMap.fst K M K) N

omit [SMulCommClass Gᵐᵒᵖ K M] in
lemma mem_extMod {N : Submodule K M} {x : Ext K hc} : x ∈ extMod hc N ↔ x.1 ∈ N := Iff.rfl

omit [SMulCommClass Gᵐᵒᵖ K M] in
lemma ext_eq (x : Ext K hc) : x = extIncl hc x.1 + x.2 • extE hc := Prod.ext (by
  change x.1 = x.1 + x.2 • (0 : M)
  rw [smul_zero, add_zero]) (by
  change x.2 = 0 + x.2 • (1 : K)
  rw [smul_eq_mul, mul_one, zero_add])

/-- `e|g = e - c(g)`. -/
theorem smul_extE (g : G) : op g • extE (K := K) hc = extE hc - extIncl hc (c g) := Prod.ext (by
  change op g • (0 : M) - (1 : K) • c g = 0 - c g
  rw [smul_zero, one_smul]) (by
  change (1 : K) = 1 - 0
  rw [sub_zero])

/-- The inclusion `𝓕 → 𝓕 ⊕ Ke` commutes with the action. -/
theorem extIncl_smul (g : G) (a : M) : extIncl (K := K) hc (op g • a) = op g • extIncl hc a :=
  Prod.ext (by
    change op g • a = op g • a - (0 : K) • c g
    rw [zero_smul, sub_zero]) rfl

omit [SMulCommClass Gᵐᵒᵖ K M] in
theorem extIncl_injective : Function.Injective (extIncl (K := K) hc) :=
  fun _ _ h => congrArg Prod.fst h

/-- **Theorem 8.2**(ii), the module `𝔑 = 𝔐 ⊕ Ke`. Let `𝔐` be `G`-stable and contain the values of
the cocycle `c`. Then `𝔑` is `G`-stable, it is the direct sum of the image of `𝔐` and of `Ke`, and
`e` is a basis of the second summand. So `𝔑` is an enlargement of `𝔐` by one dimension. -/
theorem extMod_spec {N : Submodule K M} (hN : ∀ g : G, ∀ a ∈ N, op g • a ∈ N)
    (hcN : ∀ g, c g ∈ N) :
    (∀ g : G, ∀ x ∈ extMod (K := K) hc N, op g • x ∈ extMod hc N) ∧
      N.map (extIncl hc) ⊔ Submodule.span K {extE hc} = extMod hc N ∧
      Disjoint (N.map (extIncl hc)) (Submodule.span K {extE hc}) ∧
      ∀ t : K, t • extE (K := K) hc = 0 → t = 0 := by
  refine ⟨fun g x hx => ?_, le_antisymm (sup_le ?_ ?_) fun x hx => ?_, ?_, fun t ht => ?_⟩
  · exact sub_mem (hN g _ hx) (Submodule.smul_mem _ _ (hcN g))
  · rintro _ ⟨a, ha, rfl⟩
    exact ha
  · rw [Submodule.span_singleton_le_iff_mem]
    exact zero_mem N
  · rw [ext_eq hc x]
    exact add_mem (Submodule.mem_sup_left ⟨x.1, hx, rfl⟩)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  · rw [Submodule.disjoint_def]
    rintro _ ⟨a, -, rfl⟩ h
    obtain ⟨t, h⟩ := Submodule.mem_span_singleton.1 h
    have h1 : t • (0 : M) = a := congrArg Prod.fst h
    rw [← h1, smul_zero, map_zero]
  · have h1 : t • (1 : K) = 0 := congrArg Prod.snd ht
    rwa [smul_eq_mul, mul_one] at h1

/-- **Theorem 8.2**(ii), for every class: the class of the cocycle `c` in `H¹(G, 𝔐)` is sent to zero
in `H¹(G, 𝔐 ⊕ Ke)`, because `D_g(e) = -c(g)`. -/
theorem dies_in_extension {N : Submodule K M} (h : c ∈ Z1 G N) :
    H1mapHom (extIncl (K := K) hc) (extIncl_smul hc) (N' := extMod hc N) (fun _ ha => ha)
      (Submodule.Quotient.mk ⟨c, h⟩) = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨-extE hc, ?_, funext fun g => ?_⟩
  · exact neg_mem (zero_mem N : (0 : M) ∈ N)
  · change extIncl hc (c g) = defect (-extE hc) g
    rw [defect_neg, defect, smul_extE]
    abel

/-- **Theorem 8.2**(ii), for the defect: in `𝔑 = 𝔐 ⊕ Ke` with `e|g = e - D_g(F)` the element `e` is
a trivializing cochain, `D_g(e) = -D_g(F)`, and `[D(F)]_𝔑 = 0`. -/
theorem enlargement_two {N : Submodule K M} {F : M} (hF : IsCoefficientModule G N F) :
    extE (defect_isCocycle F) ∈ extMod (K := K) (defect_isCocycle (G := G) F) N ∧
      (∀ g : G, defect (extE (K := K) (defect_isCocycle (G := G) F)) g =
        -extIncl (defect_isCocycle F) (defect F g)) ∧
      H1mapHom (extIncl (K := K) (defect_isCocycle (G := G) F))
        (extIncl_smul (defect_isCocycle F))
        (N' := extMod (defect_isCocycle F) N) (fun _ ha => ha) (defClass hF) = 0 := by
  refine ⟨(zero_mem N : (0 : M) ∈ N), fun g => ?_, dies_in_extension _ (defect_mem_Z1 hF)⟩
  rw [defect, smul_extE]
  abel

/-- **Theorem 8.2**(ii), "every class dies": every element of `H¹(G, 𝔐)` is sent to zero by an
enlargement `𝔐 ⊕ Ke`. -/
theorem every_class_dies {N : Submodule K M} (α : H1 G N) :
    ∃ (c : G → M) (hc : IsCocycle c), (∀ g, c g ∈ N) ∧
      H1mapHom (extIncl (K := K) hc) (extIncl_smul hc) (N' := extMod hc N) (fun _ ha => ha) α =
        0 := by
  obtain ⟨⟨c, h⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ α
  exact ⟨c, h.1, h.2, dies_in_extension h.1 h⟩

end One

/-! ### The remark after Theorem 8.2 and Principle 24.1 -/

section Realize

variable {G K M : Type*} [Group G] [Field K] [AddCommGroup M] [Module K M]
  [DistribMulAction Gᵐᵒᵖ M] [SMulCommClass Gᵐᵒᵖ K M]

/-- **Section 8**, the remark on part (ii): `𝔐 ⊕ Ke` does not depend on how `e` is realized. If
`A ∈ 𝓕` satisfies `D(A) = -D(F)` and `A ∉ 𝔐`, then `a + te ↦ a + tA` is an isomorphism of
`G`-modules of `𝔐 ⊕ Ke` onto `𝔐 + KA ⊆ 𝓕`. The paper has `A = g*` and, when `F ∉ 𝔐`, `A = -F`; see
`realization_neg`. Here `K` is a field. -/
theorem realization {N : Submodule K M} {F A : M} (hA : ∀ g : G, defect A g = -defect F g)
    (hAN : A ∉ N) :
    ∃ Ψ : Ext K (defect_isCocycle (G := G) F) →ₗ[K] M,
      (∀ (g : G) x, Ψ (op g • x) = op g • Ψ x) ∧ (∀ a, Ψ (extIncl _ a) = a) ∧ Ψ (extE _) = A ∧
      (extMod (defect_isCocycle F) N).map Ψ = N ⊔ Submodule.span K {A} ∧
      Set.InjOn Ψ (extMod (K := K) (defect_isCocycle (G := G) F) N : Set _) := by
  let Ψ : M × K →ₗ[K] M := LinearMap.fst K M K + (LinearMap.toSpanSingleton K M A) ∘ₗ
    LinearMap.snd K M K
  have hΨ : ∀ x : M × K, Ψ x = x.1 + x.2 • A := fun x => rfl
  refine ⟨Ψ, fun g x => ?_, fun a => ?_, ?_, le_antisymm ?_ (sup_le ?_ ?_), fun x hx y hy h => ?_⟩
  · change op g • x.1 - x.2 • defect F g + x.2 • A = op g • (x.1 + x.2 • A)
    have h1 : op g • A = A - defect F g := by
      rw [sub_eq_add_neg, ← hA g, defect]; abel
    rw [smul_add, smul_comm (op g) x.2, h1, smul_sub]
    abel
  · change a + (0 : K) • A = a
    rw [zero_smul, add_zero]
  · change (0 : M) + (1 : K) • A = A
    rw [one_smul, zero_add]
  · rintro _ ⟨x, hx, rfl⟩
    exact add_mem (Submodule.mem_sup_left hx)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self A)))
  · intro a ha
    refine ⟨(a, 0), ha, ?_⟩
    change a + (0 : K) • A = a
    rw [zero_smul, add_zero]
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨(0, 1), (zero_mem N : (0 : M) ∈ N), ?_⟩
    change (0 : M) + (1 : K) • A = A
    rw [one_smul, zero_add]
  · have hx : x.1 ∈ N := hx
    have hy : y.1 ∈ N := hy
    have h : x.1 + x.2 • A = y.1 + y.2 • A := h
    have h1 : (x.2 - y.2) • A = y.1 - x.1 := by
      rw [sub_smul, sub_eq_sub_iff_add_eq_add, add_comm, h, add_comm]
    have h2 : x.2 = y.2 := by
      by_contra hne
      refine hAN ((Submodule.smul_mem_iff N (sub_ne_zero.2 hne)).1 ?_)
      rw [h1]
      exact sub_mem hy hx
    refine Prod.ext ?_ h2
    rw [h2] at h
    exact add_right_cancel h

omit [Field K] [Module K M] [SMulCommClass Gᵐᵒᵖ K M] in
/-- The trivial choice `A = -F` in `realization`. -/
theorem realization_neg (F : M) (g : G) : defect (-F) g = -defect F g := defect_neg F g

/-- **Principle 24.1**, the statement on modules: relative to every `𝔐` for which the datum is
admissible, `F` has a completion in a module `𝔑 ⊇ 𝔐` that is at most one dimension larger, that is
`𝔑 = 𝔐 + Kx` for one `x`. -/
theorem completable_one_step_up {N : Submodule K M} {F : M} (hF : IsCoefficientModule G N F) :
    ∃ (N' : Submodule K M) (hF' : IsCoefficientModule G N' F), N ≤ N' ∧
      (∃ x, N' = N ⊔ Submodule.span K {x}) ∧ defClass hF' = 0 ∧
      ∃ A ∈ N', ∀ g : G, op g • (F + A) = F + A := by
  obtain ⟨hF', h1, h2⟩ := formal_enlargement hF
  exact ⟨_, hF', le_sup_left, ⟨F, rfl⟩, h1, -F, (mem_Comp_iff.1 h2)⟩

end Realize

/-- **Principle 24.1**, "no module-independent answer": there is a broken object that has no
completion relative to one module and has one relative to a larger module, which does not contain
the broken object. It is `F(x) = x` with the translations by `ℤ`, for the modules `ℂ ⊆ ℂ ⊕ ℂ⌊x⌋`.
-/
theorem completability_depends_on_module :
    ∃ (hF : IsCoefficientModule (Multiplicative ℤ) constMod lineId)
      (hF' : IsCoefficientModule (Multiplicative ℤ) floorMod lineId),
      constMod ≤ floorMod ∧ lineId ∉ floorMod ∧ defClass hF ≠ 0 ∧ defClass hF' = 0 := by
  obtain ⟨h, hF, hF', h1, h2, h3, -⟩ := enlargement_converse_fails
  exact ⟨hF, hF', h, h3, h1, h2⟩

/-- **Section 17**, rung D3: the trivializing cochain `A_𝔇` lies in `𝔐_𝔇^G`, the span of the
translates of `𝔐_𝔇 = Φ_𝔇(Sh_dec^•(𝔇))`. In general it cannot be found in `𝔐_𝔇` itself; the paper
does not state this. For the translations by `ℤ` let `𝔐 = ℂδ` with `δ(x) = 1` for `x = 0` and
`δ(x) = 0` for `x ≠ 0`, and let `F(x) = -δ(x + 1)`. This `F` has the completion `-F` in `𝔐^G`, and
it has no completion in `𝔐`. -/
theorem completion_needs_translates :
    ∃ (N : Submodule ℂ LineFun) (F : LineFun), Admissible (Multiplicative ℤ) N F ∧
      (∃ A ∈ gSpan (Multiplicative ℤ) N, ∀ g : Multiplicative ℤ, op g • (F + A) = F + A) ∧
      ¬ ∃ A ∈ N, ∀ g : Multiplicative ℤ, op g • (F + A) = F + A := by
  classical
  let δ : LineFun := fun x => if x = 0 then 1 else 0
  let g₁ : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hδ : δ ∈ Submodule.span ℂ {δ} := Submodule.mem_span_singleton_self _
  have h1 : op g₁ • δ ∈ gSpan (Multiplicative ℤ) (Submodule.span ℂ {δ}) :=
    smul_mem_gSpan _ g₁ (le_gSpan _ hδ)
  refine ⟨Submodule.span ℂ {δ}, -(op g₁ • δ), fun g => ?_, ⟨op g₁ • δ, h1, fun g => ?_⟩, ?_⟩
  · rw [defect_neg]
    exact neg_mem (sub_mem (smul_mem_gSpan _ g h1) h1)
  · rw [neg_add_cancel, smul_zero]
  · rintro ⟨A, hA, h⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hA
    have h2 : -(if (-2 : ℝ) + ((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) = 0 then (1 : ℂ) else 0) +
        t * (if (-2 : ℝ) + ((1 : ℤ) : ℝ) = 0 then (1 : ℂ) else 0) =
          -(if (-2 : ℝ) + ((1 : ℤ) : ℝ) = 0 then (1 : ℂ) else 0) +
            t * (if (-2 : ℝ) = 0 then (1 : ℂ) else 0) := congrFun (h g₁) (-2)
    norm_num at h2

/-! ### Theorem 14.2 -/

section Projection

variable {G K M E : Type*} [Group G] [CommRing K] [AddCommGroup M] [Module K M]
  [DistribMulAction Gᵐᵒᵖ M] [SMulCommClass Gᵐᵒᵖ K M] [AddCommGroup E] [Module K E]
  [DistribMulAction Gᵐᵒᵖ E] [SMulCommClass Gᵐᵒᵖ K E]

/-- The condition that a linear map `Π : 𝔐 → E`, defined on the `G`-stable subspace `𝔐`, is
`G`-equivariant: `Π(a|g) = Π(a)|g`. -/
def IsEquivariant (G : Type*) [Group G] [DistribMulAction Gᵐᵒᵖ M] [DistribMulAction Gᵐᵒᵖ E]
    {N : Submodule K M} (P : N →ₗ[K] E) : Prop :=
  ∀ (g : G) (a b : N), (b : M) = op g • (a : M) → P b = op g • P a

/-- The map on cocycles induced by a `G`-equivariant linear map `Π : 𝔐 → E`. -/
def projZ1 {N : Submodule K M} (P : N →ₗ[K] E) (hP : IsEquivariant G P) :
    Z1 G N →ₗ[K] Z1 G (⊤ : Submodule K E) where
  toFun c := ⟨fun g => P ⟨c.1 g, c.2.2 g⟩, fun g h => by
    have h1 : op h • c.1 g ∈ N := by
      rw [eq_sub_of_add_eq (c.2.1 g h).symm]
      exact sub_mem (c.2.2 _) (c.2.2 _)
    rw [← hP h ⟨c.1 g, c.2.2 g⟩ ⟨_, h1⟩ rfl, ← map_add]
    exact congrArg P (Subtype.ext (c.2.1 g h)), fun _ => trivial⟩
  map_add' c d := Subtype.ext (funext fun g => map_add P ⟨c.1 g, c.2.2 g⟩ ⟨d.1 g, d.2.2 g⟩)
  map_smul' t c := Subtype.ext (funext fun g => map_smul P t ⟨c.1 g, c.2.2 g⟩)

/-- **Theorem 14.2**, the induced map `Π_* : H¹(G, 𝔐) → H¹(G, E)`. -/
def projH1 {N : Submodule K M} (hN : ∀ g : G, ∀ a ∈ N, op g • a ∈ N) (P : N →ₗ[K] E)
    (hP : IsEquivariant G P) : H1 G N →ₗ[K] H1 G (⊤ : Submodule K E) :=
  Submodule.mapQ _ _ (projZ1 P hP) (by
    rintro ⟨c, hc⟩ hb
    obtain ⟨b, hb, rfl⟩ : ∃ b ∈ N, c = defect b := hb
    refine ⟨P ⟨b, hb⟩, trivial, funext fun g => ?_⟩
    change P ⟨defect b g, _⟩ = op g • P ⟨b, hb⟩ - P ⟨b, hb⟩
    rw [← hP g ⟨b, hb⟩ ⟨_, hN g b hb⟩ rfl, ← map_sub]
    rfl)

/-- `Π_*` sends the class of the cocycle `c` to the class of `g ↦ Π(c(g))`. -/
theorem projH1_mk {N : Submodule K M} (hN : ∀ g : G, ∀ a ∈ N, op g • a ∈ N) (P : N →ₗ[K] E)
    (hP : IsEquivariant G P) (c : Z1 G N) :
    projH1 hN P hP (Submodule.Quotient.mk c) = Submodule.Quotient.mk (projZ1 P hP c) := rfl

/-- **Theorem 8.2**(i), first sentence, for any `G`-module `𝔑`, contained in `𝓕` or not. For an
inclusion `ι : 𝔐 → 𝔑` of `G`-modules, that is an equivariant linear map (that it is injective is
not needed), the induced map `H¹(G, 𝔐) → H¹(G, 𝔑)` sends `[D(F)]_𝔐` to `[D(F)]_𝔑`, the class of the
cocycle `g ↦ ι(D_g(F))`. This class is zero exactly when there is a `B ∈ 𝔑` with
`ι(D_g(F)) = B|g - B` for all `g`. For `𝔑 ⊆ 𝓕` see `enlargement_one`. -/
theorem enlargement_one_any {N : Submodule K M} {F : M} (hF : IsCoefficientModule G N F)
    (ι : N →ₗ[K] E) (hι : IsEquivariant G ι) :
    ∃ hc : (fun g : G => ι ⟨defect F g, hF.defect_mem g⟩) ∈ Z1 G (⊤ : Submodule K E),
      projH1 hF.stable ι hι (defClass hF) = Submodule.Quotient.mk ⟨_, hc⟩ ∧
        (projH1 hF.stable ι hι (defClass hF) = 0 ↔
          ∃ B : E, ∀ g : G, ι ⟨defect F g, hF.defect_mem g⟩ = op g • B - B) := by
  refine ⟨(projZ1 ι hι ⟨defect F, defect_mem_Z1 hF⟩).2, rfl, ?_⟩
  refine (Submodule.Quotient.mk_eq_zero _).trans ⟨?_, ?_⟩
  · rintro ⟨B, -, h⟩
    exact ⟨B, fun g => congrFun h g⟩
  · rintro ⟨B, h⟩
    exact ⟨B, trivial, funext h⟩

/-- **Theorem 14.2** (Theorem F, spherical projection extension). Let `Π_j : 𝔐^G → E_j` be
`G`-equivariant linear maps. If `Π_{j*} Def(𝔇) ≠ 0` for a single `j`, then `F` has no completion in
`𝔐^G`. -/
theorem projection_certificate {J : Type*} {E : J → Type*} [∀ j, AddCommGroup (E j)]
    [∀ j, Module K (E j)] [∀ j, DistribMulAction Gᵐᵒᵖ (E j)] [∀ j, SMulCommClass Gᵐᵒᵖ K (E j)]
    {N : Submodule K M} {F : M} (h : Admissible G N F) (P : ∀ j, gSpan G N →ₗ[K] E j)
    (hP : ∀ j, IsEquivariant G (P j)) {j : J}
    (hj : projH1 (fun g _ ha => smul_mem_gSpan N g ha) (P j) (hP j) (obstructionClass h) ≠ 0) :
    ¬ ∃ A ∈ gSpan G N, ∀ g : G, op g • (F + A) = F + A := fun hA =>
  hj (by rw [(obstruction_criterion h).1 hA, map_zero])

end Projection

/-- **Theorem 14.2**, the converse fails: there is an admissible datum with `Def(𝔇) ≠ 0` for which
`Π_{j*} Def(𝔇) = 0` for every `j`, for all targets `E_j`. As in the paper, `Π_j = 0`. The
nonzero class is here that of `F(x) = x` with the translations by `ℤ`, relative to the constant
functions; the paper takes a sum over a lattice. -/
theorem projection_converse_fails {J : Type*} (E : J → Type*) [∀ j, AddCommGroup (E j)]
    [∀ j, Module ℂ (E j)] [∀ j, DistribMulAction (Multiplicative ℤ)ᵐᵒᵖ (E j)]
    [∀ j, SMulCommClass (Multiplicative ℤ)ᵐᵒᵖ ℂ (E j)] :
    ∃ (h : Admissible (Multiplicative ℤ) constMod lineId)
      (P : ∀ j, gSpan (Multiplicative ℤ) constMod →ₗ[ℂ] E j)
      (hP : ∀ j, IsEquivariant (Multiplicative ℤ) (P j)),
      obstructionClass h ≠ 0 ∧ ∀ j, projH1 (fun g _ ha => smul_mem_gSpan constMod g ha) (P j) (hP j)
        (obstructionClass h) = 0 := by
  refine ⟨admissible_const, fun j => 0, fun j g a b _ => ?_, obstructionClass_const_ne_zero,
    fun j => ?_⟩
  · rw [LinearMap.zero_apply, LinearMap.zero_apply, smul_zero]
  · refine (Submodule.Quotient.mk_eq_zero _).2 ⟨0, trivial, funext fun g => ?_⟩
    rw [defect_zero]
    rfl

end MockEnding
