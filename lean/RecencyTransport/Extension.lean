/-
"Identity-Protected Recency Transport", Section 3: the extensions of `-∂² + α²` as unbounded
operators in `L²(a, b; E)`.

A boundary condition is a linear relation `Θ` in the space of boundary values. The extension is
self-adjoint if `Θ` is symmetric and has half the dimension. Its spectrum consists of eigenvalues,
since `(H - z) u = f` can be solved as soon as `z` is not an eigenvalue. The operators `H_B` of the
paper, `Γ₁ u = B Γ₀ u` with a self-adjoint `B`, and the Dirichlet operator `H_D` are the examples.
-/
import RecencyTransport.Ode
import RecencyTransport.Unbounded

namespace RecencyTransport

open Set MeasureTheory ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Hilbert space `L²(a, b; E)`. -/
abbrev L2 (a b : ℝ) (E : Type*) [NormedAddCommGroup E] : Type _ := Lp E 2 (iv a b)

variable [FiniteDimensional ℂ E] {a b α : ℝ} {Θ : Submodule ℂ (Bd E × Bd E)} {u u' : ℝ → E} {z : ℂ}

omit [FiniteDimensional ℂ E] in
lemma dom_zero (Θ : Submodule ℂ (Bd E × Bd E)) (a b : ℝ) :
    Dom Θ a b (fun _ => (0 : E)) (fun _ => 0) := by
  refine ⟨⟨fun t _ => hasDerivWithinAt_const _ _ _, ac_const 0, by simp⟩, ?_⟩
  have h1 : bv0 a b (fun _ => (0 : E)) = 0 := pair_ext rfl rfl
  have h2 : bv1 a b (fun _ => (0 : E)) = 0 := pair_ext rfl (by simp [bv1])
  rw [h1, h2]
  exact Θ.zero_mem

/-- The domain of the extension with the boundary condition `(Γ₀ u, Γ₁ u) ∈ Θ`: the classes of the
functions in `Dom Θ a b`. -/
def extDom (Θ : Submodule ℂ (Bd E × Bd E)) (a b : ℝ) : Submodule ℂ (L2 a b E) where
  carrier := {g | ∃ u u', Dom Θ a b u u' ∧ g =ᵐ[iv a b] u}
  add_mem' := by
    rintro g h ⟨u, u', hu, h1⟩ ⟨v, v', hv, h2⟩
    refine ⟨_, _, hu.add_smul hv 1, ?_⟩
    filter_upwards [h1, h2, Lp.coeFn_add g h] with t h3 h4 h5
    rw [h5, Pi.add_apply, h3, h4, one_smul]
  zero_mem' := ⟨_, _, dom_zero Θ a b, Lp.coeFn_zero _ _ _⟩
  smul_mem' := by
    rintro c g ⟨u, u', hu, h1⟩
    refine ⟨_, _, (dom_zero Θ a b).add_smul hu c, ?_⟩
    filter_upwards [h1, Lp.coeFn_smul c g] with t h3 h4
    rw [h4, Pi.smul_apply, h3, zero_add]

/-- The class of `-u'' + α² u`, for a representative `u ∈ H²` of the class. -/
noncomputable def extVal (α : ℝ) (g : extDom Θ a b) : L2 a b E :=
  (g.2.choose_spec.choose_spec.1.h2.memLp_sch α).toLp _

lemma extVal_ae (g : extDom Θ a b) (h : H2 a b u u') (hg : (g : L2 a b E) =ᵐ[iv a b] u) :
    extVal α g =ᵐ[iv a b] sch α u u' := by
  have hs := g.2.choose_spec.choose_spec
  refine (hs.1.h2.memLp_sch α).coeFn_toLp.trans (hs.1.h2.sch_congr h ?_ α)
  exact hs.2.symm.trans hg

/-- The operator `u ↦ -u'' + α² u` in `L²(a, b; E)` with the boundary condition
`(Γ₀ u, Γ₁ u) ∈ Θ`. -/
noncomputable def extOp (α : ℝ) (Θ : Submodule ℂ (Bd E × Bd E)) (a b : ℝ) :
    L2 a b E →ₗ.[ℂ] L2 a b E where
  domain := extDom Θ a b
  toFun :=
    { toFun := extVal α
      map_add' := by
        intro g h
        obtain ⟨u, u', hu, h1⟩ := g.2
        obtain ⟨v, v', hv, h2⟩ := h.2
        have h3 : ((g + h : extDom Θ a b) : L2 a b E) =ᵐ[iv a b] fun t => u t + (1 : ℂ) • v t := by
          filter_upwards [h1, h2, Lp.coeFn_add (g : L2 a b E) h] with t h3 h4 h5
          rw [Submodule.coe_add, h5, Pi.add_apply, h3, h4, one_smul]
        refine Lp.ext ?_
        filter_upwards [extVal_ae (α := α) _ (hu.h2.add_smul hv.h2 1) h3,
          extVal_ae (α := α) g hu.h2 h1, extVal_ae (α := α) h hv.h2 h2,
          hu.h2.sch_add_smul hv.h2 α 1, Lp.coeFn_add (extVal α g) (extVal α h)]
          with t h4 h5 h6 h7 h8
        rw [h4, h7, h8, Pi.add_apply, h5, h6, one_smul]
      map_smul' := by
        intro c g
        obtain ⟨u, u', hu, h1⟩ := g.2
        have h0 := dom_zero Θ a b
        have h3 : ((c • g : extDom Θ a b) : L2 a b E) =ᵐ[iv a b]
            fun t => (0 : E) + c • u t := by
          filter_upwards [h1, Lp.coeFn_smul c (g : L2 a b E)] with t h3 h5
          rw [Submodule.coe_smul, h5, Pi.smul_apply, h3, zero_add]
        refine Lp.ext ?_
        filter_upwards [extVal_ae (α := α) _ (h0.h2.add_smul hu.h2 c) h3,
          extVal_ae (α := α) g hu.h2 h1, h0.h2.sch_add_smul hu.h2 α c,
          Lp.coeFn_smul c (extVal α g)] with t h4 h5 h7 h8
        rw [h4, h7, RingHom.id_apply, h8, Pi.smul_apply, h5]
        simp [sch] }

lemma mem_ext {g : L2 a b E} :
    g ∈ (extOp α Θ a b).domain ↔ ∃ u u', Dom Θ a b u u' ∧ g =ᵐ[iv a b] u := Iff.rfl

/-- The values of the operator: `H u = -u'' + α² u`, for any representative in `H²`. -/
lemma ext_apply (g : (extOp α Θ a b).domain) (h : H2 a b u u') (hg : (g : L2 a b E) =ᵐ[iv a b] u) :
    extOp α Θ a b g =ᵐ[iv a b] sch α u u' := extVal_ae g h hg

/-- The element of the domain given by a function. -/
noncomputable def Dom.toExt (α : ℝ) (h : Dom Θ a b u u') : (extOp α Θ a b).domain :=
  ⟨h.h2.memLp.toLp u, u, u', h, h.h2.memLp.coeFn_toLp⟩

lemma Dom.coe_toExt (h : Dom Θ a b u u') :
    ((h.toExt α : (extOp α Θ a b).domain) : L2 a b E) =ᵐ[iv a b] u := h.h2.memLp.coeFn_toLp

lemma Dom.ext_toExt (h : Dom Θ a b u u') : extOp α Θ a b (h.toExt α) =ᵐ[iv a b] sch α u u' :=
  ext_apply _ h.h2 h.coe_toExt

/-- `z` is an eigenvalue exactly if `-u'' + α² u = z u` has a solution in the domain that is not
zero. -/
lemma isEigenvalue_iff (hab : a < b) : IsEigenvalue (extOp α Θ a b) z ↔
    ∃ u u', Dom Θ a b u u' ∧ (∀ᵐ t ∂iv a b, sch α u u' t = z • u t) ∧ ∃ t ∈ Icc a b, u t ≠ 0 := by
  constructor
  · rintro ⟨g, hg, h1⟩
    obtain ⟨u, u', hu, h2⟩ := g.2
    refine ⟨u, u', hu, ?_, ?_⟩
    · filter_upwards [ext_apply g hu.h2 h2, h2, Lp.coeFn_smul z (g : L2 a b E)] with t h3 h4 h5
      rw [← h3, h1, h5, Pi.smul_apply, h4]
    · by_contra! h3
      refine hg (Lp.ext ?_)
      filter_upwards [h2, Lp.coeFn_zero E 2 (iv a b), ae_restrict_mem measurableSet_Ioc]
        with t h4 h5 h6
      rw [h4, h3 t (Ioc_subset_Icc_self h6), h5, Pi.zero_apply]
  · rintro ⟨u, u', hu, h1, t, ht, h2⟩
    refine ⟨hu.toExt α, fun h3 => h2 ?_, Lp.ext ?_⟩
    · refine eqOn_zero_of_ae hab hu.h2.continuousOn ?_ t ht
      have h4 := hu.coe_toExt (α := α)
      rw [h3] at h4
      filter_upwards [h4, Lp.coeFn_zero E 2 (iv a b)] with s h5 h6
      rw [← h5, h6, Pi.zero_apply]
    · filter_upwards [hu.ext_toExt (α := α), h1, hu.coe_toExt (α := α),
        Lp.coeFn_smul z ((hu.toExt α : (extOp α Θ a b).domain) : L2 a b E)] with s h3 h4 h5 h6
      rw [h3, h4, h6, Pi.smul_apply, h5]

/-! ### Self-adjoint boundary conditions -/

/-- `Θ` is a self-adjoint relation in `ℂ² ⊗ E`: it is symmetric, and its dimension is that of
`ℂ² ⊗ E`. -/
structure IsSelfAdjRel (Θ : Submodule ℂ (Bd E × Bd E)) : Prop where
  symm : ∀ p ∈ Θ, ∀ q ∈ Θ, inner ℂ p.2 q.1 = inner ℂ p.1 q.2
  dim : Module.finrank ℂ Θ = Module.finrank ℂ (Bd E)

/-- By Green's identity the extension is symmetric if the relation is. -/
theorem isSymm_ext (hab : a ≤ b) (α : ℝ) (hΘ : IsSelfAdjRel Θ) : IsSymm (extOp α Θ a b) := by
  intro g h
  obtain ⟨u, u', hu, h1⟩ := g.2
  obtain ⟨v, v', hv, h2⟩ := h.2
  have h3 := hu.h2.green hab hv.h2 α
  rw [hΘ.symm _ hu.bc _ hv.bc, sub_self, sub_eq_zero] at h3
  rw [L2.inner_def, L2.inner_def]
  refine (integral_congr_ae ?_).trans (h3.trans (integral_congr_ae ?_))
  · filter_upwards [ext_apply g hu.h2 h1, h2] with t h4 h5
    rw [h4, h5]
  · filter_upwards [ext_apply h hv.h2 h2, h1] with t h4 h5
    rw [h4, h5]

/-- `H - z` is onto if `z` is not an eigenvalue. -/
lemma onto_ext (hab : a < b) (α : ℝ) (hΘ : IsSelfAdjRel Θ)
    (hz : ¬ IsEigenvalue (extOp α Θ a b) z) : Onto (extOp α Θ a b) z := by
  intro f
  rw [isEigenvalue_iff hab] at hz
  push Not at hz
  obtain ⟨u, u', hu, h1⟩ := exists_solution hab α z hΘ.dim hz (Lp.memLp f)
  refine ⟨hu.toExt α, Lp.ext ?_⟩
  filter_upwards [hu.ext_toExt (α := α), h1, hu.coe_toExt (α := α),
    Lp.coeFn_smul z ((hu.toExt α : (extOp α Θ a b).domain) : L2 a b E),
    Lp.coeFn_sub (extOp α Θ a b (hu.toExt α))
      (z • ((hu.toExt α : (extOp α Θ a b).domain) : L2 a b E))] with t h3 h4 h5 h6 h7
  rw [h7, Pi.sub_apply, h6, Pi.smul_apply, h3, h5, h4]

lemma not_isEigenvalue_conj (hab : a ≤ b) (hΘ : IsSelfAdjRel Θ)
    (hz : ¬ IsEigenvalue (extOp α Θ a b) z) : ¬ IsEigenvalue (extOp α Θ a b) (conj z) := fun h => by
  have h1 := (isSymm_ext hab α hΘ).eigenvalue_real h
  rw [Complex.conj_conj] at h1
  rw [← h1] at h
  exact hz h

/-- If `z` is not an eigenvalue, then `H - z` has a bounded inverse. -/
theorem exists_resolvent_ext (hab : a < b) (hΘ : IsSelfAdjRel Θ)
    (hz : ¬ IsEigenvalue (extOp α Θ a b) z) : ∃ R, IsResolvent (extOp α Θ a b) z R :=
  (isSymm_ext hab.le α hΘ).exists_resolvent (onto_ext hab α hΘ hz)
    (onto_ext hab α hΘ (not_isEigenvalue_conj hab.le hΘ hz))

/-- The spectrum of a self-adjoint extension consists of its eigenvalues. -/
theorem spec_ext (hab : a < b) (α : ℝ) (hΘ : IsSelfAdjRel Θ) :
    Spec (extOp α Θ a b) = {z | IsEigenvalue (extOp α Θ a b) z} := by
  ext z
  refine ⟨fun h => ?_, IsEigenvalue.mem_spec⟩
  by_contra h1
  exact h (exists_resolvent_ext hab hΘ h1)

/-- The extensions given by self-adjoint relations are self-adjoint operators. This is used in
Section 3 for `H_B` with `B = B*` and for `H_D`. -/
theorem isSelfAdjoint_ext (hab : a < b) (α : ℝ) (hΘ : IsSelfAdjRel Θ) :
    IsSelfAdjoint (extOp α Θ a b) := by
  have h1 : ¬ IsEigenvalue (extOp α Θ a b) Complex.I := fun h => by
    have := (isSymm_ext hab.le α hΘ).eigenvalue_real h
    rw [Complex.conj_I, neg_eq_self] at this
    exact Complex.I_ne_zero this
  exact (isSymm_ext hab.le α hΘ).isSelfAdjoint (onto_ext hab α hΘ h1)
    (onto_ext hab α hΘ (not_isEigenvalue_conj hab.le hΘ h1))

/-! ### The operators `H_B` and `H_D` -/

omit [FiniteDimensional ℂ E] in
lemma mem_graph {B : Bd E →ₗ[ℂ] Bd E} {p : Bd E × Bd E} : p ∈ B.graph ↔ p.2 = B p.1 := Iff.rfl

omit [FiniteDimensional ℂ E] in
/-- The condition `Γ₁ u = B Γ₀ u` with `B = B*` is a self-adjoint relation. -/
lemma isSelfAdjRel_graph {B : Bd E →ₗ[ℂ] Bd E} (hB : B.IsSymmetric) : IsSelfAdjRel B.graph where
  symm p hp q hq := by rw [mem_graph.1 hp, mem_graph.1 hq]; exact hB _ _
  dim := by
    rw [LinearMap.graph_eq_range_prod]
    exact LinearMap.finrank_range_of_inj fun x y h => congrArg Prod.fst h

/-- The extension `H_B`: the domain is `{u ∈ H² : Γ₁ u = B Γ₀ u}`. -/
noncomputable abbrev HB (α : ℝ) (B : Bd E →ₗ[ℂ] Bd E) (a b : ℝ) : L2 a b E →ₗ.[ℂ] L2 a b E :=
  extOp α B.graph a b

/-- The Dirichlet condition `Γ₀ u = 0`. -/
def dirichlet (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Submodule ℂ (Bd E × Bd E) := LinearMap.range (LinearMap.inr ℂ (Bd E) (Bd E))

omit [FiniteDimensional ℂ E] in
lemma mem_dirichlet {p : Bd E × Bd E} : p ∈ dirichlet E ↔ p.1 = 0 := by
  constructor
  · rintro ⟨q, rfl⟩; rfl
  · intro h; exact ⟨p.2, Prod.ext h.symm rfl⟩

omit [FiniteDimensional ℂ E] in
lemma isSelfAdjRel_dirichlet : IsSelfAdjRel (dirichlet E) where
  symm p hp q hq := by
    rw [mem_dirichlet.1 hp, mem_dirichlet.1 hq, inner_zero_left, inner_zero_right]
  dim := LinearMap.finrank_range_of_inj fun x y h => congrArg Prod.snd h

/-- The Dirichlet operator `H_D`: the domain is `{u ∈ H² : u(a) = u(b) = 0}`. -/
noncomputable abbrev HD (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (α a b : ℝ) : L2 a b E →ₗ.[ℂ] L2 a b E := extOp α (dirichlet E) a b

end RecencyTransport
