/-
"Albert 27", Proposition 7.5 and Theorem 7.8: the modules of dimension 324 and 273 are irreducible.

Let `K` be a module with an invariant positive definite form, and `ℓ` a linear form on `K` such that
the forms `ℓ ∘ g` separate the vectors of `K`. If every vector of `K` that is fixed by the
stabilizer of `ℓ` and killed by `ℓ` is 0, then `K` is irreducible (`zonal` in `SymTensor.lean`).

For the complement of `Der(J)` in `so(V)` take a frame `(a, b, c)` and `ℓ(A) = q(Aa, b)`. If all the
numbers `q(Aa, b)` are 0, then `A` is a derivation, since `q(Ax, x*x) = 0` for every `x` by the
spectral theorem. A skew operator that commutes with the stabilizer of the frame is 0 on the blocks
`V₁₂`, `V₂₃`, `V₃₁` and preserves the plane of the frame. This needs `n ≠ 8`: for `n = 8` the
automorphisms used here do not suffice.

For the kernel of `(q, *)` on `Sym²V` a tensor is read as a self-adjoint operator `T`, and
`ℓ(T) = q(Tw, w)` for an idempotent vector `w`. If `T` commutes with the stabilizer of `w`, then `T`
is a combination of `1`, `L_w` and `q(w,·)w`, and `T` is orthogonal to these if it lies in the
kernel and `ℓ(T) = 0`.
-/
import Albert27.Channels
import Albert27.Stabilizer
import Albert27.Abelian
import Albert27.TraceForm

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open LinearMap (trace)
open Module (Basis finrank)
open TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}

/-! ### Operators that commute with the stabilizer of a frame -/

/-- A vector that the Peirce reflection of `w` maps to its negative lies in `V_½(w)`. -/
lemma mem_half_of_refl {w x : V} (hw : IsIdem E w) (h : refl hw x = -x) : x ∈ half E w := by
  obtain ⟨u, hu, v, hv, hx⟩ := hw.decomp x
  have h1 : refl hw x = x - (2 : ℝ) • u := by
    rw [refl_apply]
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    rw [map_add, map_add, map_smul, reflMap_self hw, reflMap_half hw hu, reflMap_neg hw hv]
    module
  have h2 : x = u := by
    rw [h1] at h
    linear_combination (norm := module) (2⁻¹ : ℝ) • h
  rwa [h2]

/-- An operator that commutes with the automorphisms fixing a frame preserves `V₁₂`. -/
lemma comm_block (f : Frame E) {A : V →ₗ[ℝ] V}
    (hA : ∀ g ∈ Aut E, g f.a = f.a → g f.b = f.b → g f.c = f.c → ∀ x, A (g x) = g (A x))
    {u : V} (hu : u ∈ f.U) : A u ∈ f.U := by
  obtain ⟨ha, hb, hc⟩ := refl_frame f
  obtain ⟨hb', hc', ha'⟩ := refl_frame f.rot
  refine ⟨mem_half_of_refl f.ha ?_, mem_half_of_refl f.hb ?_⟩
  · rw [← hA _ (refl_mem f.ha) ha hb hc u, refl_apply, reflMap_half f.ha hu.1, map_neg]
  · rw [← hA _ (refl_mem f.hb) ha' hb' hc' u, refl_apply, reflMap_half f.hb hu.2, map_neg]

variable (hE : IsCarrier E)

include hE

/-- For `n ≠ 8` a skew operator that commutes with the automorphisms fixing a frame is 0 on `V₁₂`:
if `z` in `V₁₂` is orthogonal to `u` and `Au`, the product of the reflections at `u` and at `z` maps
`u` to `-u` and `Au` to `Au`. -/
lemma IsCarrier.skew_block (hn : finrank ℝ V ≠ 8) (f : Frame E) {A : V →ₗ[ℝ] V} (hs : A ∈ E.so)
    (hA : ∀ g ∈ Aut E, g f.a = f.a → g f.b = f.b → g f.c = f.c → ∀ x, A (g x) = g (A x))
    {u : V} (hu : u ∈ f.U) : A u = 0 := by
  have := hE.finite
  have hd := hE.finrank_U f
  have h3 := hE.three_le
  have hAu := comm_block f hA hu
  have h0 : ∀ x, E.B x (A x) = 0 := fun x => by
    have h1 := mem_so.1 hs x x
    rw [E.symm] at h1
    linarith
  by_cases hu0 : u = 0
  · rw [hu0, map_zero]
  by_cases h2 : 3 ≤ finrank ℝ f.U
  · obtain ⟨t, ht0, ht⟩ := hE.exists_unit hu0 (c := 9 / 2) (by norm_num)
    obtain ⟨z, hz, h1z, h2z, hzz⟩ := hE.exists_orth h2 u (A u)
    obtain ⟨g, hg, ga, gb, gc, gy⟩ := exists_flip f (f.U.smul_mem t hu) ht
    obtain ⟨k, hk, ka, kb, kc, ky⟩ := exists_flip f hz hzz
    have e1 : g u = u := by
      refine smul_right_injective V ht0.ne' ?_
      change t • g u = t • u
      rw [← map_smul, gy _ (f.U.smul_mem t hu), ht]
      module
    have e2 : k u = -u := by rw [ky u hu, E.symm, h1z, mul_zero, zero_smul, add_zero]
    have e3 : g (A u) = -A u := by
      rw [gy _ hAu, map_smul, LinearMap.smul_apply, h0, smul_zero, mul_zero, zero_smul, add_zero]
    have e4 : k (A u) = -A u := by rw [ky _ hAu, E.symm, h2z, mul_zero, zero_smul, add_zero]
    have h := hA (k * g) (mul_mem hk hg) (by change k (g f.a) = _; rw [ga, kb])
      (by change k (g f.b) = _; rw [gb, ka]) (by change k (g f.c) = _; rw [gc, kc]) u
    change A (k (g u)) = k (g (A u)) at h
    rw [e1, e2, e3, map_neg, map_neg, e4, neg_neg] at h
    have h' : (2 : ℝ) • A u = 0 := by linear_combination (norm := module) -h
    exact (smul_eq_zero.1 h').resolve_left (by norm_num)
  · have h1 : finrank ℝ f.U = 1 := by omega
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨u, hu⟩ : f.U)
      (fun h => hu0 (congrArg Subtype.val h))).1 h1 ⟨A u, hAu⟩
    have hc : c • u = A u := congrArg Subtype.val hc
    have h4 := h0 u
    rw [← hc, map_smul, smul_eq_mul] at h4
    rw [← hc, (mul_eq_zero.1 h4).resolve_right (hE.pos u hu0).ne', zero_smul]

/-- For `n ≠ 8` a skew operator `A` that commutes with the automorphisms fixing a frame `(a, b, c)`
is 0 if `q(Aa, b) = 0`. -/
lemma IsCarrier.skew_eq_zero (hn : finrank ℝ V ≠ 8) (f : Frame E) {A : V →ₗ[ℝ] V} (hs : A ∈ E.so)
    (hA : ∀ g ∈ Aut E, g f.a = f.a → g f.b = f.b → g f.c = f.c → ∀ x, A (g x) = g (A x))
    (h : E.B (A f.a) f.b = 0) : A = 0 := by
  have hU : ∀ u ∈ f.U, A u = 0 := fun u hu => hE.skew_block hn f hs hA hu
  have hU1 : ∀ u ∈ f.rot.U, A u = 0 := fun u hu =>
    hE.skew_block hn f.rot hs (fun g hg h1 h2 h3 => hA g hg h3 h1 h2) hu
  have hU2 : ∀ u ∈ f.rot.rot.U, A u = 0 := fun u hu =>
    hE.skew_block hn f.rot.rot hs (fun g hg h1 h2 h3 => hA g hg h2 h3 h1) hu
  have h0 : ∀ x, E.B (A x) x = 0 := fun x => by
    have h1 := mem_so.1 hs x x
    rw [E.symm x] at h1
    linarith
  have hba : E.B (A f.b) f.a = 0 := by rw [mem_so.1 hs, E.symm, h, neg_zero]
  have key : ∀ x, E.B (A x) f.a = 0 → E.B (A x) f.b = 0 → A x = 0 := by
    intro x h1 h2
    refine hE.eq_zero ?_
    obtain ⟨s, t, u, hu, v, hv, w, hw, hy⟩ := f.decomp (A x)
    have e : ∀ y, A y = 0 → E.B (A x) y = 0 := fun y hy => by
      rw [mem_so.1 hs, hy, map_zero, neg_zero]
    have h3 : E.B (A x) (s • f.a + t • (f.b - f.c) + u + v + w) = 0 := by
      simp only [map_add, map_smul, map_sub, f.c_eq, map_neg, h1, h2, e u (hU u hu),
        e v (hU1 v hv), e w (hU2 w hw), neg_zero, sub_zero, smul_zero, add_zero]
    rwa [← hy] at h3
  have ha := key f.a (h0 f.a) h
  have hb := key f.b hba (h0 f.b)
  refine LinearMap.ext fun x => ?_
  obtain ⟨s, t, u, hu, v, hv, w, hw, hy⟩ := f.decomp x
  rw [hy, f.c_eq]
  simp only [map_add, map_smul, map_sub, map_neg, ha, hb, hU u hu, hU1 v hv, hU2 w hw]
  simp

/-- A skew operator `A` with `q(Aa, b) = 0` for all frames is a derivation of `J`. -/
lemma IsCarrier.der_of_frames {A : Module.End ℝ V} (hs : A ∈ E.so)
    (h : ∀ f : Frame E, E.B (A f.a) f.b = 0) : A ∈ E.kerDefect := by
  have h0 : ∀ x, E.B (A x) x = 0 := fun x => by
    have h1 := mem_so.1 hs x x
    rw [E.symm x] at h1
    linarith
  -- the cubic form of `D_c A` is zero
  have h1 : ∀ x, E.Dc A x x x = 0 := by
    intro x
    obtain ⟨f, r, s, t, -, hx⟩ := hE.spectral x
    have h2 : E.Dc A x x x = 3 * E.B (A x) (E.mul x x) := by
      rw [Dc_apply, E.c_swap x (A x), E.c_swap' x x, E.c_swap x (A x)]
      change E.B (E.mul (A x) x) x + E.B (E.mul (A x) x) x + E.B (E.mul (A x) x) x = _
      rw [E.assoc_form]; ring
    have ab := h f
    have bc : E.B (A f.b) f.c = 0 := h f.rot
    have ca : E.B (A f.c) f.a = 0 := h f.rot.rot
    have ba : E.B (A f.b) f.a = 0 := h f.swap
    have cb : E.B (A f.c) f.b = 0 := h f.rot.swap
    have ac : E.B (A f.a) f.c = 0 := h f.rot.rot.swap
    have hbc : E.mul f.b f.c = f.a := f.rot.mul_ab
    have hca : E.mul f.c f.a = f.b := f.rot.rot.mul_ab
    rw [h2, hx, diag]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, f.ha.2, f.hb.2, f.hc.2,
      f.mul_ab, hbc, hca, E.comm f.b f.a, E.comm f.c f.b, E.comm f.a f.c, ab, bc, ca, ba, cb, ac,
      h0, smul_zero, add_zero, mul_zero]
  refine ⟨hs, ?_⟩
  have h2 : ∀ x y, E.Dc A x x y = 0 := by
    intro x y
    have a1 := h1 (x + y)
    have a2 := h1 (x - y)
    have a3 := h1 x
    have a4 := h1 y
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, E.Dc_swap A y x,
      E.Dc_swap' A x y x, a3, a4, E.Dc_swap' A y y x] at a1 a2
    linarith
  ext x z y
  have a1 := h2 (x + z) y
  simp only [map_add, LinearMap.add_apply, h2, E.Dc_swap A z x] at a1
  change E.Dc A x z y = 0
  linarith

/-! ### The module of dimension 273 -/

section Antisymmetric

variable (E) in
omit hE in
/-- The action of `Aut(J)` on `so(V)` by conjugation. -/
def autSoRep : Representation ℝ (Aut E) E.so := (soRep E).comp (Subgroup.inclusion aut_le_orth)

omit hE in
lemma autSoRep_apply (g : Aut E) (A : E.so) (x : V) :
    (autSoRep E g A : Module.End ℝ V) x = g.1 ((A : Module.End ℝ V) (g.1.symm x)) := rfl

omit hE in
/-- The linear form `A ↦ q(Aa, b)` of a frame. -/
def planeForm (f : Frame E) : E.so →ₗ[ℝ] ℝ :=
  (E.B.flip f.b) ∘ₗ (LinearMap.applyₗ f.a) ∘ₗ soVal

omit hE in
lemma planeForm_apply (f : Frame E) (A : E.so) :
    planeForm f A = E.B ((A : Module.End ℝ V) f.a) f.b := rfl

omit hE in
lemma pair_autSoRep (g : Aut E) (A A' : E.so) :
    E.pair (autSoRep E g A) (autSoRep E g A') = E.pair A A' := by
  have h : ((autSoRep E g A : Module.End ℝ V) * (autSoRep E g A' : Module.End ℝ V)) =
      g.1.conj ((A : Module.End ℝ V) * A') := by
    refine LinearMap.ext fun x => ?_
    change g.1 ((A : Module.End ℝ V) (g.1.symm (g.1 ((A' : Module.End ℝ V) (g.1.symm x))))) = _
    rw [g.1.symm_apply_apply]; rfl
  rw [pair_apply, pair_apply, h, LinearMap.trace_conj']

lemma IsCarrier.exists_a_frame : Nonempty (Frame E) := by
  obtain ⟨f, -⟩ := hE.spectral 0
  exact ⟨f⟩

/-- For `n ≠ 8` the orthogonal complement of `Der(J)` in `so(V)` is an irreducible module of
`Aut(J)`. -/
theorem IsCarrier.irreducible_so (hn : finrank ℝ V ≠ 8) (U : Submodule ℝ E.so)
    (hU : U ≤ LinearMap.ker (curvSo hE))
    (h : ∀ (g : V ≃ₗ[ℝ] V) (hg : g ∈ Aut E), ∀ A ∈ U, soRep E ⟨g, aut_le_orth hg⟩ A ∈ U) :
    U = ⊥ ∨ U = LinearMap.ker (curvSo hE) := by
  have := hE.finite
  obtain ⟨f⟩ := hE.exists_a_frame
  refine zonal (autSoRep E) _ E.pair (fun s t => E.pair_symm s t) (fun t _ h0 => ?_)
    (fun g t ht => ?_) (fun g s _ t _ => pair_autSoRep g s t) (planeForm f) (fun t ht h1 => ?_)
    (fun t ht h1 h2 => ?_) U hU (fun g t ht => h g.1 g.2 t ht)
  · have h1 := trace_sq_neg E.symm hE.pos (mem_so.1 t.2) fun h => h0 (Subtype.ext h)
    rw [pair_apply]
    linarith
  · refine LinearMap.mem_ker.2 (Subtype.ext ?_)
    have h1 := curvSo_soRep hE g.2 t
    rw [LinearMap.mem_ker.1 ht] at h1
    exact h1.trans (map_zero (conjRep V g.1))
  · have h2 : t ∈ E.kerSo := (E.mem_kerSo t).2 (hE.der_of_frames t.2 fun f' => by
      obtain ⟨g, hg, ga, gb, -⟩ := hE.frame_transitive f f'
      have h3 := h1 (⟨g, hg⟩⁻¹ : Aut E)
      rw [planeForm_apply, autSoRep_apply] at h3
      change E.B (g.symm ((t : Module.End ℝ V) (g f.a))) f.b = 0 at h3
      rwa [orth_symm (aut_le_orth hg), ga, gb] at h3)
    exact Submodule.disjoint_def.1 (isCompl_kerSo hE).disjoint t h2 ht
  · refine Subtype.ext (hE.skew_eq_zero hn f t.2 (fun g hg ga gb _ x => ?_) h2)
    have ga' : g.symm f.a = f.a := (LinearEquiv.symm_apply_eq g).2 ga.symm
    have gb' : g.symm f.b = f.b := (LinearEquiv.symm_apply_eq g).2 gb.symm
    have h3 := h1 ⟨g, hg⟩ fun s _ => by
      rw [planeForm_apply, planeForm_apply, autSoRep_apply]
      change E.B (g ((s : Module.End ℝ V) (g.symm f.a))) f.b = _
      rw [orth_apply (aut_le_orth hg), ga', gb']
    have h4 := congrArg (fun A : E.so => (A : Module.End ℝ V) (g x)) h3
    change g ((t : Module.End ℝ V) (g.symm (g x))) = _ at h4
    rw [g.symm_apply_apply] at h4
    exact h4.symm

/-- Proposition 7.5 and Theorem 7.8: the kernel of `D : Λ²V → Der(J)`, for `n = 26` of dimension
273, is an irreducible module of `Aut(J)`. This holds for `n = 5, 14, 26`. -/
theorem IsCarrier.irreducible_ext (hn : finrank ℝ V ≠ 8) (U : Submodule ℝ (⋀[ℝ]^2 V))
    (hU : U ≤ LinearMap.ker (curv hE))
    (h : ∀ g ∈ Aut E, ∀ t ∈ U, exteriorPower.map 2 g.toLinearMap t ∈ U) :
    U = ⊥ ∨ U = LinearMap.ker (curv hE) := by
  have key := hE.irreducible_so hn (U.map (extEquiv hE).toLinearMap)
    (by
      rintro _ ⟨t, ht, rfl⟩
      exact hU ht)
    (by
      rintro g hg _ ⟨t, ht, rfl⟩
      exact ⟨_, h g hg t ht, extSo_map ⟨g, aut_le_orth hg⟩ t⟩)
  refine key.imp (fun h0 => ?_) fun h1 => le_antisymm hU fun t ht => ?_
  · exact (Submodule.map_eq_bot_iff (e := extEquiv hE) (p := U)).1 h0
  · have h2 : extEquiv hE t ∈ U.map (extEquiv hE).toLinearMap := h1 ▸ ht
    obtain ⟨s, hs, hst⟩ := h2
    exact (extEquiv hE).injective hst ▸ hs

/-- Theorem 7.8: the tangent space `T_d(O(V,q)·d)`, the image of `A ↦ A·d` on `so(V)`, is an
irreducible module of `Aut(J)`, for `n = 5, 14, 26`. -/
theorem IsCarrier.irreducible_tangent (hn : finrank ℝ V ≠ 8) (U : Submodule ℝ E.Tri)
    (hU : U ≤ LinearMap.range E.DcSo) (h : ∀ g ∈ Aut E, ∀ F ∈ U, triRep E g F ∈ U) :
    U = ⊥ ∨ U = LinearMap.range E.DcSo := by
  have h0 : ∀ F ∈ LinearMap.range E.DcSo, ∃ A ∈ LinearMap.ker (curvSo hE), E.DcSo A = F := by
    rintro _ ⟨A, rfl⟩
    have h1 : A ∈ E.kerSo ⊔ LinearMap.ker (curvSo hE) := by
      rw [(isCompl_kerSo hE).sup_eq_top]; trivial
    obtain ⟨A₁, h2, A₂, h3, rfl⟩ := Submodule.mem_sup.1 h1
    exact ⟨A₂, h3, by rw [map_add, LinearMap.mem_ker.1 (show A₁ ∈ LinearMap.ker E.DcSo from h2),
      zero_add]⟩
  have key := hE.irreducible_so hn (U.comap E.DcSo ⊓ LinearMap.ker (curvSo hE)) inf_le_right
    fun g hg A hA => ⟨by
      change E.DcSo _ ∈ U
      rw [DcSo_soRep hg]
      exact h g hg _ hA.1, by
      refine LinearMap.mem_ker.2 (Subtype.ext ?_)
      have h1 := curvSo_soRep hE hg A
      rw [LinearMap.mem_ker.1 hA.2] at h1
      exact h1.trans (map_zero (conjRep V g))⟩
  refine key.imp (fun h1 => ?_) fun h1 => le_antisymm hU fun F hF => ?_
  · rw [eq_bot_iff]
    intro F hF
    obtain ⟨A, hA, rfl⟩ := h0 F (hU hF)
    have h2 : A ∈ (⊥ : Submodule ℝ E.so) := h1 ▸ ⟨hF, hA⟩
    rw [(Submodule.mem_bot ℝ).1 h2, map_zero]
    exact zero_mem _
  · obtain ⟨A, hA, rfl⟩ := h0 F hF
    exact (h1.symm ▸ hA : A ∈ U.comap E.DcSo ⊓ LinearMap.ker (curvSo hE)).1

end Antisymmetric

/-! ### Modules of symmetric tensors -/

section Tensor

variable {W Γ : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] [Group Γ]
  {β : LinearMap.BilinForm ℝ W}

omit hE

/-- The form `(s, t) ↦ Tr(s t)` on `W ⊗ W`, where a tensor is read as an operator. -/
def opForm (β : LinearMap.BilinForm ℝ W) : LinearMap.BilinForm ℝ (W ⊗[ℝ] W) :=
  ((LinearMap.mul ℝ (Module.End ℝ W)).compr₂ (trace ℝ W)).compl₁₂ (op β) (op β)

omit [FiniteDimensional ℝ W] in
lemma opForm_apply (s t : W ⊗[ℝ] W) : opForm β s t = trace ℝ W (op β s * op β t) := rfl

/-- Let a group act by isometries on a Euclidean space `W`, let `K` be an invariant space of
symmetric tensors, read as operators, and `u` a vector of `W`. Assume that (1) an operator `T` in
`K` with `q(Tv, v) = 0` for all `v` in the orbit of `u` is 0, and (2) an operator `T` in `K` that
commutes with the elements that fix `u` is a sum of a multiple of `q(u,·)u` and of an operator `R`
with `Tr(TR) = 0`. Then `K` is irreducible. -/
theorem tensor_irreducible (hs : ∀ x y, β x y = β y x) (hp : ∀ x, x ≠ 0 → 0 < β x x)
    (σ : Representation ℝ Γ W) (hσ : ∀ g x y, β (σ g x) (σ g y) = β x y)
    (K : Submodule ℝ (W ⊗[ℝ] W)) (hKs : K ≤ symTensor ℝ W)
    (hK : ∀ g, ∀ t ∈ K, σ.tprod σ g t ∈ K) (u : W)
    (h1 : ∀ t ∈ K, (∀ g, β (op β t (σ g u)) (σ g u) = 0) → op β t = 0)
    (h2 : ∀ t ∈ K, (∀ g, σ g u = u → ∀ x, op β t (σ g x) = σ g (op β t x)) →
      ∃ (R : Module.End ℝ W) (γ : ℝ), op β t = R + γ • (β u).smulRight u ∧
        trace ℝ W (op β t * R) = 0)
    (U : Submodule ℝ (W ⊗[ℝ] W)) (hU : U ≤ K) (h : ∀ g, ∀ t ∈ U, σ.tprod σ g t ∈ U) :
    U = ⊥ ∨ U = K := by
  have hnd : β.Nondegenerate := by
    have h : ∀ x, (∀ y, β x y = 0) → x = 0 := fun x h => by
      by_contra h0
      exact (hp x h0).ne' (h x)
    exact ⟨h, fun x h3 => h x fun y => (hs x y).trans (h3 y)⟩
  have hinj := op_injective β hnd
  have hgg : ∀ g x, σ g (σ g⁻¹ x) = x := fun g x => by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hgg' : ∀ g x, σ g⁻¹ (σ g x) = x := fun g x => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  have hop : ∀ g t x, op β (σ.tprod σ g t) (σ g x) = σ g (op β t x) := fun g t x =>
    op_map β (hσ g) t x
  have hop' : ∀ g t, op β (σ.tprod σ g t) = σ g * op β t * σ g⁻¹ := fun g t => by
    refine LinearMap.ext fun x => ?_
    conv_lhs => rw [← hgg g x]
    rw [hop]; rfl
  let ℓ : W ⊗[ℝ] W →ₗ[ℝ] ℝ := (β.flip u) ∘ₗ (LinearMap.applyₗ u) ∘ₗ op β
  have hℓ : ∀ t, ℓ t = β (op β t u) u := fun _ => rfl
  have hℓg : ∀ g t, ℓ (σ.tprod σ g t) = β (op β t (σ g⁻¹ u)) (σ g⁻¹ u) := fun g t => by
    rw [hℓ]
    conv_lhs => rw [← hgg g u]
    rw [hop, hσ]
  refine zonal (σ.tprod σ) K (opForm β) (fun s t => ?_) (fun t ht h0 => ?_) hK
    (fun g s _ t _ => ?_) ℓ (fun t ht h3 => ?_) (fun t ht h3 h4 => ?_) U hU h
  · rw [opForm_apply, opForm_apply, LinearMap.trace_mul_comm]
  · rw [opForm_apply]
    exact trace_sq_pos hs hp (op_self_adjoint β hs (hKs ht)) fun h =>
      h0 (hinj (by rw [h, map_zero]))
  · rw [opForm_apply, opForm_apply, hop', hop', LinearMap.trace_mul_comm,
      show σ g * op β t * σ g⁻¹ * (σ g * op β s * σ g⁻¹) =
        σ g * (op β t * op β s * σ g⁻¹) from LinearMap.ext fun x => by
          simp only [Module.End.mul_apply, hgg'],
      LinearMap.trace_mul_comm,
      show op β t * op β s * σ g⁻¹ * σ g = op β t * op β s from LinearMap.ext fun x => by
          simp only [Module.End.mul_apply, hgg'], LinearMap.trace_mul_comm]
  · refine hinj ?_
    rw [map_zero]
    refine h1 t ht fun g => ?_
    have h5 := h3 g⁻¹
    rwa [hℓg, inv_inv] at h5
  · refine hinj ?_
    rw [map_zero]
    obtain ⟨R, γ, hR, hT⟩ := h2 t ht fun g hg x => by
      have hg' : σ g⁻¹ u = u := by
        conv_lhs => rw [← hg]
        exact hgg' g u
      have h5 := h3 g fun s _ => by rw [hℓg, hg', hℓ]
      rw [← hop, h5]
    by_contra h0
    refine (trace_sq_pos hs hp (op_self_adjoint β hs (hKs ht)) h0).ne' ?_
    have h5 : op β t * (β u).smulRight u = (β u).smulRight (op β t u) :=
      LinearMap.ext fun x => by
        simp only [Module.End.mul_apply, LinearMap.smulRight_apply, map_smul]
    conv_lhs => rw [hR, mul_add, ← hR, map_add, hT, zero_add]
    rw [mul_smul_comm, map_smul, h5, LinearMap.trace_smulRight, hs, ← hℓ, h4, smul_zero]

omit [FiniteDimensional ℝ W] in
/-- A self-adjoint operator `T` that preserves `S` and commutes with isometries that are transitive
on the vectors of given length in `S` is a scalar on `S`. -/
theorem scalar_of_sphere (hs : ∀ x y, β x y = β y x) (hp : ∀ x, x ≠ 0 → 0 < β x x)
    {T : Module.End ℝ W} (hT : ∀ x y, β (T x) y = β x (T y)) (S : Submodule ℝ W)
    (hS : ∀ x ∈ S, T x ∈ S) (h : ∀ x ∈ S, ∀ y ∈ S, β x x = β y y →
      ∃ g : W →ₗ[ℝ] W, g x = y ∧ T (g x) = g (T x) ∧ ∀ v v', β (g v) (g v') = β v v') :
    ∃ c : ℝ, ∀ x ∈ S, T x = c • x := by
  by_cases h0 : S = ⊥
  · exact ⟨0, fun x hx => by
      rw [h0, Submodule.mem_bot] at hx
      rw [hx, map_zero, smul_zero]⟩
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hup := hp u hu0
  have hq : ∀ x ∈ S, β (T x) x = β (T u) u / β u u * β x x := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    have hxp := hp x hx0
    let r := Real.sqrt (β x x / β u u)
    have hr : r * r = β x x / β u u := Real.mul_self_sqrt (div_pos hxp hup).le
    obtain ⟨g, hg, hg', hgi⟩ := h (r • u) (S.smul_mem r hu) x hx (by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, hr]
      field_simp)
    rw [hg] at hg'
    rw [hg', ← hg, hgi, hgi]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, hr]
    field_simp
  refine ⟨β (T u) u / β u u, fun x hx => ?_⟩
  set c := β (T u) u / β u u
  have hb : ∀ y ∈ S, β (T x) y = c * β x y := by
    intro y hy
    have a1 := hq (x + y) (S.add_mem hx hy)
    have a2 := hq x hx
    have a3 := hq y hy
    have a4 : β (T y) x = β (T x) y := by rw [hT, hs]
    simp only [map_add, LinearMap.add_apply, a2, a3, a4, hs y x] at a1
    linarith
  by_contra h1
  have h2 : T x - c • x ≠ 0 := sub_ne_zero.2 h1
  have h3 : T x - c • x ∈ S := S.sub_mem (hS x hx) (S.smul_mem c hx)
  refine (hp _ h2).ne' ?_
  conv_lhs => rw [LinearMap.BilinForm.sub_left, hb _ h3, map_smul, LinearMap.smul_apply]
  rw [smul_eq_mul, sub_self]

end Tensor

/-! ### The module of dimension 324 -/

section Symmetric

omit hE

variable (E) in
/-- The action of `Aut(J)` on `V`. -/
def vecRep : Representation ℝ (Aut E) V where
  toFun g := g.1.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

lemma vecRep_apply (g : Aut E) (x : V) : vecRep E g x = g.1 x := rfl

variable (E) in
/-- The symmetric tensors that `x ⊗ y ↦ q(x,y)` and `x ⊗ y ↦ x*y` map to 0. -/
def symKer : Submodule ℝ (V ⊗[ℝ] V) :=
  symTensor ℝ V ⊓
    (LinearMap.ker (TensorProduct.lift E.B) ⊓ LinearMap.ker (TensorProduct.lift E.mul))

lemma mem_symKer {t : V ⊗[ℝ] V} : t ∈ symKer E ↔ t ∈ symTensor ℝ V ∧
    TensorProduct.lift E.B t = 0 ∧ TensorProduct.lift E.mul t = 0 := Iff.rfl

lemma symKer_eq : symKer E = (LinearMap.ker (symProj E)).map (symTensor ℝ V).subtype := by
  ext t
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨t, h1⟩, Prod.ext h2 h3, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    have h := LinearMap.mem_ker.1 hs
    exact ⟨s.2, congrArg Prod.fst h, congrArg Prod.snd h⟩

lemma map_mem_symTensor (g : V →ₗ[ℝ] V) {t : V ⊗[ℝ] V} (ht : t ∈ symTensor ℝ V) :
    TensorProduct.map g g t ∈ symTensor ℝ V := by
  have h : ∀ t, TensorProduct.comm ℝ V V (TensorProduct.map g g t) =
      TensorProduct.map g g (TensorProduct.comm ℝ V V t) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul u v => rfl
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [mem_symTensor, h, mem_symTensor.1 ht]

include hE

/-- A self-adjoint operator that commutes with the automorphisms fixing an idempotent vector `w`
is a combination of `1`, `L_w` and `q(w,·)w`. -/
theorem IsCarrier.comm_idem {w : V} (hw : IsIdem E w) {T : Module.End ℝ V}
    (hT : ∀ x y, E.B (T x) y = E.B x (T y))
    (hg : ∀ g ∈ Aut E, g w = w → ∀ x, T (g x) = g (T x)) :
    ∃ r s t : ℝ, T = r • 1 + s • E.L w + t • (E.B w).smulRight w := by
  have := hE.finite
  have hr := hg _ (refl_mem hw) (reflMap_self hw)
  -- `T` preserves the three Peirce spaces
  have hh : ∀ x ∈ half E w, T x ∈ half E w := fun x hx => mem_half_of_refl hw (by
    rw [← hr, refl_apply, reflMap_half hw hx, map_neg])
  have hTw : ∃ τ : ℝ, T w = τ • w := by
    obtain ⟨u, hu, v, hv, h⟩ := hw.decomp (T w)
    have h1 : E.B u u = 0 := by
      have h2 : E.B (T w) u = 0 := by rw [hT, hw.form_half (hh u hu)]
      rw [h] at h2
      simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hw.form_half hu,
        E.symm v u, form_half_neg hu hv, smul_zero, zero_add, add_zero] using h2
    have hu0 := hE.eq_zero h1
    obtain ⟨g, hgA, gw, gv⟩ := hE.neg_sphere hw hv ((neg E w).neg_mem hv) (by simp)
    have h3 := hg g hgA gw w
    rw [gw, h, hu0, map_add, map_add, map_zero, map_smul, gw, gv] at h3
    have h4 : (2 : ℝ) • v = 0 := by linear_combination (norm := module) h3
    have hv0 := (smul_eq_zero.1 h4).resolve_left (by norm_num)
    exact ⟨_, by rw [h, hu0, hv0, add_zero, add_zero]⟩
  obtain ⟨τ, hτ⟩ := hTw
  have hn : ∀ x ∈ neg E w, T x ∈ neg E w := by
    intro x hx
    obtain ⟨u, hu, v, hv, h⟩ := hw.decomp (T x)
    have h1 : E.B w (T x) = 0 := by rw [← hT, hτ, map_smul, LinearMap.smul_apply, hw.form_neg hx,
      smul_zero]
    have h2 : E.B u u = 0 := by
      have h2 : E.B (T x) u = 0 := by rw [hT, E.symm, form_half_neg (hh u hu) hx]
      rw [h] at h2
      simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hw.form_half hu,
        E.symm v u, form_half_neg hu hv, smul_zero, zero_add, add_zero] using h2
    rw [h, h1, hE.eq_zero h2]
    simpa using hv
  obtain ⟨l, hl⟩ := scalar_of_sphere E.symm hE.pos hT (half E w) hh fun x hx y hy hxy => by
    obtain ⟨g, hgA, gw, gx⟩ := hE.half_sphere hw hx hy hxy
    exact ⟨g.toLinearMap, gx, hg g hgA gw x, fun v v' => Aut.form hgA v v'⟩
  obtain ⟨m, hm⟩ := scalar_of_sphere E.symm hE.pos hT (neg E w) hn fun x hx y hy hxy => by
    obtain ⟨g, hgA, gw, gx⟩ := hE.neg_sphere hw hx hy hxy
    exact ⟨g.toLinearMap, gx, hg g hgA gw x, fun v v' => Aut.form hgA v v'⟩
  refine ⟨(2 * l + m) / 3, 2 / 3 * (l - m), (τ - (2 * l + m) / 3 - 2 / 3 * (l - m)) / 6,
    LinearMap.ext fun x => ?_⟩
  obtain ⟨u, hu, v, hv, hx⟩ := hw.decomp x
  rw [hx]
  simp only [map_add, map_smul, hτ, hl u hu, hm v hv, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, LinearMap.smulRight_apply, hw.form, hw.form_half hu, hw.form_neg hv,
    show E.L w w = w from hw.2, show E.L w u = _ from mem_half.1 hu,
    show E.L w v = _ from mem_neg.1 hv]
  match_scalars <;> ring

/-- Proposition 7.5: the kernel of `(q, *) : Sym²V → ℝ ⊕ V`, for `n = 26` of dimension 324, is an
irreducible module of `Aut(J)`. -/
theorem IsCarrier.irreducible_sym (U : Submodule ℝ (V ⊗[ℝ] V)) (hU : U ≤ symKer E)
    (h : ∀ g ∈ Aut E, ∀ t ∈ U, TensorProduct.map g.toLinearMap g.toLinearMap t ∈ U) :
    U = ⊥ ∨ U = symKer E := by
  have := hE.finite
  obtain ⟨f⟩ := hE.exists_a_frame
  refine tensor_irreducible E.symm hE.pos (vecRep E) (fun g x y => Aut.form g.2 x y) (symKer E)
    inf_le_left (fun g t ht => ?_) f.a (fun t ht h1 => ?_) (fun t ht h1 => ?_) U hU
    (fun g t ht => h g.1 g.2 t ht)
  · obtain ⟨h2, h3, h4⟩ := mem_symKer.1 ht
    obtain ⟨-, h5, -⟩ := hE.channels_symmetric
    obtain ⟨h6, h7⟩ := h5 g.1 g.2 t
    exact ⟨map_mem_symTensor _ h2, h6.trans h3, h7.trans (by rw [h4, map_zero])⟩
  · have hT := op_self_adjoint E.B E.symm ht.1
    have h2 : ∀ f' : Frame E, E.B (op E.B t f'.a) f'.a = 0 := fun f' => by
      obtain ⟨g, hg, ga, -, -⟩ := hE.frame_transitive f f'
      have := h1 ⟨g, hg⟩
      rwa [vecRep_apply, ga] at this
    have h3 : ∀ x, E.B (op E.B t x) x = 0 := fun x => by
      obtain ⟨f', r, s, l, -, hx⟩ := hE.spectral x
      have a1 := h2 f'
      have a2 : E.B (op E.B t f'.b) f'.b = 0 := h2 f'.rot
      have a3 : E.B (op E.B t f'.c) f'.c = 0 := h2 f'.rot.rot
      have a4 : E.B (op E.B t f'.b) f'.a = E.B (op E.B t f'.a) f'.b := by rw [hT, E.symm]
      rw [f'.c_eq] at a3
      simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, a1, a2, a4] at a3
      have a5 : E.B (op E.B t f'.a) f'.b = 0 := by linarith
      rw [hx, diag, f'.c_eq]
      simp only [map_add, map_smul, map_sub, map_neg, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.sub_apply, LinearMap.neg_apply, a1, a2, a4, a5]
      simp
    refine LinearMap.ext fun x => hE.eq_zero ?_
    have h4 : ∀ y, E.B (op E.B t x) y = 0 := fun y => by
      have a1 := h3 (x + y)
      have a2 : E.B (op E.B t y) x = E.B (op E.B t x) y := by rw [hT, E.symm]
      simp only [map_add, LinearMap.add_apply, h3, a2] at a1
      linarith
    exact h4 _
  · have hT := op_self_adjoint E.B E.symm ht.1
    obtain ⟨r, s, l, hr⟩ := hE.comm_idem f.ha hT fun g hg ga x => h1 ⟨g, hg⟩ ga x
    refine ⟨r • 1 + s • E.L f.a, l, hr, ?_⟩
    have h2 : trace ℝ V (op E.B t) = 0 := by
      rw [← one_mul (op E.B t), ← lift_eq_trace E.B E.symm 1 E.B (fun _ _ => rfl), ht.2.1]
    have h3 : trace ℝ V (E.L f.a * op E.B t) = 0 := by
      rw [← lift_eq_trace E.B E.symm (E.L f.a) (E.mul.compr₂ (E.B f.a)) fun x y => ?_]
      · have h4 : TensorProduct.lift (E.mul.compr₂ (E.B f.a)) =
            (E.B f.a) ∘ₗ TensorProduct.lift E.mul := by ext x y; rfl
        rw [h4, LinearMap.comp_apply, ht.2.2, map_zero]
      · exact (E.assoc_form f.a x y).symm
    rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, map_add, map_smul, map_smul, h2,
      LinearMap.trace_mul_comm, h3, smul_zero, smul_zero, add_zero]

end Symmetric

end

end Albert27
