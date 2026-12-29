/-
"Albert 27", Corollary 8.6: the orbit of the pair `(q, d)` under `GL(V)` and the decomposition of
its tangent space.

The orbit is in bijection with `GL(V)/Aut(J)`. The tangent space `gl(V)/Der(J)` is read as the image
of `A ↦ (A·q, A·d)`, as in `Markings.lean`. Every operator on `V` is the sum of a self-adjoint and a
skew one; the self-adjoint ones are `r + L_x + T` with a tensor `T` in the kernel of `(q, *)` on
`Sym²V`, and modulo `Der(J)` the skew ones are the kernel of `D` on `Λ²V`. For `n = 26` the four
summands have the dimensions 1, 26, 324 and 273.
-/
import Albert27.DerTrace
import Albert27.Irreducible
import Albert27.Markings

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open LinearMap (trace)
open Module (Basis finrank)
open TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-- An injective linear map into a subspace of the dimension of the source is an isomorphism with
the subspace. -/
private lemma exists_equiv {A B : Type*} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] (f : A →ₗ[ℝ] B) (N : Submodule ℝ B) [FiniteDimensional ℝ N]
    (hN : ∀ a, f a ∈ N) (hf : ∀ a, f a = 0 → a = 0) (hd : finrank ℝ A = finrank ℝ N) :
    ∃ Φ : A ≃ₗ[ℝ] N, ∀ a, (Φ a : B) = f a := by
  have hi : Function.Injective (f.codRestrict N hN) := (injective_iff_map_eq_zero _).2 fun a ha =>
    hf a (congrArg Subtype.val ha)
  exact ⟨LinearEquiv.ofBijective (f.codRestrict N hN)
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hi⟩, fun _ => rfl⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}

variable (E) in
/-- The action of `GL(V)` on the pairs of a bilinear and a trilinear form:
`g·(β, F) = (β(g⁻¹·, g⁻¹·), F(g⁻¹·, g⁻¹·, g⁻¹·))`. -/
def pairAct (g : V ≃ₗ[ℝ] V) (p : LinearMap.BilinForm ℝ V × E.Tri) :
    LinearMap.BilinForm ℝ V × E.Tri :=
  (p.1.compl₁₂ g.symm.toLinearMap g.symm.toLinearMap, triRep E g p.2)

lemma pairAct_fst (g : V ≃ₗ[ℝ] V) (p : LinearMap.BilinForm ℝ V × E.Tri) (x y : V) :
    (pairAct E g p).1 x y = p.1 (g.symm x) (g.symm y) := rfl

lemma pairAct_mul (g h : V ≃ₗ[ℝ] V) (p : LinearMap.BilinForm ℝ V × E.Tri) :
    pairAct E (g * h) p = pairAct E g (pairAct E h p) :=
  Prod.ext rfl (by change triRep E (g * h) p.2 = _; rw [map_mul]; rfl)

lemma pairAct_one (p : LinearMap.BilinForm ℝ V × E.Tri) : pairAct E 1 p = p :=
  Prod.ext rfl (by change triRep E 1 p.2 = _; rw [map_one]; rfl)

/-- `A ↦ (A·q, A·d)` is equivariant for `Aut(J)`. -/
lemma glDer_conj {g : V ≃ₗ[ℝ] V} (hg : g ∈ Aut E) (A : Module.End ℝ V) :
    glDer E (conjRep V g A) = pairAct E g (glDer E A) := by
  have h : ∀ u v w, E.c u v w = E.c (g.symm u) (g.symm v) (g.symm w) := fun u v w => by
    rw [← Aut.tensor hg (g.symm u), g.apply_symm_apply, g.apply_symm_apply, g.apply_symm_apply]
  have h' : ∀ u v, E.B u v = E.B (g.symm u) (g.symm v) := fun u v => by
    rw [← Aut.form hg (g.symm u), g.apply_symm_apply, g.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · ext x y
    rw [glDer_fst, pairAct_fst, glDer_fst, conjRep_apply, conjRep_apply, h', h' x]
    simp only [LinearEquiv.symm_apply_apply]
  · ext x y z
    change E.Dc (conjRep V g A) x y z = triRep E g (E.Dc A) x y z
    rw [triRep_apply, Dc_apply, Dc_apply, conjRep_apply, conjRep_apply, conjRep_apply, h, h x,
      h x y]
    simp only [LinearEquiv.symm_apply_apply]

variable (hE : IsCarrier E)

/-- The operator `r + L_x + T + A_u` of a number `r`, a vector `x`, a tensor `T` in the kernel of
`(q, *)` on `Sym²V`, and an element `u` of the kernel of `D` on `Λ²V`. -/
def fourSum : (ℝ × V × symKer E × LinearMap.ker (curv hE)) →ₗ[ℝ] Module.End ℝ V :=
  LinearMap.coprod (LinearMap.toSpanSingleton ℝ _ 1) (LinearMap.coprod E.mul (LinearMap.coprod
    (op E.B ∘ₗ (symKer E).subtype)
    (soVal ∘ₗ (extEquiv hE).toLinearMap ∘ₗ (LinearMap.ker (curv hE)).subtype)))

lemma fourSum_apply (r : ℝ) (x : V) (t : symKer E) (u : LinearMap.ker (curv hE)) :
    fourSum hE (r, x, t, u) =
      r • (1 : Module.End ℝ V) + E.L x + op E.B t.1 + (extEquiv hE u.1 : Module.End ℝ V) := by
  change r • (1 : Module.End ℝ V) + (E.L x + (op E.B t.1 + _)) = _
  rw [← add_assoc, ← add_assoc]; rfl

include hE

/-- The sum of a self-adjoint and a skew operator is a derivation only if the first is 0. -/
private lemma self_adjoint_zero {S A : Module.End ℝ V} (hS : ∀ x y, E.B (S x) y = E.B x (S y))
    (hA : A ∈ E.so) (h : S + A ∈ E.so) : S = 0 := by
  have h1 : S ∈ E.so := by
    have := E.so.sub_mem h hA
    rwa [add_sub_cancel_right] at this
  refine LinearMap.ext fun x => E.eq_zero hE.nondeg fun y => ?_
  have h2 := mem_so.1 h1 x y
  have h3 := hS x y
  linarith

/-- **Corollary 8.6 (The full-carrier deformation space).** The orbit `GL(V)·(q,d)` is in bijection
with `GL(V)/Aut(J)`. The map `(r, x, T, u) ↦ A·(q,d)` with `A = r + L_x + T + A_u` is an isomorphism
of `ℝ ⊕ V ⊕ ker(q,*) ⊕ ker D` with the image of `A ↦ (A·q, A·d)` on `gl(V)`, which is the tangent
space of the orbit at `(q,d)`, and it commutes with `Aut(J)`. For `n = 26` the four modules have the
dimensions 1, 26, 324 and 273; they are irreducible by Proposition 7.5. The part with `A·q = 0` is
the last summand. The structure of a manifold on the orbit is not treated. -/
theorem IsCarrier.full_orbit_decomposition :
    (∃ e : ((V ≃ₗ[ℝ] V) ⧸ Aut E) ≃ {p | ∃ g : V ≃ₗ[ℝ] V, pairAct E g (E.B, E.cTri) = p},
      ∀ g : V ≃ₗ[ℝ] V, (e (QuotientGroup.mk g)).1 = pairAct E g (E.B, E.cTri)) ∧
    (∃ Φ : (ℝ × V × symKer E × LinearMap.ker (curv hE)) ≃ₗ[ℝ] LinearMap.range (glDer E),
      (∀ p, (Φ p).1 = glDer E (fourSum hE p)) ∧
      (∀ r x t u, (Φ (r, x, t, u)).1.1 = 0 ↔ r = 0 ∧ x = 0 ∧ t = 0) ∧
      ∀ g ∈ Aut E, ∀ r x t u, ∀ t' : symKer E, ∀ u' : LinearMap.ker (curv hE),
        t'.1 = TensorProduct.map g.toLinearMap g.toLinearMap t.1 →
        u'.1 = exteriorPower.map 2 g.toLinearMap u.1 →
          pairAct E g (Φ (r, x, t, u)).1 = (Φ (r, g x, t', u')).1) ∧
    (finrank ℝ V = 26 → finrank ℝ (symKer E) = 324 ∧
      finrank ℝ (LinearMap.ker (curv hE)) = 273 ∧ finrank ℝ (LinearMap.range (glDer E)) = 624) := by
  have := hE.finite
  have hfix : ∀ g : V ≃ₗ[ℝ] V, pairAct E g (E.B, E.cTri) = (E.B, E.cTri) ↔ g ∈ Aut E := fun g => by
    rw [← tensorStab_eq hE.nondeg, mem_tensorStab, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun x y => ?_, fun x y z => ?_⟩
      · have h := LinearMap.congr_fun₂ h1 (g x) (g y)
        rw [pairAct_fst, g.symm_apply_apply, g.symm_apply_apply] at h
        exact h.symm
      · have h : triRep E g E.cTri (g x) (g y) (g z) = E.cTri (g x) (g y) (g z) :=
          LinearMap.congr_fun (LinearMap.congr_fun₂ h2 (g x) (g y)) (g z)
        rw [triRep_apply, g.symm_apply_apply, g.symm_apply_apply, g.symm_apply_apply] at h
        exact h.symm
    · rintro ⟨h1, h2⟩
      refine ⟨LinearMap.ext₂ fun x y => ?_, ?_⟩
      · rw [pairAct_fst]
        change E.B (g.symm x) (g.symm y) = E.B x y
        rw [← h1, g.apply_symm_apply, g.apply_symm_apply]
      · ext x y z
        change triRep E g E.cTri x y z = _
        rw [triRep_apply, cTri_apply, cTri_apply, ← h2, g.apply_symm_apply, g.apply_symm_apply,
          g.apply_symm_apply]
  refine ⟨?_, ?_, ?_⟩
  · let f : (V ≃ₗ[ℝ] V) → {p | ∃ g : V ≃ₗ[ℝ] V, pairAct E g (E.B, E.cTri) = p} :=
      fun g => ⟨pairAct E g (E.B, E.cTri), g, rfl⟩
    have h3 : ∀ g h, f g = f h ↔ g⁻¹ * h ∈ Aut E := fun g h => by
      rw [← hfix, pairAct_mul, ← Subtype.coe_inj]
      change pairAct E g _ = pairAct E h _ ↔ _
      constructor
      · intro h4
        rw [← h4, ← pairAct_mul, inv_mul_cancel, pairAct_one]
      · intro h4
        have h5 := congrArg (pairAct E g) h4
        rw [← pairAct_mul, mul_inv_cancel, pairAct_one] at h5
        exact h5.symm
    let e : ((V ≃ₗ[ℝ] V) ⧸ Aut E) → {p | ∃ g : V ≃ₗ[ℝ] V, pairAct E g (E.B, E.cTri) = p} :=
      Quotient.lift f fun g h hgh => (h3 g h).2 (QuotientGroup.leftRel_apply.1 hgh)
    refine ⟨Equiv.ofBijective e ⟨?_, ?_⟩, fun g => rfl⟩
    · rintro ⟨g⟩ ⟨h⟩ hgh
      exact QuotientGroup.eq.2 ((h3 g h).1 hgh)
    · rintro ⟨p, g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
  · -- the self-adjoint part determines `r`, `x` and `T`
    have hsa : ∀ (r : ℝ) (x : V) (t : symKer E) (y z : V),
        E.B ((r • (1 : Module.End ℝ V) + E.L x + op E.B t.1) y) z =
          E.B y ((r • (1 : Module.End ℝ V) + E.L x + op E.B t.1) z) := fun r x t y z => by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_add, map_smul,
        smul_eq_mul]
      rw [op_self_adjoint E.B E.symm t.2.1, show E.B (E.L x y) z = E.B y (E.L x z) from
        E.mul_adj x y z]
    have hzero : ∀ (r : ℝ) (x : V) (t : symKer E),
        r • (1 : Module.End ℝ V) + E.L x + op E.B t.1 = 0 → r = 0 ∧ x = 0 ∧ t = 0 :=
      fun r x t h => by
        have t1 : trace ℝ V (op E.B t.1) = 0 := by
          have := lift_eq_trace E.B E.symm 1 E.B (fun _ _ => rfl) t.1
          rw [one_mul, t.2.2.1] at this
          exact this.symm
        have t2 : ∀ y, trace ℝ V (E.L y * op E.B t.1) = 0 := fun y => by
          have := lift_eq_trace E.B E.symm (E.L y) (LinearMap.compr₂ E.mul (E.B y))
            (fun u v => by
              change E.B y (E.mul u v) = E.B (E.mul y u) v
              rw [E.assoc_form]) t.1
          rw [← this, show TensorProduct.lift (LinearMap.compr₂ E.mul (E.B y)) t.1 =
            E.B y (TensorProduct.lift E.mul t.1) from
              LinearMap.congr_fun (TensorProduct.lift_compr₂ (E.B y)) t.1, t.2.2.2, map_zero]
        have hn : (finrank ℝ V : ℝ) ≠ 0 := by
          have := hE.three_le
          exact_mod_cast (show finrank ℝ V ≠ 0 by omega)
        have t3 : ∀ y, trace ℝ V (E.L y) = 0 := trace_eq_zero_of_rho hE.nondeg hE.rho
        have hr : r = 0 := by
          have h1 := congrArg (trace ℝ V) h
          rw [map_add, map_add, map_smul, t1, t3, LinearMap.trace_one, map_zero, add_zero,
            add_zero, smul_eq_mul] at h1
          exact (mul_eq_zero.1 h1).resolve_right hn
        have hx : x = 0 := E.eq_zero hE.nondeg fun y => by
          have h1 := congrArg (fun T => trace ℝ V (E.L y * T)) h
          simp only [hr, zero_smul, zero_add, mul_add, map_add, t2, hE.trace_mul_mul, mul_zero,
            map_zero, add_zero] at h1
          have h2 : ((finrank ℝ V : ℝ) + 2) / 12 ≠ 0 := by positivity
          rw [E.symm]
          exact (mul_eq_zero.1 h1).resolve_left h2
        refine ⟨hr, hx, Subtype.ext (op_injective E.B hE.nondeg ?_)⟩
        rw [hr, hx, zero_smul, zero_add, show E.L 0 = 0 from map_zero E.mul, zero_add] at h
        rw [h]; exact (map_zero _).symm
    have hker : ∀ p, glDer E (fourSum hE p) = 0 → p = 0 := by
      rintro ⟨r, x, t, u⟩ h
      have h1 : fourSum hE (r, x, t, u) ∈ E.kerDefect := by
        have : fourSum hE (r, x, t, u) ∈ LinearMap.ker (glDer E) := h
        rwa [ker_glDer] at this
      rw [fourSum_apply] at h1
      have h2 := self_adjoint_zero hE (hsa r x t) (extEquiv hE u.1).2 h1.1
      obtain ⟨rfl, rfl, rfl⟩ := hzero r x t h2
      rw [h2, zero_add] at h1
      have h3 : extEquiv hE u.1 ∈ E.kerSo ⊓ LinearMap.ker (curvSo hE) :=
        ⟨(mem_kerSo E.toMetricAlgebra _).2 h1, u.2⟩
      rw [(isCompl_kerSo hE).inf_eq_bot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at h3
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subtype.ext h3)))
    have hd : finrank ℝ (ℝ × V × symKer E × LinearMap.ker (curv hE)) =
        finrank ℝ (LinearMap.range (glDer E)) := by
      have d1 := LinearMap.finrank_range_add_finrank_ker (glDer E)
      rw [ker_glDer] at d1
      have d1 : finrank ℝ (LinearMap.range (glDer E)) + finrank ℝ E.kerDefect =
        finrank ℝ (Module.End ℝ V) := d1
      have d2 := hE.channels_symmetric.2.2.1
      have d3 : finrank ℝ (symKer E) = finrank ℝ (LinearMap.ker (symProj E)) := by
        rw [symKer_eq, Submodule.finrank_map_subtype_eq]
      have d4 := LinearMap.finrank_range_add_finrank_ker (curv hE)
      rw [LinearMap.range_eq_top.2 hE.channels_antisymmetric.1, finrank_top] at d4
      have d5 := (extEquiv hE).finrank_eq
      have d6 : finrank ℝ (symTensor ℝ V) + finrank ℝ E.so = finrank ℝ (Module.End ℝ V) := by
        have e1 := finrank_symTensor (k := ℝ) (W := V)
        have e2 := finrank_so (E := E.toMetricAlgebra) hE.nondeg
        have e3 : finrank ℝ (Module.End ℝ V) = finrank ℝ V * finrank ℝ V :=
          Module.finrank_linearMap ..
        have e4 : (2 * finrank ℝ (symTensor ℝ V) : ℝ) = finrank ℝ V * (finrank ℝ V + 1) := by
          exact_mod_cast e1
        have e5 : (finrank ℝ (symTensor ℝ V) + finrank ℝ E.so : ℝ) = finrank ℝ V * finrank ℝ V := by
          linarith
        rw [e3]
        exact_mod_cast e5
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
      omega
    obtain ⟨Φ, hΦ⟩ := exists_equiv (glDer E ∘ₗ fourSum hE) (LinearMap.range (glDer E))
      (fun p => ⟨_, rfl⟩) hker hd
    have hΦ : ∀ p, (Φ p).1 = glDer E (fourSum hE p) := hΦ
    refine ⟨Φ, hΦ, fun r x t u => ?_, fun g hg r x t u t' u' ht hu => ?_⟩
    · rw [hΦ, (hE.full_orbit.2.2.1 _), fourSum_apply]
      constructor
      · intro h
        exact hzero r x t (self_adjoint_zero hE (hsa r x t) (extEquiv hE u.1).2 h)
      · rintro ⟨rfl, rfl, rfl⟩
        rw [zero_smul, show E.L 0 = 0 from map_zero E.mul, ZeroMemClass.coe_zero, map_zero,
          zero_add, zero_add, zero_add]
        exact (extEquiv hE u.1).2
    · rw [hΦ, hΦ, ← glDer_conj hg]
      congr 1
      rw [fourSum_apply, fourSum_apply, map_add, map_add, map_add]
      congr 1
      · congr 1
        · congr 1
          · ext z; simp [conjRep_apply]
          · ext z
            rw [conjRep_apply]
            change g (E.mul x (g.symm z)) = E.mul (g x) z
            rw [Aut.map_mul hg, g.apply_symm_apply]
        · ext z
          rw [conjRep_apply, ht]
          have := op_map E.B (g := g.toLinearMap) (Aut.form hg) t.1 (g.symm z)
          change op E.B _ (g (g.symm z)) = _ at this
          rw [g.apply_symm_apply] at this
          exact this.symm
      · rw [hu]
        exact (congrArg Subtype.val (extSo_map ⟨g, aut_le_orth hg⟩ u.1)).symm
  · intro hn
    have d3 : finrank ℝ (symKer E) = finrank ℝ (LinearMap.ker (symProj E)) := by
      rw [symKer_eq, Submodule.finrank_map_subtype_eq]
    exact ⟨d3.trans (hE.channels_symmetric.2.2.2 hn).2,
      (hE.channels_antisymmetric.2.2.2.2.2 hn).2.2, (hE.full_orbit.2.2.2 hn).2.1⟩

end

end Albert27
