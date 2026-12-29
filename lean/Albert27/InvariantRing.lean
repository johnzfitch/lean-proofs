/-
"Albert 27", Proposition 7.3: the polynomials on `V` that are invariant under `F₄ = Aut(J)`.

Polynomials on `V` are polynomials in the coordinates of a basis `b`; `ev b x p` is the value of `p`
at `x`. For a frame with primitive idempotents `p₁, p₂, p₃` the diagonal elements of `V` are
`diag f r s t = r p₁ + s p₂ + t p₃` with `r + s + t = 0`. By the spectral theorem and the
transitivity on frames an invariant polynomial is determined by its values on the diagonal, and
these values are symmetric in `r, s, t`. So the restriction is an isomorphism onto the symmetric
polynomials modulo `e₁`. The generators are `e₂ = -½q` and `e₃ = N`. The proof holds for every
carrier.

The invariant multilinear forms of degree 1, 2, 3 are found directly from the values on a frame.
-/
import Albert27.Reconstruction
import Albert27.Stabilizer
import EiconalAlgebra.InvariantPolynomials

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)
open MvPolynomial (X eval aeval symmetricSubalgebra esymm)

section Forms

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V} (hE : IsCarrier E)

include hE

/-- Every linear form on `V` that is invariant under `Aut(J)` is 0. -/
theorem IsCarrier.inv_linear (φ : V →ₗ[ℝ] ℝ) (h : ∀ g ∈ Aut E, ∀ x, φ (g x) = φ x) : φ = 0 := by
  have h1 : ∀ w, IsIdem E w → φ w = 0 := fun w hw => by
    obtain ⟨f, rfl⟩ := hE.exists_frame hw
    obtain ⟨g, hg, hb⟩ := hE.idem_transitive f.ha f.hb
    obtain ⟨g', hg', hc⟩ := hE.idem_transitive f.ha f.hc
    have h2 := congrArg φ f.sum
    rw [map_add, map_add, map_zero, ← hb, h g hg, ← hc, h g' hg'] at h2
    linarith
  exact LinearMap.ext_on hE.span_idem fun w hw => h1 w hw

/-- Every bilinear form on `V` that is invariant under `Aut(J)` is a multiple of `q`; the form is
not assumed to be symmetric. -/
theorem IsCarrier.inv_bilinear (F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h : ∀ g ∈ Aut E, ∀ x y, F (g x) (g y) = F x y) : ∃ t : ℝ, F = t • E.B := by
  obtain ⟨f₀, -⟩ := hE.spectral 0
  refine ⟨F f₀.a f₀.a / 6, sub_eq_zero.1 ?_⟩
  set G := F - (F f₀.a f₀.a / 6) • E.B
  have hG : ∀ g ∈ Aut E, ∀ x y, G (g x) (g y) = G x y := fun g hg x y => by
    simp only [G, LinearMap.sub_apply, LinearMap.smul_apply, h g hg, Aut.form hg]
  have h1 : ∀ w, IsIdem E w → G w w = 0 := fun w hw => by
    obtain ⟨g, hg, rfl⟩ := hE.idem_transitive f₀.ha hw
    rw [hG g hg]
    simp only [G, LinearMap.sub_apply, LinearMap.smul_apply, f₀.ha.form, smul_eq_mul]
    ring
  have h2 : ∀ f : Frame E, G f.a f.b = 0 := fun f => by
    obtain ⟨g, hg, ga, gb, -⟩ := hE.frame_transitive f f.swap
    have ga : g f.a = f.b := ga
    have gb : g f.b = f.a := gb
    have h3 := hG g hg f.a f.b
    rw [ga, gb] at h3
    have h4 := h1 _ f.hc
    rw [f.c_eq] at h4
    simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, h1 _ f.ha, h1 _ f.hb,
      h3] at h4
    linarith
  have h3 : ∀ f : Frame E, ∀ x, G f.a x = 0 := fun f x => by
    obtain ⟨s, t, u, hu, v, hv, w, hw, rfl⟩ := f.decomp x
    have ha := refl_frame f
    have hb := refl_frame f.rot
    have e1 : G f.a u = 0 := by
      have h4 := hG _ (refl_mem f.ha) f.a u
      rw [ha.1, show refl f.ha u = -u from reflMap_half f.ha hu.1, map_neg] at h4
      linarith
    have e2 : G f.a w = 0 := by
      have h4 := hG _ (refl_mem f.ha) f.a w
      rw [ha.1, show refl f.ha w = -w from reflMap_half f.ha hw.2, map_neg] at h4
      linarith
    have e3 : G f.a v = 0 := by
      have h4 := hG _ (refl_mem f.hb) f.a v
      rw [show refl f.hb f.a = f.a from hb.2.2,
        show refl f.hb v = -v from reflMap_half f.hb hv.1, map_neg] at h4
      linarith
    have e4 : G f.a f.c = 0 := h2 f.rot.swap.rot.rot
    simp only [map_add, map_sub, map_smul, h1 _ f.ha, h2 f, e1, e2, e3, e4, smul_zero, sub_zero,
      add_zero]
  refine LinearMap.ext_on hE.span_idem fun w hw => LinearMap.ext fun x => ?_
  obtain ⟨f, rfl⟩ := hE.exists_frame hw
  exact h3 f x

/-- Proposition 7.3, degree 3: every symmetric trilinear form on `V` that is invariant under
`Aut(J)` is a multiple of `d`. -/
theorem IsCarrier.inv_trilinear (F : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h1 : ∀ x y z, F x y z = F y x z) (h2 : ∀ x y z, F x y z = F x z y)
    (h : ∀ g ∈ Aut E, ∀ x y z, F (g x) (g y) (g z) = F x y z) : ∃ t : ℝ, F = t • E.cTri := by
  obtain ⟨f₀, -⟩ := hE.spectral 0
  refine ⟨F f₀.a f₀.a f₀.a / 6, sub_eq_zero.1 ?_⟩
  set G := F - (F f₀.a f₀.a f₀.a / 6) • E.cTri
  have hG : ∀ g ∈ Aut E, ∀ x y z, G (g x) (g y) (g z) = G x y z := fun g hg x y z => by
    simp only [G, LinearMap.sub_apply, LinearMap.smul_apply, h g hg, cTri_apply, Aut.tensor hg]
  have hG1 : ∀ x y z, G x y z = G y x z := fun x y z => by
    simp only [G, LinearMap.sub_apply, LinearMap.smul_apply, h1 x y z, cTri_apply, E.c_swap x y z]
  have hG2 : ∀ x y z, G x y z = G x z y := fun x y z => by
    simp only [G, LinearMap.sub_apply, LinearMap.smul_apply, h2 x y z, cTri_apply, E.c_swap' x y z]
  have h3 : ∀ w, IsIdem E w → G w w w = 0 := fun w hw => by
    obtain ⟨g, hg, rfl⟩ := hE.idem_transitive f₀.ha hw
    rw [hG g hg]
    simp only [G, LinearMap.sub_apply, LinearMap.smul_apply, cTri_apply, MetricAlgebra.c, f₀.ha.2,
      f₀.ha.form, smul_eq_mul]
    ring
  refine tri_eq_zero G hG1 hG2 fun x => ?_
  obtain ⟨f, r, s, t, h0, rfl⟩ := hE.spectral x
  obtain ⟨g, hg, ga, gb, -⟩ := hE.frame_transitive f f.swap
  have ga : g f.a = f.b := ga
  have gb : g f.b = f.a := gb
  have h4 := hG g hg f.a f.a f.b
  rw [ga, gb] at h4
  have h5 := h3 _ f.hc
  have e1 : G f.b f.a f.a = G f.a f.a f.b := by rw [hG1, hG2]
  have e2 : G f.a f.b f.a = G f.a f.a f.b := hG2 _ _ _
  have e3 : G f.a f.b f.b = G f.b f.b f.a := by rw [hG1, hG2]
  have e4 : G f.b f.a f.b = G f.b f.b f.a := hG2 _ _ _
  rw [f.c_eq] at h5
  simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, h3 _ f.ha, h3 _ f.hb,
    e1, e2, e3, e4, h4] at h5
  have h6 : G f.a f.a f.b = 0 := by linarith
  simp only [diag, f.c_eq, map_add, map_sub, map_neg, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, h3 _ f.ha, h3 _ f.hb, e1, e2,
    e3, e4, h4, h6, smul_eq_mul]
  ring

/-- The symmetric trilinear forms on `V` that are invariant under `Aut(J)`: the space
`(Sym³ V*)^{F₄}`. -/
def autSym3 (E : EiconalAlgebra ℝ V) : Submodule ℝ E.Tri where
  carrier := {F | (∀ x y z, F x y z = F y x z) ∧ (∀ x y z, F x y z = F x z y) ∧
    ∀ g ∈ Aut E, ∀ x y z, F (g x) (g y) (g z) = F x y z}
  add_mem' {F G} hF hG := ⟨fun x y z => by
      simp only [LinearMap.add_apply]; rw [hF.1, hG.1],
    fun x y z => by simp only [LinearMap.add_apply]; rw [hF.2.1, hG.2.1],
    fun g hg x y z => by simp only [LinearMap.add_apply]; rw [hF.2.2 g hg, hG.2.2 g hg]⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  smul_mem' a F hF := ⟨fun x y z => by simp only [LinearMap.smul_apply]; rw [hF.1],
    fun x y z => by simp only [LinearMap.smul_apply]; rw [hF.2.1],
    fun g hg x y z => by simp only [LinearMap.smul_apply]; rw [hF.2.2 g hg]⟩

/-- Proposition 7.3: `dim (Sym³ V*)^{F₄} = 1`, and the space is spanned by `d`. -/
theorem IsCarrier.finrank_autSym3 : finrank ℝ (autSym3 E) = 1 ∧
    autSym3 E = Submodule.span ℝ {E.cTri} := by
  have h0 : E.cTri ≠ 0 := fun h => by
    obtain ⟨f, -⟩ := hE.spectral 0
    have h1 : E.cTri f.a f.a f.a = 0 := by rw [h]; rfl
    rw [cTri_apply, MetricAlgebra.c, f.ha.2, f.ha.form] at h1
    norm_num at h1
  have h1 : autSym3 E = Submodule.span ℝ {E.cTri} := by
    refine le_antisymm (fun F hF => ?_) ?_
    · obtain ⟨t, rfl⟩ := hE.inv_trilinear F hF.1 hF.2.1 hF.2.2
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨fun x y z => E.c_swap x y z, fun x y z => E.c_swap' x y z,
        fun g hg x y z => Aut.tensor hg x y z⟩
  exact ⟨by rw [h1, finrank_span_singleton h0], h1⟩

end Forms

/-! ### The invariant ring -/

section Ring

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The polynomials on `V` that are invariant under `Aut(J)`. -/
noncomputable def invRing (E : EiconalAlgebra ℝ V) (b : Basis ι ℝ V) :
    Subalgebra ℝ (MvPolynomial ι ℝ) where
  carrier := {p | ∀ g ∈ Aut E, ∀ x, ev b (g x) p = ev b x p}
  mul_mem' hp hq g hg x := by rw [map_mul, map_mul, hp g hg, hq g hg]
  add_mem' hp hq g hg x := by rw [map_add, map_add, hp g hg, hq g hg]
  algebraMap_mem' a g _ x := by rw [AlgHom.commutes, AlgHom.commutes]

/-- The first elementary symmetric function in the ring of symmetric polynomials. -/
noncomputable def symOne : symmetricSubalgebra (Fin 3) ℝ :=
  ⟨esymm (Fin 3) ℝ 1, MvPolynomial.esymm_isSymmetric _ _ _⟩

lemma esymmAlgHom_X_zero : MvPolynomial.esymmAlgHom (Fin 3) ℝ 3 (X 0) = symOne := by
  rw [MvPolynomial.esymmAlgHom, MvPolynomial.aeval_X]; rfl

/-- The value of a polynomial in the elementary symmetric functions of three variables. -/
lemma eval_esymmAlgHom (g : MvPolynomial (Fin 3) ℝ) (r s t : ℝ) :
    eval ![r, s, t] (MvPolynomial.esymmAlgHom (Fin 3) ℝ 3 g).1 =
      eval ![r + s + t, r * s + r * t + s * t, r * s * t] g := by
  rw [show (MvPolynomial.esymmAlgHom (Fin 3) ℝ 3 g).1 = _ from
    MvPolynomial.esymmAlgHom_apply (R := ℝ) (σ := Fin 3) (n := 3) g]
  rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe,
    RingHom.coe_coe, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun v => aeval v g) (funext fun i => ?_)
  have e2 : (Finset.powersetCard 2 (Finset.univ : Finset (Fin 3))) = {{0, 1}, {0, 2}, {1, 2}} := by
    decide
  have e3 : (Finset.powersetCard 3 (Finset.univ : Finset (Fin 3))) = {{0, 1, 2}} := by decide
  fin_cases i
  · simp [Fin.sum_univ_three]
  · simp only [MvPolynomial.esymm, Fin.mk_one, Nat.reduceAdd, e2]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [add_assoc]
  · simp [MvPolynomial.esymm, e3, mul_assoc]

variable [Fintype ι] {E : EiconalAlgebra ℝ V} (b : Basis ι ℝ V)

/-- The second elementary symmetric function `e₂ = -½ q` as a polynomial on `V`. -/
noncomputable def ePoly (E : EiconalAlgebra ℝ V) (b : Basis ι ℝ V) : MvPolynomial ι ℝ :=
  MvPolynomial.C (-(1 / 2)) * formPoly E b

lemma ev_ePoly (x : V) : ev b x (ePoly E b) = -(1 / 2) * E.B x x := by
  rw [ePoly, map_mul, ev_C, ev_formPoly]

lemma ePoly_mem : ePoly E b ∈ invRing E b := fun g hg x => by
  rw [ev_ePoly, ev_ePoly, Aut.form hg]

lemma cubicPoly_mem_inv : cubicPoly E b ∈ invRing E b := fun g hg x => by
  rw [ev_cubicPoly, ev_cubicPoly, Aut.cubic hg]

/-- The map from symmetric polynomials to invariant polynomials that sends `e₁, e₂, e₃` to
`0, -½q, N`. -/
noncomputable def symToInv (E : EiconalAlgebra ℝ V) (b : Basis ι ℝ V) :
    symmetricSubalgebra (Fin 3) ℝ →ₐ[ℝ] invRing E b :=
  (aeval ![0, ⟨ePoly E b, ePoly_mem b⟩, ⟨cubicPoly E b, cubicPoly_mem_inv b⟩]).comp
    (MvPolynomial.esymmAlgEquiv (Fin 3) ℝ (n := 3) (by simp)).symm.toAlgHom

lemma symToInv_esymm (g : MvPolynomial (Fin 3) ℝ) :
    ((symToInv E b (MvPolynomial.esymmAlgHom (Fin 3) ℝ 3 g) : invRing E b) :
      MvPolynomial ι ℝ) = aeval ![0, ePoly E b, cubicPoly E b] g := by
  have h : (MvPolynomial.esymmAlgEquiv (Fin 3) ℝ (n := 3) (by simp)).symm
      (MvPolynomial.esymmAlgHom (Fin 3) ℝ 3 g) = g :=
    (MvPolynomial.esymmAlgEquiv (Fin 3) ℝ (n := 3) (by simp)).symm_apply_apply g
  have h1 : symToInv E b (MvPolynomial.esymmAlgHom (Fin 3) ℝ 3 g) =
      aeval ![0, ⟨ePoly E b, ePoly_mem b⟩, ⟨cubicPoly E b, cubicPoly_mem_inv b⟩] g := by
    conv_rhs => rw [← h]
    rfl
  rw [h1, ← Subalgebra.coe_val, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun v => aeval v g) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The invariant polynomial of a symmetric polynomial has the same values on the diagonal. -/
lemma ev_symToInv (f : Frame E) {r s t : ℝ} (h : r + s + t = 0)
    (q : symmetricSubalgebra (Fin 3) ℝ) :
    ev b (diag f r s t) (symToInv E b q : invRing E b).1 = eval ![r, s, t] q.1 := by
  obtain ⟨g, rfl⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin 3) ℝ (n := 3) (by simp) q
  rw [symToInv_esymm, eval_esymmAlgHom, h, MvPolynomial.comp_aeval_apply,
    ← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe]
  refine congrArg (fun v => aeval v g) (funext fun i => ?_)
  obtain ⟨h1, h2⟩ := form_diag f h
  fin_cases i
  · simp
  · simp [ev_ePoly, h1]
  · simp [h2]

variable (hE : IsCarrier E)

include hE

omit [Fintype ι] in
/-- An invariant polynomial that vanishes on the diagonal of one frame is 0. -/
lemma IsCarrier.inv_eq_zero [Finite ι] (f : Frame E) {p : MvPolynomial ι ℝ} (hp : p ∈ invRing E b)
    (h : ∀ r s t, r + s + t = 0 → ev b (diag f r s t) p = 0) : p = 0 := by
  refine eq_of_ev b fun x => ?_
  obtain ⟨f', r, s, t, h0, rfl⟩ := hE.spectral x
  obtain ⟨g, hg, ga, gb, gc⟩ := hE.frame_transitive f f'
  have e : diag f' r s t = g (diag f r s t) := by simp only [diag, map_smul, map_add, ga, gb, gc]
  rw [e, hp g hg, h r s t h0, map_zero]

omit [Fintype ι] in
/-- The restriction of an invariant polynomial to the diagonal is a symmetric polynomial. -/
lemma IsCarrier.exists_sym (f : Frame E) {p : MvPolynomial ι ℝ} (hp : p ∈ invRing E b) :
    ∃ q : symmetricSubalgebra (Fin 3) ℝ, ∀ r s t, ev b (diag f r s t) p = eval ![r, s, t] q.1 := by
  obtain ⟨q₀, hq₀⟩ := exists_restrict (b := b) f p
  let q : MvPolynomial (Fin 3) ℝ := aeval (fun i => MvPolynomial.C 3⁻¹ * X i) q₀
  have hq : ∀ v : Fin 3 → ℝ, eval v q = ev b (diag f (v 0) (v 1) (v 2)) p := fun v => by
    rw [← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe, MvPolynomial.comp_aeval_apply]
    have h := hq₀ fun i => 3⁻¹ * v i
    rw [← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe] at h
    have e : (fun i => aeval v (MvPolynomial.C 3⁻¹ * X i : MvPolynomial (Fin 3) ℝ)) =
        fun i => 3⁻¹ * v i := funext fun i => by simp
    rw [e, h, planeVal, diag]
    congr 2; module
  have key : ∀ f' : Frame E, ∀ r s t, ev b (diag f' r s t) p = ev b (diag f r s t) p :=
    fun f' r s t => by
      obtain ⟨g, hg, ga, gb, gc⟩ := hE.frame_transitive f f'
      have e : diag f' r s t = g (diag f r s t) := by
        simp only [diag, map_smul, map_add, ga, gb, gc]
      rw [e, hp g hg]
  have s1 : ∀ r s t, ev b (diag f r s t) p = ev b (diag f s r t) p := fun r s t => by
    rw [← diag_swap f, key]
  have s2 : ∀ r s t, ev b (diag f r s t) p = ev b (diag f s t r) p := fun r s t => by
    rw [← diag_rot f, key]
  have h1 : q.IsSymmetric := by
    intro σ
    refine MvPolynomial.funext fun v => ?_
    rw [MvPolynomial.eval_rename, hq, hq]
    have key : ∀ i j l : Fin 3, i ≠ j → j ≠ l → i ≠ l →
        ev b (diag f (v i) (v j) (v l)) p = ev b (diag f (v 0) (v 1) (v 2)) p := by
      intro i j l
      fin_cases i <;> fin_cases j <;> fin_cases l <;> intro h1 h2 h3 <;>
        first
        | exact absurd rfl h1
        | exact absurd rfl h2
        | exact absurd rfl h3
        | rfl
        | exact s1 _ _ _
        | exact s2 _ _ _
        | exact (s1 _ _ _).trans (s2 _ _ _)
        | exact (s2 _ _ _).trans (s1 _ _ _)
        | exact (s2 _ _ _).trans (s2 _ _ _)
    exact key _ _ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide))
  exact ⟨⟨q, h1⟩, fun r s t => (hq ![r, s, t]).symm⟩

lemma IsCarrier.symToInv_surjective : Function.Surjective (symToInv E b) := by
  rintro ⟨p, hp⟩
  obtain ⟨f, -⟩ := hE.spectral 0
  obtain ⟨q, hq⟩ := hE.exists_sym b f hp
  refine ⟨q, Subtype.ext (sub_eq_zero.1 (hE.inv_eq_zero b f (sub_mem (Subtype.prop _) hp) ?_))⟩
  intro r s t h
  rw [map_sub, ev_symToInv b f h, hq, sub_self]

lemma IsCarrier.aeval_injective {G : MvPolynomial (Fin 2) ℝ}
    (hG : aeval ![ePoly E b, cubicPoly E b] G = 0) : G = 0 := by
  have := hE.finite
  have h := algebraicIndependent_form_cubic b hE.nondeg hE.rho hE.three_le
  rw [algebraicIndependent_iff] at h
  have h1 := h (aeval ![MvPolynomial.C (-(1 / 2)) * X 0, X 1] G) (by
    rw [MvPolynomial.comp_aeval_apply, ← hG]
    refine congrArg (fun v => aeval v G) (funext fun i => ?_)
    fin_cases i <;> simp [ePoly, MvPolynomial.algebraMap_eq])
  have h2 := congrArg (aeval
    (![MvPolynomial.C (-2 : ℝ) * X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) ℝ)) h1
  rw [map_zero, MvPolynomial.comp_aeval_apply] at h2
  have e : (fun i => aeval ![MvPolynomial.C (-2 : ℝ) * X 0, X 1]
      ((![MvPolynomial.C (-(1 / 2)) * X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) ℝ) i)) = X := by
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_mul, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← map_mul]; norm_num
    · simp
  have h3 : aeval (X : Fin 2 → MvPolynomial (Fin 2) ℝ) G = 0 := by rw [← e]; exact h2
  rwa [MvPolynomial.aeval_X_left_apply] at h3

lemma IsCarrier.ker_symToInv :
    RingHom.ker (symToInv E b) = Ideal.span {symOne} := by
  refine le_antisymm (fun q hq => ?_) ?_
  · obtain ⟨g, rfl⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin 3) ℝ (n := 3) (by simp) q
    have h1 : aeval ![0, ePoly E b, cubicPoly E b] g = 0 := by
      rw [← symToInv_esymm]; exact congrArg Subtype.val (RingHom.mem_ker.1 hq)
    let G : MvPolynomial (Fin 2) ℝ := aeval ![0, X 0, X 1] g
    have h2 : G = 0 := by
      refine hE.aeval_injective b ?_
      rw [← h1, MvPolynomial.comp_aeval_apply]
      refine congrArg (fun v => aeval v g) (funext fun i => ?_)
      fin_cases i <;> simp
    -- `g` is congruent to the image of `G` modulo `X₀`
    have h3 : (Ideal.Quotient.mkₐ ℝ (Ideal.span {(X 0 : MvPolynomial (Fin 3) ℝ)})) g =
        (Ideal.Quotient.mkₐ ℝ (Ideal.span {(X 0 : MvPolynomial (Fin 3) ℝ)}))
          (aeval ![X 1, X 2] G) := by
      have h4 : (Ideal.Quotient.mkₐ ℝ (Ideal.span {(X 0 : MvPolynomial (Fin 3) ℝ)})) =
          ((Ideal.Quotient.mkₐ ℝ (Ideal.span {(X 0 : MvPolynomial (Fin 3) ℝ)})).comp
            (aeval ![X 1, X 2])).comp
              (aeval (![0, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) ℝ)) := by
        refine MvPolynomial.algHom_ext fun i => ?_
        fin_cases i
        · simp only [Fin.zero_eta, Ideal.Quotient.mkₐ_eq_mk, AlgHom.comp_apply,
            MvPolynomial.aeval_X, Matrix.cons_val_zero, map_zero]
          exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
        · simp
        · simp
      exact DFunLike.congr_fun h4 g
    rw [h2, map_zero, map_zero, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at h3
    obtain ⟨g', rfl⟩ := h3
    rw [map_mul]
    refine Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 ?_)
    rw [esymmAlgHom_X_zero]
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    refine RingHom.mem_ker.2 (Subtype.ext ?_)
    rw [← esymmAlgHom_X_zero, symToInv_esymm, MvPolynomial.aeval_X]
    rfl

omit [Fintype ι] in
/-- Proposition 7.3 (invariants of the 26). Restriction to the diagonal of a frame is an isomorphism
of the ring of the polynomials on `V` that are invariant under `Aut(J)` with
`ℝ[λ₁,λ₂,λ₃]^{S₃}/(λ₁+λ₂+λ₃)`: it sends `p` to the class of `q` exactly if `p` and `q` have the same
values at the diagonal elements with `λ₁ + λ₂ + λ₃ = 0`. -/
theorem IsCarrier.invariant_restriction [Finite ι] (f : Frame E) :
    ∃ Θ : invRing E b ≃ₐ[ℝ] (symmetricSubalgebra (Fin 3) ℝ ⧸
        (Ideal.span {symOne} : Ideal (symmetricSubalgebra (Fin 3) ℝ))),
      ∀ p q, Θ p = Ideal.Quotient.mk _ q ↔
        ∀ r s t : ℝ, r + s + t = 0 → ev b (diag f r s t) p.1 = eval ![r, s, t] q.1 := by
  have := Fintype.ofFinite ι
  let Θ := ((Ideal.quotientEquivAlgOfEq ℝ (hE.ker_symToInv b)).symm.trans
    (Ideal.quotientKerAlgEquivOfSurjective (hE.symToInv_surjective b))).symm
  have h1 : ∀ q, Θ (symToInv E b q) = Ideal.Quotient.mk _ q := fun q => by
    rw [AlgEquiv.symm_apply_eq]; rfl
  refine ⟨Θ, fun p q => ?_⟩
  rw [← h1, Θ.injective.eq_iff]
  constructor
  · rintro rfl r s t h
    exact ev_symToInv b f h q
  · intro h
    refine Subtype.ext (sub_eq_zero.1 (hE.inv_eq_zero b f (sub_mem p.2 (Subtype.prop _)) ?_))
    intro r s t h0
    rw [map_sub, h r s t h0, ev_symToInv b f h0, sub_self]

/-- Proposition 7.3, generators: the invariant ring is the polynomial ring on `e₂ = -½q` and
`e₃ = N`, of the degrees 2 and 3. -/
theorem IsCarrier.invariant_generators :
    ∃ Ξ : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] invRing E b,
      (∀ x, ev b x (Ξ (X 0)).1 = -(1 / 2) * E.B x x) ∧
      (∀ x, ev b x (Ξ (X 1)).1 = E.norm (J.ofV E x)) ∧
      (Ξ (X 0)).1.IsHomogeneous 2 ∧ (Ξ (X 1)).1.IsHomogeneous 3 ∧
      ∀ G, (Ξ G).1 = aeval ![ePoly E b, cubicPoly E b] G := by
  let φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] invRing E b :=
    aeval ![⟨ePoly E b, ePoly_mem b⟩, ⟨cubicPoly E b, cubicPoly_mem_inv b⟩]
  have h1 : ∀ G, (φ G).1 = aeval ![ePoly E b, cubicPoly E b] G := fun G => by
    rw [← Subalgebra.coe_val, MvPolynomial.comp_aeval_apply]
    refine congrArg (fun v => aeval v G) (funext fun i => ?_)
    fin_cases i <;> rfl
  have h2 : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun G hG =>
    hE.aeval_injective b (by rw [← h1, hG]; rfl)
  have h3 : Function.Surjective φ := fun p => by
    obtain ⟨q, rfl⟩ := hE.symToInv_surjective b p
    obtain ⟨g, rfl⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin 3) ℝ (n := 3) (by simp) q
    refine ⟨aeval ![0, X 0, X 1] g, Subtype.ext ?_⟩
    rw [h1, symToInv_esymm, MvPolynomial.comp_aeval_apply]
    refine congrArg (fun v => aeval v g) (funext fun i => ?_)
    fin_cases i <;> simp
  refine ⟨AlgEquiv.ofBijective φ ⟨h2, h3⟩, fun x => ?_, fun x => ?_, ?_, ?_, h1⟩
  · change ev b x (φ (X 0)).1 = _
    rw [h1, MvPolynomial.aeval_X]
    exact ev_ePoly b x
  · change ev b x (φ (X 1)).1 = _
    rw [h1, MvPolynomial.aeval_X]
    simp [EiconalAlgebra.norm]
  · change (φ (X 0)).1.IsHomogeneous 2
    rw [h1, MvPolynomial.aeval_X]
    have h : (formPoly E b).IsHomogeneous 2 :=
      MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.IsHomogeneous.sum _ _ _
        fun j _ => by
          simpa using (MvPolynomial.isHomogeneous_C ι (E.B (b i) (b j))).mul
            ((MvPolynomial.isHomogeneous_X ℝ i).mul (MvPolynomial.isHomogeneous_X ℝ j))
    simpa [ePoly] using (MvPolynomial.isHomogeneous_C ι (-(1 / 2) : ℝ)).mul h
  · change (φ (X 1)).1.IsHomogeneous 3
    rw [h1, MvPolynomial.aeval_X]
    have h : (∑ i, ∑ j, ∑ l, MvPolynomial.C (E.c (b i) (b j) (b l)) * (X i * X j * X l) :
        MvPolynomial ι ℝ).IsHomogeneous 3 :=
      MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.IsHomogeneous.sum _ _ _
        fun j _ => MvPolynomial.IsHomogeneous.sum _ _ _ fun l _ => by
          simpa using (MvPolynomial.isHomogeneous_C ι (E.c (b i) (b j) (b l))).mul
            (((MvPolynomial.isHomogeneous_X ℝ i).mul (MvPolynomial.isHomogeneous_X ℝ j)).mul
              (MvPolynomial.isHomogeneous_X ℝ l))
    simpa [cubicPoly] using (MvPolynomial.isHomogeneous_C ι (3⁻¹ : ℝ)).mul h

end Ring

end Albert27
