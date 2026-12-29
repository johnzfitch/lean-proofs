/-
"Eiconal Algebras in Dimension Twenty-Six", Theorem 10.7 (ii): the case `ρ ≠ 0`.

If `ρ ≠ 0` and `n ≥ 3` then `B(ρ,ρ) = (n-2)²/6`, the product of `V` is determined by `B` and `ρ`,
and `J = k ⊕ J_spin(W, q)` with `W = ρ^⊥` and `q = ½ B|_W`. The proof is the paper's: `ker D_c`
kills `ρ`, so `δ_{ρ,y} = 0` for every `y`; from this `L_ρ² = r/6` and `(n-2) ρ⋆ρ = -r ρ`.
-/
import EiconalAlgebra.DefectIdentity
import EiconalAlgebra.SpinFactor

namespace EiconalAlgebra

open LinearMap (trace)
open Module (Basis finrank)
open MetricAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [CharZero k]
  {E : EiconalAlgebra k V} (hB : E.B.Nondegenerate)

/-! ### Invariant vectors -/

include hB in
/-- If `B(A u, w) = 0` for every `A` in `ker D_c`, then `δ_{u,w} = 0`. -/
theorem delta_eq_zero {u w : V} (h : ∀ A ∈ E.kerDefect, E.B (A u) w = 0) : E.delta u w = 0 := by
  have h1 : E.deltaSo u w = 0 := pair_ext hB fun X => by
    rw [pair_delta hB, h _ (Dc_Rstar hB X), neg_zero, map_zero, LinearMap.zero_apply]
  exact congrArg Subtype.val h1

/-- `δ_{ρ,y} = 0` for every `y`. -/
theorem delta_rho (y : V) : E.delta (E.rho hB) y = 0 :=
  delta_eq_zero hB fun A hA => by rw [kerDefect_rho _ hB hA, map_zero, LinearMap.zero_apply]

/-- `ρ⋆(ρ⋆y) = (r/6) y` with `r = B(ρ,ρ)`. -/
theorem rho_mul_rho_mul (y : V) : E.mul (E.rho hB) (E.mul (E.rho hB) y) =
    (E.B (E.rho hB) (E.rho hB) / 6) • y := by
  have h1 := LinearMap.congr_fun (delta_rho hB y) (E.rho hB)
  rw [delta_apply, LinearMap.zero_apply] at h1
  have h2 := E.linE (E.rho hB) y
  rw [E.comm y (E.rho hB), E.symm y (E.rho hB)] at h1
  have h3 : (3 : k) • E.mul (E.rho hB) (E.mul (E.rho hB) y) =
      (3 : k) • ((E.B (E.rho hB) (E.rho hB) / 6) • y) := by
    linear_combination (norm := module) h1 + h2
  exact smul_right_injective V three_ne h3

/-- `(ρ⋆ρ)⋆y = ⅓ B(ρ,y) ρ - (r/6) y`. -/
theorem rho_sq_mul (y : V) : E.mul (E.mul (E.rho hB) (E.rho hB)) y =
    (3⁻¹ * E.B (E.rho hB) y) • E.rho hB - (E.B (E.rho hB) (E.rho hB) / 6) • y := by
  have h2 := E.linE (E.rho hB) y
  rw [rho_mul_rho_mul] at h2
  rw [E.comm]
  linear_combination (norm := module) h2

/-- `p ∧ y + ρ ∧ (ρ⋆y) = 0` with `p = ρ⋆ρ`. -/
theorem wedge_rho (y : V) :
    E.wedge (E.mul (E.rho hB) (E.rho hB)) y + E.wedge (E.rho hB) (E.mul (E.rho hB) y) = 0 := by
  ext z
  -- `[L_ρ, L_y] = -⅓ ρ ∧ y`, applied to `ρ⋆z` and followed by `L_ρ`
  have h1 := LinearMap.congr_fun (delta_rho hB y) (E.mul (E.rho hB) z)
  have h2 := congrArg (E.mul (E.rho hB)) (LinearMap.congr_fun (delta_rho hB y) z)
  rw [delta_apply, LinearMap.zero_apply] at h1 h2
  simp only [map_add, map_sub, map_smul, map_zero, rho_mul_rho_mul] at h1 h2
  simp only [LinearMap.add_apply, wedge_apply, LinearMap.zero_apply]
  rw [← E.mul_adj] at h1
  have h3 : E.B (E.rho hB) (E.mul (E.rho hB) z) = E.B (E.mul (E.rho hB) (E.rho hB)) z :=
    (E.mul_adj _ _ _).symm
  rw [h3] at h1
  linear_combination (norm := module) (3 : k) • h1 + (3 : k) • h2

/-- `(n-2) ρ⋆ρ = -r ρ`. -/
theorem rho_sq : ((finrank k V : k) - 2) • E.mul (E.rho hB) (E.rho hB) =
    -(E.B (E.rho hB) (E.rho hB) • E.rho hB) := by
  classical
  let b := Module.finBasis k V
  have h : ∑ i, (E.wedge (E.mul (E.rho hB) (E.rho hB)) (b i) +
      E.wedge (E.rho hB) (E.mul (E.rho hB) (b i))) (E.B.dualBasis hB b i) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [wedge_rho hB]; rfl
  have e1 : ∑ i, E.wedge (E.mul (E.rho hB) (E.rho hB)) (b i) (E.B.dualBasis hB b i) =
      ((finrank k V : k) - 1) • E.mul (E.rho hB) (E.rho hB) := by
    have := sum_wedge hB b (E.mul (E.rho hB) (E.rho hB))
    have h' : ∑ i, E.wedge (E.mul (E.rho hB) (E.rho hB)) (b i) (E.B.dualBasis hB b i) =
        -∑ i, E.wedge (b i) (E.mul (E.rho hB) (E.rho hB)) (E.B.dualBasis hB b i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [wedge_apply]; abel
    rw [h', this]; module
  have e2 : ∑ i, E.wedge (E.rho hB) (E.mul (E.rho hB) (b i)) (E.B.dualBasis hB b i) =
      E.B (E.rho hB) (E.rho hB) • E.rho hB - E.mul (E.rho hB) (E.rho hB) := by
    simp only [wedge_apply, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [← trace_L_rho hB, trace_eq_sum hB b]
    congr 1
    exact sum_right' hB b (E.mul (E.rho hB)) (E.rho hB)
  simp only [LinearMap.add_apply, Finset.sum_add_distrib] at h
  rw [e1, e2] at h
  linear_combination (norm := module) h

/-- `ρ` is not isotropic unless it is zero, for `n ≠ 2`. -/
theorem rho_eq_zero_of_form (hn : (finrank k V : k) ≠ 2) (h : E.B (E.rho hB) (E.rho hB) = 0) :
    E.rho hB = 0 := by
  have h1 := rho_sq hB
  rw [h, zero_smul, neg_zero, smul_eq_zero_iff_right (sub_ne_zero.2 hn)] at h1
  by_contra hr
  refine hr (eq_zero hB fun y => ?_)
  have h2 := rho_sq_mul hB y
  rw [h1, h, map_zero, LinearMap.zero_apply, zero_div, zero_smul, sub_zero] at h2
  simpa [hr] using h2.symm

omit [CharZero k] in
/-- Every vector is a multiple of `ρ` plus a vector orthogonal to `ρ`, if `B(ρ,ρ) ≠ 0`. -/
lemma exists_rho_add (h0 : E.B (E.rho hB) (E.rho hB) ≠ 0) (z : V) :
    ∃ (a : k) (u : V), E.B (E.rho hB) u = 0 ∧ z = a • E.rho hB + u :=
  ⟨E.B (E.rho hB) z / E.B (E.rho hB) (E.rho hB), z - (E.B (E.rho hB) z /
    E.B (E.rho hB) (E.rho hB)) • E.rho hB, by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h0, sub_self], by abel⟩

/-! ### The case `ρ ≠ 0` -/

section NeZero

variable (hn : 3 ≤ finrank k V) (hr : E.rho hB ≠ 0)

include hn

omit [CharZero k] [FiniteDimensional k V] in
lemma cast_sub_two_ne [CharZero k] : (finrank k V : k) - 2 ≠ 0 := by
  have : ((finrank k V - 2 : ℕ) : k) ≠ 0 := by rw [Nat.cast_ne_zero]; omega
  rw [Nat.cast_sub (by omega)] at this
  simpa using this

include hr

/-- Theorem 10.7 (ii): `B(ρ,ρ) = (n-2)²/6`. -/
theorem form_rho_rho : E.B (E.rho hB) (E.rho hB) = ((finrank k V : k) - 2) ^ 2 / 6 := by
  have h2 := cast_sub_two_ne hn (k := k)
  have h0 : E.B (E.rho hB) (E.rho hB) ≠ 0 := fun h =>
    hr (rho_eq_zero_of_form hB (sub_ne_zero.1 h2) h)
  have h1 := rho_sq hB
  have h3 := congrArg (E.mul (E.rho hB)) h1
  rw [map_smul, rho_mul_rho_mul, map_neg, map_smul] at h3
  have h4 : (((finrank k V : k) - 2) ^ 2 / 6 * E.B (E.rho hB) (E.rho hB)) • E.rho hB =
      (E.B (E.rho hB) (E.rho hB) * E.B (E.rho hB) (E.rho hB)) • E.rho hB := by
    linear_combination (norm := module) ((finrank k V : k) - 2) • h3 -
      E.B (E.rho hB) (E.rho hB) • h1
  exact (mul_right_cancel₀ h0 (smul_left_injective k hr h4)).symm

lemma form_rho_rho_ne : E.B (E.rho hB) (E.rho hB) ≠ 0 := by
  rw [form_rho_rho hB hn hr]
  exact div_ne_zero (pow_ne_zero 2 (cast_sub_two_ne hn)) six_ne

/-- `ρ⋆ρ = -ν ρ` with `ν = (n-2)/6`. -/
theorem rho_mul_rho : E.mul (E.rho hB) (E.rho hB) =
    -(((finrank k V : k) - 2) / 6) • E.rho hB := by
  have h2 := cast_sub_two_ne hn (k := k)
  have h1 := rho_sq hB
  rw [form_rho_rho hB hn hr] at h1
  refine smul_right_injective V h2 ?_
  linear_combination (norm := module) h1

/-- `ρ⋆y = ν y` for `y` orthogonal to `ρ`. -/
theorem rho_mul_of_perp {y : V} (hy : E.B (E.rho hB) y = 0) :
    E.mul (E.rho hB) y = (((finrank k V : k) - 2) / 6) • y := by
  have h1 := LinearMap.congr_fun (wedge_rho hB y) (E.rho hB)
  have h3 : E.B (E.mul (E.rho hB) y) (E.rho hB) = 0 := by
    rw [E.mul_adj, rho_mul_rho hB hn hr, map_smul, E.symm, hy, smul_zero]
  have h4 : E.B (E.mul (E.rho hB) (E.rho hB)) (E.rho hB) =
      -(((finrank k V : k) - 2) / 6) * E.B (E.rho hB) (E.rho hB) := by
    rw [rho_mul_rho hB hn hr, map_smul]; rfl
  simp only [LinearMap.add_apply, wedge_apply, LinearMap.zero_apply, E.symm y, hy, h3, h4] at h1
  refine smul_right_injective V (form_rho_rho_ne hB hn hr) ?_
  linear_combination (norm := module) -h1

/-- `u⋆v = (ν/r) B(u,v) ρ` for `u`, `v` orthogonal to `ρ`. -/
theorem mul_of_perp {u v : V} (hu : E.B (E.rho hB) u = 0) (hv : E.B (E.rho hB) v = 0) :
    E.mul u v = (E.B u v / ((finrank k V : k) - 2)) • E.rho hB := by
  have h2 := cast_sub_two_ne hn (k := k)
  have hrr := form_rho_rho hB hn hr
  have h0 := form_rho_rho_ne hB hn hr
  -- the cubic form vanishes on `ρ^⊥`
  have hcub : ∀ u, E.B (E.rho hB) u = 0 → E.B (E.mul u u) u = 0 := by
    intro u hu
    have h3 : E.B (E.mul u (E.mul u u)) (E.rho hB) =
        (((finrank k V : k) - 2) / 6) * E.B (E.mul u u) u := by
      rw [E.mul_adj, E.comm u (E.rho hB), rho_mul_of_perp hB hn hr hu, map_smul, smul_eq_mul]
    rw [E.eiconal, map_smul, LinearMap.smul_apply, E.symm u (E.rho hB), hu, smul_zero] at h3
    exact (mul_eq_zero.1 h3.symm).resolve_left (div_ne_zero h2 six_ne)
  have hsum : ∀ {x y : V}, E.B (E.rho hB) x = 0 → E.B (E.rho hB) y = 0 →
      E.B (E.rho hB) (x + y) = 0 := fun hx hy => by rw [map_add, hx, hy, add_zero]
  have hdif : ∀ {x y : V}, E.B (E.rho hB) x = 0 → E.B (E.rho hB) y = 0 →
      E.B (E.rho hB) (x - y) = 0 := fun hx hy => by rw [map_sub, hx, hy, sub_zero]
  have hc2 : ∀ u w, E.B (E.rho hB) u = 0 → E.B (E.rho hB) w = 0 → E.B (E.mul u u) w = 0 := by
    intro u w hu hw
    have e1 := hcub _ (hsum hu hw)
    have e2 := hcub _ (hdif hu hw)
    have a1 : E.B (E.mul u w) u = E.B (E.mul u u) w := by rw [E.assoc_form, E.assoc_form, E.comm w]
    have a2 : E.B (E.mul u w) w = E.B (E.mul w w) u := by
      rw [E.comm u, E.assoc_form, E.assoc_form, E.comm w u]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, E.comm w u, a1, a2,
      hcub u hu, hcub w hw] at e1 e2
    linear_combination (1 / 6 : k) * (e1 - e2)
  have hc3 : ∀ w, E.B (E.rho hB) w = 0 → E.B (E.mul u v) w = 0 := by
    intro w hw
    have e1 := hc2 _ _ (hsum hu hv) hw
    simp only [map_add, LinearMap.add_apply, hc2 u w hu hw, hc2 v w hv hw, E.comm v u] at e1
    linear_combination (1 / 2 : k) * e1
  refine eq_of_form hB fun z => ?_
  -- split `z` along `ρ`
  have hz : E.B (E.rho hB) (z - (E.B (E.rho hB) z / E.B (E.rho hB) (E.rho hB)) • E.rho hB) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h0, sub_self]
  have e1 := hc3 _ hz
  have e2 : E.B (E.mul u v) (E.rho hB) = (((finrank k V : k) - 2) / 6) * E.B u v := by
    rw [E.assoc_form, E.comm v, rho_mul_of_perp hB hn hr hv, map_smul, smul_eq_mul]
  rw [map_sub, map_smul, e2, sub_eq_zero] at e1
  rw [e1, map_smul, LinearMap.smul_apply, hrr, smul_eq_mul, smul_eq_mul]
  field_simp

/-- The product of `V` in terms of `B` and `ρ`, for `ρ ≠ 0`. -/
theorem mul_formula (x y : V) : E.mul x y = (((finrank k V : k) - 2)⁻¹) •
    (E.B (E.rho hB) x • y + E.B (E.rho hB) y • x + (E.B x y -
      24 / ((finrank k V : k) - 2) ^ 2 * E.B (E.rho hB) x * E.B (E.rho hB) y) • E.rho hB) := by
  have h2 := cast_sub_two_ne hn (k := k)
  have hrr := form_rho_rho hB hn hr
  have key : ∀ (a b : k) (u v : V), E.B (E.rho hB) u = 0 → E.B (E.rho hB) v = 0 →
      E.mul (a • E.rho hB + u) (b • E.rho hB + v) = (((finrank k V : k) - 2)⁻¹) •
        (E.B (E.rho hB) (a • E.rho hB + u) • (b • E.rho hB + v) +
          E.B (E.rho hB) (b • E.rho hB + v) • (a • E.rho hB + u) +
          (E.B (a • E.rho hB + u) (b • E.rho hB + v) - 24 / ((finrank k V : k) - 2) ^ 2 *
            E.B (E.rho hB) (a • E.rho hB + u) * E.B (E.rho hB) (b • E.rho hB + v)) •
              E.rho hB) := by
    intro a b u v hu hv
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hu, hv, hrr,
      E.symm u (E.rho hB), E.comm u (E.rho hB), rho_mul_rho hB hn hr,
      rho_mul_of_perp hB hn hr hu, rho_mul_of_perp hB hn hr hv, mul_of_perp hB hn hr hu hv,
      smul_eq_mul]
    match_scalars <;> field_simp <;> ring
  obtain ⟨a, u, hu, rfl⟩ := exists_rho_add hB (form_rho_rho_ne hB hn hr) x
  obtain ⟨b, v, hv, rfl⟩ := exists_rho_add hB (form_rho_rho_ne hB hn hr) y
  exact key a b u v hu hv

/-- `ker D_c` consists of the elements of `so(V, B)` that kill `ρ`: this is the statement
`Der(J) = so(W)`, `W = ρ^⊥`, of Theorem 10.7 (ii). -/
theorem mem_kerDefect_iff (A : Module.End k V) :
    A ∈ E.kerDefect ↔ A ∈ E.so ∧ A (E.rho hB) = 0 := by
  refine ⟨fun h => ⟨h.1, kerDefect_rho _ hB h⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
  refine (Dc_eq_zero_iff _ hB h1).2 fun x y => ?_
  have h3 : ∀ z, E.B (E.rho hB) (A z) = 0 := fun z => by
    have := mem_so.1 h1 (E.rho hB) z
    rw [h2, map_zero, LinearMap.zero_apply] at this
    exact neg_eq_zero.1 this.symm
  have h4 := mem_so.1 h1 x y
  rw [mul_formula hB hn hr x y, mul_formula hB hn hr (A x) y, mul_formula hB hn hr x (A y)]
  simp only [map_add, map_smul, h2, h3, h4]
  module

end NeZero

/-! ### The isomorphism with `k ⊕ J_spin(W, q)` -/

section Functor

variable {V' : Type*} [AddCommGroup V'] [Module k V'] {E' : EiconalAlgebra k V'}

omit [FiniteDimensional k V] in
/-- A linear equivalence that respects `B` and `⋆` gives an isomorphism of the unitizations. -/
def mapJ (φ : V ≃ₗ[k] V') (h1 : ∀ x y, E'.B (φ x) (φ y) = E.B x y)
    (h2 : ∀ x y, φ (E.mul x y) = E'.mul (φ x) (φ y)) : JordanEquiv k E.J E'.J where
  toFun z := ⟨z.re, φ z.im⟩
  map_add' z w := by ext <;> simp
  map_smul' a z := by ext <;> simp
  invFun z := ⟨z.re, φ.symm z.im⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_mul' z w := by ext <;> simp [h1, h2]

end Functor

/-- The space `W = ρ^⊥`. -/
def rhoPerp : Submodule k V := E.B.orthogonal (Submodule.span k {E.rho hB})

omit [CharZero k] in
lemma mem_rhoPerp {u : V} : u ∈ rhoPerp hB ↔ E.B (E.rho hB) u = 0 := by
  rw [rhoPerp, LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun h => h _ (Submodule.mem_span_singleton_self _), fun h x hx => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  change E.B (a • E.rho hB) u = 0
  rw [map_smul, LinearMap.smul_apply, h, smul_zero]

/-- The quadratic form `q = ½ B|_W` on `W = ρ^⊥`. -/
def rhoPerpForm : QuadraticForm k (rhoPerp hB) :=
  LinearMap.BilinMap.toQuadraticMap ((2⁻¹ : k) • E.B.restrict (rhoPerp hB))

lemma qform_rhoPerpForm (u v : rhoPerp hB) :
    qform (rhoPerpForm hB) u v = 2⁻¹ * E.B (u : V) (v : V) := by
  rw [rhoPerpForm, qform_toQuadraticMap _ fun u v => ?_]
  · rfl
  · change 2⁻¹ * E.B (u : V) (v : V) = 2⁻¹ * E.B (v : V) (u : V)
    rw [E.symm]

section Spin

variable (hn : 3 ≤ finrank k V) (hr : E.rho hB ≠ 0)

include hr in
omit [CharZero k] in
/-- `dim W = n - 1`. -/
theorem finrank_rhoPerp : finrank k (rhoPerp hB) = finrank k V - 1 := by
  rw [rhoPerp, LinearMap.BilinForm.finrank_orthogonal hB, finrank_span_singleton hr]

include hn hr

/-- The form `q = ½ B|_W` is nondegenerate. -/
theorem rhoPerpForm_nondegenerate : (qform (rhoPerpForm hB)).Nondegenerate := by
  have key : ∀ u, (∀ v, qform (rhoPerpForm hB) u v = 0) → u = 0 := by
    intro u hu
    refine Subtype.ext (eq_zero hB fun z => ?_)
    obtain ⟨a, v, hv, rfl⟩ := exists_rho_add hB (form_rho_rho_ne hB hn hr) z
    have h1 := hu ⟨v, (mem_rhoPerp hB).2 hv⟩
    rw [qform_rhoPerpForm] at h1
    have h2 : E.B (u : V) v = 0 := (mul_eq_zero.1 h1).resolve_left (inv_ne_zero two_ne)
    rw [map_add, map_smul, h2, E.symm, (mem_rhoPerp hB).1 u.2, smul_zero, add_zero]
  exact ⟨key, fun v hv => key v fun u => by rw [qform_symm]; exact hv u⟩

/-- The spin model on `k × W` is the eiconal algebra `V`, by
`(a, u) ↦ (6a/(n-2)) ρ + u`. -/
noncomputable def spinVEquiv : (k × rhoPerp hB) ≃ₗ[k] V where
  toFun p := (6 / ((finrank k V : k) - 2) * p.1) • E.rho hB + (p.2 : V)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; module
  map_smul' a p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply]
    module
  invFun x := (E.B (E.rho hB) x / ((finrank k V : k) - 2),
    ⟨x - (E.B (E.rho hB) x / E.B (E.rho hB) (E.rho hB)) • E.rho hB, (mem_rhoPerp hB).2 (by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (form_rho_rho_ne hB hn hr),
        sub_self])⟩)
  left_inv p := by
    have h2 := cast_sub_two_ne hn (k := k)
    have hrr := form_rho_rho hB hn hr
    have h0 := (mem_rhoPerp hB).1 p.2.2
    ext
    · simp only [map_add, map_smul, h0, hrr, smul_eq_mul]
      field_simp
      ring
    · simp only [map_add, map_smul, h0, hrr, smul_eq_mul, add_zero]
      match_scalars <;> field_simp; ring
  right_inv x := by
    have h2 := cast_sub_two_ne hn (k := k)
    have hrr := form_rho_rho hB hn hr
    simp only [hrr]
    match_scalars <;> field_simp; ring

lemma spinVEquiv_apply (p : k × rhoPerp hB) : spinVEquiv hB hn hr p =
    (6 / ((finrank k V : k) - 2) * p.1) • E.rho hB + (p.2 : V) := rfl

lemma spinVEquiv_B (p q : k × rhoPerp hB) :
    E.B (spinVEquiv hB hn hr p) (spinVEquiv hB hn hr q) =
      (spinModel (rhoPerpForm hB)).B p q := by
  have h2 := cast_sub_two_ne hn (k := k)
  have hrr := form_rho_rho hB hn hr
  have h0 := (mem_rhoPerp hB).1 p.2.2
  have h1 := (mem_rhoPerp hB).1 q.2.2
  rw [spinVEquiv_apply, spinVEquiv_apply, spinModel_B, qform_rhoPerpForm]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1,
    E.symm _ (E.rho hB), h0, hrr, smul_eq_mul]
  field_simp
  ring

lemma spinVEquiv_mul (p q : k × rhoPerp hB) :
    spinVEquiv hB hn hr ((spinModel (rhoPerpForm hB)).mul p q) =
      E.mul (spinVEquiv hB hn hr p) (spinVEquiv hB hn hr q) := by
  have h2 := cast_sub_two_ne hn (k := k)
  have h0 := (mem_rhoPerp hB).1 p.2.2
  have h1 := (mem_rhoPerp hB).1 q.2.2
  simp only [spinVEquiv_apply, spinModel_mul, qform_rhoPerpForm]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    rho_mul_rho hB hn hr, rho_mul_of_perp hB hn hr h0, rho_mul_of_perp hB hn hr h1,
    E.comm _ (E.rho hB), mul_of_perp hB hn hr h0 h1, Submodule.coe_add, Submodule.coe_smul]
  match_scalars <;> field_simp; ring

/-- Theorem 10.7 (ii): if `ρ ≠ 0` and `n ≥ 3` then `J ≅ k ⊕ J_spin(W, q)` with `W = ρ^⊥` and
`q = ½ B|_W`. -/
noncomputable def spinBranch : JordanEquiv k E.J (k × JSpin (rhoPerpForm hB)) :=
  (mapJ (spinVEquiv hB hn hr) (spinVEquiv_B hB hn hr) (spinVEquiv_mul hB hn hr)).symm.trans
    (spinEquiv (rhoPerpForm hB))

omit hn hr in
/-- Elements of `ker D_c` map `W = ρ^⊥` into itself. -/
lemma kerDefect_mapsTo (A : E.kerDefect) :
    ∀ x ∈ rhoPerp hB, (A : Module.End k V) x ∈ rhoPerp hB := by
  intro x _
  have := mem_so.1 A.2.1 (E.rho hB) x
  rw [kerDefect_rho _ hB A.2, map_zero, LinearMap.zero_apply] at this
  exact (mem_rhoPerp hB).2 (neg_eq_zero.1 this.symm)

omit hr in
/-- The orthogonal projection of `V` onto `W = ρ^⊥`, for `B(ρ,ρ) ≠ 0`. -/
noncomputable def projW (h0 : E.B (E.rho hB) (E.rho hB) ≠ 0) : V →ₗ[k] rhoPerp hB :=
  LinearMap.codRestrict (rhoPerp hB)
    (LinearMap.id - ((E.B (E.rho hB) (E.rho hB))⁻¹ • E.B (E.rho hB)).smulRight (E.rho hB))
    fun x => (mem_rhoPerp hB).2 (by simp; field_simp; ring)

omit hn hr [CharZero k] in
lemma projW_coe (h0 : E.B (E.rho hB) (E.rho hB) ≠ 0) (x : V) : (projW hB h0 x : V) =
    x - ((E.B (E.rho hB) (E.rho hB))⁻¹ * E.B (E.rho hB) x) • E.rho hB := rfl

omit hn hr [CharZero k] in
lemma projW_of_mem (h0 : E.B (E.rho hB) (E.rho hB) ≠ 0) (x : rhoPerp hB) :
    projW hB h0 (x : V) = x := by
  refine Subtype.ext ?_
  rw [projW_coe, (mem_rhoPerp hB).1 x.2, mul_zero, zero_smul, sub_zero]

omit hn hr [CharZero k] in
lemma form_projW (h0 : E.B (E.rho hB) (E.rho hB) ≠ 0) (x : V) (w : rhoPerp hB) :
    E.B (projW hB h0 x : V) (w : V) = E.B x (w : V) := by
  rw [projW_coe, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    (mem_rhoPerp hB).1 w.2, smul_zero, sub_zero]

/-- Theorem 10.7 (ii), `Der(J) = so(W)`: the restriction to `W = ρ^⊥` is an isomorphism of
`ker D_c` with the Lie algebra of skew maps of `(W, B|_W)`. -/
noncomputable def kerDefectEquivSo :
    E.kerDefect ≃ₗ⁅k⁆ skewAdjointLieSubalgebra (E.B.restrict (rhoPerp hB)) where
  toFun A := ⟨(A : Module.End k V).restrict (kerDefect_mapsTo hB A), by
    refine (LinearMap.mem_skewAdjointSubmodule _).2 fun x y => ?_
    have := mem_so.1 A.2.1 (x : V) (y : V)
    rw [Pi.neg_apply, map_neg]
    exact this⟩
  map_add' A A' := rfl
  map_smul' a A := rfl
  map_lie' {A A'} := rfl
  invFun X := ⟨(rhoPerp hB).subtype ∘ₗ (X : Module.End k (rhoPerp hB)) ∘ₗ
      projW hB (form_rho_rho_ne hB hn hr), by
    have h0 := form_rho_rho_ne hB hn hr
    refine (mem_kerDefect_iff hB hn hr _).2 ⟨mem_so.2 fun x y => ?_, ?_⟩
    · have h1 := (LinearMap.mem_skewAdjointSubmodule _).1 X.2 (projW hB h0 x) (projW hB h0 y)
      have h2 : E.B ((X : Module.End k (rhoPerp hB)) (projW hB h0 x) : V) (projW hB h0 y : V) =
          -E.B (projW hB h0 x : V) ((X : Module.End k (rhoPerp hB)) (projW hB h0 y) : V) := by
        rw [Pi.neg_apply, map_neg] at h1
        exact h1
      rw [E.symm, form_projW, form_projW, E.symm y] at h2
      exact h2
    · have : projW hB h0 (E.rho hB) = 0 := Subtype.ext (by
        rw [projW_coe, inv_mul_cancel₀ h0, one_smul, sub_self]; rfl)
      simp [this]⟩
  left_inv A := by
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    change (A : Module.End k V) (projW hB (form_rho_rho_ne hB hn hr) x : V) = _
    rw [projW_coe, map_sub, map_smul, kerDefect_rho _ hB A.2, smul_zero, sub_zero]
  right_inv X := by
    refine Subtype.ext (LinearMap.ext fun x => Subtype.ext ?_)
    change ((X : Module.End k (rhoPerp hB)) (projW hB (form_rho_rho_ne hB hn hr) (x : V)) : V) = _
    rw [projW_of_mem]

end Spin

end EiconalAlgebra
