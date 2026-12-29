/-
"Albert 27", Proposition 2.3, Theorem 7.2 and Lemma 7.7: the automorphism group of `J`, its action
on `V`, and the reconstruction of `J` from `(V, q, d)`.

`F₄` is read as `Aut(J) = JAut E`. It is isomorphic to the group `Aut E` of the isometries of `V`
that preserve the product `*`, and this group is the stabilizer of the cubic tensor `d` in
`O(V, q)`. All statements hold for every carrier, so for the four algebras `H₃(𝔸)`.

An automorphism of `J` preserves the trace because it permutes the primitive idempotents, which have
trace one and span `J`. Irreducibility follows from the transitivity on frames: the difference of a
vector of `U` and its image under a transposition of its frame is a multiple of `w₁ - w₂`.
-/
import Albert27.Orbits

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)

/-! ### Automorphisms of `J` and of `(V, q, *)` -/

section Field

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {E : EiconalAlgebra k V}

/-- An automorphism of `J` fixes the unit. -/
theorem jaut_one {φ : E.J ≃ₗ[k] E.J} (hφ : φ ∈ JAut E) : φ 1 = 1 := by
  have h := hφ 1 (φ.symm 1)
  rwa [one_mul, φ.apply_symm_apply, mul_one, eq_comm] at h

/-- The extension `id ⊕ g` of an automorphism of `(V, q, *)` to `J`. -/
def extend (g : V ≃ₗ[k] V) : E.J ≃ₗ[k] E.J where
  toFun z := ⟨z.re, g z.im⟩
  invFun z := ⟨z.re, g.symm z.im⟩
  map_add' z w := by ext <;> simp
  map_smul' a z := by ext <;> simp
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

lemma extend_apply (g : V ≃ₗ[k] V) (z : E.J) : extend g z = ⟨z.re, g z.im⟩ := rfl

lemma extend_mem {g : V ≃ₗ[k] V} (hg : g ∈ Aut E) : extend (E := E) g ∈ JAut E := by
  intro z w
  ext
  · simp only [extend_apply, J.mul_re, Aut.form hg]
  · simp only [extend_apply, J.mul_im, map_add, map_smul, Aut.map_mul hg]

/-- The extension as a homomorphism of groups. -/
def extendHom (E : EiconalAlgebra k V) : Aut E →* JAut E where
  toFun g := ⟨extend g.1, extend_mem g.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma extendHom_injective : Function.Injective (extendHom E) := fun g h hgh => by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  have h1 := LinearEquiv.congr_fun (congrArg Subtype.val hgh) (J.ofV E x)
  exact congrArg J.im h1

/-- Theorem 7.2 (iv), over any field: an isometry of `(V, q)` preserves the cubic tensor `d` exactly
if it preserves the product `*`. -/
theorem tensorStab_eq (hB : E.B.Nondegenerate) : tensorStab E = Aut E := by
  ext g
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x y => eq_of_form hB fun z => ?_⟩
    have h3 := h2 x y (g.symm z)
    rw [g.apply_symm_apply] at h3
    have h4 := h1 (E.mul x y) (g.symm z)
    rw [g.apply_symm_apply] at h4
    exact h4.trans h3.symm
  · intro h
    exact ⟨h.1, fun x y z => Aut.tensor h x y z⟩

/-- A symmetric trilinear form is determined by its diagonal. -/
lemma tri_eq_zero [CharZero k] (F : V →ₗ[k] V →ₗ[k] V →ₗ[k] k) (h1 : ∀ x y z, F x y z = F y x z)
    (h2 : ∀ x y z, F x y z = F x z y) (h3 : ∀ x, F x x x = 0) : F = 0 := by
  have h4 : ∀ x y, F x x y = 0 := fun x y => by
    have p1 := h3 (x + y)
    have p2 := h3 (x - y)
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, h3, h1 y x, h2 x y x,
      h2 y y x] at p1 p2
    linear_combination (1 / 6 : k) * p1 - (1 / 6 : k) * p2
  ext x y z
  have p := h4 (x + y) z
  simp only [map_add, LinearMap.add_apply, h4, h1 y x] at p
  change F x y z = 0
  linear_combination (1 / 2 : k) * p

/-- The cubic tensor in terms of the cubic form. -/
lemma tensor_polar [CharZero k] (x y z : V) : E.c x y z = 2⁻¹ * (E.C (x + y + z) - E.C (x + y) -
    E.C (y + z) - E.C (x + z) + E.C x + E.C y + E.C z) := by
  have s1 : ∀ x y, E.c x y x = E.c x x y := fun x y => E.c_swap' x y x
  have s2 : ∀ x y, E.c y x x = E.c x x y := fun x y => by rw [E.c_swap, E.c_swap']
  have e1 : E.c x z y = E.c x y z := E.c_swap' x z y
  have e2 : E.c y x z = E.c x y z := E.c_swap y x z
  have e3 : E.c y z x = E.c x y z := by rw [E.c_swap', E.c_swap]
  have e4 : E.c z x y = E.c x y z := by rw [E.c_swap, E.c_swap']
  have e5 : E.c z y x = E.c x y z := by rw [E.c_swap', E.c_swap, E.c_swap']
  have ha : ∀ x y z u v w, E.c (x + u) (y + v) (z + w) = E.c x y z + E.c u y z + E.c x v z +
      E.c u v z + E.c x y w + E.c u y w + E.c x v w + E.c u v w := fun x y z u v w => by
    simp only [MetricAlgebra.c, map_add, LinearMap.add_apply]; ring
  have hc : ∀ x y, E.c (x + y) (x + y) (x + y) =
      E.c x x x + 3 * E.c x x y + 3 * E.c y y x + E.c y y y := fun x y => by
    rw [ha, s1 x y, s2 x y, s1 y x, s2 y x]; ring
  have hd : E.c (x + y) (x + y) z = E.c x x z + 2 * E.c x y z + E.c y y z := by
    simp only [MetricAlgebra.c, map_add, LinearMap.add_apply] at e2 ⊢
    linear_combination e2
  have he : E.c z z (x + y) = E.c z z x + E.c z z y := by simp [MetricAlgebra.c]
  simp only [MetricAlgebra.C, hc, hd, he]
  ring

/-- Theorem 7.2 (i), second claim: `d` determines the product, given the nondegenerate form. -/
theorem mul_unique (hB : E.B.Nondegenerate) (m : V → V → V)
    (h : ∀ x y z, E.B (m x y) z = E.c x y z) : ∀ x y, m x y = E.mul x y :=
  fun x y => eq_of_form hB fun z => h x y z

end Field

section Real

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V} (hE : IsCarrier E)

include hE

/-- The primitive idempotents of `J` are the elements `⅓(1 + w)`. -/
theorem IsCarrier.primitive_iff (p : E.J) : IsPrimitive p ↔ ∃ w, IsIdem E w ∧ p = idemOf E w := by
  constructor
  · intro h
    rcases idem_cases h.2.1 with rfl | rfl | ⟨w, hw, rfl | rfl⟩
    · exact absurd rfl h.1
    · obtain ⟨f, -⟩ := hE.spectral 0
      have h1 := h.2.2 (idemOf E f.a) (1 - idemOf E f.a) f.ha.idemOf_sq
        (by rw [mul_sub, sub_mul, sub_mul, f.ha.idemOf_sq]; simp)
        (by rw [mul_sub, f.ha.idemOf_sq, mul_one, sub_self]) (by abel)
      rcases h1 with h1 | h1
      · exact absurd h1 idemOf_ne_zero
      · have h2 : (1 : ℝ) - 3⁻¹ = 0 := congrArg J.re h1
        norm_num at h2
    · exact ⟨w, hw, rfl⟩
    · exfalso
      obtain ⟨f, rfl⟩ := hE.exists_frame hw
      have h1 : idemOf E f.b * idemOf E f.c = 0 := by
        have h2 : E.B f.b f.c = -3 := f.rot.form_ab
        have h3 : E.mul f.b f.c = f.a := f.rot.mul_ab
        have h4 := f.sum
        rw [idemOf_mul]
        ext
        · simp only [idemOf, map_smul, h2, smul_eq_mul, J.zero_re]; norm_num
        · simp only [idemOf, map_smul, h3, J.zero_im]
          linear_combination (norm := module) (9⁻¹ : ℝ) • h4
      have h2 : idemOf E f.b + idemOf E f.c = 1 - idemOf E f.a := by
        have h4 := f.sum
        ext
        · simp only [idemOf, J.add_re, J.sub_re, J.one_re]; norm_num
        · simp only [idemOf, J.add_im, J.sub_im, J.one_im]
          linear_combination (norm := module) (3⁻¹ : ℝ) • h4
      rcases h.2.2 _ _ f.hb.idemOf_sq f.hc.idemOf_sq h1 h2 with h3 | h3
      · exact idemOf_ne_zero h3
      · exact idemOf_ne_zero h3
  · rintro ⟨w, hw, rfl⟩
    exact hw.isPrimitive

/-- An automorphism of `J` preserves `V`, the trace-zero space. -/
lemma IsCarrier.jaut_re {φ : E.J ≃ₗ[ℝ] E.J} (hφ : φ ∈ JAut E) (x : V) :
    (φ (J.ofV E x)).re = 0 := by
  have hx : x ∈ Submodule.span ℝ {w | IsIdem E w} := by rw [hE.span_idem]; trivial
  induction hx using Submodule.span_induction with
  | mem w hw =>
    let e : JordanEquiv ℝ E.J E.J := { φ with map_mul' := hφ }
    have h1 : IsPrimitive (φ (idemOf E w)) := e.isPrimitive (IsIdem.isPrimitive hw)
    obtain ⟨w', -, h2⟩ := (hE.primitive_iff _).1 h1
    have h3 : J.ofV E w = (3 : ℝ) • idemOf E w - 1 := (three_idemOf w).symm
    rw [h3, map_sub, map_smul, jaut_one hφ, h2]
    simp [idemOf]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, J.add_re, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, map_smul, J.smul_re, hx, mul_zero]

/-- Every automorphism of `J` is the extension of an automorphism of `(V, q, *)`. -/
lemma IsCarrier.extendHom_surjective : Function.Surjective (extendHom E) := by
  rintro ⟨φ, hφ⟩
  have hφ' := inv_mem hφ
  have h1 : ∀ x, φ (J.ofV E x) = J.ofV E (φ (J.ofV E x)).im := fun x =>
    J.ext (hE.jaut_re hφ x) rfl
  have h2 : ∀ x, φ.symm (J.ofV E x) = J.ofV E (φ.symm (J.ofV E x)).im := fun x =>
    J.ext (hE.jaut_re hφ' x) rfl
  let g : V ≃ₗ[ℝ] V :=
    { toFun := fun x => (φ (J.ofV E x)).im
      invFun := fun x => (φ.symm (J.ofV E x)).im
      map_add' := fun x y => by simp
      map_smul' := fun a x => by simp
      left_inv := fun x => by
        change (φ.symm (J.ofV E (φ (J.ofV E x)).im)).im = x
        rw [← h1, φ.symm_apply_apply]; rfl
      right_inv := fun x => by
        change (φ (J.ofV E (φ.symm (J.ofV E x)).im)).im = x
        rw [← h2, φ.apply_symm_apply]; rfl }
  have hg : ∀ x, φ (J.ofV E x) = J.ofV E (g x) := h1
  have key : ∀ x y, (3⁻¹ * E.B x y) • (1 : E.J) + J.ofV E (g (E.mul x y)) =
      (3⁻¹ * E.B (g x) (g y)) • (1 : E.J) + J.ofV E (E.mul (g x) (g y)) := fun x y => by
    have h := hφ (J.ofV E x) (J.ofV E y)
    rw [hg, hg, J.ofV_mul, J.ofV_mul, map_add, map_smul, jaut_one hφ, hg] at h
    exact h
  have hA : g ∈ Aut E := by
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · have h := congrArg J.re (key x y)
      simp only [J.add_re, J.smul_re, J.one_re, J.ofV_re] at h
      linarith
    · have h := congrArg J.im (key x y)
      simpa only [J.add_im, J.smul_im, J.one_im, J.ofV_im, smul_zero, zero_add] using h
  refine ⟨⟨g, hA⟩, Subtype.ext (LinearEquiv.ext fun z => ?_)⟩
  change extend g z = φ z
  conv_rhs => rw [J.eq_add z, map_add, map_smul, jaut_one hφ, hg]
  ext <;> simp [extend_apply]

/-- The group `Aut(J)` is isomorphic to `Aut(V, q, *)`; the isomorphism is `g ↦ id ⊕ g`. -/
noncomputable def IsCarrier.jautEquiv : Aut E ≃* JAut E :=
  MulEquiv.ofBijective (extendHom E) ⟨extendHom_injective, hE.extendHom_surjective⟩

lemma IsCarrier.jautEquiv_apply (g : Aut E) (z : E.J) :
    (hE.jautEquiv g).1 z = ⟨z.re, g.1 z.im⟩ := rfl

/-- Theorem 7.2 (iv): the stabilizer of `d` in `O(V, q)` is `Aut(J)`, acting on `V`. The isomorphism
sends an isometry `g` that fixes `d` to `id ⊕ g`. -/
theorem IsCarrier.stabilizer : ∃ φ : tensorStab E ≃* JAut E,
    ∀ (g : tensorStab E) (a : ℝ) (x : V),
      (φ g).1 (a • (1 : E.J) + J.ofV E x) = a • (1 : E.J) + J.ofV E (g.1 x) := by
  refine ⟨(MulEquiv.subgroupCongr (tensorStab_eq hE.nondeg)).trans hE.jautEquiv, fun g a x => ?_⟩
  change (⟨_, g.1 _⟩ : E.J) = _
  ext <;> simp

/-- Theorem 7.2. For every carrier, with `F₄ = Aut(J)` acting on `V`: (i) `q`, `*` and `d` are
invariant, and `d` determines `*`; (ii) the product of `J` is recovered from `(V, q, *)`; (iii)
`d(x,x,x) = 3N(x)`, and a symmetric trilinear form with the diagonal `6N(x)` is `2d`; (iv) the
stabilizer of `d` in `O(V, q)` is `Aut(J)`. -/
theorem IsCarrier.reconstruction :
    (∀ φ ∈ JAut E, ∃ g : V ≃ₗ[ℝ] V, (∀ x, φ (J.ofV E x) = J.ofV E (g x)) ∧
      (∀ x y, E.B (g x) (g y) = E.B x y) ∧ (∀ x y, g (E.mul x y) = E.mul (g x) (g y)) ∧
      ∀ x y z, E.c (g x) (g y) (g z) = E.c x y z) ∧
    (∀ m : V → V → V, (∀ x y z, E.B (m x y) z = E.c x y z) → ∀ x y, m x y = E.mul x y) ∧
    (∀ (a b : ℝ) (x y : V), (a • (1 : E.J) + J.ofV E x) * (b • (1 : E.J) + J.ofV E y) =
      (a * b + 1 / 3 * E.B x y) • (1 : E.J) + J.ofV E (a • y + b • x + E.mul x y)) ∧
    (∀ x, E.c x x x = 3 * E.norm (J.ofV E x)) ∧
    (∀ F : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ x y z, F x y z = F y x z) →
      (∀ x y z, F x y z = F x z y) → (∀ x, F x x x = 6 * E.norm (J.ofV E x)) →
        ∀ x y z, F x y z = 2 * E.c x y z) ∧
    ∃ φ : tensorStab E ≃* JAut E, ∀ (g : tensorStab E) (a : ℝ) (x : V),
      (φ g).1 (a • (1 : E.J) + J.ofV E x) = a • (1 : E.J) + J.ofV E (g.1 x) := by
  refine ⟨fun φ hφ => ?_, mul_unique hE.nondeg, fun a b x y => ?_, fun x => ?_,
    fun F h1 h2 h3 => ?_, hE.stabilizer⟩
  · obtain ⟨g, hg⟩ := hE.extendHom_surjective ⟨φ, hφ⟩
    have h1 : extend g.1 = φ := congrArg Subtype.val hg
    refine ⟨g.1, fun x => ?_, g.2.1, g.2.2, fun x y z => Aut.tensor g.2 x y z⟩
    rw [← h1]; rfl
  · ext
    · simp
    · simp
  · rw [tensor_self]; simp [EiconalAlgebra.norm]
  · have h := tri_eq_zero (F - (2 : ℝ) • E.cTri)
      (fun x y z => by simp [h1 x y z, cTri_apply, E.c_swap x y z])
      (fun x y z => by simp [h2 x y z, cTri_apply, E.c_swap' x y z])
      (fun x => by simp [h3, cTri_apply, tensor_self, EiconalAlgebra.norm]; ring)
    intro x y z
    have h4 := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h x) y) z
    exact sub_eq_zero.1 h4

/-! ### Proposition 2.3 -/

/-- `V` has no `Aut(J)`-invariant subspace other than 0 and `V`. -/
theorem IsCarrier.irreducible (U : Submodule ℝ V) (hU : ∀ g ∈ Aut E, ∀ u ∈ U, g u ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  by_cases h0 : U = ⊥
  · exact Or.inl h0
  refine Or.inr ?_
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨f, r, s, t, h, rfl⟩ := hE.spectral x
  have key : ∀ (f : Frame E) (r s t : ℝ), diag f r s t ∈ U → r ≠ s → f.a - f.b ∈ U := by
    intro f r s t hx hrs
    obtain ⟨g, hg, ga, gb, gc⟩ := hE.frame_transitive f f.swap
    have h1 := sub_mem hx (hU g hg _ hx)
    have h2 : diag f r s t - g (diag f r s t) = (3⁻¹ * (r - s)) • (f.a - f.b) := by
      have ga : g f.a = f.b := ga
      have gb : g f.b = f.a := gb
      have gc : g f.c = f.c := gc
      simp only [diag, map_smul, map_add, ga, gb, gc]
      module
    rw [h2] at h1
    exact (U.smul_mem_iff (mul_ne_zero (by norm_num) (sub_ne_zero.2 hrs))).1 h1
  have h1 : ∃ f : Frame E, f.a - f.b ∈ U := by
    by_cases h1 : r = s
    · by_cases h2 : s = t
      · exfalso
        subst h1 h2
        obtain rfl : r = 0 := by linarith
        exact hx0 (by simp [diag])
      · exact ⟨f.rot, key f.rot s t r (by rw [diag_rot]; exact hx) h2⟩
    · exact ⟨f, key f r s t hx h1⟩
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg, ga, gb, -⟩ := hE.frame_transitive f f.rot.rot
  have h2 := hU g hg _ hf
  have ga : g f.a = f.c := ga
  have gb : g f.b = f.a := gb
  rw [map_sub, ga, gb] at h2
  have h3 : f.a ∈ U := by
    have h4 : (3 : ℝ) • f.a = (f.a - f.b) - (f.c - f.a) := by rw [f.c_eq]; module
    exact (U.smul_mem_iff (by norm_num : (3 : ℝ) ≠ 0)).1 (h4 ▸ sub_mem hf h2)
  rw [eq_top_iff, ← hE.span_idem, Submodule.span_le]
  intro w hw
  obtain ⟨g, hg, hgw⟩ := hE.idem_transitive f.ha hw
  exact hgw ▸ hU g hg _ h3

/-- `V^{F₄} = 0`: no vector of `V` other than 0 is fixed by `Aut(J)`. -/
theorem IsCarrier.fixed_eq_zero {x : V} (hx : ∀ g ∈ Aut E, g x = x) : x = 0 := by
  have := hE.finite
  have h3 := hE.three_le
  have h1 := hE.irreducible (Submodule.span ℝ {x}) fun g hg u hu => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [map_smul, hx g hg]; exact hu
  rcases h1 with h1 | h1
  · exact (Submodule.span_singleton_eq_bot).1 h1
  · have h2 := finrank_span_le_card (R := ℝ) ({x} : Set V)
    rw [h1, finrank_top] at h2
    simp at h2
    omega

/-- Proposition 2.3 (the `F₄`-fixed line). Every automorphism of `J` fixes `1`; `ℝ1` is the only
line of `J` that is carried to itself by all automorphisms; the only vector of `V` fixed by all
automorphisms is 0; and `V` has no invariant subspace other than 0 and `V`. -/
theorem IsCarrier.fixed_line :
    (∀ φ ∈ JAut E, φ 1 = 1) ∧
    (∀ L : Submodule ℝ E.J, finrank ℝ L = 1 → (∀ φ ∈ JAut E, ∀ z ∈ L, φ z ∈ L) →
      L = Submodule.span ℝ {1}) ∧
    (∀ x : V, (∀ φ ∈ JAut E, φ (J.ofV E x) = J.ofV E x) → x = 0) ∧
    ∀ U : Submodule ℝ V, (∀ φ ∈ JAut E, ∀ x ∈ U, ∃ y ∈ U, φ (J.ofV E x) = J.ofV E y) →
      U = ⊥ ∨ U = ⊤ := by
  have := hE.finite
  have hext : ∀ g ∈ Aut E, ∀ x, extend g (J.ofV E x) = J.ofV E (g x) := fun g _ x => rfl
  refine ⟨fun φ hφ => jaut_one hφ, fun L hL h => ?_, fun x hx => ?_, fun U hU => ?_⟩
  · have h1 := hE.irreducible (L.map (J.imL E)) fun g hg u hu => by
      obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hu
      exact Submodule.mem_map.2 ⟨_, h _ (extend_mem hg) z hz, rfl⟩
    have h2 : L.map (J.imL E) = ⊥ := by
      refine h1.resolve_right fun h2 => ?_
      have h3 := Submodule.finrank_map_le (J.imL E) L
      rw [h2, finrank_top, hL] at h3
      have := hE.three_le
      omega
    have h3 : L ≤ Submodule.span ℝ {1} := by
      intro z hz
      have h4 : J.imL E z ∈ L.map (J.imL E) := Submodule.mem_map.2 ⟨z, hz, rfl⟩
      rw [h2, Submodule.mem_bot] at h4
      have h5 : z.im = 0 := h4
      refine Submodule.mem_span_singleton.2 ⟨z.re, ?_⟩
      ext <;> simp [h5]
    refine Submodule.eq_of_le_of_finrank_eq h3 ?_
    rw [hL, finrank_span_singleton one_ne_zero]
  · exact hE.fixed_eq_zero fun g hg => J.ofV_injective (hx _ (extend_mem hg))
  · refine hE.irreducible U fun g hg u hu => ?_
    obtain ⟨y, hy, h⟩ := hU _ (extend_mem hg) u hu
    exact J.ofV_injective (h : J.ofV E (g u) = J.ofV E y) ▸ hy

/-! ### Lemma 7.7 -/

/-- Idempotent vectors `w`, `w'` with `q(w, w') = -3` form a frame with `-w - w'`. -/
lemma IsCarrier.mul_of_form {w w' : V} (hw : IsIdem E w) (hw' : IsIdem E w')
    (h : E.B w w' = -3) : E.mul w w' = -w - w' := by
  obtain ⟨v, hv, y, hy, hx⟩ := hw.decomp w'
  rw [h] at hx
  have h1 : E.B v y = 0 := form_half_neg hv hy
  have h1' : E.B y v = 0 := by rw [E.symm, h1]
  have h2 := hw.form_half hv
  have h3 := hw.form_neg hy
  have h2' : E.B v w = 0 := by rw [E.symm, h2]
  have h3' : E.B y w = 0 := by rw [E.symm, h3]
  have h4 := hw'.form
  have h5 : E.B (E.mul w' w') w = -3 := by rw [hw'.2, E.symm, h]
  have h6 : E.B (E.mul w' w') w = E.B w' (E.mul w w') := by rw [E.mul_adj, E.comm]
  have h7 : E.mul w w' = (-3 / 6 : ℝ) • w + (2⁻¹ : ℝ) • v - y := by
    conv_lhs => rw [hx]
    rw [map_add, map_add, map_smul, hw.2, mem_half.1 hv, mem_neg.1 hy]; abel
  rw [h6, h7, hx] at h5
  rw [hx] at h4
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hw.form, h1,
    h1', h2, h2', h3, h3', smul_eq_mul] at h4 h5
  have h8 : E.B v v = 0 := by linarith
  have h9 := hE.eq_zero h8
  rw [h7]
  conv_rhs => rw [hx]
  rw [h9]; module

/-- Lemma 7.7. An isometry `g` of `(V, q)` that carries the focal set `Φ⁻¹(1) ∩ S(V)` into itself
satisfies `Φ∘g = Φ`, fixes `d`, and extends to an automorphism of `J`. The paper assumes
`g(M₊) = M₊`; the inclusion suffices. -/
theorem IsCarrier.focal_set (g : V ≃ₗ[ℝ] V) (hg : ∀ x y, E.B (g x) (g y) = E.B x y)
    (h : ∀ x, E.B x x = 1 → cartan E x = 1 → cartan E (g x) = 1) :
    (∀ x, cartan E (g x) = cartan E x) ∧ (∀ x y z, E.c (g x) (g y) (g z) = E.c x y z) ∧
      ∃ φ ∈ JAut E, ∀ (a : ℝ) (x : V),
        φ (a • (1 : E.J) + J.ofV E x) = a • (1 : E.J) + J.ofV E (g x) := by
  have h6 : (√6)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.2 (by norm_num))
  have h1 : ∀ w, IsIdem E w → IsIdem E (g w) := fun w hw => by
    obtain ⟨e1, e2⟩ := cartan_idem hw
    have e3 := h _ e1 e2
    obtain ⟨w', hw', e4⟩ := (hE.level_one_idem _).1 ⟨(hg _ _).trans e1, e3⟩
    rw [map_smul] at e4
    exact smul_right_injective V h6 e4 ▸ hw'
  have h2 : ∀ x, E.C (g x) = E.C x := fun x => by
    obtain ⟨f, r, s, t, h0, rfl⟩ := hE.spectral x
    have hs : g f.a + g f.b + g f.c = 0 := by rw [← map_add, ← map_add, f.sum, map_zero]
    let f' : Frame E := ⟨g f.a, g f.b, g f.c, h1 _ f.ha, h1 _ f.hb, h1 _ f.hc, hs⟩
    have e : g (diag f r s t) = diag f' r s t := by simp only [diag, map_smul, map_add, f']
    rw [e, (form_diag f h0).2, (form_diag f' h0).2]
  have h3 : ∀ x y z, E.c (g x) (g y) (g z) = E.c x y z := fun x y z => by
    rw [tensor_polar, tensor_polar]
    simp only [← map_add, h2]
  have h4 : g ∈ Aut E := by rw [← tensorStab_eq hE.nondeg]; exact ⟨hg, h3⟩
  refine ⟨fun x => by rw [cartan, cartan, h2], h3, _, extend_mem h4, fun a x => ?_⟩
  ext <;> simp [extend_apply]

end Real

end Albert27
