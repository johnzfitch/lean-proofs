/-
"Albert 27", Section 5.2 to 5.4: the Peirce decomposition at one primitive idempotent.

A primitive idempotent of `J` is `p = ⅓(1 + w)` with `w ⋆ w = w`, `w ≠ 0`, so `w = 3p - 1`. The file
proves the Peirce resolution `V = V_½(p) ⊕ (V₀(p) ∩ V) ⊕ ℝ(3p - 1)` (Proposition 5.2), the two
ordered triple products (Proposition 5.3) and the splitting at a focal point (Corollary 5.5).

The names `Spin(9)` and `Spin(8)` are replaced by statements on Lie algebras. For `n = 26` the
derivations that kill `w` are, by restriction to the 9-dimensional space `V₀(p) ∩ V`, exactly the
skew operators of that space, and the derivations that kill a frame are, by restriction to any of
the three blocks, exactly the skew operators of the 8-dimensional block. For the surjectivity, a
skew operator `A` of `V_{-1}(w)` is the restriction of `Σ_i δ(A e_i, e_i)`; the injectivity is a
count of dimensions.
-/
import Albert27.Stabilizer
import Albert27.Orbits
import EiconalAlgebra.Idempotents

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)

attribute [local instance 100] LieRing.ofAssociativeRing

section Field

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
  {E : EiconalAlgebra k V}

/-! ### The Peirce spaces in `J` -/

/-- The Peirce projection of an element on `V₁(p)`, as a polynomial in the multiplication by `p`. -/
def projOne (p x : E.J) : E.J := (2 : k) • (p * (p * x)) - p * x

/-- The Peirce projection of an element on `V_½(p)`. -/
def projHalf (p x : E.J) : E.J := (4 : k) • (p * x) - (4 : k) • (p * (p * x))

/-- The Peirce projection of an element on `V₀(p)`. -/
def projZero (p x : E.J) : E.J := x - (3 : k) • (p * x) + (2 : k) • (p * (p * x))

section Idem

variable {w : V} (hw : IsIdem E w)

lemma three_idem (w : V) : (3 : k) • idemOf E w - 1 = J.ofV E w := by
  ext
  · simp [idemOf]
  · simp [idemOf]

omit [CharZero k] in
lemma idem_mul_ofV {x : V} (hx : E.B w x = 0) :
    idemOf E w * J.ofV E x = J.ofV E ((3⁻¹ : k) • (x + E.mul w x)) := by
  rw [idemOf_mul]; ext <;> simp [hx]

include hw

lemma half_mem_peirce {v : V} (hv : v ∈ half E w) :
    J.ofV E v ∈ peirce k (idemOf E w) (2⁻¹ : k) := by
  rw [mem_peirce, idem_mul_ofV (hw.form_half hv), mem_half.1 hv, ← map_smul]
  congr 1; module

lemma neg_mem_peirce {v : V} (hv : v ∈ neg E w) : J.ofV E v ∈ peirce k (idemOf E w) (0 : k) := by
  rw [mem_peirce, idem_mul_ofV (hw.form_neg hv), mem_neg.1 hv]
  simp

lemma one_sub_mem_peirce : 1 - idemOf E w ∈ peirce k (idemOf E w) (0 : k) := by
  rw [mem_peirce, mul_sub, mul_one, hw.idemOf_sq, sub_self, zero_smul]

lemma idem_mem_peirce : idemOf E w ∈ peirce k (idemOf E w) (1 : k) := by
  rw [mem_peirce, hw.idemOf_sq, one_smul]

/-- The Peirce decomposition of an element of `J`. -/
lemma exists_peirce (x : E.J) : ∃ (a : k) (v : V) (b : k) (y : V), v ∈ half E w ∧ y ∈ neg E w ∧
    x = a • idemOf E w + J.ofV E v + (b • (1 - idemOf E w) + J.ofV E y) := by
  obtain ⟨v, hv, y, hy, hx⟩ := hw.decomp x.im
  refine ⟨x.re + E.B w x.im / 3, v, x.re - E.B w x.im / 6, y, hv, hy, ?_⟩
  ext
  · simp [idemOf]; ring
  · conv_lhs => rw [hx]
    simp only [idemOf, J.add_im, J.smul_im, J.sub_im, J.one_im, J.ofV_im]
    module

omit hw [CharZero k] in
lemma peirce_disjoint {p x : E.J} {a b : k} (ha : x ∈ peirce k p a) (hb : x ∈ peirce k p b)
    (hab : a ≠ b) : x = 0 := by
  rw [mem_peirce] at ha hb
  have h : (a - b) • x = 0 := by rw [sub_smul, ← ha, ← hb, sub_self]
  exact (smul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hab)

/-- `V_½(p)` consists of the vectors of `V_½(w)`; in particular it lies in `V`. -/
theorem mem_peirce_half {x : E.J} :
    x ∈ peirce k (idemOf E w) (2⁻¹ : k) ↔ ∃ v ∈ half E w, x = J.ofV E v := by
  constructor
  · intro h
    obtain ⟨a, v, b, y, hv, hy, rfl⟩ := exists_peirce hw x
    refine ⟨v, hv, ?_⟩
    rw [mem_peirce] at h
    simp only [mul_add, mul_smul_comm, hw.idemOf_sq, mem_peirce.1 (half_mem_peirce hw hv),
      mem_peirce.1 (neg_mem_peirce hw hy), mem_peirce.1 (one_sub_mem_peirce hw), smul_zero,
      zero_smul, add_zero] at h
    have h1 : a • idemOf E w = b • (1 - idemOf E w) + J.ofV E y := by
      linear_combination (norm := module) (2 : k) • h
    have h2 : a • idemOf E w = 0 := by
      refine peirce_disjoint (a := (1 : k)) (b := (0 : k)) ((peirce k _ _).smul_mem _
        (idem_mem_peirce hw)) ?_ one_ne_zero
      rw [h1]
      exact add_mem ((peirce k _ _).smul_mem _ (one_sub_mem_peirce hw)) (neg_mem_peirce hw hy)
    rw [← h1, h2, zero_add, add_zero]
  · rintro ⟨v, hv, rfl⟩
    exact half_mem_peirce hw hv

/-- `V₀(p) ∩ V` consists of the vectors of `V_{-1}(w)`. -/
theorem ofV_mem_peirce_zero {x : V} :
    J.ofV E x ∈ peirce k (idemOf E w) (0 : k) ↔ x ∈ neg E w := by
  refine ⟨fun h => ?_, neg_mem_peirce hw⟩
  rw [mem_peirce, zero_smul, idemOf_mul] at h
  have h2 : (3⁻¹ : k) • (x + (0 : k) • w + E.mul w x) = 0 := congrArg J.im h
  rw [mem_neg]
  linear_combination (norm := module) (3 : k) • h2

/-- The three projections: `P_λ x` is in `V_λ(p)`, and `x` is the sum of the three. -/
theorem proj_mem (x : E.J) : projOne (idemOf E w) x ∈ peirce k (idemOf E w) (1 : k) ∧
    projHalf (idemOf E w) x ∈ peirce k (idemOf E w) (2⁻¹ : k) ∧
    projZero (idemOf E w) x ∈ peirce k (idemOf E w) (0 : k) ∧
    x = projOne (idemOf E w) x + projHalf (idemOf E w) x + projZero (idemOf E w) x := by
  obtain ⟨a, v, b, y, hv, hy, rfl⟩ := exists_peirce hw x
  have h1 : idemOf E w * (a • idemOf E w + J.ofV E v + (b • (1 - idemOf E w) + J.ofV E y)) =
      a • idemOf E w + (2⁻¹ : k) • J.ofV E v := by
    simp only [mul_add, mul_smul_comm, hw.idemOf_sq, mem_peirce.1 (half_mem_peirce hw hv),
      mem_peirce.1 (neg_mem_peirce hw hy), mem_peirce.1 (one_sub_mem_peirce hw), smul_zero,
      zero_smul, add_zero]
  have h2 : idemOf E w * (a • idemOf E w + (2⁻¹ : k) • J.ofV E v) =
      a • idemOf E w + (2⁻¹ : k) • (2⁻¹ : k) • J.ofV E v := by
    simp only [mul_add, mul_smul_comm, hw.idemOf_sq, mem_peirce.1 (half_mem_peirce hw hv)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : projOne (idemOf E w) (a • idemOf E w + J.ofV E v +
        (b • (1 - idemOf E w) + J.ofV E y)) = a • idemOf E w := by
      rw [projOne, h1, h2]; module
    rw [h]; exact (peirce k _ _).smul_mem _ (idem_mem_peirce hw)
  · have h : projHalf (idemOf E w) (a • idemOf E w + J.ofV E v +
        (b • (1 - idemOf E w) + J.ofV E y)) = J.ofV E v := by
      rw [projHalf, h1, h2]; module
    rw [h]; exact half_mem_peirce hw hv
  · have h : projZero (idemOf E w) (a • idemOf E w + J.ofV E v +
        (b • (1 - idemOf E w) + J.ofV E y)) = b • (1 - idemOf E w) + J.ofV E y := by
      rw [projZero, h1, h2]; module
    rw [h]
    exact add_mem ((peirce k _ _).smul_mem _ (one_sub_mem_peirce hw)) (neg_mem_peirce hw hy)
  · rw [projOne, projHalf, projZero]; module

end Idem

/-! ### Proposition 5.3 -/

/-- The Jordan triple product `{x,y,z} = (x∘y)∘z + x∘(y∘z) - y∘(x∘z)`. -/
def triple (x y z : E.J) : E.J := x * y * z + x * (y * z) - y * (x * z)

/-- Proposition 5.3 (ordered Peirce projections). For `u`, `v` in `V_½(p)` the product `{u,v,p}` is
the `V₁(p)`-part of `u∘v`, the product `{u,p,v}` is the `V₀(p)`-part, and their sum is `u∘v`. -/
theorem ordered_projections {w : V} (hw : IsIdem E w) {u v : E.J}
    (hu : u ∈ peirce k (idemOf E w) (2⁻¹ : k)) (hv : v ∈ peirce k (idemOf E w) (2⁻¹ : k)) :
    triple u v (idemOf E w) = projOne (idemOf E w) (u * v) ∧
    triple u v (idemOf E w) ∈ peirce k (idemOf E w) (1 : k) ∧
    triple u (idemOf E w) v = projZero (idemOf E w) (u * v) ∧
    triple u (idemOf E w) v ∈ peirce k (idemOf E w) (0 : k) ∧
    u * v = triple u v (idemOf E w) + triple u (idemOf E w) v := by
  have hu' := mem_peirce.1 hu
  have hv' := mem_peirce.1 hv
  have h1 : triple u v (idemOf E w) = idemOf E w * (u * v) := by
    rw [triple, mul_comm v (idemOf E w), hv', mul_comm u (idemOf E w), hu', mul_smul_comm,
      mul_smul_comm, mul_comm v u, mul_comm (u * v)]
    abel
  have h2 : triple u (idemOf E w) v = u * v - idemOf E w * (u * v) := by
    rw [triple, mul_comm u (idemOf E w), hu', hv', mul_smul_comm, smul_mul_assoc]
    module
  -- the product of two elements of `V_½(p)` has no component in `V_½(p)`
  have h3 : idemOf E w * (idemOf E w * (u * v)) = idemOf E w * (u * v) := by
    obtain ⟨u, hu1, rfl⟩ := (mem_peirce_half hw).1 hu
    obtain ⟨v, hv1, rfl⟩ := (mem_peirce_half hw).1 hv
    have h4 := hw.half_mul_half hu1 hv1
    have h5 : J.ofV E u * J.ofV E v = (2⁻¹ * E.B u v) • idemOf E w +
        ((4⁻¹ * E.B u v) • (1 - idemOf E w) +
          J.ofV E (E.mul u v - (12⁻¹ * E.B u v) • w)) := by
      ext
      · simp [idemOf]; ring
      · simp only [idemOf, J.mul_im, J.add_im, J.smul_im, J.sub_im, J.one_im, J.ofV_im, J.ofV_re]
        module
    rw [h5]
    simp only [mul_add, mul_smul_comm, hw.idemOf_sq, mem_peirce.1 (neg_mem_peirce hw h4),
      mem_peirce.1 (one_sub_mem_peirce hw), smul_zero, zero_smul, add_zero]
  have h4 : triple u v (idemOf E w) = projOne (idemOf E w) (u * v) := by
    rw [h1, projOne, h3]; module
  have h5 : triple u (idemOf E w) v = projZero (idemOf E w) (u * v) := by
    rw [h2, projZero, h3]; module
  have h6 := proj_mem hw (u * v)
  exact ⟨h4, h4 ▸ h6.1, h5, h5 ▸ h6.2.2.1, by rw [h1, h2]; abel⟩

/-- The pair of ordered products is symmetric in `u`, `v`, so it is a map on `Sym² V_½(p)`. -/
theorem ordered_symm {w : V} (hw : IsIdem E w) {u v : E.J}
    (hu : u ∈ peirce k (idemOf E w) (2⁻¹ : k)) (hv : v ∈ peirce k (idemOf E w) (2⁻¹ : k)) :
    triple u v (idemOf E w) = triple v u (idemOf E w) ∧
      triple u (idemOf E w) v = triple v (idemOf E w) u := by
  rw [(ordered_projections hw hu hv).1, (ordered_projections hw hv hu).1,
    (ordered_projections hw hu hv).2.2.1, (ordered_projections hw hv hu).2.2.1, mul_comm u v]
  exact ⟨rfl, rfl⟩

omit [CharZero k] in
/-- Proposition 5.3, equivariance: an automorphism of `J` that fixes `p` preserves the Peirce spaces
of `p` and commutes with the two ordered products. -/
theorem ordered_equivariant {φ : E.J ≃ₗ[k] E.J} (hφ : φ ∈ JAut E) {p : E.J} (hp : φ p = p) :
    (∀ (c : k), ∀ x ∈ peirce k p c, φ x ∈ peirce k p c) ∧
      ∀ u v, triple (φ u) (φ v) p = φ (triple u v p) ∧ triple (φ u) p (φ v) = φ (triple u p v) := by
  have h : ∀ x y z, triple (φ x) (φ y) (φ z) = φ (triple x y z) := fun x y z => by
    simp only [triple, map_add, map_sub, ← hφ _ _]
  refine ⟨fun c x hx => ?_, fun u v => ⟨by rw [← h, hp], by rw [← h, hp]⟩⟩
  rw [mem_peirce] at hx ⊢
  rw [← map_smul, ← hx, hφ, hp]

end Field

/-! ### Skew operators of a subspace -/

section Real

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}

/-- A subspace `S` with the restricted form and the product 0. It is used only for the Lie algebra
`(restr E S).so` of the operators of `S` that are skew for the form of `V`. -/
noncomputable def restr (E : EiconalAlgebra ℝ V) (S : Submodule ℝ V) : MetricAlgebra ℝ S where
  B := E.B.domRestrict₁₂ S S
  mul := 0
  symm x y := E.symm x y
  comm _ _ := rfl
  assoc_form _ _ _ := by simp

lemma restr_form (S : Submodule ℝ V) (x y : S) : (restr E S).B x y = E.B x y := rfl

lemma mem_restr_so {S : Submodule ℝ V} {A : Module.End ℝ S} :
    A ∈ (restr E S).so ↔ ∀ x y : S, E.B (A x) y = -E.B x (A y) := mem_so

/-- The derivations that kill all vectors of a set. -/
noncomputable def isotropy (E : EiconalAlgebra ℝ V) (s : Set V) :
    LieSubalgebra ℝ (Module.End ℝ V) where
  carrier := {A | A ∈ E.kerDefect ∧ ∀ x ∈ s, A x = 0}
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun x hx => by simp [h.2 x hx, h'.2 x hx]⟩
  zero_mem' := ⟨zero_mem _, fun _ _ => rfl⟩
  smul_mem' a A h := ⟨E.kerDefect.smul_mem a h.1, fun x hx => by simp [h.2 x hx]⟩
  lie_mem' {A A'} h h' := ⟨E.kerDefect.lie_mem h.1 h'.1, fun x hx => by
    simp [LieRing.of_associative_ring_bracket, h.2 x hx, h'.2 x hx]⟩

lemma mem_isotropy {s : Set V} {A : Module.End ℝ V} :
    A ∈ isotropy E s ↔ A ∈ E.kerDefect ∧ ∀ x ∈ s, A x = 0 := Iff.rfl

/-- The restriction of the derivations of `𝔥` to an `𝔥`-stable subspace. -/
noncomputable def resHom (𝔥 : LieSubalgebra ℝ (Module.End ℝ V)) (S : Submodule ℝ V)
    (h1 : ∀ A ∈ 𝔥, A ∈ E.so) (h2 : ∀ A ∈ 𝔥, ∀ x ∈ S, A x ∈ S) : 𝔥 →ₗ⁅ℝ⁆ (restr E S).so where
  toFun A := ⟨A.1.restrict (h2 A.1 A.2), mem_restr_so.2 fun x y => mem_so.1 (h1 _ A.2) x y⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

lemma resHom_apply (𝔥 : LieSubalgebra ℝ (Module.End ℝ V)) (S : Submodule ℝ V)
    (h1 : ∀ A ∈ 𝔥, A ∈ E.so) (h2 : ∀ A ∈ 𝔥, ∀ x ∈ S, A x ∈ S) (A : 𝔥) (x : S) :
    (((resHom 𝔥 S h1 h2 A).1 x : S) : V) = A.1 x := rfl

variable (hE : IsCarrier E)

include hE

/-- The dimension of the skew operators of a subspace of dimension `d` is `d(d-1)/2`. -/
lemma IsCarrier.finrank_restr_so (S : Submodule ℝ V) :
    2 * finrank ℝ (restr E S).so + finrank ℝ S = finrank ℝ S ^ 2 := by
  have := hE.finite
  have hB : (restr E S).B.Nondegenerate := by
    have key : ∀ x : S, (∀ y, (restr E S).B x y = 0) → x = 0 := fun x h =>
      Subtype.ext (hE.eq_zero (h x))
    exact ⟨key, fun x h => key x fun y => ((restr E S).symm x y).trans (h y)⟩
  have h := finrank_so (E := restr E S) hB
  have h1 : ((2 * finrank ℝ (restr E S).so + finrank ℝ S : ℕ) : ℝ) =
      ((finrank ℝ S ^ 2 : ℕ) : ℝ) := by push_cast; rw [h]; ring
  exact Nat.cast_injective h1

/-- Every skew operator of `V_{-1}(w)` is the restriction of a derivation that kills `w`. -/
theorem IsCarrier.exists_der_neg {w : V} (hw : IsIdem E w) {A : Module.End ℝ (neg E w)}
    (hA : A ∈ (restr E (neg E w)).so) :
    ∃ D ∈ E.kerDefect, D w = 0 ∧ ∀ y : neg E w, D y = A y := by
  have := hE.finite
  obtain ⟨b, hb⟩ := hE.exists_onb
  let P : V →ₗ[ℝ] neg E w := hw.negProj_isProj.codRestrict
  have hP : ∀ x, (P x : V) = negProj E w x := fun x => rfl
  have hP1 : ∀ y : neg E w, P y = y := fun y => Subtype.ext (hw.negProj_isProj.map_id y y.2)
  have hP2 : ∀ x (y : neg E w), E.B (P x) y = E.B x y := fun x y => by
    obtain ⟨u, hu, v, hv, hx⟩ := hw.decomp x
    have h1 : P x = ⟨v, hv⟩ := by
      have h2 : negProj E w w = 0 := by
        simp only [negProj, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
          LinearMap.smulRight_apply, Module.End.one_apply, MetricAlgebra.L, hw.2, hw.form]
        module
      have h3 : negProj E w u = 0 := by
        simp only [negProj, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
          LinearMap.smulRight_apply, Module.End.one_apply, MetricAlgebra.L, mem_half.1 hu,
          hw.form_half hu]
        module
      refine Subtype.ext ?_
      rw [hP, hx, map_add, map_add, map_smul, h2, h3, hw.negProj_isProj.map_id v hv]
      simp
    rw [h1]
    conv_rhs => rw [hx]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hw.form_neg y.2,
      form_half_neg hu y.2, smul_zero, zero_add]
  refine ⟨∑ i, E.delta (A (P (b i))) (P (b i)),
    sum_mem fun i _ => delta_mem_kerDefect hE.nondeg _ _, ?_, fun y => ?_⟩
  · rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => hw.delta_self (Subtype.prop _) (Subtype.prop _)
  · have hs := mem_restr_so.1 hA
    rw [LinearMap.sum_apply]
    have h1 : ∀ i, E.delta (A (P (b i))) (P (b i)) (y : V) =
        (2⁻¹ : ℝ) • (E.B y (b i) • (A (P (b i)) : V)) +
          (2⁻¹ : ℝ) • (E.B (A y) (b i) • (P (b i) : V)) := fun i => by
      rw [hw.delta_neg (Subtype.prop _) (Subtype.prop _) y.2, hs, E.symm (P (b i)) y,
        E.symm (P (b i)) (A y), E.symm (y : V), hP2, E.symm (A y : V), hP2]
      rw [E.symm (b i) y, E.symm (b i) (A y)]
      module
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ← Finset.smul_sum,
      ← Finset.smul_sum]
    have h2 : ∑ i, E.B y (b i) • (A (P (b i)) : V) = A y := by
      have h := congrArg (fun x => (A (P x) : V)) (hb.sum_form (y : V))
      simpa only [map_sum, map_smul, hP1, Submodule.coe_sum, Submodule.coe_smul] using h
    have h3 : ∑ i, E.B (A y) (b i) • (P (b i) : V) = A y := by
      have h := congrArg (fun x => (P x : V)) (hb.sum_form (A y : V))
      simpa only [map_sum, map_smul, hP1, Submodule.coe_sum, Submodule.coe_smul] using h
    rw [h2, h3]; module

/-- The Lie algebra of the derivations that kill `w` is, by restriction to `V_{-1}(w)`, onto the
skew operators of `V_{-1}(w)`. For `n = 26` the restriction is an isomorphism onto the skew
operators of a space of dimension 9, a Lie algebra of type `so(9)`. -/
theorem IsCarrier.isotropy_idem {w : V} (hw : IsIdem E w) :
    ∃ φ : isotropy E {w} →ₗ⁅ℝ⁆ (restr E (neg E w)).so,
      (∀ D (y : neg E w), (((φ D).1 y : neg E w) : V) = D.1 y) ∧ Function.Surjective φ ∧
      (finrank ℝ V = 26 → Function.Bijective φ ∧ finrank ℝ (neg E w) = 9 ∧
        finrank ℝ (isotropy E {w}) = 36) := by
  have := hE.finite
  have h2 : ∀ A ∈ isotropy E {w}, ∀ y ∈ neg E w, A y ∈ neg E w := fun A hA y hy => by
    have h := der_mul hE.nondeg hA.1 w y
    rw [hA.2 w rfl, map_zero, LinearMap.zero_apply, zero_add, mem_neg.1 hy, map_neg] at h
    rw [mem_neg, ← h]
  let φ := resHom (isotropy E {w}) (neg E w) (fun A hA => hA.1.1) h2
  have hs : Function.Surjective φ := by
    rintro ⟨A, hA⟩
    obtain ⟨D, hD, hw0, hy⟩ := hE.exists_der_neg hw hA
    refine ⟨⟨D, hD, fun x hx => by rw [hx, hw0]⟩, Subtype.ext (LinearMap.ext fun y => ?_)⟩
    exact Subtype.ext (hy y)
  refine ⟨φ, fun D y => rfl, hs, fun hn => ?_⟩
  have d1 := finrank_tangent_add (E := E) w
  rw [tangent_idem hE.nondeg hw, hE.finrank_der.2.2.2 hn] at d1
  have d2 := hE.finrank_half hw
  have d3 := hE.finrank_neg hw
  have d4 := hE.finrank_restr_so (neg E w)
  have d5 : finrank ℝ (isotropy E {w}) = finrank ℝ (E.kerDefect.toSubmodule ⊓
      LinearMap.ker (LinearMap.applyₗ w) : Submodule ℝ (Module.End ℝ V)) := by
    have : (isotropy E {w}).toSubmodule = E.kerDefect.toSubmodule ⊓
        LinearMap.ker (LinearMap.applyₗ w) := by
      ext A
      exact ⟨fun h => ⟨h.1, h.2 w rfl⟩, fun h => ⟨h.1, fun x hx => by rw [hx]; exact h.2⟩⟩
    rw [← this]; rfl
  have e1 : finrank ℝ (neg E w) = 9 := by omega
  have e2 : finrank ℝ (isotropy E {w}) = 36 := by omega
  rw [e1] at d4
  have e3 : finrank ℝ (restr E (neg E w)).so = 36 := by omega
  refine ⟨⟨?_, hs⟩, e1, e2⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (φ : _ →ₗ[ℝ] _))
    (e2.trans e3.symm)).2 hs

/-- Every skew operator of the block `V₁₂` is the restriction of a derivation that kills the
frame. -/
theorem IsCarrier.exists_der_block (f : Frame E) {A : Module.End ℝ f.U}
    (hA : A ∈ (restr E f.U).so) :
    ∃ D ∈ E.kerDefect, D f.a = 0 ∧ D f.b = 0 ∧ D f.c = 0 ∧ ∀ y : f.U, D y = A y := by
  let g := f.rot.rot
  have hab : f.a - f.b ∈ neg E f.c := by
    have h1 : E.mul f.c f.a = f.b := g.mul_ab
    have h2 : E.mul f.c f.b = f.a := by rw [E.comm]; exact f.rot.mul_ab
    rw [mem_neg, map_sub, h1, h2]; abel
  let P : neg E f.c →ₗ[ℝ] f.U :=
    { toFun := fun y => ⟨y - (E.B f.a y / 9) • (f.a - f.b), by
        obtain ⟨z, hz, h⟩ := g.neg_decomp y.2
        have h' : (y : V) = (E.B f.a y / 9) • (f.a - f.b) + z := h
        have e : (y : V) - (E.B f.a y / 9) • (f.a - f.b) = z := by
          rw [sub_eq_iff_eq_add']; exact h'
        rw [e]; exact hz⟩
      map_add' := fun x y => Subtype.ext (by
        simp only [Submodule.coe_add, map_add]; module)
      map_smul' := fun r x => Subtype.ext (by
        simp only [Submodule.coe_smul, map_smul, RingHom.id_apply, smul_eq_mul]; module) }
  have hP : ∀ y, (P y : V) = y - (E.B f.a y / 9) • (f.a - f.b) := fun _ => rfl
  have hU : ∀ u ∈ f.U, E.B u (f.a - f.b) = 0 := fun u hu => by
    rw [map_sub, E.symm u, E.symm u, f.ha.form_half hu.1, f.hb.form_half hu.2, sub_zero]
  have hPU : ∀ (x : f.U) (y : neg E f.c), E.B x (P y) = E.B x y := fun x y => by
    rw [hP, map_sub, map_smul, hU x x.2, smul_zero, sub_zero]
  have hA1 := mem_restr_so.1 hA
  let A' : Module.End ℝ (neg E f.c) := (Submodule.inclusion f.U_le_neg) ∘ₗ A ∘ₗ P
  have hA' : A' ∈ (restr E (neg E f.c)).so := by
    refine mem_restr_so.2 fun x y => ?_
    change E.B (A (P x)) y = -E.B x (A (P y))
    rw [← hPU, hA1, E.symm (x : V), ← hPU (A (P y)) x, E.symm (P x : V)]
  obtain ⟨D, hD, h1, h2⟩ := hE.exists_der_neg f.hc hA'
  have h3 : D (f.a - f.b) = 0 := by
    have h4 : P ⟨f.a - f.b, hab⟩ = 0 := Subtype.ext (by
      rw [hP]
      simp only [map_sub, f.ha.form, f.form_ab, Submodule.coe_zero]
      module)
    rw [h2 ⟨f.a - f.b, hab⟩]
    change ((A (P _) : f.U) : V) = 0
    rw [h4, map_zero]; rfl
  have h4 : D (f.a + f.b) = 0 := by
    have : f.a + f.b = -f.c := by rw [f.c_eq]; abel
    rw [this, map_neg, h1, neg_zero]
  rw [map_sub] at h3
  rw [map_add] at h4
  refine ⟨D, hD, ?_, ?_, h1, fun y => ?_⟩
  · linear_combination (norm := module) (2⁻¹ : ℝ) • h3 + (2⁻¹ : ℝ) • h4
  · linear_combination (norm := module) (2⁻¹ : ℝ) • h4 - (2⁻¹ : ℝ) • h3
  · rw [h2 ⟨y, f.U_le_neg y.2⟩]
    change ((A (P _) : f.U) : V) = _
    congr 2
    refine Subtype.ext ?_
    rw [hP]
    change (y : V) - (E.B f.a y / 9) • (f.a - f.b) = y
    rw [f.ha.form_half y.2.1]; module

/-- Proposition 5.1, the stabilizer of a frame at the level of Lie algebras. The derivations that
kill a frame map, by restriction, onto the skew operators of the block `V₁₂`. For `n = 26` the
restriction is an isomorphism onto the skew operators of a space of dimension 8, a Lie algebra of
type `so(8)`. By applying this to `f.rot` and `f.rot.rot`, the same Lie algebra is identified with
the skew operators of each of the three blocks. -/
theorem IsCarrier.isotropy_frame (f : Frame E) :
    ∃ φ : isotropy E {f.a, f.b, f.c} →ₗ⁅ℝ⁆ (restr E f.U).so,
      (∀ D (y : f.U), (((φ D).1 y : f.U) : V) = D.1 y) ∧ Function.Surjective φ ∧
      (finrank ℝ V = 26 → Function.Bijective φ ∧ finrank ℝ f.U = 8 ∧
        finrank ℝ (isotropy E {f.a, f.b, f.c}) = 28) := by
  have := hE.finite
  have h2 : ∀ A ∈ isotropy E {f.a, f.b, f.c}, ∀ y ∈ f.U, A y ∈ f.U := fun A hA y hy => by
    have h := der_mul hE.nondeg hA.1 f.a y
    have h' := der_mul hE.nondeg hA.1 f.b y
    rw [hA.2 f.a (by simp), map_zero, LinearMap.zero_apply, zero_add, mem_half.1 hy.1,
      map_smul] at h
    rw [hA.2 f.b (by simp), map_zero, LinearMap.zero_apply, zero_add, mem_half.1 hy.2,
      map_smul] at h'
    exact f.mem_U.2 ⟨h.symm, h'.symm⟩
  let φ := resHom (isotropy E {f.a, f.b, f.c}) f.U (fun A hA => hA.1.1) h2
  have hs : Function.Surjective φ := by
    rintro ⟨A, hA⟩
    obtain ⟨D, hD, ha, hb, hc, hy⟩ := hE.exists_der_block f hA
    refine ⟨⟨D, hD, fun x hx => ?_⟩, Subtype.ext (LinearMap.ext fun y => ?_)⟩
    · rcases hx with rfl | rfl | rfl
      exacts [ha, hb, hc]
    · exact Subtype.ext (hy y)
  refine ⟨φ, fun D y => rfl, hs, fun hn => ?_⟩
  have d2 := hE.finrank_U f
  have d4 := hE.finrank_restr_so f.U
  have d5 : finrank ℝ (isotropy E {f.a, f.b, f.c}) = finrank ℝ (frameIso f) := by
    have : (isotropy E {f.a, f.b, f.c}).toSubmodule = frameIso f := by
      ext A
      refine ⟨fun h => ⟨h.1, h.2 _ (by simp), h.2 _ (by simp), h.2 _ (by simp)⟩,
        fun h => ⟨h.1, fun x hx => ?_⟩⟩
      rcases hx with rfl | rfl | rfl
      exacts [h.2.1, h.2.2.1, h.2.2.2]
    rw [← this]; rfl
  rw [(hE.finrank_frameIso_26 hn f).1] at d5
  have e1 : finrank ℝ f.U = 8 := by omega
  rw [e1] at d4
  have e3 : finrank ℝ (restr E f.U).so = 28 := by omega
  refine ⟨⟨?_, hs⟩, e1, d5⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (φ : _ →ₗ[ℝ] _))
    (d5.trans e3.symm)).2 hs

/-! ### Proposition 5.2 and Corollary 5.5 -/

/-- Proposition 5.2 (Peirce resolution of the carrier). Let `p = ⅓(1 + w)` be a primitive
idempotent. The spaces `V_½(p)` and `V₀(p) ∩ V` are `V_½(w)` and `V_{-1}(w)`; every `x` in `V` is in
a unique way `u + y + r(3p - 1)` with `u`, `y` in these two spaces; the line of `3p - 1` has the
components `2p` in `V₁(p)` and `-(1 - p)` in `V₀(p)` and lies in neither; `1` is not in `V`; and the
dimensions are `2δ`, `δ + 1`, `1` for `n = 3δ + 2`, so 16, 9, 1 for `n = 26`. -/
theorem IsCarrier.peirce_resolution {w : V} (hw : IsIdem E w) :
    (∀ x : E.J, x ∈ peirce ℝ (idemOf E w) (2⁻¹ : ℝ) ↔ ∃ v ∈ half E w, x = J.ofV E v) ∧
    (∀ x : V, J.ofV E x ∈ peirce ℝ (idemOf E w) (0 : ℝ) ↔ x ∈ neg E w) ∧
    J.ofV E w = (3 : ℝ) • idemOf E w - 1 ∧
    (∀ x : V, ∃! t : half E w × neg E w × ℝ, x = t.1 + t.2.1 + t.2.2 • w) ∧
    (J.ofV E w = (2 : ℝ) • idemOf E w + -(1 - idemOf E w) ∧
      (2 : ℝ) • idemOf E w ∈ peirce ℝ (idemOf E w) (1 : ℝ) ∧
      -(1 - idemOf E w) ∈ peirce ℝ (idemOf E w) (0 : ℝ) ∧
      J.ofV E w ∉ peirce ℝ (idemOf E w) (1 : ℝ) ∧ J.ofV E w ∉ peirce ℝ (idemOf E w) (0 : ℝ)) ∧
    (¬∃ x : V, J.ofV E x = 1) ∧
    3 * finrank ℝ (half E w) + 4 = 2 * finrank ℝ V ∧
    3 * finrank ℝ (neg E w) = finrank ℝ V + 1 ∧
    (finrank ℝ V = 26 → finrank ℝ (half E w) = 16 ∧ finrank ℝ (neg E w) = 9) := by
  have h2 := hE.finrank_half hw
  have h3 := hE.finrank_neg hw
  refine ⟨fun x => mem_peirce_half hw, fun x => ofV_mem_peirce_zero hw, (three_idem w).symm,
    fun x => ?_, ⟨?_, (peirce ℝ _ _).smul_mem _ (idem_mem_peirce hw),
      neg_mem (one_sub_mem_peirce hw), fun h => ?_, fun h => ?_⟩, ?_, h2, h3,
    fun hn => ⟨by omega, by omega⟩⟩
  · obtain ⟨u, hu, y, hy, hx⟩ := hw.decomp x
    refine ⟨(⟨u, hu⟩, ⟨y, hy⟩, E.B w x / 6), ?_, ?_⟩
    · change x = u + y + (E.B w x / 6) • w
      conv_lhs => rw [hx]
      abel
    · rintro ⟨⟨u', hu'⟩, ⟨y', hy'⟩, r⟩ (hx' : x = u' + y' + r • w)
      have h1 : E.B w x = r * 6 := by
        rw [hx', map_add, map_add, map_smul, hw.form_half hu', hw.form_neg hy', hw.form]
        simp
      have h4 : u - u' = y' - y := by
        have h5 := hx.symm.trans hx'
        rw [h1, mul_div_assoc, div_self (by norm_num), mul_one] at h5
        linear_combination (norm := module) h5
      have h6 : u - u' = 0 := by
        refine hE.eq_zero ?_
        conv_lhs => rw [show E.B (u - u') (u - u') = E.B (u - u') (y' - y) by rw [← h4]]
        exact form_half_neg (sub_mem hu hu') (sub_mem hy' hy)
      have h7 : y' - y = 0 := h4 ▸ h6
      refine Prod.ext (Subtype.ext (sub_eq_zero.1 h6).symm) (Prod.ext (Subtype.ext
        (sub_eq_zero.1 h7)) ?_)
      change r = E.B w x / 6
      rw [h1]; ring
  · rw [← three_idem]; module
  · have h5 := congrArg J.re (mem_peirce.1 h)
    rw [idemOf_mul] at h5
    simp [hw.form] at h5
  · have h5 := mem_neg.1 ((ofV_mem_peirce_zero hw).1 h)
    rw [hw.2] at h5
    refine hw.1 ?_
    linear_combination (norm := module) (2⁻¹ : ℝ) • h5
  · rintro ⟨x, hx⟩
    exact zero_ne_one (congrArg J.re hx)

/-- Corollary 5.5 (local model at a focal point), with the tangent space of the orbit of
`x_p = (3p - 1)/√6` read as `Der(J) x_p`. It is `V_½(p)`; the vectors of `V` that are orthogonal to
`x_p` and to this tangent space are those of `V₀(p) ∩ V`; and the three spaces `V_½(p)`,
`V₀(p) ∩ V`, `ℝ x_p` are mutually orthogonal. By `IsCarrier.peirce_resolution` their sum is `V`. -/
theorem IsCarrier.focal_model {w : V} (hw : IsIdem E w) :
    J.ofV E ((√6)⁻¹ • w) = (√6)⁻¹ • ((3 : ℝ) • idemOf E w - 1) ∧
    E.B ((√6)⁻¹ • w) ((√6)⁻¹ • w) = 1 ∧
    tangent E ((√6)⁻¹ • w) = half E w ∧
    (∀ y, y ∈ neg E w ↔ E.B ((√6)⁻¹ • w) y = 0 ∧ ∀ v ∈ tangent E ((√6)⁻¹ • w), E.B v y = 0) ∧
    (∀ v ∈ tangent E ((√6)⁻¹ • w), E.B ((√6)⁻¹ • w) v = 0) := by
  have h6 : (√6)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.2 (by norm_num))
  have ht : tangent E ((√6)⁻¹ • w) = half E w := by
    rw [tangent_smul h6, tangent_idem hE.nondeg hw]
  refine ⟨by rw [map_smul, three_idem], (cartan_idem hw).1, ht, fun y => ⟨fun hy => ⟨?_, ?_⟩, ?_⟩,
    fun v hv => ?_⟩
  · rw [map_smul, LinearMap.smul_apply, hw.form_neg hy, smul_zero]
  · intro v hv
    rw [ht] at hv
    exact form_half_neg hv hy
  · rintro ⟨h1, h2⟩
    rw [ht] at h2
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    have h3 := (mul_eq_zero.1 h1).resolve_left h6
    obtain ⟨u, hu, z, hz, hy⟩ := hw.decomp y
    have h4 : E.B u u = 0 := by
      have h5 := h2 u hu
      rw [hy, map_add, map_add, map_smul, E.symm u w, hw.form_half hu, form_half_neg hu hz] at h5
      simpa using h5
    rw [hy, h3, hE.eq_zero h4]
    simpa using hz
  · rw [ht] at hv
    rw [map_smul, LinearMap.smul_apply, hw.form_half hv, smul_zero]

end Real

end Albert27
