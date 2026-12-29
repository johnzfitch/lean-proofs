/-
"Eiconal Algebras in Dimension Twenty-Six", Lemma 10.8 (Idempotent vectors), Lemma 10.9 (Frames) and
Lemma 10.11 (Components of a frame). This is the tool that replaces the classification of simple
Jordan algebras in Theorems 5.1, 6.1 and 10.7 and in Proposition 9.1.

An idempotent vector is `w ≠ 0` in `V` with `w⋆w = w`; then `⅓(e + w)` is an idempotent of `J` of
trace one. Identity (10) gives `(2L_w - 1)(L_w + 1) = 0` on `w^⊥`, so
`V = kw ⊕ V_½(w) ⊕ V_{-1}(w)`, and the trace of `L_w` gives the dimensions. Here `V_½(w)` is the
Peirce `½`-space of the idempotent and `V_{-1}(w)` is the part of trace zero of its `0`-space.
A frame is a triple of idempotent vectors with sum zero. Over an algebraically closed field, if
`ρ = 0`, frames exist.
-/
import EiconalAlgebra.Projection
import EiconalAlgebra.Degree
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

namespace EiconalAlgebra

open LinearMap (trace)
open Module (Basis finrank)
open MetricAlgebra

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [CharZero k]
  {E : EiconalAlgebra k V}

/-! ### Idempotent vectors -/

/-- An idempotent vector: `w ≠ 0` and `w⋆w = w`. -/
def IsIdem (E : EiconalAlgebra k V) (w : V) : Prop := w ≠ 0 ∧ E.mul w w = w

/-- The eigenspace of `L_w` for the eigenvalue `½`. -/
def half (E : EiconalAlgebra k V) (w : V) : Submodule k V := Module.End.eigenspace (E.L w) 2⁻¹

/-- The eigenspace of `L_w` for the eigenvalue `-1`. -/
def neg (E : EiconalAlgebra k V) (w : V) : Submodule k V := Module.End.eigenspace (E.L w) (-1)

omit [CharZero k] in
lemma mem_half {w v : V} : v ∈ half E w ↔ E.mul w v = (2⁻¹ : k) • v :=
  Module.End.mem_eigenspace_iff

omit [CharZero k] in
lemma mem_neg {w v : V} : v ∈ neg E w ↔ E.mul w v = -v := by
  rw [neg, Module.End.mem_eigenspace_iff, neg_one_smul]

omit [CharZero k] in
/-- An idempotent vector `w` gives the idempotent `⅓(e + w)` of `J`, of trace one. -/
theorem IsIdem.idempotent [CharZero k] {w : V} (hw : IsIdem E w) :
    (⟨3⁻¹, (3⁻¹ : k) • w⟩ : E.J) * ⟨3⁻¹, (3⁻¹ : k) • w⟩ = ⟨3⁻¹, (3⁻¹ : k) • w⟩ ∧
      E.tr ⟨3⁻¹, (3⁻¹ : k) • w⟩ = 1 := by
  have h6 : E.B w w = 6 := by
    have h := E.eiconal w
    rw [hw.2, hw.2] at h
    have h1 := smul_left_injective k hw.1 (show (1 : k) • w = _ from (one_smul k w).trans h)
    linear_combination -6 * h1
  constructor
  · ext
    · simp only [J.mul_re, map_smul, LinearMap.smul_apply, h6, smul_eq_mul]; norm_num
    · simp only [J.mul_im, map_smul, LinearMap.smul_apply, hw.2]; module
  · simp

section Idem

variable {w : V} (hw : IsIdem E w)

include hw

/-- `B(w,w) = 6` for an idempotent vector. -/
lemma IsIdem.form : E.B w w = 6 := by
  have h := E.eiconal w
  rw [hw.2, hw.2] at h
  have h1 := smul_left_injective k hw.1 (show (1 : k) • w = _ from (one_smul k w).trans h)
  linear_combination -6 * h1

lemma IsIdem.form_half {v : V} (hv : v ∈ half E w) : E.B w v = 0 := by
  have h := E.mul_adj w w v
  rw [hw.2, mem_half.1 hv, map_smul, smul_eq_mul] at h
  linear_combination 2 * h

lemma IsIdem.form_neg {v : V} (hv : v ∈ neg E w) : E.B w v = 0 := by
  have h := E.mul_adj w w v
  rw [hw.2, mem_neg.1 hv, map_neg] at h
  linear_combination (1 / 2 : k) * h

/-- `(2L_w - 1)(L_w + 1) h = 0` for `h ⊥ w`. -/
lemma IsIdem.quad {h : V} (hh : E.B w h = 0) :
    (2 : k) • E.mul w (E.mul w h) + E.mul w h - h = 0 := by
  have h1 := E.linE w h
  rw [hw.2, hh, hw.form, E.comm h w] at h1
  linear_combination (norm := module) h1

omit hw in
lemma form_half_neg {u v : V} (hu : u ∈ half E w) (hv : v ∈ neg E w) : E.B u v = 0 := by
  have h := E.mul_adj w u v
  rw [mem_half.1 hu, mem_neg.1 hv, map_smul, map_neg, LinearMap.smul_apply, smul_eq_mul] at h
  linear_combination (2 / 3 : k) * h

/-- An eigenvalue of `L_w` other than `1`, `½`, `-1` has no eigenvectors. -/
lemma IsIdem.eigen {u : V} {a : k} (h : E.mul w u = a • u) (h1 : a ≠ 1) (h2 : 2 * a ≠ 1)
    (h3 : a ≠ -1) : u = 0 := by
  have h0 : E.B w u = 0 := by
    have h4 := E.mul_adj w w u
    rw [hw.2, h, map_smul, smul_eq_mul] at h4
    exact (mul_eq_zero.1 (show (a - 1) * E.B w u = 0 by linear_combination -h4)).resolve_left
      (sub_ne_zero.2 h1)
  have h5 := hw.quad h0
  rw [h, map_smul, h] at h5
  have h6 : ((2 * a - 1) * (a + 1)) • u = 0 := by linear_combination (norm := module) h5
  refine (smul_eq_zero.1 h6).resolve_left (mul_ne_zero (sub_ne_zero.2 h2) ?_)
  intro h7; exact h3 (by linear_combination h7)

/-- The Peirce decomposition `V = kw ⊕ V_½(w) ⊕ V_{-1}(w)`: every vector is a sum. -/
lemma IsIdem.decomp (x : V) : ∃ u ∈ half E w, ∃ v ∈ neg E w,
    x = (E.B w x / 6) • w + u + v := by
  let h := x - (E.B w x / 6) • w
  have hh : E.B w h = 0 := by
    simp only [h, map_sub, map_smul, smul_eq_mul, hw.form]; ring
  have hq := hw.quad hh
  refine ⟨(2 / 3 : k) • (E.mul w h + h), ?_, (1 / 3 : k) • (h - (2 : k) • E.mul w h), ?_, ?_⟩
  · rw [mem_half, map_smul, map_add]
    linear_combination (norm := module) (1 / 3 : k) • hq
  · rw [mem_neg, map_smul, map_sub, map_smul]
    linear_combination (norm := module) (-(1 / 3) : k) • hq
  · have : x = (E.B w x / 6) • w + h := by simp only [h]; abel
    conv_lhs => rw [this]
    module

/-! ### Products of eigenvectors -/

omit hw in
/-- `w⋆(x⋆y) + (λ+μ) x⋆y = ⅙ B(x,y) w` for eigenvectors orthogonal to `w`. -/
lemma eigen_mul {x y : V} {a b : k} (hx : E.mul w x = a • x) (hy : E.mul w y = b • y)
    (hx' : E.B w x = 0) (hy' : E.B w y = 0) :
    E.mul w (E.mul x y) + (a + b) • E.mul x y = (6⁻¹ * E.B x y) • w := by
  have h := E.polarized w x y
  rw [E.comm y w, hy, E.comm y (E.mul w x), hx, hx', E.symm y w, hy'] at h
  simp only [map_smul, LinearMap.smul_apply] at h
  linear_combination (norm := module) h

/-- The first formula of (36), `V_{-1}(w)⋆V_{-1}(w) ⊆ kw`: `x⋆y = -⅙ B(x,y) w`. -/
lemma IsIdem.neg_mul_neg {x y : V} (hx : x ∈ neg E w) (hy : y ∈ neg E w) :
    E.mul x y = -((6⁻¹ * E.B x y) • w) := by
  have h := eigen_mul (a := -1) (b := -1) (by rw [mem_neg.1 hx]; module)
    (by rw [mem_neg.1 hy]; module) (hw.form_neg hx) (hw.form_neg hy)
  rw [← sub_eq_zero]
  refine hw.eigen (a := 2) ?_ (by norm_num) (by norm_num) (by norm_num)
  rw [map_sub, map_neg, map_smul, hw.2]
  linear_combination (norm := module) h

/-- `V_½(w)⋆V_{-1}(w) ⊆ V_½(w)`. -/
lemma IsIdem.half_mul_neg {x y : V} (hx : x ∈ half E w) (hy : y ∈ neg E w) :
    E.mul x y ∈ half E w := by
  have h := eigen_mul (a := 2⁻¹) (b := -1) (mem_half.1 hx) (by rw [mem_neg.1 hy]; module)
    (hw.form_half hx) (hw.form_neg hy)
  rw [form_half_neg hx hy] at h
  rw [mem_half]
  linear_combination (norm := module) h

/-- `V_½(w)⋆V_½(w) ⊆ kw ⊕ V_{-1}(w)`. -/
lemma IsIdem.half_mul_half {x y : V} (hx : x ∈ half E w) (hy : y ∈ half E w) :
    E.mul x y - (12⁻¹ * E.B x y) • w ∈ neg E w := by
  have h := eigen_mul (a := 2⁻¹) (b := 2⁻¹) (mem_half.1 hx) (mem_half.1 hy)
    (hw.form_half hx) (hw.form_half hy)
  rw [mem_neg, map_sub, map_smul, hw.2]
  linear_combination (norm := module) h

/-- For `a` in `V_{-1}(w)` and `v` in `V_½(w)`: `a⋆(a⋆v) = ⅛ B(a,a) v`. -/
lemma IsIdem.neg_sq_mul {a v : V} (ha : a ∈ neg E w) (hv : v ∈ half E w) :
    E.mul a (E.mul a v) = (8⁻¹ * E.B a a) • v := by
  have h := E.linE a v
  rw [hw.neg_mul_neg ha ha, map_neg, map_smul, E.comm v w, mem_half.1 hv, E.symm a v,
    form_half_neg hv ha] at h
  refine smul_right_injective V (two_ne (k := k)) ?_
  linear_combination (norm := module) h

/-- The polarized form of `neg_sq_mul`. -/
lemma IsIdem.neg_anticomm {a b v : V} (ha : a ∈ neg E w) (hb : b ∈ neg E w) (hv : v ∈ half E w) :
    E.mul a (E.mul b v) + E.mul b (E.mul a v) = (4⁻¹ * E.B a b) • v := by
  have h1 := hw.neg_sq_mul ((neg E w).add_mem ha hb) hv
  have h2 := hw.neg_sq_mul ha hv
  have h3 := hw.neg_sq_mul hb hv
  simp only [map_add, LinearMap.add_apply, E.symm b a] at h1
  linear_combination (norm := module) h1 - h2 - h3

end Idem

/-! ### Dimensions -/

section Dim

variable [FiniteDimensional k V] {w : V} (hw : IsIdem E w)

/-- The projection of `V` onto `V_½(w)`. -/
noncomputable def halfProj (E : EiconalAlgebra k V) (w : V) : Module.End k V :=
  (2 / 3 : k) • (E.L w + 1) - (2 / 9 : k) • (E.B w).smulRight w

/-- The projection of `V` onto `V_{-1}(w)`. -/
noncomputable def negProj (E : EiconalAlgebra k V) (w : V) : Module.End k V :=
  (1 / 3 : k) • (1 - (2 : k) • E.L w) + (1 / 18 : k) • (E.B w).smulRight w

include hw

omit [FiniteDimensional k V] in
lemma IsIdem.halfProj_isProj : LinearMap.IsProj (half E w) (halfProj E w) where
  map_mem x := by
    obtain ⟨u, hu, v, hv, hx⟩ := hw.decomp x
    have h : halfProj E w x = u := by
      have h1 : E.mul w x = (E.B w x / 6) • w + (2⁻¹ : k) • u - v := by
        conv_lhs => rw [hx]
        rw [map_add, map_add, map_smul, hw.2, mem_half.1 hu, mem_neg.1 hv]; abel
      simp only [halfProj, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
        Module.End.one_apply, LinearMap.smulRight_apply]
      linear_combination (norm := module) (2 / 3 : k) • h1 + (2 / 3 : k) • hx
    rw [h]; exact hu
  map_id x hx := by
    simp only [halfProj, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
      Module.End.one_apply, LinearMap.smulRight_apply, hw.form_half hx, L, mem_half.1 hx]
    module

omit [FiniteDimensional k V] in
lemma IsIdem.negProj_isProj : LinearMap.IsProj (neg E w) (negProj E w) where
  map_mem x := by
    obtain ⟨u, hu, v, hv, hx⟩ := hw.decomp x
    have h : negProj E w x = v := by
      have h1 : E.mul w x = (E.B w x / 6) • w + (2⁻¹ : k) • u - v := by
        conv_lhs => rw [hx]
        rw [map_add, map_add, map_smul, hw.2, mem_half.1 hu, mem_neg.1 hv]; abel
      simp only [negProj, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
        Module.End.one_apply, LinearMap.smulRight_apply]
      linear_combination (norm := module) (-(2 / 3) : k) • h1 + (1 / 3 : k) • hx
    rw [h]; exact hv
  map_id x hx := by
    simp only [negProj, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
      Module.End.one_apply, LinearMap.smulRight_apply, hw.form_neg hx, L, mem_neg.1 hx]
    module

/-- `dim V_½(w) = ⅔ (n - 2 + Tr L_w)`. -/
theorem IsIdem.finrank_half : (finrank k (half E w) : k) =
    2 / 3 * ((finrank k V : k) - 2 + trace k V (E.L w)) := by
  rw [← hw.halfProj_isProj.trace, halfProj]
  simp only [map_sub, map_smul, map_add, LinearMap.trace_one, LinearMap.trace_smulRight, hw.form,
    smul_eq_mul]
  ring

/-- `dim V_{-1}(w) = ⅓ (n + 1 - 2 Tr L_w)`. -/
theorem IsIdem.finrank_neg : (finrank k (neg E w) : k) =
    1 / 3 * ((finrank k V : k) + 1 - 2 * trace k V (E.L w)) := by
  rw [← hw.negProj_isProj.trace, negProj]
  simp only [map_sub, map_smul, map_add, LinearMap.trace_one, LinearMap.trace_smulRight, hw.form,
    smul_eq_mul]
  ring

variable (hB : E.B.Nondegenerate)

include hB in
omit hw [CharZero k] in
lemma trace_eq_zero_of_rho (h0 : E.rho hB = 0) (x : V) : trace k V (E.L x) = 0 :=
  (rho_eq_zero_iff hB).1 h0 x

include hB in
/-- If `ρ = 0` then `3 dim V_½(w) = 2(n-2)`. -/
theorem IsIdem.finrank_half_rho (h0 : E.rho hB = 0) :
    3 * finrank k (half E w) + 4 = 2 * finrank k V := by
  have h := hw.finrank_half
  rw [trace_eq_zero_of_rho hB h0] at h
  have h1 : ((3 * finrank k (half E w) + 4 : ℕ) : k) = ((2 * finrank k V : ℕ) : k) := by
    push_cast; rw [h]; ring
  exact Nat.cast_injective h1

include hB in
/-- If `ρ = 0` then `3 dim V_{-1}(w) = n + 1`. -/
theorem IsIdem.finrank_neg_rho (h0 : E.rho hB = 0) :
    3 * finrank k (neg E w) = finrank k V + 1 := by
  have h := hw.finrank_neg
  rw [trace_eq_zero_of_rho hB h0] at h
  have h1 : ((3 * finrank k (neg E w) : ℕ) : k) = ((finrank k V + 1 : ℕ) : k) := by
    push_cast; rw [h]; ring
  exact Nat.cast_injective h1

include hB in
omit [FiniteDimensional k V] in
/-- The form is nondegenerate on `V_{-1}(w)`. -/
lemma IsIdem.neg_nondeg {x : V} (hx : x ∈ neg E w) (h : ∀ y ∈ neg E w, E.B x y = 0) : x = 0 := by
  refine eq_zero hB fun y => ?_
  obtain ⟨u, hu, v, hv, hy⟩ := hw.decomp y
  rw [hy, map_add, map_add, map_smul, h v hv, E.symm x w, hw.form_neg hx, E.symm x u,
    form_half_neg hu hx]
  simp

include hB in
omit [FiniteDimensional k V] in
/-- The form is nondegenerate on `V_½(w)`. -/
lemma IsIdem.half_nondeg {x : V} (hx : x ∈ half E w) (h : ∀ y ∈ half E w, E.B x y = 0) :
    x = 0 := by
  refine eq_zero hB fun y => ?_
  obtain ⟨u, hu, v, hv, hy⟩ := hw.decomp y
  rw [hy, map_add, map_add, map_smul, h u hu, E.symm x w, hw.form_half hx, form_half_neg hx hv]
  simp

end Dim

omit [CharZero k] in
/-- If `B` is not zero on a subspace, the subspace has a vector with `B(y,y) ≠ 0`. -/
lemma exists_nonisotropic [CharZero k] (S : Submodule k V) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (h : E.B x y ≠ 0) : ∃ z ∈ S, E.B z z ≠ 0 := by
  by_contra hc
  push Not at hc
  have h1 := hc _ (S.add_mem hx hy)
  simp only [map_add, LinearMap.add_apply, hc x hx, hc y hy, E.symm y x] at h1
  exact h (by linear_combination (1 / 2 : k) * h1)

/-- A subspace on which `B` is nondegenerate. -/
def Good (E : EiconalAlgebra k V) (S : Submodule k V) : Prop :=
  ∀ x ∈ S, (∀ y ∈ S, E.B x y = 0) → x = 0

lemma Good.exists_ne [FiniteDimensional k V] {S : Submodule k V} (hS : Good E S)
    (hd : 0 < finrank k S) :
    ∃ z ∈ S, E.B z z ≠ 0 := by
  obtain ⟨⟨x, hx⟩, hx0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).1 hd
  have : ∃ y ∈ S, E.B x y ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (Subtype.ext (hS x hx h))
  obtain ⟨y, hy, hxy⟩ := this
  exact exists_nonisotropic S hx hy hxy

omit [CharZero k] in
/-- The orthogonal complement in `S` of a vector with `B(z,z) ≠ 0`. -/
lemma Good.inf_ker {S : Submodule k V} (hS : Good E S) {z : V} (hz : z ∈ S)
    (h : E.B z z ≠ 0) :
    Good E (S ⊓ LinearMap.ker (E.B z)) := by
  intro x hx hxy
  refine hS x hx.1 fun y hy => ?_
  have h1 : y - (E.B z y / E.B z z) • z ∈ S ⊓ LinearMap.ker (E.B z) := by
    refine ⟨S.sub_mem hy (S.smul_mem _ hz), ?_⟩
    change E.B z _ = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h, sub_self]
  have h2 := hxy _ h1
  rw [map_sub, map_smul, E.symm x z, LinearMap.mem_ker.1 hx.2, smul_zero, sub_zero] at h2
  exact h2

omit [CharZero k] in
lemma finrank_inf_ker [FiniteDimensional k V] (S : Submodule k V) (z : V) :
    finrank k S ≤ finrank k (S ⊓ LinearMap.ker (E.B z) : Submodule k V) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq S (LinearMap.ker (E.B z))
  have h2 := LinearMap.finrank_range_add_finrank_ker (E.B z)
  have h3 := (LinearMap.range (E.B z)).finrank_le
  rw [Module.finrank_self] at h3
  have h4 := (S ⊔ LinearMap.ker (E.B z)).finrank_le
  omega

/-! ### Existence of idempotent vectors -/

/-- Over an algebraically closed field a nonzero nondegenerate eiconal algebra has an idempotent
vector. It is found in the span of `z` and `z⋆z`, for `z` with `B(z,z) ≠ 0`. -/
theorem exists_isIdem [IsAlgClosed k] {z : V} (hz : E.B z z ≠ 0) : ∃ w, IsIdem E w := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hzq := E.eiconal z
  have hqq := E.sq_mul_sq z
  by_cases hq : ∃ c : k, E.mul z z = c • z
  · obtain ⟨c, hc⟩ := hq
    have hc2 : c ^ 2 = 6⁻¹ * E.B z z := by
      rw [hc, map_smul, hc, smul_smul] at hzq
      linear_combination smul_left_injective k hz0 hzq
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hz (by simpa using hc2.symm)
    refine ⟨c⁻¹ • z, smul_ne_zero (inv_ne_zero hc0) hz0, ?_⟩
    simp only [map_smul, LinearMap.smul_apply, hc, smul_smul]
    rw [inv_mul_cancel₀ hc0, mul_one]
  · push Not at hq
    have hind : ∀ a b : k, b ≠ 0 → a • z + b • E.mul z z ≠ 0 := by
      intro a b hb h
      refine hq (-(b⁻¹ * a)) ?_
      have := congrArg (b⁻¹ • ·) h
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hb, one_smul, smul_zero] at this
      linear_combination (norm := module) this
    -- the equations for `w = αz + βq`
    have hw : ∀ a b : k, E.mul (a • z + b • E.mul z z) (a • z + b • E.mul z z) =
        (a * b * E.B z z / 3 + b ^ 2 * E.C z) • z + (a ^ 2 - b ^ 2 * E.B z z / 6) • E.mul z z := by
      intro a b
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hzq, hqq,
        E.comm (E.mul z z) z]
      module
    let s := E.B z z
    -- the cubic for `β`
    let P : Polynomial k := Polynomial.C (s ^ 3 / 54 - E.C z ^ 2) * Polynomial.X ^ 3 +
      Polynomial.C (-(s / 2)) * Polynomial.X + Polynomial.C 1
    have hP : P.degree ≠ 0 := by
      intro h
      have h1 : P.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; decide)
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h1
      norm_num at h1
      exact hz h1
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root P hP
    have hb1 : (s ^ 3 / 54 - E.C z ^ 2) * b ^ 3 - s / 2 * b + 1 = 0 := by
      have : P.eval b = 0 := hb
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] at this
      linear_combination this
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb1
    suffices h : ∃ a : k, a * b * s / 3 + b ^ 2 * E.C z = a ∧ a ^ 2 - b ^ 2 * s / 6 = b by
      obtain ⟨a, h1, h2⟩ := h
      refine ⟨a • z + b • E.mul z z, hind a b hb0, ?_⟩
      rw [hw, show a * b * E.B z z / 3 + b ^ 2 * E.C z = a from h1,
        show a ^ 2 - b ^ 2 * E.B z z / 6 = b from h2]
    by_cases h : 1 - b * s / 3 = 0
    · have hC : E.C z = 0 := by
        have h1 : b ^ 3 * E.C z ^ 2 = 0 := by
          linear_combination -hb1 + (1 + b * s / 6) * (1 - b * s / 3) * h
        simpa [hb0] using h1
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (b + b ^ 2 * s / 6) (n := 2) (by norm_num)
      exact ⟨a, by rw [hC]; linear_combination -a * h, by rw [ha]; ring⟩
    · obtain ⟨a, ha⟩ : ∃ a, a * (1 - b * s / 3) = b ^ 2 * E.C z :=
        ⟨_, div_mul_cancel₀ _ h⟩
      refine ⟨a, by linear_combination -ha, ?_⟩
      have h1 : (1 - b * s / 3) ^ 2 * (a ^ 2 - b ^ 2 * s / 6 - b) = 0 := by
        linear_combination (a * (1 - b * s / 3) + b ^ 2 * E.C z) * ha - b * hb1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 h))

/-! ### Frames -/

/-- A frame: three idempotent vectors with sum zero. The elements `⅓(e + a)`, `⅓(e + b)`,
`⅓(e + c)` of `J` are then orthogonal idempotents with sum `e`. -/
structure Frame (E : EiconalAlgebra k V) where
  /-- the first vector -/
  a : V
  /-- the second vector -/
  b : V
  /-- the third vector -/
  c : V
  ha : IsIdem E a
  hb : IsIdem E b
  hc : IsIdem E c
  sum : a + b + c = 0

namespace Frame

variable (f : Frame E)

/-- The frame `(b, c, a)`. -/
def rot : Frame E := ⟨f.b, f.c, f.a, f.hb, f.hc, f.ha, by rw [← f.sum]; abel⟩

/-- The frame `(b, a, c)`. -/
def swap : Frame E := ⟨f.b, f.a, f.c, f.hb, f.ha, f.hc, by rw [← f.sum]; abel⟩

omit [CharZero k] in
lemma c_eq : f.c = -f.a - f.b := by linear_combination (norm := module) f.sum

lemma mul_ab : E.mul f.a f.b = f.c := by
  have h := f.hc.2
  rw [f.c_eq] at h ⊢
  simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, f.ha.2, f.hb.2,
    E.comm f.b f.a] at h
  refine smul_right_injective V (two_ne (k := k)) ?_
  linear_combination (norm := module) h

lemma form_ab : E.B f.a f.b = -3 := by
  have h := f.hc.form
  rw [f.c_eq] at h
  simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, f.ha.form, f.hb.form,
    E.symm f.b f.a] at h
  linear_combination (1 / 2 : k) * h

/-- The component `V₁₂ = {v : a⋆v = ½v, b⋆v = ½v}` of a frame. The components `V₂₃` and `V₃₁` are
`f.rot.U` and `f.rot.rot.U`. In Lemma 10.11, for `(w₁, w₂, w₃) = (a, b, c)`, they are `V₃`, `V₁` and
`V₂`. -/
def U : Submodule k V := half E f.a ⊓ half E f.b

omit [CharZero k] in
lemma mem_U {v : V} : v ∈ f.U ↔ E.mul f.a v = (2⁻¹ : k) • v ∧ E.mul f.b v = (2⁻¹ : k) • v := by
  rw [U, Submodule.mem_inf, mem_half, mem_half]

omit [CharZero k] in
lemma U_swap : f.swap.U = f.U := inf_comm _ _

/-- `c⋆v = -v` on `V₁₂`. -/
lemma U_le_neg : f.U ≤ neg E f.c := by
  intro v hv
  rw [mem_U] at hv
  rw [mem_neg, f.c_eq]
  simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, hv.1, hv.2]
  module

/-- `V₁₂⋆V₂₃ ⊆ V₃₁`. -/
lemma mul_mem {x y : V} (hx : x ∈ f.U) (hy : y ∈ f.rot.U) : E.mul x y ∈ f.rot.rot.U := by
  have hy1 : y ∈ half E f.c := hy.2
  have hy2 : y ∈ neg E f.a := f.rot.U_le_neg hy
  refine ⟨?_, ?_⟩
  · change E.mul x y ∈ half E f.c
    rw [E.comm]; exact f.hc.half_mul_neg hy1 (f.U_le_neg hx)
  · exact f.ha.half_mul_neg hx.1 hy2

/-- `V₁₂⋆V₃₁ ⊆ V₂₃`. -/
lemma mul_mem' {x y : V} (hx : x ∈ f.U) (hy : y ∈ f.rot.rot.U) : E.mul x y ∈ f.rot.U := by
  have hy1 : y ∈ half E f.c := hy.1
  have hy2 : y ∈ neg E f.b := f.rot.rot.U_le_neg hy
  refine ⟨?_, ?_⟩
  · exact f.hb.half_mul_neg hx.2 hy2
  · change E.mul x y ∈ half E f.c
    rw [E.comm]; exact f.hc.half_mul_neg hy1 (f.U_le_neg hx)

/-- `V_½(a) = V₁₂ ⊕ V₃₁`. -/
lemma half_eq : half E f.a = f.U ⊔ f.rot.rot.U := by
  refine le_antisymm (fun v hv => ?_) (sup_le inf_le_left inf_le_right)
  have hv' := mem_half.1 hv
  have h0 : E.B f.b v = 0 := by
    have h1 := E.mul_adj f.a f.b v
    have h2 := E.mul_adj f.a f.a v
    rw [f.mul_ab, hv', map_smul, smul_eq_mul, f.c_eq] at h1
    rw [f.ha.2, hv', map_smul, smul_eq_mul] at h2
    simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply] at h1
    linear_combination (-(2 / 3) : k) * h1 - (4 / 3 : k) * h2
  have hq := f.hb.quad h0
  have hp := E.polarized f.a f.b v
  rw [E.comm v f.a, hv', E.comm v (E.mul f.a f.b), f.mul_ab, f.form_ab, h0, E.symm v f.a,
    f.ha.form_half hv, f.c_eq, map_smul] at hp
  simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, hv'] at hp
  refine Submodule.mem_sup.2 ⟨(2 / 3 : k) • (E.mul f.b v + v), f.mem_U.2 ⟨?_, ?_⟩,
    (1 / 3 : k) • (v - (2 : k) • E.mul f.b v), f.rot.rot.mem_U.2 ⟨?_, ?_⟩, by module⟩
  · rw [map_smul, map_add, hv']
    linear_combination (norm := module) (2 / 3 : k) • hp
  · rw [map_smul, map_add]
    linear_combination (norm := module) (1 / 3 : k) • hq
  · change E.mul f.c _ = _
    rw [f.c_eq]
    simp only [map_sub, map_neg, map_smul, LinearMap.sub_apply, LinearMap.neg_apply, hv']
    linear_combination (norm := module) (2 / 3 : k) • hp + (1 / 3 : k) • hq
  · change E.mul f.a _ = _
    rw [map_smul, map_sub, map_smul, hv']
    linear_combination (norm := module) (-(2 / 3) : k) • hp

/-- `V_{-1}(a) = k(b - c) ⊕ V₂₃`. -/
lemma neg_decomp {v : V} (hv : v ∈ neg E f.a) :
    ∃ y ∈ f.rot.U, v = (E.B f.b v / 9) • (f.b - f.c) + y := by
  have hac : E.mul f.a f.c = f.b := by rw [E.comm]; exact f.rot.rot.mul_ab
  have hbc : E.B f.b f.c = -3 := f.rot.form_ab
  let y := v - (E.B f.b v / 9) • (f.b - f.c)
  have hy1 : E.mul f.a y = -y := by
    simp only [y, map_sub, map_smul, mem_neg.1 hv, f.mul_ab, hac]; module
  have hy2 : E.B f.b y = 0 := by
    simp only [y, map_sub, map_smul, f.hb.form, hbc, smul_eq_mul]; ring
  have hy3 : E.B y f.a = 0 := by rw [E.symm]; exact f.ha.form_neg (mem_neg.2 hy1)
  have hp := E.polarized f.a f.b y
  rw [E.comm y f.a, hy1, E.comm y (E.mul f.a f.b), f.mul_ab, f.form_ab, hy2, hy3, f.c_eq,
    map_neg] at hp
  simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, hy1] at hp
  have h0 : E.mul f.b y - (2⁻¹ : k) • y = 0 := by
    refine f.ha.eigen (a := 2) ?_ (by norm_num) (by norm_num) (by norm_num)
    rw [map_sub, map_smul, hy1]
    linear_combination (norm := module) hp
  have h1 : E.mul f.b y = (2⁻¹ : k) • y := sub_eq_zero.1 h0
  refine ⟨y, f.rot.mem_U.2 ⟨h1, ?_⟩, by simp only [y]; abel⟩
  change E.mul f.c y = _
  rw [f.c_eq]
  simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, hy1, h1]
  module

/-- The decomposition `V = ka ⊕ k(b - c) ⊕ V₁₂ ⊕ V₂₃ ⊕ V₃₁`: every vector is a sum. -/
lemma decomp (x : V) : ∃ s t : k, ∃ u ∈ f.U, ∃ v ∈ f.rot.U, ∃ w ∈ f.rot.rot.U,
    x = s • f.a + t • (f.b - f.c) + u + v + w := by
  obtain ⟨p, hp, q, hq, hx⟩ := f.ha.decomp x
  rw [f.half_eq] at hp
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hp
  obtain ⟨v, hv, hq'⟩ := f.neg_decomp hq
  refine ⟨E.B f.a x / 6, E.B f.b q / 9, u, hu, v, hv, w, hw, ?_⟩
  conv_lhs => rw [hx, hq']
  abel

lemma disjoint_U : Disjoint f.U f.rot.rot.U := by
  rw [Submodule.disjoint_def]
  intro x hx hy
  have h1 := mem_neg.1 (f.U_le_neg hx)
  have h2 : E.mul f.c x = (2⁻¹ : k) • x := mem_half.1 hy.1
  rw [h1] at h2
  have h3 : (3 / 2 : k) • x = 0 := by linear_combination (norm := module) -h2
  exact (smul_eq_zero.1 h3).resolve_left (by norm_num)

lemma finrank_half [FiniteDimensional k V] :
    finrank k (half E f.a) = finrank k f.U + finrank k f.rot.rot.U := by
  rw [f.half_eq, ← Submodule.finrank_sup_add_finrank_inf_eq, f.disjoint_U.eq_bot, finrank_bot,
    add_zero]

/-- Lemma 10.11: if `ρ = 0`, each of `V₁₂`, `V₂₃`, `V₃₁` has dimension `(n-2)/3`. -/
theorem finrank_U [FiniteDimensional k V] (hB : E.B.Nondegenerate) (h0 : E.rho hB = 0) :
    3 * finrank k f.U + 2 = finrank k V := by
  have h1 := f.ha.finrank_half_rho hB h0
  have h2 := f.hb.finrank_half_rho hB h0
  have h3 := f.hc.finrank_half_rho hB h0
  rw [f.finrank_half] at h1
  have e2 : finrank k (half E f.b) = finrank k f.rot.U + finrank k f.U := f.rot.finrank_half
  have e3 : finrank k (half E f.c) = finrank k f.rot.rot.U + finrank k f.rot.U :=
    f.rot.rot.finrank_half
  omega

lemma form_U_rot {x y : V} (hx : x ∈ f.U) (hy : y ∈ f.rot.U) : E.B x y = 0 := by
  rw [E.symm]; exact form_half_neg (w := f.c) hy.2 (f.U_le_neg hx)

lemma form_U_rot' {x y : V} (hx : x ∈ f.U) (hy : y ∈ f.rot.rot.U) : E.B x y = 0 := by
  rw [E.symm]; exact form_half_neg (w := f.c) hy.1 (f.U_le_neg hx)

/-- The form is nondegenerate on `V₁₂`. -/
lemma U_nondeg (hB : E.B.Nondegenerate) {x : V} (hx : x ∈ f.U) (h : ∀ y ∈ f.U, E.B x y = 0) :
    x = 0 := by
  refine f.ha.half_nondeg hB hx.1 fun y hy => ?_
  rw [f.half_eq] at hy
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hy
  rw [map_add, h u hu, f.form_U_rot' hx hw, add_zero]

/-- The composition law: `x⋆(x⋆y) = ⅛ B(x,x) y` for `x` in `V₁₂` and `y` in `V₂₃` or `V₃₁`. -/
lemma comp {x y : V} (hx : x ∈ f.U) (hy : y ∈ half E f.c) :
    E.mul x (E.mul x y) = (8⁻¹ * E.B x x) • y := f.hc.neg_sq_mul (f.U_le_neg hx) hy

/-- The composition law in polarized form. -/
lemma comp' {x x' y : V} (hx : x ∈ f.U) (hx' : x' ∈ f.U) (hy : y ∈ half E f.c) :
    E.mul x (E.mul x' y) + E.mul x' (E.mul x y) = (4⁻¹ * E.B x x') • y :=
  f.hc.neg_anticomm (f.U_le_neg hx) (f.U_le_neg hx') hy

end Frame

/-- An idempotent vector `w` and a vector `y` in `V_{-1}(w)` with `B(y,y) = 9/2` give the frame
`w`, `-½w + y`, `-½w - y`. -/
def frameOf {w y : V} (hw : IsIdem E w) (hy : y ∈ neg E w) (hyy : E.B y y = 9 / 2) : Frame E where
  a := w
  b := -((2⁻¹ : k) • w) + y
  c := -((2⁻¹ : k) • w) - y
  ha := hw
  hb := by
    have h1 := hw.form_neg hy
    refine ⟨fun h => ?_, ?_⟩
    · have := congrArg (E.B w) h
      rw [map_add, map_neg, map_smul, hw.form, h1, map_zero, smul_eq_mul] at this
      norm_num at this
    · simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.smul_apply, hw.2, mem_neg.1 hy, E.comm y w, hw.neg_mul_neg hy hy, hyy]
      module
  hc := by
    have h1 := hw.form_neg hy
    refine ⟨fun h => ?_, ?_⟩
    · have := congrArg (E.B w) h
      rw [map_sub, map_neg, map_smul, hw.form, h1, map_zero, smul_eq_mul] at this
      norm_num at this
    · simp only [map_sub, map_neg, map_smul, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.smul_apply, hw.2, mem_neg.1 hy, E.comm y w, hw.neg_mul_neg hy hy, hyy]
      module
  sum := by module

omit [CharZero k] in
/-- Over an algebraically closed field, every subspace on which `B` is not zero has a vector with
any given nonzero value of `B(y,y)`. -/
lemma exists_form_eq [IsAlgClosed k] {S : Submodule k V} {z : V} (hz : z ∈ S)
    (h : E.B z z ≠ 0) (c : k) : ∃ y ∈ S, E.B y y = c := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (c / E.B z z) (n := 2) (by norm_num)
  refine ⟨t • z, S.smul_mem t hz, ?_⟩
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, ht,
    div_mul_cancel₀ _ h]

section Closed

variable [FiniteDimensional k V] [IsAlgClosed k] (hB : E.B.Nondegenerate) (h0 : E.rho hB = 0)

include hB in
/-- Lemma 10.9, first part: over an algebraically closed field `V` has an idempotent vector, if
`n ≥ 1`. -/
theorem exists_isIdem_of_pos (hn : 0 < finrank k V) : ∃ w, IsIdem E w := by
  obtain ⟨x, hx⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).1 hn
  have : ∃ y, E.B x y ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (hB.1 x h)
  obtain ⟨y, hy⟩ := this
  obtain ⟨z, -, hz⟩ := exists_nonisotropic (⊤ : Submodule k V) (Submodule.mem_top (x := x))
    (Submodule.mem_top (x := y)) hy
  exact exists_isIdem hz

include h0 in
/-- If `ρ = 0`, every idempotent vector is the first vector of a frame, over an algebraically
closed field. -/
theorem IsIdem.exists_frame {w : V} (hw : IsIdem E w) : ∃ f : Frame E, f.a = w := by
  have h1 := hw.finrank_neg_rho hB h0
  have h2 : 0 < finrank k (neg E w) := by omega
  obtain ⟨z, hz, hzz⟩ := Good.exists_ne (fun x hx h => hw.neg_nondeg hB hx h) h2
  obtain ⟨y, hy, hyy⟩ := exists_form_eq hz hzz (9 / 2)
  exact ⟨frameOf hw hy hyy, rfl⟩

include h0 in
/-- Lemma 10.9 (Frames): if `ρ = 0` and `n ≥ 1`, frames exist over an algebraically closed field. -/
theorem exists_frame (hn : 0 < finrank k V) : Nonempty (Frame E) := by
  obtain ⟨w, hw⟩ := exists_isIdem_of_pos hB hn
  obtain ⟨f, -⟩ := hw.exists_frame hB h0
  exact ⟨f⟩

end Closed

end EiconalAlgebra
