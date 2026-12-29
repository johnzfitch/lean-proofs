/-
"Eiconal Algebras in Dimension Twenty-Six", the parts of Sections 11 to 13 that do not rest on
the classification of simple Lie algebras: the normalizations at the end of Theorem 11.2 and in
Theorem 12.1 with Remark 12.1, condition (42) of Remark 11.1, and Corollary 13.2 with the stabilizer
of the norm of `J` in place of the algebra `E₆`. The last sentence of Corollary 11.6 is
`curvature_rank` in `Dichotomy.lean`, and the linear algebra of Corollaries 11.3 to 11.7 is in
`Projectors.lean`. Of the proof of Theorem 12.1 it also has the two steps that need no
classification: the stabilizer of `C` contains no nonzero scalar, and `B₀` is nondegenerate.

Theorems 11.2 and 12.1 obtain the identity `x ⋆₀ (x ⋆₀ x) = r₀ B(x,x) x` from the fact that a
Lie algebra of dimension 52 acting irreducibly on `V` is of type `F₄`. That fact (Lemma 11.1) is
not proved here, so the identity with `r₀ ≠ 0` is a hypothesis below, and the statements are about
what follows from it.
-/
import EiconalAlgebra.Dichotomy
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Projection
import Mathlib.Basic.Real.Basic

namespace EiconalAlgebra

open LinearMap (trace)
open Module (Basis finrank)
open MetricAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {k : Type u} {V : Type v} [Field k] [AddCommGroup V] [Module k V]

/-! ### Rescaling the form and the product -/

/-- `(V, a B, b ⋆)` for scalars `a` and `b`. -/
def MetricAlgebra.rescale (A : MetricAlgebra k V) (a b : k) : MetricAlgebra k V where
  B := a • A.B
  mul := b • A.mul
  symm x y := by simp only [LinearMap.smul_apply, A.symm x y]
  comm x y := by simp only [LinearMap.smul_apply, A.comm x y]
  assoc_form x y z := by
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, A.assoc_form]

namespace MetricAlgebra

variable (A : MetricAlgebra k V) (a b : k)

lemma rescale_B (x y : V) : (A.rescale a b).B x y = a * A.B x y := rfl

lemma rescale_mul (x y : V) : (A.rescale a b).mul x y = b • A.mul x y := rfl

/-- The cubic form of `(a B, b ⋆)` is `a b C`. -/
lemma rescale_C (x : V) : (A.rescale a b).C x = a * b * A.C x := by
  rw [C_def, C_def, rescale_B, rescale_mul, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

variable {A a} in
lemma rescale_nondegenerate (hB : A.B.Nondegenerate) (ha : a ≠ 0) :
    (A.rescale a b).B.Nondegenerate := by
  have key : ∀ x, (∀ y, (A.rescale a b).B x y = 0) → x = 0 := fun x h =>
    hB.1 x fun y => (mul_eq_zero.1 (h y)).resolve_left ha
  exact ⟨key, fun y h => key y fun x => by rw [(A.rescale a b).symm]; exact h x⟩

variable {A a b} in
/-- The kernel of the defect is the same for `(a B, b ⋆)` and `(B, ⋆)`, if `a, b ≠ 0`. -/
lemma rescale_kerDefect (ha : a ≠ 0) (hb : b ≠ 0) :
    (A.rescale a b).kerDefect = A.kerDefect := by
  have hc : ∀ x y z, (A.rescale a b).c x y z = a * b * A.c x y z := fun x y z => by
    rw [c, c, rescale_B, rescale_mul, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  ext X
  rw [mem_kerDefect, mem_kerDefect, mem_so, mem_so]
  refine and_congr ⟨fun h x y => ?_, fun h x y => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩
  · have := h x y
    rw [rescale_B, rescale_B, ← mul_neg] at this
    exact mul_left_cancel₀ ha this
  · rw [rescale_B, rescale_B, h, mul_neg]
  · ext x y z
    have h1 := congrArg (fun T => T x y z) h
    simp only [Dc_apply, hc, LinearMap.zero_apply] at h1 ⊢
    refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero ha hb)
    rw [← h1]; ring
  · ext x y z
    have h1 := congrArg (fun T => T x y z) h
    simp only [Dc_apply, hc, LinearMap.zero_apply] at h1 ⊢
    linear_combination a * b * h1

/-- `(a B, b ⋆)` satisfies (E) if `x ⋆ (x ⋆ x) = r B(x,x) x` and `b² r = a/6`. -/
def rescaleEiconal {r : k} (h : ∀ x, A.mul x (A.mul x x) = (r * A.B x x) • x)
    (hab : b ^ 2 * r = 6⁻¹ * a) : EiconalAlgebra k V :=
  { A.rescale a b with
    eiconal := fun x => by
      change b • A.mul x (b • A.mul x x) = (6⁻¹ * (a * A.B x x)) • x
      rw [map_smul, h, smul_smul, smul_smul]
      congr 1
      linear_combination A.B x x * hab }

end MetricAlgebra

/-- The linear map `ae + x ↦ ae + ν x` between the unitizations of two eiconal algebras on `V`,
for `ν ≠ 0`. -/
def scaleMap (E F : EiconalAlgebra k V) (ν : k) (hν : ν ≠ 0) : E.J ≃ₗ[k] F.J where
  toFun z := ⟨z.re, ν • z.im⟩
  map_add' z w := by ext <;> simp
  map_smul' a z := by
    ext
    · simp
    · simp [smul_comm a ν]
  invFun z := ⟨z.re, ν⁻¹ • z.im⟩
  left_inv z := by ext <;> simp [smul_smul, inv_mul_cancel₀ hν]
  right_inv z := by ext <;> simp [smul_smul, mul_inv_cancel₀ hν]

lemma scaleMap_apply (E F : EiconalAlgebra k V) (ν : k) (hν : ν ≠ 0) (z : E.J) :
    scaleMap E F ν hν z = ⟨z.re, ν • z.im⟩ := rfl

/-- `ae + x ↦ ae + ν x` is an isomorphism `J(B, ⋆) → J(B', ⋆')` if `ν² B' = B` and
`ν ⋆' = ⋆`. -/
def scaleEquiv (E F : EiconalAlgebra k V) (ν : k) (hν : ν ≠ 0)
    (h1 : ∀ x y, ν ^ 2 * F.B x y = E.B x y) (h2 : ∀ x y, ν • F.mul x y = E.mul x y) :
    JordanEquiv k E.J F.J :=
  { scaleMap E F ν hν with
    map_mul' := fun z w => by
      change (⟨(z * w).re, ν • (z * w).im⟩ : F.J) = ⟨z.re, ν • z.im⟩ * ⟨w.re, ν • w.im⟩
      ext
      · simp only [J.mul_re, map_smul, LinearMap.smul_apply, smul_eq_mul, ← h1]; ring
      · simp only [J.mul_im, map_smul, LinearMap.smul_apply, ← h2]; module }

/-- The step "acts irreducibly, hence Albert" in the proofs of Theorems 11.2 and 12.1: if
`dim V = 26` and no proper nonzero subspace of `V` is invariant under `ker D_c = Der(J)`, then `J`
is an Albert algebra. -/
theorem isAlbert_of_irreducible [CharZero k] [FiniteDimensional k V] {E : EiconalAlgebra k V}
    (hB : E.B.Nondegenerate) (hn : finrank k V = 26)
    (h : ∀ U : Submodule k V, (∀ A ∈ E.kerDefect, ∀ u ∈ U, A u ∈ U) → U = ⊥ ∨ U = ⊤) :
    IsAlbert k E.J := by
  rw [isAlbert_iff_rho hB hn]
  by_contra hr
  rcases h (k ∙ E.rho hB) fun A hA u hu => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [map_smul, kerDefect_rho _ hB hA, smul_zero]
    exact Submodule.zero_mem _ with h | h
  · exact hr (Submodule.span_singleton_eq_bot.1 h)
  · have h1 := finrank_span_singleton (K := k) hr
    rw [h, finrank_top] at h1
    omega

/-! ### Theorem 11.2, the normalization -/

section Normalize

variable [CharZero k] (A : MetricAlgebra k V) {r₀ : k}
  (h : ∀ x, A.mul x (A.mul x x) = (r₀ * A.B x x) • x)

/-- Theorem 11.2 (The 52-plane constructor), last clause: if `x ⋆₀ (x ⋆₀ x) = r₀ B(x,x) x` and
`t² r₀ = 1/6` then `(V, B, t ⋆₀)` is an eiconal algebra. In the paper `r₀ ≠ 0` and the identity come
from the action of `F₄`; here they are hypotheses. -/
def fiftyTwo {t : k} (ht : t ^ 2 * r₀ = 1 / 6) : EiconalAlgebra k V :=
  A.rescaleEiconal 1 t h (by rw [ht]; ring)

/-- The form, the product `⋆ = t ⋆₀` and the cubic `C = t C₀` of `fiftyTwo`. -/
theorem fiftyTwo_spec {t : k} (ht : t ^ 2 * r₀ = 1 / 6) :
    (∀ x y, (fiftyTwo A h ht).B x y = A.B x y) ∧
      (∀ x y, (fiftyTwo A h ht).mul x y = t • A.mul x y) ∧
      ∀ x, (fiftyTwo A h ht).C x = t * A.C x :=
  ⟨fun x y => one_mul _, fun _ _ => rfl, fun x => (A.rescale_C 1 t x).trans (by rw [one_mul])⟩

omit [CharZero k] in
/-- Over an algebraically closed field a scalar `t` with `t² r₀ = 1/6` exists if `r₀ ≠ 0`, and
the only other choice is `-t`. -/
theorem fiftyTwo_choices [IsAlgClosed k] (hr : r₀ ≠ 0) : ∃ t : k, t ^ 2 * r₀ = 1 / 6 ∧
    ∀ t', t' ^ 2 * r₀ = 1 / 6 → t' = t ∨ t' = -t := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 6 / r₀) (n := 2) (by norm_num)
  have ht' : t ^ 2 * r₀ = 1 / 6 := by rw [ht, div_mul_cancel₀ _ hr]
  refine ⟨t, ht', fun t' h' => sq_eq_sq_iff_eq_or_eq_neg.1 ?_⟩
  exact mul_right_cancel₀ hr (h'.trans ht'.symm)

/-- Theorem 11.2, last sentence: the two choices of `t` give isomorphic algebras through
`ae + x ↦ ae - x`. -/
theorem fiftyTwo_neg {t : k} (ht : t ^ 2 * r₀ = 1 / 6) (ht' : (-t) ^ 2 * r₀ = 1 / 6) :
    ∃ φ : JordanEquiv k (fiftyTwo A h ht).J (fiftyTwo A h ht').J,
      ∀ z, φ.toLinearEquiv z = ⟨z.re, -z.im⟩ :=
  ⟨scaleEquiv _ _ (-1) (neg_ne_zero.2 one_ne_zero)
      (fun x y => by rw [(fiftyTwo_spec A h ht).1, (fiftyTwo_spec A h ht').1]; ring)
      (fun x y => by rw [(fiftyTwo_spec A h ht).2.1, (fiftyTwo_spec A h ht').2.1]; module),
    fun z => by
      change (⟨z.re, (-1 : k) • z.im⟩ : (fiftyTwo A h ht').J) = _
      rw [neg_one_smul]⟩

/-- Theorem 11.2, the conclusion that `ke ⊕ V` is Albert: if `dim V = 26`, `B` is nondegenerate and
the Lie algebra `ker D_c` of all elements of `so(V, B)` that preserve `C₀` acts irreducibly on `V`,
then the unitization of `(V, B, t ⋆₀)` is an Albert algebra. (If a subalgebra `𝔥` of it acts
irreducibly, so does `ker D_c`.) -/
theorem fiftyTwo_isAlbert [FiniteDimensional k V] {t : k} (ht : t ^ 2 * r₀ = 1 / 6)
    (hB : A.B.Nondegenerate) (hn : finrank k V = 26)
    (hirr : ∀ U : Submodule k V, (∀ X ∈ A.kerDefect, ∀ u ∈ U, X u ∈ U) → U = ⊥ ∨ U = ⊤) :
    (fiftyTwo A h ht).B.Nondegenerate ∧ IsAlbert k (fiftyTwo A h ht).J := by
  have ht0 : t ≠ 0 := fun h0 => by
    rw [h0] at ht
    have h6 := six_ne (k := k)
    field_simp at ht
    simp at ht
  have h1 : (fiftyTwo A h ht).B.Nondegenerate := rescale_nondegenerate t hB one_ne_zero
  refine ⟨h1, isAlbert_of_irreducible h1 hn fun U hU => hirr U fun X hX => hU X ?_⟩
  change X ∈ (A.rescale 1 t).kerDefect
  rwa [rescale_kerDefect one_ne_zero ht0]

end Normalize

/-! ### Theorem 12.1, the cube root -/

section CubeRoot

variable [CharZero k] (A : MetricAlgebra k V) {r₀ : k}
  (h : ∀ x, A.mul x (A.mul x x) = (r₀ * A.B x x) • x)

/-- Theorem 12.1 (Bare cubic on a 26-space), the step "normalize": if
`x ⋆₀ (x ⋆₀ x) = r₀ B₀(x,x) x`, `r₀ ≠ 0` and `λ³ = 6 r₀`, then `(V, λ B₀, λ⁻¹ ⋆₀)` is an eiconal
algebra. In the paper `r₀ ≠ 0` and the identity come from the action of `F₄`; here they are
hypotheses. -/
def bareCubic (hr : r₀ ≠ 0) {l : k} (hl : l ^ 3 = 6 * r₀) : EiconalAlgebra k V :=
  A.rescaleEiconal l l⁻¹ h (by
    have h6 := six_ne (k := k)
    have h0 : l ≠ 0 := fun h0 => by
      rw [h0, zero_pow three_ne_zero] at hl
      exact mul_ne_zero h6 hr hl.symm
    field_simp
    linear_combination -hl)

/-- The form and the product of `bareCubic`; the cubic form `C` is unchanged, and the norm of the
unitization is `N(ae + x) = a³ - (a/2) B(x,x) + C(x)`, equation (44). -/
theorem bareCubic_spec (hr : r₀ ≠ 0) {l : k} (hl : l ^ 3 = 6 * r₀) :
    (∀ x y, (bareCubic A h hr hl).B x y = l * A.B x y) ∧
      (∀ x y, (bareCubic A h hr hl).mul x y = l⁻¹ • A.mul x y) ∧
      (∀ x, (bareCubic A h hr hl).C x = A.C x) ∧
      ∀ z : (bareCubic A h hr hl).J, (bareCubic A h hr hl).norm z =
        z.re ^ 3 - z.re / 2 * (l * A.B z.im z.im) + A.C z.im := by
  have h0 : l ≠ 0 := fun h0 => by
    rw [h0, zero_pow three_ne_zero] at hl
    exact mul_ne_zero six_ne hr hl.symm
  have hC : ∀ x, (bareCubic A h hr hl).C x = A.C x := fun x =>
    (A.rescale_C l l⁻¹ x).trans (by rw [mul_inv_cancel₀ h0, one_mul])
  refine ⟨fun x y => rfl, fun _ _ => rfl, hC, fun z => ?_⟩
  rw [EiconalAlgebra.norm, hC]
  rfl

omit [CharZero k] in
/-- Over an algebraically closed field a cube root `λ` of `6 r₀` exists. -/
theorem bareCubic_root [IsAlgClosed k] (r₀ : k) : ∃ l : k, l ^ 3 = 6 * r₀ :=
  IsAlgClosed.exists_pow_nat_eq _ (by norm_num)

/-- Theorem 12.1, the step "independence of the cube root": if `λ'` is another solution of
`λ³ = 6 r₀` and `μ = λ'/λ`, then `μ³ = 1` and `ae + x ↦ ae + μ x` is an isomorphism from the
algebra of `λ` to the algebra of `λ'`. -/
theorem bareCubic_independent (hr : r₀ ≠ 0) {l l' : k} (hl : l ^ 3 = 6 * r₀)
    (hl' : l' ^ 3 = 6 * r₀) : (l' / l) ^ 3 = 1 ∧
      ∃ φ : JordanEquiv k (bareCubic A h hr hl).J (bareCubic A h hr hl').J,
        ∀ z, φ.toLinearEquiv z = ⟨z.re, (l' / l) • z.im⟩ := by
  have h6 := mul_ne_zero (six_ne (k := k)) hr
  have h0 : l ≠ 0 := fun h0 => by
    rw [h0, zero_pow three_ne_zero] at hl; exact h6 hl.symm
  have h0' : l' ≠ 0 := fun h0 => by
    rw [h0, zero_pow three_ne_zero] at hl'; exact h6 hl'.symm
  have h1 : (l' / l) ^ 3 = 1 := by rw [div_pow, hl, hl', div_self h6]
  have h2 : l' ^ 3 = l ^ 3 := hl'.trans hl.symm
  refine ⟨h1, scaleEquiv _ _ (l' / l) (div_ne_zero h0' h0) (fun x y => ?_) (fun x y => ?_),
    fun z => rfl⟩
  · rw [(bareCubic_spec A h hr hl).1, (bareCubic_spec A h hr hl').1]
    field_simp
    linear_combination A.B x y * h2
  · rw [(bareCubic_spec A h hr hl).2.1, (bareCubic_spec A h hr hl').2.1, smul_smul]
    congr 1
    field_simp

omit [CharZero k] in
/-- Theorem 12.1, the step "the invariant quadratic": a nonzero symmetric form that is invariant
under a set `𝔥` of operators without proper nonzero invariant subspaces is nondegenerate, because
its radical is invariant. -/
theorem nondegenerate_of_irreducible {B : LinearMap.BilinForm k V} (hs : ∀ x y, B x y = B y x)
    (h0 : B ≠ 0) (𝔥 : Set (Module.End k V)) (hinv : ∀ X ∈ 𝔥, ∀ x y, B (X x) y + B x (X y) = 0)
    (hirr : ∀ U : Submodule k V, (∀ X ∈ 𝔥, ∀ u ∈ U, X u ∈ U) → U = ⊥ ∨ U = ⊤) :
    B.Nondegenerate := by
  have hr : LinearMap.ker B = ⊥ := by
    refine (hirr (LinearMap.ker B) fun X hX u hu => ?_).resolve_right fun h =>
      h0 (LinearMap.ker_eq_top.1 h)
    refine LinearMap.mem_ker.2 (LinearMap.ext fun y => ?_)
    have h1 := hinv X hX u y
    rw [LinearMap.mem_ker.1 hu, LinearMap.zero_apply, add_zero] at h1
    exact h1
  have key : ∀ x, (∀ y, B x y = 0) → x = 0 := fun x hx =>
    (LinearMap.ker_eq_bot'.1 hr) x (LinearMap.ext hx)
  exact ⟨key, fun y hy => key y fun x => by rw [hs]; exact hy x⟩

/-- Theorem 12.1, the first step: the stabilizer of a nonzero cubic form contains no nonzero scalar.
A scalar `a` acts on the cubic tensor by `3 a`. -/
theorem smul_one_mem_ker_Dc_iff (hC : A.cTri ≠ 0) (a : k) :
    a • (1 : Module.End k V) ∈ LinearMap.ker A.Dc ↔ a = 0 := by
  have h1 : A.Dc (a • (1 : Module.End k V)) = (3 * a) • A.cTri := by
    ext x y z
    rw [Dc_apply]
    change A.B (A.mul (a • x) y) z + A.B (A.mul x (a • y)) z + A.B (A.mul x y) (a • z) =
      3 * a * A.B (A.mul x y) z
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [LinearMap.mem_ker, h1, smul_eq_zero, or_iff_left hC, mul_eq_zero,
    or_iff_right (by norm_num : (3 : k) ≠ 0)]

/-- Theorem 12.1, the conclusion that `J_C` is Albert: let `dim V = 26`, let `B₀` be nonzero, and
let the stabilizer `𝔥_C = {X ∈ 𝔤𝔩(V) : X · C = 0}`, which is the kernel of `D_c` on `𝔤𝔩(V)`,
preserve `B₀` and act irreducibly on `V`. Then `B = λ B₀` is nondegenerate and the unitization of
`(V, λ B₀, λ⁻¹ ⋆₀)` is an Albert algebra. -/
theorem bareCubic_isAlbert [FiniteDimensional k V] (hr : r₀ ≠ 0) {l : k} (hl : l ^ 3 = 6 * r₀)
    (hB0 : A.B ≠ 0) (hn : finrank k V = 26)
    (hinv : ∀ X ∈ LinearMap.ker A.Dc, ∀ x y, A.B (X x) y + A.B x (X y) = 0)
    (hirr : ∀ U : Submodule k V,
      (∀ X ∈ LinearMap.ker A.Dc, ∀ u ∈ U, X u ∈ U) → U = ⊥ ∨ U = ⊤) :
    (bareCubic A h hr hl).B.Nondegenerate ∧ IsAlbert k (bareCubic A h hr hl).J := by
  have hB : A.B.Nondegenerate := nondegenerate_of_irreducible A.symm hB0 _ hinv hirr
  have h0 : l ≠ 0 := fun h0 => by
    rw [h0, zero_pow three_ne_zero] at hl; exact mul_ne_zero (six_ne (k := k)) hr hl.symm
  have h1 : (bareCubic A h hr hl).B.Nondegenerate := rescale_nondegenerate _ hB h0
  refine ⟨h1, isAlbert_of_irreducible h1 hn fun U hU => hirr U fun X hX => hU X ?_⟩
  change X ∈ (A.rescale l l⁻¹).kerDefect
  rw [rescale_kerDefect h0 (inv_ne_zero h0), mem_kerDefect, mem_so]
  exact ⟨fun x y => eq_neg_of_add_eq_zero_left (hinv X hX x y), hX⟩

end CubeRoot

/-! ### Remark 12.1 -/

section Direction

variable [CharZero k] (E : EiconalAlgebra k V)

/-- For `μ³ = 1`, `(V, μ B, μ⁻¹ ⋆)` is again an eiconal algebra. -/
def twist (μ : k) (hμ : μ ^ 3 = 1) : EiconalAlgebra k V :=
  E.rescaleEiconal μ μ⁻¹ E.eiconal (by
    have h0 : μ ≠ 0 := fun h0 => by simp [h0] at hμ
    field_simp
    exact hμ.symm)

/-- Remark 12.1 (The factor in each direction): for `μ³ = 1` and `ν ≠ 0`, the map
`φ_ν(ae + x) = ae + ν x` from the unitization of `(V, B, ⋆)` to that of `(V, μ B, μ⁻¹ ⋆)` respects
products if and only if `ν = μ`. (`B` is nondegenerate and `V ≠ 0`.) -/
theorem direction (hB : E.B.Nondegenerate) [Nontrivial V] (μ : k) (hμ : μ ^ 3 = 1) (ν : k)
    (hν : ν ≠ 0) : (∀ z w : E.J, scaleMap E (twist E μ hμ) ν hν (z * w) =
      scaleMap E (twist E μ hμ) ν hν z * scaleMap E (twist E μ hμ) ν hν w) ↔ ν = μ := by
  have h0 : μ ≠ 0 := fun h0 => by simp [h0] at hμ
  have hF : ∀ x y, (twist E μ hμ).B x y = μ * E.B x y := fun _ _ => rfl
  have hF' : ∀ x y, (twist E μ hμ).mul x y = μ⁻¹ • E.mul x y := fun _ _ => rfl
  constructor
  · intro h
    obtain ⟨x, hx⟩ : ∃ x, E.B x x ≠ 0 := by
      obtain ⟨u, hu⟩ := exists_ne (0 : V)
      have h1 : ∃ v, E.B u v ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hu (hB.1 u hc)
      obtain ⟨v, hv⟩ := h1
      obtain ⟨z, -, hz⟩ := exists_nonisotropic (E := E) (⊤ : Submodule k V)
        (Submodule.mem_top (x := u)) (Submodule.mem_top (x := v)) hv
      exact ⟨z, hz⟩
    have h1 := congrArg J.im (h (J.ofV E x) (J.ofV E x))
    simp only [scaleMap_apply, J.mul_im, J.ofV_re, J.ofV_im, zero_smul, zero_add, map_smul,
      LinearMap.smul_apply, hF'] at h1
    rw [smul_smul, smul_smul] at h1
    have h2 : E.mul x x ≠ 0 := fun h2 => by
      have h3 := E.eiconal x
      rw [h2, map_zero] at h3
      rcases smul_eq_zero.1 h3.symm with h4 | h4
      · exact (mul_ne_zero (inv_ne_zero six_ne) hx) h4
      · exact hx (by rw [h4, map_zero])
    have h3 := smul_left_injective k h2 h1
    field_simp at h3
    exact h3.symm
  · rintro rfl
    exact (scaleEquiv E (twist E ν hμ) ν hν
      (fun x y => by rw [hF]; linear_combination E.B x y * hμ)
      (fun x y => by rw [hF', smul_smul, mul_inv_cancel₀ hν, one_smul])).map_mul

end Direction

/-! ### Corollary 13.2 -/

/-- Let `T` be nondegenerate. A linear map `X` with `X e = 0` and `N(z; X z) = 0` for every `z` is a
derivation of the Springer product. -/
theorem CubicNorm.der_of_stab {J : Type*} [AddCommGroup J] [Module k J] [NeZero (6 : k)]
    (D : CubicNorm k J) (hT : D.T.Nondegenerate) {X : Module.End k J}
    (hX : ∀ z, D.dnorm z (X z) = 0) (he : X D.e = 0) (x y : J) :
    X (D.prod x y) = D.prod (X x) y + D.prod x (X y) := by
  have h2 := two_ne (k := k)
  have h3 := three_ne (k := k)
  have h6 := six_ne (k := k)
  have hq : ∀ z, D.n z z (X z) = 0 := fun z => (mul_eq_zero.1 (hX z)).resolve_left h3
  have pol : ∀ x y z, D.n (X x) y z + D.n x (X y) z + D.n x y (X z) = 0 := by
    intro x y z
    rw [show D.n (X x) y z = D.n y z (X x) by rw [D.n_swap, D.n_swap'],
      show D.n x (X y) z = D.n x z (X y) from D.n_swap' _ _ _]
    have a1 := hq (x + y + z)
    have a2 := hq (x + y)
    have a3 := hq (x + z)
    have a4 := hq (y + z)
    simp only [map_add, LinearMap.add_apply] at a1 a2 a3 a4
    have s1 := D.n_swap y x
    have s2 := D.n_swap z x
    have s3 := D.n_swap z y
    simp only [s1, s2, s3] at a1 a2 a3 a4
    refine (mul_eq_zero.1 ?_).resolve_left h2
    linear_combination a1 - a2 - a3 - a4 + hq x + hq y + hq z
  have htr : ∀ z, D.tr (X z) = 0 := fun z => by
    have h := pol D.e D.e z
    rw [he, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, LinearMap.zero_apply,
      zero_add, zero_add] at h
    rw [D.tr_apply, h, mul_zero]
  have hS : ∀ x y, D.S (X x) y + D.S x (X y) = 0 := fun x y => by
    have h := pol x y D.e
    rw [he, map_zero, add_zero] at h
    rw [CubicData.S, CubicData.S, ← mul_add, h, mul_zero]
  have hTT : ∀ x y, D.T (X x) y = -D.T x (X y) := fun x y => by
    rw [D.T_apply, D.T_apply, htr, htr]
    linear_combination -hS x y
  have hc : X (D.cross x y) = D.cross (X x) y + D.cross x (X y) := by
    rw [← sub_eq_zero]
    refine hT.1 _ fun w => ?_
    rw [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hTT, D.T_cross, D.T_cross,
      D.T_cross]
    linear_combination -6 * pol x y w
  simp only [CubicData.prod, map_smul, map_sub, map_add, he, smul_zero, sub_zero, htr, zero_smul,
    add_zero, hc]
  linear_combination (norm := module) (2⁻¹ : k) • congrArg (fun t : k => t • D.e) (hS x y)

section NormStab

variable [CharZero k] (E : EiconalAlgebra k V)

/-- The infinitesimal stabilizer of the norm `N` of `J`: the linear maps `X` of `J` with
`N(z; X z) = 0` for every `z`, where `N(z; w)` is the coefficient of `t` in `N(z + t w)`. For an
Albert algebra this is the Lie algebra of type `E₆` of Section 13. -/
def normStab : Submodule k (Module.End k E.J) where
  carrier := {X | ∀ z, E.cubicNorm.dnorm z (X z) = 0}
  add_mem' {X Y} hX hY z := by
    have h1 := hX z
    have h2 := hY z
    simp only [CubicData.dnorm, LinearMap.add_apply, map_add] at h1 h2 ⊢
    linear_combination h1 + h2
  zero_mem' z := by simp [CubicData.dnorm]
  smul_mem' a X hX z := by
    have h1 := hX z
    simp only [CubicData.dnorm, LinearMap.smul_apply, map_smul, smul_eq_mul] at h1 ⊢
    linear_combination a * h1

variable {E} in
lemma mem_normStab {X : Module.End k E.J} :
    X ∈ normStab E ↔ ∀ z, E.traceForm (E.sharp z) (X z) = 0 := by
  refine forall_congr' fun z => ?_
  rw [E.cubicNorm.dnorm_eq]
  change E.cubicData.T (E.cubicData.sharp z) (X z) = 0 ↔ _
  rw [cubicData_sharp, cubicData_T]

/-- The multiplications by the elements of `V` in `J`, as a linear map `V → End J`. -/
def mulV : V →ₗ[k] Module.End k E.J := LinearMap.mul k E.J ∘ₗ J.ofV E

omit [CharZero k] in
lemma mulV_apply (x : V) (z : E.J) : mulV E x z = J.ofV E x * z := rfl

/-- `z ∘ z^# = N(z) e`. -/
lemma mul_sharp (z : E.J) : z * E.sharp z = E.norm z • (1 : E.J) := by
  have h := E.cubicNorm.prod_sharp z
  rw [cubicNorm_prod] at h
  change z * E.cubicData.sharp z = E.cubicData.norm z • (1 : E.J) at h
  rwa [cubicData_sharp, cubicData_norm] at h

lemma mulV_mem (x : V) : mulV E x ∈ normStab E := by
  refine mem_normStab.2 fun z => ?_
  rw [mulV_apply, mul_comm, ← traceForm_assoc, mul_comm, mul_sharp]
  simp

variable {E} in
lemma der_mem [FiniteDimensional k V] (hB : E.B.Nondegenerate) (h2 : 2 ≤ finrank k V)
    {X : Module.End k E.J} (hX : X ∈ Der k E.J) : X ∈ normStab E := by
  refine mem_normStab.2 fun z => ?_
  have hA := (derEquiv hB h2 ⟨X, hX⟩).2
  have h1 : X z = J.ofV E ((derEquiv hB h2 ⟨X, hX⟩ : Module.End k V) z.im) :=
    (J.der_apply hX z).trans (derEquiv_apply hB h2 ⟨X, hX⟩ z.im)
  rw [h1]
  generalize (derEquiv hB h2 ⟨X, hX⟩ : Module.End k V) = A at hA
  have h3 : E.Dc A z.im z.im z.im = 0 := by rw [hA.2]; rfl
  have h4 := mem_so.1 hA.1 z.im z.im
  rw [Dc_apply, E.c_rot (A z.im), E.c_swap' z.im (A z.im)] at h3
  rw [E.symm] at h4
  have h5 : E.B z.im (A z.im) = 0 := by linear_combination h4 / 2
  have h6 : E.c z.im z.im (A z.im) = 0 := by linear_combination h3 / 3
  rw [traceForm_apply, J.ofV_re, J.ofV_im, mul_zero, zero_add]
  change E.B (E.mul z.im z.im - z.re • z.im) (A z.im) = 0
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h5, smul_zero, sub_zero]
  exact h6

variable {E} in
/-- An element of the stabilizer of the norm that kills `e` is a derivation of `J`. -/
lemma mem_Der_of_mem_normStab (hB : E.B.Nondegenerate) {X : Module.End k E.J}
    (hX : X ∈ normStab E) (he : X 1 = 0) : X ∈ Der k E.J := by
  intro z w
  have hT : E.cubicNorm.T = E.traceForm := by
    ext z w; exact E.cubicData_T z w
  have h := E.cubicNorm.der_of_stab (by rw [hT]; exact E.traceForm_nondegenerate hB) hX he z w
  rwa [cubicNorm_prod, cubicNorm_prod, cubicNorm_prod] at h

variable {E} in
/-- The decomposition behind Corollary 13.2: the infinitesimal stabilizer of the norm of `J` is the
direct sum of the multiplications by elements of `V` and `Der(J)`. -/
theorem normStab_eq [FiniteDimensional k V] (hB : E.B.Nondegenerate) (h2 : 2 ≤ finrank k V) :
    normStab E = LinearMap.range (mulV E) ⊔ (Der k E.J).toSubmodule ∧
      Disjoint (LinearMap.range (mulV E)) (Der k E.J).toSubmodule ∧
      Function.Injective (mulV E) := by
  have h1 : ∀ x, mulV E x 1 = J.ofV E x := fun x => by rw [mulV_apply, mul_one]
  refine ⟨le_antisymm (fun X hX => ?_) (sup_le ?_ fun X hX => der_mem hB h2 hX), ?_, ?_⟩
  · have hre : (X 1).re = 0 := by
      have h := mem_normStab.1 hX 1
      have h3 := three_ne (k := k)
      simpa [sharp, h3] using h
    have hX1 : X 1 = J.ofV E (X 1).im := by
      ext
      · exact hre
      · rfl
    have h3 : X - mulV E (X 1).im ∈ Der k E.J :=
      mem_Der_of_mem_normStab hB (Submodule.sub_mem _ hX (mulV_mem E _)) (by
        rw [LinearMap.sub_apply, h1, ← hX1, sub_self])
    have h4 : X = mulV E (X 1).im + (X - mulV E (X 1).im) := by abel
    rw [h4]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ h3
  · rintro _ ⟨x, rfl⟩
    exact mulV_mem E x
  · rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ hx
    have h3 := J.der_one hx
    rw [h1] at h3
    rw [J.ofV_injective (h3.trans (map_zero _).symm), map_zero]
  · intro x y h
    have h3 := congrArg (fun X : Module.End k E.J => X 1) h
    simp only [h1] at h3
    exact J.ofV_injective h3

variable {E} in
/-- The dimension of the stabilizer of the norm is `dim V + dim Der(J)`. -/
theorem finrank_normStab [FiniteDimensional k V] (hB : E.B.Nondegenerate)
    (h2 : 2 ≤ finrank k V) :
    finrank k (normStab E) = finrank k V + finrank k (Der k E.J) := by
  obtain ⟨h1, h3, h4⟩ := normStab_eq hB h2
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (mulV E))
    (Der k E.J).toSubmodule
  rw [h3.eq_bot, finrank_bot, add_zero, ← h1, LinearMap.finrank_range_of_inj h4] at h5
  exact h5

variable {E} in
/-- Corollary 13.2 (From 78 to 52 dimensions), the count: for an Albert algebra `J = ke ⊕ V` with
`dim V = 26` the infinitesimal stabilizer of the norm has dimension 78, the derivations, which are
its elements that kill `e`, have dimension 52, and the difference is `26 = dim V`. That the
stabilizer is of type `E₆` and `Der(J)` of type `F₄` is `basepoint_costs_26` in the library
`BareCubic`, over an algebraically closed field. The statements on isotopy are in
`EiconalAlgebra.Isotopy`. -/
theorem basepoint [FiniteDimensional k V] (hB : E.B.Nondegenerate) (hn : finrank k V = 26)
    (ha : IsAlbert k E.J) :
    finrank k (normStab E) = 78 ∧ finrank k (Der k E.J) = 52 ∧
      (∀ X, X ∈ Der k E.J ↔ X ∈ normStab E ∧ X 1 = 0) ∧
      finrank k (normStab E) - finrank k (Der k E.J) = finrank k V := by
  have h2 : 2 ≤ finrank k V := by omega
  have h1 := (finrank_Der_cases hB hn).1 ((isAlbert_iff_rho hB hn).1 ha)
  have h3 := finrank_normStab hB h2
  exact ⟨by omega, h1, fun X => ⟨fun h => ⟨der_mem hB h2 h, J.der_one h⟩,
    fun h => mem_Der_of_mem_normStab hB h.1 h.2⟩, by omega⟩

end NormStab

/-! ### Remark 11.1: irreducibility over the reals -/

section Real

variable {V : Type v} [AddCommGroup V] [Module ℝ V]

/-- `(Sym² V*)^𝔥`: the symmetric bilinear forms on a real space `V` that are invariant under the
endomorphisms in `𝔥`. -/
def symInvariants (𝔥 : Set (Module.End ℝ V)) : Submodule ℝ (LinearMap.BilinForm ℝ V) where
  carrier := {Q | (∀ x y, Q x y = Q y x) ∧ ∀ A ∈ 𝔥, ∀ x y, Q (A x) y + Q x (A y) = 0}
  add_mem' {Q R} hQ hR := ⟨fun x y => by
      simp only [LinearMap.add_apply]; rw [hQ.1, hR.1],
    fun A hA x y => by
      simp only [LinearMap.add_apply]
      linear_combination hQ.2 A hA x y + hR.2 A hA x y⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ => add_zero 0⟩
  smul_mem' a Q hQ := ⟨fun x y => by
      simp only [LinearMap.smul_apply]; rw [hQ.1],
    fun A hA x y => by
      simp only [LinearMap.smul_apply, smul_eq_mul]
      linear_combination a * hQ.2 A hA x y⟩

/-- Remark 11.1, condition (42): over `ℝ`, if `𝔥` preserves the positive definite form `B` and
`dim (Sym² V*)^𝔥 = 1`, then `𝔥` acts irreducibly on `V`. -/
theorem irreducible_of_symInvariants [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V)
    (𝔥 : Set (Module.End ℝ V)) (hB : B ∈ symInvariants 𝔥) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (h1 : finrank ℝ (symInvariants 𝔥) = 1) (U : Submodule ℝ V)
    (hU : ∀ A ∈ 𝔥, ∀ u ∈ U, A u ∈ U) : U = ⊥ ∨ U = ⊤ := by
  have hz : ∀ x, B x x = 0 → x = 0 := fun x h => by
    by_contra hx; exact (hpos x hx).ne' h
  have hs : LinearMap.IsSymm B := ⟨fun x y => hB.1 x y⟩
  have hnd : (B.restrict U).Nondegenerate :=
    ⟨fun x h => Subtype.ext (hz x (h x)), fun x h => Subtype.ext (hz x (h x))⟩
  have hc : IsCompl U (B.orthogonal U) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hs.isRefl hnd
  have ho : ∀ {u v}, u ∈ U → v ∈ B.orthogonal U → B u v = 0 := fun hu hv => hv _ hu
  have hU' : ∀ A ∈ 𝔥, ∀ v ∈ B.orthogonal U, A v ∈ B.orthogonal U := fun A hA v hv u hu => by
    have h2 := hB.2 A hA u v
    rw [ho (hU A hA u hu) hv, zero_add] at h2
    exact h2
  let P := U.projection (B.orthogonal U) hc
  have hP : ∀ x, P x ∈ U := fun x => Submodule.projection_apply_mem hc x
  have hP' : ∀ x, x - P x ∈ B.orthogonal U := fun x => Submodule.sub_projection_mem hc x
  -- `B(Px, y) = B(Px, Py)`
  have e1 : ∀ x y, B (P x) y = B (P x) (P y) := fun x y => by
    have h2 := ho (hP x) (hP' y)
    rw [map_sub] at h2
    linear_combination h2
  have hQ : B ∘ₗ P ∈ symInvariants 𝔥 := by
    refine ⟨fun x y => ?_, fun A hA x y => ?_⟩
    · change B (P x) y = B (P y) x
      rw [e1, e1 y x, hB.1]
    · change B (P (A x)) y + B (P x) (A y) = 0
      have h2 : P (A x) = A (P x) := by
        have h3 : A x = A (P x) + A (x - P x) := by rw [← map_add]; congr 1; abel
        rw [h3, map_add, Submodule.projection_apply_of_mem_left hc (hU A hA _ (hP x)),
          (Submodule.projection_apply_eq_zero_iff hc).2 (hU' A hA _ (hP' x)), add_zero]
      rw [h2]; exact hB.2 A hA _ _
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff U).1 hbot
  have hB0 : (⟨B, hB⟩ : symInvariants 𝔥) ≠ 0 := fun h => by
    have h2 : B = 0 := congrArg Subtype.val h
    exact (hpos u hu0).ne' (by rw [h2]; rfl)
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' _ hB0).1 h1 ⟨_, hQ⟩
  have ha' : ∀ x y, a * B x y = B (P x) y := fun x y =>
    congrArg (fun Q : symInvariants 𝔥 => (Q : LinearMap.BilinForm ℝ V) x y) ha
  have h2 : a = 1 := by
    have h3 := ha' u u
    rw [show P u = u from Submodule.projection_apply_of_mem_left hc hu] at h3
    exact mul_right_cancel₀ (hpos u hu0).ne' (h3.trans (one_mul _).symm)
  refine eq_top_iff.2 fun x _ => ?_
  have h3 : B (x - P x) (x - P x) = 0 := by
    have h4 := ha' (x - P x) (x - P x)
    rw [h2, one_mul, show P (x - P x) = 0 from
      (Submodule.projection_apply_eq_zero_iff hc).2 (hP' x), map_zero, LinearMap.zero_apply] at h4
    exact h4
  rw [sub_eq_zero.1 (hz _ h3)]
  exact hP x

end Real

end EiconalAlgebra
