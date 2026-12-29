/-
"How many points can a rotation separate?", a step of Lemma 10.3 (Trace at a fixed overlap) for
`K = 𝕆`: if `A`, `B`, `C` are bijective linear maps of the octonions with `A(x) B(y) = C(x y)` and
`A` is orthogonal, then `det A = 1`, and so `tr A ≤ 6 + 2 ⟨1, A 1⟩`.

The paper takes the sign of the determinant from the connectedness of the stabiliser of a point.
Here `A` is a product of reflections. The product of the conjugation `x ↦ x̄` and one reflection
belongs to such a triple, by the Moufang identities, but the conjugation does not; so the number
of reflections is even.
-/
import RotationSeparation.Moufang
import RotationSeparation.TraceRotation
import Mathlib.Analysis.InnerProductSpace.ProdL2

namespace RotationSeparation

open Quaternion Oct Module

lemma one_mul_oct (x : Oct) : 1 * x = x := by ext1 <;> simp
lemma mul_one_oct (x : Oct) : x * 1 = x := by ext1 <;> simp
lemma star_one_oct : star (1 : Oct) = 1 := by ext1 <;> simp

/-! ### Multiplications and conjugation as linear equivalences -/

/-- Multiplication `x ↦ u x` by a unit octonion. -/
noncomputable def Lm (u : Oct) (hu : Oct.normSq u = 1) : Oct ≃ₗ[ℝ] Oct where
  toFun x := u * x
  invFun x := star u * x
  map_add' x y := mul_add u x y
  map_smul' r x := by ext1 <;> simp [smul_sub, smul_add]
  left_inv x := (star_mul_cancel u x).trans (by rw [hu, one_smul])
  right_inv x := (mul_star_mul_cancel u x).trans (by rw [hu, one_smul])

/-- Multiplication `x ↦ x u` by a unit octonion. -/
noncomputable def Rm (u : Oct) (hu : Oct.normSq u = 1) : Oct ≃ₗ[ℝ] Oct where
  toFun x := x * u
  invFun x := x * star u
  map_add' x y := add_mul x y u
  map_smul' r x := by ext1 <;> simp [smul_sub, smul_add]
  left_inv x := (mul_star_cancel u x).trans (by rw [hu, one_smul])
  right_inv x := (mul_mul_star_cancel u x).trans (by rw [hu, one_smul])

/-- The conjugation `x ↦ x̄`. -/
noncomputable def conjL : Oct ≃ₗ[ℝ] Oct where
  toFun x := star x
  invFun x := star x
  map_add' x y := star_add x y
  map_smul' r x := oct_star_smul r x
  left_inv x := star_star x
  right_inv x := star_star x

lemma conjL_apply (x : Oct) : conjL x = star x := rfl
lemma conjL_mul_self : conjL * conjL = 1 := LinearEquiv.ext fun x => star_star x

/-! ### Triples -/

/-- The first components of the triples `(A, B, C)` with `A(x) B(y) = C(x y)`. -/
def Tri : Subgroup (Oct ≃ₗ[ℝ] Oct) where
  carrier := {A | ∃ B C : Oct ≃ₗ[ℝ] Oct, ∀ x y, A x * B y = C (x * y)}
  one_mem' := ⟨1, 1, fun _ _ => rfl⟩
  mul_mem' := by
    rintro A A' ⟨B, C, h⟩ ⟨B', C', h'⟩
    refine ⟨B * B', C * C', fun x y => ?_⟩
    change A (A' x) * B (B' y) = C (C' (x * y))
    rw [h, h']
  inv_mem' := by
    rintro A ⟨B, C, h⟩
    refine ⟨B⁻¹, C⁻¹, fun x y => ?_⟩
    change A.symm x * B.symm y = C.symm (x * y)
    rw [LinearEquiv.eq_symm_apply, ← h, A.apply_symm_apply, B.apply_symm_apply]

/-- `x ↦ - n x n` belongs to a triple, by the left Moufang identity. -/
noncomputable def negSand (n : Oct) (hn : Oct.normSq n = 1) : Oct ≃ₗ[ℝ] Oct :=
  LinearEquiv.neg ℝ * (Rm n hn * Lm n hn)

lemma negSand_apply (n : Oct) (hn : Oct.normSq n = 1) (x : Oct) :
    negSand n hn x = -((n * x) * n) := rfl

lemma negSand_mem (n : Oct) (hn : Oct.normSq n = 1) : negSand n hn ∈ Tri := by
  have hn' : Oct.normSq (star n) = 1 := by rw [normSq_star, hn]
  refine ⟨LinearEquiv.neg ℝ * Lm (star n) hn', Lm n hn, fun x y => ?_⟩
  change -((n * x) * n) * -(star n * y) = n * (x * y)
  rw [neg_mul_neg, ← moufang_left, mul_star_mul_cancel, hn, one_smul]

/-- The conjugation does not belong to a triple. -/
lemma conjL_not_mem : conjL ∉ Tri := by
  rintro ⟨B, C, h⟩
  have h1 : ∀ y, B y = C y := fun y => by
    have := h 1 y
    rwa [conjL_apply, star_one_oct, one_mul_oct, one_mul_oct] at this
  have h2 : ∀ x, star x * B 1 = B x := fun x => by
    have := h x 1
    rwa [mul_one_oct, ← h1, conjL_apply] at this
  set b := B 1 with hb
  have h3 : ∀ x y : Oct, x * (y * b) = (y * x) * b := fun x y => by
    have := h (star x) (star y)
    rw [← h1, ← h2, ← h2, conjL_apply, star_star, star_star, star_mul, star_star, star_star] at this
    exact this
  have h4 : b = 0 := by
    have k1 := h3 (Oct.mk ⟨0, 1, 0, 0⟩ 0) (Oct.mk ⟨0, 0, 1, 0⟩ 0)
    have k2 := h3 (Oct.mk ⟨0, 1, 0, 0⟩ 0) (Oct.mk 0 1)
    have k3 := h3 (Oct.mk ⟨0, 0, 1, 0⟩ 0) (Oct.mk 0 1)
    have k4 := h3 (Oct.mk ⟨0, 0, 0, 1⟩ 0) (Oct.mk 0 1)
    have e1 := congrArg Oct.fst k1
    have e2 := congrArg Oct.fst k2
    have e3 := congrArg Oct.fst k3
    have e4 := congrArg Oct.fst k4
    simp only [fst_mul, snd_mul, fst_mk, snd_mk, QuaternionAlgebra.ext_iff] at e1 e2 e3 e4
    simp at e1 e2 e3 e4
    refine Oct.ext (QuaternionAlgebra.ext ?_ ?_ ?_ ?_)
      (QuaternionAlgebra.ext ?_ ?_ ?_ ?_) <;>
      simp only [fst_zero, snd_zero, Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero,
        Quaternion.imK_zero] <;> linarith [e1.1, e1.2.1, e1.2.2.1, e1.2.2.2]
  have h5 : (1 : Oct) = 0 := B.injective (by rw [← hb, h4, map_zero])
  have h6 := congrArg Oct.re h5
  simp at h6

/-! ### The octonions as a Euclidean space -/

/-- The Euclidean space of the octonions. -/
abbrev OE := WithLp 2 (ℍ[ℝ] × ℍ[ℝ])

/-- The octonions and their Euclidean space. -/
noncomputable def oE : Oct ≃ₗ[ℝ] OE :=
  (LinearEquiv.refl ℝ (ℍ[ℝ] × ℍ[ℝ]) : Oct ≃ₗ[ℝ] ℍ[ℝ] × ℍ[ℝ]).trans
    (WithLp.linearEquiv 2 ℝ (ℍ[ℝ] × ℍ[ℝ])).symm

lemma inner_oE (x y : Oct) : inner ℝ (oE x) (oE y) = inn x y := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ x.fst y.fst + inner ℝ x.snd y.snd = _
  rw [Quaternion.inner_def, Quaternion.inner_def, ← re_mul_star]
  simp only [Oct.re_def, fst_mul, fst_star, snd_star, Quaternion.re_sub, Quaternion.re_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg]
  ring

lemma norm_sq_oE (x : Oct) : ‖oE x‖ ^ 2 = Oct.normSq x := by
  rw [← real_inner_self_eq_norm_sq, inner_oE, inn_self]

lemma finrank_OE : finrank ℝ OE = 8 := by
  rw [← oE.finrank_eq]
  change finrank ℝ (ℍ[ℝ] × ℍ[ℝ]) = 8
  rw [finrank_prod, Quaternion.finrank_eq_four]

/-! ### The number of reflections is even -/

lemma mul_star_add (n x : Oct) : n * star x + x * star n = ofR (2 * inn n x) := by
  have h := mul_star_self' (n + x)
  have e : Oct.normSq (n + x) = Oct.normSq n + Oct.normSq x + 2 * inn n x := by
    rw [← inn_self, ← inn_self, ← inn_self]
    simp only [inn, cpt_add, _root_.map_add, mul_add, add_mul, Complex.add_re,
      Finset.sum_add_distrib]
    have h1 := inn_comm x n
    simp only [inn] at h1
    rw [h1]; ring
  rw [star_add, mul_add, add_mul, add_mul, mul_star_self', mul_star_self', e] at h
  have h2 : ofR (Oct.normSq n + Oct.normSq x + 2 * inn n x) =
      ofR (Oct.normSq n) + ofR (Oct.normSq x) + ofR (2 * inn n x) := by rw [ofR_add, ofR_add]
  rw [h2] at h
  have h3 : ofR (Oct.normSq n) + x * star n + (n * star x + ofR (Oct.normSq x)) =
      ofR (Oct.normSq n) + ofR (Oct.normSq x) + (n * star x + x * star n) := by abel
  rw [h3] at h
  exact add_left_cancel h

/-- `(n x̄) n = 2 ⟨n, x⟩ n - |n|² x`: up to the sign, the reflection in `n`. -/
lemma sandwich (n x : Oct) : (n * star x) * n = (2 * inn n x) • n - Oct.normSq n • x := by
  have h : n * star x = ofR (2 * inn n x) - x * star n := by
    rw [← mul_star_add, add_sub_cancel_right]
  rw [h, sub_mul, ofR_mul, mul_mul_star_cancel]

/-- A linear map of the Euclidean space as a map of the octonions. -/
noncomputable def pull (P : OE ≃ₗᵢ[ℝ] OE) : Oct ≃ₗ[ℝ] Oct :=
  oE.trans (P.toLinearEquiv.trans oE.symm)

lemma pull_apply (P : OE ≃ₗᵢ[ℝ] OE) (x : Oct) : pull P x = oE.symm (P (oE x)) := rfl

lemma pull_mul (P Q : OE ≃ₗᵢ[ℝ] OE) : pull (P * Q) = pull P * pull Q :=
  LinearEquiv.ext fun x => by
    change oE.symm (P (Q (oE x))) = oE.symm (P (oE (oE.symm (Q (oE x)))))
    rw [oE.apply_symm_apply]

lemma pull_reflection {v : OE} (hv : v ≠ 0) : ∃ (n : Oct) (hn : Oct.normSq n = 1),
    pull (Submodule.span ℝ {v})ᗮ.reflection = negSand n hn * conjL := by
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hn : Oct.normSq (oE.symm (‖v‖⁻¹ • v)) = 1 := by
    rw [← norm_sq_oE, oE.apply_symm_apply, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0,
      one_pow]
  refine ⟨_, hn, LinearEquiv.ext fun x => ?_⟩
  change oE.symm ((Submodule.span ℝ {v})ᗮ.reflection (oE x)) = -((_ * star x) * _)
  rw [sandwich, hn, one_smul, neg_sub, LinearEquiv.symm_apply_eq, map_sub, map_smul, ← inner_oE,
    oE.apply_symm_apply, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, real_inner_smul_left, smul_smul, two_smul, ← add_smul,
    neg_sub]
  congr 2
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  field_simp; ring

/-- A product of reflections has the determinant `1` and belongs to a triple, or it has the
determinant `-1` and its product with the conjugation belongs to a triple. -/
lemma parity (l : List OE) :
    (LinearMap.det (l.map fun v => (Submodule.span ℝ {v})ᗮ.reflection).prod.toLinearMap = 1 ∧
      pull (l.map fun v => (Submodule.span ℝ {v})ᗮ.reflection).prod ∈ Tri) ∨
    (LinearMap.det (l.map fun v => (Submodule.span ℝ {v})ᗮ.reflection).prod.toLinearMap = -1 ∧
      conjL * pull (l.map fun v => (Submodule.span ℝ {v})ᗮ.reflection).prod ∈ Tri) := by
  induction l with
  | nil =>
    refine Or.inl ⟨LinearMap.det_id, ?_⟩
    exact Tri.one_mem
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons]
    set P := (l.map fun v => (Submodule.span ℝ {v})ᗮ.reflection).prod
    set R := (Submodule.span ℝ {v})ᗮ.reflection with hR
    have hdet : LinearMap.det (R * P).toLinearMap =
        LinearMap.det R.toLinearMap * LinearMap.det P.toLinearMap := by
      rw [← LinearMap.det_comp]; rfl
    by_cases hv : v = 0
    · have h1 : R = 1 := by
        refine LinearIsometryEquiv.ext fun x => ?_
        change (Submodule.span ℝ {v})ᗮ.reflection x = x
        rw [Submodule.reflection_eq_self_iff, hv]; simp
      rwa [h1, one_mul]
    · have hRd : LinearMap.det R.toLinearMap = -1 := by
        rw [hR, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
          finrank_span_singleton hv, pow_one]
      obtain ⟨n, hn, h1⟩ := pull_reflection hv
      rw [hdet, hRd, pull_mul, h1]
      rcases ih with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · refine Or.inr ⟨by rw [h2, mul_one], ?_⟩
        have hn' : Oct.normSq (star n) = 1 := by rw [normSq_star, hn]
        have h4 : conjL * (negSand n hn * conjL) = negSand (star n) hn' := by
          refine LinearEquiv.ext fun x => ?_
          change star (-((n * star x) * n)) = -((star n * x) * star n)
          rw [star_neg, star_mul, star_mul, star_star, flexible]
        rw [← mul_assoc, h4]
        exact Tri.mul_mem (negSand_mem _ _) h3
      · refine Or.inl ⟨by rw [h2]; norm_num, ?_⟩
        rw [mul_assoc]
        exact Tri.mul_mem (negSand_mem _ _) h3

/-- An orthogonal map of the octonions as an isometry of the Euclidean space. -/
noncomputable def isoE (A : Oct ≃ₗ[ℝ] Oct) (hA : ∀ x, Oct.normSq (A x) = Oct.normSq x) :
    OE ≃ₗᵢ[ℝ] OE where
  toLinearEquiv := oE.symm.trans (A.trans oE)
  norm_map' x := by
    obtain ⟨y, rfl⟩ := oE.surjective x
    change ‖oE (A (oE.symm (oE y)))‖ = _
    rw [oE.symm_apply_apply, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_oE, norm_sq_oE,
      hA]

lemma pull_isoE (A : Oct ≃ₗ[ℝ] Oct) (hA : ∀ x, Oct.normSq (A x) = Oct.normSq x) :
    pull (isoE A hA) = A := LinearEquiv.ext fun x => by
  change oE.symm (oE (A (oE.symm (oE x)))) = A x
  rw [oE.symm_apply_apply, oE.symm_apply_apply]

/-- The components of a triple of orthogonal maps have the determinant `1`. -/
lemma det_tri {A : Oct ≃ₗ[ℝ] Oct} (hT : A ∈ Tri) (hA : ∀ x, Oct.normSq (A x) = Oct.normSq x) :
    LinearMap.det (isoE A hA).toLinearMap = 1 := by
  obtain ⟨l, -, hl⟩ := (isoE A hA).reflections_generate_dim
  rcases parity l with ⟨h1, -⟩ | ⟨-, h2⟩
  · rw [hl]; exact h1
  · refine absurd ?_ conjL_not_mem
    have h3 : pull (l.map fun v => (Submodule.span ℝ {v})ᗮ.reflection).prod = A := by
      rw [← hl, pull_isoE]
    rw [h3] at h2
    have := Tri.mul_mem h2 (Tri.inv_mem hT)
    rwa [mul_inv_cancel_right] at this

/-- `tr A ≤ 6 + 2 ⟨1, A 1⟩` for an orthogonal map `A` of the octonions that belongs to a triple. -/
theorem trace_tri_le {A : Oct ≃ₗ[ℝ] Oct} (hT : A ∈ Tri)
    (hA : ∀ x, Oct.normSq (A x) = Oct.normSq x) :
    LinearMap.trace ℝ Oct (A : Oct →ₗ[ℝ] Oct) ≤ 6 + 2 * (A 1).re := by
  have h1 : ‖oE 1‖ = 1 := by
    have h2 : ‖oE 1‖ ^ 2 = 1 := by rw [norm_sq_oE]; simp [Oct.normSq]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  have h3 := trace_rotation_le (isoE A hA) (det_tri hT hA) h1
  have h4 : inner ℝ (oE 1) (isoE A hA (oE 1)) = (A 1).re := by
    change inner ℝ (oE 1) (oE (A (oE.symm (oE 1)))) = _
    rw [oE.symm_apply_apply, inner_oE, inn_comm, ← re_mul_star, star_one_oct, mul_one_oct]
  have h5 : LinearMap.trace ℝ OE (isoE A hA).toLinearMap =
      LinearMap.trace ℝ Oct (A : Oct →ₗ[ℝ] Oct) := LinearMap.trace_conj' (A : Oct →ₗ[ℝ] Oct) oE
  rw [h4, h5, finrank_OE] at h3
  push_cast at h3; linarith

end RotationSeparation
