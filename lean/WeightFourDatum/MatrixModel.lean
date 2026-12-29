/-
"The Weight-Four Datum", Section 2.1: the algebra of `Albert.lean` is the algebra of hermitian
`3 × 3` octonion matrices with the product `x ∘ y = ½ (xy + yx)`.
-/
import WeightFourDatum.Albert

namespace WeightFourDatum

open Matrix

namespace Oct

/-- `x̄ y + ȳ x = 2 ⟨x, y⟩`. -/
lemma star_mul_add (x y : Oct) :
    star x * y + star y * x = (2 * inner ℝ x y : ℝ) • (1 : Oct) := by
  have h := mul_star_add (star x) (star y)
  rwa [star_star, star_star, inner_star_star] at h

/-- An octonion fixed by conjugation is real. -/
lemma eq_real_of_star {x : Oct} (h : star x = x) : x = x.1.re • (1 : Oct) := by
  have h1 : star x.1 = x.1 := congrArg Prod.fst h
  have h2 : -x.2 = x.2 := congrArg Prod.snd h
  ext1
  · rw [smul_fst, one_fst]
    have hi := congrArg (fun q : Quaternion ℝ => q.imI) h1
    have hj := congrArg (fun q : Quaternion ℝ => q.imJ) h1
    have hk := congrArg (fun q : Quaternion ℝ => q.imK) h1
    simp only [Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] at hi hj hk
    ext
    · simp
    · simp; linarith
    · simp; linarith
    · simp; linarith
  · rw [smul_snd, one_snd, smul_zero]
    have h3 : (2 : ℝ) • x.2 = 0 := by
      rw [two_smul]; nth_rewrite 1 [← h2]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

end Oct

noncomputable section

/-- The hermitian matrix of an element. -/
def Albert.toMatrix (x : Albert) : Matrix (Fin 3) (Fin 3) Oct :=
  !![x.d 0 • 1, x.o 2, star (x.o 1);
     star (x.o 2), x.d 1 • 1, x.o 0;
     x.o 1, star (x.o 0), x.d 2 • 1]

theorem Albert.toMatrix_injective : Function.Injective toMatrix := by
  have h1 : ∀ r s : ℝ, r • (1 : Oct) = s • 1 → r = s := fun r s h => by
    have := congrArg (fun z : Oct => (inner ℝ z 1 : ℝ)) h
    simpa only [real_inner_smul_left, Oct.inner_one_one, mul_one] using this
  intro x y h
  have e : ∀ i j, toMatrix x i j = toMatrix y i j := fun i j => by rw [h]
  ext1 i
  · fin_cases i
    · exact h1 _ _ (e 0 0)
    · exact h1 _ _ (e 1 1)
    · exact h1 _ _ (e 2 2)
  · fin_cases i
    · exact e 1 2
    · exact e 2 0
    · exact e 0 1

/-- The matrices that occur are the hermitian ones. -/
theorem Albert.range_toMatrix : Set.range toMatrix = {X | Xᴴ = X} := by
  ext X
  constructor
  · rintro ⟨x, rfl⟩
    ext1 i j
    rw [conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [toMatrix]
  · intro h
    have e : ∀ i j, star (X j i) = X i j := fun i j => congrFun (congrFun h i) j
    refine ⟨mk ![(X 0 0).1.re, (X 1 1).1.re, (X 2 2).1.re] ![X 1 2, X 2 0, X 0 1], ?_⟩
    ext1 i j
    fin_cases i <;> fin_cases j
    · exact (Oct.eq_real_of_star (e 0 0)).symm
    · rfl
    · exact e 0 2
    · exact e 1 0
    · exact (Oct.eq_real_of_star (e 1 1)).symm
    · rfl
    · rfl
    · exact e 2 1
    · exact (Oct.eq_real_of_star (e 2 2)).symm

/-- The product of `Albert` is the Jordan product `½ (XY + YX)` of octonion matrices. -/
theorem Albert.toMatrix_mul (x y : Albert) : toMatrix (x * y) =
    (2⁻¹ : ℝ) • (toMatrix x * toMatrix y + toMatrix y * toMatrix x) := by
  have hr : ∀ a b : Oct, (inner ℝ a b : ℝ) • (1 : Oct) =
      (2⁻¹ : ℝ) • (a * star b + b * star a) := fun a b => by rw [Oct.mul_star_add]; module
  have hl : ∀ a b : Oct, (inner ℝ a b : ℝ) • (1 : Oct) =
      (2⁻¹ : ℝ) • (star a * b + star b * a) := fun a b => by rw [Oct.star_mul_add]; module
  ext1 i j
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  have t00 : ∀ x, toMatrix x 0 0 = x.d 0 • 1 := fun _ => rfl
  have t01 : ∀ x, toMatrix x 0 1 = x.o 2 := fun _ => rfl
  have t02 : ∀ x, toMatrix x 0 2 = star (x.o 1) := fun _ => rfl
  have t10 : ∀ x, toMatrix x 1 0 = star (x.o 2) := fun _ => rfl
  have t11 : ∀ x, toMatrix x 1 1 = x.d 1 • 1 := fun _ => rfl
  have t12 : ∀ x, toMatrix x 1 2 = x.o 0 := fun _ => rfl
  have t20 : ∀ x, toMatrix x 2 0 = x.o 1 := fun _ => rfl
  have t21 : ∀ x, toMatrix x 2 1 = star (x.o 0) := fun _ => rfl
  have t22 : ∀ x, toMatrix x 2 2 = x.d 2 • 1 := fun _ => rfl
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, t00, t01, t02, t10,
      t11, t12, t20, t21, t22, mul_d, mul_o, Fin.isValue, zero_add,
      show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl,
      show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, star_add, star_mul, star_star, StarModule.star_smul,
      star_trivial, add_smul]
  · rw [hl (x.o 1), hr (x.o 2)]; module
  · module
  · module
  · module
  · rw [hl (x.o 2), hr (x.o 0)]; module
  · module
  · module
  · module
  · rw [hl (x.o 0), hr (x.o 1)]; module

end

end WeightFourDatum
