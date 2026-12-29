/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Definition 2.1 and the first half of Proposition 2.3: trace, trace form, determinant `N`, adjoint
`x#`, cross product and quadratic representation `P(x)` of the Albert algebra.

`N` and `x#` are defined by their formulas in the entries of the matrix. The identities `x# ∘ x =
N(x) e`, Newton's formula for `N` and `x# = x ∘ x - tr(x) x + σ₂(x) e` are theorems. The trace
form is the inner product of `J`.
-/
import AlbertPairChannels.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace AlbertPairChannels

open RotationSeparation Finset J

/-! ### Trilinear identities of the octonions -/

lemma inn_star_mul (a b c : Oct) : inn a (star (b * c)) = ((a * b) * c).re := by
  rw [← re_mul_star, star_star, re_mul_assoc]

lemma re_cyc (a b c : Oct) : ((a * b) * c).re = ((b * c) * a).re := by
  rw [re_mul_assoc, re_mul_comm']

lemma re_smul' (r : ℝ) (a : Oct) : (r • a).re = r * a.re := re_smul_oct r a

lemma star_star_mul_mul (a b : Oct) : star (star (a * b) * a) = Oct.normSq a • b := by
  rw [star_mul, star_star, star_mul_cancel]

lemma star_mul_star_mul (a b : Oct) : star (a * star (b * a)) = Oct.normSq a • b := by
  rw [star_mul, star_star, mul_star_cancel]

/-! ### Trace and trace form -/

/-- The trace. -/
noncomputable def tr : J →ₗ[ℝ] ℝ := dgL 0 + dgL 1 + dgL 2

lemma tr_eq (x : J) : tr x = x.dg 0 + x.dg 1 + x.dg 2 := rfl

/-- `tr x` is the trace of the matrix `x`. -/
lemma tr_mat (x : J) : x.mat.trace = ofR (tr x) := by
  have h := RotationSeparation.trace_eq_ofR (x := x.mat) x.2.1
  rw [h, RotationSeparation.tr_eq, Fin.sum_univ_three]; rfl

@[simp] lemma tr_one : tr (1 : J) = 3 := by rw [tr_eq]; simp; norm_num

lemma tr_mul_eq (x y : J) : tr (x * y) =
    ∑ i, x.dg i * y.dg i + 2 * ∑ k, inn (x.en k) (y.en k) := by
  simp only [tr_eq, dg_mul, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd, zero_add]
  ring

lemma tr_mul_comm (x y : J) : tr (x * y) = tr (y * x) := by rw [mul_comm]

/-- The trace form is associative. -/
lemma tr_assoc (x y z : J) : tr ((x * y) * z) = tr (x * (y * z)) := by
  have h : ∀ a b c d e : Oct, ∀ r s : ℝ,
      inn ((1 / 2 : ℝ) • (r • a + s • b + star c + star d)) e =
      (r * inn a e + s * inn b e + inn e (star c) + inn e (star d)) / 2 := by
    intro a b c d e r s
    rw [inn_smul_left, inn_add_left, inn_add_left, inn_add_left, inn_smul_left, inn_smul_left,
      inn_comm (star c), inn_comm (star d)]
    ring
  have h' : ∀ a b c d e : Oct, ∀ r s : ℝ,
      inn e ((1 / 2 : ℝ) • (r • a + s • b + star c + star d)) =
      (r * inn e a + s * inn e b + inn e (star c) + inn e (star d)) / 2 := by
    intro a b c d e r s
    rw [inn_comm, h, inn_comm a, inn_comm b]
  rw [tr_mul_eq, tr_mul_eq]
  simp only [dg_mul, en_mul, h, h', inn_star_mul, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd,
    zero_add]
  rw [inn_comm (y.en 0), inn_comm (y.en 1), inn_comm (y.en 2)]
  have h2 : ∀ a b c : Oct, ((c * a) * b).re = ((a * b) * c).re := fun a b c => re_cyc c a b
  rw [h2 (x.en 1) (y.en 2) (z.en 0), h2 (x.en 2) (y.en 0) (z.en 1), h2 (x.en 0) (y.en 1) (z.en 2),
    h2 (z.en 0) (y.en 1) (x.en 2), h2 (z.en 1) (y.en 2) (x.en 0), h2 (z.en 2) (y.en 0) (x.en 1)]
  ring

lemma tr_mul_self (x : J) : tr (x * x) =
    ∑ i, x.dg i ^ 2 + 2 * ∑ k, Oct.normSq (x.en k) := by
  rw [tr_mul_eq]
  simp only [inn_self, pow_two]

lemma normSq_nonneg' (a : Oct) : 0 ≤ Oct.normSq a :=
  add_nonneg Quaternion.normSq_nonneg Quaternion.normSq_nonneg

lemma normSq_eq_zero' {a : Oct} (h : Oct.normSq a = 0) : a = 0 := by
  have h2 := Quaternion.normSq_nonneg (a := a.fst)
  have h3 := Quaternion.normSq_nonneg (a := a.snd)
  rw [Oct.normSq] at h
  exact Oct.ext (Quaternion.normSq_eq_zero.1 (by linarith))
    (Quaternion.normSq_eq_zero.1 (by linarith))

lemma tr_mul_self_nonneg (x : J) : 0 ≤ tr (x * x) := by
  rw [tr_mul_self]
  exact add_nonneg (sum_nonneg fun i _ => sq_nonneg _)
    (mul_nonneg zero_le_two (sum_nonneg fun k _ => normSq_nonneg' _))

lemma eq_zero_of_tr_mul_self {x : J} (h : tr (x * x) = 0) : x = 0 := by
  rw [tr_mul_self] at h
  have h1 : 0 ≤ ∑ i, x.dg i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have h2 : 0 ≤ ∑ k, Oct.normSq (x.en k) := sum_nonneg fun k _ => normSq_nonneg' _
  have h3 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x.dg i)).1 (by linarith)
  have h4 := (sum_eq_zero_iff_of_nonneg fun k _ => normSq_nonneg' (x.en k)).1 (by linarith)
  refine J.ext (fun k => ?_) fun k => ?_
  · rw [dg_zero]; exact pow_eq_zero_iff two_ne_zero |>.1 (h3 k (mem_univ k))
  · rw [en_zero]; exact normSq_eq_zero' (h4 k (mem_univ k))

/-! ### The trace form as inner product -/

/-- The trace form `⟨x, y⟩ = tr (x ∘ y)`, as an inner product. -/
@[instance_reducible] noncomputable def core : InnerProductSpace.Core ℝ J where
  inner x y := tr (x * y)
  conj_inner_symm x y := by rw [mul_comm]; rfl
  re_inner_nonneg x := tr_mul_self_nonneg x
  add_left x y z := by rw [add_mul, map_add]
  smul_left x y r := by rw [smul_mul_assoc, map_smul]; rfl
  definite _ h := eq_zero_of_tr_mul_self h

noncomputable instance : NormedAddCommGroup J := core.toNormedAddCommGroup
noncomputable instance : InnerProductSpace ℝ J := InnerProductSpace.ofCore core.toCore

/-- `⟨x, y⟩ = tr (x ∘ y)`. -/
lemma inner_eq (x y : J) : inner ℝ x y = tr (x * y) := rfl

lemma inner_coord (x y : J) : inner ℝ x y =
    ∑ i, x.dg i * y.dg i + 2 * ∑ k, inn (x.en k) (y.en k) := tr_mul_eq x y

lemma inner_mul_left (x y z : J) : inner ℝ (x * y) z = inner ℝ y (x * z) := by
  rw [inner_eq, inner_eq, mul_comm x y, tr_assoc]

lemma inner_mul_right (x y z : J) : inner ℝ x (y * z) = inner ℝ (x * y) z := (tr_assoc x y z).symm

lemma inner_one_left (x : J) : inner ℝ 1 x = tr x := by rw [inner_eq, one_mul]
lemma inner_one_right (x : J) : inner ℝ x 1 = tr x := by rw [inner_eq, mul_one]

/-- The packed coordinates. -/
noncomputable def packL : J ≃ₗ[ℝ] (Fin 3 → ℝ) × (Fin 3 → Oct) where
  toFun x := (x.dg, x.en)
  map_add' x y := Prod.ext (funext fun i => dg_add x y i) rfl
  map_smul' r x := Prod.ext (funext fun i => dg_smul r x i) rfl
  invFun p := mk p.1 p.2
  left_inv x := mk_eta x
  right_inv _ := Prod.ext (dg_mk _ _) (funext fun k => en_mk _ _ k)

instance : FiniteDimensional ℝ Oct :=
  inferInstanceAs (FiniteDimensional ℝ (Quaternion ℝ × Quaternion ℝ))

lemma finrank_Oct : Module.finrank ℝ Oct = 8 := by
  change Module.finrank ℝ (Quaternion ℝ × Quaternion ℝ) = 8
  rw [Module.finrank_prod, Quaternion.finrank_eq_four]

instance : FiniteDimensional ℝ J := Module.Finite.equiv packL.symm

/-- `dim J = 27`. -/
theorem finrank_J : Module.finrank ℝ J = 27 := by
  rw [packL.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_pi_fintype]
  simp [finrank_Oct]

/-! ### Determinant, adjoint, cross product, quadratic representation -/

/-- `σ₂(x) = (p₁² - p₂) / 2`. -/
noncomputable def sig (x : J) : ℝ := (tr x ^ 2 - tr (x * x)) / 2

/-- The cubic norm, that is the determinant
`a₁ a₂ a₃ - a₁ |a|² - a₂ |b|² - a₃ |c|² + 2 Re ((a b) c)`. -/
noncomputable def nrm (x : J) : ℝ := x.dg 0 * x.dg 1 * x.dg 2 - x.dg 0 * Oct.normSq (x.en 0) -
  x.dg 1 * Oct.normSq (x.en 1) - x.dg 2 * Oct.normSq (x.en 2) +
  2 * ((x.en 0 * x.en 1) * x.en 2).re

/-- The adjoint `x#`: the diagonal entry `k` is the minor `a_{k+1} a_{k+2} - |o_k|²` and the entry
opposite to `k` is `conj (o_{k+1} o_{k+2}) - a_k o_k`. -/
noncomputable def sharp (x : J) : J :=
  mk (fun k => x.dg (k + 1) * x.dg (k + 2) - Oct.normSq (x.en k))
    fun k => star (x.en (k + 1) * x.en (k + 2)) - x.dg k • x.en k

/-- The cross product `x × y = (x + y)# - x# - y#`. -/
noncomputable def cross (x y : J) : J := sharp (x + y) - sharp x - sharp y

/-- The multiplication operator `L_x`. -/
noncomputable def L : J →ₗ[ℝ] J →ₗ[ℝ] J := LinearMap.mul ℝ J

@[simp] lemma L_apply (x y : J) : L x y = x * y := rfl

/-- The quadratic representation `P(x) = 2 L_x² - L_{x ∘ x}`. -/
noncomputable def P (x : J) : J →ₗ[ℝ] J := (2 : ℝ) • (L x ∘ₗ L x) - L (x * x)

lemma P_apply (x y : J) : P x y = (2 : ℝ) • (x * (x * y)) - (x * x) * y := rfl

lemma dg_sharp (x : J) (k : Fin 3) :
    (sharp x).dg k = x.dg (k + 1) * x.dg (k + 2) - Oct.normSq (x.en k) := congrFun (dg_mk _ _) k
lemma en_sharp (x : J) (k : Fin 3) :
    (sharp x).en k = star (x.en (k + 1) * x.en (k + 2)) - x.dg k • x.en k := en_mk _ _ k

end AlbertPairChannels
