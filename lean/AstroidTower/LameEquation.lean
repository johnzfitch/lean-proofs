/-
"The Astroid Tower", Proposition 7.2: an equation of the Lamé curve of index `±p/q`, of degree `pq`
for the positive and `2pq` for the negative sign.

With `X = x^p`, `Y = y^p` the curve is `X = A^q`, `Y = B^q`, `A + B = 1`. So `X` is the eigenvalue
`(1 - B)^q` of a `q × q` matrix `N(Y)` with entries of degree at most 1 in `Y`, the matrix of the
multiplication by `(1 - B)^q` modulo `B^q = Y`, and the equation is `det (X - N(Y)) = 0`. For the
negative sign `A` and `B` are replaced by `1/A` and `1/B`.
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace AstroidTower

open Set

/-! ### The equation -/

/-- The matrix of the multiplication by `(1 - B)^q` in the basis `1, B, …, B^(q-1)`, where
`B^q = Y`. -/
def powMatrix {A : Type*} [CommRing A] (q : ℕ) (Y : A) : Matrix (Fin q) (Fin q) A := fun i j =>
  (if i ≤ j then (((-1) ^ (j - i : ℕ) * q.choose (j - i : ℕ) : ℤ) : A) else 0) +
    if j ≤ i then Y * (((-1) ^ (q + j - i : ℕ) * q.choose (q + j - i : ℕ) : ℤ) : A) else 0

lemma powMatrix_map {A A' : Type*} [CommRing A] [CommRing A'] (φ : A →+* A') (q : ℕ) (Y : A) :
    (powMatrix q Y).map φ = powMatrix q (φ Y) := by
  ext i j
  simp only [Matrix.map_apply, powMatrix, map_add]
  congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp

/-- The eigenvector `(1, B, …, B^(q-1))` with the eigenvalue `(1 - B)^q`. -/
lemma powMatrix_mulVec {A : Type*} [CommRing A] {q : ℕ} (B : A) :
    (powMatrix q (B ^ q)).mulVec (fun j : Fin q => B ^ (j : ℕ)) =
      (1 - B) ^ q • fun j : Fin q => B ^ (j : ℕ) := by
  funext i
  have hi : (i : ℕ) < q := i.2
  set c : ℕ → A := fun k => (((-1) ^ k * q.choose k : ℤ) : A) with hc
  have h1 : (1 - B) ^ q = ∑ k ∈ Finset.range (q + 1), c k * B ^ k := by
    rw [sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hc]
    push_cast
    rw [neg_pow B k]; ring
  have h2 : ∀ j : Fin q, powMatrix q (B ^ q) i j * B ^ (j : ℕ) =
      (if (i : ℕ) ≤ j then c (j - i) * B ^ (j : ℕ) else 0) +
        if (j : ℕ) ≤ i then c (q + j - i) * B ^ (q + j : ℕ) else 0 := by
    intro j
    simp only [powMatrix, Fin.le_def, hc, add_mul]
    congr 1
    · split_ifs <;> simp
    · split_ifs
      · rw [pow_add]; ring
      · simp
  rw [Matrix.mulVec, dotProduct, Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_add_distrib,
    Fin.sum_univ_eq_sum_range (fun j => if (i : ℕ) ≤ j then c (j - i) * B ^ j else 0) q,
    Fin.sum_univ_eq_sum_range (fun j => if j ≤ (i : ℕ) then c (q + j - i) * B ^ (q + j) else 0) q,
    ← Finset.sum_filter, ← Finset.sum_filter]
  have f1 : (Finset.range q).filter (fun j => (i : ℕ) ≤ j) = Finset.Ico (i : ℕ) q := by
    ext j; simp; omega
  have f2 : (Finset.range q).filter (fun j => j ≤ (i : ℕ)) = Finset.range (i + 1) := by
    ext j; simp; omega
  rw [f1, f2, Finset.sum_Ico_eq_sum_range, Pi.smul_apply, smul_eq_mul, h1, Finset.sum_mul,
    show q + 1 = (q - i) + (i + 1) by omega, Finset.sum_range_add _ (q - i) (i + 1)]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_sub_cancel_left, pow_add]; ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [show q + k - i = q - i + k by omega, mul_assoc, ← pow_add]
    congr 2; omega

/-- The determinant of a matrix of polynomials of degree at most `D`. -/
lemma totalDegree_det_le {q D : ℕ} {M : Matrix (Fin q) (Fin q) (MvPolynomial (Fin 2) ℝ)}
    (h : ∀ i j, (M i j).totalDegree ≤ D) : M.det.totalDegree ≤ q * D := by
  rw [Matrix.det_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun σ _ => ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => h _ _).trans ?_
  simp

lemma totalDegree_powMatrix (q : ℕ) (Y : MvPolynomial (Fin 2) ℝ) (i j : Fin q) :
    (powMatrix q Y i j).totalDegree ≤ Y.totalDegree := by
  have hint : ∀ n : ℤ, ((n : ℤ) : MvPolynomial (Fin 2) ℝ).totalDegree = 0 := fun n => by
    rw [← map_intCast (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ), MvPolynomial.totalDegree_C]
  rw [powMatrix]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · split_ifs
    · rw [hint]; exact Nat.zero_le _
    · rw [MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  · split_ifs
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [hint, add_zero]
    · rw [MvPolynomial.totalDegree_zero]; exact Nat.zero_le _

/-- The matrix `X - N(Y)` for `s = 1` and `(-1)^q X N(Y) - Y` for `s = -1`, with `N` the matrix
`powMatrix`. -/
def lameMatrix {A : Type*} [CommRing A] (q : ℕ) (s : ℤ) (X Y : A) : Matrix (Fin q) (Fin q) A :=
  if s = 1 then X • (1 : Matrix (Fin q) (Fin q) A) - powMatrix q Y
  else (X * (-1) ^ q) • powMatrix q Y - Y • (1 : Matrix (Fin q) (Fin q) A)

lemma lameMatrix_map {A A' : Type*} [CommRing A] [CommRing A'] (φ : A →+* A') (q : ℕ) (s : ℤ)
    (X Y : A) : (lameMatrix q s X Y).map φ = lameMatrix q s (φ X) (φ Y) := by
  have h1 : ∀ (a : A) (M : Matrix (Fin q) (Fin q) A), (a • M).map φ = φ a • M.map φ := fun a M => by
    ext i j; simp
  rw [lameMatrix, lameMatrix]
  split_ifs
  · rw [Matrix.map_sub _ (map_sub _), h1, powMatrix_map, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [Matrix.map_sub _ (map_sub _), h1, h1, powMatrix_map,
      Matrix.map_one _ (map_zero _) (map_one _)]
    simp

/-- The equation of the Lamé curve of index `s p/q`, `s = ±1`. -/
noncomputable def lamePoly (p q : ℕ) (s : ℤ) : MvPolynomial (Fin 2) ℝ :=
  (lameMatrix q s (MvPolynomial.X 0 ^ p) (MvPolynomial.X 1 ^ p)).det

lemma eval_lamePoly (p q : ℕ) (s : ℤ) (x y : ℝ) :
    MvPolynomial.eval ![x, y] (lamePoly p q s) = (lameMatrix q s (x ^ p) (y ^ p)).det := by
  rw [lamePoly, RingHom.map_det, RingHom.mapMatrix_apply, lameMatrix_map]
  simp

lemma totalDegree_lamePoly (p q : ℕ) (s : ℤ) :
    (lamePoly p q s).totalDegree ≤ if s = 1 then p * q else 2 * (p * q) := by
  have hX : ∀ i : Fin 2, (MvPolynomial.X i ^ p : MvPolynomial (Fin 2) ℝ).totalDegree ≤ p :=
    fun i => by rw [MvPolynomial.totalDegree_X_pow]
  have hone : ∀ (a : MvPolynomial (Fin 2) ℝ) (i j : Fin q), ((a • (1 : Matrix (Fin q) (Fin q)
      (MvPolynomial (Fin 2) ℝ))) i j).totalDegree ≤ a.totalDegree := fun a i j => by
    rw [Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [lamePoly, lameMatrix]
  split_ifs
  · rw [mul_comm]
    refine totalDegree_det_le fun i j => ?_
    rw [Matrix.sub_apply]
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le ((hone _ i j).trans (hX 0))
      ((totalDegree_powMatrix q _ i j).trans (hX 1)))
  · rw [show 2 * (p * q) = q * (2 * p) by ring]
    refine totalDegree_det_le fun i j => ?_
    rw [Matrix.sub_apply]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ((hone _ i j).trans
      ((hX 1).trans (by omega))))
    rw [Matrix.smul_apply, smul_eq_mul]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (MvPolynomial.X 0 ^ p * (-1) ^ q : MvPolynomial (Fin 2) ℝ).totalDegree ≤ p := by
      rcases neg_one_pow_eq_or (MvPolynomial (Fin 2) ℝ) q with h | h
      · rw [h, mul_one]; exact hX 0
      · rw [h, mul_neg_one, MvPolynomial.totalDegree_neg]; exact hX 0
    have h2 := (totalDegree_powMatrix q (MvPolynomial.X 1 ^ p) i j).trans (hX 1)
    omega

lemma lamePoly_ne_zero {p q : ℕ} (hp : 0 < p) (s : ℤ) : lamePoly p q s ≠ 0 := by
  intro h0
  have h : ∀ x y : ℝ, (lameMatrix q s (x ^ p) (y ^ p)).det = 0 := fun x y => by
    rw [← eval_lamePoly, h0, map_zero]
  by_cases hs : s = 1
  · obtain ⟨t, ht, ht'⟩ := (Ioi_infinite (0 : ℝ)).exists_notMem_finite
      (powMatrix q (0 : ℝ)).charpoly.roots.toFinset.finite_toSet
    have ht0 : (0 : ℝ) < t := ht
    refine ht' ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot,
      Matrix.eval_charpoly]
    have h1 := h (t ^ (1 / p : ℝ)) 0
    rw [zero_pow hp.ne', one_div, Real.rpow_inv_natCast_pow ht0.le hp.ne', lameMatrix,
      ite_eq_left hs, Matrix.smul_one_eq_diagonal] at h1
    exact h1
  · have h1 := h 0 1
    rw [zero_pow hp.ne', lameMatrix, ite_eq_right hs, zero_mul, zero_smul, one_pow, one_smul,
      zero_sub, Matrix.det_neg, Matrix.det_one, mul_one] at h1
    exact pow_ne_zero _ (by norm_num) h1

/-- The polynomial vanishes at the points with `x^p = A^{sq}`, `y^p = B^{sq}` for `A + B = 1`. -/
lemma lamePoly_vanishes (p : ℕ) {q : ℕ} (hq : 0 < q) {s : ℤ} (hs : s = 1 ∨ s = -1) {x y A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hAB : A + B = 1) (hx : x ^ p = (A ^ s) ^ q)
    (hy : y ^ p = (B ^ s) ^ q) : MvPolynomial.eval ![x, y] (lamePoly p q s) = 0 := by
  have hv : (fun j : Fin q => (B ^ s) ^ (j : ℕ)) ≠ 0 := fun h => by
    have := congrFun h ⟨0, hq⟩
    simp at this
  rw [eval_lamePoly, hx, hy, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨_, hv, ?_⟩
  rcases hs with rfl | rfl
  · rw [lameMatrix, ite_eq_left rfl, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      powMatrix_mulVec, zpow_one, zpow_one, show 1 - B = A by linarith, sub_self]
  · rw [lameMatrix, ite_eq_right (by norm_num), Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, powMatrix_mulVec, smul_smul, ← sub_smul]
    have : (A ^ (-1 : ℤ)) ^ q * (-1) ^ q * (1 - B ^ (-1 : ℤ)) ^ q - (B ^ (-1 : ℤ)) ^ q = 0 := by
      rw [← mul_pow, ← mul_pow, zpow_neg_one, zpow_neg_one, sub_eq_zero]
      congr 1
      have : A = 1 - B := by linarith
      rw [this] at hA ⊢
      field_simp; ring
    rw [this, zero_smul]

end AstroidTower
