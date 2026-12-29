/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Theorem 6.25 and Corollary 6.27: the algebra of three complex numbers of modulus one with the
product one.

For `w₁ w₂ w₃ = 1`, `|w_k| = 1`, put `x = w₁ + w₂ + w₃`; then `x̄ = w₁⁻¹ + w₂⁻¹ + w₃⁻¹`. The
products of the numbers `|1 + w_k|²`, `|1 + w_i w̄_j|²`, `|w_k - 1|²` and `|w_i w̄_j - 1|²` are
polynomials in `x` and `x̄`. The power sums `p_m = Σ w_k^m` satisfy `p_m = x p_{m-1} - x̄ p_{m-2} +
p_{m-3}`, and `p_m p̄_m` and `p_m + p̄_m` are polynomials with integer coefficients in the two real
numbers `s = x + x̄` and `r = x x̄`.
-/
import AlbertPairChannels.Torus
import Mathlib.Algebra.MvPolynomial.Eval

namespace AlbertPairChannels

open Finset
open scoped ComplexConjugate

variable {w : Fin 3 → ℂ}

/-- The discriminant `Δ(x, y) = x²y² - 4x³ - 4y³ + 18xy - 27` of `T³ - xT² + yT - 1`. -/
def discr3 (x y : ℂ) : ℂ := x ^ 2 * y ^ 2 - 4 * x ^ 3 - 4 * y ^ 3 + 18 * x * y - 27

/-- The conjugates are the products of the other two numbers. -/
lemma IsTor.conj_eq (h : IsTor w) :
    conj (w 0) = w 1 * w 2 ∧ conj (w 1) = w 2 * w 0 ∧ conj (w 2) = w 0 * w 1 := by
  have h0 := h.1 0
  have h1 := h.1 1
  have h2 := h.1 2
  have h3 := h.2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (w 1 * w 2) * h0 - conj (w 0) * h3
  · linear_combination (w 2 * w 0) * h1 - conj (w 1) * h3
  · linear_combination (w 0 * w 1) * h2 - conj (w 2) * h3

/-- The sum of the eigenvalues. -/
def sw (w : Fin 3 → ℂ) : ℂ := ∑ k, w k

lemma sw_eq (w : Fin 3 → ℂ) : sw w = w 0 + w 1 + w 2 := Fin.sum_univ_three _

lemma IsTor.conj_sw (h : IsTor w) : conj (sw w) = w 1 * w 2 + w 2 * w 0 + w 0 * w 1 := by
  rw [sw_eq, map_add, map_add, h.conj_eq.1, h.conj_eq.2.1, h.conj_eq.2.2]

/-- `x̄ = w₁⁻¹ + w₂⁻¹ + w₃⁻¹`. -/
lemma IsTor.conj_sw_inv (h : IsTor w) : conj (sw w) = ∑ k, (w k)⁻¹ := by
  rw [sw, map_sum]
  exact sum_congr rfl fun k _ => eq_inv_of_mul_eq_one_right (h.1 k)

/-- `∏ |1 + w_k|² = (2 + x + x̄)²`. -/
lemma IsTor.prod_one_add (h : IsTor w) :
    ((∏ k, Complex.normSq (1 + w k) : ℝ) : ℂ) = (2 + sw w + conj (sw w)) ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := h.conj_eq
  have h3 := h.2
  rw [Fin.prod_univ_three]
  push_cast
  rw [← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj, h.conj_sw, sw_eq]
  simp only [map_add, map_one, h0, h1, h2]
  generalize w 0 = a at *; generalize w 1 = b at *; generalize w 2 = c at *
  have e1 : (1 + a) * (1 + b) * (1 + c) = 2 + (a + b + c) + (b * c + c * a + a * b) := by
    linear_combination h3
  have e2 : (1 + b * c) * (1 + c * a) * (1 + a * b) =
      2 + (a + b + c) + (b * c + c * a + a * b) := by
    linear_combination (a * b * c + 1 + a + b + c) * h3
  calc _ = ((1 + a) * (1 + b) * (1 + c)) * ((1 + b * c) * (1 + c * a) * (1 + a * b)) := by ring
    _ = _ := by rw [e1, e2]; ring

/-- `∏ |w_k - 1|² = -(x - x̄)²`. -/
lemma IsTor.prod_sub_one (h : IsTor w) :
    ((∏ k, Complex.normSq (w k - 1) : ℝ) : ℂ) = -(sw w - conj (sw w)) ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := h.conj_eq
  have h3 := h.2
  rw [Fin.prod_univ_three]
  push_cast
  rw [← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj, h.conj_sw, sw_eq]
  simp only [map_sub, map_one, h0, h1, h2]
  generalize w 0 = a at *; generalize w 1 = b at *; generalize w 2 = c at *
  have e1 : (a - 1) * (b - 1) * (c - 1) = (a + b + c) - (b * c + c * a + a * b) := by
    linear_combination h3
  have e2 : (b * c - 1) * (c * a - 1) * (a * b - 1) =
      -((a + b + c) - (b * c + c * a + a * b)) := by
    linear_combination (a * b * c + 1 - a - b - c) * h3
  calc _ = ((a - 1) * (b - 1) * (c - 1)) * ((b * c - 1) * (c * a - 1) * (a * b - 1)) := by ring
    _ = _ := by rw [e1, e2]; ring

/-- `|u v̄ + ε|² = |u + ε v|²` in the form that is used below. -/
lemma IsTor.normSq_ratio (h : IsTor w) (i j : Fin 3) (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    (Complex.normSq (w i * conj (w j) + ε) : ℂ) =
      ε * (w i + ε * w j) ^ 2 * (conj (w i) * conj (w j)) := by
  have hi := h.1 i
  have hj := h.1 j
  rw [← Complex.mul_conj, map_add, map_mul, Complex.conj_conj]
  rcases hε with rfl | rfl
  · rw [map_one]
    linear_combination (-(w i * conj (w j)) - w j * conj (w j)) * hi +
      (-(conj (w i) * w j) - 1) * hj
  · rw [map_neg, map_one]
    linear_combination (w i * conj (w j) - w j * conj (w j)) * hi +
      (conj (w i) * w j - 1) * hj

lemma IsTor.prod_conj (h : IsTor w) : conj (w 0) * conj (w 1) * conj (w 2) = 1 := by
  rw [← map_mul, ← map_mul, h.2, map_one]

/-- `∏ |1 + w_i w̄_j|² = (x x̄ - 1)²`, the product over the three pairs. -/
lemma IsTor.prod_one_add_ratio (h : IsTor w) :
    ((∏ k, Complex.normSq (1 + w (k + 1) * conj (w (k + 2))) : ℝ) : ℂ) =
      (sw w * conj (sw w) - 1) ^ 2 := by
  have h3 := h.2
  have h4 := h.prod_conj
  have e : ∀ i j, (Complex.normSq (1 + w i * conj (w j)) : ℂ) =
      (w i + w j) ^ 2 * (conj (w i) * conj (w j)) := fun i j => by
    rw [add_comm, h.normSq_ratio i j 1 (Or.inl rfl)]; ring
  rw [Fin.prod_univ_three]
  push_cast
  rw [e, e, e, h.conj_sw, sw_eq]
  change (w 1 + w 2) ^ 2 * (conj (w 1) * conj (w 2)) * ((w 2 + w 0) ^ 2 *
    (conj (w 2) * conj (w 0))) * ((w 0 + w 1) ^ 2 * (conj (w 0) * conj (w 1))) = _
  have e1 : (w 1 + w 2) * (w 2 + w 0) * (w 0 + w 1) =
      (w 0 + w 1 + w 2) * (w 1 * w 2 + w 2 * w 0 + w 0 * w 1) - 1 := by
    linear_combination -h3
  rw [← e1]
  linear_combination ((w 1 + w 2) * (w 2 + w 0) * (w 0 + w 1)) ^ 2 *
    (conj (w 0) * conj (w 1) * conj (w 2) + 1) * h4

/-- `∏ |w_i w̄_j - 1|² = -Δ(x, x̄)`, the product over the three pairs. -/
lemma IsTor.prod_ratio_sub_one (h : IsTor w) :
    ((∏ k, Complex.normSq (w (k + 1) * conj (w (k + 2)) - 1) : ℝ) : ℂ) =
      -discr3 (sw w) (conj (sw w)) := by
  have h3 := h.2
  have h4 := h.prod_conj
  have e : ∀ i j, (Complex.normSq (w i * conj (w j) - 1) : ℂ) =
      -(w i - w j) ^ 2 * (conj (w i) * conj (w j)) := fun i j => by
    rw [sub_eq_add_neg, h.normSq_ratio i j (-1) (Or.inr rfl)]; ring
  rw [Fin.prod_univ_three]
  push_cast
  rw [e, e, e, h.conj_sw, sw_eq, discr3]
  change -(w 1 - w 2) ^ 2 * (conj (w 1) * conj (w 2)) * (-(w 2 - w 0) ^ 2 *
    (conj (w 2) * conj (w 0))) * (-(w 0 - w 1) ^ 2 * (conj (w 0) * conj (w 1))) = _
  -- the discriminant of a cubic with the roots `w₁, w₂, w₃`
  generalize conj (w 0) = a' at *; generalize conj (w 1) = b' at *; generalize conj (w 2) = c' at *
  generalize w 0 = a at *; generalize w 1 = b at *; generalize w 2 = c at *
  obtain ⟨n, hn⟩ : ∃ n, n = a * b * c := ⟨_, rfl⟩
  have e1 : ((b - c) * (c - a) * (a - b)) ^ 2 =
      (a + b + c) ^ 2 * (b * c + c * a + a * b) ^ 2 - 4 * (a + b + c) ^ 3 * n -
        4 * (b * c + c * a + a * b) ^ 3 +
        18 * (a + b + c) * (b * c + c * a + a * b) * n - 27 * n ^ 2 := by
    rw [hn]; ring
  rw [hn, h3] at e1
  linear_combination -e1 - ((b - c) * (c - a) * (a - b)) ^ 2 * (a' * b' * c' + 1) * h4

/-! ### Power sums -/

/-- The power sums. -/
def psum (w : Fin 3 → ℂ) (m : ℕ) : ℂ := ∑ k, w k ^ m

/-- **Corollary 6.27**, the recurrence `p_m = x p_{m-1} - x̄ p_{m-2} + p_{m-3}`. -/
lemma IsTor.psum_rec (h : IsTor w) (m : ℕ) :
    psum w (m + 3) = sw w * psum w (m + 2) - conj (sw w) * psum w (m + 1) + psum w m := by
  have h3 := h.2
  have e : ∀ k, w k ^ 3 = sw w * w k ^ 2 - conj (sw w) * w k + 1 := fun k => by
    rw [h.conj_sw, sw_eq]
    fin_cases k
    · change w 0 ^ 3 = _ * w 0 ^ 2 - _ * w 0 + 1
      linear_combination h3
    · change w 1 ^ 3 = _ * w 1 ^ 2 - _ * w 1 + 1
      linear_combination h3
    · change w 2 ^ 3 = _ * w 2 ^ 2 - _ * w 2 + 1
      linear_combination h3
  simp only [psum, mul_sum]
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [pow_add, e]; ring

lemma psum_zero (w : Fin 3 → ℂ) : psum w 0 = 3 := by simp [psum]
lemma psum_one (w : Fin 3 → ℂ) : psum w 1 = sw w := by simp [psum, sw]

lemma IsTor.psum_two (h : IsTor w) : psum w 2 = sw w ^ 2 - 2 * conj (sw w) := by
  rw [h.conj_sw, sw_eq, psum, Fin.sum_univ_three]; ring

open MvPolynomial in
/-- The coordinates `(A, B)` of `p_m = A + B x` over the ring `ℤ[s, r]`; here `X 0 = s` and
`X 1 = r`. -/
noncomputable def psAB : ℕ → MvPolynomial (Fin 2) ℤ × MvPolynomial (Fin 2) ℤ
  | 0 => (3, 0)
  | 1 => (0, 1)
  | 2 => (-X 1 - 2 * X 0, X 0 + 2)
  | m + 3 =>
    let P := psAB (m + 2)
    let Q := psAB (m + 1)
    let R := psAB m
    (-X 1 * P.2 - (X 0 * Q.1 + X 1 * Q.2) + R.1, P.1 + X 0 * P.2 + Q.1 + R.2)

/-- The integer polynomial in `s` and `r` that gives the trace of the `m`-th power. -/
noncomputable def trPoly (m : ℕ) : MvPolynomial (Fin 2) ℤ :=
  (psAB m).1 ^ 2 + (psAB m).1 * (psAB m).2 * MvPolynomial.X 0 +
    (psAB m).2 ^ 2 * MvPolynomial.X 1 + 3 * (2 * (psAB m).1 + (psAB m).2 * MvPolynomial.X 0)

lemma IsTor.psum_eq (h : IsTor w) (m : ℕ) : psum w m =
    MvPolynomial.aeval ![sw w + conj (sw w), sw w * conj (sw w)] (psAB m).1 +
      MvPolynomial.aeval ![sw w + conj (sw w), sw w * conj (sw w)] (psAB m).2 * sw w := by
  induction m using psAB.induct with
  | case1 => rw [psum_zero]; simp [psAB]
  | case2 => rw [psum_one]; simp [psAB]
  | case3 => rw [h.psum_two]; simp [psAB]; ring
  | case4 m ih1 ih2 ih3 =>
    rw [h.psum_rec, ih1, ih2, ih3]
    simp [psAB]
    ring

/-- `s = x + x̄` as a real number. -/
def sR (w : Fin 3 → ℂ) : ℝ := 2 * (sw w).re

/-- `r = x x̄` as a real number. -/
def rR (w : Fin 3 → ℂ) : ℝ := Complex.normSq (sw w)

lemma sR_eq (w : Fin 3 → ℂ) : (sR w : ℂ) = sw w + conj (sw w) := by
  rw [Complex.add_conj]; rfl

lemma rR_eq (w : Fin 3 → ℂ) : (rR w : ℂ) = sw w * conj (sw w) := by
  rw [Complex.mul_conj]; rfl

/-- **Corollary 6.27**: `|p_m|² + 6 Re p_m` is a polynomial with integer coefficients in `s` and
`r`. -/
theorem IsTor.trPoly_eq (h : IsTor w) (m : ℕ) :
    Complex.normSq (psum w m) + 6 * (psum w m).re =
      MvPolynomial.aeval ![sR w, rR w] (trPoly m) := by
  have e : ∀ P : MvPolynomial (Fin 2) ℤ,
      MvPolynomial.aeval ![sw w + conj (sw w), sw w * conj (sw w)] P =
        ((MvPolynomial.aeval ![sR w, rR w] P : ℝ) : ℂ) := fun P => by
    have h1 : (![sw w + conj (sw w), sw w * conj (sw w)] : Fin 2 → ℂ) =
        fun i => ((![sR w, rR w] i : ℝ) : ℂ) := by
      funext i; fin_cases i
      · exact (sR_eq w).symm
      · exact (rR_eq w).symm
    rw [h1]
    have := MvPolynomial.aeval_algebraMap_apply (A := ℝ) (B := ℂ) ![sR w, rR w] P
    exact this
  have h1 := h.psum_eq m
  rw [e, e] at h1
  obtain ⟨A, hA⟩ : ∃ A, A = MvPolynomial.aeval ![sR w, rR w] (psAB m).1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = MvPolynomial.aeval ![sR w, rR w] (psAB m).2 := ⟨_, rfl⟩
  rw [← hA, ← hB] at h1
  have h2 : MvPolynomial.aeval ![sR w, rR w] (trPoly m) =
      A ^ 2 + A * B * sR w + B ^ 2 * rR w + 3 * (2 * A + B * sR w) := by
    rw [trPoly, hA, hB]; simp
  rw [h2, h1, sR, rR, Complex.normSq_apply, Complex.normSq_apply]
  simp
  ring

/-- **Corollary 6.27**: `|p₁|² + 6 Re p₁ = r + 3 s`, and the value `|p₂|² + 6 Re p₂`. -/
lemma IsTor.trPoly_small (h : IsTor w) :
    Complex.normSq (psum w 1) + 6 * (psum w 1).re = rR w + 3 * sR w ∧
    Complex.normSq (psum w 2) + 6 * (psum w 2).re = (rR w + 3 * sR w) ^ 2 -
      2 * (rR w + 3 * sR w) - 2 * sR w ^ 2 * (sR w + 3) := by
  rw [h.trPoly_eq, h.trPoly_eq]
  constructor
  · simp [trPoly, psAB]
  · simp [trPoly, psAB]; ring

end AlbertPairChannels
