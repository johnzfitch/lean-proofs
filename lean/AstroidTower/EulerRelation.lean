/-
"The Astroid Tower", Proposition 8.4 (the Euler curve is not panalgebraic): the algebra. The curve
itself is in `EulerCurve.lean`.

Along the curve let `t = log (ρ/c)`, `z = e^{iμ}` and `e = e^{iω}`, where `ω` is the polar angle and
`μ` the angle from the radius to the tangent. With the derivation `'` that has `t' = 1` they satisfy
`z' = (1/t - 1) z f` and `e' = f e` with `f = (z² - 1)/(z² + 1)`. `eval₃_eq_zero` shows that no
polynomial except zero vanishes at `(t, z, e)` along an interval.

* `t` and `z` are independent, since `z - 1/z = k t e^{-t}`, and `t` and `e^{-t}` are independent
  (`eq_zero_of_evalEval`).
* From a relation of the lowest degree in `e` one gets by differentiation a relation of a lower
  degree, which has to be zero. So the quotient `g` of two coefficients satisfies `g' = m f g`
  with an integer `m ≠ 0`.
* This equation has no solution `g ≠ 0` in `ℂ(t, z)` (`eq_zero_of_eulerDer`). Expand `g` at `t = ∞`:
  `g = h t^r (1 + k/t + ...)` with rational functions `h`, `k` of `z`. The coefficients of `1` and
  `1/t` in `g'/g = m f` give `h'/h = -m/z` and `k' = r (z² + 1)/(z (z² - 1)) - m/z`, where `'` is
  `d/dz` for `h` and `k`. The derivative of a rational function has no simple poles, so `r = 0` from
  the pole at `1`, and `m = 0` from the pole at `0`.

The derivation is multiplied by `t (z² + 1)`, so that it maps polynomials to polynomials.
-/
import AstroidTower.PanalgebraicClothoid
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Tactic.LinearCombination

namespace AstroidTower

open Polynomial Set Filter Topology

/-! ### The equation `g' = n f g` -/

/-- The derivative of a rational function `U / V` has no simple pole: if it is `R / ((X - ρ) G)`
with `G ρ ≠ 0`, then `R ρ = 0`. -/
lemma residue_eq_zero {U V R G : ℂ[X]} {ρ : ℂ} (hV : V ≠ 0) (hG : G.eval ρ ≠ 0)
    (h : (X - C ρ) * G * (derivative U * V - U * derivative V) = R * V ^ 2) : R.eval ρ = 0 := by
  -- divide `V` by the highest power of `X - ρ`
  obtain ⟨W, hW, hd⟩ := V.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hV ρ
  generalize V.rootMultiplicity ρ = e at hW
  rw [dvd_iff_isRoot, IsRoot.def] at hd
  induction e generalizing U V with
  | zero =>
    have h1 := congrArg (eval ρ) h
    rw [pow_zero, one_mul] at hW
    subst hW
    simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, eval_pow] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right (pow_ne_zero 2 hd)
  | succ e ih =>
    have hX : (X - C ρ : ℂ[X]) ≠ 0 := X_sub_C_ne_zero ρ
    by_cases hU : U.eval ρ = 0
    · -- a common factor cancels
      obtain ⟨U₁, rfl⟩ := dvd_iff_isRoot.2 hU
      obtain ⟨V₁, hV₁⟩ : ∃ V₁, V₁ = (X - C ρ) ^ e * W := ⟨_, rfl⟩
      have hVV : V = (X - C ρ) * V₁ := by rw [hW, hV₁]; ring
      subst hVV
      refine ih (U := U₁) (right_ne_zero_of_mul hV) (mul_left_cancel₀ (pow_ne_zero 2 hX) ?_) hV₁
      simp only [derivative_mul, derivative_sub, derivative_X, derivative_C] at h
      linear_combination h
    · exfalso
      have h1 : G * ((X - C ρ) * (derivative U * W - U * derivative W) -
          U * (((e : ℂ[X]) + 1) * W)) = R * (X - C ρ) ^ (e + 1) * W ^ 2 := by
        refine mul_left_cancel₀ (pow_ne_zero (e + 1) hX) ?_
        rw [hW, derivative_mul, derivative_X_sub_C_pow] at h
        push_cast at h
        rw [map_add, map_natCast, map_one] at h
        linear_combination h
      have h2 := congrArg (eval ρ) h1
      simp only [eval_mul, eval_sub, eval_add, eval_X, eval_C, sub_self, zero_mul, eval_pow,
        eval_natCast, eval_one, zero_sub, ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, mul_neg, neg_eq_zero, mul_eq_zero] at h2
      rcases h2 with h2 | h2 | h2 | h2
      exacts [hG h2, hU h2, Nat.cast_add_one_ne_zero e h2, hd h2]

/-- The comparison of coefficients. Let `g = (a t^r + α t^(r-1) + ...) / (b t^s + β t^(s-1) + ...)`
and `m = r - s`. The hypotheses are the coefficients of the two highest powers of `t` in
`g' = n f g`. In `g = h t^m (1 + k/t + ...)` we have `h = a / b` and `k = α / a - β / b`. -/
lemma index_eq_zero {a α b β : ℂ[X]} {m n : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : X * (derivative a * b - a * derivative b) = -(C n * (a * b)))
    (h2 : C m * (X ^ 2 + 1) * (a * b) + X * (X ^ 2 - 1) * (derivative a * b - a * derivative b) -
      X * (X ^ 2 - 1) *
        (derivative α * b + derivative a * β - derivative β * a - derivative b * α) =
      C n * (X ^ 2 - 1) * (a * β + α * b)) : n = 0 := by
  have hV : a * b ≠ 0 := mul_ne_zero ha hb
  -- the derivative of `α / a - β / b`
  have key : X * (X ^ 2 - 1) * (derivative (α * b - a * β) * (a * b) -
      (α * b - a * β) * derivative (a * b)) =
      (C m * (X ^ 2 + 1) - C n * (X ^ 2 - 1)) * (a * b) ^ 2 := by
    simp only [derivative_sub, derivative_mul]
    linear_combination (-(a * b)) * h2 - (X ^ 2 - 1) * (a * β + α * b - a * b) * h1
  have hm : m = 0 := by
    have h3 := residue_eq_zero (U := α * b - a * β) (ρ := 1) (G := X * (X + 1)) hV (by norm_num)
      (R := C m * (X ^ 2 + 1) - C n * (X ^ 2 - 1)) (by rw [map_one]; linear_combination key)
    norm_num at h3
    exact h3
  have h4 := residue_eq_zero (U := α * b - a * β) (ρ := 0) (G := X ^ 2 - 1) hV (by norm_num)
    (R := C m * (X ^ 2 + 1) - C n * (X ^ 2 - 1)) (by rw [map_zero]; linear_combination key)
  simpa [hm] using h4

/-- The coefficient of a product just below the highest one. -/
lemma coeff_mul_next {A : Type*} [CommRing A] {P Q : A[X]} {p q : ℕ} (hP : P.natDegree ≤ p + 1)
    (hQ : Q.natDegree ≤ q + 1) : (P * Q).coeff (p + q + 1) =
      P.coeff (p + 1) * Q.coeff q + P.coeff p * Q.coeff (q + 1) := by
  have h1 : (P - C (P.coeff (p + 1)) * X ^ (p + 1)).natDegree ≤ p := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    rw [coeff_sub, coeff_C_mul_X_pow]
    rcases eq_or_ne N (p + 1) with rfl | h
    · rw [ite_eq_left rfl, sub_self]
    · rw [ite_eq_right h, sub_zero]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have h2 := coeff_mul_add_eq_of_natDegree_le h1 hQ
  rw [coeff_sub, coeff_C_mul_X_pow, ite_eq_right (by omega), sub_zero, sub_mul, coeff_sub,
    mul_assoc, coeff_C_mul, mul_comm (X ^ (p + 1)), show p + (q + 1) = q + (p + 1) by ring,
    coeff_mul_X_pow] at h2
  rw [show p + q + 1 = q + (p + 1) by ring]
  linear_combination h2

/-! ### The derivation -/

/-- A derivation of the coefficients, applied to each coefficient of a polynomial. -/
noncomputable def coeffDer {A : Type*} [CommRing A] [Algebra ℂ A] (d : Derivation ℂ A A) :
    Derivation ℂ A[X] A[X] :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs

lemma coeff_coeffDer {A : Type*} [CommRing A] [Algebra ℂ A] (d : Derivation ℂ A A) (p : A[X])
    (i : ℕ) : (coeffDer d p).coeff i = d (p.coeff i) := rfl

lemma coeffDer_C {A : Type*} [CommRing A] [Algebra ℂ A] (d : Derivation ℂ A A) (a : A) :
    coeffDer d (C a) = C (d a) := by
  ext i
  rw [coeff_coeffDer, coeff_C, coeff_C]
  split_ifs <;> simp

lemma coeffDer_X {A : Type*} [CommRing A] [Algebra ℂ A] (d : Derivation ℂ A A) :
    coeffDer d (X : A[X]) = 0 := by
  ext i
  rw [coeff_coeffDer, coeff_X, coeff_zero]
  split_ifs <;> simp

/-- The derivation `t (z² + 1) ∂/∂t + (1 - t) z (z² - 1) ∂/∂z` of `ℂ[z][t]`. It is `t (z² + 1)`
times the derivation along the curve, with `t' = 1` and `z' = (1/t - 1) z (z² - 1)/(z² + 1)`. -/
noncomputable def eulerDer : Derivation ℂ ℂ[X][X] ℂ[X][X] :=
  (X * C (X ^ 2 + 1) : ℂ[X][X]) • derivative'.restrictScalars ℂ +
    ((1 - X) * C (X * (X ^ 2 - 1)) : ℂ[X][X]) • coeffDer derivative'

lemma eulerDer_apply (A : ℂ[X][X]) : eulerDer A = X * C (X ^ 2 + 1) * derivative A +
    (1 - X) * C (X * (X ^ 2 - 1)) * coeffDer derivative' A := rfl

lemma coeff_eulerDer (A : ℂ[X][X]) (j : ℕ) : (eulerDer A).coeff (j + 1) =
    (X ^ 2 + 1) * (((j : ℂ[X]) + 1) * A.coeff (j + 1)) +
      X * (X ^ 2 - 1) * derivative (A.coeff (j + 1)) -
      X * (X ^ 2 - 1) * derivative (A.coeff j) := by
  rw [eulerDer_apply, coeff_add, mul_assoc, coeff_X_mul, coeff_C_mul, coeff_derivative, sub_mul,
    sub_mul, coeff_sub, one_mul, mul_assoc X, coeff_X_mul, coeff_C_mul, coeff_C_mul,
    coeff_coeffDer, coeff_coeffDer]
  change _ + (_ * derivative (A.coeff (j + 1)) - _ * derivative (A.coeff j)) = _
  ring

lemma eulerDer_mul_X (A : ℂ[X][X]) :
    eulerDer (A * X) = eulerDer A * X + A * (X * C (X ^ 2 + 1)) := by
  rw [Derivation.leibniz, eulerDer_apply X, coeffDer_X, derivative_X, smul_eq_mul, smul_eq_mul]
  ring

lemma natDegree_eulerDer {A : ℂ[X][X]} {r : ℕ} (h : A.natDegree ≤ r) :
    (eulerDer A).natDegree ≤ r + 1 := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
  rw [coeff_eulerDer, coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < j + 1),
    coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < j)]
  simp

/-- **The equation `g' = n f g` has no solution `g ≠ 0` in `ℂ(t, z)`** for `n ≠ 0`. Here
`g = A / B`, `f = (z² - 1)/(z² + 1)`, and the equation is multiplied by `t (z² + 1) B²`. -/
lemma eq_zero_of_eulerDer {A B : ℂ[X][X]} {n : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (h : B * eulerDer A - A * eulerDer B = C (C n * (X ^ 2 - 1)) * X * (A * B)) : n = 0 := by
  -- multiply `A` and `B` by `t`, so that both have a positive degree
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = X * A := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, B₁ = X * B := ⟨_, rfl⟩
  have h' : B₁ * eulerDer A₁ - A₁ * eulerDer B₁ = X * (C (C n * (X ^ 2 - 1)) * (A₁ * B₁)) := by
    rw [hA₁, hB₁, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul]
    linear_combination X ^ 2 * h
  have hr : A₁.natDegree = A.natDegree + 1 := by rw [hA₁, natDegree_X_mul hA]
  have hs : B₁.natDegree = B.natDegree + 1 := by rw [hB₁, natDegree_X_mul hB]
  generalize A.natDegree = r at hr
  generalize B.natDegree = s at hs
  have ha : A₁.coeff (r + 1) ≠ 0 := by
    rw [← hr, coeff_natDegree, leadingCoeff_ne_zero, hA₁]; exact mul_ne_zero X_ne_zero hA
  have hb : B₁.coeff (s + 1) ≠ 0 := by
    rw [← hs, coeff_natDegree, leadingCoeff_ne_zero, hB₁]; exact mul_ne_zero X_ne_zero hB
  have hA2 : A₁.coeff (r + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hB2 : B₁.coeff (s + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hDA := natDegree_eulerDer hr.le
  have hDB := natDegree_eulerDer hs.le
  have hX : (X ^ 2 - 1 : ℂ[X]) ≠ 0 := X_pow_sub_C_ne_zero two_pos 1
  refine index_eq_zero (α := A₁.coeff r) (β := B₁.coeff s) (m := r - s) ha hb ?_ ?_
  · have h1 := congrArg (fun P => coeff P (r + 1 + (s + 1) + 1)) h'
    simp only [coeff_sub, coeff_X_mul, coeff_C_mul] at h1
    rw [show r + 1 + (s + 1) + 1 = (s + 1) + (r + 1 + 1) by ring,
      coeff_mul_add_eq_of_natDegree_le hs.le hDA,
      show s + 1 + (r + 1 + 1) = (r + 1) + (s + 1 + 1) by ring,
      coeff_mul_add_eq_of_natDegree_le hr.le hDB, coeff_mul_add_eq_of_natDegree_le hr.le hs.le,
      coeff_eulerDer, coeff_eulerDer, hA2, hB2] at h1
    refine mul_left_cancel₀ hX ?_
    simp only [mul_zero, map_zero, zero_add, zero_sub] at h1
    linear_combination -h1
  · have h1 := congrArg (fun P => coeff P (r + (s + 1) + 1)) h'
    simp only [coeff_sub, coeff_X_mul, coeff_C_mul] at h1
    rw [show r + (s + 1) + 1 = s + (r + 1) + 1 by ring, coeff_mul_next hs.le hDA,
      show s + (r + 1) + 1 = r + (s + 1) + 1 by ring, coeff_mul_next hr.le hDB,
      show r + (s + 1) = r + s + 1 by ring, coeff_mul_next hr.le hs.le,
      coeff_eulerDer, coeff_eulerDer, coeff_eulerDer, coeff_eulerDer, hA2, hB2] at h1
    simp only [mul_zero, map_zero, zero_add, zero_sub] at h1
    simp only [map_sub, map_natCast]
    linear_combination h1

/-- The derivation of `ℂ[z][t][e]` that extends `eulerDer` with the value `t (z² - 1) e` at `e`. -/
noncomputable def eulerDer₃ : Derivation ℂ ℂ[X][X][X] ℂ[X][X][X] :=
  coeffDer eulerDer +
    (C (C (X ^ 2 - 1) * X) * X : ℂ[X][X][X]) • derivative'.restrictScalars ℂ

lemma eulerDer₃_apply (H : ℂ[X][X][X]) : eulerDer₃ H = coeffDer eulerDer H +
    C (C (X ^ 2 - 1) * X) * X * derivative H := rfl

lemma coeff_eulerDer₃ (H : ℂ[X][X][X]) (k : ℕ) : (eulerDer₃ H).coeff k =
    eulerDer (H.coeff k) + C (X ^ 2 - 1) * X * ((k : ℂ[X][X]) * H.coeff k) := by
  rw [eulerDer₃_apply, coeff_add, coeff_coeffDer, mul_assoc, coeff_C_mul]
  rcases k with _ | k
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

lemma eulerDer₃_mul_X (H : ℂ[X][X][X]) :
    eulerDer₃ (H * X) = eulerDer₃ H * X + H * (C (C (X ^ 2 - 1) * X) * X) := by
  rw [Derivation.leibniz, eulerDer₃_apply X, coeffDer_X, derivative_X, smul_eq_mul, smul_eq_mul]
  ring

/-! ### Relations along the curve -/

/-- The value at `(t, z, e)` of a polynomial in `ℂ[z][t][e]`. -/
noncomputable def eval₃ (t z e : ℂ) : ℂ[X][X][X] →+* ℂ := eval₂RingHom (evalEvalRingHom z t) e

section relations

variable {t z e : ℝ → ℂ} {κ : ℂ} {x : ℝ}

lemma hasDerivAt_evalEval (ht : HasDerivAt t (κ * (t x * (z x ^ 2 + 1))) x)
    (hz : HasDerivAt z (κ * ((1 - t x) * (z x * (z x ^ 2 - 1)))) x) (A : ℂ[X][X]) :
    HasDerivAt (fun x => A.evalEval (z x) (t x)) (κ * (eulerDer A).evalEval (z x) (t x)) x := by
  induction A using Polynomial.induction_on with
  | C p =>
    have h1 := (p.hasDerivAt (z x)).comp x hz
    simp only [evalEval_C]
    refine h1.congr_deriv ?_
    rw [eulerDer_apply, derivative_C, coeffDer_C]
    simp [evalEval_C]
    ring
  | add p q hp hq =>
    simp only [evalEval_add, map_add, mul_add]
    exact hp.add hq
  | monomial n p h =>
    have h1 := h.mul ht
    rw [pow_succ, ← mul_assoc, eulerDer_mul_X]
    simp only [evalEval_mul _ _ _ X, evalEval_X]
    refine h1.congr_deriv ?_
    simp [evalEval_C]
    ring

lemma hasDerivAt_eval₃ (ht : HasDerivAt t (κ * (t x * (z x ^ 2 + 1))) x)
    (hz : HasDerivAt z (κ * ((1 - t x) * (z x * (z x ^ 2 - 1)))) x)
    (he : HasDerivAt e (κ * (t x * (z x ^ 2 - 1) * e x)) x) (H : ℂ[X][X][X]) :
    HasDerivAt (fun x => eval₃ (t x) (z x) (e x) H)
      (κ * eval₃ (t x) (z x) (e x) (eulerDer₃ H)) x := by
  have e1 : ∀ x A, eval₃ (t x) (z x) (e x) (C A) = A.evalEval (z x) (t x) := fun x A => by
    simp [eval₃]
  have e2 : ∀ x, eval₃ (t x) (z x) (e x) X = e x := fun x => by simp [eval₃]
  induction H using Polynomial.induction_on with
  | C p =>
    have h1 := hasDerivAt_evalEval ht hz p
    rw [eulerDer₃_apply, derivative_C, coeffDer_C, mul_zero, add_zero]
    simp only [e1]
    exact h1
  | add p q hp hq =>
    simp only [map_add, mul_add]
    exact hp.add hq
  | monomial n p h =>
    have h1 := h.mul he
    rw [pow_succ, ← mul_assoc, eulerDer₃_mul_X]
    simp only [map_mul _ _ X, map_add, e2]
    refine h1.congr_deriv ?_
    simp only [map_mul, e1, e2, evalEval_C, evalEval_X]
    simp
    ring

end relations

/-- A polynomial in `t` and `z` is `P + Q z` with polynomials `P`, `Q` in `t` and `w`, if
`z² = k t w z + 1`. -/
lemma exists_reduction (k : ℂ) (A : ℂ[X][X]) : ∃ P Q : MvPolynomial (Fin 2) ℂ, ∀ t w z : ℂ,
    z ^ 2 = k * t * w * z + 1 → A.evalEval z t =
      MvPolynomial.eval ![t, w] P + MvPolynomial.eval ![t, w] Q * z := by
  induction A using Polynomial.induction_on with
  | C p =>
    simp only [evalEval_C]
    induction p using Polynomial.induction_on with
    | C a => exact ⟨MvPolynomial.C a, 0, fun t w z _ => by simp⟩
    | add p q hp hq =>
      obtain ⟨P₁, Q₁, h₁⟩ := hp
      obtain ⟨P₂, Q₂, h₂⟩ := hq
      refine ⟨P₁ + P₂, Q₁ + Q₂, fun t w z h => ?_⟩
      rw [eval_add, h₁ t w z h, h₂ t w z h, map_add, map_add]
      ring
    | monomial n a h₁ =>
      obtain ⟨P, Q, h₁⟩ := h₁
      refine ⟨Q, P + MvPolynomial.C k * MvPolynomial.X 0 * MvPolynomial.X 1 * Q,
        fun t w z h => ?_⟩
      rw [pow_succ, ← mul_assoc, eval_mul_X, h₁ t w z h]
      simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination MvPolynomial.eval ![t, w] Q * h
  | add p q hp hq =>
    obtain ⟨P₁, Q₁, h₁⟩ := hp
    obtain ⟨P₂, Q₂, h₂⟩ := hq
    refine ⟨P₁ + P₂, Q₁ + Q₂, fun t w z h => ?_⟩
    rw [evalEval_add, h₁ t w z h, h₂ t w z h, map_add, map_add]
    ring
  | monomial n a h₁ =>
    obtain ⟨P, Q, h₁⟩ := h₁
    refine ⟨P * MvPolynomial.X 0, Q * MvPolynomial.X 0, fun t w z h => ?_⟩
    rw [pow_succ, ← mul_assoc, evalEval_mul, evalEval_X, h₁ t w z h]
    simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero]
    ring

/-- Let `t` have a derivative that is not zero at a point, and let `z - 1/z = k t e^{-t}` with
`k ≠ 0` near this point. Then `t` and `z` are algebraically independent. The proof: the other root
of `z² = k t w z + 1` is `-1/z`. So the product of the values of `A` at `z` and `-1/z` is a
polynomial in `t` and `w`, and `t` and `w = e^{-t}` are algebraically independent. -/
lemma eq_zero_of_evalEval {k : ℂ} (hk : k ≠ 0) {τ : ℝ → ℝ} {z : ℝ → ℂ} {τ' x₁ : ℝ}
    (hτ : HasDerivAt τ τ' x₁) (hτ' : τ' ≠ 0)
    (hz : ∀ᶠ x in 𝓝 x₁, z x ^ 2 = k * τ x * Complex.exp (-τ x) * z x + 1) {A : ℂ[X][X]}
    (hA : ∀ᶠ x in 𝓝 x₁, A.evalEval (z x) (τ x) = 0) : A = 0 := by
  obtain ⟨P, Q, hPQ⟩ := exists_reduction k A
  -- the norm, a polynomial in `t` and `w = e^{-t}`
  set N : MvPolynomial (Fin 2) ℂ := P ^ 2 +
    MvPolynomial.C k * MvPolynomial.X 0 * MvPolynomial.X 1 * P * Q - Q ^ 2 with hN
  have hNval : ∀ t w z : ℂ, z ≠ 0 → z ^ 2 = k * t * w * z + 1 →
      MvPolynomial.eval ![t, w] N = A.evalEval z t * A.evalEval (-z⁻¹) t := by
    intro t w z hz0 h
    rw [hPQ t w z h, hPQ t w (-z⁻¹) (by field_simp; linear_combination -h), hN]
    simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    linear_combination (-(MvPolynomial.eval ![t, w] P * MvPolynomial.eval ![t, w] Q)) * h
  have hN0 : N = 0 := by
    refine eq_zero_of_periodic (U := univ) isPreconnected_univ isOpen_univ
      (c := 2 * Real.pi * Complex.I) Complex.two_pi_I_ne_zero (fun _ _ => mem_univ _)
      (f := fun z => Complex.exp (-z)) (fun z _ => by fun_prop) (fun z _ => ?_) ?_
      (z₀ := (τ x₁ : ℂ)) (mem_univ _) (frequently_of_eventually hτ hτ' ?_)
    · rw [neg_add, ← sub_eq_add_neg, Complex.exp_periodic.sub_eq]
    · refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono fun w hw => ?_
      refine ⟨-Complex.log w, mem_univ _, ?_⟩
      simp only [neg_neg]
      exact Complex.exp_log hw.2
    · filter_upwards [hz, hA] with x h1 h2
      have h3 : z x ≠ 0 := fun h0 => by simp [h0] at h1
      rw [hNval _ _ _ h3 h1, h2, zero_mul]
  -- so for `t ≠ 0` the polynomial vanishes at `z` or at `-1/z`
  have h1 : ∀ t z : ℂ, t ≠ 0 → z ≠ 0 → A.evalEval z t = 0 ∨ A.evalEval (-z⁻¹) t = 0 := by
    intro t z ht hz0
    have h2 := hNval t ((z - z⁻¹) / (k * t)) z hz0 (by field_simp; ring)
    rw [hN0, map_zero] at h2
    exact mul_eq_zero.1 h2.symm
  have h2 : ∀ t : ℂ, t ≠ 0 → A.eval (C t) = 0 := by
    intro t ht
    have h3 : ({z : ℂ | A.evalEval z t = 0} ∪ {z : ℂ | A.evalEval (-z⁻¹) t = 0}).Infinite :=
      (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono fun z hz => h1 t z ht hz.2
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    rcases Set.infinite_union.1 h3 with h4 | h4
    · exact h4
    · refine (h4.image (f := fun z => -z⁻¹) fun a _ b _ h => ?_).mono ?_
      · exact inv_injective (neg_injective h)
      · rintro _ ⟨z, hz, rfl⟩
        exact hz
  refine Polynomial.eq_zero_of_infinite_isRoot A ?_
  refine ((Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).image (f := C)
    C_injective.injOn).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact h2 t ht.2

/-- **`t`, `z` and `e` are algebraically independent.** On an interval let `τ`, `e` and `z² + 1`
have no zeros, and let `τ' = δ ≠ 0`, `z' = δ (1/τ - 1) z (z² - 1)/(z² + 1)`,
`e' = δ e (z² - 1)/(z² + 1)` and `z - 1/z = k τ e^{-τ}` with `k ≠ 0`. Then no polynomial except zero
vanishes at `(τ, z, e)` for all points of the interval. -/
theorem eval₃_eq_zero {k : ℂ} (hk : k ≠ 0) {τ δ : ℝ → ℝ} {z e : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hδ : ∀ x ∈ Ioo a b, δ x ≠ 0) (hτ0 : ∀ x ∈ Ioo a b, τ x ≠ 0) (he0 : ∀ x ∈ Ioo a b, e x ≠ 0)
    (hz0 : ∀ x ∈ Ioo a b, z x ^ 2 + 1 ≠ 0) (hτ : ∀ x ∈ Ioo a b, HasDerivAt τ (δ x) x)
    (hz : ∀ x ∈ Ioo a b, HasDerivAt z
      (δ x * ((1 - τ x) * (z x * (z x ^ 2 - 1))) / (τ x * (z x ^ 2 + 1))) x)
    (he : ∀ x ∈ Ioo a b, HasDerivAt e (δ x * ((z x ^ 2 - 1) * e x) / (z x ^ 2 + 1)) x)
    (hk' : ∀ x ∈ Ioo a b, z x ^ 2 = k * τ x * Complex.exp (-τ x) * z x + 1) (H : ℂ[X][X][X])
    (hH : ∀ x ∈ Ioo a b, eval₃ (τ x) (z x) (e x) H = 0) : H = 0 := by
  have hnhds : ∀ x ∈ Ioo a b, Ioo a b ∈ 𝓝 x := fun x hx => isOpen_Ioo.mem_nhds hx
  -- the derivative of a relation is a relation
  have hder : ∀ H : ℂ[X][X][X], (∀ x ∈ Ioo a b, eval₃ (τ x) (z x) (e x) H = 0) →
      ∀ x ∈ Ioo a b, eval₃ (τ x) (z x) (e x) (eulerDer₃ H) = 0 := by
    intro H hH x hx
    have h0 : (τ x : ℂ) ≠ 0 := by exact_mod_cast hτ0 x hx
    have h1 := hz0 x hx
    have h2 := hasDerivAt_eval₃ (t := fun x => (τ x : ℂ)) (z := z) (e := e)
      (κ := δ x / (τ x * (z x ^ 2 + 1))) (x := x)
      ((hτ x hx).ofReal_comp.congr_deriv (by field_simp))
      ((hz x hx).congr_deriv (by ring)) ((he x hx).congr_deriv (by field_simp)) H
    have h3 := h2.unique ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hnhds x hx) hH))
    refine (mul_eq_zero.1 h3).resolve_left (div_ne_zero ?_ (mul_ne_zero h0 h1))
    exact_mod_cast hδ x hx
  suffices key : ∀ n : ℕ, ∀ H : ℂ[X][X][X], H.degree < n →
      (∀ x ∈ Ioo a b, eval₃ (τ x) (z x) (e x) H = 0) → H = 0 from
    key (H.natDegree + 1) H
      (degree_le_natDegree.trans_lt (by exact_mod_cast H.natDegree.lt_succ_self)) hH
  intro n
  induction n with
  | zero =>
    intro H hdeg _
    simpa using hdeg
  | succ n ih =>
    intro H hdeg hH
    rw [degree_lt_iff_coeff_zero] at hdeg
    by_cases hh : H.coeff n = 0
    · refine ih H ((degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_) hH
      rcases hm.eq_or_lt with rfl | hm
      exacts [hh, hdeg m hm]
    exfalso
    -- the smaller relation
    have h1 : C (H.coeff n) * eulerDer₃ H - C (eulerDer (H.coeff n) +
        C (X ^ 2 - 1) * X * ((n : ℂ[X][X]) * H.coeff n)) * H = 0 := by
      refine ih _ ((degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_) fun x hx => ?_
      · rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_eulerDer₃]
        rcases hm.eq_or_lt with rfl | hm
        · ring
        · rw [hdeg m hm]; simp
      · rw [map_sub, map_mul, map_mul, hH x hx, hder H hH x hx, mul_zero, mul_zero, sub_zero]
    -- the other coefficients are zero
    have h2 : ∀ j < n, H.coeff j = 0 := by
      intro j hj
      by_contra h0
      have h3 := congrArg (fun P => coeff P j) h1
      simp only [coeff_sub, coeff_C_mul, coeff_eulerDer₃, coeff_zero] at h3
      have h4 := eq_zero_of_eulerDer (n := (n - j : ℂ)) h0 hh (by
        simp only [map_mul, map_sub, map_natCast] at h3 ⊢
        linear_combination h3)
      exact hj.ne' (by exact_mod_cast sub_eq_zero.1 h4)
    have h3 : H = C (H.coeff n) * X ^ n := by
      ext1 j
      rw [coeff_C_mul_X_pow]
      split_ifs with h
      · rw [h]
      · rcases lt_or_gt_of_ne h with h | h
        exacts [h2 j h, hdeg j h]
    -- a relation without `e`
    obtain ⟨x₁, hx₁⟩ := nonempty_Ioo.2 hab
    refine hh (eq_zero_of_evalEval hk (hτ x₁ hx₁) (hδ x₁ hx₁)
      (Filter.eventually_of_mem (hnhds x₁ hx₁) hk')
      (Filter.eventually_of_mem (hnhds x₁ hx₁) fun x hx => ?_))
    have h4 := hH x hx
    rw [h3, map_mul, map_pow] at h4
    simp only [eval₃, coe_eval₂RingHom, eval₂_C, eval₂_X] at h4
    exact (mul_eq_zero.1 h4).resolve_right (pow_ne_zero _ (he0 x hx))

/-! ### From a relation between `ρ e`, `ρ / e` and `e z` to a relation between `t`, `z` and `e` -/

/-- With `ρ = l t z / (z² - 1)`, a polynomial in `ρ e`, `ρ / e` and `e z` becomes a polynomial in
`t`, `z` and `e` after multiplication with a power of `(z² - 1) e`. -/
lemma exists_cleared₃ (l : ℂ) (G : MvPolynomial (Fin 3) ℂ) : ∃ (n : ℕ) (H : ℂ[X][X][X]),
    ∀ t z e : ℂ, z ^ 2 - 1 ≠ 0 → e ≠ 0 → eval₃ t z e H = ((z ^ 2 - 1) * e) ^ n *
      MvPolynomial.eval ![l * t * z / (z ^ 2 - 1) * e, l * t * z / (z ^ 2 - 1) / e, e * z] G := by
  obtain ⟨Z, hZ⟩ : ∃ Z : ℂ[X][X][X], ∀ t z e, eval₃ t z e Z = z := ⟨C (C X), by simp [eval₃]⟩
  obtain ⟨T, hT⟩ : ∃ T : ℂ[X][X][X], ∀ t z e, eval₃ t z e T = t := ⟨C X, by simp [eval₃]⟩
  obtain ⟨E, hE⟩ : ∃ E : ℂ[X][X][X], ∀ t z e, eval₃ t z e E = e := ⟨X, by simp [eval₃]⟩
  have hC : ∀ a t z e : ℂ, eval₃ t z e (C (C (C a))) = a := by simp [eval₃]
  induction G using MvPolynomial.induction_on with
  | C a => exact ⟨0, C (C (C a)), fun t z e _ _ => by simp [hC]⟩
  | add p q hp hq =>
    obtain ⟨n, H, hH⟩ := hp
    obtain ⟨m, K, hK⟩ := hq
    refine ⟨n + m, ((Z ^ 2 - 1) * E) ^ m * H + ((Z ^ 2 - 1) * E) ^ n * K, fun t z e h h' => ?_⟩
    simp only [map_add, map_sub, map_mul, map_pow, map_one, hZ, hE, hH t z e h h', hK t z e h h']
    ring
  | mul_X p i hp =>
    obtain ⟨n, H, hH⟩ := hp
    fin_cases i
    · refine ⟨n + 1, H * (C (C (C l)) * T * Z * E ^ 2), fun t z e h h' => ?_⟩
      simp only [map_mul, map_pow, hC, hZ, hT, hE, hH t z e h h', MvPolynomial.eval_X,
        Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · refine ⟨n + 1, H * (C (C (C l)) * T * Z), fun t z e h h' => ?_⟩
      simp only [map_mul, hC, hZ, hT, hH t z e h h', MvPolynomial.eval_X,
        Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
      ring
    · refine ⟨n + 1, H * ((Z ^ 2 - 1) * E * (E * Z)), fun t z e h h' => ?_⟩
      simp only [map_sub, map_mul, map_pow, map_one, hZ, hE, hH t z e h h', MvPolynomial.eval_X,
        Fin.reduceFinMk, Matrix.cons_val]
      ring

/-- The substitution does not lose a polynomial. -/
lemma eq_zero_of_cleared₃ {l : ℂ} (hl : l ≠ 0) {G : MvPolynomial (Fin 3) ℂ}
    (h : ∀ t z e : ℂ, z ^ 2 - 1 ≠ 0 → e ≠ 0 → MvPolynomial.eval
      ![l * t * z / (z ^ 2 - 1) * e, l * t * z / (z ^ 2 - 1) / e, e * z] G = 0) : G = 0 := by
  have h1 : ∀ u v w : ℂ, u ≠ 0 → v ≠ 0 → w ≠ 0 → v * w ^ 2 - u ≠ 0 →
      MvPolynomial.eval ![u, v, w] G = 0 := by
    intro u v w hu hv hw huv
    obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (u / v) two_pos
    have he0 : e ≠ 0 := by
      rintro rfl
      exact div_ne_zero hu hv (by rw [← he]; norm_num)
    have he' : v * e ^ 2 = u := by rw [he]; field_simp
    have hz : (w / e) ^ 2 - 1 ≠ 0 := by
      intro h0
      refine huv ?_
      field_simp at h0
      rw [← he']
      linear_combination v * h0
    have hz0 : w / e ≠ 0 := div_ne_zero hw he0
    have e3 : e * (w / e) = w := by field_simp
    generalize w / e = z at hz hz0 e3
    have h2 := h (v * e * (z ^ 2 - 1) / (l * z)) z e hz he0
    have e0 : l * (v * e * (z ^ 2 - 1) / (l * z)) * z / (z ^ 2 - 1) = v * e := by field_simp
    have e1 : v * e * e = u := by rw [← he']; ring
    have e2 : v * e / e = v := by field_simp
    rwa [e0, e1, e2, e3] at h2
  set K : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 *
    (MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 0) with hK
  have hKv : ∀ u v w : ℂ, MvPolynomial.eval ![u, v, w] K = u * v * w * (v * w ^ 2 - u) := by
    intro u v w
    simp [hK]
  have h2 : K * G = 0 := by
    refine MvPolynomial.funext fun v => ?_
    have e : v = ![v 0, v 1, v 2] := by
      funext i; fin_cases i <;> rfl
    rw [map_mul, map_zero]
    by_cases hz : MvPolynomial.eval v K = 0
    · rw [hz, zero_mul]
    · have h3 := hz
      rw [e, hKv] at h3
      simp only [mul_eq_zero, not_or] at h3
      rw [e, h1 _ _ _ h3.1.1.1 h3.1.1.2 h3.1.2 h3.2, mul_zero]
  refine (mul_eq_zero.1 h2).resolve_left fun h3 => ?_
  have h4 := hKv 1 1 2
  rw [h3, map_zero] at h4
  norm_num at h4

end AstroidTower
