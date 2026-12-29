/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Theorem 6.25 and Corollary 6.27: the scalar test for strong regularity and the traces of the powers
of the compact factor.

With `x = w₁ + w₂ + w₃` and `y = x̄` the numbers `det(1 + 𝒰)` and `e₂₄(𝒰 - 1)` are
`8 (2 + x + y)⁶ (xy - 1)²` and `(x - y)⁶ Δ(x, y)`. The operator is strongly regular exactly if
`(x - y)(x + y + 2) Δ(x, y) ≠ 0`. The formulas hold for every pair of `Ω × Ω`.
-/
import AlbertPairChannels.AdjointSpectrum
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Taylor

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open Matrix
open scoped RealInnerProductSpace ComplexConjugate

variable {q K : J} {w : Fin 3 → ℂ}

/-! ### The two determinants -/

/-- **Theorem 6.25**, the first formula: `det(1 + 𝒰) = 8 (2 + x + y)⁶ (xy - 1)²`. -/
theorem det_one_add_Uc (h : PolarEig q K w) :
    ((LinearMap.det (1 + F4.toEnd (Uc q K)) : ℝ) : ℂ) =
      8 * (2 + sw w + conj (sw w)) ^ 6 * (sw w * conj (sw w) - 1) ^ 2 := by
  rw [h.hasSpec.det_one_add]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, h.isTor.prod_one_add_ratio,
    h.isTor.prod_one_add]
  push_cast; ring

/-- **Theorem 6.25**, the second formula: `e₂₄(𝒰 - 1) = (x - y)⁶ Δ(x, y)`. -/
theorem e24_Uc (h : PolarEig q K w) :
    ((e24 (F4.toEnd (Uc q K)) : ℝ) : ℂ) =
      (sw w - conj (sw w)) ^ 6 * discr3 (sw w) (conj (sw w)) := by
  rw [h.hasSpec.e24]
  rw [Complex.ofReal_mul, Complex.ofReal_pow, h.isTor.prod_ratio_sub_one, h.isTor.prod_sub_one]
  ring

/-- `|1 + e^{2πi r}|² = 4 cos²(π r)`. -/
lemma normSq_one_add_exp (r : ℝ) :
    Complex.normSq (1 + Complex.exp ((2 * Real.pi * r : ℝ) * Complex.I)) =
      4 * Real.cos (Real.pi * r) ^ 2 := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im]
  have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * r)
  have h2 : Real.cos (2 * Real.pi * r) = 2 * Real.cos (Real.pi * r) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  linear_combination h1 + 2 * h2

/-- `|e^{2πi r} - 1|² = 4 sin²(π r)`. -/
lemma normSq_exp_sub_one (r : ℝ) :
    Complex.normSq (Complex.exp ((2 * Real.pi * r : ℝ) * Complex.I) - 1) =
      4 * Real.sin (Real.pi * r) ^ 2 := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im,
    Complex.sub_re, Complex.sub_im]
  have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * r)
  have h2 : Real.cos (2 * Real.pi * r) = 2 * Real.cos (Real.pi * r) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have h3 := Real.sin_sq_add_cos_sq (Real.pi * r)
  linear_combination h1 - 2 * h2 - 4 * h3

/-- **Theorem 6.25**, the trigonometric form of `det(1 + 𝒰)`. -/
theorem det_one_add_Uc_cos {t : Fin 3 → ℝ} (h : PolarEig q K (tor t)) :
    LinearMap.det (1 + F4.toEnd (Uc q K)) = 2 ^ 27 * (∏ k, Real.cos (Real.pi * t k) ^ 6) *
      ∏ k, Real.cos (Real.pi * (t (k + 1) - t (k + 2))) ^ 2 := by
  have e : ∀ k, Complex.normSq (1 + tor t k) = 4 * Real.cos (Real.pi * t k) ^ 2 :=
    fun k => normSq_one_add_exp _
  rw [h.hasSpec.det_one_add]
  simp only [tor_ratio, normSq_one_add_exp, e, Fin.prod_univ_three]
  ring

/-- **Theorem 6.25**, the trigonometric form of `e₂₄(𝒰 - 1)`. -/
theorem e24_Uc_sin {t : Fin 3 → ℝ} (h : PolarEig q K (tor t)) :
    e24 (F4.toEnd (Uc q K)) = 2 ^ 24 * (∏ k, Real.sin (Real.pi * t k) ^ 6) *
      ∏ k, Real.sin (Real.pi * (t (k + 1) - t (k + 2))) ^ 2 := by
  have e : ∀ k, Complex.normSq (tor t k - 1) = 4 * Real.sin (Real.pi * t k) ^ 2 :=
    fun k => normSq_exp_sub_one _
  rw [h.hasSpec.e24]
  simp only [tor_ratio, normSq_exp_sub_one, e, Fin.prod_univ_three]
  ring

/-- **Theorem 6.25**: `e₂₄(𝒰 - 1)` is not zero exactly if the fixed space of `𝒰` has dimension
three. -/
theorem e24_ne_zero_iff (h : PolarEig q K w) : e24 (F4.toEnd (Uc q K)) ≠ 0 ↔
    Module.finrank ℝ (LinearMap.ker (F4.toEnd (Uc q K) - 1)) = 3 := by
  rw [finrank_fix_eq_three_iff h, h.hasSpec.e24, ← ne_ratio_iff, mul_ne_zero_iff,
    pow_ne_zero_iff three_ne_zero, prod_ne_zero_iff, prod_ne_zero_iff, and_comm]
  have h4 : ∀ i j, w i * conj (w j) = 1 ↔ w i = w j := fun i j => by
    constructor
    · intro h1; linear_combination w j * h1 - w i * h.mul_conj j
    · intro h1; rw [h1]; exact h.mul_conj _
  refine and_congr ?_ ?_
  · refine forall_congr' fun k => ?_
    rw [ne_eq, map_eq_zero, sub_eq_zero]
    exact ⟨fun h => h (mem_univ k), fun h _ => h⟩
  · refine forall_congr' fun k => ?_
    rw [ne_eq, map_eq_zero, sub_eq_zero, h4]
    exact ⟨fun h => h (mem_univ k), fun h _ => h⟩

/-- **Theorem 6.25**, the test: the compact factor is ambiently strongly regular exactly if
`(x - y)(x + y + 2) Δ(x, y) ≠ 0`. -/
theorem stronglyRegular_iff_scalar (hq : q ∈ Om) (hK : K ∈ Om) (h : PolarEig q K w) :
    StronglyRegular q K ↔ (sw w - conj (sw w)) * (sw w + conj (sw w) + 2) *
      discr3 (sw w) (conj (sw w)) ≠ 0 := by
  have h0 : ∀ z : ℂ, Complex.normSq z = 0 ↔ z = 0 := fun z => map_eq_zero _
  have hR : ∀ r : ℝ, (r : ℂ) = 0 ↔ r = 0 := fun r => Complex.ofReal_eq_zero
  have h1 : sw w - conj (sw w) ≠ 0 ↔ ∀ k, w k ≠ 1 := by
    have e := h.isTor.prod_sub_one
    rw [← not_iff_not, not_not, ← sq_eq_zero_iff, ← neg_eq_zero, ← e, hR, prod_eq_zero_iff]
    push Not
    simp [sub_eq_zero]
  have h2 : sw w + conj (sw w) + 2 ≠ 0 ↔ ∀ k, w k ≠ -1 := by
    have e := h.isTor.prod_one_add
    rw [← not_iff_not, not_not, show sw w + conj (sw w) + 2 = 2 + sw w + conj (sw w) by ring,
      ← sq_eq_zero_iff, ← e, hR, prod_eq_zero_iff]
    push Not
    simp only [mem_univ, true_and, h0]
    exact exists_congr fun k => by rw [add_comm, add_eq_zero_iff_eq_neg]
  have h3 : discr3 (sw w) (conj (sw w)) ≠ 0 ↔ ∀ i j, i ≠ j → w i ≠ w j := by
    have e := h.isTor.prod_ratio_sub_one
    rw [← ne_ratio_iff, ← not_iff_not, not_not, ← neg_eq_zero, ← e, hR, prod_eq_zero_iff]
    push Not
    simp only [mem_univ, true_and, h0, sub_eq_zero]
    refine exists_congr fun k => ?_
    constructor
    · intro h1; linear_combination w (k + 2) * h1 - w (k + 1) * h.mul_conj (k + 2)
    · intro h1; rw [h1]; exact h.mul_conj _
  rw [h.stronglyRegular_iff hq hK, mul_ne_zero_iff, mul_ne_zero_iff, h1, h2, h3]
  constructor
  · rintro ⟨h4, h5⟩
    exact ⟨⟨fun k h6 => h5 k (by rw [h6]; norm_num), fun k h6 => h5 k (by rw [h6]; norm_num)⟩, h4⟩
  · rintro ⟨⟨h4, h5⟩, h6⟩
    refine ⟨h6, fun k h7 => ?_⟩
    rcases mul_self_eq_one_iff.1 ((pow_two _).symm.trans h7) with h8 | h8
    · exact h4 k h8
    · exact h5 k h8

/-- **Theorem 6.25**, the form in the real variables `s = x + y` and `r = xy`. -/
theorem e24_Uc_real (h : PolarEig q K w) : e24 (F4.toEnd (Uc q K)) =
    (4 * rR w - sR w ^ 2) ^ 3 *
      (27 - 18 * rR w + 4 * sR w ^ 3 - 12 * sR w * rR w - rR w ^ 2) := by
  have h1 := e24_Uc h
  have h2 : ((((4 * rR w - sR w ^ 2) ^ 3 *
      (27 - 18 * rR w + 4 * sR w ^ 3 - 12 * sR w * rR w - rR w ^ 2) : ℝ)) : ℂ) =
      (sw w - conj (sw w)) ^ 6 * discr3 (sw w) (conj (sw w)) := by
    push_cast
    rw [sR_eq, rR_eq, discr3]; ring
  exact_mod_cast h1.trans h2.symm

/-- The real form of `det(1 + 𝒰)`. -/
theorem det_one_add_Uc_real (h : PolarEig q K w) :
    LinearMap.det (1 + F4.toEnd (Uc q K)) = 8 * (2 + sR w) ^ 6 * (rR w - 1) ^ 2 := by
  have h1 := det_one_add_Uc h
  have h2 : ((8 * (2 + sR w) ^ 6 * (rR w - 1) ^ 2 : ℝ) : ℂ) =
      8 * (2 + sw w + conj (sw w)) ^ 6 * (sw w * conj (sw w) - 1) ^ 2 := by
    push_cast
    rw [sR_eq, rR_eq]; ring
  exact_mod_cast h1.trans h2.symm

/-! ### The function `e₂₄` -/

/-- `e₂₄(f - 1)` is the twenty-fourth elementary symmetric function of the complex eigenvalues of
`f - 1`, counted with multiplicities. -/
theorem e24_eq_esymm (f : Module.End ℝ J) :
    ((e24 f : ℝ) : ℂ) = ((f - 1).charpoly.map (algebraMap ℝ ℂ)).roots.esymm 24 := by
  have h1 : (f - 1).charpoly.natDegree = 27 := by rw [LinearMap.charpoly_natDegree, finrank_J]
  have hm : (f - 1).charpoly.Monic := LinearMap.charpoly_monic _
  have h2 : ((f - 1).charpoly.map (algebraMap ℝ ℂ)).natDegree = 27 := by
    rw [hm.natDegree_map, h1]
  have h3 := Polynomial.coeff_eq_esymm_roots_of_card
    (IsAlgClosed.card_roots_eq_natDegree (p := (f - 1).charpoly.map (algebraMap ℝ ℂ)))
    (k := 3) (by rw [h2]; norm_num)
  rw [h2, (hm.map _).leadingCoeff, Polynomial.coeff_map] at h3
  have h4 : (-1 : ℂ) ^ (27 - 3) = 1 := by norm_num
  rw [h4, one_mul, one_mul] at h3
  exact h3

/-- **Theorem 6.25**: `e₂₄(𝒰 - 1) = P'''(1) / 3!` for the characteristic polynomial `P` of
`𝒰`. -/
theorem e24_eq_deriv (h : PolarEig q K w) : e24 (F4.toEnd (Uc q K)) =
    ((Polynomial.derivative^[3]) (F4.toEnd (Uc q K)).charpoly).eval 1 / (3).factorial := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial ℝ, Q = (∏ k, quadP (w (k + 1) * conj (w (k + 2)))) *
    (∏ k, quadP (w k)) ^ 3 := ⟨_, rfl⟩
  have h1 : (F4.toEnd (Uc q K)).charpoly = (Polynomial.X - 1) ^ 3 * Q := by
    rw [hQ]; exact h.hasSpec.charpoly
  have h2 : e24 (F4.toEnd (Uc q K)) = Q.eval 1 := by
    have h3 : ∀ z : ℂ, (quadP z).eval 1 = Complex.normSq (z - 1) := fun z => by
      rw [quadP_eval, Complex.normSq_apply]; simp; ring
    rw [h.hasSpec.e24, hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_prod,
      Polynomial.eval_prod]
    simp only [h3]
  have h3 : ((Polynomial.derivative^[3]) ((Polynomial.X - 1) ^ 3 * Q)).eval 1 =
      (3).factorial * Q.eval 1 := by
    rw [← Polynomial.factorial_smul_hasseDeriv, LinearMap.smul_apply, Polynomial.eval_smul,
      ← Polynomial.taylor_coeff, Polynomial.taylor_mul, Polynomial.taylor_pow]
    have h4 : Polynomial.taylor (1 : ℝ) (Polynomial.X - 1) = Polynomial.X := by
      rw [map_sub, Polynomial.taylor_X, Polynomial.taylor_one, Polynomial.C_1, add_sub_cancel_right]
    rw [h4, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      Polynomial.taylor_coeff_zero, nsmul_eq_mul]
  rw [h1, h3, h2, mul_div_cancel_left₀]
  exact_mod_cast Nat.factorial_ne_zero 3

/-! ### The traces of the powers -/

/-- The `m`-th powers of the eigenvalues belong to the `m`-th power of the matrix. -/
lemma IsEig.pow {W : SU3} (hw : IsEig W w) (m : ℕ) : IsEig (W ^ m) (w ^ m) := by
  obtain ⟨h, V, rfl⟩ := hw.exists_conj
  have h1 : IsTor (w ^ m) := by
    refine ⟨fun k => ?_, ?_⟩
    · rw [Pi.pow_apply, map_pow, ← mul_pow, h.1, one_pow]
    · rw [Pi.pow_apply, Pi.pow_apply, Pi.pow_apply, ← mul_pow, ← mul_pow, h.2, one_pow]
  have h2 : dS w h ^ m = dS (w ^ m) h1 := Subtype.ext (by
    rw [SubmonoidClass.coe_pow, dS_val, dS_val, diagonal_pow])
  rw [conj_pow, h2]
  exact isEig_conj V _ h1

lemma re_sum_ratio (w : Fin 3 → ℂ) (h : IsTor w) :
    3 + 2 * ∑ k, (w (k + 1) * conj (w (k + 2))).re + 6 * ∑ k, (w k).re =
      Complex.normSq (∑ k, w k) + 6 * (∑ k, w k).re := by
  have h1 : ∀ k, (w k).re * (w k).re + (w k).im * (w k).im = 1 := fun k => by
    have := congrArg Complex.re (h.1 k)
    simpa using this
  have h2 := h1 0
  have h3 := h1 1
  have h4 := h1 2
  simp only [Complex.normSq_apply, Fin.sum_univ_three, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  change 3 + 2 * ((w 1).re * (w 2).re - (w 1).im * -(w 2).im +
    ((w 2).re * (w 0).re - (w 2).im * -(w 0).im) + ((w 0).re * (w 1).re - (w 0).im * -(w 1).im)) +
    _ = _
  linear_combination -h2 - h3 - h4

/-- **Corollary 6.27**: `tr 𝒰^m = p_m p̄_m + 3 (p_m + p̄_m)` with `p_m = Σ w_k^m`. -/
theorem trace_Uc_pow (h : PolarEig q K w) (m : ℕ) :
    ((LinearMap.trace ℝ J (F4.toEnd (Uc q K) ^ m) : ℝ) : ℂ) =
      psum w m * conj (psum w m) + 3 * (psum w m + conj (psum w m)) := by
  obtain ⟨g, W, h1, hw⟩ := h.conj
  have h2 := (hw.pow m).hasSpec.conj g⁻¹
  have h3 : g⁻¹ * act (W ^ m, 1) * g⁻¹⁻¹ = Uc q K ^ m := by
    have h4 : act (W ^ m, 1) = act (W, 1) ^ m := by
      rw [← map_pow]; congr 1; exact Prod.ext rfl (one_pow m).symm
    rw [h4, ← h1, conj_pow]; group
  rw [h3, F4.toEnd_pow] at h2
  rw [h2.trace, re_sum_ratio _ (hw.pow m).isTor, Complex.mul_conj, Complex.add_conj]
  push_cast
  rw [psum]
  simp only [Pi.pow_apply]
  ring

/-- **Corollary 6.27**, the recurrence for `p_m`, with `x = Σ w_k` and `y = x̄`. -/
theorem polar_psum_rec (h : PolarEig q K w) (m : ℕ) :
    psum w (m + 3) = sw w * psum w (m + 2) - conj (sw w) * psum w (m + 1) + psum w m :=
  h.isTor.psum_rec m

lemma trace_Uc_pow_real (h : PolarEig q K w) (m : ℕ) :
    LinearMap.trace ℝ J (F4.toEnd (Uc q K) ^ m) =
      Complex.normSq (psum w m) + 6 * (psum w m).re := by
  have h1 := trace_Uc_pow h m
  rw [Complex.mul_conj, Complex.add_conj] at h1
  have h2 : ((LinearMap.trace ℝ J (F4.toEnd (Uc q K) ^ m) : ℝ) : ℂ) =
      ((Complex.normSq (psum w m) + 6 * (psum w m).re : ℝ) : ℂ) := by
    rw [h1]; push_cast; ring
  exact_mod_cast h2

/-- **Corollary 6.27**: `tr 𝒰 = r + 3s` and `tr 𝒰² = (tr 𝒰)² - 2 tr 𝒰 - 2 s² (s + 3)`. -/
theorem trace_Uc (h : PolarEig q K w) :
    LinearMap.trace ℝ J (F4.toEnd (Uc q K)) = rR w + 3 * sR w ∧
    LinearMap.trace ℝ J (F4.toEnd (Uc q K) ^ 2) =
      LinearMap.trace ℝ J (F4.toEnd (Uc q K)) ^ 2 - 2 * LinearMap.trace ℝ J (F4.toEnd (Uc q K)) -
        2 * sR w ^ 2 * (sR w + 3) := by
  have h1 := trace_Uc_pow_real h 1
  rw [pow_one, h.isTor.trPoly_small.1] at h1
  refine ⟨h1, ?_⟩
  rw [trace_Uc_pow_real h 2, h.isTor.trPoly_small.2, h1]

/-- **Corollary 6.27**: every `tr 𝒰^m` is a polynomial in the two real numbers `s` and `r`, with
integer coefficients that do not depend on the pair. -/
theorem trace_Uc_pow_poly (h : PolarEig q K w) (m : ℕ) :
    LinearMap.trace ℝ J (F4.toEnd (Uc q K) ^ m) =
      MvPolynomial.aeval ![sR w, rR w] (trPoly m) := by
  rw [trace_Uc_pow_real h m, h.isTor.trPoly_eq]

end AlbertPairChannels
