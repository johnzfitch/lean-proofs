/-
"The Astroid Tower", Proposition 7.2: the lower bound for the order of a Lamé curve. Let `p` and `q`
be coprime. A polynomial `R ≠ 0` that vanishes at the points `(V^{sq}, U^{sq})`, `V^p + U^p = 1`,
`0 < U, V`, has degree at least `pq` for `s = 1` and at least `2pq` for `s = -1`.

The paper cites Loria for the order. Here put `S(x, y) = R(x^q, y^q)`. It vanishes at `(V^s, U^s)`,
and by analytic continuation around `V = 0` also at `(ω V^s, U^s)` for `ω^p = 1`. A division with
remainder then shows that `x^p + y^p - 1`, or `x^p + y^p - x^p y^p` for `s = -1`, divides `S`. Since
`S` does not change when `x` and `y` are multiplied by `q`-th roots of unity, the same holds for the
`q²` polynomials that arise from this one in this way. At the points of one of them the others do
not vanish, so their product divides `S`, and `q² p ≤ q deg R`, or `2 q² p ≤ q deg R`.
-/
import AstroidTower.Curves
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

namespace AstroidTower

open Complex Set
open scoped Real

/-! ### A divisibility criterion -/

/-- Division by `c X^p + d` in one variable, after multiplication by a power of `c`. -/
lemma pseudo_division {A : Type*} [CommRing A] {p : ℕ} (hp : 0 < p) (c d : A) :
    ∀ (n : ℕ) (S : Polynomial A), S.degree < n → ∃ (k : ℕ) (Q B : Polynomial A),
      Polynomial.C (c ^ k) * S =
        (Polynomial.C c * Polynomial.X ^ p + Polynomial.C d) * Q + B ∧ B.degree < p := by
  intro n
  induction n with
  | zero =>
    intro S hS
    have h0 : S = 0 := by
      by_contra h
      exact absurd hS (not_lt.2 (Polynomial.zero_le_degree_iff.2 h))
    exact ⟨0, 0, 0, by simp [h0], by simp⟩
  | succ n ih =>
    intro S hS
    rcases lt_or_ge n p with hnp | hnp
    · exact ⟨0, 0, S, by simp, lt_of_lt_of_le hS (by exact_mod_cast hnp)⟩
    obtain ⟨k, Q, B, h1, h2⟩ := ih (Polynomial.C c * S - Polynomial.C (S.coeff n) *
      Polynomial.X ^ (n - p) * (Polynomial.C c * Polynomial.X ^ p + Polynomial.C d)) (by
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        have e : Polynomial.C (S.coeff n) * Polynomial.X ^ (n - p) *
            (Polynomial.C c * Polynomial.X ^ p + Polynomial.C d) =
            Polynomial.C (S.coeff n * c) * Polynomial.X ^ n +
              Polynomial.C (S.coeff n * d) * Polynomial.X ^ (n - p) := by
          rw [← Nat.sub_add_cancel hnp, pow_add, Nat.add_sub_cancel, map_mul, map_mul]; ring
        rw [e, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow,
          ite_eq_right (by omega : ¬ m = n - p), add_zero]
        split_ifs with hmn
        · rw [hmn]; ring
        · have h3 := (Polynomial.degree_lt_iff_coeff_zero S (n + 1)).1 (by exact_mod_cast hS) m
            (by omega)
          rw [h3]; ring)
    refine ⟨k + 1, Q + Polynomial.C (c ^ k) * (Polynomial.C (S.coeff n) * Polynomial.X ^ (n - p)),
      B, ?_, h2⟩
    rw [pow_succ, map_mul]
    linear_combination h1

/-- Let `φ i` be ring homomorphisms to `ℂ` that separate `0` from the other elements of `A`. If `c`
and `d` are coprime and `S` has at least `p` zeros in common with `c X^p + d` under every `φ i`,
then `c X^p + d` divides `S`. -/
lemma dvd_of_common_zeros {A ι : Type*} [CommRing A] (φ : ι → A →+* ℂ)
    (hφ : ∀ a, (∀ i, φ i a = 0) → a = 0) {c d : A} (hcd : IsCoprime c d) {p : ℕ} (hp : 0 < p)
    {S : Polynomial A} (h : ∀ i, ∃ Z : Finset ℂ, p ≤ Z.card ∧
      ∀ z ∈ Z, (S.map (φ i)).eval z = 0 ∧ φ i c * z ^ p + φ i d = 0) :
    Polynomial.C c * Polynomial.X ^ p + Polynomial.C d ∣ S := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, S.degree < n := ⟨S.natDegree + 1, by
    exact_mod_cast (Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast Nat.lt_succ_self _)⟩
  obtain ⟨k, Q, B, h1, h2⟩ := pseudo_division hp c d n S hn
  have hB : B = 0 := by
    ext m
    rw [Polynomial.coeff_zero]
    refine hφ _ fun i => ?_
    obtain ⟨Z, hZ, hz⟩ := h i
    have h3 : B.map (φ i) = 0 := by
      refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero Z ?_ fun z hzZ => ?_
      · exact (Polynomial.degree_map_le).trans_lt (h2.trans_le (by exact_mod_cast hZ))
      · have h4 := congrArg (fun P => (P.map (φ i)).eval z) h1
        simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X] at h4
        rw [(hz z hzZ).1, (hz z hzZ).2] at h4
        linear_combination -h4
    rw [← Polynomial.coeff_map, h3, Polynomial.coeff_zero]
  rw [hB, add_zero] at h1
  have h5 : IsCoprime (Polynomial.C c * Polynomial.X ^ p + Polynomial.C d)
      (Polynomial.C (c ^ k)) := by
    rw [map_pow]
    refine IsCoprime.pow_right ?_
    obtain ⟨x, y, hxy⟩ := hcd
    refine ⟨Polynomial.C y, Polynomial.C x - Polynomial.C y * Polynomial.X ^ p, ?_⟩
    have h6 := congrArg Polynomial.C hxy
    rw [map_add, map_mul, map_mul, map_one] at h6
    linear_combination h6
  exact h5.dvd_of_dvd_mul_left ⟨Q, h1⟩

/-! ### Analytic continuation along the curve -/

/-- For `0 < V < 1` the number `U > 0` with `V^p + U^p = 1`. -/
noncomputable def coV (p : ℕ) (V : ℝ) : ℝ := (1 - V ^ p) ^ (1 / p : ℝ)

/-- Let a polynomial relation hold between `V^s` and `U^s` for `V^p + U^p = 1`, `U, V > 0`, where
`s = ±1`. Then it holds for `ω V^s` and `U^s`, for every `p`-th root of unity `ω`. For the proof put
`V = e^τ`. The relation is analytic in the half plane `Re τ < 0`, and it holds on the negative real
axis. -/
lemma rotate_relation {S : MvPolynomial (Fin 2) ℂ} {p : ℕ} (hp : 0 < p) {s : ℤ}
    (hs : s = 1 ∨ s = -1)
    (h : ∀ V ∈ Ioo (0 : ℝ) 1, MvPolynomial.eval ![((V ^ s : ℝ) : ℂ), ((coV p V ^ s : ℝ) : ℂ)] S = 0)
    {ω : ℂ} (hω : ω ^ p = 1) {V : ℝ} (hV : V ∈ Ioo (0 : ℝ) 1) :
    MvPolynomial.eval ![ω * ((V ^ s : ℝ) : ℂ), ((coV p V ^ s : ℝ) : ℂ)] S = 0 := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  set f1 : ℂ → ℂ := fun τ => exp (s * τ) with hf1
  set f2 : ℂ → ℂ := fun τ => ((1 - exp (p * τ)) ^ (1 / p : ℂ)) ^ s with hf2
  set g : ℂ → ℂ := fun τ => MvPolynomial.eval ![f1 τ, f2 τ] S with hg
  set H : Set ℂ := {τ | τ.re < 0} with hH
  have hHo : IsOpen H := isOpen_lt Complex.continuous_re continuous_const
  have hHc : IsPreconnected H := (convex_halfSpace_re_lt 0).isPreconnected
  have hnorm : ∀ τ ∈ H, ‖exp (p * τ)‖ < 1 := fun τ hτ => by
    have hτ : τ.re < 0 := hτ
    rw [Complex.norm_exp, Real.exp_lt_one_iff, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hp) hτ
  have hslit : ∀ τ ∈ H, 1 - exp (p * τ) ∈ Complex.slitPlane := fun τ hτ => by
    left
    have := (Complex.re_le_norm (exp (p * τ))).trans_lt (hnorm τ hτ)
    rw [Complex.sub_re, Complex.one_re]; linarith
  have hd2 : DifferentiableOn ℂ f2 H := by
    intro τ hτ
    have h1 : DifferentiableAt ℂ (fun τ : ℂ => (1 - exp (p * τ)) ^ (1 / p : ℂ)) τ :=
      DifferentiableAt.cpow (by fun_prop) (by fun_prop) (hslit τ hτ)
    refine (h1.zpow (Or.inl ?_)).differentiableWithinAt
    exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by simp [hp.ne'])).2
      (Complex.slitPlane_ne_zero (hslit τ hτ))
  have hgd : DifferentiableOn ℂ g H := by
    have e : g = fun τ => ∑ d ∈ S.support, S.coeff d * (f1 τ ^ d 0 * f2 τ ^ d 1) := by
      funext τ
      simp only [hg]
      rw [MvPolynomial.eval_eq']
      simp [Fin.prod_univ_two]
    rw [e]
    have hd1 : DifferentiableOn ℂ f1 H := by simp only [hf1]; fun_prop
    refine DifferentiableOn.fun_sum fun d _ => ?_
    exact ((hd1.pow _).mul (hd2.pow _)).const_mul _
  -- the values on the negative real axis
  have hreal : ∀ x : ℝ, x < 0 → f1 x = ((Real.exp x ^ s : ℝ) : ℂ) ∧
      f2 x = ((coV p (Real.exp x) ^ s : ℝ) : ℂ) := by
    intro x hx
    have h0 : 0 ≤ 1 - Real.exp x ^ p := by
      have := pow_le_one₀ (n := p) (Real.exp_pos x).le (Real.exp_le_one_iff.2 hx.le)
      linarith
    refine ⟨?_, ?_⟩
    · simp only [hf1]
      rw [Complex.ofReal_zpow, Complex.ofReal_exp, Complex.exp_int_mul]
    · simp only [hf2, coV]
      rw [Complex.ofReal_zpow, Complex.ofReal_cpow h0]
      push_cast
      rw [Complex.exp_nat_mul]
  have hzero : ∀ x : ℝ, x < 0 → g x = 0 := fun x hx => by
    simp only [hg]
    rw [(hreal x hx).1, (hreal x hx).2]
    exact h _ ⟨Real.exp_pos x, Real.exp_lt_one_iff.2 hx⟩
  have hfreq : ∃ᶠ z in nhdsWithin (((-1 : ℝ) : ℂ)) {((-1 : ℝ) : ℂ)}ᶜ, g z = 0 := by
    have h1 : Filter.Tendsto (fun x : ℝ => (x : ℂ)) (nhdsWithin (-1) {(-1 : ℝ)}ᶜ)
        (nhdsWithin (((-1 : ℝ) : ℂ)) {((-1 : ℝ) : ℂ)}ᶜ) :=
      Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun x hx =>
        fun h => hx (Complex.ofReal_injective h)
    refine h1.frequently (Filter.Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with x hx
      using hzero x hx
  have hall := (hgd.analyticOnNhd hHo).eqOn_zero_of_preconnected_of_frequently_eq_zero hHc
    (by change ((-1 : ℝ) : ℂ).re < 0; rw [Complex.ofReal_re]; norm_num) hfreq
  -- the point `log V + 2πi s k/p`
  have : NeZero p := ⟨hp.ne'⟩
  obtain ⟨k, -, hk⟩ := (Complex.mem_rootsOfUnity p (Units.mk0 ω (by
    rintro rfl; rw [zero_pow hp.ne'] at hω; exact zero_ne_one hω))).1 (by
      rw [_root_.mem_rootsOfUnity]; ext; simpa using hω)
  rw [Units.val_mk0] at hk
  set τ : ℂ := ((Real.log V : ℝ) : ℂ) + 2 * π * I * ((s * k : ℤ) / p) with hτ
  have hτH : τ ∈ H := by
    change τ.re < 0
    have : τ = ((Real.log V : ℝ) : ℂ) + ((2 * π * ((s * k : ℤ) / p) : ℝ) : ℂ) * I := by
      rw [hτ]; push_cast; ring
    rw [this, Complex.add_re, Complex.re_ofReal_mul, I_re, mul_zero, add_zero, Complex.ofReal_re]
    exact Real.log_neg hV.1 hV.2
  have hx := hreal (Real.log V) (Real.log_neg hV.1 hV.2)
  rw [Real.exp_log hV.1] at hx
  have hss : (s : ℂ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have e1 : f1 τ = ω * ((V ^ s : ℝ) : ℂ) := by
    rw [← hx.1, ← hk]
    simp only [hf1]
    rw [← Complex.exp_add]
    congr 1
    rw [hτ]; push_cast
    linear_combination (2 * π * I * (k / p) : ℂ) * hss
  have e2 : f2 τ = ((coV p V ^ s : ℝ) : ℂ) := by
    rw [← hx.2]
    simp only [hf2]
    congr 3
    have : (p : ℂ) * τ = p * ((Real.log V : ℝ) : ℂ) + ((s * k : ℤ) : ℂ) * (2 * π * I) := by
      rw [hτ]; field_simp
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h9 := hall hτH
  simp only [hg, e1, e2] at h9
  exact h9

/-! ### The factors -/

/-- `a x^p + b y^p - 1` for `s = 1` and `a x^p + b y^p - ab x^p y^p` for `s = -1`. -/
noncomputable def lameForm (p : ℕ) (s : ℤ) (a b : ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C a * MvPolynomial.X 0 ^ p + MvPolynomial.C b * MvPolynomial.X 1 ^ p -
    if s = 1 then 1 else MvPolynomial.C (a * b) * (MvPolynomial.X 0 ^ p * MvPolynomial.X 1 ^ p)

lemma eval_lameForm (p : ℕ) (s : ℤ) (a b x y : ℂ) :
    MvPolynomial.eval ![x, y] (lameForm p s a b) =
      a * x ^ p + b * y ^ p - if s = 1 then 1 else a * b * (x ^ p * y ^ p) := by
  rw [lameForm]
  split_ifs <;> simp

/-- Two numbers of absolute value 1 with a proper convex combination equal to 1 are 1. -/
lemma eq_one_of_convex {A B : ℂ} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) {u v : ℝ} (hv : 0 < v) (hu : 0 < u)
    (h1 : v + u = 1) (h : A * v + B * u = 1) : A = 1 ∧ B = 1 := by
  have key : ∀ z : ℂ, ‖z‖ = 1 → 1 ≤ z.re → z = 1 := fun z hz hr => by
    have h2 : z.re = 1 := le_antisymm (hz ▸ Complex.re_le_norm z) hr
    have h3 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hz, h2] at h3
    exact Complex.ext h2 (by simpa using h3)
  have h2 := congrArg Complex.re h
  rw [Complex.add_re, mul_comm A, mul_comm B, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    Complex.one_re] at h2
  have h3 : A.re ≤ 1 := hA ▸ Complex.re_le_norm A
  have h4 : B.re ≤ 1 := hB ▸ Complex.re_le_norm B
  exact ⟨key A hA (by nlinarith), key B hB (by nlinarith)⟩

lemma form_zero_iff {A B : ℂ} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) {u v : ℝ} (hv : 0 < v) (hu : 0 < u)
    (h1 : v + u = 1) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (A * ((v ^ s : ℝ) : ℂ) + B * ((u ^ s : ℝ) : ℂ) -
      if s = 1 then 1 else A * B * (((v ^ s : ℝ) : ℂ) * ((u ^ s : ℝ) : ℂ))) = 0 ↔
        A = 1 ∧ B = 1 := by
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have h1' : (v : ℂ) + u = 1 := by exact_mod_cast h1
  have hA0 : A ≠ 0 := by rintro rfl; norm_num at hA
  have hB0 : B ≠ 0 := by rintro rfl; norm_num at hB
  rcases hs with rfl | rfl
  · rw [ite_eq_left rfl, zpow_one, zpow_one]
    constructor
    · intro h; exact eq_one_of_convex hA hB hv hu h1 (by linear_combination h)
    · rintro ⟨rfl, rfl⟩; linear_combination h1'
  · rw [ite_eq_right (by norm_num), zpow_neg_one, zpow_neg_one, Complex.ofReal_inv,
      Complex.ofReal_inv]
    constructor
    · intro h
      field_simp at h
      have h2 := eq_one_of_convex (A := A⁻¹) (B := B⁻¹) (by rw [norm_inv, hA, inv_one])
        (by rw [norm_inv, hB, inv_one]) hv hu h1 (by field_simp; linear_combination h)
      exact ⟨inv_eq_one.1 h2.1, inv_eq_one.1 h2.2⟩
    · rintro ⟨rfl, rfl⟩; field_simp; linear_combination h1'

lemma coV_mem {p : ℕ} (hp : 0 < p) {V : ℝ} (hV : V ∈ Ioo (0 : ℝ) 1) :
    coV p V ∈ Ioo (0 : ℝ) 1 ∧ V ^ p + coV p V ^ p = 1 ∧ coV p (coV p V) = V := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have h1 : 0 < V ^ p := pow_pos hV.1 p
  have h2 : V ^ p < 1 := pow_lt_one₀ hV.1.le hV.2 hp.ne'
  have h3 : coV p V ^ p = 1 - V ^ p := by
    rw [coV, one_div, Real.rpow_inv_natCast_pow (by linarith) hp.ne']
  refine ⟨⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_lt_one (by linarith) (by linarith)
    (by positivity)⟩, by linarith, ?_⟩
  rw [coV, h3, sub_sub_cancel, one_div, Real.pow_rpow_inv_natCast hV.1.le hp.ne']

/-- The forms with coefficients `(α'/α)^p`, `(β'/β)^p` at a point of the curve. -/
lemma eval_form_point {p : ℕ} {s : ℤ} (α β α' β' : ℂ) {ω : ℂ} (hω : ω ^ p = 1) (V : ℝ) :
    MvPolynomial.eval ![α⁻¹ * (ω * ((V ^ s : ℝ) : ℂ)), β⁻¹ * ((coV p V ^ s : ℝ) : ℂ)]
      (lameForm p s (α' ^ p) (β' ^ p)) =
      (α' / α) ^ p * (((V ^ p) ^ s : ℝ) : ℂ) + (β' / β) ^ p * (((coV p V ^ p) ^ s : ℝ) : ℂ) -
        if s = 1 then 1 else (α' / α) ^ p * (β' / β) ^ p *
          ((((V ^ p) ^ s : ℝ) : ℂ) * (((coV p V ^ p) ^ s : ℝ) : ℂ)) := by
  have e : ∀ x : ℝ, (((x ^ p) ^ s : ℝ) : ℂ) = ((x ^ s : ℝ) : ℂ) ^ p := fun x => by
    rw [← Complex.ofReal_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  rw [eval_lameForm, e, e, mul_pow, mul_pow, mul_pow, hω, one_mul, div_pow, div_pow, inv_pow,
    inv_pow]
  split_ifs <;> ring

/-- A form divides every polynomial that vanishes at the points `(ω V^s / α, U^s / β)`. -/
lemma lameForm_dvd {p : ℕ} (hp : 0 < p) {s : ℤ} (hs : s = 1 ∨ s = -1) {α β : ℂ} (hα : α ≠ 0)
    (hβ : β ≠ 0) {T : MvPolynomial (Fin 2) ℂ}
    (h : ∀ ω : ℂ, ω ^ p = 1 → ∀ V ∈ Ioo (0 : ℝ) 1, MvPolynomial.eval
      ![α⁻¹ * (ω * ((V ^ s : ℝ) : ℂ)), β⁻¹ * ((coV p V ^ s : ℝ) : ℂ)] T = 0) :
    lameForm p s (α ^ p) (β ^ p) ∣ T := by
  have hαp := pow_ne_zero p hα
  -- as a polynomial in the first variable the form is `c X^p + d` with coprime `c` and `d`
  obtain ⟨c, d, hcd, hform⟩ : ∃ c d : MvPolynomial (Fin 1) ℂ, IsCoprime c d ∧
      MvPolynomial.finSuccEquiv ℂ 1 (lameForm p s (α ^ p) (β ^ p)) =
        Polynomial.C c * Polynomial.X ^ p + Polynomial.C d := by
    have hX : MvPolynomial.finSuccEquiv ℂ 1 (MvPolynomial.X 1) =
        Polynomial.C (MvPolynomial.X 0) := MvPolynomial.finSuccEquiv_X_succ (j := 0)
    have hC : ∀ a : ℂ, MvPolynomial.finSuccEquiv ℂ 1 (MvPolynomial.C a) =
        Polynomial.C (MvPolynomial.C a) := fun a => by simp [MvPolynomial.finSuccEquiv_apply]
    have hinv : MvPolynomial.C (α ^ p)⁻¹ * MvPolynomial.C (α ^ p) =
        (1 : MvPolynomial (Fin 1) ℂ) := by
      rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hαp, MvPolynomial.C_1]
    rcases hs with rfl | rfl
    · refine ⟨MvPolynomial.C (α ^ p), MvPolynomial.C (β ^ p) * MvPolynomial.X 0 ^ p - 1,
        ⟨MvPolynomial.C (α ^ p)⁻¹, 0, by rw [zero_mul, add_zero, hinv]⟩, ?_⟩
      rw [lameForm, ite_eq_left rfl]
      simp only [map_add, map_sub, map_mul, map_pow, map_one, hX, hC,
        MvPolynomial.finSuccEquiv_X_zero]
      ring
    · refine ⟨MvPolynomial.C (α ^ p) * (1 - MvPolynomial.C (β ^ p) * MvPolynomial.X 0 ^ p),
        MvPolynomial.C (β ^ p) * MvPolynomial.X 0 ^ p, ⟨MvPolynomial.C (α ^ p)⁻¹, 1, by
          rw [← mul_assoc, hinv]; ring⟩, ?_⟩
      rw [lameForm, ite_eq_right (by norm_num)]
      simp only [map_add, map_sub, map_mul, map_pow, map_one, hX, hC,
        MvPolynomial.finSuccEquiv_X_zero]
      ring
  have hcons : ∀ x y : ℂ, (Fin.cons x (fun _ => y) : Fin 2 → ℂ) = ![x, y] := fun x y => by
    funext i; fin_cases i <;> rfl
  rw [← map_dvd_iff (MvPolynomial.finSuccEquiv ℂ 1), hform]
  refine dvd_of_common_zeros (ι := Ioo (0 : ℝ) 1)
    (fun U => MvPolynomial.eval fun _ => β⁻¹ * (((U : ℝ) ^ s : ℝ) : ℂ)) ?_ hcd hp ?_
  · intro a ha
    refine MvPolynomial.funext_set
      (fun _ : Fin 1 => (fun U : ℝ => β⁻¹ * ((U ^ s : ℝ) : ℂ)) '' Ioo (0 : ℝ) 1) (fun _ => ?_) ?_
    · refine (Ioo_infinite zero_lt_one).image fun x hx y hy hxy => ?_
      have h1 : ((x ^ s : ℝ) : ℂ) = ((y ^ s : ℝ) : ℂ) := mul_left_cancel₀ (inv_ne_zero hβ) hxy
      have h2 : x ^ s = y ^ s := by exact_mod_cast h1
      rcases hs with rfl | rfl
      · simpa using h2
      · simpa using h2
    · intro x hx
      obtain ⟨U, hU, hxU⟩ := hx 0 (mem_univ _)
      have : x = fun _ => β⁻¹ * ((U ^ s : ℝ) : ℂ) := by
        funext i; rw [Subsingleton.elim i 0]; exact hxU.symm
      rw [this, map_zero]
      exact ha ⟨U, hU⟩
  · rintro ⟨U, hU⟩
    obtain ⟨hV, h1, h2⟩ := coV_mem hp hU
    obtain ⟨-, h3, -⟩ := coV_mem hp hV
    set V := coV p U with hVdef
    have hVs : ((V ^ s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (zpow_pos hV.1 s).ne'
    have hinj : Function.Injective fun ω : ℂ => α⁻¹ * (ω * ((V ^ s : ℝ) : ℂ)) := fun x y hxy =>
      mul_right_cancel₀ hVs (mul_left_cancel₀ (inv_ne_zero hα) hxy)
    classical
    refine ⟨(Polynomial.nthRootsFinset p (1 : ℂ)).image
      fun ω => α⁻¹ * (ω * ((V ^ s : ℝ) : ℂ)), ?_, fun z hz => ?_⟩
    · rw [Finset.card_image_of_injective _ hinj,
        (Complex.isPrimitiveRoot_exp p hp.ne').card_nthRootsFinset]
    · obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hz
      have hω := (Polynomial.mem_nthRootsFinset hp _).1 hω
      constructor
      · have h5 := h ω hω V hV
        rw [h2] at h5
        rw [← MvPolynomial.eval_eq_eval_mv_eval', hcons]
        exact h5
      · have h4 := MvPolynomial.eval_eq_eval_mv_eval' (fun _ : Fin 1 => β⁻¹ * ((U ^ s : ℝ) : ℂ))
          (α⁻¹ * (ω * ((V ^ s : ℝ) : ℂ))) (lameForm p s (α ^ p) (β ^ p))
        rw [hform, hcons, ← h2, eval_form_point α β α β hω V, div_self hα, div_self hβ,
          one_pow, (form_zero_iff norm_one norm_one (pow_pos hV.1 p)
            (pow_pos (coV_mem hp hV).1.1 p) h3 hs).2 ⟨rfl, rfl⟩] at h4
        simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, h2] at h4
        exact h4.symm

lemma le_totalDegree_lameForm {p : ℕ} (hp : 0 < p) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {s : ℤ}
    (hs : s = 1 ∨ s = -1) :
    (if s = 1 then p else 2 * p) ≤ (lameForm p s a b).totalDegree := by
  have hdeg : ∀ (P : MvPolynomial (Fin 2) ℂ) (d : Fin 2 →₀ ℕ), P.coeff d ≠ 0 →
      d 0 + d 1 ≤ P.totalDegree := fun P d hd => by
    have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hd)
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two] at this
  have h01 : ∀ {i j : ℕ}, (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j : Fin 2 →₀ ℕ) 0 = i ∧
      (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1 = j := by
    intro i j; simp
  have e : ∀ i j : ℕ, (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j : MvPolynomial (Fin 2) ℂ) =
      MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 j) 1 := fun i j => by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
  have hinj : ∀ {i j k l : ℕ}, (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j : Fin 2 →₀ ℕ) =
      Finsupp.single 0 k + Finsupp.single 1 l → i = k ∧ j = l := fun h =>
    ⟨h01.1.symm.trans ((DFunLike.congr_fun h 0).trans h01.1),
      h01.2.symm.trans ((DFunLike.congr_fun h 1).trans h01.2)⟩
  have e0 : (MvPolynomial.X 0 ^ p : MvPolynomial (Fin 2) ℂ) =
      MvPolynomial.monomial (Finsupp.single 0 p + Finsupp.single 1 0) 1 := by
    rw [← e, pow_zero, mul_one]
  have e1 : (MvPolynomial.X 1 ^ p : MvPolynomial (Fin 2) ℂ) =
      MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 p) 1 := by
    rw [← e, pow_zero, one_mul]
  have e2 : (1 : MvPolynomial (Fin 2) ℂ) =
      MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 0) 1 := by
    rw [← e, pow_zero, pow_zero, mul_one]
  rcases hs with rfl | rfl
  · rw [ite_eq_left rfl]
    have h1 := hdeg (lameForm p 1 a b) (Finsupp.single 0 p + Finsupp.single 1 0) (by
      rw [lameForm, ite_eq_left rfl, e0, e1, e2]
      simp only [MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      rw [ite_eq_right fun h => hp.ne (hinj h).1, ite_eq_right fun h => hp.ne (hinj h).1]
      simpa using ha)
    rwa [h01.1, h01.2, add_zero] at h1
  · rw [ite_eq_right (by norm_num)]
    have h1 := hdeg (lameForm p (-1) a b) (Finsupp.single 0 p + Finsupp.single 1 p) (by
      rw [lameForm, ite_eq_right (by norm_num), e, e0, e1]
      simp only [MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      rw [ite_eq_right fun h => hp.ne (hinj h).2, ite_eq_right fun h => hp.ne (hinj h).1]
      simpa using ⟨ha, hb⟩)
    rw [h01.1, h01.2] at h1
    linarith

/-- The product of the forms for all pairs of `q`-th roots of unity divides `S(x, y) = R(x^q, y^q)`,
so the degree of `R` is at least `pq` for `s = 1` and `2pq` for `s = -1`. -/
lemma le_degree {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : Nat.Coprime p q) {s : ℤ}
    (hs : s = 1 ∨ s = -1) {R : MvPolynomial (Fin 2) ℂ} (hR : R ≠ 0)
    (h : ∀ V ∈ Ioo (0 : ℝ) 1, MvPolynomial.eval
      ![((V ^ s : ℝ) : ℂ) ^ q, ((coV p V ^ s : ℝ) : ℂ) ^ q] R = 0) :
    (if s = 1 then p * q else 2 * (p * q)) ≤ R.totalDegree := by
  classical
  set S := MvPolynomial.expand q R with hS
  have hS0 : S ≠ 0 := (MvPolynomial.expand_ne_zero hq).2 hR
  have hSe : ∀ x y : ℂ, MvPolynomial.eval ![x, y] S = MvPolynomial.eval ![x ^ q, y ^ q] R :=
    fun x y => by
      rw [hS, MvPolynomial.eval_expand]
      congr 2; funext i; fin_cases i <;> rfl
  have hrot : ∀ ω : ℂ, ω ^ p = 1 → ∀ V ∈ Ioo (0 : ℝ) 1, MvPolynomial.eval
      ![ω * ((V ^ s : ℝ) : ℂ), ((coV p V ^ s : ℝ) : ℂ)] S = 0 := fun ω hω V hV =>
    rotate_relation hp hs (fun V hV => by rw [hSe]; exact h V hV) hω hV
  set μ := Polynomial.nthRootsFinset q (1 : ℂ) with hμ
  have hroot : ∀ a ∈ μ, a ^ q = 1 := fun a ha => (Polynomial.mem_nthRootsFinset hq _).1 ha
  have hne : ∀ a ∈ μ, a ≠ 0 := fun a ha h0 => by
    have := hroot a ha
    rw [h0, zero_pow hq.ne'] at this
    exact zero_ne_one this
  have hdvd : ∀ F : Finset (ℂ × ℂ), F ⊆ μ ×ˢ μ →
      ∏ g ∈ F, lameForm p s (g.1 ^ p) (g.2 ^ p) ∣ S := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; simp
    | insert g F hg ih =>
      intro hF
      obtain ⟨T, hT⟩ := ih fun x hx => hF (Finset.mem_insert_of_mem hx)
      obtain ⟨hg1, hg2⟩ := Finset.mem_product.1 (hF (Finset.mem_insert_self g F))
      rw [Finset.prod_insert hg, hT, mul_comm]
      refine mul_dvd_mul_left _ (lameForm_dvd hp hs (hne _ hg1) (hne _ hg2) fun ω hω V hV => ?_)
      -- the other factors do not vanish at the points of this one
      have h1 := hrot ω hω V hV
      have h2 : MvPolynomial.eval ![g.1⁻¹ * (ω * ((V ^ s : ℝ) : ℂ)),
          g.2⁻¹ * ((coV p V ^ s : ℝ) : ℂ)] S = 0 := by
        rw [hSe, mul_pow g.1⁻¹, mul_pow g.2⁻¹, inv_pow, inv_pow, hroot _ hg1, hroot _ hg2, inv_one,
          one_mul, one_mul, ← hSe]
        exact h1
      rw [hT, map_mul, map_prod] at h2
      refine (mul_eq_zero.1 h2).resolve_left (Finset.prod_ne_zero_iff.2 fun g' hg' h3 => ?_)
      obtain ⟨hg1', hg2'⟩ := Finset.mem_product.1 (hF (Finset.mem_insert_of_mem hg'))
      have hnorm : ∀ a ∈ μ, ‖a‖ = 1 := fun a ha =>
        Complex.norm_eq_one_of_pow_eq_one (hroot a ha) hq.ne'
      have hquot : ∀ a ∈ μ, ∀ b ∈ μ, (a / b) ^ p = 1 → a = b := by
        intro a ha b hb hab
        have h4 : (a / b) ^ q = 1 := by rw [div_pow, hroot a ha, hroot b hb, div_one]
        have h5 : a / b = 1 := by
          have h6 := orderOf_dvd_of_pow_eq_one hab
          have h7 := orderOf_dvd_of_pow_eq_one h4
          have h8 := Nat.dvd_gcd h6 h7
          rw [hpq] at h8
          exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 h8)
        exact (div_eq_one_iff_eq (hne b hb)).1 h5
      rw [eval_form_point _ _ _ _ hω V,
        form_zero_iff (by rw [norm_pow, norm_div, hnorm _ hg1', hnorm _ hg1, div_one, one_pow])
          (by rw [norm_pow, norm_div, hnorm _ hg2', hnorm _ hg2, div_one, one_pow])
          (pow_pos hV.1 p) (pow_pos (coV_mem hp hV).1.1 p) (coV_mem hp hV).2.1 hs] at h3
      exact hg (by rwa [← Prod.ext (hquot _ hg1' _ hg1 h3.1) (hquot _ hg2' _ hg2 h3.2)])
  -- the degree of one form
  have hdeg : ∀ g ∈ μ ×ˢ μ, (if s = 1 then p else 2 * p) ≤
      (lameForm p s (g.1 ^ p) (g.2 ^ p)).totalDegree := fun g hg =>
    le_totalDegree_lameForm hp (pow_ne_zero p (hne _ (Finset.mem_product.1 hg).1))
      (pow_ne_zero p (hne _ (Finset.mem_product.1 hg).2)) hs
  obtain ⟨T, hT⟩ := hdvd _ subset_rfl
  have hprod0 : ∏ g ∈ μ ×ˢ μ, lameForm p s (g.1 ^ p) (g.2 ^ p) ≠ 0 := fun h0 => hS0 (by
    rw [hT, h0, zero_mul])
  have hT0 : T ≠ 0 := fun h0 => hS0 (by rw [hT, h0, mul_zero])
  have hdegprod : ∀ F : Finset (ℂ × ℂ), F ⊆ μ ×ˢ μ → F.card * (if s = 1 then p else 2 * p) ≤
      (∏ g ∈ F, lameForm p s (g.1 ^ p) (g.2 ^ p)).totalDegree := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; simp
    | insert g F hg ih =>
      intro hF
      have hF' : F ⊆ μ ×ˢ μ := fun x hx => hF (Finset.mem_insert_of_mem hx)
      have h0 := Finset.prod_ne_zero_iff.1 hprod0
      rw [Finset.prod_insert hg, Finset.card_insert_of_notMem hg,
        MvPolynomial.totalDegree_mul_of_isDomain (h0 g (hF (Finset.mem_insert_self g F)))
          (Finset.prod_ne_zero_iff.2 fun x hx => h0 x (hF' hx))]
      have h1 := ih hF'
      have h2 := hdeg g (hF (Finset.mem_insert_self g F))
      linarith
  have h1 := hdegprod _ subset_rfl
  have h2 := MvPolynomial.totalDegree_expand (p := q) R
  rw [← hS, hT, MvPolynomial.totalDegree_mul_of_isDomain hprod0 hT0] at h2
  rw [Finset.card_product, hμ, (Complex.isPrimitiveRoot_exp q hq.ne').card_nthRootsFinset] at h1
  have h3 : q * (q * (if s = 1 then p else 2 * p)) ≤ q * R.totalDegree := by
    rw [← mul_assoc, mul_comm q R.totalDegree, ← h2]
    exact h1.trans (Nat.le_add_right _ _)
  have h4 := Nat.le_of_mul_le_mul_left h3 hq
  split_ifs at h4 ⊢ <;> linarith

end AstroidTower
