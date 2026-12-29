/-
"The Astroid Tower", Proposition 5.1: the sinusoidal spiral `ρ^n = cos nω`, `n ≠ 0`, is algebraic
exactly when `n` is rational. The paper quotes this from Loria, without proof. For `n = 0` the
equation holds at every point except the pole.

For irrational `n` the curve meets every ray from the pole in infinitely many points, so a
polynomial that vanishes on it is zero. For `n = p/d` the number `A = cos(nω) e^{inω}` satisfies
`2AĀ = A + Ā`, and `A^d` is `z^p`, with negative `p` for negative `n`. So `z^p` and `z̄^p` are
rational functions of the one variable `A`, and a count of dimensions gives a polynomial relation.
-/
import AstroidTower.Spirals
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

namespace AstroidTower

open Complex Set
open scoped Real

/-- A set of points of the plane is algebraic if some non-zero polynomial in the real coordinates
vanishes on it. -/
def IsAlgebraicCurve (S : Set ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ ∀ z ∈ S, MvPolynomial.eval ![z.re, z.im] P = 0

/-! ### Irrational index -/

/-- For irrational `n` the numbers `cos (n(ω + 2πk))` take infinitely many positive values. -/
lemma infinite_cos {n : ℝ} (hn : Irrational n) (ω : ℝ) :
    {c : ℝ | 0 < c ∧ ∃ k : ℤ, c = Real.cos (n * (ω + k * (2 * π)))}.Infinite := by
  intro hfin
  set C := {c : ℝ | 0 < c ∧ ∃ k : ℤ, c = Real.cos (n * (ω + k * (2 * π)))} with hC
  set U : Set ℝ := Ioo 0 1 \ C with hU
  have hUo : IsOpen U := isOpen_Ioo.sdiff hfin.isClosed
  obtain ⟨u, hu⟩ : U.Nonempty := ((Ioo_infinite zero_lt_one).sdiff hfin).nonempty
  have hVo : IsOpen ((fun t => Real.cos (n * ω + t)) ⁻¹' U) := hUo.preimage (by fun_prop)
  have hVne : ((fun t => Real.cos (n * ω + t)) ⁻¹' U).Nonempty :=
    ⟨Real.arccos u - n * ω, by
      change Real.cos (n * ω + (Real.arccos u - n * ω)) ∈ U
      rw [add_sub_cancel, Real.cos_arccos (by linarith [hu.1.1]) hu.1.2.le]; exact hu⟩
  have hd : Dense (AddSubgroup.closure {2 * π * n, 2 * π} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.2 (by
      rwa [mul_div_cancel_left₀ _ Real.two_pi_pos.ne'])
  obtain ⟨g, hg, hgV⟩ := hd.exists_mem_open hVo hVne
  obtain ⟨k, m, rfl⟩ := AddSubgroup.mem_closure_pair.1 hg
  have e : Real.cos (n * ω + (k • (2 * π * n) + m • (2 * π))) =
      Real.cos (n * (ω + k * (2 * π))) := by
    rw [zsmul_eq_mul, zsmul_eq_mul, show n * ω + (k * (2 * π * n) + m * (2 * π)) =
      n * (ω + k * (2 * π)) + m * (2 * π) by ring, Real.cos_add_int_mul_two_pi]
  have h1 : Real.cos (n * ω + (k • (2 * π * n) + m • (2 * π))) ∈ U := hgV
  rw [e] at h1
  exact h1.2 ⟨h1.1.1, k, rfl⟩

lemma not_algebraic_of_irrational {n : ℝ} (hn : Irrational n) :
    ¬ IsAlgebraicCurve (sinSpiral n) := by
  rintro ⟨P, hP, h⟩
  have hn0 : n ≠ 0 := hn.ne_zero
  -- `P` vanishes on every line through the pole
  have key : ∀ ω t : ℝ, MvPolynomial.eval ![t * Real.cos ω, t * Real.sin ω] P = 0 := by
    intro ω t
    set f : Polynomial ℝ := MvPolynomial.aeval ![Polynomial.X * Polynomial.C (Real.cos ω),
      Polynomial.X * Polynomial.C (Real.sin ω)] P with hf
    have hev : ∀ t : ℝ, f.eval t = MvPolynomial.eval ![t * Real.cos ω, t * Real.sin ω] P := by
      intro t
      rw [hf, ← Polynomial.coe_aeval_eq_eval, ← MvPolynomial.aeval_eq_eval]
      change (Polynomial.aeval t) (MvPolynomial.aeval _ P) = _
      rw [MvPolynomial.comp_aeval_apply]
      congr 2
      funext i
      fin_cases i <;> simp <;> ring
    have hf0 : f = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot f ?_
      have h1 : ((fun c : ℝ => c ^ (n⁻¹)) '' {c : ℝ | 0 < c ∧
          ∃ k : ℤ, c = Real.cos (n * (ω + k * (2 * π)))}).Infinite := by
        refine (infinite_cos hn ω).image fun x hx y hy hxy => ?_
        have := congrArg (· ^ n) hxy
        rwa [Real.rpow_inv_rpow hx.1.le hn0, Real.rpow_inv_rpow hy.1.le hn0] at this
      refine h1.mono ?_
      rintro _ ⟨c, ⟨hc, k, hk⟩, rfl⟩
      change f.eval (c ^ n⁻¹) = 0
      rw [hev]
      have hmem : ((c ^ n⁻¹ : ℝ) * exp ((ω + k * (2 * π) : ℝ) * I) : ℂ) ∈ sinSpiral n :=
        ⟨_, _, Real.rpow_pos_of_pos hc _, by rw [Real.rpow_inv_rpow hc.le hn0]; exact hk, rfl⟩
      have h2 := h _ hmem
      rwa [polar_re, polar_im, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi] at h2
    rw [← hev, hf0, Polynomial.eval_zero]
  refine hP (MvPolynomial.funext fun x => ?_)
  rw [map_zero]
  have h1 := Complex.norm_mul_exp_arg_mul_I (⟨x 0, x 1⟩ : ℂ)
  have h2 := key (arg ⟨x 0, x 1⟩) ‖(⟨x 0, x 1⟩ : ℂ)‖
  have e0 : ‖(⟨x 0, x 1⟩ : ℂ)‖ * Real.cos (arg ⟨x 0, x 1⟩) = x 0 := by
    rw [← polar_re, h1]
  have e1 : ‖(⟨x 0, x 1⟩ : ℂ)‖ * Real.sin (arg ⟨x 0, x 1⟩) = x 1 := by
    rw [← polar_im, h1]
  rw [e0, e1] at h2
  convert h2 using 2
  congr 1
  funext i
  fin_cases i <;> rfl

/-! ### From a relation between `z` and `z̄` to real coordinates -/

section
open MvPolynomial

/-- The polynomial with the real parts of the coefficients. -/
noncomputable def rePart (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℝ :=
  ∑ d ∈ P.support, monomial d (P.coeff d).re

lemma coeff_rePart (P : MvPolynomial (Fin 2) ℂ) (d : Fin 2 →₀ ℕ) :
    (rePart P).coeff d = (P.coeff d).re := by
  classical
  rw [rePart, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, Complex.zero_re]

lemma eval_rePart (P : MvPolynomial (Fin 2) ℂ) (x y : ℝ) :
    eval ![x, y] (rePart P) = (eval ![(x : ℂ), (y : ℂ)] P).re := by
  rw [rePart, map_sum, MvPolynomial.eval_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _, Fin.prod_univ_two]
  have : ∏ i ∈ d.support, (![(x : ℂ), (y : ℂ)] i) ^ d i = ((x ^ d 0 * y ^ d 1 : ℝ) : ℂ) := by
    rw [← Finsupp.prod, Finsupp.prod_fintype _ _ fun i => pow_zero _, Fin.prod_univ_two]
    push_cast; rfl
  rw [this, Complex.re_mul_ofReal]; rfl

/-- If a non-zero polynomial in `z` and `z̄` vanishes on `S`, then `S` is algebraic. -/
lemma isAlgebraicCurve_of_conj {S : Set ℂ} {Q : MvPolynomial (Fin 2) ℂ} (hQ : Q ≠ 0)
    (h : ∀ z ∈ S, eval ![z, starRingEnd ℂ z] Q = 0) : IsAlgebraicCurve S := by
  set P : MvPolynomial (Fin 2) ℂ := aeval ![X 0 + C I * X 1, X 0 - C I * X 1] Q with hP
  have hev : ∀ u v : ℂ, eval ![u, v] P = eval ![u + I * v, u - I * v] Q := by
    intro u v
    rw [hP, ← aeval_eq_eval, ← aeval_eq_eval]
    change (aeval _) ((aeval _) Q) = _
    rw [comp_aeval_apply]
    congr 2
    funext i
    fin_cases i <;> simp
  have hP0 : P ≠ 0 := by
    intro h0
    refine hQ (MvPolynomial.funext fun x => ?_)
    have h1 := hev ((x 0 + x 1) / 2) ((x 0 - x 1) / (2 * I))
    have e0 : (x 0 + x 1) / 2 + I * ((x 0 - x 1) / (2 * I)) = x 0 := by field_simp; ring
    have e1 : (x 0 + x 1) / 2 - I * ((x 0 - x 1) / (2 * I)) = x 1 := by field_simp; ring
    rw [h0, map_zero, e0, e1] at h1
    rw [map_zero, h1]
    congr 2
    funext i
    fin_cases i <;> rfl
  have hS : ∀ z ∈ S, eval ![(z.re : ℂ), (z.im : ℂ)] P = 0 := by
    intro z hz
    have e1 : (z.re : ℂ) + I * z.im = z := by rw [mul_comm]; exact Complex.re_add_im z
    have e2 : (z.re : ℂ) - I * z.im = starRingEnd ℂ z := by
      apply Complex.ext <;> simp
    rw [hev, e1, e2]; exact h z hz
  by_cases hre : rePart P = 0
  · refine ⟨rePart (C (-I) * P), fun him => hP0 ?_, fun z hz => ?_⟩
    · ext d
      have h1 := congrArg (fun q : MvPolynomial (Fin 2) ℝ => q.coeff d) hre
      have h2 := congrArg (fun q : MvPolynomial (Fin 2) ℝ => q.coeff d) him
      rw [coeff_rePart, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1 h2
      rw [coeff_C_mul] at h2
      apply Complex.ext
      · simpa using h1
      · simpa using h2
    · rw [eval_rePart, map_mul, hS z hz, mul_zero, Complex.zero_re]
  · exact ⟨rePart P, hre, fun z hz => by rw [eval_rePart, hS z hz, Complex.zero_re]⟩

/-! ### Rational index -/

/-- A sum of monomials with different exponents is not zero. -/
lemma sum_monomial_ne_zero {ι : Type*} [Fintype ι] {e : ι → Fin 2 →₀ ℕ}
    (he : Function.Injective e) {g : ι → ℂ} {i : ι} (hi : g i ≠ 0) :
    ∑ j, monomial (e j) (g j) ≠ 0 := by
  classical
  intro h
  have h1 := congrArg (fun q : MvPolynomial (Fin 2) ℂ => q.coeff (e i)) h
  rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  simp only [coeff_monomial, he.eq_iff] at h1
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)] at h1
  exact hi h1

/-- For `B = A/(2A - 1)` the powers `A^d` and `B^d` satisfy one non-trivial relation. -/
lemma exists_relation {d : ℕ} (hd : 0 < d) :
    ∃ g : Fin (2 * d + 1) × Fin (2 * d + 1) → ℂ, (∃ i, g i ≠ 0) ∧ ∀ A B : ℂ, A ≠ 0 →
      2 * (A * B) = A + B → ∑ i, g i * ((A ^ d) ^ (i.1 : ℕ) * (B ^ d) ^ (i.2 : ℕ)) = 0 := by
  set v : Fin (2 * d + 1) × Fin (2 * d + 1) → Polynomial.degreeLT ℂ (4 * d ^ 2 + 1) := fun i =>
    ⟨Polynomial.X ^ (d * i.1 + d * i.2) *
      (Polynomial.C 2 * Polynomial.X - Polynomial.C 1) ^ (d * (2 * d - i.2)), by
      rw [Polynomial.mem_degreeLT]
      have h2 : (i.2 : ℕ) ≤ 2 * d := Nat.lt_succ_iff.1 i.2.2
      have h1 : (i.1 : ℕ) ≤ 2 * d := Nat.lt_succ_iff.1 i.1.2
      refine (Polynomial.degree_le_natDegree).trans_lt ?_
      refine Nat.cast_lt.2 (Nat.lt_succ_of_le ?_)
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_X_pow]
      have h3 : ((Polynomial.C 2 * Polynomial.X - Polynomial.C 1 : Polynomial ℂ) ^
          (d * (2 * d - i.2))).natDegree ≤ d * (2 * d - i.2) := by
        refine (Polynomial.natDegree_pow_le).trans ?_
        have : (Polynomial.C 2 * Polynomial.X - Polynomial.C 1 : Polynomial ℂ).natDegree ≤ 1 := by
          compute_degree
        calc _ ≤ d * (2 * d - i.2) * 1 := Nat.mul_le_mul_left _ this
          _ = _ := mul_one _
      calc _ ≤ d * i.1 + d * i.2 + d * (2 * d - i.2) := Nat.add_le_add_left h3 _
        _ = d * i.1 + d * (i.2 + (2 * d - i.2)) := by ring
        _ = d * i.1 + d * (2 * d) := by rw [Nat.add_sub_cancel' h2]
        _ ≤ d * (2 * d) + d * (2 * d) := Nat.add_le_add_right (Nat.mul_le_mul_left _ h1) _
        _ = 4 * d ^ 2 := by ring⟩ with hv
  have hdep : ¬ LinearIndependent ℂ v := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    rw [(Polynomial.degreeLTEquiv ℂ _).finrank_eq, Module.finrank_fin_fun, Fintype.card_prod,
      Fintype.card_fin] at h1
    nlinarith
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hdep
  refine ⟨g, ⟨i, hi⟩, fun A B hA hAB => ?_⟩
  have hA1 : 2 * A - 1 ≠ 0 := by
    intro h0
    have : A = 0 := by linear_combination B * h0 - hAB
    exact hA this
  have hB : B = A / (2 * A - 1) := by rw [eq_div_iff hA1]; linear_combination hAB
  have h1 := congrArg (fun f : Polynomial.degreeLT ℂ (4 * d ^ 2 + 1) =>
    (f : Polynomial ℂ).eval A) hg
  simp only [Submodule.coe_sum, Submodule.coe_smul, hv, Polynomial.eval_finsetSum,
    Polynomial.eval_smul, Submodule.coe_zero, Polynomial.eval_zero, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C,
    smul_eq_mul] at h1
  have h2 : ∀ i : Fin (2 * d + 1) × Fin (2 * d + 1),
      g i * ((A ^ d) ^ (i.1 : ℕ) * (B ^ d) ^ (i.2 : ℕ)) = (g i * (A ^ (d * (i.1 : ℕ) + d * i.2) *
        (2 * A - 1) ^ (d * (2 * d - i.2)))) * ((2 * A - 1) ^ (d * (2 * d)))⁻¹ := by
    intro i
    have h3 : (i.2 : ℕ) ≤ 2 * d := Nat.lt_succ_iff.1 i.2.2
    have h4 : (2 * A - 1) ^ (d * (2 * d)) =
        (2 * A - 1) ^ (d * (2 * d - i.2)) * (2 * A - 1) ^ (d * (i.2 : ℕ)) := by
      rw [← pow_add, ← mul_add, Nat.sub_add_cancel h3]
    rw [h4, hB, div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_add]
    have h5 : (2 * A - 1) ^ (d * (2 * d - i.2)) ≠ 0 := pow_ne_zero _ hA1
    have h6 : (2 * A - 1) ^ (d * (i.2 : ℕ)) ≠ 0 := pow_ne_zero _ hA1
    field_simp
  rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_mul, h1, zero_mul]

lemma exps_injective {N : ℕ} {f₁ f₂ : Fin N × Fin N → ℕ}
    (h : Function.Injective fun i => (f₁ i, f₂ i)) :
    Function.Injective fun i : Fin N × Fin N =>
      (Finsupp.single (0 : Fin 2) (f₁ i) + Finsupp.single 1 (f₂ i) : Fin 2 →₀ ℕ) := by
  intro i j hij
  have h0 := DFunLike.congr_fun hij 0
  have h1 := DFunLike.congr_fun hij 1
  simp only [Finsupp.add_apply, Finsupp.single_apply] at h0 h1
  exact h (Prod.ext (by simpa using h0) (by simpa using h1))

lemma eval_exps (u w g : ℂ) (k m : ℕ) :
    eval ![u, w] (monomial (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 m) g) =
      g * (u ^ k * w ^ m) := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _, Fin.prod_univ_two]
  simp

end

/-- On the spiral with `n = m/d` the numbers `A, B = cos(nω) e^{±inω}`. -/
lemma spiral_roots {n : ℝ} {d : ℕ} {m : ℤ} (hd : 0 < d) (hn : n = m / d) {z : ℂ}
    (hz : z ∈ sinSpiral n) : z ≠ 0 ∧ ∃ A B : ℂ, A ≠ 0 ∧ 2 * (A * B) = A + B ∧ A ^ d = z ^ m ∧
      B ^ d = starRingEnd ℂ z ^ m := by
  obtain ⟨ρ, ω, hρ, h, rfl⟩ := hz
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hc : 0 < Real.cos (n * ω) := by rw [← h]; exact Real.rpow_pos_of_pos hρ n
  have hcd : Real.cos (n * ω) ^ d = ρ ^ m := by
    rw [← h, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le, ← Real.rpow_intCast, hn,
      div_mul_cancel₀ _ hd0]
  have key : ∀ s : ℝ, ((Real.cos (n * ω) : ℂ) * exp ((s * (n * ω) : ℝ) * I)) ^ d =
      ((ρ : ℂ) * exp ((s * ω : ℝ) * I)) ^ m := by
    intro s
    rw [mul_pow, mul_zpow, ← Complex.ofReal_pow, hcd, ← Complex.exp_nat_mul, ← Complex.exp_int_mul]
    push_cast
    congr 2
    have : (d : ℂ) * n = m := by
      have h1 : (d : ℝ) * n = m := by rw [hn]; field_simp
      exact_mod_cast h1
    linear_combination (s * ω * I : ℂ) * this
  have hconj : starRingEnd ℂ (ρ * exp (ω * I)) = ρ * exp ((-1 * ω : ℝ) * I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, conj_I, Complex.conj_ofReal]
    push_cast; ring_nf
  refine ⟨polar_ne_zero hρ ω, Real.cos (n * ω) * exp ((1 * (n * ω) : ℝ) * I),
    Real.cos (n * ω) * exp ((-1 * (n * ω) : ℝ) * I), polar_ne_zero hc _, ?_, ?_, ?_⟩
  · have h1 : exp ((1 * (n * ω) : ℝ) * I) * exp ((-1 * (n * ω) : ℝ) * I) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
    have h2 : exp ((1 * (n * ω) : ℝ) * I) + exp ((-1 * (n * ω) : ℝ) * I) =
        2 * (Real.cos (n * ω) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]; push_cast; ring_nf
    linear_combination 2 * (Real.cos (n * ω) : ℂ) ^ 2 * h1 - (Real.cos (n * ω) : ℂ) * h2
  · rw [key, one_mul]
  · rw [key, hconj]

lemma algebraic_of_pos {p d : ℕ} (hp : 0 < p) (hd : 0 < d) :
    IsAlgebraicCurve (sinSpiral ((p : ℝ) / d)) := by
  obtain ⟨g, ⟨i, hi⟩, hg⟩ := exists_relation hd
  refine isAlgebraicCurve_of_conj (sum_monomial_ne_zero (e := fun i =>
    Finsupp.single 0 (p * i.1) + Finsupp.single 1 (p * i.2)) (exps_injective fun i j hij => ?_) hi)
    fun z hz => ?_
  · have h1 := congrArg Prod.fst hij
    have h2 := congrArg Prod.snd hij
    exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left hp h1))
      (Fin.ext (Nat.eq_of_mul_eq_mul_left hp h2))
  · obtain ⟨-, A, B, hA, hAB, hA1, hB1⟩ := spiral_roots (m := p) hd (by simp) hz
    rw [zpow_natCast] at hA1 hB1
    rw [map_sum, ← hg A B hA hAB]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_exps, hA1, hB1, pow_mul, pow_mul]

lemma algebraic_of_neg {p d : ℕ} (hp : 0 < p) (hd : 0 < d) :
    IsAlgebraicCurve (sinSpiral (-(p : ℝ) / d)) := by
  obtain ⟨g, ⟨i, hi⟩, hg⟩ := exists_relation hd
  refine isAlgebraicCurve_of_conj (sum_monomial_ne_zero (e := fun i =>
    Finsupp.single 0 (p * (2 * d - i.1)) + Finsupp.single 1 (p * (2 * d - i.2)))
      (exps_injective fun i j hij => ?_) hi) fun z hz => ?_
  · have h1 := Nat.eq_of_mul_eq_mul_left hp (congrArg Prod.fst hij)
    have h2 := Nat.eq_of_mul_eq_mul_left hp (congrArg Prod.snd hij)
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · obtain ⟨hz0, A, B, hA, hAB, hA1, hB1⟩ := spiral_roots (m := -p) hd (by simp) hz
    have hz1 : starRingEnd ℂ z ≠ 0 := (map_ne_zero _).2 hz0
    rw [zpow_neg, zpow_natCast] at hA1 hB1
    have hpow : ∀ (w : ℂ) (k : Fin (2 * d + 1)), w ≠ 0 →
        w ^ (p * (2 * d - k)) = (w ^ p) ^ (2 * d) * ((w ^ p)⁻¹) ^ (k : ℕ) := by
      intro w k hw
      have hk : (k : ℕ) ≤ 2 * d := Nat.lt_succ_iff.1 k.2
      rw [pow_mul, inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ (pow_ne_zero _ hw)), ← pow_add,
        Nat.sub_add_cancel hk]
    rw [map_sum, ← mul_zero ((z ^ p) ^ (2 * d) * (starRingEnd ℂ z ^ p) ^ (2 * d)), ← hg A B hA hAB,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_exps, hA1, hB1, hpow z _ hz0, hpow _ _ hz1]; ring

/-- **Proposition 5.1**: for `n ≠ 0` the sinusoidal spiral `ρ^n = cos nω` is algebraic exactly when
`n` is rational. -/
theorem sinSpiral_algebraic_iff {n : ℝ} (hn : n ≠ 0) :
    IsAlgebraicCurve (sinSpiral n) ↔ ∃ q : ℚ, (q : ℝ) = n := by
  constructor
  · intro h
    by_contra hq
    exact not_algebraic_of_irrational (fun ⟨q, hq'⟩ => hq ⟨q, hq'⟩) h
  · rintro ⟨q, rfl⟩
    have hq : q.num ≠ 0 := Rat.num_ne_zero.2 (by exact_mod_cast hn)
    have hpos := Int.natAbs_pos.2 hq
    rw [Rat.cast_def]
    rcases lt_or_gt_of_ne hq with h | h
    · have e : (q.num : ℝ) = -(q.num.natAbs : ℝ) := by
        rw [Nat.cast_natAbs, abs_of_neg h]; push_cast; ring
      rw [e]; exact algebraic_of_neg hpos q.pos
    · have e : (q.num : ℝ) = (q.num.natAbs : ℝ) := by
        rw [Nat.cast_natAbs, abs_of_pos h]
      rw [e]; exact algebraic_of_pos hpos q.pos

/-- For `n = 0` the equation `ρ^n = cos nω` holds at every point except the pole, so the set is not
algebraic, although `n` is rational. -/
theorem sinSpiral_zero : sinSpiral 0 = {0}ᶜ ∧ ¬ IsAlgebraicCurve (sinSpiral 0) := by
  have h0 : sinSpiral 0 = {0}ᶜ := by
    ext z
    constructor
    · rintro ⟨ρ, ω, hρ, -, rfl⟩; exact polar_ne_zero hρ ω
    · intro hz
      obtain ⟨ρ, ω, hρ, -, -, rfl⟩ := exists_polar hz
      exact ⟨ρ, ω, hρ, by simp [circlePolar], rfl⟩
  refine ⟨h0, ?_⟩
  rintro ⟨P, hP, h⟩
  refine hP ((mul_eq_zero.1 (MvPolynomial.funext (p := MvPolynomial.X 0 * P) (q := 0)
    fun x => ?_)).resolve_left (MvPolynomial.X_ne_zero _))
  rw [map_zero, map_mul, MvPolynomial.eval_X]
  by_cases hx : x 0 = 0
  · rw [hx, zero_mul]
  · have h1 := h ⟨x 0, x 1⟩ (by rw [h0]; exact fun h => hx (congrArg Complex.re h))
    have e : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
    simp only [e] at h1
    rw [h1, mul_zero]

end AstroidTower
