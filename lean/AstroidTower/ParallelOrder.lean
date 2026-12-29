/-
"The Astroid Tower", Proposition 6.3: each offset of the astroid is a curve of order 6, and the
parallel curve, the union of the offsets by `a` and by `-a`, has order 12.

A set of points has order `d` here if some polynomial of degree `d` in the real coordinates vanishes
on it, and no non-zero polynomial of smaller degree does. The equation of degree 6 is
`offset_sextic` of `Parallel.lean`. For the lower bound put `t = e^{iφ}`. Then `z` and `z̄` are
Laurent polynomials in `t`, with the poles `t⁻¹`, `t⁻³` at `0` and `t³`, `t` at infinity. In a
polynomial relation between `z` and `z̄` the terms with the highest pole have to cancel, at both
places. This forces a term `z^i z̄^j` with `i, j ≥ 3`. If the relation holds on both offsets, the
difference of the two gives a second linear equation for the same terms, and `i, j ≥ 6`.
-/
import AstroidTower.AlgebraicSpirals
import AstroidTower.Parallel
import Mathlib.Analysis.Real.Pi.Bounds

namespace AstroidTower

open Complex Set MvPolynomial
open scoped Real

/-- The set `S` has order `d`: the smallest degree of a non-zero polynomial in the real coordinates
that vanishes on `S` is `d`. -/
def HasOrder (S : Set ℂ) (d : ℕ) : Prop :=
  IsLeast {k | ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree = k ∧
    ∀ z ∈ S, eval ![z.re, z.im] P = 0} d

/-- If `x = t^{-α} f(t)` and `y = t^{-β} g(t)` satisfy a polynomial relation for `|t| = 1`, then the
relation holds as an identity between polynomials in `t`, after multiplication by `t^w`. -/
lemma laurent_relation {Q : MvPolynomial (Fin 2) ℂ} (α β : ℕ) {f g : Polynomial ℂ}
    (h : ∀ t : ℂ, ‖t‖ = 1 → eval ![(t ^ α)⁻¹ * f.eval t, (t ^ β)⁻¹ * g.eval t] Q = 0) {w : ℕ}
    (hmax : ∀ k ∈ Q.support, α * k 0 + β * k 1 ≤ w) :
    ∑ k ∈ Q.support, Polynomial.C (Q.coeff k) *
      (Polynomial.X ^ (w - (α * k 0 + β * k 1)) * (f ^ k 0 * g ^ k 1)) = 0 := by
  set R : Polynomial ℂ := ∑ k ∈ Q.support, Polynomial.C (Q.coeff k) *
    (Polynomial.X ^ (w - (α * k 0 + β * k 1)) * (f ^ k 0 * g ^ k 1)) with hR
  have hRt : ∀ t : ℂ, ‖t‖ = 1 → R.eval t = 0 := by
    intro t ht
    have ht0 : t ≠ 0 := fun h0 => by rw [h0, norm_zero] at ht; norm_num at ht
    rw [← mul_zero (t ^ w), ← h t ht, MvPolynomial.eval_eq, hR, Polynomial.eval_finsetSum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finsupp.prod, Finsupp.prod_fintype _ _ fun i => pow_zero _, Fin.prod_univ_two]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, inv_pow]
    have e1 : t ^ w = t ^ (w - (α * k 0 + β * k 1)) * ((t ^ α) ^ k 0 * (t ^ β) ^ k 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, Nat.sub_add_cancel (hmax k hk)]
    have e2 : (t ^ α) ^ k 0 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ ht0)
    have e3 : (t ^ β) ^ k 1 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ ht0)
    rw [e1]; field_simp
  refine Polynomial.eq_zero_of_infinite_isRoot R (Set.Infinite.mono (s := Metric.sphere 0 1)
    (fun t ht => hRt t (mem_sphere_zero_iff_norm.1 ht)) ?_)
  have h1 : (range fun k : ℕ => exp ((1 / (k + 1 : ℝ) : ℝ) * I)).Infinite := by
    refine infinite_range_of_injective fun k m hkm => ?_
    have hb : ∀ k : ℕ, 0 < 1 / (k + 1 : ℝ) ∧ 1 / (k + 1 : ℝ) ≤ 1 := fun k =>
      ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]⟩
    have h2 := congrArg arg hkm
    rw [Complex.arg_exp_mul_I, Complex.arg_exp_mul_I,
      (toIocMod_eq_self _).2 ⟨by linarith [(hb k).1, Real.pi_pos],
        by linarith [(hb k).2, Real.pi_gt_three]⟩,
      (toIocMod_eq_self _).2 ⟨by linarith [(hb m).1, Real.pi_pos],
        by linarith [(hb m).2, Real.pi_gt_three]⟩] at h2
    have h3 : (k + 1 : ℝ) = m + 1 := by
      have := congrArg (fun x : ℝ => x⁻¹) h2
      simpa using this
    exact_mod_cast (add_right_cancel h3 : (k : ℝ) = m)
  refine h1.mono ?_
  rintro _ ⟨k, rfl⟩
  rw [mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]

/-- The cancellation of the highest poles at `t = 0`: if `f(0), g(0) ≠ 0`, then at least two of the
terms `x^i y^j` of the relation have the maximal value of `αi + βj`. -/
lemma two_terms {Q : MvPolynomial (Fin 2) ℂ} (hQ : Q ≠ 0) (α β : ℕ) {f g : Polynomial ℂ}
    (hf : f.eval 0 ≠ 0) (hg : g.eval 0 ≠ 0)
    (h : ∀ t : ℂ, ‖t‖ = 1 → eval ![(t ^ α)⁻¹ * f.eval t, (t ^ β)⁻¹ * g.eval t] Q = 0) :
    ∃ d ∈ Q.support, ∃ e ∈ Q.support, d ≠ e ∧ α * d 0 + β * d 1 = α * e 0 + β * e 1 ∧
      ∀ k ∈ Q.support, α * k 0 + β * k 1 ≤ α * d 0 + β * d 1 := by
  classical
  obtain ⟨d, hd, hmax⟩ := Q.support.exists_max_image (fun k => α * k 0 + β * k 1)
    (Finset.nonempty_iff_ne_empty.2 (support_eq_empty.not.2 hQ))
  by_contra hcon
  have huniq : ∀ e ∈ Q.support, e ≠ d → α * e 0 + β * e 1 < α * d 0 + β * d 1 := by
    intro e he hne
    refine lt_of_le_of_ne (hmax e he) fun heq => hcon ⟨d, hd, e, he, hne.symm, heq.symm, hmax⟩
  set w := α * d 0 + β * d 1 with hw
  have h0 := congrArg (Polynomial.eval 0) (laurent_relation α β h hmax)
  rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, Finset.sum_eq_single d] at h0
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      ← hw, Nat.sub_self, pow_zero, one_mul] at h0
    exact mul_ne_zero (mem_support_iff.1 hd) (mul_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ hg)) h0
  · intro e he hne
    have := huniq e he hne
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [zero_pow (by omega), zero_mul, mul_zero]
  · exact fun h => absurd hd h

/-- The next order of the cancellation, for two curves `t^{-α} f`, `t^{-β} g` that differ in the
sign of a term `a t²`. With `x = f(0)`, `y = g(0)` the terms of highest weight satisfy a second
linear equation. -/
lemma second_order {Q : MvPolynomial (Fin 2) ℂ} (α β : ℕ) {F G : Polynomial ℂ} {a : ℂ}
    (ha : a ≠ 0) (h : ∀ ε : ℂ, ε = 1 ∨ ε = -1 → ∀ t : ℂ, ‖t‖ = 1 →
      eval ![(t ^ α)⁻¹ * (F + Polynomial.C (ε * a) * Polynomial.X ^ 2).eval t,
        (t ^ β)⁻¹ * (G + Polynomial.C (ε * a) * Polynomial.X ^ 2).eval t] Q = 0) {w : ℕ}
    (hmax : ∀ k ∈ Q.support, α * k 0 + β * k 1 ≤ w) :
    ∑ k ∈ Q.support with α * k 0 + β * k 1 = w,
      Q.coeff k * (F.eval 0 ^ k 0 * G.eval 0 ^ k 1) = 0 ∧
    ∑ k ∈ Q.support with α * k 0 + β * k 1 = w, Q.coeff k * (F.eval 0 ^ k 0 * G.eval 0 ^ k 1) *
      (k 0 * G.eval 0 + k 1 * F.eval 0) = 0 := by
  classical
  set A : Polynomial ℂ := Polynomial.C a * Polynomial.X ^ 2 with hA
  have e1 : Polynomial.C (1 * a) * Polynomial.X ^ 2 = A := by rw [one_mul]
  have e2 : Polynomial.C (-1 * a) * Polynomial.X ^ 2 = -A := by rw [hA]; simp
  have r1 := laurent_relation α β (h 1 (Or.inl rfl)) hmax
  have r2 := laurent_relation α β (h (-1) (Or.inr rfl)) hmax
  rw [e1] at r1
  rw [e2] at r2
  have hz : ∀ k ∈ Q.support, ∀ v : ℂ, Q.coeff k * ((0 : ℂ) ^ (w - (α * k 0 + β * k 1)) * v) =
      if α * k 0 + β * k 1 = w then Q.coeff k * v else 0 := by
    intro k hk v
    have := hmax k hk
    split_ifs with h1
    · rw [h1, Nat.sub_self, pow_zero, one_mul]
    · rw [zero_pow (by omega), zero_mul, mul_zero]
  constructor
  · have h0 := congrArg (Polynomial.eval 0) r1
    rw [Polynomial.eval_finsetSum, Polynomial.eval_zero] at h0
    rw [Finset.sum_filter]
    refine (Finset.sum_congr rfl fun k hk => ?_).trans h0
    rw [← hz k hk]
    simp [hA]
  · -- the difference of the two relations is divisible by `t²`
    have hdiv : ∀ i j : ℕ, ∃ H : Polynomial ℂ, (F + A) ^ i * (G + A) ^ j -
        (F + -A) ^ i * (G + -A) ^ j = Polynomial.X ^ 2 * H ∧
          H.eval 0 * (F.eval 0 * G.eval 0) =
            2 * a * (F.eval 0 ^ i * G.eval 0 ^ j * (i * G.eval 0 + j * F.eval 0)) := by
      intro i j
      induction i with
      | zero =>
        induction j with
        | zero => exact ⟨0, by simp, by simp⟩
        | succ j ih =>
          obtain ⟨H, h1, h2⟩ := ih
          refine ⟨(G + A) * H + Polynomial.C (2 * a) * (G + -A) ^ j, ?_, ?_⟩
          · rw [pow_zero, pow_zero, one_mul, one_mul] at h1 ⊢
            have e : Polynomial.C (2 * a) * Polynomial.X ^ 2 = 2 * A := by
              rw [hA, map_mul, map_ofNat]; ring
            linear_combination (G + A) * h1 - (G + -A) ^ j * e
          · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_C, Polynomial.eval_neg, hA, Polynomial.eval_X]
            push_cast at h2 ⊢
            linear_combination G.eval 0 * h2
      | succ i ih =>
        obtain ⟨H, h1, h2⟩ := ih
        refine ⟨(F + A) * H + Polynomial.C (2 * a) * ((F + -A) ^ i * (G + -A) ^ j), ?_, ?_⟩
        · have e : Polynomial.C (2 * a) * Polynomial.X ^ 2 = 2 * A := by
            rw [hA, map_mul, map_ofNat]; ring
          linear_combination (F + A) * h1 - (F + -A) ^ i * (G + -A) ^ j * e
        · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_neg, hA, Polynomial.eval_X]
          push_cast at h2 ⊢
          linear_combination F.eval 0 * h2
    choose H hH1 hH2 using hdiv
    have r3 : ∑ k ∈ Q.support, Polynomial.C (Q.coeff k) *
        (Polynomial.X ^ (w - (α * k 0 + β * k 1)) * H (k 0) (k 1)) = 0 := by
      have h1 : Polynomial.X ^ 2 * ∑ k ∈ Q.support, Polynomial.C (Q.coeff k) *
          (Polynomial.X ^ (w - (α * k 0 + β * k 1)) * H (k 0) (k 1)) = 0 := by
        refine Eq.trans ?_ ((congrArg₂ (· - ·) r1 r2).trans (sub_self 0))
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        linear_combination -(Polynomial.C (Q.coeff k) *
          Polynomial.X ^ (w - (α * k 0 + β * k 1))) * hH1 (k 0) (k 1)
      exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 Polynomial.X_ne_zero)
    have h0 := congrArg (Polynomial.eval 0) r3
    rw [Polynomial.eval_finsetSum, Polynomial.eval_zero] at h0
    have h4 : 2 * a * ∑ k ∈ Q.support with α * k 0 + β * k 1 = w,
        Q.coeff k * (F.eval 0 ^ k 0 * G.eval 0 ^ k 1) *
          (k 0 * G.eval 0 + k 1 * F.eval 0) = 0 := by
      refine Eq.trans ?_ ((congrArg (· * (F.eval 0 * G.eval 0)) h0).trans (zero_mul _))
      rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [hz k hk]
      split_ifs
      · linear_combination -(Q.coeff k) * hH2 (k 0) (k 1)
      · ring
    exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero two_ne_zero ha)

/-- Numbers `c k ≠ 0` with `∑ c k = 0` and `∑ i(k) c k = 0`, where the indices `i(k)` are different
and congruent mod 3: some index is at least 6. -/
lemma six_le_index {ι : Type*} {T : Finset ι} (hT : T.Nonempty) {c : ι → ℂ} {i : ι → ℕ}
    (hc : ∀ k ∈ T, c k ≠ 0) (hi : ∀ k ∈ T, ∀ m ∈ T, i k = i m → k = m)
    (hmod : ∀ k ∈ T, ∀ m ∈ T, i k % 3 = i m % 3) (h1 : ∑ k ∈ T, c k = 0)
    (h2 : ∑ k ∈ T, c k * i k = 0) : ∃ k ∈ T, 6 ≤ i k := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨m, hm, hmin⟩ := T.exists_min_image i hT
  -- `∑ (i(k) - i(m)) c k = 0`, and all other indices are `i(m) + 3`
  have h3 : ∑ k ∈ T, c k * ((i k : ℂ) - i m) = 0 := by
    have : ∀ k ∈ T, c k * ((i k : ℂ) - i m) = c k * i k - i m * c k := fun k _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]; ring
  have h4 : ∀ k ∈ T, k ≠ m → i k = i m + 3 := fun k hk hne => by
    have e1 := hmin k hk
    have e2 := hmod k hk m hm
    have e3 := hcon k hk
    have e4 : i k ≠ i m := fun h => hne (hi k hk m hm h)
    omega
  by_cases hex : ∃ k ∈ T, k ≠ m
  · obtain ⟨k, hk, hkm⟩ := hex
    have h5 : ∀ n ∈ T, n ≠ k → c n * ((i n : ℂ) - i m) = 0 := by
      intro n hn hnk
      by_cases hnm : n = m
      · rw [hnm, sub_self, mul_zero]
      · exact absurd (hi n hn k hk ((h4 n hn hnm).trans (h4 k hk hkm).symm)) hnk
    rw [Finset.sum_eq_single k h5 (fun h => absurd hk h), h4 k hk hkm] at h3
    push_cast at h3
    have : c k * 3 = 0 := by linear_combination h3
    exact hc k hk ((mul_eq_zero.1 this).resolve_right three_ne_zero)
  · push Not at hex
    rw [Finset.sum_eq_single m (fun n hn hne => absurd (hex n hn) hne)
      (fun h => absurd hm h)] at h1
    exact hc m hm h1

/-- The offsets of the astroid in terms of `t = e^{iφ}`. -/
lemma offset_laurent (l a φ : ℝ) :
    supportCurve (offsetSupport l a) φ = (exp (φ * I))⁻¹ *
      (I * l / 4 * exp (φ * I) ^ 4 + a * exp (φ * I) ^ 2 + 3 * I * l / 4) := by
  set t := exp (φ * I) with ht
  have ht0 : t ≠ 0 := exp_ne_zero _
  have e1 : exp (2 * φ * I) = t ^ 2 := by rw [ht, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : exp (-(2 * φ) * I) = (t ^ 2)⁻¹ := by rw [← e1, ← Complex.exp_neg]; congr 1; ring
  rw [supportCurve, deriv_offsetSupport, offsetSupport, ← ht]
  push_cast
  rw [Complex.sin, Complex.cos, e1, e2]
  field_simp
  ring_nf

lemma offset_laurent_conj (l a φ : ℝ) :
    starRingEnd ℂ (supportCurve (offsetSupport l a) φ) = (exp (φ * I) ^ 3)⁻¹ *
      (-(3 * I * l / 4) * exp (φ * I) ^ 4 + a * exp (φ * I) ^ 2 + -(I * l / 4)) := by
  have ht0 : exp (φ * I) ≠ 0 := exp_ne_zero _
  have hc : starRingEnd ℂ (exp (φ * I)) = (exp (φ * I))⁻¹ := by
    rw [← Complex.exp_conj, ← Complex.exp_neg, map_mul, conj_I, Complex.conj_ofReal, mul_neg]
  rw [offset_laurent]
  simp only [map_mul, map_add, map_div₀, map_inv₀, map_pow, conj_I, Complex.conj_ofReal, hc,
    map_ofNat]
  field_simp
  ring

/-- A polynomial relation between `z` and `z̄` on the offset has degree at least 6. -/
lemma six_le {l : ℝ} (hl : l ≠ 0) (a : ℝ) {Q : MvPolynomial (Fin 2) ℂ} (hQ : Q ≠ 0)
    (h : ∀ z ∈ range (supportCurve (offsetSupport l a)), eval ![z, starRingEnd ℂ z] Q = 0) :
    6 ≤ Q.totalDegree := by
  have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  set f : ℂ → ℂ → Polynomial ℂ := fun u v =>
    Polynomial.C u * Polynomial.X ^ 4 + Polynomial.C (a : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C v with hf
  have hfe : ∀ u v t, (f u v).eval t = u * t ^ 4 + a * t ^ 2 + v := fun u v t => by simp [hf]
  have hpar : ∀ t : ℂ, ‖t‖ = 1 → ∃ φ : ℝ, exp (φ * I) = t := fun t ht =>
    (Complex.norm_eq_one_iff t).1 ht
  obtain ⟨d, hd, e, he, hne, heq, hmax⟩ := two_terms hQ 1 3 (f := f (I * l / 4) (3 * I * l / 4))
    (g := f (-(3 * I * l / 4)) (-(I * l / 4))) (by rw [hfe]; simp [hlc])
    (by rw [hfe]; simp [hlc]) (by
      intro t ht
      obtain ⟨φ, rfl⟩ := hpar t ht
      rw [hfe, hfe, pow_one, ← offset_laurent, ← offset_laurent_conj]
      exact h _ ⟨φ, rfl⟩)
  -- the same at infinity, with `t⁻¹` in place of `t`
  obtain ⟨d', hd', e', he', hne', heq', hmax'⟩ := two_terms hQ 3 1
    (f := f (3 * I * l / 4) (I * l / 4)) (g := f (-(I * l / 4)) (-(3 * I * l / 4)))
    (by rw [hfe]; simp [hlc]) (by rw [hfe]; simp [hlc]) (by
      intro t ht
      obtain ⟨φ, hφ⟩ := hpar t ht
      have ht0 : t ≠ 0 := by rw [← hφ]; exact exp_ne_zero _
      have hφ' : exp ((-φ : ℝ) * I) = t⁻¹ := by
        rw [← hφ, ← Complex.exp_neg]; congr 1; push_cast; ring
      have h1 := h _ ⟨-φ, rfl⟩
      rw [offset_laurent_conj, offset_laurent, hφ'] at h1
      rw [hfe, hfe, ← h1]
      congr 2
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]; field_simp; ring_nf
      · simp only [Fin.mk_one, Matrix.cons_val_one]; field_simp; ring_nf)
  have hd6 : ∀ k ∈ Q.support, k 0 + k 1 ≤ Q.totalDegree := fun k hk => by
    have := le_totalDegree hk
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two] at this
  have hext : ∀ {u v : Fin 2 →₀ ℕ}, u ≠ v → u 0 ≠ v 0 ∨ u 1 ≠ v 1 := fun {u v} huv => by
    by_contra hcon
    push Not at hcon
    exact huv (Finsupp.ext fun i => by fin_cases i; exacts [hcon.1, hcon.2])
  have n1 := hext hne
  have n2 := hext hne'
  have m1 := hmax d' hd'
  have m2 := hmax e' he'
  have m3 := hmax' d hd
  have m4 := hmax' e he
  have k1 := hd6 d' hd'
  have k2 := hd6 e' he'
  omega

/-- The two cancellations together: some term of highest weight has an index of at least 6. The
index `i` is one of the two exponents, and `κ i = μ w - (k₀ y + k₁ x)` on the terms of weight
`w`. -/
lemma exists_index {Q : MvPolynomial (Fin 2) ℂ} (hQ : Q ≠ 0) (α β : ℕ) {F G : Polynomial ℂ}
    {a : ℂ} (ha : a ≠ 0) (hF : F.eval 0 ≠ 0) (hG : G.eval 0 ≠ 0)
    (h : ∀ ε : ℂ, ε = 1 ∨ ε = -1 → ∀ t : ℂ, ‖t‖ = 1 →
      eval ![(t ^ α)⁻¹ * (F + Polynomial.C (ε * a) * Polynomial.X ^ 2).eval t,
        (t ^ β)⁻¹ * (G + Polynomial.C (ε * a) * Polynomial.X ^ 2).eval t] Q = 0)
    (i : (Fin 2 →₀ ℕ) → ℕ) {κ μ : ℂ} (hκ : κ ≠ 0)
    (hinj : ∀ k m : Fin 2 →₀ ℕ, α * k 0 + β * k 1 = α * m 0 + β * m 1 → i k = i m → k = m)
    (hmod : ∀ k m : Fin 2 →₀ ℕ, α * k 0 + β * k 1 = α * m 0 + β * m 1 → i k % 3 = i m % 3)
    (hlin : ∀ k : Fin 2 →₀ ℕ, κ * (i k : ℕ) =
      μ * ((α * k 0 + β * k 1 : ℕ) : ℂ) - (k 0 * G.eval 0 + k 1 * F.eval 0)) :
    ∃ k ∈ Q.support, (∀ m ∈ Q.support, α * m 0 + β * m 1 ≤ α * k 0 + β * k 1) ∧ 6 ≤ i k := by
  classical
  obtain ⟨d, hd, hmax⟩ := Q.support.exists_max_image (fun k => α * k 0 + β * k 1)
    (Finset.nonempty_iff_ne_empty.2 (support_eq_empty.not.2 hQ))
  obtain ⟨h1, h2⟩ := second_order α β ha h hmax
  set T := Q.support.filter fun k => α * k 0 + β * k 1 = α * d 0 + β * d 1 with hT
  have hw : ∀ k ∈ T, α * k 0 + β * k 1 = α * d 0 + β * d 1 := fun k hk =>
    (Finset.mem_filter.1 hk).2
  set c : (Fin 2 →₀ ℕ) → ℂ := fun k => Q.coeff k * (F.eval 0 ^ k 0 * G.eval 0 ^ k 1) with hc
  have h3 : ∑ k ∈ T, c k * (i k : ℕ) = 0 := by
    have h4 : ∀ k ∈ T, κ * (c k * (i k : ℕ)) = μ * ((α * d 0 + β * d 1 : ℕ) : ℂ) * c k -
        c k * (k 0 * G.eval 0 + k 1 * F.eval 0) := fun k hk => by
      rw [← hw k hk]; linear_combination c k * hlin k
    have h5 : κ * ∑ k ∈ T, c k * (i k : ℕ) = 0 := by
      rw [Finset.mul_sum, Finset.sum_congr rfl h4, Finset.sum_sub_distrib, ← Finset.mul_sum, h1,
        h2, mul_zero, sub_zero]
    exact (mul_eq_zero.1 h5).resolve_left hκ
  obtain ⟨k, hk, hk6⟩ := six_le_index (T := T) (i := i) ⟨d, Finset.mem_filter.2 ⟨hd, rfl⟩⟩
    (fun k hk => mul_ne_zero (mem_support_iff.1 (Finset.mem_filter.1 hk).1)
      (mul_ne_zero (pow_ne_zero _ hF) (pow_ne_zero _ hG)))
    (fun k hk m hm => hinj k m ((hw k hk).trans (hw m hm).symm))
    (fun k hk m hm => hmod k m ((hw k hk).trans (hw m hm).symm)) h1 h3
  exact ⟨k, (Finset.mem_filter.1 hk).1, fun m hm => (hmax m hm).trans (hw k hk).symm.le, hk6⟩

/-- A polynomial relation between `z` and `z̄` that holds on the offsets by `a` and by `-a`,
`a ≠ 0`, has degree at least 12. -/
lemma twelve_le {l a : ℝ} (hl : l ≠ 0) (ha : a ≠ 0) {Q : MvPolynomial (Fin 2) ℂ} (hQ : Q ≠ 0)
    (h : ∀ z ∈ range (supportCurve (offsetSupport l a)) ∪
      range (supportCurve (offsetSupport l (-a))), eval ![z, starRingEnd ℂ z] Q = 0) :
    12 ≤ Q.totalDegree := by
  have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  set f : ℂ → ℂ → Polynomial ℂ := fun u v =>
    Polynomial.C u * Polynomial.X ^ 4 + Polynomial.C v with hf
  have hfe : ∀ u v ε t : ℂ, (f u v + Polynomial.C (ε * a) * Polynomial.X ^ 2).eval t =
      u * t ^ 4 + (ε * a) * t ^ 2 + v := fun u v ε t => by simp [hf]; ring
  have hf0 : ∀ u v, (f u v).eval 0 = v := fun u v => by simp [hf]
  have hpar : ∀ t : ℂ, ‖t‖ = 1 → ∃ φ : ℝ, exp (φ * I) = t := fun t ht =>
    (Complex.norm_eq_one_iff t).1 ht
  have hcurve : ∀ ε : ℂ, ε = 1 ∨ ε = -1 → ∀ φ : ℝ, eval ![(exp (φ * I))⁻¹ *
      (I * l / 4 * exp (φ * I) ^ 4 + (ε * a) * exp (φ * I) ^ 2 + 3 * I * l / 4),
      (exp (φ * I) ^ 3)⁻¹ * (-(3 * I * l / 4) * exp (φ * I) ^ 4 + (ε * a) * exp (φ * I) ^ 2 +
        -(I * l / 4))] Q = 0 := by
    rintro ε (rfl | rfl) φ
    · have h1 := h _ (Or.inl ⟨φ, rfl⟩)
      rw [offset_laurent_conj, offset_laurent] at h1
      rwa [one_mul]
    · have h1 := h _ (Or.inr ⟨φ, rfl⟩)
      rw [offset_laurent_conj, offset_laurent] at h1
      push_cast at h1
      rwa [neg_one_mul]
  have hext : ∀ {u v : Fin 2 →₀ ℕ}, u 0 = v 0 → u 1 = v 1 → u = v := fun {u v} h1 h2 =>
    Finsupp.ext fun i => by fin_cases i; exacts [h1, h2]
  -- the place `t = 0`
  obtain ⟨A, hA, hAmax, hA6⟩ := exists_index hQ 1 3 (F := f (I * l / 4) (3 * I * l / 4))
    (G := f (-(3 * I * l / 4)) (-(I * l / 4))) hac (by rw [hf0]; simp [hlc])
    (by rw [hf0]; simp [hlc]) (by
      intro ε hε t ht
      obtain ⟨φ, rfl⟩ := hpar t ht
      rw [hfe, hfe, pow_one]
      exact hcurve ε hε φ) (fun k => k 0) (κ := I * l / 2) (μ := I * l / 4) (by simp [hlc])
    (fun k m h1 h2 => hext h2 (by have h2 : k 0 = m 0 := h2; omega))
    (fun k m h1 => by omega)
    (fun k => by rw [hf0, hf0]; push_cast; ring)
  -- the place `t = ∞`
  obtain ⟨B, hB, hBmax, hB6⟩ := exists_index hQ 3 1 (F := f (3 * I * l / 4) (I * l / 4))
    (G := f (-(I * l / 4)) (-(3 * I * l / 4))) hac (by rw [hf0]; simp [hlc])
    (by rw [hf0]; simp [hlc]) (by
      intro ε hε t ht
      obtain ⟨φ, hφ⟩ := hpar t ht
      have ht0 : t ≠ 0 := by rw [← hφ]; exact exp_ne_zero _
      have hφ' : exp ((-φ : ℝ) * I) = t⁻¹ := by
        rw [← hφ, ← Complex.exp_neg]; congr 1; push_cast; ring
      have h1 := hcurve ε hε (-φ)
      rw [hφ'] at h1
      rw [hfe, hfe, ← h1]
      congr 2
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]; field_simp; ring_nf
      · simp only [Fin.mk_one, Matrix.cons_val_one]; field_simp; ring_nf) (fun k => k 1)
    (κ := -(I * l / 2)) (μ := -(I * l / 4)) (by simp [hlc])
    (fun k m h1 h2 => hext (by have h2 : k 1 = m 1 := h2; omega) h2)
    (fun k m h1 => by omega)
    (fun k => by rw [hf0, hf0]; push_cast; ring)
  have h1 := hAmax B hB
  have h2 := hBmax A hA
  have h12 := le_totalDegree hB
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two] at h12
  have hA6 : 6 ≤ A 0 := hA6
  have hB6 : 6 ≤ B 1 := hB6
  omega

/-- The total degree does not grow under a linear substitution. -/
lemma totalDegree_substitution (P : MvPolynomial (Fin 2) ℂ) {u v : MvPolynomial (Fin 2) ℂ}
    (hu : u.totalDegree ≤ 1) (hv : v.totalDegree ≤ 1) :
    (aeval ![u, v] P).totalDegree ≤ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => ?_
  have h1 := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two] at h1
  rw [← Finsupp.prod, Finsupp.prod_fintype _ _ fun i => pow_zero _, Fin.prod_univ_two]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)).trans ?_
  have h2 : d 0 * u.totalDegree ≤ d 0 * 1 := Nat.mul_le_mul_left _ hu
  have h3 : d 1 * v.totalDegree ≤ d 1 * 1 := Nat.mul_le_mul_left _ hv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- A polynomial in the real coordinates that vanishes on `S` gives one in `z` and `z̄`, of no
larger degree. -/
lemma exists_conj {S : Set ℂ} {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0)
    (h : ∀ z ∈ S, eval ![z.re, z.im] P = 0) : ∃ Q : MvPolynomial (Fin 2) ℂ, Q ≠ 0 ∧
      Q.totalDegree ≤ P.totalDegree ∧ ∀ z ∈ S, eval ![z, starRingEnd ℂ z] Q = 0 := by
  set u : MvPolynomial (Fin 2) ℂ := C (1 / 2) * (X 0 + X 1) with hu
  set v : MvPolynomial (Fin 2) ℂ := C (1 / (2 * I)) * (X 0 - X 1) with hv
  set Pc : MvPolynomial (Fin 2) ℂ := map (algebraMap ℝ ℂ) P with hPc
  have hev : ∀ x y : ℂ, eval ![x, y] (aeval ![u, v] Pc) =
      eval ![(x + y) / 2, (x - y) / (2 * I)] Pc := by
    intro x y
    rw [← aeval_eq_eval, ← aeval_eq_eval]
    change (aeval _) ((aeval _) Pc) = _
    rw [comp_aeval_apply]
    congr 2
    funext i
    fin_cases i
    · simp [hu]; ring
    · simp only [hv, Fin.mk_one, Matrix.cons_val_one, map_mul, map_sub, aeval_C, aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_fin_one]
      change 1 / (2 * I) * (x - y) = _
      ring
  have hreal : ∀ x y : ℝ, eval ![(x : ℂ), (y : ℂ)] Pc = ((eval ![x, y] P : ℝ) : ℂ) := by
    intro x y
    rw [hPc, eval_map]
    have := eval₂_comp_left (algebraMap ℝ ℂ) (RingHom.id ℝ) ![x, y] P
    rw [RingHom.comp_id] at this
    change _ = algebraMap ℝ ℂ (eval₂ (RingHom.id ℝ) ![x, y] P)
    rw [this]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hne : aeval ![u, v] Pc ≠ 0 := by
    intro h0
    refine hP (MvPolynomial.funext fun x => ?_)
    have h1 := hev (x 0 + x 1 * I) (x 0 - x 1 * I)
    have e0 : ((x 0 : ℂ) + x 1 * I + (x 0 - x 1 * I)) / 2 = (x 0 : ℝ) := by ring
    have e1 : ((x 0 : ℂ) + x 1 * I - (x 0 - x 1 * I)) / (2 * I) = (x 1 : ℝ) := by
      field_simp; ring
    rw [h0, map_zero, e0, e1, hreal] at h1
    have h2 : eval ![x 0, x 1] P = 0 := by exact_mod_cast h1.symm
    have e : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
    rw [e] at h2
    rw [h2, map_zero]
  refine ⟨_, hne, (totalDegree_substitution Pc ?_ ?_).trans
    (Finset.sup_mono (support_map_subset _ _)), fun z hz => ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_add _ _).trans (by simp [totalDegree_X])
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  · rw [hev]
    have e0 : (z + starRingEnd ℂ z) / 2 = (z.re : ℝ) := by
      rw [Complex.add_conj]; push_cast; ring
    have e1 : (z - starRingEnd ℂ z) / (2 * I) = (z.im : ℝ) := by
      rw [Complex.sub_conj]; push_cast; field_simp
    rw [e0, e1, hreal, h z hz, Complex.ofReal_zero]

/-- The equation `sextic` as a polynomial. -/
noncomputable def sexticPoly (l a : ℝ) : MvPolynomial (Fin 2) ℝ :=
  sextic (C l) (C a) (X 0) (X 1)

lemma eval_sexticPoly (l a x y : ℝ) : eval ![x, y] (sexticPoly l a) = sextic l a x y := by
  simp [sexticPoly, sextic]

lemma sexticPoly_ne_zero (l a : ℝ) : sexticPoly l a ≠ 0 := by
  intro h0
  set x := √((3 * l ^ 2 + 4 * a ^ 2) / 3 + 1) with hx
  have hx2 : x ^ 2 = (3 * l ^ 2 + 4 * a ^ 2) / 3 + 1 := Real.sq_sqrt (by positivity)
  have h1 := eval_sexticPoly l a x 0
  rw [h0, map_zero, sextic] at h1
  have h2 : 3 * l ^ 2 + 4 * a ^ 2 - 3 * (x ^ 2 + 0 ^ 2) = -3 := by rw [hx2]; ring
  rw [h2] at h1
  nlinarith [sq_nonneg (18 * a * l ^ 2 - 8 * a ^ 3 + 9 * a * (x ^ 2 + 0 ^ 2) - 27 * l * x * 0)]

lemma sexticPoly_vanishes (l a : ℝ) : ∀ z ∈ range (supportCurve (offsetSupport l a)),
    eval ![z.re, z.im] (sexticPoly l a) = 0 := by
  rintro _ ⟨φ, rfl⟩
  rw [eval_sexticPoly]; exact (offset_sextic l a φ).2.2

lemma totalDegree_sexticPoly (l a : ℝ) : (sexticPoly l a).totalDegree ≤ 6 := by
  have hX : ∀ i : Fin 2, (X i ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := fun i => by
    rw [totalDegree_X_pow]
  have hr : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
    (totalDegree_add _ _).trans (max_le (hX 0) (hX 1))
  have e : sexticPoly l a = (C (3 * l ^ 2 + 4 * a ^ 2) - C 3 * (X 0 ^ 2 + X 1 ^ 2)) ^ 3 -
      (C (18 * a * l ^ 2 - 8 * a ^ 3) + C (9 * a) * (X 0 ^ 2 + X 1 ^ 2) -
        C (27 * l) * (X 0 * X 1)) ^ 2 := by
    rw [sexticPoly, sextic]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
  rw [e]
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_pow _ _).trans ?_
    have : (C (3 * l ^ 2 + 4 * a ^ 2) - C 3 * (X 0 ^ 2 + X 1 ^ 2) :
        MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
      refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; omega) ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]; exact hr
    omega
  · refine (totalDegree_pow _ _).trans ?_
    have : (C (18 * a * l ^ 2 - 8 * a ^ 3) + C (9 * a) * (X 0 ^ 2 + X 1 ^ 2) -
        C (27 * l) * (X 0 * X 1) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
        (by rw [totalDegree_C]; omega) ?_)) ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]; exact hr
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, totalDegree_X]
    omega

/-- **Proposition 6.3**: the offset by `a` of the astroid of tangent length `l` is a curve of
order 6. -/
theorem offset_order {l : ℝ} (hl : l ≠ 0) (a : ℝ) :
    HasOrder (range (supportCurve (offsetSupport l a))) 6 := by
  have hlow : ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 →
      (∀ z ∈ range (supportCurve (offsetSupport l a)), eval ![z.re, z.im] P = 0) →
        6 ≤ P.totalDegree := by
    intro P hP h
    obtain ⟨Q, hQ, hd, hv⟩ := exists_conj hP h
    exact (six_le hl a hQ hv).trans hd
  have hv := sexticPoly_vanishes l a
  exact ⟨⟨_, sexticPoly_ne_zero l a, le_antisymm (totalDegree_sexticPoly l a)
    (hlow _ (sexticPoly_ne_zero l a) hv), hv⟩, by rintro k ⟨P, hP, rfl, h⟩; exact hlow P hP h⟩

/-- **Proposition 6.3**: for `a ≠ 0` the parallel curve at the distance `|a|`, which consists of the
offsets by `a` and by `-a`, has order 12. -/
theorem parallel_order {l a : ℝ} (hl : l ≠ 0) (ha : a ≠ 0) :
    HasOrder (range (supportCurve (offsetSupport l a)) ∪
      range (supportCurve (offsetSupport l (-a)))) 12 := by
  have hlow : ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 →
      (∀ z ∈ range (supportCurve (offsetSupport l a)) ∪
        range (supportCurve (offsetSupport l (-a))), eval ![z.re, z.im] P = 0) →
          12 ≤ P.totalDegree := by
    intro P hP h
    obtain ⟨Q, hQ, hd, hv⟩ := exists_conj hP h
    exact (twelve_le hl ha hQ hv).trans hd
  have hne : sexticPoly l a * sexticPoly l (-a) ≠ 0 :=
    mul_ne_zero (sexticPoly_ne_zero l a) (sexticPoly_ne_zero l (-a))
  have hv : ∀ z ∈ range (supportCurve (offsetSupport l a)) ∪
      range (supportCurve (offsetSupport l (-a))),
        eval ![z.re, z.im] (sexticPoly l a * sexticPoly l (-a)) = 0 := by
    rintro z (hz | hz)
    · rw [map_mul, sexticPoly_vanishes l a z hz, zero_mul]
    · rw [map_mul, sexticPoly_vanishes l (-a) z hz, mul_zero]
  have hd : (sexticPoly l a * sexticPoly l (-a)).totalDegree ≤ 12 :=
    (totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_sexticPoly l a) (totalDegree_sexticPoly l (-a)))
  exact ⟨⟨_, hne, le_antisymm hd (hlow _ hne hv), hv⟩,
    by rintro k ⟨P, hP, rfl, h⟩; exact hlow P hP h⟩

end AstroidTower
