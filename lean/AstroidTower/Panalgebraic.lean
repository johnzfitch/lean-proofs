/-
"The Astroid Tower", Proposition 8.2 (panalgebraic boundary): the definition and the tools for the
proofs that a curve is not panalgebraic. The curves themselves are in
`PanalgebraicExceptions.lean`, `PanalgebraicClothoid.lean` and `EulerCurve.lean`, and curves that are
in the class in `PanalgebraicExamples.lean`.

A polynomial that vanishes at infinitely many points is zero. So if `F (z, s z) = 0` for an analytic
`s` with a period `c`, then `F` vanishes at `(z + k c, s z)` for all integers `k`, and each
coefficient of `F` as a polynomial in the first variable vanishes along `s`. This removes one
variable (`eval_coeff_eqOn`). For a polynomial in two variables it gives a contradiction when `s`
takes infinitely many values (`eq_zero_of_periodic`).
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination

namespace AstroidTower

open MvPolynomial Set Filter Topology

/-- **Proposition 8.2, the definition.** The graph of `y` over the interval `(a, b)` is
panalgebraic: `y` is differentiable there and satisfies an equation `F(x, y, y') = 0` with an
irreducible polynomial `F` in three variables with real coefficients. `F` may be free of `y'`, so
that algebraic curves are included. -/
def Panalgebraic (y : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ x ∈ Ioo a b, DifferentiableAt ℝ y x) ∧ ∃ F : MvPolynomial (Fin 3) ℝ, Irreducible F ∧
    ∀ x ∈ Ioo a b, eval ![x, y x, deriv y x] F = 0

/-! ### Polynomials that vanish at many points -/

lemma eval_cast {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) :
    eval (fun i => (v i : ℂ)) (map Complex.ofRealHom F) = ((eval v F : ℝ) : ℂ) := by
  rw [eval_map]
  exact (eval₂_comp Complex.ofRealHom v F).symm

lemma map_ofReal_ne_zero {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) :
    map Complex.ofRealHom F ≠ 0 := by
  intro h
  refine hF (MvPolynomial.funext fun v => ?_)
  have := eval_cast F v
  rw [h, map_zero] at this
  rw [map_zero]
  exact_mod_cast this.symm

/-- If a polynomial vanishes at `(t, s)` for infinitely many `t`, its coefficients as a polynomial
in the first variable vanish at `s`. -/
lemma eval_coeff_eq_zero {n : ℕ} {F : MvPolynomial (Fin (n + 1)) ℂ} {s : Fin n → ℂ} {T : Set ℂ}
    (hT : T.Infinite) (h : ∀ t ∈ T, eval (Fin.cons t s : Fin (n + 1) → ℂ) F = 0) (i : ℕ) :
    eval s ((finSuccEquiv ℂ n F).coeff i) = 0 := by
  have h0 : Polynomial.map (eval s) (finSuccEquiv ℂ n F) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (hT.mono fun t ht => ?_)
    change Polynomial.eval t _ = 0
    rw [← eval_eq_eval_mv_eval']
    exact h t ht
  rw [← Polynomial.coeff_map, h0, Polynomial.coeff_zero]

lemma exists_coeff_ne_zero {n : ℕ} {F : MvPolynomial (Fin (n + 1)) ℂ} (hF : F ≠ 0) :
    ∃ i, (finSuccEquiv ℂ n F).coeff i ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have h1 : finSuccEquiv ℂ n F = 0 :=
    Polynomial.ext fun i => by rw [h i, Polynomial.coeff_zero]
  exact hF ((map_eq_zero_iff _ (finSuccEquiv ℂ n).injective).1 h1)

lemma eq_zero_of_infinite_one {G : MvPolynomial (Fin 1) ℂ} {T : Set ℂ} (hT : T.Infinite)
    (h : ∀ t ∈ T, eval ![t] G = 0) : G = 0 := by
  by_contra hG
  obtain ⟨i, hi⟩ := exists_coeff_ne_zero hG
  refine hi (MvPolynomial.funext fun v => ?_)
  rw [map_zero]
  refine eval_coeff_eq_zero hT (fun t ht => ?_) i
  have e : (Fin.cons t v : Fin 1 → ℂ) = ![t] := by
    funext j; fin_cases j; rfl
  rw [e]
  exact h t ht

/-! ### Analytic functions with a period -/

lemma analyticOnNhd_eval {n : ℕ} {U : Set ℂ} {s : ℂ → Fin n → ℂ}
    (hs : ∀ i, AnalyticOnNhd ℂ (fun z => s z i) U) (F : MvPolynomial (Fin n) ℂ) :
    AnalyticOnNhd ℂ (fun z => eval (s z) F) U :=
  AnalyticOnNhd.aeval_mvPolynomial hs F

/-- **Removal of a variable.** Let `s` be analytic on the connected set `U` and periodic on an open
part `V` of it. If `F (z, s z) = 0` for points `z` that accumulate in `U`, then the coefficients of
`F`, as a polynomial in the first variable, vanish at `s z` for all `z` in `U`. -/
lemma eval_coeff_eqOn {n : ℕ} {U V : Set ℂ} (hU : IsPreconnected U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hVn : V.Nonempty) {c : ℂ} (hc : c ≠ 0) (hVc : ∀ z ∈ V, z + c ∈ V) {s : ℂ → Fin n → ℂ}
    (hs : ∀ i, AnalyticOnNhd ℂ (fun z => s z i) U) (hsc : ∀ z ∈ V, s (z + c) = s z)
    {F : MvPolynomial (Fin (n + 1)) ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (h : ∃ᶠ z in 𝓝[≠] z₀, eval (Fin.cons z (s z) : Fin (n + 1) → ℂ) F = 0) (i : ℕ) :
    ∀ z ∈ U, eval (s z) ((finSuccEquiv ℂ n F).coeff i) = 0 := by
  have hA : AnalyticOnNhd ℂ (fun z => eval (Fin.cons z (s z) : Fin (n + 1) → ℂ) F) U := by
    refine analyticOnNhd_eval (fun j => ?_) F
    refine Fin.cases ?_ (fun j => ?_) j
    · exact analyticOnNhd_id
    · exact hs j
  have h0 := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero hU hz₀ h
  have hk : ∀ k : ℕ, ∀ z ∈ V, z + k * c ∈ V ∧ s (z + k * c) = s z := by
    intro k
    induction k with
    | zero => intro z hz; simpa using hz
    | succ k ih =>
      intro z hz
      obtain ⟨h1, h2⟩ := ih z hz
      have e : z + (k + 1 : ℕ) * c = z + k * c + c := by push_cast; ring
      rw [e]
      exact ⟨hVc _ h1, (hsc _ h1).trans h2⟩
  have h1 : ∀ z ∈ V, eval (s z) ((finSuccEquiv ℂ n F).coeff i) = 0 := by
    intro z hz
    refine eval_coeff_eq_zero (T := range fun k : ℕ => z + k * c) ?_ ?_ i
    · refine infinite_range_of_injective fun k l hkl => ?_
      have h2 : (k : ℂ) * c = l * c := add_left_cancel hkl
      exact_mod_cast mul_right_cancel₀ hc h2
    · rintro _ ⟨k, rfl⟩
      obtain ⟨h2, h3⟩ := hk k z hz
      have h4 : eval (Fin.cons (z + k * c) (s (z + k * c)) : Fin (n + 1) → ℂ) F = 0 := h0 (hVU h2)
      rwa [h3] at h4
  obtain ⟨v, hv⟩ := hVn
  exact fun z hz => (analyticOnNhd_eval hs _).eqOn_zero_of_preconnected_of_eventuallyEq_zero hU
    (hVU hv) (Filter.eventually_of_mem (hV.mem_nhds hv) h1) hz

/-- A non-zero polynomial in two variables does not vanish at `(z, f z)` when `f` is analytic,
periodic, and takes infinitely many values: `f` and the identity are algebraically independent. -/
lemma eq_zero_of_periodic {U : Set ℂ} (hU : IsPreconnected U) (hUo : IsOpen U) {c : ℂ}
    (hc : c ≠ 0) (hUc : ∀ z ∈ U, z + c ∈ U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hfc : ∀ z ∈ U, f (z + c) = f z) (hinf : (f '' U).Infinite) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    {H : MvPolynomial (Fin 2) ℂ} (h : ∃ᶠ z in 𝓝[≠] z₀, eval ![z, f z] H = 0) : H = 0 := by
  by_contra hH
  obtain ⟨i, hi⟩ := exists_coeff_ne_zero hH
  refine hi (eq_zero_of_infinite_one hinf ?_)
  rintro _ ⟨z, hz, rfl⟩
  refine eval_coeff_eqOn hU hUo subset_rfl ⟨z₀, hz₀⟩ hc hUc (s := fun z => ![f z]) (fun j => ?_)
    (fun z hz => by rw [hfc z hz]) hz₀ h i z hz
  fin_cases j
  exact hf

/-! ### Passing to the square of a variable -/

section parity
open Polynomial

/-- The even and the odd part of a polynomial. -/
lemma even_add_odd_part {R : Type*} [CommSemiring R] (p : R[X]) :
    p = expand R 2 (contract 2 p) + Polynomial.X * expand R 2 (contract 2 p.divX) := by
  ext n
  rw [Polynomial.coeff_add, coeff_expand two_pos]
  rcases n with _ | n
  · simp [coeff_contract]
  · rw [Polynomial.coeff_X_mul, coeff_expand two_pos, coeff_contract two_ne_zero,
      coeff_contract two_ne_zero, coeff_divX]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have h1 : ¬ 2 ∣ 2 * k + 1 := by omega
      have h2 : 2 * k / 2 * 2 + 1 = 2 * k + 1 := by omega
      rw [ite_eq_right h1, ite_eq_left (dvd_mul_right 2 k), h2, zero_add]
    · have h1 : 2 ∣ 2 * k + 1 + 1 := ⟨k + 1, by ring⟩
      have h2 : ¬ 2 ∣ 2 * k + 1 := by omega
      have h3 : (2 * k + 1 + 1) / 2 * 2 = 2 * k + 1 + 1 := by omega
      rw [ite_eq_left h1, ite_eq_right h2, h3, add_zero]

/-- The product `p(X) p(-X)` is a polynomial in `X²`, and it is not zero. -/
lemma exists_norm {R : Type*} [CommRing R] [IsDomain R] {p : R[X]} (hp : p ≠ 0) :
    ∃ q : R[X], q ≠ 0 ∧ ∀ {S : Type*} [CommRing S] (φ : R →+* S) (w : S),
      Polynomial.eval w (p.map φ) = 0 → Polynomial.eval (w ^ 2) (q.map φ) = 0 := by
  have hdec := even_add_odd_part p
  set E := contract 2 p
  set O := contract 2 p.divX
  refine ⟨E ^ 2 - Polynomial.X * O ^ 2, fun h => ?_, fun φ w h => ?_⟩
  · have h1 : E ^ 2 = Polynomial.X * O ^ 2 := sub_eq_zero.1 h
    rcases eq_or_ne O 0 with hO | hO
    · rw [hO, zero_pow two_ne_zero, mul_zero] at h1
      have hE : E = 0 := pow_eq_zero_iff two_ne_zero |>.1 h1
      rw [hO, hE] at hdec
      exact hp (by simpa using hdec)
    · have h2 := congrArg natDegree h1
      rw [natDegree_pow, natDegree_X_mul (pow_ne_zero 2 hO), natDegree_pow] at h2
      omega
  · rw [hdec] at h
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, map_expand,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, expand_eval] at h
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    linear_combination (Polynomial.eval (w ^ 2) (E.map φ) -
      w * Polynomial.eval (w ^ 2) (O.map φ)) * h

end parity

/-- A relation between `w` and `x` gives a relation between `x` and `w²`. -/
lemma exists_sq_relation {c : MvPolynomial (Fin 2) ℂ} (hc : c ≠ 0) :
    ∃ N : MvPolynomial (Fin 2) ℂ, N ≠ 0 ∧
      ∀ w x : ℂ, eval ![w, x] c = 0 → eval ![x, w ^ 2] N = 0 := by
  have hp : finSuccEquiv ℂ 1 c ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv ℂ 1).injective).2 hc
  obtain ⟨q, hq, h⟩ := exists_norm.{0, 0} hp
  refine ⟨rename (Equiv.swap (0 : Fin 2) 1) ((finSuccEquiv ℂ 1).symm q), ?_, fun w x hw => ?_⟩
  · rw [Ne, map_eq_zero_iff _ (rename_injective _ (Equiv.injective _)),
      map_eq_zero_iff _ (finSuccEquiv ℂ 1).symm.injective]
    exact hq
  · have e1 : (![x, w ^ 2] ∘ Equiv.swap (0 : Fin 2) 1 : Fin 2 → ℂ) = Fin.cons (w ^ 2) ![x] := by
      funext j; fin_cases j <;> rfl
    have e2 : (![w, x] : Fin 2 → ℂ) = Fin.cons w ![x] := rfl
    rw [eval_rename, e1, eval_eq_eval_mv_eval', AlgEquiv.apply_symm_apply]
    rw [e2, eval_eq_eval_mv_eval'] at hw
    exact h _ w hw

/-- Exchange of the two variables. -/
lemma exists_swap_relation {c : MvPolynomial (Fin 2) ℂ} (hc : c ≠ 0) :
    ∃ N : MvPolynomial (Fin 2) ℂ, N ≠ 0 ∧ ∀ w x : ℂ, eval ![w, x] c = 0 → eval ![x, w] N = 0 := by
  refine ⟨rename (Equiv.swap (0 : Fin 2) 1) c, ?_, fun w x hw => ?_⟩
  · rw [Ne, map_eq_zero_iff _ (rename_injective _ (Equiv.injective _))]
    exact hc
  · have e1 : (![x, w] ∘ Equiv.swap (0 : Fin 2) 1 : Fin 2 → ℂ) = ![w, x] := by
      funext j; fin_cases j <;> rfl
    rw [eval_rename, e1, hw]

/-! ### Passing between real and complex points -/

/-- A property that holds near `x₁` on the graph of a function `g` with `g' (x₁) ≠ 0` holds at
points that accumulate at `g x₁`. -/
lemma frequently_of_eventually {g : ℝ → ℝ} {g' x₁ : ℝ} (hg : HasDerivAt g g' x₁) (hg' : g' ≠ 0)
    {p : ℂ → Prop} (h : ∀ᶠ x in 𝓝 x₁, p (g x)) : ∃ᶠ z in 𝓝[≠] (g x₁ : ℂ), p z := by
  have h1 : Tendsto (fun x : ℝ => (g x : ℂ)) (𝓝[≠] x₁) (𝓝[≠] (g x₁ : ℂ)) :=
    hg.ofReal_comp.tendsto_nhdsNE (by exact_mod_cast hg')
  exact h1.frequently (h.filter_mono nhdsWithin_le_nhds).frequently

/-! ### The irreducibility in the definition -/

/-- For an analytic function on an interval the irreducibility of the equation costs nothing: if any
non-zero polynomial vanishes along the graph, one of its irreducible factors does. -/
theorem panalgebraic_of_ne_zero {y : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hy : AnalyticOnNhd ℝ y (Ioo a b)) {F : MvPolynomial (Fin 3) ℝ} (hF : F ≠ 0)
    (h : ∀ x ∈ Ioo a b, eval ![x, y x, deriv y x] F = 0) : Panalgebraic y a b := by
  refine ⟨fun x hx => (hy x hx).differentiableAt, ?_⟩
  have hA : ∀ G : MvPolynomial (Fin 3) ℝ,
      AnalyticOnNhd ℝ (fun x => eval ![x, y x, deriv y x] G) (Ioo a b) := by
    intro G
    refine AnalyticOnNhd.aeval_mvPolynomial (f := fun x : ℝ => ![x, y x, deriv y x]) (fun i => ?_) G
    fin_cases i
    exacts [analyticOnNhd_id, hy, hy.deriv]
  obtain ⟨m, hm⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 hab
  obtain ⟨f, hf, u, hu⟩ := WfDvdMonoid.exists_factors F hF
  have h1 : ∀ x ∈ Ioo a b, eval ![x, y x, deriv y x] f.prod = 0 := by
    intro x hx
    have h2 := h x hx
    rw [← hu, map_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_right
      ((u.isUnit.map (eval ![x, y x, deriv y x])).ne_zero)
  clear hu h hF
  induction f using Multiset.induction_on with
  | empty =>
    have := h1 m hm
    simp at this
  | cons G f ih =>
    simp only [Multiset.prod_cons, map_mul] at h1
    rcases (hA G).eq_zero_or_eq_zero_of_mul_eq_zero (hA f.prod) h1 isPreconnected_Ioo with h2 | h2
    · exact ⟨G, hf G (Multiset.mem_cons_self G f), h2⟩
    · exact ih (fun b hb => hf b (Multiset.mem_cons_of_mem hb)) h2

end AstroidTower
