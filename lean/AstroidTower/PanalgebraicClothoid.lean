/-
"The Astroid Tower", Proposition 8.2 (panalgebraic boundary): the clothoid is not panalgebraic, in
any position and of any size.

Put `P = ∫ e`, `Q = ∫ e⁻¹` and `e = exp (iπs²/2)`. The coordinates of a point of the clothoid are
affine functions of `P` and `Q`, and the slope of the tangent is a rational function of `e`. So an
equation `F (x, y, y') = 0` gives a relation `∑ G_{ijk} P^i Q^j e^k = 0`. `relation_eq_zero` shows
that there is no such relation, even with coefficients that are polynomials in the parameter `s`.
The proof is in the manner of Ostrowski: from a relation of least degree in `P` and `Q`, and with
the least number of terms of this degree, one gets by differentiation a smaller one, which has to
be zero. That gives a rational solution of the equation `w' + c s w = const` or `w' = c s w`, and
there is none except zero.
-/
import AstroidTower.Clothoid
import AstroidTower.Panalgebraic
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination

namespace AstroidTower

open Polynomial Set Filter Topology

/-! ### Two linear differential equations without rational solutions -/

/-- `w' = c s w` has no rational solution `w = q / r ≠ 0` for `c ≠ 0`. -/
lemma coeff_eq_zero_of_wronskian {c : ℂ} {r q : ℂ[X]} (hr : r ≠ 0) (hq : q ≠ 0)
    (h : r * derivative q - derivative r * q = C c * X * r * q) : c = 0 := by
  by_contra hc
  have h1 : (C c * X * r * q).natDegree = r.natDegree + q.natDegree + 1 := by
    rw [show C c * X * r * q = C c * (X * (r * q)) by ring, natDegree_C_mul hc,
      natDegree_X_mul (mul_ne_zero hr hq), natDegree_mul hr hq]
  have h2 : (r * derivative q - derivative r * q).natDegree ≤ r.natDegree + q.natDegree := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans
        (add_le_add le_rfl ((natDegree_derivative_le q).trans (Nat.sub_le _ _)))
    · exact natDegree_mul_le.trans
        (add_le_add ((natDegree_derivative_le r).trans (Nat.sub_le _ _)) le_rfl)
  rw [h, h1] at h2
  omega

/-- `w' + c s w = C₀` has no rational solution `w = p / r` for `c ≠ 0` and `C₀ ≠ 0`. -/
lemma const_eq_zero_of_linear {c C₀ : ℂ} (hc : c ≠ 0) {r p : ℂ[X]} (hr : r ≠ 0)
    (h : r * derivative p - derivative r * p + C c * X * r * p = C C₀ * r ^ 2) : C₀ = 0 := by
  -- lowest terms
  obtain ⟨g, r₁, p₁, hg, hr₁, hp₁, hcop⟩ : ∃ g r₁ p₁ : ℂ[X], g ≠ 0 ∧ r = g * r₁ ∧ p = g * p₁ ∧
      IsCoprime r₁ p₁ := by
    have hg : EuclideanDomain.gcd r p ≠ 0 := fun h0 => hr (EuclideanDomain.gcd_eq_zero_iff.1 h0).1
    obtain ⟨r₁, hr₁⟩ := EuclideanDomain.gcd_dvd_left r p
    obtain ⟨p₁, hp₁⟩ := EuclideanDomain.gcd_dvd_right r p
    refine ⟨_, r₁, p₁, hg, hr₁, hp₁, EuclideanDomain.gcdA r p, EuclideanDomain.gcdB r p, ?_⟩
    have hb := EuclideanDomain.gcd_eq_gcd_ab r p
    refine mul_left_cancel₀ hg ?_
    calc EuclideanDomain.gcd r p * (EuclideanDomain.gcdA r p * r₁ + EuclideanDomain.gcdB r p * p₁)
        = EuclideanDomain.gcd r p * r₁ * EuclideanDomain.gcdA r p +
            EuclideanDomain.gcd r p * p₁ * EuclideanDomain.gcdB r p := by ring
      _ = EuclideanDomain.gcd r p * 1 := by rw [← hr₁, ← hp₁, ← hb, mul_one]
  have hr₁0 : r₁ ≠ 0 := by
    rintro rfl
    exact hr (by rw [hr₁, mul_zero])
  have h1 : r₁ * derivative p₁ - derivative r₁ * p₁ + C c * X * r₁ * p₁ = C C₀ * r₁ ^ 2 := by
    refine mul_left_cancel₀ (pow_ne_zero 2 hg) ?_
    rw [hr₁, hp₁, derivative_mul, derivative_mul] at h
    linear_combination h
  -- the denominator is constant
  have h2 : r₁ ∣ derivative r₁ := by
    refine hcop.dvd_of_dvd_mul_right ⟨derivative p₁ + C c * X * p₁ - C C₀ * r₁, ?_⟩
    linear_combination -h1
  have h3 : derivative r₁ = 0 := by
    by_contra h0
    exact absurd (degree_le_of_dvd h2 h0) (not_le.2 (degree_derivative_lt hr₁0))
  have h4 : r₁.natDegree = 0 := derivative_eq_zero.1 h3
  have h5 : derivative p₁ + C c * X * p₁ = C C₀ * r₁ := by
    refine mul_left_cancel₀ hr₁0 ?_
    rw [h3] at h1
    linear_combination h1
  by_contra hC
  have hp₁0 : p₁ ≠ 0 := by
    rintro rfl
    simp only [map_zero, mul_zero, add_zero] at h5
    exact mul_ne_zero (C_ne_zero.2 hC) hr₁0 h5.symm
  have h6 : (C c * X * p₁).natDegree = p₁.natDegree + 1 := by
    rw [mul_assoc, natDegree_C_mul hc, natDegree_X_mul hp₁0]
  have h7 : (C C₀ * r₁ - derivative p₁).natDegree ≤ p₁.natDegree := by
    refine (natDegree_sub_le _ _).trans
      (max_le ?_ ((natDegree_derivative_le p₁).trans (Nat.sub_le _ _)))
    rw [natDegree_C_mul hC, h4]
    exact Nat.zero_le _
  rw [show C C₀ * r₁ - derivative p₁ = C c * X * p₁ by linear_combination -h5, h6] at h7
  omega

/-! ### Relations between two primitives and an exponential -/

/-- The exponents `(i, j, k)` of a term `P^i Q^j e^k`. -/
abbrev Expo : Type := ℕ × ℕ × ℤ

/-- The value `∑ G_{ijk}(s) P(s)^i Q(s)^j e(s)^k` of a family of coefficients at `s`. -/
noncomputable def relVal (P Q e : ℝ → ℂ) (s : ℝ) : (Expo →₀ ℂ[X]) →+ ℂ :=
  Finsupp.liftAddHom fun m =>
    { toFun := fun p => p.eval (s : ℂ) * P s ^ m.1 * Q s ^ m.2.1 * e s ^ m.2.2
      map_zero' := by simp
      map_add' := fun p q => by rw [eval_add]; ring }

lemma relVal_single (P Q e : ℝ → ℂ) (s : ℝ) (m : Expo) (p : ℂ[X]) :
    relVal P Q e s (Finsupp.single m p) =
      p.eval (s : ℂ) * P s ^ m.1 * Q s ^ m.2.1 * e s ^ m.2.2 :=
  Finsupp.liftAddHom_apply_single _ _ _

/-- The coefficients of the derivative, for `P' = l e`, `Q' = l e⁻¹` and `e' = c s e`. -/
noncomputable def relDer (c l : ℂ) : (Expo →₀ ℂ[X]) →+ (Expo →₀ ℂ[X]) :=
  Finsupp.liftAddHom fun m =>
    { toFun := fun p => Finsupp.single m (derivative p + C (c * m.2.2) * X * p) +
        Finsupp.single (m.1 - 1, m.2.1, m.2.2 + 1) (C (l * m.1) * p) +
        Finsupp.single (m.1, m.2.1 - 1, m.2.2 - 1) (C (l * m.2.1) * p)
      map_zero' := by simp
      map_add' := fun p q => by
        simp only [map_add, mul_add, Finsupp.single_add]
        abel }

lemma relDer_single (c l : ℂ) (m : Expo) (p : ℂ[X]) : relDer c l (Finsupp.single m p) =
    Finsupp.single m (derivative p + C (c * m.2.2) * X * p) +
      Finsupp.single (m.1 - 1, m.2.1, m.2.2 + 1) (C (l * m.1) * p) +
      Finsupp.single (m.1, m.2.1 - 1, m.2.2 - 1) (C (l * m.2.1) * p) :=
  Finsupp.liftAddHom_apply_single _ _ _

lemma relVal_smul (P Q e : ℝ → ℂ) (s : ℝ) (r : ℂ[X]) (G : Expo →₀ ℂ[X]) :
    relVal P Q e s (r • G) = r.eval (s : ℂ) * relVal P Q e s G := by
  induction G using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [smul_add, map_add, map_add, hf, hg, mul_add]
  | single m p =>
    rw [Finsupp.smul_single, relVal_single, relVal_single, smul_eq_mul, eval_mul]
    ring

section relations

variable {P Q e : ℝ → ℂ} {c l : ℂ}

lemma hasDerivAt_relVal (hP : ∀ s, HasDerivAt P (l * e s) s)
    (hQ : ∀ s, HasDerivAt Q (l * (e s)⁻¹) s) (he : ∀ s, HasDerivAt e (c * s * e s) s)
    (he0 : ∀ s, e s ≠ 0) (G : Expo →₀ ℂ[X]) (s : ℝ) :
    HasDerivAt (fun s => relVal P Q e s G) (relVal P Q e s (relDer c l G)) s := by
  induction G using Finsupp.induction_linear with
  | zero => simpa using hasDerivAt_const s (0 : ℂ)
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | single m p =>
    obtain ⟨i, j, k⟩ := m
    have h1 : HasDerivAt (fun s : ℝ => p.eval (s : ℂ)) ((derivative p).eval (s : ℂ)) s :=
      (p.hasDerivAt (s : ℂ)).comp_ofReal
    have h2 : HasDerivAt (fun s => P s ^ i) (i * P s ^ (i - 1) * (l * e s)) s := (hP s).pow i
    have h3 : HasDerivAt (fun s => Q s ^ j) (j * Q s ^ (j - 1) * (l * (e s)⁻¹)) s := (hQ s).pow j
    have h4 : HasDerivAt (fun s => e s ^ k) (k * e s ^ (k - 1) * (c * s * e s)) s :=
      (hasDerivAt_zpow k (e s) (Or.inl (he0 s))).comp s (he s)
    have h5 := ((h1.mul h2).mul h3).mul h4
    simp only [relVal_single, relDer_single, map_add]
    refine h5.congr_deriv ?_
    simp only [Pi.mul_apply, eval_add, eval_mul, eval_C, eval_X, zpow_add_one₀ (he0 s),
      zpow_sub_one₀ (he0 s)]
    have := he0 s
    field_simp
    ring

lemma relDer_apply (G : Expo →₀ ℂ[X]) (i j : ℕ) (k : ℤ) : relDer c l G (i, j, k) =
    derivative (G (i, j, k)) + C (c * k) * X * G (i, j, k) +
      C (l * (i + 1)) * G (i + 1, j, k - 1) + C (l * (j + 1)) * G (i, j + 1, k + 1) := by
  induction G using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, Finsupp.add_apply, hf, hg]
    simp only [Finsupp.add_apply, map_add]
    ring
  | single m p =>
    obtain ⟨i₀, j₀, k₀⟩ := m
    rw [relDer_single, Finsupp.add_apply, Finsupp.add_apply]
    congr 1
    · congr 1
      · by_cases h : ((i₀, j₀, k₀) : Expo) = (i, j, k)
        · rw [h, Finsupp.single_eq_same, Finsupp.single_eq_same]
        · simp only [Finsupp.single_apply, ite_eq_right h, map_zero, mul_zero, add_zero]
      · rcases i₀ with _ | n
        · have h : ((0, j₀, k₀) : Expo) ≠ (i + 1, j, k - 1) := by simp
          simp only [Finsupp.single_apply, ite_eq_right h, Nat.cast_zero, mul_zero, map_zero,
            zero_mul, ite_self]
        · by_cases h : ((n, j₀, k₀ + 1) : Expo) = (i, j, k)
          · simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            simp only [add_tsub_cancel_right, Finsupp.single_eq_same]
            push_cast
            rfl
          · have h' : ((n + 1, j₀, k₀) : Expo) ≠ (i + 1, j, k - 1) := by
              simp only [Prod.mk.injEq, ne_eq] at h ⊢
              omega
            simp only [add_tsub_cancel_right, Finsupp.single_apply, ite_eq_right h, ite_eq_right h',
              mul_zero]
    · rcases j₀ with _ | n
      · have h : ((i₀, 0, k₀) : Expo) ≠ (i, j + 1, k + 1) := by simp
        simp only [Finsupp.single_apply, ite_eq_right h, Nat.cast_zero, mul_zero, map_zero,
          zero_mul, ite_self]
      · by_cases h : ((i₀, n, k₀ - 1) : Expo) = (i, j, k)
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp only [add_tsub_cancel_right, sub_add_cancel, Finsupp.single_eq_same]
          push_cast
          rfl
        · have h' : ((i₀, n + 1, k₀) : Expo) ≠ (i, j + 1, k + 1) := by
            simp only [Prod.mk.injEq, ne_eq] at h ⊢
            omega
          simp only [add_tsub_cancel_right, Finsupp.single_apply, ite_eq_right h, ite_eq_right h',
            mul_zero]

/-- The heart of the proof. Let `r` be the coefficient of a term of the highest degree `d` in `P`
and `Q`, and let the derivative be proportional to the relation, with the factor that belongs to
this term. Then `d = 0` and there is no other term. -/
lemma eq_single_of_proportional (hc : c ≠ 0) (hl : l ≠ 0) {G : Expo →₀ ℂ[X]} {d i₀ j₀ : ℕ} {k₀ : ℤ}
    (hd : ∀ m ∈ G.support, m.1 + m.2.1 ≤ d) (h₀ : i₀ + j₀ = d) (hr : G (i₀, j₀, k₀) ≠ 0)
    (h : ∀ m, G (i₀, j₀, k₀) * relDer c l G m =
      (derivative (G (i₀, j₀, k₀)) + C (c * k₀) * X * G (i₀, j₀, k₀)) * G m) :
    i₀ = 0 ∧ j₀ = 0 ∧ G = Finsupp.single (0, 0, k₀) (G (0, 0, k₀)) := by
  set r := G (i₀, j₀, k₀) with hrdef
  have hbig : ∀ i j k, d < i + j → G (i, j, k) = 0 := by
    intro i j k hij
    by_contra h0
    have := hd _ (Finsupp.mem_support_iff.2 h0)
    simp only at this
    omega
  -- all terms of the highest degree have the exponent `k₀`
  have htop : ∀ i j k, i + j = d → k ≠ k₀ → G (i, j, k) = 0 := by
    intro i j k hij hk
    by_contra h0
    have h1 := h (i, j, k)
    rw [relDer_apply, hbig (i + 1) j _ (by omega), hbig i (j + 1) _ (by omega)] at h1
    have h2 : c * (k₀ - k : ℂ) = 0 := by
      refine coeff_eq_zero_of_wronskian hr h0 ?_
      simp only [map_mul, map_sub] at h1 ⊢
      linear_combination h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hc h3
    · exact hk (by exact_mod_cast (sub_eq_zero.1 h3).symm)
  have hi : i₀ = 0 := by
    rcases i₀ with _ | i
    · rfl
    · exfalso
      have h1 := h (i, j₀, k₀ + 1)
      rw [relDer_apply, htop i (j₀ + 1) _ (by omega) (by omega), add_sub_cancel_right,
        ← hrdef] at h1
      have h2 : -(l * (i + 1 : ℂ)) = 0 := by
        refine const_eq_zero_of_linear (p := G (i, j₀, k₀ + 1)) hc hr ?_
        push_cast at h1
        simp only [map_mul, map_add, map_neg, map_one] at h1 ⊢
        linear_combination h1
      exact mul_ne_zero hl (Nat.cast_add_one_ne_zero i) (neg_eq_zero.1 h2)
  have hj : j₀ = 0 := by
    rcases j₀ with _ | j
    · rfl
    · exfalso
      have h1 := h (i₀, j, k₀ - 1)
      rw [relDer_apply, htop (i₀ + 1) j _ (by omega) (by omega), sub_add_cancel, ← hrdef] at h1
      have h2 : -(l * (j + 1 : ℂ)) = 0 := by
        refine const_eq_zero_of_linear (p := G (i₀, j, k₀ - 1)) (neg_ne_zero.2 hc) hr ?_
        push_cast at h1
        simp only [map_mul, map_add, map_sub, map_neg, map_one] at h1 ⊢
        linear_combination h1
      exact mul_ne_zero hl (Nat.cast_add_one_ne_zero j) (neg_eq_zero.1 h2)
  refine ⟨hi, hj, Finsupp.ext fun ⟨i, j, k⟩ => ?_⟩
  subst hi hj
  by_cases h1 : ((0, 0, k₀) : Expo) = (i, j, k)
  · rw [h1, Finsupp.single_eq_same]
  · rw [Finsupp.single_apply, ite_eq_right h1]
    by_cases h2 : i + j = 0
    · refine htop i j k (by omega) fun h3 => h1 ?_
      simp only [Prod.mk.injEq]
      omega
    · exact hbig i j k (by omega)

/-- **There is no relation** `∑ G_{ijk}(s) P(s)^i Q(s)^j e(s)^k = 0` on an interval with polynomials
`G_{ijk}` that are not all zero, if `e' = c s e`, `P' = l e`, `Q' = l e⁻¹` and `c, l ≠ 0`. -/
theorem relation_eq_zero (hc : c ≠ 0) (hl : l ≠ 0) (hP : ∀ s, HasDerivAt P (l * e s) s)
    (hQ : ∀ s, HasDerivAt Q (l * (e s)⁻¹) s) (he : ∀ s, HasDerivAt e (c * s * e s) s)
    (he0 : ∀ s, e s ≠ 0) {a b : ℝ} (hab : a < b) (G : Expo →₀ ℂ[X])
    (hG : ∀ s ∈ Ioo a b, relVal P Q e s G = 0) : G = 0 := by
  have key : ∀ d n : ℕ, ∀ G : Expo →₀ ℂ[X], (∀ m ∈ G.support, m.1 + m.2.1 ≤ d) →
      (G.support.filter fun m => m.1 + m.2.1 = d).card ≤ n →
      (∀ s ∈ Ioo a b, relVal P Q e s G = 0) → G = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
    intro n
    induction n with
    | zero =>
      intro G hd hn hG
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hn
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun m hm => ?_)
        exact hn hm (Nat.le_zero.1 (hd m hm))
      · refine ihd (d - 1) (by omega) _ G (fun m hm => ?_) le_rfl hG
        have h1 := hd m hm
        have h2 := hn hm
        omega
    | succ n ihn =>
      intro G hd hn hG
      rcases (G.support.filter fun m => m.1 + m.2.1 = d).eq_empty_or_nonempty with h0 | ⟨m₀, hm₀⟩
      · exact ihn G hd (by rw [h0, Finset.card_empty]; exact Nat.zero_le _) hG
      obtain ⟨i₀, j₀, k₀⟩ := m₀
      rw [Finset.mem_filter, Finsupp.mem_support_iff] at hm₀
      obtain ⟨hr, h₀⟩ := hm₀
      simp only at h₀
      set r := G (i₀, j₀, k₀) with hrdef
      have hbig : ∀ i j k, d < i + j → G (i, j, k) = 0 := by
        intro i j k hij
        by_contra h1
        have := hd _ (Finsupp.mem_support_iff.2 h1)
        simp only at this
        omega
      -- the smaller relation
      set G₁ : Expo →₀ ℂ[X] :=
        r • relDer c l G - (derivative r + C (c * k₀) * X * r) • G with hG₁
      have hval : ∀ m, G₁ m =
          r * relDer c l G m - (derivative r + C (c * k₀) * X * r) * G m := fun m => by
        rw [hG₁, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
          smul_eq_mul]
      have hG₁0 : G₁ = 0 := by
        have hle : ∀ m ∈ G₁.support, m.1 + m.2.1 ≤ d := by
          rintro ⟨i, j, k⟩ hm
          rw [Finsupp.mem_support_iff, hval, relDer_apply] at hm
          by_contra h1
          simp only [not_le] at h1
          exact hm (by
            rw [hbig i j k h1, hbig (i + 1) j _ (by omega), hbig i (j + 1) _ (by omega)]; simp)
        refine ihn G₁ hle ?_ fun s hs => ?_
        · refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hn)
          refine (Finset.ssubset_iff_of_subset ?_).2 ⟨(i₀, j₀, k₀), ?_, ?_⟩
          · rintro ⟨i, j, k⟩ hm
            rw [Finset.mem_filter, Finsupp.mem_support_iff, hval, relDer_apply] at hm
            obtain ⟨h1, h2⟩ := hm
            simp only at h2
            rw [Finset.mem_filter, Finsupp.mem_support_iff]
            refine ⟨fun h3 => h1 ?_, h2⟩
            rw [h3, hbig (i + 1) j _ (by omega), hbig i (j + 1) _ (by omega)]; simp
          · rw [Finset.mem_filter, Finsupp.mem_support_iff]
            exact ⟨hr, h₀⟩
          · rw [Finset.mem_filter, Finsupp.mem_support_iff, not_and_or, not_not]
            left
            rw [hval, relDer_apply, hbig (i₀ + 1) j₀ _ (by omega), hbig i₀ (j₀ + 1) _ (by omega),
              ← hrdef]
            ring
        · have h1 := hasDerivAt_relVal hP hQ he he0 G s
          have h2 : (fun s => relVal P Q e s G) =ᶠ[𝓝 s] fun _ => 0 :=
            Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hG
          have h3 := h1.unique ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq h2)
          rw [hG₁, map_sub, relVal_smul, relVal_smul, h3, hG s hs, mul_zero, mul_zero, sub_zero]
      have hprop : ∀ m, r * relDer c l G m = (derivative r + C (c * k₀) * X * r) * G m := by
        intro m
        have h1 := hval m
        rw [hG₁0, Finsupp.zero_apply] at h1
        exact (sub_eq_zero.1 h1.symm)
      obtain ⟨hi, hj, hs⟩ := eq_single_of_proportional hc hl hd h₀ hr hprop
      subst hi hj
      -- a single term is not zero
      exfalso
      refine hr (Polynomial.eq_zero_of_infinite_isRoot _
        (((Ioo_infinite hab).image Complex.ofReal_injective.injOn).mono ?_))
      rintro _ ⟨s, hs', rfl⟩
      have h1 := hG s hs'
      rw [hs, relVal_single] at h1
      simp only [pow_zero, mul_one] at h1
      exact (mul_eq_zero.1 h1).resolve_right (zpow_ne_zero _ (he0 s))
  exact key (G.support.sup fun m => m.1 + m.2.1) _ G
    (fun m hm => Finset.le_sup (f := fun m : Expo => m.1 + m.2.1) hm) le_rfl hG

/-- The same for a polynomial in three variables with constant coefficients: `P`, `Q` and `e` are
algebraically independent on every interval. -/
theorem polynomial_eq_zero (hc : c ≠ 0) (hl : l ≠ 0) (hP : ∀ s, HasDerivAt P (l * e s) s)
    (hQ : ∀ s, HasDerivAt Q (l * (e s)⁻¹) s) (he : ∀ s, HasDerivAt e (c * s * e s) s)
    (he0 : ∀ s, e s ≠ 0) {a b : ℝ} (hab : a < b) {H : MvPolynomial (Fin 3) ℂ}
    (hH : ∀ s ∈ Ioo a b, MvPolynomial.eval ![P s, Q s, e s] H = 0) : H = 0 := by
  set φ : (Fin 3 →₀ ℕ) → Expo := fun α => (α 0, α 1, (α 2 : ℤ)) with hφ
  have hinj : Function.Injective φ := by
    intro α β h
    simp only [hφ, Prod.mk.injEq, Nat.cast_inj] at h
    refine Finsupp.ext fun i => ?_
    fin_cases i
    exacts [h.1, h.2.1, h.2.2]
  set G : Expo →₀ ℂ[X] := ∑ α ∈ H.support, Finsupp.single (φ α) (C (H.coeff α)) with hGdef
  have hG0 : G = 0 := by
    refine relation_eq_zero hc hl hP hQ he he0 hab G fun s hs => ?_
    rw [← hH s hs, MvPolynomial.eval_eq', hGdef, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [relVal_single, eval_C, Fin.prod_univ_three]
    simp only [hφ, zpow_natCast, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  refine MvPolynomial.ext _ _ fun β => ?_
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra hβ
  have h1 : G (φ β) = C (H.coeff β) := by
    rw [hGdef, Finsupp.finsetSum_apply, Finset.sum_eq_single β]
    · rw [Finsupp.single_eq_same]
    · intro α _ hα
      rw [Finsupp.single_apply, ite_eq_right fun h => hα (hinj h)]
    · intro h
      exact absurd (MvPolynomial.mem_support_iff.2 hβ) h
  rw [hG0, Finsupp.zero_apply] at h1
  exact hβ (C_eq_zero.1 h1.symm)

end relations

/-! ### From an equation in `x, y, y'` to a relation -/

/-- The equation `F = 0` in terms of `u = x + iy`, `v = x - iy` and `w` with `w² = (1 + iy')/(1 -
iy')`, without denominators. -/
lemma exists_cleared (F : MvPolynomial (Fin 3) ℂ) : ∃ (n : ℕ) (H : MvPolynomial (Fin 3) ℂ),
    ∀ u v w : ℂ, w ^ 2 + 1 ≠ 0 → MvPolynomial.eval ![u, v, w] H = (w ^ 2 + 1) ^ n *
      MvPolynomial.eval ![(u + v) / 2, (u - v) / (2 * Complex.I),
        -Complex.I * (w ^ 2 - 1) / (w ^ 2 + 1)] F := by
  have e0 : ∀ u v w : ℂ, (![u, v, w] : Fin 3 → ℂ) 0 = u := fun _ _ _ => rfl
  have e1 : ∀ u v w : ℂ, (![u, v, w] : Fin 3 → ℂ) 1 = v := fun _ _ _ => rfl
  have e2 : ∀ u v w : ℂ, (![u, v, w] : Fin 3 → ℂ) 2 = w := fun _ _ _ => rfl
  induction F using MvPolynomial.induction_on with
  | C a => exact ⟨0, MvPolynomial.C a, fun u v w _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨n, H, hH⟩ := hp
    obtain ⟨m, K, hK⟩ := hq
    refine ⟨n + m, (MvPolynomial.X 2 ^ 2 + 1) ^ m * H + (MvPolynomial.X 2 ^ 2 + 1) ^ n * K,
      fun u v w hw => ?_⟩
    simp only [map_add, map_mul, map_pow, map_one, MvPolynomial.eval_X, e2, hH u v w hw,
      hK u v w hw]
    ring
  | mul_X p i hp =>
    obtain ⟨n, H, hH⟩ := hp
    have hI := Complex.I_ne_zero
    fin_cases i
    · refine ⟨n + 1, H * ((MvPolynomial.X 2 ^ 2 + 1) * MvPolynomial.C (1 / 2) *
        (MvPolynomial.X 0 + MvPolynomial.X 1)), fun u v w hw => ?_⟩
      simp only [map_add, map_mul, map_pow, map_one, MvPolynomial.eval_X, MvPolynomial.eval_C,
        e0, e1, e2, hH u v w hw, Fin.zero_eta]
      ring
    · refine ⟨n + 1, H * ((MvPolynomial.X 2 ^ 2 + 1) * MvPolynomial.C (1 / (2 * Complex.I)) *
        (MvPolynomial.X 0 - MvPolynomial.X 1)), fun u v w hw => ?_⟩
      simp only [map_add, map_sub, map_mul, map_pow, map_one, MvPolynomial.eval_X,
        MvPolynomial.eval_C, e0, e1, e2, hH u v w hw, Fin.mk_one]
      ring
    · refine ⟨n + 1, H * (MvPolynomial.C (-Complex.I) * (MvPolynomial.X 2 ^ 2 - 1)),
        fun u v w hw => ?_⟩
      simp only [map_sub, map_mul, map_pow, map_one, MvPolynomial.eval_X, MvPolynomial.eval_C, e2,
        hH u v w hw, Fin.reduceFinMk]
      field_simp
      ring

/-- The substitution does not lose a polynomial. -/
lemma eq_zero_of_cleared {F : MvPolynomial (Fin 3) ℂ} (h : ∀ u v w : ℂ, w ^ 2 + 1 ≠ 0 →
    MvPolynomial.eval ![(u + v) / 2, (u - v) / (2 * Complex.I),
      -Complex.I * (w ^ 2 - 1) / (w ^ 2 + 1)] F = 0) : F = 0 := by
  have hI := Complex.I_ne_zero
  have hI2 := Complex.I_sq
  have h1 : ∀ x y z : ℂ, Complex.I + z ≠ 0 → MvPolynomial.eval ![x, y, z] F = 0 := by
    intro x y z hz
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((Complex.I - z) / (Complex.I + z)) two_pos
    have h2 : w ^ 2 + 1 = 2 * Complex.I / (Complex.I + z) := by
      rw [hw]; field_simp; ring
    have h3 : w ^ 2 + 1 ≠ 0 := by
      rw [h2]; exact div_ne_zero (mul_ne_zero two_ne_zero hI) hz
    have h4 := h (x + y * Complex.I) (x - y * Complex.I) w h3
    have e1 : (x + y * Complex.I + (x - y * Complex.I)) / 2 = x := by ring
    have e2 : (x + y * Complex.I - (x - y * Complex.I)) / (2 * Complex.I) = y := by
      field_simp; ring
    have e3 : -Complex.I * (w ^ 2 - 1) / (w ^ 2 + 1) = z := by
      have h5 : w ^ 2 - 1 = -(2 * z) / (Complex.I + z) := by
        rw [hw]; field_simp; ring
      rw [h2, h5]
      field_simp
    rwa [e1, e2, e3] at h4
  have h2 : F * (MvPolynomial.X 2 + MvPolynomial.C Complex.I) = 0 := by
    refine MvPolynomial.funext fun v => ?_
    have e : v = ![v 0, v 1, v 2] := by
      funext i; fin_cases i <;> rfl
    rw [map_mul, map_zero, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
    by_cases hz : Complex.I + v 2 = 0
    · rw [add_comm (v 2), hz, mul_zero]
    · have h3 := h1 (v 0) (v 1) (v 2) hz
      rw [← e] at h3
      rw [h3, zero_mul]
  refine (mul_eq_zero.1 h2).resolve_right fun h3 => ?_
  have h4 := congrArg (MvPolynomial.eval 0) h3
  simp only [map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero, Pi.zero_apply,
    zero_add] at h4
  exact hI h4

/-! ### The clothoid -/

/-- The unit tangent `e^{iπs²/2}` of the clothoid. -/
noncomputable def clothoidTangent (s : ℝ) : ℂ := Complex.exp (Complex.I * Real.pi * s ^ 2 / 2)

lemma clothoidTangent_deriv (s : ℝ) :
    HasDerivAt clothoidTangent (Complex.I * Real.pi * s * clothoidTangent s) s := by
  have h1 : HasDerivAt (fun s : ℝ => Complex.I * Real.pi * (s : ℂ) ^ 2 / 2)
      (Complex.I * Real.pi * (2 * s) / 2) s := by
    have h2 : HasDerivAt (fun z : ℂ => Complex.I * Real.pi * z ^ 2 / 2)
        (Complex.I * Real.pi * (2 * s) / 2) (s : ℂ) := by
      simpa using ((hasDerivAt_pow 2 (s : ℂ)).const_mul (Complex.I * Real.pi)).div_const 2
    exact h2.comp_ofReal
  refine h1.cexp.congr_deriv ?_
  rw [clothoidTangent]; ring

lemma clothoidTangent_conj (s : ℝ) :
    (starRingEnd ℂ) (clothoidTangent s) = (clothoidTangent s)⁻¹ := by
  rw [clothoidTangent, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_pow, map_ofNat]
  ring

/-- **Proposition 8.2, the clothoid.** Let the graph of `y` over `(a, b)` be an arc of a clothoid
of any size and in any position: the point `x + i y(x)` is `z₀ + κ P(σ(x))` with `P(v) = ∫₀^v
e^{iπs²/2} ds` and `κ ≠ 0`, and the parameter `σ(x)` depends continuously on `x`. Then `y` is not
panalgebraic on `(a, b)`. -/
theorem not_panalgebraic_clothoid {y σ : ℝ → ℝ} {a b : ℝ} {z₀ κ : ℂ} (hab : a < b) (hκ : κ ≠ 0)
    (hσ : ContinuousOn σ (Ioo a b))
    (h : ∀ x ∈ Ioo a b, z₀ + κ * clothoid (σ x) = x + y x * Complex.I) : ¬ Panalgebraic y a b := by
  rintro ⟨hy, F, hF, hFy⟩
  have he0 : ∀ s, clothoidTangent s ≠ 0 := fun s => Complex.exp_ne_zero _
  -- the tangent in the given position
  set R : ℝ → ℂ := fun s => z₀ + κ * clothoid s with hR
  have hRd : ∀ s, HasDerivAt R (κ * clothoidTangent s) s := fun s =>
    ((hasDerivAt_clothoid s).1.const_mul κ).const_add z₀
  have hXd : ∀ s, HasDerivAt (fun s => (R s).re) (κ * clothoidTangent s).re s := fun s =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hRd s)
  have hYd : ∀ s, HasDerivAt (fun s => (R s).im) (κ * clothoidTangent s).im s := fun s =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hRd s)
  have hTd : ∀ s, HasDerivAt (fun s => (κ * clothoidTangent s).re)
      (κ * (Complex.I * Real.pi * s * clothoidTangent s)).re s := fun s =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((clothoidTangent_deriv s).const_mul κ)
  have hTc : Continuous fun s => (κ * clothoidTangent s).re :=
    continuous_iff_continuousAt.2 fun s => (hTd s).continuousAt
  have hre : ∀ x ∈ Ioo a b, (R (σ x)).re = x := fun x hx => by
    have := congrArg Complex.re (h x hx)
    simpa [hR] using this
  have him : ∀ x ∈ Ioo a b, (R (σ x)).im = y x := fun x hx => by
    have := congrArg Complex.im (h x hx)
    simpa [hR] using this
  -- a point with a tangent that is not vertical
  obtain ⟨x₁, hx₁, hT₁⟩ : ∃ x ∈ Ioo a b, (κ * clothoidTangent (σ x)).re ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    obtain ⟨u, hu1, hu2⟩ := exists_between hab
    obtain ⟨v, hv1, hv2⟩ := exists_between hu2
    have hu : u ∈ Ioo a b := ⟨hu1, hu2⟩
    have hv : v ∈ Ioo a b := ⟨hu1.trans hv1, hv2⟩
    have hne : σ u ≠ σ v := fun h0 => hv1.ne (by rw [← hre u hu, ← hre v hv, h0])
    have hsub : uIcc (σ u) (σ v) ⊆ σ '' Ioo a b :=
      (intermediate_value_uIcc (hσ.mono (ordConnected_Ioo.uIcc_subset hu hv))).trans
        (image_mono (ordConnected_Ioo.uIcc_subset hu hv))
    have hzero : ∀ s ∈ Ioo (min (σ u) (σ v)) (max (σ u) (σ v)), s = 0 := by
      intro s hs
      have h1 : ∀ᶠ t in 𝓝 s, (κ * clothoidTangent t).re = 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
        obtain ⟨x, hx, rfl⟩ := hsub (Ioo_subset_Icc_self ht)
        exact hcon x hx
      have h2 := (hTd s).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h1)
      have h3 : (κ * clothoidTangent s).re = 0 := h1.self_of_nhds
      have h4 : (κ * (Complex.I * Real.pi * s * clothoidTangent s)).re =
          -(Real.pi * s * (κ * clothoidTangent s).im) := by
        rw [show κ * (Complex.I * Real.pi * s * clothoidTangent s) =
          Complex.I * ((Real.pi * s : ℝ) * (κ * clothoidTangent s)) by push_cast; ring,
          Complex.I_mul_re, Complex.im_ofReal_mul]
      rw [h4, neg_eq_zero, mul_eq_zero, mul_eq_zero] at h2
      rcases h2 with (h2 | h2) | h2
      · exact absurd h2 Real.pi_ne_zero
      · exact h2
      · exact absurd (Complex.ext h3 h2) (mul_ne_zero hκ (he0 s))
    have hlt : min (σ u) (σ v) < max (σ u) (σ v) := min_lt_max.2 hne
    obtain ⟨s, hs1, hs2⟩ := exists_between hlt
    obtain ⟨t, ht1, ht2⟩ := exists_between hs2
    have := hzero s ⟨hs1, hs2⟩
    have := hzero t ⟨hs1.trans ht1, ht2⟩
    linarith
  -- near it the parameter is the inverse of the abscissa
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hTc.continuousAt.eventually_ne hT₁ : ∀ᶠ s in 𝓝 (σ x₁), (κ * clothoidTangent s).re ≠ 0)
  have hinj : ∀ s ∈ Metric.ball (σ x₁) ε, ∀ t ∈ Metric.ball (σ x₁) ε, s < t →
      (R s).re ≠ (R t).re := by
    intro s hs t ht hst heq
    obtain ⟨ξ, hξ, h0⟩ := exists_hasDerivAt_eq_zero hst
      (fun z _ => (hXd z).continuousAt.continuousWithinAt) heq fun z _ => hXd z
    rw [Real.ball_eq_Ioo] at hs ht
    refine hball ξ ?_ h0
    rw [Real.ball_eq_Ioo]
    exact ⟨hs.1.trans hξ.1, hξ.2.trans ht.2⟩
  have hinv : ∀ᶠ s in 𝓝 (σ x₁), (R s).re ∈ Ioo a b ∧ σ (R s).re = s ∧
      (κ * clothoidTangent s).re ≠ 0 := by
    have hx₁' : (R (σ x₁)).re = x₁ := hre x₁ hx₁
    have h1 : ∀ᶠ s in 𝓝 (σ x₁), (R s).re ∈ Ioo a b := by
      refine (hXd (σ x₁)).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ?_)
      rw [hx₁']; exact hx₁
    have h2 : ContinuousAt (fun s => σ (R s).re) (σ x₁) := by
      refine ContinuousAt.comp (g := σ) (f := fun s => (R s).re) ?_ (hXd (σ x₁)).continuousAt
      rw [hx₁']
      exact hσ.continuousAt (isOpen_Ioo.mem_nhds hx₁)
    have h3 : ∀ᶠ s in 𝓝 (σ x₁), σ (R s).re ∈ Metric.ball (σ x₁) ε := by
      refine h2.eventually_mem (Metric.isOpen_ball.mem_nhds ?_)
      simp only [hx₁']
      exact Metric.mem_ball_self hε
    filter_upwards [h1, h3, Metric.ball_mem_nhds (σ x₁) hε] with s s1 s2 s3
    refine ⟨s1, ?_, hball s s3⟩
    have h4 : (R (σ (R s).re)).re = (R s).re := hre _ s1
    rcases lt_trichotomy (σ (R s).re) s with h5 | h5 | h5
    · exact absurd h4 (hinj _ s2 _ s3 h5)
    · exact h5
    · exact absurd h4.symm (hinj _ s3 _ s2 h5)
  -- the slope
  have hslope : ∀ᶠ s in 𝓝 (σ x₁), (R s).re ∈ Ioo a b ∧ y (R s).re = (R s).im ∧
      (κ * clothoidTangent s).re ≠ 0 ∧
      deriv y (R s).re * (κ * clothoidTangent s).re = (κ * clothoidTangent s).im := by
    filter_upwards [hinv.eventually_nhds] with s hs
    obtain ⟨h1, h2, h3⟩ := hs.self_of_nhds
    have h4 : ∀ᶠ t in 𝓝 s, y (R t).re = (R t).im := by
      filter_upwards [hs] with t ht
      rw [← him _ ht.1, ht.2.1]
    refine ⟨h1, h4.self_of_nhds, h3, ?_⟩
    have h5 := HasDerivAt.comp s (hy _ h1).hasDerivAt (hXd s)
    exact h5.unique ((hYd s).congr_of_eventuallyEq h4)
  -- the relation between `P = R`, `Q = conj R` and `e = κ / |κ| · e^{iπs²/2}`
  have hn : (‖κ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hκ
  set μ : ℂ := κ / ‖κ‖ with hμ
  have hμ0 : μ ≠ 0 := div_ne_zero hκ hn
  have hμκ : (‖κ‖ : ℂ) * μ = κ := mul_div_cancel₀ _ hn
  have hμc : (starRingEnd ℂ) μ = μ⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_comm, Complex.mul_conj, hμ, Complex.normSq_div, Complex.normSq_ofReal,
      Complex.normSq_eq_norm_sq, ← pow_two, div_self (by positivity), Complex.ofReal_one]
  set E : ℝ → ℂ := fun s => μ * clothoidTangent s with hE
  have hE0 : ∀ s, E s ≠ 0 := fun s => mul_ne_zero hμ0 (he0 s)
  have hEc : ∀ s, (starRingEnd ℂ) (E s) = (E s)⁻¹ := fun s => by
    simp only [hE]
    rw [map_mul, hμc, clothoidTangent_conj, mul_inv]
  have hκE : ∀ s, κ * clothoidTangent s = ‖κ‖ * E s := fun s => by
    simp only [hE]
    rw [← mul_assoc, hμκ]
  have hPd : ∀ s, HasDerivAt R (‖κ‖ * E s) s := fun s => by
    rw [← hκE]; exact hRd s
  have hQd : ∀ s, HasDerivAt (fun s => (starRingEnd ℂ) (R s)) (‖κ‖ * (E s)⁻¹) s := fun s => by
    have h1 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := R s)).comp_hasDerivAt s
      (hPd s)
    refine h1.congr_deriv ?_
    change (starRingEnd ℂ) (‖κ‖ * E s) = _
    rw [map_mul, Complex.conj_ofReal, hEc]
  have hEd : ∀ s : ℝ, HasDerivAt E (Complex.I * Real.pi * s * E s) s := fun s => by
    refine ((clothoidTangent_deriv s).const_mul μ).congr_deriv ?_
    simp only [hE]; ring
  obtain ⟨n, H, hH⟩ := exists_cleared (MvPolynomial.map Complex.ofRealHom F)
  have hrel : ∀ᶠ s in 𝓝 (σ x₁),
      MvPolynomial.eval ![R s, (starRingEnd ℂ) (R s), E s] H = 0 := by
    filter_upwards [hslope] with s ⟨h1, h2, h3, h4⟩
    -- `E = p + iq` with `p² + q² = 1`
    have h5 : E s * (starRingEnd ℂ) (E s) = 1 := by rw [hEc, mul_inv_cancel₀ (hE0 s)]
    have hEe : E s = (E s).re + (E s).im * Complex.I := (Complex.re_add_im _).symm
    have h6 : ((E s).re : ℂ) ^ 2 + ((E s).im : ℂ) ^ 2 = 1 := by
      rw [Complex.mul_conj, Complex.normSq_apply] at h5
      push_cast at h5
      linear_combination h5
    rw [hκE, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h4
    rw [hκE, Complex.re_ofReal_mul] at h3
    have h7 : (E s).re ≠ 0 := right_ne_zero_of_mul h3
    have h7c : ((E s).re : ℂ) ≠ 0 := by exact_mod_cast h7
    have h8 : deriv y (R s).re * (E s).re = (E s).im := by
      refine mul_left_cancel₀ (left_ne_zero_of_mul h3) ?_
      linear_combination h4
    have h8c : ((deriv y (R s).re : ℝ) : ℂ) * (E s).re = (E s).im := by exact_mod_cast h8
    have h9 : E s ^ 2 + 1 = 2 * (E s).re * E s := by
      rw [hEe]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
        add_zero]
      linear_combination -h6 + ((E s).im : ℂ) ^ 2 * Complex.I_sq
    have h10 : E s ^ 2 - 1 = 2 * Complex.I * (E s).im * E s := by
      have h11 : 2 * Complex.I * (E s).im = 2 * (E s - (E s).re) := by
        linear_combination (-2 : ℂ) * hEe
      rw [h11]
      linear_combination -h9
    have hw : E s ^ 2 + 1 ≠ 0 := by
      rw [h9]; exact mul_ne_zero (mul_ne_zero two_ne_zero h7c) (hE0 s)
    rw [hH _ _ _ hw]
    have e1 : (R s + (starRingEnd ℂ) (R s)) / 2 = ((R s).re : ℝ) := by
      rw [Complex.add_conj]; push_cast; ring
    have e2 : (R s - (starRingEnd ℂ) (R s)) / (2 * Complex.I) = ((y (R s).re : ℝ) : ℂ) := by
      rw [Complex.sub_conj, h2]
      have := Complex.I_ne_zero
      push_cast; field_simp
    have e3 : -Complex.I * (E s ^ 2 - 1) / (E s ^ 2 + 1) = ((deriv y (R s).re : ℝ) : ℂ) := by
      rw [div_eq_iff hw, h9, h10, ← h8c]
      linear_combination (-2 * (deriv y (R s).re : ℝ) * (E s).re * E s : ℂ) * Complex.I_sq
    have e4 : (![((R s).re : ℂ), ((y (R s).re : ℝ) : ℂ), ((deriv y (R s).re : ℝ) : ℂ)] :
        Fin 3 → ℂ) = fun i => ((![(R s).re, y (R s).re, deriv y (R s).re] i : ℝ) : ℂ) := by
      funext i; fin_cases i <;> rfl
    rw [e1, e2, e3, e4, eval_cast, hFy _ h1, Complex.ofReal_zero, mul_zero]
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff_ball.1 hrel
  rw [Real.ball_eq_Ioo] at hδball
  have hH0 : H = 0 := polynomial_eq_zero (c := Complex.I * Real.pi)
    (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast Real.pi_ne_zero)) hn hPd hQd hEd hE0
    (by linarith : σ x₁ - δ < σ x₁ + δ) hδball
  refine map_ofReal_ne_zero hF.ne_zero (eq_zero_of_cleared fun u v w hw => ?_)
  have h1 := hH u v w hw
  rw [hH0, map_zero] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ hw)

end AstroidTower
