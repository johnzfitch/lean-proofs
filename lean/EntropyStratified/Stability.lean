/-
"Entropy-Stratified Filesystem Reconstruction", Section 4.2: the propagation operator, Theorem 4.4
on its stability when the bandwidth follows the consistency score, and the text after the theorem
on the choice of `λ₀`.

As in the paper, everything rests on the row sums: `∑ a_k^s ≤ (∑ a_k)^s` for `s ≥ 1` turns the
row sums at `λ₀` into those at `λ₀ / κ²`. The spectral radius is taken over the complex numbers, so
it covers all eigenvalues.
-/
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Algebra.Spectrum

namespace EntropyStratified

open Finset

variable {K E : Type*} [Fintype K] [DecidableEq K] [PseudoMetricSpace E]

/-! ### Definition 4.3 -/

/-- The weight `w_{jk} = exp(-λ d(φ(C_j), φ(C_k)))`. The feature vectors `φ` are points of any
metric space. -/
noncomputable def weight (φ : K → E) (lam : ℝ) (j k : K) : ℝ :=
  Real.exp (-(lam * dist (φ j) (φ k)))

/-- The propagation operator: `w_{jk}` off the diagonal and `0` on it. -/
noncomputable def propagation (φ : K → E) (lam : ℝ) : Matrix K K ℝ :=
  Matrix.of fun j k => if j = k then 0 else weight φ lam j k

section update
variable {Path : Type*} [Fintype Path] [DecidableEq Path]

/-- A distribution on a finite set of paths. -/
structure IsDist (q : Path → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ q p
  sum_one : ∑ p, q p = 1

/-- The conditional distribution `q(p | p ∈ A)`. If `A` has probability zero it is `q` itself, so
that the update below leaves `q` unchanged. -/
noncomputable def condOn (q : Path → ℝ) (A : Finset Path) : Path → ℝ :=
  if ∑ p ∈ A, q p = 0 then q else fun p => if p ∈ A then q p / ∑ p ∈ A, q p else 0

/-- The update (4.2) of Definition 4.3: the part `1 - w` of the distribution is kept, and the part
`w` is conditioned on the set `A` of the paths that are consistent with the answer. -/
noncomputable def update (w : ℝ) (q : Path → ℝ) (A : Finset Path) : Path → ℝ :=
  fun p => (1 - w) * q p + w * condOn q A p

/-- Total variation distance, half the `ℓ¹` distance. -/
noncomputable def tv (p q : Path → ℝ) : ℝ := (∑ x, |p x - q x|) / 2

end update

/-- The largest row sum `r = max_j ∑_{k ≠ j} exp(-λ d(φ(C_j), φ(C_k)))`. -/
noncomputable def rowBound (φ : K → E) (lam : ℝ) : ℝ := ⨆ j, ∑ k with k ≠ j, weight φ lam j k

/-- The adaptive bandwidth `λ_t = λ₀ / κ_t²`. -/
noncomputable def bandwidth (lam₀ κ : ℝ) : ℝ := lam₀ / κ ^ 2

section update
variable {Path : Type*} [Fintype Path] [DecidableEq Path]

lemma condOn_isDist {q : Path → ℝ} (hq : IsDist q) (A : Finset Path) : IsDist (condOn q A) := by
  unfold condOn
  split_ifs with h
  · exact hq
  · have h0 : 0 ≤ ∑ p ∈ A, q p := sum_nonneg fun p _ => hq.nonneg p
    refine ⟨fun p => ?_, ?_⟩
    · split_ifs
      exacts [div_nonneg (hq.nonneg p) h0, le_rfl]
    · rw [sum_ite_mem, univ_inter, ← sum_div, div_self h]

/-- The update gives a distribution again. -/
lemma update_isDist {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) {q : Path → ℝ} (hq : IsDist q)
    (A : Finset Path) : IsDist (update w q A) := by
  have hc := condOn_isDist hq A
  refine ⟨fun p => add_nonneg (mul_nonneg (by linarith) (hq.nonneg p))
    (mul_nonneg h0 (hc.nonneg p)), ?_⟩
  simp only [update]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hq.sum_one, hc.sum_one]; ring

/-- Definition 4.3: if no path that is consistent with the answer has positive probability, the
update leaves the distribution unchanged. -/
lemma update_eq_self {q : Path → ℝ} (hq : IsDist q) {A : Finset Path} (h : ∀ p ∈ A, ¬ 0 < q p)
    (w : ℝ) : update w q A = q := by
  have h0 : ∑ p ∈ A, q p = 0 :=
    sum_eq_zero fun p hp => le_antisymm (not_lt.1 (h p hp)) (hq.nonneg p)
  funext p
  rw [update, condOn, ite_eq_left h0]; ring

omit [DecidableEq Path] in
/-- `tv p q` is the largest difference between the probabilities that `p` and `q` give to a set of
paths, which is the usual definition of the total variation distance. -/
theorem tv_isGreatest {p q : Path → ℝ} (hp : IsDist p) (hq : IsDist q) :
    IsGreatest (Set.range fun A : Finset Path => |∑ x ∈ A, p x - ∑ x ∈ A, q x|) (tv p q) := by
  classical
  have h0 : ∑ x, (p x - q x) = 0 := by rw [sum_sub_distrib, hp.sum_one, hq.sum_one, sub_self]
  have hsplit : ∀ A : Finset Path,
      ∑ x ∈ A, (p x - q x) + ∑ x ∈ Aᶜ, (p x - q x) = 0 := fun A => by
    rw [sum_add_sum_compl, h0]
  constructor
  · refine ⟨univ.filter fun x => q x ≤ p x, ?_⟩
    dsimp only
    set A := univ.filter fun x => q x ≤ p x with hA
    have h1 : ∑ x ∈ A, |p x - q x| = ∑ x ∈ A, (p x - q x) :=
      sum_congr rfl fun x hx => abs_of_nonneg (by linarith [(mem_filter.1 hx).2])
    have h2 : ∑ x ∈ Aᶜ, |p x - q x| = -∑ x ∈ Aᶜ, (p x - q x) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun x hx => abs_of_nonpos ?_
      have : ¬ q x ≤ p x := fun h => mem_compl.1 hx (mem_filter.2 ⟨mem_univ x, h⟩)
      linarith
    have h3 : 0 ≤ ∑ x ∈ A, (p x - q x) := by rw [← h1]; exact sum_nonneg fun x _ => abs_nonneg _
    rw [← sum_sub_distrib, abs_of_nonneg h3, tv, ← sum_add_sum_compl A, h1, h2]
    linarith [hsplit A]
  · rintro _ ⟨A, rfl⟩
    dsimp only
    rw [← sum_sub_distrib, tv, ← sum_add_sum_compl A]
    have h1 := abs_sum_le_sum_abs (fun x => p x - q x) A
    have h2 := abs_sum_le_sum_abs (fun x => p x - q x) Aᶜ
    rw [show ∑ x ∈ Aᶜ, (p x - q x) = -∑ x ∈ A, (p x - q x) by linarith [hsplit A], abs_neg] at h2
    linarith

omit [DecidableEq Path] in
lemma tv_le_one {p q : Path → ℝ} (hp : IsDist p) (hq : IsDist q) : tv p q ≤ 1 := by
  have : ∑ x, |p x - q x| ≤ ∑ x, (p x + q x) := sum_le_sum fun x _ => by
    rw [abs_le]; constructor <;> linarith [hp.nonneg x, hq.nonneg x]
  rw [sum_add_distrib, hp.sum_one, hq.sum_one] at this
  rw [tv]; linarith

/-- One update moves a distribution by at most its weight. -/
lemma tv_update_le {w : ℝ} (h0 : 0 ≤ w) {q : Path → ℝ} (hq : IsDist q) (A : Finset Path) :
    tv (update w q A) q ≤ w := by
  have h : tv (update w q A) q = w * tv (condOn q A) q := by
    rw [tv, tv, ← mul_div_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [← abs_of_nonneg h0, ← abs_mul, abs_of_nonneg h0, update]
    congr 1; ring
  rw [h]
  exact mul_le_of_le_one_right h0 (tv_le_one (condOn_isDist hq A) hq)

/-- In the proof of Theorem 4.4(b) the bound `w` holds for the total variation distance, which is
half the `ℓ¹` norm of the difference. It does not hold for the `ℓ¹` norm itself, which is the total
variation norm of measure theory. For `q = (1/100, 99/100)`
conditioned on the first path, that norm is `1.98 w`. -/
theorem l1_change_example : ∃ q : Bool → ℝ, IsDist q ∧ ∀ w : ℝ, 0 ≤ w →
    ∑ p, |update w q {true} p - q p| = 1.98 * w := by
  refine ⟨fun b => if b then 1 / 100 else 99 / 100, ⟨?_, ?_⟩, fun w hw => ?_⟩
  · intro b; cases b <;> norm_num
  · norm_num
  · have h1 : (1 - w) * (1 / 100) + w * 1 - 1 / 100 = 0.99 * w := by ring
    have h2 : (1 - w) * (99 / 100) + w * 0 - 99 / 100 = -(0.99 * w) := by ring
    have h3 : 0 ≤ 0.99 * w := by linarith
    have e : condOn (fun b : Bool => if b then (1 / 100 : ℝ) else 99 / 100) {true} =
        fun b => if b then 1 else 0 := by
      funext b; cases b <;> simp [condOn]
    simp only [update, e, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    rw [h1, h2, abs_neg, abs_of_nonneg h3]; ring

omit [DecidableEq Path] in
/-- The text after Definition 4.3: a factor that does not depend on the path cancels when the
distribution is normalized, so the weight has to enter as a mixture. -/
theorem factor_cancels {c : ℝ} (hc : c ≠ 0) (q : Path → ℝ) (p : Path) :
    c * q p / ∑ p', c * q p' = q p / ∑ p', q p' := by
  rw [← mul_sum, mul_div_mul_left _ _ hc]

end update

/-! ### Row sums -/

/-- `∑ a_k^s ≤ (∑ a_k)^s` for `a_k ≥ 0` and `s ≥ 1`. -/
lemma sum_rpow_le_rpow_sum {ι : Type*} (S : Finset ι) {a : ι → ℝ} (ha : ∀ k, 0 ≤ a k) {s : ℝ}
    (hs : 1 ≤ s) : ∑ k ∈ S, a k ^ s ≤ (∑ k ∈ S, a k) ^ s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : s ≠ 0)]
  | insert k S hk ih =>
    rw [sum_insert hk, sum_insert hk]
    exact (add_le_add_right ih _).trans
      (Real.add_rpow_le_rpow_add (ha k) (sum_nonneg fun i _ => ha i) hs)

omit [Fintype K] [DecidableEq K] in
lemma weight_nonneg (φ : K → E) (lam : ℝ) (j k : K) : 0 ≤ weight φ lam j k := (Real.exp_pos _).le

omit [Fintype K] [DecidableEq K] in
lemma weight_comm (φ : K → E) (lam : ℝ) (j k : K) : weight φ lam j k = weight φ lam k j := by
  rw [weight, weight, dist_comm]

lemma sum_propagation (φ : K → E) (lam : ℝ) (j : K) :
    ∑ k, propagation φ lam j k = ∑ k with k ≠ j, weight φ lam j k := by
  rw [sum_filter]
  refine sum_congr rfl fun k _ => ?_
  simp only [propagation, Matrix.of_apply, eq_comm (a := j), ne_eq, ite_not]

lemma rowSum_le_rowBound (φ : K → E) (lam : ℝ) (j : K) :
    ∑ k with k ≠ j, weight φ lam j k ≤ rowBound φ lam :=
  le_ciSup (f := fun j => ∑ k with k ≠ j, weight φ lam j k) (Set.finite_range _).bddAbove j

lemma rowBound_nonneg (φ : K → E) (lam : ℝ) : 0 ≤ rowBound φ lam :=
  Real.iSup_nonneg fun j => sum_nonneg fun k _ => weight_nonneg φ lam j k

variable {φ : K → E} {lam₀ κ : ℝ}

omit [Fintype K] [DecidableEq K] in
lemma weight_bandwidth (φ : K → E) (lam₀ κ : ℝ) (j k : K) :
    weight φ (bandwidth lam₀ κ) j k = weight φ lam₀ j k ^ (1 / κ ^ 2) := by
  rw [weight, weight, bandwidth, ← Real.exp_mul]
  congr 1; ring

lemma one_le_exponent (hκ : 0 < κ) (hκ1 : κ ≤ 1) : 1 ≤ 1 / κ ^ 2 := by
  rw [le_div_iff₀ (by positivity), one_mul]
  exact pow_le_one₀ hκ.le hκ1

/-- Every row sum of `P_t` is at most `r₀^{1/κ_t²}`. -/
lemma rowSum_bandwidth_le (φ : K → E) (lam₀ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (j : K) :
    ∑ k with k ≠ j, weight φ (bandwidth lam₀ κ) j k ≤ rowBound φ lam₀ ^ (1 / κ ^ 2) := by
  simp_rw [weight_bandwidth]
  refine (sum_rpow_le_rpow_sum _ (weight_nonneg φ lam₀ j) (one_le_exponent hκ hκ1)).trans ?_
  exact Real.rpow_le_rpow (sum_nonneg fun k _ => weight_nonneg φ lam₀ j k)
    (rowSum_le_rowBound φ lam₀ j) (by positivity)

/-- `r₀^{1/κ²} ≤ r₀` for `r₀ < 1`. -/
lemma rowBound_rpow_le (h : rowBound φ lam₀ < 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    rowBound φ lam₀ ^ (1 / κ ^ 2) ≤ rowBound φ lam₀ := by
  have := Real.rpow_le_rpow_of_exponent_ge' (rowBound_nonneg φ lam₀) h.le zero_le_one
    (one_le_exponent hκ hκ1)
  rwa [Real.rpow_one] at this

/-! ### Theorem 4.4 -/

omit [DecidableEq K] in
open scoped Matrix.Norms.Operator in
/-- The spectral radius of a matrix with nonnegative entries is at most any bound for its row
sums. -/
lemma spectralRadius_le_of_rowSum {M : Matrix K K ℝ} (hM : ∀ j k, 0 ≤ M j k) {r : ℝ}
    (hr : ∀ j, ∑ k, M j k ≤ r) :
    spectralRadius ℂ (M.map Complex.ofReal) ≤ ENNReal.ofReal r := by
  classical
  refine (spectralRadius_le_nnnorm _).trans ?_
  rw [ENNReal.ofReal, ENNReal.coe_le_coe, Matrix.linfty_opNNNorm_def]
  refine Finset.sup_le fun j _ => ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) ((hr j).trans (Real.le_coe_toNNReal r))
  simp [abs_of_nonneg (hM j k)]

omit [Fintype K] in
lemma propagation_nonneg (φ : K → E) (lam : ℝ) (j k : K) : 0 ≤ propagation φ lam j k := by
  simp only [propagation, Matrix.of_apply]
  split_ifs
  exacts [le_rfl, weight_nonneg φ lam j k]

/-- Theorem 4.4(a): `ρ(P_t) ≤ r₀^{1/κ_t²} ≤ r₀ < 1`. -/
theorem spectralRadius_propagation_le (h : rowBound φ lam₀ < 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    spectralRadius ℂ ((propagation φ (bandwidth lam₀ κ)).map Complex.ofReal) ≤
        ENNReal.ofReal (rowBound φ lam₀ ^ (1 / κ ^ 2)) ∧
      rowBound φ lam₀ ^ (1 / κ ^ 2) ≤ rowBound φ lam₀ ∧ rowBound φ lam₀ < 1 :=
  ⟨spectralRadius_le_of_rowSum (propagation_nonneg _ _) fun j =>
    (sum_propagation _ _ j).trans_le (rowSum_bandwidth_le φ lam₀ hκ hκ1 j),
    rowBound_rpow_le h hκ hκ1, h⟩

/-- Theorem 4.4(b): one answer, about component `k`, changes the distributions `q j` of the other
components by at most `r₀^{1/κ_t²}` in total variation distance, summed over the components. The set
`A j` contains the paths of component `j` that are consistent with the answer. -/
theorem total_change_le {Path : Type*} [Fintype Path] [DecidableEq Path] (φ : K → E) (lam₀ : ℝ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) {q : K → Path → ℝ} (hq : ∀ j, IsDist (q j)) (k : K)
    (A : K → Finset Path) :
    ∑ j with j ≠ k, tv (update (weight φ (bandwidth lam₀ κ) j k) (q j) (A j)) (q j) ≤
      rowBound φ lam₀ ^ (1 / κ ^ 2) := by
  refine le_trans (sum_le_sum fun j _ => tv_update_le (weight_nonneg _ _ _ _) (hq j) (A j)) ?_
  simp_rw [weight_comm φ _ _ k]
  exact rowSum_bandwidth_le φ lam₀ hκ hκ1 k

/-- Theorem 4.4(c): if the errors satisfy `e_{t+1} ≤ P_t e_t` entrywise, they contract,
`‖e_T‖ ≤ r₀^{∑_{t<T} 1/κ_t²} ‖e₀‖ ≤ r₀^T ‖e₀‖` in the maximum norm. -/
theorem norm_contraction (h : rowBound φ lam₀ < 1) {κ : ℕ → ℝ} (hκ : ∀ t, 0 < κ t)
    (hκ1 : ∀ t, κ t ≤ 1) {e : ℕ → K → ℝ} (he : ∀ t j, 0 ≤ e t j)
    (hstep : ∀ t j, e (t + 1) j ≤ (propagation φ (bandwidth lam₀ (κ t))).mulVec (e t) j) (T : ℕ) :
    ‖e T‖ ≤ rowBound φ lam₀ ^ (∑ t ∈ range T, 1 / κ t ^ 2) * ‖e 0‖ ∧
      rowBound φ lam₀ ^ (∑ t ∈ range T, 1 / κ t ^ 2) * ‖e 0‖ ≤ rowBound φ lam₀ ^ T * ‖e 0‖ := by
  have hr := rowBound_nonneg φ lam₀
  have hpos : ∀ t, 0 ≤ 1 / κ t ^ 2 := fun t => by have := hκ t; positivity
  constructor
  · induction T with
    | zero => simp
    | succ T ih =>
      rw [sum_range_succ, Real.rpow_add_of_nonneg hr (sum_nonneg fun t _ => hpos t) (hpos T)]
      have h1 : ‖e (T + 1)‖ ≤ rowBound φ lam₀ ^ (1 / κ T ^ 2) * ‖e T‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
        rw [Real.norm_of_nonneg (he _ j)]
        refine (hstep T j).trans ?_
        rw [Matrix.mulVec, dotProduct]
        calc ∑ k, propagation φ (bandwidth lam₀ (κ T)) j k * e T k
            ≤ ∑ k, propagation φ (bandwidth lam₀ (κ T)) j k * ‖e T‖ :=
              sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                ((le_abs_self _).trans (norm_le_pi_norm (e T) k)) (propagation_nonneg _ _ _ _)
          _ = (∑ k, propagation φ (bandwidth lam₀ (κ T)) j k) * ‖e T‖ := by rw [sum_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right ((sum_propagation _ _ j).trans_le
              (rowSum_bandwidth_le φ lam₀ (hκ T) (hκ1 T) j)) (norm_nonneg _)
      calc ‖e (T + 1)‖ ≤ rowBound φ lam₀ ^ (1 / κ T ^ 2) * ‖e T‖ := h1
        _ ≤ rowBound φ lam₀ ^ (1 / κ T ^ 2) *
            (rowBound φ lam₀ ^ (∑ t ∈ range T, 1 / κ t ^ 2) * ‖e 0‖) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by ring
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge' hr h.le (Nat.cast_nonneg T) ?_
    calc (T : ℝ) = ∑ t ∈ range T, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun t _ => one_le_exponent (hκ t) (hκ1 t)

/-! ### The choice of `λ₀` -/

/-- The text after Theorem 4.4: `r₀ ≤ (K - 1) e^{-λ₀ d_min}` if `d_min` is at most every distance
between two feature vectors. -/
theorem rowBound_le [Nonempty K] {lam₀ dmin : ℝ} (h0 : 0 ≤ lam₀)
    (hd : ∀ j k, j ≠ k → dmin ≤ dist (φ j) (φ k)) :
    rowBound φ lam₀ ≤ (Fintype.card K - 1) * Real.exp (-(lam₀ * dmin)) := by
  refine ciSup_le fun j => ?_
  calc ∑ k with k ≠ j, weight φ lam₀ j k ≤ ∑ k with k ≠ j, Real.exp (-(lam₀ * dmin)) :=
        sum_le_sum fun k hk => Real.exp_le_exp.2 (neg_le_neg
          (mul_le_mul_of_nonneg_left (hd j k (mem_filter.1 hk).2.symm) h0))
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, filter_ne', card_erase_of_mem (mem_univ j), card_univ,
        Nat.cast_pred Fintype.card_pos]

/-- The text after Theorem 4.4: with at least two components at distance at least `d_min > 0` from
each other, every `λ₀ > log(K - 1) / d_min` gives `r₀ < 1`. -/
theorem rowBound_lt_one [Nontrivial K] {lam₀ dmin : ℝ} (hdmin : 0 < dmin)
    (hd : ∀ j k, j ≠ k → dmin ≤ dist (φ j) (φ k))
    (hlam : Real.log (Fintype.card K - 1) / dmin < lam₀) : rowBound φ lam₀ < 1 := by
  have hK : (1 : ℝ) ≤ Fintype.card K - 1 := by
    have : 2 ≤ Fintype.card K := Fintype.one_lt_card
    have : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast this
    linarith
  have hlog := Real.log_nonneg hK
  have h0 : 0 ≤ lam₀ := (div_nonneg hlog hdmin.le).trans hlam.le
  refine (rowBound_le h0 hd).trans_lt ?_
  rw [div_lt_iff₀ hdmin] at hlam
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  exact (Real.log_lt_iff_lt_exp (by linarith)).1 hlam

/-- A suitable `λ₀` always exists when the feature vectors are distinct. -/
theorem exists_rowBound_lt_one {E : Type*} [MetricSpace E] {φ : K → E}
    (hφ : Function.Injective φ) : ∃ lam₀ > 0, rowBound φ lam₀ < 1 := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · refine ⟨1, one_pos, lt_of_le_of_lt (Real.iSup_le (fun j => ?_) le_rfl) one_pos⟩
    rw [filter_false_of_mem fun k _ h => h (Subsingleton.elim k j), sum_empty]
  · obtain ⟨a, b, hab⟩ := exists_pair_ne K
    have : Nonempty {p : K × K // p.1 ≠ p.2} := ⟨⟨(a, b), hab⟩⟩
    obtain ⟨⟨p, hp⟩, hmin⟩ := Finite.exists_min
      fun p : {p : K × K // p.1 ≠ p.2} => dist (φ p.1.1) (φ p.1.2)
    have hd : 0 < dist (φ p.1) (φ p.2) := dist_pos.2 fun h => hp (hφ h)
    have hK1 : (1 : ℝ) ≤ Fintype.card K - 1 := by
      have : 2 ≤ Fintype.card K := Fintype.one_lt_card
      have : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast this
      linarith
    have h0 := div_nonneg (Real.log_nonneg hK1) hd.le
    exact ⟨_, add_pos_of_nonneg_of_pos h0 one_pos,
      rowBound_lt_one hd (fun j k hjk => hmin ⟨(j, k), hjk⟩) (lt_add_one _)⟩

/-- The hypothesis of Theorem 4.4 that the feature vectors are distinct follows from `r₀ < 1`, so
the theorems above do not ask for it. -/
theorem injective_of_rowBound_lt_one {E : Type*} [MetricSpace E] {φ : K → E} {lam₀ : ℝ}
    (h : rowBound φ lam₀ < 1) : Function.Injective φ := by
  intro j k hjk
  by_contra hne
  have h1 : weight φ lam₀ j k ≤ ∑ i with i ≠ j, weight φ lam₀ j i :=
    single_le_sum (fun i _ => weight_nonneg φ lam₀ j i)
      (mem_filter.2 ⟨mem_univ k, fun h => hne h.symm⟩)
  have h2 : weight φ lam₀ j k = 1 := by simp [weight, hjk]
  linarith [rowSum_le_rowBound φ lam₀ j]

/-- At `κ = 1/2` the bound `r₀` becomes `r₀⁴`. -/
theorem rpow_at_half (r : ℝ) : r ^ (1 / (1 / 2 : ℝ) ^ 2) = r ^ 4 := by
  norm_num

end EntropyStratified
