/-
Appendix A.1 of "Exactly Three Channels Generate F₄-Equivariant Pair Transport": Proposition A.1
(5), the compact factor to fourth order.

The paper evaluates the identity in the free associative algebra by a computation through degree
five. Here the coefficients are computed in a real Banach algebra from the equation
`e^{εX} e^{εY} = e^{Π(ε)} e^{K(ε)}`: the functions `Π` and `K` have Taylor expansions, `Π` is odd
and `K` is even, and the comparison of the coefficients of `ε, ε², ε³, ε⁴` determines `Π₁, K₂, Π₃,
K₄` one after the other. The calculus of the expansions with remainder `O(εⁿ)` is developed first.
-/
import AlbertPairChannels.SmallLoop
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Order.CauSeq.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Module

namespace AlbertEdgeTransport

open AlbertPairChannels AlbertPairChannels.J
open Finset Asymptotics Filter Topology
open NormedSpace (exp)

/-! ### Expansions in one variable -/

section tay

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- `f(ε) = ∑_{k < n} ε^k a_k + O(εⁿ)` at the origin. -/
def Tay (n : ℕ) (f : ℝ → 𝔸) (a : ℕ → 𝔸) : Prop :=
  (fun t => f t - ∑ k ∈ range n, t ^ k • a k) =O[𝓝 0] fun t : ℝ => t ^ n

lemma pow_isBigO_pow {m n : ℕ} (h : m ≤ n) : (fun t : ℝ => t ^ n) =O[𝓝 0] fun t : ℝ => t ^ m := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
  rw [one_mul, norm_pow, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) (mem_ball_zero_iff.1 ht).le h

lemma smul_isBigO {m n : ℕ} (h : n ≤ m) (a : 𝔸) :
    (fun t : ℝ => t ^ m • a) =O[𝓝 0] fun t : ℝ => t ^ n := by
  refine IsBigO.trans ?_ (pow_isBigO_pow h)
  refine IsBigO.of_bound ‖a‖ (Eventually.of_forall fun t => ?_)
  rw [norm_smul, mul_comm]

omit [NormedAlgebra ℝ 𝔸] in
lemma sum_isBigO {ι : Type*} (s : Finset ι) {F : ι → ℝ → 𝔸} {g : ℝ → ℝ}
    (h : ∀ i ∈ s, F i =O[𝓝 0] g) : (fun t => ∑ i ∈ s, F i t) =O[𝓝 0] g :=
  (IsBigO.sum h).congr_left fun t => Finset.sum_apply t s F

variable {n : ℕ} {f g : ℝ → 𝔸} {a b : ℕ → 𝔸}

lemma Tay.congr (h : Tay n f a) (hg : ∀ᶠ t in 𝓝 0, g t = f t) (hb : ∀ k < n, b k = a k) :
    Tay n g b := by
  refine IsBigO.congr' h ?_ EventuallyEq.rfl
  filter_upwards [hg] with t ht
  rw [ht]
  congr 1
  exact sum_congr rfl fun k hk => by rw [hb k (mem_range.1 hk)]

lemma Tay.mono {m : ℕ} (h : Tay n f a) (hm : m ≤ n) : Tay m f a := by
  have h1 : (fun t : ℝ => ∑ k ∈ range n \ range m, t ^ k • a k) =O[𝓝 0] fun t : ℝ => t ^ m := by
    refine sum_isBigO (range n \ range m) fun k hk => smul_isBigO ?_ _
    exact not_lt.1 fun h => (mem_sdiff.1 hk).2 (Finset.mem_range.2 h)
  refine IsBigO.congr_left (IsBigO.add (IsBigO.trans h (pow_isBigO_pow hm)) h1) fun t => ?_
  rw [← sum_sdiff (range_subset_range.2 hm)]
  abel

lemma Tay.add (hf : Tay n f a) (hg : Tay n g b) :
    Tay n (fun t => f t + g t) fun k => a k + b k := by
  refine IsBigO.congr_left (IsBigO.add hf hg) fun t => ?_
  simp only [smul_add, sum_add_distrib]
  abel

lemma Tay.smul (hf : Tay n f a) (r : ℝ) : Tay n (fun t => r • f t) fun k => r • a k := by
  refine IsBigO.congr_left (IsBigO.const_smul_left hf r) fun t => ?_
  simp only [Pi.smul_apply, smul_sub, smul_sum, smul_comm r]

lemma Tay.bounded (hf : Tay n f a) : f =O[𝓝 0] fun _ : ℝ => (1 : ℝ) := by
  have h1 : (fun t : ℝ => ∑ k ∈ range n, t ^ k • a k) =O[𝓝 0] fun t : ℝ => t ^ 0 :=
    sum_isBigO _ fun k _ => smul_isBigO (Nat.zero_le _) _
  refine (IsBigO.congr_left (IsBigO.add (IsBigO.trans hf (pow_isBigO_pow (Nat.zero_le _))) h1)
    fun t => ?_).congr_right fun t => pow_zero t
  abel

/-- The product of two expansions. -/
lemma Tay.mul (hf : Tay n f a) (hg : Tay n g b) :
    Tay n (fun t => f t * g t) fun k => ∑ i ∈ range (k + 1), a i * b (k - i) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ → 𝔸, A = fun t => ∑ k ∈ range n, t ^ k • a k := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ → 𝔸, B = fun t => ∑ k ∈ range n, t ^ k • b k := ⟨_, rfl⟩
  have hA1 : A =O[𝓝 0] fun _ : ℝ => (1 : ℝ) := by
    have h1 : (fun t : ℝ => ∑ k ∈ range n, t ^ k • a k) =O[𝓝 0] fun t : ℝ => t ^ 0 :=
      sum_isBigO _ fun k _ => smul_isBigO (Nat.zero_le _) _
    rw [hA]; exact h1.congr_right fun t => pow_zero t
  have e1 : (fun t => (f t - A t) * g t) =O[𝓝 0] fun t : ℝ => t ^ n := by
    refine (IsBigO.mul (g₁ := fun t : ℝ => t ^ n) ?_ hg.bounded).congr_right fun t => mul_one _
    rw [hA]; exact hf
  have e2 : (fun t => A t * (g t - B t)) =O[𝓝 0] fun t : ℝ => t ^ n := by
    refine (IsBigO.mul (g₂ := fun t : ℝ => t ^ n) hA1 ?_).congr_right fun t => one_mul _
    rw [hB]; exact hg
  have e3 : (fun t : ℝ => ∑ i ∈ range n, ∑ j ∈ range n \ range (n - i),
      t ^ (i + j) • (a i * b j)) =O[𝓝 0] fun t : ℝ => t ^ n := by
    refine sum_isBigO _ fun i _ => sum_isBigO (range n \ range (n - i)) fun j hj =>
      smul_isBigO ?_ _
    have h1 : n - i ≤ j := not_lt.1 fun h => (mem_sdiff.1 hj).2 (Finset.mem_range.2 h)
    omega
  refine IsBigO.congr_left ((e1.add e2).add e3) fun t => ?_
  have h2 : ∑ k ∈ range n, t ^ k • ∑ i ∈ range (k + 1), a i * b (k - i) =
      ∑ i ∈ range n, ∑ j ∈ range (n - i), t ^ (i + j) • (a i * b j) := by
    rw [← sum_range_diag_flip n fun i j => t ^ (i + j) • (a i * b j)]
    refine sum_congr rfl fun k _ => ?_
    rw [smul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  have h3 : A t * B t = ∑ i ∈ range n, ∑ j ∈ range n, t ^ (i + j) • (a i * b j) := by
    rw [hA, hB]
    beta_reduce
    rw [sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, pow_add]
  have h4 : ∑ i ∈ range n, ∑ j ∈ range n \ range (n - i), t ^ (i + j) • (a i * b j) =
      A t * B t - ∑ k ∈ range n, t ^ k • ∑ i ∈ range (k + 1), a i * b (k - i) := by
    rw [h2, h3, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [eq_sub_iff_add_eq]
    exact sum_sdiff (range_subset_range.2 (Nat.sub_le n i))
  rw [h4]
  noncomm_ring

/-- The coefficients of an expansion are determined by the function. -/
lemma Tay.unique (hf : Tay n f a) (hg : Tay n f b) : ∀ k < n, a k = b k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have h1 := hf.mono (Nat.succ_le_of_lt hk)
    have h2 := hg.mono (Nat.succ_le_of_lt hk)
    have h3 : (fun t : ℝ => t ^ k • (a k - b k)) =O[𝓝 0] fun t : ℝ => t ^ (k + 1) := by
      refine IsBigO.congr_left (IsBigO.sub h2 h1) fun t => ?_
      have h4 : ∑ i ∈ range k, t ^ i • a i = ∑ i ∈ range k, t ^ i • b i :=
        sum_congr rfl fun i hi => by
          rw [ih i (Finset.mem_range.1 hi) ((Finset.mem_range.1 hi).trans hk)]
      rw [sum_range_succ, sum_range_succ, smul_sub, h4]
      abel
    obtain ⟨C, hC⟩ := h3.bound
    have h4 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖a k - b k‖ ≤ C * |t| := by
      filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht h0
      have h5 : 0 < |t| ^ k := pow_pos (abs_pos.2 h0) k
      rw [norm_smul, norm_pow, norm_pow, Real.norm_eq_abs, pow_succ] at ht
      refine le_of_mul_le_mul_left ?_ h5
      linarith
    have h5 : Tendsto (fun t : ℝ => C * |t|) (𝓝[≠] 0) (𝓝 0) := by
      have h6 : Continuous fun t : ℝ => C * |t| := by fun_prop
      have h7 := h6.tendsto 0
      rw [abs_zero, mul_zero] at h7
      exact h7.mono_left nhdsWithin_le_nhds
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto h5 h4))

/-- An analytic function has an expansion of every order. If it is even or odd near the origin, the
coefficients of the other parity are zero. -/
lemma tay_analytic {f : ℝ → 𝔸} (hf : AnalyticAt ℝ f 0) : ∃ a : ℕ → 𝔸, (∀ n, Tay n f a) ∧
    a 0 = f 0 ∧ ((∀ᶠ t in 𝓝 0, f (-t) = f t) → ∀ k, Odd k → a k = 0) ∧
      ((∀ᶠ t in 𝓝 0, f (-t) = -f t) → ∀ k, Even k → a k = 0) := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨fun k => p k fun _ => 1, fun n => ?_, hp.coeff_zero _, fun he k hk =>
    taylor_odd_eq_zero hp he hk 1, fun he k hk => taylor_even_eq_zero hp he hk 1⟩
  have h1 := hp.isBigO_sub_partialSum_pow n
  refine (h1.congr_left fun t => ?_).trans (IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_))
  · rw [zero_add]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    simp
  · rw [one_mul, norm_pow, norm_norm, norm_pow]

lemma Tay.of_sub (hg : Tay n g a) (h : (fun t => f t - g t) =O[𝓝 0] fun t : ℝ => t ^ n) :
    Tay n f a :=
  IsBigO.congr_left (IsBigO.add h hg) fun t => by abel

/-- The exponential of an expansion without constant term, to fourth order. -/
lemma Tay.exp [CompleteSpace 𝔸] {f : ℝ → 𝔸} {a : ℕ → 𝔸} (hf : Tay 5 f a) (h0 : a 0 = 0) :
    Tay 5 (fun t => NormedSpace.exp (f t)) fun k => match k with
      | 0 => 1
      | 1 => a 1
      | 2 => a 2 + (1 / 2 : ℝ) • (a 1 * a 1)
      | 3 => a 3 + (1 / 2 : ℝ) • (a 1 * a 2 + a 2 * a 1) + (1 / 6 : ℝ) • (a 1 * a 1 * a 1)
      | 4 => a 4 + (1 / 2 : ℝ) • (a 1 * a 3 + a 2 * a 2 + a 3 * a 1) +
          (1 / 6 : ℝ) • (a 1 * a 1 * a 2 + a 1 * a 2 * a 1 + a 2 * a 1 * a 1) +
          (1 / 24 : ℝ) • (a 1 * a 1 * a 1 * a 1)
      | _ => 0 := by
  have hs : f =O[𝓝 0] fun t : ℝ => t := by
    have h1 := hf.mono (show 1 ≤ 5 by norm_num)
    refine IsBigO.congr' h1 (Eventually.of_forall fun t => ?_)
      (Eventually.of_forall fun t => pow_one t)
    simp [h0]
  have h1 : (fun t => NormedSpace.exp (f t) - ∑ k ∈ range 5, (k.factorial⁻¹ : ℝ) • f t ^ k)
      =O[𝓝 0] fun t : ℝ => t ^ 5 := by
    have h2 := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ)
      (𝔸 := 𝔸)).isBigO_sub_partialSum_pow 5
    have h3 : Tendsto f (𝓝 0) (𝓝 0) := hs.trans_tendsto tendsto_id
    refine ((h2.comp_tendsto h3).congr_left fun t => ?_).trans
      ((hs.norm_left.pow 5).congr_right fun t => rfl)
    rw [Function.comp_apply, zero_add, FormalMultilinearSeries.partialSum]
    simp only [NormedSpace.expSeries_apply_eq]
  have one : Tay 5 (fun _ => (1 : 𝔸)) fun k => if k = 0 then 1 else 0 := by
    refine (isBigO_refl _ _).congr_left (fun t => ?_) |>.trans (isBigO_zero _ _)
    simp
  have p2 := hf.mul hf
  have p3 := p2.mul hf
  have p4 := p3.mul hf
  refine Tay.of_sub (((((one.add hf).add (p2.smul (1 / 2))).add (p3.smul (1 / 6))).add
    (p4.smul (1 / 24))).congr (Eventually.of_forall fun t => rfl) fun k hk => ?_)
    (h1.congr_left fun t => ?_)
  · interval_cases k <;> simp [sum_range_succ, h0, smul_add, add_mul]; abel
  · simp only [sum_range_succ, sum_range_zero, Nat.factorial, pow_zero, pow_succ, one_mul]
    norm_num

end tay

/-! ### The quartic term -/

section quartic

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- `[X, [X, C]] + 3 [Y, [X, C]] + [Y, [Y, C]]` with `C = [X, Y]`. -/
def quarticBr (X Y : 𝔸) : 𝔸 :=
  ⁅X, ⁅X, ⁅X, Y⁆⁆⁆ + (3 : ℝ) • ⁅Y, ⁅X, ⁅X, Y⁆⁆⁆ + ⁅Y, ⁅Y, ⁅X, Y⁆⁆⁆

/-- The polynomial `(ε²/2) C - (ε⁴/24) ([X, [X, C]] + 3 [Y, [X, C]] + [Y, [Y, C]])`. -/
noncomputable def quarticPoly (X Y : 𝔸) (t : ℝ) : 𝔸 :=
  (t ^ 2 / 2) • ⁅X, Y⁆ - (t ^ 4 / 24) • quarticBr X Y

lemma tay_exp_smul (X : 𝔸) : Tay 5 (fun t => exp (t • X)) fun k => match k with
    | 0 => 1
    | 1 => X
    | 2 => (1 / 2 : ℝ) • (X * X)
    | 3 => (1 / 6 : ℝ) • (X * X * X)
    | 4 => (1 / 24 : ℝ) • (X * X * X * X)
    | _ => 0 := by
  have h : Tay 5 (fun t : ℝ => t • X) fun k => if k = 1 then X else 0 := by
    refine (isBigO_refl _ _).congr_left (fun t => ?_) |>.trans (isBigO_zero _ _)
    simp
  refine (h.exp rfl).congr (Eventually.of_forall fun t => rfl) fun k hk => ?_
  interval_cases k <;> simp

omit [CompleteSpace 𝔸] in
/-- The coefficients of `K` when `e^{εX} e^{εY} = e^{P(ε)} e^{K(ε)}` with `P` odd and `K` even. -/
lemma quartic_coeff {X Y p1 p3 k2 k4 : 𝔸}
    (h1 : p1 = X + Y)
    (h2 : k2 + (1 / 2 : ℝ) • (p1 * p1) =
      (1 / 2 : ℝ) • (X * X) + X * Y + (1 / 2 : ℝ) • (Y * Y))
    (h3 : p3 + (1 / 6 : ℝ) • (p1 * p1 * p1) + p1 * k2 =
      (1 / 6 : ℝ) • (X * X * X) + (1 / 2 : ℝ) • (X * X * Y) + (1 / 2 : ℝ) • (X * Y * Y) +
        (1 / 6 : ℝ) • (Y * Y * Y))
    (h4 : (1 / 2 : ℝ) • (p1 * p3 + p3 * p1) + (1 / 24 : ℝ) • (p1 * p1 * p1 * p1) +
        (1 / 2 : ℝ) • (p1 * p1 * k2) + k4 + (1 / 2 : ℝ) • (k2 * k2) =
      (1 / 24 : ℝ) • (X * X * X * X) + (1 / 6 : ℝ) • (X * X * X * Y) +
        (1 / 4 : ℝ) • (X * X * Y * Y) + (1 / 6 : ℝ) • (X * Y * Y * Y) +
        (1 / 24 : ℝ) • (Y * Y * Y * Y)) :
    k2 = (1 / 2 : ℝ) • ⁅X, Y⁆ ∧ k4 = -((1 / 24 : ℝ) • quarticBr X Y) := by
  have e2 : k2 = (1 / 2 : ℝ) • ⁅X, Y⁆ := by
    rw [← eq_sub_iff_add_eq] at h2
    rw [h2, h1, Ring.lie_def]
    simp only [mul_add, add_mul]
    module
  have e3 : p3 = (1 / 6 : ℝ) • (X * X * X) + (1 / 2 : ℝ) • (X * X * Y) + (1 / 2 : ℝ) • (X * Y * Y) +
        (1 / 6 : ℝ) • (Y * Y * Y) - p1 * k2 - (1 / 6 : ℝ) • (p1 * p1 * p1) := by
    rw [← h3]; abel
  have e4 : k4 = (1 / 24 : ℝ) • (X * X * X * X) + (1 / 6 : ℝ) • (X * X * X * Y) +
        (1 / 4 : ℝ) • (X * X * Y * Y) + (1 / 6 : ℝ) • (X * Y * Y * Y) +
        (1 / 24 : ℝ) • (Y * Y * Y * Y) - ((1 / 2 : ℝ) • (p1 * p3 + p3 * p1) +
        (1 / 24 : ℝ) • (p1 * p1 * p1 * p1) +
        (1 / 2 : ℝ) • (p1 * p1 * k2) + (1 / 2 : ℝ) • (k2 * k2)) := by
    rw [← h4]; abel
  refine ⟨e2, ?_⟩
  rw [e4, e3, e2, h1, quarticBr]
  simp only [Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_sub, smul_smul, mul_assoc]
  module

/-- The fourth-order expansion of the factor `K` in `e^{εX} e^{εY} = e^{Q(ε)} e^{K(ε)}`, for
functions `Q`, `K` that are analytic at the origin and vanish there, with `Q` odd and `K` even. -/
theorem quartic_term {X Y : 𝔸} {Q K : ℝ → 𝔸} (hQ : AnalyticAt ℝ Q 0) (hK : AnalyticAt ℝ K 0)
    (hQ0 : Q 0 = 0) (hK0 : K 0 = 0) (hQo : ∀ᶠ t in 𝓝 0, Q (-t) = -Q t)
    (hKe : ∀ᶠ t in 𝓝 0, K (-t) = K t)
    (h : ∀ᶠ t in 𝓝 0, exp (t • X) * exp (t • Y) = exp (Q t) * exp (K t)) :
    (fun t => K t - quarticPoly X Y t) =O[𝓝 0] fun t => t ^ 6 := by
  obtain ⟨p, hp, hp0, -, hpo⟩ := tay_analytic hQ
  obtain ⟨k, hk, hk0, hke, -⟩ := tay_analytic hK
  have hpo := hpo hQo
  have hke := hke hKe
  rw [hQ0] at hp0
  rw [hK0] at hk0
  have p2 : p 2 = 0 := hpo 2 (by decide)
  have p4 : p 4 = 0 := hpo 4 (by decide)
  have k1 : k 1 = 0 := hke 1 (by decide)
  have k3 : k 3 = 0 := hke 3 (by decide)
  have k5 : k 5 = 0 := hke 5 (by decide)
  have l := (tay_exp_smul X).mul (tay_exp_smul Y)
  have r := ((hp 5).exp hp0).mul ((hk 5).exp hk0)
  have e := l.unique (r.congr h fun _ _ => rfl)
  have e1 := e 1 (by norm_num)
  have e2 := e 2 (by norm_num)
  have e3 := e 3 (by norm_num)
  have e4 := e 4 (by norm_num)
  simp only [sum_range_succ, sum_range_zero, zero_add, one_mul, mul_one, p2, p4, k1, k3, mul_zero,
    zero_mul, add_zero, smul_zero, Nat.sub_zero, Nat.sub_self, Nat.reduceSub] at e1 e2 e3 e4
  obtain ⟨h2, h4⟩ := quartic_coeff (X := X) (Y := Y) (p1 := p 1) (p3 := p 3) (k2 := k 2)
    (k4 := k 4) (by rw [← e1, add_comm]) (by rw [← e2]; abel)
    (by
      rw [← sub_eq_zero, ← sub_eq_zero.2 e3.symm]
      simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
      abel)
    (by
      rw [← sub_eq_zero, ← sub_eq_zero.2 e4.symm]
      simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
      module)
  refine IsBigO.congr_left (hk 6) fun t => ?_
  simp only [sum_range_succ, sum_range_zero, hk0, k1, k3, k5, h2, h4, smul_zero, zero_add,
    add_zero, quarticPoly]
  module

/-- **Proposition A.1 (5)**, in the setting of the parity theorem for the group `𝔸ˣ`: `Θ` is an
automorphism of `𝔸ˣ` with `Θ(exp Z) = exp(θ Z)` for a continuous linear involution `θ` of `𝔸`, and
`θ X = -X`, `θ Y = -Y`. The local Cartan decomposition `e^{εX} e^{εY} = e^{Q(ε)} e^{K(ε)}` exists.
For every such decomposition, with `θ Q = -Q`, `θ K = K` and `Q`, `K` continuous at zero with the
value zero, `K` is
`(ε²/2) C - (ε⁴/24) ([X, [X, C]] + 3 [Y, [X, C]] + [Y, [Y, C]]) + O(ε⁶)`, `C = [X, Y]`, and
near zero `e^{2 Q(ε)} = e^{εX} e^{2εY} e^{εX}`, `e^{K(ε)} = e^{-Q(ε)} e^{εX} e^{εY}`. -/
theorem quartic_compact {θ : 𝔸 →L[ℝ] 𝔸} (hθ : ∀ Z, θ (θ Z) = Z) (Θ : 𝔸ˣ →* 𝔸ˣ)
    (hΘ : ∀ Z, Θ (expU Z) = expU (θ Z)) {X Y : 𝔸} (hX : θ X = -X) (hY : θ Y = -Y) :
    (∃ Q K : ℝ → 𝔸, ContinuousAt Q 0 ∧ ContinuousAt K 0 ∧ Q 0 = 0 ∧ K 0 = 0 ∧
      (∀ t, θ (Q t) = -Q t) ∧ (∀ t, θ (K t) = K t) ∧
      ∀ᶠ t in 𝓝 0, exp (t • X) * exp (t • Y) = exp (Q t) * exp (K t)) ∧
    ∀ Q K : ℝ → 𝔸, ContinuousAt Q 0 → ContinuousAt K 0 → Q 0 = 0 → K 0 = 0 →
      (∀ᶠ t in 𝓝 0, θ (Q t) = -Q t) → (∀ᶠ t in 𝓝 0, θ (K t) = K t) →
      (∀ᶠ t in 𝓝 0, exp (t • X) * exp (t • Y) = exp (Q t) * exp (K t)) →
      ((fun t => K t - quarticPoly X Y t) =O[𝓝 0] fun t => t ^ 6) ∧
      (∀ᶠ t in 𝓝 0, exp ((2 : ℝ) • Q t) = exp (t • X) * exp ((2 * t) • Y) * exp (t • X)) ∧
      ∀ᶠ t in 𝓝 0, exp (K t) = exp (-Q t) * exp (t • X) * exp (t • Y) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  obtain ⟨Q, K, Qan, Kan, Q0, K0, hQ, hK, hd, ⟨U, hU, hu⟩, Qo, Ke, -⟩ := parity θ hθ Θ hΘ hX hY
  have dan : AnalyticAt ℝ (fun t : ℝ => (t, t)) 0 := analyticAt_id.prod analyticAt_id
  have Qan' : AnalyticAt ℝ (fun t : ℝ => Q (t, t)) 0 := AnalyticAt.comp_of_eq (g := Q) Qan dan rfl
  have Kan' : AnalyticAt ℝ (fun t : ℝ => K (t, t)) 0 := AnalyticAt.comp_of_eq (g := K) Kan dan rfl
  have hd' := tendsto_diag.eventually hd
  refine ⟨⟨fun t => Q (t, t), fun t => K (t, t), Qan'.continuousAt, Kan'.continuousAt, Q0, K0,
    fun t => hQ _, fun t => hK _, hd'⟩, fun Q' K' cQ cK Q0' K0' hQ' hK' h' => ⟨?_, ?_, ?_⟩⟩
  · have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), Q' t = Q (t, t) ∧ K' t = K (t, t) := by
      have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), Q' t ∈ U := cQ (by rwa [Q0'])
      have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), K' t ∈ U := cK (by rwa [K0'])
      filter_upwards [tendsto_diag.eventually hu, h2, h3, hQ', hK', h'] with t a1 a2 a3 a4 a5 a6
      exact a1 _ a2 _ a3 a4 a5 a6
    have h4 := quartic_term Qan' Kan' Q0 K0 (tendsto_diag.eventually Qo)
      (tendsto_diag.eventually Ke) hd'
    exact h4.congr' (h1.mono fun t ht => by beta_reduce; rw [ht.2]) EventuallyEq.rfl
  · filter_upwards [hQ', hK', h'] with t h1 h2 h3
    have h4 : expU (t • X) * expU (t • Y) = expU (Q' t) * expU (K' t) := Units.ext h3
    have h5 := congrArg Θ h4
    rw [map_mul, map_mul, hΘ, hΘ, hΘ, hΘ, map_smul, map_smul, hX, hY, h1, h2] at h5
    have h6 : ∀ Z : 𝔸, expU (-Z) = (expU Z)⁻¹ := fun Z => Units.ext rfl
    rw [smul_neg, smul_neg, h6, h6, h6] at h5
    have h7 : expU (Q' t) * expU (Q' t) =
        expU (t • X) * (expU (t • Y) * expU (t • Y)) * expU (t • X) := by
      have h8 : expU (Q' t) = expU (t • X) * expU (t • Y) * (expU (K' t))⁻¹ := by
        rw [h4]; group
      have h9 : expU (Q' t) = expU (K' t) * (expU (t • Y) * expU (t • X)) := by
        have h10 : (expU (Q' t))⁻¹ = (expU (t • X))⁻¹ * (expU (t • Y))⁻¹ * (expU (K' t))⁻¹ := by
          rw [h5]; group
        rw [← inv_inv (expU (Q' t)), h10]; group
      calc expU (Q' t) * expU (Q' t) = expU (t • X) * expU (t • Y) * (expU (K' t))⁻¹ *
            (expU (K' t) * (expU (t • Y) * expU (t • X))) := by rw [← h8, ← h9]
        _ = _ := by group
    have h8 : ∀ Z : 𝔸, exp ((2 : ℝ) • Z) = exp Z * exp Z := fun Z => by
      rw [two_smul, NormedSpace.exp_add_of_commute (Commute.refl Z)]
    rw [mul_smul, h8, h8]
    exact congrArg Units.val h7
  · filter_upwards [h'] with t h3
    rw [mul_assoc, h3, ← mul_assoc]
    have h4 := (expU (Q' t)).inv_mul
    change exp (-Q' t) * exp (Q' t) = 1 at h4
    rw [h4, one_mul]

end quartic

/-- **Proposition A.1 (5)** for the Albert algebra, the fourth-order surrogate: for `u, v` in `J`
and a logarithm of `F₄`, with `X = L_u` and `Y = L_v`,
`Log 𝒰(exp_J(ε u), exp_J(ε v)) = (ε²/2) C - (ε⁴/24) ([X, [X, C]] + 3 [Y, [X, C]] + [Y, [Y, C]])`
`+ O(ε⁶)`. -/
theorem quartic_log {B : Set (J →L[ℝ] J)} (hB : IsLogChart B) (u v : J) :
    (fun t : ℝ => logF B (Uc (expJ (t • u)) (expJ (t • v))) -
      quarticPoly (toC (L u)) (toC (L v)) t) =O[𝓝 0] fun t => t ^ 6 := by
  have hX : ∀ x, θJ (toC (L x)) = -toC (L x) := fun x => by rw [θJ_apply, star_L]
  obtain ⟨⟨Q, K, cQ, cK, Q0, K0, hQ, hK, hd⟩, h⟩ := quartic_compact (θ := θJ)
    (fun Z => by rw [θJ_apply, θJ_apply, star_neg, star_star, neg_neg]) ΘJ ΘJ_expU (hX u) (hX v)
  have h1 := (h Q K cQ cK Q0 K0 (Eventually.of_forall hQ) (Eventually.of_forall hK) hd).1
  obtain ⟨r, hr, h6⟩ := exists_defect_eq_zero mulC
  obtain ⟨U, hU, hU'⟩ := hB.open_nhds
  have h7 : Tendsto K (𝓝 0) (𝓝 0) := by
    conv_rhs => rw [← K0]
    exact cK.tendsto
  have h0 : (0 : J →L[ℝ] J) ∈ U := by
    have := hB.zero_mem
    rw [hU'] at this; exact this.1
  refine h1.congr' ?_ EventuallyEq.rfl
  filter_upwards [hd, h7.eventually (hU.mem_nhds h0),
    h7.eventually (Metric.ball_mem_nhds 0 hr)] with t hp h9 h10
  have hQ' : star (Q t) = Q t := by
    have := hQ t
    rw [θJ_apply] at this; exact neg_injective this
  have hK' : star (K t) = -K t := by
    have := hK t
    rw [θJ_apply] at this; exact neg_eq_iff_eq_neg.1 this
  have h8 : F4.toCLM (Uc (expJ (t • u)) (expJ (t • v))) = exp (K t) := by
    have e := (polar (expJ_mem (t • u)) (expJ_mem (t • v))).2.2.2
      (exp (Q t) : J →L[ℝ] J).toLinearMap (exp (K t) : J →L[ℝ] J).toLinearMap
      (exp_isPositive hQ') (exp_orthogonal hK') (by
        refine toC_injective ?_
        rw [map_mul]
        change toC (Ps _) * toC (Ps _) = exp (Q t) * exp (K t)
        rw [Ps_expJ, Ps_expJ, hp])
    exact ContinuousLinearMap.ext fun x => (LinearMap.congr_fun e.2 x).symm
  have h11 : K t ∈ B := by
    rw [hU']
    refine ⟨h9, mem_derC_iff.2 (h6 _ (mem_ball_zero_iff.1 h10) fun x y => ?_)⟩
    rw [← h8]; exact F4.map_mul _ x y
  rw [logF_eq hB h11 h8]

end AlbertEdgeTransport
