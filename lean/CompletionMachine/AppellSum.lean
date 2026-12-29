/-
"Ramanujan's Completion Machine", Section 11.3 (Appell / Mordell face), equation (25): the
normalized Appell-Lerch sum
`μ(u, v; τ) = e^{πiu}/ϑ(v; τ) ∑_{n ∈ ℤ} (-1)^n e^{πi(n² + n)τ + 2πinv}/(1 - e^{2πinτ + 2πiu})`.

The file defines the sum (`appellMu`) and its numerator `appellSum = ϑ(v; τ) μ(u, v; τ)`, and
proves for `Im τ > 0`, as preparations for Proposition 6.2(2):
* `differentiableOn_appellSum`: the numerator is holomorphic in `u` off the lattice `ℤ + ℤτ`;
* `appellSum_add_one`: `A(u + 1) = -A(u)`;
* `appellSum_add_tau`: `A(u) + e^{-2πi(u - v) - πiτ} A(u + τ) = -i e^{-πi(u - v) - πiτ/4} ϑ(v)`,
  by a shift of the index of summation;
* `tendsto_mul_appellSum`: `u A(u) → -1/(2πi)` as `u → 0`, so the pole at `0` is simple.
For `|n|` large the denominators are at least `1/2` in absolute value, and the numerators are
the terms of a theta series.
-/
import CompletionMachine.LatticeTheta
import Mathlib.Analysis.Complex.LocallyUniformLimit

namespace CompletionMachine

open Complex Filter Topology Set Function
open scoped Real

/-- The `n`-th term `(-1)^n e^{πi(n² + n)τ + 2πinv}/(1 - e^{2πinτ + 2πiu})` of the Appell-Lerch
sum (25). -/
noncomputable def appellTerm (u v τ : ℂ) (n : ℤ) : ℂ :=
  (-1) ^ n * cexp (π * I * (n ^ 2 + n) * τ + 2 * π * I * n * v) /
    (1 - cexp (2 * π * I * n * τ + 2 * π * I * u))

/-- The Appell-Lerch sum (25) without the factor `1/ϑ(v; τ)`:
`e^{πiu} ∑_{n ∈ ℤ} (-1)^n e^{πi(n² + n)τ + 2πinv}/(1 - e^{2πinτ + 2πiu})`. -/
noncomputable def appellSum (u v τ : ℂ) : ℂ := cexp (π * I * u) * ∑' n : ℤ, appellTerm u v τ n

/-- The normalized Appell-Lerch sum `μ(u, v; τ)` of equation (25). -/
noncomputable def appellMu (u v τ : ℂ) : ℂ := appellSum u v τ / zwegersTheta v τ

/-! ### Convergence -/

lemma half_le_norm_one_sub_exp {w : ℂ} (hw : 1 ≤ |w.im|) :
    1 / 2 ≤ ‖1 - cexp (2 * π * I * w)‖ := by
  have hπ := Real.pi_gt_three
  have hn : ‖cexp (2 * π * I * w)‖ = Real.exp (-(2 * π * w.im)) := by
    rw [Complex.norm_exp, show (2 * π * I * w : ℂ) = ((2 * π : ℝ) : ℂ) * (I * w) by
      push_cast; ring, re_ofReal_mul, I_mul_re]
    congr 1
    ring
  rcases le_abs.1 hw with h | h
  · have h1 : 2 ≤ Real.exp (2 * π * w.im) := by
      have h2 := Real.add_one_le_exp (2 * π * w.im)
      nlinarith
    have h3 : ‖cexp (2 * π * I * w)‖ ≤ 2⁻¹ := by
      rw [hn, Real.exp_neg]
      exact inv_anti₀ (by norm_num) h1
    have h4 := norm_sub_norm_le 1 (cexp (2 * π * I * w))
    rw [norm_one] at h4
    linarith
  · have h1 : 2 ≤ ‖cexp (2 * π * I * w)‖ := by
      rw [hn]
      have h2 := Real.add_one_le_exp (-(2 * π * w.im))
      nlinarith
    have h4 := norm_sub_norm_le (cexp (2 * π * I * w)) 1
    rw [norm_one, norm_sub_rev] at h4
    linarith

lemma norm_appellTerm_le {u v τ : ℂ} {n : ℤ} (h : 1 ≤ |(n * τ + u).im|) :
    ‖appellTerm u v τ n‖ ≤ 2 * ‖jacobiTheta₂_term n (v + τ / 2) τ‖ := by
  have hd : 1 / 2 ≤ ‖1 - cexp (2 * π * I * n * τ + 2 * π * I * u)‖ := by
    rw [show 2 * π * I * n * τ + 2 * π * I * u = 2 * π * I * (n * τ + u) by ring]
    exact half_le_norm_one_sub_exp h
  have hnum : cexp (π * I * (n ^ 2 + n) * τ + 2 * π * I * n * v) =
      jacobiTheta₂_term n (v + τ / 2) τ := by
    rw [jacobiTheta₂_term]
    congr 1
    ring
  rw [appellTerm, norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, hnum,
    div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hd (norm_nonneg (jacobiTheta₂_term n (v + τ / 2) τ))]

lemma summable_appell_bound {τ : ℂ} (hτ : 0 < τ.im) (v : ℂ) :
    Summable fun n : ℤ => 2 * ‖jacobiTheta₂_term n (v + τ / 2) τ‖ :=
  (((summable_jacobiTheta₂_term_iff _ τ).2 hτ).norm).mul_left 2

/-- Outside a finite set of indices `n`, the point `nτ + u` has `|Im| ≥ 1`, uniformly for `u`
in a ball of radius `1`. -/
lemma exists_tail {τ : ℂ} (hτ : 0 < τ.im) (u₀ : ℂ) : ∃ N : ℕ, ∀ n : ℤ,
    n ∉ Finset.Icc (-N : ℤ) N → ∀ u ∈ Metric.ball u₀ 1, 1 ≤ |(n * τ + u).im| := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((|u₀.im| + 2) / τ.im)
  rw [div_lt_iff₀ hτ] at hN
  refine ⟨N, fun n hn u hu => ?_⟩
  have h1 : |u.im - u₀.im| < 1 := by
    have h2 := abs_im_le_norm (u - u₀)
    rw [sub_im] at h2
    exact h2.trans_lt (by simpa [dist_eq_norm] using hu)
  have h3 := abs_lt.1 h1
  have h4 := neg_abs_le u₀.im
  have h5 := le_abs_self u₀.im
  have him : ((n : ℂ) * τ + u).im = n * τ.im + u.im := by simp
  rw [him, le_abs]
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
  rcases hn with hn | hn
  · right
    have h6 : (n : ℝ) ≤ -N - 1 := by
      have h7 : n ≤ -(N : ℤ) - 1 := by omega
      exact_mod_cast h7
    have h8 := mul_le_mul_of_nonneg_right h6 hτ.le
    linarith
  · left
    have h6 : (N : ℝ) + 1 ≤ n := by
      have h7 : (N : ℤ) + 1 ≤ n := by omega
      exact_mod_cast h7
    have h8 := mul_le_mul_of_nonneg_right h6 hτ.le
    linarith

lemma summable_appellTerm {τ : ℂ} (hτ : 0 < τ.im) (u v : ℂ) : Summable (appellTerm u v τ) := by
  obtain ⟨N, hN⟩ := exists_tail hτ u
  refine Summable.of_norm_bounded_eventually (summable_appell_bound hτ v)
    (eventually_cofinite.2 ((Finset.finite_toSet (Finset.Icc (-N : ℤ) N)).subset
      fun n hn => ?_))
  by_contra hmem
  exact hn (norm_appellTerm_le (hN n hmem u (Metric.mem_ball_self one_pos)))

lemma one_sub_exp_ne_zero {τ u : ℂ} (hu : u ∉ periodLattice τ) (n : ℤ) :
    1 - cexp (2 * π * I * n * τ + 2 * π * I * u) ≠ 0 := by
  intro h
  rw [sub_eq_zero, eq_comm, Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  refine hu ⟨m, -n, mul_left_cancel₀ h2 ?_⟩
  push_cast
  linear_combination hm

lemma one_sub_exp_ne_zero' {τ : ℂ} (hτ : 0 < τ.im) {n : ℤ} (hn : n ≠ 0) :
    1 - cexp (2 * π * I * n * τ + 2 * π * I * 0) ≠ 0 := by
  intro h
  rw [sub_eq_zero, eq_comm, Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h3 : (n : ℂ) * τ = m := mul_left_cancel₀ h2 (by linear_combination hm)
  have h4 := congrArg Complex.im h3
  simp only [mul_im, intCast_re, intCast_im, zero_mul, add_zero, mul_eq_zero,
    Int.cast_eq_zero] at h4
  rcases h4 with h4 | h4
  exacts [hn h4, hτ.ne' h4]

/-- The sum of the terms with index in a set `P`, as a function of `u`, is differentiable at
every point where the denominators of these terms do not vanish. -/
lemma differentiableAt_tsum_appellTerm {τ : ℂ} (hτ : 0 < τ.im) (v : ℂ) (P : ℤ → Prop)
    [DecidablePred P] {u₀ : ℂ}
    (h : ∀ n, P n → 1 - cexp (2 * π * I * n * τ + 2 * π * I * u₀) ≠ 0) :
    DifferentiableAt ℂ (fun u => ∑' n : ℤ, if P n then appellTerm u v τ n else 0) u₀ := by
  classical
  obtain ⟨N, hN⟩ := exists_tail hτ u₀
  set S : Finset ℤ := Finset.Icc (-N : ℤ) N with hS
  set F : ℤ → ℂ → ℂ := fun n u => if P n then appellTerm u v τ n else 0 with hF
  have hsum : ∀ u, Summable fun n => F n u := fun u =>
    (summable_appellTerm hτ u v).norm.of_norm_bounded fun n => by
      by_cases hP : P n <;> simp [hF, hP]
  have hsplit : ∀ u, ∑' n, F n u =
      ∑ n ∈ S, F n u + ∑' n, (if n ∈ S then 0 else F n u) := by
    intro u
    have ha : Summable fun n => if n ∈ S then F n u else 0 :=
      summable_of_ne_finset_zero (s := S) fun n hn => by simp [hn]
    have hb : Summable fun n => if n ∈ S then 0 else F n u :=
      ((hsum u).sub ha).congr fun n => by by_cases hn : n ∈ S <;> simp [hn]
    calc ∑' n, F n u
        = ∑' n, ((if n ∈ S then F n u else 0) + (if n ∈ S then 0 else F n u)) :=
          tsum_congr fun n => by by_cases hn : n ∈ S <;> simp [hn]
      _ = ∑' n, (if n ∈ S then F n u else 0) + ∑' n, (if n ∈ S then 0 else F n u) :=
          ha.tsum_add hb
      _ = ∑ n ∈ S, F n u + ∑' n, (if n ∈ S then 0 else F n u) := by
          rw [tsum_eq_sum (s := S) fun n hn => by simp [hn]]
          congr 1
          exact Finset.sum_congr rfl fun n hn => by simp [hn]
  rw [show (fun u => ∑' n, F n u) =
    fun u => ∑ n ∈ S, F n u + ∑' n, (if n ∈ S then 0 else F n u) from funext hsplit]
  have hopen : IsOpen (Metric.ball u₀ 1) := Metric.isOpen_ball
  refine (DifferentiableAt.fun_sum fun n _ => ?_).add
    ((differentiableOn_tsum_of_summable_norm (summable_appell_bound hτ v) (fun n => ?_) hopen
      fun n u hu => ?_).differentiableAt (hopen.mem_nhds (Metric.mem_ball_self one_pos)))
  · by_cases hP : P n
    · simp only [hF, hP, ite_true, appellTerm]
      exact (differentiableAt_const _).div (by fun_prop) (h n hP)
    · simp only [hF, hP, ite_false]
      exact differentiableAt_const _
  · by_cases hn : n ∈ S
    · simp only [hn, ite_true]
      exact differentiableOn_const _
    · by_cases hP : P n
      · simp only [hn, ite_false, hF, hP, ite_true, appellTerm]
        intro u hu
        have hd : 1 - cexp (2 * π * I * n * τ + 2 * π * I * u) ≠ 0 := by
          intro h0
          have h1 := half_le_norm_one_sub_exp (hN n hn u hu)
          rw [show 2 * π * I * (n * τ + u) = 2 * π * I * n * τ + 2 * π * I * u by ring, h0,
            norm_zero] at h1
          linarith
        have hdu : DifferentiableAt ℂ (fun u : ℂ => (-1 : ℂ) ^ n *
            cexp (π * I * (n ^ 2 + n) * τ + 2 * π * I * n * v) /
            (1 - cexp (2 * π * I * n * τ + 2 * π * I * u))) u :=
          (differentiableAt_const _).div (by fun_prop) hd
        exact hdu.differentiableWithinAt
      · simp only [hn, ite_false, hF, hP]
        exact differentiableOn_const _
  · by_cases hn : n ∈ S
    · simp only [hn, ite_true, norm_zero]
      positivity
    · by_cases hP : P n
      · simp only [hn, ite_false, hF, hP, ite_true]
        exact norm_appellTerm_le (hN n hn u hu)
      · simp only [hn, ite_false, hF, hP, norm_zero]
        positivity

/-- The Appell-Lerch sum is holomorphic in `u` off the lattice `ℤ + ℤτ`. -/
theorem differentiableOn_appellSum {τ : ℂ} (hτ : 0 < τ.im) (v : ℂ) :
    DifferentiableOn ℂ (fun u => appellSum u v τ) (periodLattice τ)ᶜ := by
  intro u hu
  have h := differentiableAt_tsum_appellTerm hτ v (fun _ => True) (u₀ := u)
    fun n _ => one_sub_exp_ne_zero hu n
  simp only [ite_true] at h
  exact ((by fun_prop : DifferentiableAt ℂ (fun u : ℂ => cexp (π * I * u)) u).mul
    h).differentiableWithinAt

/-! ### The two shifts -/

/-- `A(u + 1) = -A(u)`. -/
theorem appellSum_add_one (u v τ : ℂ) : appellSum (u + 1) v τ = -appellSum u v τ := by
  have h : ∀ n, appellTerm (u + 1) v τ n = appellTerm u v τ n := fun n => by
    rw [appellTerm, appellTerm, show 2 * π * I * n * τ + 2 * π * I * (u + 1) =
      2 * π * I * n * τ + 2 * π * I * u + 2 * π * I by ring, Complex.exp_periodic _]
  rw [appellSum, appellSum, tsum_congr h, show π * I * (u + 1) = π * I * u + π * I by ring,
    exp_add_pi_mul_I]
  ring

lemma neg_one_zpow_eq (n : ℤ) : (-1 : ℂ) ^ n = cexp (π * I * n) := by
  rw [← exp_pi_mul_I, ← Complex.exp_int_mul]
  congr 1
  ring

/-- `A(u) + e^{-2πi(u - v) - πiτ} A(u + τ) = -i e^{-πi(u - v) - πiτ/4} ϑ(v; τ)` for `u` off
the lattice. -/
theorem appellSum_add_tau {τ u : ℂ} (hτ : 0 < τ.im) (hu : u ∉ periodLattice τ) (v : ℂ) :
    appellSum u v τ + cexp (-(2 * π * I * (u - v)) - π * I * τ) * appellSum (u + τ) v τ =
      -I * cexp (-(π * I * (u - v)) - π * I * τ / 4) * zwegersTheta v τ := by
  set c : ℤ → ℂ := fun n => (-1) ^ n * cexp (π * I * (n ^ 2 - n) * τ + 2 * π * I * n * v)
    with hc
  have key : ∀ s N1 N2 E1 E2 P E3 C X : ℂ, 1 - X ≠ 0 → E1 * N1 = E3 * C * X →
      P * (E2 * N2) = E3 * C →
      E1 * (s * N1 / (1 - X)) + P * (E2 * (-s * N2 / (1 - X))) = -E3 * (s * C) := by
    intro s N1 N2 E1 E2 P E3 C X hD h1 h2
    field_simp
    linear_combination s * h1 - s * h2
  have hA : ∀ n : ℤ, cexp (π * I * u) * appellTerm u v τ n +
      cexp (-(2 * π * I * (u - v)) - π * I * τ) *
        (cexp (π * I * (u + τ)) * appellTerm (u + τ) v τ (n - 1)) =
      -cexp (-(π * I * u)) * c n := by
    intro n
    have e1 : cexp (π * I * u) * cexp (π * I * (n ^ 2 + n) * τ + 2 * π * I * n * v) =
        cexp (-(π * I * u)) * cexp (π * I * (n ^ 2 - n) * τ + 2 * π * I * n * v) *
          cexp (2 * π * I * n * τ + 2 * π * I * u) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    have e2 : cexp (-(2 * π * I * (u - v)) - π * I * τ) * (cexp (π * I * (u + τ)) *
        cexp (π * I * (((n - 1 : ℤ) : ℂ) ^ 2 + ((n - 1 : ℤ) : ℂ)) * τ +
          2 * π * I * ((n - 1 : ℤ) : ℂ) * v)) =
        cexp (-(π * I * u)) * cexp (π * I * (n ^ 2 - n) * τ + 2 * π * I * n * v) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have e3 : cexp (2 * π * I * ((n - 1 : ℤ) : ℂ) * τ + 2 * π * I * (u + τ)) =
        cexp (2 * π * I * n * τ + 2 * π * I * u) := by
      congr 1
      push_cast
      ring
    have e4 : (-1 : ℂ) ^ (n - 1) = -(-1) ^ n := by
      rw [zpow_sub_one₀ (by norm_num)]
      ring
    simp only [appellTerm, hc]
    rw [e3, e4]
    exact key _ _ _ _ _ _ _ _ _ (one_sub_exp_ne_zero hu n) e1 e2
  have hs1 := summable_appellTerm hτ u v
  have hs2 : Summable fun n : ℤ => appellTerm (u + τ) v τ (n - 1) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.2 (summable_appellTerm hτ (u + τ) v)
  have hB : zwegersTheta v τ = -I * cexp (π * I * τ / 4 - π * I * v) * ∑' n, c n := by
    rw [zwegersTheta, ← (Equiv.subRight (1 : ℤ)).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [Equiv.subRight_apply, hc]
    rw [neg_one_zpow_eq, ← exp_neg_pi_div_two_mul_I, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h1 : cexp (π * I * u) * ∑' n, appellTerm u v τ n +
      cexp (-(2 * π * I * (u - v)) - π * I * τ) *
        (cexp (π * I * (u + τ)) * ∑' n, appellTerm (u + τ) v τ (n - 1)) =
      ∑' n, -cexp (-(π * I * u)) * c n := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← (hs1.mul_left _).tsum_add ((hs2.mul_left _).mul_left _)]
    exact tsum_congr hA
  have e5 : cexp (-(π * I * (u - v)) - π * I * τ / 4) * cexp (π * I * τ / 4 - π * I * v) =
      cexp (-(π * I * u)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [appellSum, appellSum, ← (Equiv.subRight (1 : ℤ)).tsum_eq (appellTerm (u + τ) v τ)]
  simp only [Equiv.subRight_apply]
  rw [h1, tsum_mul_left, hB]
  linear_combination (-(I ^ 2) * ∑' n, c n) * e5 + (-cexp (-(π * I * u)) * ∑' n, c n) * I_sq

/-! ### The pole at the origin -/

/-- `u A(u) → -1/(2πi)` as `u → 0`: the Appell-Lerch sum has a simple pole at `u = 0`. -/
theorem tendsto_mul_appellSum {τ : ℂ} (hτ : 0 < τ.im) (v : ℂ) :
    Tendsto (fun u => u * appellSum u v τ) (𝓝[≠] 0) (𝓝 (-(2 * π * I)⁻¹)) := by
  set T : ℂ → ℂ := fun u => ∑' n : ℤ, if n ≠ 0 then appellTerm u v τ n else 0 with hT
  have hTd : DifferentiableAt ℂ T 0 :=
    differentiableAt_tsum_appellTerm hτ v (fun n => n ≠ 0) fun n hn => one_sub_exp_ne_zero' hτ hn
  have hsplit : ∀ u, ∑' n, appellTerm u v τ n = appellTerm u v τ 0 + T u := fun u => by
    rw [(summable_appellTerm hτ u v).tsum_eq_add_tsum_ite 0]
    congr 1
    exact tsum_congr fun n => by by_cases h : n = 0 <;> simp [h]
  have h0 : ∀ u, appellTerm u v τ 0 = 1 / (1 - cexp (2 * π * I * u)) := fun u => by
    simp [appellTerm]
  have h2πI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hd : HasDerivAt (fun u : ℂ => cexp (2 * π * I * u)) (2 * π * I) 0 := by
    have h := ((hasDerivAt_id' (0 : ℂ)).const_mul (2 * π * I)).cexp
    simpa using h
  have h1 : Tendsto (fun u => u * appellTerm u v τ 0) (𝓝[≠] 0) (𝓝 (-(2 * π * I)⁻¹)) := by
    refine ((hd.tendsto_slope_zero.inv₀ h2πI).neg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [h0]
    simp only [zero_add, mul_zero, Complex.exp_zero, smul_eq_mul]
    rw [mul_inv, inv_inv, one_div, ← neg_sub (cexp (2 * π * I * t)) 1, inv_neg, mul_neg]
  have h2 : Tendsto (fun u : ℂ => u * T u) (𝓝[≠] 0) (𝓝 (0 * T 0)) :=
    (tendsto_id.mul hTd.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun u : ℂ => cexp (π * I * u)) (𝓝[≠] 0) (𝓝 1) := by
    have h4 : Tendsto (fun u : ℂ => cexp (π * I * u)) (𝓝 0) (𝓝 (cexp (π * I * 0))) :=
      (by fun_prop : Continuous fun u : ℂ => cexp (π * I * u)).tendsto 0
    rw [mul_zero, Complex.exp_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have h5 := h3.mul (h1.add h2)
  rw [zero_mul, add_zero, one_mul] at h5
  refine h5.congr fun u => ?_
  rw [appellSum, hsplit]
  ring

end CompletionMachine
