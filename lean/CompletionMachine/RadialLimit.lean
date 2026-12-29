/-
"Ramanujan's Completion Machine", Section 11, Lemma 11.3(1): the radial limits of the half-lattice
projector at rational points.

The main step is a statement on `F(s) = ∑_{n ≥ 1} A(n) e^{-n² s}` for a periodic sequence `A` whose
sum over a period is zero: `F(s)` tends to `-(1/L) ∑_{r=1}^{L} r A(r)` when `s → 0` with
`|s| ≤ K Re s`. As in the paper the series is summed by parts twice. The paper then sums the second
differences of `e^{-u² s}` through an integral. Here each second difference is bounded by
`(8K² + 2K)/n²` for all `s` of the sector, and the limit is taken term by term.
-/
import CompletionMachine.HalfLattice
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace CompletionMachine

open Complex Filter Set Topology Finset

/-! ### Periodic sequences with zero sum over a period -/

/-- The partial sums of a sequence of period `L` with zero sum over a period have period `L`. -/
lemma partialSum_periodic {a : ℕ → ℂ} {L : ℕ} (ha : ∀ n, a (n + L) = a n)
    (h0 : ∑ m ∈ range L, a m = 0) (n : ℕ) :
    ∑ m ∈ range (n + L), a m = ∑ m ∈ range n, a m := by
  induction n with
  | zero => rw [zero_add, h0, range_zero, sum_empty]
  | succ n ih => rw [Nat.succ_add, sum_range_succ, ih, ha, sum_range_succ]

lemma bounded_of_periodic {u : ℕ → ℂ} {L : ℕ} (hL : 0 < L) (hu : ∀ n, u (n + L) = u n) :
    ∃ B, ∀ n, ‖u n‖ ≤ B := by
  refine ⟨∑ m ∈ range L, ‖u m‖, fun n => ?_⟩
  have h : u (n % L) = u n := Function.Periodic.map_mod_nat hu n
  rw [← h]
  exact single_le_sum (f := fun m => ‖u m‖) (fun _ _ => norm_nonneg _)
    (mem_range.2 (Nat.mod_lt n hL))

/-- `∑_{m=1}^{M} S(m) = M S(M) - ∑_{m=1}^{M} (m - 1) a(m)` for the partial sums `S` of `a`. -/
lemma sum_partialSum (a : ℕ → ℂ) (M : ℕ) :
    ∑ m ∈ range M, ∑ k ∈ range (m + 1), a k =
      M * ∑ k ∈ range M, a k - ∑ m ∈ range M, (m : ℂ) * a m := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun m => (m : ℂ) * a m), sum_range_succ a]
    push_cast; ring

/-- Summation by parts for a bounded sequence `u` with `u(0) = 0`:
`∑_{n ≥ 0} (u(n+1) - u(n)) g(n) = ∑_{n ≥ 0} u(n+1) (g(n) - g(n+1))`. -/
lemma tsum_by_parts {u g : ℕ → ℂ} {B : ℝ} (hu : ∀ n, ‖u n‖ ≤ B) (h0 : u 0 = 0)
    (hg : Summable fun n => ‖g n‖) :
    ∑' n, (u (n + 1) - u n) * g n = ∑' n, u (n + 1) * (g n - g (n + 1)) := by
  have h1 : Summable fun n => u (n + 1) * g n :=
    Summable.of_norm_bounded (hg.mul_left B) fun n => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)
  have h2 : Summable fun n => u n * g n :=
    Summable.of_norm_bounded (hg.mul_left B) fun n => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)
  have h3 : Summable fun n => u (n + 1) * g (n + 1) :=
    (summable_nat_add_iff (f := fun n => u n * g n) 1).2 h2
  simp only [sub_mul, mul_sub]
  rw [h1.tsum_sub h2, h1.tsum_sub h3, h2.tsum_eq_zero_add, h0, zero_mul, zero_add]

/-! ### The second differences of the Gaussian -/

/-- `h_s(u) = e^{-u² s}`. -/
noncomputable def gaussS (s : ℂ) (u : ℝ) : ℂ := cexp (-((u : ℂ) ^ 2 * s))

lemma norm_gaussS (s : ℂ) (u : ℝ) : ‖gaussS s u‖ = Real.exp (-(u ^ 2 * s.re)) := by
  rw [gaussS, Complex.norm_exp, neg_re, ← ofReal_pow, re_ofReal_mul]

lemma hasDerivAt_gaussS (s : ℂ) (u : ℝ) :
    HasDerivAt (gaussS s) (-(2 * u * s) * gaussS s u) u := by
  have h1 : HasDerivAt (fun u : ℝ => -((u : ℂ) ^ 2 * s)) (-(2 * u * s)) u := by
    have := (((hasDerivAt_id (u : ℂ)).pow 2).mul_const s).neg.comp_ofReal
    simpa using this
  have := h1.cexp
  rw [mul_comm] at this
  exact this

lemma hasDerivAt_gaussS' (s : ℂ) (u : ℝ) :
    HasDerivAt (fun u : ℝ => -(2 * u * s) * gaussS s u)
      ((4 * u ^ 2 * s ^ 2 - 2 * s) * gaussS s u) u := by
  have h1 : HasDerivAt (fun u : ℝ => -(2 * (u : ℂ) * s)) (-(2 * s)) u := by
    have := (((hasDerivAt_id (u : ℂ)).const_mul 2).mul_const s).neg.comp_ofReal
    simpa using this
  refine (h1.mul (hasDerivAt_gaussS s u)).congr_deriv ?_
  ring

/-- `|h_s''(u)| ≤ (8K² + 2K)/u²` when `|s| ≤ K Re s`. -/
lemma norm_gaussS''_le {K : ℝ} {s : ℂ} (hs : 0 < s.re) (hK : ‖s‖ ≤ K * s.re) {u : ℝ} (hu : 0 < u) :
    ‖(4 * (u : ℂ) ^ 2 * s ^ 2 - 2 * s) * gaussS s u‖ ≤ (8 * K ^ 2 + 2 * K) / u ^ 2 := by
  have hK0 : 0 ≤ K := by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) hs
    linarith [norm_nonneg s]
  set x := u ^ 2 * s.re with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : x * Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp x]
  have h2 : x ^ 2 * Real.exp (-x) ≤ 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.quadratic_le_exp_of_nonneg hx0]
  have h3 : ‖4 * (u : ℂ) ^ 2 * s ^ 2 - 2 * s‖ ≤ 4 * u ^ 2 * (K * s.re) ^ 2 + 2 * (K * s.re) := by
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.le, RCLike.norm_ofNat]
    gcongr
  rw [le_div_iff₀ (by positivity), norm_mul, norm_gaussS, ← hx]
  calc _ ≤ (4 * u ^ 2 * (K * s.re) ^ 2 + 2 * (K * s.re)) * Real.exp (-x) * u ^ 2 := by gcongr
    _ = 4 * K ^ 2 * (x ^ 2 * Real.exp (-x)) + 2 * K * (x * Real.exp (-x)) := by rw [hx]; ring
    _ ≤ 4 * K ^ 2 * 2 + 2 * K * 1 := by gcongr
    _ = _ := by ring

/-- `|h_s(n) - 2 h_s(n+1) + h_s(n+2)| ≤ (8K² + 2K)/n²` when `|s| ≤ K Re s`. -/
lemma norm_second_difference_le {K : ℝ} {s : ℂ} (hs : 0 < s.re) (hK : ‖s‖ ≤ K * s.re) {x : ℝ}
    (hx : 0 < x) :
    ‖(gaussS s x - gaussS s (x + 1)) - (gaussS s (x + 1) - gaussS s (x + 1 + 1))‖ ≤
      (8 * K ^ 2 + 2 * K) / x ^ 2 := by
  set M := (8 * K ^ 2 + 2 * K) / x ^ 2
  have hK0 : 0 ≤ K := by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) hs
    linarith [norm_nonneg s]
  have h1 : ∀ u ∈ Ici x, ‖(4 * (u : ℂ) ^ 2 * s ^ 2 - 2 * s) * gaussS s u‖ ≤ M := fun u hu => by
    have hu' : x ≤ u := hu
    refine (norm_gaussS''_le hs hK (hx.trans_le hu')).trans ?_
    simp only [M]
    gcongr
  have h2 : ∀ u ∈ Ici x, ‖-(2 * ((u + 1 : ℝ) : ℂ) * s) * gaussS s (u + 1) -
      -(2 * (u : ℂ) * s) * gaussS s u‖ ≤ M := fun u hu => by
    have hu' : x ≤ u := hu
    have := (convex_Ici x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v _ => (hasDerivAt_gaussS' s v).hasDerivWithinAt) h1 hu
      (show u + 1 ∈ Ici x from hu'.trans (by linarith))
    simpa using this
  have h3 : ∀ u ∈ Ici x, HasDerivWithinAt (fun u => gaussS s (u + 1) - gaussS s u)
      (-(2 * ((u + 1 : ℝ) : ℂ) * s) * gaussS s (u + 1) - -(2 * (u : ℂ) * s) * gaussS s u)
      (Ici x) u := fun u _ =>
    (((hasDerivAt_gaussS s (u + 1)).comp_add_const u 1).sub
      (hasDerivAt_gaussS s u)).hasDerivWithinAt
  have := (convex_Ici x).norm_image_sub_le_of_norm_hasDerivWithin_le h3 h2 (self_mem_Ici)
    (show x + 1 ∈ Ici x from by simp)
  rw [add_sub_cancel_left, norm_one, mul_one] at this
  refine le_trans (le_of_eq (congrArg _ ?_)) this
  ring

lemma summable_gaussS {s : ℂ} (hs : 0 < s.re) : Summable fun n : ℕ => ‖gaussS s (n + 1)‖ := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul 0 hs)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h
  rw [norm_gaussS, pow_zero, one_mul]
  push_cast
  gcongr
  have h1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith

/-! ### The limit -/

/-- The sector `|s| ≤ K Re s`, `Re s > 0`. -/
def sectorAt (K : ℝ) : Set ℂ := {s | 0 < s.re ∧ ‖s‖ ≤ K * s.re}

/-- The main step of **Lemma 11.3(1)**. Let `a(0), a(1), …` have period `L ≥ 1` and zero sum over a
period. Then `∑_{n ≥ 0} a(n) e^{-(n+1)² s} → -(1/L) ∑_{r < L} (r + 1) a(r)` as `s → 0` in the sector
`|s| ≤ K Re s`. -/
theorem tendsto_gauss_periodic {a : ℕ → ℂ} {L : ℕ} (hL : 0 < L) (ha : ∀ n, a (n + L) = a n)
    (h0 : ∑ m ∈ range L, a m = 0) (K : ℝ) :
    Tendsto (fun s => ∑' n : ℕ, a n * gaussS s (n + 1)) (𝓝[sectorAt K] 0)
      (𝓝 (-(1 / (L : ℂ)) * ∑ r ∈ range L, ((r : ℂ) + 1) * a r)) := by
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  set S : ℕ → ℂ := fun n => ∑ m ∈ range n, a m with hS
  have hSper : ∀ n, S (n + L) = S n := partialSum_periodic ha h0
  set σ : ℂ := (1 / (L : ℂ)) * ∑ m ∈ range L, S (m + 1) with hσ
  set T : ℕ → ℂ := fun n => ∑ m ∈ range n, (S (m + 1) - σ) with hT
  have hTper : ∀ n, T (n + L) = T n := by
    refine partialSum_periodic (fun n => ?_) ?_
    · rw [show n + L + 1 = n + 1 + L by ring, hSper]
    · rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hσ]
      field_simp
      ring
  obtain ⟨B, hB⟩ := bounded_of_periodic hL hSper
  obtain ⟨B', hB'⟩ := bounded_of_periodic hL hTper
  have hB'0 : 0 ≤ B' := (norm_nonneg _).trans (hB' 0)
  -- the value of `σ`
  have hval : σ = -(1 / (L : ℂ)) * ∑ r ∈ range L, ((r : ℂ) + 1) * a r := by
    have h1 : ∑ r ∈ range L, ((r : ℂ) + 1) * a r = ∑ r ∈ range L, (r : ℂ) * a r := by
      simp only [add_mul, one_mul, sum_add_distrib, h0, add_zero]
    rw [hσ, h1, hS, sum_partialSum, h0]
    ring
  -- two summations by parts
  set d : ℂ → ℕ → ℂ := fun s n => (gaussS s (n + 1) - gaussS s (n + 1 + 1)) -
    (gaussS s (n + 1 + 1) - gaussS s (n + 1 + 1 + 1)) with hd
  have hF : ∀ s ∈ sectorAt K, ∑' n : ℕ, a n * gaussS s (n + 1) =
      σ * gaussS s 1 + ∑' n, T (n + 1) * d s n := fun s hs => by
    have hg := summable_gaussS hs.1
    have hg1 : Summable fun n : ℕ => ‖gaussS s ((n : ℝ) + 1 + 1)‖ := by
      have := (summable_nat_add_iff (f := fun n : ℕ => ‖gaussS s ((n : ℝ) + 1)‖) 1).2 hg
      push_cast at this
      exact this
    have hdg : Summable fun n : ℕ => ‖gaussS s ((n : ℝ) + 1) - gaussS s ((n : ℝ) + 1 + 1)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _) (hg.add hg1)
    have e1 : ∑' n : ℕ, a n * gaussS s (n + 1) =
        ∑' n : ℕ, S (n + 1) * (gaussS s (n + 1) - gaussS s (n + 1 + 1)) := by
      have := tsum_by_parts (u := S) (g := fun n : ℕ => gaussS s (n + 1)) hB (by simp [hS]) hg
      push_cast at this
      rw [← this]
      refine tsum_congr fun n => ?_
      rw [hS]; simp only [sum_range_succ]; ring
    have e2 : ∑' n : ℕ, (S (n + 1) - σ) * (gaussS s (n + 1) - gaussS s (n + 1 + 1)) =
        ∑' n, T (n + 1) * d s n := by
      have := tsum_by_parts (u := T)
        (g := fun n : ℕ => gaussS s (n + 1) - gaussS s (n + 1 + 1)) hB' (by simp [hT]) hdg
      push_cast at this
      rw [hd, ← this]
      refine tsum_congr fun n => ?_
      rw [hT]; simp only [sum_range_succ]; ring
    have e3 : ∑' n : ℕ, (gaussS s (n + 1) - gaussS s (n + 1 + 1)) = gaussS s 1 := by
      rw [hg.of_norm.tsum_sub hg1.of_norm, hg.of_norm.tsum_eq_zero_add]
      push_cast
      rw [zero_add, add_sub_cancel_right]
    have s1 : Summable fun n : ℕ => S (n + 1) * (gaussS s (n + 1) - gaussS s (n + 1 + 1)) :=
      Summable.of_norm_bounded (hdg.mul_left B) fun n => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
    rw [e1, ← e2, ← e3, ← tsum_mul_left, ← (hdg.of_norm.mul_left σ).tsum_add]
    · exact tsum_congr fun n => by ring
    · refine (s1.sub (hdg.of_norm.mul_left σ)).congr fun n => by ring
  -- the limit, term by term
  have hcont : ∀ x : ℝ, Tendsto (fun s => gaussS s x) (𝓝[sectorAt K] 0) (𝓝 1) := fun x => by
    have h : Continuous fun s => gaussS s x := by unfold gaussS; fun_prop
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := sectorAt K))
    simpa [gaussS] using this
  have hterm : ∀ n, Tendsto (fun s => T (n + 1) * d s n) (𝓝[sectorAt K] 0) (𝓝 0) := fun n => by
    have := (((hcont (n + 1)).sub (hcont (n + 1 + 1))).sub
      ((hcont (n + 1 + 1)).sub (hcont (n + 1 + 1 + 1)))).const_mul (T (n + 1))
    simpa using this
  have hbd : Summable fun n : ℕ => B' * ((8 * K ^ 2 + 2 * K) / ((n : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine ((h.mul_left (8 * K ^ 2 + 2 * K)).congr fun n => ?_).mul_left B'
    push_cast; ring
  have hlim := tendsto_tsum_of_dominated_convergence (f := fun s n => T (n + 1) * d s n) hbd hterm
    (eventually_mem_nhdsWithin.mono fun s hs n => by
      rw [norm_mul]
      refine mul_le_mul (hB' _) ?_ (norm_nonneg _) hB'0
      exact norm_second_difference_le hs.1 hs.2 (by positivity))
  rw [tsum_zero] at hlim
  have := ((hcont 1).const_mul σ).add hlim
  rw [mul_one, add_zero, hval] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [hF s hs, hval]

/-! ### The radial limits of the half-lattice projector -/

/-- `A(n) = χ(n) e^{2πi n² x}`. -/
noncomputable def radialSeq (χ : ℤ → ℂ) (x : ℝ) (n : ℤ) : ℂ := χ n * qSq n x

/-- For `x = a/b` and `χ` of period `f`, the number `b f` is a period of `A`. -/
theorem radialSeq_period {χ : ℤ → ℂ} {f : ℕ} (hχ : ∀ n, χ (n + f) = χ n) (x : ℚ) (n : ℤ) :
    radialSeq χ x (n + (x.den * f : ℕ)) = radialSeq χ x n := by
  have h1 : χ (n + (x.den * f : ℕ)) = χ n := by
    have h : ∀ k : ℕ, χ (n + (k * f : ℕ)) = χ n := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [← ih, ← hχ (n + (k * f : ℕ))]; congr 1; push_cast; ring
    exact h _
  have h2 : qSq (n + (x.den * f : ℕ)) (x : ℝ) = qSq n (x : ℝ) := by
    rw [qSq, qSq, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨2 * n * f * x.num + x.den * f ^ 2 * x.num, ?_⟩
    have h3 : (x : ℂ) * x.den = x.num := by exact_mod_cast Rat.mul_den_eq_num x
    push_cast
    linear_combination 2 * (Real.pi : ℂ) * I * (2 * n * f + x.den * f ^ 2) * h3
  rw [radialSeq, radialSeq, h1, h2]

/-- An odd function on `ℤ` of period `L` has zero sum over a period. -/
lemma sum_period_eq_zero {A : ℤ → ℂ} {L : ℕ} (hodd : ∀ n, A (-n) = -A n)
    (hper : ∀ n, A (n + L) = A n) : ∑ m ∈ range L, A (m + 1) = 0 := by
  have h1 : ∑ m ∈ range L, A (m + 1) = -∑ m ∈ range L, A m := by
    rw [← sum_range_reflect, ← sum_neg_distrib]
    refine sum_congr rfl fun m hm => ?_
    have hm' := mem_range.1 hm
    rw [← hodd, ← hper (-m)]
    congr 1
    omega
  have h2 : ∑ m ∈ range L, A (m + 1) = ∑ m ∈ range L, A m := by
    have h := sum_range_succ_sub_sum (fun m : ℕ => A m) (n := L)
    have h' := sum_range_succ' (fun m : ℕ => A m) L
    have h3 := hper 0
    rw [zero_add] at h3
    push_cast at h'
    simp only [h3] at h
    linear_combination h - h'
  have h3 : (2 : ℂ) * ∑ m ∈ range L, A (m + 1) = 0 := by linear_combination h1 + h2
  exact (mul_eq_zero.1 h3).resolve_left two_ne_zero

/-- The sector `|Re τ - x| ≤ M Im τ` at `x`. -/
def sectorNear (M x : ℝ) : Set ℂ := {τ | 0 < τ.im ∧ |τ.re - x| ≤ M * τ.im}

/-- **Lemma 11.3(1)** (Radial limit). Let `χ` be odd, let `x` be real and let `L ≥ 1` be a period of
`A(n) = χ(n) e^{2πi n² x}`; for `x = a/b` and `χ` of period `f` one may take `L = bf`, see
`radialSeq_period`. Then `P_χ(τ)` tends to `-(1/L) ∑_{r=1}^{L} r χ(r) e^{2πi r² x}` as `τ → x`
inside the sector `|Re τ - x| ≤ M Im τ`. -/
theorem halfLattice_radial {χ : ℤ → ℂ} (hodd : ∀ n, χ (-n) = -χ n) {x : ℝ} {L : ℕ} (hL : 0 < L)
    (hper : ∀ n, radialSeq χ x (n + L) = radialSeq χ x n) (M : ℝ) :
    Tendsto (halfLattice χ) (𝓝[sectorNear M x] x)
      (𝓝 (-(1 / (L : ℂ)) * ∑ r ∈ range L, ((r : ℂ) + 1) * (χ (r + 1) * qSq (r + 1) x))) := by
  have h1 := tendsto_gauss_periodic (a := fun n : ℕ => radialSeq χ x (n + 1)) hL
    (fun n => by rw [← hper ((n : ℤ) + 1)]; congr 1; push_cast; ring)
    (sum_period_eq_zero (fun n => by rw [radialSeq, radialSeq, hodd, qSq_neg, neg_mul]) hper)
    (M + 1)
  have h2 : Tendsto (fun τ : ℂ => -(2 * Real.pi * I) * (τ - x)) (𝓝[sectorNear M x] x)
      (𝓝[sectorAt (M + 1)] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun τ : ℂ => -(2 * Real.pi * I) * (τ - x) := by fun_prop
      have := (h.tendsto x).mono_left (nhdsWithin_le_nhds (s := sectorNear M x))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hre : (-(2 * Real.pi * I) * (τ - x)).re = 2 * Real.pi * τ.im := by simp
      refine ⟨by rw [hre]; have := hτ.1; positivity, ?_⟩
      rw [hre, norm_mul, norm_neg]
      have h3 : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
        simp [abs_of_pos Real.pi_pos]
      have h4 : ‖τ - x‖ ≤ (M + 1) * τ.im := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        rw [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero, abs_of_pos hτ.1]
        linarith [hτ.2]
      rw [h3]
      calc _ ≤ 2 * Real.pi * ((M + 1) * τ.im) := by gcongr
        _ = _ := by ring
  refine ((h1.comp h2).congr fun τ => ?_)
  refine tsum_congr fun n => ?_
  rw [radialSeq, mul_assoc, gaussS, qSq, qSq, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **Lemma 11.3(1)**, equation (22): the radial limit
`lim_{t ↓ 0} P_χ(x + it) = -(1/L) ∑_{r=1}^{L} r χ(r) e^{2πi r² x}`. -/
theorem halfLattice_radial_value {χ : ℤ → ℂ} (hodd : ∀ n, χ (-n) = -χ n) {x : ℝ} {L : ℕ}
    (hL : 0 < L) (hper : ∀ n, radialSeq χ x (n + L) = radialSeq χ x n) :
    Tendsto (fun t : ℝ => halfLattice χ (x + t * I)) (𝓝[>] 0)
      (𝓝 (-(1 / (L : ℂ)) * ∑ r ∈ range L, ((r : ℂ) + 1) * (χ (r + 1) * qSq (r + 1) x))) := by
  refine (halfLattice_radial hodd hL hper 0).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have h : Continuous fun t : ℝ => (x : ℂ) + t * I := by fun_prop
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    exact ⟨by simpa using ht', by simp⟩

/-- **Lemma 11.3(1)** for an odd Dirichlet character `χ` modulo `f ≥ 1` and `x ∈ ℚ` with denominator
`b`, with the period `L = bf`. -/
theorem dirichlet_radial {f : ℕ} (hf : 0 < f) (χ : DirichletCharacter ℂ f) (hodd : χ.Odd) (x : ℚ)
    (M : ℝ) :
    Tendsto (halfLattice fun n => χ n) (𝓝[sectorNear M x] ((x : ℝ) : ℂ))
      (𝓝 (-(1 / ((x.den * f : ℕ) : ℂ)) *
        ∑ r ∈ range (x.den * f), ((r : ℂ) + 1) * (χ ((r + 1 : ℤ) : ZMod f) *
          qSq (r + 1) (x : ℝ)))) := by
  refine halfLattice_radial (χ := fun n => χ n) (fun n => ?_) (Nat.mul_pos x.den_pos hf)
    (radialSeq_period (fun n => ?_) x) M
  · rw [Int.cast_neg, ← neg_one_mul, map_mul, hodd, neg_one_mul]
  · rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]

end CompletionMachine
