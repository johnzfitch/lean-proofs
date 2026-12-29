/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", equation (19): Entry 25 of Chapter
12 of Ramanujan's second notebook for `Re x > 0` and every complex `n`.

`Ramanujan.lean` proves the entry for `Re n = 0`. The other `n` are reached by continuation in `n`:
in a disc `|n| < R` the numbers `β_k = (2k+1)² - n²` are close to positive numbers from some index
on, so the fraction cut at that level converges uniformly. The relation
`4 𝒜/(Γ((x+n+1)/4) Γ((x-n+1)/4)) = ℬ/(Γ((x+n+3)/4) Γ((x-n+3)/4))` between the scaled limits `𝒜`,
`ℬ` of `A_N`, `B_N` is analytic in `n` (`Continuation.lean`), with `1/Γ` read as an entire function.
When `n` is an odd integer one `β_k` is zero and the fraction is finite; the relation still holds
there.

The paper says "for arbitrary complex `n`". When `(x+n+1)/4` or `(x-n+1)/4` is one of
`0, -1, -2, …`, the left side of (19) has a pole (`entry25_left_pole`) and the fraction has no
finite value: `B_N/A_N → 0` (`entry25_pole`). This occurs with `Re x > 0`: for `x = 2`, `n = 3`
every denominator from `B₂` on is `0` (`entry25_counterexample`). So (19) holds as an equation
between complex numbers for all other `n`, and at these `n` both sides are `∞`.
-/
import NAKFractions.Continuation
import NAKFractions.Ramanujan

namespace NAKFractions

open Finset Filter Topology Complex

/-- The partial denominators `x, 2x, 2x, …` of the fraction (19). -/
noncomputable def entryX (x : ℂ) (k : ℕ) : ℂ := if k = 0 then x else 2 * x

/-- The partial numerators `1² - n², 3² - n², 5² - n², …` of the fraction (19). -/
noncomputable def entryB (n : ℂ) (k : ℕ) : ℂ := (2 * k + 1) ^ 2 - n ^ 2

/-- The numerators of the convergents of (19): `4 A_{N+1}/B_{N+1}` is the fraction
`4/(x + (1²-n²)/(2x + ⋯))` cut after `(2N-1)² - n²`. -/
noncomputable def entryNum (x n : ℂ) (N : ℕ) : ℂ := 4 * num (entryX x) (entryB n) N

/-- The denominators of the convergents of (19). -/
noncomputable def entryDen (x n : ℂ) (N : ℕ) : ℂ := den (entryX x) (entryB n) N

/-- The truncation evaluated as written is the quotient of numerator and denominator, if no inner
denominator is zero. -/
theorem entryFrac_eq (x n : ℂ) (N : ℕ)
    (h : ∀ j < N, tail (entryX x) (entryB n) (j + 1) (N - 1 - j) ≠ 0) :
    entryFrac x n N = entryNum x n (N + 1) / entryDen x n (N + 1) := by
  rw [entryNum, entryDen, mul_div_assoc, ← approx_eq N h, approx, mul_one_div]
  rfl

lemma re_entryX {x : ℂ} (hx : 0 < x.re) (k : ℕ) : x.re ≤ (entryX x k).re := by
  by_cases h : k = 0
  · simp [entryX, h]
  · simp only [entryX, h, ite_false, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; linarith

/-! ### The coefficients in a disc -/

/-- In the disc `|n| < R` the coefficients from some level on are close to positive numbers. -/
lemma entryB_near {r R : ℝ} (hr : 0 < r) (hR : 0 < R) : ∃ K : ℕ, ∀ n : ℂ, ‖n‖ < R →
    (∀ i, 0 < ‖entryB n (K + 1 + i)‖) ∧ (NearPos r fun i => entryB n (K + 1 + i)) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (R + 8 * R ^ 2 / r)
  refine ⟨K, fun n hn => ?_⟩
  have key : ∀ i, ‖entryB n (K + 1 + i) -
      ((‖entryB n (K + 1 + i)‖ : ℝ) : ℂ)‖ ≤ 2 * R ^ 2 ∧
        (8 * R ^ 2 / r) ^ 2 < ‖entryB n (K + 1 + i)‖ := by
    intro i
    set s : ℝ := 2 * ((K + 1 + i : ℕ) : ℝ) + 1 with hs
    have h1 : ‖entryB n (K + 1 + i) - ((s ^ 2 : ℝ) : ℂ)‖ ≤ R ^ 2 := by
      have : entryB n (K + 1 + i) - ((s ^ 2 : ℝ) : ℂ) = -n ^ 2 := by
        rw [entryB, hs]; push_cast; ring
      rw [this, norm_neg, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hn.le 2
    have h2 : |‖entryB n (K + 1 + i)‖ - s ^ 2| ≤ R ^ 2 := by
      have := abs_norm_sub_norm_le (entryB n (K + 1 + i)) ((s ^ 2 : ℝ) : ℂ)
      rw [norm_real, Real.norm_of_nonneg (sq_nonneg s)] at this
      exact this.trans h1
    constructor
    · have h3 : entryB n (K + 1 + i) - ((‖entryB n (K + 1 + i)‖ : ℝ) : ℂ) =
          (entryB n (K + 1 + i) - ((s ^ 2 : ℝ) : ℂ)) -
            ((‖entryB n (K + 1 + i)‖ - s ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h3]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_real, Real.norm_eq_abs]
      linarith
    · have h4 : R + 8 * R ^ 2 / r < s := by
        have : (0 : ℝ) ≤ i := i.cast_nonneg
        have : (0 : ℝ) ≤ K := K.cast_nonneg
        rw [hs]; push_cast; linarith
      have h5 := (abs_le.1 h2).1
      have h6 : 0 < 8 * R ^ 2 / r := by positivity
      nlinarith
  refine ⟨fun i => lt_of_le_of_lt (by positivity) (key i).2, fun i => ?_⟩
  refine (key i).1.trans ?_
  have h1 : 8 * R ^ 2 / r ≤ √‖entryB n (K + 1 + i)‖ :=
    Real.le_sqrt_of_sq_le (key i).2.le
  calc 2 * R ^ 2 = r / 4 * (8 * R ^ 2 / r) := by field_simp; norm_num
    _ ≤ _ := by gcongr

/-! ### Odd integers -/

/-- `𝒜` and `ℬ` do not vanish together, for every complex `n`. When `n` is an odd integer, one
`β_j` is zero and the others from `j + 1` on are positive. -/
lemma entry_limits_ne {x n : ℂ} (hx : 0 < x.re) {K : ℕ} {θ : ℂ} (hθ : 0 ≤ θ.re) :
    limA (entryX x) (entryB n) K θ ≠ 0 ∨ limB (entryX x) (entryB n) K θ ≠ 0 := by
  by_cases hall : ∀ i < K, entryB n i ≠ 0
  · exact limA_or_limB hall θ
  push Not at hall
  obtain ⟨j, hjK, hj⟩ := hall
  have hn : n ^ 2 = (2 * j + 1) ^ 2 := by rw [entryB] at hj; linear_combination -hj
  -- the coefficients after level `j` are positive
  set b : ℕ → ℝ := fun i => (2 * ((j + 1 + i : ℕ) : ℝ) + 1) ^ 2 - (2 * j + 1) ^ 2 with hb
  have hb0 : ∀ i, 0 < b i := fun i => by
    simp only [hb]; push_cast
    nlinarith [i.cast_nonneg (α := ℝ), j.cast_nonneg (α := ℝ)]
  have hbe : (fun i => entryB n (j + 1 + i)) = fun i => (b i : ℂ) := by
    ext i; rw [entryB, hn, hb]; push_cast; ring
  have h1 : ∀ i < j, entryB n i ≠ 0 := by
    intro i hi h
    rw [entryB, hn] at h
    have h2 : (2 * (i : ℝ) + 1) ^ 2 - (2 * j + 1) ^ 2 = 0 := by exact_mod_cast h
    have h3 : (i : ℝ) < j := by exact_mod_cast hi
    nlinarith [i.cast_nonneg (α := ℝ)]
  set D := den (fun i => entryX x (j + 1 + i)) (fun i => entryB n (j + 1 + i)) with hD
  obtain ⟨L, rfl⟩ : ∃ L, K = j + 1 + L := ⟨K - (j + 1), by omega⟩
  -- `𝒜 = A_{j+1} τ`, `ℬ = B_{j+1} τ`
  set τ := D (L + 1) + entryB n (j + 1 + L) * D L * θ with hτ
  have eA : limA (entryX x) (entryB n) (j + 1 + L) θ = num (entryX x) (entryB n) (j + 1) * τ := by
    have e1 := num_add (entryX x) (entryB n) j L
    have e2 := num_add (entryX x) (entryB n) j (L + 1)
    rw [hj, zero_mul, zero_mul, add_zero] at e1 e2
    rw [limA, add_assoc, e1, e2]; ring
  have eB : limB (entryX x) (entryB n) (j + 1 + L) θ = den (entryX x) (entryB n) (j + 1) * τ := by
    have e1 := den_add (entryX x) (entryB n) j L
    have e2 := den_add (entryX x) (entryB n) j (L + 1)
    rw [hj, zero_mul, zero_mul, add_zero] at e1 e2
    rw [limB, add_assoc, e1, e2]; ring
  have hτ0 : τ ≠ 0 := by
    intro h
    have g1 := growth_ge (x := fun i => entryX x (j + 1 + i)) hb0 hx
      (fun i => re_entryX hx (j + 1 + i)) L
    rw [growth, ← hbe, ← hD] at g1
    have g2 : D (L + 1) = -(b L * (D L * θ)) := by
      have : entryB n (j + 1 + L) = b L := congr_fun hbe L
      rw [this] at hτ
      linear_combination h - hτ
    have g3 : (D (L + 1) * (starRingEnd ℂ) (D L)).re = -(b L * (‖D L‖ ^ 2 * θ.re)) := by
      have : D (L + 1) * (starRingEnd ℂ) (D L) =
          -((b L : ℝ) : ℂ) * ((D L * (starRingEnd ℂ) (D L)) * θ) := by rw [g2]; ring
      rw [this, mul_conj, normSq_eq_norm_sq, ← ofReal_neg, re_ofReal_mul, re_ofReal_mul]
      ring
    rw [g3] at g1
    have g4 : -(b L * (‖D L‖ ^ 2 * θ.re)) / bprod b L ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 (mul_nonneg (hb0 L).le (mul_nonneg (sq_nonneg _) hθ))) (bprod_pos hb0 L).le
    have g5 : 0 ≤ ∑ i ∈ range (L + 1), mass b (fun i => entryX x (j + 1 + i)) i :=
      sum_nonneg fun i _ => mass_nonneg hb0 i
    nlinarith
  rw [eA, eB]
  have h2 := limA_or_limB (x := entryX x) h1 0
  simp only [limA, limB, mul_zero, add_zero] at h2
  exact h2.imp (fun h => mul_ne_zero h hτ0) fun h => mul_ne_zero h hτ0

/-! ### Entry 25 -/

/-- `(Γ((x+n+1)/4) Γ((x-n+1)/4))⁻¹`, an entire function of `n`. -/
noncomputable def entryG0 (x n : ℂ) : ℂ := (Gamma ((x + n + 1) / 4))⁻¹ * (Gamma ((x - n + 1) / 4))⁻¹

/-- `(Γ((x+n+3)/4) Γ((x-n+3)/4))⁻¹`, an entire function of `n`. -/
noncomputable def entryG1 (x n : ℂ) : ℂ := (Gamma ((x + n + 3) / 4))⁻¹ * (Gamma ((x - n + 3) / 4))⁻¹

lemma differentiable_entryG (x c : ℂ) : Differentiable ℂ fun n =>
    (Gamma ((x + n + c) / 4))⁻¹ * (Gamma ((x - n + c) / 4))⁻¹ := by
  refine (differentiable_one_div_Gamma.comp ?_).mul (differentiable_one_div_Gamma.comp ?_) <;>
  fun_prop

/-- At the poles of the left side of (19), `1/Γ` in the other two arguments is not zero. -/
lemma entryG1_ne_zero {x n : ℂ} (hx : 0 < x.re)
    (h : ∃ m : ℕ, (x + n + 1) / 4 = -m ∨ (x - n + 1) / 4 = -m) : entryG1 x n ≠ 0 := by
  -- one of the arguments is `1/2 - m`, the other has positive real part
  have key : ∀ (y : ℂ) (m : ℕ), (x - y + 1) / 4 = -m →
      Gamma ((x + y + 3) / 4) ≠ 0 ∧ Gamma ((x - y + 3) / 4) ≠ 0 := by
    intro y m hy
    have e1 : (x - y + 3) / 4 = -m + 1 / 2 := by linear_combination hy
    have e2 : (x + y + 3) / 4 = x / 2 + m + 1 := by linear_combination -hy
    constructor
    · refine Gamma_ne_zero_of_re_pos ?_
      rw [e2]
      have : (x / 2 + m + 1 : ℂ).re = x.re / 2 + m + 1 := by simp
      rw [this]; positivity
    · rw [e1]
      refine Gamma_ne_zero fun k hk => ?_
      have h2 := congr_arg re hk
      have h3 : (-(m : ℝ)) + 1 / 2 = -k := by simpa using h2
      have h4 : (2 * k + 1 : ℤ) = 2 * m := by
        have : (2 * k + 1 : ℝ) = 2 * m := by linarith
        exact_mod_cast this
      omega
  obtain ⟨m, h | h⟩ := h
  · obtain ⟨g1, g2⟩ := key (-n) m (by rw [sub_neg_eq_add]; exact h)
    rw [sub_neg_eq_add] at g2
    exact mul_ne_zero (inv_ne_zero g2) (inv_ne_zero (by rwa [← sub_eq_add_neg] at g1))
  · obtain ⟨g1, g2⟩ := key n m h
    exact mul_ne_zero (inv_ne_zero g1) (inv_ne_zero g2)

lemma entryG0_eq_zero {x n : ℂ} (h : ∃ m : ℕ, (x + n + 1) / 4 = -m ∨ (x - n + 1) / 4 = -m) :
    entryG0 x n = 0 := by
  obtain ⟨m, h | h⟩ := h
  · rw [entryG0, h, Gamma_neg_nat_eq_zero]; simp
  · rw [entryG0, h, Gamma_neg_nat_eq_zero]; simp

/-- On the imaginary axis the relation is `entry25`. -/
lemma entry_relation_axis {x n : ℂ} (hx : 0 < x.re) (hn : n.re = 0) {K : ℕ} {θ : ℂ}
    (hP : ∀ M, den (fun i => entryX x (K + 1 + i)) (fun i => entryB n (K + 1 + i)) M ≠ 0)
    (hθ : Tendsto (cutQuot (entryX x) (entryB n) K) atTop (𝓝 θ)) :
    4 * entryG0 x n * limA (entryX x) (entryB n) K θ =
      entryG1 x n * limB (entryX x) (entryB n) K θ := by
  set b : ℕ → ℝ := fun k => (2 * (k : ℝ) + 1) ^ 2 + n.im ^ 2 with hb
  have hb0 : ∀ k, 0 < b k := fun k => by positivity
  have hbe : entryB n = fun k => (b k : ℂ) := by
    have : n = n.im * I := by apply Complex.ext <;> simp [hn]
    ext k
    rw [entryB, this, mul_pow, I_sq, hb]; push_cast; simp
  have e : ∀ N, entryFrac x n N = 4 * (num (entryX x) (entryB n) (N + 1) /
      den (entryX x) (entryB n) (N + 1)) := fun N => by
    rw [entryFrac_eq x n N fun j _ => ?_, entryNum, entryDen, mul_div_assoc]
    rw [hbe]
    exact tail_ne_zero hb0 hx (re_entryX hx) _ _
  have h1 := (entry25 hx hn).const_mul 4⁻¹
  have h2 := limA_eq (Eventually.of_forall hP) hθ (Eventually.of_forall fun N => by
    rw [hbe]; exact den_ne_zero hb0 hx (re_entryX hx) N)
    ((tendsto_add_atTop_iff_nat 1).1 (h1.congr fun N => by rw [e]; ring))
  have r0 : 0 < ((x - n + 1) / 4).re := by simp [hn]; linarith
  have r1 : 0 < ((x - n + 3) / 4).re := by simp [hn]; linarith
  have r2 : 0 < ((x + n + 1) / 4).re := by simp [hn]; linarith
  have r3 : 0 < ((x + n + 3) / 4).re := by simp [hn]; linarith
  have n0 := Gamma_ne_zero_of_re_pos r0
  have n1 := Gamma_ne_zero_of_re_pos r1
  have n2 := Gamma_ne_zero_of_re_pos r2
  have n3 := Gamma_ne_zero_of_re_pos r3
  rw [h2, entryG0, entryG1]
  field_simp

/-- The relation between the limits of the numerators and denominators, for all `n`. -/
lemma entry_relation {x : ℂ} (hx : 0 < x.re) (n : ℂ) : ∃ (K : ℕ) (θ : ℂ),
    (∀ M, den (fun i => entryX x (K + 1 + i)) (fun i => entryB n (K + 1 + i)) M ≠ 0) ∧
    Tendsto (cutQuot (entryX x) (entryB n) K) atTop (𝓝 θ) ∧ 0 ≤ θ.re ∧
    4 * entryG0 x n * limA (entryX x) (entryB n) K θ =
      entryG1 x n * limB (entryX x) (entryB n) K θ := by
  set R := ‖n‖ + 1 with hR
  have hR0 : 0 < R := by positivity
  obtain ⟨K, hK⟩ := entryB_near hx hR0
  set V : Set ℂ := Metric.ball 0 R with hV
  have hmem : ∀ {w : ℂ}, w ∈ V → ‖w‖ < R := fun hw => by simpa [hV] using hw
  have hre : ∀ i, x.re ≤ (entryX x (K + 1 + i)).re := fun i => re_entryX hx _
  have hP : ∀ M, ∀ w ∈ V,
      den (fun i => entryX x (K + 1 + i)) (fun i => entryB w (K + 1 + i)) M ≠ 0 :=
    fun M w hw => den_ne_zero_near (hK w (hmem hw)).1 (hK w (hmem hw)).2 hx hre M
  obtain ⟨θ, hθ⟩ := near_uniform (V := V) (X := fun i _ => entryX x (K + 1 + i))
    (B := fun i w => entryB w (K + 1 + i))
    (b := fun i => (2 * ((K + 1 + i : ℕ) : ℝ) + 1) ^ 2 + R ^ 2) hx (fun w _ => hre)
    (fun w hw => (hK w (hmem hw)).2) (fun w hw => (hK w (hmem hw)).1) (fun w hw i => by
      rw [entryB]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖(2 * ((K + 1 + i : ℕ) : ℂ) + 1)‖ = 2 * ((K + 1 + i : ℕ) : ℝ) + 1 := by
        rw [show (2 * ((K + 1 + i : ℕ) : ℂ) + 1) = ((2 * (K + 1 + i) + 1 : ℕ) : ℂ) by
          push_cast; rfl, norm_natCast]
        push_cast; ring
      rw [norm_pow, norm_pow, h1]
      gcongr
      exact (hmem hw).le)
    (fun h => entry_not_summable R ((summable_nat_add_iff (K + 1)).1 (h.congr fun i => by
      rw [show i + (K + 1) = K + 1 + i by ring])))
  have hre0 : ∀ w ∈ V, 0 ≤ (θ w).re := by
    intro w hw
    refine ge_of_tendsto ((continuous_re.tendsto _).comp (hθ.tendsto_at hw))
      (eventually_atTop.2 ⟨1, fun M hM => ?_⟩)
    have e := approx_eq (x := fun i => entryX x (K + 1 + i)) (β := fun i => entryB w (K + 1 + i))
      (M - 1) fun j _ => tail_ne_zero_near (hK w (hmem hw)).2 hx hre _ _
    rw [Nat.sub_add_cancel hM] at e
    have h2 := tail_re_near (hK w (hmem hw)).2 hx hre 0 (M - 1)
    simp only [Function.comp]
    rw [← e, approx, one_div, inv_re]
    exact div_nonneg (by linarith) (normSq_nonneg _)
  have key := continuation (X := fun k _ => entryX x k) (B := fun k w => entryB w k) (k := K)
    (g0 := fun w => 4 * entryG0 x w) (g1 := entryG1 x) Metric.isOpen_ball
    (convex_ball 0 R).isPreconnected (fun k => differentiableOn_const _)
    (fun k => by unfold entryB; fun_prop) hP hθ.tendstoLocallyUniformlyOn
    ((differentiable_entryG x 1).const_mul 4).differentiableOn
    (differentiable_entryG x 3).differentiableOn (Metric.mem_ball_self hR0) ?_
  · have hn : n ∈ V := by simp [hV, hR]
    exact ⟨K, θ n, fun M => hP M n hn, hθ.tendsto_at hn, hre0 n hn, key n hn⟩
  · -- on the imaginary axis this is `entry25`
    have t1 : Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun t : ℝ => (t : ℂ) * I := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ht
    refine t1.frequently (Eventually.frequently ?_)
    filter_upwards [t1.eventually (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hR0))] with t ht
    exact entry_relation_axis hx (by simp) (fun M => hP M _ ht) (hθ.tendsto_at ht)

/-- **Entry 25** of Chapter 12 of Ramanujan's second notebook, equation (19) of the paper, for
`Re x > 0` and every complex `n` for which the left side of (19) is defined, that is, neither
`(x+n+1)/4` nor `(x-n+1)/4` is one of `0, -1, -2, …`: the denominators of the convergents are not
zero from some index on, and the convergents tend to
`Γ((x+n+1)/4) Γ((x-n+1)/4)/(Γ((x+n+3)/4) Γ((x-n+3)/4))`. The paper states the entry for every
complex `n`, with both sides infinite at the excluded values; see `entry25_pole` and
`entry25_counterexample`. Where `(x+n+3)/4` or
`(x-n+3)/4` is one of `0, -1, -2, …`, the left side of (19) is `0`; Lean's conventions
`Γ(-m) = 0` and `1/0 = 0` give this value. -/
theorem entry25_general {x n : ℂ} (hx : 0 < x.re) (h1 : ∀ m : ℕ, (x + n + 1) / 4 ≠ -m)
    (h2 : ∀ m : ℕ, (x - n + 1) / 4 ≠ -m) :
    (∀ᶠ N in atTop, entryDen x n N ≠ 0) ∧
      Tendsto (fun N => entryNum x n N / entryDen x n N) atTop
        (𝓝 (Gamma ((x + n + 1) / 4) * Gamma ((x - n + 1) / 4) /
          (Gamma ((x + n + 3) / 4) * Gamma ((x - n + 3) / 4)))) := by
  obtain ⟨K, θ, hP, hθ, hre, hrel⟩ := entry_relation hx n
  have g1 := Gamma_ne_zero h1
  have g2 := Gamma_ne_zero h2
  have g0 : 4 * entryG0 x n ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (inv_ne_zero g1) (inv_ne_zero g2))
  obtain ⟨e1, e2⟩ := (tendsto_of_limits (Eventually.of_forall hP) hθ (entry_limits_ne hx hre)
    hrel).1 g0
  refine ⟨e1, ?_⟩
  have e3 := e2.const_mul 4
  have e4 : 4 * (entryG1 x n / (4 * entryG0 x n)) = Gamma ((x + n + 1) / 4) *
      Gamma ((x - n + 1) / 4) / (Gamma ((x + n + 3) / 4) * Gamma ((x - n + 3) / 4)) := by
    rw [entryG0, entryG1, ← mul_inv, ← mul_inv]
    field_simp
  rw [e4] at e3
  exact e3.congr fun N => (mul_div_assoc _ _ _).symm

/-- **Entry 25 at the poles.** If `Re x > 0` and `(x+n+1)/4` or `(x-n+1)/4` is one of
`0, -1, -2, …`, where the left side of (19) has a pole, the reciprocals of the convergents tend
to `0`: the fraction does not converge to a complex number. -/
theorem entry25_pole {x n : ℂ} (hx : 0 < x.re)
    (h : ∃ m : ℕ, (x + n + 1) / 4 = -m ∨ (x - n + 1) / 4 = -m) :
    (∀ᶠ N in atTop, entryNum x n N ≠ 0) ∧
      Tendsto (fun N => entryDen x n N / entryNum x n N) atTop (𝓝 0) := by
  obtain ⟨K, θ, hP, hθ, hre, hrel⟩ := entry_relation hx n
  have h0 : 4 * entryG0 x n = 0 := by rw [entryG0_eq_zero h, mul_zero]
  obtain ⟨e1, e2⟩ := (tendsto_of_limits (Eventually.of_forall hP) hθ (entry_limits_ne hx hre)
    hrel).2 h0 (entryG1_ne_zero hx h)
  refine ⟨e1.mono fun N hN => mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hN, ?_⟩
  have e3 := e2.const_mul 4⁻¹
  rw [mul_zero] at e3
  refine e3.congr fun N => ?_
  rw [entryDen, entryNum, mul_comm (4 : ℂ), ← div_div, div_eq_mul_inv _ (4 : ℂ), mul_comm]

/-- The left side of (19), as a function of `n`, has a pole at the values of `n` that
`entry25_general` excludes: its absolute value tends to `∞` there. So with `∞` allowed as a value
on both sides, `entry25_general` and `entry25_pole` give Entry 25 for `Re x > 0` and every complex
`n`. -/
theorem entry25_left_pole {x n : ℂ} (hx : 0 < x.re)
    (h : ∃ m : ℕ, (x + n + 1) / 4 = -m ∨ (x - n + 1) / 4 = -m) :
    Tendsto (fun w : ℂ => ‖Gamma ((x + w + 1) / 4) * Gamma ((x - w + 1) / 4) /
      (Gamma ((x + w + 3) / 4) * Gamma ((x - w + 3) / 4))‖) (𝓝[≠] n) atTop := by
  have d0 : Differentiable ℂ (entryG0 x) := differentiable_entryG x 1
  have c1 : Continuous (entryG1 x) := (differentiable_entryG x 3).continuous
  have z0 := entryG0_eq_zero h
  have z1 := norm_pos_iff.2 (entryG1_ne_zero hx h)
  -- `entryG0 x` is entire and not zero at `0`, so its zeros are isolated
  have hne : ∀ᶠ w in 𝓝[≠] n, entryG0 x w ≠ 0 := by
    have an : AnalyticOnNhd ℂ (entryG0 x) Set.univ := fun w _ => d0.analyticAt w
    refine (an n trivial).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0 => ?_
    have h1 := an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial h0
      (Set.mem_univ 0)
    have h2 : Gamma ((x + 1) / 4) ≠ 0 := Gamma_ne_zero_of_re_pos (by
      have : ((x + 1) / 4).re = (x.re + 1) / 4 := by simp
      rw [this]; positivity)
    refine mul_ne_zero (inv_ne_zero h2) (inv_ne_zero h2) ?_
    simpa [entryG0] using h1
  have h1 : Tendsto (fun w => ‖entryG0 x w‖) (𝓝[≠] n) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hne.mono fun w hw => norm_pos_iff.2 hw⟩
    have := (d0.continuous.norm.tendsto n).mono_left (nhdsWithin_le_nhds (s := {n}ᶜ))
    rwa [z0, norm_zero] at this
  have h2 := ((c1.norm.tendsto n).mono_left (nhdsWithin_le_nhds (s := {n}ᶜ))).pos_mul_atTop z1
    (tendsto_inv_nhdsGT_zero.comp h1)
  refine h2.congr fun w => ?_
  simp only [Function.comp]
  rw [← norm_inv, ← norm_mul, entryG0, entryG1, mul_inv (Gamma _)⁻¹, inv_inv, inv_inv,
    ← mul_inv, mul_comm, ← div_eq_mul_inv]

/-- **The case `x = 2`, `n = 3` of Entry 25**, which the words "arbitrary complex `n`" include. The
fraction is `4/(2 + (1²-3²)/(4 + 0/(4 + ⋯)))`: every denominator from `B₂` on is `0`, no numerator
from `A₁` on is `0`, so the convergents have no finite value. The left side of (19) has a
pole there: its absolute value tends to `∞` for `n → 3`. -/
theorem entry25_counterexample :
    (∀ N, entryDen 2 3 (N + 2) = 0) ∧ (∀ N, entryNum 2 3 (N + 1) ≠ 0) ∧
      Tendsto (fun n : ℂ => ‖Gamma ((2 + n + 1) / 4) * Gamma ((2 - n + 1) / 4) /
        (Gamma ((2 + n + 3) / 4) * Gamma ((2 - n + 3) / 4))‖) (𝓝[≠] 3) atTop := by
  refine ⟨fun N => ?_, fun N => ?_, entry25_left_pole (by norm_num) ⟨0, Or.inr (by norm_num)⟩⟩
  · have h : ∀ N, den (entryX 2) (entryB 3) (N + 2) = 0 := by
      intro N
      induction N using Nat.twoStepInduction with
      | zero => rw [den_add_two]; simp [entryX, entryB]; norm_num
      | one => rw [den_add_two, den_add_two]; simp [entryX, entryB]; norm_num
      | more N h1 h2 =>
        rw [den_add_two, h1, show N + 2 + 1 = N + 1 + 2 by ring, h2, mul_zero, mul_zero, add_zero]
    exact h N
  · have h : ∀ N, ∃ p : ℝ, 0 < p ∧ num (entryX 2) (entryB 3) (N + 1) = p := by
      intro N
      induction N using Nat.twoStepInduction with
      | zero => exact ⟨1, one_pos, by simp⟩
      | one =>
        refine ⟨4, by norm_num, ?_⟩
        rw [num_add_two]; simp [entryX]; norm_num
      | more N h1 h2 =>
        obtain ⟨p, hp, e1⟩ := h1
        obtain ⟨q, hq, e2⟩ := h2
        refine ⟨4 * q + ((2 * ((N + 1 : ℕ) : ℝ) + 1) ^ 2 - 9) * p, ?_, ?_⟩
        · have : 0 ≤ ((2 * ((N + 1 : ℕ) : ℝ) + 1) ^ 2 - 9) := by
            push_cast; nlinarith [N.cast_nonneg (α := ℝ)]
          positivity
        · rw [show N + 2 + 1 = N + 1 + 2 by ring, num_add_two, show N + 1 + 1 = N + 1 + 1 by rfl,
            e2, e1, entryX, entryB]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
          push_cast
          ring
    obtain ⟨p, hp, e⟩ := h N
    rw [entryNum, e]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne')

end NAKFractions
