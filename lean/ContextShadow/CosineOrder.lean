/-
"Every Context Casts a Shadow", Appendix C.2: the strict ordering of Theorem 5.9(b) does not pass to
the Neumann cosines.

For short intervals the fidelity of `χ_2` is smaller than that of `χ_3`, for every `k > 0` and every
`λ > 0`. The proof is that of the paper: `K(u) = 2^{-k} (1 - (k/8) u² + O(u⁴))`, both cosines are
orthogonal to the constants, and the quadratic term contributes `2^{-k} (k/4) ⟨t - a, χ_n⟩²`, which
is zero for `n = 2` and of the order `L⁴` for `n = 3`, before the normalization by `‖χ_n‖² = L/2`.
-/
import ContextShadow.ModeFidelity

namespace ContextShadow

open MeasureTheory Set Function EichlerKernel intervalIntegral

variable {k L lam : ℝ}

/-- The form `⟨T_PT χ, χ⟩` and the norm `‖T_PT χ‖²` on a short interval, for a function with
`|χ| ≤ 1` and mean zero. -/
theorem short_interval (hk : 0 ≤ k) (hL : 0 < L) (hL1 : L ≤ 1) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (h1 : ∀ t, |χ t| ≤ 1) (h0 : ∫ t in 0..L, χ t = 0) :
    |(∫ t in 0..L, ∫ s in 0..L, ptFun k (t - s) * χ t * χ s) -
        2 ^ (-k) * (k / 4) * (∫ t in 0..L, t * χ t) ^ 2| ≤ (k + k ^ 2) * L ^ 6 ∧
      ∫ t in 0..L, (∫ s in 0..L, ptFun k (t - s) * χ s) ^ 2 ≤ (2 * k + k ^ 2) ^ 2 * L ^ 7 := by
  have hK := continuous_ptFun k
  have hc : (0 : ℝ) < 2 ^ (-k) := by positivity
  have hc1 : (2 : ℝ) ^ (-k) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  set c : ℝ := 2 ^ (-k)
  set m := ∫ t in 0..L, t * χ t
  set m₂ := ∫ t in 0..L, t ^ 2 * χ t
  set R : ℝ → ℝ := fun u => ptFun k u - c * (1 - k / 8 * u ^ 2) with hR
  have hRc : Continuous R := by simp only [hR]; fun_prop
  have hts : ∀ t ∈ uIoc 0 L, ∀ s ∈ uIoc 0 L, |t - s| ≤ L := fun t ht s hs => by
    rw [uIoc_of_le hL.le] at ht hs
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
  have hRb : ∀ t ∈ uIoc 0 L, ∀ s ∈ uIoc 0 L, |R (t - s)| ≤ (k + k ^ 2) * L ^ 4 :=
    fun t ht s hs => by
      have e1 := hts t ht s hs
      refine (ptFun_expansion hk (e1.trans hL1)).trans ?_
      have e2 : (t - s) ^ 4 ≤ L ^ 4 := by
        rw [← (by decide : Even 4).pow_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e1 4
      gcongr
  have hi : ∀ g : ℝ → ℝ, Continuous g → IntervalIntegrable g volume 0 L := fun g hg =>
    hg.intervalIntegrable _ _
  constructor
  · -- the polynomial part
    have e1 : ∀ t, ∫ s in 0..L, c * (1 - k / 8 * (t - s) ^ 2) * χ t * χ s =
        c * χ t * (k / 4 * t * m - k / 8 * m₂) := fun t => by
      have e2 : ∀ s, c * (1 - k / 8 * (t - s) ^ 2) * χ t * χ s =
          c * χ t * (1 - k / 8 * t ^ 2) * χ s + (c * χ t * (k / 4 * t) * (s * χ s) -
            c * χ t * (k / 8) * (s ^ 2 * χ s)) := fun s => by ring
      rw [integral_congr fun s _ => e2 s, integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
        integral_sub (hi _ (by fun_prop)) (hi _ (by fun_prop)), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h0]
      ring
    have e3 : ∀ t, ∫ s in 0..L, ptFun k (t - s) * χ t * χ s =
        c * χ t * (k / 4 * t * m - k / 8 * m₂) + ∫ s in 0..L, R (t - s) * χ t * χ s := fun t => by
      rw [← e1, ← integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop))]
      refine integral_congr fun s _ => ?_
      simp only [hR]; ring
    have hRR : Continuous fun t => ∫ s in 0..L, R (t - s) * χ t * χ s :=
      continuous_parametric_intervalIntegral_of_continuous (by fun_prop) continuous_const
    have e4 : ∫ t in 0..L, c * χ t * (k / 4 * t * m - k / 8 * m₂) = c * (k / 4) * m ^ 2 := by
      have e5 : ∀ t, c * χ t * (k / 4 * t * m - k / 8 * m₂) =
          c * (k / 4) * m * (t * χ t) - c * (k / 8) * m₂ * χ t := fun t => by ring
      rw [integral_congr fun t _ => e5 t, integral_sub (hi _ (by fun_prop)) (hi _ (by fun_prop)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h0]
      ring
    rw [integral_congr fun t _ => e3 t, integral_add (hi _ (by fun_prop)) (hi _ hRR), e4,
      add_sub_cancel_left]
    have e6 := norm_integral_le_of_norm_le_const (a := 0) (b := L)
      (f := fun t => ∫ s in 0..L, R (t - s) * χ t * χ s) (C := (k + k ^ 2) * L ^ 4 * L)
      fun t ht => by
        have e7 := norm_integral_le_of_norm_le_const (a := 0) (b := L)
          (f := fun s => R (t - s) * χ t * χ s) (C := (k + k ^ 2) * L ^ 4) fun s hs => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            calc |R (t - s)| * |χ t| * |χ s| ≤ (k + k ^ 2) * L ^ 4 * 1 * 1 := by
                  gcongr
                  exacts [hRb t ht s hs, h1 t, h1 s]
              _ = _ := by ring
        rwa [sub_zero, abs_of_pos hL] at e7
    rw [sub_zero, abs_of_pos hL, Real.norm_eq_abs] at e6
    exact e6.trans (le_of_eq (by ring))
  · have e1 : ∀ t ∈ uIoc 0 L, |∫ s in 0..L, ptFun k (t - s) * χ s| ≤ (2 * k + k ^ 2) * L ^ 3 := by
      intro t ht
      have e2 : ∫ s in 0..L, ptFun k (t - s) * χ s =
          ∫ s in 0..L, (R (t - s) - c * (k / 8) * (t - s) ^ 2) * χ s := by
        have e3 : ∀ s, ptFun k (t - s) * χ s =
            (R (t - s) - c * (k / 8) * (t - s) ^ 2) * χ s + c * χ s := fun s => by
          simp only [hR]; ring
        rw [integral_congr fun s _ => e3 s, integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
          intervalIntegral.integral_const_mul, h0, mul_zero, add_zero]
      have e4 := norm_integral_le_of_norm_le_const (a := 0) (b := L)
        (f := fun s => (R (t - s) - c * (k / 8) * (t - s) ^ 2) * χ s)
        (C := (2 * k + k ^ 2) * L ^ 2) fun s hs => by
          have f1 := hRb t ht s hs
          have f2 : (t - s) ^ 2 ≤ L ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hts t ht s hs) 2
          have f3 : |c * (k / 8) * (t - s) ^ 2| ≤ k * L ^ 2 := by
            rw [abs_of_nonneg (by positivity)]
            calc c * (k / 8) * (t - s) ^ 2 ≤ 1 * k * L ^ 2 := by gcongr; linarith
              _ = _ := by ring
          have f4 : (k + k ^ 2) * L ^ 4 ≤ (k + k ^ 2) * L ^ 2 := by
            have : L ^ 4 ≤ L ^ 2 := pow_le_pow_of_le_one hL.le hL1 (by norm_num)
            gcongr
          rw [Real.norm_eq_abs, abs_mul]
          calc |R (t - s) - c * (k / 8) * (t - s) ^ 2| * |χ s| ≤
              ((k + k ^ 2) * L ^ 4 + k * L ^ 2) * 1 := by
                gcongr
                · exact (abs_sub _ _).trans (add_le_add f1 f3)
                · exact h1 s
            _ ≤ _ := by linarith
      rw [e2, ← Real.norm_eq_abs]
      rw [sub_zero, abs_of_pos hL] at e4
      exact e4.trans (le_of_eq (by ring))
    have e5 := norm_integral_le_of_norm_le_const (a := 0) (b := L)
      (f := fun t => (∫ s in 0..L, ptFun k (t - s) * χ s) ^ 2)
      (C := ((2 * k + k ^ 2) * L ^ 3) ^ 2) fun t ht => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (e1 t ht) 2
    rw [sub_zero, abs_of_pos hL] at e5
    exact (Real.le_norm_self _).trans (e5.trans (le_of_eq (by ring)))

/-- The Neumann cosine `χ_n(t) = cos(nπ(t-a)/L)` on `[a, a+L]`. -/
noncomputable def cosMode (a L : ℝ) (n : ℕ) (t : ℝ) : ℝ := Real.cos (n * Real.pi * (t - a) / L)

lemma continuous_cosMode (a L : ℝ) (n : ℕ) : Continuous (cosMode a L n) := by
  unfold cosMode; fun_prop

lemma cosMode_shift (a L : ℝ) (n : ℕ) (t : ℝ) :
    cosMode a L n (t + a) = Real.cos (n * Real.pi / L * t) := by
  rw [cosMode, add_sub_cancel_right]; congr 1; ring

/-- `∫ χ_n = 0`, `∫ χ_n² = L/2` and `∫ t χ_n = (L/(nπ))² (cos(nπ) - 1)` on `[0, L]`, `n ≥ 1`. -/
lemma cosMode_integrals (hL : 0 < L) {n : ℕ} (hn : n ≠ 0) :
    (∫ t in 0..L, Real.cos (n * Real.pi / L * t)) = 0 ∧
      (∫ t in 0..L, Real.cos (n * Real.pi / L * t) ^ 2) = L / 2 ∧
      (∫ t in 0..L, t * Real.cos (n * Real.pi / L * t)) =
        (L / (n * Real.pi)) ^ 2 * (Real.cos (n * Real.pi) - 1) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hπ := Real.pi_pos.ne'
  set ω := n * Real.pi / L with hω
  have hω0 : ω ≠ 0 := by positivity
  have hωL : ω * L = n * Real.pi := by rw [hω]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · have := integral_cos_mul (c := ω) (d := 0) (x := 0) (y := L) hω0
    simpa [hωL, Real.sin_nat_mul_pi] using this
  · have := integral_cos_cos hL hn 0
    simp only [sub_zero, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, mul_one] at this
    rw [← this]
    refine integral_congr fun t _ => ?_
    simp only [hω]
    rw [show n * Real.pi / L * t = n * Real.pi * t / L by ring, sq]
  · have h1 : ∀ t ∈ uIcc 0 L, HasDerivAt (fun t => t * Real.sin (ω * t) / ω +
        Real.cos (ω * t) / ω ^ 2) (t * Real.cos (ω * t)) t := fun t _ => by
      have e1 : HasDerivAt (fun t => ω * t) ω t := by simpa using (hasDerivAt_id t).const_mul ω
      have e2 := (((hasDerivAt_id t).mul e1.sin).div_const ω).add (e1.cos.div_const (ω ^ 2))
      refine e2.congr_deriv ?_
      simp only [id]
      field_simp
      ring
    rw [integral_eq_sub_of_hasDerivAt h1 ((by fun_prop : Continuous fun t : ℝ =>
      t * Real.cos (ω * t)).intervalIntegrable _ _), hωL, Real.sin_nat_mul_pi]
    rw [mul_zero, mul_zero, Real.cos_zero, zero_mul, zero_div, zero_add, zero_add, hω]
    field_simp

/-- **Appendix C.2, the order of the cosines on short intervals.** For every `k > 0` and `λ > 0`
there is an `L₀ > 0` such that for `L < L₀` the fidelity of `χ_2` is smaller than the fidelity of
`χ_3`, on every interval `[a, a+L]`. So the strict ordering of Theorem 5.9(b) does not pass to the
cosines. -/
theorem cosine_order_reversed (hk : 0 < k) (hl : 0 < lam) :
    ∃ L₀ > 0, ∀ (a L : ℝ) (hL : 0 < L), L < L₀ →
      fidFun k a (a + L) lam (memLp_lebI (lt_add_of_pos_right a hL) (continuous_cosMode a L 2)) <
        fidFun k a (a + L) lam (memLp_lebI (lt_add_of_pos_right a hL)
          (continuous_cosMode a L 3)) := by
  set c : ℝ := 2 ^ (-k) with hc
  have hc0 : 0 < c := by positivity
  set C := k + k ^ 2 with hC
  set C₂ := (2 * k + k ^ 2) ^ 2 with hC₂
  have hC0 : 0 < C := by positivity
  have hC20 : 0 < C₂ := by positivity
  set D := 2 * c * k / (81 * Real.pi ^ 4) with hD
  have hD0 : 0 < D := by have := Real.pi_pos; positivity
  set E := 4 * C + 2 * C₂ / lam with hE
  have hE0 : 0 < E := by positivity
  refine ⟨min 1 (D / E), by positivity, fun a L hL hL0 => ?_⟩
  have hL1 : L < 1 := hL0.trans_le (min_le_left _ _)
  have hLD : E * L < D := by
    have := hL0.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ hE0, mul_comm] at this
  have hcos : ∀ (n : ℕ) (t : ℝ), |Real.cos (n * Real.pi / L * t)| ≤ 1 := fun n t =>
    Real.abs_cos_le_one _
  obtain ⟨z2, n2, m2⟩ := cosMode_integrals hL two_ne_zero
  obtain ⟨z3, n3, m3⟩ := cosMode_integrals hL three_ne_zero
  have s2 := (short_interval hk.le hL hL1.le (by fun_prop) (hcos 2) z2).1
  obtain ⟨s3, q3⟩ := short_interval hk.le hL hL1.le (by fun_prop) (hcos 3) z3
  have hN : 0 < L / 2 := by positivity
  have b2 := fidFun_bounds hk hl hL a (continuous_cosMode a L 2) (by
    simp only [cosMode_shift]; rw [n2]; exact hN)
  have b3 := fidFun_bounds hk hl hL a (continuous_cosMode a L 3) (by
    simp only [cosMode_shift]; rw [n3]; exact hN)
  simp only [cosMode_shift] at b2 b3
  rw [n2] at b2
  rw [n3] at b3
  have hm2 : ∫ t in 0..L, t * Real.cos ((2 : ℕ) * Real.pi / L * t) = 0 := by
    rw [m2]; push_cast; rw [Real.cos_two_pi]; ring
  have hm3 : ∫ t in 0..L, t * Real.cos ((3 : ℕ) * Real.pi / L * t) =
      -(2 * L ^ 2 / (9 * Real.pi ^ 2)) := by
    have e1 : Real.cos ((3 : ℕ) * Real.pi) = -1 := by
      push_cast
      rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
    rw [m3, e1]; push_cast; field_simp; norm_num
  rw [hm2] at s2
  rw [hm3] at s3
  set J2 := ∫ t in 0..L, ∫ s in 0..L, ptFun k (t - s) * Real.cos ((2 : ℕ) * Real.pi / L * t) *
    Real.cos ((2 : ℕ) * Real.pi / L * s)
  set J3 := ∫ t in 0..L, ∫ s in 0..L, ptFun k (t - s) * Real.cos ((3 : ℕ) * Real.pi / L * t) *
    Real.cos ((3 : ℕ) * Real.pi / L * s)
  set Q3 := ∫ t in 0..L, (∫ s in 0..L, ptFun k (t - s) *
    Real.cos ((3 : ℕ) * Real.pi / L * s)) ^ 2
  refine b2.1.trans_lt (lt_of_lt_of_le ?_ b3.2.1)
  have j2 : J2 ≤ C * L ^ 6 := by
    have := (abs_le.1 s2).2
    linarith
  have j3 : D / 2 * L ^ 4 - C * L ^ 6 ≤ J3 := by
    have := (abs_le.1 s3).1
    have e1 : c * (k / 4) * (-(2 * L ^ 2 / (9 * Real.pi ^ 2))) ^ 2 = D / 2 * L ^ 4 := by
      rw [hD]; field_simp; ring
    rw [e1] at this
    linarith
  have hL56 : L ^ 7 ≤ L ^ 6 := pow_le_pow_of_le_one hL.le hL1.le (by norm_num)
  have q3' : Q3 ≤ C₂ * L ^ 6 := q3.trans (by gcongr)
  have key : J2 * lam + Q3 < J3 * lam := by
    have e1 : 0 < lam / 2 * L ^ 4 * (D - E * L ^ 2) := by
      have : E * L ^ 2 ≤ E * L := by
        have : L ^ 2 ≤ L := by nlinarith
        gcongr
      exact mul_pos (by positivity) (by linarith)
    have e2 : lam / 2 * L ^ 4 * (D - E * L ^ 2) =
        (D / 2 * L ^ 4 - C * L ^ 6) * lam - C * L ^ 6 * lam - C₂ * L ^ 6 := by
      rw [hE]; field_simp; ring
    have e3 := mul_le_mul_of_nonneg_right j2 hl.le
    have e4 := mul_le_mul_of_nonneg_right j3 hl.le
    linarith
  have e1 : J2 / (L / 2) / lam = J2 * lam * (2 / (L * lam ^ 2)) := by field_simp
  have e2 : J3 / (L / 2) / lam - Q3 / (L / 2) / lam ^ 2 =
      (J3 * lam - Q3) * (2 / (L * lam ^ 2)) := by field_simp
  rw [e1, e2]
  exact mul_lt_mul_of_pos_right (by linarith) (by positivity)

end ContextShadow
