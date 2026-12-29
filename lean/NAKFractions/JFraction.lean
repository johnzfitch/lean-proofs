/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", Section 4: the Jacobi fraction with
`d_n = z + a + b + 2n + 1` and `γ_n = (a+n+1)(b+n+1)`.

Definitions of the numerators and denominators `A_n`, `B_n`, of projective convergence
(`A_n/c_n → V(a+1,b+1,z)` and `B_n/c_n → z V(a,b,z)` for suitable scalars `c_n ≠ 0`), and of the
parameters that are allowed. `Proj.of_shift` says that it is enough to prove convergence for the
fraction that starts `K` levels later. The convergence itself is in `JConvergence.lean`.
-/
import NAKFractions.Approx
import NAKFractions.Tricomi

namespace NAKFractions

open Finset Filter Topology Complex

/-- The partial denominators `z + a + b + 2n + 1`. -/
noncomputable def jd (a b z : ℂ) (n : ℕ) : ℂ := z + a + b + 2 * n + 1

/-- The partial numerators `-γ_n = -(a+n+1)(b+n+1)`. -/
noncomputable def jg (a b : ℂ) (n : ℕ) : ℂ := -((a + n + 1) * (b + n + 1))

/-- The numerators of `1/(d₀ - γ₀/(d₁ - γ₁/(d₂ - ⋯)))`. -/
noncomputable def jA (a b z : ℂ) (n : ℕ) : ℂ := num (jd a b z) (jg a b) n

/-- The denominators of `1/(d₀ - γ₀/(d₁ - γ₁/(d₂ - ⋯)))`. -/
noncomputable def jB (a b z : ℂ) (n : ℕ) : ℂ := den (jd a b z) (jg a b) n

lemma jd_succ (a b z : ℂ) (n : ℕ) : jd a b z (n + 1) = jd (a + 1) (b + 1) z n := by
  rw [jd, jd]; push_cast; ring

lemma jg_succ (a b : ℂ) (n : ℕ) : jg a b (n + 1) = jg (a + 1) (b + 1) n := by
  rw [jg, jg]; push_cast; ring

lemma jA_succ (a b z : ℂ) (n : ℕ) : jA a b z (n + 1) = jB (a + 1) (b + 1) z n := by
  rw [jA, jB, num_shift]
  simp only [jd_succ, jg_succ]

lemma jB_succ (a b z : ℂ) (n : ℕ) : jB a b z (n + 1) =
    (z + a + b + 1) * jB (a + 1) (b + 1) z n -
      (a + 1) * (b + 1) * jA (a + 1) (b + 1) z n := by
  have h : jB a b z (n + 1) = jd a b z 0 * jB (a + 1) (b + 1) z n +
      jg a b 0 * jA (a + 1) (b + 1) z n := by
    rw [jA, jB, jB, den_shift]
    simp only [jd_succ, jg_succ]
  rw [h, jd, jg]
  push_cast
  ring

/-- Projective convergence of `(A_n : B_n)` to `(V(a+1,b+1,z) : z V(a,b,z))`. -/
def Proj (a b z : ℂ) : Prop :=
  ∃ c : ℕ → ℂ, (∀ᶠ n in atTop, c n ≠ 0) ∧
    Tendsto (fun n => jA a b z n / c n) atTop (𝓝 (kerV (a + 1) (b + 1) z)) ∧
      Tendsto (fun n => jB a b z n / c n) atTop (𝓝 (z * kerV a b z))

/-! ### Adding a level -/

lemma Proj.step {a b z : ℂ} (ha : -1 < a.re) (hz : z ∈ slitPlane) (h : Proj (a + 1) (b + 1) z) :
    Proj a b z := by
  obtain ⟨c, h1, h2, h3⟩ := h
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  refine ⟨fun n => z * c (n - 1), ?_, ?_, ?_⟩
  · have h4 := (tendsto_sub_atTop_nat 1).eventually h1
    filter_upwards [h4] with n hn using mul_ne_zero hz0 hn
  · rw [← tendsto_add_atTop_iff_nat 1]
    have h4 := h3.div_const z
    rw [mul_div_cancel_left₀ _ hz0] at h4
    refine h4.congr fun n => ?_
    simp only [Nat.add_sub_cancel]
    rw [jA_succ, div_div, mul_comm]
  · rw [← tendsto_add_atTop_iff_nat 1]
    have h4 := ((h3.const_mul (z + a + b + 1)).sub (h2.const_mul ((a + 1) * (b + 1)))).div_const z
    have h5 := kerV_three_term ha b hz
    rw [show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring] at h4
    have h6 : ((z + a + b + 1) * (z * kerV (a + 1) (b + 1) z) -
        (a + 1) * (b + 1) * kerV (a + 2) (b + 2) z) / z = z * kerV a b z := by
      rw [div_eq_iff hz0]
      linear_combination -h5
    rw [h6] at h4
    refine h4.congr fun n => ?_
    simp only [Nat.add_sub_cancel]
    rw [jB_succ, sub_div, sub_div]
    congr 1 <;> · rw [← mul_div_assoc, div_div, mul_comm z (c n)]

lemma Proj.of_shift {a b z : ℂ} (ha : -1 < a.re) (hz : z ∈ slitPlane) (K : ℕ)
    (h : Proj (a + K) (b + K) z) : Proj a b z := by
  induction K with
  | zero => simpa using h
  | succ K ih =>
    refine ih (Proj.step ?_ hz ?_)
    · rw [add_re, natCast_re]; linarith [K.cast_nonneg (α := ℝ)]
    · push_cast at h
      rwa [← add_assoc, ← add_assoc] at h

/-- Two consecutive functions `V(a+n,b+n,z)` cannot both vanish if the first two do not. -/
lemma pair_ne {a b z : ℂ} (ha : -1 < a.re) (hz : z ∈ slitPlane)
    (h : kerV a b z ≠ 0 ∨ kerV (a + 1) (b + 1) z ≠ 0) (K : ℕ) :
    kerV (a + K) (b + K) z ≠ 0 ∨ kerV (a + K + 1) (b + K + 1) z ≠ 0 := by
  induction K with
  | zero => simpa using h
  | succ K ih =>
    by_contra h1
    push Not at h1
    obtain ⟨h2, h3⟩ := h1
    push_cast at h2 h3
    rw [← add_assoc, ← add_assoc] at h2 h3
    have ha' : -1 < (a + K).re := by
      rw [add_re, natCast_re]; linarith [K.cast_nonneg (α := ℝ)]
    have h4 := kerV_three_term ha' (b + K) hz
    rw [show a + K + 2 = a + K + 1 + 1 by ring, show b + K + 2 = b + K + 1 + 1 by ring, h2, h3,
      mul_zero, mul_zero, sub_zero] at h4
    have h5 := (mul_eq_zero.1 h4).resolve_left (pow_ne_zero 2 (slitPlane_ne_zero hz))
    rcases ih with h6 | h6
    · exact h6 h5
    · exact h6 h2

/-! ### The parameters -/

/-- The parameters for which convergence is proved: `Re a > -1`, `a + b` real, `b + n ≠ 0` for
`n ≥ 1`, and `∏ |b+i| ≤ C n ∏ |a+i|`. The theorem uses `b = conj a` and `b = conj a + 1`. -/
structure Adm (a b : ℂ) : Prop where
  re : -1 < a.re
  im : (a + b).im = 0
  ne : ∀ n : ℕ, b + n + 1 ≠ 0
  growth : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    ∏ i ∈ range n, ‖b + i + 1‖ ≤ C * (n + 1) * ∏ i ∈ range n, ‖a + i + 1‖

lemma add_ne {a : ℂ} (ha : -1 < a.re) (n : ℕ) : a + n + 1 ≠ 0 := fun h => by
  have := congr_arg re h
  rw [add_re, add_re, natCast_re, one_re, zero_re] at this
  linarith [n.cast_nonneg (α := ℝ)]

lemma Adm.succ {a b : ℂ} (h : Adm a b) : Adm (a + 1) (b + 1) := by
  refine ⟨?_, ?_, fun n => ?_, ?_⟩
  · rw [add_re, one_re]; linarith [h.re]
  · have := h.im
    simp only [add_im, one_im] at this ⊢
    linarith
  · have := h.ne (n + 1)
    push_cast at this
    rwa [show b + 1 + n + 1 = b + (n + 1) + 1 by ring]
  · obtain ⟨C, hC, h1⟩ := h.growth
    have h2 : 0 < ‖b + 1‖ := norm_pos_iff.2 (by simpa using h.ne 0)
    have h3 : 0 < ‖a + 1‖ := norm_pos_iff.2 (by simpa using add_ne h.re 0)
    refine ⟨2 * C * ‖a + 1‖ / ‖b + 1‖, by positivity, fun n => ?_⟩
    have h4 := h1 (n + 1)
    have e : ∀ w : ℂ, ∏ i ∈ range (n + 1), ‖w + i + 1‖ =
        ‖w + 1‖ * ∏ i ∈ range n, ‖w + 1 + i + 1‖ := by
      intro w
      rw [prod_range_succ', Nat.cast_zero, add_zero, mul_comm]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      congr 1; push_cast; ring
    rw [e, e] at h4
    set X := ∏ i ∈ range n, ‖b + 1 + i + 1‖
    set Y := ∏ i ∈ range n, ‖a + 1 + i + 1‖
    have hY : 0 ≤ Y := prod_nonneg fun i _ => norm_nonneg _
    have hn := n.cast_nonneg (α := ℝ)
    push_cast at h4
    have h5 : ‖b + 1‖ * X ≤ ‖b + 1‖ * (2 * C * ‖a + 1‖ / ‖b + 1‖ * (n + 1) * Y) := by
      calc ‖b + 1‖ * X ≤ C * (n + 1 + 1) * (‖a + 1‖ * Y) := h4
        _ ≤ C * (2 * (n + 1)) * (‖a + 1‖ * Y) := by gcongr; linarith
        _ = _ := by field_simp
    exact le_of_mul_le_mul_left h5 h2

lemma Adm.shift {a b : ℂ} (h : Adm a b) (K : ℕ) : Adm (a + K) (b + K) := by
  induction K with
  | zero => simpa using h
  | succ K ih =>
    have := ih.succ
    push_cast
    rwa [← add_assoc, ← add_assoc]

lemma Adm.conj {a : ℂ} (ha : -1 < a.re) : Adm a ((starRingEnd ℂ) a) := by
  refine ⟨ha, by simp, fun n => add_ne (by simpa using ha) n, 1, one_pos, fun n => ?_⟩
  have h : ∏ i ∈ range n, ‖(starRingEnd ℂ) a + i + 1‖ = ∏ i ∈ range n, ‖a + i + 1‖ := by
    refine prod_congr rfl fun i _ => ?_
    rw [← norm_conj]; congr 1; simp
  rw [h, one_mul]
  exact le_mul_of_one_le_left (prod_nonneg fun i _ => norm_nonneg _)
    (by linarith [n.cast_nonneg (α := ℝ)])

lemma Adm.conj_add_one {a : ℂ} (ha : -1 < a.re) : Adm a ((starRingEnd ℂ) a + 1) := by
  have h0 : 0 < ‖a + 1‖ := norm_pos_iff.2 (by simpa using add_ne ha 0)
  refine ⟨ha, by simp, fun n => ?_, max 1 (1 / ‖a + 1‖), by positivity, fun n => ?_⟩
  · have := add_ne (a := (starRingEnd ℂ) a) (by simpa using ha) (n + 1)
    push_cast at this
    rwa [show (starRingEnd ℂ) a + 1 + n + 1 = (starRingEnd ℂ) a + (n + 1) + 1 by ring]
  · have h1 : ∀ n : ℕ, ‖a + 1‖ * ∏ i ∈ range n, ‖(starRingEnd ℂ) a + 1 + i + 1‖ =
        ‖a + n + 1‖ * ∏ i ∈ range n, ‖a + i + 1‖ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have e : ‖(starRingEnd ℂ) a + 1 + n + 1‖ = ‖a + (n + 1 : ℕ) + 1‖ := by
          rw [← norm_conj]; congr 1; push_cast; simp; ring
        rw [prod_range_succ, prod_range_succ, ← mul_assoc, ih, e]
        ring
    set X := ∏ i ∈ range n, ‖(starRingEnd ℂ) a + 1 + i + 1‖
    have hY : 0 ≤ ∏ i ∈ range n, ‖a + i + 1‖ := prod_nonneg fun i _ => norm_nonneg _
    set Y := ∏ i ∈ range n, ‖a + i + 1‖
    have hn := n.cast_nonneg (α := ℝ)
    have h2 : ‖a + n + 1‖ ≤ ‖a + 1‖ + n := by
      have : a + n + 1 = a + 1 + n := by ring
      rw [this]
      exact (norm_add_le _ _).trans (by rw [norm_natCast])
    have h3 : ‖a + 1‖ + n ≤ ‖a + 1‖ * (max 1 (1 / ‖a + 1‖) * (n + 1)) := by
      have h4 : ‖a + 1‖ * 1 ≤ ‖a + 1‖ * max 1 (1 / ‖a + 1‖) := by gcongr; exact le_max_left _ _
      have h5 : ‖a + 1‖ * (1 / ‖a + 1‖) ≤ ‖a + 1‖ * max 1 (1 / ‖a + 1‖) := by
        gcongr; exact le_max_right _ _
      rw [mul_one_div_cancel h0.ne'] at h5
      have h6 := mul_le_mul_of_nonneg_right h5 hn
      linarith
    refine le_of_mul_le_mul_left ?_ h0
    calc ‖a + 1‖ * X = ‖a + n + 1‖ * Y := h1 n
      _ ≤ ‖a + 1‖ * (max 1 (1 / ‖a + 1‖) * (n + 1)) * Y := by gcongr; exact h2.trans h3
      _ = _ := by ring

end NAKFractions
