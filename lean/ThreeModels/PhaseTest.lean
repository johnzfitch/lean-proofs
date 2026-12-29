/-
"Three Models, One Forcing", Section 9: what the phase test can show. Two tokens (Proposition 9.3,
part (i)), energy and phase (Proposition 9.4), and the first mode of a matrix without negative
entries (Proposition 9.5).

A real vector of length `T` is a function `u : ℕ → ℝ` of which only the values at `0, …, T-1` count.
Its Fourier coefficient at `ω` is `∑ u(n) e^{-iωn} = C - i S` with `C = cosSum`, `S = sinSum`.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.DotProduct

namespace ThreeModels

open Finset

/-- The real part of the Fourier coefficient at `ω`. -/
noncomputable def cosSum (T : ℕ) (u : ℕ → ℝ) (ω : ℝ) : ℝ := ∑ n ∈ range T, u n * Real.cos (ω * n)

/-- Minus the imaginary part of the Fourier coefficient at `ω`. -/
noncomputable def sinSum (T : ℕ) (u : ℕ → ℝ) (ω : ℝ) : ℝ := ∑ n ∈ range T, u n * Real.sin (ω * n)

/-- The energy `∑ u(n)²`. -/
noncomputable def energy (T : ℕ) (u : ℕ → ℝ) : ℝ := ∑ n ∈ range T, u n ^ 2

/-- The share of the energy at `±ω`, by Parseval `(2/T) |û(ω)|² / ∑ u(n)²`. -/
noncomputable def share (T : ℕ) (u : ℕ → ℝ) (ω : ℝ) : ℝ :=
  2 * (cosSum T u ω ^ 2 + sinSum T u ω ^ 2) / (T * energy T u)

/-- The discrete frequency `2πj/T`. -/
noncomputable def freq (T j : ℕ) : ℝ := 2 * Real.pi * j / T

lemma sum_exp_eq_zero {T k : ℕ} (hT : 0 < T) (hk : ¬ T ∣ k) :
    ∑ n ∈ range T, Complex.exp (((freq T k * n : ℝ) : ℂ) * Complex.I) = 0 := by
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  set z : ℂ := Complex.exp (((freq T k : ℝ) : ℂ) * Complex.I) with hz
  have h1 : ∀ n : ℕ,
      Complex.exp (((freq T k * n : ℝ) : ℂ) * Complex.I) = z ^ n := fun n => by
    rw [hz, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : z ^ T = 1 := by
    rw [← h1, Complex.exp_eq_one_iff]
    refine ⟨k, ?_⟩
    rw [freq]; push_cast; field_simp
  have h3 : z ≠ 1 := fun h => by
    rw [hz, Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
    have h4 : (k : ℂ) = m * T := by
      rw [freq] at hm; push_cast at hm
      have h5 : (2 * (Real.pi : ℂ) * Complex.I) * k
          = (2 * (Real.pi : ℂ) * Complex.I) * (m * T) := by
        field_simp at hm
        linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hm
      exact mul_left_cancel₀ hpi h5
    have h6 : (k : ℤ) = m * T := by exact_mod_cast h4
    exact hk (by exact_mod_cast (Dvd.intro_left m h6.symm : (T : ℤ) ∣ k))
  rw [sum_congr rfl fun n _ => h1 n]
  have h7 := geom_sum_mul z T
  rw [h2, sub_self] at h7
  exact (mul_eq_zero.1 h7).resolve_right (sub_ne_zero.2 h3)

lemma sum_cos_eq_zero {T k : ℕ} (hT : 0 < T) (hk : ¬ T ∣ k) :
    ∑ n ∈ range T, Real.cos (freq T k * n) = 0 := by
  have h := congrArg Complex.re (sum_exp_eq_zero hT hk)
  simpa only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.zero_re] using h

lemma sum_sin_eq_zero {T k : ℕ} (hT : 0 < T) (hk : ¬ T ∣ k) :
    ∑ n ∈ range T, Real.sin (freq T k * n) = 0 := by
  have h := congrArg Complex.im (sum_exp_eq_zero hT hk)
  simpa only [Complex.im_sum, Complex.exp_ofReal_mul_I_im, Complex.zero_im] using h

section Trig

variable {T j : ℕ} (h0 : 0 < j) (h1 : 2 * j < T)
include h0 h1

lemma sum_cos_two : ∑ n ∈ range T, Real.cos (2 * (freq T j * n)) = 0 := by
  have h := sum_cos_eq_zero (T := T) (k := 2 * j) (by omega)
    (Nat.not_dvd_of_pos_of_lt (by omega) h1)
  rw [← h]; refine sum_congr rfl fun n _ => ?_
  rw [freq, freq]; congr 1; push_cast; ring

lemma sum_sin_two : ∑ n ∈ range T, Real.sin (2 * (freq T j * n)) = 0 := by
  have h := sum_sin_eq_zero (T := T) (k := 2 * j) (by omega)
    (Nat.not_dvd_of_pos_of_lt (by omega) h1)
  rw [← h]; refine sum_congr rfl fun n _ => ?_
  rw [freq, freq]; congr 1; push_cast; ring

lemma sum_cos_sq : ∑ n ∈ range T, Real.cos (freq T j * n) ^ 2 = T / 2 := by
  have h := sum_cos_two h0 h1
  simp only [Real.cos_two_mul, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at h
  linarith

lemma sum_sin_sq : ∑ n ∈ range T, Real.sin (freq T j * n) ^ 2 = T / 2 := by
  have h := sum_cos_sq h0 h1
  simp only [Real.sin_sq, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, h]
  ring

lemma sum_sin_mul_cos :
    ∑ n ∈ range T, Real.sin (freq T j * n) * Real.cos (freq T j * n) = 0 := by
  have h := sum_sin_two h0 h1
  simp only [Real.sin_two_mul, mul_assoc, ← mul_sum] at h
  linarith

/-- What is left of `u` and `v` after the removal of the frequency `±ω` has the inner product
`⟨u,v⟩ - (2/T)(C_u C_v + S_u S_v)`. -/
lemma inner_rest (u v : ℕ → ℝ) :
    ∑ n ∈ range T,
      (u n - 2 / T * (cosSum T u (freq T j) * Real.cos (freq T j * n)
        + sinSum T u (freq T j) * Real.sin (freq T j * n))) *
      (v n - 2 / T * (cosSum T v (freq T j) * Real.cos (freq T j * n)
        + sinSum T v (freq T j) * Real.sin (freq T j * n)))
    = ∑ n ∈ range T, u n * v n - 2 / T * (cosSum T u (freq T j) * cosSum T v (freq T j)
        + sinSum T u (freq T j) * sinSum T v (freq T j)) := by
  have hT : (T : ℝ) ≠ 0 := by have : 0 < T := by omega
                              positivity
  set a := cosSum T u (freq T j) with ha
  set b := sinSum T u (freq T j) with hb
  set c := cosSum T v (freq T j) with hc
  set d := sinSum T v (freq T j) with hd
  have e : ∀ n ∈ range T,
      (u n - 2 / T * (a * Real.cos (freq T j * n) + b * Real.sin (freq T j * n))) *
      (v n - 2 / T * (c * Real.cos (freq T j * n) + d * Real.sin (freq T j * n)))
      = u n * v n - 2 / T * c * (u n * Real.cos (freq T j * n))
        - 2 / T * d * (u n * Real.sin (freq T j * n))
        - 2 / T * a * (v n * Real.cos (freq T j * n))
        - 2 / T * b * (v n * Real.sin (freq T j * n))
        + (2 / T) ^ 2 * (a * c) * Real.cos (freq T j * n) ^ 2
        + (2 / T) ^ 2 * (b * d) * Real.sin (freq T j * n) ^ 2
        + (2 / T) ^ 2 * (a * d + b * c) * (Real.sin (freq T j * n) * Real.cos (freq T j * n)) :=
    fun n _ => by ring
  rw [sum_congr rfl e]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_cos_sq h0 h1, sum_sin_sq h0 h1, sum_sin_mul_cos h0 h1]
  change _ - 2 / T * c * cosSum T u (freq T j) - 2 / T * d * sinSum T u (freq T j)
    - 2 / T * a * cosSum T v (freq T j) - 2 / T * b * sinSum T v (freq T j) + _ + _ + _ = _
  rw [← ha, ← hb, ← hc, ← hd]
  field_simp
  ring

/-- Bessel's inequality for the frequencies `0` and `±ω`. -/
lemma bessel (u : ℕ → ℝ) :
    (∑ n ∈ range T, u n) ^ 2 + 2 * (cosSum T u (freq T j) ^ 2 + sinSum T u (freq T j) ^ 2)
      ≤ T * energy T u := by
  have hT : (0 : ℝ) < T := by have : 0 < T := by omega
                              positivity
  have hj : ¬ T ∣ j := Nat.not_dvd_of_pos_of_lt h0 (by omega)
  have c0 := sum_cos_eq_zero (T := T) (k := j) (by omega) hj
  have s0 := sum_sin_eq_zero (T := T) (k := j) (by omega) hj
  set s := ∑ n ∈ range T, u n with hs
  have h := inner_rest h0 h1 (fun n => u n - s / T) (fun n => u n - s / T)
  have hc : cosSum T (fun n => u n - s / T) (freq T j) = cosSum T u (freq T j) := by
    simp only [cosSum, sub_mul, sum_sub_distrib, ← mul_sum, c0, mul_zero, sub_zero]
  have hd : sinSum T (fun n => u n - s / T) (freq T j) = sinSum T u (freq T j) := by
    simp only [sinSum, sub_mul, sum_sub_distrib, ← mul_sum, s0, mul_zero, sub_zero]
  have he : ∑ n ∈ range T, (u n - s / T) * (u n - s / T) = energy T u - s ^ 2 / T := by
    have : ∀ n ∈ range T, (u n - s / T) * (u n - s / T)
        = u n ^ 2 - 2 * (s / T) * u n + (s / T) ^ 2 := fun n _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← hs, sum_const,
      card_range, nsmul_eq_mul, energy]
    field_simp; ring
  have hp : 0 ≤ ∑ n ∈ range T, (u n - s / T) * (u n - s / T)
      - 2 / T * (cosSum T u (freq T j) * cosSum T u (freq T j)
        + sinSum T u (freq T j) * sinSum T u (freq T j)) := by
    rw [hc, hd] at h
    rw [← h]
    exact sum_nonneg fun n _ => mul_self_nonneg _
  rw [he] at hp
  have := mul_nonneg hT.le hp
  have e : (T : ℝ) * (energy T u - s ^ 2 / T
      - 2 / T * (cosSum T u (freq T j) * cosSum T u (freq T j)
        + sinSum T u (freq T j) * sinSum T u (freq T j)))
      = T * energy T u - s ^ 2 - 2 * (cosSum T u (freq T j) ^ 2 + sinSum T u (freq T j) ^ 2) := by
    field_simp
  linarith

end Trig

/-- **Proposition 9.4 (Energy and phase).** Let `u`, `v` be orthogonal, and let `e₁`, `e₂` be the
shares of their energies at `±ω`. The real part of `û(ω) conj v̂(ω)` is `C_u C_v + S_u S_v`, that is
`|û| |v̂| cos Δφ`. So the inequality is `|cos Δφ| ≤ √((1-e₁)(1-e₂)/(e₁e₂))`, squared and without
denominators. -/
theorem energy_phase {T j : ℕ} (h0 : 0 < j) (h1 : 2 * j < T) {u v : ℕ → ℝ}
    (hu : 0 < energy T u) (hv : 0 < energy T v) (h : ∑ n ∈ range T, u n * v n = 0) :
    share T u (freq T j) * share T v (freq T j) *
        (cosSum T u (freq T j) * cosSum T v (freq T j)
          + sinSum T u (freq T j) * sinSum T v (freq T j)) ^ 2
      ≤ (1 - share T u (freq T j)) * (1 - share T v (freq T j)) *
        ((cosSum T u (freq T j) ^ 2 + sinSum T u (freq T j) ^ 2) *
          (cosSum T v (freq T j) ^ 2 + sinSum T v (freq T j) ^ 2)) := by
  have hT : (0 : ℝ) < T := by have : 0 < T := by omega
                              positivity
  have huv := inner_rest h0 h1 u v
  have huu := inner_rest h0 h1 u u
  have hvv := inner_rest h0 h1 v v
  have cs := sum_mul_sq_le_sq_mul_sq (range T)
    (fun n => u n - 2 / T * (cosSum T u (freq T j) * Real.cos (freq T j * n)
        + sinSum T u (freq T j) * Real.sin (freq T j * n)))
    (fun n => v n - 2 / T * (cosSum T v (freq T j) * Real.cos (freq T j * n)
        + sinSum T v (freq T j) * Real.sin (freq T j * n)))
  simp only [pow_two] at cs
  rw [huv, huu, hvv, h] at cs
  have e1 : ∑ n ∈ range T, u n * u n = energy T u := sum_congr rfl fun n _ => (pow_two _).symm
  have e2 : ∑ n ∈ range T, v n * v n = energy T v := sum_congr rfl fun n _ => (pow_two _).symm
  rw [e1, e2] at cs
  simp only [share]
  set a := cosSum T u (freq T j)
  set b := sinSum T u (freq T j)
  set c := cosSum T v (freq T j)
  set d := sinSum T v (freq T j)
  set U := energy T u
  set V := energy T v
  have k : 0 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) / (U * V) := by positivity
  have m := mul_le_mul_of_nonneg_left cs k
  have l1 : 2 * (a ^ 2 + b ^ 2) / (T * U) * (2 * (c ^ 2 + d ^ 2) / (T * V)) * (a * c + b * d) ^ 2
      = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) / (U * V) *
        ((0 - 2 / T * (a * c + b * d)) * (0 - 2 / T * (a * c + b * d))) := by
    field_simp; ring
  have l2 : (1 - 2 * (a ^ 2 + b ^ 2) / (T * U)) * (1 - 2 * (c ^ 2 + d ^ 2) / (T * V)) *
        ((a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2))
      = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) / (U * V) *
        ((U - 2 / T * (a * a + b * b)) * (V - 2 / T * (c * c + d * d))) := by
    field_simp
  rw [l1, l2]
  exact m

/-- The last sentence of Proposition 9.4: if both vectors hold more than 72.4 % of their energy at
`ω`, then the cosine of the difference of the phases is less than `cos (3π/8)` in absolute value, so
the phases differ from `π/2` by less than `π/8`. The left side is that cosine times the two absolute
values of the Fourier coefficients. -/
theorem energy_phase_close {T j : ℕ} (h0 : 0 < j) (h1 : 2 * j < T) {u v : ℕ → ℝ}
    (hu : 0 < energy T u) (hv : 0 < energy T v) (h : ∑ n ∈ range T, u n * v n = 0)
    (h2 : 0.724 < share T u (freq T j)) (h3 : 0.724 < share T v (freq T j)) :
    |cosSum T u (freq T j) * cosSum T v (freq T j) + sinSum T u (freq T j) * sinSum T v (freq T j)|
      < Real.cos (3 * Real.pi / 8) *
        (√(cosSum T u (freq T j) ^ 2 + sinSum T u (freq T j) ^ 2) *
          √(cosSum T v (freq T j) ^ 2 + sinSum T v (freq T j) ^ 2)) := by
  have hT : (0 : ℝ) < T := by have : 0 < T := by omega
                              positivity
  have key := energy_phase h0 h1 hu hv h
  have pos : ∀ w : ℕ → ℝ, 0.724 < share T w (freq T j) → 0 < energy T w →
      0 < cosSum T w (freq T j) ^ 2 + sinSum T w (freq T j) ^ 2 := fun w hw hE => by
    by_contra hc
    have : cosSum T w (freq T j) ^ 2 + sinSum T w (freq T j) ^ 2 = 0 :=
      le_antisymm (not_lt.mp hc) (by positivity)
    rw [share, this] at hw; norm_num at hw
  have le1 : ∀ w : ℕ → ℝ, 0 < energy T w → share T w (freq T j) ≤ 1 := fun w hw => by
    rw [share, div_le_one (mul_pos hT hw)]
    have := bessel h0 h1 w
    nlinarith [sq_nonneg (∑ n ∈ range T, w n)]
  have hx := le1 u hu
  have hy := le1 v hv
  have pu := pos u h2 hu
  have pv := pos v h3 hv
  set x := share T u (freq T j)
  set y := share T v (freq T j)
  set P := cosSum T u (freq T j) ^ 2 + sinSum T u (freq T j) ^ 2
  set Q := cosSum T v (freq T j) ^ 2 + sinSum T v (freq T j) ^ 2
  set c := cosSum T u (freq T j) * cosSum T v (freq T j)
    + sinSum T u (freq T j) * sinSum T v (freq T j)
  have hcos : (0.382 : ℝ) < Real.cos (3 * Real.pi / 8) := by
    have e : Real.cos (3 * Real.pi / 8) = Real.sin (Real.pi / 8) := by
      rw [← Real.cos_pi_div_two_sub]; congr 1; ring
    rw [e, Real.sin_pi_div_eight, lt_div_iff₀ (by norm_num)]
    refine Real.lt_sqrt_of_sq_lt ?_
    have : √2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    norm_num at this ⊢; linarith
  have hPQ : 0 < P * Q := mul_pos pu pv
  have hxy : (0.724 : ℝ) ^ 2 * c ^ 2 ≤ x * y * c ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg c)
    nlinarith
  have hb : c ^ 2 < 0.382 ^ 2 * (P * Q) := by
    have : (1 - x) * (1 - y) ≤ 0.276 ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right this hPQ.le
    nlinarith
  rw [← Real.sqrt_mul pu.le, ← Real.sqrt_sq_eq_abs]
  calc √(c ^ 2) < √(0.382 ^ 2 * (P * Q)) := Real.sqrt_lt_sqrt (sq_nonneg c) hb
    _ = 0.382 * √(P * Q) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    _ < _ := mul_lt_mul_of_pos_right hcos (Real.sqrt_pos.mpr hPQ)

/-- A phase `φ` with `∑ u(n) cos(ωn - φ) = |û(ω)|`. -/
lemma exists_phase (T : ℕ) (u : ℕ → ℝ) (ω : ℝ) : ∃ φ : ℝ,
    ∑ n ∈ range T, u n * Real.cos (ω * n - φ) = √(cosSum T u ω ^ 2 + sinSum T u ω ^ 2) := by
  set z : ℂ := ⟨cosSum T u ω, sinSum T u ω⟩ with hz
  refine ⟨z.arg, ?_⟩
  have h1 : ‖z‖ * Real.cos z.arg = cosSum T u ω := Complex.norm_mul_cos_arg z
  have h2 : ‖z‖ * Real.sin z.arg = sinSum T u ω := Complex.norm_mul_sin_arg z
  have h3 : √(cosSum T u ω ^ 2 + sinSum T u ω ^ 2) = ‖z‖ := by
    rw [Complex.norm_def, Complex.normSq_mk]; congr 1; ring
  have h4 : ∑ n ∈ range T, u n * Real.cos (ω * n - z.arg)
      = Real.cos z.arg * cosSum T u ω + Real.sin z.arg * sinSum T u ω := by
    simp only [Real.cos_sub, cosSum, sinSum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by ring
  rw [h3, h4, ← h1, ← h2]
  linear_combination ‖z‖ * Real.cos_sq_add_sin_sq z.arg

/-- The sum of a `T`-periodic function over a period does not change under a shift. -/
lemma sum_shift {T : ℕ} {g : ℕ → ℝ} (hg : ∀ n, g (n + T) = g n) (m : ℕ) :
    ∑ n ∈ range T, g (n + m) = ∑ n ∈ range T, g n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have a := sum_range_succ (fun n => g (n + m)) T
    have b := sum_range_succ' (fun n => g (n + m)) T
    have c : g (T + m) = g (0 + m) := by rw [zero_add, add_comm, hg]
    have d : ∑ n ∈ range T, g (n + (m + 1)) = ∑ n ∈ range T, g (n + 1 + m) :=
      sum_congr rfl fun n _ => by congr 1; ring
    rw [d]; linarith

/-- If the period `T / gcd(j,T)` of the frequency is even, the positive part of the wave holds half
of its energy. -/
lemma sum_cos_pos_sq {T j : ℕ} (h0 : 0 < j) (h1 : 2 * j < T) (he : Even (T / Nat.gcd j T)) (φ : ℝ) :
    ∑ n ∈ range T, max (Real.cos (freq T j * n - φ)) 0 ^ 2 = T / 4 := by
  have hT : 0 < T := by omega
  have hTr : (T : ℝ) ≠ 0 := by positivity
  set c : ℕ → ℝ := fun n => Real.cos (freq T j * n - φ) with hc
  obtain ⟨m, hm⟩ := he
  set g := Nat.gcd j T with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ h0
  have hjg : g * (j / g) = j := Nat.mul_div_cancel' (Nat.gcd_dvd_left j T)
  have hTg : g * (m + m) = T := by rw [← hm]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right j T)
  have hodd : Odd (j / g) := by
    have hco : Nat.Coprime (j / g) (T / g) := Nat.coprime_div_gcd_div_gcd hg0
    rw [hm] at hco
    rcases Nat.even_or_odd (j / g) with ⟨r, hr⟩ | h
    · exfalso
      have : 2 ∣ Nat.gcd (j / g) (m + m) := Nat.dvd_gcd ⟨r, by omega⟩ ⟨m, by omega⟩
      rw [hco] at this; omega
    · exact h
  obtain ⟨r, hr⟩ := hodd
  -- half a period turns the wave around
  have hneg : ∀ n, c (n + m) = -c n := fun n => by
    have e : freq T j * ((n + m : ℕ) : ℝ) - φ
        = (freq T j * n - φ + Real.pi) + (r : ℕ) * (2 * Real.pi) := by
      have h2 : (j : ℝ) * m * 2 = T * (2 * r + 1) := by
        have h3 : j * m * 2 = T * (2 * r + 1) := by
          rw [← hr]; calc j * m * 2 = (g * (j / g)) * m * 2 := by rw [hjg]
            _ = (g * (m + m)) * (j / g) := by ring
            _ = T * (j / g) := by rw [hTg]
        exact_mod_cast h3
      rw [freq]; push_cast; field_simp
      linear_combination Real.pi * h2
    simp only [hc]
    rw [e, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
  have hper : ∀ n, c (n + T) = c n := fun n => by
    have : n + T = n + 2 * g * m := by rw [← hTg]; ring
    rw [this]
    have key : ∀ k, c (n + 2 * k * m) = c n := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have : n + 2 * (k + 1) * m = n + 2 * k * m + m + m := by ring
        rw [this, hneg, hneg, neg_neg, ih]
    exact key g
  have hz : ∑ n ∈ range T, c n * |c n| = 0 := by
    have a := sum_shift (T := T) (g := fun n => c n * |c n|) (fun n => by simp only [hper]) m
    have b : ∑ n ∈ range T, c (n + m) * |c (n + m)| = -∑ n ∈ range T, c n * |c n| := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun n _ => by rw [hneg, abs_neg]; ring
    linarith
  have hs : ∑ n ∈ range T, c n ^ 2 = T / 2 := by
    have e : ∀ n ∈ range T, c n ^ 2 = Real.cos φ ^ 2 * Real.cos (freq T j * n) ^ 2
        + Real.sin φ ^ 2 * Real.sin (freq T j * n) ^ 2
        + 2 * Real.cos φ * Real.sin φ * (Real.sin (freq T j * n) * Real.cos (freq T j * n)) :=
      fun n _ => by simp only [hc]; rw [Real.cos_sub]; ring
    rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      sum_cos_sq h0 h1, sum_sin_sq h0 h1, sum_sin_mul_cos h0 h1]
    linear_combination (T / 2 : ℝ) * Real.cos_sq_add_sin_sq φ
  have e : ∀ n ∈ range T, max (c n) 0 ^ 2 = 1 / 2 * c n ^ 2 + 1 / 2 * (c n * |c n|) := fun n _ => by
    rcases le_total 0 (c n) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, ← mul_sum, hz, hs]
  ring

/-- **Proposition 9.5 (A mode with one sign), the bounds.** A vector without negative entries has at
most `2/3` of its energy at `±ω`, `ω = 2πj/T`, and at most `1/2` if the period `T / gcd(j,T)` of `ω`
is even. -/
theorem share_le_of_nonneg {T j : ℕ} (h0 : 0 < j) (h1 : 2 * j < T) {u : ℕ → ℝ}
    (hu : ∀ n, 0 ≤ u n) (hE : 0 < energy T u) :
    share T u (freq T j) ≤ 2 / 3 ∧
    (Even (T / Nat.gcd j T) → share T u (freq T j) ≤ 1 / 2) := by
  have hT : (0 : ℝ) < T := by have : 0 < T := by omega
                              positivity
  have hTE : 0 < T * energy T u := mul_pos hT hE
  set X := cosSum T u (freq T j) ^ 2 + sinSum T u (freq T j) ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  obtain ⟨φ, hφ⟩ := exists_phase T u (freq T j)
  rw [← hX] at hφ
  constructor
  · have hb := bessel h0 h1 u
    have h2 : √X ≤ ∑ n ∈ range T, u n := by
      rw [← hφ]
      exact sum_le_sum fun n _ => mul_le_of_le_one_right (hu n) (Real.cos_le_one _)
    have h3 : X ≤ (∑ n ∈ range T, u n) ^ 2 := by
      calc X = √X ^ 2 := (Real.sq_sqrt hX0).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [share, div_le_iff₀ hTE]; linarith
  · intro he
    have h2 : √X ≤ ∑ n ∈ range T, u n * max (Real.cos (freq T j * n - φ)) 0 := by
      rw [← hφ]
      exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hu n)
    have h3 := sum_mul_sq_le_sq_mul_sq (range T) u
      (fun n => max (Real.cos (freq T j * n - φ)) 0)
    rw [sum_cos_pos_sq h0 h1 he φ] at h3
    have h4 : X ≤ energy T u * (T / 4) := by
      calc X = √X ^ 2 := (Real.sq_sqrt hX0).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
        _ ≤ _ := h3
    rw [share, div_le_iff₀ hTE]; linarith

/-- The value `2/3` is attained: length `3`, one token. -/
theorem share_eq_two_thirds : share 3 (fun n => if n = 0 then 1 else 0) (freq 3 1) = 2 / 3 := by
  simp [share, cosSum, sinSum, energy]

/-- The value `1/2` for an even period: a single token of four. -/
theorem share_eq_half : share 4 (fun n => if n = 0 then 1 else 0) (freq 4 1) = 1 / 2 := by
  norm_num [share, cosSum, sinSum, energy]

/-- **Proposition 9.5, the first mode.** Let `A` have no negative entries. If `u` is a unit vector
with the largest `‖A u‖`, then `|u|` is one too. So if the first right singular vector is unique up
to its sign, it has one sign. -/
theorem first_mode_one_signed {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    (hA : ∀ i k, 0 ≤ A i k) {u : n → ℝ} (hu : ∑ k, u k ^ 2 = 1)
    (hmax : ∀ v : n → ℝ, ∑ k, v k ^ 2 = 1 →
      ∑ i, (∑ k, A i k * v k) ^ 2 ≤ ∑ i, (∑ k, A i k * u k) ^ 2) :
    (∑ k, |u k| ^ 2 = 1 ∧
      ∑ i, (∑ k, A i k * |u k|) ^ 2 = ∑ i, (∑ k, A i k * u k) ^ 2) ∧
    ((∀ v : n → ℝ, ∑ k, v k ^ 2 = 1 →
        ∑ i, (∑ k, A i k * v k) ^ 2 = ∑ i, (∑ k, A i k * u k) ^ 2 → v = u ∨ v = -u) →
      (∀ k, 0 ≤ u k) ∨ ∀ k, u k ≤ 0) := by
  have h1 : ∑ k, |u k| ^ 2 = 1 := by simpa only [sq_abs] using hu
  have h2 : ∑ i, (∑ k, A i k * u k) ^ 2 ≤ ∑ i, (∑ k, A i k * |u k|) ^ 2 := by
    refine sum_le_sum fun i _ => ?_
    rw [← sq_abs (∑ k, A i k * u k)]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)) 2
    exact sum_congr rfl fun k _ => by rw [abs_mul, abs_of_nonneg (hA i k)]
  have h3 := le_antisymm (hmax (fun k => |u k|) h1) h2
  refine ⟨⟨h1, h3⟩, fun hs => ?_⟩
  rcases hs (fun k => |u k|) h1 h3 with h | h
  · exact Or.inl fun k => by rw [← congrFun h k]; exact abs_nonneg _
  · refine Or.inr fun k => ?_
    have := congrFun h k
    simp only [Pi.neg_apply] at this
    linarith [abs_nonneg (u k)]

/-- **Proposition 9.3 (Two tokens), part (i).** Two orthonormal vectors that live on the positions
`p` and `q` are `cos θ e_p + sin θ e_q` and `-sin θ e_p + cos θ e_q`, up to signs. The square of
`|û₁(ω) û₂(ω)|` is `1 - sin²(2θ) cos²(ωd)`, `d = q - p`. If `sin(2θ) ≠ 0`, it is at most `1`, with
equality exactly where `cos(ωd) = 0`, and there the real part of `û₁(ω) conj û₂(ω)` is zero, so the
phases differ by `π/2`. -/
theorem two_tokens (θ ω p q : ℝ) :
    let C₁ := Real.cos θ * Real.cos (ω * p) + Real.sin θ * Real.cos (ω * q)
    let S₁ := Real.cos θ * Real.sin (ω * p) + Real.sin θ * Real.sin (ω * q)
    let C₂ := -Real.sin θ * Real.cos (ω * p) + Real.cos θ * Real.cos (ω * q)
    let S₂ := -Real.sin θ * Real.sin (ω * p) + Real.cos θ * Real.sin (ω * q)
    (C₁ ^ 2 + S₁ ^ 2) * (C₂ ^ 2 + S₂ ^ 2)
        = 1 - Real.sin (2 * θ) ^ 2 * Real.cos (ω * (q - p)) ^ 2 ∧
    C₁ * C₂ + S₁ * S₂ = Real.cos (2 * θ) * Real.cos (ω * (q - p)) ∧
    (Real.sin (2 * θ) ≠ 0 →
      (C₁ ^ 2 + S₁ ^ 2) * (C₂ ^ 2 + S₂ ^ 2) ≤ 1 ∧
      ((C₁ ^ 2 + S₁ ^ 2) * (C₂ ^ 2 + S₂ ^ 2) = 1 ↔ Real.cos (ω * (q - p)) = 0)) := by
  intro C₁ S₁ C₂ S₂
  have a := Real.cos_sq_add_sin_sq (ω * p)
  have b := Real.cos_sq_add_sin_sq (ω * q)
  have t := Real.cos_sq_add_sin_sq θ
  have k : Real.cos (ω * (q - p))
      = Real.cos (ω * q) * Real.cos (ω * p) + Real.sin (ω * q) * Real.sin (ω * p) := by
    rw [mul_sub, Real.cos_sub]
  have n1 : C₁ ^ 2 + S₁ ^ 2 = 1 + Real.sin (2 * θ) * Real.cos (ω * (q - p)) := by
    rw [k, Real.sin_two_mul]
    linear_combination Real.cos θ ^ 2 * a + Real.sin θ ^ 2 * b + t
  have n2 : C₂ ^ 2 + S₂ ^ 2 = 1 - Real.sin (2 * θ) * Real.cos (ω * (q - p)) := by
    rw [k, Real.sin_two_mul]
    linear_combination Real.sin θ ^ 2 * a + Real.cos θ ^ 2 * b + t
  have m : (C₁ ^ 2 + S₁ ^ 2) * (C₂ ^ 2 + S₂ ^ 2)
      = 1 - Real.sin (2 * θ) ^ 2 * Real.cos (ω * (q - p)) ^ 2 := by rw [n1, n2]; ring
  refine ⟨m, ?_, fun hs => ⟨?_, ?_⟩⟩
  · rw [k, Real.cos_two_mul']
    linear_combination -(Real.sin θ * Real.cos θ) * a + Real.sin θ * Real.cos θ * b
  · rw [m]
    nlinarith [mul_nonneg (sq_nonneg (Real.sin (2 * θ))) (sq_nonneg (Real.cos (ω * (q - p))))]
  · rw [m]
    constructor
    · intro h
      have : Real.sin (2 * θ) ^ 2 * Real.cos (ω * (q - p)) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hs))
    · intro h; rw [h]; ring

end ThreeModels
