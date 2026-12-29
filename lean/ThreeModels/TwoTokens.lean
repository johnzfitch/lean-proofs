/-
"Three Models, One Forcing", Section 9: Proposition 9.3 (Two tokens), both parts.

Two orthonormal vectors live on two positions `p < q`, and neither of them lives on one position
alone. Put `d = q - p`. The file proves that the product `|û₁(ω) û₂(ω)|` is largest exactly where
`cos(ωd) = 0` if all real frequencies `0 < ω < π` are allowed, and that the phases differ by `π/2`
there. If only the discrete frequencies `ω = 2πj/T` with `0 < j < T/2` are allowed and `T` does not
divide `6d`, the phases differ from `π/2` by at most `π/10` at the largest product.

As in the paper, `û₁(ω) conj û₂(ω) = C cos(ωd) ± i sin(ωd)` with a real `C`, `|C| < 1`. So the
largest product is where `|cos(ωd)|` is smallest, and the phases miss `π/2` by at most the distance
of `ωd` to the nearest odd multiple of `π/2`. The smallest such distance is computed with the
integers `4jd' - (2m+1)T'`, where `d' = d/gcd(d,T)` and `T' = T/gcd(d,T)` are coprime.

The last three theorems show that the bounds cannot be improved, and that the condition on `6d` is
needed.

As in `PhaseTest.lean`, a vector of length `T` is a function on `ℕ` of which only the values at
`0, …, T-1` count.
-/
import ThreeModels.PhaseTest
import Mathlib.Analysis.Complex.Angle

namespace ThreeModels

open Finset InnerProductGeometry ComplexConjugate

/-! ### The Fourier coefficient and the phase difference -/

/-- The Fourier coefficient `û(ω) = ∑ u(n) e^{-iωn}`. -/
noncomputable def hat (T : ℕ) (u : ℕ → ℝ) (ω : ℝ) : ℂ :=
  ∑ n ∈ range T, (u n : ℂ) * Complex.exp (((-(ω * n) : ℝ) : ℂ) * Complex.I)

/-- `û(ω) = C - i S` with the sums `C = cosSum` and `S = sinSum` of `PhaseTest.lean`. -/
theorem hat_eq (T : ℕ) (u : ℕ → ℝ) (ω : ℝ) :
    hat T u ω = cosSum T u ω - sinSum T u ω * Complex.I := by
  rw [hat, cosSum, sinSum]
  push_cast
  rw [sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

/-- The phases miss `π/2` by the arcsine of `|Re(z conj w)| / |z w|`. -/
lemma abs_angle_sub (z w : ℂ) :
    |angle z w - Real.pi / 2| = Real.arcsin (|(z * conj w).re| / ‖z * w‖) := by
  have h : (z * conj w).re = (w * conj z).re := by simp; ring
  rw [h, angle, Complex.inner, Real.arccos_eq_pi_div_two_sub_arcsin, sub_sub_cancel_left, abs_neg,
    norm_mul]
  set x := (w * conj z).re
  have hx : 0 ≤ ‖z‖ * ‖w‖ := by positivity
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0, abs_of_nonneg (Real.arcsin_nonneg.2 (div_nonneg h0 hx))]
  · rw [abs_of_nonpos h0, neg_div, Real.arcsin_neg,
      abs_of_nonpos (Real.arcsin_nonpos.2 (div_nonpos_of_nonpos_of_nonneg h0 hx))]

/-- The distance of a real number `x` to the nearest odd multiple of `π/2` is the arcsine of
`|cos x|`. -/
lemma arcsin_abs_cos_isLeast (x : ℝ) :
    IsLeast {y : ℝ | ∃ m : ℤ, y = |x - (2 * m + 1) * (Real.pi / 2)|}
      (Real.arcsin |Real.cos x|) := by
  have key : ∀ m : ℤ, |x - (2 * m + 1) * (Real.pi / 2)| ≤ Real.pi / 2 →
      Real.arcsin |Real.cos x| = |x - (2 * m + 1) * (Real.pi / 2)| := fun m hm => by
    have e : x = Real.pi / 2 + (x - (2 * m + 1) * (Real.pi / 2)) + m * Real.pi := by ring
    set y := x - (2 * m + 1) * (Real.pi / 2)
    have e' : |Real.cos x| = Real.sin |y| := by
      rw [e, Real.cos_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul, add_comm,
        Real.cos_add_pi_div_two, abs_neg,
        Real.abs_sin_eq_sin_abs_of_abs_le_pi (hm.trans (by linarith [Real.pi_pos]))]
    rw [e', Real.arcsin_sin (by linarith [abs_nonneg y, Real.pi_pos]) hm]
  constructor
  · refine ⟨round (x / Real.pi - 1 / 2), key _ ?_⟩
    have h := abs_sub_round (x / Real.pi - 1 / 2)
    set m := round (x / Real.pi - 1 / 2)
    have e : x - (2 * m + 1) * (Real.pi / 2) = (x / Real.pi - 1 / 2 - m) * Real.pi := by
      field_simp; ring
    rw [e, abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  · rintro y ⟨m, rfl⟩
    rcases le_or_gt |x - (2 * m + 1) * (Real.pi / 2)| (Real.pi / 2) with h | h
    · exact (key m h).le
    · exact (Real.arcsin_le_pi_div_two _).trans h.le

/-- How the phase difference is counted. The number `|angle z w - π/2|` is the distance of the
phase difference `α - β` of `z = r e^{iα}` and `w = s e^{iβ}` to the nearest odd multiple of `π/2`.
So it is how much the phase difference misses `π/2`, counted up to sign and up to `π`. -/
theorem abs_angle_sub_isLeast {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (α β : ℝ) :
    IsLeast {x : ℝ | ∃ m : ℤ, x = |α - β - (2 * m + 1) * (Real.pi / 2)|}
      |angle (r * Complex.exp (α * Complex.I)) (s * Complex.exp (β * Complex.I))
        - Real.pi / 2| := by
  have h : (r * Complex.exp (α * Complex.I)) * conj (s * Complex.exp (β * Complex.I)) =
      ((r * s : ℝ) : ℂ) * Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast
    rw [sub_mul, sub_eq_add_neg, Complex.exp_add, mul_neg]
    ring
  rw [abs_angle_sub, h, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, norm_mul, norm_mul,
    norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hs.le, mul_one, mul_one,
    abs_mul, abs_of_pos (mul_pos hr hs), mul_div_cancel_left₀ _ (mul_pos hr hs).ne']
  exact arcsin_abs_cos_isLeast _

/-! ### Two tokens -/

/-- The hypothesis of Proposition 9.3: `u₁` and `u₂` are orthonormal real vectors of length `T` that
vanish outside the two positions `p < q`, and neither of them sits on one position alone. -/
structure TwoTokens (T p q : ℕ) (u₁ u₂ : ℕ → ℝ) : Prop where
  lt : p < q
  lt_length : q < T
  zero₁ : ∀ n < T, n ≠ p → n ≠ q → u₁ n = 0
  zero₂ : ∀ n < T, n ≠ p → n ≠ q → u₂ n = 0
  norm₁ : ∑ n ∈ range T, u₁ n ^ 2 = 1
  norm₂ : ∑ n ∈ range T, u₂ n ^ 2 = 1
  orthogonal : ∑ n ∈ range T, u₁ n * u₂ n = 0
  spread₁ : ∀ m, ∃ n < T, n ≠ m ∧ u₁ n ≠ 0
  spread₂ : ∀ m, ∃ n < T, n ≠ m ∧ u₂ n ≠ 0

lemma sum_two {M : Type*} [AddCommMonoid M] {T p q : ℕ} (hpq : p < q) (hq : q < T) {f : ℕ → M}
    (hf : ∀ n < T, n ≠ p → n ≠ q → f n = 0) : ∑ n ∈ range T, f n = f p + f q := by
  rw [← sum_pair hpq.ne]
  refine (sum_subset (fun n hn => ?_) fun n hn h => ?_).symm
  · simp only [mem_insert, mem_singleton] at hn
    rw [mem_range]; omega
  · simp only [mem_insert, mem_singleton, not_or] at h
    exact hf n (mem_range.1 hn) h.1 h.2

/-- `û₁(ω) conj û₂(ω)` for any two vectors on two positions. -/
lemma hat_mul_conj_aux {T p q : ℕ} (hpq : p < q) (hq : q < T) {u₁ u₂ : ℕ → ℝ}
    (h₁ : ∀ n < T, n ≠ p → n ≠ q → u₁ n = 0) (h₂ : ∀ n < T, n ≠ p → n ≠ q → u₂ n = 0) (ω : ℝ) :
    hat T u₁ ω * conj (hat T u₂ ω) =
      ⟨u₁ p * u₂ p + u₁ q * u₂ q + (u₁ p * u₂ q + u₁ q * u₂ p) * Real.cos (ω * (q - p : ℕ)),
        (u₁ p * u₂ q - u₁ q * u₂ p) * Real.sin (ω * (q - p : ℕ))⟩ := by
  have c : ∀ u : ℕ → ℝ, (∀ n < T, n ≠ p → n ≠ q → u n = 0) →
      cosSum T u ω = u p * Real.cos (ω * p) + u q * Real.cos (ω * q) := fun u hu =>
    sum_two hpq hq fun n h0 h1 h2 => by rw [hu n h0 h1 h2, zero_mul]
  have s : ∀ u : ℕ → ℝ, (∀ n < T, n ≠ p → n ≠ q → u n = 0) →
      sinSum T u ω = u p * Real.sin (ω * p) + u q * Real.sin (ω * q) := fun u hu =>
    sum_two hpq hq fun n h0 h1 h2 => by rw [hu n h0 h1 h2, zero_mul]
  have a := Real.cos_sq_add_sin_sq (ω * p)
  have b := Real.cos_sq_add_sin_sq (ω * q)
  rw [Nat.cast_sub hpq.le, mul_sub, Real.cos_sub, Real.sin_sub, hat_eq, hat_eq, c u₁ h₁, c u₂ h₂,
    s u₁ h₁, s u₂ h₂]
  apply Complex.ext <;> simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  · linear_combination u₁ p * u₂ p * a + u₁ q * u₂ q * b
  · ring

/-- The vectors `cos θ e_p + sin θ e_q` and `-sin θ e_p + cos θ e_q` satisfy the hypothesis if
`sin 2θ ≠ 0`. So there are such vectors for all `p < q < T`. -/
theorem twoTokens_of_angle {T p q : ℕ} (hpq : p < q) (hq : q < T) {θ : ℝ}
    (hθ : Real.sin (2 * θ) ≠ 0) :
    TwoTokens T p q (fun n => if n = p then Real.cos θ else if n = q then Real.sin θ else 0)
      (fun n => if n = p then -Real.sin θ else if n = q then Real.cos θ else 0) := by
  have hc : Real.cos θ ≠ 0 := fun h => hθ (by rw [Real.sin_two_mul, h, mul_zero])
  have hs : Real.sin θ ≠ 0 := fun h => hθ (by rw [Real.sin_two_mul, h, mul_zero, zero_mul])
  have key : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 → ∀ m, ∃ n < T, n ≠ m ∧
      (if n = p then x else if n = q then y else 0) ≠ 0 := fun x y hx hy m => by
    by_cases hm : m = p
    · exact ⟨q, hq, by omega, by simpa [hpq.ne'] using hy⟩
    · exact ⟨p, hpq.trans hq, fun h => hm h.symm, by simpa using hx⟩
  refine ⟨hpq, hq, fun n _ h1 h2 => by simp [h1, h2], fun n _ h1 h2 => by simp [h1, h2], ?_, ?_, ?_,
    key _ _ hc hs, key _ _ (neg_ne_zero.2 hs) hc⟩
  · rw [sum_two hpq hq fun n _ h1 h2 => by simp [h1, h2]]
    simp [hpq.ne']
  · rw [sum_two hpq hq fun n _ h1 h2 => by simp [h1, h2]]
    simp [hpq.ne']
  · rw [sum_two hpq hq fun n _ h1 h2 => by simp [h1, h2]]
    simp [hpq.ne']
    ring

/-- The formula in the proof of Proposition 9.3: `û₁(ω) conj û₂(ω) = C cos(ωd) ± i sin(ωd)`, where
`C = ± cos 2θ` has an absolute value below `1`. -/
lemma TwoTokens.hat_mul_conj {T p q : ℕ} {u₁ u₂ : ℕ → ℝ} (h : TwoTokens T p q u₁ u₂) :
    ∃ C s : ℝ, C ^ 2 < 1 ∧ s ^ 2 = 1 ∧ ∀ ω : ℝ, hat T u₁ ω * conj (hat T u₂ ω) =
      ⟨C * Real.cos (ω * (q - p : ℕ)), s * Real.sin (ω * (q - p : ℕ))⟩ := by
  have n1 := h.norm₁
  have n2 := h.norm₂
  have o := h.orthogonal
  rw [sum_two h.lt h.lt_length fun n a b c => by rw [h.zero₁ n a b c]; ring] at n1
  rw [sum_two h.lt h.lt_length fun n a b c => by rw [h.zero₂ n a b c]; ring] at n2
  rw [sum_two h.lt h.lt_length fun n a b c => by rw [h.zero₁ n a b c]; ring] at o
  -- a vector that does not sit on `q` alone has an entry at `p`
  have hp : ∀ u : ℕ → ℝ, (∀ n < T, n ≠ p → n ≠ q → u n = 0) →
      (∀ m, ∃ n < T, n ≠ m ∧ u n ≠ 0) → u p ≠ 0 := fun u hu hs h0 => by
    obtain ⟨n, hn, h1, h2⟩ := hs q
    rcases eq_or_ne n p with rfl | h3
    exacts [h2 h0, h2 (hu n hn h3 h1)]
  have hac := mul_ne_zero (hp u₁ h.zero₁ h.spread₁) (hp u₂ h.zero₂ h.spread₂)
  refine ⟨u₁ p * u₂ q + u₁ q * u₂ p, u₁ p * u₂ q - u₁ q * u₂ p, ?_, ?_, fun ω => ?_⟩
  · have : 0 < (u₁ p * u₂ p) ^ 2 := by positivity
    have e : (u₁ p * u₂ q + u₁ q * u₂ p) ^ 2 = 1 - 4 * (u₁ p * u₂ p) ^ 2 := by
      linear_combination (u₂ p ^ 2 + u₂ q ^ 2) * n1 + n2
        + (3 * (u₁ p * u₂ p) - u₁ q * u₂ q) * o
    linarith
  · linear_combination (u₂ p ^ 2 + u₂ q ^ 2) * n1 + n2 - (u₁ p * u₂ p + u₁ q * u₂ q) * o
  · rw [hat_mul_conj_aux h.lt h.lt_length h.zero₁ h.zero₂, o, zero_add]

lemma norm_sq_of_form {z w : ℂ} {C s x : ℝ} (hs : s ^ 2 = 1)
    (h : z * conj w = ⟨C * Real.cos x, s * Real.sin x⟩) :
    ‖z * w‖ ^ 2 = 1 - (1 - C ^ 2) * Real.cos x ^ 2 := by
  have e : ‖z * w‖ = ‖z * conj w‖ := by rw [norm_mul, norm_mul, Complex.norm_conj]
  rw [e, h, Complex.sq_norm, Complex.normSq_mk]
  linear_combination Real.sin x ^ 2 * hs + Real.sin_sq_add_cos_sq x

lemma ne_zero_of_form {z w : ℂ} {C s x : ℝ} (hs : s ^ 2 = 1)
    (h : z * conj w = ⟨C * Real.cos x, s * Real.sin x⟩)
    (hp : 0 < 1 - (1 - C ^ 2) * |Real.cos x| ^ 2) : z * w ≠ 0 := fun h0 => by
  rw [sq_abs, ← norm_sq_of_form hs h, h0, norm_zero] at hp
  norm_num at hp

/-- With `C` and `s` as in `TwoTokens.hat_mul_conj`, the phases miss `π/2` by the arcsine of
`|C cos(ωd)| / √(1 - (1 - C²) cos²(ωd))`. -/
lemma miss_of_form {z w : ℂ} {C s x : ℝ} (hs : s ^ 2 = 1)
    (h : z * conj w = ⟨C * Real.cos x, s * Real.sin x⟩) :
    |angle z w - Real.pi / 2| =
      Real.arcsin (|C| * |Real.cos x| / √(1 - (1 - C ^ 2) * |Real.cos x| ^ 2)) := by
  rw [abs_angle_sub, h, ← abs_mul, sq_abs, ← norm_sq_of_form hs h, Real.sqrt_sq (norm_nonneg _)]

/-- The product at `ω'` is at least the product at `ω` exactly if `|cos(ω'd)| ≤ |cos(ωd)|`. -/
lemma TwoTokens.norm_le_iff {T p q : ℕ} {u₁ u₂ : ℕ → ℝ} (h : TwoTokens T p q u₁ u₂) (ω ω' : ℝ) :
    ‖hat T u₁ ω * hat T u₂ ω‖ ≤ ‖hat T u₁ ω' * hat T u₂ ω'‖ ↔
      |Real.cos (ω' * (q - p : ℕ))| ≤ |Real.cos (ω * (q - p : ℕ))| := by
  obtain ⟨C, s, hC, hs, hf⟩ := h.hat_mul_conj
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_of_form hs (hf ω),
    norm_sq_of_form hs (hf ω'), ← sq_le_sq, sub_le_sub_iff_left]
  exact mul_le_mul_iff_right₀ (sub_pos.2 hC)

/-- **Proposition 9.3 (Two tokens), part (i).** Let `u₁`, `u₂` be orthonormal real vectors that
vanish outside two positions `p < q`, neither of them on one position alone, and let `d = q - p`.
* Among the real frequencies `0 < ω < π` the product `|û₁(ω) û₂(ω)|` is largest exactly where
  `cos(ωd) = 0`.
* There the product is `1`, and the phases of `û₁` and `û₂` differ by `π/2`.
* These frequencies are the `d` numbers `(2m+1)π/(2d)` with `m = 0, …, d-1`, so there is at least
  one for every `d ≥ 1`. -/
theorem two_tokens_real {T p q : ℕ} {u₁ u₂ : ℕ → ℝ} (h : TwoTokens T p q u₁ u₂) :
    (∀ ω ∈ Set.Ioo 0 Real.pi,
      IsMaxOn (fun ω => ‖hat T u₁ ω * hat T u₂ ω‖) (Set.Ioo 0 Real.pi) ω ↔
        Real.cos (ω * (q - p : ℕ)) = 0) ∧
    (∀ ω, Real.cos (ω * (q - p : ℕ)) = 0 →
      ‖hat T u₁ ω * hat T u₂ ω‖ = 1 ∧ angle (hat T u₁ ω) (hat T u₂ ω) = Real.pi / 2) ∧
    ∀ ω, ω ∈ Set.Ioo 0 Real.pi ∧ Real.cos (ω * (q - p : ℕ)) = 0 ↔
      ∃ m < q - p, ω = (2 * m + 1) * Real.pi / (2 * (q - p : ℕ)) := by
  have hd : 0 < q - p := Nat.sub_pos_of_lt h.lt
  have hd' : (0 : ℝ) < (q - p : ℕ) := by exact_mod_cast hd
  have h3 : ∀ ω, ω ∈ Set.Ioo 0 Real.pi ∧ Real.cos (ω * (q - p : ℕ)) = 0 ↔
      ∃ m < q - p, ω = (2 * m + 1) * Real.pi / (2 * (q - p : ℕ)) := fun ω => by
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h2
      have a : (0 : ℝ) < 2 * k + 1 := by
        have : 0 < (2 * k + 1) * Real.pi / 2 := hk ▸ mul_pos h0 hd'
        have : 0 < (2 * k + 1) * Real.pi := by linarith
        exact pos_of_mul_pos_left this Real.pi_pos.le
      have b : (2 * k + 1 : ℝ) < 2 * (q - p : ℕ) := by
        have : (2 * k + 1) * Real.pi / 2 < Real.pi * (q - p : ℕ) :=
          hk ▸ mul_lt_mul_of_pos_right h1 hd'
        refine lt_of_mul_lt_mul_right ?_ Real.pi_pos.le
        linarith
      have a' : 0 < 2 * k + 1 := by exact_mod_cast a
      have b' : 2 * k + 1 < 2 * ((q - p : ℕ) : ℤ) := by exact_mod_cast b
      lift k to ℕ using by omega
      refine ⟨k, by omega, ?_⟩
      rw [eq_div_iff (by positivity)]
      push_cast at hk
      linear_combination 2 * hk
    · rintro ⟨m, hm, rfl⟩
      have hm' : (m : ℝ) + 1 ≤ (q - p : ℕ) := by exact_mod_cast hm
      refine ⟨⟨by positivity, ?_⟩, Real.cos_eq_zero_iff.2 ⟨m, ?_⟩⟩
      · rw [div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      · push_cast
        field_simp
  refine ⟨fun ω _ => ?_, fun ω h0 => ?_, h3⟩
  · rw [isMaxOn_iff]
    simp only [h.norm_le_iff]
    constructor
    · intro hmax
      obtain ⟨h1, h2⟩ := (h3 _).2 ⟨0, hd, rfl⟩
      have h4 := hmax _ h1
      rw [h2, abs_zero] at h4
      exact abs_eq_zero.1 (le_antisymm h4 (abs_nonneg _))
    · intro h0 ω' _
      rw [h0, abs_zero]
      exact abs_nonneg _
  · obtain ⟨C, s, -, hs, hf⟩ := h.hat_mul_conj
    have h1 := norm_sq_of_form hs (hf ω)
    have h2 := miss_of_form hs (hf ω)
    rw [h0] at h1 h2
    refine ⟨(sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h1]; ring), ?_⟩
    rw [abs_zero, mul_zero, zero_div, Real.arcsin_zero, abs_eq_zero] at h2
    linarith

/-! ### The discrete frequencies -/

/-- The distance of the paper's case list, as a function of `T' = T/gcd(d,T)`: `0` if `4` divides
`T'`, `π/T'` if `T'` is even and `4` does not divide it, and `π/(2T')` if `T'` is odd. -/
noncomputable def gap (t : ℕ) : ℝ :=
  if 4 ∣ t then 0 else if 2 ∣ t then Real.pi / t else Real.pi / (2 * t)

lemma gap_nonneg (t : ℕ) : 0 ≤ gap t := by
  rw [gap]; split_ifs <;> positivity

lemma gap_le {t : ℕ} (ht : 0 < t) : gap t ≤ Real.pi / 2 := by
  have h1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rw [gap]
  split_ifs with h4 h2
  · positivity
  · have : (2 : ℝ) ≤ t := by exact_mod_cast Nat.le_of_dvd ht h2
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) this
  · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)

/-- `gap t` in units of `π/(2t)`. -/
def gapInt (t : ℕ) : ℤ := if 4 ∣ t then 0 else if 2 ∣ t then 2 else 1

lemma gap_eq {t : ℕ} (ht : 0 < t) : gap t = gapInt t * (Real.pi / (2 * t)) := by
  rw [gap, gapInt]
  split_ifs
  · simp
  · push_cast; field_simp
  · simp

/-- The parity of `4x - (2m+1)t` gives a lower bound for its absolute value. -/
lemma gapInt_le (t : ℕ) (x m : ℤ) : gapInt t ≤ |4 * x - (2 * m + 1) * t| := by
  rw [gapInt]
  split_ifs with h4 h2
  · exact abs_nonneg _
  · obtain ⟨s, hs⟩ : ∃ s : ℤ, (t : ℤ) = 4 * s + 2 := ⟨t / 4, by omega⟩
    have e : 4 * x - (2 * m + 1) * (t : ℤ) = 4 * (x - 2 * m * s - m - s) - 2 := by rw [hs]; ring
    rw [e, le_abs]; omega
  · obtain ⟨s, hs⟩ : ∃ s : ℤ, (t : ℤ) = 2 * s + 1 := ⟨t / 2, by omega⟩
    have e : 4 * x - (2 * m + 1) * (t : ℤ) = 2 * (2 * x - 2 * m * s - m - s) - 1 := by
      rw [hs]; ring
    rw [e, le_abs]; omega

/-- The lower bound is attained for a multiple `x` of any number `d` that is coprime to `t`. -/
lemma exists_eq_gapInt {d t : ℕ} (h : Nat.Coprime d t) :
    ∃ j m : ℤ, |4 * (j * d) - (2 * m + 1) * t| = gapInt t := by
  rw [gapInt]
  split_ifs with h4 h2
  · obtain ⟨s, rfl⟩ := h4
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 h
    push_cast at hab
    refine ⟨a * s, -(2 * b * s), abs_eq_zero.2 ?_⟩
    push_cast
    linear_combination 4 * s * hab
  · obtain ⟨s, rfl⟩ := h2
    obtain ⟨r, rfl⟩ : Odd s := by
      rw [← Nat.not_even_iff_odd]; rintro ⟨r, rfl⟩; exact h4 ⟨r, by ring⟩
    have hc : Nat.Coprime (2 * d) (2 * r + 1) :=
      Nat.Coprime.mul_left (Nat.coprime_two_left.2 ⟨r, rfl⟩) h.coprime_mul_left_right
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hc
    push_cast at hab
    refine ⟨a, a * d + b * r - 1, ?_⟩
    rw [show (4 * (a * d) - (2 * (a * d + b * r - 1) + 1) * ((2 * (2 * r + 1) : ℕ) : ℤ)) = 2 by
      push_cast; linear_combination (2 - 2 * (2 * r + 1)) * hab]
    rfl
  · obtain ⟨r, rfl⟩ : Odd t := by
      rw [← Nat.not_even_iff_odd]; rintro ⟨r, rfl⟩; exact h2 ⟨r, by ring⟩
    have hc : Nat.Coprime (4 * d) (2 * r + 1) :=
      Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 ⟨r, rfl⟩)) h
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hc
    push_cast at hab
    refine ⟨a, 2 * (a * d) + b * r - 1, ?_⟩
    rw [show (4 * (a * d) - (2 * (2 * (a * d) + b * r - 1) + 1) * ((2 * r + 1 : ℕ) : ℤ)) = 1 by
      push_cast; linear_combination (1 - (2 * r + 1)) * hab]
    rfl

/-- The lower bound is attained with `0 < j < T/2` for `T = T' g`. The values `j` and `T - j` give
the same distance, and `j = 0` and `j = T/2` do not give the least one if `T' > 2`. -/
lemma exists_eq_gapInt_lt {d t g : ℕ} (h : Nat.Coprime d t) (hT : 3 ≤ t * g) :
    ∃ j : ℕ, 0 < j ∧ 2 * j < t * g ∧
      ∃ m : ℤ, |4 * ((j : ℤ) * d) - (2 * m + 1) * t| = gapInt t := by
  have ht : 0 < t := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hT; omega
  obtain h3 | h3 := lt_or_ge t 3
  · obtain rfl | rfl : t = 1 ∨ t = 2 := by omega
    · refine ⟨1, one_pos, by omega, 2 * d, ?_⟩
      rw [show 4 * (((1 : ℕ) : ℤ) * d) - (2 * (2 * d) + 1) * ((1 : ℕ) : ℤ) = -1 by
        push_cast; ring]
      rfl
    · refine ⟨1, one_pos, by omega, d, ?_⟩
      rw [show 4 * (((1 : ℕ) : ℤ) * d) - (2 * d + 1) * ((2 : ℕ) : ℤ) = -2 by push_cast; ring]
      rfl
  obtain ⟨j₀, m₀, h0⟩ := exists_eq_gapInt h
  -- an odd multiple of `T'` is too large
  have big : ∀ x : ℤ, |(2 * x + 1) * (t : ℤ)| ≠ gapInt t := fun x hx => by
    have h1 : gapInt t ≤ 2 := by rw [gapInt]; split_ifs <;> norm_num
    have h2 : 1 ≤ |2 * x + 1| := Int.one_le_abs (by omega)
    have h4 : (3 : ℤ) ≤ |(t : ℤ)| := by
      rw [abs_of_pos (by exact_mod_cast ht)]; exact_mod_cast h3
    rw [abs_mul] at hx
    nlinarith
  have hT0 : (0 : ℤ) < (t * g : ℕ) := by omega
  have e := Int.emod_add_mul_ediv j₀ (t * g : ℕ)
  have r0 := Int.emod_nonneg j₀ hT0.ne'
  have r1 := Int.emod_lt_of_pos j₀ hT0
  set k := j₀ / (t * g : ℕ)
  set r := j₀ % (t * g : ℕ)
  have h1 : 4 * (j₀ * d) - (2 * m₀ + 1) * t =
      4 * (r * d) - (2 * (m₀ - 2 * g * k * d) + 1) * t := by
    rw [← e]; push_cast; ring
  rw [h1] at h0
  generalize m₀ - 2 * g * k * d = m at h0
  clear_value r
  lift r to ℕ using r0
  have hr0 : r ≠ 0 := by
    rintro rfl
    refine big m ?_
    rw [← h0, ← abs_neg]; congr 1; push_cast; ring
  rcases lt_trichotomy (2 * r) (t * g) with hr | hr | hr
  · exact ⟨r, by omega, hr, m, h0⟩
  · exfalso
    have hr' : (2 * r : ℤ) = t * g := by exact_mod_cast hr
    refine big (m - g * d) ?_
    rw [← h0, ← abs_neg]; congr 1
    linear_combination (-2 * d : ℤ) * hr'
  · have hr1 : r < t * g := by exact_mod_cast r1
    refine ⟨t * g - r, by omega, by omega, 2 * g * d - m - 1, ?_⟩
    rw [← h0, ← abs_neg]; congr 1
    rw [Nat.cast_sub hr1.le]; push_cast; ring

/-- `d = d' g` and `T = T' g` with `g = gcd(d,T)` and coprime `d'`, `T'`. -/
lemma exists_reduced {T : ℕ} (hT : 0 < T) (d : ℕ) : ∃ d' t g : ℕ, Nat.Coprime d' t ∧ 0 < t ∧
    0 < g ∧ d = d' * g ∧ T = t * g ∧ T / Nat.gcd d T = t := by
  have hg : 0 < Nat.gcd d T := Nat.gcd_pos_of_pos_right _ hT
  obtain ⟨d', t, hc, hd, hT'⟩ := Nat.exists_coprime d T
  refine ⟨d', t, _, hc, Nat.pos_of_ne_zero fun h => ?_, hg, hd, hT', ?_⟩
  · rw [h, zero_mul] at hT'; omega
  · conv_lhs => enter [1]; rw [hT']
    exact Nat.mul_div_cancel t hg

/-- `ωd - (2m+1)π/2` in units of `π/(2T')`, for `d = d' g` and `T = T' g`. -/
lemma freq_mul_sub {d t g : ℕ} (ht : 0 < t) (hg : 0 < g) (j : ℕ) (m : ℤ) :
    freq (t * g) j * ((d * g : ℕ) : ℝ) - (2 * m + 1) * (Real.pi / 2) =
      ((4 * (j * d) - (2 * m + 1) * t : ℤ) : ℝ) * (Real.pi / (2 * t)) := by
  rw [freq]
  push_cast
  field_simp
  ring

/-- The case list in the proof of Proposition 9.3 (ii). As `j` runs over `0 < j < T/2`, the smallest
distance of `ωd = 2πjd/T` to an odd multiple of `π/2` is `gap (T / gcd(d,T))`. -/
theorem gap_isLeast {T : ℕ} (hT : 3 ≤ T) (d : ℕ) :
    IsLeast {x : ℝ | ∃ j : ℕ, 0 < j ∧ 2 * j < T ∧
        ∃ m : ℤ, x = |freq T j * d - (2 * m + 1) * (Real.pi / 2)|} (gap (T / Nat.gcd d T)) := by
  obtain ⟨d', t, g, hc, ht, hg, hd, hT', e⟩ := exists_reduced (T := T) (by omega) d
  rw [e, gap_eq ht]
  have hu : 0 < Real.pi / (2 * t) := by positivity
  have key : ∀ (j : ℕ) (m : ℤ), |freq T j * d - (2 * m + 1) * (Real.pi / 2)| =
      ((|4 * (j * d') - (2 * m + 1) * t| : ℤ) : ℝ) * (Real.pi / (2 * t)) := fun j m => by
    rw [hT', hd, freq_mul_sub ht hg, abs_mul, abs_of_pos hu, Int.cast_abs]
  constructor
  · obtain ⟨j, h0, h1, m, hm⟩ := exists_eq_gapInt_lt hc (hT' ▸ hT)
    exact ⟨j, h0, hT' ▸ h1, m, by rw [key, hm]⟩
  · rintro x ⟨j, -, -, m, rfl⟩
    rw [key]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast gapInt_le t (j * d') m) hu.le

/-- The end of the proof of Proposition 9.3 (ii). `T` divides `6d` exactly if `T' = T/gcd(d,T)` is
`1`, `2`, `3` or `6`. In all other cases the smallest distance is at most `π/10`, and in these four
cases it is at least `π/6`. -/
theorem gap_bound {T : ℕ} (hT : 0 < T) (d : ℕ) :
    (T ∣ 6 * d ↔ T / Nat.gcd d T ∈ ({1, 2, 3, 6} : Finset ℕ)) ∧
      (¬ T ∣ 6 * d → gap (T / Nat.gcd d T) ≤ Real.pi / 10) ∧
      (T ∣ 6 * d → Real.pi / 6 ≤ gap (T / Nat.gcd d T)) := by
  have hpi := Real.pi_pos
  obtain ⟨d', t, g, hc, ht, hg, hd, hT', e⟩ := exists_reduced hT d
  have h6 : T ∣ 6 * d ↔ t ∈ ({1, 2, 3, 6} : Finset ℕ) := by
    rw [hT', hd, ← mul_assoc, Nat.mul_dvd_mul_iff_right hg, hc.symm.dvd_mul_right,
      show ({1, 2, 3, 6} : Finset ℕ) = Nat.divisors 6 by decide +kernel, Nat.mem_divisors]
    simp
  rw [e, h6]
  simp only [mem_insert, mem_singleton]
  refine ⟨trivial, fun h => ?_, ?_⟩
  · rw [gap]
    split_ifs with h4 h2
    · positivity
    · have : (10 : ℝ) ≤ t := by exact_mod_cast (by omega : 10 ≤ t)
      exact div_le_div_of_nonneg_left hpi.le (by norm_num) this
    · have : (5 : ℝ) ≤ t := by exact_mod_cast (by omega : 5 ≤ t)
      exact div_le_div_of_nonneg_left hpi.le (by norm_num) (by linarith)
  · rintro (rfl | rfl | rfl | rfl) <;> norm_num [gap] <;> linarith

/-- Among the discrete frequencies `ω = 2πi/T` with `0 < i < T/2`, the product `|û₁(ω) û₂(ω)|` is
largest for `i = j`. -/
def LargestAt (T : ℕ) (u₁ u₂ : ℕ → ℝ) (j : ℕ) : Prop :=
  0 < j ∧ 2 * j < T ∧ ∀ i, 0 < i → 2 * i < T →
    ‖hat T u₁ (freq T i) * hat T u₂ (freq T i)‖ ≤ ‖hat T u₁ (freq T j) * hat T u₂ (freq T j)‖

/-- The smallest value of `|cos(ωd)|` at the discrete frequencies is `sin (gap (T / gcd(d,T)))`. -/
lemma abs_cos_isLeast {T : ℕ} (hT : 3 ≤ T) (d : ℕ) :
    IsLeast {y : ℝ | ∃ j : ℕ, 0 < j ∧ 2 * j < T ∧ y = |Real.cos (freq T j * d)|}
      (Real.sin (gap (T / Nat.gcd d T))) := by
  obtain ⟨⟨j₀, h0, h1, m₀, hm₀⟩, hle⟩ := gap_isLeast hT d
  have key : ∀ j, 0 < j → 2 * j < T →
      gap (T / Nat.gcd d T) ≤ Real.arcsin |Real.cos (freq T j * d)| := fun j h0 h1 => by
    obtain ⟨m, hm⟩ := (arcsin_abs_cos_isLeast (freq T j * d)).1
    exact hle ⟨j, h0, h1, m, hm⟩
  have hsin : ∀ j, Real.sin (Real.arcsin |Real.cos (freq T j * d)|) =
      |Real.cos (freq T j * d)| := fun j =>
    Real.sin_arcsin (by linarith [abs_nonneg (Real.cos (freq T j * d))]) (Real.abs_cos_le_one _)
  constructor
  · refine ⟨j₀, h0, h1, ?_⟩
    rw [le_antisymm (key j₀ h0 h1)
      (hm₀ ▸ (arcsin_abs_cos_isLeast (freq T j₀ * d)).2 ⟨m₀, rfl⟩), hsin]
  · rintro y ⟨j, h0, h1, rfl⟩
    have h2 := gap_nonneg (T / Nat.gcd d T)
    rw [← hsin]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (Real.arcsin_le_pi_div_two _) (key j h0 h1)

/-- A largest product exists for `T ≥ 3`, that is, if there is any frequency to choose from. -/
lemma TwoTokens.exists_largestAt {T p q : ℕ} {u₁ u₂ : ℕ → ℝ} (h : TwoTokens T p q u₁ u₂)
    (hT : 3 ≤ T) : ∃ j, LargestAt T u₁ u₂ j := by
  obtain ⟨⟨j, h0, h1, hj⟩, hle⟩ := abs_cos_isLeast hT (q - p)
  exact ⟨j, h0, h1, fun i hi hi' => (h.norm_le_iff _ _).2 (hj ▸ hle ⟨i, hi, hi', rfl⟩)⟩

/-- At the largest product `|cos(ωd)|` has its smallest value. -/
lemma TwoTokens.abs_cos_eq {T p q : ℕ} {u₁ u₂ : ℕ → ℝ} (h : TwoTokens T p q u₁ u₂) {j : ℕ}
    (hj : LargestAt T u₁ u₂ j) :
    |Real.cos (freq T j * (q - p : ℕ))| = Real.sin (gap (T / Nat.gcd (q - p) T)) := by
  obtain ⟨h0, h1, hmax⟩ := hj
  obtain ⟨⟨i, hi, hi', e⟩, hle⟩ := abs_cos_isLeast (T := T) (by omega) (q - p)
  exact le_antisymm (e ▸ (h.norm_le_iff _ _).1 (hmax i hi hi')) (hle ⟨j, h0, h1, rfl⟩)

/-- The bound in the proof of Proposition 9.3 (ii): at the largest product the phases miss `π/2` by
at most the distance `gap (T / gcd(d,T))` of the case list. -/
theorem two_tokens_gap {T p q : ℕ} {u₁ u₂ : ℕ → ℝ} (h : TwoTokens T p q u₁ u₂) {j : ℕ}
    (hj : LargestAt T u₁ u₂ j) :
    |angle (hat T u₁ (freq T j)) (hat T u₂ (freq T j)) - Real.pi / 2| ≤
      gap (T / Nat.gcd (q - p) T) := by
  obtain ⟨C, s, hC, hs, hf⟩ := h.hat_mul_conj
  have hy := h.abs_cos_eq hj
  have hy1 := Real.abs_cos_le_one (freq T j * (q - p : ℕ))
  have hy0 := abs_nonneg (Real.cos (freq T j * (q - p : ℕ)))
  have hT : 0 < T / Nat.gcd (q - p) T :=
    Nat.div_pos (Nat.gcd_le_right _ (by have := hj.2.1; omega))
      (Nat.gcd_pos_of_pos_right _ (by have := hj.2.1; omega))
  rw [miss_of_form hs (hf _), ← Real.arcsin_sin (x := gap (T / Nat.gcd (q - p) T))
    (by linarith [gap_nonneg (T / Nat.gcd (q - p) T), Real.pi_pos]) (gap_le hT), ← hy]
  set y := |Real.cos (freq T j * (q - p : ℕ))|
  refine Real.monotone_arcsin (div_le_of_le_mul₀ (Real.sqrt_nonneg _) hy0 ?_)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) hy0
  rw [sq_abs]
  nlinarith [mul_nonneg (sub_pos.2 hC).le (sub_nonneg.2 (pow_le_one₀ (n := 2) hy0 hy1))]

/-- **Proposition 9.3 (Two tokens), part (ii).** Let `u₁`, `u₂` be as in part (i), of length `T`,
and allow only the frequencies `ω = 2πj/T` with `0 < j < T/2`. If `T` does not divide `6d`, then
there is a `j` with the largest product `|û₁(ω) û₂(ω)|`. For every such `j` the product is not zero,
and the phases of `û₁(ω)` and `û₂(ω)` differ from `π/2` by at most `π/10`. -/
theorem two_tokens_discrete {T p q : ℕ} {u₁ u₂ : ℕ → ℝ} (h : TwoTokens T p q u₁ u₂)
    (hT : ¬ T ∣ 6 * (q - p)) :
    (∃ j, LargestAt T u₁ u₂ j) ∧ ∀ j, LargestAt T u₁ u₂ j →
      hat T u₁ (freq T j) * hat T u₂ (freq T j) ≠ 0 ∧
      |angle (hat T u₁ (freq T j)) (hat T u₂ (freq T j)) - Real.pi / 2| ≤ Real.pi / 10 := by
  have h0 : 0 < T := by have := h.lt_length; omega
  have h3 : 3 ≤ T := by
    by_contra h3
    obtain rfl | rfl : T = 1 ∨ T = 2 := by omega
    exacts [hT (one_dvd _), hT ⟨3 * (q - p), by ring⟩]
  have hgap := (gap_bound h0 (q - p)).2.1 hT
  refine ⟨h.exists_largestAt h3, fun j hj => ⟨?_, (two_tokens_gap h hj).trans hgap⟩⟩
  obtain ⟨C, s, hC, hs, hf⟩ := h.hat_mul_conj
  refine ne_zero_of_form hs (hf _) ?_
  have hy : |Real.cos (freq T j * (q - p : ℕ))| < 1 := by
    rw [h.abs_cos_eq hj, ← Real.sin_pi_div_two]
    have := gap_nonneg (T / Nat.gcd (q - p) T)
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl
      (by linarith [Real.pi_pos])
  have := pow_lt_one₀ (abs_nonneg _) hy two_ne_zero
  nlinarith [sq_nonneg C, sq_nonneg |Real.cos (freq T j * (q - p : ℕ))|]

/-- The bound `gap (T / gcd(d,T))` is best possible for all `p < q < T` and `T ≥ 3`: for every
`ε > 0` there are two vectors for which the phases miss `π/2` by more than this bound minus `ε` at
the largest product. -/
theorem two_tokens_sharp {T p q : ℕ} (hT : 3 ≤ T) (hpq : p < q) (hq : q < T) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ u₁ u₂ : ℕ → ℝ, TwoTokens T p q u₁ u₂ ∧ (∃ j, LargestAt T u₁ u₂ j) ∧
      ∀ j, LargestAt T u₁ u₂ j → hat T u₁ (freq T j) * hat T u₂ (freq T j) ≠ 0 ∧
        gap (T / Nat.gcd (q - p) T) - ε <
          |angle (hat T u₁ (freq T j)) (hat T u₂ (freq T j)) - Real.pi / 2| := by
  set g := gap (T / Nat.gcd (q - p) T) with hg
  have hT' : 0 < T / Nat.gcd (q - p) T :=
    Nat.div_pos (Nat.gcd_le_right _ (by omega)) (Nat.gcd_pos_of_pos_right _ (by omega))
  have hg0 : 0 ≤ g := gap_nonneg _
  have hy0 : 0 ≤ Real.sin g := Real.sin_nonneg_of_nonneg_of_le_pi hg0
    ((gap_le hT').trans (by linarith [Real.pi_pos]))
  have hy1 := Real.sin_le_one g
  -- the miss as a function of the angle `θ` between `u₁` and `e_p`
  let F : ℝ → ℝ := fun θ => Real.arcsin (|Real.cos (2 * θ)| * Real.sin g /
    √(1 - (1 - Real.cos (2 * θ) ^ 2) * Real.sin g ^ 2))
  have hF : ContinuousAt F 0 := by
    refine Real.continuous_arcsin.continuousAt.comp
      (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
    simp
  have hF0 : F 0 = g := by
    simp only [F, mul_zero, Real.cos_zero, abs_one, one_pow, sub_self, zero_mul, sub_zero,
      Real.sqrt_one, div_one, one_mul]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (gap_le hT')
  have h1 : ∀ᶠ θ in nhdsWithin 0 (Set.Ioi 0), g - ε < F θ :=
    (hF.eventually_const_lt (by rw [hF0]; linarith)).filter_mono nhdsWithin_le_nhds
  obtain ⟨θ, hθ, h2, h3⟩ :=
    (h1.and (Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 4 by positivity))).exists
  have hs : 0 < Real.sin (2 * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos (2 * θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have H := twoTokens_of_angle hpq hq hs.ne'
  refine ⟨_, _, H, H.exists_largestAt hT, fun j hj => ?_⟩
  have hf := hat_mul_conj_aux hpq hq H.zero₁ H.zero₂ (freq T j)
  simp only [ite_true, hpq.ne', ite_false] at hf
  rw [show Real.cos θ * -Real.sin θ + Real.sin θ * Real.cos θ = 0 by ring, zero_add,
    show Real.cos θ * Real.cos θ + Real.sin θ * -Real.sin θ = Real.cos (2 * θ) by
      rw [Real.cos_two_mul']; ring,
    show Real.cos θ * Real.cos θ - Real.sin θ * -Real.sin θ = 1 by
      linear_combination Real.cos_sq_add_sin_sq θ] at hf
  have hy := H.abs_cos_eq hj
  constructor
  · refine ne_zero_of_form (one_pow 2) hf ?_
    rw [hy, ← hg]
    have : 0 < Real.cos (2 * θ) ^ 2 := by positivity
    nlinarith [mul_nonneg (sub_nonneg.2 (Real.cos_sq_le_one (2 * θ)))
      (sub_nonneg.2 (pow_le_one₀ (n := 2) hy0 hy1))]
  · rw [miss_of_form (one_pow 2) hf, hy]
    exact hθ

/-- The condition on `6d` in Proposition 9.3 (ii) is needed, in every case that it excludes: if `T`
divides `6d` and `T ≥ 3`, there are two vectors for which the phases miss `π/2` by more than `π/10`
at the largest product. -/
theorem two_tokens_excluded {T p q : ℕ} (hT : 3 ≤ T) (hpq : p < q) (hq : q < T)
    (h : T ∣ 6 * (q - p)) :
    ∃ u₁ u₂ : ℕ → ℝ, TwoTokens T p q u₁ u₂ ∧ (∃ j, LargestAt T u₁ u₂ j) ∧
      ∀ j, LargestAt T u₁ u₂ j → hat T u₁ (freq T j) * hat T u₂ (freq T j) ≠ 0 ∧
        Real.pi / 10 < |angle (hat T u₁ (freq T j)) (hat T u₂ (freq T j)) - Real.pi / 2| := by
  have hpi := Real.pi_pos
  obtain ⟨u₁, u₂, h1, h2, h3⟩ :=
    two_tokens_sharp hT hpq hq (show 0 < Real.pi / 6 - Real.pi / 10 by linarith)
  have h4 := (gap_bound (by omega) (q - p)).2.2 h
  exact ⟨u₁, u₂, h1, h2, fun j hj => ⟨(h3 j hj).1, by linarith [(h3 j hj).2]⟩⟩

/-- The number `π/10` in Proposition 9.3 (ii) cannot be replaced by a smaller one: for `T = 5` and
`d = 1` the phases can miss `π/2` by almost `π/10`. -/
theorem two_tokens_five {ε : ℝ} (hε : 0 < ε) :
    ∃ u₁ u₂ : ℕ → ℝ, TwoTokens 5 0 1 u₁ u₂ ∧ (∃ j, LargestAt 5 u₁ u₂ j) ∧
      ∀ j, LargestAt 5 u₁ u₂ j → hat 5 u₁ (freq 5 j) * hat 5 u₂ (freq 5 j) ≠ 0 ∧
        Real.pi / 10 - ε < |angle (hat 5 u₁ (freq 5 j)) (hat 5 u₂ (freq 5 j)) - Real.pi / 2| := by
  have h : gap (5 / Nat.gcd (1 - 0) 5) = Real.pi / 10 := by norm_num [gap]
  exact h ▸ two_tokens_sharp (T := 5) (p := 0) (q := 1) (by norm_num) (by norm_num) (by norm_num) hε

end ThreeModels
