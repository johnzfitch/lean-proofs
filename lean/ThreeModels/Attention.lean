/-
"Three Models, One Forcing", Section 9: the RoPE quadrature fingerprint (Proposition 9.1) and the
mathematical content of the ALiBi fingerprint (Proposition 9.2).

A real sequence whose Fourier spectrum is supported at `±ω` is `u(n) = 2 Re(c e^{iωn})`, where `c`
is the coefficient at `ω`. Two such sequences with coefficients of equal modulus and phase
difference `±π/2` are the coordinates of one point that rotates with the angle `ωn`.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

namespace ThreeModels

open Complex Filter Topology

/-- The real sequence with the Fourier coefficients `c` at `ω` and `conj c` at `-ω`:
`u(n) = c e^{iωn} + conj c e^{-iωn} = 2 Re(c e^{iωn})`. -/
noncomputable def mode (ω : ℝ) (c : ℂ) (n : ℤ) : ℝ := 2 * (c * exp (ω * n * I)).re

lemma mode_eq (ω : ℝ) (c : ℂ) (n : ℤ) : mode ω c n = 2 * ‖c‖ * Real.cos (ω * n + arg c) := by
  have h : c * exp (ω * n * I) = ‖c‖ * exp (((ω * n + arg c : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I c]
    rw [mul_assoc, ← exp_add]
    congr 2; push_cast; ring
  rw [mode, h, re_ofReal_mul, exp_ofReal_mul_I_re]
  ring

/-- **Proposition 9.1 (RoPE quadrature fingerprint).** Let `u₁`, `u₂` be real sequences with Fourier
spectra supported at `±ω`, `0 < ω < π`, with coefficients `c₁`, `c₂` of equal modulus, not zero, and
`arg c₂ - arg c₁ ≡ ε π/2` modulo `2π`, `ε = ±1`. Then `u₁(n) = a cos(ωn+φ)` and
`u₂(n) = -ε a sin(ωn+φ)`; the shift `n ↦ n+m` acts on `(u₁,u₂)` by the rotation through `ε ω m`; the
span of `u₁`, `u₂` has dimension two; and `u₁ - ε i u₂` is a multiple of the character
`n ↦ e^{iωn}`. -/
theorem rope_quadrature {ω : ℝ} (h1 : 0 < ω) (h2 : ω < Real.pi) {c₁ c₂ : ℂ} (h0 : c₁ ≠ 0)
    (hn : ‖c₂‖ = ‖c₁‖) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (ha : ((arg c₂ - arg c₁ : ℝ) : Real.Angle) = ((ε * (Real.pi / 2) : ℝ) : Real.Angle)) :
    (∃ a φ : ℝ, 0 < a ∧ ∀ n : ℤ, mode ω c₁ n = a * Real.cos (ω * n + φ) ∧
      mode ω c₂ n = -ε * a * Real.sin (ω * n + φ)) ∧
    (∀ m n : ℤ,
      mode ω c₁ (n + m) = Real.cos (ε * (ω * m)) * mode ω c₁ n +
        Real.sin (ε * (ω * m)) * mode ω c₂ n ∧
      mode ω c₂ (n + m) = -Real.sin (ε * (ω * m)) * mode ω c₁ n +
        Real.cos (ε * (ω * m)) * mode ω c₂ n) ∧
    LinearIndependent ℝ ![mode ω c₁, mode ω c₂] ∧
    ∃ C : ℂ, C ≠ 0 ∧ ∀ n : ℤ,
      (mode ω c₁ n : ℂ) - ε * I * mode ω c₂ n = C * exp (ω * n * I) := by
  set a : ℝ := 2 * ‖c₁‖ with hadef
  set φ : ℝ := arg c₁ with hφ
  have ha0 : 0 < a := by have := norm_pos_iff.2 h0; positivity
  have e1 : ∀ n : ℤ, mode ω c₁ n = a * Real.cos (ω * n + φ) := fun n => mode_eq ω c₁ n
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have e2 : ∀ n : ℤ, mode ω c₂ n = -ε * a * Real.sin (ω * n + φ) := fun n => by
    rw [mode_eq, hn, ← hadef]
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ha
    have h3 : ω * n + arg c₂ = (ω * n + φ + ε * (Real.pi / 2)) + k * (2 * Real.pi) := by
      linear_combination hk
    rw [h3, Real.cos_add_int_mul_two_pi]
    rcases hε with h | h <;> rw [h]
    · rw [one_mul, Real.cos_add_pi_div_two]; ring
    · rw [neg_one_mul, ← sub_eq_add_neg, Real.cos_sub_pi_div_two]; ring
  have hcos : ∀ x, Real.cos (ε * x) = Real.cos x := fun x => by
    rcases hε with h | h <;> rw [h]
    · rw [one_mul]
    · rw [neg_one_mul, Real.cos_neg]
  have hsin : ∀ x, Real.sin (ε * x) = ε * Real.sin x := fun x => by
    rcases hε with h | h <;> rw [h]
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, Real.sin_neg]; ring
  refine ⟨⟨a, φ, ha0, fun n => ⟨e1 n, e2 n⟩⟩, fun m n => ?_, ?_, a * exp (φ * I),
    mul_ne_zero (ofReal_ne_zero.2 ha0.ne') (exp_ne_zero _), fun n => ?_⟩
  · have h3 : ω * ((n + m : ℤ) : ℝ) + φ = (ω * n + φ) + ω * m := by push_cast; ring
    rw [e1, e2, e1, e2, h3, hcos, hsin, Real.cos_add (ω * n + φ), Real.sin_add (ω * n + φ)]
    generalize Real.sin (ω * n + φ) = x
    generalize Real.cos (ω * n + φ) = y
    constructor
    · linear_combination a * x * Real.sin (ω * m) * hε2
    · ring
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have h4 : ∀ n : ℤ, s * Real.cos (ω * n + φ) - ε * t * Real.sin (ω * n + φ) = 0 := fun n => by
      have h5 := congrFun hst n
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, e1, e2] at h5
      refine (mul_eq_zero.1 (?_ : a * _ = 0)).resolve_left ha0.ne'
      linear_combination h5
    have h5 := h4 0
    have h6 := h4 1
    simp only [Int.cast_zero, mul_zero, zero_add, Int.cast_one, mul_one] at h5 h6
    rw [Real.cos_add, Real.sin_add] at h6
    have hs : Real.sin ω ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
    have h7 : Real.sin ω * (s * Real.sin φ + ε * t * Real.cos φ) = 0 := by
      linear_combination Real.cos ω * h5 - h6
    have h8 := (mul_eq_zero.1 h7).resolve_left hs
    have h9 := Real.sin_sq_add_cos_sq φ
    have h10 : s = 0 := by
      linear_combination -s * h9 + Real.cos φ * h5 + Real.sin φ * h8
    have h11 : ε * t = 0 := by
      linear_combination -(ε * t) * h9 + Real.cos φ * h8 - Real.sin φ * h5
    refine ⟨h10, ?_⟩
    linear_combination ε * h11 - t * hε2
  · have h3 : exp (φ * I) * exp (ω * n * I) = exp (((ω * n + φ : ℝ) : ℂ) * I) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [mul_assoc (a : ℂ), h3, exp_mul_I, ← ofReal_cos, ← ofReal_sin, e1, e2]
    have h4 : (ε : ℂ) * ε = 1 := by exact_mod_cast hε2
    push_cast
    linear_combination (a : ℂ) * sin (ω * n + φ) * I * h4

/-- **Proposition 9.2, the mathematical content**: if `log p(d) = α - λd + o(1)` for a positive
displacement profile `p`, then `p(d) e^{λd} → e^α`, and the shift `d ↦ d+m` acts in the limit by the
character `m ↦ e^{-λm}` of the translation semigroup: `p(d+m)/p(d) → e^{-λm}`. For a finite profile
the statement is only approximate. -/
theorem alibi_character {p : ℕ → ℝ} (hp : ∀ d, 0 < p d) {α l : ℝ}
    (h : Tendsto (fun d => Real.log (p d) - (α - l * d)) atTop (𝓝 0)) :
    Tendsto (fun d => p d * Real.exp (l * d)) atTop (𝓝 (Real.exp α)) ∧
    ∀ m : ℕ, Tendsto (fun d => p (d + m) / p d) atTop (𝓝 (Real.exp (-(l * m)))) := by
  constructor
  · have h1 := (Real.continuous_exp.tendsto _).comp (h.add_const α)
    rw [zero_add] at h1
    refine h1.congr fun d => ?_
    simp only [Function.comp_apply]
    rw [show Real.log (p d) - (α - l * d) + α = Real.log (p d) + l * d by ring, Real.exp_add,
      Real.exp_log (hp d)]
  · intro m
    have h1 := (h.comp (tendsto_add_atTop_nat m)).sub h
    have h2 := (Real.continuous_exp.tendsto _).comp (h1.add_const (-(l * m)))
    rw [sub_zero, zero_add] at h2
    refine h2.congr fun d => ?_
    simp only [Function.comp_apply]
    rw [← Real.exp_log (hp (d + m)), ← Real.exp_log (hp d), ← Real.exp_sub, Real.log_exp,
      Real.log_exp]
    congr 1; push_cast; ring

end ThreeModels
