/-
"Spectral Foundations of the Bridge Theorem" (supplement to "The Measure Deformation Bridge"),
Remark 3.1: operators on modular forms that are not intertwiners and shift the weight by `1/2`.

The remark is about intertwiners only, and says that the multiplication by `y^{1/2} conj θ` is not
one. Before the correction of 25 December 2026 it said that all "canonical" operators on modular and
Maass forms arise as intertwiners. An intertwiner takes weight `k` only to weights in
`(k + 2ℤ) ∪ (-k + 2ℤ)`, see `NoOther.lean`. The multiplication by a fixed modular form is an operator on modular forms and not
an intertwiner. It shifts the weight by the weight of the fixed form.

* `mul_slash`: `(GF)|_{j+k} γ = (G|_j γ) (F|_k γ)` for all real `j` and `k`.
* `theta_S`, `theta_T_sq`: the theta function `θ(τ) = ∑ e^{πi n² τ}` has weight `1/2` for the
  matrices `S = (0, -1; 1, 0)` and `T² = (1, 2; 0, 1)`, with constant factors of modulus 1. The
  first formula is the functional equation of `θ` in Mathlib.
* `mul_theta_weight`: if `F` has weight `3/2` for `S` and `T²`, with constant factors, then `θ F`
  has weight `2` and `y^{1/2} conj(θ) F` has weight `1`, with constant factors. An example of such
  an `F` is `θ³` (`theta_cube`).
* `mul_theta_not_intertwines`: these two multiplications do not carry the action of `SL(2, ℝ)` of
  weight `3/2` to the one of weight `2` or `1`.
-/
import MeasureDeformation.NoOther
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

namespace MeasureDeformation

open Complex ComplexConjugate

/-- `(GF)|_{j+k} γ = (G|_j γ) (F|_k γ)` on the upper half-plane, for all real `j` and `k`, with
principal powers. So the multiplication by a form `G` of weight `j` takes forms of weight `k` to
forms of weight `j + k`. -/
theorem mul_slash (j k : ℝ) (γ : SL2) (G F : ℂ → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    slash (j + k) γ (fun z => G z * F z) τ = slash j γ G τ * slash k γ F τ := by
  rw [slash, slash, slash, show (-((j + k : ℝ) : ℂ)) = -j + -k by push_cast; ring,
    cpow_add _ _ (den_ne_zero γ hτ)]
  ring

/-- The matrix `S = (0, -1; 1, 0)`. -/
def SL2.S : SL2 := ⟨0, -1, 1, 0, by norm_num⟩

/-- The matrix `T² = (1, 2; 0, 1)`. -/
def SL2.Tsq : SL2 := ⟨1, 2, 0, 1, by norm_num⟩

/-- `θ|_{1/2} S = e^{-πi/4} θ`. -/
theorem theta_S {τ : ℂ} (hτ : 0 < τ.im) :
    slash (1 / 2) SL2.S jacobiTheta τ = exp (-(Real.pi / 4 * I)) * jacobiTheta τ := by
  have h0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have h1 := jacobiTheta_S_smul ⟨τ, hτ⟩
  rw [UpperHalfPlane.modular_S_smul] at h1
  have h2 : SL2.S.act τ = (-τ)⁻¹ := by
    simp [SL2.act, SL2.den, SL2.S, neg_div, inv_neg]
  have h3 : SL2.S.den τ = τ := by simp [SL2.den, SL2.S]
  have h4 : jacobiTheta (-τ)⁻¹ = (-I * τ) ^ (1 / 2 : ℂ) * jacobiTheta τ := h1
  have h5 : log (-I * τ) = log τ - Real.pi / 2 * I := by
    have h6 := arg_mem_Ioc τ
    have h7 : 0 ≤ arg τ := arg_nonneg_iff.2 hτ.le
    rw [mul_comm, log_mul h0 (neg_ne_zero.2 I_ne_zero), log_neg_I]
    · ring
    · rw [arg_neg_I]
      exact ⟨by linarith [Real.pi_pos], by linarith [h6.2, Real.pi_pos]⟩
  rw [slash, h2, h3, h4, cpow_def_of_ne_zero h0,
    cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.2 I_ne_zero) h0), h5, ← mul_assoc, ← exp_add]
  congr 2
  push_cast; ring

/-- `θ|_{1/2} T² = θ`. -/
theorem theta_T_sq (τ : ℂ) : slash (1 / 2) SL2.Tsq jacobiTheta τ = jacobiTheta τ := by
  have h1 : SL2.Tsq.act τ = 2 + τ := by simp [SL2.act, SL2.den, SL2.Tsq, add_comm]
  have h2 : SL2.Tsq.den τ = 1 := by simp [SL2.den, SL2.Tsq]
  rw [slash, h1, h2, one_cpow, one_mul, jacobiTheta_two_add]

/-- `θ³` has weight `3/2` for `S` and `T²`, with the factors `e^{-3πi/4}` and `1`. -/
theorem theta_cube {τ : ℂ} (hτ : 0 < τ.im) :
    slash (3 / 2) SL2.S (fun z => jacobiTheta z ^ 3) τ =
        exp (-(3 * Real.pi / 4 * I)) * jacobiTheta τ ^ 3 ∧
      slash (3 / 2) SL2.Tsq (fun z => jacobiTheta z ^ 3) τ = jacobiTheta τ ^ 3 := by
  have h : ∀ γ : SL2, slash (3 / 2) γ (fun z => jacobiTheta z ^ 3) τ =
      slash (1 / 2) γ jacobiTheta τ ^ 3 := fun γ => by
    have h1 := mul_slash (1 / 2) (1 / 2) γ jacobiTheta jacobiTheta hτ
    have h2 := mul_slash (1 / 2 + 1 / 2) (1 / 2) γ (fun z => jacobiTheta z * jacobiTheta z)
      jacobiTheta hτ
    rw [h1, show (1 / 2 + 1 / 2 + 1 / 2 : ℝ) = 3 / 2 by norm_num] at h2
    rw [show (fun z => jacobiTheta z ^ 3) = fun z => jacobiTheta z * jacobiTheta z * jacobiTheta z
      from funext fun z => by ring, h2]
    ring
  rw [h, h, theta_S hτ, theta_T_sq, mul_pow, ← exp_nat_mul]
  refine ⟨?_, rfl⟩
  congr 2
  push_cast; ring

/-- **Multiplication by a theta function shifts the weight by `1/2`** (Remark 3.1). Let `F` have
weight `3/2` for the matrices `S` and `T²`, with constant factors `a` and `b`. Then `θ F` has weight
`2`, and `y^{1/2} conj(θ) F` has weight `1`, for the same matrices and with constant factors.

These maps are operators on modular forms and on their non-holomorphic analogues, but they do not
carry the action of `SL(2, ℝ)` (`mul_theta_not_intertwines`). So `no_intertwiner_three_halves_one`
is a statement about intertwiners and not about all operators on modular forms. -/
theorem mul_theta_weight {F : ℂ → ℂ} {a b : ℂ}
    (hS : ∀ τ : ℂ, 0 < τ.im → slash (3 / 2) SL2.S F τ = a * F τ)
    (hT : ∀ τ : ℂ, 0 < τ.im → slash (3 / 2) SL2.Tsq F τ = b * F τ) {τ : ℂ} (hτ : 0 < τ.im) :
    (slash 2 SL2.S (fun z => jacobiTheta z * F z) τ =
        exp (-(Real.pi / 4 * I)) * a * (jacobiTheta τ * F τ) ∧
      slash 2 SL2.Tsq (fun z => jacobiTheta z * F z) τ = b * (jacobiTheta τ * F τ)) ∧
    slash 1 SL2.S (fun z => ((z.im ^ (1 / 2 : ℝ) : ℝ) : ℂ) * conj (jacobiTheta z) * F z) τ =
        exp (Real.pi / 4 * I) * a *
          (((τ.im ^ (1 / 2 : ℝ) : ℝ) : ℂ) * conj (jacobiTheta τ) * F τ) ∧
      slash 1 SL2.Tsq (fun z => ((z.im ^ (1 / 2 : ℝ) : ℝ) : ℂ) * conj (jacobiTheta z) * F z) τ =
        b * (((τ.im ^ (1 / 2 : ℝ) : ℝ) : ℂ) * conj (jacobiTheta τ) * F τ) := by
  have h2 : ∀ γ, slash 2 γ (fun z => jacobiTheta z * F z) τ =
      slash (1 / 2) γ jacobiTheta τ * slash (3 / 2) γ F τ := fun γ => by
    rw [← mul_slash _ _ γ _ _ hτ]; norm_num
  have h1 : ∀ γ, slash 1 γ
      (fun z => ((z.im ^ (1 / 2 : ℝ) : ℝ) : ℂ) * conj (jacobiTheta z) * F z) τ =
      ((τ.im ^ (1 / 2 : ℝ) : ℝ) : ℂ) * conj (slash (1 / 2) γ jacobiTheta τ) *
        slash (3 / 2) γ F τ := fun γ => by
    rw [conj_slash _ γ _ hτ, ← mul_slash _ _ γ _ _ hτ]; norm_num
  have he : conj (exp (-(Real.pi / 4 * I))) = exp (Real.pi / 4 * I) := by
    rw [← exp_conj]
    congr 1
    simp only [map_neg, map_mul, map_div₀, conj_ofReal, conj_I, map_ofNat]
    ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [h2, theta_S hτ, hS τ hτ]; ring
  · rw [h2, theta_T_sq, hT τ hτ]; ring
  · rw [h1, theta_S hτ, hS τ hτ, map_mul, he]; ring
  · rw [h1, theta_T_sq, hT τ hτ]; ring

/-- The multiplication by a function `H` on a space `V` of functions. -/
def mulBy (V : Submodule ℂ (ℂ → ℂ)) (H : ℂ → ℂ) : V →ₗ[ℝ] (ℂ → ℂ) where
  toFun F := H * F
  map_add' F G := by simp [mul_add]
  map_smul' c F := by ext z; simp; ring

lemma theta_I_ne_zero : jacobiTheta I ≠ 0 := fun h => by
  have h1 := norm_jacobiTheta_sub_one_le (τ := I) (by simp)
  rw [h, zero_sub, norm_neg, norm_one, I_im, mul_one] at h1
  have h2 : Real.exp (-Real.pi) < 1 / 3 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num)
      (by linarith [Real.add_one_lt_exp Real.pi_ne_zero, Real.two_le_pi])
  have h3 := Real.exp_pos (-Real.pi)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at h1
  linarith

/-- Let `V` be a space of functions that contains `θ³`. The multiplications by `θ` and by
`y^{1/2} conj(θ)` do not carry the action of `SL(2, ℝ)` of weight `3/2` on `V` to the action of
weight `2` and of weight `1`. -/
theorem mul_theta_not_intertwines {V : Submodule ℂ (ℂ → ℂ)}
    (hV : (fun z => jacobiTheta z ^ 3) ∈ V) :
    ¬ Intertwines slash (3 / 2) 2 V (mulBy V jacobiTheta) ∧
      ¬ Intertwines slash (3 / 2) 1 V
        (mulBy V fun z => ((z.im ^ (1 / 2 : ℝ) : ℝ) : ℂ) * conj (jacobiTheta z)) := by
  have h0 := theta_I_ne_zero
  constructor <;> intro h
  · have h1 := intertwiner_weight (.inl h) ⟨⟨_, hV⟩, I, by simp, by simp [mulBy, h0]⟩
    obtain ⟨n, hn⟩ := (from_three_halves 2).1.1 h1
    have h2 : (2 * n : ℝ) = 3 := by linarith
    have h3 : 2 * n = 3 := by exact_mod_cast h2
    omega
  · exact (from_three_halves 1).2
      (intertwiner_weight (.inl h) ⟨⟨_, hV⟩, I, by simp, by simp [mulBy, h0]⟩)

end MeasureDeformation
