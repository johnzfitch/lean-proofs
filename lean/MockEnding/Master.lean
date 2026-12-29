/-
"The Mock Ending Completed", Part I (the Master Identity): the shadow identity for the completion
and for the Eichler integral, the Liouville normal form of the recency operator, the Roelcke-Bridge
identity, the half-density Eichler kernel in logarithmic coordinates, and the dilation spectral
density with its value at zero for the weight `3/2`.

The file treats the equations (1) to (4) and (8) to (14) of the PDF. The cocycle and the obstruction
class, equations (5) to (7), are in `Completion.lean`. The analysis is in the libraries
`ContextShadow` and `CompletionMachine`.
-/
import CompletionMachine.Recency
import ContextShadow.Mock

namespace MockEnding

open CompletionMachine ContextShadow Complex MeasureTheory MeasureDeformation
open scoped MatrixGroups ComplexConjugate

/-! ### The shadow identity and the completion -/

/-- **Part I**, equations (3) and (4), the Eichler integral written out:
`g*(τ) = (2i)^{k-1} ∫_{-τ̄}^{i∞} conj(g(-w̄)) (w+τ)^{-k} dw`, with the principal branch of
`(2i)^{k-1}`. The path is `w = -τ̄ + is` with `s > 0`, so `dw = i ds`. The completion is
`F̂ = F + g*`. -/
theorem eichler_formula (k : ℝ) (F g : ℂ → ℂ) (τ : ℂ) :
    eichler k g τ = (2 * I) ^ ((k : ℂ) - 1) * ∫ s in Set.Ioi (0 : ℝ),
      conj (g (-conj (-conj τ + s * I))) * (-conj τ + s * I + τ) ^ (-(k : ℂ)) * I ∧
    completion k F g τ = F τ + eichler k g τ := ⟨rfl, rfl⟩

/-- **Part I**, equations (1) and (2), the shadow identity `ξ_k F̂ = -g` and `ξ_k g* = -g`, with
`ξ_k = 2iy^k conj(∂/∂τ̄)`. Here `F` is a mock modular form of real weight `k` for a subgroup `Γ` of
finite index in `SL₂(ℤ)` with a unitary multiplier, and `g` is its shadow, a modular form of weight
`2 - k` that is holomorphic at the cusps. As in the paper, `g` is a cusp form or `k > 1`; this makes
the integral for `g*` converge. -/
theorem shadow_identity {k : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {F g : ℂ → ℂ} (h : IsMock k ν Γ F g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {τ : ℂ} (hτ : 0 < τ.im) :
    xi k (completion k F g) τ = -g τ ∧ xi k (eichler k g) τ = -g τ := by
  obtain ⟨h1, h2⟩ := h.xi_eq hc hτ
  exact ⟨h2, h1.symm.trans h2⟩

/-! ### The spectral identification -/

/-- **Part I**, equation (8), the Schrödinger form: `U L_k U⁻¹ = -∂_t² + V_0(k)` with
`V_0(k) = (k-1)²/4`, where `(U f)(t) = e^{(k-1)t/2} f(e^t)` is unitary from `L²((0,∞), y^{k-2} dy)`
onto `L²(ℝ, dt)`. The equality is one of unbounded operators with their domains: `(u, w)` is in the
graph of the recency operator `L_k` exactly when `(U u, U w)` is in the graph of
`-∂_t² + V_0(k)`. -/
theorem schroedinger_form (k : ℝ) : ∃ U : Lp ℂ 2 (petersson k) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ),
    (∀ f, U f =ᵐ[volume] fun t => Real.exp ((k - 1) * t / 2) • f (Real.exp t)) ∧
    ∀ u w : Lp ℂ 2 (petersson k), (u, w) ∈ (recency k).graph ↔
      (U u, U w) ∈ (schroedinger ((k - 1) ^ 2 / 4)).graph :=
  ⟨lioU ℂ k, lioU_apply k, (liouville k).1⟩

/-- **Part I**, equations (9) and (10), the Roelcke-Bridge identity `V_0(k) + λ_0(k) = 1/4` with
`V_0(k) = (k-1)²/4` and `λ_0(k) = k(2-k)/4`, and the values `1/16`, `3/16`, `1/4` for `k = 3/2`. -/
theorem roelcke_bridge : (∀ k : ℝ, (k - 1) ^ 2 / 4 + k * (2 - k) / 4 = 1 / 4) ∧
    ((3 / 2 : ℝ) - 1) ^ 2 / 4 = 1 / 16 ∧ (3 / 2 : ℝ) * (2 - 3 / 2) / 4 = 3 / 16 ∧
    (1 / 16 : ℝ) + 3 / 16 = 1 / 4 := ⟨fun k => by ring, by norm_num, by norm_num, by norm_num⟩

/-! ### The half-density kernel -/

/-- **Part I**, equations (11) and (12), the half-density Eichler kernel
`K̃_k(y, y') = (yy')^{1/2} (y+y')^{-k}` in the coordinates `y = e^t`, `y' = e^s`:
`K̃_k(e^t, e^s) = 2^{-k} e^{(1-k)(t+s)/2} cosh((t-s)/2)^{-k}`. -/
theorem halfDensity_log (k t s : ℝ) :
    (Real.exp t * Real.exp s) ^ (1 / 2 : ℝ) * (Real.exp t + Real.exp s) ^ (-k) =
      2 ^ (-k) * Real.exp ((1 - k) * (t + s) / 2) * Real.cosh ((t - s) / 2) ^ (-k) := by
  have h1 : Real.exp t + Real.exp s = 2 * Real.exp ((t + s) / 2) * Real.cosh ((t - s) / 2) := by
    rw [Real.cosh_eq, mul_assoc, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add,
      show (t + s) / 2 + (t - s) / 2 = t by ring, show (t + s) / 2 + -((t - s) / 2) = s by ring]
    ring
  have h2 := Real.exp_pos ((t + s) / 2)
  have h3 := Real.cosh_pos ((t - s) / 2)
  rw [h1, Real.mul_rpow (by positivity) h3.le, Real.mul_rpow two_pos.le h2.le, ← Real.exp_add,
    ← Real.exp_mul, ← Real.exp_mul, show (1 - k) * (t + s) / 2 =
      (t + s) * (1 / 2) + (t + s) / 2 * -k by ring, Real.exp_add]
  ring

/-! ### The dilation spectral density -/

/-- **Part I**, equation (13), the dilation spectral density: for `k > 0` the Fourier transform of
`φ_k(t) = (2cosh(t/2))^{-k}` is `|Γ(k/2 + iξ)|² / Γ(k)`. -/
theorem spectral_density {k : ℝ} (hk : 0 < k) (ξ : ℝ) :
    ∫ t : ℝ, (((2 * Real.cosh (t / 2)) ^ (-k) : ℝ) : ℂ) * cexp (-(ξ * t) * I) =
      (‖Complex.Gamma (k / 2 + ξ * I)‖ ^ 2 / Real.Gamma k : ℝ) :=
  (normalized_convolution hk).2.2 ξ

/-- **Part I**, equation (14), the value at zero for `k = 3/2`: `2Γ(3/4)²/√π`. -/
theorem spectral_density_zero : ∫ t : ℝ, (2 * Real.cosh (t / 2)) ^ (-(3 / 2) : ℝ) =
    2 * Real.Gamma (3 / 4) ^ 2 / √Real.pi := by
  have h1 := spectral_density (k := 3 / 2) (by norm_num) 0
  have h2 : ∀ t : ℝ, (((2 * Real.cosh (t / 2)) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) *
      cexp (-(((0 : ℝ) : ℂ) * t) * I) = (((2 * Real.cosh (t / 2)) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) :=
    fun t => by simp
  simp_rw [h2] at h1
  rw [integral_complex_ofReal] at h1
  have h3 := Complex.ofReal_injective h1
  have h4 : Complex.Gamma (((3 / 2 : ℝ) : ℂ) / 2 + ((0 : ℝ) : ℂ) * I) =
      (Real.Gamma (3 / 4) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    congr 1
    push_cast
    ring
  have h5 : Real.Gamma (3 / 2) = √Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  rw [h3, h4, h5, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp

end MockEnding
