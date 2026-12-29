/-
"Albert 27", equation (30) and Corollary 7.9: the values of the Casimir operator of `𝔣₄`.

For the root system of `𝔣₄` in coordinates (`AlcoveF4.lean`) the Casimir operator has the value
`C₂(λ) = (λ, λ + 2ρ)` on the module with the highest weight `λ`, in the form for which the long
roots have squared length 2. This file computes the values that the paper uses.

`casimir_constituents`: the values are `0, 12, 18, 24, 26` on the modules
`1, 26, 52, 273, 324`. So `C₂(26) = 12`, and `C₂(26)/(2(k + h^∨)) = 6/(k + 9)` is `1/3` at
`k = 9` and `1` at `k = -3` (`casimir_omega4`); this is equation (30).

`casimir_le`: the dominant weights with `C₂(λ) ≤ C₂(273) = 24` are `0, ω₄, ω₁, ω₃`. This is
the list of the modules `1, 26, 52` below and `273` at the constant `c` in the row of `𝕆` in the
proof of Corollary 7.9.

The formula for the value of the Casimir operator is the definition here. The Jacobi operator of
the focal manifold and the multiplicities of these modules in the normal sections are not treated.
-/
import Albert27.FusionF4

namespace Albert27

namespace F4

/-- The value `C₂(λ) = (λ, λ + 2ρ)` of the Casimir operator on the module with the highest weight
`λ`, for the invariant form in which the long roots have squared length 2. -/
def casimir (x : Weight) : ℚ := form x (x + 2 • rho) / 2

/-- The Casimir operator has the values `0, 12, 18, 24, 26` on the modules
`1, 26, 52, 273, 324` with the highest weights `0, ω₄, ω₁, ω₃, 2ω₄`. The value 18 on the adjoint
module is `2h^∨`. -/
theorem casimir_constituents : constituents.map casimir = [0, 12, 18, 24, 26] := by
  decide +kernel

/-- **Equation (30).** `Δ_26(k) = C₂(26)/(2(k + h^∨)) = 6/(k + 9)` with `C₂(26) = 12`; it is
`1/3` at `k = 9` and `1` at `k = -3`. -/
theorem casimir_omega4 :
    casimir omega4 = 12 ∧ (∀ k : ℚ, casimir omega4 / (2 * (k + 9)) = 6 / (k + 9)) ∧
      casimir omega4 / (2 * (9 + 9)) = 1 / 3 ∧ casimir omega4 / (2 * (-3 + 9)) = 1 := by
  have h : casimir omega4 = 12 := by decide +kernel
  refine ⟨h, fun k => ?_, ?_, ?_⟩
  · rw [h, mul_comm, ← div_div, div_right_comm]; norm_num
  · rw [h]; norm_num
  · rw [h]; norm_num

set_option maxRecDepth 100000 in
lemma casimir_cases : ∀ a ∈ [(0 : ℤ), 1], ∀ c ∈ [(0 : ℤ), 1], ∀ d ∈ [(0 : ℤ), 1, 2],
    form ![a, 0, c, d] (![a, 0, c, d] + 2 • rho) ≤ 48 →
      ![a, 0, c, d] ∈ [0, omega4, theta, ![0, 0, 1, 0]] := by
  decide +kernel

/-- **Corollary 7.9**, the modules in the row of `𝕆`: a dominant weight `λ` has
`C₂(λ) ≤ C₂(273) = 24` if and only if it is one of `0, ω₄, ω₁, ω₃`, the highest weights of
`1, 26, 52, 273`. By `casimir_constituents` the value is less than 24 on the first three. -/
theorem casimir_le {x : Weight} (hx : ∀ i, 0 ≤ x i) :
    casimir x ≤ 24 ↔ x ∈ [0, omega4, theta, ![0, 0, 1, 0]] := by
  have hc : casimir x ≤ 24 ↔ form x (x + 2 • rho) ≤ 48 := by
    rw [casimir, div_le_iff₀ (by norm_num)]
    norm_cast
  rw [hc]
  constructor
  · intro h
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    have e : form x (x + 2 • rho) = form x x +
        2 * (16 * x 0 + 30 * x 1 + 21 * x 2 + 11 * x 3) := by
      simp [form, rho]; ring
    have hq : 0 ≤ form x x := by
      simp only [form]
      nlinarith [mul_nonneg h0 h0, mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h0 h3,
        mul_nonneg h1 h1, mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h2 h2,
        mul_nonneg h2 h3, mul_nonneg h3 h3]
    have e1 : x 1 = 0 := by omega
    have a0 : x 0 ∈ [(0 : ℤ), 1] := by simp; omega
    have a2 : x 2 ∈ [(0 : ℤ), 1] := by simp; omega
    have a3 : x 3 ∈ [(0 : ℤ), 1, 2] := by simp; omega
    have hx' : x = ![x 0, 0, x 2, x 3] := by
      ext i; fin_cases i <;> simp [e1]
    rw [hx'] at h ⊢
    exact casimir_cases _ a0 _ a2 _ a3 h
  · intro h
    have key : ∀ y ∈ [0, omega4, theta, ![0, 0, 1, 0]], form y (y + 2 • rho) ≤ 48 := by
      decide +kernel
    exact key x h

end F4

end Albert27
