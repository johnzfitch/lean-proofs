/-
The Cartan cubic of Theorem 13.1 of "Eiconal Algebras in Dimension Twenty-Six", written out.

For a hermitian `3 × 3` matrix `X` over the octonions with the diagonal `α, β, γ` and the entries
`x₁, x₂, x₃` in the places `(2,3), (3,1), (1,2)` the Cartan cubic is

  `N(X) = α β γ - α n(x₁) - β n(x₂) - γ n(x₃) + tr((x₁ x₂) x₃)`.

`cartanCubic_apply` proves that this is the norm of the paper's cubic norm structure on the Albert
algebra `H₃(𝕆)`.
-/
import BareCubic.HermitianNorm
import EiconalAlgebra.AlbertModel

namespace BareCubic

open EiconalAlgebra

variable {k : Type*} [Field k]

/-- The Cartan cubic `α β γ - α n(x₁) - β n(x₂) - γ n(x₃) + tr((x₁ x₂) x₃)` on the hermitian `3 × 3`
matrices over the octonions. Here `Oct.form k` is the bilinear form with `n(x) = (x, x)` and
`tr(x) = 2 (x, 1)`, and a diagonal entry `α 1` has `(α 1, 1) = α`. -/
def cartanCubic (X : Herm3 k) : k :=
  Oct.form k (X.1 0 0) 1 * Oct.form k (X.1 1 1) 1 * Oct.form k (X.1 2 2) 1 -
    Oct.form k (X.1 0 0) 1 * Oct.form k (X.1 1 2) (X.1 1 2) -
    Oct.form k (X.1 1 1) 1 * Oct.form k (X.1 2 0) (X.1 2 0) -
    Oct.form k (X.1 2 2) 1 * Oct.form k (X.1 0 1) (X.1 0 1) +
    2 * Oct.form k (X.1 1 2 * X.1 2 0 * X.1 0 1) 1

/-- `(x̄, y) = (x y, 1)`. -/
lemma form_star [NeZero (2 : k)] (x y : Oct k) :
    Oct.form k (star x) y = Oct.form k (x * y) 1 := by
  have h1 := Oct.star_mul_add (star x) y
  have h2 := Oct.mul_star_add (x * y) 1
  rw [Oct.star_star'] at h1
  rw [Oct.star_one', Oct.mul_one', Oct.one_mul', Oct.star_mul', h1] at h2
  have h3 := congrArg (fun z => Oct.form k z 1) h2
  simp only [Herm3.form_smul_one] at h3
  exact mul_left_cancel₀ (NeZero.ne (2 : k)) h3

/-- The norm of the unitization of `albertModel` is the Cartan cubic. -/
theorem cartanCubic_apply [CharZero k] (z : (albertModel k).J) :
    cartanCubic ((albertModelEquiv k).toLinearEquiv z) = (albertModel k).norm z := by
  have : NeZero (2 : k) := ⟨two_ne⟩
  obtain ⟨r, a, b, x₁, x₂, x₃⟩ := z
  have h1 : (albertModelEquiv k).toLinearEquiv ⟨r, a, b, x₁, x₂, x₃⟩ =
      Herm3.of (r + a) (r + b) (r - a - b) x₁ x₂ x₃ := rfl
  have hN : (albertModel k).norm ⟨r, a, b, x₁, x₂, x₃⟩ = (r + a) * (r + b) * (r - a - b) -
      (r + a) * Oct.form k x₁ x₁ - (r + b) * Oct.form k x₂ x₂ - (r - a - b) * Oct.form k x₃ x₃ +
        2 * Oct.form k (star (x₁ * x₂)) x₃ := hermModel_norm (compEight k) r a b x₁ x₂ x₃
  rw [h1, hN, cartanCubic, form_star]
  simp only [Herm3.of_00, Herm3.of_11, Herm3.of_22, Herm3.of_12, Herm3.of_20, Herm3.of_01,
    Herm3.form_smul_one]

end BareCubic
