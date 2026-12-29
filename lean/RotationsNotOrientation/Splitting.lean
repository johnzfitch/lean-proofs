/-
"Rotation Maps and Copying", the splitting `φ = e⁰ ∧ ω + Re Ω` of Theorem 3.4(b), and the torus of
`G₂` that rotates three planes of `ℝ⁷`.

The three planes are spanned by `(e₁, e₃)`, `(e₂, e₆)` and `(e₄, e₅)`, with complex coordinates
`z₁ = x₁ + i x₃`, `z₂ = x₂ + i x₆`, `z₃ = x₄ + i x₅`. The three lines `{r, r+1, r+3}` through `0`
give `e⁰ ∧ ω` and the other four give `Re Ω`. A rotation of the planes by angles with sum zero
preserves both parts. That these rotations form a maximal torus is proved in `TorusG2.lean`.
-/
import RotationsNotOrientation.Forms
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.Instances.Matrix

namespace RotationsNotOrientation

open Matrix Complex

/-- The complex coordinates `z₁`, `z₂`, `z₃` on the three planes `(e₁, e₃)`, `(e₂, e₆)`,
`(e₄, e₅)` of `ℝ⁷`. -/
noncomputable def zc (x : Fin 7 → ℝ) : Fin 3 → ℂ :=
  ![(x 1 : ℂ) + I * x 3, (x 2 : ℂ) + I * x 6, (x 4 : ℂ) + I * x 5]

/-- `ω = (i/2) ∑_k dz_k ∧ dz̄_k`, evaluated at `(x, y)`. -/
noncomputable def omegaC (x y : Fin 7 → ℝ) : ℂ :=
  I / 2 * ∑ k, (zc x k * (starRingEnd ℂ) (zc y k) - zc y k * (starRingEnd ℂ) (zc x k))

/-- `ω` as a real 2-form. -/
noncomputable def omega (x y : Fin 7 → ℝ) : ℝ := (omegaC x y).re

/-- `Ω = dz₁ ∧ dz₂ ∧ dz₃`, evaluated at `(x, y, z)`. -/
noncomputable def Omega (x y z : Fin 7 → ℝ) : ℂ := (Matrix.of ![zc x, zc y, zc z]).det

/-- `e⁰ ∧ ω`, evaluated at `(x, y, z)`. -/
noncomputable def e0omega (x y z : Fin 7 → ℝ) : ℝ :=
  x 0 * omega y z - y 0 * omega x z + z 0 * omega x y

/-- `Re Ω`. -/
noncomputable def reOmega (x y z : Fin 7 → ℝ) : ℝ := (Omega x y z).re

lemma omega_eq (x y : Fin 7 → ℝ) : omega x y =
    x 1 * y 3 - x 3 * y 1 + (x 2 * y 6 - x 6 * y 2) + (x 4 * y 5 - x 5 * y 4) := by
  simp [omega, omegaC, zc, Fin.sum_univ_three]
  ring

/-- `ω` takes real values. -/
lemma omegaC_eq (x y : Fin 7 → ℝ) : omegaC x y = omega x y := by
  refine Complex.ext (by simp [omega]) ?_
  simp [omegaC, zc, Fin.sum_univ_three]
  ring

lemma Omega_eq (x y z : Fin 7 → ℝ) : Omega x y z =
    zc x 0 * zc y 1 * zc z 2 - zc x 0 * zc y 2 * zc z 1 - zc x 1 * zc y 0 * zc z 2 +
      zc x 1 * zc y 2 * zc z 0 + zc x 2 * zc y 0 * zc z 1 - zc x 2 * zc y 1 * zc z 0 := by
  simp [Omega, det_fin_three]

/-- **Theorem 3.4(b)**, the splitting `φ = e⁰ ∧ ω + Re Ω`. -/
theorem phi_split (x y z : Fin 7 → ℝ) : phi x y z = e0omega x y z + reOmega x y z := by
  rw [phi_eq, e0omega, reOmega, Omega_eq, omega_eq, omega_eq, omega_eq]
  simp [zc]
  ring

/-! ### The torus -/

/-- The rotation of the planes `(e₁, e₃)`, `(e₂, e₆)`, `(e₄, e₅)` by the angles `θ₁`, `θ₂`, `θ₃`.
It fixes the axis `e₀`. -/
noncomputable def torus7 (θ : Fin 3 → ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  !![1, 0, 0, 0, 0, 0, 0;
     0, Real.cos (θ 0), 0, -Real.sin (θ 0), 0, 0, 0;
     0, 0, Real.cos (θ 1), 0, 0, 0, -Real.sin (θ 1);
     0, Real.sin (θ 0), 0, Real.cos (θ 0), 0, 0, 0;
     0, 0, 0, 0, Real.cos (θ 2), -Real.sin (θ 2), 0;
     0, 0, 0, 0, Real.sin (θ 2), Real.cos (θ 2), 0;
     0, 0, Real.sin (θ 1), 0, 0, 0, Real.cos (θ 1)]

lemma torus7_mulVec (θ : Fin 3 → ℝ) (x : Fin 7 → ℝ) : torus7 θ *ᵥ x =
    ![x 0, Real.cos (θ 0) * x 1 - Real.sin (θ 0) * x 3,
      Real.cos (θ 1) * x 2 - Real.sin (θ 1) * x 6, Real.sin (θ 0) * x 1 + Real.cos (θ 0) * x 3,
      Real.cos (θ 2) * x 4 - Real.sin (θ 2) * x 5, Real.sin (θ 2) * x 4 + Real.cos (θ 2) * x 5,
      Real.sin (θ 1) * x 2 + Real.cos (θ 1) * x 6] := by
  ext i
  fin_cases i <;> simp [torus7, mulVec, dotProduct, Fin.sum_univ_seven, sub_eq_add_neg]

/-- The torus multiplies the complex coordinate `z_k` by `e^{iθ_k}`. -/
lemma zc_torus7 (θ : Fin 3 → ℝ) (x : Fin 7 → ℝ) (k : Fin 3) :
    zc (torus7 θ *ᵥ x) k = exp (I * θ k) * zc x k := by
  rw [torus7_mulVec, mul_comm I, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  fin_cases k <;> apply Complex.ext <;> simp [zc] <;> ring

lemma torus7_zero (θ : Fin 3 → ℝ) (x : Fin 7 → ℝ) : (torus7 θ *ᵥ x) 0 = x 0 := by
  rw [torus7_mulVec]; rfl

lemma torus7_zero_angle : torus7 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [torus7]

/-- A vector of `ℝ⁷` is determined by its coordinate `x₀` and its complex coordinates. -/
lemma ext_zc {x y : Fin 7 → ℝ} (h0 : x 0 = y 0) (h : ∀ k, zc x k = zc y k) : x = y := by
  have h1 : x 1 = y 1 ∧ x 3 = y 3 := by simpa [zc, Complex.ext_iff] using h 0
  have h2 : x 2 = y 2 ∧ x 6 = y 6 := by simpa [zc, Complex.ext_iff] using h 1
  have h3 : x 4 = y 4 ∧ x 5 = y 5 := by simpa [zc, Complex.ext_iff] using h 2
  ext i
  fin_cases i
  exacts [h0, h1.1, h2.1, h1.2, h3.1, h3.2, h2.2]

lemma torus7_add (θ η : Fin 3 → ℝ) : torus7 (θ + η) = torus7 θ * torus7 η := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec]
  refine ext_zc (by simp only [torus7_zero]) fun k => ?_
  simp only [zc_torus7, Pi.add_apply]
  rw [← mul_assoc, ← exp_add]
  congr 2; push_cast; ring

lemma phase_mul_conj (a : ℝ) (u v : ℂ) :
    exp (I * a) * u * (starRingEnd ℂ) (exp (I * a) * v) = u * (starRingEnd ℂ) v := by
  have h : exp (I * a) * (starRingEnd ℂ) (exp (I * a)) = 1 := by
    rw [← exp_conj, ← exp_add]; simp
  rw [map_mul]
  linear_combination u * (starRingEnd ℂ) v * h

/-- The torus preserves `ω`, for any angles. -/
lemma omega_torus7 (θ : Fin 3 → ℝ) (x y : Fin 7 → ℝ) :
    omega (torus7 θ *ᵥ x) (torus7 θ *ᵥ y) = omega x y := by
  simp only [omega, omegaC, zc_torus7, phase_mul_conj]

/-- Angles with sum zero: the elements of `G₂` that rotate the three planes. -/
lemma phi_torus7 {θ : Fin 3 → ℝ} (h : θ 0 + θ 1 + θ 2 = 0) (x y z : Fin 7 → ℝ) :
    phi (torus7 θ *ᵥ x) (torus7 θ *ᵥ y) (torus7 θ *ᵥ z) = phi x y z := by
  have h1 : exp (I * θ 0) * exp (I * θ 1) * exp (I * θ 2) = 1 := by
    rw [← exp_add, ← exp_add, ← exp_zero]
    congr 1
    have : ((θ 0 + θ 1 + θ 2 : ℝ) : ℂ) = 0 := by rw [h]; simp
    push_cast at this
    linear_combination I * this
  rw [phi_split, phi_split]
  congr 1
  · simp only [e0omega, omega_torus7, torus7_zero]
  · rw [reOmega, reOmega]
    congr 1
    simp only [Omega_eq, zc_torus7]
    linear_combination (zc x 0 * zc y 1 * zc z 2 - zc x 0 * zc y 2 * zc z 1 -
      zc x 1 * zc y 0 * zc z 2 + zc x 1 * zc y 2 * zc z 0 + zc x 2 * zc y 0 * zc z 1 -
      zc x 2 * zc y 1 * zc z 0) * h1

lemma continuous_torus7 : Continuous torus7 := by
  have hc : ∀ k : Fin 3, Continuous fun θ : Fin 3 → ℝ => Real.cos (θ k) := fun k =>
    Real.continuous_cos.comp (continuous_apply k)
  have hs : ∀ k : Fin 3, Continuous fun θ : Fin 3 → ℝ => Real.sin (θ k) := fun k =>
    Real.continuous_sin.comp (continuous_apply k)
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    first
    | exact continuous_const
    | exact hc 0
    | exact hc 1
    | exact hc 2
    | exact hs 0
    | exact hs 1
    | exact hs 2
    | exact (hs 0).neg
    | exact (hs 1).neg
    | exact (hs 2).neg

lemma abs_torus7_le (θ : Fin 3 → ℝ) (i j : Fin 7) : |torus7 θ i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> simp [torus7, Real.abs_cos_le_one, Real.abs_sin_le_one]

end RotationsNotOrientation
