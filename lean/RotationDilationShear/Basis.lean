/-
Sections 2–5 and 7: the basis `(R, D, S)`, its one-parameter subgroups, the structure
constants, the identifications of the architectures, and the worked example.
-/
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import RotationDilationShear.Holonomy

namespace RotationDilationShear

open Matrix NormedSpace

/-- Real `2 × 2` matrices. `𝔰𝔩₂(ℝ)` is the subspace of trace zero. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- The rotation generator. -/
def R : Mat := !![0, 1; -1, 0]
/-- The dilation generator. -/
def D : Mat := !![1, 0; 0, -1]
/-- The shear generator. -/
def S : Mat := !![0, 1; 0, 0]

/-- `ρ R + δ D + σ S`. -/
def comb (ρ δ σ : ℝ) : Mat := ρ • R + δ • D + σ • S

lemma comb_eq (ρ δ σ : ℝ) : comb ρ δ σ = !![δ, ρ + σ; -ρ, -δ] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [comb, R, D, S]

/-- The rotation rate `ρ` of a matrix. -/
def rot (M : Mat) : ℝ := -M 1 0
/-- The dilation rate `δ` of a matrix. -/
def dil (M : Mat) : ℝ := M 0 0
/-- The shear rate `σ` of a matrix. -/
def shr (M : Mat) : ℝ := M 0 1 + M 1 0

@[simp] lemma rot_comb (ρ δ σ : ℝ) : rot (comb ρ δ σ) = ρ := by simp [rot, comb_eq]
@[simp] lemma dil_comb (ρ δ σ : ℝ) : dil (comb ρ δ σ) = δ := by simp [dil, comb_eq]
@[simp] lemma shr_comb (ρ δ σ : ℝ) : shr (comb ρ δ σ) = σ := by simp [shr, comb_eq]

lemma trace_comb (ρ δ σ : ℝ) : (comb ρ δ σ).trace = 0 := by
  simp [comb_eq, Matrix.trace_fin_two]

lemma eq_comb {M : Mat} (h : M.trace = 0) : M = comb (rot M) (dil M) (shr M) := by
  rw [Matrix.trace_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [comb_eq, rot, dil, shr]
  linarith

/-- `(R, D, S)` is a basis of `𝔰𝔩₂(ℝ)`: a matrix has trace zero exactly when it is
`ρ R + δ D + σ S` for one, and only one, modal signature `(ρ, δ, σ)` (eq. `decomp`). -/
theorem trace_eq_zero_iff (M : Mat) :
    M.trace = 0 ↔ ∃! c : ℝ × ℝ × ℝ, M = comb c.1 c.2.1 c.2.2 := by
  constructor
  · intro h
    refine ⟨(rot M, dil M, shr M), eq_comb h, ?_⟩
    rintro ⟨ρ, δ, σ⟩ rfl
    simp
  · rintro ⟨c, rfl, -⟩
    exact trace_comb _ _ _

/-! ### One-parameter subgroups -/

lemma R_mul_R : R * R = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two]

/-- `exp(tR)` is the clockwise rotation by the angle `t`. -/
theorem exp_R (t : ℝ) :
    exp (t • R) = !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] := by
  let f : ℂ →ₐ[ℝ] Mat := Complex.liftAux R R_mul_R
  have hf : Continuous f := f.toLinearMap.continuous_of_finiteDimensional
  have h1 : f (t * Complex.I) = t • R := by
    simp [f, Complex.liftAux_apply]
  have h3 : ∀ a b : ℝ, f (a + b * Complex.I) = !![a, b; -b, a] := by
    intro a b
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [f, Complex.liftAux_apply, R, Matrix.algebraMap_matrix_apply]
  let _ : NormedRing Mat := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ Mat := Matrix.linftyOpNormedAlgebra
  have h2 := map_exp f hf (t * Complex.I)
  rw [h1, ← Complex.exp_eq_exp_ℂ, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin] at h2
  exact h2.symm.trans (h3 _ _)

/-- `exp(tD)` dilates the first axis by `eᵗ` and the second by `e⁻ᵗ`. -/
theorem exp_D (t : ℝ) : exp (t • D) = !![Real.exp t, 0; 0, Real.exp (-t)] := by
  have h : t • D = diagonal ![t, -t] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  rw [h, Matrix.exp_diagonal, Pi.exp_def, Real.exp_eq_exp_ℝ]
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma S_mul_S : S * S = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]

/-- `exp(tS)` is the horizontal shear by `t`. -/
theorem exp_S (t : ℝ) : exp (t • S) = !![1, t; 0, 1] := by
  have h2 : (t • S) ^ 2 = 0 := by rw [pow_two, smul_mul_smul_comm, S_mul_S, smul_zero]
  have h : exp (t • S) = 1 + t • S := by
    rw [exp_eq_tsum ℝ]
    simp only
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
    · intro n hn
      have : 2 ≤ n := by rwa [Finset.mem_range, not_lt] at hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le this
      rw [pow_add, h2, zero_mul, smul_zero]
  rw [h]
  ext i j; fin_cases i <;> fin_cases j <;> simp [S]

/-! ### Section 4: the architectures -/

/-- **RoPE.** In the band of frequency `ω`, position `n` acts by `exp(-ω n R)`,
so the rotation rate is `-ω`. -/
theorem rope (ω n : ℝ) :
    !![Real.cos (ω * n), -Real.sin (ω * n); Real.sin (ω * n), Real.cos (ω * n)]
      = exp (n • comb (-ω) 0 0) := by
  have : n • comb (-ω) 0 0 = (-(ω * n)) • R := by
    simp [comb, smul_smul, mul_comm]
  rw [this, exp_R]
  simp

/-- **ALiBi.** The factor `e^{-md}` on an attention weight is the first diagonal entry
of `exp(-m d D)`, so the dilation rate is `-m`. -/
theorem alibi (m d : ℝ) : Real.exp (-(m * d)) = exp (d • comb 0 (-m) 0) 0 0 := by
  have : d • comb 0 (-m) 0 = (-(m * d)) • D := by
    simp [comb, smul_smul, mul_comm]
  rw [this, exp_D]
  simp

/-- **Layer recurrence.** A uniform rescaling commutes with everything and its
trace-free part is zero. -/
theorem uniform_rescaling (c : ℝ) (M : Mat) :
    Commute (c • (1 : Mat)) M ∧
      c • (1 : Mat) - ((c • (1 : Mat)).trace / 2) • (1 : Mat) = 0 := by
  refine ⟨(Commute.one_left M).smul_left c, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-! ### Section 5: structure constants -/

theorem lie_D_S : ⁅D, S⁆ = (2 : ℝ) • S := by
  rw [Ring.lie_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [D, S, Matrix.mul_apply, Fin.sum_univ_two]

theorem lie_R_S : ⁅R, S⁆ = D := by
  rw [Ring.lie_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [R, D, S, Matrix.mul_apply, Fin.sum_univ_two]

theorem lie_D_R : ⁅D, R⁆ = (-2 : ℝ) • R + (4 : ℝ) • S := by
  rw [Ring.lie_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [R, D, S, Matrix.mul_apply, Fin.sum_univ_two]

/-- The lower-triangular shear is `S - R`. -/
theorem S_transpose : Sᵀ = S - R := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [R, S]

/-- The bracket of two velocities, in components. -/
theorem lie_comb (ρ₁ δ₁ σ₁ ρ₂ δ₂ σ₂ : ℝ) :
    ⁅comb ρ₁ δ₁ σ₁, comb ρ₂ δ₂ σ₂⁆ =
      comb (2 * (ρ₁ * δ₂ - δ₁ * ρ₂)) (ρ₁ * σ₂ - σ₁ * ρ₂)
        (-4 * (ρ₁ * δ₂ - δ₁ * ρ₂) + 2 * (δ₁ * σ₂ - σ₁ * δ₂)) := by
  rw [Ring.lie_def]
  simp only [comb_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp <;> ring

/-! ### Curvature on `𝔰𝔩₂` -/

open scoped Matrix.Norms.Operator

/-- The curvature in components, for velocities `ρ R + δ D + σ S` with rates that
depend on the position. -/
theorem curvature_comb {ρn δn σn ρl δl σl : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hρn : DifferentiableAt ℝ ρn p) (hδn : DifferentiableAt ℝ δn p)
    (hσn : DifferentiableAt ℝ σn p) (hρl : DifferentiableAt ℝ ρl p)
    (hδl : DifferentiableAt ℝ δl p) (hσl : DifferentiableAt ℝ σl p) :
    curvature (fun q => comb (ρn q) (δn q) (σn q)) (fun q => comb (ρl q) (δl q) (σl q)) p =
      comb
        (fderiv ℝ ρl p (1, 0) - fderiv ℝ ρn p (0, 1) + 2 * (ρn p * δl p - δn p * ρl p))
        (fderiv ℝ δl p (1, 0) - fderiv ℝ δn p (0, 1) + (ρn p * σl p - σn p * ρl p))
        (fderiv ℝ σl p (1, 0) - fderiv ℝ σn p (0, 1)
          + (-4 * (ρn p * δl p - δn p * ρl p) + 2 * (δn p * σl p - σn p * δl p))) := by
  refine (curvature_lincomb R D S hρn hδn hσn hρl hδl hσl).trans ?_
  change comb _ _ _ + ⁅comb _ _ _, comb _ _ _⁆ = _
  rw [lie_comb]
  simp only [comb]
  module

/-- The curvature of trace-free velocities is trace-free, so `F = ρ_F R + δ_F D + σ_F S`. -/
theorem curvature_eq_comb {Vn Vl : ℝ × ℝ → Mat} {p : ℝ × ℝ}
    (hn : DifferentiableAt ℝ Vn p) (hl : DifferentiableAt ℝ Vl p)
    (tn : ∀ q, (Vn q).trace = 0) (tl : ∀ q, (Vl q).trace = 0) :
    curvature Vn Vl p = comb (rot (curvature Vn Vl p)) (dil (curvature Vn Vl p))
      (shr (curvature Vn Vl p)) := by
  apply eq_comb
  exact apply_curvature_eq_zero
    (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℝ ℝ))
    (fun x y => Matrix.trace_mul_comm x y) hn hl tn tl

/-! ### Section 7: RoPE with layer recurrence -/

/-- The worked example (eq. `worked`), as a matrix and in components. -/
theorem worked_example (ρ δ : ℝ) (p : ℝ × ℝ) :
    curvature (fun _ => ρ • R) (fun _ => δ • D) p = comb (2 * ρ * δ) 0 (-4 * ρ * δ) ∧
    curvature (fun _ => ρ • R) (fun _ => δ • D) p = (-2 * ρ * δ) • !![0, 1; 1, 0] := by
  have h : curvature (fun _ => ρ • R) (fun _ => δ • D) p = comb (2 * ρ * δ) 0 (-4 * ρ * δ) := by
    rw [curvature_const]
    have h1 : ρ • R = comb ρ 0 0 := by simp [comb]
    have h2 : δ • D = comb 0 δ 0 := by simp [comb]
    rw [h1, h2, lie_comb]
    congr 1 <;> ring
  refine ⟨h, ?_⟩
  rw [h, comb_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp
  ring

/-- **Shear emergence.** Pure rotation along the sequence and pure dilation along the
depth give a curvature with shear `σ_F = -4 ρₙ δₗ = -2 ρ_F`, and it is nonzero as soon
as both rates are. -/
theorem shear_emergence (ρ δ : ℝ) (p : ℝ × ℝ) :
    let F := curvature (fun _ => ρ • R) (fun _ => δ • D) p
    shr F = -4 * ρ * δ ∧ shr F = -2 * rot F ∧ dil F = 0 ∧ (ρ ≠ 0 → δ ≠ 0 → shr F ≠ 0) := by
  intro F
  have hF : F = comb (2 * ρ * δ) 0 (-4 * ρ * δ) := (worked_example ρ δ p).1
  rw [hF]
  refine ⟨by simp, by simp; ring, by simp, fun h1 h2 => ?_⟩
  simp [h1, h2]

end RotationDilationShear
