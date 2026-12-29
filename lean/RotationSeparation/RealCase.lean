/-
"How many points can a rotation separate?", Proposition 11.3 (The real case), for the rotations
`x ↦ A x Aᵀ`, `A ∈ SO(3)`, of the real symmetric matrices: every rotation is conjugate to some
`r_φ`, `0 ≤ φ ≤ π`, and the eigen-angles of `r_φ` on the space `V` of the trace-free matrices are
`0, ±φ, ±2φ`. `RealPoints.lean` has the consequences for the points.

The paper takes the axis of a rotation of `ℝ³` as known. Here it comes from `det (A - 1) = 0`, and a
unit vector `v` on the axis is completed to an orthonormal basis of determinant `1` with the cross
product.
-/
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import RotationSeparation.RealLimits
import RotationSeparation.Reference

namespace RotationSeparation

open Finset Matrix Filter Topology

/-! ### The space `V` of `H₃(ℝ)` and the action of `SO(3)` -/

/-- The group `SO(3)`. -/
abbrev SO3 : Submonoid (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- `V` for `K = ℝ`: the real symmetric matrices of trace `0`. -/
def SymV : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {x | x.transpose = x ∧ x.trace = 0}
  add_mem' {x y} hx hy := by
    refine ⟨by rw [transpose_add, hx.1, hy.1], ?_⟩
    rw [trace_add, hx.2, hy.2, add_zero]
  zero_mem' := by simp
  smul_mem' r x hx := by
    refine ⟨by rw [transpose_smul, hx.1], ?_⟩
    rw [trace_smul, hx.2, smul_zero]

/-- The five coordinates of an element of `V`. -/
def symCoord : SymV ≃ₗ[ℝ] (Fin 5 → ℝ) where
  toFun x := ![x.1 0 0, x.1 1 1, x.1 0 1, x.1 0 2, x.1 1 2]
  invFun c := ⟨!![c 0, c 2, c 3; c 2, c 1, c 4; c 3, c 4, -c 0 - c 1], by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · rw [trace_fin_three]; simp⟩
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl
  left_inv x := by
    have h : ∀ i j, x.1 j i = x.1 i j := fun i j => congrFun (congrFun x.2.1 i) j
    have ht : x.1 0 0 + x.1 1 1 + x.1 2 2 = 0 := by
      have := x.2.2; rwa [trace_fin_three] at this
    refine Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h 0 1, h 0 2, h 1 2]
    linarith
  right_inv c := by ext i; fin_cases i <;> rfl

/-- `dim V = 5`. -/
theorem finrank_SymV : Module.finrank ℝ SymV = 5 := by
  rw [symCoord.finrank_eq, Module.finrank_fin_fun]

lemma SO3.mul_tr (A : SO3) : A.1 * A.1.transpose = 1 :=
  (mem_orthogonalGroup_iff (Fin 3) ℝ).1 (mem_specialOrthogonalGroup_iff.1 A.2).1

lemma SO3.tr_mul (A : SO3) : A.1.transpose * A.1 = 1 :=
  (mem_orthogonalGroup_iff' (Fin 3) ℝ).1 (mem_specialOrthogonalGroup_iff.1 A.2).1

/-- The rotation `x ↦ A x Aᵀ` on `V`. -/
def actR (A : SO3) : SymV →ₗ[ℝ] SymV where
  toFun x := ⟨A.1 * x.1 * A.1.transpose, by
    constructor
    · rw [transpose_mul, transpose_mul, transpose_transpose, x.2.1, Matrix.mul_assoc]
    · rw [trace_mul_comm, ← Matrix.mul_assoc, SO3.tr_mul, Matrix.one_mul]; exact x.2.2⟩
  map_add' x y := Subtype.ext (by
    change A.1 * (x.1 + y.1) * _ = _; rw [Matrix.mul_add, Matrix.add_mul]; rfl)
  map_smul' r x := Subtype.ext (by
    change A.1 * (r • x.1) * _ = _; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl)

lemma actR_mul (A B : SO3) : actR (A * B) = actR A * actR B := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  change (A.1 * B.1) * x.1 * (A.1 * B.1).transpose = A.1 * (B.1 * x.1 * B.1.transpose) * _
  rw [transpose_mul]; simp only [Matrix.mul_assoc]

lemma actR_one : actR 1 = 1 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  change (1 : Matrix (Fin 3) (Fin 3) ℝ) * x.1 * (1 : Matrix (Fin 3) (Fin 3) ℝ).transpose = x.1
  simp

/-- The defect `Δ(g) = 1 - tr (g|_V) / 5` of a rotation of `H₃(ℝ)`. -/
noncomputable def defR (A : SO3) : ℝ := 1 - LinearMap.trace ℝ SymV (actR A) / 5

/-- The transposed matrix, as an element of `SO(3)`. -/
def SO3.tr (A : SO3) : SO3 := ⟨A.1.transpose, mem_specialOrthogonalGroup_iff.2
  ⟨(mem_orthogonalGroup_iff (Fin 3) ℝ).2 (by
    change A.1.transpose * A.1.transpose.transpose = 1
    rw [transpose_transpose, SO3.tr_mul]),
    by rw [det_transpose]; exact (mem_specialOrthogonalGroup_iff.1 A.2).2⟩⟩

lemma SO3.tr_mul' (A : SO3) : SO3.tr A * A = 1 := Subtype.ext (SO3.tr_mul A)
lemma SO3.mul_tr' (A : SO3) : A * SO3.tr A = 1 := Subtype.ext (SO3.mul_tr A)

lemma defR_conj (A B : SO3) : defR (B * A * SO3.tr B) = defR A := by
  rw [defR, defR, actR_mul, LinearMap.trace_mul_comm, ← actR_mul, ← mul_assoc, SO3.tr_mul', one_mul]

/-- The rotation by `φ` in the coordinates `1, 2`, as an element of `SO(3)`. -/
noncomputable def RSO (φ : ℝ) : SO3 := ⟨Rmat φ, mem_specialOrthogonalGroup_iff.2
  ⟨(Rorth φ).2, by
    rw [det_fin_three]; simp [Rmat]
    linear_combination Real.cos_sq_add_sin_sq φ⟩⟩

/-- Proposition 11.3: `tr (r_φ|_V) = 1 + 2 cos φ + 2 cos 2φ`, so `Δ(r_φ)` is `Δ_φ` for `d = 1`. -/
theorem trace_RSO (φ : ℝ) :
    LinearMap.trace ℝ SymV (actR (RSO φ)) = 1 + 2 * Real.cos φ + 2 * Real.cos (2 * φ) ∧
      defR (RSO φ) = Dref 1 φ := by
  have h : LinearMap.trace ℝ SymV (actR (RSO φ)) =
      1 + 2 * Real.cos φ + 2 * Real.cos (2 * φ) := by
    rw [← LinearMap.trace_conj' (actR (RSO φ)) symCoord, LinearMap.trace_eq_matrix_trace ℝ
      (Pi.basisFun ℝ (Fin 5)), Matrix.trace]
    have e : ∀ i, (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 5)) (Pi.basisFun ℝ (Fin 5))
        (symCoord.conj (actR (RSO φ)))).diag i =
        symCoord (actR (RSO φ) (symCoord.symm (Pi.single i 1))) i := fun i => by
      rw [diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]; rfl
    simp only [e, Fin.sum_univ_five]
    have f : ∀ c : Fin 5 → ℝ, symCoord (actR (RSO φ) (symCoord.symm c)) =
        ![(Rmat φ * !![c 0, c 2, c 3; c 2, c 1, c 4; c 3, c 4, -c 0 - c 1] *
            (Rmat φ).transpose) 0 0,
          (Rmat φ * !![c 0, c 2, c 3; c 2, c 1, c 4; c 3, c 4, -c 0 - c 1] *
            (Rmat φ).transpose) 1 1,
          (Rmat φ * !![c 0, c 2, c 3; c 2, c 1, c 4; c 3, c 4, -c 0 - c 1] *
            (Rmat φ).transpose) 0 1,
          (Rmat φ * !![c 0, c 2, c 3; c 2, c 1, c 4; c 3, c 4, -c 0 - c 1] *
            (Rmat φ).transpose) 0 2,
          (Rmat φ * !![c 0, c 2, c 3; c 2, c 1, c 4; c 3, c 4, -c 0 - c 1] *
            (Rmat φ).transpose) 1 2] := fun c => rfl
    simp only [f, Rmat]
    simp [Matrix.mul_apply, Fin.sum_univ_three, Real.cos_two_mul]
    linear_combination -Real.cos_sq_add_sin_sq φ
  refine ⟨h, ?_⟩
  rw [defR, h, Dref]; push_cast; ring

/-- Proposition 11.3, the eigen-angles `0, ±φ, ±2φ` of `r_φ` on `V`: it fixes `diag(1, 1, -2)`,
turns the plane of `e₁e₃ᵀ + e₃e₁ᵀ`, `e₂e₃ᵀ + e₃e₂ᵀ` by `φ`, and turns the plane of
`diag(1, -1, 0)`, `e₁e₂ᵀ + e₂e₁ᵀ` by `2φ`. These five matrices are a basis of `V`. -/
theorem RSO_turns (φ : ℝ) :
    (Rmat φ * !![1, 0, 0; 0, 1, 0; 0, 0, -2] * (Rmat φ).transpose = !![1, 0, 0; 0, 1, 0; 0, 0, -2] ∧
    ∀ a b : ℝ,
      Rmat φ * !![0, 0, a; 0, 0, b; a, b, 0] * (Rmat φ).transpose =
        !![0, 0, Real.cos φ * a - Real.sin φ * b; 0, 0, Real.sin φ * a + Real.cos φ * b;
          Real.cos φ * a - Real.sin φ * b, Real.sin φ * a + Real.cos φ * b, 0] ∧
      Rmat φ * !![a, b, 0; b, -a, 0; 0, 0, 0] * (Rmat φ).transpose =
        !![Real.cos (2 * φ) * a - Real.sin (2 * φ) * b,
            Real.sin (2 * φ) * a + Real.cos (2 * φ) * b, 0;
          Real.sin (2 * φ) * a + Real.cos (2 * φ) * b,
            -(Real.cos (2 * φ) * a - Real.sin (2 * φ) * b), 0; 0, 0, 0]) ∧
    LinearIndependent ℝ (![!![1, 0, 0; 0, 1, 0; 0, 0, -2], !![0, 0, 1; 0, 0, 0; 1, 0, 0],
      !![0, 0, 0; 0, 0, 1; 0, 1, 0], !![1, 0, 0; 0, -1, 0; 0, 0, 0],
      !![0, 1, 0; 1, 0, 0; 0, 0, 0]] : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ) := by
  refine ⟨⟨?_, fun a b => ⟨?_, ?_⟩⟩, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Rmat] <;> linarith [Real.cos_sq_add_sin_sq φ]
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Rmat] <;> ring
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Rmat, Real.cos_two_mul', Real.sin_two_mul] <;> ring
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have e : ∀ i j, (∑ k, g k • (![!![1, 0, 0; 0, 1, 0; 0, 0, -2], !![0, 0, 1; 0, 0, 0; 1, 0, 0],
      !![0, 0, 0; 0, 0, 1; 0, 1, 0], !![1, 0, 0; 0, -1, 0; 0, 0, 0],
      !![0, 1, 0; 1, 0, 0; 0, 0, 0]] : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ) k) i j = 0 :=
      fun i j => by rw [hg]; rfl
    simp only [Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_five] at e
    have e22 : g 0 = 0 := by simpa using e 2 2
    have e00 : g 0 + g 3 = 0 := by simpa using e 0 0
    have e02 : g 1 = 0 := by simpa using e 0 2
    have e12 : g 2 = 0 := by simpa using e 1 2
    have e01 : g 4 = 0 := by simpa using e 0 1
    intro i
    fin_cases i
    · exact e22
    · exact e02
    · exact e12
    · change g 3 = 0; rw [e22] at e00; linarith
    · exact e01

/-! ### Every rotation is conjugate to some `r_φ` -/

/-- A rotation of `ℝ³` has an axis. -/
lemma exists_axis (A : SO3) : ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ A.1 *ᵥ v = v := by
  have hd : (A.1 - 1).det = 0 := by
    have h1 : A.1 - 1 = A.1 * (1 - A.1).transpose := by
      rw [transpose_sub, transpose_one, Matrix.mul_sub, Matrix.mul_one, SO3.mul_tr]
    have h2 : (A.1 - 1).det = (1 - A.1).det := by
      conv_lhs => rw [h1]
      rw [det_mul, det_transpose, (mem_specialOrthogonalGroup_iff.1 A.2).2, one_mul]
    have h3 : (1 - A.1).det = -(A.1 - 1).det := by
      rw [← neg_sub, det_neg]; norm_num
    linarith
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hd
  have hv' : A.1 *ᵥ v = v := by
    rw [sub_mulVec, one_mulVec] at hv; exact sub_eq_zero.1 hv
  have hp : 0 < v ⬝ᵥ v := lt_of_le_of_ne (by simpa using dotProduct_star_self_nonneg v)
    fun h => hv0 (dotProduct_self_eq_zero.1 h.symm)
  refine ⟨(√(v ⬝ᵥ v))⁻¹ • v, ?_, by rw [mulVec_smul, hv']⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']

/-- A unit vector is the third column of a rotation. -/
lemma exists_frame_real {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) :
    ∃ B : SO3, ∀ i, B.1 i 2 = v i := by
  rw [dotProduct, Fin.sum_univ_three] at hv
  obtain ⟨u, hu, huv⟩ : ∃ u : Fin 3 → ℝ, u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 ∧
      u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by
    by_cases h : v 0 * v 0 + v 1 * v 1 = 0
    · have h0 : v 0 = 0 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
      exact ⟨![1, 0, 0], by simp, by simp [h0]⟩
    · have hp : 0 < v 0 * v 0 + v 1 * v 1 :=
        lt_of_le_of_ne (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Ne.symm h)
      have hr := Real.mul_self_sqrt hp.le
      have hr0 : √(v 0 * v 0 + v 1 * v 1) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
      refine ⟨![-v 1 / √(v 0 * v 0 + v 1 * v 1), v 0 / √(v 0 * v 0 + v 1 * v 1), 0], ?_, ?_⟩
      · simp only [cons_val_zero, cons_val_one, Matrix.cons_val]
        generalize √(v 0 * v 0 + v 1 * v 1) = r at hr hr0
        field_simp; linarith
      · simp only [cons_val_zero, cons_val_one, Matrix.cons_val]; ring
  set M : Matrix (Fin 3) (Fin 3) ℝ := !![u 0, v 1 * u 2 - v 2 * u 1, v 0;
    u 1, v 2 * u 0 - v 0 * u 2, v 1; u 2, v 0 * u 1 - v 1 * u 0, v 2] with hM
  have hO : M.transpose * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j
    · change u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1; exact hu
    · change u 0 * (v 1 * u 2 - v 2 * u 1) + u 1 * (v 2 * u 0 - v 0 * u 2) +
        u 2 * (v 0 * u 1 - v 1 * u 0) = 0
      ring
    · change u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0; exact huv
    · change (v 1 * u 2 - v 2 * u 1) * u 0 + (v 2 * u 0 - v 0 * u 2) * u 1 +
        (v 0 * u 1 - v 1 * u 0) * u 2 = 0
      ring
    · change (v 1 * u 2 - v 2 * u 1) * (v 1 * u 2 - v 2 * u 1) +
        (v 2 * u 0 - v 0 * u 2) * (v 2 * u 0 - v 0 * u 2) +
        (v 0 * u 1 - v 1 * u 0) * (v 0 * u 1 - v 1 * u 0) = 1
      linear_combination (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * hu + hv -
        (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * huv
    · change (v 1 * u 2 - v 2 * u 1) * v 0 + (v 2 * u 0 - v 0 * u 2) * v 1 +
        (v 0 * u 1 - v 1 * u 0) * v 2 = 0
      ring
    · change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = 0; linear_combination huv
    · change v 0 * (v 1 * u 2 - v 2 * u 1) + v 1 * (v 2 * u 0 - v 0 * u 2) +
        v 2 * (v 0 * u 1 - v 1 * u 0) = 0
      ring
    · change v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1; exact hv
  have hdet : M.det = 1 := by
    rw [det_fin_three]; simp [hM]
    linear_combination (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * hu + hv -
        (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * huv
  refine ⟨⟨M, mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff' (Fin 3) ℝ).2 hO, hdet⟩⟩,
    fun i => ?_⟩
  fin_cases i <;> rfl

/-- A rotation that fixes the third axis is some `R(θ)`. -/
lemma exists_angle {C : SO3} (hC : ∀ i, C.1 i 2 = if i = 2 then 1 else 0) :
    ∃ θ ∈ Set.Ioc (-Real.pi) Real.pi, C = RSO θ := by
  have h02 : C.1 0 2 = 0 := by simpa using hC 0
  have h12 : C.1 1 2 = 0 := by simpa using hC 1
  have h22 : C.1 2 2 = 1 := by simpa using hC 2
  have hr := congrFun (congrFun (SO3.mul_tr C) 2) 2
  have h00 := congrFun (congrFun (SO3.tr_mul C) 0) 0
  have h01 := congrFun (congrFun (SO3.tr_mul C) 0) 1
  have h11 := congrFun (congrFun (SO3.tr_mul C) 1) 1
  have hd := (mem_specialOrthogonalGroup_iff.1 C.2).2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply, one_apply_eq] at hr h00 h11
  simp only [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply] at h01
  rw [one_apply_ne (by decide)] at h01
  rw [h22] at hr
  have h20 : C.1 2 0 = 0 := by nlinarith [mul_self_nonneg (C.1 2 0), mul_self_nonneg (C.1 2 1)]
  have h21 : C.1 2 1 = 0 := by nlinarith [mul_self_nonneg (C.1 2 0), mul_self_nonneg (C.1 2 1)]
  rw [det_fin_three, h02, h12, h20, h21, h22] at hd
  rw [h20] at h00 h01
  rw [h21] at h01 h11
  have e1 : C.1 1 1 = C.1 0 0 := by
    linear_combination (-C.1 1 1) * h00 + C.1 1 0 * h01 + C.1 0 0 * hd
  have e2 : C.1 0 1 = -C.1 1 0 := by
    linear_combination (-C.1 0 1) * h00 + C.1 0 0 * h01 - C.1 1 0 * hd
  set z : ℂ := ⟨C.1 0 0, C.1 1 0⟩ with hz
  have hn : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    rw [show C.1 0 0 * C.1 0 0 + C.1 1 0 * C.1 1 0 = 1 by linarith, Real.sqrt_one]
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hn; exact zero_ne_one hn
  have hcos : Real.cos z.arg = C.1 0 0 := by rw [Complex.cos_arg hz0, hn, div_one]
  have hsin : Real.sin z.arg = C.1 1 0 := by rw [Complex.sin_arg, hn, div_one]
  refine ⟨z.arg, ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩, Subtype.ext ?_⟩
  ext i j
  change C.1 i j = Rmat z.arg i j
  fin_cases i <;> fin_cases j <;> simp [Rmat, hcos, hsin, h02, h12, h20, h21, h22, e1, e2]

/-- The half turn about the first axis. -/
def halfTurn : SO3 := ⟨!![1, 0, 0; 0, -1, 0; 0, 0, -1], mem_specialOrthogonalGroup_iff.2
  ⟨(mem_orthogonalGroup_iff (Fin 3) ℝ).2 (by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp),
    by rw [det_fin_three]; simp⟩⟩

lemma halfTurn_conj (θ : ℝ) : halfTurn * RSO (-θ) * SO3.tr halfTurn = RSO θ := by
  refine Subtype.ext ?_
  change !![1, 0, 0; 0, -1, 0; 0, 0, -1] * Rmat (-θ) *
    (!![1, 0, 0; 0, -1, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ).transpose = Rmat θ
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [Rmat]

lemma SO3.tr_mul_rev (A B : SO3) : SO3.tr (A * B) = SO3.tr B * SO3.tr A :=
  Subtype.ext (transpose_mul A.1 B.1)

/-- **Proposition 11.3**: every rotation of `H₃(ℝ)` is conjugate to some `r_φ`, `0 ≤ φ ≤ π`. -/
theorem exists_conj_RSO (A : SO3) :
    ∃ B : SO3, ∃ φ ∈ Set.Icc 0 Real.pi, A = B * RSO φ * SO3.tr B := by
  obtain ⟨v, hv1, hv⟩ := exists_axis A
  obtain ⟨B, hB⟩ := exists_frame_real hv1
  have hC : ∀ i, (SO3.tr B * A * B).1 i 2 = if i = 2 then 1 else 0 := by
    intro i
    have h1 : (A.1 * B.1).col 2 = v := by
      funext j
      have := congrFun hv j
      rw [mulVec, dotProduct] at this
      rw [col_apply, Matrix.mul_apply, sum_congr rfl fun l _ => by rw [hB l]]
      exact this
    have h2 : (SO3.tr B * A * B).1 = B.1.transpose * (A.1 * B.1) := Matrix.mul_assoc _ _ _
    have h3 : ∀ l, (A.1 * B.1) l 2 = B.1 l 2 := fun l => (congrFun h1 l).trans (hB l).symm
    rw [h2, Matrix.mul_apply, sum_congr rfl fun l _ => by rw [h3 l], ← Matrix.mul_apply,
      SO3.tr_mul, one_apply]
  obtain ⟨θ, hθ, he⟩ := exists_angle hC
  have hA : A = B * RSO θ * SO3.tr B := by
    rw [← he, mul_assoc, mul_assoc, mul_assoc, SO3.mul_tr', mul_one, ← mul_assoc, SO3.mul_tr',
      one_mul]
  rcases le_total 0 θ with h | h
  · exact ⟨B, θ, ⟨h, hθ.2⟩, hA⟩
  · refine ⟨B * halfTurn, -θ, ⟨by linarith, by linarith [hθ.1]⟩, ?_⟩
    rw [hA, ← halfTurn_conj θ, SO3.tr_mul_rev]; simp only [mul_assoc]

end RotationSeparation
