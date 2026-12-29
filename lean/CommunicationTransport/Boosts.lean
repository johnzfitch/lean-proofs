/-
"Beyond the Communication Map", Appendix B: Definition B.1 and Proposition B.1, the rank-two law
(Thomas--Wigner rotation) for two positive 2 × 2 matrices of determinant one.

A boost of rapidity `t` along the axis at angle `θ` is `cosh t I + sinh t N(θ)`, where
`N(θ) = [[cos 2θ, sin 2θ], [sin 2θ, -cos 2θ]]` is the reflection in this axis. The compact angle of
a matrix with positive determinant is read from its trace and its skew part; `compactAngle_spec`
shows that it is the rotation angle of the orthogonal polar factor.
-/
import CommunicationTransport.PairOperator
import CommunicationTransport.Composites
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Arsinh

namespace CommunicationTransport

open Matrix Finset
open scoped MatrixOrder

/-! ### Boosts -/

/-- The reflection in the axis at angle `θ`: symmetric, traceless, with square `I`. -/
noncomputable def axis (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (2 * θ), Real.sin (2 * θ); Real.sin (2 * θ), -Real.cos (2 * θ)]

/-- The boost of rapidity `t` along the axis at angle `θ`. -/
noncomputable def boost (t θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.cosh t • 1 + Real.sinh t • axis θ

lemma axis_mul_self (θ : ℝ) : axis θ * axis θ = 1 := by
  have h := Real.sin_sq_add_cos_sq (2 * θ)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [axis, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

lemma boost_entries (t θ : ℝ) : boost t θ =
    !![Real.cosh t + Real.sinh t * Real.cos (2 * θ), Real.sinh t * Real.sin (2 * θ);
      Real.sinh t * Real.sin (2 * θ), Real.cosh t - Real.sinh t * Real.cos (2 * θ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [boost, axis, sub_eq_add_neg]

lemma det_boost (t θ : ℝ) : (boost t θ).det = 1 := by
  rw [boost_entries, det_fin_two_of]
  have h1 := Real.cosh_sq t
  have h2 := Real.sin_sq_add_cos_sq (2 * θ)
  nlinarith

/-- The major axis at angle `θ` is the eigenvector for `e^t`. -/
lemma boost_mulVec_major (t θ : ℝ) :
    boost t θ *ᵥ ![Real.cos θ, Real.sin θ] = Real.exp t • ![Real.cos θ, Real.sin θ] := by
  have h := Real.sin_sq_add_cos_sq θ
  have h1 := Real.cosh_add_sinh t
  rw [boost_entries]
  ext i; fin_cases i
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, Real.sin_two_mul, Real.cos_two_mul,
      Pi.smul_apply, smul_eq_mul, of_apply, cons_val', cons_val_zero, cons_val_one, Fin.zero_eta]
    linear_combination (2 * Real.sinh t * Real.cos θ) * h + Real.cos θ * h1
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, Real.sin_two_mul, Real.cos_two_mul,
      Pi.smul_apply, smul_eq_mul, of_apply, cons_val', cons_val_zero, cons_val_one, Fin.mk_one]
    linear_combination Real.sin θ * h1

lemma rot_mul_transpose (θ : ℝ) : rot θ * (rot θ)ᵀ = 1 := by
  have h := Real.sin_sq_add_cos_sq θ
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

lemma rot_transpose_mul (θ : ℝ) : (rot θ)ᵀ * rot θ = 1 := mul_eq_one_comm.1 (rot_mul_transpose θ)

lemma rot_mem (θ : ℝ) : rot θ ∈ orthogonalGroup (Fin 2) ℝ :=
  (mem_orthogonalGroup_iff _ _).2 (rot_mul_transpose θ)

/-- `boost t θ = R(θ) diag(e^t, e^{-t}) R(θ)ᵀ`. -/
lemma boost_eq_frame (t θ : ℝ) :
    boost t θ = rot θ * diagonal ![Real.exp t, Real.exp (-t)] * (rot θ)ᵀ := by
  have h := Real.sin_sq_add_cos_sq θ
  have h1 := Real.cosh_add_sinh t
  have h2 := Real.cosh_sub_sinh t
  rw [boost_entries, ← h1, ← h2]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [rot, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, Real.sin_two_mul,
      Real.cos_two_mul, of_apply, cons_val', cons_val_zero, cons_val_one, Fin.mk_one,
      Fin.zero_eta, transpose_apply, Fin.isValue, reduceIte, one_ne_zero, zero_ne_one,
      cons_val_fin_one]
  · linear_combination (Real.sinh t - Real.cosh t) * h
  · ring
  · ring
  · linear_combination (-Real.sinh t - Real.cosh t) * h

lemma boost_posDef (t θ : ℝ) : (boost t θ).PosDef := by
  rw [boost_eq_frame]
  refine posDef_conj (posDef_diagonal_iff.2 fun i => ?_)
    (IsUnit.of_mul_eq_one _ (rot_mul_transpose θ))
  fin_cases i <;> simp [Real.exp_pos]

/-- Definition B.1: every positive definite symmetric 2 × 2 matrix of determinant one is a boost,
along the direction of an eigenvector for its largest eigenvalue `λ_max`, with rapidity
`t = ½ log(λ_max/λ_min)`. -/
theorem exists_boost {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) (hdet : A.det = 1) :
    ∃ t θ lmax lmin : ℝ, 0 ≤ t ∧ A = boost t θ ∧ 0 < lmin ∧ lmin ≤ lmax ∧
      spec A = {lmax, lmin} ∧ t = 1 / 2 * Real.log (lmax / lmin) ∧
      A *ᵥ ![Real.cos θ, Real.sin θ] = lmax • ![Real.cos θ, Real.sin θ] := by
  have hsymm : A 1 0 = A 0 1 := congrFun (congrFun (transpose_of_posDef hA) 0) 1
  have h0 : 0 < A 0 0 := hA.diag_pos
  have h1 : 0 < A 1 1 := hA.diag_pos
  rw [det_fin_two, hsymm] at hdet
  set u := (A 0 0 - A 1 1) / 2 with hu
  set b := A 0 1 with hb
  set c := (A 0 0 + A 1 1) / 2 with hc
  have hcub : c ^ 2 = 1 + (u ^ 2 + b ^ 2) := by rw [hu, hc]; linear_combination hdet
  -- `(u, b) = sinh t (cos 2θ, sin 2θ)`
  set z : ℂ := ⟨u, b⟩ with hz
  have hnorm : ‖z‖ ^ 2 = u ^ 2 + b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; ring
  set t := Real.arsinh ‖z‖ with ht
  have hsinh : Real.sinh t = ‖z‖ := Real.sinh_arsinh _
  have hcosh : Real.cosh t = c := by
    have h2 : Real.cosh t ^ 2 = c ^ 2 := by rw [Real.cosh_sq, hsinh, hnorm, hcub]; ring
    exact (pow_left_inj₀ (Real.cosh_pos t).le (by positivity) two_ne_zero).1 h2
  have ht0 : 0 ≤ t := Real.arsinh_nonneg_iff.2 (norm_nonneg z)
  have hAb : A = boost t (z.arg / 2) := by
    rw [boost_entries, hsinh, hcosh, mul_div_cancel₀ _ two_ne_zero, Complex.norm_mul_cos_arg,
      Complex.norm_mul_sin_arg]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hu, hc, hz, hsymm] <;> ring
  refine ⟨t, z.arg / 2, Real.exp t, Real.exp (-t), ht0, hAb, Real.exp_pos _,
    Real.exp_le_exp.2 (by linarith), ?_, ?_, ?_⟩
  · rw [hAb, boost_eq_frame, spec_frame (rot_transpose_mul _)]
    ext x; simp [Fin.exists_fin_two, eq_comm]
  · rw [← Real.exp_sub, Real.log_exp]; ring
  · conv_lhs => rw [hAb]
    exact boost_mulVec_major _ _

/-! ### The compact angle -/

/-- Definition B.1, the compact angle of a 2 × 2 matrix: `atan2` of the skew part and the trace. -/
noncomputable def compactAngle (g : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Complex.arg ⟨g 0 0 + g 1 1, g 1 0 - g 0 1⟩

/-- For `det g > 0` the compact angle is the rotation angle of the orthogonal polar factor:
`g = (g gᵀ)^{1/2} R(φ)`, and `R(φ)` is the only matrix with this property. -/
theorem compactAngle_spec {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : 0 < g.det) :
    g = root (g * gᵀ) * rot (compactAngle g) ∧
    ∀ R, g = root (g * gᵀ) * R → R = rot (compactAngle g) := by
  set z : ℂ := ⟨g 0 0 + g 1 1, g 1 0 - g 0 1⟩ with hz
  set φ := compactAngle g with hφ
  have hzz : ‖z‖ ^ 2 = (g 0 0 + g 1 1) ^ 2 + (g 1 0 - g 0 1) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; ring
  rw [det_fin_two] at hg
  have hzpos : 0 < ‖z‖ := by
    refine lt_of_le_of_ne (norm_nonneg z) fun h => ?_
    rw [← h] at hzz
    nlinarith [sq_nonneg (g 0 0 - g 1 1), sq_nonneg (g 1 0 + g 0 1)]
  have e1 : ‖z‖ * Real.cos φ = g 0 0 + g 1 1 := Complex.norm_mul_cos_arg z
  have e2 : ‖z‖ * Real.sin φ = g 1 0 - g 0 1 := Complex.norm_mul_sin_arg z
  have hcs := Real.sin_sq_add_cos_sq φ
  -- `S = g R(φ)ᵀ` is symmetric with positive trace and determinant
  set S := g * (rot φ)ᵀ with hS
  have s00 : S 0 0 = g 0 0 * Real.cos φ - g 0 1 * Real.sin φ := by
    simp [hS, rot, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have s01 : S 0 1 = g 0 0 * Real.sin φ + g 0 1 * Real.cos φ := by
    simp [hS, rot, Matrix.mul_apply, Fin.sum_univ_two]
  have s10 : S 1 0 = g 1 0 * Real.cos φ - g 1 1 * Real.sin φ := by
    simp [hS, rot, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have s11 : S 1 1 = g 1 0 * Real.sin φ + g 1 1 * Real.cos φ := by
    simp [hS, rot, Matrix.mul_apply, Fin.sum_univ_two]
  have hsymm : S 0 1 = S 1 0 := by
    refine mul_left_cancel₀ hzpos.ne' ?_
    rw [s01, s10]; linear_combination (g 0 0 + g 1 1) * e2 - (g 1 0 - g 0 1) * e1
  have htr : S 0 0 + S 1 1 = ‖z‖ := by
    refine mul_left_cancel₀ hzpos.ne' ?_
    rw [s00, s11, ← sq, hzz]
    linear_combination (g 0 0 + g 1 1) * e1 + (g 1 0 - g 0 1) * e2
  have hdetS : S 0 0 * S 1 1 - S 0 1 * S 1 0 = g 0 0 * g 1 1 - g 0 1 * g 1 0 := by
    rw [s00, s01, s10, s11]
    linear_combination (g 0 0 * g 1 1 - g 0 1 * g 1 0) * hcs
  have hS00 : 0 < S 0 0 := by
    rw [hsymm] at hdetS
    by_contra h
    push Not at h
    have h3 : 0 < S 1 1 := by linarith
    nlinarith [mul_nonneg (neg_nonneg.2 h) h3.le, sq_nonneg (S 1 0)]
  have hSpos : S.PosDef := by
    refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hsymm]
    · have h1 : star x ⬝ᵥ S *ᵥ x = S 0 0 * x 0 ^ 2 + 2 * S 0 1 * x 0 * x 1 + S 1 1 * x 1 ^ 2 := by
        simp [dotProduct, mulVec, Fin.sum_univ_two, ← hsymm]; ring
      rw [h1]
      have h2 : 0 < S 0 0 * (S 0 0 * x 0 ^ 2 + 2 * S 0 1 * x 0 * x 1 + S 1 1 * x 1 ^ 2) := by
        have h3 : S 0 0 * (S 0 0 * x 0 ^ 2 + 2 * S 0 1 * x 0 * x 1 + S 1 1 * x 1 ^ 2) =
            (S 0 0 * x 0 + S 0 1 * x 1) ^ 2 + (g 0 0 * g 1 1 - g 0 1 * g 1 0) * x 1 ^ 2 := by
          rw [← hdetS, ← hsymm]; ring
        rw [h3]
        by_cases hx1 : x 1 = 0
        · have hx0 : x 0 ≠ 0 := fun h => hx (by ext i; fin_cases i <;> simp [h, hx1])
          have : S 0 0 * x 0 ≠ 0 := mul_ne_zero hS00.ne' hx0
          rw [hx1]; simp only [mul_zero, add_zero]; positivity
        · positivity
      exact (mul_pos_iff_of_pos_left hS00).1 h2
  have hgS : g = S * rot φ := by
    rw [hS, Matrix.mul_assoc, rot_transpose_mul, Matrix.mul_one]
  have hroot : root (g * gᵀ) = S := by
    refine root_eq hSpos.posSemidef ?_
    conv_rhs => rw [hgS]
    rw [transpose_mul, transpose_of_posDef hSpos]
    calc S * S = S * (rot φ * (rot φ)ᵀ) * S := by rw [rot_mul_transpose, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hroot]
  refine ⟨hgS, fun R hR => ?_⟩
  have h5 : ∀ X, S⁻¹ * (S * X) = X := fun X => by
    rw [← Matrix.mul_assoc, inv_mul_of_posDef hSpos, Matrix.one_mul]
  rw [← h5 R, ← hR, ← h5 (rot φ), ← hgS]

/-- The hypothesis `det g > 0` is needed: for `g = diag(2, -1)` the orthogonal polar factor is the
reflection `diag(1, -1)`, which is not a rotation. -/
theorem compactAngle_needs_det :
    let g : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, -1]
    g = root (g * gᵀ) * diagonal ![1, -1] ∧
      ∀ R, g = root (g * gᵀ) * R → R = diagonal ![1, -1] ∧ ∀ φ, R ≠ rot φ := by
  intro g
  have hroot : root (g * gᵀ) = diagonal ![2, 1] := by
    refine root_eq (posSemidef_diagonal_iff.2 fun i => by fin_cases i <;> simp) ?_
    rw [diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> simp
  have h1 : g = diagonal ![2, 1] * diagonal ![1, -1] := by
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => by fin_cases i <;> simp)
  rw [hroot]
  refine ⟨h1, fun R hR => ?_⟩
  have h2 : ∀ X : Matrix (Fin 2) (Fin 2) ℝ,
      diagonal ![1 / 2, 1] * (diagonal ![2, 1] * X) = X := by
    intro X
    rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
    have : (fun i => (![1 / 2, 1] : Fin 2 → ℝ) i * ![2, 1] i) = 1 := by
      ext i; fin_cases i <;> simp
    rw [this]; exact Matrix.one_mul X
  have h3 : R = diagonal ![1, -1] := by rw [← h2 R, ← hR, h1, h2]
  refine ⟨h3, fun φ hφ => ?_⟩
  have h4 := congrArg det (h3.symm.trans hφ)
  rw [det_diagonal, rot, det_fin_two_of] at h4
  have h5 := Real.sin_sq_add_cos_sq φ
  simp [Fin.prod_univ_two] at h4
  nlinarith

/-! ### Restriction to a two-plane -/

section Plane

variable {n : Type*} [Fintype n]

/-- Definition B.1: the restriction of a positive definite matrix to the plane with orthonormal
basis `E`, normalized to determinant one. For the states `q`, `K` it is applied to `q^{1/2}` and
`K^{1/2}`. -/
noncomputable def planeBoost (E : Matrix n (Fin 2) ℝ) (A : Matrix n n ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (√(Eᵀ * A * E).det)⁻¹ • (Eᵀ * A * E)

/-- The restriction is positive definite with determinant one, so that `exists_boost` applies. -/
theorem planeBoost_spec {E : Matrix n (Fin 2) ℝ} (hE : Eᵀ * E = 1) {A : Matrix n n ℝ}
    (hA : A.PosDef) : (planeBoost E A).PosDef ∧ (planeBoost E A).det = 1 := by
  have h1 : (Eᵀ * A * E).PosDef := by
    have hinj : Function.Injective E.mulVec := by
      intro v w hvw
      have := congrArg (Eᵀ *ᵥ ·) hvw
      simpa [mulVec_mulVec, hE] using this
    have h := hA.conjTranspose_mul_mul_same hinj
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have h2 : 0 < (Eᵀ * A * E).det := h1.det_pos
  refine ⟨h1.smul (inv_pos.2 (Real.sqrt_pos.2 h2)), ?_⟩
  rw [planeBoost, det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt h2.le, inv_mul_cancel₀ h2.ne']

end Plane

/-! ### Proposition B.1 -/

/-- `N(θ₁) N(θ₂) = R(2(θ₁ - θ₂))`. -/
lemma axis_mul_axis (θ₁ θ₂ : ℝ) : axis θ₁ * axis θ₂ = rot (2 * (θ₁ - θ₂)) := by
  rw [mul_sub]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [axis, rot, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_sub, Real.sin_sub] <;> ring

/-- Proposition B.1, the rank-two law: for boosts `A`, `B` of rapidities `t`, `s` along the axes at
`θ₁`, `θ₂`, with `p = tanh t`, `q = tanh s` and `α = 2(θ₁ - θ₂)`,
`φ_pair = atan2(p q sin α, 1 + p q cos α)`. The sign of `α` is the orientation convention. -/
theorem thomasWigner (t s θ₁ θ₂ : ℝ) :
    compactAngle (boost t θ₁ * boost s θ₂) =
      Complex.arg ⟨1 + Real.tanh t * Real.tanh s * Real.cos (2 * (θ₁ - θ₂)),
        Real.tanh t * Real.tanh s * Real.sin (2 * (θ₁ - θ₂))⟩ := by
  have hc : 0 < 2 * (Real.cosh t * Real.cosh s) := by
    have := Real.cosh_pos t; have := Real.cosh_pos s; positivity
  have h1 : (⟨(boost t θ₁ * boost s θ₂) 0 0 + (boost t θ₁ * boost s θ₂) 1 1,
      (boost t θ₁ * boost s θ₂) 1 0 - (boost t θ₁ * boost s θ₂) 0 1⟩ : ℂ) =
      ((2 * (Real.cosh t * Real.cosh s) : ℝ) : ℂ) *
        ⟨1 + Real.tanh t * Real.tanh s * Real.cos (2 * (θ₁ - θ₂)),
          Real.tanh t * Real.tanh s * Real.sin (2 * (θ₁ - θ₂))⟩ := by
    have e1 : Real.sinh t = Real.tanh t * Real.cosh t := by
      rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos t).ne']
    have e2 : Real.sinh s = Real.tanh s * Real.cosh s := by
      rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos s).ne']
    rw [mul_sub, Real.cos_sub, Real.sin_sub, boost_entries, boost_entries, e1, e2]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · rw [Complex.im_ofReal_mul]
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [compactAngle, h1, Complex.arg_real_mul _ hc]

/-- `φ_pair` is the angle of the intrinsic polar rotation: for the states `q = A²`, `K = B²` with
boosts `A = q^{1/2}`, `B = K^{1/2}`, `Q(q, K) = R(φ_pair)`. -/
theorem polarQ_eq_rot (t s θ₁ θ₂ : ℝ) :
    polarQ (boost t θ₁ * boost t θ₁) (boost s θ₂ * boost s θ₂) =
      rot (compactAngle (boost t θ₁ * boost s θ₂)) := by
  have hA := boost_posDef t θ₁
  have hB := boost_posDef s θ₂
  have h1 : root (boost t θ₁ * boost t θ₁) = boost t θ₁ := root_eq hA.posSemidef rfl
  have h2 : root (boost s θ₂ * boost s θ₂) = boost s θ₂ := root_eq hB.posSemidef rfl
  have pd : ∀ {A : Matrix (Fin 2) (Fin 2) ℝ}, A.PosDef → (A * A).PosDef := by
    intro A hA
    have h := posDef_conj PosDef.one hA.isUnit
    rwa [Matrix.mul_one, transpose_of_posDef hA] at h
  have h3 := root_mul_polarQ (pd hA) (pd hB)
  rw [← root_mul_root_gram (pd hB).posSemidef, h1, h2] at h3
  refine (compactAngle_spec ?_).2 _ h3.symm
  rw [det_mul, det_boost, det_boost]; norm_num

lemma abs_mul_lt_one {a b : ℝ} (ha : |a| < 1) (hb : |b| ≤ 1) : |a * b| < 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans_lt ha

lemma abs_tanh_mul_lt_one (t s : ℝ) : |Real.tanh t * Real.tanh s| < 1 :=
  abs_mul_lt_one (Real.abs_tanh_lt_one t) (Real.abs_tanh_lt_one s).le

lemma tanh_ne_zero {t : ℝ} (ht : t ≠ 0) : Real.tanh t ≠ 0 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_ne_zero (fun h => ht (Real.sinh_eq_zero.1 h)) (Real.cosh_pos t).ne'

lemma tanh_nonneg' {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.2 ht) (Real.cosh_pos t).le

/-- Proposition B.1, the envelope: `|sin φ_pair| ≤ |tanh t tanh s|`, and if both rapidities are
nonzero, equality holds exactly when `cos α = -tanh t tanh s`. -/
theorem sin_compactAngle_le (t s θ₁ θ₂ : ℝ) :
    |Real.sin (compactAngle (boost t θ₁ * boost s θ₂))| ≤ |Real.tanh t * Real.tanh s| ∧
    (t ≠ 0 → s ≠ 0 → (|Real.sin (compactAngle (boost t θ₁ * boost s θ₂))| =
      |Real.tanh t * Real.tanh s| ↔
        Real.cos (2 * (θ₁ - θ₂)) = -(Real.tanh t * Real.tanh s))) := by
  rw [thomasWigner]
  set x := Real.tanh t * Real.tanh s with hx
  set α := 2 * (θ₁ - θ₂)
  have hx1 : |x| < 1 := abs_tanh_mul_lt_one t s
  have hcs := Real.sin_sq_add_cos_sq α
  set z : ℂ := ⟨1 + x * Real.cos α, x * Real.sin α⟩ with hz
  have hzz : ‖z‖ ^ 2 = 1 + 2 * x * Real.cos α + x ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    linear_combination x ^ 2 * hcs
  have hre : 0 < 1 + x * Real.cos α := by
    have h1 : |x * Real.cos α| < 1 := abs_mul_lt_one hx1 (Real.abs_cos_le_one α)
    linarith [neg_lt_of_abs_lt h1]
  have hzpos : 0 < ‖z‖ := by
    refine norm_pos_iff.2 fun h => hre.ne' ?_
    exact congrArg Complex.re h
  have hsin : ‖z‖ * Real.sin z.arg = x * Real.sin α := Complex.norm_mul_sin_arg z
  -- `‖z‖² (x² - sin² φ) = x² (cos α + x)²`
  have key : ‖z‖ ^ 2 * (x ^ 2 - Real.sin z.arg ^ 2) = x ^ 2 * (Real.cos α + x) ^ 2 := by
    have h1 : ‖z‖ ^ 2 * Real.sin z.arg ^ 2 = x ^ 2 * Real.sin α ^ 2 := by
      rw [← mul_pow, hsin, mul_pow]
    rw [mul_sub, h1, hzz]
    linear_combination (-x ^ 2) * hcs
  have hz2 : 0 < ‖z‖ ^ 2 := by positivity
  constructor
  · refine sq_le_sq.1 ?_
    have h1 : 0 ≤ ‖z‖ ^ 2 * (x ^ 2 - Real.sin z.arg ^ 2) := by rw [key]; positivity
    linarith [nonneg_of_mul_nonneg_right h1 hz2]
  · intro ht hs
    have hx0 : x ≠ 0 := mul_ne_zero (tanh_ne_zero ht) (tanh_ne_zero hs)
    rw [← sq_eq_sq_iff_abs_eq_abs]
    constructor
    · intro h
      rw [h, sub_self, mul_zero] at key
      have h2 := (mul_eq_zero.1 key.symm).resolve_left (pow_ne_zero 2 hx0)
      linarith [pow_eq_zero_iff two_ne_zero |>.1 h2]
    · intro h
      rw [h, neg_add_cancel, zero_pow two_ne_zero, mul_zero] at key
      linarith [(mul_eq_zero.1 key).resolve_left hz2.ne']

/-- The envelope for rapidities `t, s ≥ 0`, as printed: `|sin φ_pair| ≤ tanh t tanh s`. -/
theorem sin_compactAngle_le' {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (θ₁ θ₂ : ℝ) :
    |Real.sin (compactAngle (boost t θ₁ * boost s θ₂))| ≤ Real.tanh t * Real.tanh s := by
  have h := (sin_compactAngle_le t s θ₁ θ₂).1
  rwa [abs_of_nonneg (mul_nonneg (tanh_nonneg' ht) (tanh_nonneg' hs))] at h

/-- Proposition B.1: reversing the order of the boosts reverses the angle. -/
theorem compactAngle_reverse (t s θ₁ θ₂ : ℝ) :
    compactAngle (boost s θ₂ * boost t θ₁) = -compactAngle (boost t θ₁ * boost s θ₂) := by
  rw [thomasWigner, thomasWigner]
  set x := Real.tanh t * Real.tanh s
  have hx : Real.tanh s * Real.tanh t = x := mul_comm _ _
  have hα : 2 * (θ₂ - θ₁) = -(2 * (θ₁ - θ₂)) := by ring
  rw [hx, hα, Real.cos_neg, Real.sin_neg, mul_neg]
  set α := 2 * (θ₁ - θ₂)
  have hre : 0 < 1 + x * Real.cos α := by
    have h1 : |x * Real.cos α| < 1 :=
      abs_mul_lt_one (abs_tanh_mul_lt_one t s) (Real.abs_cos_le_one α)
    linarith [neg_lt_of_abs_lt h1]
  have h2 : (⟨1 + x * Real.cos α, -(x * Real.sin α)⟩ : ℂ) =
      (starRingEnd ℂ) ⟨1 + x * Real.cos α, x * Real.sin α⟩ := rfl
  rw [h2, Complex.arg_conj, ite_eq_right]
  intro h
  exact absurd (Complex.arg_eq_pi_iff.1 h).1 (not_lt.2 hre.le)

/-- Definition B.1 and Proposition B.1 together, for positive definite states `q`, `K` and any plane
with orthonormal basis `E`: the restrictions `A_E`, `B_E` are boosts with rapidities `t, s ≥ 0`, and
the compact angle of `A_E B_E` obeys the rank-two law and its envelope. -/
theorem thomasWigner_plane {n : Type*} [Fintype n] {E : Matrix n (Fin 2) ℝ} (hE : Eᵀ * E = 1)
    {q K : Matrix n n ℝ} (hq : q.PosDef) (hK : K.PosDef) :
    ∃ t s θ₁ θ₂ : ℝ, 0 ≤ t ∧ 0 ≤ s ∧ planeBoost E (root q) = boost t θ₁ ∧
      planeBoost E (root K) = boost s θ₂ ∧
      compactAngle (planeBoost E (root q) * planeBoost E (root K)) =
        Complex.arg ⟨1 + Real.tanh t * Real.tanh s * Real.cos (2 * (θ₁ - θ₂)),
          Real.tanh t * Real.tanh s * Real.sin (2 * (θ₁ - θ₂))⟩ ∧
      |Real.sin (compactAngle (planeBoost E (root q) * planeBoost E (root K)))| ≤
        Real.tanh t * Real.tanh s := by
  obtain ⟨h1, h2⟩ := planeBoost_spec hE (root_posDef hq)
  obtain ⟨h3, h4⟩ := planeBoost_spec hE (root_posDef hK)
  obtain ⟨t, θ₁, -, -, ht, hA, -⟩ := exists_boost h1 h2
  obtain ⟨s, θ₂, -, -, hs, hB, -⟩ := exists_boost h3 h4
  refine ⟨t, s, θ₁, θ₂, ht, hs, hA, hB, ?_, ?_⟩
  · rw [hA, hB, thomasWigner]
  · rw [hA, hB]; exact sin_compactAngle_le' ht hs θ₁ θ₂

end CommunicationTransport
