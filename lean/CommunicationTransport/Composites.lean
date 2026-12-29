/-
"Beyond the Communication Map", Remark 8.1: a pooled matrix of the composites that the
function-preserving gauges of the factors do not change.

For a head with factors `W_Q, W_K, W_O, W_V` let `M = W_O W_Vᵀ` and `N_R = W_Q R W_Kᵀ` for a
relative rotation `R` of the rotary planes. The gauge is `W_Q ↦ W_Q A`, `W_K ↦ W_K A^{-T}`,
`W_V ↦ W_V B`, `W_O ↦ W_O B^{-T}` with `B` invertible and `A` invertible and commuting with the
rotations.
-/
import CommunicationTransport.Grams
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace CommunicationTransport

open Matrix Finset MeasureTheory

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- The four factors of a head. -/
structure Head (n m : Type*) where
  /-- The query factor. -/
  WQ : Matrix n m ℝ
  /-- The key factor. -/
  WK : Matrix n m ℝ
  /-- The output factor. -/
  WO : Matrix n m ℝ
  /-- The value factor. -/
  WV : Matrix n m ℝ

/-- The composite `M = W_O W_Vᵀ`. -/
def Head.ov (H : Head n m) : Matrix n n ℝ := H.WO * H.WVᵀ

/-- The composite `N_R = W_Q R W_Kᵀ`. -/
def Head.qk (H : Head n m) (R : Matrix m m ℝ) : Matrix n n ℝ := H.WQ * R * H.WKᵀ

/-- The factor gauge `W_Q ↦ W_Q A`, `W_K ↦ W_K A^{-T}`, `W_V ↦ W_V B`, `W_O ↦ W_O B^{-T}`. -/
noncomputable def Head.gauge (H : Head n m) (A B : Matrix m m ℝ) : Head n m where
  WQ := H.WQ * A
  WK := H.WK * A⁻¹ᵀ
  WO := H.WO * B⁻¹ᵀ
  WV := H.WV * B

omit [Fintype n] in
/-- `W_O B^{-T} Bᵀ W_Vᵀ = M`. -/
theorem Head.ov_gauge (H : Head n m) (A : Matrix m m ℝ) {B : Matrix m m ℝ} (hB : IsUnit B) :
    (H.gauge A B).ov = H.ov := by
  have h1 : B⁻¹ᵀ * Bᵀ = 1 := by
    rw [← transpose_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det B).1 hB), transpose_one]
  change H.WO * B⁻¹ᵀ * (H.WV * B)ᵀ = H.WO * H.WVᵀ
  calc _ = H.WO * (B⁻¹ᵀ * Bᵀ) * H.WVᵀ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, Matrix.mul_one]

omit [Fintype n] in
/-- If `A` commutes with `R`, then `W_Q A R A⁻¹ W_Kᵀ = N_R`. -/
theorem Head.qk_gauge (H : Head n m) {A R : Matrix m m ℝ} (B : Matrix m m ℝ) (hA : IsUnit A)
    (hR : Commute A R) : (H.gauge A B).qk R = H.qk R := by
  have h1 : A * A⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).1 hA)
  change H.WQ * A * R * (H.WK * A⁻¹ᵀ)ᵀ = H.WQ * R * H.WKᵀ
  calc _ = H.WQ * (A * R) * A⁻¹ * H.WKᵀ := by
        rw [transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
    _ = H.WQ * R * (A * A⁻¹) * H.WKᵀ := by rw [hR.eq]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, Matrix.mul_one]

/-! ### The pooled matrix -/

/-- The average of a matrix-valued function, taken entry by entry. -/
noncomputable def average {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => ∫ ω, F ω i j ∂μ

/-- The pooled matrix of Remark 8.1: over the heads, the sum of the unit-trace versions of `M Mᵀ`,
`Mᵀ M`, and of the averages of `N_R N_Rᵀ` and `N_Rᵀ N_R` over a random rotation `R`. -/
noncomputable def pooledComposite {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (R : Ω → Matrix m m ℝ) (H : ι → Head n m) : Matrix n n ℝ :=
  ∑ h, (state ((H h).ov * (H h).ovᵀ) + state ((H h).ovᵀ * (H h).ov) +
    state (average μ fun ω => (H h).qk (R ω) * ((H h).qk (R ω))ᵀ) +
    state (average μ fun ω => ((H h).qk (R ω))ᵀ * (H h).qk (R ω)))

/-- Remark 8.1: every summand, and so the pooled matrix, is unchanged by a gauge in every head, with
`B` invertible and `A` invertible and commuting with every rotation. -/
theorem pooledComposite_gauge {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (R : Ω → Matrix m m ℝ) (H : ι → Head n m) {A B : ι → Matrix m m ℝ} (hA : ∀ h, IsUnit (A h))
    (hB : ∀ h, IsUnit (B h)) (hR : ∀ h ω, Commute (A h) (R ω)) :
    pooledComposite μ R (fun h => (H h).gauge (A h) (B h)) = pooledComposite μ R H := by
  rw [pooledComposite, pooledComposite]
  refine sum_congr rfl fun h _ => ?_
  simp only [(H h).ov_gauge (A h) (hB h), (H h).qk_gauge (B h) (hA h) (hR h _)]

/-! ### The rotary planes -/

/-- The rotation by `θ`. -/
noncomputable def rot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

variable {p c : Type*} [Fintype p] [DecidableEq p] [Fintype c] [DecidableEq c]

/-- The relative rotation of the head space: the rotation by `θ_i` on the `i`-th rotary plane, and
the identity on the coordinates that are not rotary. -/
noncomputable def rotary (θ : p → ℝ) : Matrix (Fin 2 × p ⊕ c) (Fin 2 × p ⊕ c) ℝ :=
  fromBlocks (blockDiagonal fun i => rot (θ i)) 0 0 1

/-- Independent uniform angles on the rotary planes. -/
noncomputable def uniformAngles : Measure (p → ℝ) :=
  Measure.pi fun _ => ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))

omit [DecidableEq p] in
/-- `uniformAngles` is a probability measure. -/
lemma isProbabilityMeasure_uniformAngles :
    IsProbabilityMeasure (uniformAngles : Measure (p → ℝ)) := by
  have h1 : IsProbabilityMeasure
      (ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    constructor
    rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  rw [uniformAngles]; infer_instance

/-- One scale on each rotary plane and any matrix on the other coordinates. -/
noncomputable def planeScale (a : p → ℝ) (C : Matrix c c ℝ) :
    Matrix (Fin 2 × p ⊕ c) (Fin 2 × p ⊕ c) ℝ :=
  fromBlocks (blockDiagonal fun i => a i • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 C

omit [DecidableEq c] in
/-- The gauges `A` used in the paper, with one scale per rotary plane, commute with every
rotation. -/
theorem commute_planeScale_rotary [DecidableEq c] (a : p → ℝ) (C : Matrix c c ℝ) (θ : p → ℝ) :
    Commute (planeScale a C) (rotary θ) := by
  rw [Commute, SemiconjBy, planeScale, rotary, fromBlocks_multiply, fromBlocks_multiply,
    ← blockDiagonal_mul, ← blockDiagonal_mul]
  simp

/-- A diagonal gauge commutes with every rotation only if it is constant on each rotary plane. -/
theorem diagonal_commute_rotary {d : Fin 2 × p ⊕ c → ℝ}
    (h : ∀ θ : p → ℝ, Commute (diagonal d) (rotary θ)) (i : p) :
    d (Sum.inl (0, i)) = d (Sum.inl (1, i)) := by
  have h1 := congrFun (congrFun (h fun _ => Real.pi / 2).eq (Sum.inl (0, i))) (Sum.inl (1, i))
  rw [diagonal_mul, mul_diagonal] at h1
  simpa [rotary, blockDiagonal_apply, rot] using h1

/-- Remark 8.1 for the rotary planes: with independent uniform rotations of the rotary planes, the
pooled matrix does not change under a gauge with invertible `A` that commutes with every rotation
and any invertible `B`. -/
theorem pooledComposite_rotary {ι : Type*} [Fintype ι] (H : ι → Head n (Fin 2 × p ⊕ c))
    {A B : ι → Matrix (Fin 2 × p ⊕ c) (Fin 2 × p ⊕ c) ℝ} (hA : ∀ h, IsUnit (A h))
    (hB : ∀ h, IsUnit (B h)) (hR : ∀ h θ, Commute (A h) (rotary θ)) :
    pooledComposite uniformAngles rotary (fun h => (H h).gauge (A h) (B h)) =
      pooledComposite uniformAngles rotary H :=
  pooledComposite_gauge _ _ _ hA hB hR

/-- The unit-trace Gram of a factor is not invariant. For `W_O = W_V = I` on `ℝ²` and the diagonal
gauge `B = diag(1, 2)` the composite `M` is the same, but the unit-trace version of `W_O W_Oᵀ`
changes. -/
theorem factor_gram_not_invariant :
    let H : Head (Fin 2) (Fin 2) := ⟨1, 1, 1, 1⟩
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    (H.gauge 1 B).ov = H.ov ∧
      state (writerGram (H.gauge 1 B).WO) ≠ state (writerGram H.WO) := by
  intro H B
  have hB : IsUnit B := by
    rw [isUnit_iff_isUnit_det, det_diagonal]; simp [Fin.prod_univ_two]
  refine ⟨H.ov_gauge 1 hB, fun h => ?_⟩
  have hBi : B⁻¹ = diagonal ![1, 1 / 2] := by
    refine inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; fin_cases i <;> simp
  have h1 : (H.gauge 1 B).WO = diagonal ![1, 1 / 2] := by
    change 1 * B⁻¹ᵀ = _
    rw [hBi, Matrix.one_mul, diagonal_transpose]
  have h2 := congrFun (congrFun h 0) 0
  rw [h1] at h2
  norm_num [H, state, writerGram, trace, Fin.sum_univ_two] at h2

end CommunicationTransport
