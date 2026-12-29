/-
"Reading the Residual", Proposition 5.1, first part: the exact law of the moving average
`S = ∑_t w_t A_t A_tᵀ / n` of independent standard Gaussian `m × n` matrices, through its moment
generating function (20).

The integral `∫ exp(xᵀ M x)` over a standard Gaussian vector is computed in an eigenbasis of `M`,
where it is a product of one-dimensional integrals. For finitely many weights the exponent
`tr(Θ S)` is such a form in all the entries together, with a block diagonal `M`. For infinitely many
weights, as in the stationary case, the partial sums are dominated by the sums for the positive part
of `Θ`, which increase.
-/
import ReadingTheResidual.Thompson
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.InfinitePi

namespace ReadingTheResidual

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped MatrixOrder ENNReal Matrix.Norms.L2Operator

/-! ### One-dimensional integral -/

lemma gaussian_exp_sq_eq {s : ℝ} (x : ℝ) :
    gaussianPDFReal 0 1 x • Real.exp (s * x ^ 2) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - s) * x ^ 2) := by
  rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← Real.exp_add]
  norm_num
  left; ring

/-- `∫ exp(s x²) dγ = (1 - 2s)^{-1/2}` for a standard Gaussian variable and `s < 1/2`. -/
lemma integral_exp_sq {s : ℝ} (hs : s < 1 / 2) :
    ∫ x, Real.exp (s * x ^ 2) ∂(gaussianReal 0 1) = (1 - 2 * s) ^ (-(1 / 2) : ℝ) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [gaussian_exp_sq_eq]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
    Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
  congr 1
  have h1 : (1 : ℝ) / 2 - s ≠ 0 := by linarith
  have h2 : (1 : ℝ) - 2 * s ≠ 0 := by linarith
  have := Real.pi_ne_zero
  field_simp

lemma integrable_exp_sq {s : ℝ} (hs : s < 1 / 2) :
    Integrable (fun x => Real.exp (s * x ^ 2)) (gaussianReal 0 1) := by
  by_contra h
  have h1 := integral_exp_sq hs
  rw [integral_undef h] at h1
  exact (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 - 2 * s) _).ne h1

/-! ### Gaussian integral of a quadratic form -/

section Quadratic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant in the functional calculus is the product over the eigenvalues. -/
lemma det_cfc {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    (cfc f M).det = ∏ i, f (hM.eigenvalues i) := by
  rw [hM.cfc_eq f]
  simp only [IsHermitian.cfc, Unitary.conjStarAlgAut_apply, det_mul, det_diagonal,
    Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
  rw [mul_right_comm, ← det_mul, Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2, det_one,
    one_mul]

lemma cfc_one_sub_smul {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (c : ℝ) :
    cfc (fun x : ℝ => 1 - c * x) M = 1 - c • M := by
  have hsa : IsSelfAdjoint M := hM
  rw [cfc_sub (fun _ => 1) (fun x => c * x) M, cfc_const_one ℝ M, cfc_const_mul_id c M]

lemma posDef_one_sub_iff {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (c : ℝ) :
    (1 - c • M).PosDef ↔ ∀ x ∈ spectrum ℝ M, 0 < 1 - c * x := by
  have hsa : IsSelfAdjoint M := hM
  rw [← isStrictlyPositive_iff_posDef, ← cfc_one_sub_smul hM,
    cfc_isStrictlyPositive_iff (fun x : ℝ => 1 - c * x) M (by fun_prop) hsa]

/-- The quadratic form in coordinates of the eigenbasis. -/
lemma quadratic_eigenbasis {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (y : ι → ℝ) :
    (∑ i, y i • hM.eigenvectorBasis i).ofLp ⬝ᵥ M *ᵥ (∑ i, y i • hM.eigenvectorBasis i).ofLp =
      ∑ i, hM.eigenvalues i * y i ^ 2 := by
  set b := hM.eigenvectorBasis with hb
  have h1 : M *ᵥ (∑ i, y i • b i).ofLp = (∑ i, (hM.eigenvalues i * y i) • b i).ofLp := by
    rw [WithLp.ofLp_sum, WithLp.ofLp_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [WithLp.ofLp_smul, WithLp.ofLp_smul, mulVec_smul, hM.mulVec_eigenvectorBasis, smul_smul,
      mul_comm]
  have h2 : ∀ u v : EuclideanSpace ℝ ι, u.ofLp ⬝ᵥ v.ofLp = inner ℝ u v := fun u v => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [h1, h2, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, b.orthonormal.inner_right_fintype]
  simp only [conj_trivial]
  ring

/-- The coordinates in an eigenbasis are again independent standard Gaussian variables. -/
lemma lintegral_eigenbasis {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (F : (ι → ℝ) → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ x, F x ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      ∫⁻ y, F (∑ i, y i • hM.eigenvectorBasis i).ofLp
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have hG : Measurable fun z : EuclideanSpace ℝ ι => F z.ofLp := by fun_prop
  have h1 := lintegral_map hG (μ := Measure.pi fun _ : ι => gaussianReal 0 1)
    (g := WithLp.toLp 2) (by fun_prop)
  have h2 := lintegral_map hG (μ := Measure.pi fun _ : ι => gaussianReal 0 1)
    (g := fun y : ι → ℝ => ∑ i, y i • hM.eigenvectorBasis i) (by fun_prop)
  rw [map_pi_eq_stdGaussian] at h1
  rw [← stdGaussian_eq_map_pi_orthonormalBasis hM.eigenvectorBasis, h1] at h2
  exact h2

/-- `∫ exp(xᵀ M x) = det(I - 2M)^{-1/2}` over a standard Gaussian vector, when `I - 2M` is positive
definite. -/
theorem lintegral_exp_quadratic {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (h : (1 - (2 : ℝ) • M).PosDef) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (x ⬝ᵥ M *ᵥ x)) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      ENNReal.ofReal ((1 - (2 : ℝ) • M).det ^ (-(1 / 2) : ℝ)) := by
  have hpos : ∀ i, 0 < 1 - 2 * hM.eigenvalues i := fun i =>
    (posDef_one_sub_iff hM 2).1 h _ (hM.eigenvalues_mem_spectrum_real i)
  have hs : ∀ i, hM.eigenvalues i < 1 / 2 := fun i => by linarith [hpos i]
  have hm : Measurable fun x : ι → ℝ => ENNReal.ofReal (Real.exp (x ⬝ᵥ M *ᵥ x)) := by
    have : Continuous fun x : ι → ℝ => x ⬝ᵥ M *ᵥ x := by fun_prop
    fun_prop
  rw [lintegral_eigenbasis hM _ hm]
  simp_rw [quadratic_eigenbasis hM, Real.exp_sum]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod fun i => integrable_exp_sq (hs i))
    (ae_of_all _ fun y => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le),
    integral_fintype_prod_eq_prod fun i x => Real.exp (hM.eigenvalues i * x ^ 2)]
  simp_rw [fun i => integral_exp_sq (hs i)]
  rw [Real.finsetProd_rpow _ _ fun i _ => (hpos i).le, ← cfc_one_sub_smul hM, det_cfc hM]

end Quadratic

/-! ### The Gaussian matrices and their moving average -/

section Average

variable {T m n Ω : Type*} [Fintype m] [Fintype n] [MeasurableSpace Ω] {P : Measure Ω}

/-- The matrices `A_t` are independent and standard Gaussian: all their entries together are
independent `N(0, 1)` variables. -/
structure IsStdGaussian (P : Measure Ω) (A : T → Ω → Matrix m n ℝ) : Prop where
  indep : iIndepFun (fun (x : T × m × n) ω => A x.1 ω x.2.1 x.2.2) P
  law : ∀ t i j, HasLaw (fun ω => A t ω i j) (gaussianReal 0 1) P

/-- The moving average `S = ∑_t w_t A_t A_tᵀ / n`, a finite or infinite sum. -/
noncomputable def movingAverage (w : T → ℝ) (A : T → Ω → Matrix m n ℝ) (ω : Ω) : Matrix m m ℝ :=
  ∑' t, (w t / Fintype.card n) • (A t ω * (A t ω)ᵀ)

/-- `tr(Θ A Aᵀ)` is the sum of the values of the form `Θ` at the columns of `A`. -/
lemma trace_mul_self_transpose (Θ : Matrix m m ℝ) (B : Matrix m n ℝ) :
    (Θ * (B * Bᵀ)).trace = ∑ j, (fun i => B i j) ⬝ᵥ Θ *ᵥ fun i => B i j := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, dotProduct, mulVec,
    Finset.mul_sum]
  rw [Finset.sum_comm (γ := n)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

lemma blockDiagonal_quadratic {κ : Type*} [Fintype κ] [DecidableEq κ] (N : κ → Matrix m m ℝ)
    (x : m × κ → ℝ) :
    x ⬝ᵥ blockDiagonal N *ᵥ x = ∑ k, (fun i => x (i, k)) ⬝ᵥ N k *ᵥ fun i => x (i, k) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_comm

omit [Fintype m] in
lemma posDef_blockDiagonal {κ : Type*} [Finite m] [Finite κ] [DecidableEq κ]
    {N : κ → Matrix m m ℝ} (hN : ∀ k, (N k).PosDef) : (blockDiagonal N).PosDef := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite κ
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [IsHermitian, blockDiagonal_conjTranspose]
    congr 1
    ext1 k
    exact (hN k).isHermitian
  · rw [star_trivial, blockDiagonal_quadratic]
    obtain ⟨⟨i, k⟩, hik⟩ := Function.ne_iff.1 hx
    refine Finset.sum_pos' (fun k _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
    · simpa using (hN k).posSemidef.dotProduct_mulVec_nonneg fun i => x (i, k)
    · have h : (fun i => x (i, k)) ≠ 0 := Function.ne_iff.2 ⟨i, hik⟩
      simpa using (hN k).dotProduct_mulVec_pos h

variable {A : T → Ω → Matrix m n ℝ} {Θ : Matrix m m ℝ}

omit [Fintype m] [Fintype n] in
/-- The joint law of finitely many different entries of the matrices `A_t`. -/
lemma IsStdGaussian.map_comp (hA : IsStdGaussian P A) [IsProbabilityMeasure P] {κ : Type*}
    [Fintype κ] {g : κ → T × m × n} (hg : Function.Injective g) :
    P.map (fun ω (x : κ) => A (g x).1 ω (g x).2.1 (g x).2.2) =
      Measure.pi fun _ => gaussianReal 0 1 := by
  have h := (hA.indep.precomp hg).map_fun_eq_pi_map fun x => (hA.law _ _ _).aemeasurable
  rw [h]
  congr 1
  ext1 x
  exact (hA.law _ _ _).map_eq

/-- The joint law of the entries of finitely many `A_t`. -/
lemma IsStdGaussian.map_pi (hA : IsStdGaussian P A) [IsProbabilityMeasure P] (F : Finset T) :
    P.map (fun ω (x : m × (F × n)) => A x.2.1 ω x.1 x.2.2) =
      Measure.pi fun _ => gaussianReal 0 1 := by
  have hg : Function.Injective fun x : m × (F × n) => ((x.2.1 : T), x.1, x.2.2) := by
    rintro ⟨i, t, j⟩ ⟨i', t', j'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [h2, h3, Subtype.ext h1]
  exact hA.map_comp hg

/-- Equation (20) for a finite set of terms, with no condition on the weights except that every
factor `I - (2 w_t/n) Θ` is positive definite. -/
theorem lintegral_exp_finset [DecidableEq m] (hA : IsStdGaussian P A) [IsProbabilityMeasure P]
    (hΘ : Θ.IsHermitian) (c : T → ℝ) (F : Finset T) (h : ∀ t ∈ F, (1 - (2 * c t) • Θ).PosDef) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ t ∈ F, c t * (Θ * (A t ω * (A t ω)ᵀ)).trace)) ∂P =
      ENNReal.ofReal (∏ t ∈ F, (1 - (2 * c t) • Θ).det ^ (-(Fintype.card n : ℝ) / 2)) := by
  classical
  set N : F × n → Matrix m m ℝ := fun k => c k.1 • Θ with hN
  have hM : (blockDiagonal N).IsHermitian := by
    rw [IsHermitian, blockDiagonal_conjTranspose]
    congr 1
    ext1 k
    rw [hN]
    exact (hΘ.smul (IsSelfAdjoint.all _)).eq
  have h1 : 1 - (2 : ℝ) • blockDiagonal N = blockDiagonal fun k : F × n =>
      1 - (2 * c k.1) • Θ := by
    rw [← blockDiagonal_smul, ← blockDiagonal_one, ← blockDiagonal_sub]
    congr 1
    ext1 k
    simp only [hN, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_smul]
  have h2 : (1 - (2 : ℝ) • blockDiagonal N).PosDef := by
    rw [h1]; exact posDef_blockDiagonal fun k => h _ k.1.2
  have hm : Measurable fun x : m × (F × n) → ℝ =>
      ENNReal.ofReal (Real.exp (x ⬝ᵥ blockDiagonal N *ᵥ x)) := by
    have : Continuous fun x : m × (F × n) → ℝ => x ⬝ᵥ blockDiagonal N *ᵥ x := by fun_prop
    fun_prop
  have hX : AEMeasurable (fun ω (x : m × (F × n)) => A x.2.1 ω x.1 x.2.2) P :=
    AEMeasurable.of_eval fun x => (hA.law _ _ _).aemeasurable
  have h3 := lintegral_exp_quadratic hM h2
  rw [← hA.map_pi F, lintegral_map' hm.aemeasurable hX, h1, det_blockDiagonal,
    Fintype.prod_prod_type] at h3
  convert h3 using 4 with ω
  · congr 1
    rw [blockDiagonal_quadratic, Fintype.sum_prod_type, ← Finset.sum_coe_sort F]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [trace_mul_self_transpose, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hN, smul_mulVec, dotProduct_smul, smul_eq_mul]
  · have hd : ∀ t ∈ F, 0 ≤ (1 - (2 * c t) • Θ).det := fun t ht => (h t ht).det_pos.le
    rw [← Finset.prod_coe_sort F, ← Real.finsetProd_rpow _ _ fun t _ => ?_]
    · refine Finset.prod_congr rfl fun t _ => ?_
      dsimp only
      rw [Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast,
        ← Real.rpow_mul (hd t t.2)]
      congr 1; ring
    · exact Finset.prod_nonneg fun j _ => hd t t.2

/-! ### Infinitely many terms -/

/-- `log det(I - 2 c_t Θ)` is summable when the `c_t` are. -/
lemma summable_log_det [DecidableEq m] (hΘ : Θ.IsHermitian) {c : T → ℝ} (hc : Summable c)
    (h : ∀ t, (1 - (2 * c t) • Θ).PosDef) :
    Summable fun t => Real.log (1 - (2 * c t) • Θ).det := by
  have h1 : ∀ t, Real.log (1 - (2 * c t) • Θ).det =
      ∑ i, Real.log (1 + -(2 * c t * hΘ.eigenvalues i)) := by
    intro t
    rw [← cfc_one_sub_smul hΘ, det_cfc hΘ, Real.log_prod]
    · simp only [← sub_eq_add_neg]
    · exact fun i _ => ((posDef_one_sub_iff hΘ _).1 (h t) _
        (hΘ.eigenvalues_mem_spectrum_real i)).ne'
  simp_rw [h1]
  refine summable_sum fun i _ => Real.summable_log_one_add_of_summable ?_
  exact ((hc.mul_left 2).mul_right _).neg

/-- The infinite product in (20) converges, to `exp(-(n/2) ∑_t log det(I - 2 c_t Θ))`. -/
lemma hasProd_det [DecidableEq m] (hΘ : Θ.IsHermitian) {c : T → ℝ} (hc : Summable c)
    (h : ∀ t, (1 - (2 * c t) • Θ).PosDef) (r : ℝ) :
    HasProd (fun t => (1 - (2 * c t) • Θ).det ^ r)
      (Real.exp (∑' t, r * Real.log (1 - (2 * c t) • Θ).det)) := by
  have h1 := ((summable_log_det hΘ hc h).mul_left r).hasSum.rexp
  refine h1.congr_fun fun t => ?_
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos (h t).det_pos, mul_comm]

lemma lintegral_sq_gaussian : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(gaussianReal 0 1) = 1 := by
  have h1 : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by simp)
  have h2 := variance_eq_integral (μ := gaussianReal 0 1) (X := id) aemeasurable_id
  rw [variance_id_gaussianReal] at h2
  simp only [id_eq, integral_id_gaussianReal, sub_zero] at h2
  have h3 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := h1.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal h3 (ae_of_all _ fun x => sq_nonneg _), ← h2]
  simp

lemma trace_eq_sum_sq (B : Matrix m n ℝ) : (B * Bᵀ).trace = ∑ i, ∑ j, B i j ^ 2 := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]

/-- Almost surely `∑_t c_t tr(A_t A_tᵀ)` converges, because its expectation `m n ∑_t c_t` is
finite. -/
lemma ae_summable_trace [Countable T] (hA : IsStdGaussian P A) {c : T → ℝ} (h0 : ∀ t, 0 ≤ c t)
    (hc : Summable c) : ∀ᵐ ω ∂P, Summable fun t => c t * (A t ω * (A t ω)ᵀ).trace := by
  have hm : ∀ t i j, AEMeasurable (fun ω => A t ω i j) P := fun t i j => (hA.law t i j).aemeasurable
  have h1 : ∀ t i j, ∫⁻ ω, ENNReal.ofReal (A t ω i j ^ 2) ∂P = 1 := by
    intro t i j
    rw [← lintegral_sq_gaussian, ← (hA.law t i j).map_eq,
      lintegral_map' (by fun_prop) (hm t i j)]
  have hs : ∀ t ω, 0 ≤ c t * (A t ω * (A t ω)ᵀ).trace := fun t ω => by
    rw [trace_eq_sum_sq]
    exact mul_nonneg (h0 t) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h2 : ∀ t, ∫⁻ ω, ENNReal.ofReal (c t * (A t ω * (A t ω)ᵀ).trace) ∂P =
      ENNReal.ofReal (c t) * (Fintype.card m * Fintype.card n) := by
    intro t
    simp_rw [trace_eq_sum_sq, ENNReal.ofReal_mul (h0 t)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have h3 : ∀ ω, ENNReal.ofReal (∑ i, ∑ j, A t ω i j ^ 2) =
        ∑ i, ∑ j, ENNReal.ofReal (A t ω i j ^ 2) := by
      intro ω
      refine (ENNReal.ofReal_sum_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => sq_nonneg _).trans ?_
      exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _
    have hm2 : ∀ i j, AEMeasurable (fun ω => ENNReal.ofReal (A t ω i j ^ 2)) P := fun i j =>
      ((hm t i j).pow_const 2).ennreal_ofReal
    simp_rw [h3]
    rw [lintegral_finsetSum' _ fun i _ => Finset.aemeasurable_fun_sum _ fun j _ => hm2 i j]
    refine (Finset.sum_congr rfl fun i _ =>
      (lintegral_finsetSum' _ fun j _ => hm2 i j).trans (Finset.sum_congr rfl fun j _ =>
        h1 t i j)).trans ?_
    simp
  have h3 : ∫⁻ ω, ∑' t, ENNReal.ofReal (c t * (A t ω * (A t ω)ᵀ).trace) ∂P ≠ ∞ := by
    rw [lintegral_tsum fun t => by simp_rw [trace_eq_sum_sq]; fun_prop]
    simp_rw [h2]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hc.tsum_ofReal_ne_top (by finiteness)
  have h4 := ae_lt_top' (AEMeasurable.tsum fun t => by
    simp_rw [trace_eq_sum_sq]; fun_prop) h3
  filter_upwards [h4] with ω hω
  have h5 := ENNReal.summable_toReal hω.ne
  simpa only [ENNReal.toReal_ofReal (hs _ ω)] using h5

omit [Fintype m] in
/-- The positive part of a symmetric matrix, `x ↦ max(x, 0)` on the eigenvalues. -/
lemma exists_posPart [Finite m] [DecidableEq m] (hΘ : Θ.IsHermitian) : ∃ Θ' : Matrix m m ℝ,
    Θ'.PosSemidef ∧ Θ ≤ Θ' ∧ ∀ c : ℝ, 0 ≤ c → (1 - c • Θ).PosDef → (1 - c • Θ').PosDef := by
  have := Fintype.ofFinite m
  have hsa : IsSelfAdjoint Θ := hΘ
  have h0 : 0 ≤ cfc (fun x : ℝ => max x 0) Θ := cfc_nonneg fun x _ => le_max_right _ _
  refine ⟨cfc (fun x : ℝ => max x 0) Θ, nonneg_iff_posSemidef.1 h0, ?_, fun c hc h => ?_⟩
  · conv_lhs => rw [← cfc_id' ℝ Θ]
    exact cfc_mono fun x _ => le_max_left _ _
  · rw [posDef_one_sub_iff (nonneg_iff_posSemidef.1 h0).isHermitian,
      cfc_map_spectrum (fun x : ℝ => max x 0) Θ]
    rintro _ ⟨x, hx, rfl⟩
    have h1 := (posDef_one_sub_iff hΘ c).1 h x hx
    rcases max_cases x 0 with ⟨h2, _⟩ | ⟨h2, _⟩ <;> simp only [h2]
    · exact h1
    · simp

lemma trace_mono {Θ' : Matrix m m ℝ} (h : Θ ≤ Θ') (B : Matrix m n ℝ) :
    (Θ * (B * Bᵀ)).trace ≤ (Θ' * (B * Bᵀ)).trace := by
  rw [trace_mul_self_transpose, trace_mul_self_transpose]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := (le_iff.1 h).dotProduct_mulVec_nonneg fun i => B i j
  rw [star_trivial, sub_mulVec, dotProduct_sub] at h1
  linarith

/-- The matrix series `∑_t c_t A_t A_tᵀ` converges when the series of the traces does. -/
lemma summable_smul_mul_transpose {c : T → ℝ} (h0 : ∀ t, 0 ≤ c t) (B : T → Matrix m n ℝ)
    (h : Summable fun t => c t * (B t * (B t)ᵀ).trace) :
    Summable fun t => c t • (B t * (B t)ᵀ) := by
  refine Pi.summable.2 fun i => Pi.summable.2 fun k => ?_
  refine Summable.of_norm_bounded h fun t => ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg (h0 t)]
  refine mul_le_mul_of_nonneg_left ?_ (h0 t)
  have h1 : ∀ i, ∑ j, B t i j ^ 2 ≤ (B t * (B t)ᵀ).trace := fun i => by
    rw [trace_eq_sum_sq]
    exact Finset.single_le_sum (f := fun i => ∑ j, B t i j ^ 2)
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : ‖(B t * (B t)ᵀ) i k‖ ≤ ∑ j, (B t i j ^ 2 + B t k j ^ 2) / 2 := by
    rw [Matrix.mul_apply]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [transpose_apply, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (B t i j - B t k j), sq_nonneg (B t i j + B t k j)]
  rw [← Finset.sum_div, Finset.sum_add_distrib] at h2
  linarith [h1 i, h1 k]

/-- Almost surely `tr(N ∑_t c_t A_t A_tᵀ)` is the sum of the series of the traces. -/
lemma ae_hasSum_trace [Countable T] (hA : IsStdGaussian P A) {c : T → ℝ} (h0 : ∀ t, 0 ≤ c t)
    (hc : Summable c) (N : Matrix m m ℝ) : ∀ᵐ ω ∂P, HasSum
      (fun t => c t * (N * (A t ω * (A t ω)ᵀ)).trace)
      (N * ∑' t, c t • (A t ω * (A t ω)ᵀ)).trace := by
  filter_upwards [ae_summable_trace hA h0 hc] with ω hω
  have h1 := (summable_smul_mul_transpose h0 (fun t => A t ω) hω).hasSum
  have h2 : Continuous fun X : Matrix m m ℝ => (N * X).trace := by fun_prop
  have h3 := h1.map (AddMonoidHom.mk' (fun X : Matrix m m ℝ => (N * X).trace)
    fun X Y => by rw [mul_add, trace_add]) h2
  refine h3.congr_fun fun t => ?_
  simp [Matrix.trace_smul]

/-- Equation (20) for finitely or infinitely many terms, as an identity of integrals in `[0, ∞]`,
with coefficients `c_t` in place of `w_t / n`. -/
theorem lintegral_exp_tsum [DecidableEq m] [Countable T] (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (hΘ : Θ.IsHermitian) {c : T → ℝ} (h0 : ∀ t, 0 ≤ c t)
    (hc : Summable c) (h : ∀ t, (1 - (2 * c t) • Θ).PosDef) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (Θ * ∑' t, c t • (A t ω * (A t ω)ᵀ)).trace) ∂P =
      ENNReal.ofReal (∏' t, (1 - (2 * c t) • Θ).det ^ (-(Fintype.card n : ℝ) / 2)) := by
  obtain ⟨Θ', hP, hle, hpos⟩ := exists_posPart hΘ
  have h' : ∀ t, (1 - (2 * c t) • Θ').PosDef := fun t => hpos _ (by have := h0 t; positivity) (h t)
  have hm : ∀ t i j, AEMeasurable (fun ω => A t ω i j) P := fun t i j => (hA.law t i j).aemeasurable
  -- measurability of the partial sums
  have hmF : ∀ (N : Matrix m m ℝ) (F : Finset T), AEMeasurable (fun ω =>
      ENNReal.ofReal (Real.exp (∑ t ∈ F, c t * (N * (A t ω * (A t ω)ᵀ)).trace))) P := by
    intro N F
    refine (Real.measurable_exp.comp_aemeasurable ?_).ennreal_ofReal
    refine Finset.aemeasurable_fun_sum _ fun t _ => AEMeasurable.const_mul ?_ _
    simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply]
    exact Finset.aemeasurable_fun_sum _ fun i _ => Finset.aemeasurable_fun_sum _ fun k _ =>
      (Finset.aemeasurable_fun_sum _ fun j _ => (hm t k j).mul (hm t i j)).const_mul _
  -- almost sure convergence of the exponents
  have hlim := fun N : Matrix m m ℝ => ae_hasSum_trace hA h0 hc N
  -- the dominating function
  have hB : ∫⁻ ω, ENNReal.ofReal (Real.exp (Θ' * ∑' t, c t • (A t ω * (A t ω)ᵀ)).trace) ∂P ≠ ∞ := by
    have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (Θ' * ∑' t, c t • (A t ω * (A t ω)ᵀ)).trace) ∂P =
        ∫⁻ ω, liminf (fun F : Finset T => ENNReal.ofReal
          (Real.exp (∑ t ∈ F, c t * (Θ' * (A t ω * (A t ω)ᵀ)).trace))) atTop ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hlim Θ'] with ω hω
      exact (((ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp
        hω).liminf_eq.symm
    rw [h1]
    refine ne_top_of_le_ne_top ?_ (lintegral_liminf_le' fun F => hmF Θ' F)
    simp_rw [fun F => lintegral_exp_finset hA hP.isHermitian c F fun t _ => h' t]
    have h2 := (hasProd_det hP.isHermitian hc h' (-(Fintype.card n : ℝ) / 2))
    have h3 : Tendsto (fun F : Finset T => ENNReal.ofReal
        (∏ t ∈ F, (1 - (2 * c t) • Θ').det ^ (-(Fintype.card n : ℝ) / 2))) atTop (𝓝 _) :=
      (ENNReal.continuous_ofReal.tendsto _).comp h2
    rw [h3.liminf_eq]
    exact ENNReal.ofReal_ne_top
  -- dominated convergence
  have hD : Tendsto (fun F : Finset T => ∫⁻ ω, ENNReal.ofReal
      (Real.exp (∑ t ∈ F, c t * (Θ * (A t ω * (A t ω)ᵀ)).trace)) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (Real.exp (Θ * ∑' t, c t • (A t ω * (A t ω)ᵀ)).trace) ∂P)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' _
      (Eventually.of_forall fun F => hmF Θ F) (Eventually.of_forall fun F => ?_) hB ?_
    · filter_upwards [hlim Θ'] with ω hω
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      refine (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (trace_mono hle (A t ω))
        (h0 t)).trans (sum_le_hasSum F (fun t _ => mul_nonneg (h0 t) ?_) hω)
      have h3 := trace_mono (nonneg_iff_posSemidef.2 hP) (A t ω)
      rwa [zero_mul, trace_zero] at h3
    · filter_upwards [hlim Θ] with ω hω
      exact ((ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp hω
  have hE := hasProd_det hΘ hc h (-(Fintype.card n : ℝ) / 2)
  refine tendsto_nhds_unique hD ?_
  simp_rw [fun F => lintegral_exp_finset hA hΘ c F fun t _ => h t]
  rw [hE.tprod_eq]
  exact (ENNReal.continuous_ofReal.tendsto _).comp hE

omit [Fintype m] in
/-- Almost surely the series that defines the moving average converges. -/
theorem ae_summable_movingAverage [Finite m] [Countable T] (hA : IsStdGaussian P A) {w : T → ℝ}
    (h0 : ∀ t, 0 ≤ w t) (hw : Summable w) :
    ∀ᵐ ω ∂P, Summable fun t => (w t / Fintype.card n) • (A t ω * (A t ω)ᵀ) := by
  have := Fintype.ofFinite m
  have h0' : ∀ t, 0 ≤ w t / Fintype.card n := fun t => div_nonneg (h0 t) (Nat.cast_nonneg _)
  filter_upwards [ae_summable_trace hA h0' (hw.div_const _)] with ω hω
  exact summable_smul_mul_transpose h0' (fun t => A t ω) hω

/-- Proposition 5.1, equation (20), on its exact domain: if the weights are nonnegative and
summable and every factor `I - (2 w_t/n) Θ` is positive definite, then
`E exp(tr(Θ S)) = ∏_t det(I - (2 w_t/n) Θ)^{-n/2}`. The index set is finite or countable. -/
theorem mgf_movingAverage [DecidableEq m] [Countable T] (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (hΘ : Θ.IsSymm) {w : T → ℝ} (h0 : ∀ t, 0 ≤ w t) (hw : Summable w)
    (h : ∀ t, (1 - (2 * w t / Fintype.card n) • Θ).PosDef) :
    Integrable (fun ω => Real.exp (Θ * movingAverage w A ω).trace) P ∧
      ∫ ω, Real.exp (Θ * movingAverage w A ω).trace ∂P =
        ∏' t, (1 - (2 * w t / Fintype.card n) • Θ).det ^ (-(Fintype.card n : ℝ) / 2) := by
  have hΘ' : Θ.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  have h0' : ∀ t, 0 ≤ w t / Fintype.card n := fun t => div_nonneg (h0 t) (Nat.cast_nonneg _)
  simp only [mul_div_assoc] at h ⊢
  have h1 := lintegral_exp_tsum hA hΘ' h0' (hw.div_const _) h
  have h2 : 0 ≤ ∏' t, (1 - (2 * (w t / Fintype.card n)) • Θ).det ^ (-(Fintype.card n : ℝ) / 2) := by
    rw [(hasProd_det hΘ' (hw.div_const _) h _).tprod_eq]
    exact (Real.exp_pos _).le
  have hm : AEStronglyMeasurable (fun ω => Real.exp (Θ * movingAverage w A ω).trace) P := by
    have h4 : ∀ᵐ ω ∂P, Tendsto (fun F : Finset T =>
        (Θ * ∑ t ∈ F, (w t / Fintype.card n) • (A t ω * (A t ω)ᵀ)).trace) atTop
        (𝓝 (Θ * movingAverage w A ω).trace) := by
      filter_upwards [ae_summable_movingAverage hA h0 hw] with ω hω
      have h2 : Continuous fun X : Matrix m m ℝ => (Θ * X).trace := by fun_prop
      exact (h2.tendsto _).comp hω.hasSum
    refine Real.continuous_exp.comp_aestronglyMeasurable
      (aestronglyMeasurable_of_tendsto_ae _ (fun F => AEMeasurable.aestronglyMeasurable ?_) h4)
    have hm : ∀ t i j, AEMeasurable (fun ω => A t ω i j) P := fun t i j =>
      (hA.law t i j).aemeasurable
    simp only [trace, diag_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
      transpose_apply, smul_eq_mul]
    exact Finset.aemeasurable_fun_sum _ fun i _ => Finset.aemeasurable_fun_sum _ fun k _ =>
      (Finset.aemeasurable_fun_sum _ fun t _ => (Finset.aemeasurable_fun_sum _ fun j _ =>
        (hm t k j).mul (hm t i j)).const_mul _).const_mul _
  have h3 : ∀ᵐ ω ∂P, 0 ≤ Real.exp (Θ * movingAverage w A ω).trace :=
    ae_of_all _ fun ω => (Real.exp_pos _).le
  constructor
  · refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal h3]
    exact lt_of_eq_of_lt h1 ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae h3 hm]
    exact (congrArg ENNReal.toReal h1).trans (ENNReal.toReal_ofReal h2)

/-- Equation (20) for finitely many weights. -/
theorem mgf_movingAverage_fintype [DecidableEq m] [Fintype T] (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (hΘ : Θ.IsSymm) {w : T → ℝ} (h0 : ∀ t, 0 ≤ w t)
    (h : ∀ t, (1 - (2 * w t / Fintype.card n) • Θ).PosDef) :
    ∫ ω, Real.exp (Θ * ∑ t, (w t / Fintype.card n) • (A t ω * (A t ω)ᵀ)).trace ∂P =
      ∏ t, (1 - (2 * w t / Fintype.card n) • Θ).det ^ (-(Fintype.card n : ℝ) / 2) := by
  have h1 := (mgf_movingAverage hA hΘ h0 (hasSum_fintype w).summable h).2
  simpa only [movingAverage, tsum_fintype, tprod_fintype] using h1

/-- "For symmetric `Θ` near zero": if the weights add up to `1`, the factors in (20) are positive
definite as soon as `‖Θ‖_op < n/2`. -/
lemma posDef_factor [DecidableEq m] (hΘ : Θ.IsSymm) {w : T → ℝ} (h0 : ∀ t, 0 ≤ w t)
    (hw : HasSum w 1) (h : ‖Θ‖ < Fintype.card n / 2) (t : T) :
    (1 - (2 * w t / Fintype.card n) • Θ).PosDef := by
  have hΘ' : Θ.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  rw [posDef_one_sub_iff hΘ']
  intro x hx
  have h1 : |x| ≤ ‖Θ‖ := by
    have hsa : IsSelfAdjoint Θ := hΘ'
    simpa [cfc_id' ℝ Θ] using norm_apply_le_norm_cfc (fun x : ℝ => x) Θ hx
  have hn : (0 : ℝ) < Fintype.card n := by linarith [norm_nonneg Θ]
  have h2 : w t ≤ 1 := le_hasSum hw t fun s _ => h0 s
  have h3 : 2 * w t / Fintype.card n * x ≤ 2 * 1 / Fintype.card n * ‖Θ‖ := by
    calc 2 * w t / Fintype.card n * x ≤ 2 * w t / Fintype.card n * ‖Θ‖ :=
          mul_le_mul_of_nonneg_left ((le_abs_self x).trans h1)
            (div_nonneg (mul_nonneg two_pos.le (h0 t)) hn.le)
      _ ≤ _ := by gcongr
  have h4 : 2 * 1 / Fintype.card n * ‖Θ‖ < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hn]; linarith
  linarith

/-- Proposition 5.1, equation (20), as printed: weights `w_t ≥ 0` with `∑_t w_t = 1` and a
symmetric `Θ` near zero, here with `‖Θ‖_op < n/2`. The expectation exists and the product
converges. -/
theorem mgf_movingAverage_near_zero [DecidableEq m] [Countable T] (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (hΘ : Θ.IsSymm) {w : T → ℝ} (h0 : ∀ t, 0 ≤ w t) (hw : HasSum w 1)
    (h : ‖Θ‖ < Fintype.card n / 2) :
    Integrable (fun ω => Real.exp (Θ * movingAverage w A ω).trace) P ∧
      (Multipliable fun t =>
        (1 - (2 * w t / Fintype.card n) • Θ).det ^ (-(Fintype.card n : ℝ) / 2)) ∧
      ∫ ω, Real.exp (Θ * movingAverage w A ω).trace ∂P =
        ∏' t, (1 - (2 * w t / Fintype.card n) • Θ).det ^ (-(Fintype.card n : ℝ) / 2) := by
  have hΘ' : Θ.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  have hpos := posDef_factor hΘ h0 hw h
  obtain ⟨h1, h2⟩ := mgf_movingAverage hA hΘ h0 hw.summable hpos
  refine ⟨h1, ?_, h2⟩
  simp only [mul_div_assoc] at hpos ⊢
  exact (hasProd_det hΘ' (hw.summable.div_const _) hpos _).multipliable

/-- "A product of integer-degree Wishart factors": the factor of index `t` in (20) is the transform
of the single term `(w_t/n) A_t A_tᵀ`, a scaled Wishart matrix of degree `n`. -/
theorem mgf_term [DecidableEq m] [Countable T] (hA : IsStdGaussian P A) [IsProbabilityMeasure P]
    (hΘ : Θ.IsSymm) {w : T → ℝ} (h0 : ∀ t, 0 ≤ w t) (t : T)
    (h : (1 - (2 * w t / Fintype.card n) • Θ).PosDef) :
    Integrable (fun ω =>
        Real.exp (Θ * ((w t / Fintype.card n) • (A t ω * (A t ω)ᵀ))).trace) P ∧
      ∫ ω, Real.exp (Θ * ((w t / Fintype.card n) • (A t ω * (A t ω)ᵀ))).trace ∂P =
        (1 - (2 * w t / Fintype.card n) • Θ).det ^ (-(Fintype.card n : ℝ) / 2) := by
  classical
  have hs : ∀ s, s ≠ t → Pi.single (M := fun _ => ℝ) t (w t) s = 0 := fun s hs =>
    Pi.single_eq_of_ne hs _
  have h1 : ∀ ω, movingAverage (Pi.single t (w t)) A ω =
      (w t / Fintype.card n) • (A t ω * (A t ω)ᵀ) := fun ω => by
    rw [movingAverage, tsum_eq_single t fun s h2 => by rw [hs s h2, zero_div, zero_smul],
      Pi.single_eq_same]
  have h2 := mgf_movingAverage hA hΘ (w := Pi.single t (w t))
    (fun s => by
      rcases eq_or_ne s t with rfl | h2
      · rw [Pi.single_eq_same]; exact h0 s
      · rw [hs s h2])
    (summable_of_ne_finset_zero (s := {t}) fun s h2 => hs s (by simpa using h2))
    (fun s => by
      rcases eq_or_ne s t with rfl | h2
      · rwa [Pi.single_eq_same]
      · rw [hs s h2, mul_zero, zero_div, zero_smul, sub_zero]; exact PosDef.one)
  simp only [h1] at h2
  refine ⟨h2.1, h2.2.trans ?_⟩
  rw [tprod_eq_mulSingle t fun s h3 => by
    rw [hs s h3, mul_zero, zero_div, zero_smul, sub_zero, det_one, Real.one_rpow],
    Pi.single_eq_same]

/-! ### The stationary weights -/

/-- The stationary weights `w_t = (1 - β) β^t`. -/
def stationaryWeight (β : ℝ) (t : ℕ) : ℝ := (1 - β) * β ^ t

lemma stationaryWeight_nonneg {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (t : ℕ) :
    0 ≤ stationaryWeight β t := mul_nonneg (by linarith) (pow_nonneg h0 t)

lemma hasSum_stationaryWeight {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) :
    HasSum (stationaryWeight β) 1 := by
  have h := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - β)
  rwa [mul_inv_cancel₀ (by linarith)] at h

/-- The `q`-Pochhammer determinant `(X; q)_∞ = ∏_{t ≥ 0} det(I - q^t X)`. -/
noncomputable def qPochhammerDet [DecidableEq m] (X : Matrix m m ℝ) (q : ℝ) : ℝ :=
  ∏' t : ℕ, (1 - q ^ t • X).det

/-- Proposition 5.1: for the stationary weights the transform (20) is the power `-n/2` of a
`q`-Pochhammer determinant with `q = β`. The product that defines it converges. -/
theorem mgf_stationary [DecidableEq m] {A : ℕ → Ω → Matrix m n ℝ} (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] (hΘ : Θ.IsSymm) {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1)
    (h : ‖Θ‖ < Fintype.card n / 2) :
    Integrable (fun ω => Real.exp (Θ * movingAverage (stationaryWeight β) A ω).trace) P ∧
      (Multipliable fun t : ℕ =>
        (1 - β ^ t • ((2 * (1 - β) / Fintype.card n) • Θ)).det) ∧
      ∫ ω, Real.exp (Θ * movingAverage (stationaryWeight β) A ω).trace ∂P =
        qPochhammerDet ((2 * (1 - β) / Fintype.card n) • Θ) β ^ (-(Fintype.card n : ℝ) / 2) := by
  have hΘ' : Θ.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  have hw := hasSum_stationaryWeight h0 h1
  have hpos := posDef_factor hΘ (stationaryWeight_nonneg h0 h1) hw h
  obtain ⟨g1, -, g2⟩ := mgf_movingAverage_near_zero hA hΘ (stationaryWeight_nonneg h0 h1) hw h
  refine ⟨g1, ?_⟩
  rw [g2, qPochhammerDet]
  simp only [mul_div_assoc] at hpos ⊢
  have h2 := hasProd_det hΘ' (hw.summable.div_const _) hpos
  have h3 : ∀ t : ℕ, 1 - β ^ t • ((2 * ((1 - β) / Fintype.card n)) • Θ) =
      1 - (2 * (stationaryWeight β t / Fintype.card n)) • Θ := fun t => by
    rw [smul_smul, stationaryWeight]; congr 2; ring
  have h4 := h2 1
  simp only [Real.rpow_one, one_mul] at h4
  simp_rw [h3]
  refine ⟨h4.multipliable, ?_⟩
  rw [h4.tprod_eq, (h2 _).tprod_eq, tsum_mul_left, mul_comm, Real.exp_mul]

omit [Fintype m] in
/-- The recursion `S_t = β S_{t-1} + ((1 - β)/n) A_t A_tᵀ` of Section 5.3, started at `S₀`. -/
noncomputable def emaRec (β : ℝ) (S₀ : Matrix m m ℝ) (B : ℕ → Matrix m n ℝ) : ℕ → Matrix m m ℝ
  | 0 => S₀
  | t + 1 => β • emaRec β S₀ B t + ((1 - β) / Fintype.card n) • (B t * (B t)ᵀ)

omit [Fintype m] in
/-- The recursion unrolled: the matrix of age `j` has the weight `(1 - β) β^j`. -/
theorem emaRec_eq (β : ℝ) (S₀ : Matrix m m ℝ) (B : ℕ → Matrix m n ℝ) (N : ℕ) :
    emaRec β S₀ B N = β ^ N • S₀ + ∑ j ∈ Finset.range N,
      (stationaryWeight β j / Fintype.card n) • (B (N - 1 - j) * (B (N - 1 - j))ᵀ) := by
  induction N with
  | zero => simp [emaRec]
  | succ N ih =>
    rw [emaRec, ih, Finset.sum_range_succ', smul_add, smul_smul, ← pow_succ', Finset.smul_sum,
      add_assoc]
    congr 2
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, show N + 1 - 1 - (j + 1) = N - 1 - j by omega]
      congr 1
      simp only [stationaryWeight, pow_succ]; ring
    · simp [stationaryWeight]

/-- Families of independent standard Gaussian matrices exist, for every index set: the coordinates
under the product measure. -/
theorem isStdGaussian_infinitePi (T m n : Type*) :
    IsStdGaussian (Measure.infinitePi fun _ : T × m × n => gaussianReal 0 1)
      (fun t ω i j => ω (t, i, j)) := by
  refine ⟨iIndepFun_infinitePi (P := fun _ : T × m × n => gaussianReal 0 1)
      (X := fun _ x => x) fun _ => measurable_id, fun t i j =>
        ⟨(measurable_pi_apply (t, i, j)).aemeasurable, ?_⟩⟩
  exact Measure.infinitePi_map_eval (fun _ : T × m × n => gaussianReal 0 1) (t, i, j)

end Average

end ReadingTheResidual
