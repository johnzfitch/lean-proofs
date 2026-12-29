/-
"Reading the Residual", Section 5.4: Gindikin's theorem, which the paper cites. For a positive
definite `m × m` matrix `Σ` the Wishart law `W_m(ν, Σ)` exists as a probability law exactly for `ν`
in the Wallach set `{0, 1, …, m - 1} ∪ (m - 1, ∞)`. For a singular `Σ` the rank of `Σ` takes the
place of `m` (`gindikin_rank`).

Existence is in `Wishart.lean` for a natural degree and in `WishartReal.lean` for `ν > m - 1`. For
the converse let `j < ν < j + 1` with `j + 2 ≤ m`. The expectation of a `(j+2) × (j+2)` principal
minor is a positive multiple of `ν (ν - 1) ⋯ (ν - j - 1)` (`WishartMoments.lean`), which is
negative, but the minors of a positive semidefinite matrix are not negative. That the law lives on
the positive semidefinite matrices need not be assumed: each `vᵀ S v` has a one-dimensional Wishart
law, and there is only one, the one constructed in `WishartReal.lean`. This half uses no zonal
polynomials and no gamma function, and a density only for the one-dimensional law.
-/
import ReadingTheResidual.Surrogate
import ReadingTheResidual.WishartMoments
import ReadingTheResidual.WishartReal

namespace ReadingTheResidual

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Positivity -/

/-- `E e^{tX} · E e^{-tX} ≥ 1`. -/
lemma one_le_mgf_mul_mgf_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {t : ℝ} (h1 : Integrable (fun ω => Real.exp (t * Y ω)) P)
    (h2 : Integrable (fun ω => Real.exp (-t * Y ω)) P) : 1 ≤ mgf Y P t * mgf Y P (-t) := by
  have hA : 0 < mgf Y P t := mgf_pos h1
  have h3 : ∀ ω, 2 ≤ (mgf Y P t)⁻¹ * Real.exp (t * Y ω) + mgf Y P t * Real.exp (-t * Y ω) := by
    intro ω
    have h4 : 0 < Real.exp (t * Y ω) := Real.exp_pos _
    rw [neg_mul, Real.exp_neg, ← sub_nonneg]
    have h5 : (mgf Y P t)⁻¹ * Real.exp (t * Y ω) + mgf Y P t * (Real.exp (t * Y ω))⁻¹ - 2 =
        (Real.exp (t * Y ω) - mgf Y P t) ^ 2 / (mgf Y P t * Real.exp (t * Y ω)) := by
      field_simp; ring
    rw [h5]; positivity
  have h6 := integral_mono (μ := P) (integrable_const 2)
    ((h1.const_mul (mgf Y P t)⁻¹).add (h2.const_mul (mgf Y P t))) h3
  have h7 : ∫ ω, ((mgf Y P t)⁻¹ * Real.exp (t * Y ω) + mgf Y P t * Real.exp (-t * Y ω)) ∂P =
      1 + mgf Y P t * mgf Y P (-t) := by
    rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul]
    congr 1
    exact inv_mul_cancel₀ hA.ne'
  simp only [Pi.add_apply] at h6
  rw [h7] at h6
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h6
  linarith

/-- The degree of a Wishart law is not negative. -/
lemma IsWishart.degree_nonneg [Nonempty ι] {ν : ℝ} {μ : Measure (Matrix ι ι ℝ)}
    (h : IsWishart ν 1 μ) : 0 ≤ ν := by
  by_contra! hν
  have := h.prob
  obtain ⟨i⟩ := ‹Nonempty ι›
  set Θ : Matrix ι ι ℝ := Matrix.single i i 1 with hΘ
  have hs : Θ.IsSymm := by rw [IsSymm, hΘ, transpose_single]
  have hdet : ∀ t : ℝ, (1 - (2 : ℝ) • (t • Θ)).det = 1 - 2 * t := by
    intro t
    have h1 : (1 : Matrix ι ι ℝ) - (2 : ℝ) • (t • Θ) =
        diagonal fun j => if j = i then 1 - 2 * t else 1 := by
      ext a b
      rw [hΘ, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, single_apply, diagonal_apply,
        one_apply]
      by_cases h2 : a = b
      · subst h2
        by_cases h3 : a = i
        · simp [h3]
        · simp [h3, Ne.symm h3]
      · have : ¬(i = a ∧ i = b) := fun h3 => h2 (h3.1.symm.trans h3.2)
        simp [h2, this]
    rw [h1, det_diagonal]
    simp
  obtain ⟨h1, h2⟩ := mgf_line h hs
  simp only [hdet] at h2
  have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ integrableExpSet (fun S => (Θ * S).trace) μ :=
    mem_interior_iff_mem_nhds.1 h1
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  have hev := ((h3.and (hneg.eventually h3)).and (h2.and (hneg.eventually h2))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t, ⟨⟨h4, h5⟩, h6, h7⟩, h8⟩ :=
    (hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  have h9 := one_le_mgf_mul_mgf_neg h4 h5
  rw [h6, h7, ← Real.mul_rpow (by linarith [h8.2]) (by linarith [h8.1])] at h9
  have h10 : (1 - 2 * t) * (1 - 2 * -t) < 1 := by nlinarith [h8.1]
  have h11 : 0 ≤ (1 - 2 * t) * (1 - 2 * -t) :=
    mul_nonneg (by linarith [h8.2]) (by linarith [h8.1])
  linarith [Real.rpow_lt_one h11 h10 (by linarith : 0 < -ν / 2)]

/-- `vᵀ S v ≥ 0` almost surely. The law of `vᵀ S v` is a Wishart law on the `1 × 1` matrices. For
`ν > 0` there is only one, and it lives on the numbers `≥ 0`. -/
lemma ae_quadratic_nonneg {ν : ℝ} (hν : 0 < ν) {μ : Measure (Matrix ι ι ℝ)}
    (h : IsWishart ν 1 μ) (v : ι → ℝ) : ∀ᵐ S ∂μ, 0 ≤ v ⬝ᵥ S *ᵥ v := by
  set B : Matrix Unit ι ℝ := Matrix.of fun _ j => v j with hB
  obtain ⟨μ₁, h1⟩ := exists_isStandardWishart_real (ι := Unit) (ν := ν) (by simpa using hν)
  set B₁ : Matrix Unit Unit ℝ := Matrix.of fun _ _ => √(v ⬝ᵥ v) with hB₁
  have hv : 0 ≤ v ⬝ᵥ v := by simpa using dotProduct_star_self_nonneg v
  have h2 : B * (1 : Matrix ι ι ℝ) * Bᵀ = B₁ * (1 : Matrix Unit Unit ℝ) * B₁ᵀ := by
    rw [Matrix.mul_one, Matrix.mul_one]
    ext a b
    simp only [Matrix.mul_apply, hB, hB₁, transpose_apply, of_apply, Finset.univ_unique,
      Finset.sum_singleton, Real.mul_self_sqrt hv]
    rfl
  have h3 := h.conj B
  rw [h2] at h3
  have h4 := h3.unique (h1.isWishart.conj B₁)
  have hc : Continuous fun S : Matrix ι ι ℝ => B * S * Bᵀ := by fun_prop
  have hc₁ : Continuous fun S : Matrix Unit Unit ℝ => B₁ * S * B₁ᵀ := by fun_prop
  have h5 : ∀ᵐ S ∂(μ₁.map fun S => B₁ * S * B₁ᵀ), S.PosSemidef := by
    rw [ae_map_iff hc₁.measurable.aemeasurable measurableSet_posSemidef]
    filter_upwards [h1.posSemidef] with S hS
    simpa using hS.mul_mul_conjTranspose_same B₁
  rw [← h4, ae_map_iff hc.measurable.aemeasurable measurableSet_posSemidef] at h5
  filter_upwards [h5] with S hS
  have h6 : (B * S * Bᵀ) () () = v ⬝ᵥ S *ᵥ v := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, hB, of_apply, transpose_apply, dotProduct, mulVec]
  rw [← h6]
  exact hS.diag_nonneg

lemma ae_posSemidef_one {ν : ℝ} (hν : 0 < ν) {μ : Measure (Matrix ι ι ℝ)}
    (h : IsWishart ν 1 μ) : ∀ᵐ S ∂μ, S.PosSemidef := by
  have h1 := ae_all_iff.2 fun n : ℕ => ae_quadratic_nonneg hν h (TopologicalSpace.denseSeq _ n)
  filter_upwards [h1, h.symm] with S h2 h3
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨by
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial], fun x => ?_⟩
  rw [star_trivial]
  have hcl : IsClosed {x : ι → ℝ | 0 ≤ x ⬝ᵥ S *ᵥ x} := isClosed_le continuous_const (by fun_prop)
  exact isClosed_property (TopologicalSpace.denseRange_denseSeq (ι → ℝ)) hcl h2 x

/-! ### Gindikin's theorem -/

/-- The Wallach set `{0, 1, …, m - 1} ∪ (m - 1, ∞)`. -/
def wallachSet (m : ℕ) : Set ℝ := {ν | ∃ k : ℕ, k < m ∧ ν = k} ∪ Set.Ioi ((m : ℝ) - 1)

/-- Existence, for the scale matrix `I`. -/
theorem exists_isStandardWishart {ν : ℝ} (h : ν ∈ wallachSet (Fintype.card ι)) :
    ∃ μ : Measure (Matrix ι ι ℝ), IsStandardWishart ν μ := by
  rcases h with ⟨k, _, rfl⟩ | h
  · exact exists_isStandardWishart_nat ι k
  · exact exists_isStandardWishart_real h

/-- The degree of a Wishart law with scale matrix `I` is in the Wallach set. If `j < ν < j + 1` with
`j + 2 ≤ m`, then the expectation of a `(j+2) × (j+2)` principal minor would be negative. -/
theorem IsWishart.mem_wallachSet_one [Nonempty ι] {ν : ℝ} {μ : Measure (Matrix ι ι ℝ)}
    (h : IsWishart ν 1 μ) : ν ∈ wallachSet (Fintype.card ι) := by
  by_contra hn
  have h1 : ∀ k : ℕ, k < Fintype.card ι → ν ≠ k := fun k hk h2 => hn (Or.inl ⟨k, hk, h2⟩)
  have h2 : ν ≤ Fintype.card ι - 1 := not_lt.1 fun h2 => hn (Or.inr h2)
  have h3 : 0 < ν := lt_of_le_of_ne h.degree_nonneg fun h3 =>
    h1 0 Fintype.card_pos (by rw [← h3, Nat.cast_zero])
  set j := ⌊ν⌋₊ with hj
  have h4 : (j : ℝ) ≤ ν := Nat.floor_le h3.le
  have h5 : ν < j + 1 := Nat.lt_floor_add_one ν
  have h6 : j < Fintype.card ι := by
    have : (j : ℝ) < Fintype.card ι := by linarith
    exact_mod_cast this
  have h7 : (j : ℝ) < ν := lt_of_le_of_ne h4 (h1 j h6).symm
  have h8 : j + 2 ≤ Fintype.card ι := by
    have : (j : ℝ) + 1 < Fintype.card ι := by linarith
    have : j + 1 < Fintype.card ι := by exact_mod_cast this
    omega
  obtain ⟨f⟩ : Nonempty (Fin (j + 2) ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa)
  obtain ⟨c, hc, h9⟩ := exists_minor_formula f.injective
  have h10 := (h9 ν μ h).2
  have h11 : 0 ≤ ∫ S, (S.submatrix f f).det ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_posSemidef_one h3 h] with S hS
    exact (hS.submatrix f).det_nonneg
  rw [h10, Finset.prod_range_succ] at h11
  have h12 : 0 < ∏ i ∈ Finset.range (j + 1), (ν - i) := Finset.prod_pos fun i hi => by
    have : (i : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    linarith
  have h13 : ν - ((j + 1 : ℕ) : ℝ) < 0 := by push_cast; linarith
  linarith [mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg h12 h13)]

section Scale

open scoped MatrixOrder

variable {M : Matrix ι ι ℝ}

lemma sqrt_conj_one (hM : M.PosDef) : CFC.sqrt M * 1 * (CFC.sqrt M)ᵀ = M := by
  rw [transpose_eq_of_posDef (posDef_sqrt hM), mul_one, sqrt_mul_sqrt hM]

lemma inv_sqrt_conj (hM : M.PosDef) : (CFC.sqrt M)⁻¹ * M * ((CFC.sqrt M)⁻¹)ᵀ = 1 := by
  have h := (isUnit_iff_isUnit_det _).1 (posDef_sqrt hM).isUnit
  rw [transpose_nonsing_inv, transpose_eq_of_posDef (posDef_sqrt hM)]
  conv_lhs => enter [1, 2]; rw [← sqrt_mul_sqrt hM]
  rw [← mul_assoc, nonsing_inv_mul _ h, one_mul, mul_nonsing_inv _ h]

/-- **Gindikin's theorem**, as Section 5.4 states it: for a positive definite `m × m` matrix `Σ`,
`m ≥ 1`, and a real `ν` the Wishart law `W_m(ν, Σ)` exists as a probability law exactly for `ν` in
`{0, 1, …, m - 1} ∪ (m - 1, ∞)`. -/
theorem gindikin [Nonempty ι] (hM : M.PosDef) (ν : ℝ) :
    (∃ μ : Measure (Matrix ι ι ℝ), IsWishart ν M μ) ↔ ν ∈ wallachSet (Fintype.card ι) := by
  constructor
  · rintro ⟨μ, h⟩
    have h1 := h.conj (CFC.sqrt M)⁻¹
    rw [inv_sqrt_conj hM] at h1
    exact h1.mem_wallachSet_one
  · intro h
    obtain ⟨μ, h1⟩ := exists_isStandardWishart h
    have h2 := h1.isWishart.conj (CFC.sqrt M)
    rw [sqrt_conj_one hM] at h2
    exact ⟨_, h2⟩

/-- Every Wishart law with a positive definite scale matrix is the image of a law with scale matrix
`I` that has all the properties of `IsStandardWishart`. -/
lemma IsWishart.eq_map [Nonempty ι] (hM : M.PosDef) {ν : ℝ} {μ : Measure (Matrix ι ι ℝ)}
    (h : IsWishart ν M μ) : ∃ μ₀ : Measure (Matrix ι ι ℝ), IsStandardWishart ν μ₀ ∧
      μ = μ₀.map fun S => CFC.sqrt M * S * (CFC.sqrt M)ᵀ := by
  obtain ⟨μ₀, h1⟩ := exists_isStandardWishart ((gindikin hM ν).1 ⟨μ, h⟩)
  have h2 := h1.isWishart.conj (CFC.sqrt M)
  rw [sqrt_conj_one hM] at h2
  exact ⟨μ₀, h1, h.unique h2⟩

/-- A Wishart law lives on the positive semidefinite matrices. -/
theorem IsWishart.ae_posSemidef [Nonempty ι] (hM : M.PosDef) {ν : ℝ} {μ : Measure (Matrix ι ι ℝ)}
    (h : IsWishart ν M μ) : ∀ᵐ S ∂μ, S.PosSemidef := by
  obtain ⟨μ₀, h1, rfl⟩ := h.eq_map hM
  have hc : Continuous fun S : Matrix ι ι ℝ => CFC.sqrt M * S * (CFC.sqrt M)ᵀ := by fun_prop
  rw [ae_map_iff hc.measurable.aemeasurable measurableSet_posSemidef]
  filter_upwards [h1.posSemidef] with S hS
  simpa using hS.mul_mul_conjTranspose_same (CFC.sqrt M)

/-- The transform of a Wishart law is `det(I - 2ΘΣ)^{-ν/2}` for every symmetric `Θ` for which
`Σ⁻¹ - 2Θ` is positive definite, not only for `Θ` near zero. -/
theorem IsWishart.transform_of_posDef [Nonempty ι] (hM : M.PosDef) {ν : ℝ}
    {μ : Measure (Matrix ι ι ℝ)} (h : IsWishart ν M μ) {Θ : Matrix ι ι ℝ} (hΘ : Θ.IsSymm)
    (hp : (M⁻¹ - (2 : ℝ) • Θ).PosDef) : Integrable (fun S => Real.exp (Θ * S).trace) μ ∧
      ∫ S, Real.exp (Θ * S).trace ∂μ = (1 - (2 : ℝ) • (Θ * M)).det ^ (-ν / 2) := by
  obtain ⟨μ₀, h1, rfl⟩ := h.eq_map hM
  set R := CFC.sqrt M with hR
  have hRt : Rᵀ = R := transpose_eq_of_posDef (posDef_sqrt hM)
  have hRu := (isUnit_iff_isUnit_det _).1 (posDef_sqrt hM).isUnit
  have hRR : R * R = M := sqrt_mul_sqrt hM
  have h2 : 1 - (2 : ℝ) • (R * Θ * R) = R * (M⁻¹ - (2 : ℝ) • Θ) * Rᵀ := by
    rw [hRt, Matrix.mul_sub, Matrix.sub_mul, ← hRR, Matrix.mul_inv_rev, ← mul_assoc R,
      mul_nonsing_inv _ hRu, one_mul, nonsing_inv_mul _ hRu, Matrix.mul_smul, Matrix.smul_mul]
  have h3 : (1 - (2 : ℝ) • (R * Θ * R)).PosDef := by
    rw [h2]
    exact (IsUnit.posDef_star_right_conjugate_iff (posDef_sqrt hM).isUnit).2 hp
  have h4 : (1 - (2 : ℝ) • (Θ * M)).det = (1 - (2 : ℝ) • (R * Θ * R)).det := by
    rw [← hRR, ← mul_assoc, ← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul, mul_assoc]
  have h5 : 0 ≤ (1 - (2 : ℝ) • (Θ * M)).det ^ (-ν / 2) := by
    rw [h4]; exact Real.rpow_nonneg h3.det_pos.le _
  have hc : Continuous fun S : Matrix ι ι ℝ => R * S * Rᵀ := by fun_prop
  rw [integrable_and_integral_iff (continuous_exp_trace Θ).aestronglyMeasurable
    (fun S => (Real.exp_pos _).le) h5,
    lintegral_map (continuous_exp_trace Θ).measurable.ennreal_ofReal hc.measurable, h4,
    ← h1.transform _ (by have := isSymm_conj hΘ R; rwa [hRt] at this) h3]
  refine lintegral_congr fun S => ?_
  have h6 : (Θ * (R * S * Rᵀ)).trace = (R * Θ * R * S).trace := by
    rw [hRt, ← mul_assoc, trace_mul_comm]
    simp only [mul_assoc]
  rw [h6]

end Scale

/-! ### Singular scale matrices -/

/-- For a positive semidefinite `Σ` of rank `r` there are `B` with `r` columns and `C` with `r`
rows such that `Σ = B Bᵀ` and `C Σ Cᵀ = I`. The columns of `B` are the eigenvectors with nonzero
eigenvalues, times the roots of the eigenvalues. -/
lemma exists_rank_factor {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    ∃ (p : ι → Prop) (_ : DecidablePred p) (B : Matrix ι {i // p i} ℝ)
      (C : Matrix {i // p i} ι ℝ),
      Fintype.card {i // p i} = M.rank ∧ B * (1 : Matrix {i // p i} {i // p i} ℝ) * Bᵀ = M ∧
        C * M * Cᵀ = 1 := by
  classical
  have hH := hM.isHermitian
  set U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  set d := hH.eigenvalues with hd
  have hd0 : ∀ i, 0 ≤ d i := hM.eigenvalues_nonneg
  have hUU : Uᵀ * U = 1 := by
    have := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hMd : M = U * diagonal d * Uᵀ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [star_eq_conjTranspose] using h
  set C : Matrix {i // d i ≠ 0} ι ℝ := Matrix.of fun j i => (√(d j))⁻¹ * U i j with hC
  have hCU : C * U = Matrix.of fun (a : {i // d i ≠ 0}) j => if (a : ι) = j then (√(d a))⁻¹ else 0
      := by
    ext a j
    have h := congrFun (congrFun hUU a) j
    rw [Matrix.mul_apply, one_apply] at h
    simp only [transpose_apply] at h
    simp only [hC, Matrix.mul_apply, of_apply, mul_assoc]
    rw [← Finset.mul_sum, h, mul_ite, mul_one, mul_zero]
  refine ⟨fun i => d i ≠ 0, inferInstance, Matrix.of fun i j => U i j * √(d j), C,
    hH.rank_eq_card_non_zero_eigs.symm, ?_, ?_⟩
  · ext i k
    conv_rhs => rw [hMd]
    rw [Matrix.mul_one, Matrix.mul_apply, Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply, of_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => d j ≠ 0) fun j => U i j * d j * U k j,
      Finset.sum_eq_zero (s := Finset.univ (α := {j // ¬ d j ≠ 0})) fun j _ => by
        rw [not_not.1 j.2, mul_zero, zero_mul], add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := Real.mul_self_sqrt (hd0 j)
    linear_combination (U i j * U k j) * this
  · have h1 : C * M * Cᵀ = C * U * diagonal d * (C * U)ᵀ := by
      rw [transpose_mul]
      conv_lhs => rw [hMd]
      simp only [Matrix.mul_assoc]
    rw [h1, hCU]
    ext a b
    have hb : √(d b) ≠ 0 := (Real.sqrt_pos.2 ((hd0 b).lt_of_ne' b.2)).ne'
    rw [Matrix.mul_apply, one_apply]
    simp only [mul_diagonal, transpose_apply, of_apply, ite_mul, mul_ite, zero_mul, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    by_cases hab : a = b
    · subst hab
      have := Real.mul_self_sqrt (hd0 a)
      simp only [ite_true]
      field_simp
      linarith
    · have h2 : (a : ι) ≠ b := fun h => hab (Subtype.ext h)
      simp only [h2, hab, ite_false]

/-- Gindikin's theorem for a singular scale matrix. If `Σ ≠ 0` is positive semidefinite of rank `r`,
then `W_m(ν, Σ)` exists exactly for `ν` in `{0, 1, …, r - 1} ∪ (r - 1, ∞)`. So the set of the paper,
with `m` in place of `r`, belongs to the positive definite `Σ`, and for a singular `Σ` it is too
small. -/
theorem gindikin_rank {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (h0 : M ≠ 0) (ν : ℝ) :
    (∃ μ : Measure (Matrix ι ι ℝ), IsWishart ν M μ) ↔ ν ∈ wallachSet M.rank := by
  obtain ⟨p, _, B, C, hr, hB, hC⟩ := exists_rank_factor hM
  have : Nonempty {i // p i} := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    refine h0 ?_
    rw [← hB]
    ext i k
    rw [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_apply]
  rw [← hr]
  constructor
  · rintro ⟨μ, h⟩
    have h1 := h.conj C
    rw [hC] at h1
    exact h1.mem_wallachSet_one
  · intro h
    obtain ⟨μ, h1⟩ := exists_isStandardWishart h
    have h2 := h1.isWishart.conj B
    rw [hB] at h2
    exact ⟨_, h2⟩

/-- An example for the need of a positive definite `Σ`: on the `3 × 3` matrices the law of degree
`1/2` does not exist for `Σ = I`, but it exists for `Σ = diag(1, 0, 0)`. -/
theorem gindikin_singular_example :
    (¬∃ μ : Measure (Matrix (Fin 3) (Fin 3) ℝ), IsWishart (1 / 2) 1 μ) ∧
      ∃ μ : Measure (Matrix (Fin 3) (Fin 3) ℝ), IsWishart (1 / 2) (diagonal ![1, 0, 0]) μ := by
  constructor
  · rw [gindikin PosDef.one, Fintype.card_fin]
    rintro (⟨k, _, h⟩ | h)
    · have h1 : (1 : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; linarith
      have h2 : 1 = 2 * k := by exact_mod_cast h1
      omega
    · rw [Set.mem_Ioi] at h
      norm_num at h
  · have hp : (diagonal ![(1 : ℝ), 0, 0]).PosSemidef := by
      refine PosSemidef.diagonal ?_
      intro i; fin_cases i <;> simp
    have hr : (diagonal ![(1 : ℝ), 0, 0]).rank = 1 := by
      rw [rank_diagonal, Fintype.card_eq_one_iff]
      refine ⟨⟨0, by simp⟩, fun ⟨i, hi⟩ => ?_⟩
      fin_cases i
      · rfl
      · exact absurd rfl hi
      · exact absurd rfl hi
    rw [gindikin_rank hp (fun h => by simpa using congrFun (congrFun h 0) 0), hr]
    exact Or.inr (by norm_num)

/-! ### The surrogate during the first steps -/

/-- The transform with real degree `ν` that Proposition 5.1 fits to the moving average is that of
the law `W_m(ν, σ I)`, when this law exists. -/
theorem IsWishart.cgf_eq {ν σ : ℝ} {μ : Measure (Matrix ι ι ℝ)}
    (h : IsWishart ν (σ • (1 : Matrix ι ι ℝ)) μ) {Θ : Matrix ι ι ℝ} (hΘ : Θ.IsSymm) :
    cgf (fun S => (Θ * S).trace) μ =ᶠ[𝓝 0] wishartCgf ν σ Θ := by
  filter_upwards [eventually_smul h.transform Θ,
    eventually_smul (eventually_det_pos (σ • (1 : Matrix ι ι ℝ))) Θ] with s h1 h2
  have e : ∀ S : Matrix ι ι ℝ, s * (Θ * S).trace = (s • Θ * S).trace := fun S => by
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul]
  have e2 : (2 : ℝ) • (s • Θ * σ • (1 : Matrix ι ι ℝ)) = (2 * σ * s) • Θ := by
    rw [Matrix.mul_smul, mul_one, smul_smul, smul_smul, mul_assoc]
  rw [cgf, mgf]
  simp only [e]
  rw [(h1 (hΘ.smul s)).2, Real.log_rpow h2, wishartCgf, e2]
  ring

/-- Section 5.4: at a step where the effective sample size is below `m - 1` and not an integer, the
Wishart law with that degree does not exist. -/
theorem surrogate_not_exists {m : ℕ} (hm : 0 < m) {n β : ℝ} {N : ℕ}
    (h1 : effDof n (warmupWeight β N) < m - 1)
    (h2 : ∀ k : ℕ, effDof n (warmupWeight β N) ≠ k) {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) :
    ¬∃ μ : Measure (Matrix (Fin m) (Fin m) ℝ), IsWishart (effDof n (warmupWeight β N)) M μ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [gindikin hM, Fintype.card_fin]
  rintro (⟨k, _, h3⟩ | h3)
  · exact h2 k h3
  · exact absurd (Set.mem_Ioi.1 h3) (not_lt.2 h1.le)

lemma dvd_of_effDof_eq {n N k : ℕ} (hN : N ≠ 0)
    (h : effDof n (warmupWeight 0.9482 N) = k) :
    259 * ((5000 : ℤ) ^ N + 4741 ^ N) ∣ n * 9741 * (5000 ^ N - 4741 ^ N) := by
  refine ⟨k, ?_⟩
  rw [effDof_warmup (by norm_num) (by norm_num) hN, show (0.9482 : ℝ) = 4741 / 5000 by norm_num,
    div_pow] at h
  have hy : (0 : ℝ) < 5000 ^ N := by positivity
  have hx : (0 : ℝ) < 4741 ^ N := by positivity
  have h1 : (n : ℝ) * 9741 * (5000 ^ N - 4741 ^ N) = 259 * (5000 ^ N + 4741 ^ N) * k := by
    rw [div_eq_iff (by positivity)] at h
    field_simp at h
    linarith
  exact_mod_cast h1

/-- Section 5.4, the window of the table at `β = 0.9482`: after `N ≥ 1` steps the Wishart law of
degree `ν_eff(N)` exists, for every positive definite scale matrix, exactly for `N = 1`, where
`ν_eff = n`, and from the step of the table on. In between, `ν_eff` is below `m - 1` and not an
integer. So the law is missing at no step for the square block, at the steps `2` to `4` for the
second block, at step `2` for the third and at the steps `2` to `44` for the last. -/
theorem surrogate_table {N : ℕ} (hN : N ≠ 0) :
    (∀ M : Matrix (Fin 2048) (Fin 2048) ℝ, M.PosDef →
      ∃ μ, IsWishart (effDof 2048 (warmupWeight 0.9482 N)) M μ) ∧
    (∀ M : Matrix (Fin 2048) (Fin 2048) ℝ, M.PosDef →
      ((∃ μ, IsWishart (effDof 512 (warmupWeight 0.9482 N)) M μ) ↔ N = 1 ∨ 5 ≤ N)) ∧
    (∀ M : Matrix (Fin 5504) (Fin 5504) ℝ, M.PosDef →
      ((∃ μ, IsWishart (effDof 2048 (warmupWeight 0.9482 N)) M μ) ↔ N = 1 ∨ 3 ≤ N)) ∧
    (∀ M : Matrix (Fin 64000) (Fin 64000) ℝ, M.PosDef →
      ((∃ μ, IsWishart (effDof 2048 (warmupWeight 0.9482 N)) M μ) ↔ N = 1 ∨ 45 ≤ N)) := by
  have h1 : ∀ n : ℝ, effDof n (warmupWeight 0.9482 1) = n := fun n => by
    rw [effDof_warmup (by norm_num) (by norm_num) one_ne_zero]
    norm_num
  have key : ∀ (m n N₀ : ℕ), 0 < m → n < m →
      ((m : ℝ) - 1 < effDof n (warmupWeight 0.9482 N) ↔ N₀ ≤ N) →
      (∀ N' ∈ Finset.Ico 2 N₀, ¬ 259 * ((5000 : ℤ) ^ N' + 4741 ^ N') ∣
        n * 9741 * (5000 ^ N' - 4741 ^ N')) →
      ∀ M : Matrix (Fin m) (Fin m) ℝ, M.PosDef →
        ((∃ μ, IsWishart (effDof n (warmupWeight 0.9482 N)) M μ) ↔ N = 1 ∨ N₀ ≤ N) := by
    intro m n N₀ hm hnm h2 h3 M hM
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    rw [gindikin hM, Fintype.card_fin]
    constructor
    · rintro (⟨k, _, h4⟩ | h4)
      · by_contra! h5
        exact h3 N (Finset.mem_Ico.2 ⟨by omega, h5.2⟩) (dvd_of_effDof_eq hN h4)
      · exact Or.inr (h2.1 h4)
    · rintro (rfl | h4)
      · exact Or.inl ⟨n, hnm, h1 n⟩
      · exact Or.inr (h2.2 h4)
  obtain ⟨t1, t2, t3, t4⟩ := window_table hN
  refine ⟨fun M hM => ?_, ?_, ?_, ?_⟩
  · have : Nonempty (Fin 2048) := ⟨0⟩
    rw [gindikin hM, Fintype.card_fin]
    exact Or.inr (by simpa using t1.2 (by omega))
  · exact_mod_cast key 2048 512 5 (by norm_num) (by norm_num) (by exact_mod_cast t2)
      (by decide +kernel)
  · exact_mod_cast key 5504 2048 3 (by norm_num) (by norm_num) (by exact_mod_cast t3)
      (by decide +kernel)
  · exact_mod_cast key 64000 2048 45 (by norm_num) (by norm_num) (by exact_mod_cast t4)
      (by decide +kernel)

end ReadingTheResidual
