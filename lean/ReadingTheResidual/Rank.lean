/-
"Reading the Residual", Section 5.3: the rank of the moving average. For `T` terms with positive
weights the matrix `∑_t w_t A_t A_tᵀ` has the rank of the `m × nT` matrix `[A_1 | ... | A_T]`, and
for independent standard Gaussian `A_t` this is almost surely `min(m, nT)`. The same is stated for
the recursion started at zero, with the example `m = 4`, `n = 1`, `β = 0.1`, `T = 4`.

The almost sure statement uses that the zero set of a nonzero real polynomial is a null set for a
product of measures without atoms, proved by induction on the number of variables, applied to the
determinant of a square submatrix.
-/
import ReadingTheResidual.MovingAverage
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Algebra.MvPolynomial

namespace ReadingTheResidual

open Matrix MeasureTheory ProbabilityTheory

/-! ### Zero sets of polynomials -/

lemma measure_zeroLocus_fin (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ] :
    ∀ {k : ℕ} (p : MvPolynomial (Fin k) ℝ), p ≠ 0 →
      Measure.pi (fun _ : Fin k => μ) {x | MvPolynomial.eval x p = 0} = 0
  | 0, p, hp => by
    have h : {x | MvPolynomial.eval x p = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      refine hp ?_
      rw [MvPolynomial.eq_C_of_isEmpty p] at h ⊢
      rw [MvPolynomial.eval_C] at h
      rw [h, map_zero]
    rw [h, measure_empty]
  | k + 1, p, hp => by
    set q := MvPolynomial.finSuccEquiv ℝ k p with hq
    have hq0 : q ≠ 0 := by
      rw [hq]; exact (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv ℝ k).injective).2 hp
    have ih := measure_zeroLocus_fin μ q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.2 hq0)
    have hm : MeasurableSet {x : Fin (k + 1) → ℝ | MvPolynomial.eval x p = 0} :=
      (isClosed_singleton.preimage (MvPolynomial.continuous_eval p)).measurableSet
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0).symm
    rw [← h1.measure_preimage hm.nullMeasurableSet, Measure.prod_apply_symm (h1.measurable hm)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    have h2 : ∀ᵐ s ∂(Measure.pi fun _ : Fin k => μ), MvPolynomial.eval s q.leadingCoeff ≠ 0 := by
      rw [ae_iff]; simpa using ih
    filter_upwards [h2] with s hs
    have h3 : (q.map (MvPolynomial.eval s)) ≠ 0 := fun h => hs <| by
      have := congrArg (fun r => r.coeff q.natDegree) h
      simpa using this
    refine Set.Finite.measure_zero (Set.Finite.subset
      (Polynomial.finite_setOfPred_isRoot h3) fun y hy => ?_) μ
    have h4 : MvPolynomial.eval (Fin.cons y s : Fin (k + 1) → ℝ) p = 0 := by
      have h5 : MvPolynomial.eval ((0 : Fin (k + 1)).insertNth y s : Fin (k + 1) → ℝ) p = 0 := hy
      rwa [Fin.insertNth_zero'] at h5
    rw [MvPolynomial.eval_eq_eval_mv_eval'] at h4
    exact h4

/-! ### Rank -/

section Rank

variable {T m n Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : T → Ω → Matrix m n ℝ}

/-- A square block of `k²` different Gaussian entries is almost surely invertible. -/
lemma ae_det_ne_zero (hA : IsStdGaussian P A) [IsProbabilityMeasure P] {κ : Type*} [Fintype κ]
    [DecidableEq κ] {f : κ → m} (hf : Function.Injective f) {g : κ → T × n}
    (hg : Function.Injective g) :
    ∀ᵐ ω ∂P, (Matrix.of fun i j : κ => A (g j).1 ω (f i) (g j).2).det ≠ 0 := by
  set e := (Fintype.equivFin (κ × κ)).symm
  set r : Fin (Fintype.card (κ × κ)) → T × m × n := fun x =>
    ((g (e x).2).1, f (e x).1, (g (e x).2).2) with hr
  have hr' : Function.Injective r := by
    intro x y hxy
    simp only [hr, Prod.mk.injEq] at hxy
    refine e.injective (Prod.ext (hf hxy.2.1) (hg (Prod.ext hxy.1 hxy.2.2)))
  set p := MvPolynomial.rename e.symm (det (mvPolynomialX κ κ ℝ)) with hp
  have hp0 : p ≠ 0 := by
    rw [hp]
    exact (map_ne_zero_iff _ (MvPolynomial.rename_injective _ e.symm.injective)).2
      (det_mvPolynomialX_ne_zero κ ℝ)
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h1 := measure_zeroLocus_fin (gaussianReal 0 1) p hp0
  have hm : AEMeasurable (fun ω x => A (r x).1 ω (r x).2.1 (r x).2.2) P :=
    AEMeasurable.of_eval fun x => (hA.law _ _ _).aemeasurable
  have h2 : ∀ᵐ x ∂(Measure.pi fun _ : Fin (Fintype.card (κ × κ)) => gaussianReal 0 1),
      MvPolynomial.eval x p ≠ 0 := by rw [ae_iff]; simpa using h1
  rw [← hA.map_comp hr'] at h2
  filter_upwards [ae_of_ae_map hm h2] with ω hω
  rw [hp, MvPolynomial.eval_rename, eval_det_mvPolynomialX] at hω
  simpa [hr, Function.comp_def] using hω

/-- The matrix `[√c_1 A_1 | ... | √c_T A_T]`. -/
noncomputable def stacked (c : T → ℝ) (B : T → Matrix m n ℝ) : Matrix m (T × n) ℝ :=
  Matrix.of fun i x => √(c x.1) * B x.1 i x.2

variable [Fintype T] [Fintype n]

/-- `∑_t c_t A_t A_tᵀ = Ã Ãᵀ` with `Ã = [√c_1 A_1 | ... | √c_T A_T]`. -/
lemma sum_eq_stacked {c : T → ℝ} (h0 : ∀ t, 0 ≤ c t) (B : T → Matrix m n ℝ) :
    ∑ t, c t • (B t * (B t)ᵀ) = stacked c B * (stacked c B)ᵀ := by
  ext i k
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, stacked,
    of_apply, smul_eq_mul, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (h0 t)]

variable [Fintype m]

/-- For every sample the rank of `∑_t c_t A_t A_tᵀ` is the rank of the stacked matrix, and at most
`min(m, nT)`. -/
theorem rank_sum_le {c : T → ℝ} (h0 : ∀ t, 0 ≤ c t) (B : T → Matrix m n ℝ) :
    (∑ t, c t • (B t * (B t)ᵀ)).rank = (stacked c B).rank ∧
      (∑ t, c t • (B t * (B t)ᵀ)).rank ≤
        min (Fintype.card m) (Fintype.card n * Fintype.card T) := by
  rw [sum_eq_stacked h0, rank_self_mul_transpose]
  refine ⟨rfl, le_min (rank_le_card_height _) ?_⟩
  rw [mul_comm, ← Fintype.card_prod]
  exact rank_le_card_width _

/-- Section 5.3: for independent standard Gaussian `A_t` and positive weights of any shape the rank
of `∑_t c_t A_t A_tᵀ` is almost surely `min(m, nT)`. -/
theorem ae_rank_sum (hA : IsStdGaussian P A) [IsProbabilityMeasure P] {c : T → ℝ}
    (h0 : ∀ t, 0 < c t) :
    ∀ᵐ ω ∂P, (∑ t, c t • (A t ω * (A t ω)ᵀ)).rank =
      min (Fintype.card m) (Fintype.card n * Fintype.card T) := by
  classical
  set k := min (Fintype.card m) (Fintype.card n * Fintype.card T) with hk
  obtain ⟨f⟩ : Nonempty (Fin k ↪ m) := Function.Embedding.nonempty_of_card_le (by simp [hk])
  obtain ⟨g⟩ : Nonempty (Fin k ↪ T × n) :=
    Function.Embedding.nonempty_of_card_le (by simp [hk, mul_comm])
  filter_upwards [ae_det_ne_zero hA f.injective g.injective] with ω hω
  obtain ⟨h1, h2⟩ := rank_sum_le (fun t => (h0 t).le) fun t => A t ω
  refine le_antisymm h2 ?_
  rw [h1]
  have h3 : (stacked c fun t => A t ω).submatrix f g =
      (Matrix.of fun i j => A (g j).1 ω (f i) (g j).2) * diagonal fun j => √(c (g j).1) := by
    ext i j
    rw [mul_diagonal]
    simp [stacked, mul_comm]
  have h4 : ((stacked c fun t => A t ω).submatrix f g).rank = k := by
    rw [rank_of_det_ne_zero, Fintype.card_fin]
    rw [h3, det_mul, det_diagonal]
    exact mul_ne_zero hω (Finset.prod_ne_zero_iff.2 fun j _ => (Real.sqrt_pos.2 (h0 _)).ne')
  exact h4.symm.le.trans (rank_submatrix_le _ _ _)

/-- Section 5.3: with `nT ≥ m` the matrix is almost surely positive definite; the effective sample
size does not enter. -/
theorem ae_posDef_sum (hA : IsStdGaussian P A) [IsProbabilityMeasure P] {c : T → ℝ}
    (h0 : ∀ t, 0 < c t) (h : Fintype.card m ≤ Fintype.card n * Fintype.card T) :
    ∀ᵐ ω ∂P, (∑ t, c t • (A t ω * (A t ω)ᵀ)).PosDef := by
  classical
  filter_upwards [ae_rank_sum hA h0] with ω hω
  rw [min_eq_left h] at hω
  rw [sum_eq_stacked fun t => (h0 t).le] at hω ⊢
  have h1 : (stacked c (fun t => A t ω) * (stacked c fun t => A t ω)ᵀ).PosSemidef := by
    simpa using posSemidef_self_mul_conjTranspose (stacked c fun t => A t ω)
  exact h1.posDef_iff_isUnit.2 (mulVec_surjective_iff_isUnit.1
    (mulVec_surjective_iff_rank_eq_card.2 hω))

omit [Fintype m] [Fintype n] [Fintype T] in
/-- A part of a family of independent standard Gaussian matrices, in any order. -/
lemma IsStdGaussian.precomp (hA : IsStdGaussian P A) {T' : Type*} {g : T' → T}
    (hg : Function.Injective g) : IsStdGaussian P fun t => A (g t) :=
  ⟨hA.indep.precomp (g := fun x : T' × m × n => (g x.1, x.2)) fun x y h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hg h.1) h.2, fun t => hA.law (g t)⟩

omit [Fintype m] in
lemma emaRec_zero_eq (β : ℝ) (B : ℕ → Matrix m n ℝ) (N : ℕ) :
    emaRec β 0 B N = ∑ j : Fin N, (stationaryWeight β j / Fintype.card n) •
      (B (N - 1 - j) * (B (N - 1 - j))ᵀ) := by
  rw [emaRec_eq, smul_zero, zero_add, ← Fin.sum_univ_eq_sum_range (fun j =>
    (stationaryWeight β j / Fintype.card n) • (B (N - 1 - j) * (B (N - 1 - j))ᵀ))]

lemma injective_age (N : ℕ) : Function.Injective fun j : Fin N => N - 1 - (j : ℕ) := by
  intro i j h
  have := i.2
  have := j.2
  simp only at h
  exact Fin.ext (by omega)

/-- Section 5.3, for the recursion `S_t = β S_{t-1} + ((1 - β)/n) A_t A_tᵀ` itself, started at zero:
after `N` steps the rank is almost surely `min(m, nN)`, for every `β` strictly between `0` and
`1`. -/
theorem ae_rank_emaRec {A : ℕ → Ω → Matrix m n ℝ} (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (N : ℕ) :
    ∀ᵐ ω ∂P, (emaRec β 0 (fun t => A t ω) N).rank =
      min (Fintype.card m) (Fintype.card n * N) := by
  simp only [emaRec_zero_eq]
  have hw : ∀ j : ℕ, 0 < stationaryWeight β j := fun j => mul_pos (by linarith) (pow_pos h0 j)
  rcases isEmpty_or_nonempty n with hn | hn
  · refine ae_of_all _ fun ω => ?_
    have h2 := (rank_sum_le (c := fun j : Fin N => stationaryWeight β j / Fintype.card n)
      (fun j => by simp) fun j => A (N - 1 - j) ω).2
    simp only [Fintype.card_eq_zero, zero_mul, min_zero, Nat.le_zero] at h2 ⊢
    exact h2
  · have h2 := ae_rank_sum (hA.precomp (injective_age N))
      (c := fun j : Fin N => stationaryWeight β j / Fintype.card n)
      fun j => div_pos (hw j) (Nat.cast_pos.2 Fintype.card_pos)
    simpa only [Fintype.card_fin] using h2

/-- Section 5.3, the example: at `m = 4`, `n = 1`, `β = 0.1`, `T = 4` the moving average is almost
surely positive definite. -/
theorem ae_posDef_example {A : ℕ → Ω → Matrix (Fin 4) (Fin 1) ℝ} (hA : IsStdGaussian P A)
    [IsProbabilityMeasure P] : ∀ᵐ ω ∂P, (emaRec 0.1 0 (fun t => A t ω) 4).PosDef := by
  simp only [emaRec_zero_eq]
  exact ae_posDef_sum (hA.precomp (injective_age 4))
    (c := fun j : Fin 4 => stationaryWeight 0.1 j / Fintype.card (Fin 1))
    (fun j => div_pos (mul_pos (by norm_num) (by positivity)) (by simp)) (by simp)

/-- Section 5.4: with `nT < m` the matrix is singular for every sample. -/
theorem det_sum_eq_zero [DecidableEq m] {c : T → ℝ} (h0 : ∀ t, 0 ≤ c t) (B : T → Matrix m n ℝ)
    (h : Fintype.card n * Fintype.card T < Fintype.card m) :
    (∑ t, c t • (B t * (B t)ᵀ)).det = 0 := by
  by_contra h1
  have h2 := (rank_sum_le h0 B).2
  rw [rank_of_det_ne_zero h1] at h2
  exact absurd (h2.trans (min_le_right _ _)) (not_le.2 h)

end Rank

end ReadingTheResidual
