/-
"Reading the Residual", Section 5.4: the Wishart law `W_m(ν, I)` exists for every real `ν > m - 1`
and for every natural `ν`. This is the existence half of Gindikin's theorem, for the scale matrix
`I`.

For `m - 1 < ν ≤ m` the law is that of `X Xᵀ`, where the `m × m` matrix `X` has the density
`|det X|^{ν-m} / E|det X|^{ν-m}` with respect to the standard Gaussian law. The transform is found
by the substitution `X ↦ (I - 2Θ)^{-1/2} X`, which multiplies the density by a power of
`det(I - 2Θ)`. The expectation `E|det X|^p` is finite for `-1 < p ≤ 0`, by induction on `m`: the
upper left entry of `X` is integrated first. For larger `ν` an independent Wishart matrix of natural
degree is added.
-/
import ReadingTheResidual.Divergence
import ReadingTheResidual.Wishart
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Marginal

namespace ReadingTheResidual

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped MatrixOrder ENNReal

/-! ### A linear substitution in the standard Gaussian law -/

section Tilt

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- A vector with entries indexed by pairs, read as a matrix. -/
def toMat (x : ι × κ → ℝ) : Matrix ι κ ℝ := Matrix.of fun i j => x (i, j)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
@[fun_prop]
lemma continuous_toMat : Continuous (toMat : (ι × κ → ℝ) → Matrix ι κ ℝ) := by
  unfold toMat; fun_prop

omit [DecidableEq ι] in
lemma blockDiagonal_mulVec_eq [DecidableEq κ] (B : Matrix ι ι ℝ) (x : ι × κ → ℝ) :
    toMat (blockDiagonal (fun _ : κ => B) *ᵥ x) = B * toMat x := by
  ext i k
  simp only [toMat, of_apply, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.mul_apply]

/-- For a standard Gaussian `m × n` matrix `X` and `N = I - 2Θ` positive definite,
`E[F(X) exp(tr(Θ X Xᵀ))] = det(N)^{-n/2} E[F(N^{-1/2} X)]`. -/
theorem lintegral_tilt {Θ : Matrix ι ι ℝ} (h : (1 - (2 : ℝ) • Θ).PosDef)
    {F : Matrix ι κ ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (toMat x) * ENNReal.ofReal (Real.exp (Θ * (toMat x * (toMat x)ᵀ)).trace)
        ∂(stdPi (ι × κ)) =
      ENNReal.ofReal ((1 - (2 : ℝ) • Θ).det ^ (-(Fintype.card κ : ℝ) / 2)) *
        ∫⁻ x, F ((CFC.sqrt (1 - (2 : ℝ) • Θ))⁻¹ * toMat x) ∂(stdPi (ι × κ)) := by
  classical
  set N := 1 - (2 : ℝ) • Θ with hN
  set R := CFC.sqrt N with hR
  have hRp : R.PosDef := posDef_sqrt h
  have hd : 0 < R.det := hRp.det_pos
  have hdu : IsUnit R.det := hd.ne'.isUnit
  have hRR : R * R = N := sqrt_mul_sqrt h
  have hdN : N.det = R.det ^ (2 : ℝ) := by
    rw [← hRR, det_mul, Real.rpow_two, sq]
  set C : Matrix (ι × κ) (ι × κ) ℝ := blockDiagonal fun _ : κ => R⁻¹ with hC
  have hCdet : C.det = R.det⁻¹ ^ Fintype.card κ := by
    rw [hC, det_blockDiagonal, Finset.prod_const, Finset.card_univ, det_nonsing_inv,
      Ring.inverse_eq_inv]
  have hCpos : 0 < C.det := by rw [hCdet]; positivity
  have hCinv : C⁻¹ = blockDiagonal fun _ : κ => R := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hC, ← blockDiagonal_mul]
    simp only [mul_nonsing_inv _ hdu]
    exact blockDiagonal_one
  have hexp : ∀ x : ι × κ → ℝ, x ⬝ᵥ x / 2 - (C⁻¹ *ᵥ x) ⬝ᵥ (C⁻¹ *ᵥ x) / 2 =
      (Θ * (toMat x * (toMat x)ᵀ)).trace := by
    intro x
    have h1 : (C⁻¹ *ᵥ x) ⬝ᵥ (C⁻¹ *ᵥ x) = x ⬝ᵥ (blockDiagonal fun _ : κ => N) *ᵥ x := by
      rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, hCinv, blockDiagonal_transpose]
      have : Rᵀ = R := transpose_eq_of_posDef hRp
      simp only [this, ← blockDiagonal_mul, hRR]
    have h2 : x ⬝ᵥ x = x ⬝ᵥ (blockDiagonal fun _ : κ => (1 : Matrix ι ι ℝ)) *ᵥ x := by
      rw [show (blockDiagonal fun _ : κ => (1 : Matrix ι ι ℝ)) = 1 from blockDiagonal_one,
        one_mulVec]
    rw [h1, h2, blockDiagonal_quadratic, blockDiagonal_quadratic, trace_mul_self_transpose,
      ← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hN, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [toMat, of_apply]
    ring
  have hG : Measurable fun x : ι × κ → ℝ => F (toMat x) := hF.comp continuous_toMat.measurable
  have hm : Measurable fun x : ι × κ → ℝ => C *ᵥ x := by
    have : Continuous fun x : ι × κ → ℝ => C *ᵥ x := by fun_prop
    exact this.measurable
  have h1 := lintegral_map (μ := stdPi (ι × κ)) hG hm
  rw [map_stdPi_eq_withDensity hCpos.ne', lintegral_withDensity_eq_lintegral_mul _
    (measurable_imageDensity C).ennreal_ofReal hG] at h1
  have h2 : ∀ x : ι × κ → ℝ, ((fun x => ENNReal.ofReal (imageDensity C x)) *
      fun x => F (toMat x)) x = ENNReal.ofReal |C.det|⁻¹ * (F (toMat x) *
        ENNReal.ofReal (Real.exp (Θ * (toMat x * (toMat x)ᵀ)).trace)) := by
    intro x
    rw [Pi.mul_apply, imageDensity, hexp, ENNReal.ofReal_mul (by positivity)]
    ring
  simp_rw [h2, hC, blockDiagonal_mulVec_eq, ← hC] at h1
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
  rw [← h1, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg h.det_pos.le _)]
  have h3 : N.det ^ (-(Fintype.card κ : ℝ) / 2) * |C.det|⁻¹ = 1 := by
    rw [abs_of_pos hCpos, hCdet, hdN, ← Real.rpow_mul hd.le, inv_pow, inv_inv,
      show 2 * (-(Fintype.card κ : ℝ) / 2) = -(Fintype.card κ : ℝ) by ring, Real.rpow_neg hd.le,
      Real.rpow_natCast]
    exact inv_mul_cancel₀ (by positivity)
  rw [h3, ENNReal.ofReal_one, one_mul]

end Tilt

/-! ### Negative moments of the determinant of a Gaussian matrix -/

lemma gaussianPDF_le_one (x : ℝ) : gaussianPDF 0 1 x ≤ 1 := by
  rw [gaussianPDF, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [gaussianPDFReal]
  refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)).trans
    (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_))
  · have := sq_nonneg (x - 0)
    push_cast; linarith
  · have := Real.two_le_pi
    push_cast; linarith

/-- For `-1 < p ≤ 0` the `p`-th moment of `|c g + b|`, `g` standard Gaussian, is at most a constant
times `|c|^p`, whatever `b` is. -/
lemma exists_negative_moment {p : ℝ} (h1 : -1 < p) (h0 : p ≤ 0) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ c b : ℝ,
    ∫⁻ t, ‖t * c + b‖ₑ ^ p ∂(gaussianReal 0 1) ≤ C * ‖c‖ₑ ^ p := by
  set g : ℝ → ℝ≥0∞ := (Set.Ioo (0 : ℝ) 1).indicator fun y => ENNReal.ofReal (y ^ p) with hg
  have hgm : Measurable g := by
    refine Measurable.indicator ?_ measurableSet_Ioo
    fun_prop
  have hG : ∫⁻ y, g y ≠ ∞ := by
    rw [hg, lintegral_indicator measurableSet_Ioo]
    have h2 := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := p) zero_lt_one).2 h1
    have h3 := h2.2
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioo).2
      (ae_of_all _ fun y hy => Real.rpow_nonneg hy.1.le p))] at h3
    exact h3.ne
  have hpt : ∀ y : ℝ, y ≠ 0 → ‖y‖ₑ ^ p ≤ g y + g (-y) + 1 := by
    intro y hy
    have hn : 0 < |y| := abs_pos.2 hy
    have e : ‖y‖ₑ ^ p = ENNReal.ofReal (|y| ^ p) := by
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_pos hn]
    rcases lt_or_ge |y| 1 with h2 | h2
    · refine le_trans ?_ le_self_add
      rcases lt_or_gt_of_ne hy with h3 | h3
      · rw [abs_of_neg h3] at h2 hn e
        have : g (-y) = ENNReal.ofReal ((-y) ^ p) :=
          Set.indicator_of_mem (show -y ∈ Set.Ioo (0 : ℝ) 1 from ⟨hn, h2⟩) _
        rw [e, this]; exact le_add_self
      · rw [abs_of_pos h3] at h2 hn e
        have : g y = ENNReal.ofReal (y ^ p) :=
          Set.indicator_of_mem (show y ∈ Set.Ioo (0 : ℝ) 1 from ⟨hn, h2⟩) _
        rw [e, this]; exact le_self_add
    · refine le_trans ?_ le_add_self
      rw [e, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos h2 h0)
  -- the case `c = 1`
  have hd : ∀ d : ℝ, ∫⁻ t, ‖t + d‖ₑ ^ p ∂(gaussianReal 0 1) ≤ 2 * (∫⁻ y, g y) + 1 := by
    intro d
    have hae : ∀ᵐ t ∂(gaussianReal 0 1), t + d ≠ 0 := by
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      have h3 : ∀ᵐ t ∂(gaussianReal 0 1), t ≠ -d := by simp [ae_iff]
      filter_upwards [h3] with t ht h4
      exact ht (by linarith)
    have hb : ∀ f : ℝ → ℝ≥0∞, Measurable f → ∫⁻ t, f t ∂(gaussianReal 0 1) ≤ ∫⁻ t, f t := by
      intro f hf
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hf]
      refine lintegral_mono fun t => ?_
      rw [Pi.mul_apply]
      exact mul_le_of_le_one_left' (gaussianPDF_le_one t)
    calc ∫⁻ t, ‖t + d‖ₑ ^ p ∂(gaussianReal 0 1)
        ≤ ∫⁻ t, (g (t + d) + g (-(t + d)) + 1) ∂(gaussianReal 0 1) :=
          lintegral_mono_ae (hae.mono fun t ht => hpt _ ht)
      _ = (∫⁻ t, g (t + d) ∂(gaussianReal 0 1)) + (∫⁻ t, g (-(t + d)) ∂(gaussianReal 0 1)) + 1 := by
          rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop)]
          simp
      _ ≤ (∫⁻ t, g (t + d)) + (∫⁻ t, g (-(t + d))) + 1 :=
          add_le_add_left (add_le_add (hb (fun t => g (t + d)) (by fun_prop))
            (hb (fun t => g (-(t + d))) (by fun_prop))) 1
      _ = 2 * (∫⁻ y, g y) + 1 := by
          rw [lintegral_add_right_eq_self (fun t => g t) d,
            lintegral_add_right_eq_self (fun t => g (-t)) d, lintegral_neg_eq_self g, two_mul]
  refine ⟨2 * (∫⁻ y, g y) + 1, by finiteness, fun c b => ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · rcases h0.eq_or_lt with rfl | h2
    · simp
    · rw [enorm_zero, ENNReal.zero_rpow_of_neg h2, ENNReal.mul_top (by simp)]
      exact le_top
  · have h3 : ∀ t, ‖t * c + b‖ₑ ^ p = ‖t + b / c‖ₑ ^ p * ‖c‖ₑ ^ p := fun t => by
      rw [← ENNReal.mul_rpow_of_ne_top (by finiteness) (by finiteness), ← enorm_mul]
      congr 2
      field_simp
    simp_rw [h3]
    rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_ne_zero (by simpa using hc)
      (by finiteness))]
    gcongr
    exact hd _


/-- Coordinates of a standard Gaussian vector, in any order. -/
lemma map_stdPi_comp {ι κ : Type*} [Fintype ι] [Fintype κ] {g : κ → ι}
    (hg : Function.Injective g) : (stdPi ι).map (fun x => x ∘ g) = stdPi κ := by
  have h1 : iIndepFun (fun (i : ι) (x : ι → ℝ) => x i) (stdPi ι) :=
    iIndepFun_pi (μ := fun _ : ι => gaussianReal 0 1) (X := fun _ x => x)
      fun _ => aemeasurable_id
  have h2 := (h1.precomp hg).map_fun_eq_pi_map fun k => (measurable_pi_apply (g k)).aemeasurable
  refine h2.trans ?_
  congr 1
  ext1 k
  exact (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) (g k)).map_eq

lemma measurable_det_rpow {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ] (f : ι × ι → κ)
    (p : ℝ) : Measurable fun x : κ → ℝ => ‖(Matrix.of fun i j => x (f (i, j))).det‖ₑ ^ p := by
  have h : Continuous fun x : κ → ℝ => (Matrix.of fun i j => x (f (i, j))).det := by fun_prop
  exact h.measurable.enorm.pow_const p

/-- `E |det X|^p < ∞` for a standard Gaussian `k × k` matrix and `-1 < p ≤ 0`. The upper left entry
is integrated first; it multiplies the determinant of the matrix without the first row and
column. -/
lemma lintegral_det_rpow_fin {p : ℝ} (h1 : -1 < p) (h0 : p ≤ 0) : ∀ k : ℕ,
    ∫⁻ x, ‖(Matrix.of fun i j => x (i, j)).det‖ₑ ^ p ∂(stdPi (Fin k × Fin k)) ≠ ∞
  | 0 => by simp
  | k + 1 => by
    obtain ⟨C, hC, hb⟩ := exists_negative_moment h1 h0
    set g : Fin k × Fin k → Fin (k + 1) × Fin (k + 1) := fun q => (q.1.succ, q.2.succ) with hg
    have hgi : Function.Injective g := fun a b h => by
      simp only [hg, Prod.mk.injEq, Fin.succ_inj] at h
      exact Prod.ext h.1 h.2
    have h2 : ∫⁻ x, ‖(Matrix.of fun i j => x (i, j)).det‖ₑ ^ p
          ∂(stdPi (Fin (k + 1) × Fin (k + 1))) ≤
        ∫⁻ x, C * ‖(Matrix.of fun i j => x (g (i, j))).det‖ₑ ^ p
          ∂(stdPi (Fin (k + 1) × Fin (k + 1))) := by
      refine lintegral_le_of_lmarginal_le {((0 : Fin (k + 1)), (0 : Fin (k + 1)))}
        (measurable_det_rpow id p) ((measurable_det_rpow g p).const_mul C) fun x => ?_
      rw [lmarginal_singleton, lmarginal_singleton]
      have e : ∀ t : ℝ, (Matrix.of fun i j => Function.update x (0, 0) t (i, j)).det =
          t * (Matrix.of fun i j => x (g (i, j))).det +
            ∑ j : Fin k, (-1) ^ (j.succ : ℕ) * x (0, j.succ) *
              (Matrix.of fun i l => x (i.succ, j.succ.succAbove l)).det := by
        intro t
        rw [det_succ_row_zero, Fin.sum_univ_succ]
        congr 1
        simp only [Fin.val_zero, pow_zero, one_mul, of_apply, Function.update_self]
        rfl
      have e' : ∀ t : ℝ, (Matrix.of fun i j => Function.update x (0, 0) t (g (i, j))) =
          Matrix.of fun i j => x (g (i, j)) := by
        intro t
        ext i j
        simp [hg]
      simp_rw [e, e']
      rw [lintegral_const, measure_univ, mul_one]
      exact hb _ _
    refine ne_top_of_le_ne_top ?_ h2
    rw [lintegral_const_mul _ (measurable_det_rpow g p)]
    have h3 := lintegral_map (μ := stdPi (Fin (k + 1) × Fin (k + 1)))
      (measurable_det_rpow (κ := Fin k × Fin k) id p) (g := fun x => x ∘ g) (by fun_prop)
    rw [map_stdPi_comp hgi] at h3
    exact ENNReal.mul_ne_top hC (h3 ▸ lintegral_det_rpow_fin h1 h0 k)

lemma lintegral_det_rpow {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (h1 : -1 < p)
    (h0 : p ≤ 0) : ∫⁻ x, ‖(Matrix.of fun i j => x (i, j)).det‖ₑ ^ p ∂(stdPi (ι × ι)) ≠ ∞ := by
  set e := (Fintype.equivFin ι).symm
  have h2 := lintegral_map (μ := stdPi (ι × ι)) (measurable_det_rpow (ι := Fin (Fintype.card ι))
    id p) (g := fun x => x ∘ fun q => (e q.1, e q.2)) (by fun_prop)
  rw [map_stdPi_comp fun a b h => by simpa [Prod.ext_iff] using h] at h2
  have h3 : ∀ x : ι × ι → ℝ, (Matrix.of fun i j => (x ∘ fun q => (e q.1, e q.2)) (id (i, j))).det =
      (Matrix.of fun i j => x (i, j)).det := fun x =>
    det_submatrix_equiv_self e (Matrix.of fun i j => x (i, j))
  simp_rw [h3] at h2
  rw [← h2]
  exact lintegral_det_rpow_fin h1 h0 _

/-! ### The laws of real degree -/

section Existence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma measurable_det_enorm_rpow (p : ℝ) :
    Measurable fun X : Matrix ι ι ℝ => ‖X.det‖ₑ ^ p := by
  have h : Continuous fun X : Matrix ι ι ℝ => X.det := by fun_prop
  exact h.measurable.enorm.pow_const p

lemma exists_isStandardWishart_near {ν : ℝ} (h1 : (Fintype.card ι : ℝ) - 1 < ν)
    (h2 : ν ≤ Fintype.card ι) : ∃ μ : Measure (Matrix ι ι ℝ), IsStandardWishart ν μ := by
  set p : ℝ := ν - Fintype.card ι with hp
  have hp1 : -1 < p := by linarith
  have hp0 : p ≤ 0 := by linarith
  set a : ℝ≥0∞ := ∫⁻ x, ‖(toMat x).det‖ₑ ^ p ∂(stdPi (ι × ι)) with ha
  have hatop : a ≠ ∞ := lintegral_det_rpow hp1 hp0
  have hdm : Measurable fun x : ι × ι → ℝ => ‖(toMat x).det‖ₑ ^ p :=
    (measurable_det_enorm_rpow p).comp continuous_toMat.measurable
  have hpos : ∀ x : ι × ι → ℝ, ‖(toMat x).det‖ₑ ^ p ≠ 0 := fun x h => by
    rcases ENNReal.rpow_eq_zero_iff.1 h with ⟨_, h4⟩ | ⟨h3, _⟩
    · linarith
    · exact enorm_ne_top h3
  have ha0 : a ≠ 0 := by
    rw [ha, Ne, lintegral_eq_zero_iff hdm]
    intro h
    obtain ⟨x, hx⟩ := h.exists
    exact hpos x hx
  have hc : Continuous fun x : ι × ι → ℝ => toMat x * (toMat x)ᵀ := by fun_prop
  set ρ : Measure (ι × ι → ℝ) :=
    a⁻¹ • (stdPi (ι × ι)).withDensity fun x => ‖(toMat x).det‖ₑ ^ p with hρ
  have hρ1 : IsProbabilityMeasure ρ := ⟨by
    rw [hρ, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      smul_eq_mul, ENNReal.inv_mul_cancel ha0 hatop]⟩
  refine ⟨ρ.map fun x => toMat x * (toMat x)ᵀ,
    (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).2 inferInstance, ?_,
    fun Θ hΘ hN => ?_⟩
  · rw [ae_map_iff hc.measurable.aemeasurable measurableSet_posSemidef]
    refine ae_of_all _ fun x => ?_
    simpa using posSemidef_self_mul_conjTranspose (toMat x)
  · have he : Measurable fun x : ι × ι → ℝ =>
        ENNReal.ofReal (Real.exp (Θ * (toMat x * (toMat x)ᵀ)).trace) :=
      ((continuous_exp_trace Θ).comp hc).measurable.ennreal_ofReal
    rw [lintegral_map (continuous_exp_trace Θ).measurable.ennreal_ofReal hc.measurable, hρ,
      lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hdm he]
    simp only [Pi.mul_apply]
    rw [lintegral_tilt hN (measurable_det_enorm_rpow p)]
    set R := CFC.sqrt (1 - (2 : ℝ) • Θ) with hR
    have hd : 0 < R.det := (posDef_sqrt hN).det_pos
    have hdN : (1 - (2 : ℝ) • Θ).det = R.det ^ (2 : ℝ) := by
      rw [← sqrt_mul_sqrt hN, ← hR, det_mul, Real.rpow_two, sq]
    have h3 : ∀ x : ι × ι → ℝ, ‖(R⁻¹ * toMat x).det‖ₑ ^ p =
        ENNReal.ofReal (R.det ^ (-p)) * ‖(toMat x).det‖ₑ ^ p := fun x => by
      rw [det_mul, enorm_mul, ENNReal.mul_rpow_of_ne_top enorm_ne_top enorm_ne_top,
        det_nonsing_inv, Ring.inverse_eq_inv, Real.enorm_of_nonneg (inv_pos.2 hd).le,
        ENNReal.ofReal_rpow_of_pos (inv_pos.2 hd), Real.inv_rpow hd.le, Real.rpow_neg hd.le]
    simp_rw [h3]
    rw [lintegral_const_mul _ hdm, ← ha, smul_eq_mul, mul_comm a⁻¹, mul_assoc, mul_assoc,
      ENNReal.mul_inv_cancel ha0 hatop, mul_one,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hN.det_pos.le _), hdN, ← Real.rpow_mul hd.le,
      ← Real.rpow_mul hd.le, ← Real.rpow_add hd]
    congr 2
    rw [hp]; ring

/-- For every natural number `k` there is a Wishart law of degree `k`. -/
theorem exists_isStandardWishart_nat (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    ∃ μ : Measure (Matrix ι ι ℝ), IsStandardWishart k μ := by
  have h := isStandardWishart_gaussian (isStdGaussian_infinitePi Unit ι (Fin k)) ()
  rw [Fintype.card_fin] at h
  exact ⟨_, h⟩

/-- For every real `ν > m - 1` there is a Wishart law of degree `ν` on the `m × m` matrices. -/
theorem exists_isStandardWishart_real {ν : ℝ} (h : (Fintype.card ι : ℝ) - 1 < ν) :
    ∃ μ : Measure (Matrix ι ι ℝ), IsStandardWishart ν μ := by
  rcases le_or_gt ν (Fintype.card ι) with h1 | h1
  · exact exists_isStandardWishart_near h h1
  · -- `ν = ν₀ + N` with `m - 1 < ν₀ ≤ m`
    set N := ⌈ν - Fintype.card ι⌉₊ with hN
    have h2 := Nat.le_ceil (ν - Fintype.card ι)
    have h3 := Nat.ceil_lt_add_one (by linarith : 0 ≤ ν - Fintype.card ι)
    obtain ⟨μ, hμ⟩ := exists_isStandardWishart_near (ι := ι) (ν := ν - N) (by linarith)
      (by linarith)
    obtain ⟨μ', hμ'⟩ := exists_isStandardWishart_nat ι N
    have h4 := hμ.add hμ'
    rw [sub_add_cancel] at h4
    exact ⟨_, h4⟩

end Existence

end ReadingTheResidual
