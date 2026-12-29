/-
"How many points can a rotation separate?": the least eigenvalue of a real symmetric matrix, the
Toeplitz matrix of a measure, and the second formula of Lemma 2.2, which writes the quadratic form
of the Toeplitz matrix as the mean square of a trigonometric polynomial.

A measure on the circle is represented by a measure on `ℝ`. Only `cos (r x)` with an integer `r`
and `sin (x / 2) ^ 2` are ever integrated, and both are `2π`-periodic.
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace RotationSeparation

open MeasureTheory Polynomial Matrix Finset

/-! ### The least eigenvalue -/

/-- The least eigenvalue of a real symmetric matrix. -/
noncomputable def lamMin {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : ℝ := sInf (spectrum ℝ M)

variable {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}

lemma spectrum_finite (hM : M.IsHermitian) : (spectrum ℝ M).Finite := by
  rw [hM.spectrum_real_eq_range_eigenvalues]; exact Set.finite_range _

lemma spectrum_nonempty (hM : M.IsHermitian) (hk : 0 < k) : (spectrum ℝ M).Nonempty := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [hM.spectrum_real_eq_range_eigenvalues]; exact Set.range_nonempty _

/-- The least eigenvalue is an eigenvalue. -/
lemma lamMin_mem (hM : M.IsHermitian) (hk : 0 < k) : lamMin M ∈ spectrum ℝ M :=
  (spectrum_nonempty hM hk).csInf_mem (spectrum_finite hM)

/-- `a` is at most the least eigenvalue exactly when `a |c|² ≤ cᵀ M c` for all `c`. -/
lemma le_lamMin_iff (hM : M.IsHermitian) (hk : 0 < k) {a : ℝ} :
    a ≤ lamMin M ↔ ∀ c : Fin k → ℝ, a * (c ⬝ᵥ c) ≤ c ⬝ᵥ (M *ᵥ c) := by
  have hH : (M - algebraMap ℝ _ a).IsHermitian := by
    refine hM.sub ?_
    rw [Algebra.algebraMap_eq_smul_one]
    exact (isHermitian_one).smul (by simp [IsSelfAdjoint])
  have h1 : a ≤ lamMin M ↔ (M - algebraMap ℝ _ a).PosSemidef := by
    rw [posSemidef_iff_isHermitian_and_spectrum_nonneg, ← spectrum.sub_singleton_eq, lamMin,
      le_csInf_iff (spectrum_finite hM).bddBelow (spectrum_nonempty hM hk)]
    refine ⟨fun h => ⟨hH, ?_⟩, fun h b hb => ?_⟩
    · rintro _ ⟨b, hb, _, rfl, rfl⟩
      simpa using h b hb
    · have := h.2 (Set.sub_mem_sub hb (Set.mem_singleton a))
      simpa using this
  rw [h1, posSemidef_iff_dotProduct_mulVec, and_iff_right hH]
  refine forall_congr' fun c => ?_
  rw [sub_mulVec, dotProduct_sub, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, star_trivial, sub_nonneg]

lemma lamMin_mul_le (hM : M.IsHermitian) (hk : 0 < k) (c : Fin k → ℝ) :
    lamMin M * (c ⬝ᵥ c) ≤ c ⬝ᵥ (M *ᵥ c) := (le_lamMin_iff hM hk).1 le_rfl c

/-- The least eigenvalue is at most every diagonal entry. -/
lemma lamMin_le_diag (hM : M.IsHermitian) (i : Fin k) : lamMin M ≤ M i i := by
  have h := lamMin_mul_le hM i.pos (Pi.single i 1)
  simpa using h

/-- A least eigenvector: the minimum of the quadratic form is attained. -/
lemma exists_lamMin_vec (hM : M.IsHermitian) (hk : 0 < k) :
    ∃ c : Fin k → ℝ, c ≠ 0 ∧ M *ᵥ c = lamMin M • c := by
  have h := lamMin_mem hM hk
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at h
  obtain ⟨c, hc⟩ := h.exists_hasEigenvector
  exact ⟨c, hc.2, by simpa using hc.apply_eq_smul⟩

/-- The least eigenvalue is `1` only for matrices `M ≥ 1`; with a unit diagonal, `M = 1`. -/
lemma lamMin_one (hk : 0 < k) : lamMin (1 : Matrix (Fin k) (Fin k) ℝ) = 1 := by
  refine le_antisymm (by simpa using lamMin_le_diag isHermitian_one (⟨0, hk⟩ : Fin k)) ?_
  rw [le_lamMin_iff isHermitian_one hk]; intro c; simp

/-! ### The Toeplitz matrix of a measure -/

/-- `Toep_k(ν)`, with the entries `∫ cos ((i - j) x) dν`. -/
noncomputable def toep (k : ℕ) (ν : Measure ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => ∫ x, Real.cos (((i : ℝ) - j) * x) ∂ν

/-- The point `e^{ix}` of the unit circle. -/
noncomputable def circ (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

lemma norm_circ (x : ℝ) : ‖circ x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

lemma continuous_circ : Continuous circ := by unfold circ; fun_prop

lemma conj_circ (x : ℝ) : (starRingEnd ℂ) (circ x) = circ (-x) := by
  rw [circ, circ, ← Complex.exp_conj]; simp

lemma circ_pow (x : ℝ) (n : ℕ) : circ x ^ n = circ (n * x) := by
  rw [circ, circ, ← Complex.exp_nat_mul]; push_cast; ring_nf

lemma circ_add (x y : ℝ) : circ (x + y) = circ x * circ y := by
  rw [circ, circ, circ, ← Complex.exp_add]; push_cast; ring_nf

lemma circ_re (x : ℝ) : (circ x).re = Real.cos x := by
  rw [circ, Complex.exp_ofReal_mul_I_re]

lemma circ_im (x : ℝ) : (circ x).im = Real.sin x := by
  rw [circ, Complex.exp_ofReal_mul_I_im]

lemma circ_zero : circ 0 = 1 := by simp [circ]

lemma isHermitian_toep (k : ℕ) (ν : Measure ℝ) : (toep k ν).IsHermitian := by
  ext i j
  simp only [toep, conjTranspose_apply, of_apply, star_trivial]
  congr 1; ext x
  rw [← Real.cos_neg]; ring_nf

lemma toep_diag (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : Fin k) : toep k ν i i = 1 := by
  simp [toep]

lemma integrable_of_bdd {ν : Measure ℝ} [IsFiniteMeasure ν] {f : ℝ → ℝ} (hf : Continuous f)
    (C : ℝ) (h : ∀ x, |f x| ≤ C) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall h)

lemma integrable_cos_mul (ν : Measure ℝ) [IsFiniteMeasure ν] (r : ℝ) :
    Integrable (fun x => Real.cos (r * x)) ν :=
  integrable_of_bdd (by fun_prop) 1 fun x => Real.abs_cos_le_one _

/-- The trigonometric polynomial of a coefficient vector. -/
noncomputable def trig (c : Fin k → ℝ) (x : ℝ) : ℂ := ∑ l, (c l : ℂ) * circ x ^ (l : ℕ)

lemma normSq_trig (c : Fin k → ℝ) (x : ℝ) :
    ‖trig c x‖ ^ 2 = ∑ i, ∑ j, c i * c j * Real.cos (((i : ℝ) - j) * x) := by
  have h : ((‖trig c x‖ ^ 2 : ℝ) : ℂ) = trig c x * (starRingEnd ℂ) (trig c x) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : ‖trig c x‖ ^ 2 = (trig c x * (starRingEnd ℂ) (trig c x)).re := by
    rw [← h, Complex.ofReal_re]
  rw [h2, trig, map_sum, sum_mul_sum, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  have h3 : ((c i : ℂ) * circ x ^ (i : ℕ)) * (starRingEnd ℂ) ((c j : ℂ) * circ x ^ (j : ℕ)) =
      ((c i * c j : ℝ) : ℂ) * circ (((i : ℝ) - j) * x) := by
    rw [map_mul, Complex.conj_ofReal, map_pow, conj_circ, circ_pow, circ_pow]
    have : circ (((i : ℝ) - j) * x) = circ (i * x) * circ (j * -x) := by
      rw [← circ_add]; ring_nf
    rw [this]; push_cast; ring
  rw [h3, Complex.re_ofReal_mul, circ_re]

lemma continuous_trig (c : Fin k → ℝ) : Continuous (trig c) := by
  have := continuous_circ
  unfold trig; fun_prop

/-- **Lemma 2.2, second formula**: `cᵀ Toep(ν) c = ∫ |P_c(e^{iθ})|² dν`. -/
theorem quad_toep (ν : Measure ℝ) [IsFiniteMeasure ν] (c : Fin k → ℝ) :
    c ⬝ᵥ (toep k ν *ᵥ c) = ∫ x, ‖trig c x‖ ^ 2 ∂ν := by
  simp_rw [normSq_trig]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_cos_mul ν _).const_mul _]
  simp only [dotProduct, mulVec, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (integrable_cos_mul ν _).const_mul _]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  simp only [toep, of_apply]; ring

lemma lamMin_toep_nonneg (ν : Measure ℝ) [IsFiniteMeasure ν] (hk : 0 < k) :
    0 ≤ lamMin (toep k ν) := by
  rw [le_lamMin_iff (isHermitian_toep k ν) hk]
  intro c
  rw [quad_toep, zero_mul]
  exact integral_nonneg fun x => by positivity

lemma lamMin_toep_le_one (ν : Measure ℝ) [IsProbabilityMeasure ν] (hk : 0 < k) :
    lamMin (toep k ν) ≤ 1 := by
  rw [← toep_diag ν (⟨0, hk⟩ : Fin k)]
  exact lamMin_le_diag (isHermitian_toep k ν) _

/-! ### Complex coefficients and symmetric measures -/

/-- A measure on `ℝ` that is symmetric under `x ↦ -x`. -/
def IsSymm (ν : Measure ℝ) : Prop := ν.map Neg.neg = ν

lemma IsSymm.integral_neg {ν : Measure ℝ} (h : IsSymm ν) (f : ℝ → ℝ) :
    ∫ x, f (-x) ∂ν = ∫ x, f x ∂ν := by
  conv_rhs => rw [← h]
  exact (integral_map_equiv (MeasurableEquiv.neg ℝ) f).symm

/-- The trigonometric polynomial of a coefficient vector is a value of a polynomial. -/
lemma continuous_eval_circ (P : ℂ[X]) : Continuous fun x => ‖P.eval (circ x)‖ ^ 2 :=
  ((P.continuous.comp continuous_circ).norm).pow 2

lemma norm_eval_circ_le (P : ℂ[X]) (x : ℝ) : ‖P.eval (circ x)‖ ≤ ∑ l ∈ P.support, ‖P.coeff l‖ := by
  rw [eval_eq_sum, Polynomial.sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  rw [norm_mul, norm_pow, norm_circ, one_pow, mul_one]

lemma integrable_eval_circ (ν : Measure ℝ) [IsFiniteMeasure ν] (P : ℂ[X]) :
    Integrable (fun x => ‖P.eval (circ x)‖ ^ 2) ν := by
  refine integrable_of_bdd (continuous_eval_circ P) ((∑ l ∈ P.support, ‖P.coeff l‖) ^ 2) fun x => ?_
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_eval_circ_le P x) 2

/-- For a symmetric measure the bound `λ_min |c|² ≤ ∫ |P_c(e^{ix})|² dν` holds for complex
coefficients too. -/
theorem lamMin_mul_coeff_le {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : IsSymm ν) {m : ℕ}
    (P : ℂ[X]) (hP : P.natDegree ≤ m) :
    lamMin (toep (m + 1) ν) * ∑ l ∈ range (m + 1), ‖P.coeff l‖ ^ 2 ≤
      ∫ x, ‖P.eval (circ x)‖ ^ 2 ∂ν := by
  set a : Fin (m + 1) → ℝ := fun l => (P.coeff l).re with ha
  set b : Fin (m + 1) → ℝ := fun l => (P.coeff l).im with hb
  have hev : ∀ x, P.eval (circ x) = trig a x + Complex.I * trig b x := by
    intro x
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP), ← Fin.sum_univ_eq_sum_range
      (fun l => P.coeff l * circ x ^ l), trig, trig, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    conv_lhs => rw [← Complex.re_add_im (P.coeff l)]
    simp only [ha, hb]; ring
  have hneg : ∀ (c : Fin (m + 1) → ℝ) x, trig c (-x) = (starRingEnd ℂ) (trig c x) := by
    intro c x
    simp only [trig, map_sum, map_mul, Complex.conj_ofReal, map_pow, conj_circ]
  have hpar : ∀ x, ‖P.eval (circ x)‖ ^ 2 + ‖P.eval (circ (-x))‖ ^ 2 =
      2 * (‖trig a x‖ ^ 2 + ‖trig b x‖ ^ 2) := by
    intro x
    rw [hev, hev, hneg, hneg]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring
  have hia : Integrable (fun x => ‖trig a x‖ ^ 2) ν := by
    simp_rw [normSq_trig]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_cos_mul ν _).const_mul _
  have hib : Integrable (fun x => ‖trig b x‖ ^ 2) ν := by
    simp_rw [normSq_trig]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_cos_mul ν _).const_mul _
  have hP1 := integrable_eval_circ ν P
  have hP2 : Integrable (fun x => ‖P.eval (circ (-x))‖ ^ 2) ν := by
    have : (fun x => ‖P.eval (circ (-x))‖ ^ 2) =
        fun x => 2 * (‖trig a x‖ ^ 2 + ‖trig b x‖ ^ 2) - ‖P.eval (circ x)‖ ^ 2 := by
      ext x; linarith [hpar x]
    rw [this]; exact ((hia.add hib).const_mul 2).sub hP1
  have h2 : 2 * ∫ x, ‖P.eval (circ x)‖ ^ 2 ∂ν =
      2 * (a ⬝ᵥ (toep (m + 1) ν *ᵥ a) + b ⬝ᵥ (toep (m + 1) ν *ᵥ b)) := by
    rw [two_mul]
    nth_rewrite 2 [← hν.integral_neg fun x => ‖P.eval (circ x)‖ ^ 2]
    rw [← integral_add hP1 hP2, quad_toep, quad_toep, ← integral_add hia hib,
      ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall hpar)
  have h3 : ∑ l ∈ range (m + 1), ‖P.coeff l‖ ^ 2 = a ⬝ᵥ a + b ⬝ᵥ b := by
    rw [← Fin.sum_univ_eq_sum_range (fun l => ‖P.coeff l‖ ^ 2), dotProduct, dotProduct,
      ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h4 := lamMin_mul_le (isHermitian_toep (m + 1) ν) m.succ_pos a
  have h5 := lamMin_mul_le (isHermitian_toep (m + 1) ν) m.succ_pos b
  rw [h3]; nlinarith

/-- The polynomial with a given real coefficient vector. -/
noncomputable def polyOf (c : Fin k → ℝ) : ℂ[X] := ∑ l : Fin k, C (c l : ℂ) * X ^ (l : ℕ)

lemma polyOf_eval (c : Fin k → ℝ) (x : ℝ) : (polyOf c).eval (circ x) = trig c x := by
  simp [polyOf, trig, eval_finsetSum]

lemma polyOf_coeff (c : Fin k → ℝ) (l : Fin k) : (polyOf c).coeff l = c l := by
  simp only [polyOf, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [sum_eq_single l]
  · simp
  · intro j _ hj; rw [ite_eq_right]; exact fun h => hj (Fin.ext h.symm)
  · simp

lemma polyOf_natDegree {m : ℕ} (c : Fin (m + 1) → ℝ) : (polyOf c).natDegree ≤ m := by
  refine natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 l.2)

end RotationSeparation
