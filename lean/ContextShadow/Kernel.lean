/-
"Every Context Casts a Shadow", Theorem 4.3 and the text after it: strict positive definiteness of
the Eichler kernel `(y+y')^{-k}` and of the kernels `φ(y+y')` with `φ` a Laplace transform.

The paper treats the Eichler kernel by the Gamma integral and says that the same argument applies to
a completely monotone `φ` whose representing measure has infinite support. Here the general case is
proved first. If the quadratic form vanishes, a sum of `n` exponentials with distinct rates vanishes
at infinitely many points, and the nonvanishing of the determinants `det[e^{-y_i s_l}]`
(`EichlerKernel.exp_det_sign`) makes all coefficients zero. The Eichler kernel is the case of the
measure `t^{k-1} dt / Γ(k)`.
-/
import EichlerKernel.Determinants
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace ContextShadow

open MeasureTheory Set Filter Topology ComplexConjugate Matrix ComplexOrder

variable {n : Type*} [Fintype n]

/-- A sum of exponentials with distinct rates that vanishes on an infinite set is zero. -/
lemma exp_sum_eq_zero {y : n → ℝ} (hy : Function.Injective y) {a : n → ℂ} {Z : Set ℝ}
    (hZ : Z.Infinite) (h : ∀ t ∈ Z, ∑ i, a i * (Real.exp (-(y i * t)) : ℂ) = 0) : a = 0 := by
  classical
  set m := Fintype.card n
  set e₀ : Fin m ≃ n := (Fintype.equivFin n).symm
  set e : Fin m ≃ n := (Tuple.sort (y ∘ e₀)).trans e₀
  have he : StrictMono (y ∘ e) := by
    refine (Tuple.monotone_sort (y ∘ e₀)).strictMono_of_injective ?_
    exact (hy.comp e₀.injective).comp (Tuple.sort (y ∘ e₀)).injective
  obtain ⟨S, hS, hcard⟩ := hZ.exists_subset_card_eq m
  set s : Fin m → ℝ := fun l => S.orderEmbOfFin hcard l
  have hs : StrictMono s := (S.orderEmbOfFin hcard).strictMono
  have hsZ : ∀ l, s l ∈ Z := fun l => hS (S.orderEmbOfFin_mem hcard l)
  have hdet := EichlerKernel.exp_det_sign he hs
  set M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i l => Real.exp (-((y ∘ e) i * s l)) with hM
  have hM0 : M.det ≠ 0 := fun h0 => by rw [h0, mul_zero] at hdet; exact lt_irrefl _ hdet
  have hMc : (M.map (algebraMap ℝ ℂ)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simpa using hM0
  have h1 : (a ∘ e) ᵥ* M.map (algebraMap ℝ ℂ) = 0 := by
    funext l
    rw [Matrix.vecMul, dotProduct, Pi.zero_apply, ← h _ (hsZ l), ← e.sum_comp]
    simp [hM]
  have h2 := Matrix.eq_zero_of_vecMul_eq_zero hMc h1
  funext i
  have := congrFun h2 (e.symm i)
  simpa using this

lemma norm_sq_exp_sum (y : n → ℝ) (a : n → ℂ) (t : ℝ) :
    ((‖∑ i, a i * (Real.exp (-(y i * t)) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, a i * conj (a j) * ((Real.exp (-((y i + y j) * t)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, Complex.conj_ofReal, add_mul, neg_add, Real.exp_add, Complex.ofReal_mul]
  ring

lemma integrable_norm_sq_exp_sum {μ : Measure ℝ} {y : n → ℝ}
    (hint : ∀ i j, Integrable (fun t => Real.exp (-((y i + y j) * t))) μ) (a : n → ℂ) :
    Integrable (fun t => ‖∑ i, a i * (Real.exp (-(y i * t)) : ℂ)‖ ^ 2) μ := by
  have h1 : Integrable (fun t => ∑ i, ∑ j, a i * conj (a j) *
      ((Real.exp (-((y i + y j) * t)) : ℝ) : ℂ)) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hint i j).ofReal).const_mul _
  refine h1.re.congr (Eventually.of_forall fun t => ?_)
  simp only
  rw [← norm_sq_exp_sum]
  exact Complex.ofReal_re _

/-- The quadratic form of the kernel `φ(y+y')`, `φ(s) = ∫ e^{-ts} dμ(t)`, is
`∫ |Σ_i a_i e^{-y_i t}|² dμ(t)`. -/
theorem laplace_quadratic_form {μ : Measure ℝ} {y : n → ℝ}
    (hint : ∀ i j, Integrable (fun t => Real.exp (-((y i + y j) * t))) μ) (a : n → ℂ) :
    ∑ i, ∑ j, a i * conj (a j) * ((∫ t, Real.exp (-((y i + y j) * t)) ∂μ : ℝ) : ℂ) =
      ((∫ t, ‖∑ i, a i * (Real.exp (-(y i * t)) : ℂ)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hint' : ∀ i j, Integrable (fun t => a i * conj (a j) *
      ((Real.exp (-((y i + y j) * t)) : ℝ) : ℂ)) μ := fun i j => ((hint i j).ofReal).const_mul _
  rw [← integral_complex_ofReal]
  simp_rw [norm_sq_exp_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint' i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint' i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_complex_ofReal]

/-- **The text after Theorem 4.3.** Let `φ(s) = ∫ e^{-ts} dμ(t)` with a measure `μ` that is not
carried by a finite set. Then the kernel `φ(y+y')` is strictly positive definite: its matrix at
distinct points is positive definite over `ℂ`. -/
theorem laplace_posDef {n : Type*} [Finite n] {μ : Measure ℝ}
    (hμ : ∀ S : Set ℝ, S.Finite → μ Sᶜ ≠ 0) {y : n → ℝ}
    (hy : Function.Injective y)
    (hint : ∀ i j, Integrable (fun t => Real.exp (-((y i + y j) * t))) μ) :
    (Matrix.of fun i j => ((∫ t, Real.exp (-((y i + y j) * t)) ∂μ : ℝ) : ℂ)).PosDef := by
  classical
  have := Fintype.ofFinite n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, Complex.conj_ofReal, add_comm]
  have h1 : star x ⬝ᵥ ((Matrix.of fun i j =>
      ((∫ t, Real.exp (-((y i + y j) * t)) ∂μ : ℝ) : ℂ)) *ᵥ x) =
      ((∫ t, ‖∑ i, conj (x i) * (Real.exp (-(y i * t)) : ℂ)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← laplace_quadratic_form hint fun i => conj (x i)]
    simp only [dotProduct, mulVec, Finset.mul_sum, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
      Complex.conj_conj]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, Complex.zero_lt_real]
  have hint2 := integrable_norm_sq_exp_sum hint fun i => conj (x i)
  refine lt_of_le_of_ne (integral_nonneg fun t => by positivity) fun h0 => hx ?_
  have h3 := (integral_eq_zero_iff_of_nonneg (fun t => by positivity) hint2).1 h0.symm
  have h4 : {t : ℝ | ∑ i, conj (x i) * (Real.exp (-(y i * t)) : ℂ) = 0}.Infinite := by
    intro hfin
    refine hμ _ hfin ?_
    rw [EventuallyEq, ae_iff] at h3
    convert h3 using 3
    ext t
    simp
  have h5 := exp_sum_eq_zero hy h4 fun t ht => ht
  funext i
  simpa using congrFun h5 i

/-- The kernel `e^{-(y+y')}`, whose measure is a point mass, has a matrix of rank at most one. -/
theorem exp_kernel_rank_le (y : n → ℝ) :
    (Matrix.of fun i j => (Real.exp (-(y i + y j)) : ℂ)).rank ≤ 1 := by
  have h : (Matrix.of fun i j => (Real.exp (-(y i + y j)) : ℂ)) =
      Matrix.vecMulVec (fun i => (Real.exp (-y i) : ℂ)) fun j => (Real.exp (-y j) : ℂ) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.vecMulVec_apply]
    rw [neg_add, Real.exp_add, Complex.ofReal_mul]
  rw [h]
  exact Matrix.rank_vecMulVec_le _ _

/-- So some condition on the measure is needed: at two or more points the matrix of `e^{-(y+y')}` is
not positive definite. -/
theorem exp_kernel_not_posDef (y : n → ℝ) (hn : 1 < Fintype.card n) :
    ¬ (Matrix.of fun i j => (Real.exp (-(y i + y j)) : ℂ)).PosDef := by
  classical
  intro h
  have h1 := Matrix.rank_of_isUnit _ h.isUnit
  have h2 := exp_kernel_rank_le y
  omega

/-! ### The Eichler kernel -/

/-- The measure `t^{k-1} dt / Γ(k)` on the half-line. -/
noncomputable def gammaM (k : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun t => ENNReal.ofReal (t ^ (k - 1) / Real.Gamma k)

lemma measurable_gammaM_density (k : ℝ) :
    Measurable fun t : ℝ => ENNReal.ofReal (t ^ (k - 1) / Real.Gamma k) := by fun_prop

lemma integral_gammaM {k : ℝ} (hk : 0 < k) (f : ℝ → ℝ) :
    ∫ t, f t ∂gammaM k = (Real.Gamma k)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (k - 1) * f t := by
  rw [gammaM, integral_withDensity_eq_integral_toReal_smul (measurable_gammaM_density k)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht : 0 < t := ht
  have := Real.Gamma_pos_of_pos hk
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

/-- **The Gamma integral, equation (15)**: `(y+y')^{-k} = Γ(k)^{-1} ∫_0^∞ t^{k-1} e^{-yt} e^{-y't}
dt`, in the form of an integral against the measure `t^{k-1} dt / Γ(k)`. -/
theorem laplace_eichler {k : ℝ} (hk : 0 < k) {s : ℝ} (hs : 0 < s) :
    ∫ t, Real.exp (-(s * t)) ∂gammaM k = s ^ (-k) := by
  have hG := Real.Gamma_pos_of_pos hk
  rw [integral_gammaM hk, Real.integral_rpow_mul_exp_neg_mul_Ioi hk hs, one_div,
    Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, mul_comm, mul_assoc, mul_inv_cancel₀ hG.ne',
    mul_one]

lemma integrable_gammaM {k : ℝ} (hk : 0 < k) {s : ℝ} (hs : 0 < s) :
    Integrable (fun t => Real.exp (-(s * t))) (gammaM k) := by
  by_contra h
  have h1 := laplace_eichler hk hs
  rw [integral_undef h] at h1
  exact (Real.rpow_pos_of_pos hs (-k)).ne h1

lemma gammaM_compl_ne_zero {k : ℝ} (hk : 0 < k) {S : Set ℝ} (hS : S.Finite) :
    gammaM k Sᶜ ≠ 0 := by
  intro h
  have hG := Real.Gamma_pos_of_pos hk
  rw [gammaM, withDensity_apply_eq_zero (measurable_gammaM_density k),
    Measure.restrict_apply₀' measurableSet_Ioi.nullMeasurableSet] at h
  have h1 : Ioi (0 : ℝ) \ S ⊆
      {t | ENNReal.ofReal (t ^ (k - 1) / Real.Gamma k) ≠ 0} ∩ Sᶜ ∩ Ioi 0 := by
    intro t ht
    have ht0 : 0 < t := ht.1
    refine ⟨⟨?_, ht.2⟩, ht.1⟩
    simp only [mem_ofPred_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have h2 := measure_mono_null h1 h
  rw [measure_sdiff_null (hS.measure_zero _), Real.volume_Ioi] at h2
  exact ENNReal.top_ne_zero h2

/-- **Theorem 4.3.** For `k > 0` the kernel `(y+y')^{-k}` is strictly positive definite on the
positive half-line: its matrix at distinct points `y_i > 0` is positive definite, over `ℂ`. -/
theorem eichler_posDef {n : Type*} [Finite n] {k : ℝ} (hk : 0 < k) {y : n → ℝ}
    (hy : Function.Injective y) (hpos : ∀ i, 0 < y i) :
    (Matrix.of fun i j => (((y i + y j) ^ (-k) : ℝ) : ℂ)).PosDef := by
  have h := laplace_posDef (μ := gammaM k) (fun S hS => gammaM_compl_ne_zero hk hS) hy
    fun i j => integrable_gammaM hk (add_pos (hpos i) (hpos j))
  convert h using 4 with i j
  rw [laplace_eichler hk (add_pos (hpos i) (hpos j))]

/-- **Theorem 4.3**, as a sum: `Σ_{i,j} a_i conj(a_j) (y_i+y_j)^{-k}` is
`Γ(k)^{-1} ∫_0^∞ t^{k-1} |Σ_i a_i e^{-y_i t}|² dt`, and it is positive unless all `a_i` are zero. -/
theorem eichler_quadratic_form {k : ℝ} (hk : 0 < k) {y : n → ℝ} (hy : Function.Injective y)
    (hpos : ∀ i, 0 < y i) (a : n → ℂ) :
    ∑ i, ∑ j, a i * conj (a j) * (((y i + y j) ^ (-k) : ℝ) : ℂ) =
      (((Real.Gamma k)⁻¹ * ∫ t in Ioi (0 : ℝ),
        t ^ (k - 1) * ‖∑ i, a i * (Real.exp (-(y i * t)) : ℂ)‖ ^ 2 : ℝ) : ℂ) ∧
    (a ≠ 0 → 0 < (Real.Gamma k)⁻¹ * ∫ t in Ioi (0 : ℝ),
        t ^ (k - 1) * ‖∑ i, a i * (Real.exp (-(y i * t)) : ℂ)‖ ^ 2) := by
  have h1 : ∑ i, ∑ j, a i * conj (a j) * (((y i + y j) ^ (-k) : ℝ) : ℂ) =
      (((Real.Gamma k)⁻¹ * ∫ t in Ioi (0 : ℝ),
        t ^ (k - 1) * ‖∑ i, a i * (Real.exp (-(y i * t)) : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_gammaM hk, ← laplace_quadratic_form fun i j =>
      integrable_gammaM hk (add_pos (hpos i) (hpos j))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [laplace_eichler hk (add_pos (hpos i) (hpos j))]
  refine ⟨h1, fun ha => ?_⟩
  have h2 := (Matrix.posDef_iff_dotProduct_mulVec.1 (eichler_posDef hk hy hpos)).2
    (x := fun i => conj (a i)) fun h0 => ha (by
      funext i; simpa using congrFun h0 i)
  rw [← Complex.zero_lt_real, ← h1]
  convert h2 using 1
  simp only [dotProduct, mulVec, Finset.mul_sum, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
    Complex.conj_conj]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end ContextShadow
