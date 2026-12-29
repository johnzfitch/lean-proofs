/-
"Shadow Tokens: Mathematical Proofs", Section 7.4, the last sentence: a lower bound for the
eigenvalues of the kernel operators. This file has the part that holds for every symmetric,
continuous, strictly totally positive kernel `K` on an interval.

Let `Ψ_n(t) = det[ψ_i(t_j)]_{i,j<n}`. By Andréief's identity `Ψ_n` is an eigenfunction of the kernel
`D_n(t, s) = det[K(t_i, s_j)]` on the `n`-tuples, with the eigenvalue `n! σ_0 ⋯ σ_{n-1}`, and
`D_n(t, s) Ψ_n(t) Ψ_n(s) ≥ 0`. So `|Ψ_n|` is a positive eigenfunction of `|D_n|`, and the Schur test
bounds the quadratic form of `|D_n|`. The form of `|D_{n+1}|` at the function `|Ψ_n(t_1, …, t_n)|`
of `(t_0, t_1, …, t_n)` therefore gives a lower bound for `σ_n` (`le_sigma_of_bordered`): if the
integral of `|D_{n+1}((τ, t), (ρ, s))|` over `τ` and `ρ` is at least `r |D_n(t, s)|` for all `t` and
`s`, then `r ≤ (n + 1) μ([a, b]) σ_n`.
-/
import EichlerKernel.Determinants

namespace ShadowTokens

open MeasureTheory Filter Topology Function EichlerKernel
open scoped InnerProductSpace ENNReal

variable {μ : Measure ℝ} {a b : ℝ} {K : ℝ → ℝ → ℝ} {σ : ℕ → ℝ} [SFinite μ] {ψ : ℕ → Lp ℝ 2 μ}

/-- `n!` times the product of the first `n` eigenvalues. -/
noncomputable def compoundEig (σ : ℕ → ℝ) (n : ℕ) : ℝ := n.factorial * ∏ i : Fin n, σ i

lemma compoundEig_pos (he : ∀ n, 0 < σ n) (n : ℕ) : 0 < compoundEig σ n :=
  mul_pos (by positivity) (Finset.prod_pos fun i _ => he i)

lemma compoundEig_succ (σ : ℕ → ℝ) (n : ℕ) :
    compoundEig σ (n + 1) = (n + 1) * σ n * compoundEig σ n := by
  rw [compoundEig, compoundEig, Fin.prod_univ_castSucc, Nat.factorial_succ]
  push_cast
  simp only [Fin.val_castSucc]
  ring

/-- `Ψ_n` is an eigenfunction of the compound kernel. -/
lemma integral_det_mul_detPsi (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (he : EigenSeq (intOp μ K) σ ψ) {n : ℕ} (t : Fin n → ℝ) :
    Integrable (fun s => (kmat K t s).det * detPsi μ K σ ψ s) (Measure.pi fun _ => μ) ∧
      ∫ s, (kmat K t s).det * detPsi μ K σ ψ s ∂(Measure.pi fun _ => μ) =
        compoundEig σ n * detPsi μ K σ ψ t := by
  have := hμ.finite
  obtain ⟨h1, h2⟩ := andreief (ν := μ) (fun i => K (t i))
    (fun j : Fin n => efun μ K (σ j) (ψ j)) fun i j =>
      hμ.integrable ((continuous_right hK (t i)).mul (continuous_efun hμ hK _ _))
  refine ⟨h1, h2.trans ?_⟩
  have h3 : (Matrix.of fun i j : Fin n => ∫ s, K (t i) s * efun μ K (σ j) (ψ j) s ∂μ) =
      Matrix.of fun i j : Fin n => σ j *
        (Matrix.of fun i j : Fin n => efun μ K (σ i) (ψ i) (t j)).transpose i j := by
    ext i j
    simp only [Matrix.of_apply, Matrix.transpose_apply]
    exact efun_eq (hμ.sqKer hK) (he.pos j).ne' (he.eig j) (t i)
  rw [h3, Matrix.det_mul_row, Matrix.det_transpose, compoundEig, detPsi, mul_assoc]

/-- `∫ Ψ_n² = n!`. -/
lemma integral_detPsi_sq (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (he : EigenSeq (intOp μ K) σ ψ) (n : ℕ) :
    Integrable (fun s : Fin n → ℝ => detPsi μ K σ ψ s ^ 2) (Measure.pi fun _ => μ) ∧
      ∫ s : Fin n → ℝ, detPsi μ K σ ψ s ^ 2 ∂(Measure.pi fun _ => μ) = n.factorial := by
  have := hμ.finite
  obtain ⟨h1, h2⟩ := andreief (ν := μ) (fun i : Fin n => efun μ K (σ i) (ψ i))
    (fun j : Fin n => efun μ K (σ j) (ψ j)) fun i j =>
      hμ.integrable ((continuous_efun hμ hK _ _).mul (continuous_efun hμ hK _ _))
  have h3 : (Matrix.of fun i j : Fin n => ∫ s, efun μ K (σ i) (ψ i) s *
      efun μ K (σ j) (ψ j) s ∂μ) = 1 := by
    ext i j
    rw [Matrix.of_apply, Matrix.one_apply]
    have h4 := he.inner_eq i j
    rw [inner_eq_integral] at h4
    simp only [Fin.ext_iff]
    rw [← h4]
    refine integral_congr_ae ?_
    filter_upwards [efun_ae (hμ.sqKer hK) (he.pos i).ne' (he.eig i),
      efun_ae (hμ.sqKer hK) (he.pos j).ne' (he.eig j)] with s h5 h6
    rw [h5, h6]
  rw [h3, Matrix.det_one, mul_one] at h2
  simp_rw [sq]
  exact ⟨h1, h2⟩

omit [SFinite μ] in
lemma ae_mem_pi [SigmaFinite μ] (hμ : IntervalMeasure μ a b) (n : ℕ) :
    ∀ᵐ s : Fin n → ℝ ∂(Measure.pi fun _ => μ), ∀ i, s i ∈ Set.Icc a b := by
  rw [ae_all_iff]
  exact fun i => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => μ) (i := i)).eventually
    hμ.ae_mem

/-- The compound kernel has the sign of `Ψ_n(t) Ψ_n(s)`, and `Ψ_n(t) ≠ 0` if the points are
different. -/
lemma det_mul_detPsi_nonneg (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hs : ∀ t s, K t s = K s t) (h : STP (Set.Icc a b) K) (he : EigenSeq (intOp μ K) σ ψ) {n : ℕ}
    {t : Fin n → ℝ} (ht : ∀ i, t i ∈ Set.Icc a b) :
    (∀ s : Fin n → ℝ, (∀ i, s i ∈ Set.Icc a b) →
      0 ≤ (kmat K t s).det * (detPsi μ K σ ψ t * detPsi μ K σ ψ s)) ∧
      (Injective t → detPsi μ K σ ψ t ≠ 0) := by
  obtain ⟨ε, hε, hpos⟩ := exists_detPsi_pos hμ hK hs h he n
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  -- the determinants change by the sign of a permutation of the points
  have hperm : ∀ (x : Fin n → ℝ) (τ : Equiv.Perm (Fin n)), detPsi μ K σ ψ (x ∘ τ) =
      ((Equiv.Perm.sign τ : ℤ) : ℝ) * detPsi μ K σ ψ x := fun x τ =>
    Matrix.det_permute' τ (Matrix.of fun i j : Fin n => efun μ K (σ i) (ψ i) (x j))
  have hperm2 : ∀ (x y : Fin n → ℝ) (τ : Equiv.Perm (Fin n)), (kmat K x (y ∘ τ)).det =
      ((Equiv.Perm.sign τ : ℤ) : ℝ) * (kmat K x y).det := fun x y τ =>
    Matrix.det_permute' τ (kmat K x y)
  have hperm1 : ∀ (x y : Fin n → ℝ) (τ : Equiv.Perm (Fin n)), (kmat K (x ∘ τ) y).det =
      ((Equiv.Perm.sign τ : ℤ) : ℝ) * (kmat K x y).det := fun x y τ =>
    Matrix.det_permute τ (kmat K x y)
  have hsgn : ∀ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : ℝ) *
      ((Equiv.Perm.sign τ : ℤ) : ℝ) = 1 := fun τ => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  have hsort : ∀ x : Fin n → ℝ, Injective x → StrictMono (x ∘ Tuple.sort x) := fun x hx =>
    (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
  have hzero : ∀ x : Fin n → ℝ, ¬ Injective x → detPsi μ K σ ψ x = 0 := by
    intro x hx
    simp only [Injective, not_forall] at hx
    obtain ⟨i, j, hij, hne⟩ := hx
    exact Matrix.det_zero_of_column_eq hne fun k => by simp [hij]
  refine ⟨fun s hsS => ?_, fun hi h0 => ?_⟩
  · by_cases hi : Injective t
    · by_cases hj : Injective s
      · have h1 := hpos _ (hsort t hi) fun i => ht _
        have h2 := hpos _ (hsort s hj) fun i => hsS _
        have h3 := h n (t ∘ Tuple.sort t) (s ∘ Tuple.sort s) (fun i => ht _) (fun i => hsS _)
          (hsort t hi) (hsort s hj)
        have h4 := mul_pos h3 (mul_pos h1 h2)
        rw [hperm, hperm, hperm1, hperm2] at h4
        refine h4.le.trans (le_of_eq ?_)
        linear_combination ((kmat K t s).det * (detPsi μ K σ ψ t * detPsi μ K σ ψ s)) *
          (((Equiv.Perm.sign (Tuple.sort t) : ℤ) : ℝ) * ((Equiv.Perm.sign (Tuple.sort t) : ℤ) : ℝ) *
            (((Equiv.Perm.sign (Tuple.sort s) : ℤ) : ℝ) *
              ((Equiv.Perm.sign (Tuple.sort s) : ℤ) : ℝ)) * hεε + hsgn (Tuple.sort t) *
            (((Equiv.Perm.sign (Tuple.sort s) : ℤ) : ℝ) *
              ((Equiv.Perm.sign (Tuple.sort s) : ℤ) : ℝ)) + hsgn (Tuple.sort s))
      · rw [hzero s hj, mul_zero, mul_zero]
    · rw [hzero t hi, zero_mul, mul_zero]
  · have h1 := hpos _ (hsort t hi) fun i => ht _
    rw [hperm, h0, mul_zero, mul_zero] at h1
    exact h1.false

/-- `|Ψ_n|` is an eigenfunction of the absolute value of the compound kernel. -/
lemma lintegral_det_mul_detPsi (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hs : ∀ t s, K t s = K s t) (h : STP (Set.Icc a b) K) (he : EigenSeq (intOp μ K) σ ψ) {n : ℕ}
    {t : Fin n → ℝ} (ht : ∀ i, t i ∈ Set.Icc a b) (hi : Injective t) :
    ∫⁻ s, ‖(kmat K t s).det‖ₑ * ‖detPsi μ K σ ψ s‖ₑ ∂(Measure.pi fun _ => μ) =
      ENNReal.ofReal (compoundEig σ n) * ‖detPsi μ K σ ψ t‖ₑ := by
  have := hμ.finite
  obtain ⟨h1, h2⟩ := integral_det_mul_detPsi hμ hK he t
  obtain ⟨h3, h4⟩ := det_mul_detPsi_nonneg hμ hK hs h he ht
  have h4 := h4 hi
  have h5 : ‖detPsi μ K σ ψ t‖ₑ ≠ 0 := by simpa using h4
  rw [← ENNReal.mul_left_inj h5 enorm_ne_top, ← lintegral_mul_const' _ _ enorm_ne_top]
  have h6 : ∫⁻ s, ‖(kmat K t s).det‖ₑ * ‖detPsi μ K σ ψ s‖ₑ * ‖detPsi μ K σ ψ t‖ₑ
      ∂(Measure.pi fun _ => μ) = ∫⁻ s, ENNReal.ofReal
        ((kmat K t s).det * detPsi μ K σ ψ s * detPsi μ K σ ψ t) ∂(Measure.pi fun _ => μ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_pi hμ n] with s hsS
    rw [← enorm_mul, ← enorm_mul, Real.enorm_of_nonneg]
    calc (0 : ℝ) ≤ _ := h3 s hsS
      _ = _ := by ring
  rw [h6, ← ofReal_integral_eq_lintegral_ofReal (h1.mul_const _) ((ae_mem_pi hμ n).mono
    fun s hsS => (h3 s hsS).trans (le_of_eq (by ring))), integral_mul_const, h2, mul_assoc,
    ENNReal.ofReal_mul (compoundEig_pos he.pos n).le, mul_assoc, ← enorm_mul,
    Real.enorm_of_nonneg (mul_self_nonneg _)]

/-- The Schur test: if a nonnegative symmetric kernel has a positive function `H` with
`∫ A(x, y) H(y) dy ≤ E H(x)`, then its quadratic form is at most `E ‖F‖²`. -/
lemma schur_lintegral {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    {A : α → α → ℝ≥0∞} (hA : Measurable (uncurry A)) (hs : ∀ x y, A x y = A y x) {H : α → ℝ≥0∞}
    (hH : Measurable H) (h0 : ∀ᵐ x ∂ν, H x ≠ 0) (ht : ∀ x, H x ≠ ∞) {E : ℝ≥0∞}
    (hE : ∀ᵐ x ∂ν, ∫⁻ y, A x y * H y ∂ν ≤ E * H x) {F : α → ℝ≥0∞} (hF : Measurable F)
    (hFt : ∀ x, F x ≠ ∞) :
    ∫⁻ x, ∫⁻ y, A x y * (F x * F y) ∂ν ∂ν ≤ E * ∫⁻ x, F x ^ 2 ∂ν := by
  let G : α → α → ℝ≥0∞ := fun x y => A x y * H y * (F x ^ 2 * (H x)⁻¹)
  have hGm : Measurable (uncurry G) :=
    (hA.mul (hH.comp measurable_snd)).mul
      (((hF.comp measurable_fst).pow_const 2).mul (hH.comp measurable_fst).inv)
  have hG : ∫⁻ x, ∫⁻ y, G x y ∂ν ∂ν ≤ E * ∫⁻ x, F x ^ 2 ∂ν := by
    rw [← lintegral_const_mul _ (hF.pow_const 2)]
    refine lintegral_mono_ae ?_
    filter_upwards [h0, hE] with x hx hEx
    have h1 : ∫⁻ y, G x y ∂ν = (∫⁻ y, A x y * H y ∂ν) * (F x ^ 2 * (H x)⁻¹) :=
      lintegral_mul_const _ ((hA.comp measurable_prodMk_left).mul hH)
    rw [h1]
    calc (∫⁻ y, A x y * H y ∂ν) * (F x ^ 2 * (H x)⁻¹) ≤ E * H x * (F x ^ 2 * (H x)⁻¹) := by gcongr
      _ = E * F x ^ 2 * (H x * (H x)⁻¹) := by ring
      _ = E * F x ^ 2 := by rw [ENNReal.mul_inv_cancel hx (ht x), mul_one]
  have hG' : ∫⁻ x, ∫⁻ y, G y x ∂ν ∂ν = ∫⁻ x, ∫⁻ y, G x y ∂ν ∂ν :=
    lintegral_lintegral_swap (hGm.comp measurable_swap).aemeasurable
  have h2 : 2 * ∫⁻ x, ∫⁻ y, A x y * (F x * F y) ∂ν ∂ν ≤ 2 * (E * ∫⁻ x, F x ^ 2 ∂ν) := by
    calc 2 * ∫⁻ x, ∫⁻ y, A x y * (F x * F y) ∂ν ∂ν
        = ∫⁻ x, ∫⁻ y, 2 * (A x y * (F x * F y)) ∂ν ∂ν := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
          simp_rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      _ ≤ ∫⁻ x, ∫⁻ y, (G x y + G y x) ∂ν ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [h0] with x hx
          refine lintegral_mono_ae ?_
          filter_upwards [h0] with y hy
          have h3 : 2 * (F x * F y) ≤ H y * (F x ^ 2 * (H x)⁻¹) + H x * (F y ^ 2 * (H y)⁻¹) := by
            lift F to α → NNReal using hFt
            lift H to α → NNReal using ht
            have hx' : (H x : NNReal) ≠ 0 := by simpa using hx
            have hy' : (H y : NNReal) ≠ 0 := by simpa using hy
            beta_reduce
            rw [← ENNReal.coe_inv hx', ← ENNReal.coe_inv hy']
            norm_cast
            rw [← NNReal.coe_le_coe]
            push_cast
            have h4 : 0 < (H x : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hx')
            have h5 : 0 < (H y : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hy')
            have h6 : (H y : ℝ) * ((F x : ℝ) ^ 2 * (H x : ℝ)⁻¹) +
                (H x : ℝ) * ((F y : ℝ) ^ 2 * (H y : ℝ)⁻¹) - 2 * ((F x : ℝ) * F y) =
                (H y * F x - H x * F y) ^ 2 / (H x * H y) := by
              field_simp
              ring
            have h7 : 0 ≤ ((H y : ℝ) * F x - H x * F y) ^ 2 / (H x * H y) := by positivity
            linarith
          calc 2 * (A x y * (F x * F y)) = A x y * (2 * (F x * F y)) := by ring
            _ ≤ A x y * (H y * (F x ^ 2 * (H x)⁻¹) + H x * (F y ^ 2 * (H y)⁻¹)) := by gcongr
            _ = G x y + G y x := by simp only [G]; rw [hs y x]; ring
      _ = ∫⁻ x, ∫⁻ y, G x y ∂ν ∂ν + ∫⁻ x, ∫⁻ y, G y x ∂ν ∂ν := by
          have h8 : Measurable fun x => ∫⁻ y, G x y ∂ν := hGm.lintegral_prod_right'
          rw [← lintegral_add_left h8]
          exact lintegral_congr fun x => lintegral_add_left (hGm.comp measurable_prodMk_left) _
      _ ≤ 2 * (E * ∫⁻ x, F x ^ 2 ∂ν) := by
          rw [hG', ← two_mul]
          gcongr
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2

/-- An integral over the `(n + 1)`-tuples, first over the first point. -/
lemma lintegral_pi_succ [SigmaFinite μ] {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ T, f T ∂(Measure.pi fun _ => μ) =
      ∫⁻ t : Fin n → ℝ, ∫⁻ τ, f (Fin.cons τ t) ∂μ ∂(Measure.pi fun _ => μ) := by
  have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  have h2 := lintegral_prod_symm' (μ := μ) (ν := Measure.pi fun _ : Fin n => μ) _
    (hf.comp h1.measurable)
  rw [← h1.lintegral_comp hf]
  refine h2.trans (lintegral_congr fun t => lintegral_congr fun τ => congrArg f ?_)
  exact Fin.insertNth_zero' τ t

/-- The lower bound for the eigenvalue `σ_n` through the determinants of order `n` and `n + 1`. -/
theorem le_sigma_of_bordered [NullSingletonClass μ] (hμ : IntervalMeasure μ a b)
    (hK : Continuous (uncurry K)) (hs : ∀ t s, K t s = K s t) (h : STP (Set.Icc a b) K)
    (he : EigenSeq (intOp μ K) σ ψ) (n : ℕ) {r : ℝ}
    (hr : ∀ t s : Fin n → ℝ, (∀ i, t i ∈ Set.Icc a b) → (∀ i, s i ∈ Set.Icc a b) →
      ENNReal.ofReal r * ‖(kmat K t s).det‖ₑ ≤
        ∫⁻ τ, ∫⁻ ρ, ‖(kmat K (Fin.cons τ t : Fin (n + 1) → ℝ) (Fin.cons ρ s)).det‖ₑ ∂μ ∂μ) :
    r ≤ (n + 1) * μ.real Set.univ * σ n := by
  have := hμ.finite
  set Ψ : (Fin n → ℝ) → ℝ≥0∞ := fun t => ‖detPsi μ K σ ψ t‖ₑ with hΨ
  have hΨm : Measurable Ψ := (continuous_detPsi hμ hK n).measurable.enorm
  have hdm : ∀ m : ℕ, Continuous (uncurry fun T S : Fin m → ℝ => (kmat K T S).det) := fun m =>
    Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
      (show Continuous fun p : (Fin m → ℝ) × (Fin m → ℝ) => uncurry K (p.1 i, p.2 j) from
        hK.comp (((continuous_apply i).comp continuous_fst).prodMk
          ((continuous_apply j).comp continuous_snd))))
  set A : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun T S => ‖(kmat K T S).det‖ₑ with hAdef
  have hAm : Measurable (uncurry A) := (hdm (n + 1)).measurable.enorm
  have htail : Measurable fun T : Fin (n + 1) → ℝ => Ψ (Fin.tail T) :=
    hΨm.comp (measurable_pi_iff.2 fun i => measurable_pi_apply i.succ)
  -- the Schur test for the kernel of order `n + 1`
  have h1 := schur_lintegral (ν := Measure.pi fun _ : Fin (n + 1) => μ) hAm
    (fun T S => by
      simp only [hAdef]
      rw [← Matrix.det_transpose]
      congr 2
      ext i j
      exact hs _ _)
    (H := fun T => ‖detPsi μ K σ ψ T‖ₑ) (continuous_detPsi hμ hK (n + 1)).measurable.enorm
    (by
      filter_upwards [ae_mem_pi hμ (n + 1), ae_injective (ν := μ) (n := n + 1)] with T hT hi
      simpa using (det_mul_detPsi_nonneg hμ hK hs h he hT).2 hi)
    (fun T => enorm_ne_top) (E := ENNReal.ofReal (compoundEig σ (n + 1)))
    (by
      filter_upwards [ae_mem_pi hμ (n + 1), ae_injective (ν := μ) (n := n + 1)] with T hT hi
      exact (lintegral_det_mul_detPsi hμ hK hs h he hT hi).le)
    htail (fun T => enorm_ne_top)
  -- the square integral of the test function
  have h2 : ∫⁻ t, Ψ t ^ 2 ∂(Measure.pi fun _ : Fin n => μ) = n.factorial := by
    obtain ⟨h3, h4⟩ := integral_detPsi_sq hμ hK he n
    have h5 := ofReal_integral_eq_lintegral_ofReal h3 (Eventually.of_forall fun s => sq_nonneg _)
    rw [h4, ENNReal.ofReal_natCast] at h5
    rw [h5]
    refine lintegral_congr fun t => ?_
    rw [hΨ, ← enorm_pow, Real.enorm_of_nonneg (sq_nonneg _)]
  have h3 : ∫⁻ T : Fin (n + 1) → ℝ, Ψ (Fin.tail T) ^ 2 ∂(Measure.pi fun _ => μ) =
      μ Set.univ * n.factorial := by
    rw [lintegral_pi_succ (htail.pow_const 2)]
    simp only [Fin.tail_cons, lintegral_const]
    rw [lintegral_mul_const _ (hΨm.pow_const 2), h2, mul_comm]
  -- the form from below
  have h4 : ENNReal.ofReal r * (ENNReal.ofReal (compoundEig σ n) * n.factorial) ≤
      ∫⁻ T, ∫⁻ S, A T S * (Ψ (Fin.tail T) * Ψ (Fin.tail S)) ∂(Measure.pi fun _ => μ)
        ∂(Measure.pi fun _ => μ) := by
    have hm1 : Measurable (uncurry fun T S : Fin (n + 1) → ℝ =>
        A T S * (Ψ (Fin.tail T) * Ψ (Fin.tail S))) :=
      hAm.mul ((htail.comp measurable_fst).mul (htail.comp measurable_snd))
    have hm2 : Measurable fun T : Fin (n + 1) → ℝ => ∫⁻ S, A T S *
        (Ψ (Fin.tail T) * Ψ (Fin.tail S)) ∂(Measure.pi fun _ => μ) := hm1.lintegral_prod_right'
    rw [lintegral_pi_succ hm2, ← h2]
    simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_mem_pi hμ n, ae_injective (ν := μ) (n := n)] with t ht hi
    have e1 : ENNReal.ofReal r * (ENNReal.ofReal (compoundEig σ n) * Ψ t ^ 2) =
        ∫⁻ s, ENNReal.ofReal r * ‖(kmat K t s).det‖ₑ * (Ψ t * Ψ s) ∂(Measure.pi fun _ => μ) := by
      have e2 := lintegral_det_mul_detPsi hμ hK hs h he ht hi
      calc ENNReal.ofReal r * (ENNReal.ofReal (compoundEig σ n) * Ψ t ^ 2)
          = ENNReal.ofReal r * Ψ t * (ENNReal.ofReal (compoundEig σ n) * Ψ t) := by ring
        _ = _ := by
            rw [hΨ, ← e2, ← lintegral_const_mul' _ _
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top)]
            exact lintegral_congr fun s => by ring
    rw [e1]
    have e3 : ∫⁻ τ, ∫⁻ S, A (Fin.cons τ t) S * (Ψ (Fin.tail (Fin.cons τ t : Fin (n + 1) → ℝ)) *
        Ψ (Fin.tail S)) ∂(Measure.pi fun _ => μ) ∂μ =
        ∫⁻ s, ∫⁻ τ, ∫⁻ ρ, A (Fin.cons τ t) (Fin.cons ρ s) * (Ψ t * Ψ s) ∂μ ∂μ
          ∂(Measure.pi fun _ => μ) := by
      have hcons : Measurable fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ) := by
        refine measurable_pi_iff.2 fun i => Fin.cases ?_ (fun j => ?_) i
        · simpa using measurable_fst
        · simp only [Fin.cons_succ]
          exact (measurable_pi_apply j).comp measurable_snd
      have hm3 : Measurable fun q : (ℝ × (Fin n → ℝ)) × ℝ =>
          A (Fin.cons q.1.1 t) (Fin.cons q.2 q.1.2) * (Ψ t * Ψ q.1.2) := by
        have e4 := hAm.comp ((hcons.comp (measurable_fst.fst.prodMk
          (measurable_const (a := t)))).prodMk (hcons.comp ((measurable_snd (α := ℝ × (Fin n → ℝ))
            (β := ℝ)).prodMk measurable_fst.snd)))
        have e5 : Measurable fun q : (ℝ × (Fin n → ℝ)) × ℝ => Ψ t * Ψ q.1.2 :=
          (hΨm.comp measurable_fst.snd).const_mul (Ψ t)
        exact e4.mul e5
      have hm4 : Measurable fun q : ℝ × (Fin n → ℝ) =>
          ∫⁻ ρ, A (Fin.cons q.1 t) (Fin.cons ρ q.2) * (Ψ t * Ψ q.2) ∂μ := hm3.lintegral_prod_right'
      refine Eq.trans (lintegral_congr fun τ => ?_) (lintegral_lintegral_swap (μ := μ)
        (ν := Measure.pi fun _ : Fin n => μ) (f := fun τ s => ∫⁻ ρ, A (Fin.cons τ t)
          (Fin.cons ρ s) * (Ψ t * Ψ s) ∂μ) hm4.aemeasurable)
      rw [lintegral_pi_succ]
      · simp only [Fin.tail_cons]
      · exact (hAm.comp measurable_prodMk_left).mul (measurable_const.mul htail)
    rw [e3]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_mem_pi hμ n] with s hsS
    calc ENNReal.ofReal r * ‖(kmat K t s).det‖ₑ * (Ψ t * Ψ s)
        ≤ (∫⁻ τ, ∫⁻ ρ, A (Fin.cons τ t) (Fin.cons ρ s) ∂μ ∂μ) * (Ψ t * Ψ s) := by
          gcongr
          exact hr t s ht hsS
      _ = _ := by
          have hc : Ψ t * Ψ s ≠ ∞ := ENNReal.mul_ne_top enorm_ne_top enorm_ne_top
          simp_rw [← lintegral_mul_const' _ _ hc]
  have h5 := h4.trans h1
  rw [h3, compoundEig_succ] at h5
  -- back to real numbers
  have hE := compoundEig_pos he.pos n
  have hn : (0 : ℝ) < n.factorial := by positivity
  have h6 : ENNReal.ofReal (r * (compoundEig σ n * n.factorial)) ≤
      ENNReal.ofReal ((n + 1) * μ.real Set.univ * σ n * (compoundEig σ n * n.factorial)) := by
    rw [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_mul hE.le, ENNReal.ofReal_natCast]
    refine h5.trans (le_of_eq ?_)
    rw [← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_natCast n.factorial,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by
        have := he.pos n
        positivity)]
    congr 1
    ring
  rw [ENNReal.ofReal_le_ofReal_iff (by have := he.pos n; positivity)] at h6
  exact le_of_mul_le_mul_right h6 (by positivity)

end ShadowTokens
