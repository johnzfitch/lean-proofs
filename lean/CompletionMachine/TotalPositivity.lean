/-
"Ramanujan's Completion Machine", Section 16, the measure-deformation family on an interval: the
Laplace transform of `(2cosh(t/2))^{-k}` (Lemma 16.18), strict total positivity (Lemma 16.19),
positive definiteness (Lemma 16.20), the hierarchy of the eigenvalues (Theorem 16.21) and of the
fidelities (Corollary 16.22).

Most of the work is done in the library `EichlerKernel`, which proves the theorem of Gantmacher and
Krein for continuous symmetric strictly totally positive kernels. The statements are written here
for the operators of the paper. For Lemma 16.18 the paper refers to Schoenberg's characterization of
Pólya frequency functions. Here the minors are nonnegative because they are the determinants of
Lemma 16.19. For Lemma 16.20 the paper uses Plancherel's formula, and here the form is a sum over
the eigenfunctions with positive eigenvalues.
-/
import EichlerKernel.Balanced
import MeasureDeformation.Threshold
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

namespace CompletionMachine

open MeasureTheory Set EichlerKernel Complex
open scoped RealInnerProductSpace

variable {k a b : ℝ}

/-! ### Lemma 16.18 -/

lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable fun t : ℝ => Real.exp (-c * |t|) := by
  refine ((integrable_ptFun (k := 2 * c) (by linarith)).const_mul (2 ^ (2 * c))).mono'
    (by fun_prop) (.of_forall fun t => ?_)
  have h1 : 2 * Real.cosh (t / 2) ≤ 2 * Real.exp (|t| / 2) := by
    rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero, two_mul]
    gcongr
    · exact le_abs_self t
    · rw [← neg_div]; gcongr; exact neg_le_abs t
  have h2 := Real.rpow_le_rpow_of_nonpos (two_cosh_pos (t / 2)) h1 (by linarith : -(2 * c) ≤ 0)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ptFun]
  calc Real.exp (-c * |t|) = 2 ^ (2 * c) * (2 * Real.exp (|t| / 2)) ^ (-(2 * c)) := by
        rw [Real.mul_rpow two_pos.le (Real.exp_nonneg _), ← mul_assoc, ← Real.rpow_add two_pos,
          add_neg_cancel, Real.rpow_zero, one_mul, ← Real.exp_mul]
        congr 1; ring
    _ ≤ _ := by gcongr

lemma integrable_exp_ptFun (hk : 0 < k) {z : ℂ} (hz : |z.re| < k / 2) :
    Integrable fun t : ℝ => cexp (z * t) * (ptFun k t : ℂ) := by
  have hc : 0 < k / 2 - |z.re| := by linarith
  have h1 := integrable_exp_neg_mul_abs hc
  refine h1.mono' ?_ (.of_forall fun t => ?_)
  · exact ((by fun_prop : Continuous fun t : ℝ => cexp (z * t)).mul
      (continuous_ofReal.comp (continuous_ptFun k))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (ptFun_pos k t).le,
      re_mul_ofReal]
    calc _ ≤ Real.exp (|z.re| * |t|) * Real.exp (-(k / 2) * |t|) :=
          mul_le_mul (Real.exp_le_exp.2 ((le_abs_self _).trans (abs_mul _ _).le))
            (ptFun_le_exp hk.le t) (ptFun_pos k t).le (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- **Lemma 16.18**, the bilateral Laplace transform: for `|Re z| < k/2` the integral
`∫ e^{zt} (2cosh(t/2))^{-k} dt` converges absolutely and is `Γ(k/2+z) Γ(k/2-z) / Γ(k)`. -/
theorem laplace_ptFun (hk : 0 < k) {z : ℂ} (hz : |z.re| < k / 2) :
    Integrable (fun t : ℝ => cexp (z * t) * (((2 * Real.cosh (t / 2)) ^ (-k) : ℝ) : ℂ)) ∧
      ∫ t : ℝ, cexp (z * t) * (((2 * Real.cosh (t / 2)) ^ (-k) : ℝ) : ℂ) =
        Gamma (k / 2 + z) * Gamma (k / 2 - z) / Gamma k := by
  refine ⟨integrable_exp_ptFun hk hz, ?_⟩
  have h := MeasureDeformation.symbol_continued (k := k) (ξ := z * I) (by simpa using hz)
  have h1 : z * I * I = -z := by rw [mul_assoc, I_mul_I, mul_neg_one]
  rw [MeasureDeformation.symbC, h1, sub_neg_eq_add, ← sub_eq_add_neg] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change cexp (z * t) * (ptFun k t : ℂ) = ptFun k t * cexp (-(z * I * t) * I)
  rw [mul_comm, show -(z * I * t) * I = -(z * I * I) * t by ring, h1, neg_neg]

/-- The entire function `Γ(k) / (Γ(k/2+z) Γ(k/2-z))`. -/
noncomputable def recipSymbol (k : ℝ) (z : ℂ) : ℂ :=
  Gamma k * ((Gamma (k / 2 + z))⁻¹ * (Gamma (k / 2 - z))⁻¹)

/-- **Lemma 16.18**, the reciprocal of the transform: it extends to the entire function
`recipSymbol k`, whose zeros are exactly the real points `±(k/2 + n)`, `n = 0, 1, 2, …`. -/
theorem recipSymbol_spec (hk : 0 < k) :
    (∀ z : ℂ, |z.re| < k / 2 → recipSymbol k z =
      (∫ t : ℝ, cexp (z * t) * (((2 * Real.cosh (t / 2)) ^ (-k) : ℝ) : ℂ))⁻¹) ∧
    Differentiable ℂ (recipSymbol k) ∧
    ∀ z, recipSymbol k z = 0 ↔ ∃ n : ℕ, z = (k / 2 + n : ℝ) ∨ z = -(k / 2 + n : ℝ) := by
  refine ⟨fun z hz => ?_, ?_, fun z => ?_⟩
  · rw [(laplace_ptFun hk hz).2, inv_div, recipSymbol, ← mul_inv]
    exact (div_eq_mul_inv _ _).symm
  · have h1 : Differentiable ℂ fun z : ℂ => (Gamma (k / 2 + z))⁻¹ :=
      Complex.differentiable_one_div_Gamma.comp
        (by fun_prop : Differentiable ℂ fun z : ℂ => k / 2 + z)
    have h2 : Differentiable ℂ fun z : ℂ => (Gamma (k / 2 - z))⁻¹ :=
      Complex.differentiable_one_div_Gamma.comp
        (by fun_prop : Differentiable ℂ fun z : ℂ => k / 2 - z)
    exact (h1.mul h2).const_mul _
  · have h5 : Gamma (k : ℂ) ≠ 0 := by
      rw [Complex.Gamma_ofReal]; exact ofReal_ne_zero.2 (Real.Gamma_pos_of_pos hk).ne'
    rw [recipSymbol, mul_eq_zero, or_iff_right h5, mul_eq_zero, inv_eq_zero, inv_eq_zero,
      Complex.Gamma_eq_zero_iff, Complex.Gamma_eq_zero_iff, ← exists_or]
    refine exists_congr fun n => ?_
    push_cast
    constructor
    · rintro (h | h)
      · right; linear_combination h
      · left; linear_combination -h
    · rintro (h | h)
      · right; linear_combination -h
      · left; linear_combination h

/-- Pólya frequency functions of infinite order in the sense of Schoenberg: measurable functions,
nonzero at two points or more, for which all determinants `det φ(x_i - y_j)` with increasing `x` and
`y` are nonnegative. -/
structure IsPFInfty (φ : ℝ → ℝ) : Prop where
  measurable : Measurable φ
  two_points : ∃ x y, x ≠ y ∧ φ x ≠ 0 ∧ φ y ≠ 0
  minors : ∀ (n : ℕ) (x y : Fin n → ℝ), StrictMono x → StrictMono y →
    0 ≤ (Matrix.of fun i j => φ (x i - y j)).det

/-- **Lemma 16.18** (Schoenberg condition for `sech^k`), last statement: `(2cosh(t/2))^{-k}` is a
Pólya frequency function of infinite order. The determinants are even positive. -/
theorem isPFInfty_sech (hk : 0 < k) : IsPFInfty fun t => (2 * Real.cosh (t / 2)) ^ (-k) :=
  ⟨(continuous_ptFun k).measurable,
    ⟨0, 1, zero_ne_one, (ptFun_pos k 0).ne', (ptFun_pos k 1).ne'⟩, fun n x y hx hy =>
    (stp_ptKer hk n x y (fun _ => mem_univ _) (fun _ => mem_univ _) hx hy).le⟩

/-! ### Lemma 16.19 -/

/-- The kernel `K_{k,α}(t,s) = e^{-α(t+s)/2} (2cosh((t-s)/2))^{-k}` of `S_α`. -/
noncomputable def defKer (k α t s : ℝ) : ℝ :=
  Real.exp (-(α * (t + s) / 2)) * (2 * Real.cosh ((t - s) / 2)) ^ (-k)

lemma defKer_eq (k α : ℝ) : defKer k α = aKer k α := by
  funext t s
  rw [defKer, aKer, ptKer, mul_right_comm, ← Real.exp_add]
  congr 2; ring

/-- **Lemma 16.19** (Strict total positivity of `K_{k,α}`). For `k > 0`, every real `α` and all
increasing `t_1 < ⋯ < t_n`, `s_1 < ⋯ < s_n` the determinant `det K_{k,α}(t_i, s_j)` is positive. The
points are not restricted to an interval. -/
theorem defKer_det_pos (hk : 0 < k) (α : ℝ) {n : ℕ} {t s : Fin n → ℝ} (ht : StrictMono t)
    (hs : StrictMono s) : 0 < (Matrix.of fun i j => defKer k α (t i) (s j)).det := by
  rw [defKer_eq]
  exact stp_aKer hk α n t s (fun _ => mem_univ _) (fun _ => mem_univ _) ht hs

/-! ### The operators -/

/-- The operator `T_α` on `L²([a,b], e^{-αt} dt)`,
`(T_α f)(t) = ∫_a^b (2cosh((t-s)/2))^{-k} f(s) e^{-αs} ds`. -/
noncomputable def deformOp (k α a b : ℝ) : Lp ℝ 2 (measA α a b) →L[ℝ] Lp ℝ 2 (measA α a b) :=
  opA k α a b

/-- `T_α` is the integral operator of the definition, for almost every `t`. -/
theorem deformOp_ae (hab : a < b) (α : ℝ) (f : Lp ℝ 2 (measA α a b)) :
    deformOp k α a b f =ᵐ[measA α a b]
      fun t => ∫ s in Ioc a b, (2 * Real.cosh ((t - s) / 2)) ^ (-k) * f s * Real.exp (-α * s) :=
  opA_ae hab f

/-- The operator `S_α` on `L²([a,b], dt)` with the kernel `K_{k,α}`. -/
noncomputable def deformS (k α a b : ℝ) : Lp ℝ 2 (lebI a b) →L[ℝ] Lp ℝ 2 (lebI a b) := Top k α a b

/-- `S_α` is the integral operator with the kernel `K_{k,α}`, for almost every `t`. -/
theorem deformS_ae (α : ℝ) (f : Lp ℝ 2 (lebI a b)) :
    deformS k α a b f =ᵐ[lebI a b] fun t => ∫ s in Ioc a b, defKer k α t s * f s := by
  rw [defKer_eq]; exact Top_ae f

/-- Step 1 of the proof of Theorem 16.21: the unitary map `(U_α f)(t) = e^{-αt/2} f(t)` carries
`T_α` to `S_α`. -/
theorem deformOp_unitary (k α : ℝ) (hab : a < b) :
    ∃ U : Lp ℝ 2 (measA α a b) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI a b),
      (∀ f, U f =ᵐ[lebI a b] fun t => Real.exp (-α * t / 2) * f t) ∧
      ∀ f, U (deformOp k α a b f) = deformS k α a b (U f) := opA_unitary k α hab

/-- **Lemma 16.20** (Positive definiteness of `S_α`): `⟨S_α f, f⟩ > 0` for every nonzero
`f ∈ L²([a,b], dt)`. -/
theorem deformS_pos (hk : 0 < k) (hab : a < b) (α : ℝ) {f : Lp ℝ 2 (lebI a b)} (hf : f ≠ 0) :
    0 < ⟪deformS k α a b f, f⟫ := Top_inner_pos hk hab α hf

/-! ### Theorem 16.21 and Corollary 16.22 -/

/-- **Theorem 16.21** (Total-positivity hierarchy theorem). Let `k > 0`, `a < b` and `α ∈ ℝ`. The
operator `T_α` on `L²([a,b], e^{-αt} dt)` is compact, self-adjoint and positive. There is an
orthonormal sequence of eigenfunctions `ψ_n` with eigenvalues `σ_0 > σ_1 > σ_2 > ⋯ > 0`. Every
eigenvalue of `T_α` is one of the `σ_n`, and every eigenfunction of `σ_n` is a multiple of `ψ_n`.
The continuous representative of `ψ_n` has exactly `n` zeros in `[a,b]`, all of them in `(a,b)`, and
it changes its sign at each of them (`HasNodes`). -/
theorem deformOp_hierarchy (hk : 0 < k) (hab : a < b) (α : ℝ) :
    (IsCompactOperator (deformOp k α a b) ∧ (deformOp k α a b).IsSymmetric ∧
      ∀ u, u ≠ 0 → 0 < ⟪deformOp k α a b u, u⟫) ∧
    ∃ (σ : ℕ → ℝ) (ψ : ℕ → Lp ℝ 2 (measA α a b)), Orthonormal ℝ ψ ∧
      (∀ n, deformOp k α a b (ψ n) = σ n • ψ n) ∧ StrictAnti σ ∧ (∀ n, 0 < σ n) ∧
      (∀ l, (∃ u ≠ 0, deformOp k α a b u = l • u) ↔ ∃ n, l = σ n) ∧
      (∀ n u, deformOp k α a b u = σ n • u → ∃ c : ℝ, u = c • ψ n) ∧
      ∀ n, ∃ f : ℝ → ℝ, Continuous f ∧ ψ n =ᵐ[measA α a b] f ∧ HasNodes f a b n := by
  have hc := opA_compact hk α hab
  refine ⟨hc, ?_⟩
  obtain ⟨ψ, he⟩ := exists_eigenSeq_opA hk hab α
  obtain ⟨-, h1, h2, h3, -⟩ := opA_hierarchy hk hab he
  refine ⟨_, ψ, he.orth, he.eig, h1, h2, fun l => ⟨?_, ?_⟩, fun n u hu =>
    ⟨_, he.eq_smul_of_eigen hc.2.1 h1 hu⟩, fun n => ⟨_, continuous_efun
      (intervalMeasure_measA α hab) (continuous_ptKer k) _ (ψ n),
        efun_ae (sqKer_measA k α hab) (h2 n).ne' (he.eig n), h3 n⟩⟩
  · rintro ⟨u, hu, hl⟩
    refine he.exists_eq hc.1 hc.2.1 ?_ hu hl
    rintro rfl
    have := hc.2.2 u hu
    rw [show opA k α a b u = (0 : ℝ) • u from hl, zero_smul, inner_zero_left] at this
    exact lt_irrefl _ this
  · rintro ⟨n, rfl⟩
    exact ⟨ψ n, he.orth.ne_zero n, he.eig n⟩

/-- **Corollary 16.22** (Fidelity hierarchy across `α`). For every list `σ_0 ≥ σ_1 ≥ ⋯ > 0` of the
eigenvalues of `T_α` as in Theorem 16.21 and every `λ > 0`, the fidelities `F_n = σ_n / (σ_n + λ)`
satisfy `F_0 > F_1 > F_2 > ⋯`. -/
theorem deformOp_fidelity (hk : 0 < k) (hab : a < b) (α : ℝ) {σ : ℕ → ℝ}
    {ψ : ℕ → Lp ℝ 2 (measA α a b)} (he : EigenSeq (deformOp k α a b) σ ψ) {lam : ℝ}
    (hl : 0 < lam) : StrictAnti fun n => σ n / (σ n + lam) :=
  (opA_hierarchy hk hab he).2.2.2.2 lam hl

/-- The list in Corollary 16.22 exists and is unique: it is `sigma k α a b`. -/
theorem deformOp_eigenSeq (hk : 0 < k) (hab : a < b) (α : ℝ) :
    (∃ ψ, EigenSeq (deformOp k α a b) (sigma k α a b) ψ) ∧
      ∀ σ ψ, EigenSeq (deformOp k α a b) σ ψ → σ = sigma k α a b :=
  ⟨exists_eigenSeq_opA hk hab α, fun _ _ he => (opA_hierarchy hk hab he).1⟩

end CompletionMachine
