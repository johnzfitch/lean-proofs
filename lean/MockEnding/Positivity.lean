/-
"The Mock Ending Completed", Section 20.2 and 20.4: the reciprocal of the Laplace transform of the
sech kernel, and the Fourier formula for the quadratic form of the operator `S_α`.

The paper gives the formula for `α = 0`, equation (61), and reduces the general case to it with
`⟨S_α f, f⟩ = ⟨S_0(p_α f), p_α f⟩`, `p_α(t) = e^{-αt/2}`. Here both are one statement. The proof
puts the Fourier inversion formula for `φ_k` (library `RecencyTransport`) into the double integral
for `⟨S_α f, f⟩` and changes the order of integration.
-/
import CompletionMachine.TotalPositivity
import RecencyTransport.LimitSymbol

namespace MockEnding

open CompletionMachine MeasureTheory Set EichlerKernel Complex
open scoped RealInnerProductSpace ComplexConjugate

variable {k a b : ℝ}

/-- **Section 20.2**: for `k > 0` the function `Γ(k)/(Γ(k/2+z)Γ(k/2-z))` is entire, it is the
reciprocal of the Laplace transform of `φ_k(t) = (2cosh(t/2))^{-k}` for `|Re z| < k/2`, and its
zeros are the real numbers `-k/2 - n` and `k/2 + n` for `n = 0, 1, 2, …`. The value of `1/Γ` at a
pole of `Γ` is `0`. That the function is of Laguerre–Pólya type is not proved. -/
theorem inv_laplace (hk : 0 < k) :
    Differentiable ℂ (fun z => Gamma k * ((Gamma (k / 2 + z))⁻¹ * (Gamma (k / 2 - z))⁻¹)) ∧
    (∀ z : ℂ, |z.re| < k / 2 →
      (∫ t : ℝ, cexp (z * t) * (((2 * Real.cosh (t / 2)) ^ (-k) : ℝ) : ℂ))⁻¹ =
        Gamma k * ((Gamma (k / 2 + z))⁻¹ * (Gamma (k / 2 - z))⁻¹)) ∧
    ∀ z : ℂ, Gamma k * ((Gamma (k / 2 + z))⁻¹ * (Gamma (k / 2 - z))⁻¹) = 0 ↔
      ∃ n : ℕ, z = -(k / 2) - n ∨ z = k / 2 + n := by
  refine ⟨?_, fun z hz => ?_, fun z => ?_⟩
  · exact (differentiable_const _).mul
      ((differentiable_one_div_Gamma.comp ((differentiable_const _).add differentiable_id)).mul
        (differentiable_one_div_Gamma.comp ((differentiable_const _).sub differentiable_id)))
  · rw [(laplace_ptFun hk hz).2, inv_div, div_eq_mul_inv, mul_inv]
  · have h1 : Gamma k ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hk)
    rw [mul_eq_zero, or_iff_right h1, mul_eq_zero, inv_eq_zero, inv_eq_zero, Gamma_eq_zero_iff,
      Gamma_eq_zero_iff, ← exists_or]
    refine exists_congr fun n => or_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩
    · linear_combination h
    · linear_combination h
    · linear_combination -h
    · linear_combination -h

/-- A square integrable function on `[a,b]` times `e^{-αt/2}` is integrable. -/
lemma integrable_exp_mul (α : ℝ) (f : Lp ℝ 2 (lebI a b)) :
    Integrable (fun t => Real.exp (-α * t / 2) * f t) (lebI a b) := by
  have h1 : IntegrableOn (fun t => f t) (Ioc a b) := (Lp.memLp f).integrable one_le_two
  exact IntegrableOn.continuousOn_mul_of_subset (Continuous.continuousOn (by fun_prop)) h1
    isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self

/-- The function `φ̂_k(ξ) = |Γ(k/2+iξ)|²/Γ(k)` is integrable. -/
lemma integrable_symb (hk : 0 < k) : Integrable (symb k) := by
  have h : symb k = fun ξ => 2 * Real.pi * (Real.Gamma k)⁻¹ * RecencyTransport.dens k ξ := by
    funext ξ
    have := (Real.Gamma_pos_of_pos hk).ne'
    rw [RecencyTransport.dens_eq hk]
    field_simp
  rw [h]
  exact (RecencyTransport.integrable_dens hk).const_mul _

/-- Fourier inversion: `φ_k(u) = (1/2π) Re ∫ φ̂_k(ξ) e^{iξu} dξ`. The integral is real; this form is
all that is needed. -/
lemma ptFun_eq_re (hk : 0 < k) (u : ℝ) : ptFun k u =
    1 / (2 * Real.pi) * (∫ ξ : ℝ, (symb k ξ : ℂ) * cexp (((ξ * u : ℝ) : ℂ) * I)).re := by
  have h1 : Integrable fun ξ : ℝ => (symb k ξ : ℂ) * cexp (((ξ * u : ℝ) : ℂ) * I) := by
    refine (integrable_symb hk).ofReal.mul_bdd (c := 1)
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun ξ => ?_)
    rw [norm_exp_ofReal_mul_I]
  have h2 := reCLM.integral_comp_comm h1
  simp only [reCLM_apply] at h2
  have hG := (Real.Gamma_pos_of_pos hk).ne'
  have h3 : ∀ ξ : ℝ, ((symb k ξ : ℂ) * cexp (((ξ * u : ℝ) : ℂ) * I)).re =
      2 * Real.pi * (Real.Gamma k)⁻¹ * (RecencyTransport.dens k ξ * Real.cos (u * ξ)) := fun ξ => by
    rw [re_ofReal_mul, exp_ofReal_mul_I_re, RecencyTransport.dens_eq hk, mul_comm ξ u]
    field_simp
  rw [← h2]
  simp_rw [h3]
  rw [integral_const_mul, RecencyTransport.integral_dens_cos hk]
  field_simp

/-- **Section 20.4**, equation (61) and the sentence after it: for `f ∈ L²([a,b], dt)`, extended by
zero, `⟨S_α f, f⟩ = (1/2π) ∫ φ̂_k(ξ) |(p_α f)^(ξ)|² dξ` with `φ̂_k(ξ) = |Γ(k/2+iξ)|²/Γ(k) > 0` and
`p_α(t) = e^{-αt/2}`. For `α = 0` this is the formula of the paper. That the value is positive for
`f ≠ 0` is part of `deformed_operator`. -/
theorem form_fourier (hk : 0 < k) (α : ℝ) (f : Lp ℝ 2 (lebI a b)) :
    (∀ ξ : ℝ, 0 < ‖Gamma (k / 2 + ξ * I)‖ ^ 2 / Real.Gamma k) ∧
    ⟪deformS k α a b f, f⟫ = 1 / (2 * Real.pi) *
      ∫ ξ : ℝ, ‖Gamma (k / 2 + ξ * I)‖ ^ 2 / Real.Gamma k *
        ‖∫ t in Ioc a b, cexp (-(ξ * t) * I) * (Real.exp (-α * t / 2) * f t : ℝ)‖ ^ 2 := by
  refine ⟨symb_pos hk, ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => Real.exp (-α * t / 2) * f t := ⟨_, rfl⟩
  have hgi : Integrable g (lebI a b) := hg ▸ integrable_exp_mul α f
  have hgc : Integrable (fun t => (g t : ℂ)) (lebI a b) := hgi.ofReal
  -- the double integral
  have h1 : ⟪deformS k α a b f, f⟫ =
      ∫ t, ∫ s, g t * (ptFun k (t - s) * g s) ∂(lebI a b) ∂(lebI a b) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [deformS_ae (k := k) α f] with t ht
    rw [ht, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    have h2 : Real.exp (-(α * (t + s) / 2)) =
        Real.exp (-α * t / 2) * Real.exp (-α * s / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [defKer, hg, h2]
    change f t * (Real.exp (-α * t / 2) * Real.exp (-α * s / 2) * ptFun k (t - s) * f s) = _
    ring
  -- the integrand after Fourier inversion, on the product space
  let H : (ℝ × ℝ) × ℝ → ℂ := fun x =>
    ((g x.1.1 : ℂ) * (g x.1.2 : ℂ) * (symb k x.2 : ℂ)) *
      cexp (((x.2 * (x.1.1 - x.1.2) : ℝ) : ℂ) * I)
  have hHi : Integrable H (((lebI a b).prod (lebI a b)).prod volume) := by
    refine ((hgc.mul_prod hgc).mul_prod (integrable_symb hk).ofReal).mul_bdd (c := 1)
      ?_ (.of_forall fun x => ?_)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [norm_exp_ofReal_mul_I]
  have h2 : ∀ x : ℝ × ℝ, g x.1 * (ptFun k (x.1 - x.2) * g x.2) =
      1 / (2 * Real.pi) * (∫ ξ : ℝ, H (x, ξ)).re := by
    intro x
    have e : ∀ ξ, H (x, ξ) = ((g x.1 * g x.2 : ℝ) : ℂ) *
        ((symb k ξ : ℂ) * cexp (((ξ * (x.1 - x.2) : ℝ) : ℂ) * I)) := fun ξ => by
      simp only [H, ofReal_mul]
      ring
    simp_rw [e]
    rw [integral_const_mul, re_ofReal_mul, ptFun_eq_re hk]
    ring
  -- the integral over the product space for fixed `ξ`
  have h3 : ∀ ξ : ℝ, ∫ x, H (x, ξ) ∂((lebI a b).prod (lebI a b)) = ((symb k ξ *
      ‖∫ t in Ioc a b, cexp (-(ξ * t) * I) * (g t : ℝ)‖ ^ 2 : ℝ) : ℂ) := by
    intro ξ
    have e : ∀ x : ℝ × ℝ, H (x, ξ) = (symb k ξ : ℂ) *
        (conj (cexp (-(ξ * x.1) * I) * (g x.1 : ℂ)) * (cexp (-(ξ * x.2) * I) * (g x.2 : ℂ))) := by
      intro x
      have e1 : cexp (((ξ * (x.1 - x.2) : ℝ) : ℂ) * I) =
          cexp (ξ * x.1 * I) * cexp (-(ξ * x.2) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      simp only [H, e1, map_mul, conj_ofReal, ← exp_conj, map_neg, conj_I]
      rw [neg_mul_neg]
      ring
    simp_rw [e]
    rw [integral_const_mul, integral_prod_mul
      (fun t : ℝ => conj (cexp (-(ξ * t) * I) * (g t : ℂ)))
      fun s : ℝ => cexp (-(ξ * s) * I) * (g s : ℂ),
      integral_conj, conj_mul', ofReal_mul, ofReal_pow]
  have h5 := hHi.integral_prod_left
  have h4 : Integrable (fun x : ℝ × ℝ => g x.1 * (ptFun k (x.1 - x.2) * g x.2))
      ((lebI a b).prod (lebI a b)) :=
    (h5.re.const_mul (1 / (2 * Real.pi))).congr (.of_forall fun x => (h2 x).symm)
  have h6 := reCLM.integral_comp_comm h5
  simp only [reCLM_apply] at h6
  rw [h1, ← integral_prod _ h4]
  simp_rw [h2]
  rw [integral_const_mul, h6, integral_integral_swap hHi]
  simp_rw [h3]
  rw [integral_complex_ofReal, ofReal_re, hg]
  rfl

end MockEnding
