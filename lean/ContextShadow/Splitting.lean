/-
"Every Context Casts a Shadow", Proposition 7.4: the period cocycle of a cusp form `g` is a
coboundary only if `g = 0`.

The paper cites the Eichler-Shimura isomorphism for integer `k ≤ 0` and the theorem of Knopp and
Mawi for real weights. The proof here uses neither. If `P_γ = p|_k γ - p` with a holomorphic
function `p` of polynomial growth, then `p` is a mock modular form with shadow `g`. The product `H
= (p + g*) g` has the transformation law of weight two and `∂H/∂τ̄ = -(i/2) y^{-k} |g|²`, and it
tends to zero at the cusps, because `g` decays exponentially and `p + g*` grows at most
polynomially. By `vanishing` it follows that `g = 0`.
-/
import ContextShadow.CosetSum
import ContextShadow.HarmonicMaass
import ContextShadow.PeriodPolynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace ContextShadow

open Complex MeasureTheory Set Filter Topology ComplexConjugate MatrixGroups
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-- Polynomial growth, the condition of Knopp and Mawi: `|p(τ)| ≤ K (|τ|^ρ + (Im τ)^{-σ})` on the
upper half-plane, with constants `K, ρ, σ ≥ 0`. -/
def PolyGrowth (p : ℂ → ℂ) : Prop := ∃ K ρ σ : ℝ, 0 ≤ K ∧ 0 ≤ ρ ∧ 0 ≤ σ ∧
  ∀ τ : ℂ, 0 < τ.im → ‖p τ‖ ≤ K * (‖τ‖ ^ ρ + τ.im ^ (-σ))

variable {k : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {f g p : ℂ → ℂ}

/-! ### Growth near a cusp -/

/-- `|cτ+d|` lies between `(M(2+|τ|))⁻¹` and `M(2+|τ|)`, for `Im τ ≥ 1`. -/
lemma den_bounds (A : SL(2, ℤ)) : ∃ M : ℝ, 1 ≤ M ∧ ∀ τ : ℂ, 1 ≤ τ.im →
    1 ≤ ‖den A τ‖ ∧ ‖den A τ‖ ≤ M * (2 + ‖τ‖) ∧ ‖act A τ‖ ≤ M * (2 + ‖τ‖) := by
  refine ⟨1 + |(A 0 0 : ℝ)| + |(A 0 1 : ℝ)| + |(A 1 0 : ℝ)| + |(A 1 1 : ℝ)|, by
    linarith [abs_nonneg (A 0 0 : ℝ), abs_nonneg (A 0 1 : ℝ), abs_nonneg (A 1 0 : ℝ),
      abs_nonneg (A 1 1 : ℝ)], fun τ hτ => ?_⟩
  set M := 1 + |(A 0 0 : ℝ)| + |(A 0 1 : ℝ)| + |(A 1 0 : ℝ)| + |(A 1 1 : ℝ)| with hM
  have a0 := abs_nonneg (A 0 0 : ℝ)
  have b0 := abs_nonneg (A 0 1 : ℝ)
  have c0 := abs_nonneg (A 1 0 : ℝ)
  have d0 := abs_nonneg (A 1 1 : ℝ)
  have ht := norm_nonneg τ
  have hlin : ∀ a b : ℤ, |(a : ℝ)| ≤ M → |(b : ℝ)| ≤ M →
      ‖(a : ℂ) * τ + b‖ ≤ M * (2 + ‖τ‖) := by
    intro a b ha hb
    calc ‖(a : ℂ) * τ + b‖ ≤ ‖(a : ℂ) * τ‖ + ‖(b : ℂ)‖ := norm_add_le _ _
      _ = |(a : ℝ)| * ‖τ‖ + |(b : ℝ)| := by
          rw [norm_mul, norm_intCast, norm_intCast]
      _ ≤ M * ‖τ‖ + M := by gcongr
      _ ≤ M * (2 + ‖τ‖) := by nlinarith
  have h1 : 1 ≤ ‖den A τ‖ := by
    by_cases hc : A 1 0 = 0
    · have h2 := A.det_coe
      rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at h2
      have h3 : |A 1 1| = 1 := by
        have h4 := congrArg abs h2
        rw [abs_mul, abs_one] at h4
        exact Int.eq_one_of_mul_eq_one_left (abs_nonneg _) h4
      have h5 : |(A 1 1 : ℝ)| = 1 := by exact_mod_cast h3
      rw [den, hc]
      simp only [Int.cast_zero, zero_mul, zero_add, norm_intCast]
      exact h5.ge
    · have h2 : (1 : ℝ) ≤ |(A 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc
      calc (1 : ℝ) ≤ |(A 1 0 : ℝ)| * |τ.im| := by
            rw [abs_of_pos (zero_lt_one.trans_le hτ)]; nlinarith
        _ = |(den A τ).im| := by rw [den_im, abs_mul]
        _ ≤ ‖den A τ‖ := abs_im_le_norm _
  refine ⟨h1, hlin _ _ (by linarith) (by linarith), ?_⟩
  rw [act, norm_div]
  refine (div_le_self (norm_nonneg _) h1).trans ?_
  exact hlin _ _ (by linarith) (by linarith)

/-- A holomorphic function of polynomial growth grows at most polynomially at every cusp. -/
lemma PolyGrowth.atCusp (hp : PolyGrowth p) (k : ℝ) (A : SL(2, ℤ)) :
    ∃ C n : ℝ, 0 ≤ C ∧ 0 ≤ n ∧ ∀ τ : ℂ, 1 ≤ τ.im → ‖atCusp k p A τ‖ ≤ C * (2 + ‖τ‖) ^ n := by
  obtain ⟨K, ρ, σ, hK, hρ, hσ, hp⟩ := hp
  obtain ⟨M, hM, h1⟩ := den_bounds A
  refine ⟨2 * K * M ^ (|k| + ρ + 2 * σ), |k| + ρ + 2 * σ, by positivity, by positivity,
    fun τ hτ => ?_⟩
  obtain ⟨h2, h3, h4⟩ := h1 τ hτ
  have hτ0 : 0 < τ.im := zero_lt_one.trans_le hτ
  set X := M * (2 + ‖τ‖) with hX
  have hX1 : 1 ≤ X := h2.trans h3
  have e1 : ‖den A τ ^ (-(k : ℂ))‖ ≤ X ^ |k| := by
    have h5 : ‖den A τ ^ (-(k : ℂ))‖ = ‖den A τ‖ ^ (-k) * Real.exp (arg (den A τ) * 0) := by
      rw [norm_cpow_of_ne_zero (den_ne_zero A hτ0.ne')]
      simp
    rw [h5, mul_zero, Real.exp_zero, mul_one]
    calc ‖den A τ‖ ^ (-k) ≤ ‖den A τ‖ ^ |k| :=
          Real.rpow_le_rpow_of_exponent_le h2 (neg_le_abs k)
      _ ≤ X ^ |k| := Real.rpow_le_rpow (norm_nonneg _) h3 (abs_nonneg k)
  have e2 : ‖p (act A τ)‖ ≤ 2 * K * X ^ (ρ + 2 * σ) := by
    refine (hp _ (act_im_pos A hτ0)).trans ?_
    have h5 : ‖act A τ‖ ^ ρ ≤ X ^ (ρ + 2 * σ) :=
      (Real.rpow_le_rpow (norm_nonneg _) h4 hρ).trans
        (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
    have h6 : (act A τ).im ^ (-σ) ≤ X ^ (ρ + 2 * σ) := by
      have h7 : (X ^ 2)⁻¹ ≤ (act A τ).im := by
        rw [act_im, normSq_eq_norm_sq, inv_eq_one_div]
        exact div_le_div₀ hτ0.le hτ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) h3 2)
      calc (act A τ).im ^ (-σ) ≤ ((X ^ 2)⁻¹) ^ (-σ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h7 (by linarith)
        _ = X ^ (2 * σ) := by
            rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
              ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    calc K * (‖act A τ‖ ^ ρ + (act A τ).im ^ (-σ)) ≤
          K * (X ^ (ρ + 2 * σ) + X ^ (ρ + 2 * σ)) := by gcongr
      _ = _ := by ring
  rw [ContextShadow.atCusp, norm_mul]
  calc _ ≤ X ^ |k| * (2 * K * X ^ (ρ + 2 * σ)) := by gcongr
    _ = 2 * K * X ^ (|k| + ρ + 2 * σ) := by
        rw [add_assoc |k|, Real.rpow_add (by linarith) |k|]; ring
    _ = _ := by rw [hX, Real.mul_rpow (by linarith) (by positivity)]; ring

/-- The cocycle integral of a shadow grows at most polynomially. -/
lemma cocycle_growth {g₁ : ℂ → ℂ} (A : SL(2, ℤ)) (h : ShadowDecay k g) (h₁ : ShadowDecay k g₁)
    (hlaw : ShadowLaw k 1 A g g₁) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℂ, 1 ≤ τ.im →
      ‖cocycle k g₁ A τ‖ ≤ C * (2 + ‖τ‖) ^ |k| := by
  by_cases hc : A 1 0 = 0
  · exact ⟨0, le_rfl, fun τ _ => by simp [cocycle, hc]⟩
  set a : ℂ := ((A 1 1 / A 1 0 : ℝ) : ℂ) with ha
  have hint : IntegrableOn (fun s : ℝ => form k g₁ I (a + s * I)) (Ioi 0) :=
    integrableOn_form_cusp h h₁ (by simp) hlaw hc (by simp)
  refine ⟨‖ck k‖ * ∫ s in Ioi (0 : ℝ), ‖form k g₁ I (a + s * I)‖,
    mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _), fun τ hτ => ?_⟩
  rw [cocycle, ite_eq_right hc, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [rayInt, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hint.norm.mul_const _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs => ?_)
  have hs : 0 < s := hs
  set z : ℂ := a + s * I with hz
  have him : ∀ w : ℂ, 1 ≤ w.im → 1 ≤ ‖z + w‖ := fun w hw => by
    refine le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm (z + w)))
    have : (z + w).im = s + w.im := by simp [hz, ha]
    rw [this]; linarith
  have h1 := him τ hτ
  have h2 := him I (by simp)
  have hT := norm_nonneg τ
  have h3 : ‖τ - I‖ ≤ ‖τ‖ + 1 := by simpa using norm_sub_le τ I
  have h4 : ‖z + τ‖ ≤ (2 + ‖τ‖) * ‖z + I‖ := by
    have : ‖z + τ‖ ≤ ‖z + I‖ + ‖τ - I‖ := by
      refine le_trans (le_of_eq ?_) (norm_add_le _ _); congr 1; ring
    nlinarith
  have h5 : ‖z + I‖ ≤ (2 + ‖τ‖) * ‖z + τ‖ := by
    have : ‖z + I‖ ≤ ‖z + τ‖ + ‖τ - I‖ := by
      refine le_trans (le_of_eq ?_) (norm_sub_le _ _); congr 1; ring
    nlinarith
  have h6 : ∀ w : ℂ, 1 ≤ ‖z + w‖ → ‖(z + w) ^ (-(k : ℂ))‖ = ‖z + w‖ ^ (-k) := fun w hw => by
    rw [← ofReal_neg, norm_cpow_real]
  rw [form, form, norm_mul, norm_mul, norm_mul, norm_I, mul_one, h6 τ h1, h6 I h2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [mul_comm]
  exact rpow_neg_le_of_comparable (by linarith) (by linarith)
    (by rw [div_le_iff₀' (by linarith)]; exact h5) h4

/-! ### The product of the completion and the shadow -/

/-- For a mock modular form `p` of polynomial growth the function `(p + g*) g` tends to zero at
every cusp. -/
lemma completion_mul_shadow_small [Γ.FiniteIndex]
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hp : PolyGrowth p) (A : SL(2, ℤ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ x ∈ Icc (-(1 / 2)) (1 / 2 : ℝ), ∀ s, R₀ ≤ s →
      ‖slash₂ (fun τ => completion k p g τ * g τ) A (arcMap (x, s))‖ ≤ ε := by
  have h := hc.toIsModular.shadowDecay (k := k) (.inl hc)
  have h₁ := hc.toIsModular.shadowDecay_atCusp (k := k) (.inl hc) A
  set g₁ := atCusp (2 - k) g A with hg₁
  have hlaw : ShadowLaw k 1 A g g₁ := by
    intro w hw
    have h1 := den_ne_zero A hw.ne'
    rw [hg₁, atCusp, map_one, one_mul, ← mul_assoc, ← cpow_add _ _ h1]
    simp
  obtain ⟨C₁, n, hC₁, hn, b1⟩ := hp.atCusp k A
  obtain ⟨C₂, b2⟩ := eichler_bounded h₁
  obtain ⟨C₃, hC₃, b3⟩ := cocycle_growth A h h₁ hlaw
  obtain ⟨C₄, c, hC₄, hc0, b4⟩ := hc.exp_decay A one_pos
  set N := n + |k| with hN
  have hN0 : 0 ≤ N := by positivity
  set C := (C₁ + |C₂| + C₃) * C₄ with hC
  have hC0 : 0 ≤ C := by positivity
  -- the bound at one point
  have key : ∀ τ : ℂ, 1 ≤ τ.im → ‖slash₂ (fun τ => completion k p g τ * g τ) A τ‖ ≤
      C * ((2 + ‖τ‖) ^ N * Real.exp (-c * τ.im)) := by
    intro τ hτ
    have hτ0 : 0 < τ.im := zero_lt_one.trans_le hτ
    have hd := den_ne_zero A hτ0.ne'
    have e1 : slash₂ (fun τ => completion k p g τ * g τ) A τ =
        (atCusp k p A τ + (eichler k g₁ τ - cocycle k g₁ A τ)) * g₁ τ := by
      rw [← atCusp_eichler A h h₁ hτ0, hg₁]
      have e2 : (den A τ ^ 2)⁻¹ = den A τ ^ (-(k : ℂ)) * den A τ ^ (-((2 - k : ℝ) : ℂ)) := by
        rw [← cpow_add _ _ hd, ← cpow_natCast, ← cpow_neg]
        congr 1; push_cast; ring
      rw [slash₂, e2, atCusp, atCusp, atCusp, completion]
      ring
    have hX : 1 ≤ 2 + ‖τ‖ := by linarith [norm_nonneg τ]
    have hX0 : 0 ≤ 2 + ‖τ‖ := by linarith
    have p1 : (2 + ‖τ‖) ^ n ≤ (2 + ‖τ‖) ^ N :=
      Real.rpow_le_rpow_of_exponent_le hX (by rw [hN]; linarith [abs_nonneg k])
    have p2 : 1 ≤ (2 + ‖τ‖) ^ N := Real.one_le_rpow hX hN0
    have p3 : (2 + ‖τ‖) ^ |k| ≤ (2 + ‖τ‖) ^ N :=
      Real.rpow_le_rpow_of_exponent_le hX (by rw [hN]; linarith)
    have e3 : ‖atCusp k p A τ + (eichler k g₁ τ - cocycle k g₁ A τ)‖ ≤
        (C₁ + |C₂| + C₃) * (2 + ‖τ‖) ^ N := by
      calc _ ≤ ‖atCusp k p A τ‖ + (‖eichler k g₁ τ‖ + ‖cocycle k g₁ A τ‖) :=
            (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
        _ ≤ C₁ * (2 + ‖τ‖) ^ N + (|C₂| * (2 + ‖τ‖) ^ N + C₃ * (2 + ‖τ‖) ^ N) := by
            refine add_le_add ((b1 τ hτ).trans (by gcongr)) (add_le_add ?_
              ((b3 τ hτ).trans (by gcongr)))
            exact ((b2 τ hτ).trans (le_abs_self _)).trans
              (le_mul_of_one_le_right (abs_nonneg _) p2)
        _ = _ := by ring
    rw [e1, norm_mul]
    calc _ ≤ (C₁ + |C₂| + C₃) * (2 + ‖τ‖) ^ N * (C₄ * Real.exp (-c * τ.im)) :=
          mul_le_mul e3 (b4 τ hτ) (norm_nonneg _) (by positivity)
      _ = _ := by rw [hC]; ring
  -- `(4 + s)^N e^{-cs}` tends to zero
  have hlim : Tendsto (fun s : ℝ => C * ((4 + s) ^ N * Real.exp (-c * s))) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero N c hc0).comp
      (tendsto_atTop_add_const_left atTop (4 : ℝ) tendsto_id)
    have h2 := h1.const_mul (C * Real.exp (c * 4))
    rw [mul_zero] at h2
    refine h2.congr fun s => ?_
    simp only [Function.comp_apply, id_eq]
    have : Real.exp (-c * (4 + s)) = Real.exp (-c * s) * Real.exp (-(c * 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]
    have h3 : Real.exp (c * 4) * Real.exp (-(c * 4)) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (C * (4 + s) ^ N * Real.exp (-c * s)) * h3
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 ε hε)
  refine ⟨max 1 R₁, fun x hx s hs => ?_⟩
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have hr := Real.sqrt_nonneg (1 - x ^ 2)
  have hr1 : √(1 - x ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg x])
  have him : (arcMap (x, s)).im = √(1 - x ^ 2) + s := arcMap_im _
  refine (key _ (by rw [him]; linarith)).trans
    (le_trans ?_ (hR₁ s ((le_max_right _ _).trans hs)).le)
  have hn1 : ‖arcMap (x, s)‖ ≤ 2 + s := by
    have h1 : ‖arcMap (x, s)‖ ≤ ‖(x : ℂ)‖ + ‖((√(1 - x ^ 2) + s : ℝ) : ℂ) * I‖ := norm_add_le _ _
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ √(1 - x ^ 2) + s)] at h1
    have h2 : |x| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    linarith
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)) hC0
  · exact Real.rpow_le_rpow (by positivity) (by linarith) hN0
  · rw [him]
    exact Real.exp_le_exp.2 (by nlinarith)

/-- **A mock modular form of polynomial growth whose shadow is a cusp form has the shadow zero.** -/
theorem IsMock.shadow_eq_zero [Γ.FiniteIndex] (hf : IsMock k ν Γ p g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g) (hp : PolyGrowth p) :
    ∀ τ : ℂ, 0 < τ.im → g τ = 0 := by
  have hs := hc.toIsModular.shadowDecay (k := k) (.inl hc)
  have hu : ∀ γ ∈ Γ, ν γ * conj (ν γ) = 1 := fun γ hγ => by
    have h1 : ‖ν γ‖ = 1 := by simpa using hc.norm_mult γ hγ
    rw [mul_conj, normSq_eq_norm_sq, h1]; simp
  set H : ℂ → ℂ := fun τ => completion k p g τ * g τ with hH
  have hHC : ContDiffOn ℝ 1 H upperHalfPlaneSet :=
    ((contDiffOn_completion hf.holo hs).of_le (by exact_mod_cast le_top)).mul
      (contDiffOn_of_holo hc.holo 1)
  have hlaw : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → H (act γ τ) = den γ τ ^ 2 * H τ := by
    intro γ hγ τ hτ
    have hd := den_ne_zero γ hτ.ne'
    have e1 : den γ τ ^ (k : ℂ) * den γ τ ^ ((2 - k : ℝ) : ℂ) = den γ τ ^ 2 := by
      rw [← cpow_add _ _ hd, ← cpow_natCast]
      congr 1; push_cast; ring
    simp only [hH]
    rw [hf.law γ hγ τ hτ, hc.law γ hγ τ hτ, ← e1]
    linear_combination (den γ τ ^ (k : ℂ) * den γ τ ^ ((2 - k : ℝ) : ℂ) * completion k p g τ *
      g τ) * hu γ hγ
  have hdb : ∀ τ : ℂ, 0 < τ.im →
      dbar H τ = -(I / 2) * ((τ.im ^ (-k) * ‖g τ‖ ^ 2 : ℝ) : ℂ) := by
    intro τ hτ
    have hn := isOpen_upperHalfPlaneSet.mem_nhds hτ
    have h1 : DifferentiableAt ℂ g τ := hc.holo.differentiableAt hn
    have h2 : DifferentiableAt ℝ (completion k p g) τ :=
      ((contDiffOn_completion hf.holo hs).contDiffAt hn).differentiableAt (by simp)
    rw [hH, dbar_mul h2 (h1.restrictScalars ℝ), dbar_of_differentiableAt h1, mul_zero, add_zero,
      dbar_completion hf.holo hs hτ, dbar_eichler' hs hτ, mul_assoc, conj_mul']
    push_cast; ring
  have hpos : ∀ τ : ℂ, 0 < τ.im → 0 ≤ τ.im ^ (-k) * ‖g τ‖ ^ 2 := fun τ hτ => by positivity
  -- `g` vanishes on the region above the unit arc
  set q : SL(2, ℤ) ⧸ Γ := ((1 : SL(2, ℤ)) : SL(2, ℤ) ⧸ Γ) with hq
  have hmem : (Quotient.out q)⁻¹ ∈ Γ := by
    have h1 : ((Quotient.out q : SL(2, ℤ)) : SL(2, ℤ) ⧸ Γ) = ((1 : SL(2, ℤ)) : SL(2, ℤ) ⧸ Γ) :=
      QuotientGroup.out_eq' q
    simpa using QuotientGroup.eq.1 h1
  have hz : ∀ x ∈ Ioo (-(1 / 2)) (1 / 2 : ℝ), ∀ s : ℝ, 0 < s → g (arcMap (x, s)) = 0 := by
    intro x hx s hs0
    have h1 := vanishing hHC hlaw hpos hdb
      (fun A ε hε => completion_mul_shadow_small hc hp A hε) q hx hs0
    have hτ := arcMap_im_pos (p := (x, s)) (Ioo_subset_Icc_self hx) hs0.le
    set A := (Quotient.out q)⁻¹ with hA
    have h2 : g (act A (arcMap (x, s))) = 0 := by
      have h3 := Real.rpow_pos_of_pos (act_im_pos A hτ) (-k)
      simpa using (mul_eq_zero.1 h1).resolve_left h3.ne'
    rw [hc.law A hmem _ hτ] at h2
    have h3 : conj (ν A) ≠ 0 := fun h => by simpa [h] using hu A hmem
    have h4 : den A (arcMap (x, s)) ^ ((2 - k : ℝ) : ℂ) ≠ 0 := by
      simp [cpow_eq_zero_iff, den_ne_zero A hτ.ne']
    exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero h3 h4)
  -- so it vanishes near `2i`, and everywhere
  have hev : g =ᶠ[𝓝 (2 * I)] 0 := by
    have h1 : {τ : ℂ | |τ.re| < 1 / 2 ∧ 1 < τ.im} ∈ 𝓝 (2 * I) := by
      refine IsOpen.mem_nhds ?_ ⟨by simp, by simp⟩
      exact (isOpen_lt continuous_re.abs continuous_const).inter
        (isOpen_lt continuous_const continuous_im)
    filter_upwards [h1] with τ hτ
    have hx := abs_lt.1 hτ.1
    have h2 : arcMap (τ.re, τ.im - √(1 - τ.re ^ 2)) = τ := by
      apply Complex.ext <;> simp [arcMap]
    have h3 : √(1 - τ.re ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg τ.re])
    have h4 := hz τ.re ⟨hx.1, hx.2⟩ (τ.im - √(1 - τ.re ^ 2)) (by linarith [hτ.2])
    rw [h2] at h4
    exact h4
  have han := hc.holo.analyticOnNhd isOpen_upperHalfPlaneSet
  exact fun τ hτ => han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_im_gt 0).isPreconnected (z₀ := 2 * I) (by simp) hev hτ

/-! ### Proposition 7.4 -/

/-- The cocycle of the zero shadow is zero. -/
lemma cocycle_of_zero (h : ∀ τ : ℂ, 0 < τ.im → g τ = 0) (γ : SL(2, ℤ)) (τ : ℂ) :
    cocycle k g γ τ = 0 := by
  rw [cocycle]
  split_ifs with hc
  · rfl
  have h1 : rayInt (form k g τ) ((γ 1 1 / γ 1 0 : ℝ) : ℂ) = 0 := by
    rw [rayInt]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
    have hs : 0 < s := hs
    rw [form, h _ (by simpa using hs)]
    simp
  rw [h1, mul_zero]

/-- **Proposition 7.4.** Let `g` be a cusp form of weight `2-k` for `Γ` with the multiplier `conj
ν`, `k` any real number. The period cocycle `P_γ` is a coboundary in the module of the holomorphic
functions of polynomial growth, that is `P_γ = p|_k γ - p` for all `γ ∈ Γ` with one such function
`p`, if and only if `g = 0`. So the extension class of the cocycle is not trivial if and only if
`g ≠ 0`. -/
theorem extension_trivial_iff [Γ.FiniteIndex]
    (hg : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g) :
    (∃ p : ℂ → ℂ, DifferentiableOn ℂ p upperHalfPlaneSet ∧ PolyGrowth p ∧
      ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → cocycle k g γ τ = slash k ν p γ τ - p τ) ↔
    ∀ τ : ℂ, 0 < τ.im → g τ = 0 := by
  constructor
  · rintro ⟨p, h1, h2, h3⟩
    exact ((isMock_iff (.inl hg)).2 ⟨h1, hg.toIsModular, fun γ hγ τ hτ =>
      (h3 γ hγ τ hτ).symm⟩).shadow_eq_zero hg h2
  · intro h
    refine ⟨fun _ => 0, differentiableOn_const _, ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, by simp⟩,
      fun γ _ τ _ => ?_⟩
    rw [cocycle_of_zero h, slash]
    simp

/-- A polynomial has polynomial growth. -/
lemma polyGrowth_polynomial (P : Polynomial ℂ) : PolyGrowth fun τ => P.eval τ := by
  set K := ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨2 * K, P.natDegree, P.natDegree, by positivity, by positivity, by positivity,
    fun τ hτ => ?_⟩
  set n := P.natDegree with hn
  have h0 := norm_nonneg τ
  have h1 : 1 ≤ ‖τ‖ ^ (n : ℝ) + τ.im ^ (-(n : ℝ)) := by
    rcases le_total 1 τ.im with h | h
    · have h2 : 1 ≤ ‖τ‖ := h.trans ((le_abs_self _).trans (abs_im_le_norm τ))
      have h3 := Real.one_le_rpow h2 (Nat.cast_nonneg n)
      have h4 := Real.rpow_pos_of_pos hτ (-(n : ℝ))
      linarith
    · have h3 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ h
        (by simp : -(n : ℝ) ≤ 0)
      have h4 := Real.rpow_nonneg h0 (n : ℝ)
      linarith
  have h2 : ∀ i ∈ Finset.range (n + 1), ‖P.coeff i * τ ^ i‖ ≤ ‖P.coeff i‖ * (1 + ‖τ‖ ^ n) := by
    intro i hi
    rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hi' : i ≤ n := by have := Finset.mem_range.1 hi; omega
    rcases le_total 1 ‖τ‖ with h | h
    · linarith [pow_le_pow_right₀ h hi']
    · linarith [pow_le_one₀ (n := i) h0 h, pow_nonneg h0 n]
  simp only
  rw [Polynomial.eval_eq_sum_range]
  refine (norm_sum_le_of_le _ h2).trans ?_
  rw [← Finset.sum_mul, ← hK, mul_comm 2 K, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  have h3 : ‖τ‖ ^ n = ‖τ‖ ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
  have h4 := Real.rpow_pos_of_pos hτ (-(n : ℝ))
  rw [h3]
  linarith [Real.rpow_nonneg h0 (n : ℝ)]

/-- **Proposition 7.4, integer `k = -n ≤ 0`.** The period cocycle has values in the polynomials of
degree at most `n = -k = w - 2`, `w = 2 - k` the weight of the shadow, and it is a coboundary in
this module if and only if `g = 0`. This is the injectivity of the Eichler-Shimura map
`g ↦ [P_γ] ∈ H¹(Γ, V_n)`. -/
theorem extension_trivial_iff_polynomial [Γ.FiniteIndex] {n : ℕ} (hk : k = -n)
    (hg : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g) :
    (∀ γ ∈ Γ, ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧
      ∀ τ : ℂ, 0 < τ.im → cocycle k g γ τ = P.eval τ) ∧
    ((∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im →
      cocycle k g γ τ = slash k ν (fun w => P.eval w) γ τ - P.eval τ) ↔
      ∀ τ : ℂ, 0 < τ.im → g τ = 0) := by
  refine ⟨fun γ hγ => cocycle_polynomial hk hg hγ, ?_, fun h => ⟨0, by simp, fun γ _ τ _ => ?_⟩⟩
  · rintro ⟨P, -, h⟩
    exact (extension_trivial_iff hg).1 ⟨fun w => P.eval w, P.differentiable.differentiableOn,
      polyGrowth_polynomial P, h⟩
  · rw [cocycle_of_zero h, slash]
    simp

/-- **Proposition 7.4, the packaging.** Let `f` be a mock modular form whose shadow `g` is a cusp
form. A holomorphic function `p` of polynomial growth such that `f - p` has the transformation law
of weight `k` exists if and only if `g = 0`. So for `g ≠ 0` the pair `(f, g)` cannot be decoupled:
the off-diagonal entry of the matrix `M_g` of Theorem 7.2 cannot be removed by a function of this
kind. -/
theorem packaging_decomposable_iff [Γ.FiniteIndex] (hf : IsMock k ν Γ f g)
    (hg : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g) :
    (∃ p : ℂ → ℂ, DifferentiableOn ℂ p upperHalfPlaneSet ∧ PolyGrowth p ∧
      ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → slash k ν (fun w => f w - p w) γ τ = f τ - p τ) ↔
    ∀ τ : ℂ, 0 < τ.im → g τ = 0 := by
  rw [← extension_trivial_iff hg]
  have h1 := ((isMock_iff (.inl hg)).1 hf).2.2
  have h2 : ∀ (p : ℂ → ℂ) (γ : SL(2, ℤ)) (τ : ℂ), slash k ν (fun w => f w - p w) γ τ =
      slash k ν f γ τ - slash k ν p γ τ := fun p γ τ => by simp only [slash]; ring
  refine exists_congr fun p => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun γ hγ => forall₂_congr fun τ hτ => ?_
  rw [h2, ← h1 γ hγ τ hτ]
  constructor <;> intro h
  · linear_combination h
  · linear_combination h

end ContextShadow
