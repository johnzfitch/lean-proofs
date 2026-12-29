/-
"Every Context Casts a Shadow", Remark 4.10: on a mesh that is uniform in `s = log t` the
trapezoidal rule for `∫_0^∞ F(t) dt`, `F(t) = conj(g(it)) i^{1-k} (t+y)^{-k}`, converges
exponentially.

The function `F(e^s) e^s` is analytic for `|Im s| < π/2`. In a sector around the imaginary axis a
cusp form decays exponentially at `i∞` and at `0`, so `F(e^s) e^s` is at most `M e^{-|Re s|}` on
`|Im s| ≤ a`, `a < π/2`, uniformly for `y` in a compact set. `StripTrapezoid.lean` then gives the
error `K e^{-2πa/δ}` of the sum over all `n ∈ ℤ` (`log_mesh_convergence`, for every real `k`, every
subgroup of finite index and every multiplier of modulus one). Cutting the sum to `[ε, Y]` adds
`e^{-2πY} + e^{-2π/(Nε)}` (`log_mesh_truncated`). For the cut sum the file assumes `k ≥ 0`, as for
Theorem 4.8. The step is called `δ`; the paper calls it `h`. The step is at most `1`.
-/
import ContextShadow.Residual
import ContextShadow.StripTrapezoid
import Mathlib.MeasureTheory.Function.Jacobian

namespace ContextShadow

open Complex MeasureTheory Set Filter Topology ComplexConjugate MatrixGroups
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {k : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {g : ℂ → ℂ}

/-! ### A cusp form in a sector around the imaginary axis -/

/-- In the sector `Im w ≥ κ |w|`, `κ > 0`, a cusp form decays exponentially at `i∞` and at `0`. -/
lemma IsCuspForm.sector_decay [Γ.FiniteIndex] (h : IsCuspForm (2 - k) ν Γ g) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ w : ℂ, 0 < ‖w‖ → κ * ‖w‖ ≤ w.im →
      (1 ≤ ‖w‖ → ‖g w‖ ≤ C * Real.exp (-(c * ‖w‖))) ∧
      (‖w‖ ≤ 1 → ‖g w‖ ≤ C * (‖w‖ ^ (k - 2) * Real.exp (-(c * ‖w‖⁻¹)))) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h1⟩ := h.exp_decay 1 hκ
  obtain ⟨C₂, c₂, hC₂, hc₂, h2⟩ := h.exp_decay ModularGroup.S hκ
  refine ⟨C₁ + C₂, min c₁ c₂ * κ, by positivity, by positivity, fun w hw hwκ => ⟨fun hw1 => ?_,
    fun hw1 => ?_⟩⟩
  · have h3 := h1 w ((le_mul_of_one_le_right hκ.le hw1).trans hwκ)
    rw [atCusp_one] at h3
    refine h3.trans (mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (by positivity))
    have h4 : min c₁ c₂ * (κ * ‖w‖) ≤ c₁ * w.im :=
      mul_le_mul (min_le_left _ _) hwκ (by positivity) hc₁.le
    linarith
  · have hw0 : w ≠ 0 := norm_pos_iff.1 hw
    set u : ℂ := -1 / w with hu
    have hun : ‖u‖ = ‖w‖⁻¹ := by rw [hu, norm_div, norm_neg, norm_one, one_div]
    have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hun]; positivity)
    have hui : κ * ‖w‖⁻¹ ≤ u.im := by
      have : u.im = w.im / ‖w‖ ^ 2 := by
        rw [hu, div_im, ← normSq_eq_norm_sq]; simp [neg_div]
      rw [this, le_div_iff₀ (by positivity)]
      calc κ * ‖w‖⁻¹ * ‖w‖ ^ 2 = κ * ‖w‖ := by field_simp
        _ ≤ _ := hwκ
    have h3 := h2 u ((le_mul_of_one_le_right hκ.le ((one_le_inv₀ hw).2 hw1)).trans hui)
    have hden : den ModularGroup.S u = u := by simp [den, ModularGroup.S]
    have hact : act ModularGroup.S u = w := by
      have : act ModularGroup.S u = -1 / u := by simp [act, den, ModularGroup.S]
      rw [this, hu]
      field_simp
    rw [atCusp, hden, hact, norm_mul, ← ofReal_neg, norm_cpow_real, hun] at h3
    have h4 : (‖w‖⁻¹) ^ (-(2 - k)) = ‖w‖ ^ (2 - k) := by
      rw [Real.inv_rpow hw.le, Real.rpow_neg hw.le, inv_inv]
    have h5 : ‖w‖ ^ (k - 2) * ‖w‖ ^ (2 - k) = 1 := by
      rw [← Real.rpow_add hw]; simp
    rw [h4] at h3
    calc ‖g w‖ = ‖w‖ ^ (k - 2) * (‖w‖ ^ (2 - k) * ‖g w‖) := by rw [← mul_assoc, h5, one_mul]
      _ ≤ ‖w‖ ^ (k - 2) * ((C₁ + C₂) * Real.exp (-(min c₁ c₂ * κ * ‖w‖⁻¹))) := by
        refine mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul (by linarith)
          (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity))) (by positivity)
        have h6 : min c₁ c₂ * (κ * ‖w‖⁻¹) ≤ c₂ * u.im :=
          mul_le_mul (min_le_right _ _) hui (by positivity) hc₂.le
        linarith
      _ = _ := by ring

/-! ### The integrand in the variable `s = log t` -/

/-- `F(e^s) e^s` as a function of the complex variable `s`, where `F` is the integrand of
Theorem 4.8. -/
noncomputable def logIntegrand (k : ℝ) (g : ℂ → ℂ) (y : ℝ) (s : ℂ) : ℂ :=
  form k g (y * I) (exp s * I) * I * exp s

lemma logIntegrand_ofReal (k : ℝ) (g : ℂ → ℂ) {y : ℝ} (hy : 0 < y) (s : ℝ) :
    logIntegrand k g y s = eF k k g y (Real.exp s) * (Real.exp s : ℂ) := by
  have h : 0 < Real.exp s + y := by positivity
  rw [logIntegrand, ← ofReal_exp, form_axis k g h, eF, ofReal_cpow h.le]
  push_cast
  rfl

/-- The integrand is analytic in the strip `|Im s| ≤ a`, `a < π/2`, and decays like `e^{-|Re s|}`
there, uniformly for `y` in a compact set. -/
lemma exists_stripDecay [Γ.FiniteIndex] (h : IsCuspForm (2 - k) ν Γ g) {a : ℝ} (ha : 0 < a)
    (ha' : a < Real.pi / 2) {y₁ : ℝ} (hy : 0 < y₁) (y₂ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Icc y₁ y₂, StripDecay (logIntegrand k g y) a M := by
  have hκ : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha'⟩
  obtain ⟨C, c, hC, hc, hg⟩ := h.sector_decay hκ
  obtain ⟨D₁, hD₁, h1⟩ := rpow_mul_exp_bounded 2 hc
  obtain ⟨D₂, hD₂, h2⟩ := rpow_mul_exp_bounded (2 + |k|) hc
  obtain ⟨D₃, hD₃, h3⟩ := rpow_mul_exp_bounded (2 - k) hc
  set Y := |y₂| + 1 with hY
  have hY0 : 0 < Y := by positivity
  have hstrip : ∀ s : ℂ, |s.im| ≤ a → Real.cos a ≤ Real.cos s.im := fun s hs => by
    rw [← Real.cos_abs s.im]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hs
  have him : ∀ s : ℂ, (exp s * I).im = ‖exp s * I‖ * Real.cos s.im := fun s => by
    rw [norm_mul, norm_I, mul_one, norm_exp]; simp [exp_re]
  refine ⟨C * (D₁ * y₁ ^ (-k) + D₂ * Y ^ (-k)) + C * D₃ * (y₁ ^ (-k) + Y ^ (-k)), by positivity,
    fun y hyy => ⟨?_, fun s hs => ?_⟩⟩
  · have hy0 : 0 < ((y : ℂ) * I).im := by simpa using hy.trans_le hyy.1
    refine DifferentiableOn.mul (DifferentiableOn.mul ?_ (differentiableOn_const _))
      differentiable_exp.differentiableOn
    refine (differentiableOn_form k h.holo hy0).comp
      ((differentiable_exp.mul_const I).differentiableOn) fun s hs => ?_
    rw [mem_uhp, him]
    have := hκ.trans_le (hstrip s hs)
    have := norm_pos_iff.2 (mul_ne_zero (exp_ne_zero s) I_ne_zero)
    positivity
  · set t := ‖exp s‖ with ht
    have ht0 : 0 < t := norm_pos_iff.2 (exp_ne_zero s)
    have htre : t = Real.exp s.re := norm_exp s
    set w := -conj (exp s * I) with hw
    have hwn : ‖w‖ = t := by rw [hw, norm_neg, RCLike.norm_conj, norm_mul, norm_I, mul_one]
    have hwi : Real.cos a * ‖w‖ ≤ w.im := by
      have h4 : w.im = t * Real.cos s.im := by
        rw [hw, neg_im, conj_im, neg_neg, him, norm_mul, norm_I, mul_one]
      rw [h4, hwn, mul_comm]
      exact mul_le_mul_of_nonneg_left (hstrip s hs) ht0.le
    obtain ⟨hg1, hg2⟩ := hg w (by rw [hwn]; exact ht0) hwi
    rw [hwn] at hg1 hg2
    set z := exp s * I + y * I with hz
    have hy0 : 0 < y := hy.trans_le hyy.1
    have hzl : y₁ ≤ ‖z‖ := by
      have h4 : z.im = t * Real.cos s.im + y := by
        rw [hz, add_im, him, norm_mul, norm_I, mul_one, ← ht]; simp
      have h5 : 0 ≤ t * Real.cos s.im := mul_nonneg ht0.le (hκ.le.trans (hstrip s hs))
      calc y₁ ≤ z.im := by rw [h4]; linarith [hyy.1]
        _ ≤ _ := (le_abs_self _).trans (abs_im_le_norm z)
    have hzu : ‖z‖ ≤ t + |y₂| := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_I, mul_one]
      · rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hy0.le]
        exact hyy.2.trans (le_abs_self _)
    have hval : ‖logIntegrand k g y s‖ = ‖g w‖ * ‖z‖ ^ (-k) * t := by
      rw [logIntegrand, form, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, norm_I, mul_one,
        ← ofReal_neg, norm_cpow_real]
    have e1 : 0 ≤ y₁ ^ (-k) := Real.rpow_nonneg hy.le _
    have e2 : 0 ≤ Y ^ (-k) := Real.rpow_nonneg hY0.le _
    rw [hval]
    rcases le_total 1 t with h1t | h1t
    · have habs : Real.exp (-|s.re|) = t⁻¹ := by
        have : 0 ≤ s.re := by rwa [htre, Real.one_le_exp_iff] at h1t
        rw [abs_of_nonneg this, Real.exp_neg, htre]
      have h4 : ‖z‖ ^ (-k) ≤ y₁ ^ (-k) + Y ^ (-k) * t ^ |k| := by
        have h5 : ‖z‖ ≤ t * Y := hzu.trans (by
          rw [hY]; nlinarith [abs_nonneg y₂])
        refine (rpow_le_ends hy hzl h5 (-k)).trans (add_le_add le_rfl ?_)
        rw [Real.mul_rpow ht0.le hY0.le, mul_comm]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1t (neg_le_abs k)) e2
      have h5 : t ^ (2 : ℝ) * Real.exp (-(c * t)) ≤ D₁ := h1 t h1t
      have h6 : t ^ (2 : ℝ) * t ^ |k| * Real.exp (-(c * t)) ≤ D₂ := by
        rw [← Real.rpow_add ht0]; exact h2 t h1t
      have h7 : t ^ (2 : ℝ) = t * t := by norm_num; ring
      rw [habs, ← div_eq_mul_inv, le_div_iff₀ ht0]
      calc ‖g w‖ * ‖z‖ ^ (-k) * t * t
          ≤ C * Real.exp (-(c * t)) * (y₁ ^ (-k) + Y ^ (-k) * t ^ |k|) * t * t := by
            gcongr
            exact hg1 h1t
        _ = C * (t ^ (2 : ℝ) * Real.exp (-(c * t)) * y₁ ^ (-k) +
              t ^ (2 : ℝ) * t ^ |k| * Real.exp (-(c * t)) * Y ^ (-k)) := by rw [h7]; ring
        _ ≤ C * (D₁ * y₁ ^ (-k) + D₂ * Y ^ (-k)) := by gcongr
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have habs : Real.exp (-|s.re|) = t := by
        have : s.re ≤ 0 := by rwa [htre, Real.exp_le_one_iff] at h1t
        rw [abs_of_nonpos this, neg_neg, htre]
      have h4 : ‖z‖ ^ (-k) ≤ y₁ ^ (-k) + Y ^ (-k) :=
        rpow_le_ends hy hzl (hzu.trans (by rw [hY]; linarith)) (-k)
      have h5 : t ^ (k - 2) * Real.exp (-(c * t⁻¹)) ≤ D₃ := by
        have h6 := h3 t⁻¹ ((one_le_inv₀ ht0).2 h1t)
        rwa [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le, neg_sub] at h6
      rw [habs]
      refine mul_le_mul_of_nonneg_right ?_ ht0.le
      calc ‖g w‖ * ‖z‖ ^ (-k) ≤ C * D₃ * (y₁ ^ (-k) + Y ^ (-k)) := by
            gcongr
            exact (hg2 h1t).trans (mul_le_mul_of_nonneg_left h5 hC)
        _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The substitution `t = e^x`. -/
lemma integral_comp_exp (F : ℝ → ℂ) :
    ∫ x : ℝ, F (Real.exp x) * (Real.exp x : ℂ) = ∫ t in Ioi 0, F t := by
  have h1 := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn F
  rw [image_univ, Real.range_exp, setIntegral_univ] at h1
  rw [h1]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [abs_of_pos (Real.exp_pos x), real_smul]
  ring

/-- **Remark 4.10, the full sum.** Let `g` be a cusp form of weight `2-k` and
`F(t) = conj(g(it)) i^{1-k} (t+y)^{-k}`. For the mesh `s + nδ`, `n ∈ ℤ`, in the variable `log t` the
error of the trapezoidal sum `δ Σ_n F(e^{s+nδ}) e^{s+nδ}` of `∫_0^∞ F(t) dt` is at most
`K e^{-2πa/δ}`, for every `a < π/2`, uniformly for `y` in a compact subset of `(0,∞)`. -/
theorem log_mesh_convergence [Γ.FiniteIndex] (h : IsCuspForm (2 - k) ν Γ g) {a : ℝ} (ha : 0 < a)
    (ha' : a < Real.pi / 2) {y₁ : ℝ} (hy : 0 < y₁) (y₂ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ Icc y₁ y₂, ∀ s δ : ℝ, 0 < δ → δ ≤ 1 →
      Summable (fun n : ℤ => eF k k g y (Real.exp (s + n * δ)) * (Real.exp (s + n * δ) : ℂ)) ∧
      ‖δ * ∑' n : ℤ, eF k k g y (Real.exp (s + n * δ)) * (Real.exp (s + n * δ) : ℂ) -
        ∫ t in Ioi 0, eF k k g y t‖ ≤ K * Real.exp (-(2 * Real.pi * a / δ)) := by
  obtain ⟨M, hM, hstrip⟩ := exists_stripDecay h ha ha' hy y₂
  have hπ := Real.pi_pos
  have hq : 0 < 1 - Real.exp (-(2 * Real.pi * a)) := by
    have : Real.exp (-(2 * Real.pi * a)) < 1 := Real.exp_lt_one_iff.2 (by
      have : 0 < 2 * Real.pi * a := by positivity
      linarith)
    linarith
  refine ⟨4 * M / (1 - Real.exp (-(2 * Real.pi * a))), by positivity, fun y hyy s δ hδ hδ1 => ?_⟩
  have hy0 : 0 < y := hy.trans_le hyy.1
  obtain ⟨h1, h2⟩ := (hstrip y hyy).trap_error ha hδ s
  have h3 : ∀ x : ℝ, logIntegrand k g y x = eF k k g y (Real.exp x) * (Real.exp x : ℂ) :=
    logIntegrand_ofReal k g hy0
  simp_rw [h3] at h1 h2
  rw [integral_comp_exp] at h2
  refine ⟨h1, h2.trans ?_⟩
  set x := 2 * Real.pi * a / δ with hx
  have hxa : 2 * Real.pi * a ≤ x := by
    rw [hx, le_div_iff₀ hδ]
    exact mul_le_of_le_one_right (by positivity) hδ1
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hxa
  have h4 : 0 < Real.exp x - 1 := by linarith [Real.add_one_lt_exp hx0.ne']
  rw [div_mul_eq_mul_div, div_le_div_iff₀ h4 hq]
  have h5 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h6 : Real.exp (-x) ≤ Real.exp (-(2 * Real.pi * a)) := Real.exp_le_exp.2 (by linarith)
  calc 4 * M * (1 - Real.exp (-(2 * Real.pi * a))) ≤ 4 * M * (1 - Real.exp (-x)) := by gcongr
    _ = 4 * M * Real.exp (-x) * (Real.exp x - 1) := by linear_combination (-(4 * M)) * h5

/-! ### Cutting the sum -/

/-- The part of a sum over a geometric mesh beyond the point `U`. -/
lemma tail_sum_le {b U δ : ℝ} (hb : 0 < b) (hU : 0 < U) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Summable (fun j : ℕ => U * Real.exp ((j + 1 : ℕ) * δ) *
        Real.exp (-(b * (U * Real.exp ((j + 1 : ℕ) * δ))))) ∧
      δ * ∑' j : ℕ, U * Real.exp ((j + 1 : ℕ) * δ) *
        Real.exp (-(b * (U * Real.exp ((j + 1 : ℕ) * δ)))) ≤
          Real.exp 1 / b * Real.exp (-(b * U)) := by
  set φ : ℕ → ℝ := fun j => Real.exp (-(b * (U * Real.exp (j * δ)))) with hφ
  have key : ∀ j : ℕ, U * Real.exp ((j + 1 : ℕ) * δ) * φ (j + 1) ≤
      Real.exp 1 / (b * δ) * (φ j - φ (j + 1)) := by
    intro j
    set X := U * Real.exp ((j + 1 : ℕ) * δ) with hX
    have hX0 : 0 < X := by positivity
    have h1 : U * Real.exp (j * δ) = X * Real.exp (-δ) := by
      rw [hX, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
    have h2 : φ j = φ (j + 1) * Real.exp (b * (X * (1 - Real.exp (-δ)))) := by
      simp only [hφ]
      rw [← Real.exp_add, h1, ← hX]
      congr 1; ring
    have h3 : δ * Real.exp (-1) ≤ 1 - Real.exp (-δ) := by
      have a1 : δ + 1 ≤ Real.exp δ := Real.add_one_le_exp δ
      have a2 : Real.exp (-1) ≤ Real.exp (-δ) := Real.exp_le_exp.2 (by linarith)
      have a3 : Real.exp δ * Real.exp (-δ) = 1 := by rw [← Real.exp_add]; simp
      have a4 := mul_le_mul_of_nonneg_right a1 (Real.exp_pos (-δ)).le
      have a5 := mul_le_mul_of_nonneg_left a2 hδ.le
      linarith
    have h4 : b * (X * (δ * Real.exp (-1))) ≤ Real.exp (b * (X * (1 - Real.exp (-δ)))) - 1 := by
      have a1 := Real.add_one_le_exp (b * (X * (1 - Real.exp (-δ))))
      have a2 : b * (X * (δ * Real.exp (-1))) ≤ b * (X * (1 - Real.exp (-δ))) := by gcongr
      linarith
    have h5 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    rw [h2, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc X * φ (j + 1) * (b * δ) =
          Real.exp 1 * (φ (j + 1) * (b * (X * (δ * Real.exp (-1))))) := by
            linear_combination (-(X * φ (j + 1) * b * δ)) * h5
      _ ≤ Real.exp 1 * (φ (j + 1) * (Real.exp (b * (X * (1 - Real.exp (-δ)))) - 1)) := by
            have : 0 < φ (j + 1) := Real.exp_pos _
            gcongr
      _ = _ := by ring
  have h0 : ∀ j : ℕ, 0 ≤ U * Real.exp ((j + 1 : ℕ) * δ) * φ (j + 1) := fun j => by positivity
  have hsum : ∀ n : ℕ, ∑ j ∈ Finset.range n, U * Real.exp ((j + 1 : ℕ) * δ) * φ (j + 1) ≤
      Real.exp 1 / (b * δ) * φ 0 := by
    intro n
    refine (Finset.sum_le_sum fun j _ => key j).trans ?_
    rw [← Finset.mul_sum, Finset.sum_range_sub']
    have : 0 < φ n := Real.exp_pos _
    gcongr
    linarith
  refine ⟨summable_of_sum_range_le h0 hsum, ?_⟩
  have h6 := mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_range_le h0 hsum) hδ.le
  refine h6.trans (le_of_eq ?_)
  have h7 : φ 0 = Real.exp (-(b * U)) := by simp [hφ]
  rw [h7]
  field_simp

/-- The bounds of `F(t) t` at the two cusps for `k ≥ 0`. -/
lemma exists_axis_bound (hk : 0 ≤ k) {N : ℕ} (hN : 0 < N) {C : ℝ} (hC : 0 ≤ C)
    (h : AxisDecay k N g C) : ∃ G : ℝ, 0 ≤ G ∧ ∀ y t : ℝ, 0 < y → 0 < t →
      ‖eF k k g y t * (t : ℂ)‖ ≤ G * y ^ (-k) * (t * Real.exp (-(2 * Real.pi * t))) ∧
      ‖eF k k g y t * (t : ℂ)‖ ≤
        G * y ^ (-k) * (t⁻¹ * Real.exp (-(2 * Real.pi / N * t⁻¹))) := by
  have hπ := Real.pi_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨D, hD, hD1⟩ := rpow_mul_exp_bounded 2 (by positivity : 0 < 2 * Real.pi)
  set b := 2 * Real.pi / N with hb
  have hb0 : 0 < b := by positivity
  refine ⟨C * (1 + D * Real.exp b), by positivity, fun y t hy ht => ?_⟩
  have h0 : ‖eF k k g y t * (t : ℂ)‖ ≤ ‖g (t * I)‖ * y ^ (-k) * t := by
    rw [norm_mul, norm_eF k k g (by linarith), norm_real, Real.norm_of_nonneg ht.le]
    have : (t + y) ^ (-k) ≤ y ^ (-k) :=
      Real.rpow_le_rpow_of_nonpos hy (by linarith) (by linarith)
    gcongr
  have hy' : 0 ≤ y ^ (-k) := Real.rpow_nonneg hy.le _
  obtain ⟨h1, h2⟩ := h t ht
  constructor
  · calc _ ≤ C * Real.exp (-(2 * Real.pi * t)) * y ^ (-k) * t := h0.trans (by gcongr)
      _ = C * 1 * y ^ (-k) * (t * Real.exp (-(2 * Real.pi * t))) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · rcases le_total t 1 with ht1 | ht1
    · have h3 : t ^ (k - 2) * t ≤ t⁻¹ := by
        rw [← Real.rpow_add_one ht.ne', ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
      have h4 : 2 * Real.pi / (N * t) = b * t⁻¹ := by rw [hb]; field_simp
      rw [h4] at h2
      calc _ ≤ C * (t ^ (k - 2) * Real.exp (-(b * t⁻¹))) * y ^ (-k) * t :=
            h0.trans (by gcongr)
        _ = C * 1 * y ^ (-k) * (t ^ (k - 2) * t * Real.exp (-(b * t⁻¹))) := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
    · have h3 : t * Real.exp (-(2 * Real.pi * t)) ≤ t⁻¹ * D := by
        have h4 : t ^ (2 : ℝ) * Real.exp (-(2 * Real.pi * t)) ≤ D := hD1 t ht1
        have h5 : t ^ (2 : ℝ) = t * t := by norm_num; ring
        rw [h5] at h4
        rw [inv_mul_eq_div, le_div_iff₀ ht]
        linarith
      have h4 : 1 ≤ Real.exp b * Real.exp (-(b * t⁻¹)) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        have : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
        nlinarith
      calc _ ≤ C * Real.exp (-(2 * Real.pi * t)) * y ^ (-k) * t := h0.trans (by gcongr)
        _ = C * y ^ (-k) * (t * Real.exp (-(2 * Real.pi * t))) := by ring
        _ ≤ C * y ^ (-k) * (t⁻¹ * D * (Real.exp b * Real.exp (-(b * t⁻¹)))) :=
            mul_le_mul_of_nonneg_left (h3.trans (le_mul_of_one_le_right (by positivity) h4))
              (by positivity)
        _ = C * (0 + D * Real.exp b) * y ^ (-k) * (t⁻¹ * Real.exp (-(b * t⁻¹))) := by ring
        _ ≤ _ := by gcongr; exact zero_le_one

/-- A sum over the integers as the terms from `0` to `M` and the two tails. -/
lemma tsum_int_split {Q : ℤ → ℂ} (hQ : Summable Q) (M : ℕ) :
    ∑' n : ℤ, Q n = ∑ j ∈ Finset.range (M + 1), Q j + ∑' j : ℕ, Q ((M + (j + 1 : ℕ) : ℕ)) +
      ∑' j : ℕ, Q (-(j + 1 : ℕ)) := by
  have e1 : Summable fun n : ℕ => Q (n : ℤ) := hQ.comp_injective Nat.cast_injective
  have e2 : Summable fun n : ℕ => Q (-((n : ℤ) + 1)) :=
    hQ.comp_injective (i := fun n : ℕ => -((n : ℤ) + 1)) fun m n hmn => by simpa using hmn
  rw [tsum_of_nat_of_neg_add_one e1 e2, ← e1.sum_add_tsum_nat_add (M + 1)]
  congr 1
  congr 1
  refine tsum_congr fun j => ?_
  congr 2; ring

/-- **Remark 4.10, the sum cut to `[ε, Y]`.** Let `k ≥ 0` and let `g` be a cusp form of weight
`2-k` for `Γ₀(N)` whose multiplier is trivial at `T` and at `(1,0;-N,1)`. For the points
`y_j = ε e^{jδ}`, `j = 0, …, M`, with `Y = ε e^{Mδ}`, the sum `δ Σ_j F(y_j) y_j` differs from
`∫_0^∞ F(t) dt` by at most `K (e^{-2πa/δ} + e^{-2πY} + e^{-2π/(Nε)})`, for every `a < π/2`,
uniformly for `y` in a compact subset of `(0,∞)`. The constant `K` does not depend on `ε`, `δ` and
the number of points. -/
theorem log_mesh_truncated (hk : 0 ≤ k) {N : ℕ} (hN : 0 < N)
    (h : IsCuspForm (2 - k) ν (CongruenceSubgroup.Gamma0 N) g) (hνT : ν ModularGroup.T = 1)
    (hνL : ν (lowerN N) = 1) {a : ℝ} (ha : 0 < a) (ha' : a < Real.pi / 2) {y₁ : ℝ} (hy : 0 < y₁)
    (y₂ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ Icc y₁ y₂, ∀ (ε δ : ℝ) (M : ℕ), 0 < ε → 0 < δ → δ ≤ 1 →
      ‖δ * ∑ j ∈ Finset.range (M + 1), eF k k g y (ε * Real.exp (j * δ)) *
          ((ε * Real.exp (j * δ) : ℝ) : ℂ) - ∫ t in Ioi 0, eF k k g y t‖ ≤
        K * (Real.exp (-(2 * Real.pi * a / δ)) +
          Real.exp (-(2 * Real.pi * (ε * Real.exp (M * δ)))) +
            Real.exp (-(2 * Real.pi / (N * ε)))) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hπ := Real.pi_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨K₀, hK₀, h1⟩ := log_mesh_convergence h ha ha' hy y₂
  obtain ⟨C, hC, hdec⟩ := h.axis_decay hN (T_mem_Gamma0 N) hνT (lowerN_mem_Gamma0 N) hνL
  obtain ⟨G, hG, hG1⟩ := exists_axis_bound hk hN hC hdec
  set b := 2 * Real.pi / N with hb
  have hb0 : 0 < b := by positivity
  set A := G * y₁ ^ (-k) with hA
  have hA0 : 0 ≤ A := by positivity
  set e := Real.exp 1 with he
  refine ⟨K₀ + A * (e / (2 * Real.pi)) + A * (e / b), by positivity,
    fun y hyy ε δ M hε hδ hδ1 => ?_⟩
  have hy0 : 0 < y := hy.trans_le hyy.1
  have hyk : G * y ^ (-k) ≤ A :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hy hyy.1 (by linarith)) hG
  set P : ℝ → ℂ := fun x => eF k k g y (ε * Real.exp (x * δ)) *
    ((ε * Real.exp (x * δ) : ℝ) : ℂ) with hP
  have hpt : ∀ n : ℤ, Real.exp (Real.log ε + n * δ) = ε * Real.exp (n * δ) := fun n => by
    rw [Real.exp_add, Real.exp_log hε]
  obtain ⟨hs, h2⟩ := h1 y hyy (Real.log ε) δ hδ hδ1
  simp_rw [hpt] at hs h2
  change Summable (fun n : ℤ => P n) at hs
  change ‖δ * ∑' n : ℤ, P n - _‖ ≤ _ at h2
  have hsplit : ∑' n : ℤ, P n = ∑ j ∈ Finset.range (M + 1), P j +
      ∑' j : ℕ, P ((M + (j + 1 : ℕ) : ℕ)) + ∑' j : ℕ, P (-(j + 1 : ℕ)) := by
    have e1 := tsum_int_split hs M
    push_cast at e1 ⊢
    exact e1
  -- the two tails
  have t1 : ‖(δ : ℂ) * ∑' j : ℕ, P ((M + (j + 1 : ℕ) : ℕ))‖ ≤
      A * (e / (2 * Real.pi)) * Real.exp (-(2 * Real.pi * (ε * Real.exp (M * δ)))) := by
    obtain ⟨g1, g2⟩ := tail_sum_le (U := ε * Real.exp (M * δ)) (by positivity : 0 < 2 * Real.pi)
      (by positivity) hδ hδ1
    have g3 : ∀ j : ℕ, ‖P ((M + (j + 1 : ℕ) : ℕ))‖ ≤ A * (ε * Real.exp (M * δ) *
        Real.exp ((j + 1 : ℕ) * δ) * Real.exp (-(2 * Real.pi * (ε * Real.exp (M * δ) *
          Real.exp ((j + 1 : ℕ) * δ))))) := by
      intro j
      have g4 : ε * Real.exp (((M + (j + 1 : ℕ) : ℕ) : ℝ) * δ) =
          ε * Real.exp (M * δ) * Real.exp ((j + 1 : ℕ) * δ) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
      simp only [hP]
      rw [g4]
      exact (hG1 y _ hy0 (by positivity)).1.trans (by gcongr)
    have g5 := tsum_of_norm_bounded (g1.mul_left A).hasSum g3
    rw [tsum_mul_left] at g5
    rw [norm_mul, norm_real, Real.norm_of_nonneg hδ.le]
    calc _ ≤ δ * (A * _) := mul_le_mul_of_nonneg_left g5 hδ.le
      _ = A * (δ * _) := by ring
      _ ≤ A * _ := mul_le_mul_of_nonneg_left g2 hA0
      _ = _ := by ring
  have t2 : ‖(δ : ℂ) * ∑' j : ℕ, P (-(j + 1 : ℕ))‖ ≤
      A * (e / b) * Real.exp (-(2 * Real.pi / (N * ε))) := by
    obtain ⟨g1, g2⟩ := tail_sum_le (U := ε⁻¹) hb0 (by positivity) hδ hδ1
    have g3 : ∀ j : ℕ, ‖P (-(j + 1 : ℕ))‖ ≤ A * (ε⁻¹ * Real.exp ((j + 1 : ℕ) * δ) *
        Real.exp (-(b * (ε⁻¹ * Real.exp ((j + 1 : ℕ) * δ))))) := by
      intro j
      have g4 : (ε * Real.exp (-((j + 1 : ℕ) : ℝ) * δ))⁻¹ =
          ε⁻¹ * Real.exp ((j + 1 : ℕ) * δ) := by
        rw [mul_inv, ← Real.exp_neg]; congr 2; ring
      have g5 := (hG1 y (ε * Real.exp (-((j + 1 : ℕ) : ℝ) * δ)) hy0 (by positivity)).2
      rw [g4] at g5
      exact g5.trans (by gcongr)
    have g5 := tsum_of_norm_bounded (g1.mul_left A).hasSum g3
    rw [tsum_mul_left] at g5
    have g6 : 2 * Real.pi / (N * ε) = b * ε⁻¹ := by rw [hb]; field_simp
    rw [norm_mul, norm_real, Real.norm_of_nonneg hδ.le, g6]
    calc _ ≤ δ * (A * _) := mul_le_mul_of_nonneg_left g5 hδ.le
      _ = A * (δ * _) := by ring
      _ ≤ A * _ := mul_le_mul_of_nonneg_left g2 hA0
      _ = _ := by ring
  change ‖δ * ∑ j ∈ Finset.range (M + 1), P j - _‖ ≤ _
  set J := ∫ t in Ioi 0, eF k k g y t with hJ
  set E₀ := Real.exp (-(2 * Real.pi * a / δ))
  set E₁ := Real.exp (-(2 * Real.pi * (ε * Real.exp (M * δ))))
  set E₂ := Real.exp (-(2 * Real.pi / (N * ε)))
  have p0 : 0 < E₀ := Real.exp_pos _
  have p1 : 0 < E₁ := Real.exp_pos _
  have p2 : 0 < E₂ := Real.exp_pos _
  have hfin : (δ : ℂ) * ∑ j ∈ Finset.range (M + 1), P j - J = (δ * ∑' n : ℤ, P n - J) -
      δ * ∑' j : ℕ, P ((M + (j + 1 : ℕ) : ℕ)) - δ * ∑' j : ℕ, P (-(j + 1 : ℕ)) := by
    rw [hsplit]; ring
  rw [hfin]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add h2 t1)) t2).trans
    ?_)
  have q1 : 0 ≤ A * (e / (2 * Real.pi)) := by positivity
  have q2 : 0 ≤ A * (e / b) := by positivity
  nlinarith [mul_nonneg hK₀ p1.le, mul_nonneg hK₀ p2.le, mul_nonneg q1 p0.le, mul_nonneg q1 p2.le,
    mul_nonneg q2 p0.le, mul_nonneg q2 p1.le]

end ContextShadow
