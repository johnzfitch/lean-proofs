/-
"Spectral Foundations of the Bridge Theorem" (supplement to "The Measure Deformation Bridge"),
Remark 3.1, the table: the weight shifts of the Maass operators, of the shadow operator and of the
Bol operator. And "The Measure Deformation Bridge", Section 5: the lowering operator annihilates the
ground state.

For `γ = (a b; c d)` with real entries and determinant 1, `slashK k γ` is the action of weight `k`
with the factor `((cτ+d)/|cτ+d|)^k` and `slash k γ` the one with the factor `(cτ+d)^k`. The powers
are principal values, for every real `k`; for a weight that is not an integer the maps `slash k γ`
form a group action only up to factors of modulus 1.

* `raise_slashK`, `lower_slashK`: `R_k (F|_k γ) = (R_k F)|_{k+2} γ` and
  `L_k (F|_k γ) = (L_k F)|_{k-2} γ`.
* `shadow_slash`: `ξ_k (F|_k γ) = (ξ_k F)|_{2-k} γ`.
* `bol_slash`: `D^{k-1} (F|_{2-k} γ) = (D^{k-1} F)|_k γ` for integers `k ≥ 2` and holomorphic `F`
  (Bol's identity).
* `lower_ground`: `L_k (y^{k/2} f) = -2i y^{k/2+1} ∂f/∂τ̄`, which is zero for holomorphic `f`, in
  particular for a constant.

The Eichler integral, the last row of the table, is treated in `EichlerIntegral.lean`, and the
relations between the Maass operators in `Casimir.lean`. Mathlib has no derivatives `∂/∂τ` and
`∂/∂τ̄`; they are defined here through the real derivative. Bol's identity is proved by induction on
`k`, with `(cτ+d)^{n+1} F(γτ) = (cτ+d) · (cτ+d)^n F(γτ)`.
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace MeasureDeformation

open Complex Filter Topology
open scoped ComplexConjugate

/-! ### The derivatives `∂/∂τ` and `∂/∂τ̄` -/

/-- `∂F/∂τ = (∂F/∂x - i ∂F/∂y)/2`. -/
noncomputable def dtau (F : ℂ → ℂ) (τ : ℂ) : ℂ := (fderiv ℝ F τ 1 - I * fderiv ℝ F τ I) / 2

/-- `∂F/∂τ̄ = (∂F/∂x + i ∂F/∂y)/2`. -/
noncomputable def dbar (F : ℂ → ℂ) (τ : ℂ) : ℂ := (fderiv ℝ F τ 1 + I * fderiv ℝ F τ I) / 2

/-- `F` has the real derivative `v ↦ a v̄ + b v` at `τ`, that is `∂F/∂τ̄ = a` and `∂F/∂τ = b`. -/
def HasW (F : ℂ → ℂ) (a b τ : ℂ) : Prop :=
  HasFDerivAt F (a • (conjCLE : ℂ →L[ℝ] ℂ) + b • ContinuousLinearMap.id ℝ ℂ) τ

variable {F G : ℂ → ℂ} {a b a' b' τ : ℂ}

lemma HasW.dbar (h : HasW F a b τ) : dbar F τ = a := by
  have h1 : fderiv ℝ F τ 1 = a + b := by rw [h.fderiv]; simp
  have h2 : fderiv ℝ F τ I = a * -I + b * I := by rw [h.fderiv]; simp
  rw [MeasureDeformation.dbar, h1, h2]
  linear_combination (-a / 2 + b / 2) * I_mul_I

lemma HasW.dtau (h : HasW F a b τ) : dtau F τ = b := by
  have h1 : fderiv ℝ F τ 1 = a + b := by rw [h.fderiv]; simp
  have h2 : fderiv ℝ F τ I = a * -I + b * I := by rw [h.fderiv]; simp
  rw [MeasureDeformation.dtau, h1, h2]
  linear_combination (a / 2 - b / 2) * I_mul_I

lemma hasW_of_differentiableAt (h : DifferentiableAt ℝ F τ) : HasW F (dbar F τ) (dtau F τ) τ := by
  refine h.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have h1 : fderiv ℝ F τ v = v.re * fderiv ℝ F τ 1 + v.im * fderiv ℝ F τ I := by
    conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • I by
      rw [real_smul, real_smul, mul_one, re_add_im]]
    rw [_root_.map_add, _root_.map_smul, _root_.map_smul, real_smul, real_smul]
  rw [h1]
  change _ = dbar F τ * conj v + dtau F τ * v
  rw [dbar, dtau]
  have h2 : conj v = v.re - v.im * I := by apply Complex.ext <;> simp
  have h3 : v = v.re + v.im * I := (re_add_im v).symm
  rw [h2]
  conv_rhs => arg 2; rw [h3]
  linear_combination ((v.im : ℂ) * fderiv ℝ F τ I) * I_mul_I

lemma HasW.mul (h : HasW F a b τ) (h' : HasW G a' b' τ) :
    HasW (fun z => F z * G z) (a * G τ + F τ * a') (b * G τ + F τ * b') τ := by
  refine (HasFDerivAt.mul h h').congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  change F τ * (a' * conj v + b' * v) + G τ * (a * conj v + b * v) =
    (a * G τ + F τ * a') * conj v + (b * G τ + F τ * b') * v
  ring

lemma hasW_of_hasDerivAt {m : ℂ → ℂ} {m' : ℂ} (h : HasDerivAt m m' τ) : HasW m 0 m' τ := by
  refine (h.hasFDerivAt.restrictScalars ℝ).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  change v * m' = 0 * conj v + m' * v
  ring

lemma HasW.comp_holo {m : ℂ → ℂ} {m' : ℂ} (h : HasW F a b (m τ)) (hm : HasDerivAt m m' τ) :
    HasW (fun z => F (m z)) (a * conj m') (b * m') τ := by
  refine (HasFDerivAt.comp τ h (hm.hasFDerivAt.restrictScalars ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  change a * conj (v * m') + b * (v * m') = a * conj m' * conj v + b * m' * v
  rw [map_mul]; ring

lemma HasW.conj (h : HasW F a b τ) : HasW (fun z => conj (F z)) (conj b) (conj a) τ := by
  refine ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp τ h).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  change conj (a * conj v + b * v) = conj b * conj v + conj a * v
  rw [map_add, map_mul, map_mul, conj_conj]; ring

lemma HasW.congr (h : HasW F a b τ) (he : G =ᶠ[𝓝 τ] F) (ha : a' = a) (hb : b' = b) :
    HasW G a' b' τ := by subst ha hb; exact HasFDerivAt.congr_of_eventuallyEq h he

/-! ### The operators and the actions -/

/-- The Maass raising operator `R_k = (τ - τ̄) ∂/∂τ + k/2`. -/
noncomputable def raise (k : ℝ) (F : ℂ → ℂ) (τ : ℂ) : ℂ := (τ - conj τ) * dtau F τ + k / 2 * F τ

/-- The Maass lowering operator `L_k = -(τ - τ̄) ∂/∂τ̄ - k/2`. -/
noncomputable def lower (k : ℝ) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  -(τ - conj τ) * dbar F τ - k / 2 * F τ

/-- The shadow operator `ξ_k F = 2i y^k conj(∂F/∂τ̄)`. -/
noncomputable def shadow (k : ℝ) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  2 * I * ((τ.im ^ k : ℝ) : ℂ) * conj (dbar F τ)

/-- The Bol operator `D^{n+1}` with `D = (2πi)⁻¹ ∂/∂τ`. -/
noncomputable def bol (n : ℕ) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  (2 * Real.pi * I)⁻¹ ^ (n + 1) * iteratedDeriv (n + 1) F τ

/-- A real matrix `(a b; c d)` with determinant 1. -/
structure SL2 where
  /-- upper left entry -/
  a : ℝ
  /-- upper right entry -/
  b : ℝ
  /-- lower left entry -/
  c : ℝ
  /-- lower right entry -/
  d : ℝ
  det : a * d - b * c = 1

/-- `cτ + d`. -/
noncomputable def SL2.den (γ : SL2) (τ : ℂ) : ℂ := γ.c * τ + γ.d

/-- `γτ = (aτ+b)/(cτ+d)`. -/
noncomputable def SL2.act (γ : SL2) (τ : ℂ) : ℂ := (γ.a * τ + γ.b) / γ.den τ

/-- The action of weight `k` with the factor `(cτ+d)^k`: `(F|_k γ)(τ) = (cτ+d)^{-k} F(γτ)`. -/
noncomputable def slash (k : ℝ) (γ : SL2) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  γ.den τ ^ (-k : ℂ) * F (γ.act τ)

/-- The action of weight `k` with the factor `((cτ+d)/|cτ+d|)^k`. -/
noncomputable def slashK (k : ℝ) (γ : SL2) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  (γ.den τ / ‖γ.den τ‖) ^ (-k : ℂ) * F (γ.act τ)

variable (γ : SL2)

lemma den_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : γ.den τ ≠ 0 := by
  intro h
  have h1 := congrArg im h
  have h2 := congrArg re h
  simp only [SL2.den, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_im, add_re,
    mul_re, sub_zero, zero_re] at h1 h2
  have hc : γ.c = 0 := (mul_eq_zero.1 h1).resolve_right hτ.ne'
  have hd : γ.d = 0 := by rw [hc] at h2; simpa using h2
  have := γ.det
  rw [hc, hd] at this
  simp at this

lemma hasDerivAt_den (τ : ℂ) : HasDerivAt γ.den γ.c τ := by
  have := ((hasDerivAt_id τ).const_mul (γ.c : ℂ)).add_const (γ.d : ℂ)
  rw [mul_one] at this
  exact this

lemma det_eq : (γ.a * γ.d - γ.b * γ.c : ℂ) = 1 := by exact_mod_cast γ.det

lemma hasDerivAt_act {τ : ℂ} (hτ : 0 < τ.im) : HasDerivAt γ.act ((γ.den τ)⁻¹ ^ 2) τ := by
  have h0 := den_ne_zero γ hτ
  have h1 : HasDerivAt (fun τ : ℂ => (γ.a : ℂ) * τ + γ.b) γ.a τ := by
    have := ((hasDerivAt_id τ).const_mul (γ.a : ℂ)).add_const (γ.b : ℂ)
    simpa using this
  refine (h1.div (hasDerivAt_den γ τ) h0).congr_deriv ?_
  rw [inv_pow, div_eq_iff (pow_ne_zero 2 h0), inv_mul_cancel₀ (pow_ne_zero 2 h0), SL2.den]
  linear_combination det_eq γ

/-- `γτ - conj(γτ) = (τ - τ̄)/|cτ+d|²`. -/
lemma act_sub_conj {τ : ℂ} (hτ : 0 < τ.im) :
    γ.act τ - conj (γ.act τ) = (τ - conj τ) / (γ.den τ * conj (γ.den τ)) := by
  have h0 := den_ne_zero γ hτ
  have h1 : conj (γ.den τ) ≠ 0 := (_root_.map_ne_zero _).2 h0
  have h2 : conj (γ.den τ) = γ.c * conj τ + γ.d := by simp [SL2.den]
  rw [SL2.act, map_div₀, div_sub_div _ _ h0 h1]
  congr 1
  simp only [map_add, map_mul, conj_ofReal]
  rw [h2, SL2.den]
  linear_combination (τ - conj τ) * det_eq γ

lemma sub_conj_eq (τ : ℂ) : τ - conj τ = 2 * I * τ.im := by
  apply Complex.ext <;> simp; ring

lemma act_im {τ : ℂ} (hτ : 0 < τ.im) : (γ.act τ).im = τ.im / ‖γ.den τ‖ ^ 2 := by
  have h := act_sub_conj γ hτ
  rw [sub_conj_eq, sub_conj_eq, mul_conj, normSq_eq_norm_sq, mul_div_assoc] at h
  have h1 := mul_left_cancel₀ (by simp) h
  exact_mod_cast h1

/-- The logarithm of `cτ + d` is holomorphic on the upper half-plane. For `c = 0` it is constant. -/
lemma hasDerivAt_log_den {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (fun τ => log (γ.den τ)) (γ.c / γ.den τ) τ := by
  by_cases hc : γ.c = 0
  · have h : γ.den = fun _ => (γ.d : ℂ) := by funext z; simp [SL2.den, hc]
    rw [h, hc]
    simpa using hasDerivAt_const τ (log (γ.d : ℂ))
  · refine (hasDerivAt_den γ τ).clog (mem_slitPlane_iff.2 (.inr ?_))
    have : (γ.den τ).im = γ.c * τ.im := by simp [SL2.den]
    rw [this]
    exact mul_ne_zero hc hτ.ne'

lemma eventually_im {τ : ℂ} (hτ : 0 < τ.im) : ∀ᶠ z in 𝓝 τ, 0 < z.im :=
  (isOpen_lt continuous_const continuous_im).mem_nhds hτ

/-- The factor of weight `k` is `exp((k/2)(conj ℓ - ℓ))` with `ℓ = log(cτ+d)`. -/
lemma factor_eq (k : ℝ) {j : ℂ} (hj : j ≠ 0) :
    (j / ‖j‖) ^ (-k : ℂ) = exp (k / 2 * (conj (log j) - log j)) := by
  have hn : (0 : ℝ) < ‖j‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hj)
  have h1 : j / ‖j‖ ≠ 0 := div_ne_zero hj (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hj))
  have h2 : log (j / ‖j‖) = arg j * I := by
    rw [div_eq_inv_mul, ← ofReal_inv, log_ofReal_mul hn hj, log]
    rw [Real.log_inv]; push_cast; ring
  have h3 : conj (log j) - log j = -(2 * I * arg j) := by
    rw [log, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]; ring
  rw [cpow_def_of_ne_zero h1, h2, h3]
  congr 1; ring

/-- The derivatives of the factor of weight `k`. -/
lemma hasW_factor (k : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasW (fun τ => (γ.den τ / ‖γ.den τ‖) ^ (-k : ℂ))
      ((γ.den τ / ‖γ.den τ‖) ^ (-k : ℂ) * (k / 2 * (γ.c / conj (γ.den τ))))
      ((γ.den τ / ‖γ.den τ‖) ^ (-k : ℂ) * (-(k / 2) * (γ.c / γ.den τ))) τ := by
  have hl := hasW_of_hasDerivAt (hasDerivAt_log_den γ hτ)
  have h1 : HasW (fun τ => (k / 2 : ℂ) * (conj (log (γ.den τ)) - log (γ.den τ)))
      (k / 2 * (γ.c / conj (γ.den τ))) (-(k / 2) * (γ.c / γ.den τ)) τ := by
    have h2 := (HasFDerivAt.sub hl.conj hl).const_mul (k / 2 : ℂ)
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    change (k / 2 : ℂ) * ((conj ((γ.c : ℂ) / γ.den τ) * conj v + conj (0 : ℂ) * v) -
      (0 * conj v + γ.c / γ.den τ * v)) = _
    change _ = (k / 2 * (γ.c / conj (γ.den τ))) * conj v + (-(k / 2) * (γ.c / γ.den τ)) * v
    rw [map_div₀, conj_ofReal, map_zero]; ring
  have h2 : HasW (fun τ => exp (k / 2 * (conj (log (γ.den τ)) - log (γ.den τ))))
      (exp (k / 2 * (conj (log (γ.den τ)) - log (γ.den τ))) * (k / 2 * (γ.c / conj (γ.den τ))))
      (exp (k / 2 * (conj (log (γ.den τ)) - log (γ.den τ))) * (-(k / 2) * (γ.c / γ.den τ))) τ := by
    refine (HasFDerivAt.cexp h1).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    change exp _ * ((k / 2 * (γ.c / conj (γ.den τ))) * conj v +
      (-(k / 2) * (γ.c / γ.den τ)) * v) = _ * conj v + _ * v
    ring
  rw [← factor_eq k (den_ne_zero γ hτ)] at h2
  refine h2.congr ?_ rfl rfl
  filter_upwards [eventually_im hτ] with z hz
  exact factor_eq k (den_ne_zero γ hz)

lemma div_norm_sq {j : ℂ} (hj : j ≠ 0) : (j / ‖j‖) ^ 2 = j / conj j := by
  have h1 : (‖j‖ : ℂ) ^ 2 = j * conj j := by rw [mul_conj, normSq_eq_norm_sq]; push_cast; rfl
  have h2 : conj j ≠ 0 := (_root_.map_ne_zero _).2 hj
  rw [div_pow, h1]
  field_simp

/-- The derivatives of `F|_k γ` for the factor `((cτ+d)/|cτ+d|)^k`. -/
lemma hasW_slashK (k : ℝ) {τ : ℂ} (hτ : 0 < τ.im) (hF : DifferentiableAt ℝ F (γ.act τ)) :
    HasW (slashK k γ F)
      ((γ.den τ / ‖γ.den τ‖) ^ (-k : ℂ) * (k / 2 * (γ.c / conj (γ.den τ)) * F (γ.act τ) +
        dbar F (γ.act τ) * (conj (γ.den τ))⁻¹ ^ 2))
      ((γ.den τ / ‖γ.den τ‖) ^ (-k : ℂ) * (-(k / 2) * (γ.c / γ.den τ) * F (γ.act τ) +
        dtau F (γ.act τ) * (γ.den τ)⁻¹ ^ 2)) τ := by
  refine ((hasW_factor γ k hτ).mul
    ((hasW_of_differentiableAt hF).comp_holo (hasDerivAt_act γ hτ))).congr (.of_forall fun _ => rfl)
    ?_ ?_
  · simp only [map_pow, map_inv₀]; ring
  · ring

/-- **The raising operator shifts the weight by `+2`** (Remark 3.1, first row):
`R_k (F|_k γ) = (R_k F)|_{k+2} γ` on the upper half-plane, for every real `k`. -/
theorem raise_slashK (k : ℝ) {τ : ℂ} (hτ : 0 < τ.im) (hF : DifferentiableAt ℝ F (γ.act τ)) :
    raise k (slashK k γ F) τ = slashK (k + 2) γ (raise k F) τ := by
  have h0 := den_ne_zero γ hτ
  have h1 : conj (γ.den τ) ≠ 0 := (_root_.map_ne_zero _).2 h0
  have hu : γ.den τ / ‖γ.den τ‖ ≠ 0 :=
    div_ne_zero h0 (ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))
  have h2 : (γ.den τ / ‖γ.den τ‖) ^ (-((k + 2 : ℝ) : ℂ)) =
      (γ.den τ / ‖γ.den τ‖) ^ (-k : ℂ) * (conj (γ.den τ) / γ.den τ) := by
    rw [show (-((k + 2 : ℝ) : ℂ)) = -k + ((-2 : ℤ) : ℂ) by push_cast; ring, cpow_add _ _ hu,
      cpow_intCast, zpow_neg, zpow_ofNat, div_norm_sq h0, inv_div]
  have h3 : conj (γ.den τ) = γ.c * conj τ + γ.d := by simp [SL2.den]
  have h4 : (γ.c : ℂ) * (τ - conj τ) = γ.den τ - conj (γ.den τ) := by
    rw [h3, SL2.den]; ring
  rw [raise, (hasW_slashK γ k hτ hF).dtau, slashK, slashK, h2, raise, act_sub_conj γ hτ]
  field_simp
  linear_combination (-((γ.den τ / ‖γ.den τ‖) ^ (-k : ℂ) * k * F (γ.act τ) * γ.den τ)) * h4

/-- **The lowering operator shifts the weight by `-2`** (Remark 3.1, second row):
`L_k (F|_k γ) = (L_k F)|_{k-2} γ` on the upper half-plane, for every real `k`. -/
theorem lower_slashK (k : ℝ) {τ : ℂ} (hτ : 0 < τ.im) (hF : DifferentiableAt ℝ F (γ.act τ)) :
    lower k (slashK k γ F) τ = slashK (k - 2) γ (lower k F) τ := by
  have h0 := den_ne_zero γ hτ
  have h1 : conj (γ.den τ) ≠ 0 := (_root_.map_ne_zero _).2 h0
  have hu : γ.den τ / ‖γ.den τ‖ ≠ 0 :=
    div_ne_zero h0 (ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))
  have h2 : (γ.den τ / ‖γ.den τ‖) ^ (-((k - 2 : ℝ) : ℂ)) =
      (γ.den τ / ‖γ.den τ‖) ^ (-k : ℂ) * (γ.den τ / conj (γ.den τ)) := by
    rw [show (-((k - 2 : ℝ) : ℂ)) = -k + ((2 : ℕ) : ℂ) by push_cast; ring, cpow_add _ _ hu,
      cpow_natCast, div_norm_sq h0]
  have h3 : conj (γ.den τ) = γ.c * conj τ + γ.d := by simp [SL2.den]
  have h4 : (γ.c : ℂ) * (τ - conj τ) = γ.den τ - conj (γ.den τ) := by
    rw [h3, SL2.den]; ring
  rw [lower, (hasW_slashK γ k hτ hF).dbar, slashK, slashK, h2, lower, act_sub_conj γ hτ]
  field_simp
  linear_combination
    (-((γ.den τ / ‖γ.den τ‖) ^ (-k : ℂ) * k * F (γ.act τ) * conj (γ.den τ))) * h4

/-! ### The shadow operator -/

/-- The derivative `∂/∂τ̄` of `F|_k γ` for the factor `(cτ+d)^k`. -/
lemma dbar_slash (k : ℝ) {τ : ℂ} (hτ : 0 < τ.im) (hF : DifferentiableAt ℝ F (γ.act τ)) :
    dbar (slash k γ F) τ =
      γ.den τ ^ (-k : ℂ) * dbar F (γ.act τ) * (conj (γ.den τ))⁻¹ ^ 2 := by
  have h1 : HasDerivAt (fun τ => γ.den τ ^ (-k : ℂ))
      (exp (log (γ.den τ) * -k) * (γ.c / γ.den τ * -k)) τ := by
    refine ((hasDerivAt_log_den γ hτ).mul_const (-k : ℂ)).cexp.congr_of_eventuallyEq ?_
    filter_upwards [eventually_im hτ] with z hz
    exact cpow_def_of_ne_zero (den_ne_zero γ hz) _
  have h2 := ((hasW_of_hasDerivAt h1).mul
    ((hasW_of_differentiableAt hF).comp_holo (hasDerivAt_act γ hτ))).dbar
  refine h2.trans ?_
  simp only [map_pow, map_inv₀]; ring

/-- **The shadow operator takes weight `k` to weight `2-k`** (Remark 3.1, fourth row):
`ξ_k (F|_k γ) = (ξ_k F)|_{2-k} γ` on the upper half-plane, for every real `k`. -/
theorem shadow_slash (k : ℝ) {τ : ℂ} (hτ : 0 < τ.im) (hF : DifferentiableAt ℝ F (γ.act τ)) :
    shadow k (slash k γ F) τ = slash (2 - k) γ (shadow k F) τ := by
  have h0 := den_ne_zero γ hτ
  have hn := norm_pos_iff.2 h0
  -- `|j|^{2k} conj(j^{-k}) = j^k`
  have h1 : ((‖γ.den τ‖ ^ (2 * k) : ℝ) : ℂ) * conj (γ.den τ ^ (-k : ℂ)) = γ.den τ ^ (k : ℂ) := by
    have h2 : ((‖γ.den τ‖ ^ (2 * k) : ℝ) : ℂ) =
        exp (k * (log (γ.den τ) + conj (log (γ.den τ)))) := by
      rw [Real.rpow_def_of_pos hn, add_conj, log_re, ofReal_exp]
      congr 1; push_cast; ring
    rw [h2, cpow_def_of_ne_zero h0, cpow_def_of_ne_zero h0, ← exp_conj, map_mul, map_neg,
      conj_ofReal, ← exp_add]
    congr 1; ring
  have h3 : ((τ.im ^ k : ℝ) : ℂ) =
      (((γ.act τ).im ^ k : ℝ) : ℂ) * ((‖γ.den τ‖ ^ (2 * k) : ℝ) : ℂ) := by
    rw [act_im γ hτ, ← ofReal_mul, Real.div_rpow hτ.le (sq_nonneg _), ← Real.rpow_natCast,
      ← Real.rpow_mul hn.le, Nat.cast_ofNat, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn _).ne']
  have h4 : γ.den τ ^ (-((2 - k : ℝ) : ℂ)) = γ.den τ ^ (k : ℂ) * (γ.den τ)⁻¹ ^ 2 := by
    rw [show (-((2 - k : ℝ) : ℂ)) = k + ((-2 : ℤ) : ℂ) by push_cast; ring, cpow_add _ _ h0,
      cpow_intCast, zpow_neg, zpow_ofNat, inv_pow]
  rw [shadow, dbar_slash γ k hτ hF, slash, shadow, h4, h3, ← h1]
  simp only [map_mul, map_pow, map_inv₀, conj_conj]
  ring

/-! ### The Bol operator -/

/-- **Bol's identity**: for `F` holomorphic on the upper half-plane,
`(d/dτ)^{n+1} [(cτ+d)^n F(γτ)] = (cτ+d)^{-(n+2)} F^{(n+1)}(γτ)` there. -/
theorem bol_identity (hF : DifferentiableOn ℂ F {z | 0 < z.im}) (n : ℕ) :
    ∀ τ : ℂ, 0 < τ.im → iteratedDeriv (n + 1) (fun z => γ.den z ^ n * F (γ.act z)) τ =
      (γ.den τ)⁻¹ ^ (n + 2) * iteratedDeriv (n + 1) F (γ.act τ) := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hact : ∀ τ : ℂ, 0 < τ.im → 0 < (γ.act τ).im := fun τ hτ => by
    rw [act_im γ hτ]
    exact div_pos hτ (pow_pos (norm_pos_iff.2 (den_ne_zero γ hτ)) 2)
  -- the derivatives of `F` are holomorphic
  have hFn : ∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n F) {z | 0 < z.im} := fun n => by
    induction n with
    | zero => simpa using hF
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv hU
  have hd : ∀ (n : ℕ) (τ : ℂ), 0 < τ.im → HasDerivAt (fun z => iteratedDeriv n F (γ.act z))
      (iteratedDeriv (n + 1) F (γ.act τ) * (γ.den τ)⁻¹ ^ 2) τ := fun n τ hτ => by
    have h1 : HasDerivAt (iteratedDeriv n F) (iteratedDeriv (n + 1) F (γ.act τ)) (γ.act τ) := by
      rw [iteratedDeriv_succ]
      exact ((hFn n).differentiableAt (hU.mem_nhds (hact τ hτ))).hasDerivAt
    exact h1.comp τ (hasDerivAt_act γ hτ)
  have hinv : ∀ (m : ℕ) (τ : ℂ), 0 < τ.im → HasDerivAt (fun z => (γ.den z)⁻¹ ^ m)
      (-(m * γ.c) * (γ.den τ)⁻¹ ^ (m + 1)) τ := fun m τ hτ => by
    have h0 := den_ne_zero γ hτ
    refine (((hasDerivAt_den γ τ).inv h0).pow m).congr_deriv ?_
    rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel, Pi.inv_apply, div_eq_mul_inv, ← inv_pow]
      push_cast
      ring
  induction n with
  | zero =>
    intro τ hτ
    simp only [pow_zero, one_mul, zero_add]
    rw [iteratedDeriv_one]
    have := (hd 0 τ hτ).deriv
    simp only [iteratedDeriv_zero, zero_add] at this
    rw [this]; ring
  | succ n ih =>
    intro τ hτ
    have h0 := den_ne_zero γ hτ
    set H : ℂ → ℂ := fun z => γ.den z ^ n * F (γ.act z) with hH
    -- one more derivative of the induction hypothesis
    have h1 : iteratedDeriv (n + 2) H τ =
        -((n + 2 : ℕ) * γ.c) * (γ.den τ)⁻¹ ^ (n + 3) * iteratedDeriv (n + 1) F (γ.act τ) +
          (γ.den τ)⁻¹ ^ (n + 2) * (iteratedDeriv (n + 2) F (γ.act τ) * (γ.den τ)⁻¹ ^ 2) := by
      rw [show n + 2 = (n + 1) + 1 from rfl, iteratedDeriv_succ]
      refine (((hinv (n + 2) τ hτ).mul (hd (n + 1) τ hτ)).congr_of_eventuallyEq ?_).deriv
      filter_upwards [eventually_im hτ] with z hz
      exact ih z hz
    -- `H` is holomorphic, so all its derivatives exist
    have hHd : DifferentiableOn ℂ H {z | 0 < z.im} := fun z hz =>
      (((hasDerivAt_den γ z).differentiableAt.pow n).mul
        (by simpa using (hd 0 z hz).differentiableAt)).differentiableWithinAt
    have hHn : ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv m H) {z | 0 < z.im} := fun m => by
      induction m with
      | zero => simpa using hHd
      | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv hU
    -- the derivatives of `(cτ+d) H`
    have h2 : ∀ m : ℕ, ∀ z : ℂ, 0 < z.im → iteratedDeriv (m + 1) (fun z => γ.den z * H z) z =
        γ.den z * iteratedDeriv (m + 1) H z + (m + 1) * γ.c * iteratedDeriv m H z := by
      intro m
      induction m with
      | zero =>
        intro z hz
        rw [zero_add, iteratedDeriv_one, iteratedDeriv_one, iteratedDeriv_zero]
        have h3 := (hHd.differentiableAt (hU.mem_nhds hz)).hasDerivAt
        have h4 : HasDerivAt (fun z => γ.den z * H z) (γ.c * H z + γ.den z * deriv H z) z :=
          (hasDerivAt_den γ z).mul h3
        rw [h4.deriv]
        push_cast; ring
      | succ m ihm =>
        intro z hz
        have h3 : ∀ i : ℕ, HasDerivAt (iteratedDeriv i H) (iteratedDeriv (i + 1) H z) z :=
          fun i => by
            rw [iteratedDeriv_succ]
            exact ((hHn i).differentiableAt (hU.mem_nhds hz)).hasDerivAt
        rw [iteratedDeriv_succ]
        have h4 := ((hasDerivAt_den γ z).mul (h3 (m + 1))).add
          ((h3 m).const_mul ((m + 1) * γ.c : ℂ))
        rw [(h4.congr_of_eventuallyEq (by
          filter_upwards [eventually_im hz] with w hw
          exact ihm w hw)).deriv]
        push_cast; ring
    have h3 : (fun z => γ.den z ^ (n + 1) * F (γ.act z)) = fun z => γ.den z * H z := by
      funext z; rw [hH]; ring
    rw [h3, h2 (n + 1) τ hτ, h1, ih τ hτ]
    have hx : γ.den τ * (γ.den τ)⁻¹ = 1 := mul_inv_cancel₀ h0
    push_cast
    linear_combination ((γ.den τ)⁻¹ ^ (n + 3) * iteratedDeriv (n + 2) F (γ.act τ) -
      (n + 2) * γ.c * (γ.den τ)⁻¹ ^ (n + 2) * iteratedDeriv (n + 1) F (γ.act τ)) * hx

/-- **The Bol operator takes weight `2-k` to weight `k`** (Remark 3.1, third row), for the integers
`k = n + 2 ≥ 2`: `D^{k-1} (F|_{2-k} γ) = (D^{k-1} F)|_k γ` for `F` holomorphic on the upper
half-plane. -/
theorem bol_slash (hF : DifferentiableOn ℂ F {z | 0 < z.im}) (n : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    bol n (slash (2 - (n + 2 : ℕ)) γ F) τ = slash (n + 2 : ℕ) γ (bol n F) τ := by
  have h0 := den_ne_zero γ hτ
  have h1 : slash (2 - (n + 2 : ℕ)) γ F = fun z => γ.den z ^ n * F (γ.act z) := by
    funext z
    rw [slash, show (-((2 - (n + 2 : ℕ) : ℝ) : ℂ)) = (n : ℂ) by push_cast; ring, cpow_natCast]
  rw [bol, h1, bol_identity γ hF n τ hτ, slash, bol, cpow_neg, ofReal_natCast, cpow_natCast]
  ring

/-! ### The ground state -/

/-- **The lowering operator on `y^{k/2} f`** (Section 5):
`L_k (y^{k/2} f) = -2i y^{k/2+1} ∂f/∂τ̄` at every point of the upper half-plane at which `f` is
differentiable. -/
theorem lower_ground (k : ℝ) {f : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im) (hf : DifferentiableAt ℝ f τ) :
    lower k (fun z => ((z.im ^ (k / 2) : ℝ) : ℂ) * f z) τ =
      -(2 * I * ((τ.im ^ (k / 2 + 1) : ℝ) : ℂ)) * dbar f τ := by
  have h1 : HasW (fun z : ℂ => ((z.im ^ (k / 2) : ℝ) : ℂ))
      (((k / 2 * τ.im ^ (k / 2 - 1) : ℝ) : ℂ) * (I / 2))
      (((k / 2 * τ.im ^ (k / 2 - 1) : ℝ) : ℂ) * (-I / 2)) τ := by
    have h2 : HasFDerivAt (fun z : ℂ => z.im ^ (k / 2))
        ((k / 2 * τ.im ^ (k / 2 - 1)) • (imCLM : ℂ →L[ℝ] ℝ)) τ :=
      (Real.hasDerivAt_rpow_const (p := k / 2) (.inl hτ.ne')).comp_hasFDerivAt τ
        imCLM.hasFDerivAt
    refine (ofRealCLM.hasFDerivAt.comp τ h2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    change ((k / 2 * τ.im ^ (k / 2 - 1) * v.im : ℝ) : ℂ) =
      ((k / 2 * τ.im ^ (k / 2 - 1) : ℝ) : ℂ) * (I / 2) * conj v +
        ((k / 2 * τ.im ^ (k / 2 - 1) : ℝ) : ℂ) * (-I / 2) * v
    have h3 := sub_conj_eq v
    rw [ofReal_mul]
    linear_combination (((k / 2 * τ.im ^ (k / 2 - 1) : ℝ) : ℂ)) *
      ((I / 2) * h3 + (v.im : ℂ) * I_sq)
  rw [lower, (h1.mul (hasW_of_differentiableAt hf)).dbar, sub_conj_eq]
  have h4 : ((τ.im ^ (k / 2) : ℝ) : ℂ) = ((τ.im ^ (k / 2 - 1) : ℝ) : ℂ) * τ.im := by
    rw [← ofReal_mul, ← Real.rpow_add_one hτ.ne', sub_add_cancel]
  rw [Real.rpow_add_one hτ.ne', ofReal_mul, h4]
  push_cast
  linear_combination (-(k / 2) * (τ.im : ℂ) * ((τ.im ^ (k / 2 - 1) : ℝ) : ℂ) * f τ) * I_sq +
    (2 * I * τ.im * dbar f τ) * h4

/-- **The ground state is a lowest-weight vector** (Section 5): the lowering operator annihilates
`y^{k/2} f` exactly where `∂f/∂τ̄ = 0`, and so for every constant `f`. -/
theorem lower_ground_eq_zero (k : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    (∀ {f : ℂ → ℂ}, DifferentiableAt ℝ f τ →
      (lower k (fun z => ((z.im ^ (k / 2) : ℝ) : ℂ) * f z) τ = 0 ↔ dbar f τ = 0)) ∧
    ∀ c : ℂ, lower k (fun z => ((z.im ^ (k / 2) : ℝ) : ℂ) * c) τ = 0 := by
  have h : ∀ {f : ℂ → ℂ}, DifferentiableAt ℝ f τ →
      (lower k (fun z => ((z.im ^ (k / 2) : ℝ) : ℂ) * f z) τ = 0 ↔ dbar f τ = 0) := fun hf => by
    rw [lower_ground k hτ hf, mul_eq_zero]
    refine ⟨fun h => h.resolve_left ?_, .inr⟩
    have := (Real.rpow_pos_of_pos hτ (k / 2 + 1)).ne'
    simp [this]
  refine ⟨h, fun c => (h (f := fun _ => c) (differentiableAt_const c)).2 ?_⟩
  exact (hasW_of_hasDerivAt (hasDerivAt_const τ c)).dbar

end MeasureDeformation
