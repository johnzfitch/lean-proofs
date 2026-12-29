/-
"Every Context Casts a Shadow", proof of Theorem 3.9: how the non-holomorphic Eichler integral
changes under a matrix of `SL(2,ℤ)`, for a real weight and a multiplier.

If `g(γτ) = conj(ν) (cτ+d)^{2-k} g(τ)` with `|ν| = 1`, then
`g*(γτ) = ν (cτ+d)^k (g*(τ) - P_γ(τ))`, where `P_γ(τ) = c_k ∫_{d/c}^{i∞} conj(g(-z̄)) (z+τ)^{-k} dz`
and `P_γ = 0` for `c = 0`. The substitution `z = γ'w` of the paper is carried out on
antiderivatives: `w ↦ ∫_{γ'w}^{i∞}` and a multiple of `w ↦ ∫_w^{i∞}` have the same derivative on the
upper half-plane, so they differ by a constant, and the constant is found at the end of the path.
For non-integral `k` the powers are principal branches, and `branch_identity` shows that their
arguments fit together.
-/
import ContextShadow.Eichler
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

namespace ContextShadow

open Complex MeasureTheory Set Filter Topology ComplexConjugate MatrixGroups
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-! ### The action of `SL(2,ℤ)` -/

/-- The denominator `cτ+d`. -/
def den (γ : SL(2, ℤ)) (τ : ℂ) : ℂ := (γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)

/-- The action `γτ = (aτ+b)/(cτ+d)` on complex numbers. -/
noncomputable def act (γ : SL(2, ℤ)) (τ : ℂ) : ℂ := ((γ 0 0 : ℂ) * τ + (γ 0 1 : ℂ)) / den γ τ

/-- The action agrees with the one in Mathlib on the upper half-plane. -/
lemma act_coe (γ : SL(2, ℤ)) (τ : UpperHalfPlane) : act γ τ = ((γ • τ : UpperHalfPlane) : ℂ) := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp [act, den]

lemma det_eq (γ : SL(2, ℤ)) : (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := γ.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

lemma det_eq_real (γ : SL(2, ℤ)) : (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := γ.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

lemma den_im (γ : SL(2, ℤ)) (τ : ℂ) : (den γ τ).im = γ 1 0 * τ.im := by simp [den]

lemma den_ne_zero (γ : SL(2, ℤ)) {τ : ℂ} (hτ : τ.im ≠ 0) : den γ τ ≠ 0 := by
  intro h
  have h1 := congrArg im h
  rw [den_im, zero_im, mul_eq_zero] at h1
  have h2 : (γ 1 0 : ℝ) = 0 := h1.resolve_right hτ
  have h3 : (γ 1 0 : ℂ) = 0 := by exact_mod_cast h2
  have h4 : (γ 1 1 : ℂ) = 0 := by simpa [den, h3] using h
  have h5 := det_eq γ
  rw [h3, h4] at h5
  simp at h5

lemma act_im (γ : SL(2, ℤ)) (τ : ℂ) : (act γ τ).im = τ.im / normSq (den γ τ) := by
  have h := det_eq_real γ
  rw [act, div_eq_mul_inv, inv_def, ← mul_assoc, im_mul_ofReal, div_eq_mul_inv]
  congr 1
  simp [den]
  linear_combination τ.im * h

lemma act_im_pos (γ : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) : 0 < (act γ τ).im := by
  rw [act_im]
  exact div_pos hτ (normSq_pos.2 (den_ne_zero γ hτ.ne'))

/-- The matrix `γ' = (a, -b; -c, d)`. -/
def flip (γ : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨!![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1], by
    have h := γ.det_coe
    rw [Matrix.det_fin_two] at h
    rw [Matrix.det_fin_two_of]
    linarith⟩

lemma den_flip (γ : SL(2, ℤ)) (w : ℂ) : den (flip γ) w = -(γ 1 0 : ℂ) * w + γ 1 1 := by
  simp [den, flip]

lemma act_flip (γ : SL(2, ℤ)) (w : ℂ) :
    act (flip γ) w = ((γ 0 0 : ℂ) * w - γ 0 1) / den (flip γ) w := by
  simp [act, flip, sub_eq_add_neg]

/-- `-w̄` is mapped by `γ` to `-conj(γ'w)`. -/
lemma act_neg_conj (γ : SL(2, ℤ)) (w : ℂ) : act γ (-conj w) = -conj (act (flip γ) w) := by
  rw [act_flip, den_flip, act, den, map_div₀, neg_div']
  simp [sub_eq_neg_add]

lemma den_neg_conj (γ : SL(2, ℤ)) (w : ℂ) : den γ (-conj w) = conj (den (flip γ) w) := by
  rw [den_flip, den]; simp

/-- `γ'w + γτ = (w+τ)/((-cw+d)(cτ+d))`. -/
lemma act_flip_add (γ : SL(2, ℤ)) {w τ : ℂ} (hw : w.im ≠ 0) (hτ : τ.im ≠ 0) :
    act (flip γ) w + act γ τ = (w + τ) / (den (flip γ) w * den γ τ) := by
  have h1 := den_ne_zero (flip γ) hw
  have h2 := den_ne_zero γ hτ
  have h3 := det_eq γ
  rw [act_flip, act, div_add_div _ _ h1 h2]
  congr 1
  rw [den_flip, den]
  linear_combination (w + τ) * h3

/-! ### Principal branches -/

lemma log_im_pos_of_im_pos {z : ℂ} (h : 0 < z.im) : 0 < (log z).im ∧ (log z).im < Real.pi := by
  rw [log_im]
  refine ⟨?_, ?_⟩
  · exact lt_of_le_of_ne (arg_nonneg_iff.2 h.le) fun h0 => by
      have := (arg_eq_zero_iff.1 h0.symm).2
      linarith
  · exact lt_of_le_of_ne (arg_le_pi z) fun h0 => by
      have := (arg_eq_pi_iff.1 h0).2
      linarith

lemma log_im_neg_of_im_neg {z : ℂ} (h : z.im < 0) : -Real.pi < (log z).im ∧ (log z).im < 0 := by
  rw [log_im]
  exact ⟨neg_pi_lt_arg z, arg_neg_iff.2 h⟩

lemma eq_of_exp_eq {a b : ℂ} (h : exp a = exp b) (h1 : a.im - b.im < 2 * Real.pi)
    (h2 : -(2 * Real.pi) < a.im - b.im) : a = b := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  have h3 : a.im - b.im = n * (2 * Real.pi) := by
    rw [hn]; simp
  have hp := Real.pi_pos
  rw [h3] at h1 h2
  have h4 : (n : ℝ) < 1 := by nlinarith
  have h5 : (-1 : ℝ) < n := by nlinarith
  have h6 : n = 0 := by
    have h4 : n < 1 := by exact_mod_cast h4
    have h5 : -1 < n := by exact_mod_cast h5
    omega
  rw [hn, h6]; simp

/-- The arguments of `cτ+d` and `cu+d` differ by less than `π`. -/
lemma arg_den_sub (γ : SL(2, ℤ)) {u τ : ℂ} (hu : 0 < u.im) (hτ : 0 < τ.im) :
    |(log (den γ τ)).im - (log (den γ u)).im| < Real.pi := by
  have hp := Real.pi_pos
  rcases lt_trichotomy (γ 1 0) 0 with hc | hc | hc
  · have hc' : (γ 1 0 : ℝ) < 0 := by exact_mod_cast hc
    have h1 := log_im_neg_of_im_neg (z := den γ τ)
      (by rw [den_im]; exact mul_neg_of_neg_of_pos hc' hτ)
    have h2 := log_im_neg_of_im_neg (z := den γ u)
      (by rw [den_im]; exact mul_neg_of_neg_of_pos hc' hu)
    rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have h1 : den γ τ = den γ u := by simp [den, hc]
    rw [h1, sub_self, abs_zero]; exact hp
  · have hc' : (0 : ℝ) < γ 1 0 := by exact_mod_cast hc
    have h1 := log_im_pos_of_im_pos (z := den γ τ) (by rw [den_im]; positivity)
    have h2 := log_im_pos_of_im_pos (z := den γ u) (by rw [den_im]; positivity)
    rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- `log(w+τ) = log(γ'w+γτ) + conj(log(cu+d)) + log(cτ+d)` for `u = -w̄`, with principal branches
throughout. -/
lemma branch_identity (γ : SL(2, ℤ)) {w τ : ℂ} (hw : 0 < w.im) (hτ : 0 < τ.im) :
    log (w + τ) = log (act (flip γ) w + act γ τ) + conj (log (den γ (-conj w))) +
      log (den γ τ) := by
  have hu : 0 < (-conj w).im := by simpa using hw
  have h1 : w + τ ≠ 0 := fun h => by
    have := congrArg im h; simp at this; linarith
  have h2 : 0 < (act (flip γ) w + act γ τ).im := by
    rw [add_im]; exact add_pos (act_im_pos _ hw) (act_im_pos _ hτ)
  have h3 : act (flip γ) w + act γ τ ≠ 0 := fun h => by rw [h] at h2; simp at h2
  have h4 := den_ne_zero (flip γ) hw.ne'
  have h5 := den_ne_zero γ hτ.ne'
  have h6 := den_ne_zero γ hu.ne'
  have h7 := log_im_pos_of_im_pos (z := w + τ) (by rw [add_im]; linarith)
  have h8 := log_im_pos_of_im_pos h2
  have h9 := abs_lt.1 (arg_den_sub γ hu hτ)
  have hp := Real.pi_pos
  refine eq_of_exp_eq ?_ ?_ ?_
  · rw [exp_add, exp_add, exp_log h1, exp_log h3, exp_conj, exp_log h6, exp_log h5,
      den_neg_conj, conj_conj, act_flip_add γ hw.ne' hτ.ne']
    field_simp
  · simp only [add_im, conj_im]; linarith [h9.1, h9.2, h8.1, h8.2, h7.1, h7.2]
  · simp only [add_im, conj_im]; linarith [h9.1, h9.2, h8.1, h8.2, h7.1, h7.2]

/-- The same identity for a real power. -/
lemma cpow_branch (γ : SL(2, ℤ)) (p : ℝ) {w τ : ℂ} (hw : 0 < w.im) (hτ : 0 < τ.im) :
    (w + τ) ^ (p : ℂ) = (act (flip γ) w + act γ τ) ^ (p : ℂ) *
      conj (den γ (-conj w) ^ (p : ℂ)) * den γ τ ^ (p : ℂ) := by
  have hu : 0 < (-conj w).im := by simpa using hw
  have h1 : w + τ ≠ 0 := fun h => by
    have := congrArg im h; simp at this; linarith
  have h2 : 0 < (act (flip γ) w + act γ τ).im := by
    rw [add_im]; exact add_pos (act_im_pos _ hw) (act_im_pos _ hτ)
  have h3 : act (flip γ) w + act γ τ ≠ 0 := fun h => by rw [h] at h2; simp at h2
  have h5 := den_ne_zero γ hτ.ne'
  have h6 := den_ne_zero γ hu.ne'
  rw [cpow_def_of_ne_zero h1, cpow_def_of_ne_zero h3, cpow_def_of_ne_zero h5,
    cpow_def_of_ne_zero h6, branch_identity γ hw hτ, ← exp_conj, ← exp_add, ← exp_add, map_mul,
    conj_ofReal]
  congr 1; ring

/-! ### Transport of the integrand -/

/-- The transformation law of a shadow under one matrix: `g(γτ) = conj(ν) (cτ+d)^{2-k} g₁(τ)`. For a
modular form and `γ` in its group, `g₁ = g`. The general case describes `g` near the cusp
`γ(i∞)`. -/
def ShadowLaw (k : ℝ) (ν : ℂ) (γ : SL(2, ℤ)) (g g₁ : ℂ → ℂ) : Prop :=
  ∀ τ : ℂ, 0 < τ.im → g (act γ τ) = conj ν * den γ τ ^ ((2 - k : ℝ) : ℂ) * g₁ τ

/-- The powers of `-cw+d` cancel: `form_{γτ}(γ'w) = ν (cτ+d)^k (-cw+d)² form_τ(w)`,
with `g₁` on the right. -/
lemma form_act {k : ℝ} {ν : ℂ} {γ : SL(2, ℤ)} {g g₁ : ℂ → ℂ} (hg : ShadowLaw k ν γ g g₁) {w τ : ℂ}
    (hw : 0 < w.im) (hτ : 0 < τ.im) : form k g (act γ τ) (act (flip γ) w) =
      ν * den γ τ ^ (k : ℂ) * den (flip γ) w ^ 2 * form k g₁ τ w := by
  have hu : 0 < (-conj w).im := by simpa using hw
  have h5 := den_ne_zero γ hτ.ne'
  have h6 := den_ne_zero γ hu.ne'
  have hb := cpow_branch γ (-k) hw hτ
  rw [ofReal_neg] at hb
  have h7 : conj (den γ (-conj w) ^ ((2 - k : ℝ) : ℂ)) =
      den (flip γ) w ^ 2 * conj (den γ (-conj w) ^ (-(k : ℂ))) := by
    have : ((2 - k : ℝ) : ℂ) = ((2 : ℕ) : ℂ) + -(k : ℂ) := by push_cast; ring
    rw [this, cpow_add _ _ h6, cpow_natCast, map_mul, map_pow, den_neg_conj, conj_conj]
  have h8 : den γ τ ^ (k : ℂ) * den γ τ ^ (-(k : ℂ)) = 1 := by
    rw [← cpow_add _ _ h5]; simp
  rw [form, ← act_neg_conj, hg _ hu, form, hb, map_mul, map_mul, conj_conj, h7]
  linear_combination -(ν * den (flip γ) w ^ 2 * conj (den γ (-conj w) ^ (-(k : ℂ))) *
    conj (g₁ (-conj w)) * (act (flip γ) w + act γ τ) ^ (-(k : ℂ))) * h8

lemma hasDerivAt_act (γ : SL(2, ℤ)) {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (act γ) ((den γ w ^ 2)⁻¹) w := by
  have h0 := den_ne_zero γ hw.ne'
  have h1 : HasDerivAt (fun w : ℂ => (γ 0 0 : ℂ) * w + (γ 0 1 : ℂ)) (γ 0 0 : ℂ) w := by
    simpa using ((hasDerivAt_id w).const_mul (γ 0 0 : ℂ)).add_const (γ 0 1 : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => (γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)) (γ 1 0 : ℂ) w := by
    simpa using ((hasDerivAt_id w).const_mul (γ 1 0 : ℂ)).add_const (γ 1 1 : ℂ)
  refine (h1.div h2 h0).congr_deriv ?_
  have h3 := det_eq γ
  rw [den] at *
  field_simp
  linear_combination h3

/-! ### Properties of the integrand -/

lemma differentiableOn_conj_neg {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g upperHalfPlaneSet) :
    DifferentiableOn ℂ (fun z => conj (g (-conj z))) upperHalfPlaneSet := by
  intro z hz
  have h1 : -conj z ∈ upperHalfPlaneSet := by
    rw [mem_uhp] at *; simpa using hz
  have h2 := (hg.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds h1)).hasDerivAt
  have h3 : HasDerivAt (fun w => g (-w)) (-deriv g (-conj z)) (conj z) := by
    simpa [Function.comp_def] using h2.comp (conj z) (hasDerivAt_neg (conj z))
  have h4 := h3.conj_conj
  rw [conj_conj] at h4
  exact h4.differentiableAt.differentiableWithinAt

lemma differentiableOn_form (k : ℝ) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g upperHalfPlaneSet)
    {τ : ℂ} (hτ : 0 < τ.im) : DifferentiableOn ℂ (form k g τ) upperHalfPlaneSet := by
  refine (differentiableOn_conj_neg hg).mul fun z hz => ?_
  refine DifferentiableAt.differentiableWithinAt ?_
  refine (differentiableAt_id.add_const τ).cpow_const (Or.inr ?_)
  rw [mem_uhp] at hz
  simp only [id_eq, add_im]
  positivity

/-- The integrand decays near `i∞` like `(Im w)^{-(k+r)}`, uniformly on vertical strips. -/
lemma form_decay {k : ℝ} {g : ℂ → ℂ} (h : ShadowDecay k g) {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ X : ℝ, ∃ C : ℝ, ∀ w : ℂ, |w.re| ≤ X → 1 ≤ w.im →
      ‖form k g τ w‖ ≤ C * w.im ^ (-ρ) := by
  obtain ⟨C, r, hr, hd⟩ := h.decay
  refine ⟨k + r, hr, fun X => ⟨|C| * (|X| + 1 + ‖τ‖) ^ |k|, fun w hw h1 => ?_⟩⟩
  have h0 : 0 < w.im := by linarith
  have hK : 1 ≤ |X| + 1 + ‖τ‖ := by linarith [abs_nonneg X, norm_nonneg τ]
  have h2 : w.im ≤ ‖w + τ‖ := by
    refine le_trans ?_ (abs_im_le_norm _)
    rw [add_im, abs_of_pos (by linarith)]; linarith
  have h3 : ‖w + τ‖ ≤ (|X| + 1 + ‖τ‖) * w.im := by
    have h4 : ‖w‖ ≤ |X| + w.im := by
      refine (norm_le_abs_re_add_abs_im w).trans ?_
      rw [abs_of_pos h0]
      linarith [hw.trans (le_abs_self X)]
    have h5 := norm_add_le w τ
    nlinarith [abs_nonneg X, norm_nonneg τ]
  have h4 : ‖(w + τ) ^ (-(k : ℂ))‖ ≤ (|X| + 1 + ‖τ‖) ^ |k| * w.im ^ (-k) := by
    rw [← ofReal_neg, norm_cpow_real]
    exact rpow_neg_le_of_comparable h0 (by linarith)
      ((div_le_self h0.le hK).trans h2) h3
  have h5 : ‖g (-conj w)‖ ≤ |C| * w.im ^ (-r) := by
    have h6 := hd (-conj w) (by simpa using h1)
    simp only [neg_im, conj_im, neg_neg] at h6
    exact h6.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg h0.le _))
  rw [form, norm_mul, RCLike.norm_conj]
  calc _ ≤ (|C| * w.im ^ (-r)) * ((|X| + 1 + ‖τ‖) ^ |k| * w.im ^ (-k)) :=
        mul_le_mul h5 h4 (norm_nonneg _) (by positivity)
    _ = _ := by rw [neg_add, Real.rpow_add h0]; ring

/-- The antiderivative `w ↦ ∫_w^{i∞} form_τ` on the upper half-plane. -/
lemma hasDerivAt_rayInt_form {k : ℝ} {g : ℂ → ℂ} (h : ShadowDecay k g) {τ w : ℂ}
    (hτ : 0 < τ.im) (hw : 0 < w.im) :
    HasDerivAt (rayInt (form k g τ)) (-form k g τ w) w := by
  obtain ⟨ρ, hρ, hd⟩ := form_decay h hτ
  exact hasDerivAt_rayInt (differentiableOn_form k h.holo hτ) hρ hd hw

lemma tendsto_rayInt_form {k : ℝ} {g : ℂ → ℂ} (h : ShadowDecay k g) {τ : ℂ} (hτ : 0 < τ.im)
    (x : ℝ) : Tendsto (fun T : ℝ => rayInt (form k g τ) (x + T * I)) atTop (𝓝 0) := by
  obtain ⟨ρ, hρ, hd⟩ := form_decay h hτ
  exact tendsto_rayInt (differentiableOn_form k h.holo hτ).continuousOn hρ hd x

/-- If the integrand is integrable down to the real axis, the integral from `x + iT` tends to the
integral from `x` as `T → 0`. -/
lemma tendsto_rayInt_zero {h : ℂ → ℂ} {x : ℂ}
    (hi : IntegrableOn (fun s : ℝ => h (x + s * I)) (Ioi 0)) :
    Tendsto (fun T : ℝ => rayInt h (x + T * I)) (𝓝[>] 0) (𝓝 (rayInt h x)) := by
  have h1 : ∀ T : ℝ, 0 < T → rayInt h (x + T * I) =
      ∫ s in Ioi (0 : ℝ), (Ioi T).indicator (fun s : ℝ => h (x + s * I) * I) s := by
    intro T hT
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_right
      (Ioi_subset_Ioi hT.le), rayInt]
    have h2 : ∫ s in Ioi (0 : ℝ), h (x + ((s + T : ℝ) : ℂ) * I) * I =
        ∫ s in Ioi T, h (x + s * I) * I := by
      have h3 := (measurePreserving_add_right volume T).setIntegral_preimage_emb
        (measurableEmbedding_addRight T) (fun s : ℝ => h (x + s * I) * I) (Ioi T)
      rw [← h3]
      simp
    rw [← h2]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only
    congr 2
    push_cast; ring
  have h3 : Tendsto (fun T : ℝ => ∫ s in Ioi (0 : ℝ),
      (Ioi T).indicator (fun s : ℝ => h (x + s * I) * I) s) (𝓝[>] 0) (𝓝 (rayInt h x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖h (x + s * I) * I‖)
      (Eventually.of_forall fun T => ((hi.mul_const I).aestronglyMeasurable).indicator
        measurableSet_Ioi) (Eventually.of_forall fun T => Eventually.of_forall fun s =>
        norm_indicator_le_norm_self _ _) (hi.mul_const I).norm ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (mem_Ioi.1 hs)] with T hT
    rw [indicator_of_mem (mem_Ioi.2 hT.2)]
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT using (h1 T hT).symm

/-- `γ'(d/c + is) = -a/c + i/(c² s)`. -/
lemma act_flip_cusp (γ : SL(2, ℤ)) (hc : γ 1 0 ≠ 0) {s : ℝ} (hs : 0 < s) :
    act (flip γ) ((γ 1 1 / γ 1 0 : ℝ) + s * I) =
      ((-(γ 0 0) / γ 1 0 : ℝ) : ℂ) + ((1 / ((γ 1 0 : ℝ) ^ 2 * s) : ℝ) : ℂ) * I := by
  have h1 : (γ 1 0 : ℂ) ≠ 0 := by exact_mod_cast hc
  have h2 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h3 := det_eq γ
  have h4 : den (flip γ) ((γ 1 1 / γ 1 0 : ℝ) + s * I) = -(γ 1 0 : ℂ) * s * I := by
    rw [den_flip]; push_cast; field_simp; ring
  rw [act_flip, h4, div_eq_iff (by simp [h1, h2, I_ne_zero])]
  have h5 : I * I = -1 := I_mul_I
  have h6 : (γ 1 0 : ℂ) * (γ 1 0 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ h1
  have h7 : (s : ℂ) * (s : ℂ)⁻¹ = 1 := mul_inv_cancel₀ h2
  push_cast
  simp only [div_eq_mul_inv, one_mul, mul_inv]
  linear_combination (γ 1 0 : ℂ)⁻¹ * h3 + ((γ 0 1 : ℂ) - γ 0 0 * s * I +
    (γ 1 0 : ℂ)⁻¹ * I * I * (s * (s : ℂ)⁻¹)) * h6 + (γ 1 0 : ℂ)⁻¹ * I * I * h7 +
    (γ 1 0 : ℂ)⁻¹ * h5

/-- The integrand is integrable down to the cusp `d/c`. -/
lemma integrableOn_form_cusp {k : ℝ} {ν : ℂ} {γ : SL(2, ℤ)} {g g₁ : ℂ → ℂ} (h : ShadowDecay k g)
    (h₁ : ShadowDecay k g₁) (hν : ‖ν‖ = 1) (hg : ShadowLaw k ν γ g g₁) (hc : γ 1 0 ≠ 0) {τ : ℂ}
    (hτ : 0 < τ.im) :
    IntegrableOn (fun s : ℝ => form k g₁ τ ((γ 1 1 / γ 1 0 : ℝ) + s * I)) (Ioi 0) := by
  have hc0 : (γ 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
  have hc1 : (1 : ℝ) ≤ (γ 1 0 : ℝ) ^ 2 := by
    have : 1 ≤ (γ 1 0) ^ 2 := by
      have := Int.one_le_abs hc
      nlinarith [sq_abs (γ 1 0)]
    exact_mod_cast this
  set c : ℝ := (γ 1 0 : ℝ) with hcdef
  set x : ℝ := (γ 1 1 : ℝ) / c with hx
  set δ : ℝ := 1 / c ^ 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hcont : ContinuousOn (fun s : ℝ => form k g₁ τ ((x : ℂ) + s * I)) (Ioi 0) := by
    refine (differentiableOn_form k h₁.holo hτ).continuousOn.comp (by fun_prop) fun s hs => ?_
    rw [mem_uhp]; simpa using hs
  -- near `i∞`
  obtain ⟨ρ, hρ, hd⟩ := form_decay h₁ hτ
  obtain ⟨C, hC⟩ := hd |x|
  have h1 : IntegrableOn (fun s : ℝ => form k g₁ τ ((x : ℂ) + s * I)) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (a := -ρ) (by linarith) one_pos).const_mul C).mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    have h2 := hC (x + s * I) (by simp) (by simpa using (mem_Ioi.1 hs).le)
    simpa using h2
  have h2 : IntegrableOn (fun s : ℝ => form k g₁ τ ((x : ℂ) + s * I)) (Icc δ 1) :=
    (hcont.mono fun s hs => mem_Ioi.2 (hδ0.trans_le hs.1)).integrableOn_compact isCompact_Icc
  -- near the cusp
  obtain ⟨C₁, r, hr, hd₁⟩ := h.decay
  have hcpt : ContinuousOn (fun s : ℝ => ((x : ℂ) + s * I + τ) ^ (-(k : ℂ))) (Icc 0 δ) := by
    refine ContinuousOn.cpow (by fun_prop) continuousOn_const fun s hs => Or.inr ?_
    have := hs.1
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, add_zero,
      zero_add]
    positivity
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcpt
  have h3 : IntegrableOn (fun s : ℝ => form k g₁ τ ((x : ℂ) + s * I)) (Ioc 0 δ) := by
    have h4 : IntegrableOn (fun s : ℝ => |C₁| * (c ^ 2) ^ r * |c| ^ (k - 2) * |M| * s ^ (k - 2 + r))
        (Ioc 0 δ) := by
      have h5 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ) (r := k - 2 + r)
        (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ0.le] at h5
      exact h5.const_mul _
    refine h4.mono' ((hcont.mono fun s hs => hs.1).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
    have hs0 : 0 < s := hs.1
    set u : ℂ := -conj ((x : ℂ) + s * I) with hu
    have hu0 : 0 < u.im := by rw [hu]; simpa using hs0
    have h6 : act γ u = ((-(-(γ 0 0) / c) : ℝ) : ℂ) + ((1 / (c ^ 2 * s) : ℝ) : ℂ) * I := by
      rw [hu, act_neg_conj, act_flip_cusp γ hc hs0]
      simp [hcdef, add_comm]
    have h7 : den γ u = ((c * s : ℝ) : ℂ) * I := by
      rw [hu, den_neg_conj, den_flip, hx]
      have : (c : ℂ) ≠ 0 := by exact_mod_cast hc0
      have h8 : (γ 1 0 : ℂ) = c := by rw [hcdef]; simp
      rw [h8]
      push_cast
      simp only [map_add, map_mul, map_neg, conj_ofReal, map_div₀, conj_I, map_intCast]
      field_simp
      ring
    have h8 : c ^ 2 * s ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hs.2 (sq_nonneg c)
      rwa [hδ, mul_one_div_cancel (by positivity)] at this
    have h9 : ‖g (act γ u)‖ ≤ |C₁| * (c ^ 2 * s) ^ r := by
      have h10 := hd₁ (act γ u) (by
        rw [h6]
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, add_zero,
          zero_add]
        exact (one_le_div (by positivity)).2 h8)
      have h11 : (act γ u).im = (c ^ 2 * s)⁻¹ := by
        rw [h6]
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, add_zero,
          zero_add, one_div]
      rw [h11, Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv] at h10
      exact h10.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have h10 : ‖g₁ u‖ ≤ (|c| * s) ^ (k - 2) * (|C₁| * (c ^ 2 * s) ^ r) := by
      have h11 := congrArg norm (hg u hu0)
      rw [norm_mul, norm_mul, RCLike.norm_conj, hν, one_mul, norm_cpow_real, h7, norm_mul, norm_I,
        mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hs0] at h11
      have h12 : 0 < |c| * s := mul_pos (abs_pos.2 hc0) hs0
      have h13 : ‖g₁ u‖ = (|c| * s) ^ (k - 2) * ‖g (act γ u)‖ := by
        rw [h11, ← mul_assoc, ← Real.rpow_add h12]
        simp
      rw [h13]
      exact mul_le_mul_of_nonneg_left h9 (by positivity)
    have h11 := (hM s ⟨hs0.le, hs.2⟩).trans (le_abs_self M)
    rw [form, norm_mul, RCLike.norm_conj]
    refine (mul_le_mul h10 h11 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (abs_nonneg c) hs0.le, Real.mul_rpow (by positivity) hs0.le,
      Real.rpow_add hs0]
    ring
  have h4 : Ioi (0 : ℝ) = Ioc 0 δ ∪ Icc δ 1 ∪ Ioi 1 := by
    have h5 : δ ≤ 1 := by rw [hδ]; exact (div_le_one (by positivity)).2 hc1
    ext s
    simp only [mem_Ioi, mem_union, mem_Ioc, mem_Icc]
    constructor
    · intro hs
      rcases le_total s δ with h | h
      · exact Or.inl (Or.inl ⟨hs, h⟩)
      · rcases le_or_gt s 1 with h' | h'
        · exact Or.inl (Or.inr ⟨h, h'⟩)
        · exact Or.inr h'
    · rintro ((h | h) | h)
      · exact h.1
      · exact hδ0.trans_le h.1
      · exact one_pos.trans h
  rw [h4]
  exact (h3.union h2).union h1

/-- **The transformation of the ray integral.** The path of `γτ` is carried by `γ'` to the path of
`τ`, up to the segment that ends at the cusp `d/c`. -/
theorem rayInt_act {k : ℝ} {ν : ℂ} {γ : SL(2, ℤ)} {g g₁ : ℂ → ℂ} (h : ShadowDecay k g)
    (h₁ : ShadowDecay k g₁) (hν : ‖ν‖ = 1) (hg : ShadowLaw k ν γ g g₁) {τ : ℂ} (hτ : 0 < τ.im) :
    rayInt (form k g (act γ τ)) (-conj (act γ τ)) = ν * den γ τ ^ (k : ℂ) *
      (rayInt (form k g₁ τ) (-conj τ) -
        if γ 1 0 = 0 then 0 else rayInt (form k g₁ τ) ((γ 1 1 / γ 1 0 : ℝ) : ℂ)) := by
  have hτ' := act_im_pos γ hτ
  set F : ℂ → ℂ := fun w => rayInt (form k g (act γ τ)) (act (flip γ) w) -
    ν * den γ τ ^ (k : ℂ) * rayInt (form k g₁ τ) w with hF
  have hd : ∀ w ∈ upperHalfPlaneSet, HasDerivAt F 0 w := by
    intro w hw
    have hw : 0 < w.im := hw
    have h1 := (hasDerivAt_rayInt_form h hτ' (act_im_pos (flip γ) hw)).comp w
      (hasDerivAt_act (flip γ) hw)
    refine (h1.sub ((hasDerivAt_rayInt_form h₁ hτ hw).const_mul
      (ν * den γ τ ^ (k : ℂ)))).congr_deriv ?_
    rw [form_act hg hw hτ]
    have h2 := den_ne_zero (flip γ) hw.ne'
    field_simp
    ring
  have hconst : ∀ w ∈ upperHalfPlaneSet, F w = F (-conj τ) := by
    intro w hw
    have hτ2 : -conj τ ∈ upperHalfPlaneSet := by rw [mem_uhp]; simpa using hτ
    exact isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd w hw).deriv) hw hτ2
  have hFτ : F (-conj τ) = rayInt (form k g (act γ τ)) (-conj (act γ τ)) -
      ν * den γ τ ^ (k : ℂ) * rayInt (form k g₁ τ) (-conj τ) := by
    have h1 := act_neg_conj (flip γ) τ
    have h2 : flip (flip γ) = γ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [flip]
    rw [h2] at h1
    rw [hF]; simp only
    rw [h1]
  split_ifs with hc
  · -- `γ` fixes `i∞`: the constant is found as `Im w → ∞`
    have hd0 : (γ 0 0 : ℂ) * γ 1 1 = 1 := by
      have := det_eq γ
      simpa [hc] using this
    have hd1 : (γ 1 1 : ℂ) ≠ 0 := right_ne_zero_of_mul_eq_one hd0
    have hd2 : (γ 0 0 : ℂ) = γ 1 1 := by
      have h1 : γ 0 0 * γ 1 1 = 1 := by exact_mod_cast hd0
      exact_mod_cast Int.eq_of_mul_eq_one h1
    have h1 : ∀ T : ℝ, act (flip γ) (((0 : ℝ) : ℂ) + T * I) =
        ((-(γ 0 1) / γ 1 1 : ℝ) : ℂ) + T * I := by
      intro T
      have h5 : den (flip γ) (((0 : ℝ) : ℂ) + T * I) = (γ 1 1 : ℂ) := by simp [den_flip, hc]
      rw [act_flip, h5, div_eq_iff hd1]
      push_cast
      field_simp
      linear_combination (T * I : ℂ) * hd2
    have h2 : Tendsto (fun T : ℝ => F (((0 : ℝ) : ℂ) + T * I)) atTop (𝓝 0) := by
      have h3 := (tendsto_rayInt_form h hτ' (-(γ 0 1) / γ 1 1)).sub
        ((tendsto_rayInt_form h₁ hτ 0).const_mul (ν * den γ τ ^ (k : ℂ)))
      rw [mul_zero, sub_zero] at h3
      refine h3.congr fun T => ?_
      rw [hF]; simp only
      rw [h1]
    have h3 : F (-conj τ) = 0 := by
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h2
      filter_upwards [eventually_gt_atTop 0] with T hT
      exact (hconst _ (by rw [mem_uhp]; simpa using hT)).symm
    rw [hFτ] at h3
    linear_combination h3
  · -- the constant is found as `w → d/c`
    have h1 : Tendsto (fun T : ℝ => F (((γ 1 1 / γ 1 0 : ℝ) : ℂ) + T * I)) (𝓝[>] 0)
        (𝓝 (0 - ν * den γ τ ^ (k : ℂ) * rayInt (form k g₁ τ) ((γ 1 1 / γ 1 0 : ℝ) : ℂ))) := by
      have hc0 : (γ 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
      have h2 := (tendsto_rayInt_zero (integrableOn_form_cusp h h₁ hν hg hc hτ)).const_mul
        (ν * den γ τ ^ (k : ℂ))
      have h3 : Tendsto (fun T : ℝ => 1 / ((γ 1 0 : ℝ) ^ 2 * T)) (𝓝[>] 0) atTop := by
        have h4 := tendsto_inv_nhdsGT_zero.const_mul_atTop
          (show 0 < ((γ 1 0 : ℝ) ^ 2)⁻¹ by positivity)
        refine h4.congr fun T => ?_
        rw [one_div, mul_inv]
      refine (((tendsto_rayInt_form h hτ' (-(γ 0 0) / γ 1 0)).comp h3).sub h2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with T hT
      rw [hF]; simp only [Function.comp_apply]
      rw [act_flip_cusp γ hc hT]
    have h3 : F (-conj τ) =
        0 - ν * den γ τ ^ (k : ℂ) * rayInt (form k g₁ τ) ((γ 1 1 / γ 1 0 : ℝ) : ℂ) := by
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
      filter_upwards [self_mem_nhdsWithin] with T hT
      exact (hconst _ (by rw [mem_uhp]; simpa using hT)).symm
    rw [hFτ] at h3
    linear_combination h3

end ContextShadow
