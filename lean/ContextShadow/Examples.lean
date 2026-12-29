/-
"Every Context Casts a Shadow", Definition 3.1 and Remark 3.5: two conditions in the definition of a
mock modular form that cannot be left out. `IsMock` contains neither of them.

1. The integral that defines the completion need not converge. For `k = -2` the Eisenstein series
`E₄` is a modular form of weight `2-k = 4`, and it tends to `1` at `i∞`, so the integrand grows. In
general the integral diverges for `k ≤ 1` whenever the shadow has a nonzero limit at `i∞`. The
condition that is needed is that `g` is a cusp form or `k > 1`.

2. The growth condition (iii) does not follow from the other conditions. Take weight `0`, the shadow
`0`, and `f = exp(j)` with `j = E₄³/Δ`. This function is holomorphic, it satisfies conditions (i)
and (ii) of Definition 3.1, and it is its own completion. On the imaginary axis `Δ` is real and
positive with `Δ(iy) ≤ C e^{-2πy}`, and `E₄(iy)` tends to `1`, so `Re j(iy) ≥ c e^{2πy}` and
`|exp(j)|` is doubly exponential in `y`. So the completion is not a harmonic Maass form.
-/
import ContextShadow.HarmonicMaass
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.Discriminant

namespace ContextShadow

open Complex MeasureTheory Set Filter Topology ComplexConjugate MatrixGroups ModularForm
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open EisensteinSeries

/-! ### Divergence of the integral -/

/-- For `k ≤ 1` the integral of the completion diverges if the shadow has a nonzero limit at
`i∞`. -/
theorem not_integrableOn_form {k : ℝ} (hk : k ≤ 1) {g : ℂ → ℂ} {τ l : ℂ} (hl : l ≠ 0)
    (hg : Tendsto (fun s : ℝ => g (τ + s * I)) atTop (𝓝 l)) (hτ : 0 < τ.im) :
    ¬ IntegrableOn (fun s : ℝ => form k g τ (-conj τ + s * I)) (Ioi 0) := by
  intro h
  have hl0 : 0 < ‖l‖ := norm_pos_iff.2 hl
  obtain ⟨S, hS⟩ := eventually_atTop.1
    (hg.norm.eventually (lt_mem_nhds (show ‖l‖ / 2 < ‖l‖ by linarith)))
  set T : ℝ := max S (2 * τ.im + 1) with hT
  have hT1 : 1 ≤ T := by linarith [le_max_right S (2 * τ.im + 1)]
  have h1 : IntegrableOn (fun s : ℝ => s ^ (-1 : ℝ)) (Ioi T) := by
    refine ((h.mono_set (Ioi_subset_Ioi (by linarith))).norm.const_mul (4 / ‖l‖)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Ioi
      have hs : T < s := hs
      exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith))).continuousWithinAt
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
      have hs : T < s := hs
      have hs0 : 0 < s := by linarith
      have h2 := hS s ((le_max_left _ _).trans hs.le)
      have h3 : 2 * τ.im + 1 ≤ T := le_max_right _ _
      rw [form_ray, norm_mul, RCLike.norm_conj, norm_mul_I_cpow (by linarith),
        Real.norm_of_nonneg (by positivity)]
      have h4 : (2 * s) ^ (-1 : ℝ) ≤ (2 * τ.im + s) ^ (-k) :=
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      have h5 : ‖l‖ / 2 * (2 * s) ^ (-1 : ℝ) ≤ ‖g (τ + s * I)‖ * (2 * τ.im + s) ^ (-k) :=
        mul_le_mul h2.le h4 (by positivity) (norm_nonneg _)
      calc s ^ (-1 : ℝ) = 4 / ‖l‖ * (‖l‖ / 2 * (2 * s) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one, Real.rpow_neg_one]; field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
  rw [integrableOn_Ioi_rpow_iff (by linarith)] at h1
  linarith

lemma slash_level_one {w : ℤ} (F : ModularForm 𝒮ℒ w) (γ : SL(2, ℤ)) :
    (F : UpperHalfPlane → ℂ) ∣[(w : ℤ)] γ = F := by
  rw [SL_slash]
  exact SlashInvariantForm.slash_action_eqn F _ ⟨γ, rfl⟩

/-- **Definition 3.1 needs a cusp form if `k ≤ 1`.** The Eisenstein series `E₄` is a modular
form of weight `4 = 2 - k` for `k = -2`, and the integral in the definition of its completion
diverges at every point of the upper half-plane. -/
theorem eisenstein_diverges : IsModular (2 - (-2)) (fun _ => 1) ⊤ (ext E₄) ∧
    ∀ τ : ℂ, 0 < τ.im →
      ¬ IntegrableOn (fun s : ℝ => form (-2) (ext E₄) τ (-conj τ + s * I)) (Ioi 0) := by
  constructor
  · have hw : (2 : ℝ) - (-2) = ((4 : ℤ) : ℝ) := by norm_num
    rw [hw]
    refine ⟨holo_ext (ModularFormClass.holo E₄), fun _ _ => norm_one,
      fun γ _ τ hτ => law_ext (slash_level_one E₄ γ) hτ, fun A => ?_⟩
    obtain ⟨C, Y, h2⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.1
      (ModularFormClass.bdd_at_infty_slash E₄ A)
    refine ⟨C, max Y 1, fun τ hτ => ?_⟩
    have hτ0 : 0 < τ.im := one_pos.trans_le ((le_max_right _ _).trans hτ)
    rw [atCusp_ext E₄ A hτ0]
    exact h2 _ ((le_max_left _ _).trans hτ)
  · intro τ hτ
    refine not_integrableOn_form (by norm_num) one_ne_zero ?_ hτ
    refine (tendsto_E_atImInfty (k := 4) (by norm_num) ⟨2, rfl⟩).comp
      (g := E₄) (f := fun s : ℝ => UpperHalfPlane.ofComplex (τ + s * I)) ?_
    refine tendsto_comap_iff.2 ?_
    refine (tendsto_atTop_add_const_left _ τ.im tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with s hs
    have h1 : 0 < (τ + s * I).im := by rw [im_add_mul_I]; linarith
    rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos h1]
    exact (im_add_mul_I τ s).symm

/-! ### Growth at the cusp -/

/-- The modular function `E₄³/Δ`, extended to `ℂ`. -/
noncomputable def jFun (τ : ℂ) : ℂ :=
  ext E₄ τ ^ 3 / ext ModularForm.discriminant τ

lemma slash_discriminant (γ : SL(2, ℤ)) :
    ModularForm.discriminant ∣[(12 : ℤ)] γ = ModularForm.discriminant := by
  rw [← CuspForm.coe_discriminant, SL_slash]
  exact SlashInvariantForm.slash_action_eqn CuspForm.discriminant _ ⟨γ, rfl⟩

lemma ext_discriminant_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    ext ModularForm.discriminant τ ≠ 0 := by
  rw [ext_apply _ hτ]
  exact ModularForm.discriminant_ne_zero _

lemma differentiableOn_jFun : DifferentiableOn ℂ jFun upperHalfPlaneSet := by
  refine ((holo_ext (ModularFormClass.holo E₄)).pow 3).div ?_ fun τ hτ =>
    ext_discriminant_ne_zero hτ
  exact holo_ext (CuspFormClass.holo CuspForm.discriminant)

lemma jFun_act (γ : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) : jFun (act γ τ) = jFun τ := by
  have h1 := law_ext (slash_level_one E₄ γ) hτ
  have h2 := law_ext (slash_discriminant γ) hτ
  have h3 := den_ne_zero γ hτ.ne'
  have h4 : (((4 : ℤ) : ℝ) : ℂ) = ((4 : ℕ) : ℂ) := by norm_num
  have h5 : (((12 : ℤ) : ℝ) : ℂ) = ((12 : ℕ) : ℂ) := by norm_num
  have h6 := ext_discriminant_ne_zero hτ
  rw [one_mul, h4, cpow_natCast] at h1
  rw [one_mul, h5, cpow_natCast] at h2
  rw [jFun, jFun, h1, h2]
  field_simp

/-- For every `u` the function `exp(u j)` satisfies conditions (i) and (ii) of Definition 3.1 for
the weight `0` and the shadow `0`. -/
theorem isMock_exp_jFun (u : ℂ) :
    IsMock 0 (fun _ => 1) ⊤ (fun τ => exp (u * jFun τ)) (fun _ => 0) := by
  have h0 : ∀ (f : ℂ → ℂ) (τ : ℂ), completion 0 f (fun _ => 0) τ = f τ := by
    intro f τ
    simp [completion, eichler, rayInt, form]
  refine ⟨(differentiableOn_jFun.const_mul u).cexp, ⟨differentiableOn_const _,
    fun _ _ => by simp, fun _ _ _ _ => by simp, fun A => ⟨0, 0, fun τ _ => by simp [atCusp]⟩⟩,
    fun γ _ τ hτ => ?_⟩
  rw [h0, h0, jFun_act γ hτ]
  simp

/-- On the imaginary axis `Δ` is real and positive. -/
lemma discriminant_axis {t : ℝ} (ht : 0 < t) :
    ∃ x : ℝ, 0 < x ∧ ext ModularForm.discriminant (t * I) = x := by
  have him : 0 < ((t : ℂ) * I).im := by simpa using ht
  have h1 : ext ModularForm.discriminant (t * I) = ModularForm.eta (t * I) ^ 24 := by
    rw [ext_apply _ him]; rfl
  have h2 : ∃ x : ℝ, ModularForm.eta (t * I) = x := by
    set f : ℕ → ℝ := fun n => 1 - Real.exp (-(2 * Real.pi * t)) ^ (n + 1) with hf
    have hprod : ((∏' n, f n : ℝ) : ℂ) = ∏' n, ((f n : ℝ) : ℂ) :=
      Function.LeftInverse.map_tprod (g := ofRealHom.toMonoidHom) (f := f) continuous_ofReal
        continuous_re fun x => ofReal_re x
    refine ⟨Real.exp (-(2 * Real.pi * t / 24)) * ∏' n, f n, ?_⟩
    rw [ModularForm.eta, ofReal_mul, hprod]
    congr 1
    · rw [Function.Periodic.qParam, ofReal_exp]
      congr 1
      push_cast
      linear_combination (2 * Real.pi * t / 24 : ℂ) * I_mul_I
    · refine tprod_congr fun n => ?_
      rw [ModularForm.eta_q_eq_pow, hf]
      push_cast
      congr 3
      linear_combination (2 * Real.pi * t : ℂ) * I_mul_I
  obtain ⟨x, hx⟩ := h2
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact ModularForm.eta_ne_zero (z := t * I) him (by simpa using hx)
  exact ⟨x ^ 24, by positivity, by rw [h1, hx]; push_cast; rfl⟩

/-- On the imaginary axis `Re j` grows at least like `e^{2πy}`. -/
lemma jFun_lower : ∃ c Y : ℝ, 0 < c ∧ ∀ y : ℝ, Y ≤ y → 0 < y ∧
    c * Real.exp (2 * Real.pi * y) ≤ (jFun (y * I)).re := by
  have h1 : Tendsto (fun z : UpperHalfPlane => (E₄ z ^ 3).re) UpperHalfPlane.atImInfty (𝓝 1) := by
    have h := ((tendsto_E_atImInfty (k := 4) (by norm_num) ⟨2, rfl⟩).pow 3)
    simpa [Function.comp_def] using (continuous_re.tendsto _).comp h
  have h2 := CuspFormClass.exp_decay_atImInfty (h := 1) CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL
  obtain ⟨C, hC⟩ := h2.bound
  have h3 := (h1.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).and hC
  rw [UpperHalfPlane.atImInfty, eventually_comap] at h3
  obtain ⟨Y, hY⟩ := eventually_atTop.1 h3
  refine ⟨1 / 2 / (|C| + 1), max Y 1, by positivity, fun y hy => ?_⟩
  have hy0 : 0 < y := one_pos.trans_le ((le_max_right _ _).trans hy)
  have him : 0 < ((y : ℂ) * I).im := by simpa using hy0
  obtain ⟨h4, h5⟩ := hY y ((le_max_left _ _).trans hy) ⟨y * I, him⟩ (by simp)
  refine ⟨hy0, ?_⟩
  obtain ⟨x, hx, h6⟩ := discriminant_axis hy0
  have h7 : x ≤ (|C| + 1) * Real.exp (-(2 * Real.pi * y)) := by
    have h9 : ‖ModularForm.discriminant ⟨y * I, him⟩‖ = x := by
      rw [← ext_apply ModularForm.discriminant him, h6, norm_real, Real.norm_of_nonneg hx.le]
    rw [← h9]
    refine (show _ ≤ _ from h5).trans ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have h8 : -2 * Real.pi * (UpperHalfPlane.im ⟨y * I, him⟩) / 1 = -(2 * Real.pi * y) := by
      have : UpperHalfPlane.im ⟨y * I, him⟩ = y := by simp [UpperHalfPlane.im]
      rw [this]; ring
    rw [h8]
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (Real.exp_pos _).le
  rw [jFun, h6, ext_apply _ him, div_ofReal_re, le_div_iff₀ hx]
  have h8 : Real.exp (2 * Real.pi * y) * Real.exp (-(2 * Real.pi * y)) = 1 := by
    rw [← Real.exp_add]; simp
  calc _ ≤ 1 / 2 / (|C| + 1) * Real.exp (2 * Real.pi * y) *
        ((|C| + 1) * Real.exp (-(2 * Real.pi * y))) :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = 1 / 2 := by
      field_simp
      linear_combination h8
    _ ≤ _ := h4.le

/-- **The growth condition is not automatic.** `exp(j)` satisfies conditions (i) and (ii) of
Definition 3.1 for the weight `0`, the group `SL(2,ℤ)` and the shadow `0`, and its completion is not
a harmonic Maass form. -/
theorem exp_jFun_not_isHarmonicMaass :
    IsMock 0 (fun _ => 1) ⊤ (fun τ => exp (jFun τ)) (fun _ => 0) ∧
    IsCuspForm (2 - 0) (fun _ => conj (1 : ℂ)) ⊤ (fun _ => 0) ∧
    ¬ IsHarmonicMaass 0 (fun _ => 1) ⊤
      (completion 0 (fun τ => exp (jFun τ)) (fun _ => 0)) := by
  have hm : IsMock 0 (fun _ => 1) ⊤ (fun τ => exp (jFun τ)) (fun _ => 0) := by
    simpa using isMock_exp_jFun 1
  refine ⟨hm, ⟨hm.shadow, fun A ε hε => ⟨0, fun τ _ => by simpa [atCusp] using hε.le⟩⟩,
    fun hcon => ?_⟩
  obtain ⟨C, d, Y₁, h2⟩ := hcon.growth 1
  obtain ⟨c, Y, hc, hj⟩ := jFun_lower
  have key : ∀ y : ℝ, max Y (max Y₁ 1) ≤ y →
      c * Real.exp (2 * Real.pi * y) ≤ Real.log (|C| + 1) + d * y := by
    intro y hy
    obtain ⟨hy0, hjy⟩ := hj y ((le_max_left _ _).trans hy)
    have him : ((y : ℂ) * I).im = y := by simp
    have h3 := h2 (y * I) (by
      rw [him]; exact (le_max_left _ _).trans ((le_max_right _ _).trans hy))
    rw [atCusp_one, him] at h3
    have h4 : Real.exp (jFun (y * I)).re ≤ (|C| + 1) * Real.exp (d * y) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C] : C ≤ |C| + 1)
        (Real.exp_pos _).le)
      simpa [completion, eichler, rayInt, form, norm_exp] using h3
    have h6 := Real.log_le_log (Real.exp_pos _) h4
    rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h6
    exact hjy.trans h6
  -- an exponential eventually exceeds a linear function
  have hlim : Tendsto (fun y : ℝ => (Real.log (|C| + 1) + d * y) * Real.exp (-(2 * Real.pi) * y))
      atTop (𝓝 0) := by
    have hp : 0 < 2 * Real.pi := by have := Real.pi_pos; positivity
    have l1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (2 * Real.pi) hp
    have l2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (2 * Real.pi) hp
    have l3 := (l1.const_mul (Real.log (|C| + 1))).add (l2.const_mul d)
    simp only [Real.rpow_zero, Real.rpow_one, one_mul, mul_zero, add_zero] at l3
    refine l3.congr fun y => ?_
    ring
  obtain ⟨y, hy1, hy2⟩ := ((hlim.eventually (gt_mem_nhds hc)).and
    (eventually_ge_atTop (max Y (max Y₁ 1)))).exists
  have h5 := mul_le_mul_of_nonneg_right (key y hy2) (Real.exp_pos (-(2 * Real.pi) * y)).le
  have h6 : Real.exp (2 * Real.pi * y) * Real.exp (-(2 * Real.pi) * y) = 1 := by
    rw [← Real.exp_add]; simp
  rw [mul_assoc, h6, mul_one] at h5
  linarith

end ContextShadow
