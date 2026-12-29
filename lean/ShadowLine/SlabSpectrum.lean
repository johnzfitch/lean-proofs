/-
"The Shadow Line", Definition 1.1 and Proposition 1.1: the Liouville transform of `L_k`, the
eigenvalues of the weighted Laplacian of `M_r` on height functions on the slab `1 < y < e^L`, the
limit `r → ∞`, and the Robin gauge.

The formula `-Δ_{k,r} f = sech² r · L_k f` of `ShadowLine/HeightOperator.lean` reduces the
problem to the operator `L_k` on `[1, e^L]`, whose spectrum is computed in the libraries
`RecencyOperator` and `ShadowTokens`. The Neumann condition says that the gradient of `f(y)` on
`M_r` is tangent to the two ends of the slab.

The limit `r → ∞`: `M_r` is moved by an isometry that fixes `p_∞` so that it passes through the
point with the coordinates `t = 0, ζ = 0, v = 0`. The limit is the horosphere through this point
(`limit_horosphere`), and a function of the height is constant on it (`height_horosphere`).
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import RecencyOperator.Gap
import ShadowLine.HeightOperator
import ShadowTokens.Modes

namespace ShadowLine

open Matrix RecencyOperator Filter Topology Set MeasureTheory

variable {m : ℕ}

/-! ### Definition 1.1 -/

/-- **Definition 1.1**, equations (1) and (2): the Liouville transform `u(t) = e^{αt} f(e^t)`,
`α = (k-1)/2`, turns `L_k` into `H_α = -∂_t² + α²`, that is `e^{αt} (L_k f)(e^t) = -u'' + α² u`. -/
theorem liouville_transform {k : ℝ} {f f' : ℝ → ℝ} {t : ℝ}
    (hf : ∀ᶠ y in 𝓝 (Real.exp t), HasDerivAt f (f' y) y)
    (hf' : DifferentiableAt ℝ f' (Real.exp t)) :
    Real.exp ((k - 1) / 2 * t) * recencyOp k f' (Real.exp t) =
      -deriv (deriv fun t => Real.exp ((k - 1) / 2 * t) * f (Real.exp t)) t +
        ((k - 1) / 2) ^ 2 * (Real.exp ((k - 1) / 2 * t) * f (Real.exp t)) := by
  have h := ShadowTokens.schrodinger_form (k := k) hf hf'
  have h1 : ∀ g : ℝ → ℝ, ShadowTokens.liouU k g =
      fun t => Real.exp ((k - 1) / 2 * t) * g (Real.exp t) := fun g => funext fun t => by
    rw [ShadowTokens.liouU]; congr 2; ring
  rw [h1, h1, ShadowTokens.V0] at h
  refine h.trans ?_
  ring

/-- **Definition 1.1** and equation (5): the Mellin transform of the lowest-weight vector
`y^{k/2} e^{-y}` in `L²(dy/y)` is `Γ(k/2 + iξ)`. So its spectral density under dilations is,
up to a constant factor, `|Γ(k/2 + iξ)|²`. -/
theorem mellin_lowest_weight {k : ℝ} (hk : 0 < k) (ξ : ℝ) :
    ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ ((k / 2 : ℂ) + Complex.I * ξ) * Complex.exp (-y) / y =
      Complex.Gamma (k / 2 + Complex.I * ξ) := by
  rw [Complex.Gamma_eq_integral (by simpa using hk), Complex.GammaIntegral]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hy : y ≠ 0)
  change _ = (Real.exp (-y) : ℂ) * (y : ℂ) ^ ((k / 2 : ℂ) + Complex.I * ξ - 1)
  rw [Complex.cpow_sub _ _ hy0, Complex.cpow_one]
  push_cast; ring

/-! ### The operator `L_k` on twice differentiable functions -/

lemma recencyDom_of_contDiff (k : ℝ) {Y : ℝ} (hY : 1 < Y) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (h0 : deriv f 1 = 0) (h1 : deriv f Y = 0) :
    RecencyDom k 1 Y f (deriv f) := by
  have hsub : Icc 1 Y ⊆ Ioi (0 : ℝ) := fun y hy => zero_lt_one.trans_le hy.1
  have hd : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := hf.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hg : ContDiffOn ℝ 1 (fun y => y ^ k * deriv f y) (Ioi 0) :=
    (contDiffOn_id.rpow_const_of_ne fun y hy => ne_of_gt hy).mul hd
  have hc : ContinuousOn (recencyOp k (deriv f)) (Ioi 0) := by
    have h2 : ContinuousOn (deriv fun y => y ^ k * deriv f y) (Ioi 0) :=
      (hg.deriv_of_isOpen (m := 0) isOpen_Ioi (by norm_num)).continuousOn
    exact ((continuousOn_id.rpow_const fun y hy => .inl (ne_of_gt hy)).neg).mul h2
  refine ⟨fun y hy => ?_, ?_, ?_, h0, h1⟩
  · exact ((hf.differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds (hsub hy))).hasDerivAt.hasDerivWithinAt
  · refine ContDiffOn.absolutelyContinuousOnInterval (hg.mono ?_)
    rw [uIcc_of_le hY.le]; exact hsub
  · have hc' := hc.mono hsub
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc'
    have hac : muP k 1 Y ≪ volume.restrict (Ioc 1 Y) := withDensity_absolutelyContinuous _ _
    have := isFiniteMeasure_muP (k := k) one_pos hY
    refine MemLp.of_bound (((hc'.mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc).mono_ac hac) C ((ae_muP_iff one_pos).2 ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hC y (Ioc_subset_Icc_self hy)

/-- The eigenfunction number `n` of `L_k` on `[1, e^L]`: `y^{-(k-1)/2} v_n(log y)`. -/
noncomputable def heightMode (k L : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  y ^ (-shift k) * mode (shift k) L n (Real.log y)

lemma contDiffOn_heightMode (k L : ℝ) (n : ℕ) : ContDiffOn ℝ 2 (heightMode k L n) (Ioi 0) := by
  have h1 : ContDiff ℝ 2 (mode (shift k) L n) := by
    cases n <;> simp only [mode] <;> fun_prop
  exact (contDiffOn_id.rpow_const_of_ne fun y hy => ne_of_gt hy).mul
    (h1.comp_contDiffOn (contDiffOn_id.log fun y hy => ne_of_gt hy))

lemma liouU_heightMode (k L : ℝ) (n : ℕ) :
    ShadowTokens.liouU k (heightMode k L n) = mode (shift k) L n := by
  funext t
  rw [ShadowTokens.liouU, heightMode, Real.log_exp, ← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
  rw [shift, show (k - 1) * t / 2 + t * -((k - 1) / 2) = 0 by ring, Real.exp_zero, one_mul]

/-- `L_k` multiplies the eigenfunction number `n` by `λ_n`. -/
lemma heightMode_eigen (k : ℝ) {L : ℝ} (hL : 0 < L) (n : ℕ) (t : ℝ) :
    recencyOp k (deriv (heightMode k L n)) (Real.exp t) =
      lam k L n * heightMode k L n (Real.exp t) := by
  have hf := contDiffOn_heightMode k L n
  have hd : ContDiffOn ℝ 1 (deriv (heightMode k L n)) (Ioi 0) :=
    hf.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have h1 := ShadowTokens.schrodinger_form (k := k) (t := t) (f := heightMode k L n)
    (f' := deriv (heightMode k L n)) (by
      filter_upwards [Ioi_mem_nhds (Real.exp_pos t)] with y hy
      exact ((hf.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hy)).hasDerivAt)
    ((hd.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds (Real.exp_pos t)))
  have h2 : deriv (mode (shift k) L n) = dmode (shift k) L n :=
    funext fun t => (hasDerivAt_mode (shift k) hL n t).deriv
  rw [liouU_heightMode, h2, (hasDerivAt_dmode (shift k) (shift k) hL n t).deriv,
    ← liouU_heightMode k L n, ShadowTokens.liouU, ShadowTokens.liouU, ShadowTokens.V0] at h1
  have h3 := Real.exp_pos ((k - 1) * t / 2)
  refine mul_left_cancel₀ h3.ne' (h1.trans ?_)
  rw [lam, shift]; ring

/-! ### The eigenvalues on the slab -/

/-- `f(y)` is an eigenfunction for the eigenvalue `l` of `-Δ_{k,r}` on the slab `1 < y < e^L` of
`M_r` with Neumann conditions at `y = 1` and `y = e^L`: it is not zero, the equation holds in the
slab, and at both ends the derivative of `f(y)` in the direction of the normal `∇t` is zero. The
function is taken twice continuously differentiable for `y > 0`. -/
structure IsHeightEigenfunction (m : ℕ) (k r L l : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 f (Ioi 0)
  ne_zero : ∃ y ∈ Icc 1 (Real.exp L), f y ≠ 0
  eigen : ∀ x : Idx m → ℝ, x none ∈ Ioo 0 L →
    -wlap (pullMetric (param r)) (fun x => Real.exp (x none) ^ (k + 2 * (m + 2 : ℕ) - 2))
      (fun x => f (Real.exp (x none))) x = l * f (Real.exp (x none))
  neumann : ∀ x : Idx m → ℝ, x none = 0 ∨ x none = L →
    gradInner (pullMetric (param r)) (fun x => x none) (fun x => f (Real.exp (x none))) x = 0

/-- The derivative of `f(y)` in the direction of `∇t` on `M_r`. -/
lemma gradInner_height {r : ℝ} {f : ℝ → ℝ} {f' : ℝ} {x : Idx m → ℝ}
    (h : HasDerivAt f f' (Real.exp (x none))) :
    gradInner (pullMetric (param r)) (fun x => x none) (fun x => f (Real.exp (x none))) x =
      (Real.cosh r ^ 2)⁻¹ * (f' * Real.exp (x none)) := by
  rw [gradInner]
  simp_rw [grad_height (φ := fun t => f (Real.exp t)) (h.comp _ (Real.hasDerivAt_exp _)),
    pd_comp none (hasDerivAt_id' _)]
  simp

/-- **Proposition 1.1**, the eigenvalues of `-Δ_{k,r}` on height functions on the slab
`1 < y < e^L` of `M_r` with Neumann conditions: they are `0` and
`sech² r ((k-1)²/4 + j²π²/L²)`, `j ≥ 1`, and there are no others. Here `n = m + 2`. -/
theorem slab_eigenvalues (m : ℕ) (k r : ℝ) {L : ℝ} (hL : 0 < L) (l : ℝ) :
    (∃ f, IsHeightEigenfunction m k r L l f) ↔ l = 0 ∨ ∃ j : ℕ, 1 ≤ j ∧
      l = (Real.cosh r ^ 2)⁻¹ * ((k - 1) ^ 2 / 4 + j ^ 2 * Real.pi ^ 2 / L ^ 2) := by
  have hc : 0 < Real.cosh r ^ 2 := pow_pos (Real.cosh_pos r) 2
  have hY : 1 < Real.exp L := Real.one_lt_exp_iff.2 hL
  have hlog : Real.log (Real.exp L / 1) = L := by rw [div_one, Real.log_exp]
  -- the equation on `M_r` is the equation for `L_k`
  have key : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 2 f (Ioi 0) → ∀ x : Idx m → ℝ,
      -wlap (pullMetric (param r)) (fun x => Real.exp (x none) ^ (k + 2 * (m + 2 : ℕ) - 2))
        (fun x => f (Real.exp (x none))) x =
          (Real.cosh r ^ 2)⁻¹ * recencyOp k (deriv f) (Real.exp (x none)) := fun {f} hf x => by
    refine height_operator k r ?_ ?_
    · filter_upwards [Ioi_mem_nhds (Real.exp_pos (x none))] with y hy
      exact ((hf.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hy)).hasDerivAt
    · exact ((hf.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)).differentiableOn
        (by norm_num)).differentiableAt (Ioi_mem_nhds (Real.exp_pos _))
  have hdf : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 2 f (Ioi 0) → ∀ {y}, 0 < y →
      HasDerivAt f (deriv f y) y := fun hf y hy =>
    ((hf.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hy)).hasDerivAt
  constructor
  · rintro ⟨f, hf, hne, he, hn⟩
    have hN : ∀ t, t = 0 ∨ t = L → deriv f (Real.exp t) = 0 := fun t ht => by
      have h1 := hn (fun _ => t) ht
      rw [gradInner_height (hdf hf (Real.exp_pos _))] at h1
      simpa [hc.ne', (Real.exp_pos t).ne'] using h1
    have h0 := hN 0 (.inl rfl)
    rw [Real.exp_zero] at h0
    have h1 := (ShadowTokens.recency_eigenvalues (k := k) one_pos hY (Real.cosh r ^ 2 * l)).1
      ⟨f, deriv f, recencyDom_of_contDiff k hY hf h0 (hN L (.inr rfl)), hne, by
        have h2 : ∀ᵐ y ∂volume.restrict (Ioo (1 : ℝ) (Real.exp L)),
            recencyOp k (deriv f) y = Real.cosh r ^ 2 * l * f y := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          have hy0 : 0 < y := one_pos.trans hy.1
          have h3 := he (fun _ => Real.log y) ⟨Real.log_pos hy.1,
            (Real.log_lt_iff_lt_exp hy0).2 hy.2⟩
          rw [key hf, Real.exp_log hy0] at h3
          rw [mul_assoc, ← h3, mul_inv_cancel_left₀ hc.ne']
        rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h2⟩
    rw [hlog] at h1
    rcases h1 with h1 | ⟨j, hj, h1⟩
    · exact .inl ((mul_eq_zero.1 h1).resolve_left hc.ne')
    · exact .inr ⟨j, hj, by rw [← h1, inv_mul_cancel_left₀ hc.ne']⟩
  · intro h
    obtain ⟨n, rfl⟩ : ∃ n, l = (Real.cosh r ^ 2)⁻¹ * lam k L n := by
      rcases h with rfl | ⟨j, hj, rfl⟩
      · exact ⟨0, by simp⟩
      · exact ⟨j, by rw [lam_of_ne_zero k L (by omega)]⟩
    have hf := contDiffOn_heightMode k L n
    refine ⟨heightMode k L n, hf, ⟨1, ⟨le_rfl, hY.le⟩, ?_⟩, fun x _ => ?_, fun x hx => ?_⟩
    · cases n <;> simp [heightMode, mode]
    · rw [key hf, heightMode_eigen k hL, mul_assoc]
    · rw [gradInner_height (hdf hf (Real.exp_pos _))]
      have h1 := (ShadowTokens.robin_iff_neumann (k := k) (hdf hf (Real.exp_pos (x none)))).1 (by
        rw [liouU_heightMode, (hasDerivAt_mode (shift k) hL n _).deriv]
        rcases hx with h | h <;> rw [h]
        · exact dmode_zero _ _ _
        · exact dmode_length _ hL _)
      rw [h1, zero_mul, mul_zero]

/-- **Proposition 1.1**: for fixed `k`, `L`, `j` the eigenvalues tend to `0` as `r → ∞`. -/
theorem slab_eigenvalues_tendsto (k L : ℝ) (j : ℕ) : Tendsto (fun r : ℝ =>
    (Real.cosh r ^ 2)⁻¹ * ((k - 1) ^ 2 / 4 + j ^ 2 * Real.pi ^ 2 / L ^ 2)) atTop (𝓝 0) := by
  have h0 : Tendsto Real.cosh atTop atTop := by
    refine tendsto_atTop_mono (fun r => ?_) (Real.tendsto_exp_atTop.atTop_div_const two_pos)
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-r)]
  have h1 : Tendsto (fun r : ℝ => Real.cosh r ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp h0
  simpa using h1.inv_tendsto_atTop.mul_const _

/-- **Proposition 1.1**, the gauge `u = e^{αt} f(e^t)`, `α = (k-1)/2`: at both ends of the slab the
Neumann condition for `f` is the Robin condition `u' = ((k-1)/2) u`. -/
theorem neumann_iff_robin (k r : ℝ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0)) (x : Idx m → ℝ) :
    gradInner (pullMetric (param r)) (fun x => x none) (fun x => f (Real.exp (x none))) x = 0 ↔
      deriv (fun t => Real.exp ((k - 1) * t / 2) * f (Real.exp t)) (x none) =
        (k - 1) / 2 * (Real.exp ((k - 1) * x none / 2) * f (Real.exp (x none))) := by
  have hd := ((hf.differentiableOn (by norm_num)).differentiableAt
    (Ioi_mem_nhds (Real.exp_pos (x none)))).hasDerivAt
  have hc := Real.cosh_pos r
  rw [gradInner_height hd]
  refine Iff.trans ?_ (ShadowTokens.robin_iff_neumann (k := k) hd).symm
  simp [hc.ne']

/-- **Proposition 1.1**, the last sentence: for `k = 3/2` the Robin parameter is `1/4`, and
`e^{t/4}`, the image of `f = 1`, satisfies `-u'' + u/16 = 0` and `u' = u/4`. -/
theorem zero_mode : ((3 / 2 : ℝ) - 1) / 2 = 1 / 4 ∧
    (∀ t : ℝ, Real.exp ((3 / 2 - 1) * t / 2) * 1 = Real.exp (t / 4)) ∧
    ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (t / 4)) (1 / 4 * Real.exp (t / 4)) t ∧
      -(deriv (deriv fun t : ℝ => Real.exp (t / 4)) t) + (1 / 4) ^ 2 * Real.exp (t / 4) = 0 := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (t / 4)) (1 / 4 * Real.exp (t / 4)) t :=
    fun t => (((hasDerivAt_id' t).div_const 4).exp).congr_deriv (by ring)
  refine ⟨by norm_num, fun t => by rw [mul_one]; congr 1; ring, fun t => ⟨h1 t, ?_⟩⟩
  rw [show deriv (fun t : ℝ => Real.exp (t / 4)) = fun t => 1 / 4 * Real.exp (t / 4) from
    funext fun t => (h1 t).deriv, ((h1 t).const_mul _).deriv]
  ring

/-! ### The height and the limit `r → ∞` -/

/-- The horospherical height `y` of a point of `ℂHⁿ` with respect to `p_∞`. See `horosphere_dist`
for its meaning. -/
noncomputable def height (z : Fin (m + 2 + 1) → ℂ) : ℝ := ‖form pInf z‖⁻¹

lemma height_lift {c : ℂ} (hc : ‖c‖ = 1) (t : ℝ) (ζ : Fin (m + 1) → ℂ) (v : ℝ) :
    height (c • lift t ζ v) = Real.exp t := by
  rw [height, form_smul_right, form_pInf, norm_mul, hc, one_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, inv_inv]

/-- **Proposition 1.1**: the height is constant on each horosphere centred at `p_∞`, so every
function of the height is constant there. -/
theorem height_horosphere (f : ℝ → ℝ) {h : ℝ} {z w : Fin (m + 2 + 1) → ℂ}
    (hz : z ∈ horosphere pInf h) (hw : w ∈ horosphere pInf h) :
    f (height z) = f (height w) := by
  have h1 : ∀ {z : Fin (m + 2 + 1) → ℂ}, z ∈ horosphere pInf h → height z = 2 / Real.exp h := by
    rintro z ⟨hz1, hz2⟩
    have h2 : 0 < 2 * ‖form pInf z‖ := by
      obtain ⟨c, t, ζ, v, hc, rfl⟩ := exists_coords hz1
      rw [form_smul_right, form_pInf, norm_mul, hc, one_mul, norm_neg, Complex.norm_real]
      exact mul_pos two_pos (norm_pos_iff.2 (Real.exp_pos _).ne')
    rw [← hz2, Real.exp_log h2, height]
    field_simp
  rw [h1 hz, h1 hw]

/-- `log y` is the signed distance between horospheres centred at `p_∞`: the distance between the
horospheres at the heights `e^s` and `e^t` is `|s - t|`. -/
theorem horosphere_dist (s t : ℝ) : IsLeast {d | ∃ z w : Fin (m + 2 + 1) → ℂ, form z z = -1 ∧
    form w w = -1 ∧ height z = Real.exp s ∧ height w = Real.exp t ∧ d = hdist z w} |s - t| := by
  have hE : ∀ a : ℝ, Real.exp (-a) * Real.exp a = 1 := exp_neg_mul
  have hc : Real.cosh (s - t) = Real.exp (-s) * Real.exp (-t) *
      ((Real.exp s ^ 2 + Real.exp t ^ 2) / 2) := by
    rw [Real.cosh_eq, neg_sub, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add]
    linear_combination (-(Real.exp (-t) * Real.exp s) / 2) * hE s +
      (-(Real.exp (-s) * Real.exp t) / 2) * hE t
  constructor
  · refine ⟨lift s 0 0, lift t 0 0, lift_point _ _ _, lift_point _ _ _, ?_, ?_, ?_⟩
    · simpa using height_lift norm_one s (0 : Fin (m + 1) → ℂ) 0
    · simpa using height_lift norm_one t (0 : Fin (m + 1) → ℂ) 0
    · have h1 : ‖form (lift s (0 : Fin (m + 1) → ℂ) 0) (lift t 0 0)‖ = Real.cosh (s - t) := by
        rw [form_lift_eq, hc, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le]
        congr 1
        simp only [sub_self, nsq, hip, Pi.zero_apply]
        have h2 : 0 ≤ (Real.exp s ^ 2 + Real.exp t ^ 2) / 2 := by positivity
        rw [← Real.norm_of_nonneg h2, ← Complex.norm_real, ← norm_neg]
        congr 1; simp; ring
      rw [hdist, h1, ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg _)]
  · rintro d ⟨z, w, hz, hw, hs, ht, rfl⟩
    obtain ⟨c, a, ζ, v, hc1, rfl⟩ := exists_coords hz
    obtain ⟨c', b, ζ', v', hc2, rfl⟩ := exists_coords hw
    rw [height_lift hc1, Real.exp_eq_exp] at hs
    rw [height_lift hc2, Real.exp_eq_exp] at ht
    subst hs ht
    refine abs_le_hdist ?_
    rw [form_smul_left, form_smul_right, norm_mul, norm_mul, Complex.norm_conj, hc1, hc2, one_mul,
      one_mul, form_lift_eq, hc, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    have h3 : 0 ≤ nsq (ζ - ζ') := Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero,
      neg_div, abs_neg]
    exact le_trans (by linarith) (le_abs_self _)

/-- `M_r` moved by an isometry that fixes the horospheres centred at `p_∞`, so that it passes
through the point with the coordinates `t = 0, ζ = 0, v = 0`. -/
def MrBase (m : ℕ) (r : ℝ) : Set (Fin (m + 2 + 1) → ℂ) :=
  {z | an 0 (Pi.single 0 ((Real.sinh r : ℝ) : ℂ)) 0 z ∈ Mr m r}

lemma lift_mem_MrBase (r t : ℝ) (ζ : Fin (m + 1) → ℂ) (v : ℝ) :
    lift t ζ v ∈ MrBase m r ↔ (ζ 0).re = (Real.exp t - 1) * Real.sinh r := by
  rw [MrBase, Set.mem_ofPred_eq, an_lift]
  constructor
  · rintro ⟨c, t', ζ', v', hc, h, h1⟩
    obtain ⟨rfl, rfl, -⟩ := coords_unique (c := 1) norm_one hc ((one_smul _ _).trans h)
    simp only [Real.exp_zero, Complex.ofReal_one, one_smul, Pi.add_apply, Pi.single_eq_same,
      Complex.add_re, Complex.ofReal_re, add_zero] at h1
    linarith
  · intro h
    refine ⟨1, _, _, _, norm_one, (one_smul _ _).symm, ?_⟩
    simp only [Real.exp_zero, Complex.ofReal_one, one_smul, Pi.add_apply, Pi.single_eq_same,
      Complex.add_re, Complex.ofReal_re, add_zero, h]
    ring

/-- **Definition 1.2** and **Proposition 1.1**, the limit `r → ∞` of `M_r` is the horosphere: every
point of the horosphere `t = 0` is a limit of points of the moved hypersurfaces `M_r`, and every
limit of such points lies on the horosphere. -/
theorem limit_horosphere :
    (∀ (ζ : Fin (m + 1) → ℂ) (v : ℝ), ∃ t : ℝ → ℝ, Tendsto t atTop (𝓝 0) ∧
      ∀ᶠ r in atTop, lift (t r) ζ v ∈ MrBase m r) ∧
    ∀ (r t v : ℕ → ℝ) (ζ : ℕ → Fin (m + 1) → ℂ) (t₀ v₀ : ℝ) (ζ₀ : Fin (m + 1) → ℂ),
      Tendsto r atTop atTop → Tendsto t atTop (𝓝 t₀) → Tendsto ζ atTop (𝓝 ζ₀) →
      Tendsto v atTop (𝓝 v₀) → (∀ j, lift (t j) (ζ j) (v j) ∈ MrBase m (r j)) → t₀ = 0 := by
  have hs : Tendsto Real.sinh atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with r hr using Real.self_le_sinh_iff.2 hr
  constructor
  · intro ζ v
    have h1 : Tendsto (fun r => 1 + (ζ 0).re / Real.sinh r) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (hs.const_div_atTop _)
    rw [add_zero] at h1
    refine ⟨fun r => Real.log (1 + (ζ 0).re / Real.sinh r), ?_, ?_⟩
    · have := h1.log one_ne_zero
      rwa [Real.log_one] at this
    · filter_upwards [h1.eventually (lt_mem_nhds one_pos), hs.eventually_gt_atTop 0] with r h2 h3
      rw [lift_mem_MrBase, Real.exp_log h2]
      field_simp; ring
  · intro r t v ζ t₀ v₀ ζ₀ hr ht hζ _ h
    have h1 : Tendsto (fun j => (ζ j 0).re / Real.sinh (r j)) atTop (𝓝 0) :=
      ((Complex.continuous_re.tendsto _).comp ((continuous_apply 0).tendsto _ |>.comp hζ)).div_atTop
        (hs.comp hr)
    have h2 : Tendsto (fun j => (ζ j 0).re / Real.sinh (r j)) atTop (𝓝 (Real.exp t₀ - 1)) := by
      refine (((Real.continuous_exp.tendsto _).comp ht).sub_const 1).congr' ?_
      filter_upwards [(hs.comp hr).eventually_gt_atTop 0] with j hj
      have h3 := (lift_mem_MrBase _ _ _ _).1 (h j)
      simp only [Function.comp_apply] at hj ⊢
      rw [h3]; field_simp
    have h3 := tendsto_nhds_unique h1 h2
    exact Real.exp_eq_one_iff _ |>.1 (by linarith)

end ShadowLine
