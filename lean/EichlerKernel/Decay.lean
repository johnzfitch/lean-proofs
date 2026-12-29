/-
Geometric decay of the eigenvalues: "Shadow Tokens: proofs", Theorem 7.6(ii).

If `ρ > 1` and `β = (ρ - ρ⁻¹) L / 4 < π`, then `σ_n ≤ (2L/(ρ-1)) (2cos(β/2))^{-k} ρ^{1-n}` for
`n ≥ 1`. For fixed `s` the kernel `(2cosh((t-s)/2))^{-k}` is analytic in the strip `|Im t| < π`, and
the ellipse with foci at the ends of the interval and parameter `ρ` has height `β`. So the kernel is
approximated by polynomials in `t` of degree below `n`, and on the functions orthogonal to these
the form is at most `L` times the error.
-/
import EichlerKernel.Filter
import EichlerKernel.Chebyshev

namespace EichlerKernel

open MeasureTheory Filter Topology Function Finset
open scoped InnerProductSpace

variable {k a b ρ : ℝ}

/-! ### The kernel in the complex plane -/

/-- The function `(2cosh(z/2))^{-k}` of a complex variable, analytic for `|Im z| < π`. -/
noncomputable def ptC (k : ℝ) (z : ℂ) : ℂ := (2 * Complex.cosh (z / 2)) ^ ((-k : ℝ) : ℂ)

lemma ptC_ofReal (k u : ℝ) : ptC k u = ptFun k u := by
  rw [ptC, ptFun, Complex.ofReal_cpow (two_cosh_pos _).le]
  push_cast
  rfl

lemma re_two_cosh (z : ℂ) :
    (2 * Complex.cosh (z / 2)).re = 2 * Real.cosh (z.re / 2) * Real.cos (z.im / 2) := by
  have h : z / 2 = ((z.re / 2 : ℝ) : ℂ) + ((z.im / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [h, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_sin,
    show (2 : ℂ) * ((Real.cosh (z.re / 2) : ℂ) * (Real.cos (z.im / 2) : ℂ) +
      (Real.sinh (z.re / 2) : ℂ) * ((Real.sin (z.im / 2) : ℂ) * Complex.I)) =
      ((2 * Real.cosh (z.re / 2) * Real.cos (z.im / 2) : ℝ) : ℂ) +
      ((2 * Real.sinh (z.re / 2) * Real.sin (z.im / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

/-- In the strip `|Im z| ≤ β < π` the real part of `2cosh(z/2)` is at least `2cos(β/2) > 0`. -/
lemma two_cos_le {β : ℝ} (hβ : β < Real.pi) {z : ℂ} (hz : |z.im| ≤ β) :
    0 < 2 * Real.cos (β / 2) ∧ 2 * Real.cos (β / 2) ≤ (2 * Complex.cosh (z / 2)).re := by
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans hz
  have h0 : 0 < Real.cos (β / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  refine ⟨by linarith, ?_⟩
  rw [re_two_cosh]
  have h1 : Real.cos (β / 2) ≤ Real.cos (z.im / 2) := by
    rw [← Real.cos_abs (z.im / 2)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
    rw [abs_div, abs_two]; linarith
  have h2 := Real.one_le_cosh (z.re / 2)
  nlinarith

lemma norm_ptC_le (hk : 0 < k) {β : ℝ} (hβ : β < Real.pi) {z : ℂ} (hz : |z.im| ≤ β) :
    ‖ptC k z‖ ≤ (2 * Real.cos (β / 2)) ^ (-k) := by
  obtain ⟨h0, h1⟩ := two_cos_le hβ hz
  rw [ptC, Complex.norm_cpow_real]
  exact Real.rpow_le_rpow_of_nonpos h0 (h1.trans (Complex.re_le_norm _)) (by linarith)

lemma differentiableAt_ptC (k : ℝ) {z : ℂ} (hz : |z.im| < Real.pi) :
    DifferentiableAt ℂ (ptC k) z := by
  obtain ⟨h0, h1⟩ := two_cos_le hz le_rfl
  refine DifferentiableAt.cpow_const ?_ (Or.inl (h0.trans_le h1))
  exact ((Complex.differentiable_cosh _).comp z (differentiableAt_id.div_const 2)).const_mul 2

/-- The height of the ellipse. -/
lemma abs_im_joukowski {w : ℂ} (h1 : 1 ≤ ‖w‖) (h2 : ‖w‖ ≤ ρ) :
    |((w + w⁻¹) / 2).im| ≤ (ρ - ρ⁻¹) / 2 := by
  have hr : 0 < ‖w‖ := by linarith
  have h3 : ((w + w⁻¹) / 2).im = w.im * (1 - (‖w‖ ^ 2)⁻¹) / 2 := by
    rw [Complex.div_ofNat_im, Complex.add_im, Complex.inv_im, Complex.normSq_eq_norm_sq]
    ring
  have h4 : 0 ≤ 1 - (‖w‖ ^ 2)⁻¹ := by
    have := inv_le_one_of_one_le₀ (one_le_pow₀ (n := 2) h1)
    linarith
  rw [h3, abs_div, abs_mul, abs_two, abs_of_nonneg h4]
  have h5 : |w.im| * (1 - (‖w‖ ^ 2)⁻¹) ≤ ‖w‖ * (1 - (‖w‖ ^ 2)⁻¹) :=
    mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm w) h4
  have h6 : ‖w‖ * (1 - (‖w‖ ^ 2)⁻¹) = ‖w‖ - ‖w‖⁻¹ := by field_simp
  have h7 : ρ⁻¹ ≤ ‖w‖⁻¹ := inv_anti₀ hr h2
  linarith

/-- **Polynomial approximation of the kernel** in one variable, uniformly in the other. -/
theorem ptKer_approx (hk : 0 < k) (hab : a < b) (hρ : 1 < ρ)
    (hβ : (ρ - ρ⁻¹) * (b - a) / 4 < Real.pi) (s : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ∃ c : ℕ → ℝ, ∀ t ∈ Set.Icc a b, |ptKer k t s - ∑ j ∈ range n, c j *
      (Polynomial.Chebyshev.T ℝ j).eval ((2 * t - a - b) / (b - a))| ≤
        2 * (2 * Real.cos ((ρ - ρ⁻¹) * (b - a) / 4 / 2)) ^ (-k) * ρ * ρ⁻¹ ^ n / (ρ - 1) := by
  set β := (ρ - ρ⁻¹) * (b - a) / 4 with hβd
  have hL : 0 < b - a := by linarith
  let F : ℂ → ℂ := fun z => ptC k ((((a + b) / 2 - s : ℝ) : ℂ) + (((b - a) / 2 : ℝ) : ℂ) * z)
  have him : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ ≤ ρ →
      |((((a + b) / 2 - s : ℝ) : ℂ) + (((b - a) / 2 : ℝ) : ℂ) * ((w + w⁻¹) / 2)).im| ≤ β := by
    intro w h1 h2
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, abs_mul,
      abs_of_pos (by linarith : (0 : ℝ) < (b - a) / 2)]
    have h3 := mul_le_mul_of_nonneg_left (abs_im_joukowski h1 h2)
      (by linarith : (0 : ℝ) ≤ (b - a) / 2)
    refine h3.trans (le_of_eq ?_)
    rw [hβd]; ring
  obtain ⟨c, hc⟩ := exists_chebyshev_approx (F := F) (M := (2 * Real.cos (β / 2)) ^ (-k))
    (f := fun x => ptKer k ((a + b) / 2 + (b - a) / 2 * x) s) hρ
    (fun w h1 h2 => by
      refine DifferentiableAt.comp (g := ptC k) _ (differentiableAt_ptC k
        ((him w h1 h2).trans_lt hβ)) ?_
      exact (differentiableAt_id.const_mul _).const_add _)
    (fun w hw => norm_ptC_le hk hβ (him w (hρ.le.trans hw.ge) hw.le)) (fun x _ => by
      rw [ptKer_eq_ptFun, ← ptC_ofReal]
      change ptC k _ = ptC k _
      congr 1; push_cast; ring) hn
  refine ⟨c, fun t ht => ?_⟩
  have h1 := hc ((2 * t - a - b) / (b - a)) ⟨by
    rw [le_div_iff₀ hL]; linarith [ht.1], by rw [div_le_iff₀ hL]; linarith [ht.2]⟩
  have h2 : (a + b) / 2 + (b - a) / 2 * ((2 * t - a - b) / (b - a)) = t := by
    field_simp; ring
  simp only [h2] at h1
  exact h1

/-- **Geometric decay** ("Shadow Tokens: proofs", Theorem 7.6(ii)): if `ρ > 1` and
`β = (ρ - ρ⁻¹) L / 4 < π`, then `σ_n ≤ (2L/(ρ-1)) (2cos(β/2))^{-k} ρ^{1-n}` for `n ≥ 1`. -/
theorem sigma_decay (hk : 0 < k) (hab : a < b) (hρ : 1 < ρ)
    (hβ : (ρ - ρ⁻¹) * (b - a) / 4 < Real.pi) {n : ℕ} (hn : 1 ≤ n) :
    sigma k 0 a b n ≤ 2 * (b - a) / (ρ - 1) *
      (2 * Real.cos ((ρ - ρ⁻¹) * (b - a) / 4 / 2)) ^ (-k) * ρ ^ (1 - n : ℤ) := by
  have hμ := intervalMeasure_volume hab
  have hL : 0 < b - a := by linarith
  have hsq := sqKer_aKer k 0 a b
  set E := 2 * (2 * Real.cos ((ρ - ρ⁻¹) * (b - a) / 4 / 2)) ^ (-k) * ρ * ρ⁻¹ ^ n / (ρ - 1) with hE
  have hE' : 2 * (b - a) / (ρ - 1) * (2 * Real.cos ((ρ - ρ⁻¹) * (b - a) / 4 / 2)) ^ (-k) *
      ρ ^ (1 - n : ℤ) = E * (b - a) := by
    have h0 : ρ ≠ 0 := by linarith
    rw [zpow_sub₀ h0, zpow_one, zpow_natCast, hE, inv_pow]
    ring
  rw [hE']
  let p : ℕ → ℝ → ℝ := fun j t => (Polynomial.Chebyshev.T ℝ j).eval ((2 * t - a - b) / (b - a))
  have hpc : ∀ j, Continuous (p j) := fun j =>
    (Polynomial.Chebyshev.T ℝ j).continuous.comp (by fun_prop)
  refine (eigenSeq_sigma hk hab 0).le_of_conditions (fun i : Fin n => (hμ.memLp (hpc i)).toLp _)
    fun u hu => ?_
  have hum := Lp.memLp u
  have hui : Integrable (u : ℝ → ℝ) (lebI a b) := hum.integrable one_le_two
  have hu0 : ∀ j < n, ∫ t, p j t * u t ∂(lebI a b) = 0 := by
    intro j hj
    have h1 := hu ⟨j, hj⟩
    rw [real_inner_comm, inner_eq_integral, integral_congr_mul (hμ.memLp (hpc j)).coeFn_toLp] at h1
    rw [← h1]
    exact integral_congr_ae (.of_forall fun t => mul_comm _ _)
  set I := ∫ t, |u t| ∂(lebI a b) with hI
  have hrow : ∀ t, |∫ s, aKer k 0 t s * u s ∂(lebI a b)| ≤ E * I := by
    intro t
    obtain ⟨c, hc⟩ := ptKer_approx hk hab hρ hβ t (n := n) (by omega)
    have hcont : Continuous fun s => ∑ j ∈ range n, c j * p j s :=
      continuous_finsetSum _ fun j _ => (hpc j).const_mul (c j)
    have i1 : Integrable (fun s => (∑ j ∈ range n, c j * p j s) * u s) (lebI a b) :=
      integrable_mul_of_sq (hμ.memLp hcont) hum
    have hr : Continuous fun s => aKer k 0 t s :=
      (continuous_aKer k 0).comp (Continuous.prodMk_right t)
    have i2 : Integrable (fun s => aKer k 0 t s * u s) (lebI a b) :=
      integrable_mul_of_sq (hμ.memLp hr) hum
    have h1 : ∫ s, (∑ j ∈ range n, c j * p j s) * u s ∂(lebI a b) = 0 := by
      simp_rw [sum_mul, mul_assoc]
      rw [integral_finsetSum _ fun j _ =>
        ((integrable_mul_of_sq (hμ.memLp (hpc j)) hum).const_mul (c j))]
      refine sum_eq_zero fun j hj => ?_
      rw [integral_const_mul, hu0 j (mem_range.1 hj), mul_zero]
    have h2 : ∫ s, aKer k 0 t s * u s ∂(lebI a b) =
        ∫ s, (aKer k 0 t s - ∑ j ∈ range n, c j * p j s) * u s ∂(lebI a b) := by
      simp_rw [sub_mul]
      rw [integral_sub i2 i1, h1, sub_zero]
    rw [h2, ← Real.norm_eq_abs, hI, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hui.abs.const_mul E) ?_
    filter_upwards [hμ.ae_mem] with s hs
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, aKer_zero, ptKer_symm]
    exact mul_le_mul_of_nonneg_right (hc s hs) (abs_nonneg _)
  have hI2 : I ^ 2 ≤ (b - a) * ‖u‖ ^ 2 := by
    have h1 := integral_mul_sq_le (μ := lebI a b) (memLp_const (1 : ℝ)) hum.abs
    simp only [one_mul, one_pow, Pi.abs_apply, sq_abs] at h1
    rw [integral_const, smul_eq_mul, mul_one, ← norm_sq_eq_integral, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal hL.le] at h1
    exact h1
  have hE0 : 0 ≤ E := by
    have h1 := hrow a
    obtain ⟨c, hc⟩ := ptKer_approx hk hab hρ hβ a (n := n) (by omega)
    exact (abs_nonneg _).trans (hc a ⟨le_rfl, hab.le⟩)
  change ⟪intOp (lebI a b) (aKer k 0) u, u⟫_ℝ ≤ _
  rw [inner_intOp hsq]
  calc ∫ t, (∫ s, aKer k 0 t s * u s ∂(lebI a b)) * u t ∂(lebI a b)
      ≤ ∫ t, E * I * |u t| ∂(lebI a b) := by
        refine integral_mono (integrable_mul_of_sq (hsq.memLp_apply hum) hum)
          (hui.abs.const_mul _) fun t => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hrow t) (abs_nonneg _)
    _ = E * I ^ 2 := by rw [integral_const_mul, ← hI]; ring
    _ ≤ E * ((b - a) * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hI2 hE0
    _ = E * (b - a) * ‖u‖ ^ 2 := by ring

/-- For `α ≥ 0` the eigenvalues of `T_α` are at most `e^{-αa}` times those of `T_PT`. -/
theorem sigma_alpha_le (hk : 0 < k) (hab : a < b) {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    sigma k α a b n ≤ Real.exp (-α * a) * sigma k 0 a b n := by
  have hμ := intervalMeasure_volume hab
  set w : ℝ → ℝ := fun t => Real.exp (-α * t / 2) with hw
  have hwc : Continuous w := by fun_prop
  have hint : ∀ g : ℝ → ℝ, Continuous g → Integrable g (lebI a b) := fun g hg => hμ.integrable hg
  have key : Real.exp (α * a) * sigma k α a b n ≤ sigma k 0 a b n := by
    refine le_sigma_of_map hμ (continuous_aKer k α) (eigenSeq_sigma hk hab α) (sqKer_aKer k 0 a b)
      (eigenSeq_sigma hk hab 0) (mulMap w) (fun f hf => hμ.memLp (hwc.mul hf)) fun f hf h0 h1 => ?_
    have hq : qform (lebI a b) (aKer k 0) (mulMap w f) = qform (lebI a b) (aKer k α) f := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [mulMap_apply]
      rw [← mul_assoc, ← integral_mul_const]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      beta_reduce
      rw [aKer_zero]
      simp only [aKer, hw]
      ring
    have hle : ∫ s, mulMap w f s ^ 2 ∂(lebI a b) ≤
        Real.exp (-α * a) * ∫ s, f s ^ 2 ∂(lebI a b) := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hint _ ((hwc.mul hf).pow 2)) (hint _ ((hf.pow 2).const_mul _)) ?_
      filter_upwards [hμ.ae_mem] with s hs
      simp only [mulMap_apply, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [hw, sq, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hs.1 hα
      linarith
    have hge : Real.exp (-α * b) * ∫ s, f s ^ 2 ∂(lebI a b) ≤
        ∫ s, mulMap w f s ^ 2 ∂(lebI a b) := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hint _ ((hf.pow 2).const_mul _)) (hint _ ((hwc.mul hf).pow 2)) ?_
      filter_upwards [hμ.ae_mem] with s hs
      simp only [mulMap_apply, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [hw, sq, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hs.2 hα
      linarith
    refine ⟨(mul_pos (Real.exp_pos _) h0).trans_le hge, ?_⟩
    rw [hq]
    have hσ := sigma_pos hk hab α n
    have hee : Real.exp (α * a) * Real.exp (-α * a) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (α * a) * sigma k α a b n * ∫ s, mulMap w f s ^ 2 ∂(lebI a b)
        ≤ Real.exp (α * a) * sigma k α a b n *
            (Real.exp (-α * a) * ∫ s, f s ^ 2 ∂(lebI a b)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = sigma k α a b n * ∫ s, f s ^ 2 ∂(lebI a b) := by
          linear_combination (sigma k α a b n * ∫ s, f s ^ 2 ∂(lebI a b)) * hee
      _ ≤ _ := h1
  have h2 := mul_le_mul_of_nonneg_left key (Real.exp_pos (-α * a)).le
  rwa [← mul_assoc, ← Real.exp_add, show -α * a + α * a = 0 by ring, Real.exp_zero, one_mul] at h2

/-- **The eigenvalues of `T_K` decay geometrically too** ("Shadow Tokens: proofs", Theorem 5.1(c)),
with the bound of `sigma_decay` times `e^{-αa}`. For `T_K`, `α = 1` and `e^{-a} = 1/ε`. -/
theorem sigma_alpha_decay (hk : 0 < k) (hab : a < b) {α : ℝ} (hα : 0 ≤ α) (hρ : 1 < ρ)
    (hβ : (ρ - ρ⁻¹) * (b - a) / 4 < Real.pi) {n : ℕ} (hn : 1 ≤ n) :
    sigma k α a b n ≤ Real.exp (-α * a) * (2 * (b - a) / (ρ - 1) *
      (2 * Real.cos ((ρ - ρ⁻¹) * (b - a) / 4 / 2)) ^ (-k) * ρ ^ (1 - n : ℤ)) :=
  (sigma_alpha_le hk hab hα n).trans
    (mul_le_mul_of_nonneg_left (sigma_decay hk hab hρ hβ hn) (Real.exp_pos _).le)

/-- A `ρ > 1` with `β < π` exists for every interval. -/
theorem exists_rho (a b : ℝ) : ∃ ρ : ℝ, 1 < ρ ∧ (ρ - ρ⁻¹) * (b - a) / 4 < Real.pi := by
  have h1 : ContinuousAt (fun ρ : ℝ => (ρ - ρ⁻¹) * (b - a) / 4) 1 := by
    have : ContinuousAt (fun ρ : ℝ => ρ⁻¹) 1 := continuousAt_inv₀ one_ne_zero
    fun_prop
  have h2 : ∀ᶠ ρ in 𝓝 (1 : ℝ), (ρ - ρ⁻¹) * (b - a) / 4 < Real.pi :=
    h1.eventually (gt_mem_nhds (by simpa using Real.pi_pos))
  obtain ⟨ρ, h3, h4⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (1 : ℝ)))).exists
  exact ⟨ρ, h4, h3⟩

/-- **Exponential decay** of the eigenvalues of `T_α`, `α ≥ 0`, on every interval: they are at most
`C q^n` with `q < 1`. -/
theorem sigma_geometric (hk : 0 < k) (hab : a < b) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n, sigma k α a b n ≤ C * q ^ n := by
  obtain ⟨ρ, h1, h2⟩ := exists_rho a b
  have hρ : 0 < ρ := by linarith
  set D := Real.exp (-α * a) * (2 * (b - a) / (ρ - 1) *
      (2 * Real.cos ((ρ - ρ⁻¹) * (b - a) / 4 / 2)) ^ (-k)) with hD
  refine ⟨max (D * ρ) (sigma k α a b 0), ρ⁻¹, by positivity, inv_lt_one_of_one_lt₀ h1,
    fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine (sigma_alpha_decay hk hab hα h1 h2 hn).trans ?_
    calc _ = D * ρ * ρ⁻¹ ^ n := by
          rw [zpow_sub₀ hρ.ne', zpow_one, zpow_natCast, hD, inv_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- **The products `σ_n λ_n` tend to `0`** ("Shadow KV", Remark A.7) for
`λ_n = (k-1)²/4 + n²π²/L²`, the eigenvalues of `L_k`. For the inverse of an operator with these
eigenvalues the products would not tend to `0`. -/
theorem sigma_mul_tendsto_zero (hk : 0 < k) (hab : a < b) {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun n : ℕ => sigma k α a b n * ((k - 1) ^ 2 / 4 + n ^ 2 * Real.pi ^ 2 / (b - a) ^ 2))
      atTop (𝓝 0) := by
  obtain ⟨C, q, h0, h1, h2⟩ := sigma_geometric hk hab hα
  have h3 : Tendsto (fun n : ℕ => C * ((k - 1) ^ 2 / 4) * q ^ n +
      C * (Real.pi ^ 2 / (b - a) ^ 2) * ((n : ℝ) ^ 2 * q ^ n)) atTop (𝓝 0) := by
    have h4 := (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).const_mul (C * ((k - 1) ^ 2 / 4))
    have h5 := (tendsto_pow_const_mul_const_pow_of_lt_one 2 h0.le h1).const_mul
      (C * (Real.pi ^ 2 / (b - a) ^ 2))
    simpa using h4.add h5
  refine squeeze_zero (fun n => mul_nonneg (sigma_pos hk hab α n).le (by positivity)) (fun n => ?_)
    h3
  refine (mul_le_mul_of_nonneg_right (h2 n) (by positivity)).trans (le_of_eq ?_)
  ring

/-- **Exponential decay for every real `α`**: the case `α < 0` follows by reflection. -/
theorem sigma_le_geometric (hk : 0 < k) (hab : a < b) (α : ℝ) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n, sigma k α a b n ≤ C * q ^ n := by
  rcases le_total 0 α with hα | hα
  · exact sigma_geometric hk hab hα
  · obtain ⟨C, q, h0, h1, h2⟩ := sigma_geometric hk hab (neg_nonneg.2 hα)
    refine ⟨Real.exp (-α * (a + b)) * C, q, h0, h1, fun n => ?_⟩
    have h3 := sigma_reflect hk hab (-α) n
    rw [neg_neg] at h3
    rw [h3, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2 n) (Real.exp_pos _).le

/-- A geometric bound survives multiplication by `A + B n²`. -/
lemma exists_geometric_mul {s : ℕ → ℝ} {C q A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h0 : 0 < q)
    (h1 : q < 1) (hs : 0 ≤ s 0) (h2 : ∀ n, s n ≤ C * q ^ n) :
    ∃ C' q' : ℝ, 0 < q' ∧ q' < 1 ∧ ∀ n : ℕ, s n * (A + n ^ 2 * B) ≤ C' * q' ^ n := by
  have hC : 0 ≤ C := by simpa using hs.trans (h2 0)
  have hr0 : 0 < Real.sqrt q := Real.sqrt_pos.2 h0
  have hr1 : Real.sqrt q < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using h1)
  obtain ⟨M, hM⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hr0.le hr1).bddAbove_range
  have hM' : ∀ n : ℕ, (n : ℝ) ^ 2 * Real.sqrt q ^ n ≤ M := fun n => hM ⟨n, rfl⟩
  refine ⟨C * (A + M * B), Real.sqrt q, hr0, hr1, fun n => ?_⟩
  have h3 : q ^ n = Real.sqrt q ^ n * Real.sqrt q ^ n := by
    rw [← mul_pow, Real.mul_self_sqrt h0.le]
  have h5 : 0 < Real.sqrt q ^ n := pow_pos hr0 n
  have h6 : Real.sqrt q ^ n * A ≤ A := mul_le_of_le_one_left hA (pow_le_one₀ hr0.le hr1.le)
  have h7 : (n : ℝ) ^ 2 * Real.sqrt q ^ n * B ≤ M * B := mul_le_mul_of_nonneg_right (hM' n) hB
  calc s n * (A + n ^ 2 * B) ≤ C * q ^ n * (A + n ^ 2 * B) :=
        mul_le_mul_of_nonneg_right (h2 n) (by positivity)
    _ = C * (Real.sqrt q ^ n * A + (n : ℝ) ^ 2 * Real.sqrt q ^ n * B) * Real.sqrt q ^ n := by
        rw [h3]; ring
    _ ≤ C * (A + M * B) * Real.sqrt q ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add h6 h7) hC) h5.le

/-- **The products `σ_n λ_n` decay exponentially** ("Shadow Tokens: proofs", Section 7.1, for the
eigenvalues `σ_n` of `T_PT` and `T_K`): they are at most `C q^n` with `q < 1`. -/
theorem sigma_mul_le_geometric (hk : 0 < k) (hab : a < b) (α : ℝ) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n : ℕ,
      sigma k α a b n * ((k - 1) ^ 2 / 4 + n ^ 2 * (Real.pi ^ 2 / (b - a) ^ 2)) ≤ C * q ^ n := by
  obtain ⟨C, q, h0, h1, h2⟩ := sigma_le_geometric hk hab α
  exact exists_geometric_mul (by positivity) (by positivity) h0 h1 (sigma_pos hk hab α 0).le h2

/-- **The same for the symbol values** `σ̂(nπ/L)` in place of the eigenvalues ("Shadow Tokens:
proofs", Section 7.1). -/
theorem symb_mul_le_geometric (hk : 0 < k) {L : ℝ} (hL : 0 < L) :
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n : ℕ,
      symb k (n * Real.pi / L) * ((k - 1) ^ 2 / 4 + n ^ 2 * (Real.pi ^ 2 / L ^ 2)) ≤
        C * q ^ n := by
  have hp := Real.pi_pos
  refine exists_geometric_mul (s := fun n : ℕ => symb k (n * Real.pi / L))
    (C := 2 ^ (k / 2) * symb k 0) (q := 2 ^ (-(Real.pi / L))) (by positivity) (by positivity)
    (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by
      rw [neg_lt_zero]; positivity)) (symb_pos hk _).le fun n => ?_
  refine (symb_le_two_rpow hk _).trans (le_of_eq ?_)
  rw [abs_of_nonneg (by positivity), sub_eq_add_neg, Real.rpow_add zero_lt_two,
    ← Real.rpow_mul_natCast zero_le_two]
  rw [show -(n * Real.pi / L) = -(Real.pi / L) * n by ring]
  ring

end EichlerKernel
