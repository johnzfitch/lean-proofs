/-
"The Mock Ending Completed", Section 20 (total positivity): the sech kernel, its transform and its
strict total positivity, the measure-deformed operator `T_α`, Corollary 20.1 (Corollary I, the
real-recency hierarchy) and Remark 20.2.

The theorem of Gantmacher and Krein for these kernels is proved in the library `EichlerKernel`, and
the statements for `T_α` are in `CompletionMachine`. New here is Remark 20.2: the constant function,
which is one of the Neumann cosines, is not an eigenfunction of `S_α`, for any `α`. If it were, then
`∫_a^b K_{k,α}(t,s) ds` would be constant in `t`. Differentiating in `t` gives a relation between
two translates of the sech kernel and an exponential function. It holds on the interval, so by
analyticity everywhere, and this is impossible because the sech kernel decays in both directions.
-/
import CompletionMachine.TotalPositivity
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace MockEnding

open CompletionMachine MeasureTheory Set EichlerKernel Filter Topology
open scoped RealInnerProductSpace

variable {k a b : ℝ}

/-! ### The kernel -/

/-- **Section 20.2**: for `|Re z| < k/2` the bilateral Laplace transform of
`φ_k(t) = (2cosh(t/2))^{-k}` is `Γ(k/2+z)Γ(k/2-z)/Γ(k)`. -/
theorem sech_laplace (hk : 0 < k) {z : ℂ} (hz : |z.re| < k / 2) :
    Integrable (fun t : ℝ => Complex.exp (z * t) * (((2 * Real.cosh (t / 2)) ^ (-k) : ℝ) : ℂ)) ∧
      ∫ t : ℝ, Complex.exp (z * t) * (((2 * Real.cosh (t / 2)) ^ (-k) : ℝ) : ℂ) =
        Complex.Gamma (k / 2 + z) * Complex.Gamma (k / 2 - z) / Complex.Gamma k :=
  laplace_ptFun hk hz

/-- **Section 20.2 and 20.3**, strict total positivity: for `k > 0`, every real `α` and all
increasing `t_1 < ⋯ < t_n`, `s_1 < ⋯ < s_n` the determinant of the matrix `K_{k,α}(t_i, s_j)` with
`K_{k,α}(t,s) = e^{-α(t+s)/2} (2cosh((t-s)/2))^{-k}` is positive. For `α = 0` this is the statement
for the translation kernel `φ_k(t-s)`. -/
theorem strict_total_positivity (hk : 0 < k) (α : ℝ) {n : ℕ} {t s : Fin n → ℝ} (ht : StrictMono t)
    (hs : StrictMono s) : 0 < (Matrix.of fun i j => Real.exp (-(α * (t i + s j) / 2)) *
      (2 * Real.cosh ((t i - s j) / 2)) ^ (-k)).det := defKer_det_pos hk α ht hs

/-! ### Corollary 20.1 -/

/-- **Corollary 20.1** (Corollary I, real-recency hierarchy). Let `k > 0`, `a < b` and `α ∈ ℝ`, and
let `T_α` be the operator `(T_α f)(t) = ∫_a^b (2cosh((t-s)/2))^{-k} f(s) e^{-αs} ds` on
`L²([a,b], e^{-αt} dt)`. There are eigenvalues `σ_0 > σ_1 > σ_2 > ⋯ > 0` with orthonormal
eigenfunctions `ψ_n`, such that
* every eigenvalue of `T_α` is one of the `σ_n`, and each is simple;
* `ψ_n` has a continuous representative with exactly `n` zeros in `[a,b]`, all in `(a,b)`, which
  changes its sign at each of them;
* for every `λ > 0` the fidelities `F_n = σ_n/(σ_n + λ)` satisfy `F_0 > F_1 > F_2 > ⋯`. -/
theorem real_recency_hierarchy (hk : 0 < k) (hab : a < b) (α : ℝ) :
    (∀ f, deformOp k α a b f =ᵐ[measA α a b]
      fun t => ∫ s in Ioc a b, (2 * Real.cosh ((t - s) / 2)) ^ (-k) * f s * Real.exp (-α * s)) ∧
    ∃ (σ : ℕ → ℝ) (ψ : ℕ → Lp ℝ 2 (measA α a b)), Orthonormal ℝ ψ ∧
      (∀ n, deformOp k α a b (ψ n) = σ n • ψ n) ∧ StrictAnti σ ∧ (∀ n, 0 < σ n) ∧
      (∀ l, (∃ u ≠ 0, deformOp k α a b u = l • u) ↔ ∃ n, l = σ n) ∧
      (∀ n u, deformOp k α a b u = σ n • u → ∃ c : ℝ, u = c • ψ n) ∧
      (∀ n, ∃ f : ℝ → ℝ, Continuous f ∧ ψ n =ᵐ[measA α a b] f ∧ HasNodes f a b n) ∧
      ∀ lam, 0 < lam → StrictAnti fun n => σ n / (σ n + lam) := by
  obtain ⟨-, σ, ψ, h1, h2, h3, h4, h5, h6, h7⟩ := deformOp_hierarchy hk hab α
  refine ⟨deformOp_ae hab α, σ, ψ, h1, h2, h3, h4, h5, h6, h7, fun lam hl m n hmn => ?_⟩
  have e1 := h4 m
  have e2 := h4 n
  have e3 := h3 hmn
  change σ n / (σ n + lam) < σ m / (σ m + lam)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Section 20.1 and 20.4**: `(U_α f)(t) = e^{-αt/2} f(t)` is a unitary map that carries `T_α` to
the operator `S_α` on `L²([a,b], dt)` with the kernel `K_{k,α}`, so the two have the same
eigenvalues. `S_α` is compact and self-adjoint, and `⟨S_α f, f⟩ > 0` for `f ≠ 0`. The Fourier
formula for this number is `form_fourier` in `Positivity.lean`. -/
theorem deformed_operator (hk : 0 < k) (hab : a < b) (α : ℝ) :
    (∀ f, deformS k α a b f =ᵐ[lebI a b] fun t => ∫ s in Ioc a b, Real.exp (-(α * (t + s) / 2)) *
      (2 * Real.cosh ((t - s) / 2)) ^ (-k) * f s) ∧
    (∃ U : Lp ℝ 2 (measA α a b) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI a b),
      (∀ f, U f =ᵐ[lebI a b] fun t => Real.exp (-α * t / 2) * f t) ∧
      ∀ f, U (deformOp k α a b f) = deformS k α a b (U f)) ∧
    IsCompactOperator (deformS k α a b) ∧ (deformS k α a b).IsSymmetric ∧
    ∀ f : Lp ℝ 2 (lebI a b), f ≠ 0 → 0 < ⟪deformS k α a b f, f⟫ :=
  ⟨deformS_ae α, deformOp_unitary k α hab, Top_isCompact k α a b, Top_isSymmetric k α a b,
    fun _ hf => deformS_pos hk hab α hf⟩

/-! ### Remark 20.2 -/

lemma analyticAt_ptFun (k t : ℝ) : AnalyticAt ℝ (ptFun k) t := by
  have h1 : AnalyticAt ℝ (fun t : ℝ => 2 * Real.cosh (t / 2)) t := by fun_prop
  have h2 : ptFun k = fun t => Real.exp (Real.log (2 * Real.cosh (t / 2)) * -k) :=
    funext fun t => Real.rpow_def_of_pos (two_cosh_pos (t / 2)) _
  rw [h2]
  exact ((h1.log (two_cosh_pos (t / 2))).mul analyticAt_const).rexp'

/-- The integral `∫_a^b e^{-α(t+s)/2} (2cosh((t-s)/2))^{-k} ds` is not constant for `t` in the
interval `[a, b]`. -/
theorem integral_defKer_not_const (hk : 0 < k) (hab : a < b) (α : ℝ) :
    ¬ ∃ r : ℝ, ∀ t ∈ Icc a b, ∫ s in a..b, defKer k α t s = r := by
  rintro ⟨r, hr⟩
  set β : ℝ := -(α / 2) with hβ
  set G : ℝ → ℝ := fun u => ptFun k u * Real.exp (-(β * u)) with hG
  have hGc : Continuous G := (continuous_ptFun k).mul (by fun_prop)
  set P : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, G u with hP
  have hPd : ∀ x, HasDerivAt P (G x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable _ _)
      (hGc.stronglyMeasurableAtFilter _ _) hGc.continuousAt
  -- the integral as a function of `t`
  have h1 : ∀ t, ∫ s in a..b, defKer k α t s = Real.exp (2 * β * t) * (P (t - a) - P (t - b)) := by
    intro t
    have h2 : ∀ s, defKer k α t s = Real.exp (2 * β * t) * G (t - s) := fun s => by
      have e1 : Real.exp (-(α * (t + s) / 2)) =
          Real.exp (2 * β * t) * Real.exp (-(β * (t - s))) := by
        rw [← Real.exp_add, hβ]; congr 1; ring
      rw [defKer, e1]
      change Real.exp (2 * β * t) * Real.exp (-(β * (t - s))) * ptFun k (t - s) =
        Real.exp (2 * β * t) * (ptFun k (t - s) * Real.exp (-(β * (t - s))))
      ring
    simp_rw [h2]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left G t,
      hP, intervalIntegral.integral_interval_sub_left (hGc.intervalIntegrable _ _)
        (hGc.intervalIntegrable _ _)]
  -- the value is positive
  have hr0 : 0 < r := by
    rw [← hr a ⟨le_rfl, hab.le⟩]
    refine intervalIntegral.intervalIntegral_pos_of_pos (Continuous.intervalIntegrable ?_ _ _)
      (fun s => mul_pos (Real.exp_pos _) (ptFun_pos k _)) hab
    exact (by fun_prop : Continuous fun s => Real.exp (-(α * (a + s) / 2))).mul
      ((continuous_ptFun k).comp (by fun_prop : Continuous fun s : ℝ => a - s))
  -- the derivative of `P (t - a) - P (t - b) = r e^{-2βt}`
  let f : ℝ → ℝ := fun t => ptFun k (t - a) * Real.exp (β * a) - ptFun k (t - b) * Real.exp (β * b)
  let q : ℝ → ℝ := fun t => -(2 * β * r) * Real.exp (-(β * t))
  have h2 : ∀ t ∈ Ioo a b, f t = q t := by
    intro t ht
    have h3 : HasDerivAt (fun t => P (t - a) - P (t - b)) (G (t - a) - G (t - b)) t :=
      ((hPd (t - a)).comp_sub_const t a).sub ((hPd (t - b)).comp_sub_const t b)
    have h4 : HasDerivAt (fun t => r * Real.exp (-(2 * β * t)))
        (r * (Real.exp (-(2 * β * t)) * -(2 * β))) t := by
      have := ((hasDerivAt_id' t).const_mul (2 * β)).neg.exp.const_mul r
      simpa using this
    have h5 : (fun t => P (t - a) - P (t - b)) =ᶠ[𝓝 t] fun t => r * Real.exp (-(2 * β * t)) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have h6 := hr s ⟨hs.1.le, hs.2.le⟩
      rw [h1] at h6
      rw [← h6, mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have h6 := h3.unique (h4.congr_of_eventuallyEq h5)
    have e1 : ∀ c, G (t - c) = ptFun k (t - c) * Real.exp (β * c) * Real.exp (-(β * t)) :=
      fun c => by
        change ptFun k (t - c) * Real.exp (-(β * (t - c))) = _
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring
    have e2 : Real.exp (-(2 * β * t)) = Real.exp (-(β * t)) * Real.exp (-(β * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, e1, e2] at h6
    refine mul_right_cancel₀ (Real.exp_pos (-(β * t))).ne' ?_
    simp only [f, q]
    linear_combination h6
  -- it holds for all `t`
  have h3 : ∀ t, f t = q t := by
    have hf : AnalyticOnNhd ℝ f univ := fun t _ => by
      have e1 : ∀ c, AnalyticAt ℝ (fun t => ptFun k (t - c)) t := fun c =>
        (analyticAt_ptFun k (t - c)).comp_of_eq (by fun_prop : AnalyticAt ℝ (fun t => t - c) t) rfl
      exact ((e1 a).mul analyticAt_const).sub ((e1 b).mul analyticAt_const)
    have hq : AnalyticOnNhd ℝ q univ := fun t _ => by fun_prop
    have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have h4 := hf.eqOn_of_preconnected_of_eventuallyEq hq isPreconnected_univ
      (mem_univ ((a + b) / 2)) (by
        filter_upwards [Ioo_mem_nhds hm.1 hm.2] with s hs
        exact h2 s hs)
    exact fun t => h4 (mem_univ t)
  -- the left side tends to zero in both directions
  have hlim : ∀ (l : Filter ℝ) (c : ℝ), Tendsto (fun t : ℝ => |t - c|) l atTop →
      Tendsto (fun t => ptFun k (t - c)) l (𝓝 0) := by
    intro l c hl
    refine squeeze_zero (fun t => (ptFun_pos k _).le) (fun t => ptFun_le_exp hk.le _) ?_
    exact Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (by linarith : -(k / 2) < 0)).2 hl)
  by_cases hβ0 : β = 0
  · -- `α = 0`: the kernel is a translation kernel
    have h4 := h3 a
    simp only [f, q, hβ0, mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one, sub_self] at h4
    have h5 : ptFun k (a - b) < ptFun k 0 := by
      refine Real.rpow_lt_rpow_of_neg (two_cosh_pos _) ?_ (by linarith)
      rw [zero_div, Real.cosh_zero]
      have : 1 < Real.cosh ((a - b) / 2) := Real.one_lt_cosh.2 (by
        have : a - b < 0 := by linarith
        exact (by linarith : (a - b) / 2 < 0).ne)
      linarith
    linarith
  · -- otherwise the exponential function is at least `1` in one direction
    have key : ∀ l : Filter ℝ, l.NeBot → (∀ c, Tendsto (fun t : ℝ => |t - c|) l atTop) →
        (∀ᶠ t in l, β * t ≤ 0) → False := by
      intro l hl h4 h5
      have h6 : Tendsto f l (𝓝 (0 * Real.exp (β * a) - 0 * Real.exp (β * b))) :=
        ((hlim l a (h4 a)).mul_const _).sub ((hlim l b (h4 b)).mul_const _)
      rw [zero_mul, zero_mul, sub_zero] at h6
      have h7 : 0 < |2 * β * r| := abs_pos.2 (mul_ne_zero (mul_ne_zero two_ne_zero hβ0) hr0.ne')
      have h8 := (h6.abs.eventually (gt_mem_nhds (by rwa [abs_zero]))).and h5
      obtain ⟨t, h9, h10⟩ := h8.exists
      rw [h3 t] at h9
      simp only [q, abs_mul, abs_neg, Real.abs_exp] at h9
      have h11 : 1 ≤ Real.exp (-(β * t)) := Real.one_le_exp (by linarith)
      have h12 : 0 ≤ |(2 : ℝ)| * |β| * |r| := by positivity
      nlinarith
    rcases lt_or_gt_of_ne hβ0 with h4 | h4
    · refine key atTop inferInstance (fun c => ?_) ?_
      · exact tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ (-c) tendsto_id)
      · filter_upwards [eventually_ge_atTop 0] with t ht
        exact mul_nonpos_of_nonpos_of_nonneg h4.le ht
    · refine key atBot inferInstance (fun c => ?_) ?_
      · exact tendsto_abs_atBot_atTop.comp (tendsto_atBot_add_const_right _ (-c) tendsto_id)
      · filter_upwards [eventually_le_atBot 0] with t ht
        exact mul_nonpos_of_nonneg_of_nonpos h4.le ht

/-- **Remark 20.2**: the Neumann cosines `cos(nπ(t-a)/(b-a))` of `L²([a,b], dt)` do not diagonalize
`S_α`, for any `α`. Already the first of them, the constant function `1`, is not an
eigenfunction. -/
theorem cosines_not_diagonal (hk : 0 < k) (hab : a < b) (α : ℝ) (c : ℕ → Lp ℝ 2 (lebI a b))
    (hc : ∀ n, c n =ᵐ[lebI a b] fun t => Real.cos (n * Real.pi * (t - a) / (b - a))) :
    ¬ ∀ n, ∃ r : ℝ, deformS k α a b (c n) = r • c n := by
  intro h
  obtain ⟨r, hr⟩ := h 0
  have h0 : c 0 =ᵐ[lebI a b] fun _ => (1 : ℝ) := by
    filter_upwards [hc 0] with t ht
    rw [ht]; simp
  have hcont : Continuous fun t => ∫ s in a..b, defKer k α t s := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (-(α * (p.1 + p.2) / 2))).mul
      ((continuous_ptFun k).comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 - p.2))
  refine integral_defKer_not_const hk hab α ⟨r, ?_⟩
  have h1 : (fun t => ∫ s in a..b, defKer k α t s) =ᵐ[volume.restrict (Ioc a b)] fun _ => r := by
    have h2 := deformS_ae (k := k) α (c 0)
    have h3 := Lp.coeFn_smul r (c 0)
    rw [hr] at h2
    filter_upwards [h2, h3, h0] with t e1 e2 e3
    rw [e2, Pi.smul_apply, e3, smul_eq_mul, mul_one] at e1
    rw [e1, intervalIntegral.integral_of_le hab.le]
    refine integral_congr_ae ?_
    filter_upwards [h0] with s hs
    rw [hs, mul_one]
  have h2 : EqOn (fun t => ∫ s in a..b, defKer k α t s) (fun _ => r) (Ioc a b) :=
    Measure.eqOn_Ioc_of_ae_eq volume h1 hcont.continuousOn continuousOn_const
  intro t ht
  have h3 := h2.closure hcont continuous_const
  rw [closure_Ioc hab.ne] at h3
  exact h3 ht

end MockEnding
