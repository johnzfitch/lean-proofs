/-
Differential equations with constant coefficients for `f(x) (2cosh(x/2))^{-k}`.

This is the analytic step in the proof that no differential operator of finite order commutes with
`T_PT` for `k ≠ 1` (`NoCommutingOrder.lean`). If `F(x) = f(x) (2cosh(x/2))^{-k}`, with `f` entire,
satisfies a linear equation with constant coefficients on a real interval, then it does so in the
strip `|Im z| < π`, and Grönwall's inequality bounds `F` and `F'` on the segment from `0` to `iπ`.
But `(2cosh(z/2))^{-k}` is unbounded there. If `f(iπ) ≠ 0`, then `F` is unbounded. If `f(iπ) = 0`
and `f'(iπ) ≠ 0`, then `F'` is `(2cosh(z/2))^{-k}` times a function with the limit
`(1-k) f'(iπ)`, which is unbounded for `k ≠ 1`.
-/
import EichlerKernel.EndConditions
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace EichlerKernel

open MeasureTheory Filter Topology Set Finset
open scoped ContDiff

variable {k a b : ℝ}

/-! ### Restriction to the real line -/

lemma differentiableOn_iteratedDeriv {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F strip) (j : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv j F) strip := by
  induction j with
  | zero => simpa using hF
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv isOpen_strip

lemma hasDerivAt_iteratedDeriv {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F strip) (j : ℕ) {z : ℂ}
    (hz : z ∈ strip) : HasDerivAt (iteratedDeriv j F) (iteratedDeriv (j + 1) F z) z := by
  rw [iteratedDeriv_succ]
  exact ((differentiableOn_iteratedDeriv hF j).differentiableAt
    (isOpen_strip.mem_nhds hz)).hasDerivAt

/-- Real and complex derivatives agree on the real line. -/
lemma iteratedDeriv_restrict {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F strip) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun t : ℝ => F t) x = iteratedDeriv j F x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv j (fun t : ℝ => F t) =
      fun t : ℝ => iteratedDeriv j F t from funext ih]
    exact (hasDerivAt_iteratedDeriv hF j (ofReal_mem_strip x)).comp_ofReal.deriv

/-! ### Solutions of an equation with constant coefficients are bounded at `iπ` -/

lemma mul_I_mem_strip {t : ℝ} (ht : t ∈ Set.Ico 0 Real.pi) : (t : ℂ) * Complex.I ∈ strip := by
  simp [strip, abs_of_nonneg ht.1, ht.2]

/-- If `F` is analytic in the strip and satisfies `∑_{j ≤ n} C_j F^{(j)} = 0` with `C_n ≠ 0`, then
`F` and `F'` are bounded on the segment from `0` to `iπ`. -/
lemma bounded_of_ode {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F strip) {n : ℕ} {C : ℕ → ℂ}
    (hC : C n ≠ 0) (h : ∀ z ∈ strip, ∑ j ∈ range (n + 1), C j * iteratedDeriv j F z = 0) :
    ∃ B, ∀ t ∈ Set.Ico 0 Real.pi,
      ‖F (t * Complex.I)‖ ≤ B ∧ ‖deriv F (t * Complex.I)‖ ≤ B := by
  -- two more derivatives, so that `F` and `F'` are among the unknowns
  have h1 : ∀ i, ∀ z ∈ strip, ∑ j ∈ range (n + 1), C j * iteratedDeriv (j + i) F z = 0 := by
    intro i
    induction i with
    | zero => simpa using h
    | succ i ih =>
      intro z hz
      have h2 : HasDerivAt (fun z => ∑ j ∈ range (n + 1), C j * iteratedDeriv (j + i) F z)
          (∑ j ∈ range (n + 1), C j * iteratedDeriv (j + (i + 1)) F z) z :=
        HasDerivAt.fun_sum fun j _ => (hasDerivAt_iteratedDeriv hF (j + i) hz).const_mul (C j)
      have h3 : (fun z => ∑ j ∈ range (n + 1), C j * iteratedDeriv (j + i) F z) =ᶠ[𝓝 z]
          fun _ => 0 := by
        filter_upwards [isOpen_strip.mem_nhds hz] with w hw using ih w hw
      exact h2.unique ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq h3)
  let Φ : ℝ → Fin (n + 2) → ℂ := fun t i => iteratedDeriv i F (t * Complex.I)
  let Φ' : ℝ → Fin (n + 2) → ℂ := fun t i => iteratedDeriv (i + 1) F (t * Complex.I) * Complex.I
  set K : ℝ := 1 + ∑ j ∈ range n, ‖C j / C n‖ with hK
  have hK0 : 0 ≤ ∑ j ∈ range n, ‖C j / C n‖ := sum_nonneg fun _ _ => norm_nonneg _
  have hd : ∀ t ∈ Set.Ico 0 Real.pi, HasDerivAt Φ (Φ' t) t := fun t ht => by
    refine hasDerivAt_pi.2 fun i => ?_
    have h2 := hasDerivAt_iteratedDeriv hF i (mul_I_mem_strip ht)
    have h3 : HasDerivAt (fun z : ℂ => z * Complex.I) Complex.I (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).mul_const Complex.I
    exact (HasDerivAt.comp (t : ℂ) (h₂ := iteratedDeriv i F) h2 h3).comp_ofReal
  have hb : ∀ t ∈ Set.Ico 0 Real.pi, ‖Φ' t‖ ≤ K * ‖Φ t‖ := fun t ht => by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    simp only [Φ', norm_mul, Complex.norm_I, mul_one]
    rcases Nat.lt_succ_iff_lt_or_eq.1 i.2 with hi | hi
    · have h2 := norm_le_pi_norm (Φ t) ⟨i + 1, by omega⟩
      refine h2.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
    · have h2 := h1 2 _ (mul_I_mem_strip ht)
      rw [sum_range_succ] at h2
      have h3 : iteratedDeriv (n + 2) F (t * Complex.I) =
          -∑ j ∈ range n, C j / C n * iteratedDeriv (j + 2) F (t * Complex.I) := by
        have h4 : ∑ j ∈ range n, C j / C n * iteratedDeriv (j + 2) F (t * Complex.I) =
            (∑ j ∈ range n, C j * iteratedDeriv (j + 2) F (t * Complex.I)) / C n := by
          rw [sum_div]; exact sum_congr rfl fun j _ => by ring
        rw [h4, eq_neg_iff_add_eq_zero]
        field_simp
        linear_combination h2
      rw [show (i : ℕ) + 1 = n + 2 by omega, h3, norm_neg]
      refine (norm_sum_le _ _).trans ?_
      have h5 : ∑ j ∈ range n, ‖C j / C n * iteratedDeriv (j + 2) F (t * Complex.I)‖ ≤
          ∑ j ∈ range n, ‖C j / C n‖ * ‖Φ t‖ := by
        refine sum_le_sum fun j hj => ?_
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact norm_le_pi_norm (Φ t) ⟨j + 2, by have := mem_range.1 hj; omega⟩
      rw [← sum_mul] at h5
      refine h5.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hK1 : 0 ≤ K := by linarith
  refine ⟨‖Φ 0‖ * Real.exp (K * Real.pi), fun t ht => ?_⟩
  have h2 : ‖Φ t‖ ≤ ‖Φ 0‖ * Real.exp (K * Real.pi) := by
    have h3 := norm_le_gronwallBound_of_norm_deriv_right_le (f := Φ) (f' := Φ') (δ := ‖Φ 0‖)
      (K := K) (ε := 0) (a := 0) (b := t)
      (fun s hs => (hd s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousAt.continuousWithinAt)
      (fun s hs => (hd s ⟨hs.1, hs.2.trans ht.2⟩).hasDerivWithinAt) le_rfl
      (fun s hs => by rw [add_zero]; exact hb s ⟨hs.1, hs.2.trans ht.2⟩) t ⟨ht.1, le_rfl⟩
    rw [gronwallBound_ε0, sub_zero] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left ht.2.le hK1
  constructor
  · have h3 := (norm_le_pi_norm (Φ t) ⟨0, by omega⟩).trans h2
    simpa [Φ] using h3
  · have h3 := (norm_le_pi_norm (Φ t) ⟨1, by omega⟩).trans h2
    simpa [Φ] using h3

/-! ### The singularity at `iπ` -/

lemma hasDerivAt_ptC (k : ℝ) {z : ℂ} (hz : z ∈ strip) :
    HasDerivAt (ptC k) (ptC k z * (-(k / 2 : ℂ) * Complex.tanh (z / 2))) z := by
  obtain ⟨h1, h2⟩ := two_cos_le (z := z) hz le_rfl
  have h3 : 2 * Complex.cosh (z / 2) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inl (h1.trans_le h2))
  have h4 : HasDerivAt (fun z : ℂ => 2 * Complex.cosh (z / 2)) (Complex.sinh (z / 2)) z := by
    have := (((hasDerivAt_id z).div_const 2).ccosh).const_mul 2
    refine this.congr_deriv ?_
    simp only [id]; ring
  refine (h4.cpow_const (c := ((-k : ℝ) : ℂ)) h3).congr_deriv ?_
  have h5 : (2 : ℂ) * Complex.cosh (z / 2) ≠ 0 := Complex.slitPlane_ne_zero h3
  have h6 : Complex.cosh (z / 2) ≠ 0 := cosh_half_ne hz
  rw [Complex.cpow_sub _ _ h5, Complex.cpow_one, Complex.tanh_eq_sinh_div_cosh, ptC]
  push_cast
  field_simp

lemma tendsto_mul_I : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[<] Real.pi)
    (𝓝[≠] ((Real.pi : ℂ) * Complex.I)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) * Complex.I).continuousAt (x := Real.pi)
      ).mono_left nhdsWithin_le_nhds
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    have h1 : t < Real.pi := ht
    have : (t : ℂ) * Complex.I ≠ (Real.pi : ℂ) * Complex.I := fun h2 =>
      h1.ne (by exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2)
    simpa using this

/-- `tanh(z/2) f(z) → 2 f'(iπ)` if `f(iπ) = 0`. -/
lemma tendsto_tanh_mul {f : ℂ → ℂ} {f' : ℂ} (h : HasDerivAt f f' ((Real.pi : ℂ) * Complex.I))
    (h0 : f ((Real.pi : ℂ) * Complex.I) = 0) :
    Tendsto (fun z => Complex.tanh (z / 2) * f z) (𝓝[≠] ((Real.pi : ℂ) * Complex.I))
      (𝓝 (2 * f')) := by
  set p : ℂ := (Real.pi : ℂ) * Complex.I with hp
  have hs : Complex.sinh (p / 2) = Complex.I := by
    rw [hp, show (Real.pi : ℂ) * Complex.I / 2 = (Real.pi / 2 : ℂ) * Complex.I by ring,
      Complex.sinh_mul_I, Complex.sin_pi_div_two, one_mul]
  have hc : Complex.cosh (p / 2) = 0 := by
    rw [hp, show (Real.pi : ℂ) * Complex.I / 2 = (Real.pi / 2 : ℂ) * Complex.I by ring,
      Complex.cosh_mul_I, Complex.cos_pi_div_two]
  have h1 : HasDerivAt (fun z : ℂ => Complex.cosh (z / 2)) (Complex.I / 2) p := by
    refine (((hasDerivAt_id p).div_const 2).ccosh).congr_deriv ?_
    simp only [id]; rw [hs]; ring
  have h2 := hasDerivAt_iff_tendsto_slope.1 h
  have h3 := hasDerivAt_iff_tendsto_slope.1 h1
  have h4 : Tendsto (fun z : ℂ => Complex.sinh (z / 2)) (𝓝[≠] p) (𝓝 Complex.I) := by
    rw [← hs]
    exact ((by fun_prop : Continuous fun z : ℂ => Complex.sinh (z / 2)).tendsto p).mono_left
      nhdsWithin_le_nhds
  have h5 := h4.mul (h2.div h3 (div_ne_zero Complex.I_ne_zero two_ne_zero))
  have e : Complex.I * (f' / (Complex.I / 2)) = 2 * f' := by
    field_simp
  rw [e] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with z hz
  have hz' : z - p ≠ 0 := sub_ne_zero.2 hz
  simp only [Pi.div_apply, slope_def_field, h0, hc, sub_zero]
  rw [Complex.tanh_eq_sinh_div_cosh, div_div_div_cancel_right₀ hz']
  ring

/-- **The singularity excludes an equation with constant coefficients.** Let `f` be entire with
`f(iπ) ≠ 0` or `f'(iπ) ≠ 0`. For `k > 0`, `k ≠ 1`, the function `f(x) (2cosh(x/2))^{-k}` does not
satisfy a linear differential equation with constant coefficients on a real interval. -/
theorem no_ode (hk : 0 < k) (hk1 : k ≠ 1) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f ((Real.pi : ℂ) * Complex.I) ≠ 0 ∨ deriv f ((Real.pi : ℂ) * Complex.I) ≠ 0)
    {n : ℕ} {C : ℕ → ℂ} (hC : C n ≠ 0) {l m : ℝ} (hlm : l < m)
    (h : ∀ x ∈ Set.Ioo l m, ∑ j ∈ range (n + 1),
      C j * iteratedDeriv j (fun t : ℝ => f t * ptC k t) x = 0) : False := by
  set F : ℂ → ℂ := fun z => f z * ptC k z with hF
  have hd : DifferentiableOn ℂ F strip := fun z hz =>
    ((hf z).mul (hasDerivAt_ptC k hz).differentiableAt).differentiableWithinAt
  have h1 : ∀ z ∈ strip, ∑ j ∈ range (n + 1), C j * iteratedDeriv j F z = 0 := by
    refine eqOn_strip_zero (F := fun z => ∑ j ∈ range (n + 1), C j * iteratedDeriv j F z)
      (DifferentiableOn.fun_sum fun j _ =>
        (differentiableOn_iteratedDeriv hd j).const_mul (C j)) hlm fun x hx => ?_
    rw [← h x hx]
    exact sum_congr rfl fun j _ => by rw [← iteratedDeriv_restrict hd]
  obtain ⟨B, hB⟩ := bounded_of_ode hd hC h1
  have hev : ∀ᶠ t : ℝ in 𝓝[<] Real.pi, t ∈ Set.Ico 0 Real.pi :=
    mem_of_superset (Ioo_mem_nhdsLT Real.pi_pos) Ioo_subset_Ico_self
  have key : ∀ {G : ℂ → ℂ} {L : ℂ}, L ≠ 0 →
      Tendsto (fun t : ℝ => G (t * Complex.I)) (𝓝[<] Real.pi) (𝓝 L) →
      (∀ t ∈ Set.Ico 0 Real.pi, ‖ptC k (t * Complex.I) * G (t * Complex.I)‖ ≤ B) → False :=
    fun {G L} hL h2 h3 => by
      have h4 := (tendsto_norm_ptC hk).atTop_mul_pos (norm_pos_iff.2 hL) h2.norm
      obtain ⟨t, h5, h6⟩ := ((h4.eventually_gt_atTop B).and hev).exists
      have h7 := h3 t h6
      rw [norm_mul] at h7
      exact absurd h7 (not_le.2 h5)
  by_cases h0 : f ((Real.pi : ℂ) * Complex.I) = 0
  · have hf' := hf0.resolve_left (not_not.2 h0)
    have hdf : Continuous (deriv f) := (hf.contDiff (n := 1)).continuous_deriv le_rfl
    refine key (G := fun z => deriv f z - (k / 2 : ℂ) * (Complex.tanh (z / 2) * f z))
      (L := deriv f ((Real.pi : ℂ) * Complex.I) -
        (k / 2 : ℂ) * (2 * deriv f ((Real.pi : ℂ) * Complex.I))) ?_ ?_ fun t ht => ?_
    · rw [show deriv f ((Real.pi : ℂ) * Complex.I) - (k / 2 : ℂ) *
        (2 * deriv f ((Real.pi : ℂ) * Complex.I)) =
          (1 - k : ℂ) * deriv f ((Real.pi : ℂ) * Complex.I) by ring]
      refine mul_ne_zero (sub_ne_zero.2 ?_) hf'
      exact_mod_cast hk1.symm
    · exact ((hdf.tendsto _).mono_left nhdsWithin_le_nhds |>.sub
        ((tendsto_tanh_mul (hf _).hasDerivAt h0).const_mul _)).comp tendsto_mul_I
    · have h2 := (hB t ht).2
      have h3 := ((hf (t * Complex.I)).hasDerivAt.mul (hasDerivAt_ptC k (mul_I_mem_strip ht))).deriv
      have h4 : deriv F (t * Complex.I) = ptC k (t * Complex.I) * (deriv f (t * Complex.I) -
          (k / 2 : ℂ) * (Complex.tanh (t * Complex.I / 2) * f (t * Complex.I))) := by
        refine Eq.trans h3 ?_
        ring
      rwa [h4] at h2
  · refine key (G := f) h0 (((hf.continuous.tendsto _).mono_left nhdsWithin_le_nhds).comp
      tendsto_mul_I) fun t ht => ?_
    rw [mul_comm]
    exact (hB t ht).1

end EichlerKernel
