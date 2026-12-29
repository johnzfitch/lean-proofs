/-
"Identity-Protected Recency Transport", Theorem 5.1, first part. For `f` in `L²(ℝ)` let `c_n` be
the coefficients of the restriction of `f` to `(a, b)` with respect to the modes of the Robin
operator on `(a, b)`, and let `ξ_n = n π / (b - a)`. When `a → -∞` and `b → ∞`,

  `∑ cos(s ξ_n) |c_n|² → ⟨f, (f(· + s) + f(· - s)) / 2⟩`, and `|c_0|² → 0`.

The paper compares the resolvents with the resolvent of `-∂² + α²` on the whole line. The proof here
uses the identity `u_n(t + s) + u_n(t - s) = 2 cos(s ξ_n) u_n(t)` instead, which holds for every
mode with `n ≥ 1`. For a function whose support has a distance of at least `|s|` from the ends of
`(a, b)` it gives the first statement with an error that comes from the mode `n = 0` alone. The
general case follows because both sides are continuous in `f`, uniformly in `a` and `b`.
-/
import RecencyTransport.Calculus
import Mathlib.MeasureTheory.Function.ContinuousMapDense

namespace RecencyTransport

open Set MeasureTheory ComplexConjugate Filter Topology
open RecencyOperator (eig mode freq nmode)

/-! ### Quadratic forms of contractions -/

section Quadratic

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedAddCommGroup Y]
  [InnerProductSpace ℂ Y]

lemma quad_lipschitz {P : X →L[ℂ] Y} (hP : ∀ x, ‖P x‖ ≤ ‖x‖) {D : Y →L[ℂ] Y}
    (hD : ∀ y, ‖D y‖ ≤ ‖y‖) (x y : X) :
    ‖inner ℂ (P x) (D (P x)) - inner ℂ (P y) (D (P y))‖ ≤ ‖x - y‖ * (‖x‖ + ‖y‖) := by
  have e : inner ℂ (P x) (D (P x)) - inner ℂ (P y) (D (P y)) =
      inner ℂ (P (x - y)) (D (P x)) + inner ℂ (P y) (D (P (x - y))) := by
    simp only [map_sub, inner_sub_left, inner_sub_right]; ring
  have h1 : ‖inner ℂ (P (x - y)) (D (P x))‖ ≤ ‖x - y‖ * ‖x‖ :=
    (norm_inner_le_norm _ _).trans
      (mul_le_mul (hP _) ((hD _).trans (hP _)) (norm_nonneg _) (norm_nonneg _))
  have h2 : ‖inner ℂ (P y) (D (P (x - y)))‖ ≤ ‖y‖ * ‖x - y‖ :=
    (norm_inner_le_norm _ _).trans
      (mul_le_mul (hP _) ((hD _).trans (hP _)) (norm_nonneg _) (norm_nonneg _))
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  ring

omit [InnerProductSpace ℂ X] in
/-- Convergence on a dense set gives convergence everywhere, for functions that are locally
Lipschitz with a common bound. -/
lemma tendsto_of_dense {ι : Type*} {l : Filter ι} {Q : ι → X → ℂ} {A : X → ℂ} {D : Set X}
    (hD : Dense D) (hQ : ∀ i x y, ‖Q i x - Q i y‖ ≤ ‖x - y‖ * (‖x‖ + ‖y‖))
    (hA : ∀ x y, ‖A x - A y‖ ≤ ‖x - y‖ * (‖x‖ + ‖y‖))
    (h : ∀ y ∈ D, Tendsto (fun i => Q i y) l (𝓝 (A y))) (x : X) :
    Tendsto (fun i => Q i x) l (𝓝 (A x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : Continuous fun y : X => ‖x - y‖ * (‖x‖ + ‖y‖) := by fun_prop
  obtain ⟨y, hy, hyD⟩ := hD.inter_open_nonempty _ (isOpen_lt hc (continuous_const (y := ε / 3)))
    ⟨x, by simpa using hε⟩
  replace hy : ‖x - y‖ * (‖x‖ + ‖y‖) < ε / 3 := hy
  filter_upwards [Metric.tendsto_nhds.1 (h y hyD) (ε / 3) (by positivity)] with i hi
  rw [dist_eq_norm] at hi ⊢
  have e : Q i x - A x = (Q i x - Q i y) + (Q i y - A y) + (A y - A x) := by ring
  rw [e]
  refine norm_add₃_le.trans_lt ?_
  have h1 := (hQ i x y).trans_lt hy
  have h2 : ‖A y - A x‖ < ε / 3 := by rw [norm_sub_rev]; exact (hA x y).trans_lt hy
  linarith

end Quadratic

/-! ### Functions on the line -/

/-- The space `L²(ℝ)`. -/
abbrev LR : Type := Lp ℂ 2 (volume : Measure ℝ)

/-- The restriction of a function to `(a, b)`. -/
noncomputable def cut (a b : ℝ) : LR →L[ℂ] L2 a b ℂ := LpToLpRestrictCLM ℝ ℂ ℂ volume 2 (Ioc a b)

lemma cut_ae (a b : ℝ) (f : LR) : cut a b f =ᵐ[iv a b] f := LpToLpRestrictCLM_coeFn ℂ (Ioc a b) f

lemma norm_cut_le (a b : ℝ) (f : LR) : ‖cut a b f‖ ≤ ‖f‖ := norm_Lp_toLp_restrict_le _ _

/-- The translation `f ↦ f(· + s)`. -/
noncomputable def transl (s : ℝ) : LR →L[ℂ] LR :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun t => t + s)
    (measurePreserving_add_right volume s)).toContinuousLinearMap

lemma transl_ae (s : ℝ) (f : LR) : transl s f =ᵐ[volume] fun t => f (t + s) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume s)

lemma norm_transl (s : ℝ) (f : LR) : ‖transl s f‖ = ‖f‖ :=
  LinearIsometry.norm_map (Lp.compMeasurePreservingₗᵢ ℂ (fun t : ℝ => t + s)
    (measurePreserving_add_right volume s)) f

/-- The mean of the translations by `s` and by `-s`. -/
noncomputable def avg (s : ℝ) : LR →L[ℂ] LR := (2⁻¹ : ℂ) • (transl s + transl (-s))

lemma avg_apply (s : ℝ) (f : LR) : avg s f = (2⁻¹ : ℂ) • (transl s f + transl (-s) f) := rfl

lemma norm_avg_le (s : ℝ) (f : LR) : ‖avg s f‖ ≤ ‖f‖ := by
  rw [avg_apply, norm_smul, norm_inv, Complex.norm_ofNat]
  have := norm_add_le (transl s f) (transl (-s) f)
  rw [norm_transl, norm_transl] at this
  linarith

lemma avg_ae (s : ℝ) {f : LR} {g : ℝ → ℂ} (h : f =ᵐ[volume] g) :
    avg s f =ᵐ[volume] fun t => 2⁻¹ * (g (t + s) + g (t + -s)) := by
  have hs : ∀ s : ℝ, transl s f =ᵐ[volume] fun t => g (t + s) := fun s =>
    (transl_ae s f).trans
      ((measurePreserving_add_right volume s).quasiMeasurePreserving.ae_eq_comp h)
  rw [avg_apply]
  filter_upwards [Lp.coeFn_smul (2⁻¹ : ℂ) (transl s f + transl (-s) f),
    Lp.coeFn_add (transl s f) (transl (-s) f), hs s, hs (-s)] with t h1 h2 h3 h4
  rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, h4, smul_eq_mul]

/-- The classes of the continuous functions with compact support. -/
def cc : Set LR := {f | ∃ g : ℝ → ℂ, Continuous g ∧ HasCompactSupport g ∧ f =ᵐ[volume] g}

lemma dense_cc : Dense cc := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ε := ENNReal.ofReal (ε / 2)) (by simpa using hε)
  refine ⟨hg4.toLp g, ⟨g, hg3, hg1, hg4.coeFn_toLp⟩, ?_⟩
  have e : ((f - hg4.toLp g : LR) : ℝ → ℂ) =ᵐ[volume] (f : ℝ → ℂ) - g := by
    filter_upwards [Lp.coeFn_sub f (hg4.toLp g), hg4.coeFn_toLp] with t h1 h2
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply]
  rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae e]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg2).trans_lt ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  linarith

lemma exists_radius {g : ℝ → ℂ} (hc : HasCompactSupport g) :
    ∃ R, 0 ≤ R ∧ ∀ t, R < |t| → g t = 0 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun t ht => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  have := hR h
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
  exact absurd ht (not_lt.2 (this.trans (le_max_left _ _)))

lemma inner_cut {a b : ℝ} {f : LR} (hf : ∀ᵐ t, t ∉ Ioc a b → (f : ℝ → ℂ) t = 0) (h : LR) :
    inner ℂ (cut a b f) (cut a b h) = inner ℂ f h := by
  have h0 : ∫ t in Ioc a b, inner ℂ ((f : ℝ → ℂ) t) ((h : ℝ → ℂ) t) =
      ∫ t, inner ℂ ((f : ℝ → ℂ) t) ((h : ℝ → ℂ) t) := by
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [hf] with t ht h1
    rw [ht h1, inner_zero_left]
  rw [L2.inner_def, L2.inner_def, ← h0]
  refine integral_congr_ae ?_
  filter_upwards [cut_ae a b f, cut_ae a b h] with t h1 h2
  rw [h1, h2]

/-! ### The modes under translations -/

/-- The factor of the mode of number `n` in the translation identity. -/
noncomputable def kap (β L s : ℝ) : ℕ → ℝ
  | 0 => Real.cosh (β * s)
  | n + 1 => Real.cos (s * freq L (n + 1))

lemma kap_eq (β L s : ℝ) (n : ℕ) : kap β L s n =
    Real.cos (s * freq L n) + if n = 0 then Real.cosh (β * s) - 1 else 0 := by
  cases n <;> simp [kap, freq]

/-- `u_n(t + s) + u_n(t - s) = 2 cos(s ξ_n) u_n(t)` for `n ≥ 1`. For `n = 0` the factor is
`2 cosh(β s)`. -/
lemma mode_shift (β L s : ℝ) (n : ℕ) (t : ℝ) :
    mode β L n (t + s) + mode β L n (t - s) = 2 * kap β L s n * mode β L n t := by
  cases n with
  | zero =>
    simp only [mode, kap]
    rw [Real.cosh_eq, mul_add, mul_sub, Real.exp_add, sub_eq_add_neg, Real.exp_add]
    ring
  | succ n =>
    simp only [mode, kap]
    rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub,
      mul_comm s]
    ring

lemma phi_shift (β a b s : ℝ) (n : ℕ) (t : ℝ) :
    phi β a b n (t + s) + phi β a b n (t - s) = 2 * kap β (b - a) s n * phi β a b n t := by
  have h := mode_shift β (b - a) s n (t - a)
  rw [phi_eq, phi_eq, phi_eq, add_sub_right_comm, sub_right_comm, ← mul_add, h]
  ring

variable {a b α β s : ℝ} {f : LR} {g : ℝ → ℂ}

lemma co_cut (hab : a < b) (β : ℝ) (n : ℕ) (hfg : f =ᵐ[volume] g)
    (hs : ∀ t, t ∉ Ioc a b → g t = 0) :
    co (modeL ℂ β hab) n (cut a b f) = ∫ t, (phi β a b n t : ℂ) * g t := by
  have h0 : ∫ t in Ioc a b, (phi β a b n t : ℂ) * g t = ∫ t, (phi β a b n t : ℂ) * g t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [hs t ht, mul_zero]
  rw [co_modeL, coeff, ← h0]
  refine integral_congr_ae ?_
  filter_upwards [cut_ae a b f, ae_restrict_of_ae hfg] with t h1 h2
  rw [h1, h2, smul_eq_mul]

/-- For a function whose support has a distance of at least `|s|` from the ends of the interval, the
operator `avg s` multiplies the coefficient of number `n` by `cos(s ξ_n)`, or `cosh(β s)` if
`n = 0`. -/
lemma co_avg (hab : a < b) (β s : ℝ) (n : ℕ) (hfg : f =ᵐ[volume] g) (hg : Continuous g)
    (hc : HasCompactSupport g) (hs : ∀ t, t ∉ Ioc (a + |s|) (b - |s|) → g t = 0) :
    co (modeL ℂ β hab) n (cut a b (avg s f)) =
      (kap β (b - a) s n : ℂ) * co (modeL ℂ β hab) n (cut a b f) := by
  have h1 := neg_abs_le s
  have h2 := le_abs_self s
  have h3 := abs_nonneg s
  rw [co_cut hab β n (avg_ae s hfg) fun t ht => ?_, co_cut hab β n hfg fun t ht => hs t fun h => ht
    ⟨by linarith [h.1], by linarith [h.2]⟩]
  · have i0 : ∀ r : ℝ, Integrable fun t => (phi β a b n (t - r) : ℂ) * g t := fun r =>
      Continuous.integrable_of_hasCompactSupport (by fun_prop) hc.mul_left
    have i1 : ∀ r : ℝ, Integrable fun t => (phi β a b n t : ℂ) * g (t + r) := fun r => by
      simpa only [add_sub_cancel_right] using (i0 r).comp_add_right r
    have h4 : ∀ r : ℝ, ∫ t, (phi β a b n t : ℂ) * g (t + r) =
        ∫ t, (phi β a b n (t - r) : ℂ) * g t := fun r => by
      have := integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun t => (phi β a b n (t - r) : ℂ) * g t) r
      simpa only [add_sub_cancel_right] using this
    calc ∫ t, (phi β a b n t : ℂ) * (2⁻¹ * (g (t + s) + g (t + -s)))
        = ∫ t, 2⁻¹ * ((phi β a b n t : ℂ) * g (t + s) + (phi β a b n t : ℂ) * g (t + -s)) :=
          integral_congr_ae (.of_forall fun t => by ring)
      _ = 2⁻¹ * ∫ t, ((phi β a b n (t - s) : ℂ) * g t + (phi β a b n (t - -s) : ℂ) * g t) := by
          rw [integral_const_mul, integral_add (i1 _) (i1 _), h4, h4,
            ← integral_add (i0 _) (i0 _)]
      _ = 2⁻¹ * ∫ t, (2 * kap β (b - a) s n : ℂ) * ((phi β a b n t : ℂ) * g t) := by
          congr 1
          refine integral_congr_ae (.of_forall fun t => ?_)
          have h5 := congrArg (fun x : ℝ => (x : ℂ)) (phi_shift β a b s n t)
          push_cast at h5
          simp only [sub_neg_eq_add]
          linear_combination g t * h5
      _ = _ := by rw [integral_const_mul]; ring
  · rw [hs (t + s) fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩,
      hs (t + -s) fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩, add_zero, mul_zero]

/-! ### The protected mode -/

lemma integral_mode_zero_ge (α : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) :
    Real.exp (α * -a) ^ 2 * min b (-a) ≤ ∫ t in 0..b - a, mode α (b - a) 0 t ^ 2 := by
  have hc : Continuous fun t => mode α (b - a) 0 t ^ 2 := by fun_prop
  have hi : ∀ x y, IntervalIntegrable (fun t => mode α (b - a) 0 t ^ 2) volume x y := fun x y =>
    hc.intervalIntegrable x y
  have h0 : ∀ x y : ℝ, x ≤ y → 0 ≤ ∫ t in x..y, mode α (b - a) 0 t ^ 2 := fun x y h =>
    intervalIntegral.integral_nonneg h fun t _ => sq_nonneg _
  have hm : ∀ t, mode α (b - a) 0 t = Real.exp (α * t) := fun t => rfl
  have key : ∀ x y : ℝ, x ≤ y → (∀ t ∈ Icc x y, α * -a ≤ α * t) →
      Real.exp (α * -a) ^ 2 * (y - x) ≤ ∫ t in x..y, mode α (b - a) 0 t ^ 2 := fun x y h h1 => by
    have := intervalIntegral.integral_mono_on h
      (intervalIntegrable_const (c := Real.exp (α * -a) ^ 2)) (hi x y) fun t ht => by
        rw [hm]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (h1 t ht)) 2
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  have hs := intervalIntegral.integral_add_adjacent_intervals (hi 0 (-a)) (hi (-a) (b - a))
  have hp := sq_nonneg (Real.exp (α * -a))
  rcases le_total 0 α with h | h
  · have h1 := key (-a) (b - a) (by linarith) fun t ht => mul_le_mul_of_nonneg_left ht.1 h
    have h2 := h0 0 (-a) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left (min_le_left b (-a)) hp
    rw [show b - a - -a = b by ring] at h1
    linarith
  · have h1 := key 0 (-a) (by linarith) fun t ht => mul_le_mul_of_nonpos_left ht.2 h
    have h2 := h0 (-a) (b - a) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left (min_le_right b (-a)) hp
    rw [sub_zero] at h1
    linarith

/-- On a bounded set the normalized mode `φ_0` is small if the interval is long at both ends. -/
lemma phi_zero_le (α : ℝ) (ha : a < 0) (hb : 0 < b) {R t : ℝ} (ht : |t| ≤ R) :
    |phi α a b 0 t| ≤ Real.exp (|α| * R) * (√(min b (-a)))⁻¹ := by
  have hm : 0 < min b (-a) := lt_min hb (by linarith)
  have h1 := Real.sqrt_le_sqrt (integral_mode_zero_ge α ha.le hb.le)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le] at h1
  have h2 := Real.sqrt_pos.2 hm
  have h3 := Real.exp_pos (α * -a)
  rw [phi_eq, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [show mode α (b - a) 0 (t - a) = Real.exp (α * (t - a)) from rfl, Real.abs_exp]
  have h4 : Real.exp (α * (t - a)) = Real.exp (α * -a) * Real.exp (α * t) := by
    rw [← Real.exp_add]; ring_nf
  have h5 : Real.exp (α * t) ≤ Real.exp (|α| * R) := by
    rw [Real.exp_le_exp]
    calc α * t ≤ |α * t| := le_abs_self _
      _ = |α| * |t| := abs_mul _ _
      _ ≤ |α| * R := by gcongr
  calc (√(∫ s in 0..b - a, mode α (b - a) 0 s ^ 2))⁻¹ * Real.exp (α * (t - a))
      ≤ (Real.exp (α * -a) * √(min b (-a)))⁻¹ * (Real.exp (α * -a) * Real.exp (|α| * R)) := by
        rw [h4]; gcongr
    _ = _ := by field_simp

lemma norm_co_zero_le (hab : a < b) (α : ℝ) (ha : a < 0) (hb : 0 < b) (hfg : f =ᵐ[volume] g)
    (hg : Continuous g) (hc : HasCompactSupport g) {R : ℝ} (hR : ∀ t, R < |t| → g t = 0) :
    ‖co (modeL ℂ α hab) 0 (cut a b f)‖ ≤
      Real.exp (|α| * R) * (√(min b (-a)))⁻¹ * ∫ t, ‖g t‖ := by
  have hi : Integrable fun t => ‖g t‖ := (hg.integrable_of_hasCompactSupport hc).norm
  rw [co_modeL, coeff, ← integral_const_mul]
  calc ‖∫ t, (phi α a b 0 t : ℂ) • (cut a b f : ℝ → ℂ) t ∂iv a b‖
      ≤ ∫ t, Real.exp (|α| * R) * (√(min b (-a)))⁻¹ * ‖g t‖ ∂iv a b := by
        refine norm_integral_le_of_norm_le (hi.const_mul _).restrict ?_
        filter_upwards [cut_ae a b f, ae_restrict_of_ae hfg] with t h1 h2
        rw [h1, h2, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        by_cases h : |t| ≤ R
        · exact mul_le_mul_of_nonneg_right (phi_zero_le α ha hb h) (norm_nonneg _)
        · rw [hR t (not_le.1 h), norm_zero, mul_zero, mul_zero]
    _ ≤ ∫ t, Real.exp (|α| * R) * (√(min b (-a)))⁻¹ * ‖g t‖ :=
        setIntegral_le_integral (hi.const_mul _) (.of_forall fun t => by positivity)

lemma inner_proj_self (hab : a < b) (α : ℝ) (n : ℕ) (u : L2 a b ℂ) :
    inner ℂ u (proj (modeL ℂ α hab) n u) = ((‖co (modeL ℂ α hab) n u‖ ^ 2 : ℝ) : ℂ) := by
  rw [proj_apply, ← inner_conj_symm, ← inner_co, inner_self_eq_norm_sq_to_K, map_pow]
  simp

lemma norm_proj_le (hab : a < b) (α : ℝ) (n : ℕ) (u : L2 a b ℂ) :
    ‖proj (modeL ℂ α hab) n u‖ ≤ ‖u‖ := by
  rw [proj_apply, LinearIsometry.norm_map]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  exact le_hasSum ((isSum_modeL α hab).hasSum_norm_sq u) n fun _ _ => sq_nonneg _

variable {ι : Type*} {l : Filter ι} {x y : ι → ℝ}

/-- **Section 5**, the claim after Theorem 5.1: the share `‖P_0 f‖²` of the protected mode tends to
zero when both ends of the interval recede. This holds for every `f` in `L²(ℝ)` and every `α`, also
for `α = 0`. -/
theorem protected_share (α : ℝ) (hxy : ∀ i, x i < y i) (hx : Tendsto x l atBot)
    (hy : Tendsto y l atTop) (f : LR) :
    Tendsto (fun i => ‖proj (modeL ℂ α (hxy i)) 0 (cut (x i) (y i) f)‖ ^ 2) l (𝓝 0) := by
  have key : Tendsto (fun i => inner ℂ (cut (x i) (y i) f)
      (proj (modeL ℂ α (hxy i)) 0 (cut (x i) (y i) f))) l (𝓝 0) := by
    refine tendsto_of_dense (A := fun _ => 0) dense_cc
      (fun i => quad_lipschitz (norm_cut_le _ _) (norm_proj_le (hxy i) α 0))
      (fun _ _ => by simp only [sub_self, norm_zero]; positivity) ?_ f
    rintro f ⟨g, hg, hc, hfg⟩
    obtain ⟨R, hR0, hR⟩ := exists_radius hc
    simp only [inner_proj_self]
    rw [← Complex.ofReal_zero]
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    have h1 : Tendsto (fun i => min (y i) (-x i)) l atTop := tendsto_atTop.2 fun M => by
      filter_upwards [hy.eventually_ge_atTop M,
        (tendsto_neg_atBot_atTop.comp hx).eventually_ge_atTop M] with i h1 h2 using le_min h1 h2
    have h2 : Tendsto (fun i => Real.exp (|α| * R) * (√(min (y i) (-x i)))⁻¹ * ∫ t, ‖g t‖) l
        (𝓝 0) := by
      have := ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)).const_mul
        (Real.exp (|α| * R))).mul_const (∫ t, ‖g t‖)
      simpa only [mul_zero, zero_mul, Function.comp_def] using this
    have h3 := squeeze_zero' (.of_forall fun i => norm_nonneg _)
      (by filter_upwards [hx.eventually_lt_atBot 0, hy.eventually_gt_atTop 0] with i h4 h5
          using norm_co_zero_le (hxy i) α h4 h5 hfg hg hc hR) h2
    simpa using h3.pow 2
  have h := (Complex.continuous_re.tendsto _).comp key
  refine h.congr fun i => ?_
  rw [Function.comp_apply, inner_proj_self, Complex.ofReal_re, proj_apply, LinearIsometry.norm_map]

/-! ### The limit of the cosine sums -/

lemma norm_cos_le (L s : ℝ) (n : ℕ) : ‖(Real.cos (s * freq L n) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real]; exact Real.abs_cos_le_one _

/-- The limit of `∑ cos(s ξ_n) |c_n|²`, written with the operator that multiplies the coefficient of
number `n` by `cos(s ξ_n)`. -/
theorem tendsto_cos (α s : ℝ) (hxy : ∀ i, x i < y i) (hx : Tendsto x l atBot)
    (hy : Tendsto y l atTop) (f : LR) :
    Tendsto (fun i => inner ℂ (cut (x i) (y i) f)
      ((isSum_modeL α (hxy i)).diag (fun n => (Real.cos (s * freq (y i - x i) n) : ℂ))
        (cut (x i) (y i) f))) l (𝓝 (inner ℂ f (avg s f))) := by
  refine tendsto_of_dense (A := fun f => inner ℂ f (avg s f)) dense_cc
    (fun i => quad_lipschitz (norm_cut_le _ _) fun u => ?_)
    (quad_lipschitz (P := ContinuousLinearMap.id ℂ LR) (fun _ => le_rfl) (norm_avg_le s)) ?_ f
  · have h := (isSum_modeL (E := ℂ) α (hxy i)).norm_diag_le (norm_cos_le (y i - x i) s)
    simpa using ContinuousLinearMap.le_of_opNorm_le _ h u
  rintro f ⟨g, hg, hc, hfg⟩
  obtain ⟨R, hR0, hR⟩ := exists_radius hc
  have h0 := (protected_share α hxy hx hy f).const_mul (Real.cosh (α * s) - 1)
  rw [mul_zero] at h0
  have h1 := ((Complex.continuous_ofReal.tendsto _).comp h0).const_sub (inner ℂ f (avg s f))
  rw [Complex.ofReal_zero, sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hx.eventually_lt_atBot (-R - |s|), hy.eventually_gt_atTop (R + |s|)]
    with i h2 h3
  have hs : ∀ t, t ∉ Ioc (x i + |s|) (y i - |s|) → g t = 0 := fun t ht => hR t <| by
    by_contra! h4
    exact ht ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hV := isSum_modeL (E := ℂ) α (hxy i)
  have hs0 := abs_nonneg s
  have h4 : cut (x i) (y i) (avg s f) =
      hV.diag (fun n => (Real.cos (s * freq (y i - x i) n) : ℂ)) (cut (x i) (y i) f) +
        ((Real.cosh (α * s) - 1 : ℝ) : ℂ) • proj (modeL ℂ α (hxy i)) 0 (cut (x i) (y i) f) := by
    refine hV.ext_co fun n => ?_
    rw [co_avg (hxy i) α s n hfg hg hc hs, map_add, hV.co_diag ⟨1, norm_cos_le _ s⟩, map_smul,
      proj_apply, hV.co_apply, kap_eq, smul_eq_mul, smul_eq_mul]
    split_ifs with h
    · rw [h]; push_cast; ring
    · push_cast; ring
  have h5 : inner ℂ (cut (x i) (y i) f) (cut (x i) (y i) (avg s f)) = inner ℂ f (avg s f) := by
    refine inner_cut ?_ _
    filter_upwards [hfg] with t h6 h7
    rw [h6]
    exact hs t fun h8 => h7 ⟨by linarith [h8.1], by linarith [h8.2]⟩
  rw [← h5, h4, inner_add_right, inner_smul_right, inner_proj_self, Function.comp_apply,
    proj_apply, LinearIsometry.norm_map]
  push_cast
  ring

end RecencyTransport
