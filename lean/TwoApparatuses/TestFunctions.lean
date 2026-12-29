/-
"Two Apparatuses", Definition 6.3: the Mellin-Schwartz functions, that is the restrictions to
`(0,∞)` of Schwartz functions on `ℝ`, and an approximation theorem for them.

The paper proves its identities for these functions with the Mellin transform and a contour shift.
Here an identity is first proved for the exponentials `e^{-jt}`, `j = 1, 2, …`, and then carried
over by the theorem of this file: a property that holds for all finite sums `Σ c_j e^{-jt}` and
passes to pointwise limits with a common bound `C (1+t)^{-6}` for the derivatives of order at most
`4` holds for every Schwartz function. In the variable `u = e^{-t}` this is the approximation of a
smooth function, with its derivatives, by polynomials on `[0,1]` (Weierstrass), after a cutoff.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.ContinuousMap.Weierstrass

namespace TwoApparatuses

open Complex Set Filter Topology Polynomial SchwartzMap

/-- A Mellin-Schwartz function on `(0,∞)`: the restriction to `(0,∞)` of a Schwartz function on
`ℝ`. -/
def IsMellinSchwartz (f : ℝ → ℂ) : Prop := ∃ φ : 𝓢(ℝ, ℂ), ∀ t, 0 < t → f t = φ t

/-- The derivatives of `f` of order at most `4` are at most `C (1+t)^{-6}` for `t ≥ 0`. -/
structure DecayBound (C : ℝ) (f : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ 4 f
  bound : ∀ j ≤ 4, ∀ t, 0 ≤ t → ‖iteratedDeriv j f t‖ ≤ C / (1 + t) ^ 6

/-- Pointwise convergence on `[0,∞)` with a common bound for the derivatives. -/
structure DomLimit (C : ℝ) (F : ℕ → ℝ → ℂ) (f : ℝ → ℂ) : Prop where
  bound : ∀ n, DecayBound C (F n)
  limit : DecayBound C f
  tendsto : ∀ t, 0 ≤ t → Tendsto (fun n => F n t) atTop (𝓝 (f t))

lemma DecayBound.norm_le {C : ℝ} {f : ℝ → ℂ} (h : DecayBound C f) {t : ℝ} (ht : 0 ≤ t) :
    ‖f t‖ ≤ C / (1 + t) ^ 6 := by
  simpa using h.bound 0 (by norm_num) t ht

lemma DecayBound.nonneg {C : ℝ} {f : ℝ → ℂ} (h : DecayBound C f) : 0 ≤ C := by
  simpa using (norm_nonneg _).trans (h.norm_le le_rfl)

lemma DecayBound.mono {C C' : ℝ} {f : ℝ → ℂ} (h : DecayBound C f) (hC : C ≤ C') :
    DecayBound C' f :=
  ⟨h.smooth, fun j hj t ht => (h.bound j hj t ht).trans (by gcongr)⟩

/-! ### Polynomial approximation with derivatives -/

lemma exists_antideriv (q : ℂ[X]) : ∃ p : ℂ[X], derivative p = q ∧ p.eval 0 = 0 := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    obtain ⟨p, h1, h2⟩ := hq
    obtain ⟨p', h1', h2'⟩ := hr
    exact ⟨p + p', by rw [derivative_add, h1, h1'], by rw [eval_add, h2, h2', add_zero]⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / (n + 1)), ?_, by simp⟩
    rw [derivative_monomial]
    have : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [div_mul_cancel₀ _ this]

lemma contDiff_eval_ofReal (p : ℂ[X]) (m : ℕ∞) : ContDiff ℝ m fun u : ℝ => p.eval (u : ℂ) := by
  have h : ContDiff ℝ m fun z : ℂ => p.eval z := by
    have h1 : ContDiff ℂ m fun z : ℂ => p.eval z :=
      (p.differentiable : Differentiable ℂ fun z : ℂ => p.eval z).contDiff
    exact h1.restrict_scalars ℝ
  exact h.comp ofRealCLM.contDiff

lemma hasDerivAt_eval_ofReal (p : ℂ[X]) (u : ℝ) :
    HasDerivAt (fun u : ℝ => p.eval (u : ℂ)) ((derivative p).eval (u : ℂ)) u :=
  (p.hasDerivAt (u : ℂ)).comp_ofReal

/-- A function in `C^m` whose derivatives of order at most `m` vanish at `0` can be approximated on
`[0,1]`, together with these derivatives, by polynomials that vanish at `0`. -/
lemma poly_approx (m : ℕ) : ∀ g : ℝ → ℂ, ContDiff ℝ m g → (∀ j ≤ m, iteratedDeriv j g 0 = 0) →
    ∀ ε > 0, ∃ p : ℂ[X], p.eval 0 = 0 ∧ ∀ j ≤ m, ∀ u ∈ Icc (0 : ℝ) 1,
      ‖iteratedDeriv j (fun u : ℝ => g u - p.eval (u : ℂ)) u‖ ≤ ε := by
  induction m with
  | zero =>
    intro g hg h0 ε hε
    have hc : Continuous g := hg.continuous
    obtain ⟨a, ha⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun u => (g u).re)
      (by fun_prop) (ε / 4) (by positivity)
    obtain ⟨b, hb⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun u => (g u).im)
      (by fun_prop) (ε / 4) (by positivity)
    set p : ℂ[X] := a.map ofRealHom + C I * b.map ofRealHom with hp
    have hev : ∀ u : ℝ, p.eval (u : ℂ) = ((a.eval u : ℝ) : ℂ) + I * ((b.eval u : ℝ) : ℂ) := by
      intro u
      have h1 : ∀ c : ℝ[X], (c.map ofRealHom).eval (u : ℂ) = ((c.eval u : ℝ) : ℂ) :=
        fun c => by
        rw [← ofRealHom_eq_coe u, eval_map, eval₂_at_apply]; rfl
      rw [hp, eval_add, eval_mul, eval_C, h1, h1]
    have h2 : ∀ u ∈ Icc (0 : ℝ) 1, ‖g u - p.eval (u : ℂ)‖ ≤ ε / 2 := by
      intro u hu
      have h3 : g u - p.eval (u : ℂ) =
          (((g u).re - a.eval u : ℝ) : ℂ) + I * (((g u).im - b.eval u : ℝ) : ℂ) := by
        rw [hev]
        conv_lhs => rw [← re_add_im (g u)]
        push_cast
        ring
      rw [h3]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_sub_comm, abs_sub_comm (g u).im]
      linarith [ha u hu, hb u hu]
    have h4 : ‖p.eval 0‖ ≤ ε / 2 := by
      have h5 := h2 0 (by simp)
      have h6 : g 0 = 0 := by simpa using h0 0 le_rfl
      simpa [h6] using h5
    refine ⟨p - C (p.eval 0), by simp, fun j hj u hu => ?_⟩
    obtain rfl : j = 0 := by omega
    rw [iteratedDeriv_zero, eval_sub, eval_C]
    calc ‖g u - (p.eval (u : ℂ) - p.eval 0)‖ = ‖(g u - p.eval (u : ℂ)) + p.eval 0‖ := by
          congr 1; ring
      _ ≤ ‖g u - p.eval (u : ℂ)‖ + ‖p.eval 0‖ := norm_add_le _ _
      _ ≤ ε := by linarith [h2 u hu]
  | succ m ih =>
    intro g hg h0 ε hε
    have hg' : ContDiff ℝ m (deriv g) := by
      have h1 : ContDiff ℝ ((m : WithTop ℕ∞) + 1) g := by exact_mod_cast hg
      exact (contDiff_succ_iff_deriv.1 h1).2.2
    have hd : Differentiable ℝ g := hg.differentiable (by simp)
    obtain ⟨q, -, hq⟩ := ih (deriv g) hg' (fun j hj => by
      rw [← iteratedDeriv_succ']; exact h0 _ (by omega)) ε hε
    obtain ⟨p, hp1, hp2⟩ := exists_antideriv q
    have hder : ∀ u : ℝ, HasDerivAt (fun u : ℝ => g u - p.eval (u : ℂ))
        (deriv g u - q.eval (u : ℂ)) u := fun u =>
      (hd u).hasDerivAt.sub (hp1 ▸ hasDerivAt_eval_ofReal p u)
    refine ⟨p, hp2, fun j hj u hu => ?_⟩
    obtain _ | j := j
    · rw [iteratedDeriv_zero]
      have h1 := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := fun u : ℝ => g u - p.eval (u : ℂ)) (a := 0) (b := 1) (C := ε)
        (fun x _ => (hder x).hasDerivWithinAt)
        (fun x hx => by simpa using hq 0 (by omega) x (Ico_subset_Icc_self hx)) u hu
      have h2 : g 0 = 0 := by simpa using h0 0 (by omega)
      simp only [h2, ofReal_zero, hp2, sub_zero] at h1
      exact h1.trans (by nlinarith [hu.2])
    · rw [iteratedDeriv_succ', funext fun u => (hder u).deriv]
      exact hq j (by omega) u hu

/-! ### The substitution `u = e^{-t}` -/

/-- Bounds for the derivatives of `t ↦ h(e^{-t})`. -/
lemma jet_exp {h : ℝ → ℂ} (hh : ContDiff ℝ 4 h) (h0 : h 0 = 0) {ε : ℝ}
    (hε : ∀ j ≤ 4, ∀ u ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv j h u‖ ≤ ε) :
    ∀ j ≤ 4, ∀ t, 0 ≤ t →
      ‖iteratedDeriv j (fun t => h (Real.exp (-t))) t‖ ≤ 15 * ε * Real.exp (-t) := by
  set e : ℝ → ℝ := fun t => Real.exp (-t) with he
  set H : ℕ → ℝ → ℂ := fun j => iteratedDeriv j h with hH
  have hHd : ∀ j < 4, ∀ u, HasDerivAt (H j) (H (j + 1) u) u := by
    intro j hj u
    have h1 : Differentiable ℝ (iteratedDeriv j h) :=
      hh.differentiable_iteratedDeriv j (by exact_mod_cast hj)
    have h2 := (h1 u).hasDerivAt
    rwa [← iteratedDeriv_succ] at h2
  have hed : ∀ t, HasDerivAt e (-e t) t := fun t => by
    simpa [he] using (hasDerivAt_neg t).exp
  have hec : ∀ t, HasDerivAt (fun t => (e t : ℂ)) (-(e t : ℂ)) t := fun t => by
    simpa using (hed t).ofReal_comp
  set K : ℕ → ℝ → ℂ := fun j t => (e t : ℂ) ^ j * H j (e t) with hK
  have hKd : ∀ j < 4, ∀ t, HasDerivAt (K j) (-(j * K j t + K (j + 1) t)) t := by
    intro j hj t
    have h1 := ((hec t).pow j).mul ((hHd j hj (e t)).scomp t (hed t))
    refine h1.congr_deriv ?_
    simp only [hK, real_smul, Pi.pow_apply, Function.comp_apply]
    obtain _ | j := j
    · simp
    · rw [Nat.add_sub_cancel]
      push_cast
      ring
  have f0 : (fun t => h (Real.exp (-t))) = K 0 := by
    funext t; simp [hK, hH, he]
  have f1 : iteratedDeriv 1 (K 0) = fun t => -K 1 t := by
    rw [iteratedDeriv_one]
    funext t
    rw [(hKd 0 (by norm_num) t).deriv]
    simp
  have f2 : iteratedDeriv 2 (K 0) = fun t => K 1 t + K 2 t := by
    rw [iteratedDeriv_succ, f1]
    funext t
    rw [(hKd 1 (by norm_num) t).fun_neg.deriv]
    push_cast; ring
  have f3 : iteratedDeriv 3 (K 0) = fun t => -(K 1 t + 3 * K 2 t + K 3 t) := by
    rw [iteratedDeriv_succ, f2]
    funext t
    rw [((hKd 1 (by norm_num) t).fun_add (hKd 2 (by norm_num) t)).deriv]
    push_cast; ring
  have f4 : iteratedDeriv 4 (K 0) = fun t => K 1 t + 7 * K 2 t + 6 * K 3 t + K 4 t := by
    rw [iteratedDeriv_succ, f3]
    funext t
    rw [(((hKd 1 (by norm_num) t).fun_add ((hKd 2 (by norm_num) t).const_mul 3)).fun_add
      (hKd 3 (by norm_num) t)).fun_neg.deriv]
    push_cast; ring
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0 (by norm_num) 0 (by simp))
  have hb : ∀ t, 0 ≤ t → ∀ j, 1 ≤ j → j ≤ 4 → ‖K j t‖ ≤ ε * e t := by
    intro t ht j hj hj4
    have h1 : 0 < e t := Real.exp_pos _
    have h2 : e t ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    simp only [hK, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos h1]
    calc e t ^ j * ‖H j (e t)‖ ≤ e t ^ 1 * ε := by
          refine mul_le_mul (pow_le_pow_of_le_one h1.le h2 hj) (hε j hj4 _ ⟨h1.le, h2⟩)
            (norm_nonneg _) (by positivity)
      _ = ε * e t := by ring
  have hb0 : ∀ t, 0 ≤ t → ‖K 0 t‖ ≤ ε * e t := by
    intro t ht
    have h1 : 0 < e t := Real.exp_pos _
    have h2 : e t ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 := norm_image_sub_le_of_norm_deriv_le_segment' (f := H 0) (a := 0) (b := 1) (C := ε)
      (fun x _ => (hHd 0 (by norm_num) x).hasDerivWithinAt)
      (fun x hx => hε 1 (by norm_num) x (Ico_subset_Icc_self hx)) (e t) ⟨h1.le, h2⟩
    simpa [hK, hH, h0] using h3
  rw [f0]
  intro j hj t ht
  have hE : 0 ≤ ε * e t := mul_nonneg hε0 (Real.exp_pos _).le
  have b0 := hb0 t ht
  have b1 := hb t ht 1 le_rfl (by norm_num)
  have b2 := hb t ht 2 (by norm_num) (by norm_num)
  have b3 := hb t ht 3 (by norm_num) (by norm_num)
  have b4 := hb t ht 4 (by norm_num) le_rfl
  have hgoal : 15 * ε * Real.exp (-t) = 15 * (ε * e t) := by simp only [he]; ring
  rw [hgoal]
  interval_cases j
  · rw [iteratedDeriv_zero]; linarith
  · rw [f1]; simp only [norm_neg]; linarith
  · rw [f2]; exact (norm_add_le _ _).trans (by linarith)
  · rw [f3]
    simp only [norm_neg]
    refine (norm_add₃_le ..).trans ?_
    have e1 : ‖3 * K 2 t‖ = 3 * ‖K 2 t‖ := by rw [norm_mul]; norm_num
    rw [e1]
    linarith
  · rw [f4]
    refine (norm_add₄_le ..).trans ?_
    have e1 : ‖7 * K 2 t‖ = 7 * ‖K 2 t‖ := by rw [norm_mul]; norm_num
    have e2 : ‖6 * K 3 t‖ = 6 * ‖K 3 t‖ := by rw [norm_mul]; norm_num
    rw [e1, e2]
    linarith

lemma exp_neg_le {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 720 * Real.exp 1 / (1 + t) ^ 6 := by
  have h1 := Real.pow_div_factorial_le_exp (x := 1 + t) (by linarith) 6
  have h2 : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [h2, Real.exp_add, div_le_iff₀ (by norm_num)] at h1
  rw [le_div_iff₀ (by positivity), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos t)]
  linarith

/-- A smooth function that vanishes for large `t` is a dominated limit of polynomials in
`e^{-t}` without constant term. -/
lemma approx_of_compact {f : ℝ → ℂ} {B R : ℝ} (hf : DecayBound B f) (hR : ∀ t, R ≤ t → f t = 0) :
    ∃ (p : ℕ → ℂ[X]) (B' : ℝ), (∀ n, (p n).eval 0 = 0) ∧
      DomLimit B' (fun n t => (p n).eval ((Real.exp (-t) : ℝ) : ℂ)) f := by
  set g : ℝ → ℂ := fun u => if 0 < u then f (-Real.log u) else 0 with hg
  have hzero : ∀ u < Real.exp (-R), g u = 0 := by
    intro u hu
    simp only [hg]
    split_ifs with h
    · refine hR _ ?_
      have := (Real.log_lt_iff_lt_exp h).2 hu
      linarith
    · rfl
  have hgs : ContDiff ℝ 4 g := by
    refine contDiff_iff_contDiffAt.2 fun u => ?_
    rcases le_or_gt u 0 with hu | hu
    · have h1 : g =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (hu.trans_lt (Real.exp_pos (-R)))] with v hv using hzero v hv
      exact contDiffAt_const.congr_of_eventuallyEq h1
    · have h1 : g =ᶠ[𝓝 u] fun v => f (-Real.log v) := by
        filter_upwards [Ioi_mem_nhds hu] with v hv
        simp only [hg]
        exact ite_eq_left hv
      refine ContDiffAt.congr_of_eventuallyEq ?_ h1
      exact hf.smooth.contDiffAt.comp u (Real.contDiffAt_log.2 hu.ne').neg
  have hg0 : ∀ j ≤ 4, iteratedDeriv j g 0 = 0 := by
    intro j _
    have h1 : g =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (Real.exp_pos (-R))] with v hv using hzero v hv
    rw [h1.iteratedDeriv_eq]
    simp
  have hgexp : ∀ t, g (Real.exp (-t)) = f t := fun t => by simp [hg, Real.exp_pos]
  choose p hp1 hp2 using fun n : ℕ => poly_approx 4 g hgs hg0 (1 / ((n : ℝ) + 1)) (by positivity)
  set A : ℝ := 720 * Real.exp 1 with hA
  have hA0 : 0 < A := by positivity
  have hB := hf.nonneg
  have hpd : ∀ n, ∀ t, (p n).eval ((Real.exp (-t) : ℝ) : ℂ) =
      f t - (g (Real.exp (-t)) - (p n).eval ((Real.exp (-t) : ℝ) : ℂ)) := fun n t => by
    rw [hgexp]; ring
  have hdiff : ∀ n, ∀ j ≤ 4, ∀ t, 0 ≤ t → ‖iteratedDeriv j (fun t => g (Real.exp (-t)) -
      (p n).eval ((Real.exp (-t) : ℝ) : ℂ)) t‖ ≤ 15 * (1 / ((n : ℝ) + 1)) * Real.exp (-t) := by
    intro n
    refine jet_exp (h := fun u => g u - (p n).eval (u : ℂ))
      (hgs.sub (contDiff_eval_ofReal _ 4)) ?_ (hp2 n)
    have : g 0 = 0 := hzero 0 (Real.exp_pos _)
    simp [this, hp1]
  have hsm : ∀ n, ContDiff ℝ 4 fun t => g (Real.exp (-t)) -
      (p n).eval ((Real.exp (-t) : ℝ) : ℂ) := fun n =>
    (hgs.sub (contDiff_eval_ofReal (p n) 4)).comp (Real.contDiff_exp.comp contDiff_neg)
  refine ⟨p, B + 15 * A, hp1, ⟨fun n => ⟨?_, fun j hj t ht => ?_⟩, hf.mono (by linarith),
    fun t ht => ?_⟩⟩
  · rw [funext (hpd n)]
    exact hf.smooth.sub (hsm n)
  · have hj' : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj
    rw [funext (hpd n), iteratedDeriv_fun_sub (hf.smooth.contDiffAt.of_le hj')
      ((hsm n).contDiffAt.of_le hj')]
    refine (norm_sub_le _ _).trans ?_
    rw [add_div]
    refine add_le_add (hf.bound j hj t ht) ((hdiff n j hj t ht).trans ?_)
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    calc 15 * (1 / ((n : ℝ) + 1)) * Real.exp (-t) ≤ 15 * 1 * (A / (1 + t) ^ 6) := by
          gcongr
          exact exp_neg_le ht
      _ = _ := by ring
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun n : ℕ => 15 * (1 / ((n : ℝ) + 1)) * Real.exp (-t)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 15 |>.mul_const
        (Real.exp (-t))
      simpa using this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
    have h2 := hdiff n 0 (by norm_num) t ht
    rw [iteratedDeriv_zero, hgexp, norm_sub_rev] at h2
    exact h2

/-! ### The cutoff -/

lemma exists_decayBound (φ : 𝓢(ℝ, ℂ)) : ∃ C, ∀ j ≤ 4, ∀ t, 0 ≤ t →
    ‖iteratedDeriv j φ t‖ ≤ C / (1 + t) ^ 6 := by
  refine ⟨2 ^ 6 * (Finset.Iic ((6, 4) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) φ, fun j hj t ht => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (6, 4)) (k := 6) (n := j)
    le_rfl hj φ t
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, abs_of_nonneg ht] at h
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h

/-- A Schwartz function is a dominated limit of smooth functions that vanish for large `t`. -/
lemma cutoff (φ : 𝓢(ℝ, ℂ)) : ∃ (F : ℕ → ℝ → ℂ) (C : ℝ), DomLimit C F φ ∧
    ∀ n, ∃ R, ∀ t, R ≤ t → F n t = 0 := by
  obtain ⟨B, hB⟩ := exists_decayBound φ
  have hB0 : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 0 (by norm_num) 0 le_rfl)
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ 4 (χ : ℝ → ℝ) := χ.contDiff
  -- a common bound for the derivatives of the bump function
  obtain ⟨D, hD⟩ : ∃ D, ∀ i ≤ 4, ∀ x, ‖iteratedDeriv i (χ : ℝ → ℝ) x‖ ≤ D := by
    have h1 : ∀ i ≤ 4, ∃ D, ∀ x, ‖iteratedDeriv i (χ : ℝ → ℝ) x‖ ≤ D := by
      intro i hi
      have h2 : HasCompactSupport (iteratedDeriv i (χ : ℝ → ℝ)) := by
        rw [iteratedDeriv_eq_iterate]
        exact Nat.rec χ.hasCompactSupport (fun k hk => by
          rw [Function.iterate_succ_apply']; exact hk.deriv) i
      exact h2.exists_bound_of_continuous
        (hχ.continuous_iteratedDeriv i (by exact_mod_cast hi))
    choose! D hD using h1
    refine ⟨∑ i ∈ Finset.range 5, |D i|, fun i hi x => (hD i hi x).trans ?_⟩
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |D i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 (by norm_num) 0)
  set c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hc
  have hc0 : ∀ n, 0 ≤ c n := fun n => by positivity
  have hc1 : ∀ n, c n ≤ 1 := fun n => by
    simp only [hc]
    rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  have hcs : ∀ n, ContDiff ℝ 4 fun t => ((χ (c n * t) : ℝ) : ℂ) := fun n =>
    ofRealCLM.contDiff.comp (hχ.comp (contDiff_const.mul contDiff_id))
  have hcd : ∀ n, ∀ i ≤ 4, ∀ t, ‖iteratedDeriv i (fun t => ((χ (c n * t) : ℝ) : ℂ)) t‖ ≤ D := by
    intro n i hi t
    have h1 : iteratedDeriv i (fun t => ((χ (c n * t) : ℝ) : ℂ)) t =
        ((iteratedDeriv i (fun t => χ (c n * t)) t : ℝ) : ℂ) := by
      have h2 := ofRealCLM.iteratedFDeriv_comp_left (𝕜 := ℝ) (f := fun t => χ (c n * t)) (x := t)
        (n := 4) (i := i) (hχ.comp (contDiff_const.mul contDiff_id)).contDiffAt
        (by exact_mod_cast hi)
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
      exact congrArg (fun L => L fun _ => (1 : ℝ)) h2
    rw [h1, norm_real, iteratedDeriv_comp_const_mul (hχ.of_le (by exact_mod_cast hi)), norm_mul,
      norm_pow, Real.norm_eq_abs, abs_of_nonneg (hc0 n)]
    calc c n ^ i * ‖iteratedDeriv i (χ : ℝ → ℝ) (c n * t)‖ ≤ 1 * D := by
          gcongr
          · exact pow_le_one₀ (hc0 n) (hc1 n)
          · exact hD i hi _
      _ = D := one_mul D
  have hφ : ContDiff ℝ 4 φ := φ.smooth 4
  refine ⟨fun n t => ((χ (c n * t) : ℝ) : ℂ) * φ t, 16 * D * B + B, ⟨fun n => ⟨?_, ?_⟩,
    ⟨hφ, fun j hj t ht => (hB j hj t ht).trans ?_⟩, fun t _ => ?_⟩, fun n => ⟨2 / c n, ?_⟩⟩
  · exact (hcs n).mul hφ
  · intro j hj t ht
    have hj' : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj
    have h1 := iteratedDeriv_mul (n := j) (x := t) ((hcs n).contDiffAt.of_le hj')
      (hφ.contDiffAt.of_le hj')
    have h2 : iteratedDeriv j (fun t => ((χ (c n * t) : ℝ) : ℂ) * φ t) t = _ := h1
    rw [h2]
    refine (norm_sum_le _ _).trans ?_
    have h3 : ∀ i ∈ Finset.range (j + 1), ‖(j.choose i : ℂ) *
        iteratedDeriv i (fun t => ((χ (c n * t) : ℝ) : ℂ)) t * iteratedDeriv (j - i) φ t‖ ≤
        j.choose i * (D * (B / (1 + t) ^ 6)) := by
      intro i hi
      have hi := Finset.mem_range.1 hi
      rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
      gcongr
      · exact hcd n i (by omega) t
      · exact hB _ (by omega) t ht
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.sum_mul]
    have h4 : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) ≤ 16 := by
      have h5 : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j := by
        exact_mod_cast Nat.sum_range_choose j
      rw [h5]
      calc (2 : ℝ) ^ j ≤ 2 ^ 4 := pow_le_pow_right₀ one_le_two hj
        _ = 16 := by norm_num
    have h6 : 0 ≤ B / (1 + t) ^ 6 := by positivity
    calc _ ≤ 16 * (D * (B / (1 + t) ^ 6)) := by gcongr
      _ = 16 * D * B / (1 + t) ^ 6 := by ring
      _ ≤ _ := by gcongr; linarith
  · gcongr
    nlinarith [mul_nonneg hD0 hB0]
  · have h1 : Tendsto (fun n => c n * t) atTop (𝓝 0) := by
      simpa [hc] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const t
    have h2 : ∀ᶠ n in atTop, ((χ (c n * t) : ℝ) : ℂ) * φ t = φ t := by
      filter_upwards [h1.eventually χ.eventuallyEq_one] with n hn
      rw [hn]; simp
    exact tendsto_const_nhds.congr' (h2.mono fun _ h => h.symm)
  · intro t ht
    have hcn : 0 < c n := by simp only [hc]; positivity
    have h1 : 2 ≤ c n * t := by
      rw [div_le_iff₀ hcn] at ht; linarith
    have h2 : χ (c n * t) = 0 := χ.zero_of_le_dist (by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact h1.trans (le_abs_self _))
    simp [h2]

/-- **The approximation theorem.** A property of functions that holds for all finite sums
`Σ c_j e^{-jt}` with `j ≥ 1` and passes to dominated limits holds for every Schwartz function. -/
theorem schwartz_induction {P : (ℝ → ℂ) → Prop}
    (hexp : ∀ (s : Finset ℕ) (c : ℕ → ℂ), (∀ j ∈ s, 0 < j) →
      P fun t => ∑ j ∈ s, c j * exp (-(j : ℂ) * t))
    (hlim : ∀ (F : ℕ → ℝ → ℂ) (f : ℝ → ℂ) (C : ℝ), DomLimit C F f → (∀ n, P (F n)) → P f)
    (φ : 𝓢(ℝ, ℂ)) : P φ := by
  obtain ⟨F, C, h1, h2⟩ := cutoff φ
  refine hlim F φ C h1 fun n => ?_
  obtain ⟨R, hR⟩ := h2 n
  obtain ⟨p, B', h3, h4⟩ := approx_of_compact (h1.bound n) hR
  refine hlim _ _ B' h4 fun m => ?_
  have h5 : (fun t : ℝ => (p m).eval ((Real.exp (-t) : ℝ) : ℂ)) =
      fun t : ℝ => ∑ j ∈ (p m).support, (p m).coeff j * exp (-(j : ℂ) * t) := by
    funext t
    rw [eval_eq_sum, Polynomial.sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ofReal_exp, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [h5]
  refine hexp _ _ fun j hj => Nat.pos_of_ne_zero fun h0 => ?_
  rw [mem_support_iff, h0, coeff_zero_eq_eval_zero, h3 m] at hj
  exact hj rfl

end TwoApparatuses
