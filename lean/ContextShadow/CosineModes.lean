/-
"Every Context Casts a Shadow", Appendix C.2: the Neumann cosines `χ_n(t) = cos(nπ(t-a)/L)` and
their Rayleigh quotients for the operator `T_PT` with the kernel `K(t-s)`, `K(u) =
(2cosh(u/2))^{-k}`.

The square `[0,L]²` is folded onto `u = t - s`: for an even `K` the double integral of
`K(t-s) f(t) f(s)` is `2 ∫_0^L K(u) ∫_u^L f(t) f(t-u) dt du`. For a cosine the inner integral is
elementary.
-/
import EichlerKernel.Symbol
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace ContextShadow

open MeasureTheory Set Function EichlerKernel intervalIntegral

variable {k L : ℝ}

/-! ### Folding the square -/

/-- The order of integration on the triangle `0 ≤ u ≤ t ≤ L`. -/
lemma triangle_swap (hL : 0 ≤ L) {F : ℝ → ℝ → ℝ} (hF : Continuous (uncurry F)) :
    ∫ t in 0..L, ∫ u in 0..t, F t u = ∫ u in 0..L, ∫ t in u..L, F t u := by
  set G : ℝ → ℝ → ℝ := fun t u => if u ≤ t then F t u else 0 with hG
  have hG1 : ∀ {t u}, u ≤ t → G t u = F t u := fun h => ite_eq_left h
  have hG0 : ∀ {t u}, ¬ u ≤ t → G t u = 0 := fun h => ite_eq_right h
  have hm : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} := measurableSet_le measurable_snd measurable_fst
  have h1 : ∀ t ∈ Ioc 0 L, ∫ u in 0..t, F t u = ∫ u in Ioc 0 L, G t u := by
    intro t ht
    rw [integral_of_le ht.1.le, ← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1
    funext u
    simp only [indicator_apply, mem_Ioc]
    by_cases h : u ≤ t
    · simp only [hG1 h, h, h.trans ht.2]
    · simp only [hG0 h, h, and_false, ite_false, ite_self]
  have h2 : ∀ u ∈ Ioc 0 L, ∫ t in u..L, F t u = ∫ t in Ioc 0 L, G t u := by
    intro u hu
    rw [integral_of_le hu.2, ← integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Icc,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1
    funext t
    simp only [indicator_apply, mem_Ioc, mem_Icc]
    by_cases h : u ≤ t
    · simp only [hG1 h, h, hu.1.trans_le h]
    · simp only [hG0 h, h, false_and, ite_false, ite_self]
  rw [integral_of_le hL, integral_of_le hL, setIntegral_congr_fun measurableSet_Ioc h1,
    setIntegral_congr_fun measurableSet_Ioc h2]
  refine integral_integral_swap ?_
  have h3 : IntegrableOn (uncurry F) (Icc 0 L ×ˢ Icc 0 L) (volume.prod volume) :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h4 : uncurry G = {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (uncurry F) := by
    funext q
    simp [uncurry, hG, indicator_apply]
  rw [Measure.prod_restrict, h4]
  exact ((h3.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).indicator hm)

/-- The square folded onto `u = t - s`, for an even kernel. -/
theorem fold_square (hL : 0 ≤ L) {K f : ℝ → ℝ} (hK : Continuous K) (hKe : ∀ u, K (-u) = K u)
    (hf : Continuous f) : ∫ t in 0..L, ∫ s in 0..L, K (t - s) * f t * f s =
      2 * ∫ u in 0..L, K u * ∫ t in u..L, f t * f (t - u) := by
  set G : ℝ → ℝ → ℝ := fun t s => K (t - s) * f t * f s with hG
  have hGc : Continuous (uncurry G) := by
    simp only [hG]; fun_prop
  have hGs : ∀ t s, G t s = G s t := fun t s => by
    simp only [hG]; rw [← hKe (t - s), neg_sub]; ring
  have hct : ∀ t, Continuous (G t) := fun t => by simp only [hG]; fun_prop
  have c1 : Continuous fun t => ∫ s in 0..t, G t s :=
    continuous_parametric_intervalIntegral_of_continuous hGc continuous_id
  have c0 : Continuous fun t => ∫ s in 0..L, G t s :=
    continuous_parametric_intervalIntegral_of_continuous hGc continuous_const
  have h1 : ∀ t, ∫ s in 0..L, G t s = (∫ s in 0..t, G t s) + ∫ s in t..L, G t s := fun t =>
    (integral_add_adjacent_intervals ((hct t).intervalIntegrable _ _)
      ((hct t).intervalIntegrable _ _)).symm
  have c2 : Continuous fun t => ∫ s in t..L, G t s := by
    have : (fun t => ∫ s in t..L, G t s) =
        fun t => (∫ s in 0..L, G t s) - ∫ s in 0..t, G t s := by
      funext t; rw [h1]; ring
    rw [this]; exact c0.sub c1
  have h2 : ∫ t in 0..L, ∫ s in t..L, G t s = ∫ t in 0..L, ∫ s in 0..t, G t s := by
    rw [← triangle_swap hL (F := fun s t => G t s) (by
      simp only [hG]; fun_prop)]
    exact integral_congr fun s _ => integral_congr fun t _ => hGs t s
  have h3 : ∀ t, ∫ s in 0..t, G t s = ∫ u in 0..t, K u * f t * f (t - u) := by
    intro t
    have := integral_comp_sub_left (a := 0) (b := t) (fun s => G t s) t
    rw [sub_self, sub_zero] at this
    rw [← this]
    refine integral_congr fun u _ => ?_
    simp only [hG, sub_sub_cancel]
  calc ∫ t in 0..L, ∫ s in 0..L, G t s
      = (∫ t in 0..L, ∫ s in 0..t, G t s) + ∫ t in 0..L, ∫ s in t..L, G t s := by
        rw [integral_congr fun t _ => h1 t]
        exact integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)
    _ = 2 * ∫ t in 0..L, ∫ s in 0..t, G t s := by rw [h2]; ring
    _ = 2 * ∫ t in 0..L, ∫ u in 0..t, K u * f t * f (t - u) := by
        rw [integral_congr fun t _ => h3 t]
    _ = _ := by
        rw [triangle_swap hL (F := fun t u => K u * f t * f (t - u))
          (by fun_prop)]
        congr 1
        refine integral_congr fun u _ => ?_
        rw [← intervalIntegral.integral_const_mul]
        exact integral_congr fun t _ => by ring

/-! ### The Rayleigh quotients -/

/-- The Rayleigh quotient `⟨T_PT χ_n, χ_n⟩ / ‖χ_n‖²` of the cosine `χ_n(t) = cos(nπ(t-a)/L)` on
`[a, a+L]`. -/
noncomputable def rayleighCos (k a L : ℝ) (n : ℕ) : ℝ :=
  (∫ t in a..a + L, ∫ s in a..a + L, (2 * Real.cosh ((t - s) / 2)) ^ (-k) *
    Real.cos (n * Real.pi * (t - a) / L) * Real.cos (n * Real.pi * (s - a) / L)) /
    ∫ t in a..a + L, Real.cos (n * Real.pi * (t - a) / L) ^ 2

/-- The quotient does not depend on the position of the interval. -/
lemma rayleighCos_eq (k a L : ℝ) (n : ℕ) : rayleighCos k a L n =
    (∫ t in 0..L, ∫ s in 0..L, ptFun k (t - s) * Real.cos (n * Real.pi * t / L) *
      Real.cos (n * Real.pi * s / L)) / ∫ t in 0..L, Real.cos (n * Real.pi * t / L) ^ 2 := by
  have h1 : ∀ g : ℝ → ℝ, ∫ t in a..a + L, g (t - a) = ∫ t in 0..L, g t := fun g => by
    rw [integral_comp_sub_right]; simp
  have h2 : ∀ t, ∫ s in a..a + L, (2 * Real.cosh ((t - s) / 2)) ^ (-k) *
      Real.cos (n * Real.pi * (t - a) / L) * Real.cos (n * Real.pi * (s - a) / L) =
      ∫ s in 0..L, ptFun k (t - a - s) * Real.cos (n * Real.pi * (t - a) / L) *
        Real.cos (n * Real.pi * s / L) := fun t => by
    rw [← h1]
    refine integral_congr fun s _ => ?_
    simp only [ptFun]
    rw [sub_sub_sub_cancel_right]
  rw [rayleighCos]
  simp only [h2]
  rw [h1 fun t => ∫ s in 0..L, ptFun k (t - s) * Real.cos (n * Real.pi * t / L) *
    Real.cos (n * Real.pi * s / L), h1 fun t => Real.cos (n * Real.pi * t / L) ^ 2]

lemma integral_cos_mul {c d x y : ℝ} (hc : c ≠ 0) :
    ∫ t in x..y, Real.cos (c * t - d) = (Real.sin (c * y - d) - Real.sin (c * x - d)) / c := by
  rw [integral_comp_mul_sub (fun u => Real.cos u) hc, integral_cos, smul_eq_mul, inv_mul_eq_div]

/-- The inner integral for a cosine. -/
lemma integral_cos_cos (hL : 0 < L) {n : ℕ} (hn : n ≠ 0) (u : ℝ) :
    ∫ t in u..L, Real.cos (n * Real.pi * t / L) * Real.cos (n * Real.pi * (t - u) / L) =
      ((L - u) * Real.cos (n * Real.pi * u / L) -
        L / (n * Real.pi) * Real.sin (n * Real.pi * u / L)) / 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hπ := Real.pi_pos.ne'
  have hc : 2 * (n * Real.pi / L) ≠ 0 := by positivity
  have h1 : ∀ t, Real.cos (n * Real.pi * t / L) * Real.cos (n * Real.pi * (t - u) / L) =
      1 / 2 * Real.cos (n * Real.pi * u / L) +
        1 / 2 * Real.cos (2 * (n * Real.pi / L) * t - n * Real.pi * u / L) := fun t => by
    have := Real.two_mul_cos_mul_cos (n * Real.pi * t / L) (n * Real.pi * (t - u) / L)
    rw [show n * Real.pi * t / L - n * Real.pi * (t - u) / L = n * Real.pi * u / L by ring,
      show n * Real.pi * t / L + n * Real.pi * (t - u) / L =
        2 * (n * Real.pi / L) * t - n * Real.pi * u / L by ring] at this
    linarith
  rw [integral_congr fun t _ => h1 t, intervalIntegral.integral_add (by simp)
    ((by fun_prop : Continuous fun t => 1 / 2 * Real.cos (2 * (n * Real.pi / L) * t -
      n * Real.pi * u / L)).intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_cos_mul hc]
  have h2 : Real.sin (2 * (n * Real.pi / L) * L - n * Real.pi * u / L) =
      -Real.sin (n * Real.pi * u / L) := by
    rw [show 2 * (n * Real.pi / L) * L = n * (2 * Real.pi) by field_simp,
      Real.sin_nat_mul_two_pi_sub]
  have h3 : 2 * (n * Real.pi / L) * u - n * Real.pi * u / L = n * Real.pi * u / L := by ring
  rw [h2, h3, smul_eq_mul]
  field_simp
  ring

/-- **Appendix C.2, the Rayleigh quotient of the constant**: `(2/L) ∫_0^L K(u) (L-u) du`. -/
theorem rayleighCos_zero (k a : ℝ) (hL : 0 < L) : rayleighCos k a L 0 =
    2 / L * ∫ u in 0..L, (2 * Real.cosh (u / 2)) ^ (-k) * (L - u) := by
  rw [rayleighCos_eq, fold_square hL.le (continuous_ptFun k) (ptFun_neg k) (by fun_prop)]
  simp [ptFun]
  ring

/-- **Appendix C.2, the Rayleigh quotients**: for `n ≥ 1`
`σ̄(χ_n) = (2/L) ∫_0^L K(u) [(L-u) cos(nπu/L) - (L/(nπ)) sin(nπu/L)] du`. -/
theorem rayleighCos_formula (k a : ℝ) (hL : 0 < L) {n : ℕ} (hn : n ≠ 0) : rayleighCos k a L n =
    2 / L * ∫ u in 0..L, (2 * Real.cosh (u / 2)) ^ (-k) *
      ((L - u) * Real.cos (n * Real.pi * u / L) -
        L / (n * Real.pi) * Real.sin (n * Real.pi * u / L)) := by
  have h1 : ∫ t in 0..L, Real.cos (n * Real.pi * t / L) ^ 2 = L / 2 := by
    have := integral_cos_cos hL hn 0
    simp only [sub_zero, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, mul_one] at this
    rw [← this]
    exact integral_congr fun t _ => by ring
  rw [rayleighCos_eq, fold_square hL.le (continuous_ptFun k) (ptFun_neg k) (by fun_prop), h1,
    integral_congr fun u _ => congrArg (ptFun k u * ·) (integral_cos_cos hL hn u)]
  have h2 : ∀ u, ptFun k u * (((L - u) * Real.cos (n * Real.pi * u / L) -
      L / (n * Real.pi) * Real.sin (n * Real.pi * u / L)) / 2) =
      1 / 2 * ((2 * Real.cosh (u / 2)) ^ (-k) * ((L - u) * Real.cos (n * Real.pi * u / L) -
        L / (n * Real.pi) * Real.sin (n * Real.pi * u / L))) := fun u => by rw [ptFun]; ring
  rw [integral_congr fun u _ => h2 u, intervalIntegral.integral_const_mul]
  generalize ∫ u in 0..L, (2 * Real.cosh (u / 2)) ^ (-k) * ((L - u) *
    Real.cos (n * Real.pi * u / L) - L / (n * Real.pi) * Real.sin (n * Real.pi * u / L)) = J
  field_simp

/-- `D(u) = (L-u)(1 - cos(πu/L)) + (L/π) sin(πu/L) > 0` on `(0, L)`. -/
theorem fejer_pos {u : ℝ} (hu : u ∈ Ioo 0 L) :
    0 < (L - u) * (1 - Real.cos (Real.pi * u / L)) + L / Real.pi * Real.sin (Real.pi * u / L) := by
  have hL : 0 < L := hu.1.trans hu.2
  have h1 : 0 < Real.sin (Real.pi * u / L) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; have := hu.1; positivity) ?_
    rw [div_lt_iff₀ hL]
    exact mul_lt_mul_of_pos_left hu.2 Real.pi_pos
  have h2 := Real.cos_le_one (Real.pi * u / L)
  have h3 : 0 ≤ (L - u) * (1 - Real.cos (Real.pi * u / L)) :=
    mul_nonneg (by linarith [hu.2]) (by linarith)
  have h4 : 0 < L / Real.pi * Real.sin (Real.pi * u / L) := by
    have := Real.pi_pos; positivity
  linarith

/-- **Appendix C.2, the difference of the first two quotients**: `σ̄(χ_0) - σ̄(χ_1) = (2/L) ∫_0^L
K(u) D(u) du`, and the constant cosine always has the larger Rayleigh quotient. It holds for every
real `k`. -/
theorem rayleighCos_one_lt_zero (k a : ℝ) (hL : 0 < L) :
    rayleighCos k a L 0 - rayleighCos k a L 1 =
      2 / L * ∫ u in 0..L, (2 * Real.cosh (u / 2)) ^ (-k) *
        ((L - u) * (1 - Real.cos (Real.pi * u / L)) + L / Real.pi * Real.sin (Real.pi * u / L)) ∧
    rayleighCos k a L 1 < rayleighCos k a L 0 := by
  have hK := continuous_ptFun k
  have h1 : rayleighCos k a L 0 - rayleighCos k a L 1 =
      2 / L * ∫ u in 0..L, (2 * Real.cosh (u / 2)) ^ (-k) *
        ((L - u) * (1 - Real.cos (Real.pi * u / L)) +
          L / Real.pi * Real.sin (Real.pi * u / L)) := by
    rw [rayleighCos_zero k a hL, rayleighCos_formula k a hL one_ne_zero, ← mul_sub,
      ← intervalIntegral.integral_sub]
    · congr 1
      refine integral_congr fun u _ => ?_
      simp only [Nat.cast_one, one_mul]
      ring
    · exact (hK.mul (by fun_prop : Continuous fun u : ℝ => L - u)).intervalIntegrable _ _
    · exact (hK.mul (by fun_prop : Continuous fun u : ℝ => (L - u) *
        Real.cos ((1 : ℕ) * Real.pi * u / L) - L / ((1 : ℕ) * Real.pi) *
          Real.sin ((1 : ℕ) * Real.pi * u / L))).intervalIntegrable _ _
  refine ⟨h1, ?_⟩
  rw [← sub_pos, h1]
  refine mul_pos (by positivity) (intervalIntegral_pos_of_pos_on ?_ (fun u hu =>
    mul_pos (ptFun_pos k u) (fejer_pos hu)) hL)
  exact (hK.mul (by fun_prop : Continuous fun u : ℝ => (L - u) *
    (1 - Real.cos (Real.pi * u / L)) + L / Real.pi *
      Real.sin (Real.pi * u / L))).intervalIntegrable _ _

end ContextShadow
