/-
Differential operators and the truncated operator with the kernel `(2cosh((x-s)/2))^{-k}`.

This file prepares the question whether a differential operator commutes with `T_PT` ("Every
Context Casts a Shadow", Section 8.8, item (iv); "Ramanujan's Completion Machine", Remark 16.23).
`Tint k a b f` is the function `x ↦ ∫_a^b (2cosh((x-s)/2))^{-k} f(s) ds`, and `diffOp N c f` is
`∑_{j ≤ N} c_j f^{(j)}`. The main result, `kerId_of_commute`, says that an operator `L` that
commutes with `T` on the test functions satisfies the kernel identity
`L_x K(x, y) = L*_y K(x, y)`. The derivatives of the kernel are `g^{(j)} = g P_j(tanh(z/2))` with a
polynomial `P_j` of degree `j`.
-/
import EichlerKernel.Decay
import EichlerKernel.Thresholds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

namespace EichlerKernel

open MeasureTheory Filter Topology Set Finset
open scoped ContDiff Polynomial

variable {k a b : ℝ}

/-! ### The derivatives of the kernel -/

lemma hasDerivAt_ptFun_tanh (k z : ℝ) :
    HasDerivAt (ptFun k) (ptFun k z * (-(k / 2) * Real.tanh (z / 2))) z := by
  refine (hasDerivAt_ptFun k z).congr_deriv ?_
  have h := two_cosh_pos (z / 2)
  rw [ptFun, Real.rpow_sub_one h.ne', Real.tanh_eq_sinh_div_cosh]
  field_simp

lemma hasDerivAt_tanh_half (z : ℝ) :
    HasDerivAt (fun z : ℝ => Real.tanh (z / 2)) ((1 - Real.tanh (z / 2) ^ 2) / 2) z := by
  have h := (Real.cosh_pos (z / 2)).ne'
  have h1 := ((hasDerivAt_id z).div_const 2)
  have h2 := (h1.sinh).div (h1.cosh) h
  have e : (fun z : ℝ => Real.tanh (z / 2)) = fun z => Real.sinh (z / 2) / Real.cosh (z / 2) := by
    funext z; exact Real.tanh_eq_sinh_div_cosh _
  rw [e]
  refine h2.congr_deriv ?_
  simp only [id, Real.tanh_eq_sinh_div_cosh]
  field_simp

lemma contDiff_ptFun (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (ptFun k) := by
  have h : ContDiff ℝ n fun u : ℝ => 2 * Real.cosh (u / 2) := by fun_prop
  exact h.rpow_const_of_ne fun u => (two_cosh_pos _).ne'

/-- The polynomials `P_j` with `g^{(j)}(z) = g(z) P_j(tanh(z/2))` for `g(z) = (2cosh(z/2))^{-k}`. -/
noncomputable def tPoly (k : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | j + 1 => Polynomial.C (-(k / 2)) * Polynomial.X * tPoly k j +
      Polynomial.C (1 / 2) * (1 - Polynomial.X ^ 2) * (tPoly k j).derivative

lemma iteratedDeriv_ptFun (k : ℝ) (j : ℕ) (z : ℝ) :
    iteratedDeriv j (ptFun k) z = ptFun k z * (tPoly k j).eval (Real.tanh (z / 2)) := by
  induction j generalizing z with
  | zero => simp [tPoly]
  | succ j ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv j (ptFun k) = fun z => ptFun k z *
      (tPoly k j).eval (Real.tanh (z / 2)) from funext ih]
    have h := (hasDerivAt_ptFun_tanh k z).mul
      (((tPoly k j).hasDerivAt (Real.tanh (z / 2))).comp z (hasDerivAt_tanh_half z))
    refine h.deriv.trans ?_
    simp only [tPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow]
    simp only [Function.comp_apply]
    ring

lemma natDegree_tPoly_le (k : ℝ) (j : ℕ) : (tPoly k j).natDegree ≤ j := by
  induction j with
  | zero => simp [tPoly]
  | succ j ih =>
    rw [tPoly]
    refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
    · refine (Polynomial.natDegree_mul_le).trans ?_
      have : (Polynomial.C (-(k / 2)) * Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
      omega
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [tPoly]
      refine (Polynomial.natDegree_mul_le).trans ?_
      have h1 : (Polynomial.C (1 / 2) * (1 - Polynomial.X ^ 2) : ℝ[X]).natDegree ≤ 2 := by
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        simp
      have h2 := Polynomial.natDegree_derivative_le (tPoly k j)
      omega

/-- The leading coefficient of `P_j` is `(-1/2)^j k (k+1) ⋯ (k+j-1)`. -/
lemma coeff_tPoly (k : ℝ) (j : ℕ) : (tPoly k j).coeff j = ∏ i ∈ range j, (-(k + i) / 2) := by
  induction j with
  | zero => simp [tPoly]
  | succ j ih =>
    rw [prod_range_succ, ← ih, tPoly, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, mul_assoc, Polynomial.coeff_C_mul, sub_mul, one_mul,
      Polynomial.coeff_sub, Polynomial.coeff_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt (n := j + 1 + 1)
        (lt_of_le_of_lt (natDegree_tPoly_le k j) (by omega)), zero_mul]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [tPoly]
      ring
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      rw [show m + 1 + 1 = m + 2 from rfl, Polynomial.coeff_X_pow_mul, Polynomial.coeff_derivative]
      push_cast
      ring

lemma coeff_tPoly_ne (hk : 0 < k) (j : ℕ) : (tPoly k j).coeff j ≠ 0 := by
  rw [coeff_tPoly]
  refine prod_ne_zero_iff.2 fun i _ => ?_
  have : 0 < k + i := by positivity
  exact div_ne_zero (neg_ne_zero.2 this.ne') two_ne_zero

/-- A combination of `P_0, …, P_{n-1}` vanishes only if its coefficients do. -/
lemma sum_tPoly_eq_zero (hk : 0 < k) {n : ℕ} {c : ℕ → ℝ}
    (h : ∑ j ∈ range n, Polynomial.C (c j) * tPoly k j = 0) : ∀ j < n, c j = 0 := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    have h1 : c n = 0 := by
      have h2 := congrArg (fun p => Polynomial.coeff p n) h
      simp only [sum_range_succ, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul, Polynomial.coeff_zero] at h2
      rw [sum_eq_zero, zero_add] at h2
      · exact (mul_eq_zero.1 h2).resolve_right (coeff_tPoly_ne hk n)
      · intro j hj
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_tPoly_le k j)
          (mem_range.1 hj)), mul_zero]
    rw [sum_range_succ, h1, Polynomial.C_0, zero_mul, add_zero] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h2 | rfl
    · exact ih h j h2
    · exact h1

/-! ### The truncated operator on functions -/

/-- `(T f)(x) = ∫_a^b (2cosh((x-s)/2))^{-k} f(s) ds`, for a function `f` and every real `x`. -/
noncomputable def Tint (k a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s in a..b, ptKer k x s * f s

/-- Derivative of a convolution over a bounded interval. -/
lemma hasDerivAt_conv {G G' : ℝ → ℝ} (hG : ∀ z, HasDerivAt G (G' z) z) (hG' : Continuous G')
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) (x : ℝ) :
    HasDerivAt (fun x => ∫ s in a..b, G (x - s) * f s) (∫ s in a..b, G' (x - s) * f s) x := by
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun z => (hG z).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := x - 1 - max a b) (b := x + 1 - min a b)
    ).exists_bound_of_continuousOn hG'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x s => G (x - s) * f s) (F' := fun x s => G' (x - s) * f s)
    (bound := fun s => C * ‖f s‖) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun y => ?_) ?_ ?_ ?_ (hf.norm.const_mul C) ?_).2
  · exact (by fun_prop : Continuous fun s => G (y - s)).aestronglyMeasurable.mul
      hf.def'.aestronglyMeasurable
  · exact hf.continuousOn_mul (by fun_prop)
  · exact (by fun_prop : Continuous fun s => G' (x - s)).aestronglyMeasurable.mul
      hf.def'.aestronglyMeasurable
  · refine Eventually.of_forall fun s hs y hy => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right (hC _ ?_) (norm_nonneg _)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    have h1 := uIoc_subset_uIcc hs
    rw [Set.uIcc, Set.mem_Icc] at h1
    constructor <;> [linarith [h1.2]; linarith [h1.1]]
  · refine Eventually.of_forall fun s _ y _ => ?_
    have := ((hG (y - s)).comp_sub_const y s).mul_const (f s)
    exact this

lemma continuous_iteratedDeriv_ptFun (k : ℝ) (j : ℕ) : Continuous (iteratedDeriv j (ptFun k)) :=
  (contDiff_ptFun k (n := ∞)).continuous_iteratedDeriv _ (by exact_mod_cast le_top)

lemma hasDerivAt_iteratedDeriv_ptFun (k : ℝ) (j : ℕ) (z : ℝ) :
    HasDerivAt (iteratedDeriv j (ptFun k)) (iteratedDeriv (j + 1) (ptFun k) z) z := by
  rw [iteratedDeriv_succ]
  exact (((contDiff_ptFun k (n := ∞)).differentiable_iteratedDeriv j
    (by exact_mod_cast WithTop.coe_lt_top _)) z).hasDerivAt

lemma iteratedDeriv_Tint {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (Tint k a b f) x =
      ∫ s in a..b, iteratedDeriv j (ptFun k) (x - s) * f s := by
  induction j generalizing x with
  | zero => simp [Tint, ptKer_eq_ptFun]
  | succ j ih =>
    rw [iteratedDeriv_succ, funext ih]
    exact (hasDerivAt_conv (hasDerivAt_iteratedDeriv_ptFun k j)
      (continuous_iteratedDeriv_ptFun k _) hf x).deriv

lemma contDiff_Tint {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) {n : ℕ∞} :
    ContDiff ℝ n (Tint k a b f) := by
  refine contDiff_of_differentiable_iteratedDeriv fun j _ x => ?_
  rw [show iteratedDeriv j (Tint k a b f) = _ from funext fun x => iteratedDeriv_Tint hf j x]
  exact (hasDerivAt_conv (hasDerivAt_iteratedDeriv_ptFun k j)
      (continuous_iteratedDeriv_ptFun k _) hf x).differentiableAt


/-! ### Differential operators and test functions -/

/-- The differential operator `L f = ∑_{j ≤ N} c_j f^{(j)}` of order at most `N`. -/
noncomputable def diffOp (N : ℕ) (c : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (N + 1), c j x * iteratedDeriv j f x

/-- Test functions: smooth, with compact support in the open interval `(a, b)`. -/
structure IsTest (a b : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  supp : tsupport f ⊆ Set.Ioo a b

namespace IsTest

variable {f u : ℝ → ℝ}

lemma iteratedDeriv (hf : IsTest a b f) (j : ℕ) : IsTest a b (iteratedDeriv j f) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [iteratedDeriv_succ]
    refine ⟨?_, ih.compact.deriv, (closure_mono (support_deriv_subset)).trans ?_⟩
    · exact (contDiff_infty_iff_deriv.1 ih.smooth).2
    · rw [(isClosed_tsupport _).closure_eq]; exact ih.supp

lemma eq_zero (hf : IsTest a b f) {x : ℝ} (hx : x ∉ Set.Ioo a b) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hf.supp h)

/-- A continuous function on the open interval times a test function is continuous. -/
lemma continuous_mul (hf : IsTest a b f) (hu : ContinuousOn u (Set.Ioo a b)) :
    Continuous fun s => u s * f s := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  by_cases hs : s ∈ tsupport f
  · exact ((hu s (hf.supp hs)).continuousAt (isOpen_Ioo.mem_nhds (hf.supp hs))).mul
      hf.smooth.continuous.continuousAt
  · have h1 : (fun s => u s * f s) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hs)] with t ht
      rw [ht]; simp
    exact continuousAt_const.congr h1.symm

lemma integrable_mul (hf : IsTest a b f) (hu : ContinuousOn u (Set.Ioo a b)) :
    Integrable fun s => u s * f s :=
  (hf.continuous_mul hu).integrable_of_hasCompactSupport hf.compact.mul_left

/-- Integration by parts against a test function. -/
lemma integral_mul_deriv (hf : IsTest a b f) (hu : ContDiffOn ℝ 1 u (Set.Ioo a b)) :
    ∫ s, u s * deriv f s = -∫ s, deriv u s * f s := by
  have hu' : ContinuousOn (deriv u) (Set.Ioo a b) :=
    hu.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have hf' : IsTest a b (deriv f) := by simpa using hf.iteratedDeriv 1
  have h1 := hf'.integrable_mul hu.continuousOn
  have h2 := hf.integrable_mul hu'
  have h3 := hf.integrable_mul hu.continuousOn
  have h4 : ∀ s, HasDerivAt (fun s => u s * f s) (deriv u s * f s + u s * deriv f s) s := by
    intro s
    by_cases hs : s ∈ tsupport f
    · have h5 : DifferentiableAt ℝ u s := (hu.differentiableOn one_ne_zero s
        (hf.supp hs)).differentiableAt (isOpen_Ioo.mem_nhds (hf.supp hs))
      exact h5.hasDerivAt.mul (hf.smooth.differentiable (by simp) s).hasDerivAt
    · have h6 := notMem_tsupport_iff_eventuallyEq.1 hs
      have h7 : (fun s => u s * f s) =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [h6] with t ht
        rw [ht]; simp
      have h8 : f s = 0 := h6.eq_of_nhds
      have h9 : deriv f s = 0 := by rw [h6.deriv_eq]; simp
      rw [h8, h9, mul_zero, mul_zero, add_zero]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h7
  have h5 := integral_eq_zero_of_hasDerivAt_of_integrable h4 (h2.add h1) h3
  rw [integral_add h2 h1] at h5
  linarith

lemma integral_mul_iteratedDeriv (hf : IsTest a b f) (j : ℕ)
    (hu : ContDiffOn ℝ j u (Set.Ioo a b)) :
    ∫ s, u s * _root_.iteratedDeriv j f s =
      (-1) ^ j * ∫ s, _root_.iteratedDeriv j u s * f s := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    have h1 : ContDiffOn ℝ 1 (_root_.iteratedDeriv j u) (Set.Ioo a b) := by
      have h2 := ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
        isOpen_Ioo.uniqueDiffOn).1 hu).2
      exact h2.congr fun x hx => (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm
    rw [iteratedDeriv_succ', ih (by simpa using hf.iteratedDeriv 1)
      (hu.of_le (by push_cast; exact le_self_add)), hf.integral_mul_deriv h1, iteratedDeriv_succ,
      pow_succ]
    ring

end IsTest

/-! ### The kernel identity -/

/-- The kernel form of `L T = T L`: `L_x K(x, y) = L*_y K(x, y)`, where `L*` is the formal adjoint
`L* f = ∑ (-1)^j (c_j f)^{(j)}`. -/
def KerId (N : ℕ) (k a b : ℝ) (c : ℕ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b,
    ∑ j ∈ range (N + 1), c j x * iteratedDeriv j (ptFun k) (x - y) =
      ∑ j ∈ range (N + 1), (-1) ^ j * iteratedDeriv j (fun s => c j s * ptFun k (x - s)) y

variable {N : ℕ} {c : ℕ → ℝ → ℝ}

lemma integral_test {f v : ℝ → ℝ} (hf : IsTest a b f) :
    ∫ s in a..b, v s * f s = ∫ s, v s * f s := by
  refine intervalIntegral.integral_eq_integral_of_support_subset fun s hs => ?_
  by_contra h
  exact hs (by simp only [hf.eq_zero fun h1 => h (Ioo_subset_Ioc_self h1), mul_zero])

/-- `(L T f)(x) = (T L f)(x)` for all test functions gives the kernel identity. -/
theorem kerId_of_commute
    (hc : ∀ j ≤ N, ContDiffOn ℝ j (c j) (Set.Ioo a b))
    (h : ∀ f, IsTest a b f → ∀ x ∈ Set.Ioo a b,
      diffOp N c (Tint k a b f) x = Tint k a b (diffOp N c f) x) : KerId N k a b c := by
  intro x hx
  have hcg : ∀ j ≤ N, ContDiffOn ℝ j (fun s => c j s * ptFun k (x - s)) (Set.Ioo a b) :=
    fun j hj => (hc j hj).mul
      ((contDiff_ptFun k).comp (contDiff_const.sub contDiff_id)).contDiffOn
  have h1 : ∀ j ≤ N, ContinuousOn (iteratedDeriv j fun s => c j s * ptFun k (x - s))
      (Set.Ioo a b) := fun j hj =>
    ((hcg j hj).continuousOn_iteratedDerivWithin le_rfl isOpen_Ioo.uniqueDiffOn).congr
      fun y hy => (iteratedDerivWithin_of_isOpen isOpen_Ioo hy).symm
  have h2 : ∀ j, Continuous fun s => iteratedDeriv j (ptFun k) (x - s) := fun j =>
    (continuous_iteratedDeriv_ptFun k j).comp (continuous_const.sub continuous_id)
  have hL : ContinuousOn (fun y => ∑ j ∈ range (N + 1), c j x * iteratedDeriv j (ptFun k) (x - y))
      (Set.Ioo a b) := (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (h2 j)).continuousOn
  have hR : ContinuousOn (fun y => ∑ j ∈ range (N + 1),
      (-1) ^ j * iteratedDeriv j (fun s => c j s * ptFun k (x - s)) y) (Set.Ioo a b) :=
    continuousOn_finsetSum _ fun j hj =>
      continuousOn_const.mul (h1 j (Nat.lt_succ_iff.1 (mem_range.1 hj)))
  have key : ∀ᵐ y, y ∈ Set.Ioo a b → (∑ j ∈ range (N + 1),
      c j x * iteratedDeriv j (ptFun k) (x - y)) - ∑ j ∈ range (N + 1),
      (-1) ^ j * iteratedDeriv j (fun s => c j s * ptFun k (x - s)) y = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hL.sub hR).locallyIntegrableOn measurableSet_Ioo) fun f h3 h4 h5 => ?_
    have hf : IsTest a b f := ⟨h3, h4, h5⟩
    have e1 : diffOp N c (Tint k a b f) x =
        ∫ s, (∑ j ∈ range (N + 1), c j x * iteratedDeriv j (ptFun k) (x - s)) * f s := by
      simp only [diffOp, sum_mul]
      have hI : ∀ j ∈ range (N + 1), Integrable
          fun s => c j x * iteratedDeriv j (ptFun k) (x - s) * f s := fun j _ =>
        hf.integrable_mul (continuous_const.mul (h2 j)).continuousOn
      rw [integral_finsetSum _ hI]
      refine sum_congr rfl fun j _ => ?_
      rw [iteratedDeriv_Tint (hf.smooth.continuous.intervalIntegrable a b), integral_test hf,
        ← integral_const_mul]
      simp only [mul_assoc]
    have e2 : Tint k a b (diffOp N c f) x = ∫ s, (∑ j ∈ range (N + 1),
        (-1) ^ j * iteratedDeriv j (fun s => c j s * ptFun k (x - s)) s) * f s := by
      simp only [sum_mul]
      have hI : ∀ j ∈ range (N + 1), Integrable
          fun s => (-1) ^ j * iteratedDeriv j (fun s => c j s * ptFun k (x - s)) s * f s :=
        fun j hj => hf.integrable_mul
          (continuousOn_const.mul (h1 j (Nat.lt_succ_iff.1 (mem_range.1 hj))))
      rw [integral_finsetSum _ hI]
      have e3 : ∀ s, ptKer k x s * diffOp N c f s = ∑ j ∈ range (N + 1),
          c j s * ptFun k (x - s) * iteratedDeriv j f s := fun s => by
        rw [diffOp, mul_sum]
        exact sum_congr rfl fun j _ => by rw [ptKer_eq_ptFun]; ring
      have hcj : ∀ j ∈ range (N + 1), ContinuousOn (fun s => c j s * ptFun k (x - s))
          (Set.Ioo a b) := fun j hj => (hcg j (Nat.lt_succ_iff.1 (mem_range.1 hj))).continuousOn
      rw [Tint]
      simp only [e3]
      rw [intervalIntegral.integral_finsetSum fun j hj =>
        ((hf.iteratedDeriv j).integrable_mul (hcj j hj)).intervalIntegrable]
      refine sum_congr rfl fun j hj => ?_
      rw [integral_test (hf.iteratedDeriv j),
        hf.integral_mul_iteratedDeriv j (hcg j (Nat.lt_succ_iff.1 (mem_range.1 hj))),
        ← integral_const_mul]
      simp only [mul_assoc]
    have e4 := h f hf x hx
    rw [e1, e2, ← sub_eq_zero, ← integral_sub (hf.integrable_mul hL) (hf.integrable_mul hR)] at e4
    rw [← e4]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [smul_eq_mul]; ring
  intro y hy
  have h6 := Measure.eqOn_open_of_ae_eq (μ := volume) (f := fun y => (∑ j ∈ range (N + 1),
      c j x * iteratedDeriv j (ptFun k) (x - y)) - ∑ j ∈ range (N + 1),
      (-1) ^ j * iteratedDeriv j (fun s => c j s * ptFun k (x - s)) y) (g := fun _ => 0)
      ((ae_restrict_iff' measurableSet_Ioo).2 key) isOpen_Ioo (hL.sub hR) continuousOn_const hy
  exact sub_eq_zero.1 h6

end EichlerKernel
