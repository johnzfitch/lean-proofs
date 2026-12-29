/-
The ends of the interval, and the kernel `(2cosh(z/2))^{-k}` near its singularity `z = iπ`.

An operator `∑ C_j D^j` with constant coefficients commutes with a convolution on the whole line. On
an interval `[a, b]` the difference `L T u - T L u` is a sum of the functions `g^{(i)}(x-a)` and
`g^{(i)}(x-b)`, `g(z) = (2cosh(z/2))^{-k}`, whose coefficients are derivatives of `u` at the ends.
The two kinds of functions are independent (`eq_zero_of_ends`): after analytic continuation in `x`
the ones for the end `b` are unbounded near `x = b + iπ` and the others are not. It follows that
only multiples of the identity commute with `T` on a domain that contains the test functions and
that `T` maps into itself (`scalar_of_const`). The domain may be given by boundary conditions.
-/
import EichlerKernel.DiffOperators
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace EichlerKernel

open MeasureTheory Filter Topology Set Finset
open scoped ContDiff Polynomial

variable {k a b : ℝ}

/-- The strip `|Im z| < π`, in which `(2cosh(z/2))^{-k}` is analytic. -/
def strip : Set ℂ := {z | |z.im| < Real.pi}

lemma isOpen_strip : IsOpen strip := isOpen_lt (by fun_prop) (by fun_prop)

lemma isPreconnected_strip : IsPreconnected strip := by
  have h : strip = Complex.imLm ⁻¹' (Set.Ioo (-Real.pi) Real.pi) := by
    ext z; simp [strip, abs_lt]
  rw [h]
  exact ((convex_Ioo _ _).linear_preimage Complex.imLm).isPreconnected

lemma ofReal_mem_strip (x : ℝ) : (x : ℂ) ∈ strip := by simp [strip, Real.pi_pos]

lemma sub_ofReal_mem_strip {z : ℂ} (hz : z ∈ strip) (x : ℝ) : z - x ∈ strip := by
  simpa [strip] using hz

/-- An analytic function on the strip that vanishes on a real interval is zero. -/
lemma eqOn_strip_zero {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F strip) {l m : ℝ} (hlm : l < m)
    (h : ∀ x : ℝ, x ∈ Set.Ioo l m → F x = 0) : ∀ z ∈ strip, F z = 0 := by
  obtain ⟨x, hx⟩ := exists_between hlm
  refine (hF.analyticOnNhd isOpen_strip).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_strip (ofReal_mem_strip x) ?_
  have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun t ht => by simpa using ht)
  refine h1.frequently (Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx)] with t ht using h t ht

lemma cosh_half_ne {z : ℂ} (hz : z ∈ strip) : Complex.cosh (z / 2) ≠ 0 := by
  obtain ⟨h1, h2⟩ := two_cos_le (z := z) hz le_rfl
  intro h
  rw [h] at h2
  simp at h2
  linarith

lemma differentiableAt_tanh_half {z : ℂ} (hz : Complex.cosh (z / 2) ≠ 0) :
    DifferentiableAt ℂ (fun z => Complex.tanh (z / 2)) z := by
  have : (fun z : ℂ => Complex.tanh (z / 2)) =
      fun z => Complex.sinh (z / 2) / Complex.cosh (z / 2) := by
    funext z; exact Complex.tanh_eq_sinh_div_cosh _
  rw [this]
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) hz

lemma cosh_mul_I_half (t : ℝ) : 2 * Complex.cosh ((t : ℂ) * Complex.I / 2) =
    ((2 * Real.cos (t / 2) : ℝ) : ℂ) := by
  rw [show (t : ℂ) * Complex.I / 2 = ((t / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.cosh_mul_I]
  push_cast; ring

lemma ptC_mul_I (k : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    ptC k (t * Complex.I) = (((2 * Real.cos (t / 2)) ^ (-k) : ℝ) : ℂ) := by
  have h : 0 < Real.cos (t / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
  rw [ptC, cosh_mul_I_half, Complex.ofReal_cpow (by positivity)]

lemma tanh_mul_I_half (t : ℝ) : Complex.tanh ((t : ℂ) * Complex.I / 2) =
    (Real.tan (t / 2) : ℂ) * Complex.I := by
  rw [show (t : ℂ) * Complex.I / 2 = ((t / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.tanh_mul_I, Complex.ofReal_tan]

lemma tendsto_half_pi : Tendsto (fun t : ℝ => t / 2) (𝓝[<] Real.pi) (𝓝[<] (Real.pi / 2)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_id.div_const 2).continuousAt.mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun t ht => by
      have : t < Real.pi := ht
      exact div_lt_div_of_pos_right this two_pos)

/-- `(2cosh(z/2))^{-k}` is unbounded at `z = iπ`. -/
lemma tendsto_norm_ptC (hk : 0 < k) :
    Tendsto (fun t : ℝ => ‖ptC k (t * Complex.I)‖) (𝓝[<] Real.pi) atTop := by
  have h1 : Tendsto (fun t : ℝ => 2 * Real.cos (t / 2)) (𝓝[<] Real.pi) (𝓝[>] 0) := by
    have h2 := Real.tendsto_cos_pi_div_two.comp tendsto_half_pi
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h3 := (h2.mono_right nhdsWithin_le_nhds).const_mul 2
      simpa using h3
    · exact ((tendsto_nhdsWithin_iff.1 h2).2).mono fun t ht => mul_pos two_pos (mem_Ioi.1 ht)
  refine ((tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 hk)).comp h1).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT Real.pi_pos, (tendsto_nhdsWithin_iff.1 h1).2] with t ht h2
  rw [ptC_mul_I k ht, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt h2) _)]
  rfl

lemma tendsto_norm_tanh :
    Tendsto (fun t : ℝ => ‖Complex.tanh ((t : ℂ) * Complex.I / 2)‖) (𝓝[<] Real.pi) atTop := by
  have h := tendsto_norm_atTop_atTop.comp (Real.tendsto_tan_pi_div_two.comp tendsto_half_pi)
  refine h.congr fun t => ?_
  rw [tanh_mul_I_half, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  rfl

/-- `(2cosh(z/2))^{-k} B(tanh(z/2))` is unbounded at `iπ` for every polynomial `B ≠ 0`. -/
lemma tendsto_norm_ptC_mul (hk : 0 < k) {B : ℂ[X]} (hB : B ≠ 0) :
    Tendsto (fun t : ℝ => ‖ptC k (t * Complex.I) *
      B.eval (Complex.tanh ((t : ℂ) * Complex.I / 2))‖) (𝓝[<] Real.pi) atTop := by
  simp only [norm_mul]
  rcases lt_or_ge 0 B.degree with h | h
  · exact (tendsto_norm_ptC hk).atTop_mul_atTop₀ (B.tendsto_norm_atTop h tendsto_norm_tanh)
  · obtain ⟨c, rfl⟩ : ∃ c, B = Polynomial.C c := ⟨_, Polynomial.eq_C_of_degree_le_zero h⟩
    simp only [Polynomial.eval_C]
    refine (tendsto_norm_ptC hk).atTop_mul_const (norm_pos_iff.2 ?_)
    rintro rfl
    simp at hB

/-- **The two ends of the interval are independent.** If `g(x-a) A(tanh((x-a)/2))` and
`g(x-b) B(tanh((x-b)/2))` agree on `(a, b)`, for polynomials `A` and `B`, then `B = 0`: the
analytic continuation of the first function is bounded near `x = b + iπ`. -/
theorem eq_zero_of_ends (hk : 0 < k) (hab : a < b) {A B : ℝ[X]}
    (h : ∀ x ∈ Set.Ioo a b, ptFun k (x - a) * A.eval (Real.tanh ((x - a) / 2)) =
      ptFun k (x - b) * B.eval (Real.tanh ((x - b) / 2))) : B = 0 := by
  by_contra hB
  have hB' : B.map (algebraMap ℝ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).2 hB
  let Φ : ℝ → ℝ[X] → ℂ → ℂ := fun c P z =>
    ptC k (z - c) * (P.map (algebraMap ℝ ℂ)).eval (Complex.tanh ((z - c) / 2))
  have hd : ∀ (c : ℝ) P z, 2 * Complex.cosh ((z - c) / 2) ∈ Complex.slitPlane →
      DifferentiableAt ℂ (Φ c P) z := fun c P z hz => by
    have h0 : Complex.cosh ((z - c) / 2) ≠ 0 := fun h => by
      rw [h, mul_zero] at hz; exact Complex.slitPlane_ne_zero hz rfl
    have h1 : DifferentiableAt ℂ (fun z : ℂ => z - c) z := by fun_prop
    have h2 : DifferentiableAt ℂ (fun z => ptC k (z - c)) z := by
      unfold ptC
      exact DifferentiableAt.cpow (by fun_prop) (by fun_prop) hz
    have h3 : DifferentiableAt ℂ (fun z => Complex.tanh ((z - c) / 2)) z :=
      DifferentiableAt.comp (g := fun w : ℂ => Complex.tanh (w / 2)) z
        (differentiableAt_tanh_half (z := z - c) h0) h1
    exact h2.mul (((P.map (algebraMap ℝ ℂ)).differentiable _).comp z h3)
  have hs : ∀ (c : ℝ) z, z ∈ strip → 2 * Complex.cosh ((z - c) / 2) ∈ Complex.slitPlane :=
    fun c z hz => by
      obtain ⟨h1, h2⟩ := two_cos_le (z := z - c) (sub_ofReal_mem_strip hz c) le_rfl
      exact Complex.mem_slitPlane_iff.2 (Or.inl (h1.trans_le h2))
  have hr : ∀ (c : ℝ) (P : ℝ[X]) (x : ℝ), Φ c P x =
      ((ptFun k (x - c) * P.eval (Real.tanh ((x - c) / 2)) : ℝ) : ℂ) := fun c P x => by
    simp only [Φ]
    rw [← Complex.ofReal_sub, ptC_ofReal,
      show ((x - c : ℝ) : ℂ) / 2 = (((x - c) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_tanh, Polynomial.eval_map_algebraMap, Complex.ofReal_mul]
    congr 1
    exact (Polynomial.aeval_algebraMap_apply ℂ (Real.tanh ((x - c) / 2)) P)
  have h1 : ∀ z ∈ strip, Φ a A z - Φ b B z = 0 := by
    refine eqOn_strip_zero (fun z hz => ?_) hab fun x hx => ?_
    · exact ((hd _ _ z (hs a z hz)).sub (hd _ _ z (hs b z hz))).differentiableWithinAt
    · rw [hr, hr, h x hx, sub_self]
  have h2 : Tendsto (fun t : ℝ => ‖Φ b B (b + t * Complex.I)‖) (𝓝[<] Real.pi) atTop := by
    refine (tendsto_norm_ptC_mul hk hB').congr fun t => ?_
    simp only [Φ, add_sub_cancel_left]
  have h3 : ContinuousAt (fun t : ℝ => ‖Φ a A (b + t * Complex.I)‖) Real.pi := by
    have h4 : 2 * Complex.cosh (((b : ℂ) + (Real.pi : ℂ) * Complex.I - a) / 2) ∈
        Complex.slitPlane := by
      rw [show ((b : ℂ) + (Real.pi : ℂ) * Complex.I - a) / 2 =
        (((b - a) / 2 : ℝ) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring,
        Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi_div_two,
        Complex.sin_pi_div_two, mul_zero, zero_add, one_mul, ← Complex.ofReal_sinh]
      refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
      have : 0 < Real.sinh ((b - a) / 2) := Real.sinh_pos_iff.2 (by linarith)
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
        Complex.I_re, Complex.re_ofNat, Complex.im_ofNat]
      linarith
    have h5 := (hd a A _ h4).continuousAt
    exact ContinuousAt.norm (ContinuousAt.comp (f := fun t : ℝ => (b : ℂ) + t * Complex.I) h5
      (by fun_prop))
  refine not_tendsto_atTop_of_tendsto_nhds (h3.tendsto.mono_left nhdsWithin_le_nhds)
    (h2.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with t ht
  have h6 := h1 (b + t * Complex.I) (by
    simp [strip, abs_of_pos ht.1, ht.2])
  rw [sub_eq_zero.1 h6]

/-! ### Boundary terms -/

lemma contDiff_deriv {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (deriv u) :=
  (contDiff_infty_iff_deriv.1 hu).2

/-- Integration by parts, `j` times, with the terms at the ends of the interval. -/
lemma conv_parts (k a b x : ℝ) (j : ℕ) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ∫ s in a..b, iteratedDeriv j (ptFun k) (x - s) * u s =
      ∑ i ∈ range j, (iteratedDeriv i (ptFun k) (x - a) * iteratedDeriv (j - 1 - i) u a -
        iteratedDeriv i (ptFun k) (x - b) * iteratedDeriv (j - 1 - i) u b) +
      ∫ s in a..b, ptFun k (x - s) * iteratedDeriv j u s := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    have hu' := contDiff_deriv hu
    have h1 : ∀ s, HasDerivAt (fun s => iteratedDeriv j (ptFun k) (x - s))
        (-iteratedDeriv (j + 1) (ptFun k) (x - s)) s := fun s =>
      (hasDerivAt_iteratedDeriv_ptFun k j (x - s)).comp_const_sub x s
    have h2 : ∀ s, HasDerivAt u (deriv u s) s := fun s =>
      (hu.differentiable (by simp) s).hasDerivAt
    have h3 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
      (fun s _ => h1 s) (fun s _ => h2 s)
      (((continuous_iteratedDeriv_ptFun k (j + 1)).comp
        (continuous_const.sub continuous_id)).neg.intervalIntegrable _ _)
      (hu'.continuous.intervalIntegrable _ _)
    simp only [neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add] at h3
    have h4 := ih hu'
    rw [h3] at h4
    simp only [← iteratedDeriv_succ'] at h4
    rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, iteratedDeriv_zero]
    have h5 : ∑ i ∈ range j, (iteratedDeriv i (ptFun k) (x - a) * iteratedDeriv (j - i) u a -
        iteratedDeriv i (ptFun k) (x - b) * iteratedDeriv (j - i) u b) =
        ∑ i ∈ range j, (iteratedDeriv i (ptFun k) (x - a) * iteratedDeriv (j - 1 - i + 1) u a -
        iteratedDeriv i (ptFun k) (x - b) * iteratedDeriv (j - 1 - i + 1) u b) :=
      sum_congr rfl fun i hi => by
        have : j - 1 - i + 1 = j - i := by have := mem_range.1 hi; omega
        rw [this]
    rw [h5]
    linarith

/-- **The end conditions.** An operator `∑ C_j D^j` with constant coefficients that commutes with
`T` on one smooth function `u` with `u(b) ≠ 0` has order zero. -/
theorem coeff_zero_of_ends (hk : 0 < k) (hab : a < b) (N : ℕ) {C : ℕ → ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hub : u b ≠ 0)
    (h : ∀ x ∈ Set.Ioo a b, ∑ j ∈ range (N + 1), C j * iteratedDeriv j (Tint k a b u) x =
      ∑ j ∈ range (N + 1), C j * ∫ s in a..b, ptFun k (x - s) * iteratedDeriv j u s) :
    ∀ j, 1 ≤ j → j ≤ N → C j = 0 := by
  let β : ℝ → ℕ → ℝ := fun e i =>
    ∑ j ∈ range (N + 1), if i < j then C j * iteratedDeriv (j - 1 - i) u e else 0
  let P : ℝ → ℝ[X] := fun e => ∑ i ∈ range N, Polynomial.C (β e i) * tPoly k i
  have hP : ∀ e x, ptFun k (x - e) * (P e).eval (Real.tanh ((x - e) / 2)) =
      ∑ j ∈ range (N + 1), C j * ∑ i ∈ range j,
        iteratedDeriv i (ptFun k) (x - e) * iteratedDeriv (j - 1 - i) u e := fun e x => by
    have h1 : ptFun k (x - e) * (P e).eval (Real.tanh ((x - e) / 2)) =
        ∑ i ∈ range N, β e i * iteratedDeriv i (ptFun k) (x - e) := by
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, mul_sum,
        iteratedDeriv_ptFun]
      exact sum_congr rfl fun i _ => by ring
    simp only [h1, β, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    have hj' : range j ⊆ range N := range_subset_range.2 (Nat.lt_succ_iff.1 (mem_range.1 hj))
    rw [mul_sum, ← sum_subset hj' fun i _ hi => by
      rw [ite_eq_right (by simpa using hi), zero_mul]]
    exact sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.1 hi)]; ring
  have h1 : P b = 0 := by
    refine eq_zero_of_ends hk hab (A := P a) fun x hx => ?_
    have h2 := h x hx
    simp only [iteratedDeriv_Tint (hu.continuous.intervalIntegrable a b),
      conv_parts k a b x _ hu, sum_sub_distrib, mul_add, mul_sub, sum_add_distrib] at h2
    rw [hP, hP]
    linarith
  have h2 := sum_tPoly_eq_zero hk h1
  by_contra hne
  push Not at hne
  obtain ⟨j₀, h3, h4, h5⟩ := hne
  have hS : ({j ∈ Finset.Icc 1 N | C j ≠ 0}).Nonempty := ⟨j₀, by simp [h3, h4, h5]⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ id hS
  simp only [Finset.mem_filter, Finset.mem_Icc, id] at hm hmax
  obtain ⟨⟨h6, h7⟩, h8⟩ := hm
  have h9 := h2 (m - 1) (by omega)
  simp only [β] at h9
  rw [sum_eq_single m] at h9
  · rw [ite_eq_left (by omega), Nat.sub_self, iteratedDeriv_zero] at h9
    exact h8 ((mul_eq_zero.1 h9).resolve_right hub)
  · intro j hj hjm
    split_ifs with hlt
    · have : C j = 0 := by
        by_contra h10
        have := hmax j ⟨⟨by omega, Nat.lt_succ_iff.1 (mem_range.1 hj)⟩, h10⟩
        omega
      rw [this, zero_mul]
    · rfl
  · intro h10
    exact absurd (mem_range.2 (Nat.lt_succ_iff.2 h7)) h10

/-! ### Domains -/

/-- There is a nonnegative test function on every interval that is not zero. -/
lemma exists_test (hab : a < b) :
    ∃ f, IsTest a b f ∧ (∀ x, 0 ≤ f x) ∧ ∃ x ∈ Set.Ioo a b, f x ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_between hab
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (isOpen_Ioo.mem_nhds hm)
  refine ⟨f, ⟨h3, h2, h1⟩, fun x => ?_, m, hm, by rw [h5]; exact one_ne_zero⟩
  have := h4 ⟨x, rfl⟩
  exact this.1

lemma Tint_pos (hab : a < b) {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∃ x ∈ Set.Ioo a b, f x ≠ 0) (x : ℝ) : 0 < Tint k a b f x := by
  obtain ⟨m, hm, hne⟩ := h1
  have h2 : 0 < f m := lt_of_le_of_ne (h0 m) hne.symm
  have hK : Continuous fun s => ptFun k (x - s) :=
    (continuous_ptFun k).comp (continuous_const.sub continuous_id)
  have h3 : ContinuousOn (fun s => ptFun k (x - s) * f s) (Set.Icc a b) := (hK.mul hf).continuousOn
  have h4 : ∀ s ∈ Set.Ioc a b, 0 ≤ ptFun k (x - s) * f s := fun s _ =>
    mul_nonneg (ptFun_pos k (x - s)).le (h0 s)
  have h5 : ∃ s ∈ Set.Icc a b, 0 < ptFun k (x - s) * f s :=
    ⟨m, Ioo_subset_Icc_self hm, mul_pos (ptFun_pos k (x - m)) h2⟩
  have h6 := intervalIntegral.integral_pos hab h3 h4 h5
  rw [Tint]
  simp only [ptKer_eq_ptFun]
  exact h6

/-- A differential operator that has constant coefficients on `(a, b)` and commutes with `T` on a
domain is multiplication by a constant. The domain can be any set of functions that contains the
test functions and is mapped into itself by `T`. -/
theorem scalar_of_const (hk : 0 < k) (hab : a < b) {N : ℕ} {c : ℕ → ℝ → ℝ} {C : ℕ → ℝ}
    (hc : ∀ j ≤ N, ∀ x ∈ Set.Ioo a b, c j x = C j) {D : Set (ℝ → ℝ)}
    (hD : ∀ f, IsTest a b f → f ∈ D) (hT : ∀ f ∈ D, Tint k a b f ∈ D)
    (h : ∀ f ∈ D, ∀ x ∈ Set.Ioo a b,
      diffOp N c (Tint k a b f) x = Tint k a b (diffOp N c f) x) :
    ∀ j, 1 ≤ j → j ≤ N → C j = 0 := by
  obtain ⟨f, h1, h2, h3⟩ := exists_test hab
  have hu : ContDiff ℝ ∞ (Tint k a b f) :=
    contDiff_Tint (h1.smooth.continuous.intervalIntegrable a b)
  refine coeff_zero_of_ends hk hab N hu (Tint_pos hab h1.smooth.continuous h2 h3 b).ne'
    fun x hx => ?_
  have h4 := h _ (hT f (hD f h1)) x hx
  have h5 : ∀ j ∈ range (N + 1), ∀ y ∈ Set.Ioo a b, c j y = C j := fun j hj =>
    hc j (Nat.lt_succ_iff.1 (mem_range.1 hj))
  rw [diffOp, sum_congr rfl fun j hj => by rw [h5 j hj x hx]] at h4
  rw [h4]
  have hK : Continuous fun s => ptFun k (x - s) :=
    (continuous_ptFun k).comp (continuous_const.sub continuous_id)
  have hi : ∀ j ∈ range (N + 1), IntervalIntegrable
      (fun s => C j * (ptFun k (x - s) * iteratedDeriv j (Tint k a b f) s)) volume a b :=
    fun j _ => (continuous_const.mul (hK.mul
      (hu.continuous_iteratedDeriv j (by exact_mod_cast le_top)))).intervalIntegrable _ _
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum hi, Tint, intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  simp only [diffOp, mul_sum, ptKer_eq_ptFun]
  exact sum_congr rfl fun j hj => by rw [h5 j hj s hs]; ring

end EichlerKernel
