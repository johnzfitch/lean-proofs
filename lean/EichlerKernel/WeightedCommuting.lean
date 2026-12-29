/-
A commuting differential operator for the weighted kernel, for every `k > 0`, and the case `k = 1`.

"Every Context Casts a Shadow", Section 8.8, item (iv), "The Measure Deformation Bridge",
Section 3.1, and "Ramanujan's Completion Machine", Remark 16.23, asked for a
differential operator that commutes with the truncated operator with the kernel
`(2cosh((t-s)/2))^{-k}`. For `k ≠ 1` there is none (`NoCommuting.lean`, `NoCommutingOrder.lean`).
There is one if the operator is taken with a weight: with `ρ(t) = cosh(b-a) - cosh(2t-a-b)` and
`w = ρ^{(k-1)/2}`, the operator `T_w f(t) = ∫_a^b (2cosh((t-s)/2))^{-k} w(s) f(s) ds` commutes with
`𝓛 f = w⁻¹ (ρ^{(k+1)/2} f')' - (k(k+2)/4) cosh(2t-a-b) f`, for every `k > 0`. The kernel satisfies
`𝓛_t K(t, s) = 𝓛_s K(t, s)`, and two integrations by parts have no boundary terms, since `ρ` is
zero at both ends. The eigenvalues of `T_w` are simple by the theorem of Gantmacher and Krein, so
its eigenfunctions satisfy the differential equation `𝓛 f = m f`. For `k = 1` the weight is `1`, and
this is the result of C. Gaillac and E. Gautier, "Estimates for the SVD of the truncated Fourier
transform on `L²(cosh(b|·|))` and stable analytic continuation", Section 5, that the papers cite.
-/
import EichlerKernel.DiffOperators
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

namespace EichlerKernel

open MeasureTheory Filter Topology Set Finset
open scoped ContDiff

variable {k a b : ℝ}

/-! ### The weight and the differential operator -/

/-- `ρ(t) = cosh(b-a) - cosh(2t-a-b)`; it is positive in `(a, b)` and zero at both ends. On the
interval `[-h, h]` it is `cosh 2h - cosh 2t`. -/
noncomputable def rho (a b t : ℝ) : ℝ := Real.cosh (b - a) - Real.cosh (2 * t - a - b)

/-- The weight `w = ρ^{(k-1)/2}`; for `k = 1` it is `1` in `(a, b)`. -/
noncomputable def wgt (k a b t : ℝ) : ℝ := rho a b t ^ ((k - 1) / 2)

/-- The operator `𝓛 f = ρ f'' - (k+1) sinh(2t-a-b) f' - (k(k+2)/4) cosh(2t-a-b) f`. -/
noncomputable def slOp (k a b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  rho a b t * deriv (deriv f) t - (k + 1) * Real.sinh (2 * t - a - b) * deriv f t -
    k * (k + 2) / 4 * Real.cosh (2 * t - a - b) * f t

/-- The weighted operator `(T_w f)(t) = ∫_a^b (2cosh((t-s)/2))^{-k} w(s) f(s) ds`. -/
noncomputable def Twgt (k a b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in a..b, ptKer k t s * wgt k a b s * f s

lemma Twgt_eq (k a b : ℝ) (f : ℝ → ℝ) : Twgt k a b f = Tint k a b fun s => wgt k a b s * f s := by
  funext t; simp only [Twgt, Tint, mul_assoc]

lemma rho_eq (a b t : ℝ) : rho a b t = 2 * Real.sinh (t - a) * Real.sinh (b - t) := by
  rw [rho, show b - a = (t - a) + (b - t) by ring,
    show 2 * t - a - b = (t - a) - (b - t) by ring, Real.cosh_add (t - a) (b - t),
    Real.cosh_sub (t - a) (b - t)]
  ring

@[simp] lemma rho_left (a b : ℝ) : rho a b a = 0 := by simp [rho_eq]

@[simp] lemma rho_right (a b : ℝ) : rho a b b = 0 := by simp [rho_eq]

lemma le_rho {t : ℝ} (ht : t ∈ Set.Icc a b) : 2 * (t - a) * (b - t) ≤ rho a b t := by
  rw [rho_eq]
  have h1 : t - a ≤ Real.sinh (t - a) := Real.self_le_sinh_iff.2 (by linarith [ht.1])
  have h2 : b - t ≤ Real.sinh (b - t) := Real.self_le_sinh_iff.2 (by linarith [ht.2])
  have h3 : 0 ≤ t - a := by linarith [ht.1]
  have h4 : 0 ≤ b - t := by linarith [ht.2]
  have := mul_le_mul h1 h2 h4 (h3.trans h1)
  linarith

lemma rho_pos {t : ℝ} (ht : t ∈ Set.Ioo a b) : 0 < rho a b t := by
  have h1 : 0 < t - a := by linarith [ht.1]
  have h2 : 0 < b - t := by linarith [ht.2]
  exact lt_of_lt_of_le (by positivity) (le_rho (Ioo_subset_Icc_self ht))

lemma rho_nonneg {t : ℝ} (ht : t ∈ Set.Icc a b) : 0 ≤ rho a b t := by
  have h1 : 0 ≤ t - a := by linarith [ht.1]
  have h2 : 0 ≤ b - t := by linarith [ht.2]
  exact le_trans (by positivity) (le_rho ht)

lemma continuous_rho (a b : ℝ) : Continuous (rho a b) := by unfold rho; fun_prop

lemma hasDerivAt_rho (a b t : ℝ) :
    HasDerivAt (rho a b) (-2 * Real.sinh (2 * t - a - b)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t - a - b) 2 t := by
    simpa using (((hasDerivAt_id t).const_mul 2).sub_const a).sub_const b
  exact (h1.cosh.const_sub (Real.cosh (b - a))).congr_deriv (by ring)

lemma wgt_pos {t : ℝ} (ht : t ∈ Set.Ioo a b) : 0 < wgt k a b t :=
  Real.rpow_pos_of_pos (rho_pos ht) _

lemma wgt_nonneg {t : ℝ} (ht : t ∈ Set.Icc a b) : 0 ≤ wgt k a b t :=
  Real.rpow_nonneg (rho_nonneg ht) _

@[simp] lemma wgt_one (a b t : ℝ) : wgt 1 a b t = 1 := by simp [wgt]

lemma measurable_wgt (k a b : ℝ) : Measurable (wgt k a b) :=
  (continuous_rho a b).measurable.pow_const _

/-- The weight is integrable for `k > 0`; for `k < 1` it is unbounded at the ends. -/
lemma intervalIntegrable_wgt (hk : 0 < k) (hab : a < b) :
    IntervalIntegrable (wgt k a b) volume a b := by
  rcases le_or_gt 1 k with h1 | h1
  · exact ((continuous_rho a b).rpow_const fun t => Or.inr (by linarith)).intervalIntegrable _ _
  set α := (k - 1) / 2 with hα
  have hα0 : α < 0 := by rw [hα]; linarith
  have hα1 : -1 < α := by rw [hα]; linarith
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - a) hα1
  have h2 : IntervalIntegrable (fun t => (t - a) ^ α) volume a b := by
    simpa using hi.comp_sub_right a
  have h3 : IntervalIntegrable (fun t => (b - t) ^ α) volume a b := by
    simpa using (hi.comp_sub_left b).symm
  refine IntervalIntegrable.mono_fun' ((h2.add h3).const_mul ((b - a) ^ α))
    (measurable_wgt k a b).aestronglyMeasurable ?_
  rw [Set.uIoc_of_le hab.le]
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
  have ht' := Ioc_subset_Icc_self ht
  have h4 : 0 < t - a := by linarith [ht.1]
  have h5 : 0 ≤ b - t := by linarith [ht.2]
  have h8 : 0 ≤ (t - a) ^ α := Real.rpow_nonneg h4.le _
  have h9 : 0 ≤ (b - t) ^ α := Real.rpow_nonneg h5 _
  have h10 : 0 ≤ (b - a) ^ α := Real.rpow_nonneg (by linarith) _
  change ‖wgt k a b t‖ ≤ (b - a) ^ α * ((t - a) ^ α + (b - t) ^ α)
  rw [Real.norm_of_nonneg (wgt_nonneg ht')]
  change rho a b t ^ α ≤ (b - a) ^ α * ((t - a) ^ α + (b - t) ^ α)
  rcases h5.eq_or_lt with h6 | h6
  · have : rho a b t = 0 := by rw [show t = b by linarith]; exact rho_right a b
    rw [this, Real.zero_rpow hα0.ne]
    positivity
  · have h7 := le_rho ht'
    rcases le_total (t - a) (b - t) with h11 | h11
    · have h12 : (b - a) * (t - a) ≤ rho a b t := by nlinarith
      have h13 := Real.rpow_le_rpow_of_nonpos (mul_pos (by linarith) h4) h12 hα0.le
      rw [Real.mul_rpow (by linarith) h4.le] at h13
      nlinarith [mul_nonneg h10 h9]
    · have h12 : (b - a) * (b - t) ≤ rho a b t := by nlinarith
      have h13 := Real.rpow_le_rpow_of_nonpos (mul_pos (by linarith) h6) h12 hα0.le
      rw [Real.mul_rpow (by linarith) h6.le] at h13
      nlinarith [mul_nonneg h10 h8]

/-! ### The kernel identity -/

lemma iteratedDeriv_one_ptFun (k z : ℝ) :
    iteratedDeriv 1 (ptFun k) z = ptFun k z * (-(k / 2) * Real.tanh (z / 2)) := by
  rw [iteratedDeriv_one]; exact (hasDerivAt_ptFun_tanh k z).deriv

lemma iteratedDeriv_two_ptFun (k z : ℝ) : iteratedDeriv 2 (ptFun k) z =
    ptFun k z * ((k * (k + 1) * Real.tanh (z / 2) ^ 2 - k) / 4) := by
  rw [iteratedDeriv_succ, show iteratedDeriv 1 (ptFun k) = _ from
    funext (iteratedDeriv_one_ptFun k)]
  refine ((hasDerivAt_ptFun_tanh k z).mul
    ((hasDerivAt_tanh_half z).const_mul (-(k / 2)))).deriv.trans ?_
  ring

/-- **The kernel identity** `𝓛_t K(t, s) = 𝓛_s K(t, s)`, for all real `t` and `s`. The derivatives
in `s` are written with `g'` and `g''`, where `K(t, s) = g(t - s)`. -/
theorem slOp_kernel (k a b t s : ℝ) :
    rho a b t * iteratedDeriv 2 (ptFun k) (t - s) -
        (k + 1) * Real.sinh (2 * t - a - b) * iteratedDeriv 1 (ptFun k) (t - s) -
        k * (k + 2) / 4 * Real.cosh (2 * t - a - b) * ptFun k (t - s) =
      rho a b s * iteratedDeriv 2 (ptFun k) (t - s) +
        (k + 1) * Real.sinh (2 * s - a - b) * iteratedDeriv 1 (ptFun k) (t - s) -
        k * (k + 2) / 4 * Real.cosh (2 * s - a - b) * ptFun k (t - s) := by
  rw [iteratedDeriv_one_ptFun, iteratedDeriv_two_ptFun]
  set A := Real.exp (t - (a + b) / 2) with hA
  set B := Real.exp (s - (a + b) / 2) with hB
  have hA0 : 0 < A := Real.exp_pos _
  have hB0 : 0 < B := Real.exp_pos _
  have key : ∀ x, Real.cosh (2 * x - a - b) = (Real.exp (x - (a + b) / 2) ^ 2 +
      (Real.exp (x - (a + b) / 2) ^ 2)⁻¹) / 2 ∧ Real.sinh (2 * x - a - b) =
      (Real.exp (x - (a + b) / 2) ^ 2 - (Real.exp (x - (a + b) / 2) ^ 2)⁻¹) / 2 := fun x => by
    rw [← Real.exp_nat_mul, ← Real.exp_neg, Real.cosh_eq, Real.sinh_eq,
      show ((2 : ℕ) : ℝ) * (x - (a + b) / 2) = 2 * x - a - b by push_cast; ring]
    exact ⟨rfl, rfl⟩
  have hu : Real.tanh ((t - s) / 2) = (A - B) / (A + B) := by
    have h1 : A = Real.exp ((t + s - a - b) / 2) * Real.exp ((t - s) / 2) := by
      rw [hA, ← Real.exp_add]; congr 1; ring
    have h2 : B = Real.exp ((t + s - a - b) / 2) * Real.exp (-((t - s) / 2)) := by
      rw [hB, ← Real.exp_add]; congr 1; ring
    have h3 := Real.exp_pos ((t + s - a - b) / 2)
    have h4 := Real.exp_pos ((t - s) / 2)
    have h5 := Real.exp_pos (-((t - s) / 2))
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h1, h2]
    field_simp
  simp only [rho, (key t).1, (key t).2, (key s).1, (key s).2, hu, ← hA, ← hB]
  have : A + B ≠ 0 := by positivity
  field_simp
  ring

/-! ### The commuting operator -/

/-- The identity for a function given with continuous first and second derivatives. -/
lemma slOp_commute_aux (hk : 0 < k) (hab : a < b) {f f1 f2 : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf1 : ContinuousOn f1 (Set.Icc a b))
    (hf2 : ContinuousOn f2 (Set.Icc a b)) (h1 : ∀ s ∈ Set.Ioo a b, HasDerivAt f (f1 s) s)
    (h2 : ∀ s ∈ Set.Ioo a b, HasDerivAt f1 (f2 s) s) (t : ℝ) :
    slOp k a b (Twgt k a b f) t = ∫ s in a..b, ptFun k (t - s) * wgt k a b s *
      (rho a b s * f2 s - (k + 1) * Real.sinh (2 * s - a - b) * f1 s -
        k * (k + 2) / 4 * Real.cosh (2 * s - a - b) * f s) := by
  have hw := intervalIntegrable_wgt hk hab
  have hI : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
  have hwf : IntervalIntegrable (fun s => wgt k a b s * f s) volume a b :=
    hw.mul_continuousOn (by rwa [hI])
  have hg : ∀ j, Continuous fun s => iteratedDeriv j (ptFun k) (t - s) := fun j =>
    (continuous_iteratedDeriv_ptFun k j).comp (continuous_const.sub continuous_id)
  have hg0 : Continuous fun s => ptFun k (t - s) := by simpa using hg 0
  have e0 : Twgt k a b f t = ∫ s in a..b, ptFun k (t - s) * (wgt k a b s * f s) := by
    rw [Twgt_eq]; rfl
  have e1 : deriv (Twgt k a b f) t =
      ∫ s in a..b, iteratedDeriv 1 (ptFun k) (t - s) * (wgt k a b s * f s) := by
    rw [Twgt_eq, ← iteratedDeriv_one, iteratedDeriv_Tint hwf]
  have e2 : deriv (deriv (Twgt k a b f)) t =
      ∫ s in a..b, iteratedDeriv 2 (ptFun k) (t - s) * (wgt k a b s * f s) := by
    rw [Twgt_eq, ← iteratedDeriv_Tint hwf, iteratedDeriv_succ, iteratedDeriv_one]
  have i0 : IntervalIntegrable (fun s => ptFun k (t - s) * (wgt k a b s * f s)) volume a b :=
    hwf.continuousOn_mul hg0.continuousOn
  have i1 := hwf.continuousOn_mul (hg 1).continuousOn
  have i2 := hwf.continuousOn_mul (hg 2).continuousOn
  have hsh : Continuous fun s : ℝ => Real.sinh (2 * s - a - b) := by fun_prop
  have hch : Continuous fun s : ℝ => Real.cosh (2 * s - a - b) := by fun_prop
  have hr := continuous_rho a b
  have i3 : IntervalIntegrable (fun s => ptFun k (t - s) * wgt k a b s *
      (rho a b s * f2 s - (k + 1) * Real.sinh (2 * s - a - b) * f1 s -
        k * (k + 2) / 4 * Real.cosh (2 * s - a - b) * f s)) volume a b := by
    refine (hw.continuousOn_mul hg0.continuousOn).mul_continuousOn ?_
    rw [hI]
    exact ((hr.continuousOn.mul hf2).sub ((continuousOn_const.mul hsh.continuousOn).mul hf1)).sub
      ((continuousOn_const.mul hch.continuousOn).mul hf)
  -- the boundary function
  set M : ℝ → ℝ := fun s => rho a b s ^ ((k + 1) / 2) with hM
  set F : ℝ → ℝ := fun s => M s *
    (-(iteratedDeriv 1 (ptFun k) (t - s)) * f s - ptFun k (t - s) * f1 s) with hF
  have hk2 : (k + 1) / 2 ≠ 0 := by positivity
  have hMc : Continuous M := hr.rpow_const fun s => Or.inr (by positivity)
  have hFc : ContinuousOn F (Set.Icc a b) :=
    hMc.continuousOn.mul (((hg 1).neg.continuousOn.mul hf).sub (hg0.continuousOn.mul hf1))
  have hFa : F a = 0 := by simp [hF, hM, Real.zero_rpow hk2]
  have hFb : F b = 0 := by simp [hF, hM, Real.zero_rpow hk2]
  let G : ℝ → ℝ := fun s => (rho a b t * (iteratedDeriv 2 (ptFun k) (t - s) * (wgt k a b s * f s)) -
      (k + 1) * Real.sinh (2 * t - a - b) *
        (iteratedDeriv 1 (ptFun k) (t - s) * (wgt k a b s * f s)) -
      k * (k + 2) / 4 * Real.cosh (2 * t - a - b) * (ptFun k (t - s) * (wgt k a b s * f s))) -
    ptFun k (t - s) * wgt k a b s *
      (rho a b s * f2 s - (k + 1) * Real.sinh (2 * s - a - b) * f1 s -
        k * (k + 2) / 4 * Real.cosh (2 * s - a - b) * f s)
  have hFd : ∀ s ∈ Set.Ioo a b, HasDerivAt F (G s) s := fun s hs => by
    have hρ := rho_pos hs
    have d1 : HasDerivAt M (-(k + 1) * Real.sinh (2 * s - a - b) * wgt k a b s) s := by
      refine ((hasDerivAt_rho a b s).rpow_const (p := (k + 1) / 2) (Or.inl hρ.ne')).congr_deriv ?_
      rw [wgt, show (k + 1) / 2 - 1 = (k - 1) / 2 by ring]
      ring
    have d2 : HasDerivAt (fun s => ptFun k (t - s)) (-iteratedDeriv 1 (ptFun k) (t - s)) s := by
      have := (hasDerivAt_iteratedDeriv_ptFun k 0 (t - s)).comp_const_sub t s
      simpa using this
    have d3 : HasDerivAt (fun s => iteratedDeriv 1 (ptFun k) (t - s))
        (-iteratedDeriv 2 (ptFun k) (t - s)) s :=
      (hasDerivAt_iteratedDeriv_ptFun k 1 (t - s)).comp_const_sub t s
    refine (d1.mul ((d3.neg.mul (h1 s hs)).sub (d2.mul (h2 s hs)))).congr_deriv ?_
    have hMs : M s = rho a b s * wgt k a b s := by
      rw [hM, wgt]
      simp only
      rw [show (k + 1) / 2 = 1 + (k - 1) / 2 by ring, Real.rpow_add hρ, Real.rpow_one]
    have := slOp_kernel k a b t s
    simp only [G, hMs]
    simp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply]
    linear_combination (-(wgt k a b s * f s)) * this
  have iG : IntervalIntegrable G volume a b :=
    (((i2.const_mul _).sub (i1.const_mul _)).sub (i0.const_mul _)).sub i3
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hFc hFd iG
  rw [hFa, hFb, sub_self] at h3
  rw [slOp, e0, e1, e2]
  have h4 := intervalIntegral.integral_sub
    (((i2.const_mul (rho a b t)).sub (i1.const_mul ((k + 1) * Real.sinh (2 * t - a - b)))).sub
      (i0.const_mul (k * (k + 2) / 4 * Real.cosh (2 * t - a - b)))) i3
  have h5 := intervalIntegral.integral_sub
    ((i2.const_mul (rho a b t)).sub (i1.const_mul ((k + 1) * Real.sinh (2 * t - a - b))))
      (i0.const_mul (k * (k + 2) / 4 * Real.cosh (2 * t - a - b)))
  have h6 := intervalIntegral.integral_sub (i2.const_mul (rho a b t))
    (i1.const_mul ((k + 1) * Real.sinh (2 * t - a - b)))
  simp only [intervalIntegral.integral_const_mul] at h4 h5 h6
  have h7 : (∫ s in a..b, G s) = 0 := h3
  simp only [G] at h7
  linarith

/-- **A commuting operator for the weighted kernel, for every `k > 0`.** For `f` of class `C²` on
`[a, b]` and every real `t`, `𝓛 (T_w f)(t) = T_w (𝓛 f)(t)`. The papers asked for an operator that
commutes with the operator without the weight. For `k ≠ 1` there is none (`no_commuting`), and the
weight `w` was not in the papers. -/
theorem slOp_commute (hk : 0 < k) (hab : a < b) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc a b))
    (t : ℝ) : slOp k a b (Twgt k a b f) t = Twgt k a b (slOp k a b f) t := by
  have hu := uniqueDiffOn_Icc hab
  have h1 : ContDiffOn ℝ 1 (derivWithin f (Set.Icc a b)) (Set.Icc a b) :=
    hf.derivWithin hu (by norm_num)
  have hn : ∀ s ∈ Set.Ioo a b, Set.Icc a b ∈ 𝓝 s := fun s hs => Icc_mem_nhds hs.1 hs.2
  have d1 : ∀ s ∈ Set.Ioo a b, HasDerivAt f (derivWithin f (Set.Icc a b) s) s := fun s hs =>
    ((hf.differentiableOn (by norm_num) s (Ioo_subset_Icc_self hs)).hasDerivWithinAt).hasDerivAt
      (hn s hs)
  have d2 : ∀ s ∈ Set.Ioo a b, HasDerivAt (derivWithin f (Set.Icc a b))
      (derivWithin (derivWithin f (Set.Icc a b)) (Set.Icc a b) s) s := fun s hs =>
    ((h1.differentiableOn (by norm_num) s (Ioo_subset_Icc_self hs)).hasDerivWithinAt).hasDerivAt
      (hn s hs)
  rw [slOp_commute_aux hk hab hf.continuousOn h1.continuousOn
    (h1.continuousOn_derivWithin hu le_rfl) d1 d2 t, Twgt, intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have e1 : deriv f s = derivWithin f (Set.Icc a b) s := (d1 s hs).deriv
  have e2 : deriv (deriv f) s = derivWithin (derivWithin f (Set.Icc a b)) (Set.Icc a b) s := by
    have : deriv f =ᶠ[𝓝 s] derivWithin f (Set.Icc a b) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx using (d1 x hx).deriv
    rw [this.deriv_eq]
    exact (d2 s hs).deriv
  simp only [slOp, e1, e2, ptKer_eq_ptFun]

/-! ### The eigenfunctions satisfy a differential equation -/

/-- The measure `w(t) dt` on `(a, b]`. -/
noncomputable abbrev wMeas (k a b : ℝ) : Measure ℝ :=
  (lebI a b).withDensity fun t => ENNReal.ofReal (wgt k a b t)

/-- `w(t) dt` is a finite measure without atoms that charges every subinterval, for `k > 0`. -/
theorem intervalMeasure_wgt (hk : 0 < k) (hab : a < b) : IntervalMeasure (wMeas k a b) a b := by
  have hμ := intervalMeasure_volume hab
  have hac := withDensity_absolutelyContinuous (lebI a b) fun t => ENNReal.ofReal (wgt k a b t)
  have hm : Measurable fun t => ENNReal.ofReal (wgt k a b t) :=
    (measurable_wgt k a b).ennreal_ofReal
  refine ⟨hab, ?_, ⟨fun x => hac (measure_singleton x)⟩, hac.ae_le hμ.ae_mem, ?_⟩
  · exact isFiniteMeasure_withDensity (ne_of_lt (intervalIntegrable_wgt hk hab).1.lintegral_lt_top)
  · intro c d hc hcd hd h0
    rw [withDensity_apply_eq_zero' hm.aemeasurable] at h0
    refine hμ.pos c d hc hcd hd (measure_mono_null (fun t ht => ?_) h0)
    have := wgt_pos (k := k) (a := a) (b := b) ⟨hc.trans_lt ht.1, ht.2.trans_le hd⟩
    exact ⟨by simpa using this, ht⟩

lemma integral_wMeas (k : ℝ) (hab : a < b) (g : ℝ → ℝ) :
    ∫ s, g s ∂(wMeas k a b) = ∫ s in a..b, wgt k a b s * g s := by
  rw [intervalIntegral.integral_of_le hab.le, wMeas,
    integral_withDensity_eq_integral_toReal_smul (measurable_wgt k a b).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (wgt_nonneg (Ioc_subset_Icc_self hs))]

lemma Twgt_eq_integral (k : ℝ) (hab : a < b) (f : ℝ → ℝ) (t : ℝ) :
    Twgt k a b f t = ∫ s, ptKer k t s * f s ∂(wMeas k a b) := by
  rw [integral_wMeas k hab, Twgt]
  exact intervalIntegral.integral_congr fun s _ => by ring

/-- Two continuous eigenfunctions of a strictly totally positive kernel for the same eigenvalue are
proportional. -/
lemma eigen_line {μ : Measure ℝ} (hμ : IntervalMeasure μ a b) {K : ℝ → ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) (hs : ∀ t s, K t s = K s t) (h : STP (Set.Icc a b) K)
    {l : ℝ} (hl : l ≠ 0) {F H : ℝ → ℝ} (hF : Continuous F) (hH : Continuous H)
    (h1 : ∀ t, ∫ s, K t s * F s ∂μ = l * F t) (h2 : ∀ t, ∫ s, K t s * H s ∂μ = l * H t)
    (hne : ∃ t ∈ Set.Icc a b, F t ≠ 0) : ∃ m : ℝ, ∀ t ∈ Set.Icc a b, H t = m * F t := by
  have := hμ.finite
  have hsq := hμ.sqKer hK
  have hsym := intOp_isSymmetric hsq hs
  obtain ⟨σ, ψ, he⟩ := exists_eigenSeq_of_stp hμ hK hs h
  have hanti := (gantmacher_krein hμ hK hs h he).1
  have key : ∀ {G : ℝ → ℝ} (hG : Continuous G), (∀ t, ∫ s, K t s * G s ∂μ = l * G t) →
      intOp μ K ((hμ.memLp hG).toLp G) = l • (hμ.memLp hG).toLp G := fun {G} hG h3 => by
    rw [intOp_toLp hsq, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun t => by simpa using h3 t)
  set u := (hμ.memLp hF).toLp F with hu
  set v := (hμ.memLp hH).toLp H with hv
  have hu0 : u ≠ 0 := fun h0 => by
    obtain ⟨t, ht, hFt⟩ := hne
    refine hFt (hμ.eq_zero_of_ae hF.continuousOn ?_ t ht)
    filter_upwards [(hμ.memLp hF).coeFn_toLp, Lp.coeFn_zero ℝ 2 μ] with s h3 h4
    rw [← h3, ← hu, h0, h4]; rfl
  obtain ⟨n, rfl⟩ := he.exists_eq (intOp_isCompact hsq) hsym hl hu0 (key hF h1)
  have h3 := he.eq_smul_of_eigen hsym hanti (key hF h1)
  have h4 := he.eq_smul_of_eigen hsym hanti (key hH h2)
  rw [← hu] at h3
  rw [← hv] at h4
  set c1 := inner ℝ (ψ n) u
  set c2 := inner ℝ (ψ n) v
  have hc1 : c1 ≠ 0 := fun h0 => hu0 (by rw [h3, h0, zero_smul])
  have h5 : v = (c2 / c1) • u := by
    rw [h4, h3, smul_smul, div_mul_cancel₀ _ hc1]
  refine ⟨c2 / c1, hμ.eq_of_ae hH.continuousOn (hF.continuousOn.const_smul (c2 / c1)) ?_⟩
  have h6 : (v : ℝ → ℝ) =ᵐ[μ] ((c2 / c1) • u : Lp ℝ 2 μ) := by rw [← h5]
  filter_upwards [(hμ.memLp hF).coeFn_toLp, (hμ.memLp hH).coeFn_toLp, h6,
    Lp.coeFn_smul (c2 / c1) u] with s h7 h8 h9 h10
  rw [← h8, ← hv, h9, h10, Pi.smul_apply, hu, h7]
  rfl

lemma slOp_const_mul (k a b σ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    slOp k a b (fun t => σ * f t) t = σ * slOp k a b f t := by
  have h1 : deriv (fun t => σ * f t) = fun t => σ * deriv f t := by
    funext t; exact deriv_const_mul_field σ
  have h2 : deriv (fun t => σ * deriv f t) t = σ * deriv (deriv f) t := deriv_const_mul_field σ
  simp only [slOp, h1, h2]
  ring

lemma slOp_congr {f g : ℝ → ℝ} {t : ℝ} (h : f =ᶠ[𝓝 t] g) : slOp k a b f t = slOp k a b g t := by
  simp only [slOp, h.eq_of_nhds, h.deriv_eq, h.deriv.deriv_eq]

lemma Twgt_congr (hab : a < b) {f g : ℝ → ℝ} (h : ∀ s ∈ Set.Icc a b, f s = g s) (t : ℝ) :
    Twgt k a b f t = Twgt k a b g t := by
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le hab.le] at hs
  simp only [h s hs]

/-- An eigenfunction of `T_w` on the whole line satisfies `𝓛 F = m F` on the whole line. -/
theorem slOp_eigen (hk : 0 < k) (hab : a < b) {σ : ℝ} (hσ : σ ≠ 0) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc a b)) (h : ∀ t, Twgt k a b F t = σ * F t) :
    ∃ m : ℝ, ∀ t, slOp k a b F t = m * F t := by
  have hwF : IntervalIntegrable (fun s => wgt k a b s * F s) volume a b :=
    (intervalIntegrable_wgt hk hab).mul_continuousOn (by rwa [Set.uIcc_of_le hab.le])
  have hFs : ContDiff ℝ ∞ F := by
    have h1 : F = fun t => σ⁻¹ * Twgt k a b F t := by
      funext t; rw [h t]; field_simp
    rw [h1, Twgt_eq]
    exact contDiff_const.mul (contDiff_Tint hwF)
  have hF1 : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.1 hFs).2
  have hF2 : ContDiff ℝ ∞ (deriv (deriv F)) := (contDiff_infty_iff_deriv.1 hF1).2
  have hH : Continuous (slOp k a b F) := by
    have h1 := continuous_rho a b
    have h2 := hFs.continuous
    have h3 := hF1.continuous
    have h4 := hF2.continuous
    unfold slOp
    fun_prop
  have hTH : ∀ t, Twgt k a b (slOp k a b F) t = σ * slOp k a b F t := fun t => by
    have hF3 : ContDiff ℝ 2 F := by exact_mod_cast contDiff_infty.1 hFs 2
    rw [← slOp_commute hk hab hF3.contDiffOn t, funext h,
      slOp_const_mul]
  by_cases h0 : ∃ t ∈ Set.Icc a b, F t ≠ 0
  · have h1 : ∀ t, ∫ s, ptKer k t s * F s ∂(wMeas k a b) = σ * F t := fun t => by
      rw [← Twgt_eq_integral k hab, h t]
    have h2 : ∀ t, ∫ s, ptKer k t s * slOp k a b F s ∂(wMeas k a b) = σ * slOp k a b F t :=
      fun t => by rw [← Twgt_eq_integral k hab, hTH t]
    obtain ⟨m, hm⟩ := eigen_line (intervalMeasure_wgt hk hab) (continuous_ptKer k) (ptKer_symm k)
      ((stp_ptKer hk).mono (Set.subset_univ _)) hσ hFs.continuous hH h1 h2 h0
    refine ⟨m, fun t => mul_left_cancel₀ hσ ?_⟩
    rw [← hTH t, Twgt_congr hab hm t, mul_left_comm, ← h t, Twgt, Twgt,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => by ring
  · push Not at h0
    have h1 : ∀ t, F t = 0 := fun t => by
      refine (mul_eq_zero.1 ?_).resolve_left hσ
      rw [← h t, Twgt_congr hab h0 t]
      simp [Twgt]
    refine ⟨0, fun t => ?_⟩
    rw [show F = fun _ => 0 from funext h1]
    simp [slOp]

/-- **Every continuous eigenfunction of the weighted operator solves `𝓛 f = m f`**, for every
`k > 0`. -/
theorem slOp_eigen_on (hk : 0 < k) (hab : a < b) {σ : ℝ} (hσ : σ ≠ 0) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (h : ∀ t ∈ Set.Icc a b, Twgt k a b f t = σ * f t) :
    ∃ m : ℝ, ∀ t ∈ Set.Ioo a b, slOp k a b f t = m * f t := by
  let F : ℝ → ℝ := fun t => σ⁻¹ * Twgt k a b f t
  have h1 : ∀ t ∈ Set.Icc a b, F t = f t := fun t ht => by
    simp only [F, h t ht]; field_simp
  obtain ⟨m, hm⟩ := slOp_eigen hk hab hσ (F := F) (hf.congr h1) fun t => by
    rw [Twgt_congr hab h1 t]; simp only [F]; field_simp
  refine ⟨m, fun t ht => ?_⟩
  have h2 : f =ᶠ[𝓝 t] F := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (h1 s (Ioo_subset_Icc_self hs)).symm
  rw [slOp_congr h2, hm t, h1 t (Ioo_subset_Icc_self ht)]

/-- **The modes of the weighted kernel, for every `k > 0`.** On `L²([a, b], w dt)` the operator with
the kernel `(2cosh((t-s)/2))^{-k}` has a complete list of positive eigenvalues
`σ_0 > σ_1 > ⋯`; the `n`-th eigenfunction has exactly `n` zeros, and it is a solution of the
differential equation `𝓛 e_n = m_n e_n`. -/
theorem weighted_modes (hk : 0 < k) (hab : a < b) :
    ∃ (σ : ℕ → ℝ) (ψ : ℕ → Lp ℝ 2 (wMeas k a b)),
      EigenSeq (intOp (wMeas k a b) (ptKer k)) σ ψ ∧ StrictAnti σ ∧
      ∀ n, HasNodes (efun (wMeas k a b) (ptKer k) (σ n) (ψ n)) a b n ∧
        ∃ m : ℝ, ∀ t, slOp k a b (efun (wMeas k a b) (ptKer k) (σ n) (ψ n)) t =
          m * efun (wMeas k a b) (ptKer k) (σ n) (ψ n) t := by
  have hμ := intervalMeasure_wgt hk hab
  have hK := continuous_ptKer k
  have hSTP := (stp_ptKer hk).mono (Set.subset_univ (Set.Icc a b))
  obtain ⟨σ, ψ, he⟩ := exists_eigenSeq_of_stp hμ hK (ptKer_symm k) hSTP
  obtain ⟨h1, h2⟩ := gantmacher_krein hμ hK (ptKer_symm k) hSTP he
  refine ⟨σ, ψ, he, h1, fun n => ⟨h2 n, ?_⟩⟩
  refine slOp_eigen hk hab (he.pos n).ne' (continuous_efun hμ hK _ _).continuousOn fun t => ?_
  rw [Twgt_eq_integral k hab]
  exact efun_eq (hμ.sqKer hK) (he.pos n).ne' (he.eig n) t

/-! ### The case `k = 1` -/

/-- For `k = 1` the operator is `𝓛 f = (ρ f')' - (3/4) cosh(2t-a-b) f`. -/
theorem slOp_one (a b : ℝ) {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ (deriv f) t) :
    slOp 1 a b f t = deriv (fun t => rho a b t * deriv f t) t -
      3 / 4 * Real.cosh (2 * t - a - b) * f t := by
  have h1 := ((hasDerivAt_rho a b t).mul hf.hasDerivAt).deriv
  change slOp 1 a b f t = deriv (rho a b * deriv f) t - 3 / 4 * Real.cosh (2 * t - a - b) * f t
  rw [h1, slOp]
  ring

lemma Twgt_one (a b : ℝ) (f : ℝ → ℝ) : Twgt 1 a b f = Tint 1 a b f := by
  rw [Twgt_eq]; simp

/-- **The result of Gaillac and Gautier for `k = 1`.** The operator with the kernel
`1/(2cosh((t-s)/2))` on `[a, b]` commutes with the singular Sturm-Liouville operator
`(ρ f')' - (3/4) cosh(2t-a-b) f`, `ρ(t) = cosh(b-a) - cosh(2t-a-b)`. -/
theorem gaillac_gautier (hab : a < b) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (t : ℝ) :
    slOp 1 a b (Tint 1 a b f) t = Tint 1 a b (slOp 1 a b f) t := by
  rw [← Twgt_one, ← Twgt_one, slOp_commute one_pos hab hf]

/-- **For `k = 1` the eigenfunctions of `T_PT` are eigenfunctions of the commuting differential
operator.** -/
theorem psiFun_slOp (hab : a < b) (n : ℕ) :
    ∃ m : ℝ, ∀ t, slOp 1 a b (psiFun 1 0 a b n) t = m * psiFun 1 0 a b n t := by
  refine slOp_eigen one_pos hab (sigma_pos one_pos hab 0 n).ne'
    (continuous_psiFun hab n).continuousOn fun t => ?_
  rw [Twgt_one, Tint, intervalIntegral.integral_of_le hab.le, ← psiFun_eq one_pos hab n t]
  simp only [aKer_zero]

end EichlerKernel
