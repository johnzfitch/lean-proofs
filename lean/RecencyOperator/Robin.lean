/-
The operator `-∂² + α²` on `[0, L]` with the Robin condition `v' = β v` at both ends: its domain,
its symmetry, and the completeness of its eigenfunctions.

A function of the domain is a function `v` with a continuous derivative `v'` on `[0, L]` such that
`v'` is absolutely continuous with derivative in `L²`. This is `H²(0, L)` with the boundary
conditions. The completeness of the eigenfunctions `v_n` follows from the completeness of the sine
functions: `v_n' - β v_n` is a multiple of `sin (n π t / L)`, and a function orthogonal to
`v_0 = e^{β t}` is `g' + β g` for some `g` that vanishes at both ends.
-/
import RecencyOperator.Sines
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

namespace RecencyOperator

open Real Set MeasureTheory

/-! ### Absolutely continuous functions -/

/-- A function with a continuous derivative on `[a, b]` is absolutely continuous. -/
lemma ac_of_hasDerivWithinAt {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hf' : ContinuousOn f' (Icc a b)) : AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'
  refine LipschitzOnWith.absolutelyContinuousOnInterval (K := C.toNNReal) ?_
  rw [uIcc_of_le hab]
  refine (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hf fun t ht => ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  exact (hC t ht).trans (le_coe_toNNReal C)

lemma ac_of_hasDerivAt {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') :
    AbsolutelyContinuousOnInterval f a b :=
  ac_of_hasDerivWithinAt hab (fun t _ => (hf t).hasDerivWithinAt) hf'.continuousOn

/-- Inside the interval the one-sided derivative is the derivative. -/
lemma hasDerivAt_of_mem_Ioo {a b t : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t) (ht : t ∈ Ioo a b) :
    HasDerivAt f (f' t) t :=
  (hf t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

lemma ae_mem_Ioo (a b : ℝ) : ∀ᵐ t ∂volume.restrict (Ioc a b), t ∈ Ioo a b := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (Measure.ae_ne volume b)]
    with t h1 h2
  exact ⟨h1.1, lt_of_le_of_ne h1.2 h2⟩

lemma ae_deriv_eq {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t) :
    ∀ᵐ t ∂volume.restrict (Ioc a b), deriv f t = f' t := by
  filter_upwards [ae_mem_Ioo a b] with t ht
  exact (hasDerivAt_of_mem_Ioo hf ht).deriv

/-- An absolutely continuous function is differentiable almost everywhere. -/
lemma ae_hasDerivAt {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt f (deriv f t) t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hf.ae_differentiableAt]
    with t h1 h2
  exact (h2 (by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self h1)).hasDerivAt

/-- Integration by parts for absolutely continuous functions. -/
lemma integral_mul_deriv {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    ∫ t in Ioc a b, f t * deriv g t = f b * g b - f a * g a - ∫ t in Ioc a b, deriv f t * g t := by
  have := hf.integral_mul_deriv_eq_deriv_mul hg
  rwa [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab] at this

lemma ac_memLp {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    MemLp f 2 (volume.restrict (Ioc a b)) := by
  have hc := hf.continuousOn
  obtain ⟨C, hC⟩ := hf.exists_bound
  rw [uIcc_of_le hab] at hc hC
  refine MemLp.of_bound ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hC t (Ioc_subset_Icc_self ht)

/-- A continuous function on `[a, b]` that vanishes almost everywhere is zero. -/
lemma eqOn_zero_of_ae {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (h : f =ᵐ[volume.restrict (Ioc a b)] 0) : ∀ t ∈ Icc a b, f t = 0 := by
  have h1 : f =ᵐ[volume.restrict (Icc a b)] (fun _ => 0) := by
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact Measure.eqOn_Icc_of_ae_eq volume hab.ne h1 hf continuousOn_const

/-! ### The domain -/

/-- The domain of the operator `-∂² + α²` on `[0, L]` with `v' = β v` at both ends: `v ∈ H²(0, L)`
with the two boundary conditions. `v'` is the derivative of `v` on `[0, L]`, one-sided at the
ends. It is absolutely continuous, and its derivative, which exists almost everywhere, is square
integrable. -/
structure RobinDom (β L : ℝ) (v v' : ℝ → ℝ) : Prop where
  hasDeriv : ∀ t ∈ Icc 0 L, HasDerivWithinAt v (v' t) (Icc 0 L) t
  ac : AbsolutelyContinuousOnInterval v' 0 L
  sq : MemLp (deriv v') 2 (lebI L)
  left : v' 0 = β * v 0
  right : v' L = β * v L

/-- `H v = -v'' + α² v`. It is defined almost everywhere on `[0, L]`. -/
noncomputable def schrod (α : ℝ) (v v' : ℝ → ℝ) (t : ℝ) : ℝ := -deriv v' t + α ^ 2 * v t

namespace RobinDom

variable {α β L : ℝ} {v v' w w' : ℝ → ℝ}

lemma ac_fun (hL : 0 ≤ L) (h : RobinDom β L v v') : AbsolutelyContinuousOnInterval v 0 L :=
  ac_of_hasDerivWithinAt hL h.hasDeriv (by simpa [uIcc_of_le hL] using h.ac.continuousOn)

lemma continuousOn (h : RobinDom β L v v') : ContinuousOn v (Icc 0 L) :=
  fun t ht => (h.hasDeriv t ht).continuousWithinAt

lemma memLp (hL : 0 ≤ L) (h : RobinDom β L v v') : MemLp v 2 (lebI L) := ac_memLp hL (h.ac_fun hL)

lemma memLp_schrod (hL : 0 ≤ L) (h : RobinDom β L v v') (α : ℝ) :
    MemLp (schrod α v v') 2 (lebI L) :=
  h.sq.neg.add ((h.memLp hL).const_mul (α ^ 2))

/-- The domain is a linear space, and `H` is linear on it. -/
lemma add_const_mul (h : RobinDom β L v v') (h2 : RobinDom β L w w') (c : ℝ) :
    RobinDom β L (fun t => v t + c * w t) (fun t => v' t + c * w' t) where
  hasDeriv t ht := (h.hasDeriv t ht).add ((h2.hasDeriv t ht).const_mul c)
  ac := h.ac.add (h2.ac.const_mul c)
  sq := by
    by_cases hL : 0 ≤ L
    · refine (h.sq.add (h2.sq.const_mul c)).ae_eq ?_
      filter_upwards [ae_hasDerivAt hL h.ac, ae_hasDerivAt hL h2.ac] with t h3 h4
      exact (h3.add (h4.const_mul c)).deriv.symm
    · have : lebI L = 0 := by rw [lebI, Ioc_eq_empty (by linarith)]; simp
      rw [this]; exact memLp_measure_zero
  left := by rw [h.left, h2.left]; ring
  right := by rw [h.right, h2.right]; ring

lemma schrod_add_const_mul (hL : 0 ≤ L) (h : RobinDom β L v v') (h2 : RobinDom β L w w')
    (α c : ℝ) : ∀ᵐ t ∂lebI L, schrod α (fun t => v t + c * w t) (fun t => v' t + c * w' t) t =
      schrod α v v' t + c * schrod α w w' t := by
  filter_upwards [ae_hasDerivAt hL h.ac, ae_hasDerivAt hL h2.ac] with t h3 h4
  have := (h3.add (h4.const_mul c)).deriv
  simp only [schrod]
  rw [show deriv (fun t => v' t + c * w' t) t = deriv v' t + c * deriv w' t from this]
  ring

/-- The operator is symmetric: the boundary terms cancel because of the Robin conditions. -/
theorem symm (hL : 0 ≤ L) (h : RobinDom β L v v') (h2 : RobinDom β L w w') (α : ℝ) :
    ∫ t, schrod α v v' t * w t ∂lebI L = ∫ t, v t * schrod α w w' t ∂lebI L := by
  have key : ∀ {v v' w w' : ℝ → ℝ}, RobinDom β L v v' → RobinDom β L w w' →
      ∫ t, schrod α v v' t * w t ∂lebI L =
        -(β * v L * w L - β * v 0 * w 0) + ∫ t, v' t * w' t ∂lebI L +
          α ^ 2 * ∫ t, v t * w t ∂lebI L := by
    intro v v' w w' h h2
    have hv := h.memLp hL
    have hw := h2.memLp hL
    have e : ∀ t, schrod α v v' t * w t = -(w t * deriv v' t) + α ^ 2 * (v t * w t) :=
      fun t => by rw [schrod]; ring
    have i1 : Integrable (fun t => -(w t * deriv v' t)) (lebI L) := (integrable_mul hw h.sq).neg
    simp_rw [e]
    rw [integral_add i1 ((integrable_mul hv hw).const_mul _),
      integral_neg, integral_const_mul, integral_mul_deriv hL (h2.ac_fun hL) h.ac, h.left, h.right]
    have : ∫ t in Ioc 0 L, deriv w t * v' t = ∫ t, v' t * w' t ∂lebI L := by
      refine integral_congr_ae ?_
      filter_upwards [ae_deriv_eq h2.hasDeriv] with t ht
      rw [ht, mul_comm]
    rw [this]; ring
  rw [key h h2]
  have e : ∀ t, v t * schrod α w w' t = schrod α w w' t * v t := fun t => mul_comm _ _
  simp_rw [e]
  rw [key h2 h]
  simp_rw [mul_comm (w' _) (v' _), mul_comm (w _) (v _)]
  ring

end RobinDom

/-- The eigenfunctions lie in the domain. -/
lemma robinDom_mode (β : ℝ) {L : ℝ} (hL : 0 < L) (n : ℕ) :
    RobinDom β L (mode β L n) (dmode β L n) where
  hasDeriv t _ := (hasDerivAt_mode β hL n t).hasDerivWithinAt
  ac := ac_of_hasDerivAt hL.le (hasDerivAt_dmode 0 β hL n) (by fun_prop)
  sq := by
    have : deriv (dmode β L n) = fun t => (0 ^ 2 - eig 0 β L n) * mode β L n t :=
      funext fun t => (hasDerivAt_dmode 0 β hL n t).deriv
    rw [this]
    exact memLp_of_continuous (by fun_prop)
  left := dmode_zero β L n
  right := dmode_length β hL n

/-- The eigenfunctions satisfy `H v_n = λ_n v_n`, at every point. -/
theorem schrod_mode (α β : ℝ) {L : ℝ} (hL : 0 < L) (n : ℕ) (t : ℝ) :
    schrod α (mode β L n) (dmode β L n) t = eig α β L n * mode β L n t := by
  rw [schrod, (hasDerivAt_dmode α β hL n t).deriv]; ring

/-! ### Completeness of the eigenfunctions -/

/-- If `f` is square integrable and orthogonal to `e^{β t}`, then `f = g' + β g` for a function `g`
that vanishes at both ends. -/
lemma exists_primitive (β : ℝ) {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf : MemLp f 2 (lebI L))
    (h0 : ∫ t, f t * mode β L 0 t ∂lebI L = 0) :
    ∃ g : ℝ → ℝ, AbsolutelyContinuousOnInterval g 0 L ∧ g 0 = 0 ∧ g L = 0 ∧
      ∀ᵐ t ∂lebI L, HasDerivAt g (f t - β * g t) t := by
  have hi : IntervalIntegrable (fun s => f s * exp (β * s)) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    exact integrable_mul_of_continuous (hf.integrable one_le_two) (by fun_prop)
  have hd : ∀ t, HasDerivAt (fun t => exp (-(β * t))) (-β * exp (-(β * t))) t := fun t => by
    have := (((hasDerivAt_id t).const_mul β).neg).exp
    convert! this using 1; simp only [id, Pi.neg_apply]; ring
  refine ⟨fun t => exp (-(β * t)) * ∫ s in 0..t, f s * exp (β * s), ?_, by simp, ?_, ?_⟩
  · exact (ac_of_hasDerivAt hL.le hd (by fun_prop)).mul
      (hi.absolutelyContinuousOnInterval_intervalIntegral (by simp [hL.le]))
  · simp only [intervalIntegral.integral_of_le hL.le]
    have : ∫ t in Ioc 0 L, f t * exp (β * t) = 0 := h0
    rw [this, mul_zero]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hi.ae_hasDerivAt_integral]
      with t h1 h2
    have h3 := h2 (by rw [uIcc_of_le hL.le]; exact Ioc_subset_Icc_self h1) 0 (by simp [hL.le])
    convert! (hd t).mul h3 using 1
    have : exp (-(β * t)) * exp (β * t) = 1 := by rw [← exp_add]; simp
    linear_combination (-f t) * this

lemma integral_mul_freq_eq (β : ℝ) {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ}
    (hv : AbsolutelyContinuousOnInterval v 0 L) (n : ℕ) :
    ∫ t, (deriv v t - β * v t) * sin (freq L (n + 1) * t) ∂lebI L =
      -freq L (n + 1) * ∫ t, v t * mode β L (n + 1) t ∂lebI L := by
  set μ := freq L (n + 1) with hμ
  have hμ0 : μ ≠ 0 := (freq_pos hL n).ne'
  have hd : ∀ t, HasDerivAt (fun t => sin (μ * t)) (μ * cos (μ * t)) t := fun t => by
    have := ((hasDerivAt_id t).const_mul μ).sin
    convert! this using 1; simp only [id]; ring
  have hs : AbsolutelyContinuousOnInterval (fun t => sin (μ * t)) 0 L :=
    ac_of_hasDerivAt hL.le hd (by fun_prop)
  have h1 := integral_mul_deriv hL.le hs hv
  rw [sin_freq_mul_length hL, mul_zero, sin_zero, zero_mul, zero_mul, sub_zero, zero_sub] at h1
  have hvm := (ac_memLp hL.le hv).integrable one_le_two
  have hvd : Integrable (deriv v) (lebI L) := by
    have := hv.intervalIntegrable_deriv
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le] at this
  have e : ∀ t, (deriv v t - β * v t) * sin (μ * t) =
      sin (μ * t) * deriv v t - β * (v t * sin (μ * t)) := fun t => by ring
  simp_rw [e]
  rw [integral_sub, integral_const_mul, h1]
  · have e2 : ∀ t, deriv (fun t => sin (μ * t)) t * v t = μ * (v t * cos (μ * t)) :=
      fun t => by rw [(hd t).deriv]; ring
    have e3 : ∀ t, v t * mode β L (n + 1) t =
        v t * cos (μ * t) + β / μ * (v t * sin (μ * t)) := fun t => by
      simp only [mode, ← hμ]; ring
    simp_rw [e2, e3]
    rw [integral_const_mul, integral_add (integrable_mul_of_continuous hvm (by fun_prop))
      ((integrable_mul_of_continuous hvm (by fun_prop)).const_mul _), integral_const_mul]
    field_simp
    ring
  · exact (integrable_mul_of_continuous hvd (by fun_prop)).congr
      (.of_forall fun t => mul_comm _ _)
  · exact (integrable_mul_of_continuous hvm (by fun_prop)).const_mul _

lemma nmode_eq (β L : ℝ) (n : ℕ) (t : ℝ) :
    nmode β L n t = (√(∫ s in 0..L, mode β L n s ^ 2))⁻¹ * mode β L n t := by
  rw [nmode, div_eq_inv_mul]

lemma integral_mul_nmode (β L : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    ∫ t, f t * nmode β L n t ∂lebI L =
      (√(∫ s in 0..L, mode β L n s ^ 2))⁻¹ * ∫ t, f t * mode β L n t ∂lebI L := by
  simp_rw [nmode_eq, mul_left_comm (f _)]
  rw [integral_const_mul]

lemma integral_mul_mode_eq_zero {β L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} {n : ℕ}
    (h : ∫ t, f t * nmode β L n t ∂lebI L = 0) : ∫ t, f t * mode β L n t ∂lebI L = 0 := by
  rw [integral_mul_nmode] at h
  have := integral_mode_sq_pos β hL n
  exact (mul_eq_zero.1 h).resolve_left (by positivity)

/-- The normalized eigenfunctions of `-∂² + α²` with `v' = β v` at both ends are an orthonormal
basis of `L²(0, L)`. -/
theorem isL2Basis_nmode (β : ℝ) {L : ℝ} (hL : 0 < L) : IsL2Basis (lebI L) (nmode β L) := by
  refine ⟨fun n => memLp_of_continuous (continuous_nmode β L n), fun m n => ?_, fun f hf h => ?_⟩
  · rw [← intervalIntegral.integral_of_le hL.le]; exact integral_nmode_mul_nmode β hL m n
  · obtain ⟨g, hg, g0, gL, hd⟩ := exists_primitive β hL hf (integral_mul_mode_eq_zero hL (h 0))
    have hgi := (ac_memLp hL.le hg).integrable one_le_two
    -- `g` is orthogonal to the sine functions
    have h1 : ∀ n, ∫ t, g t * sin (freq L (n + 1) * t) ∂lebI L = 0 := fun n => by
      have h2 := integral_mul_mode_eq_zero hL (h (n + 1))
      have hmode : AbsolutelyContinuousOnInterval (mode β L (n + 1)) 0 L :=
        ac_of_hasDerivAt hL.le (hasDerivAt_mode β hL _) (by fun_prop)
      have h3 := integral_mul_deriv hL.le hmode hg
      rw [g0, gL, mul_zero, mul_zero, sub_zero, zero_sub] at h3
      have h4 : ∫ t, f t * mode β L (n + 1) t ∂lebI L =
          ∫ t in Ioc 0 L, (mode β L (n + 1) t * deriv g t + β * (g t * mode β L (n + 1) t)) := by
        refine integral_congr_ae ?_
        filter_upwards [hd] with t ht
        rw [ht.deriv]; ring
      have hgd : Integrable (deriv g) (lebI L) := by
        have := hg.intervalIntegrable_deriv
        rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le] at this
      rw [h2, integral_add, h3, integral_const_mul] at h4
      · have e : ∀ t, deriv (mode β L (n + 1)) t * g t = β * (g t * mode β L (n + 1) t) +
            -((freq L (n + 1) ^ 2 + β ^ 2) / freq L (n + 1)) *
              (g t * sin (freq L (n + 1) * t)) := fun t => by
          rw [(hasDerivAt_mode β hL _ t).deriv]
          linear_combination g t * dmode_sub_mode β hL n t
        simp_rw [e] at h4
        rw [integral_add ((integrable_mul_of_continuous hgi (by fun_prop)).const_mul _)
          ((integrable_mul_of_continuous hgi (by fun_prop)).const_mul _), integral_const_mul,
          integral_const_mul] at h4
        have hμ := freq_pos hL n
        have h5 : (freq L (n + 1) ^ 2 + β ^ 2) / freq L (n + 1) ≠ 0 := by positivity
        refine (mul_eq_zero.1 (?_ : (freq L (n + 1) ^ 2 + β ^ 2) / freq L (n + 1) *
          ∫ t, g t * sin (freq L (n + 1) * t) ∂lebI L = 0)).resolve_left h5
        linear_combination -h4
      · exact (integrable_mul_of_continuous hgd (by fun_prop)).congr
          (.of_forall fun t => mul_comm _ _)
      · exact (integrable_mul_of_continuous hgi (by fun_prop)).const_mul _
    -- so `g = 0`, and `f = g' + β g = 0`
    have h2 := ae_eq_zero_of_integral_sin hL hgi h1
    have h3 := eqOn_zero_of_ae hL (by simpa [uIcc_of_le hL.le] using hg.continuousOn) h2
    filter_upwards [hd, ae_mem_Ioo 0 L] with t h4 h5
    have h6 : HasDerivAt g 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [Icc_mem_nhds h5.1 h5.2] with s hs using h3 s hs
    have := h4.unique h6
    rw [h3 t (Ioo_subset_Icc_self h5), mul_zero, sub_zero] at this
    exact this

end RecencyOperator
