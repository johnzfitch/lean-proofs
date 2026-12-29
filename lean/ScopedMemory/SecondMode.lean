/-
"Scoped Spectral Memory", Section 5.3: how the second eigenvalue depends on the weight.

The kernel `(2 cosh((t-s)/2))^{-k}` is smaller at larger `k`. This lowers `σ_0`, which is
Proposition 5.1(b). For `σ_1`, which Section 5.3 speaks of only at the spans of the paper, it does
not follow, and it is false at short spans: if `k < k' < 1/log 2 = 1.44…` and the span is short
enough, then `σ_1(k) < σ_1(k')`, and with the same `λ` the fidelity `F_1` increases with the weight.

The proof is the one of Proposition 5.1(b) for the odd functions on `[-R, R]`. The eigenfunction
`ψ_1` is odd and has one sign on `(0, R]`. On odd functions the form of the kernel `K` is twice the
form of `K(t-s) - K(t+s)` on `(0, R]²`. This difference is larger at `k'` than at `k`, because
`x^{-k'} - x^{-k}` is decreasing on `[2, e^{1/k'}]`.
-/
import ScopedMemory.Tradeoff

namespace ScopedMemory

open MeasureTheory EichlerKernel Finset Filter Topology
open scoped InnerProductSpace

/-- `k x^{-k} < k' x^{-k'}` for `k < k'` and `1 ≤ x ≤ e^{1/k'}`. -/
lemma mul_rpow_neg_lt {k k' x : ℝ} (hk : 0 < k) (h : k < k') (hx1 : 1 ≤ x)
    (hx : x ≤ Real.exp (1 / k')) : k * x ^ (-k) < k' * x ^ (-k') := by
  have hk' : 0 < k' := hk.trans h
  have hx0 : 0 < x := by linarith
  have h1 : x ^ (-k) = x ^ (-k') * x ^ (k' - k) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have h2 : x ^ (k' - k) ≤ Real.exp (1 - k / k') := by
    calc x ^ (k' - k) ≤ Real.exp (1 / k') ^ (k' - k) :=
          Real.rpow_le_rpow hx0.le hx (sub_pos.2 h).le
      _ = Real.exp (1 - k / k') := by rw [← Real.exp_mul]; congr 1; field_simp
  have h3 : k / k' * Real.exp (1 - k / k') < 1 := by
    have h4 : k / k' < 1 := (div_lt_one hk').2 h
    have h5 := Real.add_one_lt_exp (sub_ne_zero.2 h4.ne)
    have h6 : Real.exp (k / k' - 1) * Real.exp (1 - k / k') = 1 := by
      rw [← Real.exp_add]; simp
    exact (mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)).trans_eq h6
  have h4 : k * Real.exp (1 - k / k') < k' := by
    have := mul_lt_mul_of_pos_left h3 hk'
    rw [mul_one] at this
    calc k * Real.exp (1 - k / k') = k' * (k / k' * Real.exp (1 - k / k')) := by field_simp
      _ < k' := this
  have h5 : 0 < x ^ (-k') := Real.rpow_pos_of_pos hx0 _
  calc k * x ^ (-k) = x ^ (-k') * (k * x ^ (k' - k)) := by rw [h1]; ring
    _ ≤ x ^ (-k') * (k * Real.exp (1 - k / k')) := by gcongr
    _ < x ^ (-k') * k' := mul_lt_mul_of_pos_left h4 h5
    _ = k' * x ^ (-k') := by ring

/-- `x^{-k'} - x^{-k}` is strictly decreasing on `[2, e^{1/k'}]`. -/
lemma rpow_sub_strictAntiOn {k k' : ℝ} (hk : 0 < k) (h : k < k') :
    StrictAntiOn (fun x : ℝ => x ^ (-k') - x ^ (-k)) (Set.Icc 2 (Real.exp (1 / k'))) := by
  have hd : ∀ x ∈ Set.Icc (2 : ℝ) (Real.exp (1 / k')),
      HasDerivAt (fun x : ℝ => x ^ (-k') - x ^ (-k))
        (-k' * x ^ (-k' - 1) - -k * x ^ (-k - 1)) x := fun x hx => by
    have hx0 : x ≠ 0 := by have := hx.1; positivity
    exact (Real.hasDerivAt_rpow_const (Or.inl hx0)).sub (Real.hasDerivAt_rpow_const (Or.inl hx0))
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  have hx' := interior_subset hx
  have hx0 : 0 < x := by have := hx'.1; linarith
  rw [(hd x hx').deriv, Real.rpow_sub_one hx0.ne', Real.rpow_sub_one hx0.ne']
  have h1 := mul_rpow_neg_lt hk h (by linarith [hx'.1]) hx'.2
  have h2 : -k' * (x ^ (-k') / x) - -k * (x ^ (-k) / x) =
      (k * x ^ (-k) - k' * x ^ (-k')) / x := by ring
  rw [h2]
  exact div_neg_of_neg_of_pos (sub_neg.2 h1) hx0

/-- The difference of the kernels at `k'` and `k` decreases with the distance. -/
lemma ptKer_sub_lt {k k' R t r : ℝ} (hk : 0 < k) (h : k < k')
    (hR : 2 * Real.cosh R ≤ Real.exp (1 / k')) (ht : t ∈ Set.Ioc 0 R) (hr : r ∈ Set.Ioc 0 R) :
    ptKer k' t (-r) - ptKer k t (-r) < ptKer k' t r - ptKer k t r := by
  have h1 : |(t - r) / 2| < |(t - -r) / 2| := by
    have h2 : 0 < (t - -r) / 2 := by linarith [ht.1, hr.1]
    rw [abs_of_pos h2, abs_lt]
    constructor <;> linarith [ht.1, hr.1]
  have h2 := Real.cosh_lt_cosh.2 h1
  have h3 : Real.cosh ((t - -r) / 2) ≤ Real.cosh R := Real.cosh_le_cosh.2 (by
    rw [abs_of_pos (by linarith [ht.1, hr.1]), abs_of_pos (by linarith [ht.1, ht.2])]
    linarith [ht.2, hr.2])
  have h4 := Real.one_le_cosh ((t - r) / 2)
  exact rpow_sub_strictAntiOn hk h ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by linarith : 2 * Real.cosh ((t - r) / 2) < 2 * Real.cosh ((t - -r) / 2))

/-- `ψ_1` on `[-R, R]` is odd and has one sign on `(0, R]`. -/
lemma psiFun_one_sign {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    (∀ t, psiFun k 0 (-R) R 1 (-t) = -psiFun k 0 (-R) R 1 t) ∧
      ∀ t ∈ Set.Ioc 0 R, ∀ r ∈ Set.Ioc 0 R,
        0 < psiFun k 0 (-R) R 1 t * psiFun k 0 (-R) R 1 r := by
  have hab : -R < R := by linarith
  have h1 : ∀ t, psiFun k 0 (-R) R 1 (-t) = -psiFun k 0 (-R) R 1 t := fun t => by
    have := psiFun_reflect hk hab 1 t
    rw [pow_one, neg_one_mul] at this
    rw [← this]; congr 1; ring
  have h0 : psiFun k 0 (-R) R 1 0 = 0 := by have := h1 0; rw [neg_zero] at this; linarith
  refine ⟨h1, ?_⟩
  obtain ⟨S, s', hS, h2, hs, h3⟩ := psiFun_hasNodes hk hab 0 1
  obtain ⟨z, rfl⟩ := card_eq_one.1 hS
  have hz : z = 0 := by
    by_contra hne
    have := h3 0 ⟨by linarith, hR.le⟩ (by simpa using Ne.symm hne)
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  subst hz
  have h4 : ∀ t ∈ Set.Ioc 0 R, 0 < s' * -1 * psiFun k 0 (-R) R 1 t := fun t ht => by
    have := h3 t ⟨by linarith [ht.1], ht.2⟩ (by simpa using ht.1.ne')
    have h5 : sgn {0} t = -1 := by rw [sgn, filter_singleton, ite_eq_left ht.1]; simp
    rwa [h5] at this
  intro t ht r hr
  have h5 := mul_pos (h4 t ht) (h4 r hr)
  rcases hs with rfl | rfl <;> linarith

/-- **`σ_1` can increase with the weight.** On a short interval, `2 cosh(R) ≤ e^{1/k'}` for the
length `2 R`, the second eigenvalue is larger at `k'` than at `k < k'`. -/
theorem sigma_one_lt_of_weight_symm {k k' R : ℝ} (hk : 0 < k) (h : k < k') (hR : 0 < R)
    (hRk : 2 * Real.cosh R ≤ Real.exp (1 / k')) :
    sigma k 0 (-R) R 1 < sigma k' 0 (-R) R 1 := by
  have hk' : 0 < k' := hk.trans h
  have hab : -R < R := by linarith
  have hμ := intervalMeasure_volume hab
  obtain ⟨hodd, hsign⟩ := psiFun_one_sign hk hR
  set f := psiFun k 0 (-R) R 1 with hf
  have hfc : Continuous f := continuous_psiFun hab 1
  have hfm := hμ.memLp hfc
  have h1 : ∫ s, f s ^ 2 ∂(lebI (-R) R) = 1 := by
    have := psiFun_orthonormal (α := 0) hk hab 1 1
    simpa [sq] using this
  have h2 : qform (lebI (-R) R) (aKer k 0) f = sigma k 0 (-R) R 1 := by
    rw [qform]
    simp_rw [hf, psiFun_eq hk hab 1]
    have : ∀ t, sigma k 0 (-R) R 1 * psiFun k 0 (-R) R 1 t * psiFun k 0 (-R) R 1 t =
        sigma k 0 (-R) R 1 * f t ^ 2 := fun t => by rw [hf]; ring
    simp_rw [this]
    rw [integral_const_mul, h1, mul_one]
  -- `f` is odd, so it is orthogonal to the even function `ψ_0` of the weight `k'`
  have h0 : ⟪psi k' 0 (-R) R 0, hfm.toLp f⟫_ℝ = 0 := by
    rw [inner_eq_integral]
    have e : ∫ t, psi k' 0 (-R) R 0 t * hfm.toLp f t ∂(lebI (-R) R) =
        ∫ t in (-R)..R, psiFun k' 0 (-R) R 0 t * f t := by
      rw [← integral_lebI hab.le]
      refine integral_congr_ae ?_
      filter_upwards [psi_ae (α := 0) hk' hab 0, hfm.coeFn_toLp] with t h3 h4
      rw [h3, h4]
    rw [e]
    have h3 := intervalIntegral.integral_comp_neg (a := -R) (b := R)
      (fun t => psiFun k' 0 (-R) R 0 t * f t)
    have h4 : ∀ t, psiFun k' 0 (-R) R 0 (-t) * f (-t) = -(psiFun k' 0 (-R) R 0 t * f t) := by
      intro t
      have := psiFun_reflect hk' hab 0 t
      rw [pow_zero, one_mul, show -R + R - t = -t by ring] at this
      rw [this, hodd]; ring
    simp only [h4, neg_neg, intervalIntegral.integral_neg] at h3
    linarith
  have h3 : qform (lebI (-R) R) (aKer k' 0) f ≤ sigma k' 0 (-R) R 1 := by
    have := (eigenSeq_sigma hk' hab 0).inner_le (n := 1) (u := hfm.toLp f)
      (fun i hi => by rwa [Nat.lt_one_iff.1 hi])
    rwa [norm_sq_toLp, h1, mul_one, EichlerKernel.Top,
      inner_intOp_toLp_self (sqKer_aKer k' 0 (-R) R)] at this
  refine lt_of_lt_of_le ?_ h3
  rw [← h2, ← sub_pos]
  -- the difference of the forms, folded to `(0, R]²`
  set D : ℝ → ℝ → ℝ := fun t r => ptKer k' t r - ptKer k t r with hD
  have hDc : ∀ t, Continuous fun r => D t r * f r := fun t => by
    have a1 := continuous_ptKer k'
    have a2 := continuous_ptKer k
    exact ((a1.comp (Continuous.prodMk_right t)).sub (a2.comp (Continuous.prodMk_right t))).mul hfc
  set g : ℝ → ℝ := fun t => ∫ r, D t r * f r ∂(lebI (-R) R) with hg
  have hgc : Continuous g := by
    exact hμ.continuous_integral ((continuous_ptKer k').sub (continuous_ptKer k))
      (hμ.integrable hfc)
  have hdiff : qform (lebI (-R) R) (aKer k' 0) f - qform (lebI (-R) R) (aKer k 0) f =
      ∫ t in (-R)..R, g t * f t := by
    have hc1 : ∀ q : ℝ, Continuous fun t => (∫ s, aKer q 0 t s * f s ∂(lebI (-R) R)) * f t :=
      fun q => (hμ.continuous_integral (continuous_aKer q 0) (hμ.integrable hfc)).mul hfc
    rw [qform, qform, ← integral_sub (hμ.integrable (hc1 k')) (hμ.integrable (hc1 k)),
      ← integral_lebI hab.le]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have hcts : ∀ q : ℝ, Continuous fun s => aKer q 0 t s * f s := fun q =>
      (continuous_right (continuous_aKer q 0) t).mul hfc
    simp only [hg, hD]
    rw [← sub_mul, ← integral_sub (hμ.integrable (hcts k')) (hμ.integrable (hcts k))]
    simp only [aKer_zero, sub_mul]
  rw [hdiff]
  have hgodd : ∀ t, g (-t) = -g t := by
    intro t
    simp only [hg, integral_lebI hab.le]
    have h4 := intervalIntegral.integral_comp_neg (a := -R) (b := R) (fun r => D (-t) r * f r)
    rw [neg_neg] at h4
    rw [← h4, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun r _ => ?_
    have h5 : D (-t) (-r) = D t r := by
      simp only [hD, ptKer]
      rw [show (-t - -r) / 2 = -((t - r) / 2) by ring, Real.cosh_neg]
    simp only [h5, hodd]; ring
  have hgpos : ∀ t ∈ Set.Ioc 0 R, 0 < g t * f t := by
    intro t ht
    have h4 : g t = ∫ r in (0 : ℝ)..R, (D t r - D t (-r)) * f r := by
      simp only [hg, integral_lebI hab.le]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hDc t).intervalIntegrable (-R) 0) ((hDc t).intervalIntegrable 0 R)]
      have h5 := intervalIntegral.integral_comp_neg (a := 0) (b := R) (fun r => D t r * f r)
      rw [neg_zero] at h5
      have h6 : Continuous fun r => D t (-r) * f (-r) := (hDc t).comp continuous_neg
      rw [← h5, ← intervalIntegral.integral_add (h6.intervalIntegrable 0 R)
        ((hDc t).intervalIntegrable 0 R)]
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [hodd]; ring
    rw [h4, ← intervalIntegral.integral_mul_const]
    have hDn : Continuous fun r => (D t r - D t (-r)) * f r := by
      refine ((hDc t).add ((hDc t).comp continuous_neg)).congr fun r => ?_
      change D t r * f r + D t (-r) * f (-r) = _
      rw [hodd]; ring
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hDn.mul_const _).intervalIntegrable _ _) (fun r hr => ?_) hR
    have h5 := ptKer_sub_lt hk h hRk ht ⟨hr.1, hr.2.le⟩
    have h6 := hsign r ⟨hr.1, hr.2.le⟩ t ht
    rw [mul_assoc]
    exact mul_pos (sub_pos.2 h5) h6
  have hgf : Continuous fun t => g t * f t := hgc.mul hfc
  rw [← intervalIntegral.integral_add_adjacent_intervals (hgf.intervalIntegrable (-R) 0)
    (hgf.intervalIntegrable 0 R)]
  have h5 := intervalIntegral.integral_comp_neg (a := 0) (b := R) (fun t => g t * f t)
  rw [neg_zero] at h5
  have h6 : ∫ t in (0 : ℝ)..R, g t * f t > 0 :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hgf.intervalIntegrable 0 R)
      (fun t ht => hgpos t ⟨ht.1, ht.2.le⟩) hR
  have h7 : ∫ t in (0 : ℝ)..R, g (-t) * f (-t) = ∫ t in (0 : ℝ)..R, g t * f t :=
    intervalIntegral.integral_congr fun t _ => by simp only [hgodd, hodd]; ring
  rw [← h5, h7]
  linarith

/-- **`σ_1` and `F_1` can increase with the weight.** At the same span and the same `λ`, and with
`2 cosh(L/2) ≤ e^{1/k'}`, the second eigenvalue and the second fidelity are larger at the weight
`k'` than at `k < k'`. -/
theorem Scope.second_mode_increases {s s' : Scope} (hk : s.k < s'.k) (hL : s.L = s'.L)
    (hl : s.lam = s'.lam) (h : 2 * Real.cosh (s.L / 2) ≤ Real.exp (1 / s'.k)) :
    s.σ 1 < s'.σ 1 ∧ s.F 1 < s'.F 1 := by
  have h1 : s.σ 1 < s'.σ 1 := by
    have h2 := sigma_one_lt_of_weight_symm s.k_pos hk (half_pos s.L_pos) h
    have h3 : -(s.L / 2) < s.L / 2 := by have := s.L_pos; linarith
    rw [sigma_zero_eq s.k_pos h3, sigma_zero_eq s'.k_pos h3] at h2
    rw [σ, σ, sigma_zero_eq s.k_pos s.neg_L_lt, sigma_zero_eq s'.k_pos s'.neg_L_lt, ← hL]
    convert! h2 using 2 <;> ring
  refine ⟨h1, ?_⟩
  rw [F, F, hl]
  exact fid_lt_fid s'.lam_pos (s.eigenSeq.pos 1).le h1

/-- **A larger weight does not lower `σ_1` at every span** (Section 5.3): for all weights
`k < k' < 1/log 2` and every `λ` there is a span at which `σ_1` and `F_1` are larger at the
weight `k'`. Since `1/log 2 = 1.44…`, this includes weights in the range `1 < k < 2`. -/
theorem Scope.exists_second_mode_increases {k k' lam : ℝ} (hk : 0 < k) (h : k < k')
    (hk' : k' < 1 / Real.log 2) (hl : 0 < lam) :
    ∃ s s' : Scope, s.k = k ∧ s'.k = k' ∧ s.L = s'.L ∧ s.lam = lam ∧ s'.lam = lam ∧
      s.σ 1 < s'.σ 1 ∧ s.F 1 < s'.F 1 := by
  have h0 : 0 < k' := hk.trans h
  have h1 : (2 : ℝ) * Real.cosh (0 / 2) < Real.exp (1 / k') := by
    have h2 := Real.log_pos one_lt_two
    rw [zero_div, Real.cosh_zero, mul_one, ← Real.log_lt_iff_lt_exp two_pos, lt_one_div h2 h0]
    exact hk'
  have h2 : ContinuousAt (fun x : ℝ => 2 * Real.cosh (x / 2)) 0 := by fun_prop
  have h3 : ∀ᶠ x in 𝓝[>] (0 : ℝ), 2 * Real.cosh (x / 2) < Real.exp (1 / k') :=
    (h2.eventually_lt_const h1).filter_mono nhdsWithin_le_nhds
  obtain ⟨L, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
  exact ⟨⟨k, lam, L, hk, hl, h5⟩, ⟨k', lam, L, h0, hl, h5⟩, rfl, rfl, rfl, rfl, rfl,
    second_mode_increases h rfl rfl h4.le⟩

end ScopedMemory
