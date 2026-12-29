/-
"The Substrate" (paper 06 of the shadow series), Sections 1 and 5.3: the eigenmodes of the
reconstruction kernel.

* The top eigenmode `ψ_0` of the kernel on an interval overlaps the ground state `1` of `L_k`, but
  it is not a multiple of it (Section 1). No eigenmode of the kernel is constant.
* The eigenmodes change with the scope (Section 5.3): for a part `X_A` of `X_B` the restriction of
  `ψ_n` on `X_B` is not a multiple of `ψ_n` on `X_A`. For `n = 0` this is the sentence that the
  identity mode does not cohere across scopes.

The proof of the second statement, as in Section 5.3: suppose that `u` is an eigenfunction on
`X_B` with the eigenvalue `σ'` and that its restriction is one on `X_A` with the eigenvalue
`σ ≠ σ'`. Then the function `w = u / σ' - 1_{X_A} u / σ` satisfies
`∫ (y + y')^{-k} w(y') dμ(y') = 0` for the points `y` of `X_A`. All derivatives of this integral in
`y` vanish too, and they are the moments of `w` against the powers of `(y + y')⁻¹`. So `w = 0`, and
then `u = 0`.
-/
import Substrate.Operator
import EichlerKernel.Compare
import EichlerKernel.Spaces

namespace Substrate

open EichlerKernel MeasureTheory Set Filter

/-! ### Two eigenvalues -/

/-- If `∫ (e^t + e^s)^{-k} v(s) w(s) dμ(s) = 0` for `t` in an interval, then `w = 0`. The interval
of the `t` need not be the interval that carries the measure `μ`. -/
lemma eq_zero_of_eichler_on {μ : Measure ℝ} {a b c d k : ℝ} (hμ : IntervalMeasure μ a b)
    (hcd : c < d) (hk : 0 < k) {w : Lp ℝ 2 μ} {v : ℝ → ℝ} (hv : Continuous v) (hv0 : ∀ s, 0 < v s)
    (h : ∀ t ∈ Icc c d, ∫ s, (Real.exp t + Real.exp s) ^ (-k) * (v s * w s) ∂μ = 0) : w = 0 := by
  have hfin := hμ.finite
  have hg : Integrable (fun s => v s * w s) μ := by
    obtain ⟨C, hC⟩ := hμ.bound hv.continuousOn
    exact ((Lp.memLp w).integrable one_le_two).bdd_mul hv.aestronglyMeasurable hC
  have hm := moments_eq_zero hμ hk hg (Real.exp_pos c) (d := Real.exp d) fun y hy => by
    have hy0 : 0 < y := (Real.exp_pos c).trans hy.1
    have := h (Real.log y) ⟨(Real.le_log_iff_exp_le hy0).2 hy.1.le,
      (Real.log_le_iff_le_exp hy0).2 hy.2.le⟩
    rwa [Real.exp_log hy0] at this
  obtain ⟨y, hy⟩ := exists_between (Real.exp_lt_exp.2 hcd)
  have hy0 : 0 < y := (Real.exp_pos c).trans hy.1
  have hyp : ∀ s, 0 < y + Real.exp s := fun s => add_pos hy0 (Real.exp_pos s)
  refine eq_zero_of_moments hμ (x := fun s => (y + Real.exp s)⁻¹)
    (W := fun s => (y + Real.exp s) ^ (-k) * v s)
    ((continuous_const.add Real.continuous_exp).inv₀ fun s => (hyp s).ne')
    (fun s _ t _ e => Real.exp_injective (add_left_cancel (inv_injective e)))
    ((continuous_expRpow hy0 (-k)).mul hv)
    (fun s => mul_pos (Real.rpow_pos_of_pos (hyp s) _) (hv0 s)) fun m => ?_
  rw [← hm m y hy]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only
  rw [Real.rpow_sub (hyp s), Real.rpow_natCast, inv_pow]
  ring

section

variable {k α a b a' b' : ℝ}

/-- Let `[a, b] ⊆ [a', b']`, and let `u` be an eigenfunction of the kernel operator on `[a', b']`
whose restriction is one on `[a, b]`, for two different eigenvalues that are not zero. Then
`u = 0`. -/
lemma eq_zero_of_two_eigen (hk : 0 < k) (hab : a < b) (ha : a' ≤ a) (hb : b ≤ b') {l l' : ℝ}
    (hl : l ≠ 0) (hl' : l' ≠ 0) (hne : l ≠ l') {u : Lp ℝ 2 (lebI a' b')} {v : Lp ℝ 2 (lebI a b)}
    (hu : Top k α a' b' u = l' • u) (hv : Top k α a b v = l • v) (h : u =ᵐ[lebI a b] v) :
    u = 0 := by
  have hμ := intervalMeasure_volume hab
  have hμ' := intervalMeasure_volume ((ha.trans_lt hab).trans_le hb)
  have hsub : Ioc a b ⊆ Ioc a' b' := Ioc_subset_Ioc ha hb
  have hle : lebI a b ≤ lebI a' b' := Measure.restrict_mono hsub le_rfl
  -- the function `w = u / l' - 1_{[a, b]} u / l`
  have hi : MemLp ((Ioc a b).indicator u) 2 (lebI a' b') :=
    (Lp.memLp u).indicator measurableSet_Ioc.nullMeasurableSet
  obtain ⟨w, hw⟩ : ∃ w : Lp ℝ 2 (lebI a' b'),
      w =ᵐ[lebI a' b'] fun s => l'⁻¹ * u s - l⁻¹ * (Ioc a b).indicator u s :=
    ⟨(((Lp.memLp u).const_mul l'⁻¹).sub (hi.const_mul l⁻¹)).toLp, MemLp.coeFn_toLp _⟩
  have hKu : ∀ t, Integrable (fun s => aKer k α t s * u s) (lebI a' b') := fun t => by
    have hc : Continuous (aKer k α t) := (continuous_aKer k α).comp (.prodMk_right t)
    obtain ⟨C, hC⟩ := hμ'.bound hc.continuousOn
    exact ((Lp.memLp u).integrable one_le_two).bdd_mul hc.aestronglyMeasurable hC
  -- the integral of `K(t, ·) w` vanishes for the `t` in `[a, b]`
  have h1 : ∀ t ∈ Icc a b, ∫ s, aKer k α t s * w s ∂lebI a' b' = 0 := by
    refine hμ.eq_zero_of_ae (hμ'.continuous_integral (continuous_aKer k α)
      ((Lp.memLp w).integrable one_le_two)).continuousOn ?_
    filter_upwards [ae_mono hle (Top_ae (k := k) (α := α) u), Top_ae (k := k) (α := α) v, h,
      ae_mono hle (hu ▸ Lp.coeFn_smul l' u), hv ▸ Lp.coeFn_smul l v] with t h2 h3 h4 h5 h6
    have e1 : ∫ s, aKer k α t s * w s ∂lebI a' b' = l'⁻¹ * ∫ s, aKer k α t s * u s ∂lebI a' b' -
        l⁻¹ * ∫ s in Ioc a b, aKer k α t s * u s ∂lebI a' b' := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_indicator (μ := lebI a' b') (s := Ioc a b) measurableSet_Ioc,
        ← integral_sub ((hKu t).const_mul _)
          (((hKu t).const_mul _).indicator measurableSet_Ioc)]
      refine integral_congr_ae ?_
      filter_upwards [hw] with s hs
      rw [hs]
      by_cases h7 : s ∈ Ioc a b
      · rw [indicator_of_mem h7, indicator_of_mem h7]; ring
      · rw [indicator_of_notMem h7, indicator_of_notMem h7]; ring
    have e2 : ∫ s in Ioc a b, aKer k α t s * u s ∂lebI a' b' =
        ∫ s in Ioc a b, aKer k α t s * v s := by
      rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 hsub]
      exact integral_congr_ae (h.mono fun s hs => by simp only [hs])
    rw [e1, e2, ← h2, ← h3, h5, h6, Pi.smul_apply, Pi.smul_apply, h4, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have h2 : w = 0 := by
    refine eq_zero_of_eichler_on hμ' hab hk (v := fun s => Real.exp ((k - α) * s / 2))
      (by fun_prop) (fun s => Real.exp_pos _) fun t ht => ?_
    have h3 : ∫ s, aKer k α t s * w s ∂lebI a' b' = Real.exp ((k - α) * t / 2) *
        ∫ s, (Real.exp t + Real.exp s) ^ (-k) * (Real.exp ((k - α) * s / 2) * w s)
          ∂lebI a' b' := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun s => by simp only [aKer_eq]; ring)
    exact (mul_eq_zero.1 (h3.symm.trans (h1 t ht))).resolve_left (Real.exp_pos _).ne'
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
  filter_upwards [hw, h2 ▸ Lp.coeFn_zero ℝ 2 (lebI a' b')] with s h3 h4
  rw [h4, Pi.zero_apply] at h3
  by_cases h5 : s ∈ Ioc a b
  · rw [indicator_of_mem h5] at h3
    have h6 : (l'⁻¹ - l⁻¹) * u s = 0 := by linear_combination -h3
    exact (mul_eq_zero.1 h6).resolve_left (sub_ne_zero.2 fun e => hne (inv_injective e).symm)
  · rw [indicator_of_notMem h5] at h3
    have h6 : l'⁻¹ * u s = 0 := by linear_combination -h3
    exact (mul_eq_zero.1 h6).resolve_left (inv_ne_zero hl')

/-- **Section 5.3, the kernel modes in the variable `t = log y`.** Let `[a, b]` be a shorter part of
`[a', b']`. For every `n` the restriction to `[a, b]` of the eigenfunction `ψ_n` on `[a', b']` is
not a multiple of the eigenfunction `ψ_n` on `[a, b]`. For `α = 0` the kernel
`(2 cosh((t-s)/2))^{-k}` is translation invariant, so this says that the shape of `ψ_n` changes with
the length of the interval. -/
theorem kernel_mode_restrict (hk : 0 < k) (hab : a < b) (ha : a' ≤ a) (hb : b ≤ b')
    (hne : b - a < b' - a') {σ σ' : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 (lebI a b)}
    {ψ' : ℕ → Lp ℝ 2 (lebI a' b')} (h : EigenSeq (Top k α a b) σ ψ)
    (h' : EigenSeq (Top k α a' b') σ' ψ') (n : ℕ) :
    ¬ ∃ c : ℝ, ψ' n =ᵐ[lebI a b] fun t => c * ψ n t := by
  rintro ⟨c, hc⟩
  have h1 : σ n < σ' n := by
    rw [sigma_unique hk hab h, sigma_unique hk ((ha.trans_lt hab).trans_le hb) h']
    exact sigma_lt_of_subset hk hab ha hb hne α n
  refine h'.orth.ne_zero n (eq_zero_of_two_eigen (α := α) hk hab ha hb (h.pos n).ne' (h'.pos n).ne'
    h1.ne (h'.eig n) (v := c • ψ n) ?_ ?_)
  · rw [map_smul, h.eig, smul_comm]
  · filter_upwards [hc, Lp.coeFn_smul c (ψ n)] with t h2 h3
    rw [h2, h3, Pi.smul_apply, smul_eq_mul]

end

section

variable {k : ℝ}

/-- **Sections 1 and 5.3: the kernel modes change with the scope.** Let `X_A ⊂ X_B`. For every `n`
the restriction to `X_A` of the eigenfunction `ψ_n` of the kernel `(y + y')^{-k}` on `X_B` is not a
multiple of the eigenfunction `ψ_n` on `X_A`. For `n = 0` this says that the identity mode `ψ_0`
does not have the coherence of Theorem 5.1 (3). -/
theorem kernel_mode_not_coherent (hk : 0 < k) {A B : Interval} (h : A < B) {σ σ' : ℕ → ℝ} {ψ ψ'}
    (hA : EigenSeq (opK k A.a A.b) σ ψ) (hB : EigenSeq (opK k B.a B.b) σ' ψ') (n : ℕ) :
    ¬ ∃ c : ℝ, ψ' n =ᵐ[mu k A] fun y => c * ψ n y := by
  rintro ⟨c, hc⟩
  have hle := Interval.le_iff.1 h.le
  have SA := isSubst_measK k A.pos A.lt
  have SB := isSubst_measK k B.pos B.lt
  have ha : Real.log B.a ≤ Real.log A.a := Real.log_le_log B.pos hle.1
  have hb : Real.log A.b ≤ Real.log B.b := Real.log_le_log A.pos_b hle.2
  have hab := Real.log_lt_log A.pos A.lt
  have hlen : Real.log A.b - Real.log A.a < Real.log B.b - Real.log B.a := by
    rw [← Real.log_div A.pos_b.ne' A.pos.ne', ← Real.log_div B.pos_b.ne' B.pos.ne']
    exact Interval.len_lt_len h
  have tA : EigenSeq (Top k 1 (Real.log A.a) (Real.log A.b)) σ (SA.equiv ∘ ψ) := by
    refine hA.transfer SA.equiv.symm fun u => SA.equiv.injective ?_
    rw [opK, SA.equiv_intOp (sqKer_measK hk.le A.pos A.lt) (sqKer_aKer k 1 _ _)
      (aKer_one_eq k)]
    simp only [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have tB : EigenSeq (Top k 1 (Real.log B.a) (Real.log B.b)) σ' (SB.equiv ∘ ψ') := by
    refine hB.transfer SB.equiv.symm fun u => SB.equiv.injective ?_
    rw [opK, SB.equiv_intOp (sqKer_measK hk.le B.pos B.lt) (sqKer_aKer k 1 _ _)
      (aKer_one_eq k)]
    simp only [LinearIsometryEquiv.apply_symm_apply]
    rfl
  refine kernel_mode_restrict hk hab ha hb hlen tA tB n ⟨c, ?_⟩
  have h1 : ∀ᵐ t ∂lebI (Real.log A.a) (Real.log A.b),
      ψ' n (Real.exp t) = c * ψ n (Real.exp t) := SA.ae_iff.1 hc
  filter_upwards [h1, SA.equiv_ae (ψ n),
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl) (SB.equiv_ae (ψ' n))]
    with t h2 h3 h4
  rw [Function.comp_apply, Function.comp_apply, h4, h3, substFun, substFun, h2]
  ring

/-! ### The top mode and the constant function -/

/-- **Section 1.** The top eigenmode `ψ_0` of the reconstruction kernel "overlaps" the ground state
`1` of `L_k` "but does not coincide with it": `∫ ψ_0 dμ_k ≠ 0`, and no eigenmode `ψ_n` is a
constant. -/
theorem kernel_mode_overlap (hk : 0 < k) (X : Interval) {σ : ℕ → ℝ} {ψ}
    (h : EigenSeq (opK k X.a X.b) σ ψ) :
    ∫ y, ψ 0 y ∂mu k X ≠ 0 ∧ ∀ n, ¬ ∃ c : ℝ, ψ n =ᵐ[mu k X] fun _ => c := by
  have hμ := intervalMeasure_measK k X.pos X.lt
  have hS := sqKer_measK hk.le X.pos X.lt
  have hfin := hμ.finite
  change ∫ y, ψ 0 y ∂measK k X.a X.b ≠ 0 ∧ ∀ n, ¬ ∃ c : ℝ, ψ n =ᵐ[measK k X.a X.b] fun _ => c
  constructor
  · have h1 : ψ 0 =ᵐ[measK k X.a X.b] efun (measK k X.a X.b) (kerK k) (σ 0) (ψ 0) :=
      efun_ae hS (h.pos 0).ne' (h.eig 0)
    have hint : Integrable (ψ 0) (measK k X.a X.b) := (Lp.memLp (ψ 0)).integrable one_le_two
    have key : ¬ ψ 0 =ᵐ[measK k X.a X.b] 0 := fun h3 =>
      h.orth.ne_zero 0 ((Lp.eq_zero_iff_ae_eq_zero).2 h3)
    intro h0
    rcases ((opK_hierarchy hk X.pos X.lt h).2.2.2.1 0).of_zero with h2 | h2
    · refine key ((integral_eq_zero_iff_of_nonneg_ae ?_ hint).1 h0)
      filter_upwards [h1, hμ.ae_mem] with y h3 h4
      rw [h3]; exact (h2 y h4).le
    · have h5 := (integral_eq_zero_iff_of_nonneg_ae (f := fun y => -ψ 0 y) (by
        filter_upwards [h1, hμ.ae_mem] with y h3 h4
        rw [h3]; exact neg_nonneg.2 (h2 y h4).le) hint.neg).1 (by rw [integral_neg, h0, neg_zero])
      exact key (h5.mono fun y hy => neg_eq_zero.1 hy)
  · rintro n ⟨c, hc⟩
    have hc0 : c ≠ 0 := fun h0 => h.orth.ne_zero n ((Lp.eq_zero_iff_ae_eq_zero).2 (by
      filter_upwards [hc] with y hy
      rw [hy, h0]; rfl))
    -- the integral of the kernel over the interval would be a constant function
    have h1 : ∀ᵐ y ∂measK k X.a X.b, ∫ s, (y + s) ^ (-k) ∂measK k X.a X.b = σ n := by
      have h2 := opK_ae hk.le X.pos X.lt (ψ n)
      rw [h.eig] at h2
      filter_upwards [h2, Lp.coeFn_smul (σ n) (ψ n), hc] with y h3 h4 h5
      have h6 : ∫ s, (y + s) ^ (-k) * ψ n s ∂measK k X.a X.b =
          (∫ s, (y + s) ^ (-k) ∂measK k X.a X.b) * c := by
        rw [← integral_mul_const]
        exact integral_congr_ae (hc.mono fun s hs => by simp only [hs])
      rw [h4, h6, Pi.smul_apply, h5, smul_eq_mul] at h3
      exact (mul_right_cancel₀ hc0 h3).symm
    have hex : ∀ p q, X.a ≤ p → p < q → q ≤ X.b → ∃ y ∈ Ioo p q,
        ∫ s, (y + s) ^ (-k) ∂measK k X.a X.b = σ n := fun p q hp hpq hq => by
      by_contra hcon
      push Not at hcon
      exact hμ.pos p q hp hpq hq (measure_mono_null (fun y hy => hcon y hy) h1)
    obtain ⟨m, hm1, hm2⟩ := exists_between X.lt
    obtain ⟨y, hy, e1⟩ := hex X.a m le_rfl hm1 hm2.le
    obtain ⟨z, hz, e2⟩ := hex m X.b hm1.le hm2 le_rfl
    have hy0 : 0 < y := X.pos.trans hy.1
    have hyz : y < z := hy.2.trans hz.1
    have hcont : ∀ x, 0 < x → ContinuousOn (fun s => (x + s) ^ (-k)) (Icc X.a X.b) := fun x hx =>
      (continuousOn_const.add continuousOn_id).rpow_const fun s hs =>
        Or.inl (add_pos hx (X.pos.trans_le hs.1)).ne'
    have hi : ∀ x, 0 < x → Integrable (fun s => (x + s) ^ (-k)) (measK k X.a X.b) := fun x hx => by
      obtain ⟨C, hC⟩ := hμ.bound (hcont x hx)
      exact .of_bound (by fun_prop : Measurable fun s => (x + s) ^ (-k)).aestronglyMeasurable C hC
    have hlt : ∀ s ∈ Icc X.a X.b, (z + s) ^ (-k) < (y + s) ^ (-k) := fun s hs =>
      Real.rpow_lt_rpow_of_neg (add_pos hy0 (X.pos.trans_le hs.1)) (by linarith) (by linarith)
    have h7 := hμ.integral_pos ((hcont y hy0).sub (hcont z (hy0.trans hyz)))
      ((hi y hy0).sub (hi z (hy0.trans hyz)))
      (hμ.ae_mem.mono fun s hs => (sub_pos.2 (hlt s hs)).le) (left_mem_Icc.2 X.lt.le)
      (sub_pos.2 (hlt _ (left_mem_Icc.2 X.lt.le))).ne'
    rw [integral_sub' (hi y hy0) (hi z (hy0.trans hyz)), e1, e2, sub_self] at h7
    exact lt_irrefl _ h7

end

end Substrate
