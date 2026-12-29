/-
The spectrum of `-∂² + α²` on `[0, L]` with the Robin condition `v' = β v` at both ends.

The eigenvalues are `α² - β²` and `α² + n² π² / L²`, `n ≥ 1`, and each eigenspace is spanned by the
function `v_n`. The energy `∫ (v' - β v)²` is the sum of `(n² π² / L² + β²) c_n²` over the
coefficients `c_n` of `v`. The domain consists of the functions with `∑ (λ_n c_n)² < ∞`, so the
operator is self-adjoint and is the operator of multiplication by `λ_n` in the eigenbasis. For every
real `λ` that is not an eigenvalue, `(H - λ) v = f` has exactly one solution for each `f` in `L²`.

The papers find the eigenvalues by solving the differential equation. Here they are read off from
the completeness of the functions `v_n`.
-/
import RecencyOperator.Robin

namespace RecencyOperator

open Real Set MeasureTheory

variable {α β L : ℝ} {v v' : ℝ → ℝ}

/-- The coefficient of `f` on the normalized eigenfunction number `n`. -/
noncomputable def rcoeff (β L : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ := ∫ t, f t * nmode β L n t ∂lebI L

lemma rcoeff_congr {f g : ℝ → ℝ} (h : f =ᵐ[lebI L] g) (n : ℕ) : rcoeff β L f n = rcoeff β L g n :=
  integral_congr_ae (h.mono fun t ht => by simp only [ht])

lemma rcoeff_add_const_mul (hL : 0 < L) {f g : ℝ → ℝ} (hf : MemLp f 2 (lebI L))
    (hg : MemLp g 2 (lebI L)) (c : ℝ) (n : ℕ) :
    rcoeff β L (fun t => f t + c * g t) n = rcoeff β L f n + c * rcoeff β L g n := by
  have hn := (isL2Basis_nmode β hL).memLp n
  have e : ∀ t, (f t + c * g t) * nmode β L n t =
      f t * nmode β L n t + c * (g t * nmode β L n t) := fun t => by ring
  simp only [rcoeff]
  simp_rw [e]
  rw [integral_add (integrable_mul hf hn) ((integrable_mul hg hn).const_mul c), integral_const_mul]

lemma rcoeff_nmode (hL : 0 < L) (m n : ℕ) :
    rcoeff β L (nmode β L m) n = if m = n then 1 else 0 := (isL2Basis_nmode β hL).ortho m n

/-- The normalized eigenfunctions lie in the domain. -/
lemma robinDom_nmode (β : ℝ) (hL : 0 < L) (n : ℕ) : ∃ w', RobinDom β L (nmode β L n) w' ∧
    ∀ (α : ℝ), ∀ᵐ t ∂lebI L, schrod α (nmode β L n) w' t = eig α β L n * nmode β L n t := by
  set c := (√(∫ s in 0..L, mode β L n s ^ 2))⁻¹ with hc
  have h0 : RobinDom β L (fun _ => 0) (fun _ => 0) :=
    ⟨fun t _ => hasDerivWithinAt_const _ _ _, ac_of_hasDerivAt hL.le (f' := fun _ => 0)
      (fun t => hasDerivAt_const _ _) continuous_const, by simp, by simp, by simp⟩
  have h1 := h0.add_const_mul (robinDom_mode β hL n) c
  have e : nmode β L n = fun t => 0 + c * mode β L n t :=
    funext fun t => by rw [nmode_eq, zero_add]
  refine ⟨_, e ▸ h1, fun α => ?_⟩
  filter_upwards [h0.schrod_add_const_mul hL.le (robinDom_mode β hL n) α c] with t ht
  rw [e, ht, schrod_mode α β hL]
  simp [schrod]; ring

/-- The operator multiplies the coefficient of mode `n` by `λ_n`. -/
theorem RobinDom.rcoeff_schrod (hL : 0 < L) (h : RobinDom β L v v') (α : ℝ) (n : ℕ) :
    rcoeff β L (schrod α v v') n = eig α β L n * rcoeff β L v n := by
  obtain ⟨w', hw, hs⟩ := robinDom_nmode β hL n
  rw [rcoeff, h.symm hL.le hw α, rcoeff, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hs α] with t ht
  rw [ht]; ring

/-! ### The energy -/

lemma sq_integral_mul_nsin (hL : 0 < L) (hv : AbsolutelyContinuousOnInterval v 0 L) (n : ℕ) :
    (∫ t, (deriv v t - β * v t) * nsin L n t ∂lebI L) ^ 2 =
      eig β β L (n + 1) * rcoeff β L v (n + 1) ^ 2 := by
  have h1 := integral_mul_freq_eq β hL hv n
  have e : ∀ t, (deriv v t - β * v t) * nsin L n t =
      √(2 / L) * ((deriv v t - β * v t) * sin (freq L (n + 1) * t)) := fun t => by
    rw [nsin]; ring
  simp_rw [e]
  have hN := integral_mode_sq β hL (Nat.succ_ne_zero n)
  have hN0 := integral_mode_sq_pos β hL (n + 1)
  rw [integral_const_mul, h1, rcoeff, integral_mul_nmode, mul_pow, mul_pow, mul_pow,
    sq_sqrt (by positivity), inv_pow, sq_sqrt hN0.le, hN]
  simp only [eig, freq, Nat.succ_eq_add_one]
  have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have := pi_pos
  field_simp
  ring

/-- The energy of `v ∈ H¹(0, L)` is the sum of the eigenvalues times the squared coefficients. No
boundary condition is needed. The eigenvalues here are those for `α = β`, so `λ_0 = 0`. -/
theorem hasSum_energy (hL : 0 < L) (hv : AbsolutelyContinuousOnInterval v 0 L)
    (hd : MemLp (deriv v) 2 (lebI L)) :
    HasSum (fun n => eig β β L n * rcoeff β L v n ^ 2)
      (∫ t, (deriv v t - β * v t) ^ 2 ∂lebI L) := by
  have h1 := (isL2Basis_nsin hL).hasSum_sq (hd.sub ((ac_memLp hL.le hv).const_mul β))
  simp only [Pi.sub_apply, sq_integral_mul_nsin hL hv] at h1
  have h2 := (hasSum_nat_add_iff (f := fun n => eig β β L n * rcoeff β L v n ^ 2) 1).1 h1
  simpa [eig] using h2

/-- The quadratic form of the operator: `⟨H v, v⟩ = ∫ (v' - β v)² + (α² - β²) ∫ v²`. -/
theorem RobinDom.integral_schrod_mul_self (hL : 0 < L) (h : RobinDom β L v v') (α : ℝ) :
    ∫ t, schrod α v v' t * v t ∂lebI L =
      ∫ t, (v' t - β * v t) ^ 2 ∂lebI L + (α ^ 2 - β ^ 2) * ∫ t, v t ^ 2 ∂lebI L := by
  have hv := h.ac_fun hL.le
  have hv2 := h.memLp hL.le
  have hvd : MemLp (deriv v) 2 (lebI L) :=
    (ac_memLp hL.le h.ac).ae_eq ((ae_deriv_eq h.hasDeriv).mono fun t ht => ht.symm)
  have h1 := (hasSum_energy (β := β) hL hv hvd).add
    (((isL2Basis_nmode β hL).hasSum_sq hv2).mul_left (α ^ 2 - β ^ 2))
  have h2 := (isL2Basis_nmode β hL).hasSum_mul (h.memLp_schrod hL.le α) hv2
  have e : ∫ t, (deriv v t - β * v t) ^ 2 ∂lebI L = ∫ t, (v' t - β * v t) ^ 2 ∂lebI L :=
    integral_congr_ae ((ae_deriv_eq h.hasDeriv).mono fun t ht => by simp only [ht])
  rw [e] at h1
  refine h2.unique (h1.congr_fun fun n => ?_)
  have := h.rcoeff_schrod hL α n
  simp only [rcoeff] at this ⊢
  rw [this]
  cases n <;> simp only [eig] <;> ring

/-! ### The eigenvalues -/

/-- An eigenfunction for `λ` has no coefficient on the modes with a different eigenvalue. -/
lemma RobinDom.rcoeff_eq_zero (hL : 0 < L) (h : RobinDom β L v v') {l : ℝ}
    (he : ∀ᵐ t ∂lebI L, schrod α v v' t = l * v t) {n : ℕ} (hn : eig α β L n ≠ l) :
    rcoeff β L v n = 0 := by
  have h1 := h.rcoeff_schrod hL α n
  rw [rcoeff_congr he] at h1
  have h2 : rcoeff β L (fun t => l * v t) n = l * rcoeff β L v n := by
    simp only [rcoeff, mul_assoc, integral_const_mul]
  rw [h2] at h1
  exact (mul_eq_zero.1 (by linear_combination h1 :
    (l - eig α β L n) * rcoeff β L v n = 0)).resolve_left (sub_ne_zero.2 hn.symm)

/-- Each eigenspace is one-dimensional: an eigenfunction for `λ_n` is a multiple of `v_n`. -/
theorem eigenspace (hL : 0 < L) (h : RobinDom β L v v') {n : ℕ}
    (he : ∀ᵐ t ∂lebI L, schrod α v v' t = eig α β L n * v t) :
    ∃ a : ℝ, ∀ t ∈ Icc 0 L, v t = a * mode β L n t := by
  set c := rcoeff β L v n with hc
  have hb := isL2Basis_nmode β hL
  have hv := h.memLp hL.le
  have h1 : (fun t => v t + (-c) * nmode β L n t) =ᵐ[lebI L] 0 := by
    refine hb.complete _ (hv.add ((hb.memLp n).const_mul _)) fun m => ?_
    have h2 := rcoeff_add_const_mul (β := β) hL hv (hb.memLp n) (-c) m
    rw [rcoeff_nmode hL] at h2
    refine h2.trans ?_
    by_cases hmn : n = m
    · subst hmn; simp [hc]
    · rw [h.rcoeff_eq_zero hL he fun h3 => hmn ((eig_strictMono α β hL).injective h3).symm]
      simp [hmn]
  have h2 := eqOn_zero_of_ae hL
    (h.continuousOn.add ((continuous_nmode β L n).continuousOn.const_mul _)) h1
  refine ⟨c * (√(∫ s in 0..L, mode β L n s ^ 2))⁻¹, fun t ht => ?_⟩
  have h3 : v t + -c * nmode β L n t = 0 := h2 t ht
  rw [nmode_eq] at h3
  linear_combination h3

/-- The eigenvalues of `-∂² + α²` on `[0, L]` with `v' = β v` at both ends are exactly `α² - β²` and
`α² + n² π² / L²`, `n ≥ 1`. -/
theorem eigen_iff (hL : 0 < L) (α β l : ℝ) :
    (∃ v v', RobinDom β L v v' ∧ (∃ t ∈ Icc 0 L, v t ≠ 0) ∧
      ∀ᵐ t ∂lebI L, schrod α v v' t = l * v t) ↔ ∃ n, l = eig α β L n := by
  constructor
  · rintro ⟨v, v', h, ⟨t, ht, hne⟩, he⟩
    by_contra hcon
    push Not at hcon
    have h1 := (isL2Basis_nmode β hL).complete v (h.memLp hL.le) fun n =>
      h.rcoeff_eq_zero hL he (hcon n).symm
    exact hne (eqOn_zero_of_ae hL h.continuousOn h1 t ht)
  · rintro ⟨n, rfl⟩
    refine ⟨_, _, robinDom_mode β hL n, ⟨0, ⟨le_rfl, hL.le⟩, ?_⟩,
      .of_forall (schrod_mode α β hL n)⟩
    cases n <;> simp [mode]

lemma eq_zero_of_rotation {x a b p q : ℝ} (h1 : x * a = p * a - q * b)
    (h2 : x * b = q * a + p * b) (h : q ≠ 0 ∨ x ≠ p) : a = 0 ∧ b = 0 := by
  have h3 : ((x - p) ^ 2 + q ^ 2) * a = 0 := by linear_combination (x - p) * h1 - q * h2
  have h4 : ((x - p) ^ 2 + q ^ 2) * b = 0 := by linear_combination (x - p) * h2 + q * h1
  have h5 : (x - p) ^ 2 + q ^ 2 ≠ 0 := by
    rcases h with h | h
    · positivity
    · have := sub_ne_zero.2 h; positivity
  exact ⟨(mul_eq_zero.1 h3).resolve_left h5, (mul_eq_zero.1 h4).resolve_left h5⟩

/-- There are no other complex eigenvalues. Let `v + i w` be a complex-valued function of the domain
that is not zero, with `H (v + i w) = (p + i q) (v + i w)`, written out in real and imaginary parts.
Then `q = 0` and `p` is one of the `λ_n`. -/
theorem eigen_complex (hL : 0 < L) (α β : ℝ) {p q : ℝ} {w w' : ℝ → ℝ} (hv : RobinDom β L v v')
    (hw : RobinDom β L w w') (hne : ∃ t ∈ Icc 0 L, v t ≠ 0 ∨ w t ≠ 0)
    (h1 : ∀ᵐ t ∂lebI L, schrod α v v' t = p * v t - q * w t)
    (h2 : ∀ᵐ t ∂lebI L, schrod α w w' t = q * v t + p * w t) :
    q = 0 ∧ ∃ n, p = eig α β L n := by
  by_contra hcon
  have hcon' : ∀ n, q ≠ 0 ∨ eig α β L n ≠ p := fun n => by
    by_contra h
    push Not at h
    exact hcon ⟨h.1, n, h.2.symm⟩
  have hb := isL2Basis_nmode β hL
  have mv := hv.memLp hL.le
  have mw := hw.memLp hL.le
  have key : ∀ n, rcoeff β L v n = 0 ∧ rcoeff β L w n = 0 := fun n => by
    refine eq_zero_of_rotation ?_ ?_ (hcon' n)
    · rw [← hv.rcoeff_schrod hL α, rcoeff_congr (h1.mono fun t ht => (by rw [ht]; ring :
        schrod α v v' t = p * v t + -q * w t)), rcoeff_add_const_mul hL (mv.const_mul p) mw]
      simp only [rcoeff, mul_assoc, integral_const_mul]; ring
    · rw [← hw.rcoeff_schrod hL α, rcoeff_congr h2,
        rcoeff_add_const_mul hL (mv.const_mul q) mw]
      simp only [rcoeff, mul_assoc, integral_const_mul]
  obtain ⟨t, ht, h3⟩ := hne
  have h4 := eqOn_zero_of_ae hL hv.continuousOn (hb.complete v mv fun n => (key n).1) t ht
  have h5 := eqOn_zero_of_ae hL hw.continuousOn (hb.complete w mw fun n => (key n).2) t ht
  exact h3.elim (fun h => h h4) (fun h => h h5)

/-! ### The equation `(H - λ) v = f` -/

/-- For `f ⟂ v_0` the equation `H v = λ_0 v + f` has a solution. -/
lemma exists_solution_zero (α β : ℝ) (hL : 0 < L) {f : ℝ → ℝ} (hf : MemLp f 2 (lebI L))
    (h0 : rcoeff β L f 0 = 0) : ∃ v v', RobinDom β L v v' ∧
      ∀ᵐ t ∂lebI L, schrod α v v' t = eig α β L 0 * v t + f t := by
  obtain ⟨g, hg, g0, gL, hd⟩ := exists_primitive β hL hf (integral_mul_mode_eq_zero hL h0)
  have hgc : ContinuousOn g (Icc 0 L) := by simpa [uIcc_of_le hL.le] using hg.continuousOn
  have hE : ∀ (b t : ℝ), HasDerivAt (fun t => exp (b * t)) (b * exp (b * t)) t := fun b t => by
    have := ((hasDerivAt_id t).const_mul b).exp
    convert! this using 1; simp only [id]; ring
  have hc : ContinuousOn (fun s => exp (-β * s) * g s) (Icc 0 L) := by fun_prop
  set v : ℝ → ℝ := fun t => exp (β * t) * -∫ s in 0..t, exp (-β * s) * g s with hv
  have h1 : ∀ t ∈ Icc 0 L, HasDerivWithinAt v (β * v t - g t) (Icc 0 L) t := fun t ht => by
    have h2 : HasDerivWithinAt (fun u => ∫ s in 0..u, exp (-β * s) * g s) (exp (-β * t) * g t)
        (Icc 0 L) t := by
      have hint : IntervalIntegrable (fun s => exp (-β * s) * g s) volume 0 t := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ht.1]
        exact hc.mono (Icc_subset_Icc_right ht.2)
      have : Fact (t ∈ Icc 0 L) := ⟨ht⟩
      exact intervalIntegral.integral_hasDerivWithinAt_right hint
        (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
    have h3 := (hE β t).hasDerivWithinAt (s := Icc 0 L) |>.mul h2.neg
    convert! h3 using 1
    have : exp (β * t) * exp (-β * t) = 1 := by rw [← exp_add]; simp
    simp only [hv, Pi.neg_apply]
    linear_combination g t * this
  have h2 : AbsolutelyContinuousOnInterval v 0 L :=
    ac_of_hasDerivWithinAt hL.le h1 ((continuousOn_const.mul fun t ht =>
      (h1 t ht).continuousWithinAt).sub hgc)
  have h3 : ∀ᵐ t ∂lebI L, deriv (fun t => β * v t - g t) t =
      β * (β * v t - g t) - (f t - β * g t) := by
    filter_upwards [hd, ae_mem_Ioo 0 L] with t ht ht'
    exact (((hasDerivAt_of_mem_Ioo h1 ht').const_mul β).sub ht).deriv
  refine ⟨v, fun t => β * v t - g t, ⟨h1, (h2.const_mul β).sub hg, ?_, by simp [g0], by simp [gL]⟩,
    ?_⟩
  · refine MemLp.ae_eq (h3.mono fun t ht => ht.symm) ?_
    have hv2 := ac_memLp hL.le h2
    have hg2 := ac_memLp hL.le hg
    exact (((hv2.const_mul β).sub hg2).const_mul β).sub (hf.sub (hg2.const_mul β))
  · filter_upwards [h3] with t ht
    rw [schrod, ht, eig]; ring

/-- The domain in terms of coefficients: a square-integrable function agrees almost everywhere with
a function of the domain exactly when `∑ (λ_n c_n)² < ∞`. -/
theorem mem_dom_iff (hL : 0 < L) (α β : ℝ) {f : ℝ → ℝ} (hf : MemLp f 2 (lebI L)) :
    (∃ v v', RobinDom β L v v' ∧ f =ᵐ[lebI L] v) ↔
      Summable fun n => (eig α β L n * rcoeff β L f n) ^ 2 := by
  have hb := isL2Basis_nmode β hL
  constructor
  · rintro ⟨v, v', h, he⟩
    refine (hb.hasSum_sq (h.memLp_schrod hL.le α)).summable.congr fun n => ?_
    rw [rcoeff_congr he, ← h.rcoeff_schrod hL α n]; rfl
  · intro hs
    -- `u` has the coefficients `(λ_n - λ_0) c_n`
    have hs2 : Summable fun n => ((eig α β L n - eig α β L 0) * rcoeff β L f n) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
        ((hs.mul_left 2).add ((hb.hasSum_sq hf).summable.mul_left (2 * eig α β L 0 ^ 2)))
      change _ ≤ 2 * (eig α β L n * rcoeff β L f n) ^ 2 +
        2 * eig α β L 0 ^ 2 * rcoeff β L f n ^ 2
      nlinarith [sq_nonneg (eig α β L n * rcoeff β L f n + eig α β L 0 * rcoeff β L f n)]
    obtain ⟨u, hu, hc⟩ := hb.exists_coeff hs2
    have hc' : ∀ n, rcoeff β L u n = (eig α β L n - eig α β L 0) * rcoeff β L f n := hc
    obtain ⟨v, v', h, he⟩ := exists_solution_zero α β hL hu (by rw [hc']; ring)
    obtain ⟨w', hw, -⟩ := robinDom_nmode β hL 0
    have hv := h.memLp hL.le
    have h1 := h.add_const_mul hw (rcoeff β L f 0 - rcoeff β L v 0)
    refine ⟨_, _, h1, hb.ae_eq hf (h1.memLp hL.le) fun n => ?_⟩
    change rcoeff β L f n = rcoeff β L _ n
    rw [rcoeff_add_const_mul hL hv (hb.memLp 0), rcoeff_nmode hL]
    have h2 := h.rcoeff_schrod hL α n
    have h3 : rcoeff β L (fun t => u t + eig α β L 0 * v t) n =
        rcoeff β L u n + eig α β L 0 * rcoeff β L v n := rcoeff_add_const_mul hL hu hv _ n
    rw [rcoeff_congr (g := fun t => u t + eig α β L 0 * v t)
      (he.mono fun t ht => by rw [ht, add_comm]), h3, hc'] at h2
    rcases n with _ | n
    · simp
    · have h4 : eig α β L (n + 1) - eig α β L 0 ≠ 0 :=
        (sub_pos.2 (eig_strictMono α β hL n.succ_pos)).ne'
      have h5 := mul_left_cancel₀ h4 (by linear_combination h2 :
        (eig α β L (n + 1) - eig α β L 0) * rcoeff β L f (n + 1) =
          (eig α β L (n + 1) - eig α β L 0) * rcoeff β L v (n + 1))
      simp [h5]

/-- The operator is self-adjoint: if `⟨H v, w⟩ = ⟨v, u⟩` for every `v` in the domain, then `w` lies
in the domain and `H w = u`. -/
theorem selfAdjoint (hL : 0 < L) (α β : ℝ) {w u : ℝ → ℝ} (hw : MemLp w 2 (lebI L))
    (hu : MemLp u 2 (lebI L)) (h : ∀ v v', RobinDom β L v v' →
      ∫ t, schrod α v v' t * w t ∂lebI L = ∫ t, v t * u t ∂lebI L) :
    ∃ v v', RobinDom β L v v' ∧ w =ᵐ[lebI L] v ∧ schrod α v v' =ᵐ[lebI L] u := by
  have hb := isL2Basis_nmode β hL
  have h1 : ∀ n, eig α β L n * rcoeff β L w n = rcoeff β L u n := fun n => by
    obtain ⟨w', hw', hs⟩ := robinDom_nmode β hL n
    have h2 := h _ _ hw'
    rw [rcoeff, rcoeff, ← integral_const_mul]
    refine Eq.trans (integral_congr_ae ?_) (h2.trans (integral_congr_ae ?_))
    · filter_upwards [hs α] with t ht
      rw [ht]; ring
    · exact .of_forall fun t => mul_comm _ _
  obtain ⟨v, v', h2, h3⟩ := (mem_dom_iff hL α β hw).2 (by
    simp_rw [h1]; exact (hb.hasSum_sq hu).summable)
  refine ⟨v, v', h2, h3, hb.ae_eq (h2.memLp_schrod hL.le α) hu fun n => ?_⟩
  change rcoeff β L _ n = rcoeff β L u n
  rw [h2.rcoeff_schrod hL, ← h1, rcoeff_congr h3]

/-- For every real `λ` that is not an eigenvalue, `(H - λ) v = f` has a solution in the domain for
each `f` in `L²`. If `λ` has distance at least `δ > 0` from the eigenvalues, every solution
satisfies `‖v‖ ≤ ‖f‖ / δ`, so there is exactly one. With `eigen_iff` this says that the real
spectrum is the set of eigenvalues. -/
theorem resolvent (hL : 0 < L) (α β : ℝ) {l δ : ℝ} (hδ : 0 < δ) (hl : ∀ n, δ ≤ |eig α β L n - l|)
    {f : ℝ → ℝ} (hf : MemLp f 2 (lebI L)) :
    (∃ v v', RobinDom β L v v' ∧ ∀ᵐ t ∂lebI L, schrod α v v' t - l * v t = f t) ∧
    ∀ v v', RobinDom β L v v' → (∀ᵐ t ∂lebI L, schrod α v v' t - l * v t = f t) →
      ∫ t, v t ^ 2 ∂lebI L ≤ (∫ t, f t ^ 2 ∂lebI L) / δ ^ 2 := by
  have hb := isL2Basis_nmode β hL
  have h0 : ∀ n, eig α β L n - l ≠ 0 := fun n h => by
    have := hl n; rw [h, abs_zero] at this; linarith
  have hsq : ∀ n, δ ^ 2 ≤ (eig α β L n - l) ^ 2 := fun n => by
    rw [← sq_abs (eig α β L n - l)]; exact pow_le_pow_left₀ hδ.le (hl n) 2
  have hcoeff : ∀ {v v'}, RobinDom β L v v' → ∀ n,
      rcoeff β L (fun t => schrod α v v' t + (-l) * v t) n =
        (eig α β L n - l) * rcoeff β L v n := fun {v v'} h n => by
    rw [rcoeff_add_const_mul hL (h.memLp_schrod hL.le α) (h.memLp hL.le), h.rcoeff_schrod hL]
    ring
  have hfs := (hb.hasSum_sq hf).summable
  constructor
  · have hs : Summable fun n => (rcoeff β L f n / (eig α β L n - l)) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
        (hfs.mul_left (1 / δ ^ 2))
      rw [div_pow, div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (hsq n))
        (sq_nonneg _)
    obtain ⟨u, hu, hc⟩ := hb.exists_coeff hs
    have hc' : ∀ n, rcoeff β L u n = rcoeff β L f n / (eig α β L n - l) := hc
    have e : ∀ n, eig α β L n * rcoeff β L u n = rcoeff β L f n + l * rcoeff β L u n := fun n => by
      rw [hc']; have := h0 n; field_simp; ring
    obtain ⟨v, v', h, he⟩ := (mem_dom_iff hL α β hu).2 (by
      have h1 := (hb.hasSum_sq (hf.add (hu.const_mul l))).summable
      refine h1.congr fun n => ?_
      rw [e, ← rcoeff_add_const_mul hL hf hu]; rfl)
    refine ⟨v, v', h, ?_⟩
    have h1 := hb.ae_eq ((h.memLp_schrod hL.le α).add ((h.memLp hL.le).const_mul (-l))) hf
      fun n => by
        change rcoeff β L (fun t => schrod α v v' t + (-l) * v t) n = rcoeff β L f n
        rw [hcoeff h, ← rcoeff_congr he, hc', mul_div_cancel₀ _ (h0 n)]
    filter_upwards [h1] with t ht
    rw [← ht]; simp only [Pi.add_apply]; ring
  · intro v v' h he
    have h1 : ∀ n, rcoeff β L f n = (eig α β L n - l) * rcoeff β L v n := fun n => by
      rw [← hcoeff h]
      exact rcoeff_congr (he.mono fun t ht => by rw [← ht]; ring) n
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine hasSum_le (fun n => ?_) ((hb.hasSum_sq (h.memLp hL.le)).mul_left (δ ^ 2))
      (hb.hasSum_sq hf)
    change δ ^ 2 * rcoeff β L v n ^ 2 ≤ rcoeff β L f n ^ 2
    rw [h1, mul_pow]
    exact mul_le_mul_of_nonneg_right (hsq n) (sq_nonneg _)

/-- A real number that is not an eigenvalue has a positive distance from the eigenvalues, so
`resolvent` applies to it. -/
lemma exists_dist (hL : 0 < L) (α β : ℝ) {l : ℝ} (hl : ∀ n, eig α β L n ≠ l) :
    ∃ δ > 0, ∀ n, δ ≤ |eig α β L n - l| := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((tendsto_eig α β hL).eventually_ge_atTop (l + 1))
  obtain ⟨m, -, hm⟩ := (Finset.range (N + 1)).exists_min_image (fun n => |eig α β L n - l|)
    ⟨0, by simp⟩
  refine ⟨min 1 |eig α β L m - l|, lt_min one_pos (abs_pos.2 (sub_ne_zero.2 (hl m))), fun n => ?_⟩
  by_cases hn : n < N + 1
  · exact (min_le_right _ _).trans (hm n (Finset.mem_range.2 hn))
  · refine (min_le_left _ _).trans (le_trans ?_ (le_abs_self _))
    linarith [hN n (by omega)]

end RecencyOperator
