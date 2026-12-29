/-
The recency operator `L_k` on `[ε, Y]` with Neumann conditions as an operator on `L²(y^{k-2} dy)`:
its domain in terms of coefficients, self-adjointness, the equation `L_k u - λ u = f` for `λ`
outside the list of eigenvalues, complex eigenvalues, and the flow `e^{-s L_k}`.

The first four are the statements of `Spectrum.lean` carried back to the variable `y`.
-/
import RecencyOperator.Gap

namespace RecencyOperator

open Real Set MeasureTheory

section

variable {k ε Y : ℝ}

/-- The change of variables respects equality almost everywhere. -/
lemma liou_ae_iff (hε : 0 < ε) (hY : ε < Y) {f g : ℝ → ℝ} :
    liou k ε f =ᵐ[lebI (log (Y / ε))] liou k ε g ↔ f =ᵐ[volume.restrict (Ioc ε Y)] g := by
  rw [Filter.EventuallyEq, Filter.EventuallyEq, ← ae_muP_iff (k := k) hε, muP_eq hε hY,
    ae_muOn hε measurableSet_Ioc]
  refine Filter.eventually_congr (.of_forall fun t => ?_)
  rw [liou, liou]
  exact mul_right_inj' (rpow_pos_of_pos (dil_pos hε t) _).ne'

lemma memLp_muP_iff (hε : 0 < ε) (hY : ε < Y) {f : ℝ → ℝ} :
    MemLp f 2 (muP k ε Y) ↔ MemLp (liou k ε f) 2 (lebI (log (Y / ε))) := by
  rw [muP_eq hε hY, memLp_liou hε measurableSet_Ioc]

lemma pip_eq_liou (hε : 0 < ε) (hY : ε < Y) (f g : ℝ → ℝ) :
    pip k ε Y f g = ∫ t, liou k ε f t * liou k ε g t ∂lebI (log (Y / ε)) := by
  rw [pip_eq hε hY, muP_eq hε hY, integral_liou_mul_liou hε measurableSet_Ioc]

/-- **The domain of `L_k` in terms of coefficients.** A function in `L²(y^{k-2} dy)` agrees almost
everywhere with a function of the domain exactly when `∑ (λ_n c_n)² < ∞`. -/
theorem mem_recencyDom_iff (hε : 0 < ε) (hY : ε < Y) {f : ℝ → ℝ} (hf : MemLp f 2 (muP k ε Y)) :
    (∃ u u', RecencyDom k ε Y u u' ∧ f =ᵐ[volume.restrict (Ioc ε Y)] u) ↔
      Summable fun n => (lam k (log (Y / ε)) n * pip k ε Y f (phi k ε Y n)) ^ 2 := by
  simp_rw [pip_phi hε hY]
  refine Iff.trans ?_ (mem_dom_iff (span_pos hε hY) (shift k) (shift k)
    ((memLp_muP_iff hε hY).1 hf))
  constructor
  · rintro ⟨u, u', h, he⟩
    exact ⟨_, _, (recencyDom_iff hε hY).1 h, (liou_ae_iff hε hY).2 he⟩
  · rintro ⟨v, v', h, he⟩
    obtain ⟨u', hu, -⟩ := exists_recencyDom (k := k) hε hY h
    refine ⟨_, u', hu, (liou_ae_iff (k := k) hε hY).1 ?_⟩
    rwa [liou_linv hε]

/-- **`L_k` with Neumann conditions is self-adjoint.** It is symmetric by `RecencyDom.symm`. And if
`⟨L_k u, w⟩ = ⟨u, g⟩` for every `u` in the domain, then `w` agrees almost everywhere with a function
of the domain, and `L_k w = g`. -/
theorem recency_selfAdjoint (hε : 0 < ε) (hY : ε < Y) {w g : ℝ → ℝ} (hw : MemLp w 2 (muP k ε Y))
    (hg : MemLp g 2 (muP k ε Y))
    (h : ∀ u u', RecencyDom k ε Y u u' → pip k ε Y (recencyOp k u') w = pip k ε Y u g) :
    ∃ u u', RecencyDom k ε Y u u' ∧ w =ᵐ[volume.restrict (Ioc ε Y)] u ∧
      recencyOp k u' =ᵐ[volume.restrict (Ioc ε Y)] g := by
  obtain ⟨v, v', h1, h2, h3⟩ := selfAdjoint (span_pos hε hY) (shift k) (shift k)
    ((memLp_muP_iff hε hY).1 hw) ((memLp_muP_iff hε hY).1 hg) fun v v' hv => by
      obtain ⟨u', hu, he⟩ := exists_recencyDom (k := k) hε hY hv
      have h1 := h _ _ hu
      rw [pip_eq_liou hε hY, pip_eq_liou hε hY, liou_linv hε] at h1
      rw [← h1]
      refine integral_congr_ae ?_
      filter_upwards [hu.liou_op hε hY] with t ht
      rw [ht, he, liou_linv hε]
  obtain ⟨u', hu, he⟩ := exists_recencyDom (k := k) hε hY h1
  refine ⟨_, u', hu, (liou_ae_iff (k := k) hε hY).1 ?_, (liou_ae_iff (k := k) hε hY).1 ?_⟩
  · rwa [liou_linv hε]
  · filter_upwards [hu.liou_op hε hY, h3] with t h4 h5
    rw [h4, he, liou_linv hε, h5]

/-- **The equation `L_k u - λ u = f`.** Let `λ` have distance at least `δ > 0` from the eigenvalues.
Then the equation has a solution in the domain for every `f` in `L²(y^{k-2} dy)`, and every solution
satisfies `‖u‖ ≤ ‖f‖ / δ`. There is only one solution by `recency_unique`, and `δ` exists by
`recency_exists_dist`, so no real number outside the list of eigenvalues lies in the spectrum. -/
theorem recency_resolvent (hε : 0 < ε) (hY : ε < Y) {l δ : ℝ} (hδ : 0 < δ)
    (hl : ∀ n, δ ≤ |lam k (log (Y / ε)) n - l|) {f : ℝ → ℝ} (hf : MemLp f 2 (muP k ε Y)) :
    (∃ u u', RecencyDom k ε Y u u' ∧
      ∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k u' y - l * u y = f y) ∧
    ∀ u u', RecencyDom k ε Y u u' →
      (∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k u' y - l * u y = f y) →
      pip k ε Y u u ≤ pip k ε Y f f / δ ^ 2 := by
  obtain ⟨⟨v, v', h1, h2⟩, h3⟩ := resolvent (span_pos hε hY) (shift k) (shift k) hδ hl
    ((memLp_muP_iff hε hY).1 hf)
  have key : ∀ {u u' : ℝ → ℝ}, RecencyDom k ε Y u u' →
      ((∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k u' y - l * u y = f y) ↔
        ∀ᵐ t ∂lebI (log (Y / ε)), schrod (shift k) (liou k ε u) (dliou k ε u u') t -
          l * liou k ε u t = liou k ε f t) := fun {u u'} hu => by
    have h4 := liou_ae_iff (k := k) hε hY (f := fun y => recencyOp k u' y - l * u y) (g := f)
    refine Iff.trans h4.symm (Filter.eventually_congr ?_)
    filter_upwards [hu.liou_op hε hY] with t ht
    rw [← ht]; simp only [liou]
    rw [show dil ε t ^ shift k * (recencyOp k u' (dil ε t) - l * u (dil ε t)) =
      dil ε t ^ shift k * recencyOp k u' (dil ε t) - l * (dil ε t ^ shift k * u (dil ε t)) by ring]
  constructor
  · obtain ⟨u', hu, he⟩ := exists_recencyDom (k := k) hε hY h1
    refine ⟨_, u', hu, (key hu).2 ?_⟩
    rwa [he, liou_linv hε]
  · intro u u' hu he
    have h5 := h3 _ _ ((recencyDom_iff hε hY).1 hu) ((key hu).1 he)
    rw [pip_eq_liou hε hY, pip_eq_liou hε hY]
    simp_rw [← sq]
    exact h5

/-- The domain of `L_k` is a linear space. -/
lemma RecencyDom.add_const_mul (hε : 0 < ε) (hY : ε < Y) {u u' w w' : ℝ → ℝ}
    (h : RecencyDom k ε Y u u') (h2 : RecencyDom k ε Y w w') (c : ℝ) :
    RecencyDom k ε Y (fun y => u y + c * w y) (fun y => u' y + c * w' y) := by
  have h3 := ((recencyDom_iff hε hY).1 h).add_const_mul ((recencyDom_iff hε hY).1 h2) c
  rw [recencyDom_iff hε hY]
  convert! h3 using 1 <;> funext t <;> simp only [liou, dliou] <;> ring

/-- `L_k` is linear on its domain. -/
lemma recencyOp_add_const_mul (hY : ε < Y) {u u' w w' : ℝ → ℝ} (h : RecencyDom k ε Y u u')
    (h2 : RecencyDom k ε Y w w') (c : ℝ) :
    ∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k (fun y => u' y + c * w' y) y =
      recencyOp k u' y + c * recencyOp k w' y := by
  filter_upwards [ae_hasDerivAt hY.le h.ac, ae_hasDerivAt hY.le h2.ac] with y h3 h4
  have h5 := (h3.add (h4.const_mul c)).deriv
  have h6 : deriv (fun z => z ^ k * (u' z + c * w' z)) y =
      deriv (fun z => z ^ k * u' z) y + c * deriv (fun z => z ^ k * w' z) y := by
    rw [← h5]; congr 1; funext z; simp only [Pi.add_apply]; ring
  rw [recencyOp, recencyOp, recencyOp, h6]; ring

/-- If `λ` is not an eigenvalue, the equation `L_k u - λ u = f` has at most one solution. -/
theorem recency_unique (hε : 0 < ε) (hY : ε < Y) {l : ℝ}
    (hl : ∀ n, lam k (log (Y / ε)) n ≠ l) {f u u' w w' : ℝ → ℝ}
    (hu : RecencyDom k ε Y u u') (hw : RecencyDom k ε Y w w')
    (h1 : ∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k u' y - l * u y = f y)
    (h2 : ∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k w' y - l * w y = f y) :
    ∀ y ∈ Icc ε Y, u y = w y := by
  intro y hy
  by_contra hne
  have h3 := hu.add_const_mul hε hY hw (-1)
  obtain ⟨n, hn⟩ := (recency_eigen_iff hε hY l).1 ⟨_, _, h3, ⟨y, hy, fun h => hne (by
    linarith)⟩, by
    filter_upwards [recencyOp_add_const_mul hY hu hw (-1), h1, h2] with z h4 h5 h6
    rw [h4]; linear_combination h5 - h6⟩
  exact hl n hn.symm

/-- A real number that is not an eigenvalue has a positive distance from the eigenvalues, so
`recency_resolvent` applies to it. -/
lemma recency_exists_dist (hε : 0 < ε) (hY : ε < Y) {l : ℝ}
    (hl : ∀ n, lam k (log (Y / ε)) n ≠ l) : ∃ δ > 0, ∀ n, δ ≤ |lam k (log (Y / ε)) n - l| :=
  exists_dist (span_pos hε hY) _ _ hl

/-- `L_k` has no other complex eigenvalues. Let `u + i w` be a complex-valued function of the domain
that is not zero, with `L_k (u + i w) = (p + i q) (u + i w)`, written out in real and imaginary
parts. Then `q = 0` and `p` is one of the `λ_n`. -/
theorem recency_eigen_complex (hε : 0 < ε) (hY : ε < Y) {p q : ℝ} {u u' w w' : ℝ → ℝ}
    (hu : RecencyDom k ε Y u u') (hw : RecencyDom k ε Y w w')
    (hne : ∃ y ∈ Icc ε Y, u y ≠ 0 ∨ w y ≠ 0)
    (h1 : ∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k u' y = p * u y - q * w y)
    (h2 : ∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k w' y = q * u y + p * w y) :
    q = 0 ∧ ∃ n, p = lam k (log (Y / ε)) n := by
  refine eigen_complex (span_pos hε hY) (shift k) (shift k) ((recencyDom_iff hε hY).1 hu)
    ((recencyDom_iff hε hY).1 hw) ?_ ?_ ?_
  · obtain ⟨y, hy, h3⟩ := hne
    have h0 := hε.trans_le hy.1
    refine ⟨log (y / ε), log_mem hε hy, ?_⟩
    simp only [liou, dil_log hε h0, mul_ne_zero_iff]
    exact h3.imp (fun h => ⟨(rpow_pos_of_pos h0 _).ne', h⟩)
      fun h => ⟨(rpow_pos_of_pos h0 _).ne', h⟩
  · filter_upwards [(liou_ae_iff (k := k) hε hY (g := fun y => p * u y - q * w y)).2 h1,
      hu.liou_op hε hY] with t h3 h4
    rw [← h4, h3]; simp only [liou]; ring
  · filter_upwards [(liou_ae_iff (k := k) hε hY (g := fun y => q * u y + p * w y)).2 h2,
      hw.liou_op hε hY] with t h3 h4
    rw [← h4, h3]; simp only [liou]; ring

/-! ### The flow `e^{-s L_k}` -/

variable {d : ℕ}

/-- `g = e^{-s L_k} f`, for functions with values in `ℝ^d`: the coefficient of mode `n` is
multiplied by `e^{-s λ_n}`. -/
structure IsFlow (k ε Y s : ℝ) (f g : ℝ → EuclideanSpace ℝ (Fin d)) : Prop where
  memLp : MemLp g 2 (muP k ε Y)
  coeff : ∀ n, vcoeff k ε Y g n = exp (-s * lam k (log (Y / ε)) n) • vcoeff k ε Y f n

lemma vcoeff_apply (hε : 0 < ε) (hY : ε < Y) {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f 2 (muP k ε Y)) (n : ℕ) (i : Fin d) :
    vcoeff k ε Y f n i = pip k ε Y (fun y => f y i) (phi k ε Y n) := by
  rw [vcoeff_eq hε hY, (isL2Basis_phi hε hY).coeff_apply hf, pip_eq hε hY]

lemma lam_nonneg (hε : 0 < ε) (hY : ε < Y) (n : ℕ) : 0 ≤ lam k (log (Y / ε)) n := by
  simpa using (lam_strictMono k (span_pos hε hY)).monotone (Nat.zero_le n)

/-- The flow exists for every `f` in `L²` and every `s ≥ 0`. -/
theorem exists_flow (hε : 0 < ε) (hY : ε < Y) {s : ℝ} (hs : 0 ≤ s)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 (muP k ε Y)) :
    ∃ g, IsFlow k ε Y s f g := by
  have hb := isL2Basis_phi (k := k) hε hY
  have h1 : ∀ i, ∃ u, MemLp u 2 (muP k ε Y) ∧ ∀ n, ∫ y, u y * phi k ε Y n y ∂muP k ε Y =
      exp (-s * lam k (log (Y / ε)) n) * vcoeff k ε Y f n i := fun i => by
    refine hb.exists_coeff (Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
      (hb.hasSum_sq (IsL2Basis.memLp_apply hf i)).summable)
    rw [vcoeff_apply hε hY hf, pip_eq hε hY, mul_pow]
    refine mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.2 ?_))
    nlinarith [lam_nonneg (k := k) hε hY n]
  choose u hu hc using h1
  have h2 : MemLp (fun y => WithLp.toLp 2 fun i => u i y : ℝ → EuclideanSpace ℝ (Fin d)) 2
      (muP k ε Y) := memLp_piLp_iff.2 hu
  refine ⟨_, h2, fun n => ?_⟩
  ext i
  rw [vcoeff_apply hε hY h2, pip_eq hε hY, PiLp.smul_apply, smul_eq_mul, ← hc]

/-- For `s > 0` the flow takes its values in the domain of `L_k`. -/
theorem IsFlow.mem_recencyDom (hε : 0 < ε) (hY : ε < Y) {s : ℝ} (hs : 0 < s)
    {f g : ℝ → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 (muP k ε Y)) (h : IsFlow k ε Y s f g)
    (i : Fin d) : ∃ u u', RecencyDom k ε Y u u' ∧
      (fun y => g y i) =ᵐ[volume.restrict (Ioc ε Y)] u := by
  have hb := isL2Basis_phi (k := k) hε hY
  refine (mem_recencyDom_iff hε hY (IsL2Basis.memLp_apply h.memLp i)).2 ?_
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
    ((hb.hasSum_sq (IsL2Basis.memLp_apply hf i)).summable.mul_left (1 / s ^ 2))
  rw [← vcoeff_apply hε hY h.memLp, h.coeff, PiLp.smul_apply, smul_eq_mul,
    vcoeff_apply hε hY hf, ← pip_eq hε hY]
  have h0 := lam_nonneg (k := k) hε hY n
  set l := lam k (log (Y / ε)) n
  have h1 : l * exp (-s * l) ≤ 1 / s := by
    rw [le_div_iff₀ hs, neg_mul, exp_neg, mul_right_comm, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    linarith [add_one_le_exp (s * l)]
  rw [← mul_assoc, mul_pow, ← one_div_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 2) (sq_nonneg _)

/-- **What the flow attenuates.** The projection on the ground state is unchanged. If the first `r`
coefficients of `f` vanish then `‖e^{-s L_k} f‖ ≤ e^{-s λ_r} ‖f‖`. For `r = 1`, which means that the
mean of `f` is zero, the rate is `λ_1 = (k-1)²/4 + π²/L²`. -/
theorem IsFlow.norm_le (hε : 0 < ε) (hY : ε < Y) {s : ℝ} (hs : 0 ≤ s)
    {f g : ℝ → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 (muP k ε Y)) (h : IsFlow k ε Y s f g) :
    vcoeff k ε Y g 0 = vcoeff k ε Y f 0 ∧ ∀ r, (∀ n < r, vcoeff k ε Y f n = 0) →
      ∫ y in ε..Y, ‖g y‖ ^ 2 * y ^ (k - 2) ≤ exp (-s * lam k (log (Y / ε)) r) ^ 2 *
        ∫ y in ε..Y, ‖f y‖ ^ 2 * y ^ (k - 2) := by
  have hb := isL2Basis_phi (k := k) hε hY
  refine ⟨by rw [h.coeff]; simp, fun r hr => ?_⟩
  have h1 := hb.hasSum_sq_vec h.memLp
  have h2 := hb.hasSum_sq_vec hf
  simp only [← vcoeff_eq hε hY] at h1 h2
  rw [← integral_norm_sq_muP hε hY] at h1 h2
  refine hasSum_le (fun n => ?_) h1 (h2.mul_left _)
  rw [h.coeff, norm_smul, mul_pow, Real.norm_of_nonneg (exp_pos _).le]
  rcases lt_or_ge n r with hn | hn
  · rw [hr n hn]; simp
  · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.2 ?_) 2)
      (sq_nonneg _)
    nlinarith [(lam_strictMono k (span_pos hε hY)).monotone hn]

end

end RecencyOperator
