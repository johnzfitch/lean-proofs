/-
"How many points can a rotation separate?", the standard facts on orthogonal polynomials that the
paper quotes before Lemma 6.3: a measure with at least `m + 1` support points has monic orthogonal
polynomials `π_0, …, π_m`; `π_j` has `j` simple zeros inside every interval that carries the
measure; `κ_j(μ) = ∫ π_j² dμ`; and `π_j` has the parity of `j` if the measure is symmetric.

The zeros. If `π_j = f p` where `f` has degree at least `1` and one sign on the interval, then `p`
has degree less than `j`, so `0 = ∫ π_j p = ∫ f p²`. The integrand has one sign, so the measure is
carried by the zeros of `f p`, which are at most `j` points. This excludes a zero `z` outside the
open interval (`f = x - z`), a double zero (`f = (x - z)²`) and a pair of complex zeros (`f = |x -
z|²`).

The proofs of the paper's results in this library do not use these facts.
-/
import RotationSeparation.Hankel
import RotationSeparation.LamMin

namespace RotationSeparation

open MeasureTheory Polynomial Finset

variable {μ : Measure ℝ} {m j : ℕ}

/-- `q` is a monic orthogonal polynomial of degree `j` for the measure `μ`: it is orthogonal to
every polynomial of lower degree. -/
structure IsOrthPoly (μ : Measure ℝ) (j : ℕ) (q : ℝ[X]) : Prop where
  monic : q.Monic
  natDegree : q.natDegree = j
  orth : ∀ p : ℝ[X], p.degree < j → ∫ x, q.eval x * p.eval x ∂μ = 0

/-- If a continuous function `F` with one sign on `[a, b]` has integral `0` and vanishes only at
zeros of a polynomial `r ≠ 0` of degree at most `m`, the measure is carried by at most `m` points.
-/
lemma exists_finset_of_integral_eq_zero [IsFiniteMeasure μ] (h : OnUnit μ) {F : ℝ → ℝ}
    (hF : Continuous F) (hs : (∀ᵐ x ∂μ, 0 ≤ F x) ∨ ∀ᵐ x ∂μ, F x ≤ 0) (h0 : ∫ x, F x ∂μ = 0)
    {r : ℝ[X]} (hr : r ≠ 0) (hd : r.natDegree ≤ m) (hFr : ∀ x, F x = 0 → r.eval x = 0) :
    ∃ S : Finset ℝ, #S ≤ m ∧ μ (S : Set ℝ)ᶜ = 0 := by
  have h1 : ∀ᵐ x ∂μ, F x = 0 := by
    rcases hs with hs | hs
    · exact (integral_eq_zero_iff_of_nonneg_ae hs (h.integrable hF)).1 h0
    · have h2 : ∫ x, -F x ∂μ = 0 := by rw [integral_neg, h0, neg_zero]
      have h3 := (integral_eq_zero_iff_of_nonneg_ae (hs.mono fun x hx => neg_nonneg.2 hx)
        (h.integrable hF.neg)).1 h2
      exact h3.mono fun x hx => neg_eq_zero.1 hx
  refine ⟨r.roots.toFinset, (Multiset.toFinset_card_le _).trans (r.card_roots'.trans hd), ?_⟩
  refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h1)
  intro hx0
  exact hx (mem_coe.2 (Multiset.mem_toFinset.2 ((mem_roots hr).2 (hFr x hx0))))

/-- The polynomials with the least mean square are the orthogonal polynomials, so these exist for
every degree. -/
theorem exists_isOrthPoly [IsFiniteMeasure μ] (h : OnUnit μ) (j : ℕ) :
    ∃ q, IsOrthPoly μ j q ∧ kappa j μ = ∫ x, q.eval x ^ 2 ∂μ := by
  obtain ⟨q, hq, hm, hk⟩ := exists_isMin_kappa h j
  refine ⟨q, ⟨hq, hm, fun p hp => orthogonal_of_min h hq hm hk ?_⟩, hk⟩
  rwa [degree_eq_natDegree hq.ne_zero, hm]

/-- Two monic orthogonal polynomials of the same degree `j ≤ m` agree if the measure is not carried
by `m` points. -/
theorem IsOrthPoly.unique [IsFiniteMeasure μ] (h : OnUnit μ)
    (hS : ∀ S : Finset ℝ, #S ≤ m → μ (S : Set ℝ)ᶜ ≠ 0) (hj : j ≤ m) {q q' : ℝ[X]}
    (hq : IsOrthPoly μ j q) (hq' : IsOrthPoly μ j q') : q = q' := by
  by_contra hne
  have hr : q - q' ≠ 0 := sub_ne_zero.2 hne
  have hd : (q - q').degree < j := by
    have h1 : q.degree = q'.degree := by
      rw [degree_eq_natDegree hq.monic.ne_zero, degree_eq_natDegree hq'.monic.ne_zero, hq.natDegree,
        hq'.natDegree]
    have := degree_sub_lt_left h1 hq.monic.ne_zero
      (by rw [hq.monic.leadingCoeff, hq'.monic.leadingCoeff])
    rwa [degree_eq_natDegree hq.monic.ne_zero, hq.natDegree] at this
  have h0 : ∫ x, (q - q').eval x ^ 2 ∂μ = 0 := by
    have e : ∀ x, (q - q').eval x ^ 2 =
        q.eval x * (q - q').eval x - q'.eval x * (q - q').eval x := fun x => by
      rw [eval_sub]; ring
    simp only [e]
    rw [integral_sub (h.integrable (by fun_prop)) (h.integrable (by fun_prop)), hq.orth _ hd,
      hq'.orth _ hd, sub_zero]
  have hd' : (q - q').natDegree ≤ m :=
    ((natDegree_lt_iff_degree_lt hr).2 hd).le.trans hj
  obtain ⟨S, h1, h2⟩ := exists_finset_of_integral_eq_zero h (m := m)
    (F := fun x => (q - q').eval x ^ 2) (by fun_prop)
    (Or.inl (Filter.Eventually.of_forall fun x => sq_nonneg _)) h0 hr hd'
    fun x hx => pow_eq_zero_iff (two_ne_zero) |>.1 hx
  exact hS S h1 h2

/-- **The monic orthogonal polynomials** (before Lemma 6.3). If `μ` has at least `m + 1` support
points, that is, if it is not carried by `m` points, there is exactly one monic orthogonal
polynomial `π_j` of each degree `j ≤ m`. -/
theorem existsUnique_isOrthPoly [IsFiniteMeasure μ] (h : OnUnit μ)
    (hS : ∀ S : Finset ℝ, #S ≤ m → μ (S : Set ℝ)ᶜ ≠ 0) (hj : j ≤ m) : ∃! q, IsOrthPoly μ j q := by
  obtain ⟨q, hq, -⟩ := exists_isOrthPoly h j
  exact ⟨q, hq, fun q' hq' => hq'.unique h hS hj hq⟩

/-- **`κ_j(μ) = ∫ π_j² dμ`** (before Lemma 6.3). -/
theorem IsOrthPoly.kappa_eq [IsFiniteMeasure μ] (h : OnUnit μ)
    (hS : ∀ S : Finset ℝ, #S ≤ m → μ (S : Set ℝ)ᶜ ≠ 0) (hj : j ≤ m) {q : ℝ[X]}
    (hq : IsOrthPoly μ j q) : kappa j μ = ∫ x, q.eval x ^ 2 ∂μ := by
  obtain ⟨q', hq', hk⟩ := exists_isOrthPoly h j
  rw [hk, hq.unique h hS hj hq']

/-- An orthogonal polynomial has no factor of positive degree with one sign on an interval that
carries the measure. -/
lemma IsOrthPoly.no_factor [IsFiniteMeasure μ] (h : OnUnit μ)
    (hS : ∀ S : Finset ℝ, #S ≤ m → μ (S : Set ℝ)ᶜ ≠ 0) (hj : j ≤ m) {q : ℝ[X]}
    (hq : IsOrthPoly μ j q) {a b : ℝ} (hab : μ (Set.Icc a b)ᶜ = 0) {f : ℝ[X]} (hf : f ∣ q)
    (hd : 0 < f.natDegree)
    (hs : (∀ x ∈ Set.Icc a b, 0 ≤ f.eval x) ∨ ∀ x ∈ Set.Icc a b, f.eval x ≤ 0) : False := by
  obtain ⟨p, rfl⟩ := hf
  have hne := hq.monic.ne_zero
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hne
  have hp0 : p ≠ 0 := right_ne_zero_of_mul hne
  have hdeg := hq.natDegree
  rw [natDegree_mul hf0 hp0] at hdeg
  have hp : p.degree < j := by
    rw [degree_eq_natDegree hp0]
    exact_mod_cast (by omega : p.natDegree < j)
  have h0 := hq.orth p hp
  have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc a b := by rw [ae_iff]; exact hab
  have e : ∀ x, (f * p).eval x * p.eval x = f.eval x * p.eval x ^ 2 := fun x => by
    rw [eval_mul]; ring
  simp only [e] at h0
  obtain ⟨S, h1, h2⟩ := exists_finset_of_integral_eq_zero h (m := m)
    (F := fun x => f.eval x * p.eval x ^ 2) (by fun_prop)
    (by
      rcases hs with hs | hs
      · exact Or.inl (hae.mono fun x hx => mul_nonneg (hs x hx) (sq_nonneg _))
      · exact Or.inr (hae.mono fun x hx => mul_nonpos_of_nonpos_of_nonneg (hs x hx) (sq_nonneg _)))
    h0 hne (hq.natDegree.le.trans hj) fun x hx => by
      rw [eval_mul]
      rcases mul_eq_zero.1 hx with hx | hx
      · rw [hx, zero_mul]
      · rw [pow_eq_zero_iff (two_ne_zero) |>.1 hx, mul_zero]
  exact hS S h1 h2

/-- **The zeros of the orthogonal polynomials** (before Lemma 6.3). If `μ` has at least `m + 1`
support points and `j ≤ m`, then `π_j` is the product of `x - z` over `j` different real numbers
`z`, and they lie in the open interval `(a, b)` for every interval `[a, b]` that carries `μ`, in
particular for the smallest one. -/
theorem IsOrthPoly.zeros [IsFiniteMeasure μ] (h : OnUnit μ)
    (hS : ∀ S : Finset ℝ, #S ≤ m → μ (S : Set ℝ)ᶜ ≠ 0) (hj : j ≤ m) {q : ℝ[X]}
    (hq : IsOrthPoly μ j q) : ∃ Z : Finset ℝ, #Z = j ∧ q = ∏ z ∈ Z, (X - C z) ∧
      ∀ a b, μ (Set.Icc a b)ᶜ = 0 → ∀ z ∈ Z, z ∈ Set.Ioo a b := by
  have hne := hq.monic.ne_zero
  have h11 : μ (Set.Icc (-1) 1)ᶜ = 0 := h
  -- no double zero
  have hsimple : ∀ z, ¬ (X - C z) ^ 2 ∣ q := fun z hz => by
    refine hq.no_factor h hS hj h11 hz ?_ (Or.inl fun x _ => ?_)
    · rw [natDegree_pow, natDegree_X_sub_C]; norm_num
    · rw [eval_pow]; exact sq_nonneg _
  -- no pair of complex zeros
  have hreal : ∀ z : ℂ, aeval z q = 0 → z.im = 0 := fun z hz => by
    by_contra him
    refine hq.no_factor h hS hj h11 (q.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz him) ?_
      (Or.inl fun x _ => ?_)
    · have : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).natDegree = 2 := by compute_degree!
      rw [this]; norm_num
    · have e : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, e]
      nlinarith [sq_nonneg (x - z.re), sq_nonneg z.im]
  set Z := q.roots.toFinset with hZ
  have hmem : ∀ z, z ∈ Z ↔ q.eval z = 0 := fun z => by
    rw [hZ, Multiset.mem_toFinset, mem_roots hne, IsRoot]
  have hdvd : ∏ z ∈ Z, (X - C z) ∣ q := by
    refine Finset.prod_dvd_of_coprime (fun x _ y _ hxy => ?_) fun z hz => ?_
    · exact pairwise_coprime_X_sub_C Function.injective_id hxy
    · exact dvd_iff_isRoot.2 ((hmem z).1 hz)
  obtain ⟨f, hf⟩ := hdvd
  have hmon : (∏ z ∈ Z, (X - C z) : ℝ[X]).Monic :=
    monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hfm : f.Monic := hmon.of_mul_monic_left (hf ▸ hq.monic)
  have hf1 : f = 1 := by
    by_contra hf1
    have hfd : f.degree ≠ 0 := fun h0 =>
      hf1 (eq_one_of_monic_natDegree_zero hfm (natDegree_eq_of_degree_eq_some h0))
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ f hfd
    have hwq : aeval w q = 0 := by rw [hf, map_mul, hw, mul_zero]
    have him := hreal w hwq
    have hwr : w = algebraMap ℝ ℂ w.re := by
      apply Complex.ext <;> simp [him]
    have hfr : f.eval w.re = 0 := by
      rw [hwr, aeval_algebraMap_apply] at hw
      exact (algebraMap ℝ ℂ).injective (by simpa using hw)
    have hqr : q.eval w.re = 0 := by rw [hf, eval_mul, hfr, mul_zero]
    apply hsimple w.re
    rw [hf, pow_two]
    exact mul_dvd_mul (dvd_prod_of_mem _ ((hmem _).2 hqr)) (dvd_iff_isRoot.2 hfr)
  rw [hf1, mul_one] at hf
  refine ⟨Z, ?_, hf, fun a b hab z hz => ?_⟩
  · have h1 := hq.natDegree
    rw [hf, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _] at h1
    simpa using h1
  · have hzq : X - C z ∣ q := dvd_iff_isRoot.2 ((hmem z).1 hz)
    have hd : 0 < (X - C z : ℝ[X]).natDegree := by rw [natDegree_X_sub_C]; norm_num
    constructor
    · by_contra hza
      refine hq.no_factor h hS hj hab hzq hd (Or.inl fun x hx => ?_)
      rw [eval_sub, eval_X, eval_C]
      linarith [hx.1, not_lt.1 hza]
    · by_contra hzb
      refine hq.no_factor h hS hj hab hzq hd (Or.inr fun x hx => ?_)
      rw [eval_sub, eval_X, eval_C]
      linarith [hx.2, not_lt.1 hzb]

/-- **The parity of the orthogonal polynomials** (before Lemma 6.3). If `μ` is symmetric,
`π_j(-x) = (-1)^j π_j(x)`. -/
theorem IsOrthPoly.parity [IsFiniteMeasure μ] (h : OnUnit μ) (hsym : IsSymm μ)
    (hS : ∀ S : Finset ℝ, #S ≤ m → μ (S : Set ℝ)ᶜ ≠ 0) (hj : j ≤ m) {q : ℝ[X]}
    (hq : IsOrthPoly μ j q) (x : ℝ) : q.eval (-x) = (-1) ^ j * q.eval x := by
  have key : IsOrthPoly μ j ((-1) ^ q.natDegree * q.comp (-X)) := by
    have hmon := hq.monic.neg_one_pow_natDegree_mul_comp_neg_X
    have hev : ∀ y, ((-1) ^ q.natDegree * q.comp (-X) : ℝ[X]).eval y =
        (-1) ^ q.natDegree * q.eval (-y) := fun y => by simp [eval_comp]
    refine ⟨hmon, ?_, fun p hp => ?_⟩
    · have hu : ((-1) ^ q.natDegree : ℝ[X]) = C ((-1) ^ q.natDegree) := by simp
      rw [hu, natDegree_C_mul (pow_ne_zero _ (by norm_num)), natDegree_comp, natDegree_neg,
        natDegree_X, mul_one, hq.natDegree]
    · have hp' : (p.comp (-X)).degree < j := by
        by_cases hp0 : p = 0
        · simp [hp0]
        have hc0 : p.comp (-X) ≠ 0 := fun h0 => hp0 (comp_neg_X_eq_zero_iff.1 h0)
        rw [degree_eq_natDegree hc0, natDegree_comp, natDegree_neg, natDegree_X, mul_one,
          ← degree_eq_natDegree hp0]
        exact hp
      have h1 := hsym.integral_neg fun x => q.eval x * (p.comp (-X)).eval x
      rw [hq.orth _ hp'] at h1
      have e : ∀ x, ((-1) ^ q.natDegree * q.comp (-X) : ℝ[X]).eval x * p.eval x =
          (-1) ^ q.natDegree * (q.eval (-x) * (p.comp (-X)).eval (-x)) := fun x => by
        rw [hev, eval_comp]; simp; ring
      simp only [e]
      rw [integral_const_mul, h1, mul_zero]
  have h2 := congrArg (eval x) (hq.unique h hS hj key)
  have hs : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  have h3 : q.eval x = (-1) ^ j * q.eval (-x) := by
    rw [h2, hq.natDegree]; simp [eval_comp]
  rw [h3, ← mul_assoc, hs, one_mul]

end RotationSeparation
