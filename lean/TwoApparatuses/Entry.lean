/-
"Two Apparatuses", Theorem 6.7 (Ramanujan's Entry 2.1.1) with smoothed terms: in the sense of
distributions in `x`, and at each point `x > 0` with the terms replaced by means near `x`.

The paper cites the entry and gives a sketch: Theorem 6.6 for the sharp cutoff `Φ₀ = 1_{(0,1]}`,
with `Φ₀(1)` set to `1/2`. This is not a Mellin-Schwartz function. The double sum on the right side
converges only conditionally, and its convergence for a fixed `x` is not proved here. What the
smoothed identity gives without further analysis is the entry after integration against a smooth
function `φ(x)` with compact support in `(0,∞)`. With the tail integral `T(t) = ∫_t^∞ φ`, Theorem
6.6 for `Φ = T` and `X = 1` is this statement: `T = ∫ φ(x) 1_{(0,x]} dx` is a superposition of sharp
cutoffs, so `∫ φ(x) A_θ(x) dx = Σ sin(2πnθ) T(mn)`, and `𝒲T(y) = ∫ φ(x) √x J₁(4π√(xy))/√y dx` by
Remark 6.5. The integrals of the terms form an absolutely convergent double series.

If `φ` is an even function `ρ(· - x)` with integral `1` and support close to `x`, then
`∫ φ A_θ = A_θ(x)`, because `A_θ` is constant on both sides of `x` and has the mean value at `x`.
This gives the statement at the point `x`.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TwoApparatuses.Lambert
import TwoApparatuses.Voronoi

namespace TwoApparatuses

open Complex MeasureTheory Set Filter Topology SchwartzMap
open scoped Real ContDiff

/-! ### The kernel -/

/-- `2π ∫_0^x J₀(4π√(ty)) dt = √x J₁(4π√(xy))/√y`, Remark 6.5 for the cutoff at `x`. -/
lemma integral_J0 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 * π * ∫ t in (0 : ℝ)..x, J0 (4 * π * √(t * y)) = √x * J1 (4 * π * √(x * y)) / √y := by
  have hsx := Real.sqrt_pos.2 hx
  have hsy := Real.sqrt_pos.2 hy
  set c : ℝ := 4 * π ^ 2 * y with hc
  have hc0 : c ≠ 0 := by positivity
  have h2 : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt (fun t => c⁻¹ * ((c * t) * besOne (c * t)))
      (bes (c * t)) t := by
    intro t _
    have h3 := ((hasDerivAt_mul_besOne (c * t)).comp t
      ((hasDerivAt_id t).const_mul c)).const_mul c⁻¹
    refine h3.congr_deriv ?_
    field_simp
  have h1 : ∫ t in (0 : ℝ)..x, J0 (4 * π * √(t * y)) = x * besOne (c * x) := by
    rw [intervalIntegral.integral_congr (g := fun t => bes (c * t)) fun t ht => ?_,
      intervalIntegral.integral_eq_sub_of_hasDerivAt h2
        ((continuous_bes.comp (by fun_prop)).intervalIntegrable _ _)]
    · simp; field_simp
    · rw [uIcc_of_le hx.le] at ht
      exact J0_kernel (mul_nonneg ht.1 hy.le)
  rw [h1, J1_eq, show (4 * π * √(x * y)) ^ 2 / 4 = c * x by
    rw [mul_pow, Real.sq_sqrt (by positivity), hc]; ring, Real.sqrt_mul hx.le]
  field_simp
  rw [Real.sq_sqrt hx.le]
  ring

/-- The term of the pair `(m, r)` in the entry:
`(√x/2) [J₁(4π√(m(r+θ)x))/√(m(r+θ)) - J₁(4π√(m(r+1-θ)x))/√(m(r+1-θ))]`. -/
noncomputable def entryTerm (θ : ℝ) (p : ℕ+ × ℕ) (x : ℝ) : ℝ :=
  √x / 2 * (J1 (4 * π * √(p.1 * (p.2 + θ) * x)) / √(p.1 * (p.2 + θ)) -
    J1 (4 * π * √(p.1 * (p.2 + 1 - θ) * x)) / √(p.1 * (p.2 + 1 - θ)))

/-! ### The tail integral -/

variable {φ : ℝ → ℂ} {b : ℝ}

/-- `T(t) = ∫_t^b φ`, for a function `φ` that vanishes on `[b,∞)`. -/
noncomputable def tail (φ : ℝ → ℂ) (b t : ℝ) : ℂ := ∫ x in t..b, φ x

lemma hasDerivAt_tail (hφ : Continuous φ) (b t : ℝ) : HasDerivAt (tail φ b) (-φ t) t :=
  intervalIntegral.integral_hasDerivAt_left (hφ.intervalIntegrable _ _)
    (hφ.stronglyMeasurableAtFilter _ _) hφ.continuousAt

lemma tail_eq_zero (hb : ∀ x, b ≤ x → φ x = 0) {t : ℝ} (ht : b ≤ t) : tail φ b t = 0 := by
  rw [tail, intervalIntegral.integral_symm, intervalIntegral.integral_congr (g := fun _ => 0)]
  · simp
  · intro x hx
    rw [uIcc_of_le ht] at hx
    exact hb x hx.1

/-- `∫ φ 1_{x > N} dx = T(N)`, with the weight `1/2` at `x = N`. -/
lemma integral_starWeight (hb : ∀ x, b ≤ x → φ x = 0) (N : ℕ) :
    ∫ x in Ioi (0 : ℝ), φ x * starWeight x N = tail φ b N := by
  have h1 : ∫ x in Ioi (0 : ℝ), φ x * starWeight x N = ∫ x in Ioi (N : ℝ), φ x := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (N : ℝ))] with x hx
    have hx' : (N : ℝ) ≠ x := fun h => hx h.symm
    have h0 : (0 : ℝ) ≤ N := N.cast_nonneg
    by_cases h : (N : ℝ) < x
    · rw [indicator_of_mem (show x ∈ Ioi (N : ℝ) from h),
        indicator_of_mem (show x ∈ Ioi (0 : ℝ) from h0.trans_lt h), starWeight, ite_eq_left h]
      simp
    · rw [indicator_of_notMem (show x ∉ Ioi (N : ℝ) from h), indicator_apply, starWeight,
        ite_eq_right h, ite_eq_right hx']
      simp
  rw [h1]
  rcases le_or_gt (N : ℝ) b with h | h
  · rw [tail, intervalIntegral.integral_of_le h]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self fun x hx => hb x ?_)
    by_contra h2
    exact hx.2 ⟨hx.1, (not_le.1 h2).le⟩
  · rw [tail_eq_zero hb h.le]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => hb x (h.le.trans (le_of_lt hx))

/-- Integration by parts: `∫_0^∞ T(t) g(t) dt = ∫_0^∞ φ(x) (∫_0^x g) dx`. -/
lemma integral_tail_mul (hφ : Continuous φ) (h0 : 0 ≤ b) (hb : ∀ x, b ≤ x → φ x = 0) {g : ℝ → ℂ}
    (hg : Continuous g) : ∫ t in Ioi (0 : ℝ), tail φ b t * g t =
      ∫ x in Ioi (0 : ℝ), φ x * ∫ t in (0 : ℝ)..x, g t := by
  have hG : ∀ x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, g t) (g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have h1 : ∀ F : ℝ → ℂ, (∀ x, b < x → F x = 0) →
      ∫ x in Ioi (0 : ℝ), F x = ∫ x in (0 : ℝ)..b, F x := fun F hF => by
    rw [intervalIntegral.integral_of_le h0]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self fun x hx => hF x ?_
    by_contra h2
    exact hx.2 ⟨hx.1, not_lt.1 h2⟩
  rw [h1 _ fun x hx => by rw [tail_eq_zero hb hx.le, zero_mul],
    h1 _ fun x hx => by rw [hb x hx.le, zero_mul],
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hasDerivAt_tail hφ b x)
      (fun x _ => hG x) (hφ.neg.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    tail_eq_zero hb le_rfl]
  simp

/-- `T` agrees on `[0,∞)` with a Schwartz function. -/
lemma isMellinSchwartz_tail (hφ : ContDiff ℝ ∞ φ) (hb : ∀ x, b ≤ x → φ x = 0) :
    IsMellinSchwartz (tail φ b) := by
  have h1 : ContDiff ℝ ∞ (tail φ b) := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hasDerivAt_tail hφ.continuous b t).differentiableAt, ?_⟩
    rw [funext fun t => (hasDerivAt_tail hφ.continuous b t).deriv]
    exact hφ.neg
  have h2 : ContDiff ℝ ∞ fun t : ℝ => (Real.smoothTransition (t + 1) : ℂ) :=
    ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))
  have h3 : HasCompactSupport fun t : ℝ => (Real.smoothTransition (t + 1) : ℂ) * tail φ b t := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -1) (b := b)) fun t ht => ?_
    rcases lt_or_ge t (-1) with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), ofReal_zero, zero_mul]
    · have h4 : b < t := not_le.1 fun h5 => ht ⟨h, h5⟩
      rw [tail_eq_zero hb h4.le, mul_zero]
  refine ⟨h3.toSchwartzMap (h2.mul h1), fun t ht => ?_⟩
  change _ = (Real.smoothTransition (t + 1) : ℂ) * tail φ b t
  rw [Real.smoothTransition.one_of_one_le (by linarith), ofReal_one, one_mul]

/-! ### The two sides -/

/-- `𝒲T(y) = ∫ φ(x) √x J₁(4π√(xy))/√y dx`. -/
lemma weylHankel_tail (hφ : Continuous φ) (h0 : 0 ≤ b) (hb : ∀ x, b ≤ x → φ x = 0) {y : ℝ}
    (hy : 0 < y) : weylHankel (tail φ b) y =
      ∫ x in Ioi (0 : ℝ), φ x * (√x * J1 (4 * π * √(x * y)) / √y : ℝ) := by
  have h1 : Continuous fun t : ℝ => (J0 (4 * π * √(t * y)) : ℂ) :=
    continuous_ofReal.comp (continuous_J0.comp (by fun_prop))
  rw [weylHankel, integral_tail_mul hφ h0 hb h1, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [← integral_J0 hx hy, intervalIntegral.integral_ofReal]
  push_cast
  ring

/-- A series over the positive integers whose terms vanish from `M + 1` on is a finite sum. -/
lemma tsum_pnat_eq_sum {g : ℕ → ℂ} {M : ℕ} (h : ∀ n, M < n → g n = 0) :
    ∑' n : ℕ+, g n = ∑ n ∈ Finset.Icc 1 M, g n := by
  rw [tsum_pnat_eq_tsum_succ (f := g), tsum_eq_sum (s := Finset.range M)]
  · rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [add_comm]
  · intro n hn
    exact h _ (Nat.lt_succ_of_le (by simpa using hn))

/-- `A_θ(x)` as a finite double sum over `m, n ≤ M`, for `0 < x ≤ M`. -/
lemma lambertSum_eq_double {x : ℝ} (hx : 0 < x) {M : ℕ} (hM : x ≤ M) (θ : ℝ) :
    lambertSum θ x = ∑ n ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 M,
      Real.sin (2 * π * n * θ) * starWeight x (n * m) := by
  have h1 : ⌊x⌋₊ ≤ M := Nat.floor_le_of_le hM
  rw [lambertSum_eq_sum hx, Finset.sum_subset (Finset.Icc_subset_Icc_right h1) fun n hn hn' => ?_]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : 0 < n := (Finset.mem_Icc.1 hn).1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    rw [hfloor_eq_sum (div_pos hx (by positivity)) (M := M)
      ((Nat.floor_le_floor (div_le_self hx.le hn1)).trans h1), Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by rw [starWeight_div hn0, mul_comm]
  · have h2 : ⌊x⌋₊ < n := by
      by_contra h
      exact hn' (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hn).1, not_lt.1 h⟩)
    have h3 : x < n := (Nat.floor_lt hx.le).1 h2
    have h4 : (0 : ℝ) < n := hx.trans h3
    rw [hfloor_eq_zero (div_pos hx h4) ((div_lt_one h4).2 h3), zero_mul]

lemma integrableOn_mul_starWeight (hφ : Continuous φ) (hb : ∀ x, b ≤ x → φ x = 0) (h0 : 0 ≤ b)
    (N : ℕ) : IntegrableOn (fun x : ℝ => φ x * starWeight x N) (Ioi 0) := by
  have h1 : IntegrableOn φ (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi h0]
    refine (hφ.integrableOn_Ioc).union ?_
    exact (integrableOn_zero).congr_fun (fun x hx => (hb x (le_of_lt hx)).symm)
      measurableSet_Ioi
  refine h1.mul_bdd (c := 1) ?_ (.of_forall fun x => ?_)
  · refine (continuous_ofReal.measurable.comp ?_).aestronglyMeasurable
    unfold starWeight
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      (Measurable.ite (measurableSet_eq_fun measurable_const measurable_id) measurable_const
        measurable_const)
  · rw [norm_real, starWeight]
    split_ifs <;> norm_num

/-- On the support of `φ` the product `φ A_θ` is a finite sum. -/
lemma mul_lambertSum_eq (hb : ∀ x, b ≤ x → φ x = 0) {M : ℕ} (hM : b ≤ M) (θ : ℝ) {x : ℝ}
    (hx : 0 < x) : φ x * lambertSum θ x = ∑ n ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 M,
      (Real.sin (2 * π * n * θ) : ℂ) * (φ x * starWeight x (n * m)) := by
  rcases le_or_gt b x with h | h
  · simp [hb x h]
  · rw [lambertSum_eq_double hx (h.le.trans hM)]
    push_cast
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by ring

lemma integrableOn_mul_lambertSum (hφ : Continuous φ) (hb : ∀ x, b ≤ x → φ x = 0) (h0 : 0 ≤ b)
    (θ : ℝ) : IntegrableOn (fun x : ℝ => φ x * lambertSum θ x) (Ioi 0) := by
  obtain ⟨M, hM⟩ := exists_nat_ge b
  refine IntegrableOn.congr_fun ?_ (fun x hx => (mul_lambertSum_eq hb hM θ hx).symm)
    measurableSet_Ioi
  exact integrable_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ =>
    (integrableOn_mul_starWeight hφ hb h0 (n * m)).const_mul _

/-- `∫ φ(x) A_θ(x) dx = Σ_{m,n} sin(2πnθ) T(mn)`. -/
lemma integral_mul_lambertSum (hφ : Continuous φ) (hb : ∀ x, b ≤ x → φ x = 0) (h0 : 0 ≤ b)
    {θ : ℝ} (hs : Summable fun p : ℕ+ × ℕ+ => (Real.sin (2 * π * p.2 * θ) : ℂ) *
      tail φ b (p.1 * p.2)) :
    ∫ x in Ioi (0 : ℝ), φ x * lambertSum θ x =
      ∑' p : ℕ+ × ℕ+, (Real.sin (2 * π * p.2 * θ) : ℂ) * tail φ b (p.1 * p.2) := by
  obtain ⟨M, hM⟩ := exists_nat_ge b
  have hint := integrableOn_mul_starWeight hφ hb h0
  have h2 : ∫ x in Ioi (0 : ℝ), φ x * lambertSum θ x = ∫ x in Ioi (0 : ℝ),
      ∑ n ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 M,
        (Real.sin (2 * π * n * θ) : ℂ) * (φ x * starWeight x (n * m)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => mul_lambertSum_eq hb hM θ hx
  have hz : ∀ {m n : ℕ}, 0 < m → M < n → tail φ b (m * n) = 0 := fun {m n} h1 h2 => by
    refine tail_eq_zero hb (hM.trans ?_)
    have : M ≤ m * n := h2.le.trans (Nat.le_mul_of_pos_left n h1)
    exact_mod_cast this
  rw [h2, integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ =>
      (hint (n * m)).const_mul _, hs.tsum_prod]
  have h3 : ∀ m : ℕ+, ∑' n : ℕ+, (Real.sin (2 * π * n * θ) : ℂ) * tail φ b (m * n) =
      ∑ n ∈ Finset.Icc 1 M, (Real.sin (2 * π * n * θ) : ℂ) * tail φ b (((m : ℕ) : ℝ) * n) :=
    fun m => tsum_pnat_eq_sum (g := fun n : ℕ => (Real.sin (2 * π * n * θ) : ℂ) *
      tail φ b (((m : ℕ) : ℝ) * n)) fun n hn => by rw [hz m.pos hn, mul_zero]
  rw [tsum_congr h3, tsum_pnat_eq_sum (g := fun m : ℕ => ∑ n ∈ Finset.Icc 1 M,
    (Real.sin (2 * π * n * θ) : ℂ) * tail φ b ((m : ℝ) * n)) (M := M) fun m hm =>
      Finset.sum_eq_zero fun n hn => by
        rw [mul_comm (m : ℝ), hz (Finset.mem_Icc.1 hn).1 hm, mul_zero], Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_finsetSum _ fun m _ => (hint (n * m)).const_mul _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, integral_starWeight hb, Nat.cast_mul, mul_comm (m : ℝ)]

/-! ### The entry -/

/-- **Theorem 6.7** (Ramanujan, Entry 2.1.1) **in the sense of distributions in `x`**, for
`0 < θ < 1`. For every smooth function `φ` on `ℝ` with compact support,

  `∫_0^∞ φ(x) Σ_{n ≥ 1} F(x/n) sin(2πnθ) dx =`
  `∫_0^∞ φ(x) (πx(1/2-θ) - (1/4) cot πθ) dx + Σ_{m ≥ 1, r ≥ 0} ∫_0^∞ φ(x) E_{m,r}(x) dx`,

where `E_{m,r}(x) = (√x/2) [J₁(4π√(m(r+θ)x))/√(m(r+θ)) - J₁(4π√(m(r+1-θ)x))/√(m(r+1-θ))]` is the
term of the entry (`entryTerm`). The double series of the integrals converges absolutely, so it can
be summed in any order. The entry in the paper is the identity for each `x > 0`, with a double sum
that converges conditionally. That is a stronger statement; the paper cites it, and it is not proved
here. -/
theorem entry_distribution {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    Summable (fun p : ℕ+ × ℕ => ∫ x in Ioi (0 : ℝ), φ x * entryTerm θ p x) ∧
    ∫ x in Ioi (0 : ℝ), φ x * lambertSum θ x =
      (∫ x in Ioi (0 : ℝ), φ x * (π * x * (1 / 2 - θ) - 1 / 4 * Real.cot (π * θ) : ℝ)) +
        ∑' p : ℕ+ × ℕ, ∫ x in Ioi (0 : ℝ), φ x * entryTerm θ p x := by
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, 0 ≤ b ∧ ∀ x, b ≤ x → φ x = 0 := by
    obtain ⟨B, hB⟩ := hc.isCompact.bddAbove
    refine ⟨max 0 (B + 1), le_max_left _ _,
      fun x hx => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
    linarith [hB h, (le_max_right 0 (B + 1)).trans hx]
  have hcont := hφ.continuous
  have hT := isMellinSchwartz_tail hφ hb
  have hlim : Tendsto (tail φ b) (𝓝[>] 0) (𝓝 (tail φ b 0)) :=
    ((hasDerivAt_tail hcont b 0).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨s1, s2, h⟩ := voronoi h0 h1 one_pos hT hlim
  simp only [div_one, one_mul, ofReal_one, mul_one] at s1 s2 h
  -- compactly supported integrands
  have hint : ∀ g : ℝ → ℝ, Continuous g → IntegrableOn (fun x => φ x * (g x : ℂ)) (Ioi 0) :=
    fun g hg => ((hcont.mul (continuous_ofReal.comp hg)).integrable_of_hasCompactSupport
      hc.mul_right).integrableOn
  -- the terms of the dual sum
  have hterm : ∀ p : ℕ+ × ℕ, 1 / 2 * (weylHankel (tail φ b) (p.1 * (p.2 + θ)) -
      weylHankel (tail φ b) (p.1 * (p.2 + 1 - θ))) =
        ∫ x in Ioi (0 : ℝ), φ x * entryTerm θ p x := fun p => by
    have hm : (0 : ℝ) < p.1 := pnat_pos p.1
    have hr : (0 : ℝ) ≤ p.2 := p.2.cast_nonneg
    have y1 : (0 : ℝ) < p.1 * (p.2 + θ) := by positivity
    have y2 : (0 : ℝ) < p.1 * (p.2 + 1 - θ) := mul_pos hm (by linarith)
    have hJ : ∀ y : ℝ, Continuous fun x : ℝ => √x * J1 (4 * π * √(x * y)) / √y := fun y => by
      have : Continuous J1 := by
        rw [funext J1_eq]
        exact (by fun_prop : Continuous fun x : ℝ => x / 2).mul
          (continuous_besOne.comp (by fun_prop))
      exact (Real.continuous_sqrt.mul (this.comp (by fun_prop))).div_const _
    rw [weylHankel_tail hcont hb0 hb y1, weylHankel_tail hcont hb0 hb y2,
      ← integral_sub (hint _ (hJ _)) (hint _ (hJ _)), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [entryTerm, mul_comm x]
    push_cast
    ring
  have hsum : HasSum (fun p : ℕ+ × ℕ => ∫ x in Ioi (0 : ℝ), φ x * entryTerm θ p x)
      (1 / 2 * ∑' p : ℕ+ × ℕ, (weylHankel (tail φ b) (p.1 * (p.2 + θ)) -
        weylHankel (tail φ b) (p.1 * (p.2 + 1 - θ)))) := by
    rw [← funext hterm]
    exact s2.hasSum.mul_left _
  -- the residue term
  have hmel : mellin (tail φ b) 1 = ∫ x in Ioi (0 : ℝ), φ x * (x : ℂ) := by
    have e1 : mellin (tail φ b) 1 = ∫ t in Ioi (0 : ℝ), tail φ b t * (fun _ => (1 : ℂ)) t := by
      simp [mellin]
    rw [e1, integral_tail_mul hcont hb0 hb continuous_const]
    simp
  have hzero : tail φ b 0 = ∫ x in Ioi (0 : ℝ), φ x := by
    have := integral_starWeight hb 0
    rw [Nat.cast_zero] at this
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp [starWeight, show (0 : ℝ) < x from hx]
  have hres : ∫ x in Ioi (0 : ℝ),
      φ x * (π * x * (1 / 2 - θ) - 1 / 4 * Real.cot (π * θ) : ℝ) =
        π * (1 / 2 - θ) * mellin (tail φ b) 1 - 1 / 4 * Real.cot (π * θ) * tail φ b 0 := by
    have i1 : IntegrableOn (fun x : ℝ => π * (1 / 2 - θ) * (φ x * (x : ℂ))) (Ioi 0) :=
      (hint _ continuous_id).const_mul _
    have i2 : IntegrableOn (fun x : ℝ => 1 / 4 * (Real.cot (π * θ) : ℂ) * φ x) (Ioi 0) :=
      ((hcont.integrable_of_hasCompactSupport hc).integrableOn).const_mul _
    rw [hmel, hzero, ← integral_const_mul, ← integral_const_mul, ← integral_sub i1 i2]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    push_cast
    ring
  refine ⟨hsum.summable, ?_⟩
  rw [integral_mul_lambertSum hcont hb hb0 s1, h, hsum.tsum_eq, hres]

/-! ### The entry at a point, with means over a short interval -/

/-- `A_θ(x+t) + A_θ(x-t) = 2 A_θ(x)` for `|t|` small, by the half weight at the jump. -/
lemma lambertSum_symm (θ : ℝ) {x : ℝ} (hx : 0 < x) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ x ∧ ∀ t : ℝ, |t| < δ →
    lambertSum θ (x + t) + lambertSum θ (x - t) = 2 * lambertSum θ x := by
  -- the distance from `x` to the other integers
  obtain ⟨d, hd, hdN⟩ : ∃ d : ℝ, 0 < d ∧ ∀ N : ℕ, (N : ℝ) ≠ x → d ≤ |(N : ℝ) - x| := by
    have h1 := Nat.floor_le hx.le
    have h2 := Nat.lt_floor_add_one x
    rcases h1.eq_or_lt with h3 | h3
    · refine ⟨1, one_pos, fun N hN => ?_⟩
      rw [← h3] at hN ⊢
      have h4 : (N : ℤ) - ⌊x⌋₊ ≠ 0 := fun h => hN (by exact_mod_cast sub_eq_zero.1 h)
      exact_mod_cast Int.one_le_abs h4
    · refine ⟨min (x - ⌊x⌋₊) (⌊x⌋₊ + 1 - x), lt_min (by linarith) (by linarith), fun N _ => ?_⟩
      rcases le_or_gt N ⌊x⌋₊ with h4 | h4
      · have h5 : (N : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h4
        rw [abs_sub_comm]
        exact (min_le_left _ _).trans ((by linarith : _ ≤ x - (N : ℝ)).trans (le_abs_self _))
      · have h5 : (⌊x⌋₊ : ℝ) + 1 ≤ N := by exact_mod_cast h4
        exact (min_le_right _ _).trans ((by linarith : _ ≤ (N : ℝ) - x).trans (le_abs_self _))
  refine ⟨min d x, lt_min hd hx, min_le_right _ _, fun t ht => ?_⟩
  have h1 : |t| < d := ht.trans_le (min_le_left _ _)
  have h2 : |t| < x := ht.trans_le (min_le_right _ _)
  rw [abs_lt] at h1 h2
  obtain ⟨M, hM⟩ := exists_nat_ge (x + |t|)
  have h3 := le_abs_self t
  have h4 := neg_abs_le t
  have h5 : ∀ N : ℕ, starWeight (x + t) N + starWeight (x - t) N = 2 * starWeight x N := by
    intro N
    rcases eq_or_ne t 0 with rfl | ht0
    · simp only [add_zero, sub_zero]; ring
    rcases lt_trichotomy (N : ℝ) x with h | h | h
    · have h6 := hdN N h.ne
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 h)] at h6
      simp only [starWeight, ite_eq_left h, ite_eq_left (by linarith : (N : ℝ) < x + t),
        ite_eq_left (by linarith : (N : ℝ) < x - t)]
      norm_num
    · rcases lt_or_gt_of_ne ht0 with h7 | h7
      · simp only [starWeight, h, lt_irrefl, ite_true, ite_false,
          ite_eq_right (by linarith : ¬ x < x + t), ite_eq_right (by linarith : ¬ x = x + t),
          ite_eq_left (by linarith : x < x - t)]
        norm_num
      · simp only [starWeight, h, lt_irrefl, ite_true, ite_false,
          ite_eq_right (by linarith : ¬ x < x - t), ite_eq_right (by linarith : ¬ x = x - t),
          ite_eq_left (by linarith : x < x + t)]
        norm_num
    · have h6 := hdN N h.ne'
      rw [abs_of_pos (sub_pos.2 h)] at h6
      simp only [starWeight, ite_eq_right (by linarith : ¬ (N : ℝ) < x),
        ite_eq_right (by linarith : ¬ (N : ℝ) = x), ite_eq_right (by linarith : ¬ (N : ℝ) < x + t),
        ite_eq_right (by linarith : ¬ (N : ℝ) = x + t),
        ite_eq_right (by linarith : ¬ (N : ℝ) < x - t),
        ite_eq_right (by linarith : ¬ (N : ℝ) = x - t)]
      norm_num
  rw [lambertSum_eq_double (x := x + t) (by linarith) (by linarith : x + t ≤ M),
    lambertSum_eq_double (x := x - t) (by linarith) (by linarith : x - t ≤ M),
    lambertSum_eq_double hx (by linarith [abs_nonneg t] : x ≤ M), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have := h5 (n * m)
  linear_combination Real.sin (2 * π * n * θ) * this

/-- **Theorem 6.7** (Ramanujan, Entry 2.1.1) **at a point `x > 0`, with smoothed terms.** For
`0 < θ < 1` and `x > 0` there is a `δ > 0` such that for every smooth even function `ρ` with
`∫ ρ = 1` that vanishes outside `(-δ,δ)`,

  `Σ_{n ≥ 1} F(x/n) sin(2πnθ) = πx(1/2-θ) - (1/4) cot πθ + Σ_{m ≥ 1, r ≥ 0} ∫ ρ(t) E_{m,r}(x+t) dt`,

where `E_{m,r}` is the term of the entry. The double series on the right converges absolutely. So
the entry holds at every `x`, also at the integers, if each term is replaced by its mean near `x`;
this is the smooth-cutoff summation of the paper's sketch. That the double sum of the terms
`E_{m,r}(x)` themselves converges under hyperbolic summation is not proved here. -/
theorem entry_mean {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {x : ℝ} (hx : 0 < x) : ∃ δ : ℝ, 0 < δ ∧
    ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → (∀ t, δ ≤ |t| → ρ t = 0) → (∀ t, ρ (-t) = ρ t) →
      ∫ t, ρ t = 1 →
        Summable (fun p : ℕ+ × ℕ => ∫ t, ρ t * entryTerm θ p (x + t)) ∧
        lambertSum θ x = π * x * (1 / 2 - θ) - 1 / 4 * Real.cot (π * θ) +
          ∑' p : ℕ+ × ℕ, ∫ t, ρ t * entryTerm θ p (x + t) := by
  obtain ⟨δ, hδ, hδx, hsymm⟩ := lambertSum_symm θ hx
  refine ⟨δ, hδ, fun ρ hρ hs heven hone => ?_⟩
  set φ : ℝ → ℂ := fun y => (ρ (y - x) : ℂ) with hφdef
  have hφ : ContDiff ℝ ∞ φ :=
    ofRealCLM.contDiff.comp (hρ.comp (contDiff_id.sub contDiff_const))
  have hφ0 : ∀ y, δ ≤ |y - x| → φ y = 0 := fun y hy => by simp only [hφdef, hs _ hy, ofReal_zero]
  have hφb : ∀ y, x + δ ≤ y → φ y = 0 := fun y hy =>
    hφ0 y ((by linarith : δ ≤ y - x).trans (le_abs_self _))
  have hφc : HasCompactSupport φ := by
    refine HasCompactSupport.intro (isCompact_Icc (a := x - δ) (b := x + δ)) fun y hy => hφ0 y ?_
    by_contra h
    have h2 := abs_lt.1 (not_le.1 h)
    exact hy ⟨by linarith, by linarith⟩
  -- the change of variables `y = x + t`
  have htr : ∀ G : ℝ → ℝ, ∫ y in Ioi (0 : ℝ), φ y * G y = ((∫ t, ρ t * G (x + t) : ℝ) : ℂ) := by
    intro G
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_,
      ← integral_add_left_eq_self (μ := volume) (fun y => φ y * (G y : ℂ)) x]
    · refine Eq.trans (integral_congr_ae (.of_forall fun t => ?_)) integral_ofReal
      simp only [hφdef, add_sub_cancel_left]
      exact (ofReal_mul _ _).symm
    · have h2 : y ≤ 0 := not_lt.1 hy
      rw [hφ0 y (hδx.trans ((by linarith : x ≤ -(y - x)).trans (neg_le_abs _))), zero_mul]
  have hodd : ∀ G : ℝ → ℝ, ∫ t, ρ t * G (x + t) = ∫ t, ρ t * G (x - t) := fun G => by
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [heven, sub_eq_add_neg]
  -- the left side
  have hA : ∫ t, ρ t * lambertSum θ (x + t) = lambertSum θ x := by
    have i1 : Integrable fun t => ρ t * lambertSum θ (x + t) := by
      have h2 := integrableOn_mul_lambertSum hφ.continuous hφb (by linarith) θ
      have h3 : Integrable fun y => φ y * (lambertSum θ y : ℂ) := by
        refine (integrableOn_iff_integrable_of_support_subset fun y hy => ?_).1 h2
        by_contra h4
        have h5 : y ≤ 0 := not_lt.1 h4
        refine hy ?_
        simp only
        rw [hφ0 y (hδx.trans ((by linarith : x ≤ -(y - x)).trans (neg_le_abs _))), zero_mul]
      have h4 := (h3.comp_add_left x).re
      refine h4.congr (.of_forall fun t => ?_)
      simp only [hφdef, add_sub_cancel_left, ← ofReal_mul]
      exact ofReal_re _
    have i2 : Integrable fun t => ρ t * lambertSum θ (x - t) := by
      refine i1.comp_neg.congr (.of_forall fun t => ?_)
      simp only [heven, sub_eq_add_neg]
    have h2 : ∫ t, (ρ t * lambertSum θ (x + t) + ρ t * lambertSum θ (x - t)) =
        ∫ t, 2 * lambertSum θ x * ρ t := by
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only
      rcases lt_or_ge |t| δ with h3 | h3
      · rw [← mul_add, hsymm t h3]; ring
      · rw [hs t h3]; ring
    rw [integral_add i1 i2, ← hodd, integral_const_mul, hone] at h2
    linarith
  -- the residue term
  have hρc : HasCompactSupport ρ := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -δ) (b := δ)) fun t ht => hs t ?_
    by_contra h
    have h2 := abs_lt.1 (not_le.1 h)
    exact ht ⟨h2.1.le, h2.2.le⟩
  have hR : ∫ t, ρ t * (π * (x + t) * (1 / 2 - θ) - 1 / 4 * Real.cot (π * θ)) =
      π * x * (1 / 2 - θ) - 1 / 4 * Real.cot (π * θ) := by
    set G : ℝ → ℝ := fun y => π * y * (1 / 2 - θ) - 1 / 4 * Real.cot (π * θ) with hG
    have hGc : Continuous G := by fun_prop
    have i1 : Integrable fun t => ρ t * G (x + t) :=
      (hρ.continuous.mul (hGc.comp (by fun_prop))).integrable_of_hasCompactSupport hρc.mul_right
    have i2 : Integrable fun t => ρ t * G (x - t) :=
      (hρ.continuous.mul (hGc.comp (by fun_prop))).integrable_of_hasCompactSupport hρc.mul_right
    have h2 : ∫ t, (ρ t * G (x + t) + ρ t * G (x - t)) = ∫ t, 2 * G x * ρ t :=
      integral_congr_ae (.of_forall fun t => by simp only [hG]; ring)
    rw [integral_add i1 i2, ← hodd, integral_const_mul, hone] at h2
    change ∫ t, ρ t * G (x + t) = G x
    linarith
  obtain ⟨e1, e2⟩ := entry_distribution h0 h1 hφ hφc
  simp only [htr] at e1 e2
  rw [hA, hR, ← ofReal_tsum, ← ofReal_add] at e2
  exact ⟨summable_ofReal.1 e1, ofReal_injective e2⟩

/-- The sketch of the proof of Theorem 6.7 needs the value `Φ₀(1) = 1/2`. With `Φ₀ = 1_{0<t≤1}` the
sum `S_{θ,Φ₀}(x)` counts the terms with `mn = x` fully at an integer `x`, and `A_θ(x)` counts them
with weight `1/2`. For `θ = 1/4` and `x = 1` the two values are `1` and `1/2`. With `Φ₀(1) = 1/2`
they agree for every `x`. -/
theorem sharp_cutoff_at_integer :
    ∑' p : ℕ+ × ℕ+, Real.sin (2 * π * p.2 * (1 / 4)) *
        (if (p.1 * p.2 / 1 : ℝ) ≤ 1 then 1 else 0) = 1 ∧
      lambertSum (1 / 4) 1 = 1 / 2 := by
  have h1 : Real.sin (2 * π * (1 : ℕ) * (1 / 4)) = 1 := by
    rw [show 2 * π * ((1 : ℕ) : ℝ) * (1 / 4) = π / 2 by push_cast; ring, Real.sin_pi_div_two]
  constructor
  · rw [tsum_eq_single (1, 1) fun p hp => ?_]
    · simpa using h1
    · rw [ite_eq_right, mul_zero]
      rw [div_one, not_le]
      have h2 : 1 < (p.1 : ℕ) * p.2 := by
        have h3 := Nat.mul_pos p.1.pos p.2.pos
        by_contra h
        have h4 := mul_eq_one.1 (by omega : (p.1 : ℕ) * p.2 = 1)
        exact hp (Prod.ext (PNat.coe_eq_one_iff.1 h4.1) (PNat.coe_eq_one_iff.1 h4.2))
      exact_mod_cast h2
  · rw [lambertSum_eq one_pos, Nat.floor_one, Finset.Icc_self, Finset.sum_singleton, divisorSin,
      Nat.divisors_one, Finset.sum_singleton, h1]
    simp

end TwoApparatuses
