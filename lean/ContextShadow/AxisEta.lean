/-
"Every Context Casts a Shadow", Proposition 4.11, continued from `AxisConditioning.lean`: the
functions `η(24tτ)` on the imaginary axis.

`η` is positive on the axis, because it is a product of positive numbers there. So for a shadow
`Σ_t c_t η(24tτ)` with `c_t ≥ 0`, as in Proposition D.1, nothing cancels on the axis
(`eta_sum_no_cancellation`). For a shadow that changes its sign on the axis this fails:
`axis_cancellation_of_sign_change` has a function `η(24τ) - c η(48τ)` and two nodes for which the
quadrature sum is zero on the axis, with terms that are not zero, and is not zero at `x = 1`. That
all these functions are cusp forms of weight `1/2` is in `EtaCombination.lean`.
-/
import ContextShadow.AxisConditioning
import ContextShadow.EtaCusp
import ContextShadow.EtaDense

namespace ContextShadow

open Complex hiding eta
open MeasureTheory Set Filter Topology ComplexConjugate
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-! ### The series of `η(24τ)` -/

/-- The coefficients of `η(24τ) = q - q^25 - q^49 + q^121 + q^169 - …`, indexed by `n - 1`:
`(-1)^k` at `n = (6k-1)²`, `k ∈ ℤ`, and `0` elsewhere. -/
noncomputable def etaCoeff : ℕ → ℂ :=
  Function.extend (fun k : ℤ => (6 * k - 1).natAbs ^ 2 - 1) (fun k => ((k.negOnePow : ℤ) : ℂ)) 0

lemma sq_index_pos (k : ℤ) : 1 ≤ (6 * k - 1).natAbs ^ 2 :=
  Nat.one_le_pow _ _ (by omega)

lemma sq_index_injective : Function.Injective fun k : ℤ => (6 * k - 1).natAbs ^ 2 - 1 := by
  intro k l h
  have h1 := sq_index_pos k
  have h2 := sq_index_pos l
  simp only at h
  have h3 : (6 * k - 1).natAbs ^ 2 = (6 * l - 1).natAbs ^ 2 := by omega
  have h4 := Nat.pow_left_injective (n := 2) (by norm_num) h3
  omega

lemma etaCoeff_apply (k : ℤ) : etaCoeff ((6 * k - 1).natAbs ^ 2 - 1) = ((k.negOnePow : ℤ) : ℂ) :=
  sq_index_injective.extend_apply _ _ k

lemma etaCoeff_eq_zero {n : ℕ} (h : ∀ k : ℤ, (6 * k - 1).natAbs ^ 2 - 1 ≠ n) : etaCoeff n = 0 :=
  Function.extend_apply' _ _ _ (by rintro ⟨k, hk⟩; exact h k hk)

lemma norm_etaCoeff_le (n : ℕ) : ‖etaCoeff n‖ ≤ 1 := by
  by_cases h : ∃ k : ℤ, (6 * k - 1).natAbs ^ 2 - 1 = n
  · obtain ⟨k, rfl⟩ := h
    rw [etaCoeff_apply]
    rcases Int.units_eq_one_or k.negOnePow with h | h <;> simp [h]
  · rw [etaCoeff_eq_zero (by simpa using h)]; simp

/-- **The series of `η(24τ)`** on the whole upper half-plane, a form of the pentagonal number
theorem. -/
theorem eta_isQSeries : IsQSeries etaCoeff (fun τ => ModularForm.eta (24 * τ)) := by
  intro τ hτ
  set q : ℂ := exp (2 * Real.pi * I * τ) with hq
  have hq1 : ‖q‖ < 1 := by
    rw [hq, norm_exp, Real.exp_lt_one_iff]
    have : 2 * (Real.pi : ℂ) * I * τ = ((2 * Real.pi : ℝ) : ℂ) * (I * τ) := by push_cast; ring
    rw [this, re_ofReal_mul]
    have := mul_pos Real.pi_pos hτ
    simp only [I_mul_re]
    linarith
  have hX : exp (2 * Real.pi * I * (24 * τ)) = q ^ 24 := by
    rw [hq, ← exp_nat_mul]; congr 1; push_cast; ring
  have hX' : Function.Periodic.qParam 24 (24 * τ) = q := by
    rw [Function.Periodic.qParam, hq]; congr 1; push_cast; ring
  have hX1 : ‖q ^ 24‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq1 (by norm_num)
  have h1 : ModularForm.eta (24 * τ) = q * eulerFunction (q ^ 24) := by
    rw [ModularForm.eta, hX', eulerFunction_eq_tprod hX1]
    simp_rw [ModularForm.eta_q_eq_pow, hX]
  beta_reduce
  rw [h1]
  refine (sq_index_injective.hasSum_iff fun n hn => ?_).1 ?_
  · rw [etaCoeff_eq_zero (fun k hk => hn ⟨k, hk⟩), zero_mul]
  · refine ((hasSum_eulerFunction_pentagonal hX1).mul_left _).congr_fun fun k => ?_
    simp only [Function.comp_apply]
    rw [etaCoeff_apply, Nat.sub_add_cancel (sq_index_pos k), ← pentagonal_eq,
      show 2 * (Real.pi : ℂ) * I * ((1 + 24 * pentagonal k : ℕ) : ℂ) * τ =
        ((1 + 24 * pentagonal k : ℕ) : ℂ) * (2 * Real.pi * I * τ) by ring, exp_nat_mul, ← hq]
    ring

/-! ### The sign of `η` on the axis -/

/-- `η(24tτ)` is positive on the imaginary axis. -/
theorem eta_axis_pos {t : ℕ} (ht : t ≠ 0) {y : ℝ} (hy : 0 < y) : 0 < etaAxis t y := by
  have hspec := (etaAxis_spec ht hy).2
  set z : ℂ := 24 * t * (I * y) with hz
  have ht' : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht
  have hzim : 0 < z.im := by
    have : z = ((24 * t * y : ℝ) : ℂ) * I := by rw [hz]; push_cast; ring
    rw [this, im_ofReal_mul, I_im, mul_one]; positivity
  have hne : ModularForm.eta z ≠ 0 := ModularForm.eta_ne_zero hzim
  -- the product has nonnegative factors
  have hq : ∀ n : ℕ, ∃ r : ℝ, 0 ≤ r ∧ 1 - ModularForm.eta_q n z = r := fun n => by
    refine ⟨1 - Real.exp (-(2 * Real.pi * (n + 1) * (24 * t * y))), ?_, ?_⟩
    · rw [sub_nonneg, Real.exp_le_one_iff]
      have := Real.pi_pos
      have : 0 ≤ 2 * Real.pi * (n + 1) * (24 * t * y) := by positivity
      linarith
    · rw [ModularForm.eta_q_eq_pow, ← exp_nat_mul]
      push_cast
      congr 2
      rw [hz]
      linear_combination (2 * Real.pi * (n + 1) * (24 * t * y) : ℂ) * I_mul_I
  choose r hr0 hr using hq
  have hp : ∃ s : ℝ, 0 ≤ s ∧ ∏' n, (1 - ModularForm.eta_q n z) = s := by
    by_cases hm : Multipliable fun n => 1 - ModularForm.eta_q n z
    · have h1 : HasProd (fun n => (r n : ℂ)) (∏' n, (1 - ModularForm.eta_q n z)) := by
        simpa only [hr] using hm.hasProd
      have h2 : ∏' n, (1 - ModularForm.eta_q n z) ∈ (fun s : ℝ => (s : ℂ)) '' Ici 0 := by
        have hcl : IsClosed ((fun s : ℝ => (s : ℂ)) '' Ici 0) :=
          isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici
        refine hcl.mem_of_tendsto h1 (Eventually.of_forall fun S => ?_)
        exact ⟨∏ n ∈ S, r n, Finset.prod_nonneg fun n _ => hr0 n, by push_cast; rfl⟩
      obtain ⟨s, hs, h3⟩ := h2
      exact ⟨s, hs, h3.symm⟩
    · exact ⟨1, zero_le_one, by rw [tprod_eq_one_of_not_multipliable hm]; simp⟩
  obtain ⟨s, hs0, hs⟩ := hp
  have hX : Function.Periodic.qParam 24 z = ((Real.exp (-(2 * Real.pi * t * y)) : ℝ) : ℂ) := by
    rw [Function.Periodic.qParam, ofReal_exp, hz]
    congr 1
    push_cast
    linear_combination (2 * Real.pi * t * y : ℂ) * I_mul_I
  have h1 : etaAxis t y = Real.exp (-(2 * Real.pi * t * y)) * s := by
    have h2 : (etaAxis t y : ℂ) = ((Real.exp (-(2 * Real.pi * t * y)) * s : ℝ) : ℂ) := by
      rw [hspec, ModularForm.eta, hX, hs]; push_cast; ring
    exact_mod_cast h2
  refine lt_of_le_of_ne (by rw [h1]; positivity) fun h0 => hne ?_
  rw [← hspec, ← h0, ofReal_zero]

/-- **On the axis nothing cancels for a combination of the `η(24tτ)` with coefficients `≥ 0`.** The
condition number of the integral over `[ε, Y]` is one. -/
theorem eta_sum_no_cancellation (k : ℝ) (S : Finset ℕ) (hS : ∀ t ∈ S, t ≠ 0) {c : ℕ → ℝ}
    (hc : ∀ t ∈ S, 0 ≤ c t) {y ε Y : ℝ} (hy : 0 ≤ y) (hε : 0 < ε) (hY : ε ≤ Y) :
    ‖∫ s in ε..Y, vertIntegrand k
        (fun τ => ∑ t ∈ S, (c t : ℂ) * ModularForm.eta (24 * t * τ)) y 0 s‖ =
      ∫ s in ε..Y, ‖vertIntegrand k
        (fun τ => ∑ t ∈ S, (c t : ℂ) * ModularForm.eta (24 * t * τ)) y 0 s‖ := by
  refine axis_no_cancellation_integral (ζ := 1) (r := fun s => ∑ t ∈ S, c t * etaAxis t s) hy
    (fun s hs => Finset.sum_nonneg fun t ht =>
      mul_nonneg (hc t ht) (eta_axis_pos (hS t ht) hs).le) (fun s hs => ?_) hε hY
  rw [mul_one, ofReal_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [ofReal_mul, (etaAxis_spec (hS t ht) hs).2, mul_comm (s : ℂ) I]

/-! ### A shadow that changes sign -/

variable {k : ℝ} {b : ℕ → ℂ} {g : ℂ → ℂ}

lemma IsQSeries.sub_one (h : IsQSeries b g) {τ : ℂ} (hτ : 0 < τ.im) : g (-1 + τ) = g τ := by
  have h1 := h (-1 + τ) (by simpa using hτ)
  refine h1.unique ((h τ hτ).congr_fun fun n => ?_)
  congr 1
  have : 2 * (Real.pi : ℂ) * I * (n + 1 : ℕ) * (-1 + τ) =
      2 * Real.pi * I * (n + 1 : ℕ) * τ - (n + 1 : ℕ) * (2 * Real.pi * I) := by ring
  rw [this, exp_sub, exp_nat_mul_two_pi_mul_I, div_one]

lemma etaAxis_two (t : ℝ) : etaAxis 2 t = etaAxis 1 (2 * t) := by
  rw [etaAxis, etaAxis]; congr 2; push_cast; ring

lemma tendsto_etaAxis_one :
    Tendsto (fun t : ℝ => Real.exp (2 * Real.pi * t) * etaAxis 1 t) atTop (𝓝 1) := by
  -- the terms after the first one
  have hb0 : etaCoeff 0 = 1 := by simpa using etaCoeff_apply 0
  have h2 : IsQSeries (fun n => if n = 0 then 0 else etaCoeff n)
      (fun τ => ModularForm.eta (24 * τ) - exp (2 * Real.pi * I * (0 + 1 : ℕ) * τ)) := by
    intro τ hτ
    have h3 := (eta_isQSeries τ hτ).update 0 0
    rw [zero_sub, neg_add_eq_sub, hb0, one_mul] at h3
    convert h3 using 1
    funext n
    by_cases hn : n = 0
    · subst hn; simp
    · rw [Function.update_of_ne hn]; simp [hn]
  set K := absSeries (fun n => if n = 0 then 0 else etaCoeff n) 0 1 with hK
  have h4 : Tendsto (fun t : ℝ => K * Real.exp (4 * Real.pi) * Real.exp (-(2 * Real.pi * t))) atTop
      (𝓝 0) := by
    have h5 : Tendsto (fun t : ℝ => Real.exp (-(2 * Real.pi * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * Real.pi))
    simpa using h5.const_mul (K * Real.exp (4 * Real.pi))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun t =>
    norm_nonneg _) ?_ h4)
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : 0 < t := by linarith
  have h5 := (h2.norm_iteratedDeriv_le 0 0 ht0).trans
    (absSeries_tail h2 (m := 0) (fun n hn => by simp [Nat.le_zero.1 hn]) 0 one_pos ht)
  rw [iteratedDeriv_zero, ← hK] at h5
  have h6 : ((etaAxis 1 t - Real.exp (-(2 * Real.pi * t)) : ℝ) : ℂ) =
      ModularForm.eta (24 * (((0 : ℝ) : ℂ) + t * I)) -
        exp (2 * Real.pi * I * (0 + 1 : ℕ) * (((0 : ℝ) : ℂ) + t * I)) := by
    rw [ofReal_sub, (etaAxis_spec one_ne_zero ht0).2, ofReal_exp]
    congr 2
    · push_cast; ring
    · push_cast; linear_combination (-(2 * Real.pi * t) : ℂ) * I_mul_I
  rw [← h6, norm_real] at h5
  have h7 : Real.exp (2 * Real.pi * t) * etaAxis 1 t - 1 =
      Real.exp (2 * Real.pi * t) * (etaAxis 1 t - Real.exp (-(2 * Real.pi * t))) := by
    rw [mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h7, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_left_comm, mul_assoc K, ← Real.exp_add, ← Real.exp_add]
  congr 2; push_cast; ring

/-- The quotient `η(24·it)/η(48·it)` is not constant for `t ≥ ε`. -/
lemma exists_ratio_ne {ε : ℝ} (hε : 0 < ε) :
    ∃ Y > ε, etaAxis 1 Y * etaAxis 2 ε ≠ etaAxis 1 ε * etaAxis 2 Y := by
  by_contra! h
  have h1 := tendsto_etaAxis_one
  have h2 : Tendsto (fun t : ℝ => Real.exp (2 * Real.pi * t) * etaAxis 2 t) atTop (𝓝 0) := by
    have h3 : Tendsto (fun t : ℝ => 2 * t) atTop atTop :=
      tendsto_id.const_mul_atTop two_pos
    have h4 : Tendsto (fun t : ℝ => Real.exp (-(2 * Real.pi * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * Real.pi))
    have h5 := h4.mul (h1.comp h3)
    rw [zero_mul] at h5
    refine h5.congr fun t => ?_
    simp only [Function.comp_apply]
    rw [etaAxis_two, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have h3 := (h1.mul_const (etaAxis 2 ε)).congr' (f₂ := fun t => etaAxis 1 ε *
    (Real.exp (2 * Real.pi * t) * etaAxis 2 t)) (by
      filter_upwards [eventually_gt_atTop ε] with t ht
      linear_combination Real.exp (2 * Real.pi * t) * h t ht)
  have h4 := tendsto_nhds_unique h3 (h2.const_mul _)
  rw [one_mul, mul_zero] at h4
  exact (eta_axis_pos two_ne_zero hε).ne' h4

/-- **The sign hypothesis of `axis_no_cancellation` is needed.** Let `k > 0`, `y ≥ 0` and `ε > 0`.
There is `Y > ε` such that for all weights `w₀, w₁ > 0` some `c > 0` has the following property. For
the cusp form `g(τ) = η(24τ) - c η(48τ)` (`eta_sub_isCuspForm`) and the two nodes `ε`, `Y` the
quadrature sum is zero on the axis although its two terms are not zero, and at `x = 1` it is not
zero. So the condition number of a quadrature sum can be infinite on the axis and finite off it. -/
theorem axis_cancellation_of_sign_change (hk : 0 < k) {y ε : ℝ} (hy : 0 ≤ y) (hε : 0 < ε) :
    ∃ Y > ε, ∀ w₀ w₁ : ℝ, 0 < w₀ → 0 < w₁ → ∃ c : ℝ, 0 < c ∧
      let F := vertIntegrand k
        (fun τ => ModularForm.eta (24 * τ) - c * ModularForm.eta (48 * τ)) y
      F 0 ε ≠ 0 ∧ F 0 Y ≠ 0 ∧ w₀ * F 0 ε + w₁ * F 0 Y = 0 ∧
        w₀ * F 1 ε + w₁ * F 1 Y ≠ 0 := by
  obtain ⟨Y, hY, hne⟩ := exists_ratio_ne hε
  refine ⟨Y, hY, fun w₀ w₁ hw₀ hw₁ => ?_⟩
  have hY0 : 0 < Y := hε.trans hY
  have hr₀ : 0 < ε + y := by linarith
  have hr₁ : 0 < Y + y := by linarith
  have a₀ := eta_axis_pos one_ne_zero hε
  have a₁ := eta_axis_pos one_ne_zero hY0
  have b₀ := eta_axis_pos two_ne_zero hε
  have b₁ := eta_axis_pos two_ne_zero hY0
  have q₀ : 0 < (ε + y) ^ (-k) := Real.rpow_pos_of_pos hr₀ _
  have q₁ : 0 < (Y + y) ^ (-k) := Real.rpow_pos_of_pos hr₁ _
  set p₀ := w₀ * (ε + y) ^ (-k) with hp₀
  set p₁ := w₁ * (Y + y) ^ (-k) with hp₁
  have hp₀0 : 0 < p₀ := by positivity
  have hp₁0 : 0 < p₁ := by positivity
  set c := (p₀ * etaAxis 1 ε + p₁ * etaAxis 1 Y) / (p₀ * etaAxis 2 ε + p₁ * etaAxis 2 Y) with hc
  set G : ℝ → ℝ := fun t => etaAxis 1 t - c * etaAxis 2 t with hG
  have hsum : p₀ * G ε + p₁ * G Y = 0 := by
    have h1 : c * (p₀ * etaAxis 2 ε + p₁ * etaAxis 2 Y) = p₀ * etaAxis 1 ε + p₁ * etaAxis 1 Y :=
      div_mul_cancel₀ _ (by positivity)
    simp only [hG]; linarith
  have hG₀ : G ε ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_add] at hsum
    have h1 : G Y = 0 := (mul_eq_zero.1 hsum).resolve_left hp₁0.ne'
    simp only [hG] at h0 h1
    exact hne (by linear_combination etaAxis 2 ε * h1 - etaAxis 2 Y * h0)
  have hG₁ : G Y ≠ 0 := fun h0 => by
    rw [h0, mul_zero, add_zero] at hsum
    exact hG₀ ((mul_eq_zero.1 hsum).resolve_left hp₀0.ne')
  -- the values of the shadow on the paths `x = 0` and `x = 1`
  have hval : ∀ t : ℝ, 0 < t → ModularForm.eta (24 * (t * I)) - c * ModularForm.eta (48 * (t * I)) =
      (G t : ℂ) := fun t ht => by
    simp only [hG]
    rw [ofReal_sub, ofReal_mul, (etaAxis_spec one_ne_zero ht).2, (etaAxis_spec two_ne_zero ht).2]
    congr 3 <;> push_cast <;> ring_nf
  have hper : ∀ t : ℝ, 0 < t → ModularForm.eta (24 * (((-1 : ℝ) : ℂ) + t * I)) -
      c * ModularForm.eta (48 * (((-1 : ℝ) : ℂ) + t * I)) = (G t : ℂ) := fun t ht => by
    have h1 : ∀ τ : ℂ, 0 < τ.im → ModularForm.eta (24 * (-1 + τ)) = ModularForm.eta (24 * τ) :=
      fun τ hτ => eta_isQSeries.sub_one hτ
    have h2 : ModularForm.eta (48 * (-1 + (t : ℂ) * I)) = ModularForm.eta (48 * (t * I)) := by
      have e1 := h1 (2 * (-1 + t * I) + 1) (by simpa using ht)
      have e2 := h1 (2 * (t * I)) (by simpa using ht)
      rw [show (48 : ℂ) * (-1 + t * I) = 24 * (-1 + (2 * (-1 + t * I) + 1)) by ring, e1,
        show (24 : ℂ) * (2 * (-1 + t * I) + 1) = 24 * (-1 + 2 * (t * I)) by ring, e2]
      congr 1; ring
    rw [← hval t ht, ofReal_neg, ofReal_one, h1 _ (by simpa using ht), h2]
  have hF₀ : ∀ t : ℝ, 0 < t → vertIntegrand k
      (fun τ => ModularForm.eta (24 * τ) - c * ModularForm.eta (48 * τ)) y 0 t =
        (((t + y) ^ (-k) * G t : ℝ) : ℂ) * I ^ (-(k : ℂ)) := fun t ht => by
    have h2 : ((-0 : ℝ) : ℂ) + (t : ℂ) * I = t * I := by simp
    rw [vertIntegrand_eq_scaled k _ 0 (by linarith), h2, hval t ht, conj_ofReal, ofReal_zero,
      zero_mul, zero_add]
    push_cast; ring
  have hF₁ : ∀ t : ℝ, 0 < t → ‖vertIntegrand k
      (fun τ => ModularForm.eta (24 * τ) - c * ModularForm.eta (48 * τ)) y 1 t‖ =
        |G t| * ‖((1 : ℝ) : ℂ) + ((t + y : ℝ) : ℂ) * I‖ ^ (-k) := fun t ht => by
    rw [vertIntegrand, hper t ht, norm_mul, RCLike.norm_conj, norm_real, Real.norm_eq_abs,
      ← ofReal_neg, norm_cpow_real]
  have hI : I ^ (-(k : ℂ)) ≠ 0 := by
    rw [cpow_ne_zero_iff_of_exponent_ne_zero (by simpa using hk.ne')]; exact I_ne_zero
  refine ⟨c, by positivity, ?_, ?_, ?_, fun h0 => ?_⟩
  · rw [hF₀ ε hε]
    exact mul_ne_zero (by exact_mod_cast mul_ne_zero q₀.ne' hG₀) hI
  · rw [hF₀ Y hY0]
    exact mul_ne_zero (by exact_mod_cast mul_ne_zero q₁.ne' hG₁) hI
  · rw [hF₀ ε hε, hF₀ Y hY0]
    have h1 : ((p₀ * G ε + p₁ * G Y : ℝ) : ℂ) = 0 := by rw [hsum]; simp
    rw [hp₀, hp₁] at h1
    push_cast at h1 ⊢
    linear_combination I ^ (-(k : ℂ)) * h1
  · -- at `x = 1` the two terms have different moduli
    set ρ₀ := ‖((1 : ℝ) : ℂ) + ((ε + y : ℝ) : ℂ) * I‖ with hρ₀
    set ρ₁ := ‖((1 : ℝ) : ℂ) + ((Y + y : ℝ) : ℂ) * I‖ with hρ₁
    have s₀ : ρ₀ ^ 2 = 1 + (ε + y) ^ 2 := by
      rw [hρ₀, norm_add_mul_I, Real.sq_sqrt (by positivity)]; ring
    have s₁ : ρ₁ ^ 2 = 1 + (Y + y) ^ 2 := by
      rw [hρ₁, norm_add_mul_I, Real.sq_sqrt (by positivity)]; ring
    have r₀ : 0 < ρ₀ := lt_of_lt_of_le hr₀ (norm_vert 1 (ε + y)).1
    have r₁ : 0 < ρ₁ := lt_of_lt_of_le hr₁ (norm_vert 1 (Y + y)).1
    have h1 : w₀ * (|G ε| * ρ₀ ^ (-k)) = w₁ * (|G Y| * ρ₁ ^ (-k)) := by
      have h2 := congrArg norm (eq_neg_of_add_eq_zero_left h0)
      rwa [norm_neg, norm_mul, norm_mul, hF₁ ε hε, hF₁ Y hY0, norm_real, norm_real,
        Real.norm_of_nonneg hw₀.le, Real.norm_of_nonneg hw₁.le] at h2
    have h2 : p₀ * |G ε| = p₁ * |G Y| := by
      have h3 := congrArg abs (eq_neg_of_add_eq_zero_left hsum)
      rwa [abs_neg, abs_mul p₀, abs_mul p₁, abs_of_pos hp₀0, abs_of_pos hp₁0] at h3
    have g₀ := abs_pos.2 hG₀
    have g₁ := abs_pos.2 hG₁
    have h3 : (ρ₀ / (ε + y)) ^ (-k) = (ρ₁ / (Y + y)) ^ (-k) := by
      rw [Real.div_rpow r₀.le hr₀.le, Real.div_rpow r₁.le hr₁.le, div_eq_div_iff q₀.ne' q₁.ne']
      have h4 : w₀ * |G ε| * w₁ * |G Y| ≠ 0 := by positivity
      refine mul_left_cancel₀ h4 ?_
      rw [hp₀, hp₁] at h2
      linear_combination (w₁ * |G Y| * (Y + y) ^ (-k)) * h1 -
        (w₁ * |G Y| * ρ₁ ^ (-k)) * h2
    have h4 : ρ₀ / (ε + y) = ρ₁ / (Y + y) :=
      (Real.rpow_left_inj (by positivity) (by positivity) (by linarith : -k ≠ 0)).1 h3
    have h5 := congrArg (· ^ 2) h4
    simp only [div_pow, s₀, s₁] at h5
    rw [div_eq_div_iff (by positivity) (by positivity)] at h5
    nlinarith

end ContextShadow
