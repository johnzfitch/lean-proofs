/-
The recency operator on different intervals, for "The substrate" (paper 06 of the shadow series),
Theorem 5.1, Corollary 6.1, equation (14) and the remarks of Section 5.3.

The ground states on every interval are the constants, and restriction maps those of a larger
interval onto those of a smaller one. The restriction of an eigenfunction of index `n ≥ 1` is not an
eigenfunction of index `n`. The mean over an interval is the weighted mean of the means over its
parts. A dilation of the interval carries the operator to the operator.
-/
import RecencyOperator.Gap

namespace RecencyOperator

open Real Set MeasureTheory

/-! ### Ground states -/

/-- `u` is a ground state on `[a, b]`: it lies in the domain of `L_k` and `L_k u = 0`. -/
def IsGround (k a b : ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ u', RecencyDom k a b u u' ∧ ∀ᵐ y ∂volume.restrict (Ioc a b), recencyOp k u' y = 0

section

variable {k a b : ℝ}

/-- **One ground state.** On every interval the kernel of `L_k` consists of the constants. -/
theorem isGround_iff (ha : 0 < a) (hab : a < b) {u : ℝ → ℝ} :
    IsGround k a b u ↔ ∃ c, ∀ y ∈ Icc a b, u y = c := by
  constructor
  · rintro ⟨u', h, he⟩
    obtain ⟨c, hc⟩ := recency_eigenspace ha hab h (n := 0) (he.mono fun y hy => by simp [hy])
    exact ⟨c, fun y hy => by rw [hc y hy, ymode_zero (ha.trans_le hy.1) ha, mul_one]⟩
  · rintro ⟨c, hc⟩
    have h1 : recencyOp k (fun _ => 0) = fun _ => 0 := by funext y; simp [recencyOp]
    refine ⟨fun _ => 0, ⟨fun y hy => ?_, ?_, ?_, rfl, rfl⟩, by rw [h1]; simp⟩
    · exact (hasDerivWithinAt_const y (Icc a b) c).congr hc (hc y hy)
    · simp only [mul_zero]
      exact ac_of_hasDerivAt hab.le (f' := fun _ => 0) (fun t => hasDerivAt_const _ _)
        continuous_const
    · rw [h1]; exact MemLp.zero'

lemma isGround_const (ha : 0 < a) (hab : a < b) (c : ℝ) : IsGround k a b fun _ => c :=
  (isGround_iff ha hab).2 ⟨c, fun _ _ => rfl⟩

lemma IsGround.add (ha : 0 < a) (hab : a < b) {u w : ℝ → ℝ} (hu : IsGround k a b u)
    (hw : IsGround k a b w) : IsGround k a b (u + w) := by
  obtain ⟨c, hc⟩ := (isGround_iff ha hab).1 hu
  obtain ⟨e, he⟩ := (isGround_iff ha hab).1 hw
  exact (isGround_iff ha hab).2 ⟨c + e, fun y hy => by rw [Pi.add_apply, hc y hy, he y hy]⟩

lemma IsGround.smul (ha : 0 < a) (hab : a < b) {u : ℝ → ℝ} (r : ℝ) (hu : IsGround k a b u) :
    IsGround k a b (r • u) := by
  obtain ⟨c, hc⟩ := (isGround_iff ha hab).1 hu
  exact (isGround_iff ha hab).2 ⟨r * c, fun y hy => by rw [Pi.smul_apply, hc y hy, smul_eq_mul]⟩

/-- The space of ground states on `[a, b]`, as functions on the interval. -/
def ground (k : ℝ) (ha : 0 < a) (hab : a < b) : Submodule ℝ (Icc a b → ℝ) where
  carrier := {f | ∃ u, IsGround k a b u ∧ ∀ y, f y = u y}
  zero_mem' := ⟨fun _ => 0, isGround_const ha hab 0, fun _ => rfl⟩
  add_mem' := fun ⟨_, hu, hf⟩ ⟨_, hw, hg⟩ =>
    ⟨_, hu.add ha hab hw, fun y => congrArg₂ (· + ·) (hf y) (hg y)⟩
  smul_mem' := fun r _ ⟨_, hu, hf⟩ => ⟨_, hu.smul ha hab r, fun y => congrArg (r * ·) (hf y)⟩

lemma mem_ground_iff (ha : 0 < a) (hab : a < b) {f : Icc a b → ℝ} :
    f ∈ ground k ha hab ↔ ∃ c, ∀ y, f y = c := by
  constructor
  · rintro ⟨u, hu, hf⟩
    obtain ⟨c, hc⟩ := (isGround_iff ha hab).1 hu
    exact ⟨c, fun y => by rw [hf, hc y y.2]⟩
  · rintro ⟨c, hc⟩
    exact ⟨fun _ => c, (isGround_iff ha hab).2 ⟨c, fun _ _ => rfl⟩, hc⟩

variable {a' b' : ℝ}

/-- Restriction of functions from `[a', b']` to `[a, b]`, on ground states. -/
def restrictLin (k : ℝ) (ha : 0 < a) (hab : a < b) (ha' : 0 < a') (hab' : a' < b')
    (h : Icc a b ⊆ Icc a' b') : ground k ha' hab' →ₗ[ℝ] ground k ha hab :=
  (LinearMap.funLeft ℝ ℝ (Set.inclusion h)).restrict fun f hf => by
    obtain ⟨c, hc⟩ := (mem_ground_iff ha' hab').1 hf
    exact (mem_ground_iff ha hab).2 ⟨c, fun y => hc _⟩

lemma restrictLin_bijective (ha : 0 < a) (hab : a < b) (ha' : 0 < a') (hab' : a' < b')
    (h : Icc a b ⊆ Icc a' b') : Function.Bijective (restrictLin k ha hab ha' hab' h) := by
  constructor
  · intro f g hfg
    obtain ⟨c, hc⟩ := (mem_ground_iff ha' hab').1 f.2
    obtain ⟨e, he⟩ := (mem_ground_iff ha' hab').1 g.2
    have h1 := congrFun (congrArg Subtype.val hfg) ⟨a, le_rfl, hab.le⟩
    have h2 : c = e := (hc _).symm.trans (h1.trans (he _))
    exact Subtype.ext (funext fun y => by rw [hc, he, h2])
  · intro g
    obtain ⟨c, hc⟩ := (mem_ground_iff ha hab).1 g.2
    exact ⟨⟨fun _ => c, (mem_ground_iff ha' hab').2 ⟨c, fun _ => rfl⟩⟩,
      Subtype.ext (funext fun y => (hc y).symm)⟩

/-- **Coherence.** For `[a, b] ⊆ [a', b']`, restriction maps the ground states of the larger
interval isomorphically onto those of the smaller one. It takes the function `1` to `1`. -/
noncomputable def restrictGround (k : ℝ) (ha : 0 < a) (hab : a < b) (ha' : 0 < a') (hab' : a' < b')
    (h : Icc a b ⊆ Icc a' b') : ground k ha' hab' ≃ₗ[ℝ] ground k ha hab :=
  LinearEquiv.ofBijective (restrictLin k ha hab ha' hab' h)
    (restrictLin_bijective ha hab ha' hab' h)

/-- `restrictGround` is restriction of functions. -/
theorem restrictGround_apply (ha : 0 < a) (hab : a < b) (ha' : 0 < a') (hab' : a' < b')
    (h : Icc a b ⊆ Icc a' b') (f : ground k ha' hab') (y : Icc a b) :
    (restrictGround k ha hab ha' hab' h f : Icc a b → ℝ) y = f.1 ⟨y, h y.2⟩ := rfl

/-- `R_{BA} R_{CB} = R_{CA}` for three nested intervals. -/
theorem restrictGround_trans {a'' b'' : ℝ} (ha : 0 < a) (hab : a < b) (ha' : 0 < a')
    (hab' : a' < b') (ha'' : 0 < a'') (hab'' : a'' < b'') (h : Icc a b ⊆ Icc a' b')
    (h' : Icc a' b' ⊆ Icc a'' b'') :
    (restrictGround k ha' hab' ha'' hab'' h').trans (restrictGround k ha hab ha' hab' h) =
      restrictGround k ha hab ha'' hab'' (h.trans h') :=
  LinearEquiv.ext fun _ => Subtype.ext (funext fun _ => rfl)

/-- **One function.** The functions on `{y > 0}` whose restriction to every bounded interval is a
ground state are the constants. And a ground state on one interval is the restriction of exactly one
constant. -/
theorem isGround_forall_iff {u : ℝ → ℝ} :
    ((∀ a b, 0 < a → a < b → IsGround k a b u) ↔ ∃ c, ∀ y, 0 < y → u y = c) ∧
      ∀ a b, 0 < a → a < b → IsGround k a b u → ∃! c, ∀ y ∈ Icc a b, u y = c := by
  refine ⟨⟨fun h => ⟨u 1, fun y hy => ?_⟩, ?_⟩, fun a b ha hab h => ?_⟩
  · have h1 : 0 < min y 1 := lt_min hy one_pos
    have h2 : min y 1 < max y 1 + 1 := (min_le_max).trans_lt (lt_add_one _)
    obtain ⟨c, hc⟩ := (isGround_iff h1 h2).1 (h _ _ h1 h2)
    rw [hc y ⟨min_le_left _ _, (le_max_left _ _).trans (lt_add_one _).le⟩,
      hc 1 ⟨min_le_right _ _, (le_max_right _ _).trans (lt_add_one _).le⟩]
  · rintro ⟨c, hc⟩ a b ha hab
    exact (isGround_iff ha hab).2 ⟨c, fun y hy => hc y (ha.trans_le hy.1)⟩
  · obtain ⟨c, hc⟩ := (isGround_iff ha hab).1 h
    exact ⟨c, hc, fun e he => (he a ⟨le_rfl, hab.le⟩).symm.trans (hc a ⟨le_rfl, hab.le⟩)⟩

/-! ### The gap at every length -/

/-- **A gap uniform in scope.** `λ_1 - λ_0 = (k-1)²/4 + π²/L² > (k-1)²/4`, on an interval of
hyperbolic length `L`. For `k = 1` the gap is `π²/L²`, which tends to zero as `L` grows. -/
theorem gap_uniform (k : ℝ) {L : ℝ} (hL : 0 < L) :
    lam k L 1 - lam k L 0 = (k - 1) ^ 2 / 4 + π ^ 2 / L ^ 2 ∧
      (k - 1) ^ 2 / 4 < lam k L 1 - lam k L 0 := by
  refine ⟨by rw [lam_of_ne_zero k L one_ne_zero, lam_zero]; norm_num, ?_⟩
  rw [lam_zero, sub_zero]; exact lt_lam k hL one_ne_zero

/-- For `k = 1` the gap closes as the interval grows. -/
theorem tendsto_gap_one :
    Filter.Tendsto (fun L => lam 1 L 1 - lam 1 L 0) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun L : ℝ => π ^ 2 / L ^ 2) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop two_ne_zero)
  refine h1.congr fun L => ?_
  rw [lam_of_ne_zero 1 L one_ne_zero, lam_zero]; norm_num

/-- For `k ≠ 1` the bound `‖u - P_0 u‖² ≤ V_0⁻¹ ∫ y^k |u'|² dy` holds on every interval, with the
same constant `V_0 = (k-1)²/4`. -/
theorem gap_every_scope (ha : 0 < a) (hab : a < b) (hk : k ≠ 1) {u : ℝ → ℝ}
    (h : FormDom k a b u) : ∫ y in a..b, (u y - mean k a b u) ^ 2 * y ^ (k - 2) ≤
      ((k - 1) ^ 2 / 4)⁻¹ * energy k a b u := by
  refine (gap_real ha hab h).trans ?_
  have h0 : 0 < (k - 1) ^ 2 / 4 := by have := sub_ne_zero.2 hk; positivity
  have h1 : 0 ≤ energy k a b u := intervalIntegral.integral_nonneg hab.le fun y hy =>
    mul_nonneg (rpow_nonneg (ha.le.trans hy.1) _) (sq_nonneg _)
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ h0 (lt_lam k (span_pos ha hab) one_ne_zero).le) h1

/-! ### Eigenfunctions of index `n ≥ 1` -/

/-- An eigenfunction does not vanish on any interval. -/
lemma exists_mode_ne_zero (β : ℝ) {L : ℝ} (hL : 0 < L) (n : ℕ) {p q : ℝ} (hpq : p < q) :
    ∃ t ∈ Ioo p q, mode β L n t ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 hpq
  have h1 : HasDerivAt (mode β L n) 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) hcon)
  have h2 := (hasDerivAt_mode β hL n t).unique h1
  have h3 := hcon t ht
  cases n with
  | zero => exact (exp_pos _).ne' h3
  | succ n =>
    have hμ := freq_pos hL n
    simp only [mode, dmode] at h2 h3
    set θ := freq L (n + 1) * t
    have h4 : β / freq L (n + 1) * freq L (n + 1) = β := div_mul_cancel₀ _ hμ.ne'
    have h5 : sin θ * (freq L (n + 1) ^ 2 + β ^ 2) = 0 := by
      linear_combination (-freq L (n + 1)) * h2 + β * freq L (n + 1) * h3 - β * sin θ * h4
    have h6 : sin θ = 0 := (mul_eq_zero.1 h5).resolve_right (by positivity)
    have h7 : cos θ = 0 := by rw [h6] at h3; simpa using h3
    have h8 := sin_sq_add_cos_sq θ
    rw [h6, h7] at h8; norm_num at h8

/-- An eigenfunction of `L_k` does not vanish on any part of its interval. -/
lemma exists_ne_zero (ha : 0 < a') (hab : a' < b') {u u' : ℝ → ℝ} (h : RecencyDom k a' b' u u')
    (hne : ∃ y ∈ Icc a' b', u y ≠ 0) {n : ℕ}
    (he : ∀ᵐ y ∂volume.restrict (Ioc a' b'),
      recencyOp k u' y = lam k (log (b' / a')) n * u y) {p q : ℝ} (hp : a' ≤ p) (hpq : p < q)
    (hq : q ≤ b') : ∃ y ∈ Ioo p q, u y ≠ 0 := by
  obtain ⟨c, hc⟩ := recency_eigenspace ha hab h he
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨y, hy, hy0⟩ := hne
    exact hy0 (by rw [hc y hy, zero_mul])
  have hp0 := ha.trans_le hp
  obtain ⟨t, ht, hm⟩ := exists_mode_ne_zero (shift k) (span_pos ha hab) n
    (log_lt_log (by positivity) (by gcongr) : log (p / a') < log (q / a'))
  have h1 : dil a' t ∈ Ioo p q := by
    have h2 := strictMono_dil ha ht.1
    have h3 := strictMono_dil ha ht.2
    rw [dil_log ha hp0] at h2
    rw [dil_log ha (hp0.trans hpq)] at h3
    exact ⟨h2, h3⟩
  refine ⟨_, h1, ?_⟩
  rw [hc _ ⟨hp.trans h1.1.le, h1.2.le.trans hq⟩, ymode, log_dil ha]
  have h2 : 0 < dil a' t / a' := div_pos (dil_pos ha t) ha
  exact mul_ne_zero hc0 (mul_ne_zero (rpow_pos_of_pos h2 _).ne' hm)

/-- **Excited eigenfunctions are not coherent.** Let `[a, b]` be a proper part of `[a', b']` and let
`u` be an eigenfunction on `[a', b']` for `λ_n`, `n ≥ 1`. Then the restriction of `u` to `[a, b]` is
not zero, and it is not an eigenfunction for the eigenvalue `λ_n` of `[a, b]`. -/
theorem restrict_excited (ha : 0 < a) (hab : a < b) (ha' : 0 < a') (h1 : a' ≤ a) (h2 : b ≤ b')
    (hlt : a' < a ∨ b < b') {n : ℕ} (hn : n ≠ 0) {u u' : ℝ → ℝ} (h : RecencyDom k a' b' u u')
    (hne : ∃ y ∈ Icc a' b', u y ≠ 0)
    (he : ∀ᵐ y ∂volume.restrict (Ioc a' b'),
      recencyOp k u' y = lam k (log (b' / a')) n * u y) :
    (∃ y ∈ Icc a b, u y ≠ 0) ∧ ¬ ∃ w', RecencyDom k a b u w' ∧
      ∀ᵐ y ∂volume.restrict (Ioc a b), recencyOp k w' y = lam k (log (b / a)) n * u y := by
  have hab' : a' < b' := h1.trans_lt (hab.trans_le h2)
  obtain ⟨y₀, hy₀, hu₀⟩ := exists_ne_zero ha' hab' h hne he h1 hab h2
  refine ⟨⟨y₀, Ioo_subset_Icc_self hy₀, hu₀⟩, ?_⟩
  rintro ⟨w', hw, hew⟩
  -- the length is strictly smaller, so the eigenvalue is strictly larger
  have hL : log (b / a) < log (b' / a') := by
    refine log_lt_log (div_pos (ha.trans hab) ha) ?_
    rw [div_lt_div_iff₀ ha ha']
    have hb := ha.trans hab
    rcases hlt with h3 | h3 <;> nlinarith
  have hl : lam k (log (b' / a')) n < lam k (log (b / a)) n := by
    have := span_pos ha hab
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [lam_of_ne_zero k _ hn, lam_of_ne_zero k _ hn]
    gcongr
  -- the two derivatives agree inside `[a, b]`
  have hd : ∀ y ∈ Ioo a b, w' y = u' y := fun y hy =>
    (hasDerivAt_of_mem_Ioo hw.hasDeriv hy).unique
      (hasDerivAt_of_mem_Ioo h.hasDeriv ⟨h1.trans_lt hy.1, hy.2.trans_le h2⟩)
  have h5 : ∀ᵐ y ∂volume.restrict (Ioc a b), u y = 0 := by
    filter_upwards [hew, ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc h1 h2) he,
      ae_mem_Ioo a b] with y h6 h7 hy
    have h8 : recencyOp k w' y = recencyOp k u' y := by
      rw [recencyOp, recencyOp, Filter.EventuallyEq.deriv_eq]
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      rw [hd z hz]
    rw [h6, h7] at h8
    exact (mul_eq_zero.1 (by linear_combination h8 :
      (lam k (log (b / a)) n - lam k (log (b' / a')) n) * u y = 0)).resolve_left (by linarith)
  exact hu₀ (eqOn_zero_of_ae hab (fun y hy => (hw.hasDeriv y hy).continuousWithinAt) h5 y₀
    (Ioo_subset_Icc_self hy₀))

/-! ### Means -/

/-- The mass `μ_k([a, b]) = ∫_a^b y^{k-2} dy`. -/
noncomputable def mass (k a b : ℝ) : ℝ := ∫ y in a..b, y ^ (k - 2)

lemma mass_pos (ha : 0 < a) (hab : a < b) : 0 < mass k a b := by
  have := pip_one_pos (k := k) ha hab
  simpa [pip, mass] using this

lemma mean_eq (k a b : ℝ) (u : ℝ → ℝ) : mean k a b u = (∫ y in a..b, u y * y ^ (k - 2)) /
    mass k a b := by simp [mean, pip, mass]

/-- **Assembly.** If `[t 0, t m]` is divided at `t 0 < t 1 < … < t m`, the mean over the whole is
the weighted mean of the means over the parts, with weights `μ_k(X_i) / μ_k(X)`. -/
theorem assembly {t : ℕ → ℝ} {m : ℕ} (h0 : 0 < t 0) (ht : ∀ i < m, t i < t (i + 1)) {u : ℝ → ℝ}
    (hu : ∀ i < m, IntervalIntegrable (fun y => u y * y ^ (k - 2)) volume (t i) (t (i + 1))) :
    mean k (t 0) (t m) u = ∑ i ∈ Finset.range m,
      mass k (t i) (t (i + 1)) / mass k (t 0) (t m) * mean k (t i) (t (i + 1)) u := by
  have hpos : ∀ i ≤ m, 0 < t i := fun i => by
    induction i with
    | zero => exact fun _ => h0
    | succ i ih => exact fun hi => (ih (by omega)).trans (ht i (by omega))
  rw [mean_eq, ← intervalIntegral.sum_integral_adjacent_intervals hu, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have := mass_pos (k := k) (hpos i hi.le) (ht i hi)
  rw [mean_eq]
  field_simp

/-- So the projection on the ground state of the whole interval factors through the projections on
the parts: if `q` equals the mean of `u` over each part on that part, then `q` and `u` have the same
mean over the whole. -/
theorem assembly_projection {t : ℕ → ℝ} {m : ℕ} (h0 : 0 < t 0) (ht : ∀ i < m, t i < t (i + 1))
    {u q : ℝ → ℝ}
    (hu : ∀ i < m, IntervalIntegrable (fun y => u y * y ^ (k - 2)) volume (t i) (t (i + 1)))
    (hq : ∀ i < m, ∀ y ∈ Ioo (t i) (t (i + 1)), q y = mean k (t i) (t (i + 1)) u) :
    mean k (t 0) (t m) q = mean k (t 0) (t m) u := by
  have hpos : ∀ i ≤ m, 0 < t i := fun i => by
    induction i with
    | zero => exact fun _ => h0
    | succ i ih => exact fun hi => (ih (by omega)).trans (ht i (by omega))
  have h1 : ∀ i < m, ∀ᵐ y ∂volume.restrict (Ioc (t i) (t (i + 1))),
      mean k (t i) (t (i + 1)) u * y ^ (k - 2) = q y * y ^ (k - 2) := fun i hi => by
    filter_upwards [ae_mem_Ioo (t i) (t (i + 1))] with y hy
    rw [hq i hi y hy]
  have h2 : ∀ i < m, IntervalIntegrable (fun y => mean k (t i) (t (i + 1)) u * y ^ (k - 2))
      volume (t i) (t (i + 1)) := fun i hi =>
    ((ac_rpow (hpos i hi.le) (ht i hi) (k - 2)).continuousOn.intervalIntegrable).const_mul _
  rw [assembly h0 ht hu, assembly h0 ht fun i hi => (h2 i hi).congr_ae (by
    rw [uIoc_of_le (ht i hi).le]; exact h1 i hi)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have h3 := mass_pos (k := k) (hpos i hi.le) (ht i hi)
  congr 1
  rw [mean_eq k _ _ q, eq_comm, eq_div_iff h3.ne', mass, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (ht i hi).le, intervalIntegral.integral_of_le (ht i hi).le]
  exact integral_congr_ae (h1 i hi)

/-- The mean does not commute with passing to a larger interval: the function that is `1` on
`(a, b]` and `0` elsewhere has mean `1` over `[a, b]`, and mean `μ_k([a, b]) / μ_k([a', b']) < 1`
over a larger interval. -/
theorem mean_indicator (ha : 0 < a) (hab : a < b) (ha' : 0 < a') (h1 : a' ≤ a) (h2 : b ≤ b')
    (hlt : a' < a ∨ b < b') :
    mean k a b ((Ioc a b).indicator fun _ => 1) = 1 ∧
      mean k a' b' ((Ioc a b).indicator fun _ => 1) = mass k a b / mass k a' b' ∧
      mass k a b / mass k a' b' < 1 := by
  have hab' : a' < b' := h1.trans_lt (hab.trans_le h2)
  have key : ∀ {p q : ℝ}, p < q → p ≤ a → b ≤ q →
      ∫ y in p..q, (Ioc a b).indicator (fun _ => 1) y * y ^ (k - 2) = mass k a b := by
    intro p q hpq hp hq
    rw [mass, intervalIntegral.integral_of_le hpq.le, intervalIntegral.integral_of_le hab.le]
    have e : (fun y => (Ioc a b).indicator (fun _ => (1 : ℝ)) y * y ^ (k - 2)) =
        (Ioc a b).indicator fun y => y ^ (k - 2) := by
      funext y; by_cases hy : y ∈ Ioc a b <;> simp [hy]
    rw [e, setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 (Ioc_subset_Ioc hp hq)]
  have h3 := mass_pos (k := k) ha hab
  have hint : ∀ {p q : ℝ}, 0 < p → 0 < q →
      IntervalIntegrable (fun y => y ^ (k - 2)) volume p q := fun {p q} hp hq =>
    ContinuousOn.intervalIntegrable (continuousOn_id.rpow_const fun y hy =>
      .inl (lt_of_lt_of_le (lt_min hp hq) hy.1).ne')
  have hb := ha.trans hab
  have hb' := ha'.trans hab'
  have hnn : ∀ {p q : ℝ}, 0 < p → p ≤ q → 0 ≤ mass k p q := fun {p q} hp hpq =>
    intervalIntegral.integral_nonneg hpq fun y hy => rpow_nonneg (hp.le.trans hy.1) _
  refine ⟨by rw [mean_eq, key hab le_rfl le_rfl, div_self h3.ne'], by
    rw [mean_eq, key hab' h1 h2], (div_lt_one (mass_pos ha' hab')).2 ?_⟩
  have h4 : mass k a' b' = mass k a' a + mass k a b + mass k b b' := by
    rw [mass, mass, mass, mass, intervalIntegral.integral_add_adjacent_intervals (hint ha' ha)
      (hint ha hb), intervalIntegral.integral_add_adjacent_intervals (hint ha' hb) (hint hb hb')]
  have h5 := hnn ha' h1
  have h6 := hnn hb h2
  rcases hlt with h7 | h7
  · linarith [mass_pos (k := k) ha' h7]
  · linarith [mass_pos (k := k) hb h7]

/-! ### Dilations -/

/-- The dilation `(V_c u)(y) = c^{-(k-1)/2} u(y / c)`. -/
noncomputable def dilate (k c : ℝ) (u : ℝ → ℝ) (y : ℝ) : ℝ := c ^ (-shift k) * u (y / c)

/-- In the variable `t` measured from the left end of the interval, the dilation is the identity. -/
lemma liou_dilate {c : ℝ} (hc : 0 < c) (ha : 0 < a) (u : ℝ → ℝ) :
    liou k (c * a) (dilate k c u) = liou k a u := by
  funext t
  have h1 : dil (c * a) t = c * dil a t := by rw [dil, dil, mul_assoc]
  have h2 : c ^ shift k * c ^ (-shift k) = 1 := by rw [← rpow_add hc]; simp
  rw [liou, liou, dilate, h1, mul_div_cancel_left₀ _ hc.ne', mul_rpow hc.le (dil_pos ha t).le]
  linear_combination (dil a t ^ shift k * u (dil a t)) * h2

lemma dliou_dilate {c : ℝ} (hc : 0 < c) (ha : 0 < a) (u u' : ℝ → ℝ) :
    dliou k (c * a) (dilate k c u) (fun y => dilate k c u' y / c) = dliou k a u u' := by
  funext t
  have h1 : dil (c * a) t = c * dil a t := by rw [dil, dil, mul_assoc]
  have h2 : c ^ shift k * c ^ (-shift k) = 1 := by rw [← rpow_add hc]; simp
  rw [dliou, dliou, dilate, dilate, h1, mul_div_cancel_left₀ _ hc.ne',
    mul_rpow hc.le (dil_pos ha t).le]
  field_simp
  linear_combination (dil a t ^ shift k * (shift k * u (dil a t) + dil a t * u' (dil a t))) * h2

/-- `V_c` has the inverse `V_{1/c}`. -/
lemma dilate_inv {c : ℝ} (hc : 0 < c) (u : ℝ → ℝ) : dilate k c (dilate k c⁻¹ u) = u := by
  funext y
  have h1 : c ^ (-shift k) * c⁻¹ ^ (-shift k) = 1 := by
    rw [← mul_rpow hc.le (inv_pos.2 hc).le, mul_inv_cancel₀ hc.ne', one_rpow]
  rw [dilate, dilate, ← mul_assoc, h1, one_mul, div_inv_eq_mul, div_mul_cancel₀ _ hc.ne']

/-- `V_c` maps `L²(y^{k-2} dy)` on `[a, b]` to `L²(y^{k-2} dy)` on `[c a, c b]`, and only functions
in `L²`. With `dilate_inv` and the first part of `dilation` it is unitary. -/
lemma memLp_dilate {c : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a < b) {u : ℝ → ℝ} :
    MemLp (dilate k c u) 2 (muP k (c * a) (c * b)) ↔ MemLp u 2 (muP k a b) := by
  have h1 : 0 < c * a := by positivity
  have h2 : c * a < c * b := by gcongr
  rw [muP_eq h1 h2, muP_eq ha hab, memLp_liou h1 measurableSet_Ioc, memLp_liou ha measurableSet_Ioc,
    liou_dilate hc ha, mul_div_mul_left _ _ hc.ne']

/-- **Dilation covariance.** `V_c` preserves the inner product, it maps the domain of `L_k` on
`[a, b]` onto the domain on `[c a, c b]`, Neumann conditions included, and `L_k V_c u = V_c L_k u`
almost everywhere. The two intervals have the same hyperbolic length, so they have the same
eigenvalues. -/
theorem dilation {c : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a < b) :
    (∀ u w, pip k (c * a) (c * b) (dilate k c u) (dilate k c w) = pip k a b u w) ∧
      (∀ u u', RecencyDom k (c * a) (c * b) (dilate k c u) (fun y => dilate k c u' y / c) ↔
        RecencyDom k a b u u') ∧
      (∀ u u', RecencyDom k a b u u' →
        recencyOp k (fun y => dilate k c u' y / c) =ᵐ[volume.restrict (Ioc (c * a) (c * b))]
          dilate k c (recencyOp k u')) ∧
      ∀ n, lam k (log (c * b / (c * a))) n = lam k (log (b / a)) n := by
  have h1 : 0 < c * a := by positivity
  have h2 : c * a < c * b := by gcongr
  have h3 : c * b / (c * a) = b / a := mul_div_mul_left _ _ hc.ne'
  have hdom : ∀ u u', RecencyDom k (c * a) (c * b) (dilate k c u) (fun y => dilate k c u' y / c) ↔
      RecencyDom k a b u u' := fun u u' => by
    rw [recencyDom_iff h1 h2, recencyDom_iff ha hab, h3, liou_dilate hc ha, dliou_dilate hc ha]
  refine ⟨fun u w => ?_, hdom, fun u u' h => ?_, fun n => by rw [h3]⟩
  · rw [pip_eq h1 h2, pip_eq ha hab, muP_eq h1 h2, muP_eq ha hab,
      ← integral_liou_mul_liou h1 measurableSet_Ioc, ← integral_liou_mul_liou ha measurableSet_Ioc,
      h3, liou_dilate hc ha, liou_dilate hc ha]
  · have h4 := ((hdom u u').2 h).liou_op h1 h2
    rw [h3, liou_dilate hc ha, dliou_dilate hc ha] at h4
    have h5 := h4.trans (h.liou_op ha hab).symm
    rw [← liou_dilate hc ha] at h5
    rw [Filter.EventuallyEq, ← ae_muP_iff (k := k) h1, muP_eq h1 h2, ae_muOn h1 measurableSet_Ioc,
      h3]
    filter_upwards [h5] with t ht
    exact mul_left_cancel₀ (rpow_pos_of_pos (dil_pos h1 t) (shift k)).ne' ht

end

end RecencyOperator
