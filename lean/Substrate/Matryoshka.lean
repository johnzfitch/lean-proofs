/-
"The Substrate" (paper 06 of the shadow series), Theorem 5.1 and Section 5.3: the ground states of
`L_k` on nested intervals.

* (1) On every bounded interval the lowest eigenvalue is `0`, its eigenspace is spanned by the
  function `1`, and the spectral projection `P_0(X)` is the mean with respect to `μ_k`.
* (2) The other eigenvalues are `(k-1)²/4 + n² π² / T²`, so the gap is larger than `(k-1)²/4` on
  every interval.
* (3) Restriction to a smaller interval maps the ground states isomorphically onto the ground
  states. It maps no eigenfunction of index `n ≥ 1` to an eigenfunction of index `n`.
* (4) If the interval is divided into parts, the mean over the whole is the weighted mean of the
  means over the parts: `P_0(X) Q = P_0(X)`.
* Section 5.3: `P_0` does not commute with extension by zero.

All statements hold for every real `k`. The paper assumes `k ≠ 1`, which is needed only for
`(k-1)²/4 > 0`.
-/
import Substrate.Operator

namespace Substrate

open RecencyOperator Real Set MeasureTheory

/-- The bound `V_0 = (k-1)²/4` on the gap. -/
noncomputable def V0 (k : ℝ) : ℝ := (k - 1) ^ 2 / 4

/-- The constant function `c` as an element of `L²(X, dμ_k)`. -/
noncomputable def const (k : ℝ) (X : Interval) (c : ℝ) : L2 k X := Lp.const 2 (mu k X) c

/-- The space of ground states `𝒢(X) = ker L_k|_X`: the `v` in the domain with `L_k v = 0`. -/
def ground (k : ℝ) (X : Interval) : Submodule ℝ (L2 k X) := eigenspace k X 0

/-- The mass `μ_k(X) = ∫_a^b y^{k-2} dy`. -/
noncomputable abbrev Interval.mass (k : ℝ) (X : Interval) : ℝ := RecencyOperator.mass k X.a X.b

/-- The mean of `v` over `X` with respect to `μ_k`:
`(∫_a^b v y^{k-2} dy) / (∫_a^b y^{k-2} dy)`. -/
noncomputable def avg (k : ℝ) (X : Interval) (v : ℝ → ℝ) : ℝ :=
  (∫ y in X.a..X.b, v y * y ^ (k - 2)) / X.mass k

section

variable {k : ℝ} {X Y : Interval}

lemma const_ae (k : ℝ) (X : Interval) (c : ℝ) : const k X c =ᵐ[mu k X] fun _ => c :=
  Lp.coeFn_const ..

lemma const_eq_smul (c : ℝ) : const k X c = c • const k X 1 := by
  refine Lp.ext ?_
  filter_upwards [const_ae k X c, Lp.coeFn_smul c (const k X 1), const_ae k X 1] with y h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, mul_one]

lemma mem_ground {v : L2 k X} :
    v ∈ ground k X ↔ ∃ h : v ∈ (Lk k X).domain, Lk k X ⟨v, h⟩ = 0 := by
  rw [ground, mem_eigenspace]; simp only [zero_smul]

/-- `v` is a ground state exactly when it is constant. -/
lemma mem_ground_iff {v : L2 k X} : v ∈ ground k X ↔ ∃ c, v = const k X c := by
  rw [mem_ground, Lk_eq_iff]
  constructor
  · rintro ⟨u, u', h, h1, h2⟩
    obtain ⟨c, hc⟩ := (isGround_iff X.pos X.lt).1 ⟨u', h, ae_mu.1 (by
      filter_upwards [h2, Lp.coeFn_zero ℝ 2 (mu k X)] with y h3 h4
      rw [← h3, h4]; rfl)⟩
    refine ⟨c, Lp.ext ?_⟩
    filter_upwards [h1, const_ae k X c, ae_mem k X] with y h3 h4 h5
    rw [h3, h4, hc y (Ioo_subset_Icc_self h5)]
  · rintro ⟨c, rfl⟩
    obtain ⟨u', h, h1⟩ := isGround_const (k := k) X.pos X.lt c
    refine ⟨_, u', h, const_ae k X c, ?_⟩
    filter_upwards [ae_mu.2 h1, Lp.coeFn_zero ℝ 2 (mu k X)] with y h3 h4
    rw [h3, h4]; rfl

lemma const_mem (c : ℝ) : const k X c ∈ ground k X := mem_ground_iff.2 ⟨c, rfl⟩

lemma ground_eq_span : ground k X = Submodule.span ℝ {const k X 1} := by
  ext v
  rw [mem_ground_iff, Submodule.mem_span_singleton]
  exact exists_congr fun c => by rw [const_eq_smul, eq_comm]

lemma mass_pos (k : ℝ) (X : Interval) : 0 < X.mass k := RecencyOperator.mass_pos X.pos X.lt

lemma avg_congr {f g : ℝ → ℝ} (h : f =ᵐ[mu k X] g) : avg k X f = avg k X g := by
  rw [avg, avg, ← integral_muP X.pos X.lt, ← integral_muP X.pos X.lt]
  congr 1
  exact integral_congr_ae (h.mono fun y hy => hy)

lemma inner_const (c : ℝ) (v : L2 k X) :
    inner ℝ (const k X c) v = c * (avg k X v * X.mass k) := by
  rw [avg, div_mul_cancel₀ _ (mass_pos k X).ne', inner_eq, pip_congr (const_ae k X c) .rfl, pip,
    ← intervalIntegral.integral_const_mul]
  simp only [mul_assoc]

lemma avg_const (k : ℝ) (X : Interval) (c : ℝ) : avg k X (fun _ => c) = c := by
  rw [avg, intervalIntegral.integral_const_mul]
  exact mul_div_cancel_right₀ _ (mass_pos k X).ne'

/-- The norm of the function `1` is `μ_k(X)^{1/2}`. It changes with the interval (Section 5.3). -/
theorem norm_one_sq (k : ℝ) (X : Interval) : ‖const k X 1‖ ^ 2 = X.mass k := by
  rw [← real_inner_self_eq_norm_sq, inner_const, one_mul, avg_congr (const_ae k X 1), avg_const,
    one_mul]

lemma eigval_zero (k : ℝ) (X : Interval) : eigval k X 0 = 0 := by rw [eigval_eq_lam, lam_zero]

lemma P0_apply (v : L2 k X) : P0 k X v = const k X (avg k X v) := by
  have h1 : eigenspace k X (eigval k X 0) = ground k X := by rw [eigval_zero]; rfl
  refine Submodule.eq_starProjection_of_mem_orthogonal (K := eigenspace k X (eigval k X 0))
    (u := v) (v := const k X (avg k X v)) (by rw [h1]; exact const_mem _) ?_
  rw [Submodule.mem_orthogonal]
  intro w hw
  rw [h1] at hw
  obtain ⟨c, rfl⟩ := mem_ground_iff.1 hw
  rw [inner_sub_right, inner_const, inner_const, avg_congr (const_ae k X _), avg_const, sub_self]

lemma avg_P0 (v : L2 k X) : avg k X (P0 k X v) = avg k X v := by
  rw [P0_apply, avg_congr (const_ae k X _), avg_const]

/-- **Theorem 5.1 (1), one ground state.** On every bounded interval `X` the lowest eigenvalue is
`λ_0(X) = 0`, and the eigenspace is spanned by the constant function `1`. So `P_0(X) v` is the mean
of `v` over `X` with respect to `μ_k`. -/
theorem one_ground_state (k : ℝ) (X : Interval) :
    eigval k X 0 = 0 ∧ eigenspace k X (eigval k X 0) = Submodule.span ℝ {const k X 1} ∧
      ∀ v : L2 k X, P0 k X v = const k X (avg k X v) :=
  ⟨eigval_zero k X, by rw [eigval_zero]; exact ground_eq_span, P0_apply⟩

/-- The integration by parts in the proof of Theorem 5.1 (1): `⟨L_k u, u⟩ = ∫_X y^k (u')² dy ≥ 0`,
with equality only if `u` is constant. -/
theorem inner_Lk_self (v : (Lk k X).domain) {u u' : ℝ → ℝ} (h : RecencyDom k X.a X.b u u')
    (he : (v : L2 k X) =ᵐ[mu k X] u) :
    inner ℝ (Lk k X v) (v : L2 k X) = ∫ y in X.a..X.b, y ^ k * u' y ^ 2 ∧
      0 ≤ inner ℝ (Lk k X v) (v : L2 k X) ∧
      (inner ℝ (Lk k X v) (v : L2 k X) = 0 ↔ ∃ c, (v : L2 k X) = const k X c) := by
  have h1 : inner ℝ (Lk k X v) (v : L2 k X) = ∫ y in X.a..X.b, y ^ k * u' y ^ 2 := by
    rw [inner_eq, pip_congr (Lk_ae v h he) he, ← h.energy_eq_pip X.pos X.lt, energy,
      intervalIntegral.integral_of_le X.lt.le, intervalIntegral.integral_of_le X.lt.le]
    refine integral_congr_ae ?_
    filter_upwards [ae_deriv_eq h.hasDeriv] with y hy
    rw [hy, Real.norm_eq_abs, sq_abs]
  have h2 : 0 ≤ ∫ y in X.a..X.b, y ^ k * u' y ^ 2 := intervalIntegral.integral_nonneg X.lt.le
    fun y hy => mul_nonneg (rpow_nonneg (X.pos.le.trans hy.1) _) (sq_nonneg _)
  refine ⟨h1, h1 ▸ h2, fun h0 => ?_, ?_⟩
  · refine ⟨avg k X v, ?_⟩
    have h3 := gap_real X.pos X.lt (h.formDom X.pos X.lt)
    rw [h.energy_eq_pip X.pos X.lt, ← pip_congr (Lk_ae v h he) he, ← inner_eq, h0, zero_div] at h3
    have h4 : avg k X v = RecencyOperator.mean k X.a X.b u := by
      rw [avg_congr he, avg, ← mean_eq]
    have h5 : ‖(v : L2 k X) - const k X (avg k X v)‖ ^ 2 ≤ 0 := by
      refine le_of_eq_of_le ?_ h3
      rw [← real_inner_self_eq_norm_sq, inner_eq, pip]
      rw [intervalIntegral.integral_of_le X.lt.le, intervalIntegral.integral_of_le X.lt.le]
      refine integral_congr_ae ?_
      filter_upwards [ae_mu.1 (Lp.coeFn_sub (v : L2 k X) (const k X (avg k X v))),
        ae_mu.1 (const_ae k X (avg k X v)), ae_mu.1 he] with y h5 h6 h7
      rw [h5, Pi.sub_apply, h6, h7, h4]; ring
    have h6 : ‖(v : L2 k X) - const k X (avg k X v)‖ = 0 := by
      have := norm_nonneg ((v : L2 k X) - const k X (avg k X v))
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h6)
  · intro h3
    obtain ⟨h4, h5⟩ := mem_ground.1 (mem_ground_iff.2 h3)
    rw [show v = ⟨(v : L2 k X), h4⟩ from rfl, h5, inner_zero_left]

/-- **Theorem 5.1 (2), a gap uniform in scope.** If `X` has hyperbolic length `T`, then
`λ_n(X) = V_0 + n² π² / T²` for `n ≥ 1`, so `λ_1(X) - λ_0(X) = V_0 + π² / T² > V_0`. -/
theorem gap_uniform (k : ℝ) (X : Interval) :
    (∀ n : ℕ, 1 ≤ n → eigval k X n = V0 k + n ^ 2 * π ^ 2 / X.len ^ 2) ∧
      eigval k X 1 - eigval k X 0 = V0 k + π ^ 2 / X.len ^ 2 ∧
      V0 k < eigval k X 1 - eigval k X 0 := by
  rw [eigval_eq_lam]
  exact ⟨fun n hn => lam_of_ne_zero k X.len (Nat.one_le_iff_ne_zero.1 hn),
    RecencyOperator.gap_uniform k X.len_pos⟩

/-! ### Restriction and extension by zero -/

lemma mu_eq_restrict (k : ℝ) (h : X ≤ Y) : mu k X = (mu k Y).restrict (Ioc X.a X.b) := by
  have h1 := Interval.le_iff.1 h
  rw [mu, mu, muP, muP, muOn, muOn, restrict_withDensity measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.2 (Ioc_subset_Ioc h1.1 h1.2)]

lemma mu_le (k : ℝ) (h : X ≤ Y) : mu k X ≤ mu k Y := by
  rw [mu_eq_restrict k h]; exact Measure.restrict_le_self

lemma ae_of_le (h : X ≤ Y) {p : ℝ → Prop} (hp : ∀ᵐ y ∂mu k Y, p y) : ∀ᵐ y ∂mu k X, p y :=
  ae_mono (mu_le k h) hp

lemma ae_iff_of_le (h : X ≤ Y) {p : ℝ → Prop} :
    (∀ᵐ y ∂mu k X, p y) ↔ ∀ᵐ y ∂mu k Y, y ∈ Ioc X.a X.b → p y := by
  rw [mu_eq_restrict k h, ae_restrict_iff' measurableSet_Ioc]

/-- A continuous function that vanishes almost everywhere on `X` vanishes on `X`. -/
lemma eq_zero_of_ae {f : ℝ → ℝ} (hc : ContinuousOn f (Icc X.a X.b))
    (h : ∀ᵐ y ∂mu k X, f y = 0) : ∀ y ∈ Icc X.a X.b, f y = 0 :=
  eqOn_zero_of_ae X.lt hc (ae_mu.1 h)

/-- The restriction `R_{YX} : L²(Y) → L²(X)`, `u ↦ u|_X`, for `X ⊆ Y`. -/
noncomputable def restr (k : ℝ) (h : X ≤ Y) : L2 k Y →L[ℝ] L2 k X :=
  LinearMap.mkContinuous
    { toFun := fun v => ((Lp.memLp v).mono_measure (mu_le k h)).toLp v
      map_add' := fun v w => by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        exact ae_of_le h (Lp.coeFn_add v w)
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        exact ae_of_le h (Lp.coeFn_smul c v) } 1 fun v => by
    rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp v).eLpNorm_ne_top (eLpNorm_mono_measure _ (mu_le k h))

/-- `restr` is restriction of functions. -/
lemma restr_ae (h : X ≤ Y) (v : L2 k Y) : restr k h v =ᵐ[mu k X] v :=
  ((Lp.memLp v).mono_measure (mu_le k h)).coeFn_toLp

lemma restr_const (h : X ≤ Y) (c : ℝ) : restr k h (const k Y c) = const k X c := by
  refine Lp.ext ?_
  filter_upwards [restr_ae h (const k Y c), ae_of_le h (const_ae k Y c), const_ae k X c]
    with y h1 h2 h3
  rw [h1, h2, h3]

lemma restr_trans {Z : Interval} (h : X ≤ Y) (h' : Y ≤ Z) (v : L2 k Z) :
    restr k h (restr k h' v) = restr k (h.trans h') v := by
  refine Lp.ext ?_
  filter_upwards [restr_ae h (restr k h' v), ae_of_le h (restr_ae h' v), restr_ae (h.trans h') v]
    with y h1 h2 h3
  rw [h1, h2, h3]

lemma indicator_congr (h : X ≤ Y) {f g : ℝ → ℝ} (hfg : f =ᵐ[mu k X] g) :
    (Ioc X.a X.b).indicator f =ᵐ[mu k Y] (Ioc X.a X.b).indicator g :=
  (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc).1 (mu_eq_restrict k h ▸ hfg)

lemma memLp_ext (h : X ≤ Y) (v : L2 k X) :
    MemLp ((Ioc X.a X.b).indicator v) 2 (mu k Y) := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet, ← mu_eq_restrict k h]
  exact Lp.memLp v

/-- Extension by zero, from `L²(X)` to `L²(Y)`, for `X ⊆ Y`. -/
noncomputable def ext (k : ℝ) (h : X ≤ Y) : L2 k X →L[ℝ] L2 k Y :=
  LinearMap.mkContinuous
    { toFun := fun v => (memLp_ext h v).toLp _
      map_add' := fun v w => by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff, ← indicator_add']
        exact indicator_congr h (Lp.coeFn_add v w)
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        refine (indicator_congr h (Lp.coeFn_smul c v)).trans (.of_eq ?_)
        exact indicator_const_smul _ c _ } 1 fun v => by
    rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def,
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet,
      ← mu_eq_restrict k h]

/-- `ext` is extension by zero. -/
lemma ext_ae (h : X ≤ Y) (v : L2 k X) :
    ext k h v =ᵐ[mu k Y] (Ioc X.a X.b).indicator v := (memLp_ext h v).coeFn_toLp

/-- Extension by zero is the adjoint of restriction. -/
lemma inner_ext (h : X ≤ Y) (v : L2 k X) (w : L2 k Y) :
    inner ℝ (ext k h v) w = inner ℝ v (restr k h w) := by
  have e : ∀ f : ℝ → ℝ, ∫ y, f y ∂mu k X = ∫ y, (Ioc X.a X.b).indicator f y ∂mu k Y := fun f => by
    rw [integral_indicator measurableSet_Ioc, mu_eq_restrict k h]
  rw [L2.inner_def, L2.inner_def, e]
  refine integral_congr_ae ?_
  have h1 := (ae_iff_of_le h).1 (restr_ae h w)
  filter_upwards [ext_ae h v, h1] with y h2 h3
  rw [h2]
  by_cases hy : y ∈ Ioc X.a X.b
  · rw [indicator_of_mem hy, indicator_of_mem hy, h3 hy]
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, inner_zero_left]

lemma restr_ext (h : X ≤ Y) (v : L2 k X) : restr k h (ext k h v) = v := by
  refine Lp.ext ?_
  filter_upwards [restr_ae h (ext k h v), ae_of_le h (ext_ae h v), ae_mem k X] with y h1 h2 h3
  rw [h1, h2, indicator_of_mem (Ioo_subset_Ioc_self h3)]

/-! ### Theorem 5.1 (3) -/

lemma restr_mem_ground (h : X ≤ Y) {v : L2 k Y} (hv : v ∈ ground k Y) :
    restr k h v ∈ ground k X := by
  obtain ⟨c, rfl⟩ := mem_ground_iff.1 hv
  rw [restr_const]; exact const_mem c

lemma const_injective (k : ℝ) (X : Interval) : Function.Injective (const k X) := fun c e h => by
  rw [← avg_const k X c, ← avg_const k X e, ← avg_congr (const_ae k X c),
    ← avg_congr (const_ae k X e), h]

/-- The restriction map `R_{YX} : 𝒢(Y) → 𝒢(X)` between the spaces of ground states, for `X ⊆ Y`. It
is a linear isomorphism. -/
noncomputable def groundRestr (k : ℝ) (h : X ≤ Y) : ground k Y ≃ₗ[ℝ] ground k X :=
  LinearEquiv.ofBijective
    ((restr k h : L2 k Y →ₗ[ℝ] L2 k X).restrict fun _ hv => restr_mem_ground h hv) <| by
    constructor
    · intro v w hvw
      obtain ⟨c, hc⟩ := mem_ground_iff.1 v.2
      obtain ⟨e, he⟩ := mem_ground_iff.1 w.2
      have h1 : restr k h v = restr k h w := congrArg Subtype.val hvw
      rw [hc, he, restr_const, restr_const] at h1
      exact Subtype.ext (by rw [hc, he, const_injective k X h1])
    · intro v
      obtain ⟨c, hc⟩ := mem_ground_iff.1 v.2
      exact ⟨⟨const k Y c, const_mem c⟩, Subtype.ext ((restr_const h c).trans hc.symm)⟩

@[simp] lemma groundRestr_coe (h : X ≤ Y) (v : ground k Y) :
    (groundRestr k h v : L2 k X) = restr k h v := rfl

/-- **Theorem 5.1 (3), coherence, first half.** For `X_A ⊆ X_B` the restriction of functions
`R_{BA}` maps `ker L_k|_{X_B}` isomorphically onto `ker L_k|_{X_A}`, and it takes `1` to `1`. -/
theorem coherence (k : ℝ) {A B : Interval} (h : A ≤ B) :
    (∃ R : ground k B ≃ₗ[ℝ] ground k A, ∀ v, (R v : L2 k A) = restr k h v) ∧
      restr k h (const k B 1) = const k A 1 :=
  ⟨⟨groundRestr k h, fun _ => rfl⟩, restr_const h 1⟩

/-- **Theorem 5.1 (3), second half.** Let `X_A ⊂ X_B`, `n ≥ 1`, and let `v ≠ 0` be an eigenfunction
of index `n` on `X_B`. Its restriction to `X_A` is not zero and does not lie in the eigenspace of
index `n` on `X_A`. So the restriction maps no eigenfunction of index `n` to one of index `n`. -/
theorem excited_not_coherent (k : ℝ) {A B : Interval} (h : A < B) {n : ℕ} (hn : 1 ≤ n)
    {v : L2 k B} (hv : v ∈ eigenspace k B (eigval k B n)) (h0 : v ≠ 0) :
    restr k h.le v ≠ 0 ∧ restr k h.le v ∉ eigenspace k A (eigval k A n) := by
  rw [eigval_eq_lam] at hv ⊢
  obtain ⟨u, u', hu, h1, h2⟩ := Lk_eq_iff.1 hv
  have hle := Interval.le_iff.1 h.le
  have hlt : B.a < A.a ∨ A.b < B.b := by
    by_contra hcon
    push Not at hcon
    exact h.ne (Interval.ext (le_antisymm hcon.1 hle.1) (le_antisymm hle.2 hcon.2))
  have hne : ∃ y ∈ Icc B.a B.b, u y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine h0 ((Lp.eq_zero_iff_ae_eq_zero).2 ?_)
    filter_upwards [h1, ae_mem k B] with y h3 h4
    rw [h3, hcon y (Ioo_subset_Icc_self h4)]; rfl
  obtain ⟨⟨y, hy, hy0⟩, h3⟩ := RecencyOperator.restrict_excited A.pos A.lt B.pos hle.1 hle.2 hlt
    (Nat.one_le_iff_ne_zero.1 hn) hu hne (ae_mu.1 (by
      filter_upwards [h2, Lp.coeFn_smul (lam k B.len n) v, h1] with y h3 h4 h5
      rw [← h3, h4, Pi.smul_apply, h5, smul_eq_mul]; rfl))
  have hr : restr k h.le v =ᵐ[mu k A] u := (restr_ae h.le v).trans (ae_of_le h.le h1)
  have hc : ContinuousOn u (Icc A.a A.b) := fun z hz =>
    ((hu.hasDeriv z ⟨hle.1.trans hz.1, hz.2.trans hle.2⟩).continuousWithinAt).mono
      (Icc_subset_Icc hle.1 hle.2)
  refine ⟨fun h4 => hy0 ?_, fun h4 => h3 ?_⟩
  · refine eq_zero_of_ae (k := k) hc ?_ y hy
    filter_upwards [hr, Lp.coeFn_zero ℝ 2 (mu k A)] with z h5 h6
    rw [← h5, h4, h6]; rfl
  · obtain ⟨w, w', hw, h5, h6⟩ := Lk_eq_iff.1 h4
    have h7 : ∀ z ∈ Icc A.a A.b, u z = w z := fun z hz => sub_eq_zero.1 <|
      eq_zero_of_ae (k := k) (f := fun z => u z - w z)
        (hc.sub fun z hz => (hw.hasDeriv z hz).continuousWithinAt) (by
          filter_upwards [hr, h5] with z h8 h9
          rw [← h8, h9, sub_self]) z hz
    refine ⟨w', ⟨fun z hz => (hw.hasDeriv z hz).congr h7 (h7 z hz), hw.ac, hw.sq, hw.left,
      hw.right⟩, (ae_mu (k := k)).1 ?_⟩
    filter_upwards [h6, Lp.coeFn_smul (lam k A.len n) (restr k h.le v), hr] with z h8 h9 h10
    rw [← h8, h9, Pi.smul_apply, h10, smul_eq_mul]; rfl

/-- In the words of the paper: for `n ≥ 1` the restriction does not map the `n`-th eigenspace to the
`n`-th eigenspace. -/
theorem excited_not_mapsTo (k : ℝ) {A B : Interval} (h : A < B) {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ v ∈ eigenspace k B (eigval k B n), restr k h.le v ∈ eigenspace k A (eigval k A n) := by
  intro hcon
  obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (((eigval_spec k B).2 _).2 ⟨n, rfl⟩)
  exact (excited_not_coherent k h hn hv h0).2 (hcon v hv)

/-- The eigenvalues above the ground state change with the interval (Section 5.3): they are strictly
larger on a proper part. -/
theorem eigval_lt_eigval (k : ℝ) {A B : Interval} (h : A < B) {n : ℕ} (hn : 1 ≤ n) :
    eigval k B n < eigval k A n := by
  have h1 := Interval.len_lt_len h
  have h2 := A.len_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [(gap_uniform k A).1 n hn, (gap_uniform k B).1 n hn]
  gcongr

/-! ### Theorem 5.1 (4) -/

/-- A division of the interval `B` into `m` intervals: `a = t_0 < t_1 < … < t_m = b`. -/
structure Division (B : Interval) (m : ℕ) where
  /-- the points of the division -/
  t : ℕ → ℝ
  left : t 0 = B.a
  right : t m = B.b
  mono : ∀ i < m, t i < t (i + 1)

namespace Division

variable {B : Interval} {m : ℕ} (D : Division B m)

lemma mem {i : ℕ} (hi : i ≤ m) : B.a ≤ D.t i ∧ D.t i ≤ B.b := by
  constructor
  · rw [← D.left]
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (ih (by omega)).trans (D.mono i (by omega)).le
  · rw [← D.right]
    induction hi using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih => exact (D.mono j hj).le.trans ih

/-- The part number `i` of the division, `X_i = [t_i, t_{i+1}]`. -/
def part (i : Fin m) : Interval where
  a := D.t i
  b := D.t (i + 1)
  pos := B.pos.trans_le (D.mem i.2.le).1
  lt := D.mono i i.2

lemma part_le (i : Fin m) : D.part i ≤ B :=
  Interval.le_iff.2 ⟨(D.mem i.2.le).1, (D.mem i.2).2⟩

/-- The operator that applies `P_0(X_i)` on each part, as a map into the direct sum
`⨁_i ker L_k|_{X_i}` of the spaces of ground states of the parts. -/
noncomputable def Q (k : ℝ) (v : L2 k B) (i : Fin m) : ground k (D.part i) :=
  ⟨P0 k (D.part i) (restr k (D.part_le i) v), by rw [P0_apply]; exact const_mem _⟩

/-- The inclusion of `⨁_i ker L_k|_{X_i}` in `L²(X_B)`: the function that is `f_i` on `X_i`. -/
noncomputable def glue (k : ℝ) (f : (i : Fin m) → ground k (D.part i)) : L2 k B :=
  ∑ i, ext k (D.part_le i) (f i)

/-- The functions in `L²(X_B)` that are constant on each part. -/
noncomputable def stepSpace (k : ℝ) : Submodule ℝ (L2 k B) :=
  ⨅ i, (ground k (D.part i)).comap (restr k (D.part_le i) : L2 k B →ₗ[ℝ] L2 k (D.part i))

lemma mem_stepSpace {v : L2 k B} :
    v ∈ D.stepSpace k ↔ ∀ i, restr k (D.part_le i) v ∈ ground k (D.part i) := by
  simp [stepSpace, Submodule.mem_iInf]

lemma sum_indicator {a : ℕ → ℝ} (ha : ∀ i < m, a i < a (i + 1)) (y c : ℝ) :
    ∑ i ∈ Finset.range m, (Ioc (a i) (a (i + 1))).indicator (fun _ => c) y =
      (Ioc (a 0) (a m)).indicator (fun _ => c) y := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : a 0 ≤ a m := by
      have : ∀ j ≤ m, a 0 ≤ a j := fun j => by
        induction j with
        | zero => exact fun _ => le_rfl
        | succ j ihj => exact fun hj => (ihj (by omega)).trans (ha j (by omega)).le
      exact this m le_rfl
    rw [Finset.sum_range_succ, ih fun i hi => ha i (by omega),
      ← Ioc_union_Ioc_eq_Ioc h1 (ha m (by omega)).le,
      indicator_union_of_disjoint (Ioc_disjoint_Ioc_of_le le_rfl)]

/-- The parts cover the interval: `v = ∑_i v|_{X_i}`. -/
lemma sum_ext_restr (v : L2 k B) :
    ∑ i, ext k (D.part_le i) (restr k (D.part_le i) v) = v := by
  refine Lp.ext ?_
  have h1 : ∀ᵐ y ∂mu k B, ∀ i, ext k (D.part_le i) (restr k (D.part_le i) v) y =
      (Ioc (D.t i) (D.t (i + 1))).indicator (fun _ => v y) y := ae_all_iff.2 fun i => by
    filter_upwards [ext_ae (D.part_le i) (restr k (D.part_le i) v),
      (ae_iff_of_le (D.part_le i)).1 (restr_ae (D.part_le i) v)] with y h2 h3
    rw [h2]
    by_cases hy : y ∈ Ioc (D.part i).a (D.part i).b
    · rw [indicator_of_mem hy, h3 hy]; exact (indicator_of_mem hy _).symm
    · rw [indicator_of_notMem hy]; exact (indicator_of_notMem hy _).symm
  filter_upwards [h1, Lp.coeFn_finsetSum Finset.univ
    fun i => ext k (D.part_le i) (restr k (D.part_le i) v), ae_mem k B] with y h2 h3 h4
  rw [h3, Finset.sum_apply]
  simp only [h2]
  rw [Fin.sum_univ_eq_sum_range (fun i => (Ioc (D.t i) (D.t (i + 1))).indicator (fun _ => v y) y) m,
    sum_indicator D.mono, D.left, D.right, indicator_of_mem (Ioo_subset_Ioc_self h4)]

lemma t_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : D.t i ≤ D.t j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (D.mono j (by omega)).le

lemma restr_ext_of_ne {i j : Fin m} (hij : i ≠ j) (v : L2 k (D.part i)) :
    restr k (D.part_le j) (ext k (D.part_le i) v) = 0 := by
  refine Lp.ext ?_
  filter_upwards [restr_ae (D.part_le j) (ext k (D.part_le i) v),
    ae_of_le (D.part_le j) (ext_ae (D.part_le i) v), ae_mem k (D.part j),
    Lp.coeFn_zero ℝ 2 (mu k (D.part j))] with y h1 h2 h3 h4
  rw [h1, h2, h4, indicator_of_notMem]
  · rfl
  · intro h5
    have h6 : D.t j < y := h3.1
    have h7 : y < D.t (j + 1) := h3.2
    have h8 : D.t i < y := h5.1
    have h9 : y ≤ D.t (i + 1) := h5.2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · linarith [D.t_le (Nat.succ_le_of_lt h) j.2.le]
    · linarith [D.t_le (Nat.succ_le_of_lt h) i.2.le]

/-- On the part `X_j` the glued function is `f_j`. -/
lemma restr_glue (f : (i : Fin m) → ground k (D.part i)) (j : Fin m) :
    restr k (D.part_le j) (D.glue k f) = f j := by
  rw [glue, map_sum, Finset.sum_eq_single j]
  · exact restr_ext _ _
  · exact fun i _ hij => D.restr_ext_of_ne hij _
  · exact fun h => absurd (Finset.mem_univ j) h

/-- The inner product over `X_B` is the sum of the inner products over the parts. -/
lemma inner_eq_sum (v w : L2 k B) :
    inner ℝ v w = ∑ i, inner ℝ (restr k (D.part_le i) v) (restr k (D.part_le i) w) := by
  conv_lhs => rw [← D.sum_ext_restr v]
  rw [sum_inner]
  exact Finset.sum_congr rfl fun i _ => inner_ext _ _ _

/-- The integral over `X_B` is the sum of the integrals over the parts. -/
lemma avg_eq_sum (v : L2 k B) : avg k B v =
    ∑ i, (D.part i).mass k / B.mass k * avg k (D.part i) (restr k (D.part_le i) v) := by
  have h1 := D.inner_eq_sum (const k B 1) v
  simp only [restr_const, inner_const, one_mul] at h1
  rw [eq_div_of_mul_eq (mass_pos k B).ne' h1, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `Q v` differs from `v` by a function that is orthogonal to the functions constant on each
part. -/
lemma sub_glue_mem (v : L2 k B) : v - D.glue k (D.Q k v) ∈ (D.stepSpace k)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro w hw
  rw [D.inner_eq_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨c, hc⟩ := mem_ground_iff.1 (D.mem_stepSpace.1 hw i)
  rw [map_sub, restr_glue, hc, inner_sub_right, inner_const, inner_const, Q, avg_P0, sub_self]

instance : (D.stepSpace k).HasOrthogonalProjection :=
  ⟨fun v => ⟨D.glue k (D.Q k v), D.mem_stepSpace.2 fun i => by
    rw [restr_glue]; exact (D.Q k v i).2, D.sub_glue_mem v⟩⟩

end Division

variable {B : Interval} {m : ℕ} (D : Division B m)

/-- The first sentence of the proof of Theorem 5.1 (4): `Q` is the orthogonal projection of
`L²(X_B, dμ_k)` onto the functions that are constant on each part. -/
theorem Division.glue_Q (v : L2 k B) : D.glue k (D.Q k v) = (D.stepSpace k).starProjection v :=
  (Submodule.eq_starProjection_of_mem_orthogonal (D.mem_stepSpace.2 fun i => by
    rw [restr_glue]; exact (D.Q k v i).2) (D.sub_glue_mem v)).symm

/-- **Theorem 5.1 (4), assembly.** Let `X_B` be divided into intervals `X_1, …, X_m`, and let `Q`
apply `P_0(X_i)` on each part. Then the diagram (16) of the paper commutes: going from `L²(X_B)` to
`⨁_i ker L_k|_{X_i}` by `Q` and then to `ker L_k|_{X_B}` by `P_0(X_B)` is the same as `P_0(X_B)`.
The mean over `X_B` is the mean of the means over the parts, with the weights
`μ_k(X_i) / μ_k(X_B)`. -/
theorem Division.assembly (v : L2 k B) :
    P0 k B (D.glue k (D.Q k v)) = P0 k B v ∧ avg k B v =
      ∑ i, (D.part i).mass k / B.mass k * avg k (D.part i) (restr k (D.part_le i) v) := by
  refine ⟨?_, D.avg_eq_sum v⟩
  rw [P0_apply, P0_apply, D.avg_eq_sum, D.avg_eq_sum v]
  simp only [restr_glue, Q, avg_P0]

/-- The weights `μ_k(X_i) / μ_k(X_B)` are positive and their sum is `1`. -/
theorem Division.sum_weights (k : ℝ) : (∀ i, 0 < (D.part i).mass k / B.mass k) ∧
    ∑ i, (D.part i).mass k / B.mass k = 1 := by
  refine ⟨fun i => div_pos (mass_pos k _) (mass_pos k B), ?_⟩
  have h1 := D.avg_eq_sum (const k B 1)
  simp only [restr_const] at h1
  rw [avg_congr (const_ae k B 1), avg_const] at h1
  rw [h1]
  exact Finset.sum_congr rfl fun i _ => by rw [avg_congr (const_ae k _ 1), avg_const, mul_one]

/-! ### Section 5.3 -/

lemma mass_lt_mass (k : ℝ) {A B : Interval} (h : A < B) : A.mass k < B.mass k := by
  have hle := Interval.le_iff.1 h.le
  have hlt : B.a < A.a ∨ A.b < B.b := by
    by_contra hcon
    push Not at hcon
    exact h.ne (Interval.ext (le_antisymm hcon.1 hle.1) (le_antisymm hle.2 hcon.2))
  have h1 := (mean_indicator (k := k) A.pos A.lt B.pos hle.1 hle.2 hlt).2.2
  exact (div_lt_one (mass_pos k B)).1 h1

/-- **Section 5.3: the projections onto mode-0 do not commute with extension by zero.** Let `f` be
the function that is `1` on `X_A` and `0` on the rest of `X_B`. Its mode-0 value is `1` on `X_A` and
`μ_k(X_A) / μ_k(X_B) < 1` on `X_B`. So `P_0(X_B)` applied to `f` is not the extension of
`P_0(X_A) 1`. -/
theorem no_commutation (k : ℝ) {A B : Interval} (h : A < B) :
    P0 k A (const k A 1) = const k A 1 ∧
      P0 k B (ext k h.le (const k A 1)) = const k B (A.mass k / B.mass k) ∧
      A.mass k / B.mass k < 1 ∧
      P0 k B (ext k h.le (const k A 1)) ≠ ext k h.le (P0 k A (const k A 1)) := by
  have h1 : P0 k A (const k A 1) = const k A 1 := by
    rw [P0_apply, avg_congr (const_ae k A 1), avg_const]
  have h2 : P0 k B (ext k h.le (const k A 1)) = const k B (A.mass k / B.mass k) := by
    have h3 := inner_ext h.le (const k A 1) (const k B 1)
    rw [real_inner_comm, restr_const, inner_const, inner_const, avg_congr (const_ae k A 1),
      avg_const, one_mul, one_mul, one_mul] at h3
    rw [P0_apply, eq_div_of_mul_eq (mass_pos k B).ne' h3]
  have h4 : A.mass k / B.mass k < 1 := (div_lt_one (mass_pos k B)).2 (mass_lt_mass k h)
  refine ⟨h1, h2, h4, fun h5 => ?_⟩
  rw [h2, h1] at h5
  have h6 := congrArg (restr k h.le) h5
  rw [restr_const, restr_ext] at h6
  exact h4.ne (const_injective k A h6)

end

end Substrate
