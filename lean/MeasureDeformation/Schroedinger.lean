/-
The operator `-∂_t² + V` on `L²(ℝ)` for a constant `V ≥ 0`, for the supplement "Spectral Foundations
of the Bridge Theorem", Lemma 1.4.

* `TestFun s` is the space `C_c^∞(s)` of smooth functions `ℝ → ℂ` with compact support in `s`.
* `schroedinger V` is `-∂_t² + V` with its largest domain in `L²(ℝ)`: `g` is in the domain with the
  value `w` when `⟨w, φ⟩ = ⟨g, -φ'' + V φ⟩` for all `φ ∈ C_c^∞(ℝ)`, that is, when
  `-g'' + V g = w` in the sense of distributions (`mem_schroedinger_graph`).
* `friedrichs_firstOrder`: it is the Friedrichs extension of the form
  `∫ |g' - c g|² dt = ∫ (|g'|² + c² |g|²) dt` on `C_c^∞(ℝ)`, `V = c²`. So it is self-adjoint and
  positive.

Idea of the proof of the last statement: one has to show that an `L²` function `w` with
`-w'' + m² w = 0` in the sense of distributions, `m > 0`, is zero. The function
`G(x) = ∫ w(t) φ(x-t) dt` is bounded and satisfies `G'' = m² G`, so it is zero for every `φ`.
-/
import MeasureDeformation.FormOperator
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace MeasureDeformation

open MeasureTheory Filter Topology Set LinearPMap
open scoped InnerProductSpace ContDiff ComplexConjugate

/-! ### Test functions -/

/-- `C_c^∞(s)`: the smooth functions `ℝ → ℂ` with compact support contained in `s`. -/
def TestFun (s : Set ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ s}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := fun ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩ =>
    ⟨h1.add h1', h2.add h2', (tsupport_add _ _).trans (union_subset h3 h3')⟩
  smul_mem' := fun c f ⟨h1, h2, h3⟩ =>
    ⟨contDiff_const.smul h1, h2.smul_left (f := fun _ => c),
      (tsupport_smul_subset_right (fun _ => c) f).trans h3⟩

variable {s : Set ℝ}

lemma test_contDiff (f : TestFun s) : ContDiff ℝ ∞ (f : ℝ → ℂ) := f.2.1

lemma test_continuous (f : TestFun s) : Continuous (f : ℝ → ℂ) := (test_contDiff f).continuous

lemma test_compact (f : TestFun s) : HasCompactSupport (f : ℝ → ℂ) := f.2.2.1

lemma test_tsupport_subset (f : TestFun s) : tsupport (f : ℝ → ℂ) ⊆ s := f.2.2.2

lemma test_differentiable (f : TestFun s) : Differentiable ℝ (f : ℝ → ℂ) :=
  (test_contDiff f).differentiable (by simp)

/-- The derivative on test functions. -/
noncomputable def testD (s : Set ℝ) : TestFun s →ₗ[ℂ] TestFun s where
  toFun f := ⟨deriv f, (contDiff_infty_iff_deriv.1 (test_contDiff f)).2, (test_compact f).deriv,
    tsupport_deriv_subset.trans (test_tsupport_subset f)⟩
  map_add' f g := by
    ext t
    exact deriv_add ((test_differentiable f) t) ((test_differentiable g) t)
  map_smul' c f := by
    ext t
    exact deriv_const_smul c ((test_differentiable f) t)

lemma testD_apply (f : TestFun s) (t : ℝ) : (testD s f : ℝ → ℂ) t = deriv f t := rfl

lemma test_hasDerivAt (f : TestFun s) (t : ℝ) :
    HasDerivAt (f : ℝ → ℂ) ((testD s f : ℝ → ℂ) t) t := ((test_differentiable f) t).hasDerivAt

lemma test_memLp (f : TestFun s) : MemLp (f : ℝ → ℂ) 2 (volume : Measure ℝ) :=
  (test_continuous f).memLp_of_hasCompactSupport (test_compact f)

/-- The class of a test function in `L²(ℝ)`. -/
noncomputable def toL2 : TestFun univ →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := (test_memLp f).toLp _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma toL2_ae (f : TestFun univ) : toL2 f =ᵐ[volume] (f : ℝ → ℂ) := (test_memLp f).coeFn_toLp

lemma toL2_injective : Function.Injective toL2 := fun f g h => by
  have h1 : (f : ℝ → ℂ) =ᵐ[volume] (g : ℝ → ℂ) :=
    (toL2_ae f).symm.trans ((by rw [h] : toL2 f =ᵐ[volume] toL2 g).trans (toL2_ae g))
  exact Subtype.ext (((test_continuous f).ae_eq_iff_eq volume (test_continuous g)).1 h1)

lemma inner_toL2 (f : TestFun univ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪toL2 f, g⟫_ℂ = ∫ t, conj ((f : ℝ → ℂ) t) * g t := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae f] with t ht
  rw [ht, RCLike.inner_apply, mul_comm]

lemma inner_toL2_toL2 (f g : TestFun univ) :
    ⟪toL2 f, toL2 g⟫_ℂ = ∫ t, conj ((f : ℝ → ℂ) t) * (g : ℝ → ℂ) t := by
  rw [inner_toL2]
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae g] with t ht
  rw [ht]

/-- An element of `L²(ℝ)` that is orthogonal to all test functions is zero. -/
lemma eq_zero_of_test {g : Lp ℂ 2 (volume : Measure ℝ)}
    (h : ∀ f : TestFun univ, ⟪toL2 f, g⟫_ℂ = 0) : g = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((Lp.memLp g).locallyIntegrable one_le_two) fun φ h1 h2 => ?_
  have h3 : (fun t => (φ t : ℂ)) ∈ TestFun univ :=
    ⟨Complex.ofRealCLM.contDiff.comp h1, h2.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp),
      subset_univ _⟩
  have h4 := h ⟨_, h3⟩
  rw [inner_toL2] at h4
  rw [← h4]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp

/-- The test functions are dense in `L²(ℝ)`. -/
lemma dense_test : Dense (LinearMap.range toL2 : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  exact fun g hg => eq_zero_of_test fun f => (Submodule.mem_orthogonal _ _).1 hg _ ⟨f, rfl⟩

/-- Integration by parts for test functions. -/
lemma inner_testD (f g : TestFun univ) :
    ⟪toL2 (testD univ f), toL2 g⟫_ℂ = -⟪toL2 f, toL2 (testD univ g)⟫_ℂ := by
  rw [inner_toL2_toL2, inner_toL2_toL2, eq_neg_iff_add_eq_zero]
  have hc : ∀ f g : TestFun univ, Integrable fun t => conj ((f : ℝ → ℂ) t) * (g : ℝ → ℂ) t :=
    fun f g => ((Complex.continuous_conj.comp (test_continuous f)).mul
      (test_continuous g)).integrable_of_hasCompactSupport ((test_compact g).mul_left)
  rw [← integral_add (hc _ _) (hc _ _)]
  refine integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun t => conj ((f : ℝ → ℂ) t) * (g : ℝ → ℂ) t) (fun t => ?_)
    ((hc _ _).add (hc _ _)) (hc f g)
  exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((test_hasDerivAt f) t)).mul
    ((test_hasDerivAt g) t)

/-! ### Operators given on test functions -/

section opOf

variable {T H K : Type*} [AddCommGroup T] [Module ℂ T] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The unbounded operator that takes the class `ι f` of a test function to `δ f`. -/
noncomputable def opOf (ι : T →ₗ[ℂ] H) (δ : T →ₗ[ℂ] K) : H →ₗ.[ℂ] K :=
  (LinearMap.range (ι.prod δ)).toLinearPMap

lemma mem_opOf {ι : T →ₗ[ℂ] H} (hι : Function.Injective ι) {δ : T →ₗ[ℂ] K} {u : H} {g : K} :
    (u, g) ∈ (opOf ι δ).graph ↔ ∃ f, ι f = u ∧ δ f = g := by
  rw [opOf, Submodule.toLinearPMap_graph_eq]
  · simp [Prod.ext_iff]
  · rintro _ ⟨f, rfl⟩ h
    have h1 : f = 0 := hι (by simpa using h)
    simp [h1]

lemma opOf_domain (ι : T →ₗ[ℂ] H) (δ : T →ₗ[ℂ] K) : (opOf ι δ).domain = LinearMap.range ι := by
  rw [opOf, Submodule.toLinearPMap_domain]
  ext u
  simp

/-- A statement about all vectors in the domain is one about all test functions. -/
lemma forall_opOf {ι : T →ₗ[ℂ] H} (hι : Function.Injective ι) {δ : T →ₗ[ℂ] K} {p : H → K → Prop} :
    (∀ v : (opOf ι δ).domain, p v (opOf ι δ v)) ↔ ∀ f, p (ι f) (δ f) := by
  constructor
  · intro h f
    obtain ⟨v, h1, h2⟩ := (mem_graph_iff _).1 ((mem_opOf hι).2 ⟨f, rfl, rfl⟩ : (ι f, δ f) ∈ _)
    simp only at h1 h2
    rw [← h1, ← h2]; exact h v
  · intro h v
    obtain ⟨f, h1, h2⟩ := (mem_opOf hι).1 (mem_graph _ v)
    rw [← h1, ← h2]; exact h f

end opOf

/-! ### The operator `-∂_t² + V` -/

/-- `g ↦ -g'' + V g` on `C_c^∞(ℝ)`. -/
noncomputable def schroedingerTest (V : ℝ) : TestFun univ →ₗ[ℂ] TestFun univ :=
  -(testD univ ∘ₗ testD univ) + (V : ℂ) • LinearMap.id

/-- `-∂_t² + V` on `L²(ℝ)` with the domain `C_c^∞(ℝ)`. -/
noncomputable def schroedingerMin (V : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  opOf toL2 (toL2 ∘ₗ schroedingerTest V)

/-- **`-∂_t² + V` on `L²(ℝ)`** with the largest possible domain, the adjoint of the operator on
`C_c^∞(ℝ)`. See `mem_schroedinger_graph`. -/
noncomputable def schroedinger (V : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) := (schroedingerMin V)†

lemma dense_schroedingerMin (V : ℝ) :
    Dense ((schroedingerMin V).domain : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  rw [schroedingerMin, opOf_domain]; exact dense_test

/-- `g` is in the domain of `-∂_t² + V` with the value `w` exactly when `-g'' + V g = w` in the
sense of distributions: `⟨w, φ⟩ = ⟨g, -φ'' + V φ⟩` for all `φ ∈ C_c^∞(ℝ)`. -/
theorem mem_schroedinger_graph {V : ℝ} {g w : Lp ℂ 2 (volume : Measure ℝ)} :
    (g, w) ∈ (schroedinger V).graph ↔
      ∀ φ : TestFun univ, ⟪w, toL2 φ⟫_ℂ = ⟪g, toL2 (schroedingerTest V φ)⟫_ℂ := by
  have h1 := forall_opOf toL2_injective (δ := toL2 ∘ₗ schroedingerTest V)
    (p := fun u u' => ⟪w, u⟫_ℂ = ⟪g, u'⟫_ℂ)
  simp only [LinearMap.comp_apply] at h1
  rw [← h1]
  constructor
  · intro h v
    obtain ⟨x, h2, h3⟩ := (mem_graph_iff _).1 h
    simp only at h2 h3
    rw [← h2, ← h3]
    exact adjoint_isFormalAdjoint (dense_schroedingerMin V) x v
  · intro h
    have h2 : g ∈ (schroedinger V).domain := mem_adjoint_domain_of_exists _ ⟨w, h⟩
    exact (mem_graph_iff _).2 ⟨⟨g, h2⟩, rfl,
      adjoint_apply_eq (dense_schroedingerMin V) ⟨g, h2⟩ h⟩

/-- On `C_c^∞(ℝ)` the operator is `g ↦ -g'' + V g`. -/
theorem schroedingerTest_apply (V : ℝ) (φ : TestFun univ) (t : ℝ) :
    (schroedingerTest V φ : ℝ → ℂ) t = -deriv (deriv φ) t + V * (φ : ℝ → ℂ) t := rfl

/-! ### The first-order factor -/

/-- `g ↦ g' - c g` on `C_c^∞(ℝ)`. -/
noncomputable def firstTest (c : ℝ) : TestFun univ →ₗ[ℂ] TestFun univ :=
  testD univ - (c : ℂ) • LinearMap.id

/-- `g ↦ g' - c g` as an operator on `L²(ℝ)` with the domain `C_c^∞(ℝ)`. -/
noncomputable def firstOrder (c : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  opOf toL2 (toL2 ∘ₗ firstTest c)

lemma dense_firstOrder (c : ℝ) :
    Dense ((firstOrder c).domain : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  rw [firstOrder, opOf_domain]; exact dense_test

/-- The formal adjoint of `g ↦ g' - c g` is `g ↦ -g' - c g`. -/
lemma inner_firstTest (c : ℝ) (f g : TestFun univ) :
    ⟪toL2 f, toL2 (firstTest c g)⟫_ℂ =
      ⟪toL2 (-testD univ f - (c : ℂ) • f), toL2 g⟫_ℂ := by
  simp only [firstTest, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    _root_.map_sub, _root_.map_smul, _root_.map_neg, inner_sub_left, inner_sub_right,
    inner_neg_left, inner_smul_left, inner_smul_right, inner_testD, Complex.conj_ofReal, neg_neg]

lemma isClosable_firstOrder (c : ℝ) : (firstOrder c).IsClosable := by
  refine isClosable_of_dense dense_test ?_
  rintro _ ⟨f, rfl⟩
  exact ⟨toL2 (-testD univ f - (c : ℂ) • f),
    (forall_opOf toL2_injective (p := fun u u' => ⟪toL2 f, u'⟫_ℂ =
      ⟪toL2 (-testD univ f - (c : ℂ) • f), u⟫_ℂ)).2 fun g => inner_firstTest c f g⟩

/-- `-(g' - c g)' - c (g' - c g) = -g'' + c² g`. -/
lemma firstTest_factor (c : ℝ) (g : TestFun univ) :
    -testD univ (firstTest c g) - (c : ℂ) • firstTest c g = schroedingerTest (c ^ 2) g := by
  simp only [firstTest, schroedingerTest, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, _root_.map_sub, _root_.map_smul, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.comp_apply]
  push_cast
  module

/-- The form of the first-order operator: `∫ |g' - c g|² = ⟨g, -g'' + c² g⟩` on test functions. -/
lemma firstOrder_form (c : ℝ) (f g : TestFun univ) :
    ⟪toL2 (firstTest c f), toL2 (firstTest c g)⟫_ℂ =
      ⟪toL2 f, toL2 (schroedingerTest (c ^ 2) g)⟫_ℂ := by
  rw [← firstTest_factor, ← inner_conj_symm (toL2 f), ← inner_firstTest, inner_conj_symm]

lemma schroedingerMin_le (c : ℝ) : schroedingerMin (c ^ 2) ≤ friedrichs (firstOrder c) := by
  refine le_of_le_graph fun x hx => ?_
  obtain ⟨f, h1, h2⟩ := (mem_opOf toL2_injective).1 (show (x.1, x.2) ∈ _ from hx)
  refine (mem_friedrichs_graph (dense_firstOrder c) (isClosable_firstOrder c)).2
    ⟨toL2 (firstTest c f), (firstOrder c).graph.le_topologicalClosure
      ((mem_opOf toL2_injective).2 ⟨f, h1, rfl⟩), ?_⟩
  refine (forall_opOf toL2_injective (p := fun u u' => ⟪u', toL2 (firstTest c f)⟫_ℂ =
    ⟪u, x.2⟫_ℂ)).2 fun g => ?_
  rw [← h2]
  exact firstOrder_form c g f

/-! ### Uniqueness -/

/-- A bounded solution of `G'' = m² G` on the line, `m > 0`, is zero. -/
lemma eq_zero_of_bounded {m : ℝ} (hm : 0 < m) {G G' : ℝ → ℂ} (h1 : ∀ x, HasDerivAt G (G' x) x)
    (h2 : ∀ x, HasDerivAt G' ((m : ℂ) ^ 2 * G x) x) {C : ℝ} (hC : ∀ x, ‖G x‖ ≤ C) :
    ∀ x, G x = 0 := by
  -- solutions of `P' = a P`
  have hexp : ∀ {a : ℂ} {P : ℝ → ℂ}, (∀ x, HasDerivAt P (a * P x) x) →
      ∀ x, P x = P 0 * Complex.exp (a * x) := fun {a P} hP x => by
    have h3 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => P x * Complex.exp (-(a * x))) 0 x := fun x => by
      have h4 : HasDerivAt (fun x : ℝ => -(a * (x : ℂ))) (-a) x :=
        ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a).neg.congr_deriv (by simp)
      exact ((hP x).mul h4.cexp).congr_deriv (by ring)
    have h5 := is_const_of_deriv_eq_zero (fun x => (h3 x).differentiableAt)
      (fun x => (h3 x).deriv) x 0
    simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h5
    rw [← h5, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hP := hexp (a := m) (P := fun x => G' x + m * G x) fun x =>
    ((h2 x).add ((h1 x).const_mul (m : ℂ))).congr_deriv (by ring)
  have hN := hexp (a := -m) (P := fun x => G' x - m * G x) fun x =>
    ((h2 x).sub ((h1 x).const_mul (m : ℂ))).congr_deriv (by ring)
  set p := G' 0 + m * G 0 with hp
  set n := G' 0 - m * G 0 with hn
  have hG : ∀ x : ℝ, 2 * m * G x = p * Complex.exp (m * x) - n * Complex.exp (-m * x) := fun x => by
    rw [← hP x, ← hN x]; ring
  have hnorm : ∀ c x : ℝ, ‖Complex.exp (c * x)‖ = Real.exp (c * x) := fun c x => by
    rw [Complex.norm_exp]; congr 1; simp
  have hm2 : ‖(2 * m : ℂ)‖ = 2 * m := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.le]; simp
  have hb : ∀ x, ‖2 * m * G x‖ ≤ 2 * m * C := fun x => by
    rw [norm_mul, hm2]; exact mul_le_mul_of_nonneg_left (hC x) (by linarith)
  -- a constant times a growing exponential is not bounded
  have hz : ∀ {q : ℂ} {D : ℝ}, (∀ x : ℝ, 0 ≤ x → ‖q‖ * Real.exp (m * x) ≤ D) → q = 0 :=
    fun {q D} hq => by
      by_contra h0
      have h3 : 0 < ‖q‖ := norm_pos_iff.2 h0
      have h4 : Tendsto (fun x => ‖q‖ * Real.exp (m * x)) atTop atTop :=
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hm)).const_mul_atTop h3
      obtain ⟨x, h5, h6⟩ := ((h4.eventually_gt_atTop D).and (eventually_ge_atTop 0)).exists
      exact absurd (hq x h6) (not_le.2 h5)
  have hp0 : p = 0 := hz (D := 2 * m * C + ‖n‖) fun x hx => by
    have h3 : p * Complex.exp (m * x) = 2 * m * G x + n * Complex.exp (-m * x) := by rw [hG]; ring
    have h4 := norm_add_le (2 * m * G x) (n * Complex.exp (-m * x))
    rw [← h3, norm_mul, norm_mul n, hnorm] at h4
    have h5 : ‖Complex.exp (-m * x)‖ ≤ 1 := by
      have := hnorm (-m) x
      push_cast at this
      rw [this, Real.exp_le_one_iff]; nlinarith
    have := mul_le_mul_of_nonneg_left h5 (norm_nonneg n)
    linarith [hb x]
  have hn0 : n = 0 := hz (D := 2 * m * C + ‖p‖) fun x hx => by
    have h3 : n * Complex.exp (-m * ((-x : ℝ) : ℂ)) =
        p * Complex.exp (m * ((-x : ℝ) : ℂ)) - 2 * m * G (-x) := by rw [hG]; ring
    have h4 := norm_sub_le (p * Complex.exp (m * ((-x : ℝ) : ℂ))) (2 * m * G (-x))
    have h5 := hnorm (-m) (-x)
    push_cast at h5 h3 h4
    rw [← h3, norm_mul, norm_mul p, h5, neg_mul_neg] at h4
    have h6 : ‖Complex.exp (m * -x)‖ ≤ 1 := by
      have := hnorm m (-x)
      push_cast at this
      rw [this, Real.exp_le_one_iff]; nlinarith
    have := mul_le_mul_of_nonneg_left h6 (norm_nonneg p)
    have h7 := hb (-x)
    linarith
  intro x
  have h3 := hG x
  rw [hp0, hn0, zero_mul, zero_mul, sub_zero] at h3
  exact (mul_eq_zero.1 h3).resolve_left (by
    exact_mod_cast (mul_pos two_pos hm).ne')

/-- A test function reflected and translated: `t ↦ φ(x - t)`. -/
noncomputable def testShift (φ : TestFun univ) (x : ℝ) : TestFun univ :=
  ⟨fun t => (φ : ℝ → ℂ) (x - t), (test_contDiff φ).comp (contDiff_const.sub contDiff_id),
    (test_compact φ).comp_homeomorph (Homeomorph.subLeft x), subset_univ _⟩

lemma testD_testShift (φ : TestFun univ) (x : ℝ) :
    testD univ (testShift φ x) = -testShift (testD univ φ) x := by
  ext t
  exact deriv_comp_const_sub (φ : ℝ → ℂ) x t

/-- If `w ∈ L²(ℝ)` satisfies `-w'' + m² w = 0` in the sense of distributions, `m > 0`, then
`w = 0`. -/
theorem eq_zero_of_distribution {m : ℝ} (hm : 0 < m) {w : Lp ℂ 2 (volume : Measure ℝ)}
    (h : ∀ φ : TestFun univ, ⟪w, toL2 (schroedingerTest (m ^ 2) φ)⟫_ℂ = 0) : w = 0 := by
  set G : TestFun univ → ℝ → ℂ := fun φ x => ⟪w, toL2 (testShift φ x)⟫_ℂ with hG
  have hGc : ∀ φ x, G φ x = convolution (fun t => conj (w t)) φ (ContinuousLinearMap.mul ℝ ℂ)
      volume x := fun φ x => by
    rw [hG, convolution]
    simp only
    rw [← inner_conj_symm, inner_toL2, ← integral_conj]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [map_mul, Complex.conj_conj, ContinuousLinearMap.mul_apply', mul_comm (conj (w t))]
    rfl
  have hloc : LocallyIntegrable (fun t => conj (w t)) (volume : Measure ℝ) :=
    ((Lp.memLp w).star).locallyIntegrable one_le_two
  have hd : ∀ φ x, HasDerivAt (G φ) (G (testD univ φ) x) x := fun φ x => by
    have h1 := (test_compact φ).hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hloc
      ((test_contDiff φ).of_le (by simp)) x
    rw [show G φ = _ from funext (hGc φ), hGc]
    exact h1
  have h2 : ∀ φ x, G (testD univ (testD univ φ)) x = (m : ℂ) ^ 2 * G φ x := fun φ x => by
    have h3 := h (testShift φ x)
    have h4 : schroedingerTest (m ^ 2) (testShift φ x) =
        -testShift (testD univ (testD univ φ)) x + ((m : ℂ) ^ 2) • testShift φ x := by
      simp only [schroedingerTest, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.id_apply, testD_testShift, _root_.map_neg, neg_neg]
      push_cast
      rfl
    rw [h4, _root_.map_add, _root_.map_neg, _root_.map_smul, inner_add_right, inner_neg_right,
      inner_smul_right] at h3
    exact (neg_add_eq_zero.1 h3)
  have hb : ∀ φ x, ‖G φ x‖ ≤ ‖w‖ * ‖toL2 φ‖ := fun φ x => by
    refine (norm_inner_le_norm _ _).trans_eq ?_
    congr 1
    change ‖(test_memLp (testShift φ x)).toLp _‖ = ‖(test_memLp φ).toLp _‖
    rw [Lp.norm_toLp, Lp.norm_toLp]
    congr 1
    exact eLpNorm_comp_measurePreserving (test_memLp φ).aestronglyMeasurable
      (Measure.measurePreserving_sub_left volume x)
  refine eq_zero_of_test fun f => ?_
  have h3 := eq_zero_of_bounded hm (hd (testShift f 0)) (fun x => by
    have := hd (testD univ (testShift f 0)) x
    rwa [h2] at this) (hb _) 0
  have h4 : testShift (testShift f 0) 0 = f := by
    ext t; simp [testShift]
  rw [hG] at h3
  simp only at h3
  rw [h4] at h3
  rw [← inner_conj_symm, h3, _root_.map_zero]

/-! ### The operator is the Friedrichs extension -/

/-- **`-∂_t² + c²` with its largest domain is the Friedrichs extension** of the form
`∫ |g' - c g|² dt` on `C_c^∞(ℝ)`, for every real `c`. -/
theorem friedrichs_firstOrder (c : ℝ) : friedrichs (firstOrder c) = schroedinger (c ^ 2) := by
  have hd := dense_firstOrder c
  have hc := isClosable_firstOrder c
  refine eq_adjoint_of_essential (friedrichs_isSelfAdjoint hd hc) (friedrichs_surjective hd hc)
    (schroedingerMin_le c) (dense_schroedingerMin _) fun w hw => ?_
  have hm : (0 : ℝ) < c ^ 2 + 1 := by positivity
  refine eq_zero_of_distribution (Real.sqrt_pos.2 hm) fun φ => ?_
  have h1 := (forall_opOf toL2_injective (δ := toL2 ∘ₗ schroedingerTest (c ^ 2))
    (p := fun u u' => ⟪w, u' + u⟫_ℂ = 0)).1 hw φ
  rw [LinearMap.comp_apply, ← _root_.map_add] at h1
  rw [← h1, Real.sq_sqrt hm.le]
  congr 2
  simp only [schroedingerTest, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.id_apply]
  push_cast
  module

/-- **`-∂_t² + c²` is self-adjoint and positive.** -/
theorem schroedinger_isSelfAdjoint (c : ℝ) : IsSelfAdjoint (schroedinger (c ^ 2)) := by
  rw [← friedrichs_firstOrder]
  exact friedrichs_isSelfAdjoint (dense_firstOrder c) (isClosable_firstOrder c)

end MeasureDeformation
