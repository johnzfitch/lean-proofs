/-
"Softmax Beyond the Simplex", Sections 3 and 4: the open state space is the relative interior of the
closed one, the direct-sum factorization (Proposition 3.3), and ordinary softmax as the Gibbs chart
of `ℝⁿ` (Theorem 4.1, Corollary 4.2).

`ℝⁿ` is `EuclideanSpace ℝ ι` with the componentwise product, `DirectSum.lean`.
-/
import GibbsChart.DirectSum
import Mathlib.Analysis.Convex.Intrinsic

namespace GibbsChart

open scoped InnerProductSpace
open Finset

/-! ### The relative interior of the state space -/

section
variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] [TraceForm J]

lemma convex_state : Convex ℝ (state J) := fun x hx y hy a b ha hb hab =>
  ⟨convex_cone hx.1 hy.1 ha hb hab, by
    rw [tr_add, tr_smul, tr_smul, hx.2, hy.2, mul_one, mul_one, hab]⟩

lemma isClosed_state : IsClosed (state J) :=
  isClosed_cone.inter (isClosed_eq (LinearMap.toContinuousLinearMap (trL J)).continuous
    continuous_const)

lemma norm_le_one_of_state {p : J} (hp : p ∈ state J) : ‖p‖ ≤ 1 := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame p
  obtain ⟨h0, h1⟩ := F.diag_mem_state.1 hp
  have h2 : ‖F.diag a‖ ^ 2 ≤ 1 := by
    rw [← real_inner_self_eq_norm_sq, F.inner_diag, ← h1]
    refine sum_le_sum fun i _ => ?_
    have : a i ≤ 1 := by rw [← h1]; exact single_le_sum (fun j _ => h0 j) (mem_univ i)
    nlinarith [h0 i]
  nlinarith [norm_nonneg (F.diag a)]

/-- The closed state space is compact. -/
theorem isCompact_state : IsCompact (state J) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_state
    ((Metric.isBounded_closedBall (x := (0 : J)) (r := 1)).subset fun p hp => by
      simpa using norm_le_one_of_state hp)

lemma barycenter_mem [Nontrivial J] : ((rank J : ℝ)⁻¹ • e : J) ∈ stateO J := by
  have h : (0 : ℝ) < rank J := by exact_mod_cast rank_pos
  exact ⟨smul_mem_ocone (inv_pos.2 h) e_mem_ocone, by
    rw [tr_smul, tr_e, inv_mul_cancel₀ h.ne']⟩

/-- The open state space of Definition 3.1 is the interior of the closed state space relative to
its affine span. -/
theorem intrinsicInterior_state [Nontrivial J] : intrinsicInterior ℝ (state J) = stateO J := by
  have hspan : ∀ x ∈ affineSpan ℝ (state J), tr x = 1 := fun x hx => by
    have h1 : affineSpan ℝ (state J) ≤ AffineSubspace.comap (trL J).toAffineMap
        (AffineSubspace.mk' (1 : ℝ) ⊥) :=
      affineSpan_le.2 fun y hy => by
        simp only [AffineSubspace.coe_comap, Set.mem_preimage, SetLike.mem_coe,
          AffineSubspace.mem_mk']
        have : tr y = 1 := hy.2
        simp [this]
    have h2 := h1 hx
    simp only [AffineSubspace.mem_comap, AffineSubspace.mem_mk', Submodule.mem_bot] at h2
    have h3 : tr x - 1 = 0 := h2
    linarith
  ext p
  rw [mem_intrinsicInterior]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyS : (y : J) ∈ state J := by
      have : y ∈ ((↑) ⁻¹' state J : Set (affineSpan ℝ (state J))) := interior_subset hy
      exact this
    obtain ⟨b, hb⟩ : ∃ b : J, b ∈ stateO J := ⟨_, barycenter_mem⟩
    have hbS : b ∈ affineSpan ℝ (state J) := subset_affineSpan ℝ _ (stateO_subset hb)
    obtain ⟨U, hU, hUS⟩ := mem_nhds_subtype _ _ _ |>.1 (mem_interior_iff_mem_nhds.1 hy)
    let γ : ℝ → J := fun t => (1 - t) • (y : J) + t • b
    have hγ : Continuous γ := by fun_prop
    have h1 : ∀ᶠ t in nhds (0 : ℝ), γ t ∈ U :=
      hγ.continuousAt.eventually (by simpa [γ] using hU)
    obtain ⟨t, ht, ht0⟩ := (h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Iio 0), t ∈ Set.Iio 0) |>.exists
    have h7 : γ t ∈ affineSpan ℝ (state J) := by
      have := AffineMap.lineMap_mem t y.2 hbS
      rwa [AffineMap.lineMap_apply_module] at this
    have h2 : γ t ∈ state J := hUS (a := ⟨γ t, h7⟩) ht
    have h3 : γ t = (1 - t) • (y : J) + t • b := rfl
    have ht0 : t < 0 := ht0
    have h5 : (1 - t : ℝ) ≠ 0 := by linarith
    have h4 : (y : J) = (1 - t)⁻¹ • (γ t + (-t) • b) := by
      have h6 : γ t + (-t) • b = (1 - t) • (y : J) := by rw [h3]; module
      rw [h6, smul_smul, inv_mul_cancel₀ h5, one_smul]
    refine ⟨?_, hyS.2⟩
    rw [h4]
    refine smul_mem_ocone (inv_pos.2 (by linarith)) ?_
    rw [add_comm]
    exact add_mem_ocone (smul_mem_ocone (by linarith) hb.1) h2.1
  · intro hp
    have hpS := subset_affineSpan ℝ _ (stateO_subset hp)
    refine ⟨⟨p, hpS⟩, ?_, rfl⟩
    refine mem_interior.2 ⟨{y : affineSpan ℝ (state J) | (y : J) ∈ ocone J}, fun y hy => ?_,
      isOpen_ocone.preimage continuous_subtype_val, hp.1⟩
    exact ⟨ocone_subset hy, hspan y y.2⟩

end

/-! ### Softmax and the carrier `ℝⁿ` -/

section
variable {ι : Type*} [Fintype ι]

/-- The softmax map. -/
noncomputable def softmax (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => Real.exp (x i) / ∑ j, Real.exp (x j)

lemma softmax_apply (x : EuclideanSpace ℝ ι) (i : ι) :
    softmax x i = Real.exp (x i) / ∑ j, Real.exp (x j) := rfl

lemma eucl_tr (x : EuclideanSpace ℝ ι) : tr x = ∑ i, x i := by rw [pi_tr]; simp

lemma eucl_mem_cone {x : EuclideanSpace ℝ ι} : x ∈ cone (EuclideanSpace ℝ ι) ↔ ∀ i, 0 ≤ x i := by
  rw [pi_mem_cone]; simp only [real_mem_cone]

lemma eucl_rank : rank (EuclideanSpace ℝ ι) = Fintype.card ι := by
  rw [pi_rank]; simp [real_rank]

/-- Theorem 4.1: the product, the unit and the trace of `ℝⁿ`; the symmetric cone is the set of
vectors with positive entries; the open state space is the relative interior of the probability
simplex; and the Gibbs chart of `ℝⁿ` is softmax. -/
theorem softmax_is_gibbs [Nonempty ι] :
    (∀ (x y : EuclideanSpace ℝ ι) i, (x ∘ⱼ y) i = x i * y i) ∧
    (∀ i, (e : EuclideanSpace ℝ ι) i = 1) ∧
    (∀ x : EuclideanSpace ℝ ι, tr x = ∑ i, x i) ∧
    ocone (EuclideanSpace ℝ ι) = {x | ∀ i, 0 < x i} ∧
    stateO (EuclideanSpace ℝ ι) =
      intrinsicInterior ℝ {x : EuclideanSpace ℝ ι | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} ∧
    ∀ (x : EuclideanSpace ℝ ι) i, gibbs x i = Real.exp (x i) / ∑ j, Real.exp (x j) := by
  refine ⟨fun x y i => rfl, fun i => rfl, eucl_tr, ?_, ?_, fun x i => ?_⟩
  · ext x; rw [pi_mem_ocone]; simp only [real_mem_ocone]; rfl
  · rw [← intrinsicInterior_state]
    congr 1
    ext x
    rw [state, Set.mem_ofPred_eq, eucl_mem_cone, eucl_tr]; rfl
  · have h : ∀ i, jexp x i = Real.exp (x i) := fun i => by rw [pi_jexp_apply, real_jexp]
    rw [gibbs, normalize, eucl_tr, PiLp.smul_apply, h, smul_eq_mul, div_eq_inv_mul]
    simp only [h]

lemma gibbs_eq_softmax [Nonempty ι] (x : EuclideanSpace ℝ ι) : gibbs x = softmax x := by
  ext i; exact softmax_is_gibbs.2.2.2.2.2 x i

/-- Corollary 4.2: softmax is invariant under `x ↦ x + a 1`. -/
theorem softmax_add_const [Nonempty ι] (x : EuclideanSpace ℝ ι) (a : ℝ) :
    softmax (x + a • e) = softmax x := by
  rw [← gibbs_eq_softmax, ← gibbs_eq_softmax, gibbs_add_smul_e]

/-- Corollary 4.2: softmax depends on `x` only through the ray of `exp_J(x)`, and two vectors have
the same ray if and only if they differ by a multiple of `1`. -/
theorem softmax_eq_iff [Nonempty ι] (x y : EuclideanSpace ℝ ι) :
    (softmax x = softmax y ↔ ∃ c : ℝ, 0 < c ∧ jexp y = c • jexp x) ∧
      (softmax x = softmax y ↔ ∃ a : ℝ, y = x + a • e) := by
  have h2 : softmax x = softmax y ↔ ∃ a : ℝ, y = x + a • e := by
    rw [← gibbs_eq_softmax, ← gibbs_eq_softmax, gibbs_eq_iff]
  refine ⟨h2.trans ⟨?_, ?_⟩, h2⟩
  · rintro ⟨a, rfl⟩
    exact ⟨Real.exp a, Real.exp_pos a, jexp_add_smul_e x a⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨Real.log c, ?_⟩
    have h3 := congrArg jlog h
    rw [jlog_jexp] at h3
    rw [h3, ← Real.exp_log hc, ← jexp_add_smul_e, jlog_jexp, Real.log_exp]

end

/-! ### Proposition 3.3 -/

section
variable {κ : Type*} [Fintype κ] {K : κ → Type*} [∀ a, NormedAddCommGroup (K a)]
  [∀ a, InnerProductSpace ℝ (K a)] [∀ a, EuclideanJordan (K a)]
  [∀ a, FiniteDimensional ℝ (K a)] [∀ a, TraceForm (K a)]

/-- The factor log-partition functions `log Z_a`, `Z_a = tr exp(x_a)`, as a vector. -/
noncomputable def logPartVec (x : PiLp 2 K) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun a => logPart (K a) (x a)

/-- The factor mass `α_a = Z_a / ∑ Z_b`. -/
noncomputable def mass (x : PiLp 2 K) (a : κ) : ℝ :=
  tr (jexp (x a)) / ∑ b, tr (jexp (x b))

/-- Proposition 3.3, equation (8): `Γ_J(x) = ⨁ α_a Γ_{J_a}(x_a)` with
`α = softmax(log Z_1, …, log Z_s)`. -/
theorem gibbs_direct_sum [∀ a, Nontrivial (K a)] (x : PiLp 2 K) (a : κ) :
    gibbs x a = mass x a • gibbs (x a) ∧ mass x a = softmax (logPartVec x) a := by
  constructor
  · have h : tr (jexp x) = ∑ b, tr (jexp (x b)) := by
      rw [pi_tr]; simp only [pi_jexp_apply]
    rw [gibbs, normalize, PiLp.smul_apply, pi_jexp_apply, h, gibbs, normalize, smul_smul, mass]
    congr 1
    have := (tr_jexp_pos (x a)).ne'
    field_simp
  · rw [softmax_apply, mass]
    simp only [logPartVec, exp_logPart]

/-- The map `(α, p₁, …, p_s) ↦ ⨁ α_a p_a` of Proposition 3.3. -/
noncomputable def mix (q : EuclideanSpace ℝ κ × PiLp 2 K) : PiLp 2 K :=
  WithLp.toLp 2 fun a => q.1 a • q.2 a

/-- Its inverse `p ↦ (α, α₁⁻¹ p₁, …, α_s⁻¹ p_s)` with `α_a = tr p_a`. -/
noncomputable def unmix (p : PiLp 2 K) : EuclideanSpace ℝ κ × PiLp 2 K :=
  (WithLp.toLp 2 fun a => tr (p a), WithLp.toLp 2 fun a => (tr (p a))⁻¹ • p a)

omit [∀ a, FiniteDimensional ℝ (K a)] [∀ a, TraceForm (K a)] [∀ a, EuclideanJordan (K a)] in
lemma analyticAt_toLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ∀ a, K a}
    {x : E} (h : ∀ a, AnalyticAt ℝ (fun x => f x a) x) :
    AnalyticAt ℝ (fun x => (WithLp.toLp 2 (f x) : PiLp 2 K)) x :=
  ((PiLp.continuousLinearEquiv 2 ℝ K).symm.toContinuousLinearMap.analyticAt _).comp
    (AnalyticAt.pi h)

omit [∀ a, FiniteDimensional ℝ (K a)] [∀ a, TraceForm (K a)] [∀ a, EuclideanJordan (K a)] in
lemma analyticAt_coord (a : κ) (x : PiLp 2 K) : AnalyticAt ℝ (fun x : PiLp 2 K => x a) x :=
  (PiLp.proj 2 K a : PiLp 2 K →L[ℝ] K a).analyticAt x

/-- Proposition 3.3: `(α, p₁, …, p_s) ↦ ⨁ α_a p_a` is a real-analytic diffeomorphism from the
product of the open simplex and the open state spaces of the summands onto the open state space of
the direct sum. -/
theorem mix_diffeo [∀ a, Nontrivial (K a)] :
    AnalyticDiffeoOn (mix (K := K)) unmix
      (stateO (EuclideanSpace ℝ κ) ×ˢ {p : PiLp 2 K | ∀ a, p a ∈ stateO (K a)})
      (stateO (PiLp 2 K)) := {
  mapsTo := by
    rintro ⟨α, p⟩ ⟨hα, hp⟩
    refine ⟨pi_mem_ocone.2 fun a => ?_, ?_⟩
    · exact smul_mem_ocone (real_mem_ocone.1 (pi_mem_ocone.1 hα.1 a)) (hp a).1
    · rw [pi_tr, ← hα.2, eucl_tr]
      exact sum_congr rfl fun a _ => by simp [mix, (hp a).2]
  mapsTo_inv := fun p hp => by
    have h := pi_mem_ocone.1 hp.1
    refine ⟨⟨pi_mem_ocone.2 fun a => real_mem_ocone.2 (tr_pos (h a)), ?_⟩, fun a => ?_⟩
    · rw [eucl_tr, ← hp.2, pi_tr]; rfl
    · exact normalize_mem (h a)
  left_inv := by
    rintro ⟨α, p⟩ ⟨hα, hp⟩
    have h1 : ∀ a, tr (α a • p a) = α a := fun a => by rw [tr_smul, (hp a).2, mul_one]
    have h2 : ∀ a, α a ≠ 0 := fun a => (real_mem_ocone.1 (pi_mem_ocone.1 hα.1 a)).ne'
    refine Prod.ext ?_ ?_
    · ext a; exact h1 a
    · ext a
      change (tr (α a • p a))⁻¹ • α a • p a = p a
      rw [h1, smul_smul, inv_mul_cancel₀ (h2 a), one_smul]
  right_inv := fun p hp => by
    have h := pi_mem_ocone.1 hp.1
    ext a
    change tr (p a) • (tr (p a))⁻¹ • p a = p a
    rw [smul_smul, mul_inv_cancel₀ (tr_pos (h a)).ne', one_smul]
  analytic := fun q _ => analyticAt_toLp fun a =>
    ((analyticAt_coord a q.1).comp analyticAt_fst).smul
      ((analyticAt_coord a q.2).comp analyticAt_snd)
  analytic_inv := fun p hp => by
    have h := pi_mem_ocone.1 hp.1
    have h1 : ∀ a, AnalyticAt ℝ (fun p : PiLp 2 K => tr (p a)) p := fun a =>
      AnalyticAt.comp (g := tr) (f := fun p : PiLp 2 K => p a) (analyticAt_tr (p a))
        (analyticAt_coord a p)
    refine (analyticAt_toLp h1).prod (analyticAt_toLp fun a => ?_)
    exact ((h1 a).inv (tr_pos (h a)).ne').smul (analyticAt_coord a p) }

end

end GibbsChart
