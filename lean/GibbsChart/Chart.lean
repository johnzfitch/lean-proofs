/-
"Softmax Beyond the Simplex", Section 3: the state space and the Gibbs chart (Definition 3.1,
Theorem 3.2), with Propositions 7.1, 7.8 and 7.9, which only use the spectral law.

The algebra is assumed to be nonzero (`[Nontrivial J]`): for `J = 0` the trace of `exp_J x` is `0`
and there are no states.
-/
import GibbsChart.ExpDerivative
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.LinearAlgebra.Projection

namespace GibbsChart

open scoped InnerProductSpace
open Finset

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J]

/-! ### Definitions -/

/-- `f` and `g` are mutually inverse bijections between `s` and `t`, and each is real-analytic in a
neighbourhood of every point of its domain. For subsets of affine subspaces, as in this paper, this
says that `f : s → t` is a real-analytic diffeomorphism with inverse `g`. -/
structure AnalyticDiffeoOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (g : F → E) (s : Set E) (t : Set F) :
    Prop where
  mapsTo : Set.MapsTo f s t
  mapsTo_inv : Set.MapsTo g t s
  left_inv : Set.LeftInvOn g f s
  right_inv : Set.RightInvOn g f t
  analytic : AnalyticOnNhd ℝ f s
  analytic_inv : AnalyticOnNhd ℝ g t

lemma AnalyticDiffeoOn.bijOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E} {s : Set E} {t : Set F}
    (h : AnalyticDiffeoOn f g s t) : Set.BijOn f s t :=
  Set.InvOn.bijOn ⟨h.left_inv, h.right_inv⟩ h.mapsTo h.mapsTo_inv

variable (J) in
/-- The open state space `{p ∈ Ω | tr p = 1}`. -/
def stateO : Set J := {p | p ∈ ocone J ∧ tr p = 1}

variable (J) in
/-- The closed state space `{p ∈ Ω̄ | tr p = 1}`. -/
def state : Set J := {p | p ∈ cone J ∧ tr p = 1}

/-- The normalization `π(y) = y / tr y`. -/
noncomputable def normalize (y : J) : J := (tr y)⁻¹ • y

/-- The Gibbs chart `Γ_J(x) = exp_J x / tr (exp_J x)`. -/
noncomputable def gibbs (x : J) : J := normalize (jexp x)

/-- The inverse chart `Λ_J(p) = log_J p - (1/r) tr (log_J p) e`. -/
noncomputable def gibbsInv (p : J) : J := jlog p - ((1 / rank J : ℝ) * tr (jlog p)) • e

variable (J) in
/-- The log-partition function `Ψ_J(x) = log tr (exp_J x)`. -/
noncomputable def logPart (x : J) : ℝ := Real.log (tr (jexp x))

omit [FiniteDimensional ℝ J] in
lemma stateO_subset : stateO J ⊆ state J := fun _ h => ⟨ocone_subset h.1, h.2⟩

variable {ι : Type*} [Fintype ι]

variable [TraceForm J]

omit [FiniteDimensional ℝ J] in
lemma Frame.diag_mem_state (F : Frame J ι) {a : ι → ℝ} :
    F.diag a ∈ state J ↔ (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 := by
  rw [state, Set.mem_ofPred_eq, F.diag_mem_cone, F.tr_diag]

lemma Frame.diag_mem_stateO (F : Frame J ι) {a : ι → ℝ} :
    F.diag a ∈ stateO J ↔ (∀ i, 0 < a i) ∧ ∑ i, a i = 1 := by
  rw [stateO, Set.mem_ofPred_eq, F.diag_mem_ocone, F.tr_diag]

lemma tr_jexp_diag (F : Frame J ι) (a : ι → ℝ) :
    tr (jexp (F.diag a)) = ∑ i, Real.exp (a i) := by rw [jexp_diag, F.tr_diag]

/-- The spectral law, equation (7): `Γ_J(∑ λ_i c_i) = ∑ (e^{λ_i} / ∑ e^{λ_l}) c_i`. -/
theorem gibbs_diag (F : Frame J ι) (a : ι → ℝ) :
    gibbs (F.diag a) = F.diag fun i => Real.exp (a i) / ∑ l, Real.exp (a l) := by
  rw [gibbs, normalize, tr_jexp_diag, jexp_diag, ← F.diag_smul]
  congr 1; funext i; rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

variable [Nontrivial J]

lemma tr_jexp_pos (x : J) : 0 < tr (jexp x) := tr_pos (jexp_mem_ocone x)

lemma exp_logPart (x : J) : Real.exp (logPart J x) = tr (jexp x) := Real.exp_log (tr_jexp_pos x)

omit [Nontrivial J] in
omit [FiniteDimensional ℝ J] [TraceForm J] in
lemma tr_normalize {y : J} (h : tr y ≠ 0) : tr (normalize y) = 1 := by
  rw [normalize, tr_smul, inv_mul_cancel₀ h]

lemma normalize_mem {y : J} (hy : y ∈ ocone J) : normalize y ∈ stateO J :=
  ⟨smul_mem_ocone (inv_pos.2 (tr_pos hy)) hy, tr_normalize (tr_pos hy).ne'⟩

lemma gibbs_mem_stateO (x : J) : gibbs x ∈ stateO J := normalize_mem (jexp_mem_ocone x)

lemma gibbs_mem_state (x : J) : gibbs x ∈ state J := stateO_subset (gibbs_mem_stateO x)

@[simp] lemma tr_gibbs (x : J) : tr (gibbs x) = 1 := (gibbs_mem_stateO x).2

omit [TraceForm J] [Nontrivial J] in
omit [FiniteDimensional ℝ J] in
lemma normalize_of_state {p : J} (h : tr p = 1) : normalize p = p := by
  rw [normalize, h, inv_one, one_smul]

/-! ### Theorem 3.2 -/

omit [TraceForm J] [Nontrivial J] in
omit [FiniteDimensional ℝ J] in
/-- Theorem 3.2(a): `Γ_J = π ∘ exp_J`. -/
theorem gibbs_eq_comp : (gibbs : J → J) = normalize ∘ jexp := rfl

omit [Nontrivial J] in
/-- Theorem 3.2(a): `exp_J` maps `J` onto `Ω`. -/
theorem range_jexp : Set.range (jexp : J → J) = ocone J :=
  Set.Subset.antisymm (Set.range_subset_iff.2 jexp_mem_ocone) fun y hy => ⟨jlog y, jexp_jlog hy⟩

/-- Theorem 3.2(a): `π` maps `Ω` onto the open state space. -/
theorem image_normalize : normalize '' ocone J = stateO J :=
  Set.Subset.antisymm (Set.image_subset_iff.2 fun _ h => normalize_mem h) fun p hp =>
    ⟨p, hp.1, normalize_of_state hp.2⟩

omit [TraceForm J] [Nontrivial J] in
/-- Theorem 3.2(b): `Γ_J(x + a e) = Γ_J(x)`. -/
theorem gibbs_add_smul_e (x : J) (a : ℝ) : gibbs (x + a • e) = gibbs x := by
  rw [gibbs, gibbs, normalize, normalize, jexp_add_smul_e, tr_smul, smul_smul]
  congr 1
  rw [mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ (Real.exp_pos a).ne', one_mul]

/-- `log_J Γ_J(x) = x - Ψ_J(x) e`. -/
lemma jlog_gibbs (x : J) : jlog (gibbs x) = x - logPart J x • e := by
  have h := tr_jexp_pos x
  have h1 : gibbs x = jexp (x + (-logPart J x) • e) := by
    rw [jexp_add_smul_e, Real.exp_neg, exp_logPart]; rfl
  rw [h1, jlog_jexp]; module

lemma gibbsInv_gibbs {x : J} (hx : tr x = 0) : gibbsInv (gibbs x) = x := by
  have h : (rank J : ℝ) ≠ 0 := by exact_mod_cast rank_pos.ne'
  rw [gibbsInv, jlog_gibbs, tr_sub, tr_smul, tr_e, hx]
  have : (1 / (rank J : ℝ)) * (0 - logPart J x * rank J) = -logPart J x := by field_simp; ring
  rw [this]; module

omit [Nontrivial J] in
lemma gibbs_gibbsInv {p : J} (hp : p ∈ stateO J) : gibbs (gibbsInv p) = p := by
  rw [gibbsInv, sub_eq_add_neg, ← neg_smul, gibbs_add_smul_e, gibbs, jexp_jlog hp.1,
    normalize_of_state hp.2]

lemma tr_gibbsInv (p : J) : tr (gibbsInv p) = 0 := by
  have h : (rank J : ℝ) ≠ 0 := by exact_mod_cast rank_pos.ne'
  rw [gibbsInv, tr_sub, tr_smul, tr_e]; field_simp; ring

omit [TraceForm J] [Nontrivial J] in
lemma analyticAt_tr (x : J) : AnalyticAt ℝ (tr (J := J)) x :=
  (LinearMap.toContinuousLinearMap (trL J)).analyticAt x

lemma analyticAt_logPart (x : J) : AnalyticAt ℝ (logPart J) x := by
  have h : AnalyticAt ℝ (fun x : J => tr (jexp x)) x := (analyticAt_tr _).comp (analyticAt_jexp x)
  exact AnalyticAt.comp (g := Real.log) (f := fun x : J => tr (jexp x))
    (analyticAt_log (tr_jexp_pos x)) h

/-- `Γ_J` is real-analytic on `J`. -/
theorem analyticAt_gibbs (x : J) : AnalyticAt ℝ (gibbs (J := J)) x := by
  have h := (analyticAt_tr (jexp x)).comp (analyticAt_jexp x)
  exact (AnalyticAt.inv h (tr_jexp_pos x).ne').smul (analyticAt_jexp x)

omit [Nontrivial J] in
lemma analyticAt_gibbsInv {p : J} (hp : p ∈ ocone J) : AnalyticAt ℝ (gibbsInv (J := J)) p := by
  have h := analyticAt_jlog hp
  exact h.sub ((analyticAt_const.mul ((analyticAt_tr _).comp h)).smul analyticAt_const)

/-- Theorem 3.2(c): `Γ_J` restricts to a real-analytic diffeomorphism from the traceless hyperplane
`J₀` onto the open state space, with inverse `Λ_J`. -/
theorem gibbs_diffeo : AnalyticDiffeoOn gibbs gibbsInv (J0 J : Set J) (stateO J) := {
  mapsTo := fun x _ => gibbs_mem_stateO x
  mapsTo_inv := fun p _ => mem_J0.2 (tr_gibbsInv p)
  left_inv := fun _ hx => gibbsInv_gibbs (mem_J0.1 hx)
  right_inv := fun _ hp => gibbs_gibbsInv hp
  analytic := fun x _ => analyticAt_gibbs x
  analytic_inv := fun _ hp => analyticAt_gibbsInv hp.1 }

/-- `Γ_J(x) = Γ_J(y)` if and only if `y - x ∈ ℝ e`. -/
theorem gibbs_eq_iff {x y : J} : gibbs x = gibbs y ↔ ∃ a : ℝ, y = x + a • e := by
  constructor
  · intro h
    have h1 := congrArg jlog h
    rw [jlog_gibbs, jlog_gibbs] at h1
    refine ⟨logPart J y - logPart J x, ?_⟩
    linear_combination (norm := module) -h1
  · rintro ⟨a, rfl⟩; rw [gibbs_add_smul_e]

variable (J) in
/-- `J₀` and `ℝ e` are complementary. -/
lemma isCompl_J0 : IsCompl (J0 J) (Submodule.span ℝ {(e : J)}) := by
  have h : (rank J : ℝ) ≠ 0 := by exact_mod_cast rank_pos.ne'
  refine ⟨Submodule.disjoint_def.2 fun x hx hy => ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [mem_J0, tr_smul, tr_e, mul_eq_zero] at hx
    rw [hx.resolve_right h, zero_smul]
  · refine Submodule.mem_sup.2 ⟨x - (tr x / rank J) • e, mem_J0.2 ?_, (tr x / rank J) • e,
      Submodule.mem_span_singleton.2 ⟨_, rfl⟩, by abel⟩
    rw [tr_sub, tr_smul, tr_e]; field_simp; ring

variable (J) in
/-- The linear isomorphism `J₀ ≅ J / ℝ e`. -/
noncomputable def J0Equiv : J0 J ≃ₗ[ℝ] J ⧸ Submodule.span ℝ {(e : J)} :=
  (Submodule.quotientEquivOfIsCompl _ _ (isCompl_J0 J).symm).symm

/-- The map induced by `Γ_J` on `J / ℝ e`. -/
noncomputable def gibbsQuot : J ⧸ Submodule.span ℝ {(e : J)} → J :=
  Quotient.lift (gibbs (J := J)) fun x y h => by
    have h1 : -x + y ∈ Submodule.span ℝ {(e : J)} := QuotientAddGroup.leftRel_apply.1 h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
    rw [show y = x + a • e by rw [ha]; abel, gibbs_add_smul_e]

/-- Theorem 3.2(c), the quotient form: the map induced on `J / ℝ e` is a bijection onto the open
state space, and through the linear isomorphism `J₀ ≅ J / ℝ e` it is the diffeomorphism
`gibbs_diffeo`. -/
theorem gibbsQuot_bijective :
    Set.BijOn (gibbsQuot (J := J)) Set.univ (stateO J) ∧
      ∀ x : J0 J, gibbsQuot (J0Equiv J x) = gibbs (x : J) := by
  have h : ∀ x : J0 J, gibbsQuot (J0Equiv J x) = gibbs (x : J) := fun x => rfl
  refine ⟨⟨fun q _ => ?_, fun q _ q' _ hq => ?_, fun p hp => ?_⟩, h⟩
  · obtain ⟨x, rfl⟩ := (J0Equiv J).surjective q
    rw [h]; exact gibbs_mem_stateO _
  · obtain ⟨x, rfl⟩ := (J0Equiv J).surjective q
    obtain ⟨y, rfl⟩ := (J0Equiv J).surjective q'
    rw [h, h] at hq
    rw [Subtype.ext (gibbs_diffeo.bijOn.injOn x.2 y.2 hq)]
  · obtain ⟨x, hx, rfl⟩ := gibbs_diffeo.bijOn.surjOn hp
    exact ⟨J0Equiv J ⟨x, hx⟩, trivial, h _⟩

/-! ### Propositions 7.1, 7.8 and 7.9 -/

omit [Nontrivial J] in
/-- Proposition 7.1: `Γ_J(g x) = g Γ_J(x)` for `g ∈ Aut(J)`. -/
theorem gibbs_equivariant (g : JAut J) (x : J) : gibbs (g.1 x) = g.1 (gibbs x) := by
  rw [gibbs, normalize, ← g.map_jexp, g.tr_map, gibbs, normalize, map_smul]

/-- The Gibbs weights `w_i = e^{λ_i} / ∑ e^{λ_j}`. -/
noncomputable def weights (a : ι → ℝ) (i : ι) : ℝ := Real.exp (a i) / ∑ l, Real.exp (a l)

lemma sum_exp_pos [Nonempty ι] (a : ι → ℝ) : 0 < ∑ l, Real.exp (a l) :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

lemma weights_pos [Nonempty ι] (a : ι → ℝ) (i : ι) : 0 < weights a i :=
  div_pos (Real.exp_pos _) (sum_exp_pos a)

lemma sum_weights [Nonempty ι] (a : ι → ℝ) : ∑ i, weights a i = 1 := by
  simp only [weights]; rw [← sum_div, div_self (sum_exp_pos a).ne']

lemma log_weights [Nonempty ι] (a : ι → ℝ) (i : ι) :
    Real.log (weights a i) = a i - Real.log (∑ l, Real.exp (a l)) := by
  rw [weights, Real.log_div (Real.exp_pos _).ne' (sum_exp_pos a).ne', Real.log_exp]

omit [FiniteDimensional ℝ J] [Nontrivial J] in
/-- Proposition 7.8: the eigenvalues are recovered from the weights and the trace. -/
theorem eigenvalue_eq [Nonempty ι] (F : Frame J ι) (a : ι → ℝ) (i : ι) :
    a i = Real.log (weights a i) +
      (tr (F.diag a) - ∑ j, Real.log (weights a j)) / Fintype.card ι := by
  have h : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [log_weights, F.tr_diag, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp; ring

omit [Nontrivial J] in
/-- Proposition 7.8: the weights are the eigenvalues of `Γ_J(x)`. -/
theorem spec_gibbs (F : Frame J ι) (a : ι → ℝ) :
    spec (gibbs (F.diag a)) = (univ : Finset ι).val.map (weights a) := by
  rw [gibbs_diag, spec_diag]; rfl

omit [Nontrivial J] in
lemma spec_add_smul_e (x : J) (t : ℝ) : spec (x + t • e) = (spec x).map (· + t) := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  rw [← F.diag_const, ← F.diag_add, spec_diag, spec_diag, Multiset.map_map]; rfl

/-- Proposition 7.8: the weights determine the spectrum of the class of `x` modulo `ℝ e`. -/
theorem spec_gibbs_eq_iff (x y : J) :
    spec (gibbs x) = spec (gibbs y) ↔ ∃ t : ℝ, spec y = (spec x).map (· + t) := by
  constructor
  · intro h
    have h1 := congrArg (Multiset.map Real.log) h
    rw [← spec_jfun, ← spec_jfun] at h1
    change spec (jlog (gibbs x)) = spec (jlog (gibbs y)) at h1
    rw [jlog_gibbs, jlog_gibbs, sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul,
      spec_add_smul_e, spec_add_smul_e] at h1
    refine ⟨logPart J y - logPart J x, ?_⟩
    have h2 := congrArg (Multiset.map (· + logPart J y)) h1
    simp only [Multiset.map_map, Function.comp_def, neg_add_cancel_right, Multiset.map_id'] at h2
    rw [← h2]; congr 1; funext s; ring
  · rintro ⟨t, h⟩
    have h1 : spec (jexp y) = (spec (jexp (x + t • e))) := by
      rw [jexp_eq_jfun, jexp_eq_jfun, spec_jfun, spec_jfun, h, spec_add_smul_e]
    have h2 : ∀ x : J, spec (gibbs x) = (spec (jexp x)).map (((spec (jexp x)).sum)⁻¹ * ·) :=
      fun x => by
        rw [gibbs, normalize, tr_eq_sum]
        obtain ⟨n, F, a, h⟩ := exists_frame (jexp x)
        rw [h, ← F.diag_smul, spec_diag, spec_diag, Multiset.map_map]; rfl
    rw [← gibbs_add_smul_e x t, h2, h2, h1]

/-- Proposition 7.8: the weights and the trace of `x` determine the spectrum of `x`. -/
theorem spec_eq_iff (x y : J) :
    spec x = spec y ↔ spec (gibbs x) = spec (gibbs y) ∧ tr x = tr y := by
  constructor
  · intro h
    exact ⟨(spec_gibbs_eq_iff x y).2 ⟨0, by simp [h]⟩, by rw [tr_eq_sum, tr_eq_sum, h]⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨t, ht⟩ := (spec_gibbs_eq_iff x y).1 h1
    have h3 : (rank J : ℝ) ≠ 0 := by exact_mod_cast rank_pos.ne'
    have h4 : tr y = tr x + rank J * t := by
      rw [tr_eq_sum y, ht, tr_eq_sum x, Multiset.sum_map_add]
      simp [card_spec]
    have h5 : t = 0 := by
      rcases mul_eq_zero.1 (by linarith : (rank J : ℝ) * t = 0) with h | h
      · exact absurd h h3
      · exact h
    rw [ht, h5]; simp

omit [Nontrivial J] [FiniteDimensional ℝ J] in
/-- Exchanging two coefficients changes the trace pairing by `(a_i - a_j)²`. -/
lemma Frame.inner_diag_swap [DecidableEq ι] (F : Frame J ι) {i j : ι} (hij : i ≠ j) (a : ι → ℝ) :
    ⟪F.diag a, F.diag a⟫_ℝ - ⟪F.diag a, F.diag (a ∘ Equiv.swap i j)⟫_ℝ = (a i - a j) ^ 2 := by
  rw [F.inner_diag, F.inner_diag, ← sum_sub_distrib]
  rw [← sum_subset (subset_univ {i, j}) fun k _ hk => ?_, sum_pair hij]
  · simp; ring
  · simp only [mem_insert, mem_singleton, not_or] at hk
    simp [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]

omit [Nontrivial J] in
/-- Proposition 7.9: the trace pairing is invariant under the simultaneous action of `Aut(J)`, and
it is not determined by the two spectra. With `a_i > a_j`, the states `p = ∑ a_k c_k` and
`q' = ∑ a_{(i j) k} c_k` are interior and have the same spectrum, while
`⟨p, p⟩ - ⟨p, q'⟩ = (a_i - a_j)² > 0`. -/
theorem tuple_invariant [DecidableEq ι] (F : Frame J ι) {i j : ι} (hij : i ≠ j) {a : ι → ℝ}
    (ha : ∀ k, 0 < a k) (hs : ∑ k, a k = 1) (h : a j < a i) :
    (∀ (g : JAut J) (p q : J), ⟪g.1 p, g.1 q⟫_ℝ = ⟪p, q⟫_ℝ) ∧
      F.diag a ∈ stateO J ∧ F.diag (a ∘ Equiv.swap i j) ∈ stateO J ∧
      spec (F.diag (a ∘ Equiv.swap i j)) = spec (F.diag a) ∧
      ⟪F.diag a, F.diag a⟫_ℝ - ⟪F.diag a, F.diag (a ∘ Equiv.swap i j)⟫_ℝ = (a i - a j) ^ 2 ∧
      0 < (a i - a j) ^ 2 := by
  refine ⟨fun g => g.inner_map_map, F.diag_mem_stateO.2 ⟨ha, hs⟩,
    F.diag_mem_stateO.2 ⟨fun k => ha _, ?_⟩, ?_, F.inner_diag_swap hij a,
    pow_pos (sub_pos.2 h) 2⟩
  · rw [← hs]; exact Equiv.sum_comp (Equiv.swap i j) a
  · rw [spec_diag, spec_diag, ← Multiset.map_map]
    congr 1
    exact Multiset.map_univ_val_equiv (Equiv.swap i j)

end GibbsChart
