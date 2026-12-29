/-
"Softmax Beyond the Simplex": the derivative of the Jordan exponential, the core of Theorem 7.10,
and the analyticity of `exp_J`, `log_J` and the square root.

At `x = ∑ λ_i c_i` the derivative of `exp_J` multiplies `c_i` by `e^{λ_i}` and the block `J_ij` by
the divided difference `(e^{λ_i} - e^{λ_j}) / (λ_i - λ_j)`, or by `e^{λ_i}` if `λ_i = λ_j`. For
`λ_i ≠ λ_j` this is read off the curve `exp(tD) x` with the derivation `D = 4 [L_h, L_{c_i}]`; for
`λ_i = λ_j` the operators `L_h` and `L_x` commute. No eigenvalue is assumed to be simple.
-/
import GibbsChart.Multiplier
import GibbsChart.Quadratic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace GibbsChart

open scoped InnerProductSpace
open Finset

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J]

/-! ### The derivation of a frame direction -/

section
variable {ι : Type*} [Fintype ι]

/-- The derivation `4 [L_z, L_c]`. -/
noncomputable def frameDer (z c : J) : J →ₗ[ℝ] J := (4 : ℝ) • brL z c

omit [FiniteDimensional ℝ J] in
lemma frameDer_mem (z c : J) : frameDer z c ∈ Der J := (Der J).smul_mem _ (brL_mem_Der z c)

omit [FiniteDimensional ℝ J] in
lemma frameDer_apply (z c x : J) :
    frameDer z c x = (4 : ℝ) • (z ∘ⱼ (c ∘ⱼ x) - c ∘ⱼ (z ∘ⱼ x)) := rfl

omit [FiniteDimensional ℝ J] in
/-- `D c_i = z`, `D c_j = -z` and `D c_k = 0` for `D = 4 [L_z, L_{c_i}]` with `z ∈ J_ij`. -/
lemma Frame.frameDer_c [DecidableEq ι] (F : Frame J ι) {i j : ι} (hij : i ≠ j) {z : J}
    (hz : z ∈ F.blk i j) (k : ι) :
    frameDer z (F.c i) (F.c k) = ((if k = i then (1 : ℝ) else 0) - if k = j then 1 else 0) • z := by
  have h := F.c_mul_blk hij k hz
  have hi := (Frame.mem_blk.1 hz).1
  rw [frameDer_apply, jcomm z (F.c k), h, map_smul, hi]
  rcases eq_or_ne k i with rfl | h1
  · rw [F.sq, jcomm, h]; simp only [hij, true_or, ite_true, ite_false]; module
  · rw [F.orth i k h1.symm, map_zero]
    rcases eq_or_ne k j with rfl | h2
    · simp only [h1, or_true, ite_true, ite_false]; module
    · simp [h1, h2]

omit [FiniteDimensional ℝ J] in
lemma Frame.frameDer_diag (F : Frame J ι) {i j : ι} (hij : i ≠ j) {z : J}
    (hz : z ∈ F.blk i j) (a : ι → ℝ) :
    frameDer z (F.c i) (F.diag a) = (a i - a j) • z := by
  classical
  rw [F.diag_def, map_sum]
  simp only [map_smul, F.frameDer_c hij hz, smul_smul, ← sum_smul]
  congr 1
  simp [mul_sub, sum_sub_distrib]

omit [FiniteDimensional ℝ J] in
/-- `L_h` commutes with `L_x` if `h ∈ J_ij` and `λ_i = λ_j`. -/
lemma Frame.commute_diag_of_eq (F : Frame J ι) {i j : ι} (hij : i ≠ j) {h : J}
    (hh : h ∈ F.blk i j) {a : ι → ℝ} (ha : a i = a j) : Commute (L (F.diag a)) (L h) := by
  classical
  have h1 : F.diag a = a i • e + ∑ k, (a k - a i) • F.c k := by
    rw [← F.diag_const, ← F.diag_def, ← F.diag_add]; congr 1; funext k; simp
  rw [h1, map_add, map_smul, map_sum]
  refine Commute.add_left ?_ (Commute.sum_left _ _ _ fun k _ => ?_)
  · rw [L_e]; exact (Commute.one_left _).smul_left _
  · by_cases hk : k = i ∨ k = j
    · have : a k - a i = 0 := by rcases hk with rfl | rfl <;> simp [ha]
      rw [this, zero_smul, map_zero]; exact Commute.zero_left _
    · push Not at hk
      rw [map_smul]
      exact ((F.idem k).commute_of_orth (F.c_mul_blk_eq_zero hij hk.1 hk.2 hh)).smul_left _

end

/-! ### The derivative of the exponential -/

lemma jexp_eq_clm (x : J) : jexp x = NormedSpace.exp (mulCL J x) e := jexp_eq_opExp x

/-- `exp_J` is real-analytic. -/
theorem analyticAt_jexp (x : J) : AnalyticAt ℝ (jexp (J := J)) x := by
  have : CompleteSpace J := FiniteDimensional.complete ℝ J
  have h1 := (NormedSpace.exp_analytic (𝕂 := ℝ) (mulCL J x)).comp ((mulCL J).analyticAt x)
  have h2 := ((ContinuousLinearMap.apply ℝ J (e : J)).analyticAt _).comp h1
  refine h2.congr (Filter.Eventually.of_forall fun y => ?_)
  exact (jexp_eq_clm y).symm

lemma hasFDerivAt_jexp' (x : J) : HasFDerivAt jexp (fderiv ℝ jexp x) x :=
  (analyticAt_jexp x).differentiableAt.hasFDerivAt

lemma continuous_jexp : Continuous (jexp : J → J) :=
  continuous_iff_continuousAt.2 fun x => (analyticAt_jexp x).continuousAt

/-- The divided difference of the exponential, with the derivative on the diagonal. -/
noncomputable def ddExp (a b : ℝ) : ℝ :=
  if a = b then Real.exp a else (Real.exp a - Real.exp b) / (a - b)

lemma ddExp_self (a : ℝ) : ddExp a a = Real.exp a := ite_eq_left rfl

lemma ddExp_comm (a b : ℝ) : ddExp a b = ddExp b a := by
  rw [ddExp, ddExp]
  by_cases h : a = b
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ← neg_sub b a, ← neg_sub (Real.exp b),
      neg_div_neg_eq]

lemma ddExp_pos (a b : ℝ) : 0 < ddExp a b := by
  rw [ddExp]
  split_ifs with h
  · exact Real.exp_pos a
  · rcases lt_or_gt_of_ne h with h | h
    · exact div_pos_of_neg_of_neg (sub_neg.2 (Real.exp_lt_exp.2 h)) (sub_neg.2 h)
    · exact div_pos (sub_pos.2 (Real.exp_lt_exp.2 h)) (sub_pos.2 h)

variable {ι : Type*} [Fintype ι]

lemma fderiv_jexp_c (F : Frame J ι) (a : ι → ℝ) (i : ι) :
    fderiv ℝ jexp (F.diag a) (F.c i) = Real.exp (a i) • F.c i := by
  classical
  have h1 : HasDerivAt (fun t : ℝ => F.diag a + t • F.c i) (F.c i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (F.c i)).const_add (F.diag a)
  have h2 : HasFDerivAt jexp (fderiv ℝ jexp (F.diag a)) (F.diag a + (0 : ℝ) • F.c i) := by
    simpa using hasFDerivAt_jexp' (F.diag a)
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  have h4 : ∀ t : ℝ, jexp (F.diag a + t • F.c i) =
      jexp (F.diag a) + ((Real.exp t - 1) * Real.exp (a i)) • F.c i := fun t => by
    rw [← F.diag_single, ← F.diag_smul, ← F.diag_add, jexp_diag, jexp_diag, ← F.diag_smul,
      ← F.diag_add]
    congr 1; funext k
    rcases eq_or_ne k i with rfl | hk
    · simp [Real.exp_add]; ring
    · simp [hk]
  have h5 : HasDerivAt (fun t : ℝ => jexp (F.diag a) + ((Real.exp t - 1) * Real.exp (a i)) • F.c i)
      (Real.exp (a i) • F.c i) 0 := by
    have := ((((Real.hasDerivAt_exp 0).sub_const 1).mul_const (Real.exp (a i))).smul_const
      (F.c i)).const_add (jexp (F.diag a))
    simpa using this
  exact h3.unique (h5.congr_of_eventuallyEq (Filter.Eventually.of_forall h4))

lemma fderiv_jexp_blk (F : Frame J ι) (a : ι → ℝ) {i j : ι} (hij : i ≠ j) {h : J}
    (hh : h ∈ F.blk i j) : fderiv ℝ jexp (F.diag a) h = ddExp (a i) (a j) • h := by
  by_cases ha : a i = a j
  · have hc := F.commute_diag_of_eq hij hh ha
    have h1 : HasDerivAt (fun t : ℝ => F.diag a + t • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add (F.diag a)
    have h2 : HasFDerivAt jexp (fderiv ℝ jexp (F.diag a)) (F.diag a + (0 : ℝ) • h) := by
      simpa using hasFDerivAt_jexp' (F.diag a)
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    have h4 : ∀ t : ℝ, jexp (F.diag a + t • h) = opExp (t • L h) (jexp (F.diag a)) := fun t => by
      rw [jexp_eq_opExp, jexp_eq_opExp, map_add, map_smul, add_comm,
        opExp_add (hc.symm.smul_left t)]
      rfl
    have h5 := (hasDerivAt_opExp_zero (L h) (jexp (F.diag a))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall h4)
    rw [h3.unique h5, jexp_diag, jcomm, F.diag_mul_blk hij _ hh, ddExp, ite_eq_left ha, ha]
    congr 1; ring
  · set D := frameDer h (F.c i) with hD
    have hDm : D ∈ Der J := frameDer_mem _ _
    have h1 := hasDerivAt_opExp_zero D (F.diag a)
    have h2 : HasFDerivAt jexp (fderiv ℝ jexp (F.diag a)) (opExp ((0 : ℝ) • D) (F.diag a)) := by
      simpa using hasFDerivAt_jexp' (F.diag a)
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    have h4 : ∀ t : ℝ, jexp (opExp (t • D) (F.diag a)) = opExp (t • D) (jexp (F.diag a)) :=
      fun t => ((expDer ((Der J).smul_mem t hDm)).map_jexp _).symm
    have h5 := (hasDerivAt_opExp_zero D (jexp (F.diag a))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall h4)
    have h6 := h3.unique h5
    rw [hD, F.frameDer_diag hij hh, map_smul, jexp_diag, F.frameDer_diag hij hh] at h6
    have h7 : a i - a j ≠ 0 := sub_ne_zero.2 ha
    rw [ddExp, ite_eq_right ha, div_eq_inv_mul, mul_smul, ← h6, smul_smul, inv_mul_cancel₀ h7,
      one_smul]

variable [TraceForm J]

/-- The derivative of `exp_J` at `x = ∑ λ_i c_i` in the Peirce decomposition. -/
theorem fderiv_jexp [LinearOrder ι] (F : Frame J ι) (a : ι → ℝ) :
    (fderiv ℝ jexp (F.diag a)).toLinearMap = F.mult fun i j => ddExp (a i) (a j) :=
  F.eq_mult (fun i => by rw [ddExp_self]; exact fderiv_jexp_c F a i) fun p _ hv =>
    fderiv_jexp_blk F a p.ne hv

lemma fderiv_jexp_injective (x : J) : Function.Injective (fderiv ℝ jexp x) := by
  obtain ⟨n, F, a, rfl⟩ := exists_frame x
  have h := (F.multEquiv (fun i j => ddExp (a i) (a j)) (fun i => (ddExp_pos _ _).ne')
    fun p => (ddExp_pos _ _).ne').injective
  intro v w hvw
  refine h ?_
  rw [F.multEquiv_apply, F.multEquiv_apply, ← fderiv_jexp]
  exact hvw

/-- The derivative of `exp_J` as a continuous linear equivalence. -/
noncomputable def fderivJexpEquiv (x : J) : J ≃L[ℝ] J :=
  (LinearEquiv.ofInjectiveEndo (fderiv ℝ jexp x).toLinearMap
    (fderiv_jexp_injective x)).toContinuousLinearEquiv

lemma coe_fderivJexpEquiv (x : J) : (fderivJexpEquiv x : J →L[ℝ] J) = fderiv ℝ jexp x := rfl

/-- `log_J` is real-analytic on the open cone. -/
theorem analyticAt_jlog {y : J} (hy : y ∈ ocone J) : AnalyticAt ℝ (jlog (J := J)) y := by
  have : CompleteSpace J := FiniteDimensional.complete ℝ J
  set x := jlog y with hx
  have hxy : jexp x = y := jexp_jlog hy
  have h1 : HasStrictFDerivAt jexp (fderivJexpEquiv x : J →L[ℝ] J) x :=
    (analyticAt_jexp x).hasStrictFDerivAt
  let f := h1.toOpenPartialHomeomorph jexp
  have hfx : x ∈ f.source := h1.mem_toOpenPartialHomeomorph_source
  have hf : ∀ z, f z = jexp z := fun _ => rfl
  have h2 : AnalyticAt ℝ f.symm (f x) :=
    f.analyticAt_symm' hfx (analyticAt_jexp x) (coe_fderivJexpEquiv x).symm
  rw [hf, hxy] at h2
  refine h2.congr ?_
  have h3 : f.target ∈ nhds y := by
    rw [← hxy, ← hf]; exact f.open_target.mem_nhds (f.map_source hfx)
  filter_upwards [h3] with z hz
  have h4 : jexp (f.symm z) = z := f.right_inv hz
  rw [← jlog_jexp (f.symm z), h4]

lemma analyticAt_jsqrt {y : J} (hy : y ∈ ocone J) : AnalyticAt ℝ (jsqrt (J := J)) y := by
  have h : AnalyticAt ℝ (fun y : J => jexp ((1 / 2 : ℝ) • jlog y)) y :=
    (analyticAt_jexp _).comp ((analyticAt_const).smul (analyticAt_jlog hy))
  refine h.congr ?_
  filter_upwards [isOpen_ocone.mem_nhds hy] with z hz
  exact (jsqrt_eq_jexp hz).symm

lemma analyticAt_jisqrt {y : J} (hy : y ∈ ocone J) : AnalyticAt ℝ (jisqrt (J := J)) y := by
  have h : AnalyticAt ℝ (fun y : J => jexp ((-(1 / 2) : ℝ) • jlog y)) y :=
    (analyticAt_jexp _).comp ((analyticAt_const).smul (analyticAt_jlog hy))
  refine h.congr ?_
  filter_upwards [isOpen_ocone.mem_nhds hy] with z hz
  exact (jisqrt_eq_jexp hz).symm

end GibbsChart
