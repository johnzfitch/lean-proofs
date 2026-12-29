/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Section 6: the compact factor `𝒰(q, K)` depends real analytically on the pair `(q, K)` in `Ω × Ω`.

The square root of the cone is a local inverse of `y ↦ y²`, whose derivative `2 L_y` is invertible
for `y` in `Ω`; the inverse is a rational map. The coefficients of the characteristic polynomial
and the minors of the adjoint operator are polynomials in the matrix entries.
-/
import AlbertPairChannels.GenericPairs
import AlbertPairChannels.Polar
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J Filter Topology
open scoped RealInnerProductSpace

/-! ### The square root and the inverse -/

/-- The operator `2 L_y` for `y` in `Ω`, which is invertible. -/
noncomputable def twoL {y : J} (hy : y ∈ Om) : J ≃L[ℝ] J :=
  (LinearEquiv.ofInjectiveEndo ((2 : ℝ) • L y) (by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra h
    have h1 := hy z h
    have h2 : (2 : ℝ) • (y * z) = 0 := hz
    rw [(smul_eq_zero.1 h2).resolve_left two_ne_zero, inner_zero_left] at h1
    exact lt_irrefl _ h1)).toContinuousLinearEquiv

lemma twoL_apply {y : J} (hy : y ∈ Om) (z : J) : twoL hy z = (2 : ℝ) • (y * z) := rfl

lemma sq_hasStrictFDerivAt {y : J} (hy : y ∈ Om) :
    HasStrictFDerivAt (fun y : J => y * y) (twoL hy : J →L[ℝ] J) y := by
  have h := mulC.hasStrictFDerivAt_of_bilinear (hasStrictFDerivAt_id y) (hasStrictFDerivAt_id y)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
  change y * z + z * y = (2 : ℝ) • (y * z)
  rw [mul_comm z y, two_smul]

lemma sq_analyticAt (y : J) : AnalyticAt ℝ (fun y : J => y * y) y :=
  an_mul analyticAt_id analyticAt_id

/-- The square root is real analytic on `Ω`. -/
theorem sqrtJ_analyticAt {x : J} (hx : x ∈ Om) : AnalyticAt ℝ sqrtJ x := by
  have hy := sqrtJ_mem hx
  have hd := sq_hasStrictFDerivAt hy
  have h := (hd.toOpenPartialHomeomorph _).analyticAt_symm' (i := twoL hy)
    hd.mem_toOpenPartialHomeomorph_source (sq_analyticAt _) hd.hasFDerivAt.fderiv
  rw [HasStrictFDerivAt.toOpenPartialHomeomorph_coe, sqrtJ_mul_self hx] at h
  refine h.congr ?_
  have h1 := hd.eventually_right_inverse
  have h2 := hd.localInverse_continuousAt
  have h3 := hd.localInverse_apply_image
  rw [sqrtJ_mul_self hx] at h1 h2 h3
  have h4 : ∀ᶠ z in 𝓝 x, hd.localInverse _ _ _ z ∈ Om :=
    h2.eventually_mem (isOpen_Om.mem_nhds (by rw [h3]; exact hy))
  filter_upwards [h1, h4] with z hz hz'
  exact (sqrtJ_unique hz' hz).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → J} {x : E}

lemma an_lin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : J →ₗ[ℝ] F)
    (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun y => T (f y)) x :=
  (T.toContinuousLinearMap.analyticAt _).comp hf

lemma an_nrm (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun y => nrm (f y)) x := by
  have h : ∀ y, nrm (f y) = tr (sharp (f y) * f y) / 3 := fun y => by
    rw [sharp_mul_self, map_smul, tr_one, smul_eq_mul]; ring
  simp only [h, sharp_eq, sig]
  have h1 := an_mul hf hf
  have h2 := an_lin tr hf
  exact (an_lin tr (an_mul ((h1.sub (h2.smul hf)).add
    ((((h2.pow 2).sub (an_lin tr h1)).div_const).smul analyticAt_const)) hf)).div_const

lemma an_invJ (hf : AnalyticAt ℝ f x) (h0 : nrm (f x) ≠ 0) :
    AnalyticAt ℝ (fun y => invJ (f y)) x := by
  simp only [invJ, sharp_eq, sig]
  have h1 := an_mul hf hf
  have h2 := an_lin tr hf
  exact ((an_nrm hf).inv h0).smul ((h1.sub (h2.smul hf)).add
    ((((h2.pow 2).sub (an_lin tr h1)).div_const).smul analyticAt_const))

lemma an_L (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun y => toC (L (f y))) x :=
  an_lin (toC.toLinearMap ∘ₗ L) hf

lemma an_P (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun y => toC (P (f y))) x := by
  have h : ∀ y, toC (P (f y)) = (2 : ℝ) • (toC (L (f y)) * toC (L (f y))) -
      toC (L (f y * f y)) := fun y => rfl
  simp only [h]
  exact ((analyticAt_const (v := (2 : ℝ))).smul ((an_L hf).mul (an_L hf))).sub (an_L (an_mul hf hf))

lemma an_sqrtJ (hf : AnalyticAt ℝ f x) (h : f x ∈ Om) : AnalyticAt ℝ (fun y => sqrtJ (f y)) x :=
  (sqrtJ_analyticAt h).comp hf

lemma an_Ps (hf : AnalyticAt ℝ f x) (h : f x ∈ Om) : AnalyticAt ℝ (fun y => toC (Ps (f y))) x :=
  an_P (an_sqrtJ hf h)

lemma an_Pn (hf : AnalyticAt ℝ f x) (h : f x ∈ Om) : AnalyticAt ℝ (fun y => toC (Pn (f y))) x :=
  an_P (an_invJ (an_sqrtJ hf h) (nrm_sqrtJ_ne h))

lemma an_starJ (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (h : f x ∈ Om) :
    AnalyticAt ℝ (fun y => starJ (f y) (g y)) x :=
  ((ContinuousLinearMap.id ℝ (J →L[ℝ] J)).analyticAt_bilinear _).comp₂ (an_Ps hf h) hg

/-! ### The compact factor -/

/-- The compact factor is a real analytic function of analytic arguments in `Ω`. -/
theorem an_Uc (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (h : f x ∈ Om) (h' : g x ∈ Om) :
    AnalyticAt ℝ (fun y => F4.toCLM (Uc (f y) (g y))) x := by
  have h1 : AnalyticAt ℝ (fun y => toC (Pn (starJ (f y) (g y))) * toC (Ps (f y)) *
      toC (Ps (g y))) x :=
    ((an_Pn (an_starJ hf hg h) (starJ_mem h h')).mul (an_Ps hf h)).mul (an_Ps hg h')
  refine h1.congr ?_
  filter_upwards [hf.continuousAt.eventually_mem (isOpen_Om.mem_nhds h),
    hg.continuousAt.eventually_mem (isOpen_Om.mem_nhds h')] with y hy hy'
  exact ContinuousLinearMap.ext fun z => (Uc_apply hy hy' z).symm

/-- **Section 6**: `𝒰(q, K)` is real analytic on `Ω × Ω`. -/
theorem Uc_analytic : AnalyticOnNhd ℝ (fun p : J × J => F4.toCLM (Uc p.1 p.2)) (Om ×ˢ Om) :=
  fun _ hp => an_Uc analyticAt_fst analyticAt_snd hp.1 hp.2

/-- The coefficients of the characteristic polynomial are analytic functions of the operator. -/
lemma an_charpoly_coeff {G : E → J →L[ℝ] J} (hG : AnalyticAt ℝ G x) (i : ℕ) :
    AnalyticAt ℝ (fun y => (G y).toLinearMap.charpoly.coeff i) x := by
  let b := Module.finBasis ℝ (J →L[ℝ] J)
  let φ : (J →L[ℝ] J) →ₗ[ℝ] Module.End ℝ J := ContinuousLinearMap.coeLM ℝ
  have h : ∀ y, (G y).toLinearMap.charpoly.coeff i =
      MvPolynomial.aeval (fun j => b.repr (G y) j) ((LinearMap.polyCharpoly φ b).coeff i) :=
    fun y => (LinearMap.polyCharpoly_coeff_eval φ b (G y) i).symm
  simp only [h]
  refine AnalyticAt.aeval_mvPolynomial (fun j => ?_) _
  exact ((Finsupp.lapply j ∘ₗ b.repr.toLinearMap).toContinuousLinearMap.analyticAt _).comp hG

end AlbertPairChannels
