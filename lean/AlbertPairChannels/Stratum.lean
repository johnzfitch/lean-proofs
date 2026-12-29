/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Theorem 6.30: ambient strong regularity of the compact factor is generic; with the last statement
of Lemma 6.23.

The function `φ(q, K) = e₂₄(𝒰 - 1) det(1 + 𝒰)` is real analytic on `Ω × Ω`. It is not zero at one
explicit pair, so it is different from zero on an open dense subset of full measure of every open
part of `Ω × Ω`, and there `𝒰` is strongly regular. The paper finds such a pair by the small-loop
expansion near the point `(e, e)`. Here the pair is written down: `a`, `b`, `s` below are positive
definite matrices over `ℚ(i)` with `a b = s · diag(i, (4 - 3i)/5, (3 - 4i)/5)`, so the numbers `w_k`
of the pair `(φ(a²), φ(b²))` are known exactly. The paper has this pair in Appendix D.1.
-/
import AlbertPairChannels.RegularityTest
import AlbertPairChannels.AnalyticPolar
import Mathlib.MeasureTheory.Function.Jacobian

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open Matrix
open scoped RealInnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### A pair where the function is not zero -/

/-- A hermitian matrix `U* D U` with an upper unitriangular `U` and a positive diagonal matrix `D`
is positive definite. -/
lemma posDef_ldl (u v w : ℂ) (d : Fin 3 → ℝ) (hd : ∀ k, 0 < d k) :
    ((!![1, u, v; 0, 1, w; 0, 0, 1] : M3)ᴴ * diagonal (fun k => (d k : ℂ)) *
      !![1, u, v; 0, 1, w; 0, 0, 1]).PosDef := by
  refine PosDef.conjTranspose_mul_mul_same (PosDef.diagonal fun k => ?_) ?_
  · exact_mod_cast hd k
  · refine Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 ?_)
    rw [det_fin_three]; simp

/-- The first matrix of the pair. -/
noncomputable def witA : M3 := !![100, 89 + 16 * Complex.I, -62 + 20 * Complex.I;
  89 - 16 * Complex.I, 104, -44 + 30 * Complex.I;
  -62 - 20 * Complex.I, -44 - 30 * Complex.I, 47]

/-- The second matrix of the pair. -/
noncomputable def witB : M3 := !![105, -80 + 10 * Complex.I, 70 + 40 * Complex.I;
  -80 - 10 * Complex.I, 75, -42 - 44 * Complex.I;
  70 - 40 * Complex.I, -42 + 44 * Complex.I, 75]

/-- The positive factor of `witA * witB`. -/
noncomputable def witS : M3 := !![1710, 1140 - 855 * Complex.I, -1140;
  1140 + 855 * Complex.I, 1710, -570 - 570 * Complex.I;
  -1140, -570 + 570 * Complex.I, 855]

/-- The eigenvalues of the unitary factor of `witA * witB`. -/
noncomputable def witW : Fin 3 → ℂ :=
  ![Complex.I, 4 / 5 - 3 / 5 * Complex.I, 3 / 5 - 4 / 5 * Complex.I]

lemma witW_isTor : IsTor witW := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k <;> apply Complex.ext <;> simp [witW, Complex.conj_ofNat] <;> norm_num
  · apply Complex.ext <;> simp [witW] <;> norm_num

lemma witA_posDef : witA.PosDef := by
  convert posDef_ldl (89 / 100 + 4 / 25 * Complex.I) (-31 / 50 + 1 / 5 * Complex.I)
    (14 / 39 + 4 / 39 * Complex.I) ![100, 2223 / 100, 19 / 13]
    (by intro k; fin_cases k <;> norm_num) using 1
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [witA, Matrix.mul_apply, Fin.sum_univ_three, Complex.conj_ofNat] <;> norm_num

lemma witB_posDef : witB.PosDef := by
  convert posDef_ldl (-16 / 21 + 2 / 21 * Complex.I) (2 / 3 + 8 / 21 * Complex.I)
    (158 / 275 - 144 / 275 * Complex.I) ![105, 275 / 21, 57 / 11]
    (by intro k; fin_cases k <;> norm_num) using 1
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [witB, Matrix.mul_apply, Fin.sum_univ_three, Complex.conj_ofNat] <;> norm_num

lemma witS_posDef : witS.PosDef := by
  convert posDef_ldl (2 / 3 - 1 / 2 * Complex.I) (-2 / 3)
    (4 / 11) ![1710, 1045 / 2, 285 / 11]
    (by intro k; fin_cases k <;> norm_num) using 1
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [witS, Matrix.mul_apply, Fin.sum_univ_three, Complex.conj_ofNat] <;> norm_num

lemma witA_mul_witB : witA * witB = witS * diagonal witW := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [witA, witB, witS, witW, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- The pair `(φ(a²), φ(b²))` lies in `Ω × Ω`, and its numbers `w_k` are `witW`. -/
lemma wit_polarEig : phi (witA * witA) ∈ Om ∧ phi (witB * witB) ∈ Om ∧
    PolarEig (phi (witA * witA)) (phi (witB * witB)) witW := by
  have h : ∀ {a : M3}, a.PosDef → phi (a * a) ∈ Om := fun {a} ha => by
    have h1 : (a * a).IsHermitian := by rw [IsHermitian, conjTranspose_mul, ha.1]
    rw [phi_mem_Om h1]
    have h2 := PosDef.conjTranspose_mul_mul_same (PosDef.one (n := Fin 3) (R := ℂ)) (B := a)
      (Matrix.mulVec_injective_of_isUnit ha.isUnit)
    rwa [mul_one, ha.1] at h2
  refine ⟨h witA_posDef, h witB_posDef, 1, witA, witB, witS, dS witW witW_isTor, witA_posDef,
    witB_posDef, witS_posDef, witA_mul_witB, rfl, rfl, ?_⟩
  have h1 := isEig_conj 1 witW witW_isTor
  rwa [one_mul, inv_one, mul_one] at h1

/-! ### The function `φ` -/

/-- The function `φ(q, K) = e₂₄(𝒰(q, K) - 1) det(1 + 𝒰(q, K))` of Theorem 6.30. -/
noncomputable def regFun (p : J × J) : ℝ :=
  e24 (F4.toEnd (Uc p.1 p.2)) * LinearMap.det (1 + F4.toEnd (Uc p.1 p.2))

/-- **Theorem 6.30**: `φ` is not identically zero. -/
theorem regFun_witness : (phi (witA * witA), phi (witB * witB)) ∈ Om ×ˢ Om ∧
    regFun (phi (witA * witA), phi (witB * witB)) ≠ 0 := by
  obtain ⟨h1, h2, h⟩ := wit_polarEig
  refine ⟨⟨h1, h2⟩, ?_⟩
  have hs : sR witW = 14 / 5 := by simp [sR, sw_eq, witW]; norm_num
  have hr : rR witW = 53 / 25 := by
    simp [rR, sw_eq, witW, Complex.normSq_apply]; norm_num
  rw [regFun, e24_Uc_real h, det_one_add_Uc_real h, hs, hr]
  norm_num

/-- **Theorem 6.30**: where `φ` is not zero, `𝒰(q, K)` is ambiently strongly regular. (The converse
fails: `φ` vanishes also where two of the numbers `w_k` are opposite.) -/
theorem stronglyRegular_of_regFun {q K : J} (hq : q ∈ Om) (hK : K ∈ Om)
    (h : regFun (q, K) ≠ 0) : StronglyRegular q K := by
  obtain ⟨w, hw⟩ := exists_polarEig hq hK
  rw [stronglyRegular_iff_scalar hq hK hw]
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  have h3 : ((e24 (F4.toEnd (Uc q K)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1
  have h4 : ((LinearMap.det (1 + F4.toEnd (Uc q K)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2
  rw [e24_Uc hw] at h3
  rw [det_one_add_Uc hw] at h4
  obtain ⟨h5, h6⟩ := mul_ne_zero_iff.1 h3
  refine mul_ne_zero (mul_ne_zero (fun h7 => h5 (by rw [h7]; norm_num)) fun h7 => h4 ?_) h6
  rw [show 2 + sw w + conj (sw w) = sw w + conj (sw w) + 2 by ring, h7]; ring

/-- The value at `r` of a polynomial of degree `27` is a combination of its coefficients. -/
lemma det_one_add_eq (f : Module.End ℝ J) :
    LinearMap.det (1 + f) = -∑ i ∈ range 28, f.charpoly.coeff i * (-1) ^ i := by
  have h1 : f.charpoly.natDegree = 27 := by rw [LinearMap.charpoly_natDegree, finrank_J]
  rw [← Polynomial.eval_eq_sum_range' (by rw [h1]; norm_num), LinearMap.eval_charpoly]
  have h2 : (algebraMap ℝ (Module.End ℝ J)) (-1) - f = (-1 : ℝ) • (1 + f) := by
    rw [map_neg, map_one]; module
  rw [h2, LinearMap.det_smul, finrank_J]; norm_num

/-- **Theorem 6.30**: `φ` is real analytic on `Ω × Ω`. -/
theorem regFun_analytic : AnalyticOnNhd ℝ regFun (Om ×ˢ Om) := fun p hp => by
  have h := Uc_analytic p hp
  have h1 : AnalyticAt ℝ (fun p : J × J => e24 (F4.toEnd (Uc p.1 p.2))) p :=
    an_charpoly_coeff (G := fun p : J × J => F4.toCLM (Uc p.1 p.2) - 1) (h.sub analyticAt_const) 3
  refine h1.mul ?_
  simp only [det_one_add_eq]
  exact (Finset.analyticAt_fun_sum _ fun i _ => (an_charpoly_coeff h i).mul analyticAt_const).neg

/-! ### Analytic functions on `Ω × Ω` -/

lemma expJ_analytic (x : J) : AnalyticAt ℝ expJ x := by
  have h : expJ = fun x => NormedSpace.exp (toC (L x)) 1 := funext expJ_eq
  rw [h]
  exact ((ContinuousLinearMap.apply ℝ J (1 : J)).analyticAt _).comp
    ((NormedSpace.exp_analytic (𝕂 := ℝ) _).comp (an_L analyticAt_id))

/-- The logarithmic coordinates of `Ω × Ω`. -/
noncomputable def expP (p : J × J) : J × J := (expJ p.1, expJ p.2)

lemma expP_analytic : AnalyticOnNhd ℝ expP Set.univ := fun p _ =>
  ((expJ_analytic p.1).comp analyticAt_fst).prod ((expJ_analytic p.2).comp analyticAt_snd)

lemma expP_mem (p : J × J) : expP p ∈ Om ×ˢ Om := ⟨expJ_mem _, expJ_mem _⟩

lemma exists_expP {p : J × J} (hp : p ∈ Om ×ˢ Om) : ∃ p', expP p' = p :=
  ⟨(logJ p.1, logJ p.2), Prod.ext (expJ_logJ hp.1) (expJ_logJ hp.2)⟩

/-- A real analytic function on `Ω × Ω` that is not zero at one point is different from zero on an
open dense subset of full measure of every open subset of `Ω × Ω`. -/
theorem generic_ne_zero {F : J × J → ℝ} (hF : AnalyticOnNhd ℝ F (Om ×ˢ Om)) {p₀ : J × J}
    (hp₀ : p₀ ∈ Om ×ˢ Om) (h0 : F p₀ ≠ 0) {V : Set (J × J)} (hV : IsOpen V)
    (hVO : V ⊆ Om ×ˢ Om) :
    IsOpen {p ∈ V | F p ≠ 0} ∧ V ⊆ closure {p ∈ V | F p ≠ 0} ∧
      ∀ [MeasurableSpace (J × J)] [BorelSpace (J × J)] (μ : MeasureTheory.Measure (J × J))
        [μ.IsAddHaarMeasure], μ {p ∈ V | F p = 0} = 0 := by
  have hG : AnalyticOnNhd ℝ (fun p => F (expP p)) Set.univ := fun p hp =>
    (hF _ (expP_mem p)).comp (expP_analytic p hp)
  obtain ⟨p₁, rfl⟩ := exists_expP hp₀
  have hc : Continuous expP := continuous_iff_continuousAt.2 fun p =>
    (expP_analytic p (Set.mem_univ p)).continuousAt
  refine ⟨?_, fun p hp => ?_, fun {_} {_} μ _ => ?_⟩
  · have hF' : ContinuousOn F V := fun p hp => (hF p (hVO hp)).continuousAt.continuousWithinAt
    exact hF'.isOpen_inter_preimage hV isOpen_compl_singleton
  · rw [mem_closure_iff]
    intro U hU hpU
    obtain ⟨p', rfl⟩ := exists_expP (hVO hp)
    obtain ⟨z, hz, hz'⟩ := (dense_ne_zero hG h0).inter_open_nonempty _
      ((hU.inter hV).preimage hc) ⟨p', hpU, hp⟩
    exact ⟨expP z, hz.1, hz.2, hz'⟩
  · have h1 := measure_zeros hG h0 μ
    have h2 := MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      (f := expP) (fun p _ =>
        (expP_analytic p (Set.mem_univ p)).differentiableAt.differentiableWithinAt) h1
    refine MeasureTheory.measure_mono_null (fun p hp => ?_) h2
    obtain ⟨p', rfl⟩ := exists_expP (hVO hp.1)
    exact ⟨p', hp.2, rfl⟩

/-- **Theorem 6.30**: in every open subset `V` of `Ω × Ω`, for example in every connected component
of the set of the generic pairs, the pairs with a strongly regular compact factor contain the open
dense subset `φ ≠ 0`, and the complement of this subset in `V` has measure zero. -/
theorem stronglyRegular_generic {V : Set (J × J)} (hV : IsOpen V) (hVO : V ⊆ Om ×ˢ Om) :
    (∀ p ∈ V, regFun p ≠ 0 → StronglyRegular p.1 p.2) ∧
    IsOpen {p ∈ V | regFun p ≠ 0} ∧ V ⊆ closure {p ∈ V | regFun p ≠ 0} ∧
      ∀ [MeasurableSpace (J × J)] [BorelSpace (J × J)] (μ : MeasureTheory.Measure (J × J))
        [μ.IsAddHaarMeasure], μ {p ∈ V | regFun p = 0} = 0 :=
  ⟨fun _ hp h => stronglyRegular_of_regFun (hVO hp).1 (hVO hp).2 h,
    generic_ne_zero regFun_analytic regFun_witness.1 regFun_witness.2 hV hVO⟩

/-! ### The minors of the adjoint operator -/

/-- The matrix of `Ad_𝒰 - 1` in a basis of the derivations. -/
noncomputable def adMat (b : Module.Basis (Fin 52) ℝ DerJ) (p : J × J) :
    Matrix (Fin 52) (Fin 52) ℝ :=
  LinearMap.toMatrix b b ((AdJ (Uc p.1 p.2)).toLinearMap - LinearMap.id)

lemma toCLM_inv (g : F4) : F4.toCLM g⁻¹ = star (F4.toCLM g) := by
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [star_inner, F4.toCLM_apply, F4.toCLM_apply, ← F4.inner_map g, F4.apply_inv]

/-- A derivation as a continuous linear map. -/
noncomputable def derIncl : DerJ →ₗ[ℝ] J →L[ℝ] J where
  toFun D := toC (D : Module.End ℝ J)
  map_add' _ _ := map_add toC _ _
  map_smul' _ _ := map_smul toC _ _

lemma derIncl_AdJ (g : F4) (D : DerJ) :
    derIncl (AdJ g D) = F4.toCLM g * derIncl D * star (F4.toCLM g) := by
  rw [← toCLM_inv]
  exact ContinuousLinearMap.ext fun x => AdJ_apply g D x

/-- The entries of the matrix are real analytic on `Ω × Ω`. -/
lemma adMat_analytic (b : Module.Basis (Fin 52) ℝ DerJ) (i j : Fin 52) :
    AnalyticOnNhd ℝ (fun p => adMat b p i j) (Om ×ˢ Om) := fun p hp => by
  have hι : Function.Injective derIncl := fun D D' h => Subtype.ext (toC_injective h)
  obtain ⟨l, hl⟩ := derIncl.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hι)
  have h1 : ∀ p : J × J, adMat b p i j = (Finsupp.lapply i ∘ₗ b.repr.toLinearMap ∘ₗ l)
      (F4.toCLM (Uc p.1 p.2) * derIncl (b j) * star (F4.toCLM (Uc p.1 p.2)) - derIncl (b j)) :=
    fun p => by
      have h2 : ∀ D, l (derIncl D) = D := fun D => LinearMap.congr_fun hl D
      rw [← derIncl_AdJ, ← map_sub, LinearMap.comp_apply, LinearMap.comp_apply, h2, adMat,
        LinearMap.toMatrix_apply]
      rfl
  simp only [h1]
  have h := Uc_analytic p hp
  refine ((LinearMap.toContinuousLinearMap _).analyticAt _).comp ((AnalyticAt.mul
    (h.mul analyticAt_const) ?_).sub analyticAt_const)
  exact ((starL' (R := ℝ) (A := J →L[ℝ] J) : (J →L[ℝ] J) →L[ℝ] J →L[ℝ] J).analyticAt _).comp h

lemma det_analytic {n : Type*} [Fintype n] [DecidableEq n] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : E → Matrix n n ℝ} {x : E}
    (h : ∀ i j, AnalyticAt ℝ (fun y => M y i j) x) : AnalyticAt ℝ (fun y => (M y).det) x := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

/-- **Lemma 6.23**: the function `D(q, K)`, the sum of the squares of the `42 × 42` minors of
`Ad_𝒰 - 1`, is real analytic on `Ω × Ω`. -/
theorem minorSum_analytic (b : Module.Basis (Fin 52) ℝ DerJ) :
    AnalyticOnNhd ℝ (fun p => minorSum (adMat b p) 42) (Om ×ˢ Om) := fun p hp =>
  Finset.analyticAt_fun_sum _ fun _ _ => Finset.analyticAt_fun_sum _ fun _ _ =>
    (det_analytic fun _ _ => adMat_analytic b _ _ p hp).pow 2

/-- **Lemma 6.23** and **Theorem 6.30**: the strongly regular pairs of `Ω × Ω` are the pairs with
`D(q, K) ≠ 0`. They form an open dense subset of full measure of every open subset `V` of `Ω × Ω`,
for example of every connected component of the set of the generic pairs. -/
theorem stronglyRegular_open_dense {V : Set (J × J)} (hV : IsOpen V) (hVO : V ⊆ Om ×ˢ Om) :
    IsOpen {p ∈ V | StronglyRegular p.1 p.2} ∧ V ⊆ closure {p ∈ V | StronglyRegular p.1 p.2} ∧
      ∀ [MeasurableSpace (J × J)] [BorelSpace (J × J)] (μ : MeasureTheory.Measure (J × J))
        [μ.IsAddHaarMeasure], μ {p ∈ V | ¬ StronglyRegular p.1 p.2} = 0 := by
  let b : Module.Basis (Fin 52) ℝ DerJ := Module.finBasisOfFinrankEq ℝ DerJ finrank_DerJ
  have h1 : ∀ p ∈ Om ×ˢ Om, StronglyRegular p.1 p.2 ↔ minorSum (adMat b p) 42 ≠ 0 :=
    fun p hp => stronglyRegular_iff_minors hp.1 hp.2 b
  have h2 := (h1 _ regFun_witness.1).1
    (stronglyRegular_of_regFun regFun_witness.1.1 regFun_witness.1.2 regFun_witness.2)
  obtain ⟨h3, h4, h5⟩ := generic_ne_zero (minorSum_analytic b) regFun_witness.1 h2 hV hVO
  have h6 : {p ∈ V | StronglyRegular p.1 p.2} = {p ∈ V | minorSum (adMat b p) 42 ≠ 0} :=
    Set.ext fun p => and_congr_right fun hp => h1 p (hVO hp)
  have h7 : {p ∈ V | ¬ StronglyRegular p.1 p.2} = {p ∈ V | minorSum (adMat b p) 42 = 0} :=
    Set.ext fun p => and_congr_right fun hp => by rw [h1 p (hVO hp), not_not]
  rw [h6, h7]
  exact ⟨h3, h4, h5⟩

end AlbertPairChannels
