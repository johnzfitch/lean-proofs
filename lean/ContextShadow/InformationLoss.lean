/-
"Every Context Casts a Shadow", Theorems 6.3 and 6.5: the information lost under a change of the
weights.

The session embeddings `h_j` are jointly Gaussian with mean zero and covariances `ρ_{ij} S`. For two
weight vectors `w` and `w'` the entropy of `s' = Σ w'_j h_j` given `s = Σ w_j h_j` is computed from
the definitions. The vector `z = s' - β s`, with `β = q_{ww'} / q_{ww}`, is Gaussian and has
covariance zero with `s`, so it is independent of `s`. Hence `s'` given `s = x` has the distribution
`N(βx, c S)` with `c = q_{w'w'} - q_{ww'}² / q_{ww}`, the Schur complement, and its entropy does not
depend on `x`. Independent embeddings with the same distribution are the case `ρ = 1`.
-/
import ContextShadow.Entropy
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

namespace ContextShadow

open MeasureTheory ProbabilityTheory Real Matrix WithLp
open scoped RealInnerProductSpace MatrixOrder

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The conditional differential entropy `H(Y | X) = ∫ H(Y | X = x) dP_X(x)`: the mean, over the
distribution of `X`, of the entropy of the conditional distribution of `Y` given `X = x`. -/
noncomputable def condDiffEntropy {E F : Type*} [MeasurableSpace E] [MeasureSpace F]
    [StandardBorelSpace F] [Nonempty F] (Y : Ω → F) (X : Ω → E) (P : Measure Ω)
    [IsFiniteMeasure P] : ℝ :=
  ∫ x, diffEntropy (condDistrib Y X P x) ∂(P.map X)

/-! ### Linear combinations of the embeddings -/

section

variable {J ι : Type*} [Fintype J]

/-- The shadow centroid `s = Σ_j w_j h_j` of the session embeddings. -/
noncomputable def centroid (w : J → ℝ) (h : J → Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    EuclideanSpace ℝ ι := ∑ j, w j • h j ω

section

variable [Finite ι] {h : J → Ω → EuclideanSpace ℝ ι}

omit [Fintype J] in
lemma memLp_coord (hG : HasGaussianLaw (fun ω j => h j ω) P) (p : J × ι) (c : ℝ) :
    MemLp (fun ω => c * h p.1 ω p.2) 2 P := by
  have := Fintype.ofFinite ι
  have h1 : HasGaussianLaw (fun ω => h p.1 ω) P := hG.eval p.1
  exact ((h1.map_fun (EuclideanSpace.proj p.2 : EuclideanSpace ℝ ι →L[ℝ] ℝ)).memLp_two).const_mul c

/-- The pair of two centroids is Gaussian. -/
lemma hasGaussianLaw_centroid (hG : HasGaussianLaw (fun ω j => h j ω) P) (u v : J → ℝ) :
    HasGaussianLaw (fun ω => (centroid u h ω, centroid v h ω)) P := by
  have := Fintype.ofFinite ι
  let L : (J → ℝ) → (J → EuclideanSpace ℝ ι) →L[ℝ] EuclideanSpace ℝ ι := fun w =>
    ∑ j, w j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => EuclideanSpace ℝ ι) j
  have h1 : ∀ w ω, centroid w h ω = L w fun j => h j ω := fun w ω => by simp [centroid, L]
  simp_rw [h1]
  exact hG.map_fun ((L u).prod (L v))

end

variable [Fintype ι] {h : J → Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {ρ : Matrix J J ℝ}

omit [MeasurableSpace Ω] in
lemma inner_centroid (w : J → ℝ) (x : EuclideanSpace ℝ ι) (ω : Ω) :
    ⟪x, centroid w h ω⟫ = ∑ p : J × ι, w p.1 * x p.2 * h p.1 ω p.2 := by
  rw [centroid, inner_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The covariance block of two centroids: `Cov(⟨x, s_u⟩, ⟨y, s_v⟩) = (uᵀρv) (xᵀSy)`. -/
theorem covariance_centroid [IsFiniteMeasure P] (hG : HasGaussianLaw (fun ω j => h j ω) P)
    (hcov : ∀ i j a b, cov[fun ω => h i ω a, fun ω => h j ω b; P] = ρ i j * S a b)
    (u v : J → ℝ) (x y : EuclideanSpace ℝ ι) :
    cov[fun ω => ⟪x, centroid u h ω⟫, fun ω => ⟪y, centroid v h ω⟫; P] =
      (u ⬝ᵥ ρ *ᵥ v) * (x ⬝ᵥ S *ᵥ y) := by
  simp_rw [inner_centroid]
  rw [covariance_fun_sum_fun_sum (X := fun p ω => u p.1 * x p.2 * h p.1 ω p.2)
    (Y := fun p ω => v p.1 * y p.2 * h p.1 ω p.2) (fun p => memLp_coord hG p _)
    (fun p => memLp_coord hG p _)]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov]
  have h1 : (u ⬝ᵥ ρ *ᵥ v) * (x ⬝ᵥ S *ᵥ y) =
      ∑ j, ∑ a, ∑ j', ∑ b, u j * (ρ j j' * v j') * (x a * (S a b * y b)) := by
    simp only [dotProduct, mulVec]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul_sum]
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma integral_centroid [IsFiniteMeasure P] (hG : HasGaussianLaw (fun ω j => h j ω) P)
    (h0 : ∀ j, ∫ ω, h j ω ∂P = 0) (u : J → ℝ) : ∫ ω, centroid u h ω ∂P = 0 := by
  simp only [centroid]
  rw [integral_finsetSum _ fun j _ => ?_]
  · simp [integral_smul, h0]
  · have h1 : HasGaussianLaw (fun ω => h j ω) P := hG.eval j
    exact h1.integrable.smul (u j)

variable [DecidableEq ι]

/-- The distribution of a centroid is `N(0, (uᵀρu) S)`. -/
theorem map_centroid [IsFiniteMeasure P] (hG : HasGaussianLaw (fun ω j => h j ω) P)
    (h0 : ∀ j, ∫ ω, h j ω ∂P = 0)
    (hcov : ∀ i j a b, cov[fun ω => h i ω a, fun ω => h j ω b; P] = ρ i j * S a b)
    (hS : S.PosSemidef) (u : J → ℝ) (hu : 0 ≤ u ⬝ᵥ ρ *ᵥ u) :
    P.map (centroid u h) = multivariateGaussian 0 ((u ⬝ᵥ ρ *ᵥ u) • S) := by
  have h1 : HasGaussianLaw (centroid u h) P := (hasGaussianLaw_centroid hG u u).fst
  have := h1.isGaussian_map
  refine IsGaussian.ext ?_ ?_
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [integral_map h1.aemeasurable (by fun_prop), integral_centroid hG h0]
  · ext x y
    rw [covarianceBilin_multivariateGaussian (hS.smul hu),
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covariance_map_fun (by fun_prop) (by fun_prop) h1.aemeasurable,
      covariance_centroid hG hcov, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-! ### The conditional distribution -/

omit [Fintype J] [MeasurableSpace Ω] in
lemma multivariateGaussian_eq_map (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    multivariateGaussian m S = (multivariateGaussian 0 S).map fun x => m + x := by
  rw [multivariateGaussian, multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp

/-- **The conditional distribution of `s'` given `s`.** For almost every `x` it is `N(βx, c S)` with
`β = q_{ww'} / q_{ww}` and `c = q_{w'w'} - q_{ww'}² / q_{ww}`. -/
theorem condDistrib_centroid [IsProbabilityMeasure P] (hG : HasGaussianLaw (fun ω j => h j ω) P)
    (h0 : ∀ j, ∫ ω, h j ω ∂P = 0)
    (hcov : ∀ i j a b, cov[fun ω => h i ω a, fun ω => h j ω b; P] = ρ i j * S a b)
    (hS : S.PosSemidef) (hρ : ρ.PosSemidef) (w w' : J → ℝ) (hw : 0 < w ⬝ᵥ ρ *ᵥ w) :
    0 ≤ w' ⬝ᵥ ρ *ᵥ w' - (w ⬝ᵥ ρ *ᵥ w') ^ 2 / (w ⬝ᵥ ρ *ᵥ w) ∧
    ∀ᵐ x ∂(P.map (centroid w h)), condDistrib (centroid w' h) (centroid w h) P x =
      multivariateGaussian (((w ⬝ᵥ ρ *ᵥ w') / (w ⬝ᵥ ρ *ᵥ w)) • x)
        ((w' ⬝ᵥ ρ *ᵥ w' - (w ⬝ᵥ ρ *ᵥ w') ^ 2 / (w ⬝ᵥ ρ *ᵥ w)) • S) := by
  set q := w ⬝ᵥ ρ *ᵥ w with hq
  set r := w ⬝ᵥ ρ *ᵥ w' with hr
  set c := w' ⬝ᵥ ρ *ᵥ w' - r ^ 2 / q with hc
  set β := r / q with hβ
  -- the residual `z = s' - β s`
  set v : J → ℝ := w' - β • w with hv
  have hsymm : w' ⬝ᵥ ρ *ᵥ w = r := by
    have h1 : ρᵀ = ρ := by simpa using hρ.1.eq
    rw [hr, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h1]
  have hwv : w ⬝ᵥ ρ *ᵥ v = 0 := by
    rw [hv, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, ← hq, ← hr, hβ, smul_eq_mul,
      div_mul_cancel₀ _ hw.ne', sub_self]
  have hvv : v ⬝ᵥ ρ *ᵥ v = c := by
    have h1 : v ⬝ᵥ ρ *ᵥ v = w' ⬝ᵥ ρ *ᵥ v - β * (w ⬝ᵥ ρ *ᵥ v) := by
      nth_rewrite 1 [hv]
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [h1, hwv, mul_zero, sub_zero, hv, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul,
      hsymm, hc, hβ, smul_eq_mul]
    ring
  have hc0 : 0 ≤ c := hvv ▸ hρ.dotProduct_mulVec_nonneg v
  refine ⟨hc0, ?_⟩
  have hs := (hasGaussianLaw_centroid hG w v).fst
  have hz := (hasGaussianLaw_centroid hG w v).snd
  have hs' := (hasGaussianLaw_centroid hG w' w).fst
  have hsz : ∀ ω, centroid w' h ω = β • centroid w h ω + centroid v h ω := fun ω => by
    simp only [centroid, Finset.smul_sum, ← Finset.sum_add_distrib, hv, Pi.sub_apply, Pi.smul_apply,
      smul_smul, ← add_smul, smul_eq_mul, add_sub_cancel]
  have hind : IndepFun (centroid w h) (centroid v h) P :=
    (hasGaussianLaw_centroid hG w v).indepFun_of_covariance_inner fun x y => by
      rw [covariance_centroid hG hcov, hwv, zero_mul]
  let κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
    ⟨fun x => multivariateGaussian (β • x) (c • S), measurable_multivariateGaussian.comp
      ((measurable_id.const_smul β).prodMk measurable_const)⟩
  have hκ : ∀ x, κ x = multivariateGaussian (β • x) (c • S) := fun x => rfl
  have : IsMarkovKernel κ := ⟨fun x => by rw [hκ]; infer_instance⟩
  refine condDistrib_ae_eq_of_measure_eq_compProd (κ := κ) hs.aemeasurable hs'.aemeasurable ?_
  have hφ : Measurable fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => (p.1, β • p.1 + p.2) := by
    fun_prop
  have h1 : P.map (fun ω => (centroid w h ω, centroid w' h ω)) =
      ((P.map (centroid w h)).prod (P.map (centroid v h))).map fun p => (p.1, β • p.1 + p.2) := by
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hs.aemeasurable hz.aemeasurable).1 hind,
      AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable
        (hs.aemeasurable.prodMk hz.aemeasurable)]
    simp only [Function.comp_def, hsz]
  have hlaw : P.map (centroid v h) = multivariateGaussian 0 (c • S) := by
    rw [map_centroid hG h0 hcov hS v (hvv ▸ hc0), hvv]
  ext A hA
  rw [h1, Measure.map_apply hφ hA, Measure.prod_apply (hφ hA), Measure.compProd_apply hA]
  refine lintegral_congr fun x => ?_
  rw [hκ, multivariateGaussian_eq_map (β • x), hlaw, Measure.map_apply (by fun_prop)
    (measurable_prodMk_left hA)]
  rfl

/-! ### The theorems -/

omit [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] in
/-- The Schur complement is positive for vectors that are not proportional. -/
lemma schur_pos (hρ : ρ.PosDef) {w w' : J → ℝ} (hw : LinearIndependent ℝ ![w, w']) :
    0 < w ⬝ᵥ ρ *ᵥ w ∧ 0 < w' ⬝ᵥ ρ *ᵥ w' ∧
      0 < w' ⬝ᵥ ρ *ᵥ w' - (w ⬝ᵥ ρ *ᵥ w') ^ 2 / (w ⬝ᵥ ρ *ᵥ w) := by
  rw [LinearIndependent.pair_iff] at hw
  have hpos : ∀ v : J → ℝ, v ≠ 0 → 0 < v ⬝ᵥ ρ *ᵥ v := fun v hv => by
    simpa using hρ.dotProduct_mulVec_pos hv
  have h1 : w ≠ 0 := fun h0 => one_ne_zero (hw 1 0 (by simp [h0])).1
  have h2 : w' ≠ 0 := fun h0 => one_ne_zero (hw 0 1 (by simp [h0])).2
  have hq := hpos w h1
  refine ⟨hq, hpos w' h2, ?_⟩
  set q := w ⬝ᵥ ρ *ᵥ w with hq'
  set r := w ⬝ᵥ ρ *ᵥ w' with hr
  have hsymm : w' ⬝ᵥ ρ *ᵥ w = r := by
    have h1 : ρᵀ = ρ := by simpa using hρ.1.eq
    rw [hr, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h1]
  have h3 : (-(r / q)) • w + (1 : ℝ) • w' ≠ 0 := fun h0 => one_ne_zero (hw _ _ h0).2
  have h4 := hpos _ h3
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, hsymm, ← hq', ← hr] at h4
  have h5 : w' ⬝ᵥ ρ *ᵥ w' - r ^ 2 / q = -(r / q) * (-(r / q) * q) + 1 * (-(r / q) * r) +
      (-(r / q) * (1 * r) + 1 * (1 * (w' ⬝ᵥ ρ *ᵥ w'))) := by
    field_simp
    ring
  rw [h5]
  convert h4 using 1
  ring

/-- **Theorem 6.5, equation (31), correlated sessions.** Let the embeddings `h_j` be jointly
Gaussian with mean zero and `Cov(h_i, h_j) = ρ_{ij} S`, where `S` and `ρ` are positive definite, and
let `w`, `w'` be not proportional. With `q_{uv} = uᵀρv` and
`sin²θ_ρ = 1 - q_{ww'}² / (q_{ww} q_{w'w'})`,
`H(s' | s) = (d/2) log(q_{w'w'} sin²θ_ρ) + ½ log det(2πe S)`. The logarithm is taken of a positive
number. The paper also assumes `ρ_{jj} = 1`, which is not needed. -/
theorem info_loss_correlated [IsProbabilityMeasure P] (hG : HasGaussianLaw (fun ω j => h j ω) P)
    (h0 : ∀ j, ∫ ω, h j ω ∂P = 0)
    (hcov : ∀ i j a b, cov[fun ω => h i ω a, fun ω => h j ω b; P] = ρ i j * S a b)
    (hS : S.PosDef) (hρ : ρ.PosDef) {w w' : J → ℝ} (hw : LinearIndependent ℝ ![w, w']) :
    let q : (J → ℝ) → (J → ℝ) → ℝ := fun u v => u ⬝ᵥ ρ *ᵥ v
    let sinSq : ℝ := 1 - q w w' ^ 2 / (q w w * q w' w')
    0 < q w' w' * sinSq ∧
      condDiffEntropy (centroid w' h) (centroid w h) P =
        Fintype.card ι / 2 * log (q w' w' * sinSq) + 1 / 2 * log ((2 * π * exp 1) • S).det := by
  intro q sinSq
  obtain ⟨h1, h2, h3⟩ := schur_pos hρ hw
  have hc : q w' w' * sinSq = w' ⬝ᵥ ρ *ᵥ w' - (w ⬝ᵥ ρ *ᵥ w') ^ 2 / (w ⬝ᵥ ρ *ᵥ w) := by
    change w' ⬝ᵥ ρ *ᵥ w' * (1 - (w ⬝ᵥ ρ *ᵥ w') ^ 2 / (w ⬝ᵥ ρ *ᵥ w * w' ⬝ᵥ ρ *ᵥ w')) = _
    field_simp
  rw [hc]
  refine ⟨h3, ?_⟩
  set c := w' ⬝ᵥ ρ *ᵥ w' - (w ⬝ᵥ ρ *ᵥ w') ^ 2 / (w ⬝ᵥ ρ *ᵥ w)
  have h4 := (condDistrib_centroid hG h0 hcov hS.posSemidef hρ.posSemidef w w' h1).2
  have hcS : (c • S).PosDef := hS.smul h3
  have hs := (hasGaussianLaw_centroid hG w w').fst.isGaussian_map
  have h5 : condDiffEntropy (centroid w' h) (centroid w h) P =
      ∫ _, 1 / 2 * log ((2 * π * exp 1) • (c • S)).det ∂(P.map (centroid w h)) := by
    refine integral_congr_ae ?_
    filter_upwards [h4] with x hx
    rw [hx, diffEntropy_multivariateGaussian _ hcS]
  have hπ := pi_pos
  have h6 : 0 < ((2 * π * exp 1) • S).det := (hS.smul (by positivity)).det_pos
  rw [h5, integral_const, probReal_univ, one_smul, smul_comm, det_smul,
    log_mul (pow_pos h3 _).ne' h6.ne', log_pow]
  ring

omit [Fintype J] in
/-- Independent embeddings with the same distribution `N(0, S)` are jointly Gaussian with the
covariances `δ_{ij} S`. -/
lemma iid_covariance [Finite J] [DecidableEq J] (hind : iIndepFun h P)
    (hlaw : ∀ j, HasLaw (h j) (multivariateGaussian 0 S) P) (hS : S.PosSemidef) :
    HasGaussianLaw (fun ω j => h j ω) P ∧ (∀ j, ∫ ω, h j ω ∂P = 0) ∧
      ∀ i j a b, cov[fun ω => h i ω a, fun ω => h j ω b; P] =
        (1 : Matrix J J ℝ) i j * S a b := by
  have h1 : HasGaussianLaw (fun ω j => h j ω) P :=
    hind.hasGaussianLaw fun j => (hlaw j).hasGaussianLaw
  refine ⟨h1, fun j => ?_, fun i j a b => ?_⟩
  · have h2 := integral_map (hlaw j).aemeasurable (f := fun x : EuclideanSpace ℝ ι => x)
      (by fun_prop)
    rw [← h2, (hlaw j).map_eq, integral_id_multivariateGaussian]
  · by_cases hij : i = j
    · subst hij
      have h2 := covariance_map_fun (X := fun x : EuclideanSpace ℝ ι => x a)
        (Y := fun x : EuclideanSpace ℝ ι => x b) (Z := h i) (μ := P) (by fun_prop) (by fun_prop)
        (hlaw i).aemeasurable
      rw [← h2, (hlaw i).map_eq, covariance_eval_multivariateGaussian hS, one_apply_eq, one_mul]
    · rw [one_apply_ne hij, zero_mul]
      have h2 := (hind.indepFun hij).comp (φ := fun x : EuclideanSpace ℝ ι => x a)
        (ψ := fun x : EuclideanSpace ℝ ι => x b) (by fun_prop) (by fun_prop)
      have h3 : ∀ (j : J) (a : ι), MemLp (fun ω => h j ω a) 2 P := fun j a => by
        have h4 : HasGaussianLaw (fun ω => h j ω) P := h1.eval j
        exact (h4.map_fun (EuclideanSpace.proj a : EuclideanSpace ℝ ι →L[ℝ] ℝ)).memLp_two
      exact h2.covariance_eq_zero (h3 i a) (h3 j b)

end

/-- **Theorem 6.3, equation (30), information loss in weight-angle form.** Let `h_1, …, h_N` be
independent with the distribution `N(0, S)` on `ℝ^d`, with `S` positive definite, and let the weight
vectors `w`, `w'` be not proportional. Then
`H(s' | s) = (d/2) log(‖w'‖² sin²θ) + ½ log det(2πe S)`, where `θ` is the angle between `w` and
`w'`. The logarithm is taken of a positive number. -/
theorem info_loss {N d : ℕ} [IsProbabilityMeasure P] {h : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ} (hind : iIndepFun h P)
    (hlaw : ∀ j, HasLaw (h j) (multivariateGaussian 0 S) P) (hS : S.PosDef)
    {w w' : EuclideanSpace ℝ (Fin N)} (hw : LinearIndependent ℝ ![w, w']) :
    0 < ‖w'‖ ^ 2 * sin (InnerProductGeometry.angle w w') ^ 2 ∧
      condDiffEntropy (centroid w' h) (centroid w h) P =
        d / 2 * log (‖w'‖ ^ 2 * sin (InnerProductGeometry.angle w w') ^ 2) +
          1 / 2 * log ((2 * π * exp 1) • S).det := by
  obtain ⟨hG, h0, hcov⟩ := iid_covariance hind hlaw hS.posSemidef
  have hw' : LinearIndependent ℝ ![(w : Fin N → ℝ), w'] := by
    rw [LinearIndependent.pair_iff] at hw ⊢
    intro s t hst
    refine hw s t ?_
    ext i
    simpa using congrFun hst i
  have h1 := info_loss_correlated hG h0 hcov hS Matrix.PosDef.one hw'
  have hin : ∀ u v : EuclideanSpace ℝ (Fin N), (u : Fin N → ℝ) ⬝ᵥ (1 : Matrix _ _ ℝ) *ᵥ v =
      ⟪u, v⟫ := fun u v => by
    rw [one_mulVec, PiLp.inner_apply, dotProduct]
    simp [mul_comm]
  obtain ⟨h2, h3⟩ := h1
  simp only [hin, real_inner_self_eq_norm_sq, Fintype.card_fin] at h2 h3
  have hne : ∀ s t : ℝ, s • w + t • w' = 0 → s = 0 ∧ t = 0 := LinearIndependent.pair_iff.1 hw
  have hn1 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 fun h0 => one_ne_zero (hne 1 0 (by simp [h0])).1
  have hn2 : ‖w'‖ ≠ 0 := norm_ne_zero_iff.2 fun h0 => one_ne_zero (hne 0 1 (by simp [h0])).2
  have h4 : 1 - ⟪w, w'⟫ ^ 2 / (‖w‖ ^ 2 * ‖w'‖ ^ 2) =
      sin (InnerProductGeometry.angle w w') ^ 2 := by
    rw [sin_sq, InnerProductGeometry.cos_angle, div_pow, mul_pow]
  rw [h4] at h2 h3
  exact ⟨h2, h3⟩

/-! ### Remark 6.6 -/

/-- `sin²θ_ρ` for the equicorrelation matrix `ρ_{jj} = 1`, `ρ_{ij} = r` for `i ≠ j`. -/
noncomputable def equiSinSq {N : ℕ} (r : ℝ) (w w' : Fin N → ℝ) : ℝ :=
  let ρ : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => if i = j then 1 else r
  1 - (w ⬝ᵥ ρ *ᵥ w') ^ 2 / ((w ⬝ᵥ ρ *ᵥ w) * (w' ⬝ᵥ ρ *ᵥ w'))

lemma equi_form {N : ℕ} (r : ℝ) (w w' : Fin N → ℝ) :
    w ⬝ᵥ (Matrix.of fun i j : Fin N => if i = j then (1 : ℝ) else r) *ᵥ w' =
      (1 - r) * ∑ i, w i * w' i + r * ((∑ i, w i) * ∑ i, w' i) := by
  have h1 : (Matrix.of fun i j : Fin N => if i = j then (1 : ℝ) else r) =
      (1 - r) • (1 : Matrix (Fin N) (Fin N) ℝ) + r • Matrix.of fun _ _ => 1 := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [h1, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  congr 2
  simp [dotProduct, mulVec, Finset.sum_mul]

/-- **Remark 6.6.** Correlation can increase `sin²θ_ρ`: for four sessions with the weights
proportional to `(12, 1, 1, 1)` and `(6, 1, 1, 1)`, `sin²θ_ρ` is larger for the equicorrelation
`r = 1/10` than for `r = 0`. And if the sums of the weights are not zero, `sin²θ_ρ → 0` as
`r → 1`. -/
theorem correlation_not_monotone :
    equiSinSq 0 ![12, 1, 1, 1] ![6, 1, 1, 1] < equiSinSq (1 / 10) ![12, 1, 1, 1] ![6, 1, 1, 1] ∧
      ∀ (N : ℕ) (w w' : Fin N → ℝ), ∑ i, w i ≠ 0 → ∑ i, w' i ≠ 0 →
        Filter.Tendsto (fun r => equiSinSq r w w') (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  constructor
  · simp only [equiSinSq, equi_form]
    norm_num [Fin.sum_univ_succ]
  · intro N w w' h1 h2
    simp only [equiSinSq, equi_form]
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have h3 : ContinuousAt (fun r : ℝ => 1 - ((1 - r) * ∑ i, w i * w' i +
        r * ((∑ i, w i) * ∑ i, w' i)) ^ 2 / (((1 - r) * ∑ i, w i * w i +
          r * ((∑ i, w i) * ∑ i, w i)) * ((1 - r) * ∑ i, w' i * w' i +
            r * ((∑ i, w' i) * ∑ i, w' i)))) 1 := by
      refine continuousAt_const.sub (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
      simp [h1, h2]
    have h4 := h3.tendsto
    convert h4 using 2
    field_simp
    ring

end ContextShadow
