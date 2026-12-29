/-
"Softmax Beyond the Simplex", Section 7: the Jacobian of the Gibbs chart (Corollary 7.12).

The determinant on `J₀` is the determinant on `J` of `DΓ(x) + e ⟨e, ·⟩ / r`, which acts as `DΓ(x)`
on `J₀` and as the identity on `ℝ e`. That operator is the composition of the multiplier with the
logarithmic means and an operator of the form `1 + rank two`, whose determinant is `r`. The
formula is proved at every `x`, not only at simple spectrum. The dual statement uses that the
gradient of the restriction of `η_J` to the open state space is the inverse chart `Λ_J`.
-/
import GibbsChart.Differential
import GibbsChart.Dimension
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace GibbsChart

open scoped InnerProductSpace Topology
open Finset Module

/-- The determinant of `1 + ⟨v₁, ·⟩ u₁ + ⟨v₂, ·⟩ u₂`. -/
lemma det_one_add_rank_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u v : Fin 2 → E) {A : E →ₗ[ℝ] E}
    (hA : ∀ h, A h = h + ∑ k, ⟪v k, h⟫_ℝ • u k) :
    LinearMap.det A = (1 + ⟪v 0, u 0⟫_ℝ) * (1 + ⟪v 1, u 1⟫_ℝ) - ⟪v 0, u 1⟫_ℝ * ⟪v 1, u 0⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ E
  let U : Matrix (Fin (finrank ℝ E)) (Fin 2) ℝ := .of fun i k => ⟪b i, u k⟫_ℝ
  let W : Matrix (Fin 2) (Fin (finrank ℝ E)) ℝ := .of fun k j => ⟪v k, b j⟫_ℝ
  have h1 : LinearMap.toMatrix b.toBasis b.toBasis A = 1 + U * W := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hA, map_add, Finsupp.add_apply,
      Matrix.add_apply, Matrix.mul_apply]
    congr 1
    · have h2 := congrArg (fun f => f i) (b.toBasis.repr_self j)
      simp only [OrthonormalBasis.coe_toBasis] at h2
      rw [h2, Finsupp.single_apply, Matrix.one_apply]
      simp only [eq_comm]
    · rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, inner_sum]
      exact sum_congr rfl fun k _ => by rw [inner_smul_right, mul_comm]; rfl
  have h3 : W * U = .of fun k l => ⟪v k, u l⟫_ℝ := by
    ext k l
    rw [Matrix.mul_apply]
    exact b.sum_inner_mul_inner (v k) (u l)
  rw [← LinearMap.det_toMatrix b.toBasis, h1, Matrix.det_one_add_mul_comm, h3, Matrix.det_fin_two]
  simp

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] [TraceForm J] [Nontrivial J] {ι : Type*} [Fintype ι]

lemma tr_fderiv_gibbs (x h : J) : tr (fderiv ℝ gibbs x h) = 0 := by
  have h1 : HasFDerivAt (fun y : J => tr (gibbs y))
      ((LinearMap.toContinuousLinearMap (trL J)).comp (fderiv ℝ gibbs x)) x :=
    (LinearMap.toContinuousLinearMap (trL J)).hasFDerivAt.comp x (hasFDerivAt_gibbs x)
  have h2 : (fun y : J => tr (gibbs y)) = fun _ => 1 := funext tr_gibbs
  rw [h2] at h1
  exact DFunLike.congr_fun (h1.unique (hasFDerivAt_const (1 : ℝ) x)) h

/-- The differential `DΓ_J(x)` as an operator on `J₀`, the direction space of the state space. -/
noncomputable def gibbsDeriv0 (x : J) : J0 J →ₗ[ℝ] J0 J :=
  (fderiv ℝ gibbs x).toLinearMap.restrict fun h _ => mem_J0.2 (tr_fderiv_gibbs x h)

@[simp] lemma coe_gibbsDeriv0 (x : J) (h : J0 J) :
    (gibbsDeriv0 x h : J) = fderiv ℝ gibbs x (h : J) := rfl

/-- The determinant of `DΓ(x)` on `J₀` as a determinant on `J`. -/
lemma det_gibbsDeriv0_eq (x : J) {B : J →ₗ[ℝ] J}
    (hB : ∀ h, B h = fderiv ℝ gibbs x h + (tr h / rank J) • e) :
    LinearMap.det (gibbsDeriv0 x) = LinearMap.det B := by
  have hr : (rank J : ℝ) ≠ 0 := by exact_mod_cast rank_pos.ne'
  have htr : ∀ h, tr (B h) = tr h := fun h => by
    rw [hB, tr_add, tr_fderiv_gibbs, tr_smul, tr_e, zero_add, div_mul_cancel₀ _ hr]
  have hinv : J0 J ≤ (J0 J).comap B := fun h hh => mem_J0.2 ((htr h).trans (mem_J0.1 hh))
  rw [LinearMap.det_eq_det_mul_det (J0 J) B hinv]
  have h1 : (J0 J).mapQ (J0 J) B hinv = LinearMap.id := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun h => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.id_apply]
    rw [Submodule.Quotient.eq, mem_J0, tr_sub, htr, sub_self]
  rw [h1, LinearMap.det_id, mul_one]
  congr 1
  refine LinearMap.ext fun h => Subtype.ext ?_
  rw [LinearMap.coe_restrict_apply, hB, mem_J0.1 h.2, zero_div, zero_smul, add_zero]; rfl

variable [LinearOrder ι]

/-- Corollary 7.12, the Jacobian of the Gibbs chart: for `x = ∑ λ_i c_i`,
`det (DΓ(x)|_{J₀}) = r (∏ w_i) ∏_{i<j} Lm(w_i, w_j)^{d_ij}`. The formula holds at every `x`. -/
theorem gibbs_jacobian (F : Frame J ι) (a : ι → ℝ) :
    LinearMap.det (gibbsDeriv0 (F.diag a)) =
      rank J * (∏ i, weights a i) *
        ∏ p : Pair ι, Lm (weights a p.1.1) (weights a p.1.2) ^ finrank ℝ (F.blk p.1.1 p.1.2) := by
  have hne := F.nonempty
  have hr : (rank J : ℝ) ≠ 0 := by exact_mod_cast rank_pos.ne'
  have hw := weights_pos a
  set p := F.diag (weights a) with hp
  set q := F.diag fun i => (weights a i)⁻¹ with hq
  let u : Fin 2 → J := ![e, q]
  let v : Fin 2 → J := ![-p, (rank J : ℝ)⁻¹ • e]
  let K : J →ₗ[ℝ] J := LinearMap.id + ∑ k, (innerₛₗ ℝ (v k)).smulRight (u k)
  have hK : ∀ h, K h = h + ∑ k, ⟪v k, h⟫_ℝ • u k := fun h => by
    simp only [K, LinearMap.add_apply, LinearMap.id_apply, LinearMap.sum_apply,
      LinearMap.smulRight_apply, innerₛₗ_apply_apply]
  have hme : F.mult (lmw a) e = p := by
    rw [← F.diag_one, F.diag_def, map_sum, hp, F.diag_def]
    exact sum_congr rfl fun i _ => by rw [map_smul, F.mult_c, lmw_self]; simp
  have hmq : F.mult (lmw a) q = e := by
    rw [← F.diag_one, hq, F.diag_def, map_sum, F.diag_def]
    exact sum_congr rfl fun i _ => by
      rw [map_smul, F.mult_c, lmw_self, smul_smul, inv_mul_cancel₀ (hw i).ne']; rfl
  have hB : ∀ h, (F.mult (lmw a) ∘ₗ K) h = fderiv ℝ gibbs (F.diag a) h + (tr h / rank J) • e := by
    intro h
    rw [LinearMap.comp_apply, hK, map_add, map_sum, Fin.sum_univ_two, map_smul, map_smul,
      fderiv_gibbs_mult, gibbs_eq_weights]
    simp only [u, v, Matrix.cons_val_zero, Matrix.cons_val_one, hme, hmq, inner_neg_left,
      inner_smul_left, conj_trivial]
    rw [real_inner_comm h e, show ⟪h, (e : J)⟫_ℝ = tr h from rfl, ← hp, div_eq_inv_mul]
    module
  have hpe : ⟪p, (e : J)⟫_ℝ = 1 := by
    change tr p = 1; rw [hp, F.tr_diag, sum_weights]
  have hee : ⟪(e : J), e⟫_ℝ = rank J := tr_e
  have hpq : ⟪p, q⟫_ℝ = rank J := by
    rw [hp, hq, F.inner_diag, sum_congr rfl fun i _ => mul_inv_cancel₀ (hw i).ne', sum_const,
      card_univ, card_eq_rank F, nsmul_eq_mul, mul_one]
  have hdK : LinearMap.det K = rank J := by
    rw [det_one_add_rank_two u v hK]
    simp only [u, v, Matrix.cons_val_zero, Matrix.cons_val_one, inner_neg_left, inner_smul_left,
      conj_trivial, hpe, hee, hpq]
    field_simp; ring
  rw [det_gibbsDeriv0_eq _ hB, LinearMap.det_comp, hdK, F.det_mult]
  simp only [lmw_self]
  change _ * (∏ p : Pair ι, Lm (weights a p.1.1) (weights a p.1.2) ^ _) * _ = _
  ring

lemma det_gibbsDeriv0_pos (x : J) : 0 < LinearMap.det (gibbsDeriv0 x) := by
  obtain ⟨F, a, rfl⟩ := exists_frame_rank x
  have := F.nonempty
  rw [gibbs_jacobian]
  have h1 : (0 : ℝ) < rank J := by exact_mod_cast rank_pos
  exact mul_pos (mul_pos h1 (prod_pos fun i _ => weights_pos a i))
    (prod_pos fun p _ => pow_pos (lmw_pos a _ _) _)

omit [Nontrivial J] [LinearOrder ι] in
/-- The Jordan determinant `N(x)`, the product of the eigenvalues with multiplicity. -/
noncomputable def jdet (x : J) : ℝ := (spec x).prod

omit [Nontrivial J] [LinearOrder ι] in
lemma jdet_diag (F : Frame J ι) (a : ι → ℝ) : jdet (F.diag a) = ∏ i, a i := by
  rw [jdet, spec_diag]; rfl

/-- Corollary 7.12 for a carrier whose blocks have the common dimension `d`, for instance a simple
one: `det (DΓ(x)|_{J₀}) = r N(Γ(x)) ∏_{i<j} Lm(w_i, w_j)^d`. -/
theorem gibbs_jacobian_simple (h : FrameTransitive J) (F : Frame J ι) (a : ι → ℝ) {k l : ι}
    (hkl : k ≠ l) :
    LinearMap.det (gibbsDeriv0 (F.diag a)) =
      rank J * jdet (gibbs (F.diag a)) *
        ∏ p : Pair ι, Lm (weights a p.1.1) (weights a p.1.2) ^ finrank ℝ (F.blk k l) := by
  rw [gibbs_jacobian, gibbs_eq_weights, jdet_diag]
  congr 1
  refine prod_congr rfl fun p _ => ?_
  rw [F.finrank_blk_eq (fun s => ?_) p.ne hkl]
  obtain ⟨g, hg⟩ := h.exists_map F (F.reindex s)
  exact ⟨g, fun i => by rw [← F.map_c, hg]; rfl⟩

/-- Corollary 7.12, equation (17):
`det ∇²Ψ(x)|_{J₀} = r Z^{-n} e^{tr x} ∏_{i<j} ((e^{λ_i} - e^{λ_j}) / (λ_i - λ_j))^{d_ij}`, where the
quotient is read as `e^{λ_i}` if `λ_i = λ_j`. -/
theorem gibbs_jacobian_alt (F : Frame J ι) (a : ι → ℝ) :
    LinearMap.det (gibbsDeriv0 (F.diag a)) =
      rank J * ((∑ i, Real.exp (a i)) ^ finrank ℝ J)⁻¹ * Real.exp (tr (F.diag a)) *
        ∏ p : Pair ι, ddExp (a p.1.1) (a p.1.2) ^ finrank ℝ (F.blk p.1.1 p.1.2) := by
  have := F.nonempty
  rw [gibbs_jacobian]
  set Z := ∑ i, Real.exp (a i) with hZ
  have h1 : ∏ i, weights a i = (Z ^ Fintype.card ι)⁻¹ * Real.exp (tr (F.diag a)) := by
    simp only [weights, div_eq_inv_mul, prod_mul_distrib, prod_const, card_univ, inv_pow]
    rw [F.tr_diag, Real.exp_sum]
  have h2 : ∏ p : Pair ι, Lm (weights a p.1.1) (weights a p.1.2) ^
      finrank ℝ (F.blk p.1.1 p.1.2) =
        (Z ^ ∑ p : Pair ι, finrank ℝ (F.blk p.1.1 p.1.2))⁻¹ *
          ∏ p : Pair ι, ddExp (a p.1.1) (a p.1.2) ^ finrank ℝ (F.blk p.1.1 p.1.2) := by
    simp only [Lm_weights, mul_pow, prod_mul_distrib, inv_pow]
    rw [prod_inv_distrib, prod_pow_eq_pow_sum]
  rw [h1, h2, F.finrank_eq, pow_add, mul_inv]
  ring

/-! ### Determinants relative to the trace inner product, and the dual statement -/

omit [LinearOrder ι]

/-- The determinant of `DΓ(x)|_{J₀}` is the determinant of the Hessian form of `Ψ_J` at `x` on `J₀`
in any orthonormal basis of `J₀` for the trace inner product. -/
theorem det_hessian_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis κ ℝ (J0 J)) (x : J) :
    Matrix.det (.of fun i j => fderiv ℝ (fderiv ℝ (logPart J)) x (b j : J) (b i : J)) =
      LinearMap.det (gibbsDeriv0 x) := by
  rw [← LinearMap.det_toMatrix b.toBasis]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, Matrix.of_apply,
    ← gibbsForm_eq_hessian]
  rfl

/-- The restriction of `η_J` to the affine space `p + J₀`. -/
noncomputable def etaOn (p : J) (v : J0 J) : ℝ := eta (p + v)

lemma eta_eq_dual {q : J} (hq : q ∈ stateO J) :
    eta q = ⟪gibbsInv q, q⟫_ℝ - logPart J (gibbsInv q) := by
  have h := (inner_sub_eta_le (gibbsInv q) (stateO_subset hq)).2.2 (gibbs_gibbsInv hq).symm
  linarith

omit [FiniteDimensional ℝ J] [TraceForm J] [Nontrivial J] in
lemma eventually_mem_stateO {p : J} (hp : p ∈ stateO J) :
    ∀ᶠ v : J0 J in 𝓝 0, p + (v : J) ∈ stateO J := by
  have h1 : ContinuousAt (fun v : J0 J => p + (v : J)) 0 := by fun_prop
  have h2 : ∀ᶠ v : J0 J in 𝓝 0, p + (v : J) ∈ ocone J :=
    h1.eventually (isOpen_ocone.mem_nhds (by simpa using hp.1))
  filter_upwards [h2] with v hv
  exact ⟨hv, by rw [tr_add, hp.2, mem_J0.1 v.2, add_zero]⟩

/-- The gradient of `η_J` along the open state space is the inverse chart `Λ_J`. -/
theorem hasFDerivAt_etaOn {p : J} (hp : p ∈ stateO J) :
    HasFDerivAt (etaOn p) ((innerSL ℝ (gibbsInv p)).comp (J0 J).subtypeL) 0 := by
  set x := gibbsInv p with hx
  have hx' : gibbs x = p := gibbs_gibbsInv hp
  have h1 : HasFDerivAt (fun v : J0 J => p + (v : J)) (J0 J).subtypeL 0 :=
    (J0 J).subtypeL.hasFDerivAt.const_add p
  have h2 : HasFDerivAt gibbsInv (fderiv ℝ (gibbsInv (J := J)) p) (p + ((0 : J0 J) : J)) := by
    rw [Submodule.coe_zero, add_zero]
    exact (analyticAt_gibbsInv hp.1).differentiableAt.hasFDerivAt
  have h3 := h2.comp (0 : J0 J) h1
  have h4 : HasFDerivAt (logPart J) (innerSL ℝ p) (gibbsInv (p + ((0 : J0 J) : J))) := by
    rw [Submodule.coe_zero, add_zero, ← hx]
    have := hasFDerivAt_logPart x
    rwa [hx'] at this
  have h5 := h4.comp (0 : J0 J) h3
  have h6 := (h3.inner ℝ h1).sub h5
  refine (h6.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [eventually_mem_stateO hp] with v hv
    exact eta_eq_dual hv
  · ext v
    have h7 : gibbsInv (p + ((0 : J0 J) : J)) = x := by rw [Submodule.coe_zero, add_zero]
    change ⟪gibbsInv (p + ((0 : J0 J) : J)), (v : J)⟫_ℝ +
      ⟪fderiv ℝ gibbsInv p (v : J), p + ((0 : J0 J) : J)⟫_ℝ -
      ⟪p, fderiv ℝ gibbsInv p (v : J)⟫_ℝ = ⟪x, (v : J)⟫_ℝ
    rw [h7, Submodule.coe_zero, add_zero, real_inner_comm p]; ring

/-- The Hessian of the restriction of `η_J` to the open state space, on the tangent space `J₀`. -/
theorem hessian_etaOn {p : J} (hp : p ∈ stateO J) (v w : J0 J) :
    fderiv ℝ (fderiv ℝ (etaOn p)) 0 w v = ⟪fderiv ℝ gibbsInv p (w : J), (v : J)⟫_ℝ := by
  have h1 : fderiv ℝ (etaOn p) =ᶠ[𝓝 0] fun u : J0 J =>
      (innerSL ℝ (gibbsInv (p + (u : J)))).comp (J0 J).subtypeL := by
    filter_upwards [eventually_mem_stateO hp] with u hu
    have h2 := hasFDerivAt_etaOn hu
    have h3 : HasFDerivAt (fun u' : J0 J => u' - u) (ContinuousLinearMap.id ℝ (J0 J)) u :=
      (hasFDerivAt_id u).sub_const u
    have h4 : HasFDerivAt (etaOn (p + (u : J)))
        ((innerSL ℝ (gibbsInv (p + (u : J)))).comp (J0 J).subtypeL) (u - u) := by
      rwa [sub_self]
    have h5 := HasFDerivAt.comp (g := etaOn (p + (u : J))) (f := fun u' : J0 J => u' - u) u h4 h3
    rw [ContinuousLinearMap.comp_id] at h5
    refine (h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u' => ?_)).fderiv
    change eta (p + (u' : J)) = eta (p + (u : J) + ((u' - u : J0 J) : J))
    rw [Submodule.coe_sub]; congr 1; abel
  rw [h1.fderiv_eq]
  have h6 : HasFDerivAt (fun u : J0 J => gibbsInv (p + (u : J)))
      ((fderiv ℝ (gibbsInv (J := J)) p).comp (J0 J).subtypeL) 0 := by
    have h2 : HasFDerivAt gibbsInv (fderiv ℝ (gibbsInv (J := J)) p) (p + ((0 : J0 J) : J)) := by
      rw [Submodule.coe_zero, add_zero]
      exact (analyticAt_gibbsInv hp.1).differentiableAt.hasFDerivAt
    exact h2.comp (0 : J0 J) ((J0 J).subtypeL.hasFDerivAt.const_add p)
  let T : J →L[ℝ] (J0 J →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ (J0 J) J ℝ).flip (J0 J).subtypeL).comp
      (innerSL ℝ : J →L[ℝ] J →L[ℝ] ℝ)
  have h7 : HasFDerivAt (fun u : J0 J =>
      (innerSL ℝ (gibbsInv (p + (u : J)))).comp (J0 J).subtypeL)
      (T.comp ((fderiv ℝ (gibbsInv (J := J)) p).comp (J0 J).subtypeL)) 0 :=
    T.hasFDerivAt.comp (0 : J0 J) h6
  rw [h7.fderiv]; rfl

/-- The differential of the inverse chart on `J₀`. -/
noncomputable def gibbsInvDeriv0 {p : J} (hp : p ∈ stateO J) : J0 J →ₗ[ℝ] J0 J :=
  (fderiv ℝ gibbsInv p).toLinearMap.restrict fun h _ => mem_J0.2 <| by
    have h1 : HasFDerivAt (fun y : J => tr (gibbsInv y))
        ((LinearMap.toContinuousLinearMap (trL J)).comp (fderiv ℝ gibbsInv p)) p :=
      (LinearMap.toContinuousLinearMap (trL J)).hasFDerivAt.comp p
        (analyticAt_gibbsInv hp.1).differentiableAt.hasFDerivAt
    have h2 : (fun y : J => tr (gibbsInv y)) = fun _ => 0 := funext tr_gibbsInv
    rw [h2] at h1
    exact DFunLike.congr_fun (h1.unique (hasFDerivAt_const (0 : ℝ) p)) h

lemma gibbsDeriv0_comp_inv {p : J} (hp : p ∈ stateO J) :
    gibbsDeriv0 (gibbsInv p) ∘ₗ gibbsInvDeriv0 hp = LinearMap.id := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  change fderiv ℝ gibbs (gibbsInv p) (fderiv ℝ gibbsInv p (v : J)) = (v : J)
  have h1 : HasFDerivAt (fun u : J0 J => p + (u : J)) (J0 J).subtypeL 0 :=
    (J0 J).subtypeL.hasFDerivAt.const_add p
  have h2 : HasFDerivAt gibbsInv (fderiv ℝ (gibbsInv (J := J)) p) (p + ((0 : J0 J) : J)) := by
    rw [Submodule.coe_zero, add_zero]
    exact (analyticAt_gibbsInv hp.1).differentiableAt.hasFDerivAt
  have h3 := h2.comp (0 : J0 J) h1
  have h4 : HasFDerivAt gibbs (fderiv ℝ (gibbs (J := J)) (gibbsInv p))
      (gibbsInv (p + ((0 : J0 J) : J))) := by
    rw [Submodule.coe_zero, add_zero]; exact hasFDerivAt_gibbs _
  have h5 : HasFDerivAt (fun u : J0 J => p + (u : J)) _ 0 :=
    (h4.comp (0 : J0 J) h3).congr_of_eventuallyEq (by
      filter_upwards [eventually_mem_stateO hp] with u hu
      exact (gibbs_gibbsInv hu).symm)
  exact DFunLike.congr_fun (h5.unique h1) v

/-- Corollary 7.12, dual form: the determinant of the Hessian of `η_J` restricted to the open state
space, on the tangent space `J₀` at `p = Γ_J(x)` and relative to the trace inner product, is the
inverse of the determinant of `DΓ_J(x)|_{J₀}`; for `p = ∑ μ_i c_i` it is
`(r ∏ μ_i ∏_{i<j} Lm(μ_i, μ_j)^{d_ij})⁻¹`. -/
theorem gibbs_jacobian_dual [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis κ ℝ (J0 J)) (F : Frame J ι) {μ : ι → ℝ} (hp : F.diag μ ∈ stateO J) :
    Matrix.det (.of fun i j => fderiv ℝ (fderiv ℝ (etaOn (F.diag μ))) 0 (b j) (b i)) =
        (LinearMap.det (gibbsDeriv0 (gibbsInv (F.diag μ))))⁻¹ ∧
      LinearMap.det (gibbsDeriv0 (gibbsInv (F.diag μ))) =
        rank J * (∏ i, μ i) *
          ∏ p : Pair ι, Lm (μ p.1.1) (μ p.1.2) ^ finrank ℝ (F.blk p.1.1 p.1.2) := by
  have hne := F.nonempty
  constructor
  · have h1 : LinearMap.det (gibbsInvDeriv0 hp) =
        (LinearMap.det (gibbsDeriv0 (gibbsInv (F.diag μ))))⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      rw [← LinearMap.det_comp, gibbsDeriv0_comp_inv, LinearMap.det_id]
    rw [← h1, ← LinearMap.det_toMatrix b.toBasis]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, Matrix.of_apply,
      hessian_etaOn hp, real_inner_comm]
    rfl
  · obtain ⟨h0, h1⟩ := F.diag_mem_stateO.1 hp
    set t := (1 / rank J : ℝ) * tr (jlog (F.diag μ)) with ht
    have h2 : gibbsInv (F.diag μ) = F.diag fun i => Real.log (μ i) - t := by
      rw [gibbsInv, ← ht, jlog_diag, ← F.diag_const, ← F.diag_sub]; rfl
    have h3 : (weights fun i => Real.log (μ i) - t) = μ := by
      refine F.diag_injective ?_
      rw [← gibbs_eq_weights, ← h2, gibbs_gibbsInv hp]
    rw [h2, gibbs_jacobian, h3]

end GibbsChart
