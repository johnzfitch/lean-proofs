/-
Sections 6.1, 6.5, 6.9 and 6.10 of "Exactly Three Channels Generate F₄-Equivariant Pair Transport":
the parts of the forward map (the context gauge of a receiver, the jet edge, the off-structure
action and the default score) with their equivariance under `F₄`. They are put together in
`Block.lean`.
-/
import AlbertEdgeTransport.JetEdge
import AlbertEdgeTransport.RoleLeading
import AlbertEdgeTransport.Selection
import AlbertEdgeTransport.Defect

namespace AlbertEdgeTransport

open AlbertPairChannels
open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X tr
open Finset AlbertPairChannels.J TensorProduct
open Asymptotics Filter Topology
open NormedSpace (exp)
open LinearMap (adjoint)
open scoped RealInnerProductSpace

/-! ### Equivariance of the edge factors -/

/-- The action of `F₄` on `V` by bounded operators. -/
noncomputable def onVC (g : F4) : V →L[ℝ] V := toV (rhoV g)

@[simp] lemma onVC_apply (g : F4) (x : V) : onVC g x = F4.onV g x := rfl

lemma AO_map (g : F4) (i : Fin 5) (u v z : V) :
    AO i (F4.onV g u ⊗ₜ F4.onV g v) (F4.onV g z) = F4.onV g (AO i (u ⊗ₜ v) z) := by
  rw [AO_apply, AO_apply, ← rhoVV_tmul]
  have h1 := LinearMap.congr_fun ((projR i).isIntertwining' g) (u ⊗ₜ v)
  have h2 := LinearMap.congr_fun ((AR i).isIntertwining' g) (projR i (u ⊗ₜ v) ⊗ₜ z)
  change projR i (rhoVV g (u ⊗ₜ v)) = rhoR i g (projR i (u ⊗ₜ v)) at h1
  rw [h1]
  exact h2

lemma lg_map (g : F4) (q : J) : lg (g q) = F4.onV g (lg q) := by
  rw [lg, lg, ← F4.pi0_map]
  exact congrArg pi0 (fc_map _ g q)

lemma Oo_apply (γ₂₇₃ γ₃₂₄ : ℝ) (q k : J) (z : V) : Oo γ₂₇₃ γ₃₂₄ q k z =
    exp (γ₃₂₄ • toV (S324 q k)) (exp (γ₂₇₃ • toV (K273 q k)) z) := rfl

/-- `𝒪̂(g q, g k) = g 𝒪̂(q, k) g⁻¹`. -/
theorem Ohat_map (γ₂₇₃ γ₃₂₄ : ℝ) (g : F4) (q k y : J) :
    Ohat γ₂₇₃ γ₃₂₄ (g q) (g k) (g y) = g (Ohat γ₂₇₃ γ₃₂₄ q k y) := by
  have h : ∀ (i : Fin 5) (γ : ℝ) (z : V), exp (γ • toV (AO i (lg (g q) ⊗ₜ lg (g k)))) (F4.onV g z) =
      F4.onV g (exp (γ • toV (AO i (lg q ⊗ₜ lg k))) z) := fun i γ z => by
    refine (exp_intertwine (onVC g) (fun x => ?_) z).symm
    simp only [_root_.smul_apply, map_smul, onVC_apply, toV_apply, lg_map, AO_map]
  rw [Ohat, Ohat, hat_apply, hat_apply, F4.tr_map, F4.pi0_map, F4.map_add, F4.map_smul, F4.map_one]
  congr 1
  rw [← F4.coe_onV]
  refine congrArg Subtype.val ?_
  rw [Oo_apply, Oo_apply, K273, S324, h, h]; rfl

/-- `Γ^jet_c(g u ⊗ g v) = g Γ^jet_c(u ⊗ v) g⁻¹`. -/
theorem GamJet_map (c1 c26 c52 : ℝ) (g : F4) (u v : V) (y : J) :
    GamJet c1 c26 c52 (F4.onV g u ⊗ₜ F4.onV g v) (g y) = g (GamJet c1 c26 c52 (u ⊗ₜ v) y) := by
  have h1 : jetHom (c1, c26, c52) (F4.onV g u ⊗ₜ F4.onV g v) =
      rhoS g (jetHom (c1, c26, c52) (u ⊗ₜ v)) := by
    rw [← rhoVV_tmul]
    exact LinearMap.congr_fun ((jetHom (c1, c26, c52)).isIntertwining' g) (u ⊗ₜ v)
  have h2 : ∀ x : J, F4.toCLM g (expo c1 c26 c52 (u ⊗ₜ v) x) =
      expo c1 c26 c52 (F4.onV g u ⊗ₜ F4.onV g v) (F4.toCLM g x) := fun x => by
    rw [expo, expo, h1, toC_apply, toC_apply, rhoS_apply, F4.toCLM_apply, F4.toCLM_apply,
      F4.inv_apply]
  rw [GamJet_eq, GamJet_eq]
  exact (exp_intertwine (F4.toCLM g) h2 y).symm

/-! ### The context gauge -/

section context

/-- The dilation `δ = ⅓ (log N(q) + log N(K))`. -/
noncomputable def ctxDil (q K : J) : ℝ := 1 / 3 * (Real.log (nrm q) + Real.log (nrm K))

/-- The trace-free part `S̃ = e^{-δ} S` of `S = P(q^{1/2}) K`. -/
noncomputable def ctxS (q K : J) : J := Real.exp (-ctxDil q K) • P (sqrtJ q) K

/-- The power `x^r = exp_J(r log_J x)` of a positive element. -/
noncomputable def powJ (x : J) (r : ℝ) : J := expJ (r • logJ x)

/-- The context gauge `G = e^{g_δ δ} P(S̃^{g_s/2}) exp(g_u Log 𝒰(q, K))` of Section 6.1. The
logarithm is that of the chart `B`. -/
noncomputable def ctxG (B : Set (J →L[ℝ] J)) (gδ gs gu : ℝ) (q K : J) : J →L[ℝ] J :=
  Real.exp (gδ * ctxDil q K) • (toC (P (powJ (ctxS q K) (gs / 2))) * exp (gu • logF B (Uc q K)))

lemma powJ_mem (x : J) (r : ℝ) : powJ x r ∈ Om := expJ_mem _

lemma powJ_map (g : F4) (x : J) (r : ℝ) : powJ (g x) r = g (powJ x r) := by
  rw [powJ, powJ, ← expJ_map, F4.map_smul]
  congr 2
  exact fc_map _ g x

/-- On `Ω` the power is the usual one: `x^1 = x`, `x^r ∘ x^s = x^{r+s}`, and `x^{1/2}` is the square
root. -/
theorem powJ_props {x : J} (hx : x ∈ Om) :
    powJ x 1 = x ∧ powJ x (1 / 2) = sqrtJ x ∧ powJ x (-1) = invJ x ∧ powJ x 0 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [powJ, one_smul, expJ_logJ hx]
  · rw [powJ, ← sqrtJ_expJ, expJ_logJ hx]
  · rw [powJ, neg_one_smul, ← invJ_expJ, expJ_logJ hx]
  · rw [powJ, zero_smul, expJ_zero]

/-- The context gauge as an invertible operator. -/
noncomputable def ctxE (B : Set (J →L[ℝ] J)) (gδ gs gu : ℝ) (q K : J) : J ≃ₗ[ℝ] J :=
  have h1 : exp (gu • logF B (Uc q K)) * exp (-(gu • logF B (Uc q K))) = 1 := (expU _).3
  have h2 : exp (-(gu • logF B (Uc q K))) * exp (gu • logF B (Uc q K)) = 1 := (expU _).4
  have e0 : (0 : ℝ) < Real.exp (gδ * ctxDil q K) := Real.exp_pos _
  have h3 : toC (P (powJ (ctxS q K) (gs / 2))) * toC (P (powJ (ctxS q K) (-(gs / 2)))) = 1 := by
    rw [powJ, powJ, P_expJ, P_expJ, neg_smul, map_neg, map_neg, smul_neg]
    exact (expU _).3
  have h4 : toC (P (powJ (ctxS q K) (-(gs / 2)))) * toC (P (powJ (ctxS q K) (gs / 2))) = 1 := by
    rw [powJ, powJ, P_expJ, P_expJ, neg_smul, map_neg, map_neg, smul_neg]
    exact (expU _).4
  LinearEquiv.ofLinearMap (ctxG B gδ gs gu q K).toLinearMap
    ((Real.exp (gδ * ctxDil q K))⁻¹ • (exp (-(gu • logF B (Uc q K))) *
      toC (P (powJ (ctxS q K) (-(gs / 2)))))).toLinearMap
    (LinearMap.ext fun x => by
      refine DFunLike.congr_fun (f := ctxG B gδ gs gu q K * _) (g := 1) ?_ x
      rw [ctxG, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ e0.ne', one_smul,
        mul_assoc, ← mul_assoc (exp (gu • _)), h1, one_mul, h3])
    (LinearMap.ext fun x => by
      refine DFunLike.congr_fun (f := _ * ctxG B gδ gs gu q K) (g := 1) ?_ x
      rw [ctxG, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ e0.ne', one_smul,
        mul_assoc, ← mul_assoc (toC _) (toC _), h4, one_mul, h2])

@[simp] lemma ctxE_apply (B : Set (J →L[ℝ] J)) (gδ gs gu : ℝ) (q K x : J) :
    ctxE B gδ gs gu q K x = ctxG B gδ gs gu q K x := rfl

lemma ctxG_apply (B : Set (J →L[ℝ] J)) (gδ gs gu : ℝ) (q K x : J) : ctxG B gδ gs gu q K x =
    Real.exp (gδ * ctxDil q K) •
      P (powJ (ctxS q K) (gs / 2)) (NormedSpace.exp (gu • logF B (Uc q K)) x) := rfl

variable {B : Set (J →L[ℝ] J)} (hB : IsLogChart B)

include hB

/-- The context gauge lies in `Str₊(J)`. -/
theorem ctxE_mem (gδ gs gu : ℝ) (q K : J) : ctxE B gδ gs gu q K ∈ StrP := by
  have h1 := (inStrP_dil (gδ * ctxDil q K)).mul ((inStrP_P (powJ_mem (ctxS q K) (gs / 2))).mul
    (inStrP_exp (derC.smul_mem gu (logF_mem hB (Uc q K)))))
  obtain ⟨g, hg, h2⟩ := h1
  have h3 : g = ctxE B gδ gs gu q K := LinearEquiv.ext fun x => by
    have h4 := DFunLike.congr_fun h2 x
    rw [exp_smul_one, smul_mul_assoc, one_mul] at h4
    exact h4
  rw [← h3]; exact hg

/-- `G(g q, g K) = g G(q, K) g⁻¹`. -/
theorem ctxG_map (gδ gs gu : ℝ) (g : F4) (q K y : J) :
    ctxG B gδ gs gu (g q) (g K) (g y) = g (ctxG B gδ gs gu q K y) := by
  have h1 : ctxDil (g q) (g K) = ctxDil q K := by rw [ctxDil, ctxDil, F4.nrm_map, F4.nrm_map]
  have h2 : ctxS (g q) (g K) = g (ctxS q K) := by
    rw [ctxS, ctxS, h1, sqrtJ_map, F4.P_map, F4.map_smul]
  have h3 : exp (gu • logF B (Uc (g q) (g K))) (g y) = g (exp (gu • logF B (Uc q K)) y) := by
    refine (exp_intertwine (F4.toCLM g) (fun x => ?_) y).symm
    rw [(Dlog_map hB g q K).2]
    change g (gu • logF B (Uc q K) x) = gu • g (logF B (Uc q K) (g⁻¹ (g x)))
    rw [F4.inv_apply, F4.map_smul]
  rw [ctxG_apply, ctxG_apply, h1, h2, h3, powJ_map, F4.P_map, F4.map_smul]

lemma ctxE_symm_map (gδ gs gu : ℝ) (g : F4) (q K y : J) :
    (ctxE B gδ gs gu (g q) (g K)).symm (g y) = g ((ctxE B gδ gs gu q K).symm y) := by
  rw [LinearEquiv.symm_apply_eq, ctxE_apply, ctxG_map hB, ← ctxE_apply,
    LinearEquiv.apply_symm_apply]

omit hB in
/-- With the gates zero the context gauge is the identity. -/
lemma ctxE_zero (q K : J) : ctxE B 0 0 0 q K = LinearEquiv.refl ℝ J := by
  refine LinearEquiv.ext fun x => ?_
  rw [ctxE_apply, ctxG, zero_mul, Real.exp_zero, one_smul, zero_smul, NormedSpace.exp_zero, mul_one,
    zero_div, powJ, zero_smul, expJ_zero, P_one]
  rfl

end context

/-! ### The default score -/

/-- The relative eigenvalues `λ₁ ≥ λ₂ ≥ λ₃` of a pair, in decreasing order. -/
noncomputable def relEig (q κ : J) : List ℝ := (relSpec q κ).sort (· ≥ ·)

/-- The score of Section 6.5:
`a₁ ⟨u, v⟩/τ + a₂ d_N(u, u, v) + a₃₁ log(λ₁/λ₂) + a₃₂ log(λ₂/λ₃) + a₄ ‖I - 𝒰(q, κ)‖²_F`. -/
noncomputable def score (a1 a2 a31 a32 a4 τ : ℝ) (u v : V) (q κ : J) : ℝ :=
  a1 * (⟪u, v⟫ / τ) + a2 * dN (u : J) u v +
    a31 * Real.log ((relEig q κ).getD 0 0 / (relEig q κ).getD 1 0) +
    a32 * Real.log ((relEig q κ).getD 1 0 / (relEig q κ).getD 2 0) +
    a4 * frobSq (LinearMap.id - (Uc q κ).1.toLinearMap)

lemma specJ_map (g : F4) (x : J) : specJ (g x) = specJ x := by
  rw [specJ, specJ, F4.tr_map, F4.sig_map, F4.nrm_map]

lemma relSpec_map (g : F4) (q κ : J) : relSpec (g q) (g κ) = relSpec q κ := by
  rw [relSpec, relSpec, sqrtJ_map, invJ_map, F4.P_map, specJ_map]

lemma frobSq_conj (g : F4) (A : Module.End ℝ J) :
    frobSq (g.1.toLinearMap * A * (g⁻¹).1.toLinearMap) = frobSq A := by
  have a1 : ∀ g : F4, adjoint g.1.toLinearMap = (g⁻¹).1.toLinearMap := fun g =>
    LinearMap.ext fun x => ext_inner_right ℝ fun y => by
      rw [LinearMap.adjoint_inner_left]
      exact F4.inner_map_right g x y
  have a2 : (g⁻¹).1.toLinearMap * g.1.toLinearMap = 1 :=
    LinearMap.ext fun x => F4.inv_apply g x
  rw [frobSq, frobSq, adj_mul, adj_mul, a1, a1, inv_inv]
  calc LinearMap.trace ℝ J (g.1.toLinearMap * (adjoint A * (g⁻¹).1.toLinearMap) *
        (g.1.toLinearMap * A * (g⁻¹).1.toLinearMap))
      = LinearMap.trace ℝ J (g.1.toLinearMap * (adjoint A *
          ((g⁻¹).1.toLinearMap * g.1.toLinearMap) * A * (g⁻¹).1.toLinearMap)) := by
        simp only [mul_assoc]
    _ = LinearMap.trace ℝ J (adjoint A * A) := by
        rw [a2, mul_one, LinearMap.trace_mul_comm, mul_assoc, a2, mul_one]

/-- The score is invariant under `F₄`. -/
theorem score_map (a1 a2 a31 a32 a4 τ : ℝ) (g : F4) (u v : V) (q κ : J) :
    score a1 a2 a31 a32 a4 τ (F4.onV g u) (F4.onV g v) (g q) (g κ) =
      score a1 a2 a31 a32 a4 τ u v q κ := by
  have h1 : ⟪F4.onV g u, F4.onV g v⟫ = ⟪u, v⟫ := (F4.onV g).inner_map_map u v
  have h2 : dN (F4.onV g u : J) (F4.onV g u) (F4.onV g v) = dN (u : J) u v := by
    rw [F4.coe_onV, F4.coe_onV, F4.dN_map]
  have h3 : frobSq (LinearMap.id - (Uc (g q) (g κ)).1.toLinearMap) =
      frobSq (LinearMap.id - (Uc q κ).1.toLinearMap) := by
    rw [← frobSq_conj g (LinearMap.id - (Uc q κ).1.toLinearMap)]
    congr 1
    refine LinearMap.ext fun x => ?_
    rw [Uc_map]
    change x - g (Uc q κ (g⁻¹ x)) = g (g⁻¹ x - Uc q κ (g⁻¹ x))
    rw [F4.map_sub, F4.apply_inv]
  rw [score, score, h1, h2, h3, relEig, relEig, relSpec_map]

end AlbertEdgeTransport
