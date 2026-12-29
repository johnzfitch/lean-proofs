/-
Section 6.9 of "Exactly Three Channels Generate F₄-Equivariant Pair Transport": Construction 6.21
(the off-structure finite action) and Theorem 6.22 (the composite pair operator and its five
effective coefficients).

All factors are the identity if one argument is `e`, so the mixed derivative of the product is the
sum of the mixed derivatives. The three structure channels are converted to the normalization of
the returns `A_R` with the bridge identities of "Pair Channels, Polar Transport, and the Generic
Compact Stratum on the Albert Algebra".

The two orders of the off-structure factors are compared with Lemma 6.18. They are different
operators: let `z_ij` be the matrix with the entry `1` at the places `(i, j)` and `(j, i)` and zeros
elsewhere. For `u = diag(1, 0, -1)` and `v = z₁₂` the commutator of `S₃₂₄` and `K₂₇₃` multiplies
`z₂₃` by `-1/56`.
-/
import AlbertEdgeTransport.OffGeneric
import AlbertEdgeTransport.JetComplete
import AlbertPairChannels.FrameTypes
import AlbertPairChannels.FaceProducts

namespace AlbertEdgeTransport

open AlbertPairChannels
open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X tr
open Finset AlbertPairChannels.J TensorProduct
open Asymptotics Filter Topology
open NormedSpace (exp)
open Representation (IntertwiningMap)
open scoped RealInnerProductSpace

/-! ### Construction 6.21 -/

/-- **Construction 6.21**: `𝒪(q, k) = exp(γ₃₂₄ S₃₂₄(q, k)) exp(γ₂₇₃ K₂₇₃(q, k))` on `V`. -/
noncomputable def Oo (γ₂₇₃ γ₃₂₄ : ℝ) (q k : J) : V →L[ℝ] V :=
  exp (γ₃₂₄ • toV (S324 q k)) * exp (γ₂₇₃ • toV (K273 q k))

/-- **Construction 6.21**: the extension `𝒪̂ y = ⅓ (tr y) e + ι_V 𝒪 Π_V y` to `J`. -/
noncomputable def Ohat (γ₂₇₃ γ₃₂₄ : ℝ) (q k : J) : J →L[ℝ] J := hat (Oo γ₂₇₃ γ₃₂₄ q k)

/-- The off-structure action has determinant one on `V`, the displayed factors are its polar
decomposition into a positive definite self-adjoint operator and a rotation, and the extension is
invertible on `J` and fixes `e`. -/
theorem offStructure_action (γ₂₇₃ γ₃₂₄ : ℝ) (q k : J) :
    (∀ y, Ohat γ₂₇₃ γ₃₂₄ q k y = (1 / 3 * tr y) • (1 : J) + (Oo γ₂₇₃ γ₃₂₄ q k (pi0 y) : J)) ∧
    LinearMap.det (Oo γ₂₇₃ γ₃₂₄ q k).toLinearMap = 1 ∧ IsUnit (Ohat γ₂₇₃ γ₃₂₄ q k) ∧
    Ohat γ₂₇₃ γ₃₂₄ q k 1 = 1 ∧
    ∀ B Q : Module.End ℝ V, B.IsPositive → (∀ x y, ⟪Q x, Q y⟫ = ⟪x, y⟫) →
      (Oo γ₂₇₃ γ₃₂₄ q k).toLinearMap = B * Q →
      B = (exp (γ₃₂₄ • toV (S324 q k))).toLinearMap ∧
      Q = (exp (γ₂₇₃ • toV (K273 q k))).toLinearMap := by
  obtain ⟨-, -, -, h⟩ := parity_off q k
  obtain ⟨⟨h1, h2⟩, -⟩ := h γ₂₇₃
  obtain ⟨-, h3, h4, h5⟩ := h γ₃₂₄
  refine ⟨fun y => ?_, ?_, ?_, hat_one_apply _, fun B Q hB hQ hBQ => ?_⟩
  · rw [Ohat, hat_apply]; congr 2; ring
  · have e : (Oo γ₂₇₃ γ₃₂₄ q k).toLinearMap = (exp (γ₃₂₄ • toV (S324 q k))).toLinearMap *
        (exp (γ₂₇₃ • toV (K273 q k))).toLinearMap := rfl
    rw [e, map_mul, h2, h5, mul_one]
  · rw [Ohat, Oo, hat_mul]
    have u : ∀ A : V →L[ℝ] V, IsUnit (hat (exp A)) := fun A =>
      ⟨⟨hat (exp A), hat (exp (-A)), by rw [← hat_mul, ← hat_one]; exact congrArg hat (expU A).3,
        by rw [← hat_mul, ← hat_one]; exact congrArg hat (expU A).4⟩, rfl⟩
    exact (u _).mul (u _)
  · refine polar_unique' (fun x y => ?_) h4 hB h1 hQ hBQ
    have h6 := star_inner' (exp (γ₃₂₄ • toV (S324 q k))) x y
    rw [h3] at h6; exact h6

/-! ### Theorem 6.22 -/

/-- The composite pair operator `ℳ(q, k) = Γ_c(q, k) 𝒪̂(q, k)`. -/
noncomputable def Mm (c1 c26 c52 γ₂₇₃ γ₃₂₄ : ℝ) (ξ : J → J → J →L[ℝ] J) (q k : J) : J →L[ℝ] J :=
  Gam c1 c26 c52 ξ q k * Ohat γ₂₇₃ γ₃₂₄ q k

/-- The compression `Π_V ∘ A ∘ ι_V` of an operator of `J` to `V`. -/
noncomputable def compress (A : J →L[ℝ] J) : V →L[ℝ] V := pV.comp (A.comp iV)

lemma compress_apply (A : J →L[ℝ] J) (z : V) : compress A z = pi0 (A z) := rfl

lemma lg_expJ (s : ℝ) (u : V) : lg (expJ (s • (u : J))) = s • u := by
  rw [lg, logJ_expJ, map_smul, pi0_coe]

lemma jet_off (i : Fin 5) (γ : ℝ) (u v : V) :
    Jet11 (fun p => exp (γ • toV (AO i (lg (qk (u : J) v p).1 ⊗ₜ lg (qk (u : J) v p).2)))) 1
      (γ • toV (AO i (u ⊗ₜ v))) := by
  refine Jet11.exp ?_
  have h : ∀ p : ℝ × ℝ, γ • toV (AO i (lg (qk (u : J) v p).1 ⊗ₜ lg (qk (u : J) v p).2)) =
      (p.1 * p.2) • γ • toV (AO i (u ⊗ₜ v)) := fun p => by
    rw [qk, lg_expJ, lg_expJ, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
      AO_smul, map_smul, smul_comm]
  simp only [h]
  simpa [Jet11] using isBigO_zero _ _

lemma an_off (i : Fin 5) (γ : ℝ) (u v : V) : AnalyticAt ℝ
    (fun p => exp (γ • toV (AO i (lg (qk (u : J) v p).1 ⊗ₜ lg (qk (u : J) v p).2)))) 0 := by
  refine (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp ?_
  have h : ∀ p : ℝ × ℝ, γ • toV (AO i (lg (qk (u : J) v p).1 ⊗ₜ lg (qk (u : J) v p).2)) =
      (p.1 * p.2) • γ • toV (AO i (u ⊗ₜ v)) := fun p => by
    rw [qk, lg_expJ, lg_expJ, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
      AO_smul, map_smul, smul_comm]
  simp only [h]
  exact (analyticAt_fst.mul analyticAt_snd).smul analyticAt_const

lemma jet_Ohat (γ₂₇₃ γ₃₂₄ : ℝ) (u v : V) :
    Jet11 (fun p => Ohat γ₂₇₃ γ₃₂₄ (qk (u : J) v p).1 (qk (u : J) v p).2) 1
      (ext0 (γ₂₇₃ • toV (AO 3 (u ⊗ₜ v)) + γ₃₂₄ • toV (AO 4 (u ⊗ₜ v)))) := by
  have h1 := (jet_off 4 γ₃₂₄ u v).mul (jet_off 3 γ₂₇₃ u v)
  rw [one_mul, one_mul, mul_one] at h1
  have h2 := h1.clm ext0
  have h3 : Jet11 (fun _ : ℝ × ℝ => scal) scal 0 := by simpa [Jet11] using isBigO_zero _ _
  have h4 := h3.add h2
  rw [zero_add] at h4
  have e : scal + ext0 1 = 1 := hat_one
  rw [e] at h4
  exact h4

lemma an_Ohat (γ₂₇₃ γ₃₂₄ : ℝ) (u v : V) : AnalyticAt ℝ
    (fun p => Ohat γ₂₇₃ γ₃₂₄ (qk (u : J) v p).1 (qk (u : J) v p).2) 0 :=
  analyticAt_const.add ((ext0.analyticAt _).comp ((an_off 4 γ₃₂₄ u v).mul (an_off 3 γ₂₇₃ u v)))

/-- The compressions of the three structure channels in the normalization of the returns. -/
lemma compress_structure (u v : V) :
    compress (toC (Biso1 (projR 0 (u ⊗ₜ v)))) = √(26 / 27) • toV (AO 0 (u ⊗ₜ v)) ∧
    compress (toC (Biso26 (projR 1 (u ⊗ₜ v)))) = (√7 / 3) • toV (AO 1 (u ⊗ₜ v)) ∧
    compress (toC (Biso52 (projR 2 (u ⊗ₜ v)))) = (-1 : ℝ) • toV (AO 2 (u ⊗ₜ v)) := by
  refine ⟨ContinuousLinearMap.ext fun z => ?_, ContinuousLinearMap.ext fun z => ?_,
    ContinuousLinearMap.ext fun z => ?_⟩
  · have h : Biso1 (projR 0 (u ⊗ₜ v)) (z : J) = ((√(26 / 27) • AO 0 (u ⊗ₜ v) z : V) : J) := by
      rw [Submodule.coe_smul, AO_apply, bridge_one, smul_smul, ← Real.sqrt_mul (by norm_num)]
      norm_num
    rw [compress_apply, toC_apply, h, pi0_coe]; rfl
  · have h7 : (√7 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    change pi0 (Biso26 (projR 1 (u ⊗ₜ v)) z) = (√7 / 3) • AR 1 (projR 1 (u ⊗ₜ v) ⊗ₜ z)
    rw [bridge_shape, smul_smul, div_mul_div_comm, mul_comm (√7), div_self (by positivity),
      one_smul]
  · have h : Biso52 (projR 2 (u ⊗ₜ v)) (z : J) = (((-1 : ℝ) • AO 2 (u ⊗ₜ v) z : V) : J) := by
      rw [Submodule.coe_smul, AO_apply, bridge_rotation]; module
    rw [compress_apply, toC_apply, h, pi0_coe]; rfl

/-- The compression to `V` of the common mixed derivative of the composite pair operators, in the
normalization of the returns. -/
lemma coefficients_of_jet (c1 c26 c52 γ₂₇₃ γ₃₂₄ : ℝ) (u v z : V) :
    pi0 ((c1 • toC (Biso1 (projR 0 (u ⊗ₜ v))) + c26 • toC (Biso26 (projR 1 (u ⊗ₜ v))) +
        c52 • toC (Biso52 (projR 2 (u ⊗ₜ v))) +
        ext0 (γ₂₇₃ • toV (AO 3 (u ⊗ₜ v)) + γ₃₂₄ • toV (AO 4 (u ⊗ₜ v)))) (z : J)) =
    (c1 * √(26 / 27)) • AR 0 (projR 0 (u ⊗ₜ v) ⊗ₜ z) +
      (c26 * (√7 / 3)) • AR 1 (projR 1 (u ⊗ₜ v) ⊗ₜ z) + (-c52) • AR 2 (projR 2 (u ⊗ₜ v) ⊗ₜ z) +
      γ₂₇₃ • AR 3 (projR 3 (u ⊗ₜ v) ⊗ₜ z) + γ₃₂₄ • AR 4 (projR 4 (u ⊗ₜ v) ⊗ₜ z) := by
  obtain ⟨h1, h2, h3⟩ := compress_structure u v
  have h1 := DFunLike.congr_fun h1 z
  have h2 := DFunLike.congr_fun h2 z
  have h3 := DFunLike.congr_fun h3 z
  change pi0 (Biso1 (projR 0 (u ⊗ₜ v)) z) = √(26 / 27) • AR 0 (projR 0 (u ⊗ₜ v) ⊗ₜ z) at h1
  change pi0 (Biso26 (projR 1 (u ⊗ₜ v)) z) = (√7 / 3) • AR 1 (projR 1 (u ⊗ₜ v) ⊗ₜ z) at h2
  change pi0 (Biso52 (projR 2 (u ⊗ₜ v)) z) = (-1 : ℝ) • AR 2 (projR 2 (u ⊗ₜ v) ⊗ₜ z) at h3
  simp only [_root_.add_apply, _root_.smul_apply, toC_apply, map_add, map_smul, h1, h2, h3,
    ext0_apply, pi0_coe, toV_apply, AO_apply, smul_smul]
  module

/-- Every equivariant linear map from `(V ⊗ V) ⊗ V` to `V` is such a compression for exactly one
choice of the five coefficients. -/
lemma complete_of_jet (Ψ : IntertwiningMap (rhoVV.tprod rhoV) rhoV) :
    ∃! c : Fin 5 → ℝ, ∀ u v z : V, Ψ ((u ⊗ₜ v) ⊗ₜ z) =
      pi0 ((c 0 • toC (Biso1 (projR 0 (u ⊗ₜ v))) + c 1 • toC (Biso26 (projR 1 (u ⊗ₜ v))) +
        c 2 • toC (Biso52 (projR 2 (u ⊗ₜ v))) +
        ext0 (c 3 • toV (AO 3 (u ⊗ₜ v)) + c 4 • toV (AO 4 (u ⊗ₜ v)))) (z : J)) := by
  have p1 : √(26 / 27 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have p2 : (√7 / 3 : ℝ) ≠ 0 := by positivity
  obtain ⟨a, ha, hu⟩ := five_channels AR AR_ne_zero Ψ
  have key : ∀ c : Fin 5 → ℝ, (∀ u v z : V, Ψ ((u ⊗ₜ v) ⊗ₜ z) =
      pi0 ((c 0 • toC (Biso1 (projR 0 (u ⊗ₜ v))) + c 1 • toC (Biso26 (projR 1 (u ⊗ₜ v))) +
        c 2 • toC (Biso52 (projR 2 (u ⊗ₜ v))) +
        ext0 (c 3 • toV (AO 3 (u ⊗ₜ v)) + c 4 • toV (AO 4 (u ⊗ₜ v)))) (z : J))) ↔
      ![c 0 * √(26 / 27), c 1 * (√7 / 3), -c 2, c 3, c 4] = a := fun c => by
    simp only [coefficients_of_jet]
    constructor
    · intro h
      refine hu _ fun u v z => ?_
      rw [h, Fin.sum_univ_five]; rfl
    · rintro rfl u v z
      rw [ha, Fin.sum_univ_five]; rfl
  refine ⟨![a 0 / √(26 / 27), a 1 / (√7 / 3), -a 2, a 3, a 4], (key _).2 ?_, fun c h => ?_⟩
  · funext i
    fin_cases i
    · exact div_mul_cancel₀ _ p1
    · exact div_mul_cancel₀ _ p2
    · exact neg_neg _
    · rfl
    · rfl
  · have h1 := (key c).1 h
    funext i
    rw [← h1]
    fin_cases i
    · exact (mul_div_cancel_right₀ _ p1).symm
    · exact (mul_div_cancel_right₀ _ p2).symm
    · exact (neg_neg _).symm
    · rfl
    · rfl

section composite

variable {D : Set (J × J)} {ξ : J → J → J →L[ℝ] J} (hξ : IsLift D ξ)
  (hD : D ∈ 𝓝 ((1 : J), (1 : J))) (hc : ContinuousAt (fun p : J × J => ξ p.1 p.2) (1, 1))

include hξ hD hc

/-- The mixed derivative of the composite operator before the compression. -/
theorem composite_jet (c1 c26 c52 γ₂₇₃ γ₃₂₄ : ℝ) (u v : V) :
    mix (fun p => Mm c1 c26 c52 γ₂₇₃ γ₃₂₄ ξ (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J)))) =
      c1 • toC (Biso1 (projR 0 (u ⊗ₜ v))) + c26 • toC (Biso26 (projR 1 (u ⊗ₜ v))) +
        c52 • toC (Biso52 (projR 2 (u ⊗ₜ v))) +
        ext0 (γ₂₇₃ • toV (AO 3 (u ⊗ₜ v)) + γ₃₂₄ • toV (AO 4 (u ⊗ₜ v))) := by
  have h := (jet_Gam c1 c26 c52 hξ hD hc u v).mul (jet_Ohat γ₂₇₃ γ₃₂₄ u v)
  rw [one_mul, one_mul, mul_one, add_comm] at h
  exact h.mix_eq ((an_Gam c1 c26 c52 hξ hD hc u v).mul (an_Ohat γ₂₇₃ γ₃₂₄ u v))

/-- **Theorem 6.22**, the coefficients: the compression to `V` of the mixed derivative of
`ℳ = Γ_c 𝒪̂` at `(e, e)` is `c₁ √(26/27) A₁ + c₂₆ (√7/3) A₂₆ - c₅₂ A₅₂ + γ₂₇₃ A₂₇₃ + γ₃₂₄ A₃₂₄`,
where `A_R` stands for the operator `z ↦ A_R(Π_R(u ⊗ v), z)`. -/
theorem composite_coefficients (c1 c26 c52 γ₂₇₃ γ₃₂₄ : ℝ) (u v z : V) :
    pi0 (mix (fun p => Mm c1 c26 c52 γ₂₇₃ γ₃₂₄ ξ (expJ (p.1 • (u : J)))
      (expJ (p.2 • (v : J)))) (z : J)) =
    (c1 * √(26 / 27)) • AR 0 (projR 0 (u ⊗ₜ v) ⊗ₜ z) +
      (c26 * (√7 / 3)) • AR 1 (projR 1 (u ⊗ₜ v) ⊗ₜ z) + (-c52) • AR 2 (projR 2 (u ⊗ₜ v) ⊗ₜ z) +
      γ₂₇₃ • AR 3 (projR 3 (u ⊗ₜ v) ⊗ₜ z) + γ₃₂₄ • AR 4 (projR 4 (u ⊗ₜ v) ⊗ₜ z) := by
  rw [composite_jet hξ hD hc, coefficients_of_jet]

/-- **Theorem 6.22**, the completeness: every homogeneous five-channel pair-value map, that is every
equivariant linear map from `(V ⊗ V) ⊗ V` to `V`, is the compressed mixed derivative of `ℳ` for
exactly one choice of the five coefficients `(c₁, c₂₆, c₅₂, γ₂₇₃, γ₃₂₄)`. -/
theorem composite_complete (Ψ : IntertwiningMap (rhoVV.tprod rhoV) rhoV) :
    ∃! c : Fin 5 → ℝ, ∀ u v z : V, Ψ ((u ⊗ₜ v) ⊗ₜ z) =
      pi0 (mix (fun p => Mm (c 0) (c 1) (c 2) (c 3) (c 4) ξ (expJ (p.1 • (u : J)))
        (expJ (p.2 • (v : J)))) (z : J)) := by
  simp only [composite_jet hξ hD hc]
  exact complete_of_jet Ψ

/-- **Theorem 6.22**, the last claim: the scalar part of the uncompressed mixed derivative on a
traceless `z` is `(c₂₆/√28) ⅓ ⟨a_uv, z⟩ e` with `a_uv = Π_V(u × v)`, the scalar part of
`(c₂₆/√28) L_(a_uv) z`; for `c₂₆ ≠ 0` it is not zero for all `u, v, z` in `V`. -/
theorem compression_needed (c1 c26 c52 γ₂₇₃ γ₃₂₄ : ℝ) :
    (∀ u v z : V, mix (fun p => Mm c1 c26 c52 γ₂₇₃ γ₃₂₄ ξ (expJ (p.1 • (u : J)))
        (expJ (p.2 • (v : J)))) (z : J) =
      (c26 / √28 * (1 / 3 * ⟪pi0 (cross (u : J) v), z⟫)) • (1 : J) +
      (pi0 (mix (fun p => Mm c1 c26 c52 γ₂₇₃ γ₃₂₄ ξ (expJ (p.1 • (u : J)))
        (expJ (p.2 • (v : J)))) (z : J)) : J)) ∧
    (c26 ≠ 0 → ∃ u v z : V, mix (fun p => Mm c1 c26 c52 γ₂₇₃ γ₃₂₄ ξ (expJ (p.1 • (u : J)))
        (expJ (p.2 • (v : J)))) (z : J) ∉ V) := by
  have h1 : ∀ u v z : V, tr (mix (fun p => Mm c1 c26 c52 γ₂₇₃ γ₃₂₄ ξ (expJ (p.1 • (u : J)))
      (expJ (p.2 • (v : J)))) (z : J)) = c26 / √28 * ⟪pi0 (cross (u : J) v), z⟫ := by
    intro u v z
    rw [composite_jet hξ hD hc]
    have t1 : tr (Biso1 (projR 0 (u ⊗ₜ v)) (z : J)) = 0 := by
      rw [Biso1_tmul, LinearMap.smul_apply, LinearMap.id_apply, map_smul, tr_coe, smul_zero]
    have t2 : tr (Biso26 (projR 1 (u ⊗ₜ v)) (z : J)) =
        1 / √28 * ⟪pi0 (cross (u : J) v), z⟫ := by
      rw [Biso26_tmul, LinearMap.smul_apply, map_smul, L_apply, smul_eq_mul, Submodule.coe_inner,
        inner_eq]
    have t3 : tr (Biso52 (projR 2 (u ⊗ₜ v)) (z : J)) = 0 := by
      rw [Biso52_tmul, LinearMap.smul_apply, map_smul, DerJ.tr_apply (br_mem_DerJ _ _), smul_zero]
    simp only [_root_.add_apply, _root_.smul_apply, toC_apply, map_add, map_smul, t1, t2, t3,
      ext0_apply, tr_coe, smul_eq_mul]
    ring
  refine ⟨fun u v z => ?_, fun hc26 => ?_⟩
  · rw [coe_pi0, h1]; module
  · by_contra hcon
    push Not at hcon
    have h2 : ∀ u v : V, crossT (u ⊗ₜ v) = 0 := fun u v => by
      have h3 := mem_V.1 (hcon u v (pi0 (cross (u : J) v)))
      rw [h1] at h3
      have h4 : c26 / √28 ≠ 0 := div_ne_zero hc26 (Real.sqrt_pos.2 (by norm_num)).ne'
      rw [crossT_tmul]
      exact inner_self_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left h4)
    have h3 : crossT = 0 := TensorProduct.ext' fun u v => h2 u v
    have h4 := range_crossT
    rw [h3, LinearMap.range_zero] at h4
    have h5 := finrank_V
    rw [← finrank_top, ← h4, finrank_bot] at h5
    norm_num at h5

end composite

/-! ### Construction 6.21, the reversed order -/

/-- The commutator `[S₃₂₄, K₂₇₃]` is not zero for all pairs of directions. -/
lemma off_commutator : ∃ u v : V,
    AO 4 (u ⊗ₜ v) * AO 3 (u ⊗ₜ v) - AO 3 (u ⊗ₜ v) * AO 4 (u ⊗ₜ v) ≠ 0 := by
  have tc : ∀ k, cell k 1 ∈ V := fun k => mem_V.2 (by simp [AlbertPairChannels.tr_eq])
  let u : V := ⟨diag ![1, 0, -1], mem_V.2 (by simp [AlbertPairChannels.tr_eq])⟩
  let c : Fin 3 → V := fun k => ⟨cell k 1, tc k⟩
  have uv : ∀ k, ⟪u, c k⟫ = 0 := fun k => by
    change ⟪diag ![1, 0, -1], cell k 1⟫ = 0
    rw [inner_cell_right, en_diag, inn_zero_left, mul_zero]
  have vz : ∀ k, k ≠ 2 → ⟪c 2, c k⟫ = 0 := fun k hk => by
    change ⟪cell 2 1, cell k 1⟫ = 0
    rw [inner_cell_right, en_cell, ite_eq_right hk, inn_zero_left, mul_zero]
  have ud : ∀ k, (u : J) * c k = ((![1, 0, -1] (k + 1) + ![1, 0, -1] (k + 2) : ℝ) / 2) •
      (c k : J) := fun k => J.ext (fun i => by
      change (diag ![1, 0, -1] * cell k 1).dg i = _
      rw [dg_diag_mul, J.dg_smul]; change _ * (cell k 1).dg i = _ * (cell k 1).dg i
      rw [dg_cell, mul_zero, mul_zero]) fun i => by
      change (diag ![1, 0, -1] * cell k 1).en i = _
      rw [en_diag_mul, J.en_smul]; change _ • (cell k 1).en i = _ • (cell k 1).en i
      rw [en_cell]
      split_ifs with h
      · rw [h]
      · rw [smul_zero, smul_zero]
  have m1 : (c 2 : J) * c 0 = (1 / 2 : ℝ) • (c 1 : J) := by
    have h := cell_mul_cell' 1 1 1
    rwa [mul_one_oct, star_one_oct] at h
  have m2 : (c 2 : J) * c 1 = (1 / 2 : ℝ) • (c 0 : J) := by
    have h := cell_mul_cell' 0 1 1
    rw [mul_one_oct, star_one_oct] at h
    rw [mul_comm]; exact h
  have u0 : (u : J) * c 0 = (-1 / 2 : ℝ) • (c 0 : J) := by rw [ud]; congr 1; simp
  have u1 : (u : J) * c 1 = (0 : ℝ) • (c 1 : J) := by rw [ud]; congr 1; simp
  have u2 : (u : J) * c 2 = (1 / 2 : ℝ) • (c 2 : J) := by rw [ud]; congr 1; simp
  have a2 : (pi0 (cross (u : J) (c 2)) : J) = (c 2 : J) := by
    rw [coe_pi0_cross, uv, u2, smul_smul]; norm_num
  have a3 : pi0 (cross (u : J) (c 2)) = c 2 := Subtype.ext a2
  have S : ∀ k, k ≠ 2 → (AO 4 (u ⊗ₜ c 2) (c k) : J) = (-3 / 14 : ℝ) • ((c 2 : J) * c k) :=
    fun k hk => by
      rw [AO_apply, return_324, a3, uv, uv, vz k hk]; module
  have K : ∀ k, k ≠ 2 → (AO 3 (u ⊗ₜ c 2) (c k) : J) = (1 / 3 : ℝ) •
      ((u : J) * (c 2 * c k) - c 2 * (u * c k)) := fun k hk => by
    rw [AO_apply, return_273, uv, vz k hk, br_apply]; module
  have S0 : AO 4 (u ⊗ₜ c 2) (c 0) = (-3 / 28 : ℝ) • c 1 := Subtype.ext (by
    rw [S 0 (by decide), m1, Submodule.coe_smul]; module)
  have S1 : AO 4 (u ⊗ₜ c 2) (c 1) = (-3 / 28 : ℝ) • c 0 := Subtype.ext (by
    rw [S 1 (by decide), m2, Submodule.coe_smul]; module)
  have K0 : AO 3 (u ⊗ₜ c 2) (c 0) = (1 / 12 : ℝ) • c 1 := Subtype.ext (by
    rw [K 0 (by decide), m1, u0, mul_smul_comm, mul_smul_comm, m1, u1, Submodule.coe_smul]; module)
  have K1 : AO 3 (u ⊗ₜ c 2) (c 1) = (-1 / 12 : ℝ) • c 0 := Subtype.ext (by
    rw [K 1 (by decide), m2, u1, mul_smul_comm, mul_smul_comm, m2, u0, Submodule.coe_smul]; module)
  refine ⟨u, c 2, fun h => ?_⟩
  have h1 := LinearMap.congr_fun h (c 0)
  change AO 4 (u ⊗ₜ c 2) (AO 3 (u ⊗ₜ c 2) (c 0)) - AO 3 (u ⊗ₜ c 2) (AO 4 (u ⊗ₜ c 2) (c 0)) = 0 at h1
  rw [S0, K0, map_smul, map_smul, S1, K1] at h1
  have h2 : (-1 / 56 : ℝ) • c 0 = 0 := by rw [← h1]; module
  have h3 := congrArg (fun x : V => (x : J).en 0) ((smul_eq_zero.1 h2).resolve_left (by norm_num))
  change (cell 0 1).en 0 = 0 at h3
  rw [en_cell_self] at h3
  have h4 := congrArg (fun x : Oct => inn x x) h3
  simp only [inn_zero_left] at h4
  rw [inn_self, normSq_one'] at h4
  exact one_ne_zero h4

/-- The off-structure action with the two factors in the reversed order. -/
noncomputable def OoRev (γ₂₇₃ γ₃₂₄ : ℝ) (q k : J) : V →L[ℝ] V :=
  exp (γ₂₇₃ • toV (K273 q k)) * exp (γ₃₂₄ • toV (S324 q k))

/-- **Construction 6.21**, the reversed order of the two factors. Along `q = exp_J (s u)`,
`k = exp_J (t v)` both orders have the mixed second jet `γ₃₂₄ S₃₂₄ + γ₂₇₃ K₂₇₃` of `u ⊗ v`, and
their logarithms differ by `s² t² [γ₃₂₄ S₃₂₄, γ₂₇₃ K₂₇₃] + O(5)`. For nonzero gates the two orders
are different operators for some pair in `Ω × Ω`. -/
theorem offStructure_order (γ₂₇₃ γ₃₂₄ : ℝ) :
    (∀ u v : V, let X := γ₃₂₄ • toV (AO 4 (u ⊗ₜ v)); let Y := γ₂₇₃ • toV (AO 3 (u ⊗ₜ v))
      mix (fun p => Oo γ₂₇₃ γ₃₂₄ (qk (u : J) v p).1 (qk (u : J) v p).2) = X + Y ∧
      mix (fun p => OoRev γ₂₇₃ γ₃₂₄ (qk (u : J) v p).1 (qk (u : J) v p).2) = X + Y ∧
      (fun p : ℝ × ℝ => logOne (Oo γ₂₇₃ γ₃₂₄ (qk (u : J) v p).1 (qk (u : J) v p).2) -
        logOne (OoRev γ₂₇₃ γ₃₂₄ (qk (u : J) v p).1 (qk (u : J) v p).2) -
          (p.1 ^ 2 * p.2 ^ 2) • (X * Y - Y * X)) =O[𝓝 0] fun p => ‖p‖ ^ 5) ∧
    (γ₂₇₃ ≠ 0 → γ₃₂₄ ≠ 0 → ∃ q ∈ Om, ∃ k ∈ Om, Oo γ₂₇₃ γ₃₂₄ q k ≠ OoRev γ₂₇₃ γ₃₂₄ q k) := by
  have key : ∀ u v : V, let X := γ₃₂₄ • toV (AO 4 (u ⊗ₜ v)); let Y := γ₂₇₃ • toV (AO 3 (u ⊗ₜ v))
      (fun p : ℝ × ℝ => logOne (Oo γ₂₇₃ γ₃₂₄ (qk (u : J) v p).1 (qk (u : J) v p).2) -
        logOne (OoRev γ₂₇₃ γ₃₂₄ (qk (u : J) v p).1 (qk (u : J) v p).2) -
          (p.1 ^ 2 * p.2 ^ 2) • (X * Y - Y * X)) =O[𝓝 0] fun p => ‖p‖ ^ 5 := by
    intro u v X Y
    have h : ∀ (i : Fin 5) (γ : ℝ) (p : ℝ × ℝ),
        γ • toV (AO i (lg (qk (u : J) v p).1 ⊗ₜ lg (qk (u : J) v p).2)) =
          (p.1 * p.2) • γ • toV (AO i (u ⊗ₜ v)) := fun i γ p => by
      rw [qk, lg_expJ, lg_expJ, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
        AO_smul, map_smul, smul_comm]
    have an : ∀ Z : V →L[ℝ] V, AnalyticAt ℝ (fun p : ℝ × ℝ => (p.1 * p.2) • Z) 0 := fun Z =>
      (analyticAt_fst.mul analyticAt_snd).smul analyticAt_const
    have j : ∀ Z : V →L[ℝ] V, mix (fun p : ℝ × ℝ => (p.1 * p.2) • Z) = Z := fun Z =>
      have hj : Jet11 (fun p : ℝ × ℝ => (p.1 * p.2) • Z) 0 Z := by
        simpa [Jet11] using isBigO_zero _ _
      hj.mix_eq (an Z)
    have h1 := (ordering (an X) (an Y) (by simp) (by simp) (by simp) (by simp)).2.1
    rw [j, j] at h1
    refine h1.congr_left fun p => ?_
    rw [Oo, OoRev, S324, K273, h, h]
  refine ⟨fun u v => ⟨?_, ?_, key u v⟩, fun h1 h2 => ?_⟩
  · have h1 := (jet_off 4 γ₃₂₄ u v).mul (jet_off 3 γ₂₇₃ u v)
    rw [one_mul, one_mul, mul_one, add_comm] at h1
    exact h1.mix_eq ((an_off 4 γ₃₂₄ u v).mul (an_off 3 γ₂₇₃ u v))
  · have h1 := (jet_off 3 γ₂₇₃ u v).mul (jet_off 4 γ₃₂₄ u v)
    rw [one_mul, one_mul, mul_one, add_comm] at h1
    exact (h1.mix_eq ((an_off 3 γ₂₇₃ u v).mul (an_off 4 γ₃₂₄ u v))).trans (add_comm _ _)
  · obtain ⟨u, v, huv⟩ := off_commutator
    by_contra hcon
    push Not at hcon
    have h3 := key u v
    set C := (γ₃₂₄ • toV (AO 4 (u ⊗ₜ v))) * (γ₂₇₃ • toV (AO 3 (u ⊗ₜ v))) -
      (γ₂₇₃ • toV (AO 3 (u ⊗ₜ v))) * (γ₃₂₄ • toV (AO 4 (u ⊗ₜ v))) with hC
    have h4 : C = (γ₃₂₄ * γ₂₇₃) •
        toV (AO 4 (u ⊗ₜ v) * AO 3 (u ⊗ₜ v) - AO 3 (u ⊗ₜ v) * AO 4 (u ⊗ₜ v)) := by
      rw [hC, map_sub, map_mul, map_mul, smul_mul_smul_comm, smul_mul_smul_comm, smul_sub,
        mul_comm γ₂₇₃]
    have h5 : C ≠ 0 := fun h => huv (by
      rw [h4] at h
      have h6 := (smul_eq_zero.1 h).resolve_left (mul_ne_zero h2 h1)
      exact LinearMap.ext fun x => DFunLike.congr_fun h6 x)
    obtain ⟨M, hM⟩ := h3.bound
    have h6 : Tendsto (fun s : ℝ => (s, s)) (𝓝[≠] 0) (𝓝 (0 : ℝ × ℝ)) :=
      (Continuous.tendsto (f := fun s : ℝ => (s, s)) (by fun_prop) 0).mono_left inf_le_left
    have h7 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ‖C‖ ≤ M * |s| := by
      filter_upwards [h6.eventually hM, self_mem_nhdsWithin] with s hs hs0
      have hs0' : 0 < |s| := abs_pos.2 hs0
      have e0 : Oo γ₂₇₃ γ₃₂₄ (qk (u : J) v (s, s)).1 (qk (u : J) v (s, s)).2 =
          OoRev γ₂₇₃ γ₃₂₄ (qk (u : J) v (s, s)).1 (qk (u : J) v (s, s)).2 :=
        hcon _ (expJ_mem _) _ (expJ_mem _)
      rw [e0, sub_self, zero_sub, norm_neg, norm_smul] at hs
      have e1 : ‖s ^ 2 * s ^ 2‖ = |s| ^ 4 := by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]; ring
      have e2 : ‖((s, s) : ℝ × ℝ)‖ = |s| := by simp [Prod.norm_def]
      change ‖s ^ 2 * s ^ 2‖ * ‖C‖ ≤ M * ‖‖((s, s) : ℝ × ℝ)‖ ^ 5‖ at hs
      rw [e1, e2, Real.norm_eq_abs, abs_pow, abs_abs] at hs
      refine le_of_mul_le_mul_left (hs.trans_eq ?_) (pow_pos hs0' 4)
      ring
    have h8 : Tendsto (fun s : ℝ => M * |s|) (𝓝[≠] 0) (𝓝 0) := by
      have h9 : Tendsto (fun s : ℝ => M * |s|) (𝓝 0) (𝓝 (M * |0|)) :=
        Continuous.tendsto (by fun_prop) 0
      rw [abs_zero, mul_zero] at h9
      exact h9.mono_left inf_le_left
    exact h5 (norm_le_zero_iff.1 (ge_of_tendsto h8 h7))

end AlbertEdgeTransport
