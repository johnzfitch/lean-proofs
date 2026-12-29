/-
Sections 6.1 and 6.13 and 7.1 of "Exactly Three Channels Generate F₄-Equivariant Pair Transport":
the forward map of the block, its equivariance (Theorem 6.31 (1) and (2), Proposition 7.1), and the
zero-gate limit.

The block is defined with a fiber comparator `r_ij` in `F₄` and with every source datum moved to the
fiber of the receiver, as in Proposition 7.1. With `r_ij = I` this is the canonical fixed-frame
block of Theorem 6.31. The change of the frames in Proposition 7.1 is followed through the formula
one step at a time; Theorem 6.31 (1) is the case of one constant frame change.

The logarithm in the context gauge is that of a logarithm chart of `F₄`. Outside the chart the
formal logarithm has the value `0`. So the equivariance needs no hypothesis on the context pairs;
the map is the one of the paper for receivers and sources whose context pairs lie in the chart.
-/
import AlbertEdgeTransport.BlockParts
import AlbertEdgeTransport.Peirce

namespace AlbertEdgeTransport

open AlbertPairChannels
open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X tr
open Finset AlbertPairChannels.J TensorProduct
open scoped RealInnerProductSpace

/-! ### The data of the block -/

/-- The gates, the score coefficients and the temperature. -/
structure Gates where
  /-- the gate of the dilation channel of the pair transport -/
  c1 : ℝ
  /-- the gate of the shape channel -/
  c26 : ℝ
  /-- the gate of the rotation channel -/
  c52 : ℝ
  /-- the gate of the skew off-structure channel -/
  γ₂₇₃ : ℝ
  /-- the gate of the symmetric off-structure channel -/
  γ₃₂₄ : ℝ
  /-- the dilation gate of the context gauge -/
  gδ : ℝ
  /-- the shape gate of the context gauge -/
  gs : ℝ
  /-- the rotation gate of the context gauge -/
  gu : ℝ
  /-- the coefficient of the bilinear score -/
  a1 : ℝ
  /-- the coefficient of the cubic score -/
  a2 : ℝ
  /-- the first coefficient of the spectral score -/
  a31 : ℝ
  /-- the second coefficient of the spectral score -/
  a32 : ℝ
  /-- the coefficient of the class term -/
  a4 : ℝ
  /-- the score temperature -/
  τ : ℝ
  /-- the closure gate -/
  gd : ℝ
  /-- the gate of the data probe of the triangle branch -/
  gρ : ℝ
  /-- the gate of the learned probe of the triangle branch -/
  gF : ℝ

/-- The outputs of the encoder at the tokens: the carrier fields `h^Q, h^K`, the payload `w`, the
defect target `σ` and the two probe fields of the triangle branch. -/
structure Fields (ι D : Type*) where
  /-- the receiver field -/
  hQ : ι → J
  /-- the source field -/
  hK : ι → J
  /-- the payload -/
  w : ι → J
  /-- the defect target -/
  σ : ι → D
  /-- the transported payload field of the triangle branch -/
  pdata : ι → J
  /-- the learned probe field of the triangle branch -/
  plearned : ι → J

/-- The routing: the candidate sets `𝒮_i`, the routed triples `𝒯_i ∋ (j, k)` and their weights
`ν_ijk`. -/
structure Routing (ι : Type*) where
  /-- the candidate set of a receiver -/
  S : ι → Finset ι
  /-- the routed pairs `(j, k)` of a receiver -/
  T : ι → Finset (ι × ι)
  /-- the weights of the triples -/
  ν : ι → ι → ι → ℝ

/-! ### The forward map -/

section block

variable {ι D : Type*} [AddCommGroup D] [Module ℝ D]
  (B : Set (J →L[ℝ] J)) (S₀ : DefectInterface ℝ J D) (g : Gates) (R : Routing ι) (r : ι → ι → F4)
  (F : Fields ι D)

/-- `u_i = Π_V h^Q_i`. -/
noncomputable def Fields.u (i : ι) : V := pi0 (F.hQ i)

/-- `q_i = exp_J h^Q_i`. -/
noncomputable def Fields.q (i : ι) : J := expJ (F.hQ i)

/-- `v_(j→i) = r_ij v_j` with `v_j = Π_V h^K_j`. -/
noncomputable def Fields.v (i j : ι) : V := F4.onV (r i j) (pi0 (F.hK j))

/-- `κ_(j→i) = r_ij κ_j` with `κ_j = exp_J h^K_j`. -/
noncomputable def Fields.κ (i j : ι) : J := r i j (expJ (F.hK j))

/-- The score `s_ij`. -/
noncomputable def Fields.s (i j : ι) : ℝ :=
  score g.a1 g.a2 g.a31 g.a32 g.a4 g.τ (F.u i) (F.v r i j) (F.q i) (F.κ r i j)

/-- The weights `α_ij = softmax_j(s_ij)` over `𝒮_i`. -/
noncomputable def Fields.α (i j : ι) : ℝ := softmax (R.S i) (F.s g r i) j

/-- The context state `K_i = ∑_j α_ij κ_(j→i)`. -/
noncomputable def Fields.K (i : ι) : J := ∑ j ∈ R.S i, F.α g R r i j • F.κ r i j

/-- The context gauge `G_i`, computed from `(q_i, K_i)`. -/
noncomputable def Fields.G (i : ι) : J ≃ₗ[ℝ] J := ctxE B g.gδ g.gs g.gu (F.q i) (F.K g R r i)

/-- The ungauged edge operator `B_ij = Γ^jet_c(u_i ⊗ v_(j→i)) 𝒪̂(q_i, κ_(j→i)) r_ij`. -/
noncomputable def Fields.edgeC (i j : ι) : J →L[ℝ] J :=
  GamJet g.c1 g.c26 g.c52 (F.u i ⊗ₜ F.v r i j) * Ohat g.γ₂₇₃ g.γ₃₂₄ (F.q i) (F.κ r i j) *
    F4.toCLM (r i j)

/-- The ungauged edge operator as a linear map. -/
noncomputable def Fields.edge (i j : ι) : J →ₗ[ℝ] J := (F.edgeC g r i j).toLinearMap

/-- The complete edge operator `E_ij = G_i B_ij G_j⁻¹`. -/
noncomputable def Fields.E (i j : ι) : J →ₗ[ℝ] J := gaugedEdge (F.edge g r) (F.G B g R r) i j

/-- The path curvature `F_ijk = E_ik - E_ij E_jk`. -/
noncomputable def Fields.curv (i j k : ι) : J →ₗ[ℝ] J :=
  F.E B g R r i k - F.E B g R r i j ∘ₗ F.E B g R r j k

/-- The payload of the triangle branch, `w^tri_i = ∑ ν_ijk F_ijk p̂_k` over the routed triples, with
`p̂_k = g_ρ p^data_k + g_F p^learned_k`. -/
noncomputable def Fields.wtri (i : ι) : J := ∑ t ∈ R.T i, R.ν i t.1 t.2 •
  F.curv B g R r i t.1 t.2 (g.gρ • F.pdata t.2 + g.gF • F.plearned t.2)

/-- The aggregate `ỹ_i = ∑_j α_ij E_ij w_j + w^tri_i`. -/
noncomputable def Fields.agg (i : ι) : J :=
  ∑ j ∈ R.S i, F.α g R r i j • F.E B g R r i j (F.w j) + F.wtri B g R r i

/-- The closure target `σ̄_i = ∑_j α_ij σ_(j→i) + d_i w^tri_i` with `σ_(j→i) = d₀ r_ij Q₀ σ_j`. -/
noncomputable def Fields.target (i : ι) : D :=
  ∑ j ∈ R.S i, F.α g R r i j • S₀.d (r i j (S₀.Q (F.σ j))) +
    (S₀.gauge (F.G B g R r i)).d (F.wtri B g R r i)

/-- The output of the block, `y_i = ỹ_i + g_d Q_i (σ̄_i - d_i ỹ_i)`. -/
noncomputable def Fields.out (i : ι) : J :=
  (S₀.gauge (F.G B g R r i)).gate g.gd (F.target B S₀ g R r i) (F.agg B g R r i)

/-- The forward map of Section 6.1, `r_ij = I`: the output of the canonical fixed-frame block,
written out. Here `S = P(q_i^{1/2}) K_i` enters through `ctxG`. -/
theorem canonical_block (i : ι) :
    let α := F.α g R 1
    let G := F.G B g R 1
    let E : ι → ι → J → J := fun i j x => G i (GamJet g.c1 g.c26 g.c52
      (pi0 (F.hQ i) ⊗ₜ pi0 (F.hK j)) (Ohat g.γ₂₇₃ g.γ₃₂₄ (expJ (F.hQ i)) (expJ (F.hK j))
        ((G j).symm x)))
    let wtri := ∑ t ∈ R.T i, R.ν i t.1 t.2 •
      (E i t.2 (g.gρ • F.pdata t.2 + g.gF • F.plearned t.2) -
        E i t.1 (E t.1 t.2 (g.gρ • F.pdata t.2 + g.gF • F.plearned t.2)))
    let yt := ∑ j ∈ R.S i, α i j • E i j (F.w j) + wtri
    let σ := ∑ j ∈ R.S i, α i j • F.σ j + S₀.d ((G i).symm wtri)
    (∀ i j, α i j = softmax (R.S i) (fun j => score g.a1 g.a2 g.a31 g.a32 g.a4 g.τ
      (pi0 (F.hQ i)) (pi0 (F.hK j)) (expJ (F.hQ i)) (expJ (F.hK j))) j) ∧
    (∀ i x, G i x = ctxG B g.gδ g.gs g.gu (expJ (F.hQ i))
      (∑ j ∈ R.S i, α i j • expJ (F.hK j)) x) ∧
    F.out B S₀ g R 1 i = yt + g.gd • G i (S₀.Q (σ - S₀.d ((G i).symm yt))) := by
  refine ⟨fun i j => rfl, fun i x => rfl, ?_⟩
  have h : ∀ j, S₀.d ((1 : ι → ι → F4) i j (S₀.Q (F.σ j))) = F.σ j := fun j =>
    S₀.d_Q (F.σ j)
  have hE : ∀ i j x, F.E B g R 1 i j x = F.G B g R 1 i (GamJet g.c1 g.c26 g.c52
      (pi0 (F.hQ i) ⊗ₜ pi0 (F.hK j)) (Ohat g.γ₂₇₃ g.γ₃₂₄ (expJ (F.hQ i)) (expJ (F.hK j))
        ((F.G B g R 1 j).symm x))) := fun i j x => rfl
  have hw : F.wtri B g R 1 i = ∑ t ∈ R.T i, R.ν i t.1 t.2 •
      (F.E B g R 1 i t.2 (g.gρ • F.pdata t.2 + g.gF • F.plearned t.2) -
        F.E B g R 1 i t.1 (F.E B g R 1 t.1 t.2 (g.gρ • F.pdata t.2 + g.gF • F.plearned t.2))) :=
    rfl
  simp only [← hE]
  rw [← hw, Fields.out, Fields.target, Fields.agg, DefectInterface.gate]
  simp only [h, DefectInterface.gauge_d, DefectInterface.gauge_Q]

/-! ### Changes of frame -/

section gauge

variable {B} (hB : IsLogChart B) (h : ι → F4) (ρ : ι → D →ₗ[ℝ] D)

/-- The comparators after the frame changes `h_i`. -/
noncomputable def moveR (i j : ι) : F4 := h i * r i j * (h j)⁻¹

/-- The fields after the frame changes `h_i`; the defect targets change by `ρ_i`. -/
noncomputable def Fields.move : Fields ι D where
  hQ i := h i (F.hQ i)
  hK i := h i (F.hK i)
  w i := h i (F.w i)
  σ i := ρ i (F.σ i)
  pdata i := h i (F.pdata i)
  plearned i := h i (F.plearned i)

lemma moveR_apply (i j : ι) (x : J) : moveR r h i j (h j x) = h i (r i j x) := by
  rw [moveR, F4.mul_apply, F4.mul_apply, F4.inv_apply]

lemma move_u (i : ι) : (F.move h ρ).u i = F4.onV (h i) (F.u i) := F4.pi0_map _ _

lemma move_q (i : ι) : (F.move h ρ).q i = h i (F.q i) := expJ_map _ _

lemma move_κ (i j : ι) : (F.move h ρ).κ (moveR r h) i j = h i (F.κ r i j) := by
  change moveR r h i j (expJ (h j (F.hK j))) = _
  rw [expJ_map, moveR_apply]; rfl

lemma move_v (i j : ι) : (F.move h ρ).v (moveR r h) i j = F4.onV (h i) (F.v r i j) := by
  refine Subtype.ext ?_
  change moveR r h i j (pi0 (h j (F.hK j)) : J) = h i (r i j (pi0 (F.hK j) : J))
  rw [F4.pi0_map, F4.coe_onV, moveR_apply]

lemma move_α (i j : ι) : (F.move h ρ).α g R (moveR r h) i j = F.α g R r i j := by
  have h1 : (F.move h ρ).s g (moveR r h) i = F.s g r i := funext fun j => by
    rw [Fields.s, Fields.s, move_u, move_v, move_q, move_κ, score_map]
  rw [Fields.α, Fields.α, h1]

lemma move_K (i : ι) : (F.move h ρ).K g R (moveR r h) i = h i (F.K g R r i) := by
  rw [Fields.K, Fields.K, F4.map_sum]
  exact sum_congr rfl fun j _ => by rw [move_α, move_κ, F4.map_smul]

/-- `B_ij ↦ h_i B_ij h_j⁻¹`. -/
lemma move_edge (i j : ι) (x : J) :
    (F.move h ρ).edge g (moveR r h) i j (h j x) = h i (F.edge g r i j x) := by
  change GamJet _ _ _ _ (Ohat _ _ _ _ (moveR r h i j (h j x))) = _
  rw [move_u, move_v, move_q, move_κ, moveR_apply, Ohat_map, GamJet_map]; rfl

include hB

lemma move_G (i : ι) (x : J) :
    (F.move h ρ).G B g R (moveR r h) i (h i x) = h i (F.G B g R r i x) := by
  rw [Fields.G, Fields.G, move_q, move_K, ctxE_apply, ctxG_map hB]; rfl

lemma move_G_symm (i : ι) (x : J) :
    ((F.move h ρ).G B g R (moveR r h) i).symm (h i x) = h i ((F.G B g R r i).symm x) := by
  rw [LinearEquiv.symm_apply_eq, move_G g R r F hB, LinearEquiv.apply_symm_apply]

/-- `E_ij ↦ h_i E_ij h_j⁻¹`. -/
lemma move_E (i j : ι) (x : J) :
    (F.move h ρ).E B g R (moveR r h) i j (h j x) = h i (F.E B g R r i j x) := by
  rw [Fields.E, Fields.E, gaugedEdge_apply, gaugedEdge_apply, move_G_symm g R r F hB, move_edge,
    move_G g R r F hB]

lemma move_wtri (i : ι) :
    (F.move h ρ).wtri B g R (moveR r h) i = h i (F.wtri B g R r i) := by
  rw [Fields.wtri, Fields.wtri, F4.map_sum]
  refine sum_congr rfl fun t _ => ?_
  have e : g.gρ • (F.move h ρ).pdata t.2 + g.gF • (F.move h ρ).plearned t.2 =
      h t.2 (g.gρ • F.pdata t.2 + g.gF • F.plearned t.2) := by
    rw [F4.map_add, F4.map_smul, F4.map_smul]; rfl
  rw [e, F4.map_smul, Fields.curv, Fields.curv, LinearMap.sub_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, move_E g R r F hB, move_E g R r F hB,
    move_E g R r F hB, F4.map_sub]

lemma move_agg (i : ι) : (F.move h ρ).agg B g R (moveR r h) i = h i (F.agg B g R r i) := by
  rw [Fields.agg, Fields.agg, F4.map_add, F4.map_sum, move_wtri g R r F hB]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [move_α, F4.map_smul]
  exact congrArg _ (move_E g R r F hB h ρ i j (F.w j))

variable (hd : ∀ i x, S₀.d (h i x) = ρ i (S₀.d x)) (hQ : ∀ i σ, S₀.Q (ρ i σ) = h i (S₀.Q σ))

include hd hQ

/-- The output of the block changes by `h_i` if the interface is equivariant under the frame
changes. -/
theorem move_out (i : ι) :
    (F.move h ρ).out B S₀ g R (moveR r h) i = h i (F.out B S₀ g R r i) := by
  have h1 : (F.move h ρ).target B S₀ g R (moveR r h) i = ρ i (F.target B S₀ g R r i) := by
    rw [Fields.target, Fields.target, map_add, map_sum, move_wtri g R r F hB,
      DefectInterface.gauge_d, DefectInterface.gauge_d, move_G_symm g R r F hB, hd]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    change _ • S₀.d (moveR r h i j (S₀.Q (ρ j (F.σ j)))) = _
    rw [move_α, hQ, moveR_apply, hd, map_smul]
  rw [Fields.out, Fields.out, DefectInterface.gate, DefectInterface.gate, h1,
    move_agg g R r F hB, DefectInterface.gauge_d, DefectInterface.gauge_d,
    move_G_symm g R r F hB, hd, ← map_sub, DefectInterface.gauge_Q, DefectInterface.gauge_Q, hQ,
    move_G g R r F hB, F4.map_add, F4.map_smul]

end gauge

end block

end AlbertEdgeTransport
