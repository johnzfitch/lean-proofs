/-
Sections 6.13 and 7.1 of "Exactly Three Channels Generate F₄-Equivariant Pair Transport": Theorem
6.31 (the canonical fixed-frame block) and Proposition 7.1 (the associated-bundle block).

The group `Spin(8)` of the paper is the stabilizer of the Jordan frame in `F₄`, that is the group of
the automorphisms that fix every `e_i`; it is used here in this form. The equivariance statements
follow from the transformation laws of `Block.lean`; the curvature and the certificates from the
general statements on vertex gauges and defect interfaces in `Defect.lean`; the statement on the
mixed derivative from the expansion of the jet edge and Theorem 6.22.
-/
import AlbertEdgeTransport.Block

namespace AlbertEdgeTransport

open AlbertPairChannels
open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X tr
open Finset AlbertPairChannels.J TensorProduct
open Representation (IntertwiningMap)
open scoped RealInnerProductSpace

/-! ### The equivariance of the reference interfaces -/

section interface

variable {e : Fin 3 → J} (he : IsFrame e) {h : F4} (hh : ∀ i, h (e i) = e i)

lemma peirce1_map (h : F4) (p x : J) : peirce1 (h p) (h x) = h (peirce1 p x) := F4.P_map h p x

lemma peirceHalf_map (h : F4) (p x : J) : peirceHalf (h p) (h x) = h (peirceHalf p x) := by
  change (4 : ℝ) • (h p * h x - h p * (h p * h x)) = h ((4 : ℝ) • (p * x - p * (p * x)))
  simp only [F4.map_smul, F4.map_sub, F4.map_mul]

include hh

/-- An automorphism that fixes the frame acts on `E_off`. -/
noncomputable def offAct : Eoff e →ₗ[ℝ] Eoff e :=
  h.1.toLinearMap.restrict fun x hx => by
    rw [mem_Eoff] at hx ⊢
    intro a
    have h1 := peirce1_map h (e a) x
    rw [hh a, hx a, F4.map_zero] at h1
    exact h1

/-- An automorphism that fixes the frame acts on the Peirce space `S_a = J_{1/2}(e_a)`. -/
noncomputable def viewAct (a : Fin 3) : Jh (e a) →ₗ[ℝ] Jh (e a) :=
  h.1.toLinearMap.restrict fun x hx => by
    have h1 := half_of_mem (he.idem a) hx
    have h2 := peirceHalf_map h (e a) x
    rw [hh a, h1] at h2
    change h x ∈ Jh (e a)
    rw [← h2]
    exact half_mem (he.idem a) _

omit he in
/-- The strict interface and the Peirce view interfaces are equivariant under the stabilizer of the
frame. -/
theorem interface_equivariant (he : IsFrame e) :
    ((∀ x, (strictInterface he).d (h x) = offAct hh ((strictInterface he).d x)) ∧
      ∀ σ, (strictInterface he).Q (offAct hh σ) = h ((strictInterface he).Q σ)) ∧
    ∀ a, (∀ x, (peirceInterface he a).d (h x) = viewAct he hh a ((peirceInterface he a).d x)) ∧
      ∀ σ, (peirceInterface he a).Q (viewAct he hh a σ) = h ((peirceInterface he a).Q σ) := by
  refine ⟨⟨fun x => Subtype.ext ?_, fun σ => rfl⟩, fun a => ⟨fun x => Subtype.ext ?_, fun σ => rfl⟩⟩
  · change (offProj he (h x) : J) = h (offProj he x : J)
    rw [coe_offProj, coe_offProj, F4.map_sub, F4.map_sum]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    have h1 := peirce1_map h (e a) x
    rwa [hh a] at h1
  · change peirceHalf (e a) (h x) = h (peirceHalf (e a) x)
    have h1 := peirceHalf_map h (e a) x
    rwa [hh a] at h1

end interface

section block

variable {ι D : Type*} [AddCommGroup D] [Module ℝ D] {B : Set (J →L[ℝ] J)} (hB : IsLogChart B)
  (S₀ : DefectInterface ℝ J D) (g : Gates) (R : Routing ι) (r : ι → ι → F4) (F : Fields ι D)

/-! ### Theorem 6.31 (1) and Proposition 7.1 -/

/-- The output of the block changes by `h` if all fields change by one automorphism `h` and the
reference interface is equivariant under `h`, with the action `ρ` on the defects. -/
theorem block_equivariant (h : F4) (ρ : D →ₗ[ℝ] D) (hB : IsLogChart B)
    (hd : ∀ x, S₀.d (h x) = ρ (S₀.d x)) (hQ : ∀ σ, S₀.Q (ρ σ) = h (S₀.Q σ)) (i : ι) :
    (F.move (fun _ => h) (fun _ => ρ)).out B S₀ g R 1 i = h (F.out B S₀ g R 1 i) := by
  have h1 : moveR 1 (fun _ : ι => h) = 1 := by
    funext i j
    change h * 1 * h⁻¹ = 1
    rw [mul_one, mul_inv_cancel]
  have h2 := move_out S₀ g R 1 F hB (fun _ => h) (fun _ => ρ) (fun _ => hd) (fun _ => hQ) i
  rwa [h1] at h2

include hB in
omit [AddCommGroup D] [Module ℝ D] in
/-- **Theorem 6.31 (1)**: the canonical fixed-frame block is equivariant under the stabilizer
`Spin(8)` of the frame, for the strict interface and for the interface of one Peirce view: if all
fields (with the defect targets) change by `h`, so does the output. -/
theorem block_spin_equivariant {e : Fin 3 → J} (he : IsFrame e) {h : F4}
    (hh : ∀ i, h (e i) = e i) :
    (∀ (F : Fields ι (Eoff e)) (i : ι),
      (F.move (fun _ => h) (fun _ => offAct hh)).out B (strictInterface he) g R 1 i =
        h (F.out B (strictInterface he) g R 1 i)) ∧
    ∀ (a : Fin 3) (F : Fields ι (Jh (e a))) (i : ι),
      (F.move (fun _ => h) (fun _ => viewAct he hh a)).out B (peirceInterface he a) g R 1 i =
        h (F.out B (peirceInterface he a) g R 1 i) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := interface_equivariant hh he
  exact ⟨fun F i => block_equivariant _ g R F h _ hB h1 h2 i,
    fun a F i => block_equivariant _ g R F h _ hB (h3 a).1 (h3 a).2 i⟩

/-- **Proposition 7.1.** Let the comparators change by `r_ij ↦ h_i⁻¹ r_ij h_j` and all fields by
`h_i⁻¹`, for arbitrary `h_i` in `F₄`, and the defect targets by linear maps `ρ_i` of the defect
space. Then `B_ij ↦ h_i⁻¹ B_ij h_j` and `E_ij ↦ h_i⁻¹ E_ij h_j`. If moreover the reference interface
is equivariant, that is `d₀ h_i⁻¹ = ρ_i d₀` and `Q₀ ρ_i = h_i⁻¹ Q₀`, then the transported targets
`σ_(j→i) = d₀ r_ij Q₀ σ_j` change by `ρ_i` and the output of the receiver `i` changes by `h_i⁻¹`.
For `h_i` in `Spin(8)` the interfaces of the paper have this property
(`associated_bundle_spin`). -/
theorem associated_bundle_block (hB : IsLogChart B) (h : ι → F4) (ρ : ι → D →ₗ[ℝ] D) :
    let r' : ι → ι → F4 := fun i j => (h i)⁻¹ * r i j * h j
    let F' := F.move (fun i => (h i)⁻¹) ρ
    (∀ i j x, F'.edge g r' i j x = (h i)⁻¹ (F.edge g r i j (h j x))) ∧
    (∀ i j x, F'.E B g R r' i j x = (h i)⁻¹ (F.E B g R r i j (h j x))) ∧
    ((∀ i x, S₀.d ((h i)⁻¹ x) = ρ i (S₀.d x)) → (∀ i σ, S₀.Q (ρ i σ) = (h i)⁻¹ (S₀.Q σ)) →
      (∀ i j, S₀.d (r' i j (S₀.Q (F'.σ j))) = ρ i (S₀.d (r i j (S₀.Q (F.σ j))))) ∧
      ∀ i, F'.out B S₀ g R r' i = (h i)⁻¹ (F.out B S₀ g R r i)) := by
  intro r' F'
  have h1 : moveR r (fun i => (h i)⁻¹) = r' := by
    funext i j
    change (h i)⁻¹ * r i j * ((h j)⁻¹)⁻¹ = _
    rw [inv_inv]
  refine ⟨fun i j x => ?_, fun i j x => ?_, fun hd hQ => ⟨fun i j => ?_, fun i => ?_⟩⟩
  · have h2 := move_edge g r F (fun i => (h i)⁻¹) ρ i j (h j x)
    rwa [h1, F4.inv_apply] at h2
  · have h2 := move_E g R r F hB (fun i => (h i)⁻¹) ρ i j (h j x)
    rwa [h1, F4.inv_apply] at h2
  · change S₀.d (r' i j (S₀.Q (ρ j (F.σ j)))) = _
    rw [hQ, ← hd, ← h1, moveR_apply r (fun i => (h i)⁻¹)]
  · have h2 := move_out S₀ g R r F hB (fun i => (h i)⁻¹) ρ hd hQ i
    rwa [h1] at h2

/-- The inverse of an automorphism that fixes the frame fixes the frame. -/
lemma inv_fix {e : Fin 3 → J} {h : F4} (hh : ∀ a, h (e a) = e a) (a : Fin 3) :
    h⁻¹ (e a) = e a := by
  conv_lhs => rw [← hh a]
  exact F4.inv_apply h _

include hB in
omit [AddCommGroup D] [Module ℝ D] in
/-- **Proposition 7.1** for frame changes `h_i` in the stabilizer `Spin(8)` of the reference frame,
with the strict interface and with the interface of one Peirce view: the output of the receiver `i`
changes by `h_i⁻¹`. There is no hypothesis on the interface. -/
theorem associated_bundle_spin {e : Fin 3 → J} (he : IsFrame e) (h : ι → F4)
    (hh : ∀ i a, h i (e a) = e a) :
    (∀ (F : Fields ι (Eoff e)) (i : ι),
      (F.move (fun i => (h i)⁻¹) (fun i => offAct (inv_fix (hh i)))).out B (strictInterface he) g R
        (fun i j => (h i)⁻¹ * r i j * h j) i = (h i)⁻¹ (F.out B (strictInterface he) g R r i)) ∧
    ∀ (a : Fin 3) (F : Fields ι (Jh (e a))) (i : ι),
      (F.move (fun i => (h i)⁻¹) (fun i => viewAct he (inv_fix (hh i)) a)).out B
        (peirceInterface he a) g R (fun i j => (h i)⁻¹ * r i j * h j) i =
          (h i)⁻¹ (F.out B (peirceInterface he a) g R r i) :=
  ⟨fun F i => ((associated_bundle_block (strictInterface he) g R r F hB h _).2.2
      (fun i => (interface_equivariant (inv_fix (hh i)) he).1.1)
      (fun i => (interface_equivariant (inv_fix (hh i)) he).1.2)).2 i,
    fun a F i => ((associated_bundle_block (peirceInterface he a) g R r F hB h _).2.2
      (fun i => ((interface_equivariant (inv_fix (hh i)) he).2 a).1)
      (fun i => ((interface_equivariant (inv_fix (hh i)) he).2 a).2)).2 i⟩

/-! ### Theorem 6.31 (2) -/

section relabel

variable (π : Equiv.Perm ι)

/-- The routing after relabeling the tokens by `π`. -/
def Routing.relabel : Routing ι where
  S i := (R.S (π.symm i)).map π.toEmbedding
  T i := (R.T (π.symm i)).map (π.prodCongr π).toEmbedding
  ν i j k := R.ν (π.symm i) (π.symm j) (π.symm k)

/-- The fields after relabeling the tokens by `π`. -/
def Fields.relabel : Fields ι D where
  hQ i := F.hQ (π.symm i)
  hK i := F.hK (π.symm i)
  w i := F.w (π.symm i)
  σ i := F.σ (π.symm i)
  pdata i := F.pdata (π.symm i)
  plearned i := F.plearned (π.symm i)

/-- The comparators after relabeling the tokens by `π`. -/
def relabelR (i j : ι) : F4 := r (π.symm i) (π.symm j)

omit [AddCommGroup D] [Module ℝ D] in
lemma relabel_sum {M : Type*} [AddCommMonoid M] (f : ι → M) (i : ι) :
    ∑ j ∈ (R.relabel π).S (π i), f j = ∑ j ∈ R.S i, f (π j) := by
  simp only [Routing.relabel, Equiv.symm_apply_apply, sum_map, Equiv.coe_toEmbedding]

omit [AddCommGroup D] [Module ℝ D] in
lemma relabel_α (i j : ι) :
    (F.relabel π).α g (R.relabel π) (relabelR r π) (π i) (π j) = F.α g R r i j := by
  have h1 : (F.relabel π).s g (relabelR r π) (π i) = fun k => F.s g r i (π.symm k) := by
    funext k
    simp only [Fields.s, Fields.u, Fields.v, Fields.q, Fields.κ, Fields.relabel, relabelR,
      Equiv.symm_apply_apply]
  rw [Fields.α, h1]
  simp only [Routing.relabel, Equiv.symm_apply_apply]
  exact softmax_relabel π (R.S i) (F.s g r i) j

omit [AddCommGroup D] [Module ℝ D] in
lemma relabel_G (B : Set (J →L[ℝ] J)) (i : ι) :
    (F.relabel π).G B g (R.relabel π) (relabelR r π) (π i) = F.G B g R r i := by
  have h1 : (F.relabel π).K g (R.relabel π) (relabelR r π) (π i) = F.K g R r i := by
    rw [Fields.K, relabel_sum, Fields.K]
    refine sum_congr rfl fun j _ => ?_
    rw [relabel_α]
    simp only [Fields.κ, Fields.relabel, relabelR, Equiv.symm_apply_apply]
  rw [Fields.G, h1]
  simp only [Fields.G, Fields.q, Fields.relabel, Equiv.symm_apply_apply]

omit [AddCommGroup D] [Module ℝ D] in
lemma relabel_E (B : Set (J →L[ℝ] J)) (i j : ι) :
    (F.relabel π).E B g (R.relabel π) (relabelR r π) (π i) (π j) = F.E B g R r i j := by
  have h1 : (F.relabel π).edge g (relabelR r π) (π i) (π j) = F.edge g r i j := by
    simp only [Fields.edge, Fields.edgeC, Fields.u, Fields.v, Fields.q, Fields.κ, Fields.relabel,
      relabelR, Equiv.symm_apply_apply]
  rw [Fields.E, Fields.E, gaugedEdge, gaugedEdge, relabel_G, relabel_G, h1]

omit [AddCommGroup D] [Module ℝ D] in
lemma relabel_wtri (B : Set (J →L[ℝ] J)) (i : ι) :
    (F.relabel π).wtri B g (R.relabel π) (relabelR r π) (π i) = F.wtri B g R r i := by
  have h1 : ∀ f : ι × ι → J, ∑ t ∈ (R.relabel π).T (π i), f t =
      ∑ t ∈ R.T i, f (π t.1, π t.2) := fun f => by
    simp only [Routing.relabel, Equiv.symm_apply_apply, sum_map, Equiv.coe_toEmbedding]; rfl
  rw [Fields.wtri, h1, Fields.wtri]
  refine sum_congr rfl fun t _ => ?_
  simp only [Fields.curv, relabel_E]
  simp only [Routing.relabel, Fields.relabel, Equiv.symm_apply_apply]

/-- Relabeling the tokens in the fields, the comparators and the routing relabels the output. -/
theorem relabel_out (B : Set (J →L[ℝ] J)) (i : ι) :
    (F.relabel π).out B S₀ g (R.relabel π) (relabelR r π) (π i) = F.out B S₀ g R r i := by
  have h1 : (F.relabel π).agg B g (R.relabel π) (relabelR r π) (π i) = F.agg B g R r i := by
    rw [Fields.agg, relabel_sum, relabel_wtri, Fields.agg]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [relabel_α, relabel_E]
    simp only [Fields.relabel, Equiv.symm_apply_apply]
  have h2 : (F.relabel π).target B S₀ g (R.relabel π) (relabelR r π) (π i) =
      F.target B S₀ g R r i := by
    rw [Fields.target, relabel_sum, relabel_wtri, relabel_G, Fields.target]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [relabel_α]
    simp only [Fields.relabel, relabelR, Equiv.symm_apply_apply]
  rw [Fields.out, Fields.out, h1, h2, relabel_G]

/-- **Theorem 6.31 (2)**: the canonical block is equivariant under a permutation `π` of the tokens
that preserves the candidate sets, the routed triples and their weights: relabeling the fields by
`π` relabels the outputs. -/
theorem block_permutation (B : Set (J →L[ℝ] J)) (hS : ∀ i, R.S (π i) = (R.S i).map π.toEmbedding)
    (hT : ∀ i, R.T (π i) = (R.T i).map (π.prodCongr π).toEmbedding)
    (hν : ∀ i j k, R.ν (π i) (π j) (π k) = R.ν i j k) (i : ι) :
    (F.relabel π).out B S₀ g R 1 (π i) = F.out B S₀ g R 1 i := by
  have h1 : R.relabel π = R := by
    obtain ⟨S, T, ν⟩ := R
    simp only at hS hT hν
    have e : (fun i j k => ν (π.symm i) (π.symm j) (π.symm k)) = ν := by
      funext i j k
      rw [← hν]
      simp only [Equiv.apply_symm_apply]
    simp only [Routing.relabel, ← hS, ← hT, Equiv.apply_symm_apply, e]
  have h2 := relabel_out S₀ g R 1 F π B i
  rwa [h1] at h2

end relabel

/-! ### Theorem 6.31 (3): the mixed derivative of the edge -/

omit [AddCommGroup D] [Module ℝ D] in
/-- The edge operator of the canonical block at `h^Q_i = s u`, `h^K_j = t v`. -/
lemma edge_curve (F : ℝ × ℝ → Fields ι D) (i j : ι) (u v : V)
    (hu : ∀ p, (F p).hQ i = p.1 • (u : J)) (hv : ∀ p, (F p).hK j = p.2 • (v : J)) (p : ℝ × ℝ) :
    (F p).edgeC g 1 i j = GamJet g.c1 g.c26 g.c52 ((p.1 • u) ⊗ₜ (p.2 • v)) *
      Ohat g.γ₂₇₃ g.γ₃₂₄ (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J))) := by
  have h1 : (F p).u i = p.1 • u := by rw [Fields.u, hu, map_smul, pi0_coe]
  have h2 : (F p).v 1 i j = p.2 • v := by
    change F4.onV 1 (pi0 ((F p).hK j)) = _
    rw [hv, map_smul, pi0_coe]; rfl
  have h3 : (F p).κ 1 i j = expJ (p.2 • (v : J)) := by rw [← hv]; rfl
  have h4 : (F p).q i = expJ (p.1 • (u : J)) := by rw [← hu]; rfl
  rw [Fields.edgeC, h1, h2, h3, h4]
  exact mul_one _

/-- The mixed derivative at `(e, e)` of the edge operator of the canonical block, before the
compression. -/
lemma jet_edgeC (c1 c26 c52 γ₂₇₃ γ₃₂₄ : ℝ) (u v : V) :
    mix (fun p => GamJet c1 c26 c52 ((p.1 • u) ⊗ₜ (p.2 • v)) *
      Ohat γ₂₇₃ γ₃₂₄ (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J)))) =
      c1 • toC (Biso1 (projR 0 (u ⊗ₜ v))) + c26 • toC (Biso26 (projR 1 (u ⊗ₜ v))) +
        c52 • toC (Biso52 (projR 2 (u ⊗ₜ v))) +
        ext0 (γ₂₇₃ • toV (AO 3 (u ⊗ₜ v)) + γ₃₂₄ • toV (AO 4 (u ⊗ₜ v))) := by
  have h := (jet3_GamJet c1 c26 c52 u v).jet11.mul (jet_Ohat γ₂₇₃ γ₃₂₄ u v)
  rw [one_mul, one_mul, mul_one, add_comm, expo_eq] at h
  have an : AnalyticAt ℝ (fun p : ℝ × ℝ => GamJet c1 c26 c52 ((p.1 • u) ⊗ₜ (p.2 • v))) 0 := by
    simp only [GamJet_eq, expo_tmul]
    exact (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp
      ((analyticAt_fst.mul analyticAt_snd).smul analyticAt_const)
  exact h.mix_eq (an.mul (an_Ohat γ₂₇₃ γ₃₂₄ u v))

omit [AddCommGroup D] [Module ℝ D] in
/-- **Theorem 6.31 (3)**: let the fields depend on `(s, t)` with `h^Q_i = s u` and `h^K_j = t v`,
`u, v` in `V`. The mixed derivative at the origin of the edge operator `B_ij` of the canonical
block, compressed to `V`, has the coefficients of Theorem 6.22 in the five-channel bank. -/
theorem block_jet (F : ℝ × ℝ → Fields ι D) (i j : ι) (u v z : V)
    (hu : ∀ p, (F p).hQ i = p.1 • (u : J)) (hv : ∀ p, (F p).hK j = p.2 • (v : J)) :
    pi0 (mix (fun p => (F p).edgeC g 1 i j) (z : J)) =
      (g.c1 * √(26 / 27)) • AR 0 (projR 0 (u ⊗ₜ v) ⊗ₜ z) +
      (g.c26 * (√7 / 3)) • AR 1 (projR 1 (u ⊗ₜ v) ⊗ₜ z) +
      (-g.c52) • AR 2 (projR 2 (u ⊗ₜ v) ⊗ₜ z) + g.γ₂₇₃ • AR 3 (projR 3 (u ⊗ₜ v) ⊗ₜ z) +
      g.γ₃₂₄ • AR 4 (projR 4 (u ⊗ₜ v) ⊗ₜ z) := by
  simp only [edge_curve g F i j u v hu hv]
  rw [jet_edgeC, coefficients_of_jet]

omit [AddCommGroup D] [Module ℝ D] in
/-- **Theorem 6.31 (3)**, the completeness: every equivariant linear map from `(V ⊗ V) ⊗ V` to `V`
is the compressed mixed derivative of the edge operator for exactly one choice of the five gates
`(c₁, c₂₆, c₅₂, γ₂₇₃, γ₃₂₄)`; the other gates and the indices play no role. -/
theorem block_jet_complete (F : V → V → ℝ × ℝ → Fields ι D) (i j : ι)
    (hu : ∀ u v p, (F u v p).hQ i = p.1 • (u : J)) (hv : ∀ u v p, (F u v p).hK j = p.2 • (v : J))
    (Ψ : IntertwiningMap (rhoVV.tprod rhoV) rhoV) :
    ∃! c : Fin 5 → ℝ, ∀ u v z : V, Ψ ((u ⊗ₜ v) ⊗ₜ z) =
      pi0 (mix (fun p => (F u v p).edgeC { g with
        c1 := c 0, c26 := c 1, c52 := c 2, γ₂₇₃ := c 3, γ₃₂₄ := c 4 } 1 i j) (z : J)) := by
  have h : ∀ (c : Fin 5 → ℝ) (u v : V), mix (fun p => (F u v p).edgeC { g with
      c1 := c 0, c26 := c 1, c52 := c 2, γ₂₇₃ := c 3, γ₃₂₄ := c 4 } 1 i j) =
      c 0 • toC (Biso1 (projR 0 (u ⊗ₜ v))) + c 1 • toC (Biso26 (projR 1 (u ⊗ₜ v))) +
        c 2 • toC (Biso52 (projR 2 (u ⊗ₜ v))) +
        ext0 (c 3 • toV (AO 3 (u ⊗ₜ v)) + c 4 • toV (AO 4 (u ⊗ₜ v))) := fun c u v => by
    simp only [edge_curve _ (F u v) i j u v (hu u v) (hv u v)]
    exact jet_edgeC _ _ _ _ _ u v
  simp only [h]
  exact complete_of_jet Ψ

/-! ### Theorem 6.31 (4) and (5) -/

omit [AddCommGroup D] [Module ℝ D] in
lemma edge_isUnit (i j : ι) : IsUnit (F.edgeC g r i j) := by
  have h1 : ∀ θ, IsUnit (GamJet g.c1 g.c26 g.c52 θ) := fun θ =>
    ⟨⟨_, _, (expU (expo g.c1 g.c26 g.c52 θ)).3, (expU (expo g.c1 g.c26 g.c52 θ)).4⟩,
      (GamJet_eq _ _ _ _).symm⟩
  have h2 : IsUnit (F4.toCLM (r i j)) := (F4.toU (r i j)).isUnit
  exact ((h1 _).mul (offStructure_action _ _ _ _).2.2.1).mul h2

omit [AddCommGroup D] [Module ℝ D] in
/-- **Theorem 6.31 (4)**: the edge operators `B_ij` are invertible, and the curvature and the
holonomy of the complete edge family are conjugate by the context gauges to those of the ungauged
one: `F^E_ijk = G_i F^B_ijk G_k⁻¹` and `H^E_ijk = G_i H^B_ijk G_i⁻¹`, with
`F_ijk = E_ik - E_ij E_jk` and `H_ijk = E_ij E_jk E_ik⁻¹`. -/
theorem block_curvature (B : Set (J →L[ℝ] J)) :
    (∀ i j k, F.curv B g R r i j k = (F.G B g R r i).toLinearMap ∘ₗ
      (F.edge g r i k - F.edge g r i j ∘ₗ F.edge g r j k) ∘ₗ
        (F.G B g R r k).symm.toLinearMap) ∧
    ∃ B' E' : ι → ι → J ≃ₗ[ℝ] J, (∀ i j, (B' i j).toLinearMap = F.edge g r i j) ∧
      (∀ i j, (E' i j).toLinearMap = F.E B g R r i j) ∧
      ∀ i j k, E' i j * E' j k * (E' i k)⁻¹ =
        F.G B g R r i * (B' i j * B' j k * (B' i k)⁻¹) * (F.G B g R r i)⁻¹ := by
  refine ⟨fun i j k => gaugedEdge_curvature _ _ i j k, ?_⟩
  choose U hU using fun i j => edge_isUnit g r F i j
  let B' : ι → ι → J ≃ₗ[ℝ] J := fun i j => LinearEquiv.ofLinearMap (F.edge g r i j)
    ((U i j)⁻¹).1.toLinearMap
    (LinearMap.ext fun x => by
      rw [Fields.edge, ← hU]; exact DFunLike.congr_fun (U i j).mul_inv x)
    (LinearMap.ext fun x => by
      rw [Fields.edge, ← hU]; exact DFunLike.congr_fun (U i j).inv_mul x)
  exact ⟨B', fun i j => F.G B g R r i * B' i j * (F.G B g R r j)⁻¹, fun i j => rfl,
    fun i j => rfl, fun i j k => gaugedEdge_holonomy B' _ i j k⟩

/-- **Theorem 6.31 (5)**: if the ungauged edge operators satisfy `d₀ B_ij = R_ij d₀`, then
`d_i E_ij = R_ij d_j` for the interfaces carried by the context gauges. If moreover every routed
source payload is closed, `d_j w_j = σ_j`, then the aggregate of the messages is closed at
`∑_j α_ij R_ij σ_j`, and closing it there does not change it. -/
theorem block_certificates (B : Set (J →L[ℝ] J)) (Rm : ι → ι → D →ₗ[ℝ] D)
    (h : ∀ i j, S₀.d ∘ₗ F.edge g r i j = Rm i j ∘ₗ S₀.d) :
    (∀ i j, (S₀.gauge (F.G B g R r i)).d ∘ₗ F.E B g R r i j =
      Rm i j ∘ₗ (S₀.gauge (F.G B g R r j)).d) ∧
    ∀ i, (∀ j ∈ R.S i, (S₀.gauge (F.G B g R r j)).d (F.w j) = F.σ j) →
      let p := ∑ j ∈ R.S i, F.α g R r i j • F.E B g R r i j (F.w j)
      let σR := ∑ j ∈ R.S i, F.α g R r i j • Rm i j (F.σ j)
      (S₀.gauge (F.G B g R r i)).d p = σR ∧ (S₀.gauge (F.G B g R r i)).close σR p = p := by
  refine ⟨(S₀.gauge_interface (F.G B g R r)).2.2 (F.edge g r) Rm h, fun i hw => ?_⟩
  exact S₀.certificate_transport (F.G B g R r) (F.edge g r) Rm h (R.S i) (F.α g R r) F.w F.σ hw i

/-! ### The zero-gate limit -/

/-- **Theorem 6.31**, the last claim. With the pair transport gates, the off-structure gates, the
context gates, the probe gates of the triangle branch and the closure gate zero, the score
coefficients `(1, 0, 0, 0, 0)` and the temperature `√26`, the context gauges are the identity, the
triangle payload is zero, and the output is
`y_i = ∑_j softmax_j(⟨u_i, v_j⟩/√26) w_j`: scaled dot-product attention with the linear encodings
`u_i = Π_V h^Q_i`, `v_j = Π_V h^K_j`. -/
theorem block_zero_gate (B : Set (J →L[ℝ] J)) (h : g = ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, √26,
    0, 0, 0⟩) (i : ι) :
    F.G B g R 1 i = LinearEquiv.refl ℝ J ∧ F.wtri B g R 1 i = 0 ∧
    F.out B S₀ g R 1 i = ∑ j ∈ R.S i,
      softmax (R.S i) (fun j => ⟪pi0 (F.hQ i), pi0 (F.hK j)⟫ / √26) j • F.w j := by
  subst h
  have hG : ∀ i, F.G B ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, √26, 0, 0, 0⟩ R 1 i =
      LinearEquiv.refl ℝ J := fun i => ctxE_zero _ _
  have hO : ∀ q k : J, Ohat 0 0 q k = 1 := fun q k => by
    rw [Ohat, Oo, zero_smul, zero_smul, NormedSpace.exp_zero, one_mul, hat_one]
  have hE : ∀ i j x, F.E B ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, √26, 0, 0, 0⟩ R 1 i j x = x := by
    intro i j x
    rw [Fields.E, gaugedEdge_apply, hG, hG]
    change GamJet 0 0 0 _ (Ohat 0 0 _ _ (F4.toCLM 1 x)) = x
    rw [hO, GamJet, zero_smul, zero_smul, zero_smul, add_zero, add_zero, NormedSpace.exp_zero]
    rfl
  have hw : F.wtri B ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, √26, 0, 0, 0⟩ R 1 i = 0 := by
    rw [Fields.wtri]
    refine sum_eq_zero fun t _ => ?_
    simp only [zero_smul, add_zero, map_zero, smul_zero]
  have hs : F.s ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, √26, 0, 0, 0⟩ 1 i =
      fun j => ⟪pi0 (F.hQ i), pi0 (F.hK j)⟫ / √26 := by
    funext j
    simp only [Fields.s, score, one_mul, zero_mul, add_zero]
    rfl
  refine ⟨hG i, hw, ?_⟩
  rw [Fields.out, (DefectInterface.gate_endpoints _ _ _).1, Fields.agg, hw, add_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [hE, Fields.α, hs]

end block

end AlbertEdgeTransport
