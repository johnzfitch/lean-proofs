/-
"The Albert-Griess Carrier", Section 2, the second half of (10), and the right inverse `ι` used in
the proof of Theorem 4.2.

A linear map `G : M ⊗ V → 𝔣₄` has a transpose `M → 𝔣₄ ⊗ V`, and one is equivariant if the other is.
The transpose `Φ` of `φ : 273 ⊗ V → 𝔣₄` is an isomorphism of the `273` in `Λ²V` onto the channel
`273` of `𝔣₄ ⊗ V`: its composition with `q` is zero by a contraction (`q_transp_JacL`), and the
channel `1053` is too large. This gives

  `Hom_{F₄}(273 ⊗ V, 𝔣₄) = ℝ φ`,  `Hom_{F₄}(273, 𝔣₄ ⊗ V) = ℝ Φ`,  `Hom_{F₄}(𝔣₄, 𝔣₄) = ℝ`.
-/
import AlbertCarrier.HomSpaces

namespace AlbertCarrier

noncomputable section

open WeightFourDatum WeightFourDatum.Albert Representation
open Module (finrank)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The transpose -/

section Transpose

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- An orthonormal basis of the Albert algebra. -/
abbrev eJ : OrthonormalBasis Idx ℝ Albert := unitBasis Oct.stdBasis

/-- The transpose `M → 𝔣₄ ⊗ V` of a linear map `M ⊗ V → 𝔣₄`; see `inner_transp`. -/
def transp (G : M ⊗[ℝ] V →ₗ[ℝ] f4) : M →ₗ[ℝ] T :=
  ∑ i, (TensorProduct.mk ℝ f4 V).flip (traceless (eJ i)) ∘ₗ G ∘ₗ
    (TensorProduct.mk ℝ M V).flip (traceless (eJ i))

lemma transp_apply (G : M ⊗[ℝ] V →ₗ[ℝ] f4) (u : M) :
    transp G u = ∑ i, G (u ⊗ₜ[ℝ] traceless (eJ i)) ⊗ₜ[ℝ] traceless (eJ i) := by
  rw [transp, LinearMap.sum_apply]; rfl

lemma sum_inner_traceless (c : V) :
    ∑ i, (inner ℝ (traceless (eJ i)) c : ℝ) • traceless (eJ i) = c := by
  have h : ∀ i, (inner ℝ (traceless (eJ i)) c : ℝ) = inner ℝ (c : Albert) (eJ i) := fun i => by
    have h1 : (inner ℝ (1 : Albert) (c : Albert) : ℝ) = 0 := by rw [inner_one]; exact c.2
    rw [Submodule.coe_inner, coe_traceless, inner_sub_left, inner_smul_left, h1, mul_zero, sub_zero,
      real_inner_comm]
  simp only [h, ← map_smul, ← map_sum]
  rw [sum_inner_smul]
  refine Subtype.ext ?_
  rw [coe_traceless, show tr (c : Albert) = 0 from c.2, mul_zero, zero_smul, sub_zero]

/-- `⟨Gᵗ u, X ⊗ c⟩ = ⟨G(u ⊗ c), X⟩`. -/
lemma inner_transp (G : M ⊗[ℝ] V →ₗ[ℝ] f4) (u : M) (X : f4) (c : V) :
    (inner ℝ (transp G u) (X ⊗ₜ[ℝ] c) : ℝ) = inner ℝ (G (u ⊗ₜ[ℝ] c)) X := by
  conv_rhs => rw [← sum_inner_traceless c, TensorProduct.tmul_sum, map_sum, sum_inner]
  rw [transp_apply, sum_inner]
  exact Finset.sum_congr rfl fun i _ => by
    rw [TensorProduct.inner_tmul, TensorProduct.tmul_smul, map_smul, real_inner_smul_left, mul_comm]

lemma transp_injective {G G' : M ⊗[ℝ] V →ₗ[ℝ] f4} (h : transp G = transp G') : G = G' :=
  TensorProduct.ext' fun u c => ext_inner_right ℝ fun X => by
    rw [← inner_transp, ← inner_transp, h]

lemma transp_smul (r : ℝ) (G : M ⊗[ℝ] V →ₗ[ℝ] f4) : transp (r • G) = r • transp G := by
  refine LinearMap.ext fun u => ?_
  simp only [transp_apply, LinearMap.smul_apply, Finset.smul_sum, TensorProduct.smul_tmul']

/-- The transpose of an equivariant map is equivariant. -/
def transpMap {ρ : Representation ℝ F4 M} (G : (ρ.tprod F4.onV).IntertwiningMap F4.onF) :
    ρ.IntertwiningMap F4.onT where
  toLinearMap := transp G.toLinearMap
  isIntertwining' g := LinearMap.ext fun u => TensorProduct.ext_iff_inner_right.2 fun X c => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, inner_transp,
      ← rep_apply_inv F4.onF g X, ← rep_apply_inv F4.onV g c, ← F4.onT_tmul, isometric_onT,
      inner_transp]
    exact (congrArg (fun z => (inner ℝ z (F4.onF g (F4.onF g⁻¹ X)) : ℝ))
      (G.isIntertwining _ _ g (u ⊗ₜ[ℝ] F4.onV g⁻¹ c))).trans (isometric_onF g _ _)

end Transpose

/-! ### The transpose of `φ` -/

/-- The contraction `∑ᵢ ℰ(a, b, eᵢ) eᵢ = 0`. -/
lemma q_transp_JacL (x : ⋀[ℝ]^2 V) : q (transp JacL x) = 0 := by
  suffices h : q ∘ₗ transp JacL = 0 from LinearMap.congr_fun h x
  refine wedge2_ext fun a b => Subtype.ext ?_
  have h1 : ∀ (a b : V) i, dd (a : Albert) (vmul b (traceless (eJ i)) : Albert) =
      dd (a : Albert) ((b : Albert) * eJ i) - (3⁻¹ * tr (eJ i)) • dd (a : Albert) b := by
    intro a b i
    rw [dd_vmul, coe_traceless, mul_sub, mul_smul_comm, mul_one, map_sub, map_smul]
  have h2 : ∀ i, ev (Jac a b (traceless (eJ i))) (eJ i) =
      (a : Albert) * (eJ i * (eJ i * b)) - b * (eJ i * (eJ i * a)) -
        (2 * 3⁻¹ : ℝ) • ev (dd (a : Albert) b) (tr (eJ i) • eJ i) := fun i => by
    rw [Jac, h1, h1, dd_swap (a : Albert) b, map_smul]
    simp only [map_sub, map_smul, map_neg, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, ev_dd_apply, mul_comm (b : Albert) (eJ i), mul_comm (a : Albert) (eJ i),
      mul_comm (eJ i * (b : Albert)) (eJ i), mul_comm (eJ i * (a : Albert)) (eJ i),
      mul_comm (eJ i * (b : Albert)) (eJ i * (a : Albert))]
    module
  have h3 : ((q (transp JacL (wedge2 a b)) : V) : Albert) =
      ∑ i, ev (Jac a b (traceless (eJ i))) (eJ i) := by
    rw [transp_apply, map_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [q_tmul, coe_act, ev_traceless, JacL_tmul]
  rw [LinearMap.comp_apply, h3, Finset.sum_congr rfl fun i _ => h2 i]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.smul_sum, ← map_sum]
  rw [sum_tr_smul, ev_one, sum_mul_mul, sum_mul_mul, show tr (a : Albert) = 0 from a.2,
    show tr (b : Albert) = 0 from b.2, mul_zero, zero_smul, add_zero, add_zero, mul_smul_comm,
    mul_smul_comm, mul_comm (b : Albert) a, sub_self, smul_zero, sub_zero]
  rfl

/-- `Φ : 273 → 𝔣₄ ⊗ V`, the transpose of `φ`. -/
def Phi : on273.IntertwiningMap F4.onT := transpMap phi

lemma Phi_apply (u : W273) : Phi u = transp JacL (u : ⋀[ℝ]^2 V) := by
  change transp phi.toLinearMap u = _
  rw [transp_apply, transp_apply]; rfl

lemma q_Phi (u : W273) : q (Phi u) = 0 := by rw [Phi_apply, q_transp_JacL]

/-- An equivariant map with values in a channel of `𝔣₄ ⊗ V` is zero or onto the channel. -/
lemma range_channel {W : Type*} [AddCommGroup W] [Module ℝ W] {ρ : Representation ℝ F4 W}
    {S : Submodule ℝ T} (hS : S = Ch26 ∨ S = Ch273 ∨ S = Ch1053) (f : ρ.IntertwiningMap F4.onT)
    (hf : ∀ x, f x ∈ S) : f = 0 ∨ LinearMap.range f.toLinearMap = S := by
  refine (channel_sub hS (U := LinearMap.range f.toLinearMap) (by rintro _ ⟨x, rfl⟩; exact hf x)
    (by rintro g _ ⟨x, rfl⟩; exact ⟨ρ g x, f.isIntertwining _ _ g x⟩)).imp_left fun h => ?_
  exact IntertwiningMap.ext (LinearMap.range_eq_bot.1 h)

lemma Phi_mem (u : W273) : Phi u ∈ Ch273 := by
  have h1 : Pi26 (Phi u) = 0 := by
    rw [Pi26_eq, LinearMap.smul_apply, qq_apply_eq_zero (q_Phi u), smul_zero]
  have h2 : (PiMap Pi1053 mem_span1053).comp Phi = 0 := by
    refine (range_channel (.inr (.inr rfl)) ((PiMap Pi1053 mem_span1053).comp Phi)
      fun x => isProj_Pi1053.map_mem (Phi x)).resolve_right fun h => ?_
    have h3 := LinearMap.finrank_range_le ((PiMap Pi1053 mem_span1053).comp Phi).toLinearMap
    rw [h, finrank_channels.2.2, finrank_W273] at h3
    omega
  have h3 : Pi1053 (Phi u) = 0 := DFunLike.congr_fun h2 u
  have h4 := Pi_sum (Phi u)
  rw [h1, h3, zero_add, add_zero] at h4
  rw [← h4]
  exact isProj_Pi273.map_mem _

lemma Phi_ne_zero : Phi ≠ 0 := fun h => phi_ne_zero <| by
  refine IntertwiningMap.ext (transp_injective ?_)
  change Phi.toLinearMap = _
  rw [h]
  refine LinearMap.ext fun u => ?_
  rw [transp_apply]
  exact (Finset.sum_eq_zero fun i _ => TensorProduct.zero_tmul _ _).symm

/-- `Φ` maps the `273` in `Λ²V` onto the channel `273` of `𝔣₄ ⊗ V`. -/
theorem range_Phi : LinearMap.range Phi.toLinearMap = Ch273 :=
  (range_channel (.inr (.inl rfl)) Phi Phi_mem).resolve_left Phi_ne_zero

theorem Phi_injective : Function.Injective Phi := by
  have h := LinearMap.finrank_range_add_finrank_ker Phi.toLinearMap
  rw [range_Phi, finrank_channels.2.1, finrank_W273] at h
  exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by omega))

/-- The `273` in `Λ²V` is an irreducible representation of `F₄`. -/
theorem irreducible_273 : on273.IsIrreducible := by
  refine irreducible_top (Module.finrank_pos_iff_exists_ne_zero.1
    (by rw [finrank_W273]; norm_num : 0 < finrank ℝ W273)) fun U hU => ?_
  refine (channel_sub (U := U.map Phi.toLinearMap) (.inr (.inl rfl)) ?_ ?_).imp (fun h => ?_)
    fun h => ?_
  · rintro _ ⟨u, -, rfl⟩; exact Phi_mem u
  · rintro g _ ⟨u, hu, rfl⟩; exact ⟨on273 g u, hU g u hu, Phi.isIntertwining _ _ g u⟩
  · refine (Submodule.eq_bot_iff _).2 fun u hu => Phi_injective ?_
    have h1 : Phi u ∈ U.map Phi.toLinearMap := ⟨u, hu, rfl⟩
    rw [h, Submodule.mem_bot] at h1
    rw [h1, map_zero]
  · refine eq_top_iff.2 fun u _ => ?_
    obtain ⟨v, hv, hvu⟩ := h.ge (Phi_mem u)
    rwa [← Phi_injective hvu]

/-! ### The spaces of equivariant maps -/

/-- Every equivariant map from the `273` in `Λ²V` to `𝔣₄ ⊗ V` is a multiple of `Φ`. -/
theorem hom_273_T (f : on273.IntertwiningMap F4.onT) : ∃ r : ℝ, f = r • Phi := by
  let e : W273 ≃ₗ[ℝ] Ch273 := LinearEquiv.ofBijective
    (LinearMap.codRestrict Ch273 Phi.toLinearMap Phi_mem)
    ⟨fun u v h => Phi_injective (congrArg Subtype.val h), fun t => by
      obtain ⟨u, hu⟩ := range_Phi.ge t.2
      exact ⟨u, Subtype.ext hu⟩⟩
  have he : ∀ u, (e u : T) = Phi u := fun u => rfl
  let P : T →ₗ[ℝ] Ch273 := LinearMap.codRestrict Ch273 Pi273 isProj_Pi273.map_mem
  let Ψ : Module.End ℝ T := f.toLinearMap ∘ₗ e.symm.toLinearMap ∘ₗ P
  have hΨ : ∀ t u, Pi273 t = Phi u → Ψ t = f u := fun t u h => by
    have h1 : P t = e u := Subtype.ext h
    change f (e.symm (P t)) = f u
    rw [h1, e.symm_apply_apply]
  obtain ⟨r, hr⟩ := scalar_on (.inr (.inl rfl)) (Φ := Ψ) fun g t => by
    obtain ⟨u, hu⟩ := range_Phi.ge (isProj_Pi273.map_mem t)
    have hu' : Pi273 t = Phi u := hu.symm
    rw [hΨ t u hu', hΨ (F4.onT g t) (on273 g u) (by
      rw [Phi.isIntertwining, ← hu']; exact (commutant Pi273).2 mem_span273 g t), f.isIntertwining]
  refine ⟨r, IntertwiningMap.ext (LinearMap.ext fun u => ?_)⟩
  have h1 := hr (Phi u) (Phi_mem u)
  rwa [hΨ (Phi u) u (isProj_Pi273.map_id _ (Phi_mem u))] at h1

/-- (10), second part, over `ℝ`: every equivariant map `273 ⊗ V → 𝔣₄` is a multiple of `φ`. -/
theorem hom_273_f4 (f : (on273.tprod F4.onV).IntertwiningMap F4.onF) : ∃ r : ℝ, f = r • phi := by
  obtain ⟨r, hr⟩ := hom_273_T (transpMap f)
  refine ⟨r, IntertwiningMap.ext (transp_injective ?_)⟩
  change (transpMap f).toLinearMap = transp (r • phi.toLinearMap)
  rw [hr, transp_smul]; rfl

/-- (10), second part, over `ℝ`: `Hom_{F₄}(273 ⊗ V, 𝔣₄)` and `Hom_{F₄}(273, 𝔣₄ ⊗ V)` have
dimension 1. -/
theorem finrank_hom : finrank ℝ ((on273.tprod F4.onV).IntertwiningMap F4.onF) = 1 ∧
    finrank ℝ (on273.IntertwiningMap F4.onT) = 1 :=
  ⟨finrank_eq_one phi phi_ne_zero fun f => (hom_273_f4 f).imp fun _ h => h.symm,
    finrank_eq_one Phi Phi_ne_zero fun f => (hom_273_T f).imp fun _ h => h.symm⟩

/-- Every equivariant endomorphism of `𝔣₄` is a scalar. -/
theorem end_f4 (f : F4.onF.IntertwiningMap F4.onF) : ∃ r : ℝ, ∀ X, f X = r • X := by
  obtain ⟨r, hr⟩ := hom_273_f4 (f.comp phi)
  refine ⟨r, fun X => ?_⟩
  obtain ⟨t, rfl⟩ := phi_surjective X
  exact DFunLike.congr_fun hr t

/-- There is no equivariant map from the `273` in `Λ²V` to `𝔣₄` except zero. -/
theorem hom_273_52 (f : on273.IntertwiningMap F4.onF) : f = 0 := by
  have := irreducible_273
  refine (IsIrreducible.injective_or_eq_zero f).resolve_left fun h => ?_
  have h1 := LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) h
  rw [finrank_f4, finrank_W273] at h1
  omega

/-! ### The right inverse of `ℰ` -/

/-- `ℰ : Λ²V ⊗ V → 𝔣₄` has an equivariant right inverse. The paper takes it from complete
reducibility. Here it is a multiple of the adjoint of `ℰ`, since `ℰ ℰ*` is a scalar. -/
theorem exists_right_inverse : ∃ ι : F4.onF.IntertwiningMap onP, ∀ D, JacL (ι D) = D := by
  let J := adj isometric_onP isometric_onF JacMap
  obtain ⟨r, hr⟩ := end_f4 (JacMap.comp J)
  have hr' : ∀ X, JacL (J X) = r • X := hr
  have h0 : r ≠ 0 := fun h => by
    have h1 : ∀ X, J X = 0 := fun X => inner_self_eq_zero (𝕜 := ℝ).1 <| by
      rw [inner_adj]
      change (inner ℝ X (JacL (J X)) : ℝ) = 0
      rw [hr', h, zero_smul, inner_zero_right]
    have h2 : JacMap = 0 := eq_zero_of_adj isometric_onP isometric_onF
      (IntertwiningMap.ext (LinearMap.ext h1))
    obtain ⟨x, hx⟩ := JacL_surjective (dd (wb : Albert) (vmul wk wk))
    have h3 : JacL x = 0 := DFunLike.congr_fun h2 x
    exact dd_witness_ne_zero (hx ▸ h3)
  refine ⟨r⁻¹ • J, fun D => ?_⟩
  change JacL (r⁻¹ • J D) = D
  rw [map_smul, hr', smul_smul, inv_mul_cancel₀ h0, one_smul]

end

end AlbertCarrier
