/-
Section 6 of "A Mapping Calculus for the Hyperbolic Atlas": the transporter as a colimit.

Theorem 6.1. The channel spaces `W c` and the linear maps `D f` between them form a finite diagram.
The quotient of `⊕ W c` by the span of the elements `w - D f w` is its colimit. The lifts
`U c : W c → H` give one linear map on it, its range is the sum of the ranges of the `U c`, and the
rank of the fused map is bounded by the dimensions of the spaces on the way.
Remark 6.2. If two channels share a space `W₀`, the colimit has dimension
`dim W₁ + dim W₂ - dim W₀`.
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RepresentationTheory.Basic

namespace AtlasMapping

open Module LinearMap

universe v w

section Colimit

variable {𝕜 : Type*} [Field 𝕜] {ι : Type*} [DecidableEq ι] {W : ι → Type*}
  [∀ c, AddCommGroup (W c)] [∀ c, Module 𝕜 (W c)] {A : Type*} {src tgt : A → ι}

/-- The relations `w - D(f) w` of Theorem 6.1. The diagram is given by its arrows `f : A` with
their sources, targets and linear maps. Over a finite index set the direct sum of the `W c` is
their product, and `LinearMap.single` is the inclusion of a summand. -/
def relations (D : ∀ f : A, W (src f) →ₗ[𝕜] W (tgt f)) : Submodule 𝕜 (∀ c, W c) :=
  Submodule.span 𝕜 {x | ∃ (f : A) (w : W (src f)),
    x = LinearMap.single 𝕜 W (src f) w - LinearMap.single 𝕜 W (tgt f) (D f w)}

/-- `colim D = (⊕ W c) / span {w - D(f) w}`. -/
abbrev Colim (D : ∀ f : A, W (src f) →ₗ[𝕜] W (tgt f)) := (∀ c, W c) ⧸ relations D

/-- The map of a channel space into the colimit. -/
def toColim (D : ∀ f : A, W (src f) →ₗ[𝕜] W (tgt f)) (c : ι) : W c →ₗ[𝕜] Colim D :=
  (relations D).mkQ ∘ₗ LinearMap.single 𝕜 W c

variable {H : Type*} [AddCommGroup H] [Module 𝕜 H] (D : ∀ f : A, W (src f) →ₗ[𝕜] W (tgt f))

/-- The maps into the colimit agree with the diagram. -/
theorem toColim_comp (f : A) : toColim D (tgt f) ∘ₗ D f = toColim D (src f) := by
  ext w
  exact ((Submodule.Quotient.eq (relations D)).2 (Submodule.subset_span ⟨f, w, rfl⟩)).symm

/-- A linear map out of the colimit is determined by its restrictions to the channel spaces. -/
theorem colim_hom_ext [Finite ι] {u v : Colim D →ₗ[𝕜] H}
    (h : ∀ c, u ∘ₗ toColim D c = v ∘ₗ toColim D c) : u = v := by
  refine Submodule.linearMap_qext _ (LinearMap.pi_ext' fun c => ?_)
  simpa only [toColim, LinearMap.comp_assoc] using h c

variable [Fintype ι]

/-- The class of `(w c)_c` is the sum of the classes of the `w c`. -/
theorem mk_eq_sum (w : ∀ c, W c) :
    (Submodule.Quotient.mk w : Colim D) = ∑ c, toColim D c (w c) := by
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [← Submodule.mkQ_apply, map_sum]
  rfl

variable {D}
variable (U : ∀ c, W c →ₗ[𝕜] H) (hU : ∀ f, U (tgt f) ∘ₗ D f = U (src f))

/-- The fused map `U : colim D → H` of the lifts `U c`, for lifts that agree along the diagram. -/
def fusion : Colim D →ₗ[𝕜] H :=
  (relations D).liftQ (LinearMap.lsum 𝕜 W 𝕜 U) <| by
    rw [relations, Submodule.span_le]
    rintro _ ⟨f, w, rfl⟩
    have h := LinearMap.congr_fun (hU f) w
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, LinearMap.single_apply,
      LinearMap.single_apply, LinearMap.lsum_piSingle, LinearMap.lsum_piSingle, ← h]
    exact sub_self _

/-- The fused map restricts to `U c` on each channel space. -/
theorem fusion_comp (c : ι) : fusion U hU ∘ₗ toColim D c = U c := by
  ext w
  exact LinearMap.lsum_piSingle 𝕜 W 𝕜 U c w

omit [Fintype ι] in
/-- **Theorem 6.1, fusion.** There is one and only one linear map on `colim D` that restricts to
`U c` on each channel space. This is the universal property of the colimit. -/
theorem existsUnique_fusion [Finite ι] (U : ∀ c, W c →ₗ[𝕜] H)
    (hU : ∀ f, U (tgt f) ∘ₗ D f = U (src f)) :
    ∃! u : Colim D →ₗ[𝕜] H, ∀ c, u ∘ₗ toColim D c = U c := by
  have := Fintype.ofFinite ι
  exact ⟨fusion U hU, fusion_comp U hU, fun _ hv => colim_hom_ext D fun c => by
    rw [hv c, fusion_comp U hU c]⟩

/-- **Theorem 6.1, fused output.** `z = ∑ U_c P_c = U ∘ P`, where `P` is the class of `(P_c)_c` in
the colimit. The maps `P_c` from the signal are arbitrary here. -/
theorem fused_output {S : Type*} (P : ∀ c, S → W c) (s : S) :
    ∑ c, U c (P c s) = fusion U hU (Submodule.Quotient.mk fun c => P c s) := by
  rw [mk_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← fusion_comp U hU c, LinearMap.comp_apply]

/-- **Theorem 6.1, range.** `im U = ∑ im U_c`. -/
theorem range_fusion : range (fusion U hU) = ⨆ c, range (U c) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [mk_eq_sum, map_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [← LinearMap.comp_apply, fusion_comp]
    exact Submodule.mem_iSup_of_mem c (LinearMap.mem_range_self _ _)
  · refine iSup_le fun c => ?_
    rw [← fusion_comp U hU c]
    exact LinearMap.range_comp_le_range _ _

/-- **Theorem 6.1, range.** `im U` is the smallest subspace of `H` through which every lift `U_c`
factors. -/
theorem range_fusion_isLeast :
    IsLeast {K : Submodule 𝕜 H | ∀ c, ∃ g : W c →ₗ[𝕜] K, K.subtype ∘ₗ g = U c}
      (range (fusion U hU)) := by
  constructor
  · intro c
    refine ⟨(U c).codRestrict _ fun w => ?_, LinearMap.subtype_comp_codRestrict _ _ _⟩
    rw [range_fusion]
    exact Submodule.mem_iSup_of_mem c (LinearMap.mem_range_self _ _)
  · intro K hK
    rw [range_fusion]
    refine iSup_le fun c => ?_
    obtain ⟨g, hg⟩ := hK c
    rintro _ ⟨w, rfl⟩
    rw [← hg]
    exact (g w).2

/-! ### The lowest rank -/

variable {S : Type*} [AddCommGroup S] [Module 𝕜 S]

/-- The fused map `Φ = ∑ U_c P_c` for linear `P_c`. -/
def fusedMap (P : ∀ c, S →ₗ[𝕜] W c) : S →ₗ[𝕜] H := ∑ c, U c ∘ₗ P c

theorem fusedMap_eq (P : ∀ c, S →ₗ[𝕜] W c) :
    fusedMap U P = fusion U hU ∘ₗ (relations D).mkQ ∘ₗ LinearMap.pi P := by
  ext s
  rw [fusedMap, LinearMap.sum_apply]
  exact fused_output U hU (fun c => P c) s

omit [DecidableEq ι] [Fintype ι] in
/-- **Theorem 6.1, lowest rank.** A linear map `Φ` factors through a finite-dimensional space `V`
only if `dim V ≥ rk Φ`. -/
theorem rank_le_of_factors {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (Φ : S →ₗ[𝕜] H) (a : S →ₗ[𝕜] V) (b : V →ₗ[𝕜] H) (h : b ∘ₗ a = Φ) :
    finrank 𝕜 (range Φ) ≤ finrank 𝕜 V := by
  subst h
  exact (Submodule.finrank_mono (LinearMap.range_comp_le_range a b)).trans
    (LinearMap.finrank_range_le b)

omit [DecidableEq ι] [Fintype ι] in
/-- The same for a space `V` of any dimension, as an inequality of cardinal numbers. -/
theorem rank_le_of_factors' {H : Type w} [AddCommGroup H] [Module 𝕜 H] {V : Type v}
    [AddCommGroup V] [Module 𝕜 V] (Φ : S →ₗ[𝕜] H) (a : S →ₗ[𝕜] V) (b : V →ₗ[𝕜] H)
    (h : b ∘ₗ a = Φ) :
    Cardinal.lift.{v} (Module.rank 𝕜 (range Φ)) ≤ Cardinal.lift.{w} (Module.rank 𝕜 V) := by
  subst h
  exact (Cardinal.lift_le.2 (Submodule.rank_mono (LinearMap.range_comp_le_range a b))).trans
    (lift_rank_range_le b)

omit [DecidableEq ι] [Fintype ι] in
/-- **Theorem 6.1, lowest rank.** `Φ` factors through its image, whose dimension is `rk Φ`. -/
theorem factors_through_range (Φ : S →ₗ[𝕜] H) : (range Φ).subtype ∘ₗ Φ.rangeRestrict = Φ := rfl

/-- **Theorem 6.1, lowest rank.** `rk Φ ≤ dim im U ≤ dim colim D ≤ ∑ dim W_c`. -/
theorem rank_chain [∀ c, FiniteDimensional 𝕜 (W c)] (P : ∀ c, S →ₗ[𝕜] W c) :
    finrank 𝕜 (range (fusedMap U P)) ≤ finrank 𝕜 (range (fusion U hU)) ∧
      finrank 𝕜 (range (fusion U hU)) ≤ finrank 𝕜 (Colim D) ∧
      finrank 𝕜 (Colim D) ≤ ∑ c, finrank 𝕜 (W c) := by
  refine ⟨?_, LinearMap.finrank_range_le _, ?_⟩
  · rw [fusedMap_eq U hU]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  · rw [← Module.finrank_pi_fintype 𝕜]
    exact Submodule.finrank_quotient_le _

/-- If nothing is shared, the colimit is the whole direct sum. -/
theorem finrank_colim_of_isEmpty [IsEmpty A] [∀ c, FiniteDimensional 𝕜 (W c)] :
    finrank 𝕜 (Colim D) = ∑ c, finrank 𝕜 (W c) := by
  have h : relations D = ⊥ := by
    rw [relations, Submodule.span_eq_bot]
    rintro _ ⟨f, _⟩
    exact isEmptyElim f
  have h2 := Submodule.finrank_quotient_add_finrank (relations D)
  rw [Module.finrank_pi_fintype 𝕜, (Submodule.finrank_eq_zero (S := relations D)).2 h] at h2
  exact h2

/-! ### Group actions -/

variable {G : Type*} [Group G] (ρ : ∀ c, Representation 𝕜 G (W c))

/-- The action of a group element on the direct sum. -/
def piAct (g : G) : (∀ c, W c) →ₗ[𝕜] ∀ c, W c := LinearMap.pi fun c => ρ c g ∘ₗ LinearMap.proj c

omit [Fintype ι] in
theorem piAct_single (g : G) (c : ι) (w : W c) :
    piAct ρ g (Pi.single c w) = Pi.single c (ρ c g w) := by
  ext c'
  rcases eq_or_ne c' c with rfl | hc
  · simp [piAct]
  · simp [piAct, hc]

omit [Fintype ι] in
/-- The relations span an invariant subspace, if the maps of the diagram are equivariant. -/
theorem relations_invariant (hD : ∀ f g, D f ∘ₗ ρ (src f) g = ρ (tgt f) g ∘ₗ D f) (g : G) :
    relations D ≤ (relations D).comap (piAct ρ g) := by
  rw [relations, Submodule.span_le]
  rintro _ ⟨f, w, rfl⟩
  refine Submodule.subset_span ⟨f, ρ (src f) g w, ?_⟩
  have h := LinearMap.congr_fun (hD f g) w
  simp only [LinearMap.comp_apply] at h
  rw [map_sub, LinearMap.single_apply, LinearMap.single_apply, piAct_single, piAct_single, h]
  rfl

/-- The action of the group on the colimit. -/
def colimRep (hD : ∀ f g, D f ∘ₗ ρ (src f) g = ρ (tgt f) g ∘ₗ D f) :
    Representation 𝕜 G (Colim D) where
  toFun g := (relations D).mapQ (relations D) (piAct ρ g) (relations_invariant ρ hD g)
  map_one' := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
    refine congrArg Submodule.Quotient.mk (funext fun c => ?_)
    simp [piAct]
  map_mul' g h := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
    refine congrArg Submodule.Quotient.mk (funext fun c => ?_)
    simp [piAct]

/-- The sentence after the proof of Theorem 6.1: if a group acts on the `W c` and on `H` and all
maps are equivariant, so is the fused map. -/
theorem fusion_equivariant (hD : ∀ f g, D f ∘ₗ ρ (src f) g = ρ (tgt f) g ∘ₗ D f)
    (σ : Representation 𝕜 G H) (hρ : ∀ c g, U c ∘ₗ ρ c g = σ g ∘ₗ U c) (g : G) :
    fusion U hU ∘ₗ colimRep ρ hD g = σ g ∘ₗ fusion U hU := by
  refine colim_hom_ext D fun c => LinearMap.ext fun w => ?_
  have h1 : colimRep ρ hD g (toColim D c w) = toColim D c (ρ c g w) :=
    congrArg Submodule.Quotient.mk (piAct_single ρ g c w)
  have h2 (v : W c) : fusion U hU (toColim D c v) = U c v :=
    LinearMap.congr_fun (fusion_comp U hU c) v
  simp only [LinearMap.comp_apply]
  rw [h1, h2, h2]
  exact LinearMap.congr_fun (hρ c g) w

end Colimit

/-! ### Remark 6.2: two channels that share a space -/

section Shared

variable {𝕜 : Type*} [Field 𝕜]

/-- The arrows of the diagram `W 1 ← W 0 → W 2` of Remark 6.2. -/
def spanD {W : Fin 3 → Type*} [∀ c, AddCommGroup (W c)] [∀ c, Module 𝕜 (W c)]
    (i₁ : W 0 →ₗ[𝕜] W 1) (i₂ : W 0 →ₗ[𝕜] W 2) :
    ∀ f : Bool, W ((fun _ => 0 : Bool → Fin 3) f) →ₗ[𝕜] W ((fun b => bif b then 2 else 1) f)
  | false => i₁
  | true => i₂

/-- The space `(W₁ × W₂) / {(i₁ w, -i₂ w)}`, in which the shared space `W₀` occurs once. -/
abbrev Pushout {W₀ W₁ W₂ : Type*} [AddCommGroup W₀] [Module 𝕜 W₀] [AddCommGroup W₁] [Module 𝕜 W₁]
    [AddCommGroup W₂] [Module 𝕜 W₂] (i₁ : W₀ →ₗ[𝕜] W₁) (i₂ : W₀ →ₗ[𝕜] W₂) :=
  (W₁ × W₂) ⧸ range (i₁.prod (-i₂))

section Pushout

variable {W₀ W₁ W₂ H : Type*} [AddCommGroup W₀] [Module 𝕜 W₀] [AddCommGroup W₁] [Module 𝕜 W₁]
  [AddCommGroup W₂] [Module 𝕜 W₂] [AddCommGroup H] [Module 𝕜 H]
  (i₁ : W₀ →ₗ[𝕜] W₁) (i₂ : W₀ →ₗ[𝕜] W₂)

/-- **Remark 6.2, dimension.** `dim = dim W₁ + dim W₂ - dim W₀`. It is enough that one of the two
maps out of `W₀` is injective. -/
theorem finrank_pushout [FiniteDimensional 𝕜 W₁] [FiniteDimensional 𝕜 W₂]
    (h : Function.Injective i₁ ∨ Function.Injective i₂) :
    finrank 𝕜 (Pushout i₁ i₂) + finrank 𝕜 W₀ = finrank 𝕜 W₁ + finrank 𝕜 W₂ := by
  have hinj : Function.Injective (i₁.prod (-i₂)) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    rw [LinearMap.prod_apply, Prod.ext_iff] at hw
    rcases h with h | h
    · exact (injective_iff_map_eq_zero _).1 h w hw.1
    · exact (injective_iff_map_eq_zero _).1 h w (by simpa using hw.2)
  rw [← LinearMap.finrank_range_of_inj hinj, Submodule.finrank_quotient_add_finrank,
    Module.finrank_prod]

/-- **Remark 6.2.** If the lifts agree on the shared space, the fused map
`(w₁, w₂) ↦ U₁ w₁ + U₂ w₂` factors through `Pushout i₁ i₂`. -/
theorem factors_pushout (U₁ : W₁ →ₗ[𝕜] H) (U₂ : W₂ →ₗ[𝕜] H) (hU : U₁ ∘ₗ i₁ = U₂ ∘ₗ i₂) :
    ∃! u : Pushout i₁ i₂ →ₗ[𝕜] H, ∀ w₁ w₂, u (Submodule.Quotient.mk (w₁, w₂)) = U₁ w₁ + U₂ w₂ := by
  refine ⟨(range (i₁.prod (-i₂))).liftQ (U₁.coprod U₂) ?_, fun w₁ w₂ => rfl, fun v hv => ?_⟩
  · rintro _ ⟨w, rfl⟩
    have h := LinearMap.congr_fun hU w
    simp only [LinearMap.comp_apply] at h
    simp [h]
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
    exact hv w.1 w.2

end Pushout

variable {W : Fin 3 → Type*} [∀ c, AddCommGroup (W c)] [∀ c, Module 𝕜 (W c)]
  (i₁ : W 0 →ₗ[𝕜] W 1) (i₂ : W 0 →ₗ[𝕜] W 2)

/-- The lifts of the three channels, when only `U₁` and `U₂` are given. -/
def spanLift {H : Type*} [AddCommGroup H] [Module 𝕜 H] (U₁ : W 1 →ₗ[𝕜] H) (U₂ : W 2 →ₗ[𝕜] H) :
    ∀ c : Fin 3, W c →ₗ[𝕜] H
  | 0 => U₁ ∘ₗ i₁
  | 1 => U₁
  | 2 => U₂

/-- The map `(w₁, w₂) ↦ [w₁] + [w₂]` from the space of Remark 6.2 to the colimit. -/
def pushoutToColim : Pushout i₁ i₂ →ₗ[𝕜] Colim (spanD i₁ i₂) :=
  (range (i₁.prod (-i₂))).liftQ
    ((toColim (spanD i₁ i₂) 1).coprod (toColim (spanD i₁ i₂) 2)) (by
      rintro _ ⟨w, rfl⟩
      have h := (LinearMap.congr_fun (toColim_comp (spanD i₁ i₂) false) w).trans
        (LinearMap.congr_fun (toColim_comp (spanD i₁ i₂) true) w).symm
      simp only [LinearMap.comp_apply] at h
      rw [LinearMap.mem_ker, LinearMap.prod_apply, LinearMap.coprod_apply]
      change toColim _ 1 (i₁ w) + toColim _ 2 (-(i₂ w)) = 0
      rw [map_neg, ← sub_eq_add_neg, sub_eq_zero]
      exact h)

theorem pushoutToColim_mk (w : W 1 × W 2) :
    pushoutToColim i₁ i₂ (Submodule.Quotient.mk w) =
      toColim (spanD i₁ i₂) 1 w.1 + toColim (spanD i₁ i₂) 2 w.2 := rfl

/-- The lifts of the three channels into the space of Remark 6.2. -/
def pushoutLift : ∀ c : Fin 3, W c →ₗ[𝕜] Pushout i₁ i₂ :=
  spanLift i₁ ((range (i₁.prod (-i₂))).mkQ ∘ₗ LinearMap.inl 𝕜 (W 1) (W 2))
    ((range (i₁.prod (-i₂))).mkQ ∘ₗ LinearMap.inr 𝕜 (W 1) (W 2))

theorem pushoutLift_compatible : ∀ f : Bool,
    pushoutLift i₁ i₂ (bif f then 2 else 1) ∘ₗ spanD i₁ i₂ f = pushoutLift i₁ i₂ 0
  | false => rfl
  | true => by
    refine LinearMap.ext fun w => Eq.symm ?_
    change (Submodule.Quotient.mk (i₁ w, 0) : Pushout i₁ i₂) = Submodule.Quotient.mk (0, i₂ w)
    refine (Submodule.Quotient.eq _).2 ⟨w, ?_⟩
    change (i₁ w, -(i₂ w)) = (i₁ w, 0) - (0, i₂ w)
    simp

/-- The map back from the colimit. -/
def colimToPushout : Colim (spanD i₁ i₂) →ₗ[𝕜] Pushout i₁ i₂ :=
  fusion (pushoutLift i₁ i₂) (pushoutLift_compatible i₁ i₂)

theorem colimToPushout_one (w : W 1) :
    colimToPushout i₁ i₂ (toColim (spanD i₁ i₂) 1 w) = Submodule.Quotient.mk (w, 0) :=
  LinearMap.congr_fun (fusion_comp _ (pushoutLift_compatible i₁ i₂) 1) w

theorem colimToPushout_two (w : W 2) :
    colimToPushout i₁ i₂ (toColim (spanD i₁ i₂) 2 w) = Submodule.Quotient.mk (0, w) :=
  LinearMap.congr_fun (fusion_comp _ (pushoutLift_compatible i₁ i₂) 2) w

/-- The space of Remark 6.2 is the colimit of Theorem 6.1 for the diagram `W 1 ← W 0 → W 2`, in
which the shared space is one of the channels. -/
def pushoutEquivColim : Pushout i₁ i₂ ≃ₗ[𝕜] Colim (spanD i₁ i₂) :=
  have h1 (w : W 1) : pushoutToColim i₁ i₂ (colimToPushout i₁ i₂ (toColim (spanD i₁ i₂) 1 w)) =
      toColim (spanD i₁ i₂) 1 w := by
    rw [colimToPushout_one, pushoutToColim_mk, map_zero, add_zero]
  LinearEquiv.ofLinearMap (pushoutToColim i₁ i₂) (colimToPushout i₁ i₂)
    (by
      refine colim_hom_ext _ fun c => LinearMap.ext fun w => ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      match c, w with
      | 0, w =>
        have h := LinearMap.congr_fun (toColim_comp (spanD i₁ i₂) false) w
        simp only [LinearMap.comp_apply] at h
        rw [← h]
        exact h1 (i₁ w)
      | 1, w => exact h1 w
      | 2, w => rw [colimToPushout_two, pushoutToColim_mk, map_zero, zero_add])
    (by
      refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply]
      rw [pushoutToColim_mk, map_add, colimToPushout_one, colimToPushout_two,
        ← Submodule.Quotient.mk_add]
      simp)

/-- **Remark 6.2.** The dimension of the colimit for two channels with a shared space. -/
theorem finrank_colim_span [∀ c, FiniteDimensional 𝕜 (W c)]
    (h : Function.Injective i₁ ∨ Function.Injective i₂) :
    finrank 𝕜 (Colim (spanD i₁ i₂)) + finrank 𝕜 (W 0) = finrank 𝕜 (W 1) + finrank 𝕜 (W 2) := by
  rw [← (pushoutEquivColim i₁ i₂).finrank_eq, finrank_pushout i₁ i₂ h]

end Shared

end AtlasMapping
