/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 4.1, Theorem 4.5 and Corollary 4.7: the structure algebra
`str(J) = L(J) ⊕ Der(J) = ℝ I ⊕ L(V) ⊕ Der(J)` as an `F₄`-module, and the equivariant maps of the
five constituents of `V ⊗ V` into it.

The components of an element `L_x + D` are `tr x / 3`, the traceless part of `x`, and `D`, and
`x = (L_x + D) e`. So `str(J) ≅ R₁ ⊕ R₂₆ ⊕ R₅₂`, and the counts follow from Theorem 3.2. The
identification of `L(V) ⊕ Der(J)` with the real form `E₆₍₋₂₆₎` is not formalized; it is shown that
this is a Lie subalgebra of dimension `78`, equal to the elements of `str(J)` with trace zero, and
that it annihilates the cubic form.
-/
import AlbertPairChannels.Channels

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J TensorProduct Representation
open LinearMap (adjoint)
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

lemma L_one : L (1 : J) = LinearMap.id := LinearMap.ext fun z => one_mul z

/-- The structure algebra `str(J) = L(J) + Der(J)`. -/
def strJ : LieSubalgebra ℝ (Module.End ℝ J) where
  carrier := {A | ∃ x : J, ∃ D ∈ DerJ, A = L x + D}
  zero_mem' := ⟨0, 0, DerJ.zero_mem, by rw [map_zero, add_zero]⟩
  add_mem' := by
    rintro _ _ ⟨x, D, hD, rfl⟩ ⟨y, E, hE, rfl⟩
    exact ⟨x + y, D + E, DerJ.add_mem hD hE, by rw [map_add]; abel⟩
  smul_mem' := by
    rintro r _ ⟨x, D, hD, rfl⟩
    exact ⟨r • x, r • D, DerJ.smul_mem r hD, by rw [map_smul, smul_add]⟩
  lie_mem' := by
    rintro _ _ ⟨x, D, hD, rfl⟩ ⟨y, E, hE, rfl⟩
    refine ⟨D y - E x, br x y + ⁅D, E⁆, DerJ.add_mem (br_mem_DerJ x y) (DerJ.lie_mem hD hE), ?_⟩
    have h1 : ⁅D, L y⁆ = L (D y) := DerJ.lie_L hD y
    have h2 : ⁅E, L x⁆ = L (E x) := DerJ.lie_L hE x
    rw [add_lie, lie_add, lie_add, h1, ← lie_skew (L x) E, h2, map_sub, br_eq_lie]
    abel

lemma mem_strJ {A : Module.End ℝ J} : A ∈ strJ ↔ ∃ x : J, ∃ D ∈ DerJ, A = L x + D := Iff.rfl

lemma L_add_der_one (x : J) {D : Module.End ℝ J} (hD : D ∈ DerJ) : (L x + D) 1 = x := by
  rw [LinearMap.add_apply, DerJ.map_one hD, add_zero]; exact mul_one x

/-- The derivation part of an element of `str(J)`. -/
lemma strJ_sub_mem {A : Module.End ℝ J} (hA : A ∈ strJ) : A - L (A 1) ∈ DerJ := by
  obtain ⟨x, D, hD, rfl⟩ := hA
  rw [L_add_der_one x hD, add_sub_cancel_left]; exact hD

/-- **Proposition 4.1**: `str(J) = ℝ I ⊕ L(V) ⊕ Der(J)`: every element has a unique expression
`r I + L_u + D` with `u` in `V` and a derivation `D`. -/
theorem strJ_unique (A : Module.End ℝ J) :
    A ∈ strJ ↔ ∃! p : ℝ × V × DerJ, A = p.1 • LinearMap.id + L (p.2.1 : J) + p.2.2.1 := by
  have key : ∀ p : ℝ × V × DerJ, p.1 • LinearMap.id + L (p.2.1 : J) + p.2.2.1 =
      L (p.1 • (1 : J) + p.2.1) + p.2.2.1 := fun p => by rw [map_add, map_smul, L_one]
  constructor
  · intro hA
    refine ⟨(tr (A 1) / 3, pi0 (A 1), ⟨A - L (A 1), strJ_sub_mem hA⟩), ?_, ?_⟩
    · change A = _
      rw [key, coe_pi0]
      change A = L (_ + (_ - _)) + (A - L (A 1))
      rw [add_sub_cancel, add_sub_cancel]
    · rintro ⟨r, u, D⟩ h
      have h1 : A 1 = r • (1 : J) + u := by rw [h, key]; exact L_add_der_one _ D.2
      have h2 : tr (A 1) = r * 3 := by
        rw [h1, map_add, map_smul, tr_coe, tr_one, add_zero, smul_eq_mul]
      refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_))
      · change r = tr (A 1) / 3; rw [h2]; ring
      · change u = pi0 (A 1)
        rw [h1, map_add, map_smul, pi0_one, smul_zero, zero_add, pi0_coe]
      · change D.1 = A - L (A 1)
        rw [h1]
        conv_rhs => rw [h, key]
        rw [add_sub_cancel_left]
  · rintro ⟨p, hp, -⟩
    exact ⟨p.1 • (1 : J) + p.2.1, p.2.2.1, p.2.2.2, by rw [← key]; exact hp⟩

lemma conj_L (g : F4) (x : J) :
    g.1.toLinearMap ∘ₗ L x ∘ₗ (g⁻¹).1.toLinearMap = L (g x) :=
  LinearMap.ext fun y => L_map_apply g x y

/-- The action of `F₄` on `str(J)`, `A ↦ g A g⁻¹`. -/
noncomputable def rhoS : Representation ℝ F4 strJ where
  toFun g :=
    { toFun := fun A => ⟨g.1.toLinearMap ∘ₗ A.1 ∘ₗ (g⁻¹).1.toLinearMap, by
        obtain ⟨A, x, D, hD, rfl⟩ := A
        refine ⟨g x, (rhoD g ⟨D, hD⟩).1, (rhoD g ⟨D, hD⟩).2, ?_⟩
        rw [LinearMap.add_comp, LinearMap.comp_add, conj_L]; rfl⟩
      map_add' := fun D E => Subtype.ext (LinearMap.ext fun x => F4.map_add g _ _)
      map_smul' := fun r D => Subtype.ext (LinearMap.ext fun x => F4.map_smul g _ r) }
  map_one' := rfl
  map_mul' _ _ := rfl

lemma rhoS_apply (g : F4) (A : strJ) (x : J) : (rhoS g A).1 x = g (A.1 (g⁻¹ x)) := rfl

lemma rhoS_one (g : F4) (A : strJ) : (rhoS g A).1 1 = g (A.1 1) := by
  rw [rhoS_apply, F4.map_one]

/-! ### The constituents of `str(J)` -/

/-- The scalar part `r` of `r I + L_u + D`. -/
noncomputable def sE : IntertwiningMap rhoS rho1 :=
  ⟨{ toFun := fun A => tr (A.1 1) / 3
     map_add' := fun A B => by
      change tr (A.1 1 + B.1 1) / 3 = _; rw [map_add]; ring
     map_smul' := fun r A => by
      change tr (r • A.1 1) / 3 = r * _; rw [map_smul, smul_eq_mul]; ring },
    fun g => LinearMap.ext fun A => by
      change tr ((rhoS g A).1 1) / 3 = tr (A.1 1) / 3
      rw [rhoS_one, F4.tr_map]⟩

/-- The part `u` of `r I + L_u + D`. -/
noncomputable def sV : IntertwiningMap rhoS rhoV :=
  ⟨{ toFun := fun A => pi0 (A.1 1)
     map_add' := fun A B => map_add pi0 _ _
     map_smul' := fun r A => map_smul pi0 _ _ },
    fun g => LinearMap.ext fun A => by
      change pi0 ((rhoS g A).1 1) = F4.onV g (pi0 (A.1 1))
      rw [rhoS_one, F4.pi0_map]⟩

/-- The derivation part of `r I + L_u + D`. -/
noncomputable def sD : IntertwiningMap rhoS rhoD :=
  ⟨{ toFun := fun A => ⟨A.1 - L (A.1 1), strJ_sub_mem A.2⟩
     map_add' := fun A B => Subtype.ext (by
      change A.1 + B.1 - L (A.1 1 + B.1 1) = (A.1 - L (A.1 1)) + (B.1 - L (B.1 1))
      rw [map_add]; abel)
     map_smul' := fun r A => Subtype.ext (by
      change r • A.1 - L (r • A.1 1) = r • (A.1 - L (A.1 1))
      rw [map_smul, smul_sub]) },
    fun g => LinearMap.ext fun A => Subtype.ext (by
      change (rhoS g A).1 - L ((rhoS g A).1 1) =
        g.1.toLinearMap ∘ₗ (A.1 - L (A.1 1)) ∘ₗ (g⁻¹).1.toLinearMap
      rw [rhoS_one, LinearMap.sub_comp, LinearMap.comp_sub, conj_L]; rfl)⟩

/-- `dim str(J) = 79`. -/
theorem finrank_strJ : Module.finrank ℝ strJ = 79 := by
  let e : strJ ≃ₗ[ℝ] J × DerJ :=
    { toFun := fun A => (A.1 1, sD A)
      map_add' := fun A B => Prod.ext rfl (map_add sD A B)
      map_smul' := fun r A => Prod.ext rfl (map_smul sD r A)
      invFun := fun p => ⟨L p.1 + p.2.1, p.1, p.2.1, p.2.2, rfl⟩
      left_inv := fun A => Subtype.ext (by
        change L (A.1 1) + (A.1 - L (A.1 1)) = A.1; abel)
      right_inv := fun p => Prod.ext (L_add_der_one _ p.2.2) (Subtype.ext (by
        change L p.1 + p.2.1 - L ((L p.1 + p.2.1) 1) = p.2.1
        rw [L_add_der_one _ p.2.2]; abel)) }
  rw [e.finrank_eq, Module.finrank_prod, finrank_J, finrank_DerJ]

/-- The multiplicities `1, 1, 1, 0, 0` of the constituents in `str(J)`. -/
def mS : Fin 5 → ℕ := ![1, 1, 1, 0, 0]

/-- The components of `str(J)`. -/
noncomputable def compS : ∀ i, Fin (mS i) → IntertwiningMap rhoS (rhoR i)
  | 0 => ![e1.toIntertwiningMap.comp sE]
  | 1 => ![e26.toIntertwiningMap.comp sV]
  | 2 => ![e52.toIntertwiningMap.comp sD]
  | 3 => ![]
  | 4 => ![]

instance : FiniteDimensional ℝ strJ := inferInstanceAs (FiniteDimensional ℝ strJ.toSubmodule)

/-- **Proposition 4.1**: `str(J) ≅ R₁ ⊕ R₂₆ ⊕ R₅₂` as an `F₄`-module. -/
noncomputable def strEquiv : rhoS.Equiv (multRep rhoR mS) :=
  Representation.Equiv.mk (LinearEquiv.ofInjectiveOfFinrankEq
    (LinearMap.pi fun i => LinearMap.pi fun k => (compS i k).toLinearMap)
    ((injective_iff_map_eq_zero _).2 fun A hA => by
      have h : ∀ i k, compS i k A = 0 := fun i k => congrFun (congrFun hA i) k
      have h1 : sE A = 0 := e1.injective ((h 0 (0 : Fin 1)).trans (map_zero e1).symm)
      have h2 : sV A = 0 := e26.injective ((h 1 (0 : Fin 1)).trans (map_zero e26).symm)
      have h3 : sD A = 0 := e52.injective ((h 2 (0 : Fin 1)).trans (map_zero e52).symm)
      have h1' : tr (A.1 1) / 3 = 0 := h1
      have h2' : pi0 (A.1 1) = 0 := h2
      have h4 : A.1 1 = 0 := by
        have h5 := coe_pi0 (A.1 1)
        rw [h1', h2', zero_smul, sub_zero] at h5
        exact h5.symm
      have h3' : A.1 - L (A.1 1) = 0 := congrArg Subtype.val h3
      rw [h4, map_zero, sub_zero] at h3'
      exact Subtype.ext h3') (by
    rw [finrank_strJ, Module.finrank_pi_fintype]
    simp only [Module.finrank_pi_fintype, finrank_R, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]
    decide)) fun g => LinearMap.ext fun x => funext fun i => funext fun k =>
      IntertwiningMap.isIntertwining _ _ (compS i k) g x

/-- **Theorem 4.5**: the space of the equivariant maps of a constituent into `str(J)` has dimension
`1, 1, 1, 0, 0`. -/
theorem finrank_hom_str (i : Fin 5) :
    Module.finrank ℝ (IntertwiningMap (rhoR i) rhoS) = mS i := by
  rw [(interRight strEquiv).finrank_eq,
    finrank_multFrom (fun i j h f => ledger_hom_eq_zero h f) i, ledger_end, mul_one]

/-- **Proposition 4.1 and Corollary 4.7**: there is no nonzero equivariant linear map
`R₂₇₃ → str(J)` or `R₃₂₄ → str(J)`. -/
theorem no_equivariant_transport : (∀ f : IntertwiningMap (rhoR 3) rhoS, f = 0) ∧
    ∀ f : IntertwiningMap (rhoR 4) rhoS, f = 0 := by
  constructor <;> intro f
  · have := Module.finrank_zero_iff.1 ((finrank_hom_str 3).trans rfl)
    exact Subsingleton.elim _ _
  · have := Module.finrank_zero_iff.1 ((finrank_hom_str 4).trans rfl)
    exact Subsingleton.elim _ _

/-- An equivariant map of `V ⊗ V` is a family of equivariant maps of the constituents. -/
noncomputable def homVV {A : Type*} [AddCommGroup A] [Module ℝ A] (a : Representation ℝ F4 A) :
    IntertwiningMap rhoVV a ≃ₗ[ℝ] ∀ i, IntertwiningMap (rhoR i) a where
  toFun f i := f.comp (inclR i)
  map_add' f f' := funext fun i => IntertwiningMap.ext rfl
  map_smul' r f := funext fun i => IntertwiningMap.ext rfl
  invFun f := ∑ i, (f i).comp (projR i)
  left_inv f := IntertwiningMap.ext (LinearMap.ext fun θ => by
    change (∑ i, (f.comp (inclR i)).comp (projR i)) θ = f θ
    rw [IntertwiningMap.sum_apply]
    change ∑ i, f (projR i θ) = f θ
    rw [← map_sum]
    congr 1
    simp only [coe_projR]
    rw [Fin.sum_univ_five]; exact sum_Pr_apply θ)
  right_inv f := funext fun j => IntertwiningMap.ext (LinearMap.ext fun θ => by
    change (∑ i, (f i).comp (projR i)) (inclR j θ) = f j θ
    rw [IntertwiningMap.sum_apply, sum_eq_single j]
    · rw [IntertwiningMap.comp_apply]
      congr 1
      exact Subtype.ext (by rw [coe_projR, inclR_apply, mem_R.1 θ.2])
    · intro i _ hi
      have h : projR i (inclR j θ) = 0 := Subtype.ext (by
        rw [coe_projR, inclR_apply, ← mem_R.1 θ.2, ← PrI_apply, ← PrI_apply]
        exact PrI_splitting.apply_ne hi _)
      rw [IntertwiningMap.comp_apply, h, map_zero]
    · simp)

/-- **Proposition 4.6**, first count: `dim Hom_{F₄}(V ⊗ V, str(J)) = 3`. -/
theorem finrank_homVV_str : Module.finrank ℝ (IntertwiningMap rhoVV rhoS) = 3 := by
  rw [(homVV rhoS).finrank_eq, Module.finrank_pi_fintype]
  simp only [finrank_hom_str]
  decide

/-! ### The three transport maps -/

/-- The map `B₁ : R₁ → str(J)` as an equivariant map. -/
noncomputable def B1I : IntertwiningMap (rhoR 0) rhoS :=
  ⟨{ toFun := fun θ => ⟨Biso1 θ, (1 / √27 * ⟪delta, (θ : V ⊗[ℝ] V)⟫) • (1 : J), 0,
      DerJ.zero_mem, by rw [map_smul, L_one, add_zero]; rfl⟩
     map_add' := fun θ η => Subtype.ext (by
      change (1 / √27 * ⟪delta, (θ : V ⊗[ℝ] V) + η⟫) • LinearMap.id = Biso1 θ + Biso1 η
      rw [inner_add_right, mul_add, add_smul]; rfl)
     map_smul' := fun r θ => Subtype.ext (by
      change (1 / √27 * ⟪delta, r • (θ : V ⊗[ℝ] V)⟫) • LinearMap.id = r • Biso1 θ
      rw [real_inner_smul_right, Biso1, smul_smul]; congr 1; ring) },
    fun g => LinearMap.ext fun θ => Subtype.ext (LinearMap.ext fun x => by
      change (1 / √27 * ⟪delta, rhoVV g θ⟫) • x =
        g ((1 / √27 * ⟪delta, (θ : V ⊗[ℝ] V)⟫) • g⁻¹ x)
      nth_rw 1 [← rhoVV_delta g]
      rw [rhoVV_ortho, F4.map_smul, F4.apply_inv])⟩

/-- The map `B₂₆ : R₂₆ → str(J)` as an equivariant map. -/
noncomputable def B26I : IntertwiningMap (rhoR 1) rhoS :=
  ⟨{ toFun := fun θ => ⟨Biso26 θ, (1 / √3 : ℝ) • (e26.symm θ : J), 0, DerJ.zero_mem, by
      rw [map_smul, add_zero]; rfl⟩
     map_add' := fun θ η => Subtype.ext (by
      change (1 / √3 : ℝ) • L (e26.symm (θ + η) : J) = Biso26 θ + Biso26 η
      rw [map_add, Submodule.coe_add, map_add, smul_add]; rfl)
     map_smul' := fun r θ => Subtype.ext (by
      change (1 / √3 : ℝ) • L (e26.symm (r • θ) : J) = r • Biso26 θ
      rw [map_smul, Submodule.coe_smul, map_smul, smul_comm]; rfl) },
    fun g => LinearMap.ext fun θ => Subtype.ext (by
      change (1 / √3 : ℝ) • L (e26.symm.toIntertwiningMap (rhoR 1 g θ) : J) =
        g.1.toLinearMap ∘ₗ ((1 / √3 : ℝ) • L (e26.symm θ : J)) ∘ₗ (g⁻¹).1.toLinearMap
      rw [IntertwiningMap.isIntertwining, LinearMap.smul_comp, LinearMap.comp_smul, conj_L]; rfl)⟩

/-- The map `B₅₂ : R₅₂ → str(J)` as an equivariant map. -/
noncomputable def B52I : IntertwiningMap (rhoR 2) rhoS :=
  ⟨{ toFun := fun θ => ⟨Biso52 θ, 0, (e52.symm θ).1, (e52.symm θ).2, by
      rw [map_zero, zero_add]; rfl⟩
     map_add' := fun θ η => Subtype.ext (by
      change (e52.symm (θ + η)).1 = _; rw [map_add]; rfl)
     map_smul' := fun r θ => Subtype.ext (by
      change (e52.symm (r • θ)).1 = _; rw [map_smul]; rfl) },
    fun g => LinearMap.ext fun θ => Subtype.ext (by
      change (e52.symm.toIntertwiningMap (rhoR 2 g θ)).1 = (rhoD g (e52.symm θ)).1
      rw [IntertwiningMap.isIntertwining]; rfl)⟩

lemma exists_multiple {i : Fin 5} (hi : mS i = 1) {B : IntertwiningMap (rhoR i) rhoS}
    (hB : B ≠ 0) (f : IntertwiningMap (rhoR i) rhoS) : ∃ c : ℝ, f = c • B := by
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one ((finrank_hom_str i).trans hi) hB f
  exact ⟨c, hc.symm⟩

/-- **Theorem 4.5**: the equivariant maps `R₁ → str(J)` are the multiples of `B₁`, with values in
the scalars `ℝ I`; the equivariant maps `R₂₆ → str(J)` are the multiples of `B₂₆`, with values in
`L(V)`; the equivariant maps `R₅₂ → str(J)` are the multiples of `B₅₂`, with values in `Der(J)`.
The three maps are not zero. -/
theorem transport_maps :
    (B1I ≠ 0 ∧ ∀ f : IntertwiningMap (rhoR 0) rhoS, ∃ c : ℝ, f = c • B1I) ∧
    (B26I ≠ 0 ∧ ∀ f : IntertwiningMap (rhoR 1) rhoS, ∃ c : ℝ, f = c • B26I) ∧
    (B52I ≠ 0 ∧ ∀ f : IntertwiningMap (rhoR 2) rhoS, ∃ c : ℝ, f = c • B52I) ∧
    (∀ θ, ∃ r : ℝ, (B1I θ).1 = r • LinearMap.id) ∧ (∀ θ, ∃ u : V, (B26I θ).1 = L (u : J)) ∧
    ∀ θ, (B52I θ).1 ∈ DerJ := by
  have h1 : B1I ≠ 0 := fun h => by
    have h0 : Biso1 (e1 1) = 0 :=
      congrArg Subtype.val (congrArg (fun f : IntertwiningMap (rhoR 0) rhoS => f (e1 1)) h)
    have h2 := congrArg (fun A : Module.End ℝ J => tr (A 1)) h0
    have h3 : ⟪delta, (e1 1).1⟫ = 1 := by
      change ⟪delta, (1 : ℝ) • delta⟫ = 1
      rw [one_smul, inner_delta_delta]
    simp only [Biso1, h3, mul_one, LinearMap.smul_apply, LinearMap.id_apply, map_smul, tr_one,
      LinearMap.zero_apply, map_zero, smul_eq_mul] at h2
    exact mul_ne_zero (one_div_ne_zero (Real.sqrt_pos.2 (by norm_num)).ne') three_ne_zero h2
  have hv : ∃ u : V, u ≠ 0 := by
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_V]; norm_num)
    exact exists_ne 0
  have h2 : B26I ≠ 0 := fun h => by
    obtain ⟨u, hu⟩ := hv
    have h0 : Biso26 (e26 u) = 0 :=
      congrArg Subtype.val (congrArg (fun f : IntertwiningMap (rhoR 1) rhoS => f (e26 u)) h)
    have h3 : e26.symm (e26 u) = u := e26.symm_apply_apply u
    rw [Biso26, h3] at h0
    have h4 := (smul_eq_zero.1 h0).resolve_left
      (one_div_ne_zero (Real.sqrt_pos.2 (by norm_num)).ne')
    have h5 := LinearMap.congr_fun h4 1
    exact hu (Subtype.ext ((mul_one (u : J)).symm.trans h5))
  have h3 : B52I ≠ 0 := fun h => by
    have hd : Nontrivial DerJ := Module.nontrivial_of_finrank_pos (R := ℝ) (by
      rw [finrank_DerJ]; norm_num)
    obtain ⟨D, hD⟩ := exists_ne (0 : DerJ)
    have h0 : Biso52 (e52 D) = 0 :=
      congrArg Subtype.val (congrArg (fun f : IntertwiningMap (rhoR 2) rhoS => f (e52 D)) h)
    have h3 : e52.symm (e52 D) = D := e52.symm_apply_apply D
    rw [Biso52, h3] at h0
    exact hD (Subtype.ext h0)
  refine ⟨⟨h1, exists_multiple rfl h1⟩, ⟨h2, exists_multiple rfl h2⟩, ⟨h3, exists_multiple rfl h3⟩,
    fun θ => ⟨_, rfl⟩, fun θ => ⟨(1 / √3 : ℝ) • e26.symm θ, ?_⟩, fun θ => (e52.symm θ).2⟩
  rw [Submodule.coe_smul, map_smul]; rfl

/-- **Theorem 4.5, the type ledger**: every constituent has a value return `R ⊗ V → V`, unique up to
scale; `R₁, R₂₆, R₅₂` have an equivariant map into `str(J)`, unique up to scale, and `R₂₇₃, R₃₂₄`
have none; and `R₁ ⊕ R₂₆ ⊕ R₅₂ ≅ str(J)`. -/
theorem type_ledger :
    (∀ i, Module.finrank ℝ (IntertwiningMap ((rhoR i).tprod rhoV) rhoV) = 1) ∧
    (∀ i, Module.finrank ℝ (IntertwiningMap (rhoR i) rhoS) = ![1, 1, 1, 0, 0] i) ∧
    Nonempty (rhoS.Equiv (multRep rhoR ![1, 1, 1, 0, 0])) :=
  ⟨finrank_return, finrank_hom_str, ⟨strEquiv⟩⟩

/-- There is no nonzero alternating equivariant bilinear map `V × V → V`. -/
theorem alternating_eq_zero (t : IntertwiningMap rhoVV rhoV)
    (h : ∀ x y : V, t (x ⊗ₜ y) = -t (y ⊗ₜ x)) : t = 0 := by
  obtain ⟨c, rfl⟩ := hom_VV_V t
  refine IntertwiningMap.ext (TensorProduct.ext' fun x y => eq_zero_of_eq_neg ?_)
  refine (h x y).trans ?_
  change -(c • crossT (y ⊗ₜ x)) = -(c • crossT (x ⊗ₜ y))
  rw [crossT_eq, crossT_eq, vm_comm]

/-! ### The reduced structure algebra -/

/-- The reduced structure algebra `L(V) ⊕ Der(J)`. -/
def redStr : LieSubalgebra ℝ (Module.End ℝ J) where
  carrier := {A | ∃ u : V, ∃ D ∈ DerJ, A = L (u : J) + D}
  zero_mem' := ⟨0, 0, DerJ.zero_mem, by rw [Submodule.coe_zero, map_zero, add_zero]⟩
  add_mem' := by
    rintro _ _ ⟨x, D, hD, rfl⟩ ⟨y, E, hE, rfl⟩
    exact ⟨x + y, D + E, DerJ.add_mem hD hE, by rw [Submodule.coe_add, map_add]; abel⟩
  smul_mem' := by
    rintro r _ ⟨x, D, hD, rfl⟩
    exact ⟨r • x, r • D, DerJ.smul_mem r hD, by rw [Submodule.coe_smul, map_smul, smul_add]⟩
  lie_mem' := by
    rintro _ _ ⟨x, D, hD, rfl⟩ ⟨y, E, hE, rfl⟩
    refine ⟨derV ⟨D, hD⟩ y - derV ⟨E, hE⟩ x, br x y + ⁅D, E⁆,
      DerJ.add_mem (br_mem_DerJ _ _) (DerJ.lie_mem hD hE), ?_⟩
    have h1 : ⁅D, L (y : J)⁆ = L (D y) := DerJ.lie_L hD _
    have h2 : ⁅E, L (x : J)⁆ = L (E x) := DerJ.lie_L hE _
    rw [add_lie, lie_add, lie_add, h1, ← lie_skew (L (x : J)) E, h2, Submodule.coe_sub, map_sub,
      br_eq_lie, coe_derV, coe_derV]
    abel

lemma DerJ.trace_eq_zero {D : Module.End ℝ J} (hD : D ∈ DerJ) : LinearMap.trace ℝ J D = 0 := by
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ J)]
  refine sum_eq_zero fun i _ => ?_
  have h := DerJ.inner_left hD (stdOrthonormalBasis ℝ J i) (stdOrthonormalBasis ℝ J i)
  rw [real_inner_comm] at h
  linarith

/-- **Proposition 4.1**: `L(V) ⊕ Der(J)` consists of the elements of `str(J)` with trace zero. -/
theorem mem_redStr {A : Module.End ℝ J} :
    A ∈ redStr ↔ A ∈ strJ ∧ LinearMap.trace ℝ J A = 0 := by
  constructor
  · rintro ⟨u, D, hD, rfl⟩
    refine ⟨⟨u, D, hD, rfl⟩, ?_⟩
    rw [map_add, trace_L, DerJ.trace_eq_zero hD, tr_coe]; ring
  · rintro ⟨⟨x, D, hD, rfl⟩, h⟩
    rw [map_add, trace_L, DerJ.trace_eq_zero hD, add_zero] at h
    exact ⟨⟨x, mem_V.2 (by linarith)⟩, D, hD, rfl⟩

/-- **Proposition 4.1**: `str(J) = ℝ I ⊕ (L(V) ⊕ Der(J))`. -/
theorem strJ_eq : strJ.toSubmodule = Submodule.span ℝ {LinearMap.id} ⊔ redStr.toSubmodule ∧
    Disjoint (Submodule.span ℝ {(LinearMap.id : Module.End ℝ J)}) redStr.toSubmodule := by
  constructor
  · apply le_antisymm
    · intro A hA
      obtain ⟨p, hp, -⟩ := (strJ_unique A).1 hA
      rw [hp, add_assoc]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        ⟨p.2.1, p.2.2.1, p.2.2.2, rfl⟩
    · refine sup_le ?_ ?_
      · rw [Submodule.span_le]
        rintro _ rfl
        exact ⟨1, 0, DerJ.zero_mem, by rw [L_one, add_zero]⟩
      · rintro A ⟨u, D, hD, rfl⟩
        exact ⟨u, D, hD, rfl⟩
  · rw [Submodule.disjoint_def]
    intro A h1 h2
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 h1
    have h3 := (mem_redStr.1 h2).2
    rw [map_smul, LinearMap.trace_id, finrank_J, smul_eq_mul] at h3
    have h4 : r = 0 := by push_cast at h3; linarith
    rw [h4, zero_smul]

/-- **Proposition 4.1**: `dim (L(V) ⊕ Der(J)) = 78`. -/
theorem finrank_redStr : Module.finrank ℝ redStr = 78 := by
  let e : (V × DerJ) ≃ₗ[ℝ] redStr :=
    { toFun := fun p => ⟨L (p.1 : J) + p.2.1, p.1, p.2.1, p.2.2, rfl⟩
      map_add' := fun p q => Subtype.ext (by
        change L ((p.1 + q.1 : V) : J) + (p.2.1 + q.2.1) =
          (L (p.1 : J) + p.2.1) + (L (q.1 : J) + q.2.1)
        rw [Submodule.coe_add, map_add]; module)
      map_smul' := fun r p => Subtype.ext (by
        change L ((r • p.1 : V) : J) + r • p.2.1 = r • (L (p.1 : J) + p.2.1)
        rw [Submodule.coe_smul, map_smul, smul_add])
      invFun := fun A => (pi0 (A.1 1), ⟨A.1 - L (A.1 1), strJ_sub_mem (mem_redStr.1 A.2).1⟩)
      left_inv := fun p => Prod.ext (by
        change pi0 ((L (p.1 : J) + p.2.1) 1) = p.1
        rw [L_add_der_one _ p.2.2, pi0_coe]) (Subtype.ext (by
        change L (p.1 : J) + p.2.1 - L ((L (p.1 : J) + p.2.1) 1) = p.2.1
        rw [L_add_der_one _ p.2.2]; module))
      right_inv := fun A => Subtype.ext (by
        obtain ⟨_, u, D, hD, rfl⟩ := A
        change L (pi0 ((L (u : J) + D) 1) : J) + (L (u : J) + D - L ((L (u : J) + D) 1)) = _
        rw [L_add_der_one _ hD, pi0_coe]; module) }
  rw [← e.finrank_eq, Module.finrank_prod, finrank_V, finrank_DerJ]

/-- The reduced structure algebra annihilates the cubic form: the derivative
`dN(x)[A x] = ⟨x#, A x⟩` is zero for `A` in `L(V) ⊕ Der(J)`. -/
theorem redStr_sharp {A : Module.End ℝ J} (hA : A ∈ redStr) (x : J) : ⟪sharp x, A x⟫ = 0 := by
  obtain ⟨u, D, hD, rfl⟩ := hA
  have h1 : ⟪sharp x, (u : J) * x⟫ = 0 := by
    rw [mul_comm, inner_mul_right, sharp_mul_self, real_inner_smul_left, inner_one_coe, mul_zero]
  have h2 : ⟪x * x, D x⟫ = 0 := by
    have h3 := DerJ.inner_left hD x (x * x)
    have h4 : ⟪x, x * D x⟫ = ⟪x * x, D x⟫ := inner_mul_right _ _ _
    rw [hD, inner_add_right, mul_comm (D x) x, h4, real_inner_comm (x * x) (D x)] at h3
    linarith
  have h3 : ⟪x, D x⟫ = 0 := by
    have h4 := DerJ.inner_left hD x x
    rw [real_inner_comm] at h4; linarith
  rw [LinearMap.add_apply, inner_add_right]
  change ⟪sharp x, (u : J) * x⟫ + _ = 0
  rw [h1, sharp_eq, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    h2, h3, inner_one_left, DerJ.tr_apply hD]
  ring

end AlbertPairChannels
