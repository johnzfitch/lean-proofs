/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Theorem 3.2: the decomposition `V ⊗ V = R₁ ⊕ R₂₆ ⊕ R₅₂ ⊕ R₂₇₃ ⊕ R₃₂₄` under `F₄ = Aut(J)`.

The paper finds the constituents with highest weights. Here the five projectors of Appendix A are
equivariant, nonzero, orthogonal and have sum `1`, and the algebra of the equivariant endomorphisms
of `V ⊗ V` has dimension at most five, because an invariant form in four arguments on `V` is
determined by five values (`inv4_V`). So the five projectors are a basis of this algebra, and this
gives that their images are irreducible, pairwise not isomorphic, and have only the real numbers as
equivariant endomorphisms (`IsSplitting`).
-/
import AlbertPairChannels.Projectors
import AlbertPairChannels.Commutant
import AlbertPairChannels.Invariants

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J TensorProduct Representation
open LinearMap (adjoint)
open scoped RealInnerProductSpace

/-! ### The representations -/

/-- The action of `F₄` on `J`. -/
def rhoJ : Representation ℝ F4 J where
  toFun g := g.1.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The action of `F₄` on `V`. -/
noncomputable def rhoV : Representation ℝ F4 V where
  toFun g := (F4.onV g).toLinearEquiv.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma rhoJ_apply (g : F4) (x : J) : rhoJ g x = g x := rfl
@[simp] lemma rhoV_apply (g : F4) (x : V) : rhoV g x = F4.onV g x := rfl

/-- The action of `F₄` on `Der(J)`, `D ↦ g D g⁻¹`. -/
noncomputable def rhoD : Representation ℝ F4 DerJ where
  toFun g :=
    { toFun := fun D => ⟨g.1.toLinearMap ∘ₗ D.1 ∘ₗ (g⁻¹).1.toLinearMap, fun x y => by
        change g (D.1 (g⁻¹ (x * y))) = g (D.1 (g⁻¹ x)) * y + x * g (D.1 (g⁻¹ y))
        rw [F4.map_mul, D.2, F4.map_add, F4.map_mul, F4.map_mul, F4.apply_inv, F4.apply_inv]⟩
      map_add' := fun D E => Subtype.ext (LinearMap.ext fun x => F4.map_add g _ _)
      map_smul' := fun r D => Subtype.ext (LinearMap.ext fun x => F4.map_smul g _ r) }
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma rhoD_apply (g : F4) (D : DerJ) (x : J) : (rhoD g D).1 x = g (D.1 (g⁻¹ x)) := rfl

/-- The action of `F₄` on `V ⊗ V`. -/
noncomputable abbrev rhoVV : Representation ℝ F4 (V ⊗[ℝ] V) := rhoV.tprod rhoV

lemma rhoJ_ortho : IsOrtho rhoJ := fun g x y => F4.inner_map g x y

lemma rhoV_ortho : IsOrtho rhoV := fun g x y => F4.inner_map g x y

lemma rhoVV_ortho : IsOrtho rhoVV := rhoV_ortho.tprod rhoV_ortho

lemma rhoVV_tmul (g : F4) (x y : V) : rhoVV g (x ⊗ₜ y) = F4.onV g x ⊗ₜ F4.onV g y := by
  rw [tprod_apply, map_tmul]; rfl

lemma rhoD_ortho : IsOrtho rhoD := fun g D E => by
  rw [inner_der, inner_der]
  have h : (rhoD g D).1 ∘ₗ (rhoD g E).1 = g.1.conj (D.1 ∘ₗ E.1) := LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, rhoD_apply, rhoD_apply, F4.inv_apply]; rfl
  rw [h, LinearMap.trace_conj']

section adj

variable {G A B : Type*} [Group G] [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {a : Representation ℝ G A} {b : Representation ℝ G B}

/-- The adjoint of an equivariant map between orthogonal representations is equivariant. -/
noncomputable def adjI (ha : IsOrtho a) (hb : IsOrtho b) (f : IntertwiningMap a b) :
    IntertwiningMap b a :=
  ⟨adjoint f.toLinearMap, fun g => LinearMap.ext fun x => ext_inner_right ℝ fun y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    have h : y = a g (a g⁻¹ y) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [h, ha, LinearMap.adjoint_inner_left, IntertwiningMap.toLinearMap_apply,
      IntertwiningMap.isIntertwining, hb]; rfl⟩

lemma adjI_toLinearMap (ha : IsOrtho a) (hb : IsOrtho b) (f : IntertwiningMap a b) :
    (adjI ha hb f).toLinearMap = adjoint f.toLinearMap := rfl

end adj

/-! ### The projectors are equivariant -/

/-- `C` is equivariant. -/
noncomputable def crossI : IntertwiningMap rhoVV rhoV := ⟨crossT, fun g => by
  refine TensorProduct.ext' fun x y => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, rhoVV_tmul, crossT_eq, crossT_eq, F4.vm_map,
    map_smul]; rfl⟩

lemma L_map_apply (g : F4) (x y : J) : g (L x (g⁻¹ y)) = L (g x) y := by
  change g (x * g⁻¹ y) = g x * y
  rw [F4.map_mul, F4.apply_inv]

/-- `β` is equivariant. -/
noncomputable def brI : IntertwiningMap rhoVV rhoD := ⟨brT, fun g => by
  refine TensorProduct.ext' fun x y => Subtype.ext (LinearMap.ext fun z => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, rhoVV_tmul, coe_brT_tmul, rhoD_apply,
    coe_brT_tmul, br_apply, br_apply, F4.map_sub, F4.map_mul, F4.map_mul, F4.map_mul, F4.map_mul,
    F4.apply_inv]; rfl⟩

/-- The exchange of the factors is equivariant. -/
noncomputable def swapI : IntertwiningMap rhoVV rhoVV := ⟨swapT, fun g => by
  refine TensorProduct.ext' fun x y => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, rhoVV_tmul, swapT_tmul, swapT_tmul, rhoVV_tmul]⟩

/-- `δ` is invariant. -/
lemma rhoVV_delta (g : F4) : rhoVV g delta = delta := by
  refine TensorProduct.ext_iff_inner_right.2 fun x y => ?_
  have h := rhoVV_ortho g delta (rhoVV g⁻¹ (x ⊗ₜ y))
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
    rhoVV_tmul, inner_delta_tmul] at h
  rw [h, inner_delta_tmul, ← (F4.onV g).inner_map_map, F4.onV_apply_inv, F4.onV_apply_inv]

/-- `Π₁` is equivariant. -/
noncomputable def Pi1I : IntertwiningMap rhoVV rhoVV := ⟨Pi1, fun g => LinearMap.ext fun θ => by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Pi1_apply, Pi1_apply, map_smul, rhoVV_delta]
  nth_rw 1 [← rhoVV_delta g]
  rw [rhoVV_ortho]⟩

/-- `Π₂₆` as an equivariant map. -/
noncomputable def Pi26I : IntertwiningMap rhoVV rhoVV :=
  (3 / 28 : ℝ) • (adjI rhoVV_ortho rhoV_ortho crossI).comp crossI

/-- `Π₅₂` as an equivariant map. -/
noncomputable def Pi52I : IntertwiningMap rhoVV rhoVV :=
  (1 / 9 : ℝ) • (adjI rhoVV_ortho rhoD_ortho brI).comp brI

/-- The five projectors as equivariant maps. -/
noncomputable def PrI : Fin 5 → IntertwiningMap rhoVV rhoVV :=
  ![Pi1I, Pi26I, Pi52I, (1 / 2 : ℝ) • (1 - swapI) - Pi52I,
    (1 / 2 : ℝ) • (1 + swapI) - Pi1I - Pi26I]

lemma PrI_toLinearMap (i : Fin 5) : (PrI i).toLinearMap = Pr i := by
  fin_cases i <;> rfl

lemma PrI_apply (i : Fin 5) (θ : V ⊗[ℝ] V) : PrI i θ = Pr i θ :=
  LinearMap.congr_fun (PrI_toLinearMap i) θ

/-! ### The algebra of equivariant endomorphisms -/

section forms

variable (ι : J →ₗ[ℝ] V)

/-- `(x, y) ↦ ι x ⊗ ι y`. -/
noncomputable def mkι : J →ₗ[ℝ] J →ₗ[ℝ] V ⊗[ℝ] V := (TensorProduct.mk ℝ V V).compl₁₂ ι ι

/-- The form `(z, w) ↦ ⟨θ, z ⊗ w⟩`. -/
noncomputable def pairL : V ⊗[ℝ] V →ₗ[ℝ] J →ₗ[ℝ] J →ₗ[ℝ] ℝ where
  toFun θ := LinearMap.mk₂ ℝ (fun z w => ⟪θ, pi0 z ⊗ₜ[ℝ] pi0 w⟫)
    (fun x y z => by rw [map_add, add_tmul, inner_add_right])
    (fun r x y => by rw [map_smul, ← smul_tmul', inner_smul_right]; rfl)
    (fun x y z => by rw [map_add, tmul_add, inner_add_right])
    fun r x y => by rw [map_smul, tmul_smul, inner_smul_right]; rfl
  map_add' θ η := LinearMap.ext₂ fun z w =>
    (inner_add_left θ η (pi0 z ⊗ₜ[ℝ] pi0 w) : _)
  map_smul' r θ := LinearMap.ext₂ fun z w => by
    change ⟪r • θ, pi0 z ⊗ₜ[ℝ] pi0 w⟫ = r * ⟪θ, pi0 z ⊗ₜ[ℝ] pi0 w⟫
    exact real_inner_smul_left _ _ _

/-- The form `(x, y, z, w) ↦ ⟨A (x ⊗ y), z ⊗ w⟩` of an endomorphism `A` of `V ⊗ V`, extended to `J`
by the projection `J → V`. -/
noncomputable def formV : Module.End ℝ (V ⊗[ℝ] V) →ₗ[ℝ] Form4 J where
  toFun A := (mkι pi0).compr₂ (pairL ∘ₗ A)
  map_add' _ _ := LinearMap.ext₂ fun _ _ => map_add pairL _ _
  map_smul' _ _ := LinearMap.ext₂ fun _ _ => map_smul pairL _ _

lemma formV_apply (A : Module.End ℝ (V ⊗[ℝ] V)) (x y z w : J) :
    formV A x y z w = ⟪A (pi0 x ⊗ₜ pi0 y), pi0 z ⊗ₜ[ℝ] pi0 w⟫ := rfl

end forms

lemma formV_injective {A : Module.End ℝ (V ⊗[ℝ] V)} (h : formV A = 0) : A = 0 :=
  ext_form fun x y z w => by
    have := formV_apply A x y z w
    rw [h] at this
    simp only [pi0_coe] at this
    rw [← this, LinearMap.zero_apply (x ⊗ₜ y), inner_zero_left]; rfl

lemma formV_inv (A : IntertwiningMap rhoVV rhoVV) (g : F4) (x y z w : J) :
    formV A.toLinearMap (g x) (g y) (g z) (g w) = formV A.toLinearMap x y z w := by
  rw [formV_apply, formV_apply, F4.pi0_map, F4.pi0_map, F4.pi0_map, F4.pi0_map, ← rhoVV_tmul,
    ← rhoVV_tmul, IntertwiningMap.toLinearMap_apply, IntertwiningMap.isIntertwining, rhoVV_ortho]
  rfl

/-- The algebra of the equivariant endomorphisms of `V ⊗ V` has dimension at most `5`. -/
theorem finrank_endVV_le : Module.finrank ℝ (IntertwiningMap rhoVV rhoVV) ≤ 5 := by
  let f : IntertwiningMap rhoVV rhoVV →ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun A i => val (formV A.toLinearMap) (freeV.get i)
      map_add' := fun A B => funext fun i => by
        simp only [IntertwiningMap.add_toLinearMap, map_add]; rfl
      map_smul' := fun r A => funext fun i => by
        simp only [IntertwiningMap.toLinearMap_smul, map_smul]; rfl }
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun A hA => IntertwiningMap.ext (formV_injective ?_)
    refine inv4_V (formV_inv A) ?_ ?_ ?_ ?_ ?_
    · intro y z w
      rw [formV_apply, pi0_one, zero_tmul, map_zero, inner_zero_left]
    · intro y z w
      rw [formV_apply, pi0_one, tmul_zero, map_zero, inner_zero_left]
    · intro y z w
      rw [formV_apply, pi0_one, zero_tmul, inner_zero_right]
    · intro y z w
      rw [formV_apply, pi0_one, tmul_zero, inner_zero_right]
    · intro I hI
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hI
      exact congrFun hA i
  have := LinearMap.finrank_le_finrank_of_injective hf
  rwa [Module.finrank_fin_fun] at this

lemma rk_pos (i : Fin 5) : 0 < rk i := by revert i; decide

/-- The five projectors are nonzero orthogonal idempotents with sum `1`. -/
theorem PrI_splitting : IsSplitting PrI where
  mul i j := IntertwiningMap.ext (by
    have h := Pr_mul i j
    rw [← PrI_toLinearMap, ← PrI_toLinearMap] at h
    split_ifs with hij
    · rw [ite_eq_left hij] at h; exact h
    · rw [ite_eq_right hij] at h; exact h)
  sum := IntertwiningMap.ext (by
    rw [IntertwiningMap.toLinearMap_sum]
    simp only [PrI_toLinearMap]
    exact Pr_sum)
  ne i h := by
    have h1 := finrank_Pr i
    rw [← PrI_toLinearMap, h, IntertwiningMap.zero_toLinearMap, LinearMap.range_zero,
      finrank_bot] at h1
    exact (rk_pos i).ne h1

/-- The constituents `R₁, R₂₆, R₅₂, R₂₇₃, R₃₂₄` of `V ⊗ V`, in this order. -/
noncomputable def R (i : Fin 5) : Subrepresentation rhoVV := (PrI i).range

/-- The action of `F₄` on a constituent. -/
noncomputable abbrev rhoR (i : Fin 5) : Representation ℝ F4 (R i).toSubmodule :=
  (R i).toRepresentation

lemma mem_R {i : Fin 5} {θ : V ⊗[ℝ] V} : θ ∈ (R i).toSubmodule ↔ Pr i θ = θ := by
  constructor
  · rintro ⟨η, rfl⟩
    have h := PrI_splitting.apply_self i η
    rw [PrI_apply] at h
    exact h
  · intro h; exact ⟨θ, (PrI_apply i θ).trans h⟩

/-- **Theorem 3.2, dimensions**: `1, 26, 52, 273, 324`. -/
theorem finrank_R (i : Fin 5) : Module.finrank ℝ (R i).toSubmodule = rk i := by
  rw [← finrank_Pr i, ← PrI_toLinearMap]; rfl

/-- The algebra of the equivariant endomorphisms of `V ⊗ V` has dimension `5`. -/
theorem finrank_endVV : Module.finrank ℝ (IntertwiningMap rhoVV rhoVV) = 5 :=
  PrI_splitting.finrank_eq finrank_endVV_le

/-- **Theorem 3.2, the decomposition**: `V ⊗ V` is the direct sum of the five constituents. -/
theorem ledger_isInternal : DirectSum.IsInternal fun i => (R i).toSubmodule := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_iff_forall_dfinsupp]
    intro i x v hx
    refine Subtype.ext ?_
    have hx' : (DFinsupp.lsum ℕ (fun i => (R i).toSubmodule.subtype)) (DFinsupp.erase i v) =
        x.1 := hx
    have h1 : Pr i x.1 = x.1 := mem_R.1 x.2
    rw [← h1, ← hx', DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum, map_sum]
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp
    · change Pr i ((DFinsupp.erase i v j).1) = 0
      rw [← mem_R.1 (DFinsupp.erase i v j).2, ← PrI_apply, ← PrI_apply]
      exact PrI_splitting.apply_ne (Ne.symm hj) _
  · rw [eq_top_iff]
    intro θ _
    rw [← PrI_splitting.sum_apply θ]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨θ, rfl⟩

/-- The decomposition as an equivalence of representations. -/
noncomputable def ledgerEquiv : rhoVV.Equiv (multRep rhoR fun _ => 1) := PrI_splitting.equiv

/-- **Theorem 3.2, irreducibility** of the five constituents. -/
theorem ledger_irreducible (i : Fin 5) : (rhoR i).IsIrreducible :=
  PrI_splitting.irreducible rhoVV_ortho finrank_endVV_le i

/-- **Theorem 3.2, multiplicity one**: an equivariant map between different constituents is
zero. -/
theorem ledger_hom_eq_zero {i j : Fin 5} (h : i ≠ j) (f : IntertwiningMap (rhoR i) (rhoR j)) :
    f = 0 := PrI_splitting.range_hom_eq_zero finrank_endVV_le h f

/-- **Theorem 3.2, multiplicity one**: the constituents are pairwise not isomorphic. -/
theorem ledger_not_iso {i j : Fin 5} (h : i ≠ j) : IsEmpty ((rhoR i).Equiv (rhoR j)) := by
  refine ⟨fun e => ?_⟩
  have h1 := ledger_hom_eq_zero h e.toIntertwiningMap
  have h2 : Module.finrank ℝ (R i).toSubmodule = 0 := by
    refine (Module.finrank_eq_zero_iff_of_free ℝ _).2 ⟨fun x y => ?_⟩
    have h3 : ∀ x, e x = 0 := fun x => congrArg (fun f : IntertwiningMap _ _ => f x) h1
    exact e.injective ((h3 x).trans (h3 y).symm)
  rw [finrank_R] at h2
  exact (rk_pos i).ne' h2

/-- **Theorem 3.2, absolute irreducibility**: the equivariant endomorphisms of a constituent are
the real numbers. -/
theorem ledger_end (i : Fin 5) : Module.finrank ℝ (IntertwiningMap (rhoR i) (rhoR i)) = 1 :=
  PrI_splitting.finrank_end finrank_endVV_le i

/-! ### The symmetric and the alternating square -/

/-- The symmetric tensors. -/
noncomputable def Sym2V : Submodule ℝ (V ⊗[ℝ] V) := LinearMap.ker (swapT - 1)

/-- The antisymmetric tensors. -/
noncomputable def Alt2V : Submodule ℝ (V ⊗[ℝ] V) := LinearMap.ker (swapT + 1)

lemma mem_Sym2V {θ : V ⊗[ℝ] V} : θ ∈ Sym2V ↔ swapT θ = θ := by
  rw [Sym2V, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]

lemma mem_Alt2V {θ : V ⊗[ℝ] V} : θ ∈ Alt2V ↔ swapT θ = -θ := by
  rw [Alt2V, LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, add_eq_zero_iff_eq_neg]

/-- `swapT Π_R = ± Π_R`, with the sign `+` for `1, 26, 324`. -/
lemma swapT_Pr (i : Fin 5) (θ : V ⊗[ℝ] V) :
    swapT (Pr i θ) = (![1, 1, -1, -1, 1] i : ℝ) • Pr i θ := by
  have h1 : swapT (Pi1 θ) = Pi1 θ := LinearMap.congr_fun s1 θ
  have h2 : swapT (Pi26 θ) = Pi26 θ := LinearMap.congr_fun s2 θ
  have h3 : swapT (Pi52 θ) = -Pi52 θ := LinearMap.congr_fun s3 θ
  have h4 : swapT (swapT θ) = θ := LinearMap.congr_fun swapT_mul_self θ
  fin_cases i
  · exact h1.trans (one_smul ℝ _).symm
  · exact h2.trans (one_smul ℝ _).symm
  · exact h3.trans (neg_one_smul ℝ _).symm
  · change swapT ((1 / 2 : ℝ) • (θ - swapT θ) - Pi52 θ) =
      (-1 : ℝ) • ((1 / 2 : ℝ) • (θ - swapT θ) - Pi52 θ)
    rw [map_sub, map_smul, map_sub, h3, h4]; module
  · change swapT ((1 / 2 : ℝ) • (θ + swapT θ) - Pi1 θ - Pi26 θ) =
      (1 : ℝ) • ((1 / 2 : ℝ) • (θ + swapT θ) - Pi1 θ - Pi26 θ)
    rw [map_sub, map_sub, map_smul, map_add, h1, h2, h4]; module

lemma sum_Pr_apply (θ : V ⊗[ℝ] V) : Pr 0 θ + Pr 1 θ + Pr 2 θ + Pr 3 θ + Pr 4 θ = θ := by
  have h := LinearMap.congr_fun Pr_sum θ
  rwa [Fin.sum_univ_five] at h

lemma Pr_mem_R (i : Fin 5) (θ : V ⊗[ℝ] V) : Pr i θ ∈ (R i).toSubmodule := ⟨θ, PrI_apply i θ⟩

/-- **Theorem 3.2**: `Sym² V = R₁ ⊕ R₂₆ ⊕ R₃₂₄`. The sum is direct by `ledger_isInternal`. -/
theorem sym_split : Sym2V = (R 0).toSubmodule ⊔ (R 1).toSubmodule ⊔ (R 4).toSubmodule := by
  apply le_antisymm
  · intro θ hθ
    have h := swapT_Pr 2 θ
    have h' := swapT_Pr 3 θ
    have c : ∀ i, swapT (Pr i θ) = Pr i θ := fun i => by
      have e1 : swapI * PrI i = PrI i * swapI := by
        refine IntertwiningMap.ext ?_
        change swapT * (PrI i).toLinearMap = (PrI i).toLinearMap * swapT
        rw [PrI_toLinearMap]
        fin_cases i
        · exact s1.trans s1'.symm
        · exact s2.trans s2'.symm
        · exact s3.trans s3'.symm
        · change swapT * ((1 / 2 : ℝ) • (1 - swapT) - Pi52) =
            ((1 / 2 : ℝ) • (1 - swapT) - Pi52) * swapT
          rw [mul_sub, sub_mul, s3, s3', mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one,
            one_mul]
        · change swapT * ((1 / 2 : ℝ) • (1 + swapT) - Pi1 - Pi26) =
            ((1 / 2 : ℝ) • (1 + swapT) - Pi1 - Pi26) * swapT
          rw [mul_sub, mul_sub, sub_mul, sub_mul, s1, s1', s2, s2', mul_smul_comm, smul_mul_assoc,
            mul_add, add_mul, mul_one, one_mul]
      have e2 := congrArg (fun f : IntertwiningMap rhoVV rhoVV => f θ) e1
      have e3 : swapT (Pr i θ) = Pr i (swapT θ) := by
        rw [← PrI_apply, ← PrI_apply]; exact e2
      rw [e3, mem_Sym2V.1 hθ]
    have h2 : Pr 2 θ = 0 := eq_zero_of_eq_neg ((c 2).symm.trans (h.trans (neg_one_smul ℝ _)))
    have h3 : Pr 3 θ = 0 := eq_zero_of_eq_neg ((c 3).symm.trans (h'.trans (neg_one_smul ℝ _)))
    rw [← sum_Pr_apply θ, h2, h3, add_zero, add_zero]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup (Pr_mem_R 0 θ) (Pr_mem_R 1 θ)) (Pr_mem_R 4 θ)
  · refine sup_le (sup_le ?_ ?_) ?_ <;> intro θ hθ <;> rw [mem_Sym2V, ← mem_R.1 hθ, swapT_Pr] <;>
      exact one_smul ℝ _

/-- **Theorem 3.2**: `Λ² V = R₅₂ ⊕ R₂₇₃`. The sum is direct by `ledger_isInternal`. -/
theorem alt_split : Alt2V = (R 2).toSubmodule ⊔ (R 3).toSubmodule := by
  apply le_antisymm
  · intro θ hθ
    have h : Pr 2 θ + Pr 3 θ = θ := by
      change Pi52 θ + ((1 / 2 : ℝ) • (θ - swapT θ) - Pi52 θ) = θ
      rw [mem_Alt2V.1 hθ]; module
    rw [← h]
    exact Submodule.add_mem_sup (Pr_mem_R 2 θ) (Pr_mem_R 3 θ)
  · refine sup_le ?_ ?_ <;> intro θ hθ <;> rw [mem_Alt2V, ← mem_R.1 hθ, swapT_Pr] <;>
      exact neg_one_smul ℝ _

/-- **Theorem 4.3**: `R₂₇₃` is the kernel of `β`, and of the moment map, on `Λ² V`. -/
theorem ker_brT : (R 3).toSubmodule = Alt2V ⊓ LinearMap.ker brT ∧
    (R 3).toSubmodule = Alt2V ⊓ LinearMap.ker moment := by
  rw [ker_moment, and_self]
  have h0 : ∀ θ, Pr 3 θ = (1 / 2 : ℝ) • (θ - swapT θ) - (1 / 9 : ℝ) • adjoint brT (brT θ) :=
    fun θ => rfl
  apply le_antisymm
  · intro θ hθ
    refine ⟨alt_split ▸ Submodule.mem_sup_right hθ, ?_⟩
    have h := PrI_splitting.apply_ne (show (2 : Fin 5) ≠ 3 by decide) θ
    rw [PrI_apply, PrI_apply, mem_R.1 hθ] at h
    have h1 : (1 / 9 : ℝ) • adjoint brT (brT θ) = 0 := h
    have h2 : adjoint brT (brT θ) = 0 := (smul_eq_zero.1 h1).resolve_left (by norm_num)
    change brT θ = 0
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← LinearMap.adjoint_inner_left, h2, inner_zero_left]
  · rintro θ ⟨h1, h2⟩
    refine mem_R.2 ?_
    rw [h0, LinearMap.mem_ker.1 h2, mem_Alt2V.1 h1, map_zero]; module

end AlbertPairChannels
