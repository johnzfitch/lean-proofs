/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Propositions 3.12 and 4.17 and the count of Proposition 4.6 for the pointwise stabilizer `H` of the
diagonal frame (in the paper: `Spin(8)`).

`HasTable ρ m` says that the representation `ρ` of `H` is the direct sum of the eleven irreducible
representations of `FrameTable.lean` with the multiplicities `m`. The tables of `J`, `V`, `J ⊗ J`,
`V ⊗ V`, `Λ²V`, `Der(J)` and `str(J)` are proved by writing down that many equivariant maps on the
constituents, which are jointly injective, and by comparing the dimensions. All the dimensions of
the spaces of equivariant maps are sums of products of multiplicities (`finrank_table`):

* `dim Hom_H(V³, V) = 181` and `dim Hom_H(J³, J) = 360` (`frame_ladder`),
* `dim End_H(J) = 12` and `dim End_H(V) = 7` (`frame_commutant`),
* `dim Hom_H(V ⊗ V, str(J)) = 60`, with the shares `3, 12, 7, 17, 21` of the five constituents of
  `V ⊗ V` (`frame_lifts`).
-/
import AlbertPairChannels.FrameTable
import Mathlib.RingTheory.Flat.Basic

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J TensorProduct Representation
open LinearMap (adjoint)
open scoped RealInnerProductSpace

/-! ### Dimensions of spaces of equivariant maps -/

section general

variable {G : Type*} [Group G]

/-- Equivalent sources give the same equivariant maps. -/
noncomputable def interLeft {A B C : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] [AddCommGroup C] [Module ℝ C] {a : Representation ℝ G A} {b : Representation ℝ G B}
    {c : Representation ℝ G C} (e : a.Equiv b) :
    IntertwiningMap a c ≃ₗ[ℝ] IntertwiningMap b c where
  toFun f := f.comp e.symm.toIntertwiningMap
  invFun f := f.comp e.toIntertwiningMap
  left_inv f := IntertwiningMap.ext (LinearMap.ext fun x => by simp)
  right_inv f := IntertwiningMap.ext (LinearMap.ext fun x => by simp)
  map_add' f f' := IntertwiningMap.ext (LinearMap.ext fun x => by simp)
  map_smul' r f := IntertwiningMap.ext (LinearMap.ext fun x => by simp)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Type*} [∀ i, AddCommGroup (U i)]
  [∀ i, Module ℝ (U i)] {σ : ∀ i, Representation ℝ G (U i)} {m : ι → ℕ}

lemma mult_sum (x : ∀ i, Fin (m i) → U i) : ∑ i, ∑ k, multIncl σ m i k (x i k) = x := by
  funext j l
  rw [Finset.sum_apply, Finset.sum_apply, sum_eq_single j]
  · rw [Finset.sum_apply, Finset.sum_apply, sum_eq_single l]
    · rw [multIncl_apply, Pi.single_eq_same, Pi.single_eq_same]
    · intro k _ hk
      rw [multIncl_apply, Pi.single_eq_same, Pi.single_eq_of_ne hk.symm]
    · simp
  · intro i _ hi
    rw [Finset.sum_apply, Finset.sum_apply]
    refine sum_eq_zero fun k _ => ?_
    rw [multIncl_apply, Pi.single_eq_of_ne hi.symm]; rfl
  · simp

/-- An equivariant map of a sum is a family of equivariant maps of the summands. -/
noncomputable def multLeft {A : Type*} [AddCommGroup A] [Module ℝ A] (a : Representation ℝ G A) :
    IntertwiningMap (multRep σ m) a ≃ₗ[ℝ] ∀ i, Fin (m i) → IntertwiningMap (σ i) a where
  toFun f i k := f.comp (multIncl σ m i k)
  map_add' f f' := funext fun i => funext fun k => IntertwiningMap.ext rfl
  map_smul' r f := funext fun i => funext fun k => IntertwiningMap.ext rfl
  invFun f := ∑ i, ∑ k, (f i k).comp (multProj σ m i k)
  left_inv f := IntertwiningMap.ext (LinearMap.ext fun x => by
    change (∑ i, ∑ k, (f.comp (multIncl σ m i k)).comp (multProj σ m i k)) x = f x
    rw [IntertwiningMap.sum_apply]
    conv_rhs => rw [← mult_sum (σ := σ) x, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [IntertwiningMap.sum_apply, map_sum]; rfl)
  right_inv f := funext fun j => funext fun l => IntertwiningMap.ext (LinearMap.ext fun x => by
    change (∑ i, ∑ k, (f i k).comp (multProj σ m i k)) (multIncl σ m j l x) = f j l x
    rw [IntertwiningMap.sum_apply, sum_eq_single j]
    · rw [IntertwiningMap.sum_apply, sum_eq_single l]
      · rw [IntertwiningMap.comp_apply, multProj_apply, multIncl_apply, Pi.single_eq_same,
          Pi.single_eq_same]
      · intro k _ hk
        rw [IntertwiningMap.comp_apply, multProj_apply, multIncl_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hk, map_zero]
      · simp
    · intro i _ hi
      rw [IntertwiningMap.sum_apply]
      refine sum_eq_zero fun k _ => ?_
      rw [IntertwiningMap.comp_apply, multProj_apply, multIncl_apply, Pi.single_eq_of_ne hi]
      exact map_zero _
    · simp)

/-- An equivariant map into a sum is a family of equivariant maps into the summands. -/
noncomputable def multRight {A : Type*} [AddCommGroup A] [Module ℝ A] (a : Representation ℝ G A) :
    IntertwiningMap a (multRep σ m) ≃ₗ[ℝ] ∀ i, Fin (m i) → IntertwiningMap a (σ i) where
  toFun f i k := (multProj σ m i k).comp f
  map_add' _ _ := funext fun _ => funext fun _ => IntertwiningMap.ext rfl
  map_smul' _ _ := funext fun _ => funext fun _ => IntertwiningMap.ext rfl
  invFun f := ⟨LinearMap.pi fun i => LinearMap.pi fun k => (f i k).toLinearMap, fun g =>
    LinearMap.ext fun x => funext fun i => funext fun k =>
      IntertwiningMap.isIntertwining _ _ (f i k) g x⟩
  left_inv _ := IntertwiningMap.ext rfl
  right_inv _ := funext fun _ => funext fun _ => IntertwiningMap.ext rfl

variable [∀ i, FiniteDimensional ℝ (U i)]

omit [DecidableEq ι] in
lemma finrank_multLeft {A : Type*} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    (a : Representation ℝ G A) : Module.finrank ℝ (IntertwiningMap (multRep σ m) a) =
      ∑ i, m i * Module.finrank ℝ (IntertwiningMap (σ i) a) := by
  classical
  rw [(multLeft (σ := σ) (m := m) a).finrank_eq, Module.finrank_pi_fintype]
  refine sum_congr rfl fun i _ => ?_
  rw [Module.finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

omit [DecidableEq ι] in
lemma finrank_multRight {A : Type*} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    (a : Representation ℝ G A) : Module.finrank ℝ (IntertwiningMap a (multRep σ m)) =
      ∑ i, m i * Module.finrank ℝ (IntertwiningMap a (σ i)) := by
  rw [(multRight (σ := σ) (m := m) a).finrank_eq, Module.finrank_pi_fintype]
  refine sum_congr rfl fun i _ => ?_
  rw [Module.finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

end general

/-- The restriction of an equivalence to `H`. -/
noncomputable def resE {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    {a : Representation ℝ F4 A} {b : Representation ℝ F4 B} (e : a.Equiv b) :
    (resH a).Equiv (resH b) :=
  Representation.Equiv.mk e.toLinearEquiv fun g => e.toIntertwiningMap.isIntertwining' g.1

/-! ### Tables of multiplicities -/

/-- The representation `ρ` of `H` is the direct sum of the eleven irreducible representations with
the multiplicities `m`. -/
def HasTable {A : Type*} [AddCommGroup A] [Module ℝ A] (ρ : Representation ℝ FrameAut A)
    (m : Ty → ℕ) : Prop := Nonempty (ρ.Equiv (multRep sigT m))

/-- The multiplicities, from the numbers for `1`, `28`, the `8`, the `35` and the `56`. All the
representations of `F₄` below are symmetric in the three entries. -/
def tab (a b c d e : ℕ) : Ty → ℕ
  | .one => a
  | .adj => b
  | .oct _ => c
  | .sym _ => d
  | .mix _ => e

lemma sum_Ty {M : Type*} [AddCommMonoid M] (f : Ty → M) : ∑ t, f t = f .one + f .adj +
    ∑ k, f (.oct k) + ∑ k, f (.sym k) + ∑ k, f (.mix k) := by
  let e : (Unit ⊕ Unit) ⊕ (Fin 3 ⊕ Fin 3) ⊕ Fin 3 ≃ Ty :=
    { toFun := Sum.elim (Sum.elim (fun _ => .one) fun _ => .adj)
        (Sum.elim (Sum.elim .oct .sym) .mix)
      invFun := fun
        | .one => .inl (.inl ())
        | .adj => .inl (.inr ())
        | .oct k => .inr (.inl (.inl k))
        | .sym k => .inr (.inl (.inr k))
        | .mix k => .inr (.inr k)
      left_inv := by rintro ((_ | _) | ((_ | _) | _)) <;> rfl
      right_inv := by rintro (_ | _ | _ | _ | _) <;> rfl }
  rw [← e.sum_comp]
  simp only [Fintype.sum_sum_type, univ_unique, sum_singleton]
  simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, add_assoc]

/-- Enough equivariant maps on the constituents give the table. -/
lemma HasTable.mk' {A : Type*} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    {ρ : Representation ℝ FrameAut A} {m : Ty → ℕ} {K : Ty → Type} [∀ t, Fintype (K t)]
    (c : ∀ t, K t → IntertwiningMap ρ (sigT t)) (hc : ∀ x, (∀ t k, c t k x = 0) → x = 0)
    (hK : ∀ t, Fintype.card (K t) = m t) (hd : Module.finrank ℝ A = ∑ t, m t * dT t) :
    HasTable ρ m := by
  have e : ∀ t, Nonempty (Fin (m t) ≃ K t) := fun t => ⟨(Fintype.equivFinOfCardEq (hK t)).symm⟩
  replace e : ∀ t, Fin (m t) ≃ K t := fun t => (e t).some
  let F : A →ₗ[ℝ] ∀ t, Fin (m t) → TyU t :=
    LinearMap.pi fun t => LinearMap.pi fun k => (c t (e t k)).toLinearMap
  refine ⟨Representation.Equiv.mk (LinearEquiv.ofInjectiveOfFinrankEq F ?_ ?_) fun g =>
    LinearMap.ext fun x => funext fun t => funext fun k =>
      IntertwiningMap.isIntertwining _ _ (c t (e t k)) g x⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => hc x fun t k => ?_
    have h : c t (e t ((e t).symm k)) x = 0 := congrFun (congrFun hx t) ((e t).symm k)
    rwa [Equiv.apply_symm_apply] at h
  · rw [hd, Module.finrank_pi_fintype]
    refine sum_congr rfl fun t _ => ?_
    rw [Module.finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, finrank_TyU]

/-- The dimension of the space of the equivariant maps is `∑ m_t n_t`. -/
theorem finrank_table {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    {a : Representation ℝ FrameAut A} {b : Representation ℝ FrameAut B} {m n : Ty → ℕ}
    (ha : HasTable a m) (hb : HasTable b n) :
    Module.finrank ℝ (IntertwiningMap a b) = ∑ t, m t * n t := by
  obtain ⟨e⟩ := ha
  obtain ⟨f⟩ := hb
  rw [(interLeft e).finrank_eq, (interRight f).finrank_eq, finrank_multLeft]
  refine sum_congr rfl fun t _ => ?_
  rw [finrank_multRight, sum_eq_single t, sigT_end, mul_one]
  · intro s _ hs
    have : Subsingleton (IntertwiningMap (sigT t) (sigT s)) :=
      ⟨fun f g => (sigT_hom_zero hs.symm f).trans (sigT_hom_zero hs.symm g).symm⟩
    rw [Module.finrank_zero_of_subsingleton, mul_zero]
  · simp

/-- The multiplicity of a constituent is the dimension of a space of equivariant maps. -/
theorem finrank_mult {B : Type*} [AddCommGroup B] [Module ℝ B] {b : Representation ℝ FrameAut B}
    {n : Ty → ℕ} (hb : HasTable b n) (t : Ty) :
    Module.finrank ℝ (IntertwiningMap (sigT t) b) = n t := by
  obtain ⟨f⟩ := hb
  rw [(interRight f).finrank_eq, finrank_multRight, sum_eq_single t, sigT_end, mul_one]
  · intro s _ hs
    have : Subsingleton (IntertwiningMap (sigT t) (sigT s)) :=
      ⟨fun f g => (sigT_hom_zero hs.symm f).trans (sigT_hom_zero hs.symm g).symm⟩
    rw [Module.finrank_zero_of_subsingleton, mul_zero]
  · simp

/-! ### The entries of an element -/

/-- The diagonal entry `i` as an equivariant map. -/
noncomputable def dgI (i : Fin 3) : IntertwiningMap (resH rhoJ) rho0 :=
  ⟨dgL i, fun g => LinearMap.ext fun x => by
    obtain ⟨A, hA⟩ := exists_isFr g.2
    exact hA.diag x i⟩

/-- The off-diagonal entry `k` as an equivariant map. -/
noncomputable def enI (k : Fin 3) : IntertwiningMap (resH rhoJ) (rhoE k) :=
  ⟨(ed k).toLinearMap ∘ₗ enL k, fun g => LinearMap.ext fun x => by
    obtain ⟨A, hA⟩ := exists_isFr g.2
    change ed k ((g.1 x).en k) = rhoE k ⟨g.1, hA.mem⟩ (ed k (x.en k))
    rw [rhoE_ed hA, hA.entry]⟩

lemma dgI_apply (i : Fin 3) (x : J) : dgI i x = x.dg i := rfl
lemma enI_apply (k : Fin 3) (x : J) : enI k x = ed k (x.en k) := rfl

lemma eq_zero_of_entries {x : J} (h : ∀ i, dgI i x = 0) (h' : ∀ k, enI k x = 0) : x = 0 :=
  J.ext h fun k => (ed k).injective ((h' k).trans (map_zero (ed k)).symm)

/-- The index sets of the maps on `J`. -/
abbrev KJ (n : ℕ) : Ty → Type
  | .one => Fin n
  | .adj => Empty
  | .oct _ => Unit
  | .sym _ => Empty
  | .mix _ => Empty

instance (n : ℕ) : ∀ t, Fintype (KJ n t)
  | .one => inferInstanceAs (Fintype (Fin n))
  | .adj => inferInstanceAs (Fintype Empty)
  | .oct _ => inferInstanceAs (Fintype Unit)
  | .sym _ => inferInstanceAs (Fintype Empty)
  | .mix _ => inferInstanceAs (Fintype Empty)

/-- The maps on `J`. -/
noncomputable def cJ : ∀ t, KJ 3 t → IntertwiningMap (resH rhoJ) (sigT t)
  | .one => dgI
  | .adj => Empty.elim
  | .oct k => fun _ => enI k
  | .sym _ => Empty.elim
  | .mix _ => Empty.elim

/-- **Proposition 3.12**: `J ↓ H = 3·1 ⊕ 8_v ⊕ 8_s ⊕ 8_c`. -/
theorem table_J : HasTable (resH rhoJ) (tab 3 0 1 0 0) := by
  refine HasTable.mk' cJ (fun x h => ?_) (fun t => ?_) ?_
  · exact eq_zero_of_entries (h .one) fun k => h (.oct k) ()
  · cases t <;> rfl
  · rw [finrank_J, sum_Ty]; rfl

/-- The inclusion of `V`. -/
noncomputable def inV : IntertwiningMap rhoV rhoJ := ⟨V.subtype, fun _ => rfl⟩

lemma dg_two_of_V (x : V) : (x : J).dg 2 = -(x : J).dg 0 - (x : J).dg 1 := by
  have h : tr (x : J) = 0 := mem_V.1 x.2
  rw [tr_eq] at h
  linarith

/-- The first two diagonal places. -/
def two : Fin 2 → Fin 3 := ![0, 1]

/-- The maps on `V`. -/
noncomputable def cV : ∀ t, KJ 2 t → IntertwiningMap (resH rhoV) (sigT t)
  | .one => fun i => (dgI (two i)).comp (resI inV)
  | .adj => Empty.elim
  | .oct k => fun _ => (enI k).comp (resI inV)
  | .sym _ => Empty.elim
  | .mix _ => Empty.elim

lemma cV_injective {x : V} (h : ∀ t k, cV t k x = 0) : x = 0 := by
  have h0 : (x : J).dg 0 = 0 := h .one (0 : Fin 2)
  have h1 : (x : J).dg 1 = 0 := h .one (1 : Fin 2)
  refine Subtype.ext (eq_zero_of_entries (fun i => ?_) fun k => h (.oct k) ())
  have h2 := dg_two_of_V x
  rw [h0, h1, neg_zero, sub_zero] at h2
  fin_cases i
  exacts [h0, h1, h2]

/-- **Proposition 3.12**: `V ↓ H = 2·1 ⊕ 8_v ⊕ 8_s ⊕ 8_c`. -/
theorem table_V : HasTable (resH rhoV) (tab 2 0 1 0 0) := by
  refine HasTable.mk' cV (fun x h => cV_injective h) (fun t => ?_) ?_
  · cases t <;> rfl
  · rw [finrank_V, sum_Ty]; rfl

/-- **Proposition 4.17**: `dim End_H(J) = 12` and `dim End_H(V) = 7` for the pointwise stabilizer
`H` of the diagonal frame. -/
theorem frame_commutant :
    Module.finrank ℝ (IntertwiningMap (resH rhoJ) (resH rhoJ)) = 12 ∧
    Module.finrank ℝ (IntertwiningMap (resH rhoV) (resH rhoV)) = 7 := by
  rw [finrank_table table_J table_J, finrank_table table_V table_V, sum_Ty, sum_Ty]
  exact ⟨rfl, rfl⟩

/-! ### The entries of a tensor in `J ⊗ J` -/

lemma resH_tprod {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (a : Representation ℝ F4 A) (b : Representation ℝ F4 B) :
    resH (a.tprod b) = (resH a).tprod (resH b) := MonoidHom.ext fun _ => rfl

/-- The action of `H` on `J ⊗ J`. -/
noncomputable abbrev hJJ : Representation ℝ FrameAut (J ⊗[ℝ] J) := (resH rhoJ).tprod (resH rhoJ)

/-- The action of `H` on `V ⊗ V`. -/
noncomputable abbrev hVV : Representation ℝ FrameAut (V ⊗[ℝ] V) := (resH rhoV).tprod (resH rhoV)

/-- The entry `x_i y_j` for two diagonal places. -/
noncomputable def cDD (i j : Fin 3) : IntertwiningMap hJJ rho0 :=
  ⟨TensorProduct.lift ((LinearMap.mul ℝ ℝ).compl₁₂ (dgL i) (dgL j)), fun g =>
    TensorProduct.ext' fun x y => by
      have h : ∀ i (x : J), (g.1 x).dg i = x.dg i := fun i x =>
        IntertwiningMap.isIntertwining _ _ (dgI i) g x
      change (g.1 x).dg i * (g.1 y).dg j = x.dg i * y.dg j
      rw [h, h]⟩

/-- The entry `x_i y_k` for a diagonal and an off-diagonal place. -/
noncomputable def cDE (i k : Fin 3) : IntertwiningMap hJJ (rhoE k) :=
  ⟨TensorProduct.lift ((LinearMap.lsmul ℝ (Oc k)).compl₁₂ (dgL i) (enI k).toLinearMap), fun g =>
    TensorProduct.ext' fun x y => by
      have h : ∀ i (x : J), (g.1 x).dg i = x.dg i := fun i x =>
        IntertwiningMap.isIntertwining _ _ (dgI i) g x
      have h' : enI k (g.1 y) = rhoE k g (enI k y) :=
        IntertwiningMap.isIntertwining _ _ (enI k) g y
      change (g.1 x).dg i • enI k (g.1 y) = rhoE k g (x.dg i • enI k y)
      rw [h, h', map_smul]⟩

/-- The exchange of the factors of `J ⊗ J`. -/
noncomputable abbrev swJ : IntertwiningMap hJJ hJJ :=
  swapE (resH rhoJ) (resH rhoJ)

/-- The entry for two off-diagonal places. -/
noncomputable def cOO (k l : Fin 3) :
    IntertwiningMap hJJ ((rhoE k).tprod (rhoE l)) := tensI (enI k) (enI l)

lemma cDD_tmul (i j : Fin 3) (x y : J) : cDD i j (x ⊗ₜ y) = x.dg i * y.dg j := rfl
lemma cDE_tmul (i k : Fin 3) (x y : J) : cDE i k (x ⊗ₜ y) = x.dg i • enI k y := rfl
lemma cOO_tmul (k l : Fin 3) (x y : J) : cOO k l (x ⊗ₜ y) = enI k x ⊗ₜ enI l y := rfl

/-- The inclusion of the product of two Peirce spaces. -/
noncomputable def inOO (k l : Fin 3) : Oc k ⊗[ℝ] Oc l →ₗ[ℝ] J ⊗[ℝ] J :=
  TensorProduct.map (Oc k).subtype (Oc l).subtype

/-- A tensor is determined by its entries. -/
lemma JJ_entries (θ : J ⊗[ℝ] J) : θ = ∑ i, ∑ j, cDD i j θ • (E i ⊗ₜ[ℝ] E j) +
    ∑ i, ∑ k, E i ⊗ₜ[ℝ] (cDE i k θ : J) + ∑ k, ∑ i, (cDE i k (swJ θ) : J) ⊗ₜ[ℝ] E i +
    ∑ k, ∑ l, inOO k l (cOO k l θ) := by
  induction θ with
  | tmul x y =>
    have hx := eq_sum_cell x
    have hy := eq_sum_cell y
    have h1 : ∀ i j, cDD i j (x ⊗ₜ y) • (E i ⊗ₜ[ℝ] E j) = (x.dg i • E i) ⊗ₜ[ℝ] (y.dg j • E j) :=
      fun i j => by rw [cDD_tmul, smul_tmul_smul]
    have h2 : ∀ i k, E i ⊗ₜ[ℝ] (cDE i k (x ⊗ₜ y) : J) = (x.dg i • E i) ⊗ₜ[ℝ] cell k (y.en k) :=
      fun i k => by rw [cDE_tmul, smul_tmul]; rfl
    have h3 : ∀ k i, (cDE i k (swJ (x ⊗ₜ y)) : J) ⊗ₜ[ℝ] E i =
        cell k (x.en k) ⊗ₜ[ℝ] (y.dg i • E i) := fun k i => by
      rw [swapE_tmul, cDE_tmul, ← smul_tmul]; rfl
    have h4 : ∀ k l, inOO k l (cOO k l (x ⊗ₜ y)) = cell k (x.en k) ⊗ₜ[ℝ] cell l (y.en l) :=
      fun k l => rfl
    simp only [h1, h2, h3, h4, ← tmul_sum, ← sum_tmul]
    conv_lhs => rw [hx, hy]
    rw [add_tmul, tmul_add, tmul_add]; abel
  | add x y hx hy =>
    simp only [map_add, add_smul, sum_add_distrib, Submodule.coe_add, tmul_add, add_tmul]
    conv_lhs => rw [hx, hy]
    abel

lemma JJ_eq_zero {θ : J ⊗[ℝ] J} (h1 : ∀ i j, cDD i j θ = 0) (h2 : ∀ i k, cDE i k θ = 0)
    (h3 : ∀ i k, cDE i k (swJ θ) = 0) (h4 : ∀ k l, cOO k l θ = 0) : θ = 0 := by
  rw [JJ_entries θ]
  simp only [h1, h2, h3, h4, zero_smul, sum_const_zero, map_zero, ZeroMemClass.coe_zero, tmul_zero,
    zero_tmul, add_zero]

/-- The projection on the traceless symmetric tensors as a map onto the constituent. -/
noncomputable def toSym (k : Fin 3) : IntertwiningMap ((rhoE k).tprod (rhoE k)) (sigT (.sym k)) :=
  ⟨(P3 k).toLinearMap.codRestrict (P3 k).range.toSubmodule fun x => ⟨x, rfl⟩, fun g =>
    LinearMap.ext fun x => Subtype.ext (IntertwiningMap.isIntertwining _ _ (P3 k) g x)⟩

/-- The projection on the kernel of the product as a map onto the constituent. -/
noncomputable def toMix (k : Fin 3) :
    IntertwiningMap ((rhoE (k + 1)).tprod (rhoE (k + 2))) (sigT (.mix k)) :=
  ⟨(Q2 k).toLinearMap.codRestrict (Q2 k).range.toSubmodule fun x => ⟨x, rfl⟩, fun g =>
    LinearMap.ext fun x => Subtype.ext (IntertwiningMap.isIntertwining _ _ (Q2 k) g x)⟩

lemma same_eq_zero {k : Fin 3} {φ : Oc k ⊗[ℝ] Oc k} (h1 : innI k φ = 0) (h2 : brF k φ = 0)
    (h3 : toSym k φ = 0) : φ = 0 := by
  have e1 : P1 k φ = 0 := by rw [P1_apply, h1, map_zero, smul_zero]
  have e2 : P2 k φ = 0 := by
    have h := (brF_bij k).1 (a₁ := ⟨P2 k φ, ⟨φ, rfl⟩⟩) (a₂ := 0) (by
      rw [map_zero]; exact (brF_P2 k φ).trans h2)
    exact congrArg Subtype.val h
  have e3 : P3 k φ = 0 := congrArg Subtype.val h3
  have h := (split_same k).sum_apply φ
  rw [Fin.sum_univ_three] at h
  change P1 k φ + P2 k φ + P3 k φ = φ at h
  rw [← h, e1, e2, e3, add_zero, add_zero]

lemma two_eq_zero {k : Fin 3} {φ : Oc (k + 1) ⊗[ℝ] Oc (k + 2)} (h1 : mulI k φ = 0)
    (h2 : toMix k φ = 0) : φ = 0 := by
  have e1 : Q1 k φ = 0 := by rw [Q1_apply, h1, map_zero, smul_zero]
  have e2 : Q2 k φ = 0 := congrArg Subtype.val h2
  have h := (split_two k).sum_apply φ
  rw [Fin.sum_univ_two] at h
  change Q1 k φ + Q2 k φ = φ at h
  rw [← h, e1, e2, add_zero]

lemma cOO_sw (k l : Fin 3) (θ : J ⊗[ℝ] J) :
    cOO k l (swJ θ) = swapE (rhoE l) (rhoE k) (cOO l k θ) := by
  have h : (cOO k l).toLinearMap ∘ₗ swJ.toLinearMap =
      (swapE (rhoE l) (rhoE k)).toLinearMap ∘ₗ (cOO l k).toLinearMap :=
    TensorProduct.ext' fun x y => rfl
  exact LinearMap.congr_fun h θ

lemma swapE_eq_zero {k l : Fin 3} {φ : Oc k ⊗[ℝ] Oc l}
    (h : swapE (rhoE k) (rhoE l) φ = 0) : φ = 0 :=
  (TensorProduct.comm ℝ (Oc k) (Oc l)).injective (h.trans (map_zero _).symm)

lemma EE_eq_zero {θ : J ⊗[ℝ] J} (h1 : ∀ k, cOO k k θ = 0)
    (h2 : ∀ k, cOO (k + 1) (k + 2) θ = 0) (h3 : ∀ k, cOO (k + 1) (k + 2) (swJ θ) = 0)
    (k l : Fin 3) : cOO k l θ = 0 := by
  have h : ∀ k l : Fin 3, k = l ∨ (∃ m, k = m + 1 ∧ l = m + 2) ∨ ∃ m, k = m + 2 ∧ l = m + 1 := by
    decide
  rcases h k l with rfl | ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
  · exact h1 _
  · exact h2 m
  · have := h3 m
    rw [cOO_sw] at this
    exact swapE_eq_zero this

/-- The index sets of the maps on `J ⊗ J` (for `n = 3`) and `V ⊗ V` (for `n = 2`). -/
abbrev KJJ (n : ℕ) : Ty → Type
  | .one => (Fin n × Fin n) ⊕ Fin 3
  | .adj => Fin 3
  | .oct _ => (Fin n ⊕ Fin n) ⊕ (Unit ⊕ Unit)
  | .sym _ => Unit
  | .mix _ => Unit ⊕ Unit

instance (n : ℕ) : ∀ t, Fintype (KJJ n t)
  | .one => inferInstanceAs (Fintype ((Fin n × Fin n) ⊕ Fin 3))
  | .adj => inferInstanceAs (Fintype (Fin 3))
  | .oct _ => inferInstanceAs (Fintype ((Fin n ⊕ Fin n) ⊕ (Unit ⊕ Unit)))
  | .sym _ => inferInstanceAs (Fintype Unit)
  | .mix _ => inferInstanceAs (Fintype (Unit ⊕ Unit))

/-- The maps on `J ⊗ J`, for a choice of diagonal places. -/
noncomputable def cJJ {n : ℕ} (e : Fin n → Fin 3) :
    ∀ t, KJJ n t → IntertwiningMap hJJ (sigT t)
  | .one => Sum.elim (fun p => cDD (e p.1) (e p.2)) fun k => (innI k).comp (cOO k k)
  | .adj => fun k => (brF k).comp (cOO k k)
  | .oct k => Sum.elim (Sum.elim (fun i => cDE (e i) k) fun i => (cDE (e i) k).comp swJ)
      (Sum.elim (fun _ => (mulI k).comp (cOO (k + 1) (k + 2)))
        fun _ => ((mulI k).comp (cOO (k + 1) (k + 2))).comp swJ)
  | .sym k => fun _ => (toSym k).comp (cOO k k)
  | .mix k => Sum.elim (fun _ => (toMix k).comp (cOO (k + 1) (k + 2)))
      fun _ => ((toMix k).comp (cOO (k + 1) (k + 2))).comp swJ

lemma cJJ_EE {n : ℕ} {e : Fin n → Fin 3} {θ : J ⊗[ℝ] J} (h : ∀ t k, cJJ e t k θ = 0)
    (k l : Fin 3) : cOO k l θ = 0 :=
  EE_eq_zero (fun k => same_eq_zero (h .one (.inr k)) (h .adj k) (h (.sym k) ()))
    (fun k => two_eq_zero (h (.oct k) (.inr (.inl ()))) (h (.mix k) (.inl ())))
    (fun k => two_eq_zero (h (.oct k) (.inr (.inr ()))) (h (.mix k) (.inr ()))) k l

/-- **Proposition 3.12**: `J ⊗ J ↓ H = 12·1 ⊕ 3·28 ⊕ 8 (8_v ⊕ 8_s ⊕ 8_c) ⊕ (35_v ⊕ 35_s ⊕ 35_c) ⊕
2 (56_v ⊕ 56_s ⊕ 56_c)`. -/
theorem table_JJ : HasTable (resH rhoJJ) (tab 12 3 8 1 2) := by
  rw [resH_tprod]
  refine HasTable.mk' (cJJ (id : Fin 3 → Fin 3)) (fun θ h => ?_) (fun t => ?_) ?_
  · exact JJ_eq_zero (fun i j => h .one (.inl (i, j))) (fun i k => h (.oct k) (.inl (.inl i)))
      (fun i k => h (.oct k) (.inl (.inr i))) (cJJ_EE h)
  · cases t <;> rfl
  · rw [Module.finrank_tensorProduct, finrank_J, sum_Ty]; rfl

/-! ### The tensor square of `V` -/

/-- The inclusion of `V ⊗ V`. -/
noncomputable def inVV : IntertwiningMap hVV hJJ :=
  tensI (resI inV) (resI inV)

lemma inVV_tmul (x y : V) : inVV (x ⊗ₜ y) = (x : J) ⊗ₜ[ℝ] (y : J) := rfl

lemma inVV_injective : Function.Injective inVV :=
  TensorProduct.map_injective_of_flat_flat _ _ V.subtype_injective V.subtype_injective

lemma cDD_two (θ : V ⊗[ℝ] V) (i : Fin 3) :
    cDD i 2 (inVV θ) = -cDD i 0 (inVV θ) - cDD i 1 (inVV θ) ∧
    cDD 2 i (inVV θ) = -cDD 0 i (inVV θ) - cDD 1 i (inVV θ) := by
  induction θ with
  | tmul x y =>
    simp only [inVV_tmul, cDD_tmul, dg_two_of_V]
    constructor <;> ring
  | add x y hx hy =>
    simp only [map_add, hx.1, hx.2, hy.1, hy.2]
    constructor <;> ring

lemma cDE_two (θ : V ⊗[ℝ] V) (k : Fin 3) :
    cDE 2 k (inVV θ) = -cDE 0 k (inVV θ) - cDE 1 k (inVV θ) ∧
    cDE 2 k (swJ (inVV θ)) = -cDE 0 k (swJ (inVV θ)) - cDE 1 k (swJ (inVV θ)) := by
  induction θ with
  | tmul x y =>
    simp only [inVV_tmul, swapE_tmul, cDE_tmul, dg_two_of_V]
    constructor <;> module
  | add x y hx hy =>
    simp only [map_add, hx.1, hx.2, hy.1, hy.2]
    constructor <;> abel

lemma VV_eq_zero {θ : V ⊗[ℝ] V} (h : ∀ t k, cJJ two t k (inVV θ) = 0) : θ = 0 := by
  refine inVV_injective ((?_ : inVV θ = 0).trans (map_zero inVV).symm)
  have h1 : ∀ i j : Fin 2, cDD (two i) (two j) (inVV θ) = 0 := fun i j => h .one (.inl (i, j))
  have h2 : ∀ (i : Fin 2) k, cDE (two i) k (inVV θ) = 0 := fun i k => h (.oct k) (.inl (.inl i))
  have h3 : ∀ (i : Fin 2) k, cDE (two i) k (swJ (inVV θ)) = 0 :=
    fun i k => h (.oct k) (.inl (.inr i))
  have a00 := h1 0 0
  have a01 := h1 0 1
  have a10 := h1 1 0
  have a11 := h1 1 1
  change cDD 0 0 (inVV θ) = 0 at a00
  change cDD 0 1 (inVV θ) = 0 at a01
  change cDD 1 0 (inVV θ) = 0 at a10
  change cDD 1 1 (inVV θ) = 0 at a11
  refine JJ_eq_zero (fun i j => ?_) (fun i k => ?_) (fun i k => ?_) (cJJ_EE h)
  · have b := cDD_two θ
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] <;>
      simp only [(b _).1, (b _).2, a00, a01, a10, a11, neg_zero, sub_zero]
  · have b := (cDE_two θ k).1
    rw [show cDE 0 k (inVV θ) = 0 from h2 0 k, show cDE 1 k (inVV θ) = 0 from h2 1 k, neg_zero,
      sub_zero] at b
    fin_cases i
    exacts [h2 0 k, h2 1 k, b]
  · have b := (cDE_two θ k).2
    rw [show cDE 0 k (swJ (inVV θ)) = 0 from h3 0 k,
      show cDE 1 k (swJ (inVV θ)) = 0 from h3 1 k, neg_zero, sub_zero] at b
    fin_cases i
    exacts [h3 0 k, h3 1 k, b]

/-- **Proposition 3.12**: `V ⊗ V ↓ H = 7·1 ⊕ 3·28 ⊕ 6 (8_v ⊕ 8_s ⊕ 8_c) ⊕ (35_v ⊕ 35_s ⊕ 35_c) ⊕
2 (56_v ⊕ 56_s ⊕ 56_c)`. -/
theorem table_VV : HasTable (resH rhoVV) (tab 7 3 6 1 2) := by
  rw [resH_tprod]
  refine HasTable.mk' (fun t k => (cJJ two t k).comp inVV) (fun θ h => VV_eq_zero h)
    (fun t => ?_) ?_
  · cases t <;> rfl
  · rw [Module.finrank_tensorProduct, finrank_V, sum_Ty]; rfl

/-- **Proposition 3.12**, the counts for the frame stabilizer: `dim Hom_H(V ⊗ V ⊗ V, V) = 181` and
`dim Hom_H(J ⊗ J ⊗ J, J) = 360`. -/
theorem frame_ladder :
    Module.finrank ℝ (IntertwiningMap (resH (rhoVV.tprod rhoV)) (resH rhoV)) = 181 ∧
    Module.finrank ℝ (IntertwiningMap (resH (rhoJJ.tprod rhoJ)) (resH rhoJ)) = 360 := by
  constructor
  · rw [resH_tprod rhoVV rhoV,
      (homCurry (resH rhoVV) (resH rhoV) (resH rhoV) fun g => rhoV_ortho g.1).finrank_eq,
      ← resH_tprod, finrank_table table_VV table_VV, sum_Ty]
    rfl
  · rw [resH_tprod rhoJJ rhoJ,
      (homCurry (resH rhoJJ) (resH rhoJ) (resH rhoJ) fun g => rhoJ_ortho g.1).finrank_eq,
      ← resH_tprod, finrank_table table_JJ table_JJ, sum_Ty]
    rfl

/-! ### The derivations and the structure algebra -/

/-- The orthogonal projection on the derivations that vanish on the frame. -/
noncomputable def cF : IntertwiningMap (resH rhoD) rhoF :=
  adjI rhoF_ortho (fun g => rhoD_ortho g.1)
    ⟨derFrS.toSubmodule.subtype, fun _ => LinearMap.ext fun _ => rfl⟩

lemma inner_cF (D : DerJ) (F : derFrS.toSubmodule) : ⟪cF D, F⟫ = ⟪D, F.1⟫ :=
  LinearMap.adjoint_inner_left derFrS.toSubmodule.subtype _ _

/-- The value of a derivation at `E i`. -/
noncomputable def evE (i : Fin 3) : IntertwiningMap (resH rhoD) (resH rhoJ) :=
  ⟨{ toFun := fun D => D.1 (E i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
    fun g => LinearMap.ext fun D => by
    change g.1 (D.1 (g.1⁻¹ (E i))) = g.1 (D.1 (E i))
    rw [mem_FrameAut.1 (inv_mem g.2) i]⟩

lemma evE_apply (i : Fin 3) (D : DerJ) : evE i D = D.1 (E i) := rfl

/-- The values of a derivation at the idempotents of the frame have three independent entries. -/
lemma der_E_entries (D : DerJ) (h : ∀ k, (D.1 (E (k + 1))).en k = 0) (i : Fin 3) :
    D.1 (E i) = 0 := by
  have h1 : ∀ i, D.1 (E i) = (2 : ℝ) • (E i * D.1 (E i)) := fun i => by
    have h2 := D.2 (E i) (E i)
    rw [(isFrame_E.prim i).1, mul_comm (D.1 (E i))] at h2
    rw [two_smul]; exact h2
  have h2 : ∀ i, (D.1 (E i)).en i = 0 := fun i => by
    have h3 := congrArg (fun x => x.en i) (h1 i)
    simp only [J.en_smul, en_E_mul, ite_true, smul_zero] at h3
    exact h3
  have h3 : ∀ k, (D.1 (E (k + 2))).en k = 0 := fun k => by
    have h4 : D.1 (E k) + D.1 (E (k + 1)) + D.1 (E (k + 2)) = 0 := by
      have h5 : E k + E (k + 1) + E (k + 2) = 1 := by
        rw [← isFrame_E.sum, Fin.sum_univ_three]
        fin_cases k
        · rfl
        · change E 1 + E 2 + E 0 = _; abel
        · change E 2 + E 0 + E 1 = _; abel
      rw [← map_add, ← map_add, h5]
      have h6 := D.2 1 1
      rw [mul_one, mul_one, one_mul] at h6
      exact left_eq_add.1 h6
    have h5 := congrArg (fun x => x.en k) h4
    simp only [J.en_add, h2, h, zero_add] at h5
    exact h5
  refine J.ext (fun k => ?_) fun k => ?_
  · have h4 := congrArg (fun x => x.dg k) (h1 i)
    simp only [J.dg_smul, dg_E_mul] at h4
    split_ifs at h4 with hk
    · rw [dg_zero]; linarith
    · rw [dg_zero, h4, mul_zero]
  · rw [en_zero]
    rcases (show ∀ i k : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 by decide) i k with rfl | rfl | rfl
    exacts [h2 _, h k, h3 k]

/-- The index sets of the maps on `Der(J)`. -/
abbrev KD : Ty → Type
  | .one => Empty
  | .adj => Unit
  | .oct _ => Unit
  | .sym _ => Empty
  | .mix _ => Empty

instance : ∀ t, Fintype (KD t)
  | .one => inferInstanceAs (Fintype Empty)
  | .adj => inferInstanceAs (Fintype Unit)
  | .oct _ => inferInstanceAs (Fintype Unit)
  | .sym _ => inferInstanceAs (Fintype Empty)
  | .mix _ => inferInstanceAs (Fintype Empty)

/-- The maps on `Der(J)`. -/
noncomputable def cD : ∀ t, KD t → IntertwiningMap (resH rhoD) (sigT t)
  | .one => Empty.elim
  | .adj => fun _ => cF
  | .oct k => fun _ => (enI k).comp (evE (k + 1))
  | .sym _ => Empty.elim
  | .mix _ => Empty.elim

lemma cD_injective {D : DerJ} (h : ∀ t k, cD t k D = 0) : D = 0 := by
  have h1 : ∀ i, D.1 (E i) = 0 := der_E_entries D fun k =>
    (ed k).injective ((h (.oct k) ()).trans (map_zero (ed k)).symm)
  have h2 : cF D = 0 := h .adj ()
  have h3 := inner_cF D ⟨D, h1⟩
  rw [h2, inner_zero_left] at h3
  exact inner_self_eq_zero.1 h3.symm

/-- `Der(J) ↓ H = 28 ⊕ 8_v ⊕ 8_s ⊕ 8_c`. -/
theorem table_D : HasTable (resH rhoD) (tab 0 1 1 0 0) := by
  refine HasTable.mk' cD (fun D h => cD_injective h) (fun t => ?_) ?_
  · cases t <;> rfl
  · rw [finrank_DerJ, sum_Ty]; rfl

/-- The index sets of the maps on `str(J)`. -/
abbrev KS : Ty → Type
  | .one => Unit ⊕ Fin 2
  | .adj => Unit
  | .oct _ => Unit ⊕ Unit
  | .sym _ => Empty
  | .mix _ => Empty

instance : ∀ t, Fintype (KS t)
  | .one => inferInstanceAs (Fintype (Unit ⊕ Fin 2))
  | .adj => inferInstanceAs (Fintype Unit)
  | .oct _ => inferInstanceAs (Fintype (Unit ⊕ Unit))
  | .sym _ => inferInstanceAs (Fintype Empty)
  | .mix _ => inferInstanceAs (Fintype Empty)

/-- The scalar part of `str(J)` as a map onto the trivial representation of `H`. -/
noncomputable def sE' : IntertwiningMap (resH rhoS) rho0 :=
  ⟨sE.toLinearMap, fun g => sE.isIntertwining' g.1⟩

/-- The maps on `str(J)`. -/
noncomputable def cS : ∀ t, KS t → IntertwiningMap (resH rhoS) (sigT t)
  | .one => Sum.elim (fun _ => sE') fun i => (cV .one i).comp (resI sV)
  | .adj => fun _ => cF.comp (resI sD)
  | .oct k => Sum.elim (fun _ => (cV (.oct k) ()).comp (resI sV))
      fun _ => (cD (.oct k) ()).comp (resI sD)
  | .sym _ => Empty.elim
  | .mix _ => Empty.elim

/-- **Proposition 4.6**: `str(J) ↓ H = 3·1 ⊕ 2 (8_v ⊕ 8_s ⊕ 8_c) ⊕ 28`. -/
theorem table_S : HasTable (resH rhoS) (tab 3 1 2 0 0) := by
  refine HasTable.mk' cS (fun A h => ?_) (fun t => ?_) ?_
  · have h1 : sE A = 0 := h .one (.inl ())
    have h2 : sV A = 0 := cV_injective fun t => match t with
      | .one => fun i => h .one (.inr i)
      | .adj => fun k => k.elim
      | .oct k => fun _ => h (.oct k) (.inl ())
      | .sym _ => fun k => k.elim
      | .mix _ => fun k => k.elim
    have h3 : sD A = 0 := cD_injective fun t => match t with
      | .one => fun k => k.elim
      | .adj => fun _ => h .adj ()
      | .oct k => fun _ => h (.oct k) (.inr ())
      | .sym _ => fun k => k.elim
      | .mix _ => fun k => k.elim
    have h1' : tr (A.1 1) / 3 = 0 := h1
    have h2' : pi0 (A.1 1) = 0 := h2
    have h4 : A.1 1 = 0 := by
      have h5 := coe_pi0 (A.1 1)
      rw [h1', h2', zero_smul, sub_zero] at h5
      exact h5.symm
    have h3' : A.1 - L (A.1 1) = 0 := congrArg Subtype.val h3
    rw [h4, map_zero, sub_zero] at h3'
    exact Subtype.ext h3'
  · cases t <;> rfl
  · rw [finrank_strJ, sum_Ty]; rfl

/-! ### The alternating square -/

/-- `Λ²V` as a subrepresentation of `V ⊗ V`. -/
noncomputable def AltS : Subrepresentation rhoVV where
  toSubmodule := Alt2V
  apply_mem_toSubmodule g θ hθ := by
    have h := IntertwiningMap.isIntertwining _ _ swapI g θ
    refine mem_Alt2V.2 (h.trans ?_)
    change rhoVV g (swapT θ) = _
    rw [mem_Alt2V.1 hθ, map_neg]

/-- The inclusion of `Λ²V`. -/
noncomputable def inAlt : IntertwiningMap (resH AltS.toRepresentation) hVV :=
  ⟨Alt2V.subtype, fun _ => LinearMap.ext fun _ => rfl⟩

lemma swJ_inVV (θ : V ⊗[ℝ] V) : swJ (inVV θ) = inVV (swapT θ) := by
  induction θ with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

lemma cDD_sw (i j : Fin 3) (η : J ⊗[ℝ] J) : cDD i j (swJ η) = cDD j i η := by
  induction η with
  | tmul x y => exact mul_comm _ _
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The index sets of the maps on `Λ²V`. -/
abbrev KA : Ty → Type
  | .one => Unit
  | .adj => Fin 3
  | .oct _ => Fin 2 ⊕ Unit
  | .sym _ => Empty
  | .mix _ => Unit

instance : ∀ t, Fintype (KA t)
  | .one => inferInstanceAs (Fintype Unit)
  | .adj => inferInstanceAs (Fintype (Fin 3))
  | .oct _ => inferInstanceAs (Fintype (Fin 2 ⊕ Unit))
  | .sym _ => inferInstanceAs (Fintype Empty)
  | .mix _ => inferInstanceAs (Fintype Unit)

/-- The maps on `Λ²V`, on `J ⊗ J`. -/
noncomputable def cA : ∀ t, KA t → IntertwiningMap hJJ (sigT t)
  | .one => fun _ => cDD 0 1
  | .adj => fun k => (brF k).comp (cOO k k)
  | .oct k => Sum.elim (fun i => cDE (two i) k) fun _ => (mulI k).comp (cOO (k + 1) (k + 2))
  | .sym _ => Empty.elim
  | .mix k => fun _ => (toMix k).comp (cOO (k + 1) (k + 2))

lemma cA_injective {η : J ⊗[ℝ] J} (hs : swJ η = -η) (h : ∀ t k, cA t k η = 0) :
    ∀ t k, cJJ two t k η = 0 := by
  have hd : ∀ i j, cDD i j η = -cDD j i η := fun i j => by
    rw [← cDD_sw j i, hs, map_neg]
  have h01 : cDD 0 1 η = 0 := h .one ()
  have hn : ∀ {A : Type} [AddCommGroup A] [Module ℝ A] {ρ : Representation ℝ FrameAut A}
      (f : IntertwiningMap hJJ ρ), f η = 0 → (f.comp swJ) η = 0 := fun f hf => by
    change f (swJ η) = 0
    rw [hs, map_neg, hf, neg_zero]
  have ho : ∀ k, swF k (cOO k k η) = -cOO k k η := fun k => by
    rw [← cOO_sw, hs, map_neg]
  have hi : ∀ k, innI k (cOO k k η) = 0 := fun k => by
    have h1 := innI_sw k (cOO k k η)
    rw [ho, map_neg] at h1
    exact eq_zero_of_eq_neg h1.symm
  intro t
  match t with
  | .one =>
    rintro (⟨i, j⟩ | k)
    · change cDD (two i) (two j) η = 0
      fin_cases i <;> fin_cases j
      · exact eq_zero_of_eq_neg (hd 0 0)
      · exact h01
      · exact (hd 1 0).trans (by rw [h01, neg_zero])
      · exact eq_zero_of_eq_neg (hd 1 1)
    · exact hi k
  | .adj => exact h .adj
  | .oct k =>
    rintro ((i | i) | (_ | _))
    · exact h (.oct k) (.inl i)
    · exact hn _ (h (.oct k) (.inl i))
    · exact h (.oct k) (.inr ())
    · exact hn _ (h (.oct k) (.inr ()))
  | .sym k =>
    intro _
    refine Subtype.ext ?_
    change P3 k (cOO k k η) = 0
    rw [P3_apply, ho, P1_apply, hi, map_zero, smul_zero, add_neg_cancel, smul_zero, sub_zero]
  | .mix k =>
    rintro (_ | _)
    · exact h (.mix k) ()
    · exact hn _ (h (.mix k) ())

/-- `dim Λ²V = 325`. -/
lemma finrank_Alt2V : Module.finrank ℝ Alt2V = 325 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (R 2).toSubmodule (R 3).toSubmodule
  have h2 : (R 2).toSubmodule ⊓ (R 3).toSubmodule = ⊥ := (Submodule.eq_bot_iff _).2 fun θ hθ => by
    rw [← mem_R.1 hθ.1, ← mem_R.1 hθ.2, ← PrI_apply, ← PrI_apply]
    exact PrI_splitting.apply_ne (by decide) _
  rw [← alt_split, h2, finrank_bot, finrank_R, finrank_R] at h1
  exact h1

/-- `Λ²V ↓ H = 1 ⊕ 3·28 ⊕ 3 (8_v ⊕ 8_s ⊕ 8_c) ⊕ (56_v ⊕ 56_s ⊕ 56_c)`. -/
theorem table_Alt : HasTable (resH AltS.toRepresentation) (tab 1 3 3 0 1) := by
  refine HasTable.mk' (fun t k => ((cA t k).comp inVV).comp inAlt) (fun θ h => ?_)
    (fun t => ?_) ?_
  · refine Subtype.ext (VV_eq_zero (cA_injective ?_ h))
    rw [swJ_inVV, mem_Alt2V.1 θ.2, map_neg]
  · cases t <;> rfl
  · change Module.finrank ℝ Alt2V = _
    rw [finrank_Alt2V, sum_Ty]; rfl

/-! ### The five constituents of `V ⊗ V` -/

lemma HasTable.congr {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    {a : Representation ℝ FrameAut A} {b : Representation ℝ FrameAut B} {m : Ty → ℕ}
    (h : HasTable a m) (e : a.Equiv b) : HasTable b m :=
  h.map fun f => e.symm.trans f

/-- The index sets of the maps on the trivial representation. -/
abbrev K1 : Ty → Type
  | .one => Unit
  | .adj => Empty
  | .oct _ => Empty
  | .sym _ => Empty
  | .mix _ => Empty

instance : ∀ t, Fintype (K1 t)
  | .one => inferInstanceAs (Fintype Unit)
  | .adj => inferInstanceAs (Fintype Empty)
  | .oct _ => inferInstanceAs (Fintype Empty)
  | .sym _ => inferInstanceAs (Fintype Empty)
  | .mix _ => inferInstanceAs (Fintype Empty)

/-- The maps on the trivial representation. -/
noncomputable def c1 : ∀ t, K1 t → IntertwiningMap (resH rho1) (sigT t)
  | .one => fun _ => (⟨LinearMap.id, fun _ => rfl⟩ : IntertwiningMap (resH rho1) rho0)
  | .adj => Empty.elim
  | .oct _ => Empty.elim
  | .sym _ => Empty.elim
  | .mix _ => Empty.elim

lemma table_one : HasTable (resH rho1) (tab 1 0 0 0 0) := by
  refine HasTable.mk' c1 (fun x h => h .one ()) (fun t => ?_) ?_
  · cases t <;> rfl
  · rw [Module.finrank_self, sum_Ty]; rfl

/-- The multiplicities of `R₅₂` and `R₂₇₃` in `Λ²V`. -/
def mA : Fin 5 → ℕ := ![0, 0, 1, 1, 0]

/-- The components of `Λ²V`. -/
noncomputable def compA : ∀ i, Fin (mA i) → IntertwiningMap AltS.toRepresentation (rhoR i) :=
  fun i _ => (projR i).comp ⟨Alt2V.subtype, fun _ => LinearMap.ext fun _ => rfl⟩

/-- `Λ²V = R₅₂ ⊕ R₂₇₃` as representations. -/
noncomputable def altEquiv : AltS.toRepresentation.Equiv (multRep rhoR mA) :=
  Representation.Equiv.mk (LinearEquiv.ofInjectiveOfFinrankEq
    (LinearMap.pi fun i => LinearMap.pi fun k => (compA i k).toLinearMap)
    ((injective_iff_map_eq_zero _).2 fun θ hθ => by
      have h : ∀ i k, compA i k θ = 0 := fun i k => congrFun (congrFun hθ i) k
      have h2 : Pr 2 θ.1 = 0 := congrArg Subtype.val (h 2 (0 : Fin 1))
      have h3 : Pr 3 θ.1 = 0 := congrArg Subtype.val (h 3 (0 : Fin 1))
      have h4 : Pr 2 θ.1 + Pr 3 θ.1 = θ.1 := by
        change Pi52 θ.1 + ((1 / 2 : ℝ) • (θ.1 - swapT θ.1) - Pi52 θ.1) = θ.1
        rw [mem_Alt2V.1 θ.2]; module
      exact Subtype.ext (by rw [← h4, h2, h3, add_zero]; rfl)) (by
    change Module.finrank ℝ Alt2V = _
    rw [finrank_Alt2V, Module.finrank_pi_fintype]
    simp only [Module.finrank_pi_fintype, finrank_R, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]
    decide)) fun g => LinearMap.ext fun x => funext fun i => funext fun k =>
      IntertwiningMap.isIntertwining _ _ (compA i k) g x

lemma resH_mult (m : Fin 5 → ℕ) :
    resH (multRep rhoR m) = multRep (fun i => resH (rhoR i)) m := MonoidHom.ext fun _ => rfl

/-- **Proposition 4.6**, the counts for the frame stabilizer: `dim Hom_H(V ⊗ V, str(J)) = 60`, and
the constituents `1, 26, 52, 273, 324` of `V ⊗ V` contribute `3, 12, 7, 17, 21`. In particular the
two channels without an `F₄`-equivariant transport have `17` and `21` independent ones for `H`. -/
theorem frame_lifts :
    Module.finrank ℝ (IntertwiningMap (resH rhoVV) (resH rhoS)) = 60 ∧
    ∀ i, Module.finrank ℝ (IntertwiningMap (resH (rhoR i)) (resH rhoS)) =
      ![3, 12, 7, 17, 21] i := by
  have h : Module.finrank ℝ (IntertwiningMap (resH rhoVV) (resH rhoS)) = 60 := by
    rw [finrank_table table_VV table_S, sum_Ty]; rfl
  have h0 : Module.finrank ℝ (IntertwiningMap (resH (rhoR 0)) (resH rhoS)) = 3 := by
    rw [finrank_table (table_one.congr (resE e1)) table_S, sum_Ty]; rfl
  have h1 : Module.finrank ℝ (IntertwiningMap (resH (rhoR 1)) (resH rhoS)) = 12 := by
    rw [finrank_table (table_V.congr (resE e26)) table_S, sum_Ty]; rfl
  have h2 : Module.finrank ℝ (IntertwiningMap (resH (rhoR 2)) (resH rhoS)) = 7 := by
    rw [finrank_table (table_D.congr (resE e52)) table_S, sum_Ty]; rfl
  have h3 : Module.finrank ℝ (IntertwiningMap (resH (rhoR 3)) (resH rhoS)) = 17 := by
    have h4 : Module.finrank ℝ (IntertwiningMap (resH AltS.toRepresentation) (resH rhoS)) = 24 := by
      rw [finrank_table table_Alt table_S, sum_Ty]; rfl
    rw [(interLeft (resE altEquiv)).finrank_eq, resH_mult, finrank_multLeft, Fin.sum_univ_five,
      h2] at h4
    simp only [mA, Matrix.cons_val] at h4
    omega
  refine ⟨h, ?_⟩
  rw [(interLeft (resE ledgerEquiv)).finrank_eq, resH_mult, finrank_multLeft, Fin.sum_univ_five,
    h0, h1, h2, h3] at h
  have h4 : Module.finrank ℝ (IntertwiningMap (resH (rhoR 4)) (resH rhoS)) = 21 := by omega
  intro i
  fin_cases i
  exacts [h0, h1, h2, h3, h4]

/-- The multiplicities of the eleven representations of `H` in the five constituents of `V ⊗ V`:
`R₁ = 1`, `R₂₆ = 2·1 + 8's`, `R₅₂ = 28 + 8's`, `R₂₇₃ = 1 + 2·28 + 2·8's + 56's` and
`R₃₂₄ = 3·1 + 2·8's + 35's + 56's`. -/
theorem frame_constituents (i : Fin 5) (t : Ty) :
    Module.finrank ℝ (IntertwiningMap (sigT t) (resH (rhoR i))) =
      ![tab 1 0 0 0 0, tab 2 0 1 0 0, tab 0 1 1 0 0, tab 1 2 2 0 1, tab 3 0 2 1 1] i t := by
  have h := finrank_mult table_VV t
  have h0 := finrank_mult (table_one.congr (resE e1)) t
  have h1 := finrank_mult (table_V.congr (resE e26)) t
  have h2 := finrank_mult (table_D.congr (resE e52)) t
  have h3 : Module.finrank ℝ (IntertwiningMap (sigT t) (resH (rhoR 3))) = tab 1 2 2 0 1 t := by
    have h4 := finrank_mult table_Alt t
    rw [(interRight (resE altEquiv)).finrank_eq, resH_mult, finrank_multRight, Fin.sum_univ_five,
      h2] at h4
    simp only [mA, Matrix.cons_val] at h4
    cases t <;> simp only [tab] at h4 ⊢ <;> omega
  rw [(interRight (resE ledgerEquiv)).finrank_eq, resH_mult, finrank_multRight, Fin.sum_univ_five,
    h0, h1, h2, h3] at h
  have h4 : Module.finrank ℝ (IntertwiningMap (sigT t) (resH (rhoR 4))) = tab 3 0 2 1 1 t := by
    cases t <;> simp only [tab] at h ⊢ <;> omega
  fin_cases i
  exacts [h0, h1, h2, h3, h4]

end AlbertPairChannels
