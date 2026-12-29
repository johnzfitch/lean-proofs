/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 4.6, the counts for the stabilizer `K` of the primitive idempotent `E 2` (in the paper:
`Spin(9)`).

With the representations `1, 9, 16, 36` of `FaceTypes.lean` one has `V = 1 ⊕ 9 ⊕ 16` and
`Der(J) = 36 ⊕ 16`, so `str(J) = 2·1 ⊕ 9 ⊕ 2·16 ⊕ 36`. With the dimensions of `FaceCounts.lean` this
gives

* the multiplicities of `1, 9, 16, 36` in the five constituents of `V ⊗ V` (`face_constituents`),
* `dim Hom_K(V ⊗ V, str(J)) = 19`, with the shares `2, 5, 3, 4, 5` of the constituents
  `1, 26, 52, 273, 324` (`face_lifts`).

The constituents of `V ⊗ V` are not decomposed. The constituent `273` is the complement of the
constituent `52` in `Λ²V`, and the equivariant maps of `Λ²V` are counted by
`Λ²V = 9 ⊕ 16 ⊕ 9 ⊗ 16 ⊕ Λ²9 ⊕ Λ²16` (`alt_table`).
-/
import AlbertPairChannels.FaceCounts

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J TensorProduct Representation
open LinearMap (adjoint)
open scoped RealInnerProductSpace

/-! ### The tables of `V` and `Der(J)` -/

/-- The restriction of an equivalence to `K`. -/
noncomputable def resKE {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    {a : Representation ℝ F4 A} {b : Representation ℝ F4 B} (e : a.Equiv b) :
    (resK a).Equiv (resK b) :=
  Representation.Equiv.mk e.toLinearEquiv fun g => e.toIntertwiningMap.isIntertwining' g.1

lemma resK_mult (m : Fin 5 → ℕ) :
    resK (multRep rhoR m) = multRep (fun i => resK (rhoR i)) m := MonoidHom.ext fun _ => rfl

lemma resK_tprod {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (a : Representation ℝ F4 A) (b : Representation ℝ F4 B) :
    resK (a.tprod b) = (resK a).tprod (resK b) := MonoidHom.ext fun _ => rfl

lemma sum_TK {M : Type*} [AddCommMonoid M] (f : TK → M) :
    ∑ t, f t = f .one + (f .vec + (f .spin + f .adj)) := by
  change ∑ t ∈ {TK.one, .vec, .spin, .adj}, f t = _
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]

/-- The entry at the idempotent `E 2`. -/
noncomputable def pOne : IntertwiningMap (resK rhoV) tau1 :=
  ⟨dgL 2 ∘ₗ V.subtype, fun g => LinearMap.ext fun x => by
    change (g.1 (x : J)).dg 2 = (x : J).dg 2
    rw [← inner_E_dg, ← inner_E_dg]
    nth_rw 1 [show E 2 = g.1 (E 2) from g.2.symm]
    exact rhoJ_ortho g.1 _ _⟩

/-- The inclusion of `V` in `J`. -/
noncomputable def inVJ : IntertwiningMap (resK rhoV) (resK rhoJ) := ⟨V.subtype, fun _ => rfl⟩

/-- The orthogonal projection on `W`. -/
noncomputable def pVec : IntertwiningMap (resK rhoV) tau9 :=
  (adjI tau9_ortho (resK_ortho rhoJ_ortho)
    ⟨WS.toSubmodule.subtype, fun _ => LinearMap.ext fun _ => rfl⟩).comp inVJ

/-- The orthogonal projection on the half-space. -/
noncomputable def pSpin : IntertwiningMap (resK rhoV) tau16 :=
  (adjI tau16_ortho (resK_ortho rhoJ_ortho)
    ⟨HS.toSubmodule.subtype, fun _ => LinearMap.ext fun _ => rfl⟩).comp inVJ

lemma pOne_apply (x : V) : pOne x = (x : J).dg 2 := rfl

lemma inner_pVec (x : V) (w : WS.toSubmodule) : ⟪pVec x, w⟫ = ⟪(x : J), (w : J)⟫ :=
  LinearMap.adjoint_inner_left WS.toSubmodule.subtype _ _

lemma inner_pSpin (x : V) (w : HS.toSubmodule) : ⟪pSpin x, w⟫ = ⟪(x : J), (w : J)⟫ :=
  LinearMap.adjoint_inner_left HS.toSubmodule.subtype _ _

lemma en_eq_zero {x : J} {k : Fin 3} (h : ∀ a, ⟪x, cell k a⟫ = 0) : x.en k = 0 := by
  have h1 := h (x.en k)
  rw [inner_cell_right] at h1
  rw [inn_self] at h1
  exact normSq_eq_zero' (by linarith)

lemma V_eq_zero {x : V} (h1 : pOne x = 0) (h2 : pVec x = 0) (h3 : pSpin x = 0) : x = 0 := by
  have e2 : (x : J).dg 2 = 0 := h1
  have e1 : (x : J).dg 0 - (x : J).dg 1 = 0 := by
    have h := inner_pVec x w0
    rw [h2, inner_zero_left, w0_eq, real_inner_comm, inner_sub_left, inner_E_dg, inner_E_dg] at h
    exact h.symm
  have e0 := dg_two_of_V x
  refine Subtype.ext (J.ext (fun i => ?_) fun k => ?_)
  · change (x : J).dg i = 0
    fin_cases i
    · change (x : J).dg 0 = 0; linarith
    · change (x : J).dg 1 = 0; linarith
    · exact e2
  · change (x : J).en k = 0
    fin_cases k
    · exact en_eq_zero fun a => ((inner_pSpin x (v0 a)).symm.trans (by rw [h3, inner_zero_left]))
    · exact en_eq_zero fun a => ((inner_pSpin x (v1 a)).symm.trans (by rw [h3, inner_zero_left]))
    · exact en_eq_zero fun a => ((inner_pVec x (c2 a)).symm.trans (by rw [h2, inner_zero_left]))

/-- The multiplicities of `1, 9, 16, 36` in `V`. -/
def mV : TK → ℕ
  | .one => 1
  | .vec => 1
  | .spin => 1
  | .adj => 0

/-- The multiplicities of `1, 9, 16, 36` in `Der(J)`. -/
def mD : TK → ℕ
  | .one => 0
  | .vec => 0
  | .spin => 1
  | .adj => 1

/-- The multiplicities of `1, 9, 16, 36` in the trivial representation. -/
def m1 : TK → ℕ
  | .one => 1
  | .vec => 0
  | .spin => 0
  | .adj => 0

/-- The maps on `V`. -/
noncomputable def cVK : ∀ t, Fin (mV t) → IntertwiningMap (resK rhoV) (sigK t)
  | .one => fun _ => pOne
  | .vec => fun _ => pVec
  | .spin => fun _ => pSpin
  | .adj => Fin.elim0

/-- `V ↓ K = 1 ⊕ 9 ⊕ 16`. -/
theorem tableK_V : Nonempty ((resK rhoV).Equiv (multRep sigK mV)) := by
  refine exists_equiv cVK (fun x h => ?_) ?_
  · exact V_eq_zero (h .one (0 : Fin 1)) (h .vec (0 : Fin 1)) (h .spin (0 : Fin 1))
  · rw [finrank_V, sum_TK]; simp only [finrank_TKU]; rfl

/-- The value at `E 2` of a derivation. -/
noncomputable def pDs : IntertwiningMap (resK rhoD) tau16 :=
  ⟨{ toFun := fun D => ⟨D.1 (E 2), der_apply_mem prim_E2 D⟩
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl },
    fun g => LinearMap.ext fun D => Subtype.ext (by
      change g.1 (D.1 (g.1⁻¹ (E 2))) = g.1 (D.1 (E 2))
      rw [show g.1⁻¹ (E 2) = E 2 from inv_mem g.2])⟩

/-- The orthogonal projection on the derivations that vanish on `E 2`. -/
noncomputable def pDa : IntertwiningMap (resK rhoD) tau36 :=
  adjI tau36_ortho (resK_ortho rhoD_ortho)
    ⟨DS.toSubmodule.subtype, fun _ => LinearMap.ext fun _ => rfl⟩

lemma inner_pDa (D : DerJ) (F : DS.toSubmodule) : ⟪pDa D, F⟫ = ⟪D, F.1⟫ :=
  LinearMap.adjoint_inner_left DS.toSubmodule.subtype _ _

/-- The maps on `Der(J)`. -/
noncomputable def cDK : ∀ t, Fin (mD t) → IntertwiningMap (resK rhoD) (sigK t)
  | .one => Fin.elim0
  | .vec => Fin.elim0
  | .spin => fun _ => pDs
  | .adj => fun _ => pDa

/-- `Der(J) ↓ K = 36 ⊕ 16`. -/
theorem tableK_D : Nonempty ((resK rhoD).Equiv (multRep sigK mD)) := by
  refine exists_equiv cDK (fun D h => ?_) ?_
  · have h1 : D.1 (E 2) = 0 := congrArg Subtype.val (h .spin (0 : Fin 1))
    have h2 : pDa D = 0 := h .adj (0 : Fin 1)
    have h3 := inner_pDa D ⟨D, h1⟩
    rw [h2, inner_zero_left] at h3
    exact inner_self_eq_zero.1 h3.symm
  · rw [finrank_DerJ, sum_TK]; simp only [finrank_TKU]; rfl

/-- The maps on the trivial representation. -/
noncomputable def c1K : ∀ t, Fin (m1 t) → IntertwiningMap (resK rho1) (sigK t)
  | .one => fun _ => (⟨LinearMap.id, fun _ => rfl⟩ : IntertwiningMap (resK rho1) tau1)
  | .vec => Fin.elim0
  | .spin => Fin.elim0
  | .adj => Fin.elim0

lemma tableK_one : Nonempty ((resK rho1).Equiv (multRep sigK m1)) := by
  refine exists_equiv c1K (fun D h => h .one (0 : Fin 1)) ?_
  rw [Module.finrank_self, sum_TK]; simp only [finrank_TKU]; rfl

/-! ### Counts from the tables -/

section counts

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  {a : Representation ℝ KF A} {m : TK → ℕ}

omit [FiniteDimensional ℝ A] in
/-- The multiplicity of a constituent. -/
lemma finrank_to (h : Nonempty (a.Equiv (multRep sigK m))) (t : TK) :
    Module.finrank ℝ (IntertwiningMap a (sigK t)) = m t := by
  obtain ⟨e⟩ := h
  rw [(interLeft e).finrank_eq, finrank_multLeft, sum_eq_single t, finrank_two, ite_eq_left rfl,
    mul_one]
  · intro s _ hs
    rw [finrank_two, ite_eq_right hs, mul_zero]
  · simp

variable {B C : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
  {b : Representation ℝ KF B} {c : Representation ℝ KF C}

omit [FiniteDimensional ℝ A] in
lemma finrank_from_tprod (h : Nonempty (a.Equiv (multRep sigK m))) (hb : IsOrtho b) :
    Module.finrank ℝ (IntertwiningMap (a.tprod b) c) =
      ∑ t, m t * Module.finrank ℝ (IntertwiningMap ((sigK t).tprod b) c) := by
  obtain ⟨e⟩ := h
  rw [finrank_curry hb, (interLeft e).finrank_eq, finrank_multLeft]
  exact sum_congr rfl fun t _ => by rw [finrank_curry hb]

end counts

/-- The multiplicities of `1, 9, 16, 36` in `V ⊗ V` are `3, 3, 4, 2`. -/
def mVV : TK → ℕ
  | .one => 3
  | .vec => 3
  | .spin => 4
  | .adj => 2

/-- `dim Hom_K(V ⊗ V, t)` for the four representations `t = 1, 9, 16, 36`. -/
theorem finrank_VV_to (u : TK) : Module.finrank ℝ (IntertwiningMap (resK rhoVV) (sigK u)) =
    mVV u := by
  have hV : IsOrtho (resK rhoV) := resK_ortho rhoV_ortho
  have h1 : ∀ t : TK, t ≠ .adj → Module.finrank ℝ
      (IntertwiningMap ((sigK t).tprod (resK rhoV)) (sigK u)) =
        n3 .one t u + n3 .vec t u + n3 .spin t u := fun t ht => by
    rw [finrank_swap, finrank_from_tprod tableK_V (sigK_ortho t), sum_TK,
      finrank_triple (by decide) ht, finrank_triple (by decide) ht,
      finrank_triple (by decide) ht]
    simp only [mV]; omega
  rw [resK_tprod, finrank_from_tprod tableK_V hV, sum_TK, h1 _ (by decide), h1 _ (by decide),
    h1 _ (by decide)]
  cases u <;> simp [mV, n3, mVV]

/-! ### The alternating square of `V` -/

/-- The action of `K` on `V ⊗ V`. -/
noncomputable abbrev kVV : Representation ℝ KF (V ⊗[ℝ] V) := (resK rhoV).tprod (resK rhoV)

/-- The inclusion of `Λ²V`. -/
noncomputable def inAK : IntertwiningMap (resK AltS.toRepresentation) kVV :=
  ⟨Alt2V.subtype, fun _ => LinearMap.ext fun _ => rfl⟩

/-- `V` is the sum of the images of the three constituents. -/
lemma V_split : ∃ (i1 : ℝ →ₗ[ℝ] V) (i9 : WS.toSubmodule →ₗ[ℝ] V) (i16 : HS.toSubmodule →ₗ[ℝ] V),
    ∀ x, i1 (pOne x) + i9 (pVec x) + i16 (pSpin x) = x := by
  let P : V →ₗ[ℝ] ℝ × WS.toSubmodule × HS.toSubmodule :=
    pOne.toLinearMap.prod (pVec.toLinearMap.prod pSpin.toLinearMap)
  have hP : Function.Injective P := (injective_iff_map_eq_zero _).2 fun x hx =>
    V_eq_zero (congrArg Prod.fst hx) (congrArg (fun p => p.2.1) hx)
      (congrArg (fun p => p.2.2) hx)
  let e := LinearEquiv.ofInjectiveOfFinrankEq P hP (by
    have h9 : Module.finrank ℝ WS.toSubmodule = 9 := finrank_TKU .vec
    have h16 : Module.finrank ℝ HS.toSubmodule = 16 := finrank_TKU .spin
    rw [finrank_V, Module.finrank_prod, Module.finrank_prod, Module.finrank_self, h9, h16])
  refine ⟨e.symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _,
    e.symm.toLinearMap ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ LinearMap.inl ℝ _ _,
    e.symm.toLinearMap ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ LinearMap.inr ℝ _ _, fun x => ?_⟩
  change e.symm (pOne x, 0, 0) + e.symm (0, pVec x, 0) + e.symm (0, 0, pSpin x) = x
  rw [← map_add, ← map_add, LinearEquiv.symm_apply_eq]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change pOne x + 0 + 0 = pOne x; ring
  · change 0 + pVec x + 0 = pVec x; rw [zero_add, add_zero]
  · change 0 + 0 + pSpin x = pSpin x; rw [zero_add, zero_add]

/-- A tensor in `V ⊗ V` vanishes if its nine parts vanish. -/
lemma kVV_eq_zero {θ : V ⊗[ℝ] V} (h11 : tensI pOne pOne θ = 0) (h12 : tensI pOne pVec θ = 0)
    (h13 : tensI pOne pSpin θ = 0) (h21 : tensI pVec pOne θ = 0) (h22 : tensI pVec pVec θ = 0)
    (h23 : tensI pVec pSpin θ = 0) (h31 : tensI pSpin pOne θ = 0)
    (h32 : tensI pSpin pVec θ = 0) (h33 : tensI pSpin pSpin θ = 0) : θ = 0 := by
  obtain ⟨i1, i9, i16, h⟩ := V_split
  have key : ∀ θ : V ⊗[ℝ] V, θ =
      map i1 i1 (tensI pOne pOne θ) + map i1 i9 (tensI pOne pVec θ) +
        map i1 i16 (tensI pOne pSpin θ) + (map i9 i1 (tensI pVec pOne θ) +
        map i9 i9 (tensI pVec pVec θ) + map i9 i16 (tensI pVec pSpin θ)) +
        (map i16 i1 (tensI pSpin pOne θ) + map i16 i9 (tensI pSpin pVec θ) +
        map i16 i16 (tensI pSpin pSpin θ)) := fun θ => by
    induction θ with
    | tmul x y =>
      change x ⊗ₜ y = i1 (pOne x) ⊗ₜ[ℝ] i1 (pOne y) + i1 (pOne x) ⊗ₜ[ℝ] i9 (pVec y) +
        i1 (pOne x) ⊗ₜ[ℝ] i16 (pSpin y) + (i9 (pVec x) ⊗ₜ[ℝ] i1 (pOne y) +
        i9 (pVec x) ⊗ₜ[ℝ] i9 (pVec y) + i9 (pVec x) ⊗ₜ[ℝ] i16 (pSpin y)) +
        (i16 (pSpin x) ⊗ₜ[ℝ] i1 (pOne y) + i16 (pSpin x) ⊗ₜ[ℝ] i9 (pVec y) +
        i16 (pSpin x) ⊗ₜ[ℝ] i16 (pSpin y))
      simp only [← tmul_add, ← add_tmul, h]
    | add x y hx hy =>
      simp only [map_add]
      conv_lhs => rw [hx, hy]
      abel
  rw [key θ]
  simp only [h11, h12, h13, h21, h22, h23, h31, h32, h33, map_zero, add_zero]

section swap

variable {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B]
  [InnerProductSpace ℝ B] {a : Representation ℝ KF A} {b : Representation ℝ KF B}

lemma tensI_swap (f : IntertwiningMap (resK rhoV) a) (g : IntertwiningMap (resK rhoV) b)
    {θ : V ⊗[ℝ] V} (hθ : swapT θ = -θ) :
    TensorProduct.comm ℝ A B (tensI f g θ) = -tensI g f θ := by
  have h : ∀ θ, TensorProduct.comm ℝ A B (tensI f g θ) = tensI g f (swapT θ) := fun θ => by
    induction θ with
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [h, hθ, map_neg]

lemma tensI_swap_zero {f : IntertwiningMap (resK rhoV) a} {g : IntertwiningMap (resK rhoV) b}
    {θ : V ⊗[ℝ] V} (hθ : swapT θ = -θ) (h : tensI f g θ = 0) : tensI g f θ = 0 := by
  have h1 := tensI_swap f g hθ
  rw [h, map_zero] at h1
  exact neg_eq_zero.1 h1.symm

end swap

/-- The names of the five parts of `Λ²V`. -/
inductive TA
  | vec
  | spin
  | mix
  | altV
  | altS
  deriving DecidableEq

instance : Fintype TA := ⟨{.vec, .spin, .mix, .altV, .altS}, fun t => by cases t <;> decide⟩

lemma sum_TA {M : Type*} [AddCommMonoid M] (f : TA → M) :
    ∑ t, f t = f .vec + (f .spin + (f .mix + (f .altV + f .altS))) := by
  change ∑ t ∈ {TA.vec, .spin, .mix, .altV, .altS}, f t = _
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]

/-- The spaces of the five parts of `Λ²V`. -/
def TAU : TA → Type
  | .vec => WS.toSubmodule
  | .spin => HS.toSubmodule
  | .mix => WS.toSubmodule ⊗[ℝ] HS.toSubmodule
  | .altV => (AltR tau9).toSubmodule
  | .altS => (AltR tau16).toSubmodule

noncomputable instance : ∀ t, AddCommGroup (TAU t)
  | .vec => inferInstanceAs (AddCommGroup WS.toSubmodule)
  | .spin => inferInstanceAs (AddCommGroup HS.toSubmodule)
  | .mix => inferInstanceAs (AddCommGroup (WS.toSubmodule ⊗[ℝ] HS.toSubmodule))
  | .altV => inferInstanceAs (AddCommGroup (AltR tau9).toSubmodule)
  | .altS => inferInstanceAs (AddCommGroup (AltR tau16).toSubmodule)

noncomputable instance : ∀ t, Module ℝ (TAU t)
  | .vec => inferInstanceAs (Module ℝ WS.toSubmodule)
  | .spin => inferInstanceAs (Module ℝ HS.toSubmodule)
  | .mix => inferInstanceAs (Module ℝ (WS.toSubmodule ⊗[ℝ] HS.toSubmodule))
  | .altV => inferInstanceAs (Module ℝ (AltR tau9).toSubmodule)
  | .altS => inferInstanceAs (Module ℝ (AltR tau16).toSubmodule)

instance : ∀ t, FiniteDimensional ℝ (TAU t)
  | .vec => inferInstanceAs (FiniteDimensional ℝ WS.toSubmodule)
  | .spin => inferInstanceAs (FiniteDimensional ℝ HS.toSubmodule)
  | .mix => inferInstanceAs (FiniteDimensional ℝ (WS.toSubmodule ⊗[ℝ] HS.toSubmodule))
  | .altV => inferInstanceAs (FiniteDimensional ℝ (AltR tau9).toSubmodule)
  | .altS => inferInstanceAs (FiniteDimensional ℝ (AltR tau16).toSubmodule)

/-- The five parts `9`, `16`, `9 ⊗ 16`, `Λ²9`, `Λ²16` of `Λ²V`. -/
noncomputable def sigA : ∀ t, Representation ℝ KF (TAU t)
  | .vec => tau9
  | .spin => tau16
  | .mix => tau9.tprod tau16
  | .altV => (AltR tau9).toRepresentation
  | .altS => (AltR tau16).toRepresentation

lemma finrank_TAU : ∀ t, Module.finrank ℝ (TAU t) = match t with
    | .vec => 9
    | .spin => 16
    | .mix => 144
    | .altV => 36
    | .altS => 120
  | .vec => finrank_TKU .vec
  | .spin => finrank_TKU .spin
  | .mix => (Module.finrank_tensorProduct (R := ℝ) (S := ℝ) (M := WS.toSubmodule)
      (M' := HS.toSubmodule)).trans (congrArg₂ (· * ·) (finrank_TKU .vec) (finrank_TKU .spin))
  | .altV => (finrank_altSub (A := WS.toSubmodule)).trans
      (congrArg (fun n => n * (n - 1) / 2) (finrank_TKU .vec))
  | .altS => (finrank_altSub (A := HS.toSubmodule)).trans
      (congrArg (fun n => n * (n - 1) / 2) (finrank_TKU .spin))

/-- `1 ⊗ b = b`. -/
noncomputable def lidK {B : Type*} [AddCommGroup B] [Module ℝ B] (b : Representation ℝ KF B) :
    IntertwiningMap (tau1.tprod b) b :=
  (Representation.TensorProduct.lid ℝ b).toIntertwiningMap

lemma lidK_injective {B : Type*} [AddCommGroup B] [Module ℝ B] (b : Representation ℝ KF B)
    {x : ℝ ⊗[ℝ] B} (h : lidK b x = 0) : x = 0 :=
  (TensorProduct.lid ℝ B).injective (h.trans (map_zero _).symm)

/-- The maps on `Λ²V`. -/
noncomputable def cAK : ∀ t, IntertwiningMap kVV (sigA t)
  | .vec => (lidK tau9).comp (tensI pOne pVec)
  | .spin => (lidK tau16).comp (tensI pOne pSpin)
  | .mix => tensI pVec pSpin
  | .altV => (toAlt tau9).comp (tensI pVec pVec)
  | .altS => (toAlt tau16).comp (tensI pSpin pSpin)

lemma toAlt_eq_zero {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {a : Representation ℝ KF A} (f : IntertwiningMap (resK rhoV) a) {θ : V ⊗[ℝ] V}
    (hθ : swapT θ = -θ) (h : toAlt a (tensI f f θ) = 0) : tensI f f θ = 0 := by
  rw [toAlt_of_mem (mem_altSub.2 (tensI_swap f f hθ))] at h
  exact congrArg Subtype.val h

/-- `Λ²V ↓ K = 9 ⊕ 16 ⊕ 9 ⊗ 16 ⊕ Λ²9 ⊕ Λ²16`. -/
theorem alt_table :
    Nonempty ((resK AltS.toRepresentation).Equiv (multRep sigA fun _ => 1)) := by
  refine exists_equiv (fun t _ => (cAK t).comp inAK) (fun θ h => ?_) ?_
  · have hθ : swapT θ.1 = -θ.1 := mem_Alt2V.1 θ.2
    have h' : ∀ t, cAK t θ.1 = 0 := fun t => h t 0
    have h12 : tensI pOne pVec θ.1 = 0 := lidK_injective tau9 (h' .vec)
    have h13 : tensI pOne pSpin θ.1 = 0 := lidK_injective tau16 (h' .spin)
    have h23 : tensI pVec pSpin θ.1 = 0 := h' .mix
    have h22 : tensI pVec pVec θ.1 = 0 := toAlt_eq_zero pVec hθ (h' .altV)
    have h33 : tensI pSpin pSpin θ.1 = 0 := toAlt_eq_zero pSpin hθ (h' .altS)
    have h11 : tensI pOne pOne θ.1 = 0 := by
      have h1 := tensI_swap pOne pOne hθ
      have h2 : ∀ x : ℝ ⊗[ℝ] ℝ, TensorProduct.comm ℝ ℝ ℝ x = x := fun x => by
        refine (TensorProduct.lid ℝ ℝ).injective ?_
        induction x with
        | tmul x y => simp [mul_comm]
        | add x y hx hy => simp only [map_add, hx, hy]
      rw [h2] at h1
      have h3 : (2 : ℝ) • tensI pOne pOne θ.1 = 0 := by
        rw [two_smul]; nth_rw 1 [h1]; exact neg_add_cancel _
      exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
    exact Subtype.ext (kVV_eq_zero h11 h12 h13 (tensI_swap_zero hθ h12) h22 h23
      (tensI_swap_zero hθ h13) (tensI_swap_zero hθ h23) h33)
  · change Module.finrank ℝ Alt2V = _
    rw [finrank_Alt2V, sum_TA]
    simp only [finrank_TAU]
    rfl

/-- The spans of the equivariant maps `a ⊗ a → ℝ`. -/
lemma to_one_line (t : TK) (f : IntertwiningMap ((sigK t).tprod (sigK t)) tau1) :
    ∃ r : ℝ, r • innA (sigK_ortho t) = f :=
  (finrank_eq_one_iff_of_nonzero' (innA (sigK_ortho t)) (innA_ne_zero (sigK_ortho t))).1
    (h3_same t) f

/-- The multiplicities of `1, 9, 16, 36` in `Λ²9`. -/
lemma alt_vec (u : TK) : Module.finrank ℝ (IntertwiningMap (AltR tau9).toRepresentation (sigK u)) =
    if u = .adj then 1 else 0 := by
  cases u
  · exact finrank_zero (alt_zero (innA_swap tau9_ortho) (to_one_line .vec))
  · exact finrank_zero (alt_zero (g := (0 : IntertwiningMap (tau9.tprod tau9) tau9))
      (fun _ => rfl) fun f => ⟨0, (zero_smul ℝ _).trans (vec_vec_vec f).symm⟩)
  · exact finrank_zero (alt_zero (g := (0 : IntertwiningMap (tau9.tprod tau9) tau16))
      (fun _ => rfl) fun f => ⟨0, (zero_smul ℝ _).trans
        (odd_zero' (s := .vec) (t := .vec) (u := .spin) (sgK_mul_ne (by decide)) f).symm⟩)
  · refine alt_one brV_ne_zero (fun θ => ?_)
      (line_of_form (dVal tau9 w0 (c2 1) (c2 1)) vec_vec_adj brV_ne_zero)
    exact congrArg (fun f : IntertwiningMap (tau9.tprod tau9) tau36 => f θ) (brK_swap WS _)

/-- The multiplicities of `1, 9, 16, 36` in `Λ²16`. -/
lemma alt_spin (u : TK) :
    Module.finrank ℝ (IntertwiningMap (AltR tau16).toRepresentation (sigK u)) =
      if u = .adj then 1 else 0 := by
  cases u
  · exact finrank_zero (alt_zero (innA_swap tau16_ortho) (to_one_line .spin))
  · exact finrank_zero (alt_zero (g := mulH)
      (fun θ => congrArg (fun f : IntertwiningMap (tau16.tprod tau16) tau9 => f θ) mulH_swap)
      ((finrank_eq_one_iff_of_nonzero' mulH mulH_ne_zero).1 finrank_spin_spin_vec))
  · exact finrank_zero (alt_zero (g := (0 : IntertwiningMap (tau16.tprod tau16) tau16))
      (fun _ => rfl) fun f => ⟨0, (zero_smul ℝ _).trans
        (odd_zero' (s := .spin) (t := .spin) (u := .spin) (sgK_mul_ne (by decide)) f).symm⟩)
  · refine alt_one brH_ne_zero (fun θ => ?_)
      (line_of_form (dVal tau16 (v0 1) (v1 1) (c2 1)) spin_spin_adj brH_ne_zero)
    exact congrArg (fun f : IntertwiningMap (tau16.tprod tau16) tau36 => f θ) (brK_swap HS _)

/-- The multiplicities of `1, 9, 16, 36` in `Λ²V` are `0, 1, 2, 2`. -/
def mAlt : TK → ℕ
  | .one => 0
  | .vec => 1
  | .spin => 2
  | .adj => 2

theorem finrank_alt_to (u : TK) :
    Module.finrank ℝ (IntertwiningMap (resK AltS.toRepresentation) (sigK u)) = mAlt u := by
  obtain ⟨e⟩ := alt_table
  have h1 : Module.finrank ℝ (IntertwiningMap (sigA .vec) (sigK u)) = if TK.vec = u then 1 else 0 :=
    finrank_two .vec u
  have h2 : Module.finrank ℝ (IntertwiningMap (sigA .spin) (sigK u)) =
      if TK.spin = u then 1 else 0 := finrank_two .spin u
  have h4 : Module.finrank ℝ (IntertwiningMap (sigA .mix) (sigK u)) = n3 .vec .spin u :=
    h3_eq .vec .spin u (by decide) (by decide)
  have h5 : Module.finrank ℝ (IntertwiningMap (sigA .altV) (sigK u)) =
      if u = .adj then 1 else 0 := alt_vec u
  have h6 : Module.finrank ℝ (IntertwiningMap (sigA .altS) (sigK u)) =
      if u = .adj then 1 else 0 := alt_spin u
  rw [(interLeft e).finrank_eq, finrank_multLeft, sum_TA, h1, h2, h4, h5, h6]
  cases u <;> simp [n3, mAlt]

/-! ### The five constituents of `V ⊗ V` -/

/-- The multiplicities of `1, 9, 16, 36` in the five constituents of `V ⊗ V`. -/
def tabK : Fin 5 → TK → ℕ
  | 0 => m1
  | 1 => mV
  | 2 => mD
  | 3 => fun
    | .one => 0
    | .vec => 1
    | .spin => 1
    | .adj => 1
  | 4 => fun
    | .one => 1
    | .vec => 1
    | .spin => 1
    | .adj => 0

/-- The multiplicities of the representations `1, 9, 16, 36` of `K` in the five constituents
`1, 26, 52, 273, 324` of `V ⊗ V`. -/
theorem face_constituents (i : Fin 5) (u : TK) :
    Module.finrank ℝ (IntertwiningMap (resK (rhoR i)) (sigK u)) = tabK i u := by
  have h0 : Module.finrank ℝ (IntertwiningMap (resK (rhoR 0)) (sigK u)) = m1 u := by
    rw [← (interLeft (resKE e1)).finrank_eq]; exact finrank_to tableK_one u
  have h1 : Module.finrank ℝ (IntertwiningMap (resK (rhoR 1)) (sigK u)) = mV u := by
    rw [← (interLeft (resKE e26)).finrank_eq]; exact finrank_to tableK_V u
  have h2 : Module.finrank ℝ (IntertwiningMap (resK (rhoR 2)) (sigK u)) = mD u := by
    rw [← (interLeft (resKE e52)).finrank_eq]; exact finrank_to tableK_D u
  have h3 : Module.finrank ℝ (IntertwiningMap (resK (rhoR 3)) (sigK u)) = tabK 3 u := by
    have h := finrank_alt_to u
    rw [(interLeft (resKE altEquiv)).finrank_eq, resK_mult, finrank_multLeft, Fin.sum_univ_five,
      h2] at h
    simp only [mA, Matrix.cons_val] at h
    cases u <;> simp only [mAlt, mD, tabK] at h ⊢ <;> omega
  have h4 : Module.finrank ℝ (IntertwiningMap (resK (rhoR 4)) (sigK u)) = tabK 4 u := by
    have h := finrank_VV_to u
    rw [(interLeft (resKE ledgerEquiv)).finrank_eq, resK_mult, finrank_multLeft,
      Fin.sum_univ_five, h0, h1, h2, h3] at h
    cases u <;> simp only [mVV, m1, mV, mD, tabK] at h ⊢ <;> omega
  fin_cases i
  exacts [h0, h1, h2, h3, h4]

/-- The multiplicities of `1, 9, 16, 36` in `str(J)` are `2, 1, 2, 1`. -/
def mStr : TK → ℕ
  | .one => 2
  | .vec => 1
  | .spin => 2
  | .adj => 1

/-- The equivariant maps into `str(J)` are counted by the tables. -/
lemma finrank_to_str {A : Type*} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    {a : Representation ℝ KF A} : Module.finrank ℝ (IntertwiningMap a (resK rhoS)) =
      ∑ t, mStr t * Module.finrank ℝ (IntertwiningMap a (sigK t)) := by
  obtain ⟨f1⟩ := tableK_one
  obtain ⟨f2⟩ := tableK_V
  obtain ⟨f3⟩ := tableK_D
  have h0 : Module.finrank ℝ (IntertwiningMap a (resK (rhoR 0))) =
      ∑ t, m1 t * Module.finrank ℝ (IntertwiningMap a (sigK t)) := by
    rw [← (interRight (resKE e1)).finrank_eq, (interRight f1).finrank_eq, finrank_multRight]
  have h1 : Module.finrank ℝ (IntertwiningMap a (resK (rhoR 1))) =
      ∑ t, mV t * Module.finrank ℝ (IntertwiningMap a (sigK t)) := by
    rw [← (interRight (resKE e26)).finrank_eq, (interRight f2).finrank_eq, finrank_multRight]
  have h2 : Module.finrank ℝ (IntertwiningMap a (resK (rhoR 2))) =
      ∑ t, mD t * Module.finrank ℝ (IntertwiningMap a (sigK t)) := by
    rw [← (interRight (resKE e52)).finrank_eq, (interRight f3).finrank_eq, finrank_multRight]
  rw [(interRight (resKE strEquiv)).finrank_eq, resK_mult, finrank_multRight, Fin.sum_univ_five,
    h0, h1, h2]
  simp only [mS, Matrix.cons_val, sum_TK, m1, mV, mD, mStr]
  ring

/-- **Proposition 4.6**, the counts for the stabilizer `K` of a primitive idempotent (in the paper:
`Spin(9)`): `dim Hom_K(V ⊗ V, str(J)) = 19`, and the constituents `1, 26, 52, 273, 324` of `V ⊗ V`
contribute `2, 5, 3, 4, 5`. In particular the two channels without an `F₄`-equivariant transport
have `4` and `5` independent ones for `K`. -/
theorem face_lifts :
    Module.finrank ℝ (IntertwiningMap (resK rhoVV) (resK rhoS)) = 19 ∧
    ∀ i, Module.finrank ℝ (IntertwiningMap (resK (rhoR i)) (resK rhoS)) =
      ![2, 5, 3, 4, 5] i := by
  constructor
  · rw [finrank_to_str]
    simp only [finrank_VV_to]
    rw [sum_TK]; rfl
  · intro i
    rw [finrank_to_str]
    simp only [face_constituents]
    rw [sum_TK]
    fin_cases i <;> rfl

end AlbertPairChannels
