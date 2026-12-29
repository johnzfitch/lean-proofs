/-
"Ramanujan's Completion Machine", Section 13: the Künneth rule for the ambient tower of a direct sum
of two broken-lattice data (Theorem 13.4).

The statement is first proved for wall data `D` on a space `V` with a surjective linear map
`(p₁, p₂) : V → V₁ × V₂` such that the walls of `D` are the walls of `D₁` and `D₂` pulled back along
`p₁` and `p₂`. The isomorphism sends `x ⊗ y` to `p₁*x ∧ p₂*y`. The paper uses the isomorphism of the
exterior algebra of a direct sum with a tensor product. Here surjectivity is proved from the
expansion of `(P + Q)^j` for commuting subspaces `P`, `Q` of the exterior algebra, and injectivity
from the dimensions, by the Vandermonde identity.
-/
import CompletionMachine.DirectSum
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.TensorProduct.Finite

namespace CompletionMachine

open Module TensorProduct DirectSum Finset

/-! ### Powers of a sum of two subspaces -/

/-- For commuting subspaces `P`, `Q` of an algebra, `(P + Q)^j ≤ ∑_{a+b=j} P^a Q^b`. -/
lemma sup_pow_le {A : Type*} [Ring A] [Algebra ℝ A] {P Q : Submodule ℝ A} (h : Commute Q P)
    (j : ℕ) : (P ⊔ Q) ^ j ≤ ⨆ p ∈ antidiagonal j, P ^ p.1 * Q ^ p.2 := by
  induction j with
  | zero =>
    refine le_trans (le_of_eq ?_) (le_iSup₂ (0, 0) (by simp))
    simp
  | succ j ih =>
    rw [pow_succ']
    refine (mul_le_mul' le_rfl ih).trans ?_
    simp only [Submodule.mul_iSup]
    refine iSup₂_le fun p hp => ?_
    rw [mem_antidiagonal] at hp
    rw [Submodule.sup_mul]
    refine sup_le ?_ ?_
    · refine le_trans (le_of_eq ?_) (le_iSup₂ (p.1 + 1, p.2) (mem_antidiagonal.2 (by simp; omega)))
      rw [← mul_assoc, ← pow_succ']
    · refine le_trans (le_of_eq ?_) (le_iSup₂ (p.1, p.2 + 1) (mem_antidiagonal.2 (by simp; omega)))
      rw [← mul_assoc, (h.pow_right p.1).eq, mul_assoc, ← pow_succ']

/-- Subspaces of vectors commute in the exterior algebra. -/
lemma commute_map_ι {E : Type*} [AddCommGroup E] [Module ℝ E] (S T : Submodule ℝ E) :
    Commute (S.map (ExteriorAlgebra.ι ℝ)) (T.map (ExteriorAlgebra.ι ℝ)) := by
  have h : ∀ S T : Submodule ℝ E, S.map (ExteriorAlgebra.ι ℝ) * T.map (ExteriorAlgebra.ι ℝ) ≤
      T.map (ExteriorAlgebra.ι ℝ) * S.map (ExteriorAlgebra.ι ℝ) := fun S T => by
    refine Submodule.mul_le.2 ?_
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap s t)]
    exact neg_mem (Submodule.mul_mem_mul ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩)
  exact le_antisymm (h S T) (h T S)

/-- `Sh^j`, as a subspace of the exterior algebra, is the `j`-th power of the space `S` of walls. -/
lemma WallData.Sh_eq_pow {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V] (D : WallData ι V)
    (j : ℕ) : (D.Sh j).map (⋀[ℝ]^j (Dual ℝ V)).subtype = (D.S.map (ExteriorAlgebra.ι ℝ)) ^ j := by
  rw [Sh, ← map_exteriorPower, Submodule.map_pow]
  congr 1
  rw [← LinearMap.range_comp, S, ← LinearMap.range_comp]
  congr 1
  ext x
  simp

/-- A surjective linear map from a finite direct sum of tensor products onto a space of the same
finite dimension is bijective. -/
lemma bijective_of_finrank_eq {α N : Type*} [Fintype α] {A B : α → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module ℝ (A i)] [∀ i, Module.Finite ℝ (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module ℝ (B i)] [∀ i, Module.Finite ℝ (B i)]
    [AddCommGroup N] [Module ℝ N] [Module.Finite ℝ N] (f : (⨁ i, A i ⊗[ℝ] B i) →ₗ[ℝ] N)
    (h : ∑ i, finrank ℝ (A i) * finrank ℝ (B i) = finrank ℝ N) (hf : Function.Surjective f) :
    Function.Bijective f := by
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hf, hf⟩
  rw [Module.finrank_directSum, ← h]
  exact sum_congr rfl fun i _ => Module.finrank_tensorProduct

/-! ### The direct sum of wall data -/

section

variable {ι κ V V₁ V₂ : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]

/-- `D` is the direct sum of the wall data `D₁` and `D₂` along `(p₁, p₂) : V → V₁ × V₂`: the walls
of `D` are the pulled back walls of `D₁` and of `D₂`. -/
structure WallData.IsSum (D : WallData (ι ⊕ κ) V) (D₁ : WallData ι V₁) (D₂ : WallData κ V₂)
    (p₁ : V →ₗ[ℝ] V₁) (p₂ : V →ₗ[ℝ] V₂) : Prop where
  surj : Function.Surjective (p₁.prod p₂)
  left : ∀ i, D.wall (Sum.inl i) = D₁.wall i ∘ₗ p₁
  right : ∀ j, D.wall (Sum.inr j) = D₂.wall j ∘ₗ p₂

namespace WallData.IsSum

variable {D : WallData (ι ⊕ κ) V} {D₁ : WallData ι V₁} {D₂ : WallData κ V₂} {p₁ : V →ₗ[ℝ] V₁}
  {p₂ : V →ₗ[ℝ] V₂} (h : D.IsSum D₁ D₂ p₁ p₂)

include h in
/-- The map `(φ, ψ) ↦ φ ∘ p₁ + ψ ∘ p₂` on the duals is injective. -/
lemma eq_zero_of_add {φ : Dual ℝ V₁} {ψ : Dual ℝ V₂} (h0 : p₁.dualMap φ + p₂.dualMap ψ = 0) :
    φ = 0 ∧ ψ = 0 := by
  constructor
  · ext v
    obtain ⟨u, hu⟩ := h.surj (v, 0)
    have := LinearMap.congr_fun h0 u
    rw [LinearMap.prod_apply, Prod.ext_iff] at hu
    simpa [show p₁ u = v from hu.1, show p₂ u = 0 from hu.2] using this
  · ext v
    obtain ⟨u, hu⟩ := h.surj (0, v)
    have := LinearMap.congr_fun h0 u
    rw [LinearMap.prod_apply, Prod.ext_iff] at hu
    simpa [show p₁ u = 0 from hu.1, show p₂ u = v from hu.2] using this

variable [Fintype ι] [Fintype κ]

include h in
/-- `S_D` is the sum of the images of `S_{D₁}` and `S_{D₂}`. -/
theorem S_eq : D.S = D₁.S.map p₁.dualMap ⊔ D₂.S.map p₂.dualMap := by
  rw [WallData.S_eq_span, WallData.S_eq_span, WallData.S_eq_span, Submodule.map_span,
    Submodule.map_span, ← Submodule.span_union]
  congr 1
  ext φ
  simp only [Set.mem_range, Sum.exists, Set.mem_union, Set.mem_image, exists_exists_eq_and, h.left,
    h.right]
  rfl

include h in
/-- The images of `S_{D₁}` and `S_{D₂}` meet in zero. -/
theorem S_disjoint : Disjoint (D₁.S.map p₁.dualMap) (D₂.S.map p₂.dualMap) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨φ, _, rfl⟩ ⟨ψ, _, hψ⟩
  have : p₁.dualMap φ + p₂.dualMap (-ψ) = 0 := by rw [map_neg, hψ, add_neg_cancel]
  rw [(h.eq_zero_of_add this).1, map_zero]

include h in
/-- The effective rank is additive. -/
theorem deff_eq : D.deff = D₁.deff + D₂.deff := by
  set f : D₁.S × D₂.S →ₗ[ℝ] Dual ℝ V :=
    (p₁.dualMap ∘ₗ D₁.S.subtype).coprod (p₂.dualMap ∘ₗ D₂.S.subtype) with hf
  have h1 : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have := h.eq_zero_of_add (φ := x.1) (ψ := x.2) hx
    exact Prod.ext (Subtype.ext this.1) (Subtype.ext this.2)
  have h2 : LinearMap.range f = D.S := by
    rw [hf, LinearMap.range_coprod, LinearMap.range_comp, LinearMap.range_comp,
      Submodule.range_subtype, Submodule.range_subtype, h.S_eq]
  rw [WallData.deff, ← h2, LinearMap.finrank_range_of_inj h1, Module.finrank_prod, WallData.deff,
    WallData.deff]

/-- The bilinear map `(x, y) ↦ p₁*x ∧ p₂*y` on `Sh^a(D₁) × Sh^b(D₂)`, with values in the exterior
algebra. -/
noncomputable def _root_.CompletionMachine.wedgePull (D₁ : WallData ι V₁) (D₂ : WallData κ V₂)
    (p₁ : V →ₗ[ℝ] V₁) (p₂ : V →ₗ[ℝ] V₂) (a b : ℕ) :
    D₁.Sh a →ₗ[ℝ] D₂.Sh b →ₗ[ℝ] ExteriorAlgebra ℝ (Dual ℝ V) :=
  (LinearMap.mul ℝ (ExteriorAlgebra ℝ (Dual ℝ V))).compl₁₂
    ((ExteriorAlgebra.map p₁.dualMap).toLinearMap ∘ₗ (⋀[ℝ]^a (Dual ℝ V₁)).subtype ∘ₗ
      (D₁.Sh a).subtype)
    ((ExteriorAlgebra.map p₂.dualMap).toLinearMap ∘ₗ (⋀[ℝ]^b (Dual ℝ V₂)).subtype ∘ₗ
      (D₂.Sh b).subtype)

lemma _root_.CompletionMachine.wedgePull_apply (a b : ℕ) (x : D₁.Sh a) (y : D₂.Sh b) :
    wedgePull D₁ D₂ p₁ p₂ a b x y =
      ExteriorAlgebra.map p₁.dualMap ((x : ⋀[ℝ]^a (Dual ℝ V₁)) : ExteriorAlgebra ℝ (Dual ℝ V₁)) *
      ExteriorAlgebra.map p₂.dualMap ((y : ⋀[ℝ]^b (Dual ℝ V₂)) : ExteriorAlgebra ℝ (Dual ℝ V₂)) :=
  rfl

/-- The image of `Sh^a(D₁)` under `p₁*` is the `a`-th power of the image of `S_{D₁}`. -/
lemma _root_.CompletionMachine.map_Sh_pow {ι V V₁ : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V₁] [Module ℝ V₁] (D₁ : WallData ι V₁) (p₁ : V →ₗ[ℝ] V₁) (a : ℕ) :
    ((D₁.Sh a).map (⋀[ℝ]^a (Dual ℝ V₁)).subtype).map (ExteriorAlgebra.map p₁.dualMap).toLinearMap =
      ((D₁.S.map p₁.dualMap).map (ExteriorAlgebra.ι ℝ)) ^ a := by
  rw [WallData.Sh_eq_pow, Submodule.map_pow, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 2
  ext x
  simp

include h in
/-- The products `p₁*x ∧ p₂*y` with `x ∈ Sh^a(D₁)`, `y ∈ Sh^b(D₂)` lie in `Sh^{a+b}(D)`. -/
lemma wedgePull_mem {a b j : ℕ} (hab : a + b = j) (x : D₁.Sh a) (y : D₂.Sh b) :
    wedgePull D₁ D₂ p₁ p₂ a b x y ∈ (D.Sh j).map (⋀[ℝ]^j (Dual ℝ V)).subtype := by
  rw [WallData.Sh_eq_pow, ← hab, pow_add, wedgePull_apply]
  refine Submodule.mul_mem_mul ?_ ?_
  · refine pow_le_pow_left' (Submodule.map_mono (h.S_eq ▸ le_sup_left)) a ?_
    rw [← map_Sh_pow]
    exact ⟨_, ⟨x, x.2, rfl⟩, rfl⟩
  · refine pow_le_pow_left' (Submodule.map_mono (h.S_eq ▸ le_sup_right)) b ?_
    rw [← map_Sh_pow]
    exact ⟨_, ⟨y, y.2, rfl⟩, rfl⟩

/-- The product `x ⊗ y ↦ p₁*x ∧ p₂*y` as an element of `Sh^{a+b}(D)`. -/
noncomputable def wedge {a b j : ℕ} (hab : a + b = j) : D₁.Sh a ⊗[ℝ] D₂.Sh b →ₗ[ℝ] D.Sh j :=
  ((Submodule.equivMapOfInjective (⋀[ℝ]^j (Dual ℝ V)).subtype
    (Submodule.injective_subtype _) (D.Sh j)).symm : _ →ₗ[ℝ] _) ∘ₗ
  LinearMap.codRestrict ((D.Sh j).map (⋀[ℝ]^j (Dual ℝ V)).subtype)
      (TensorProduct.lift (wedgePull D₁ D₂ p₁ p₂ a b)) fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul x y => rw [TensorProduct.lift.tmul]; exact h.wedgePull_mem hab x y
    | add s t hs ht => rw [map_add]; exact add_mem hs ht

lemma wedge_tmul {a b j : ℕ} (hab : a + b = j) (x : D₁.Sh a) (y : D₂.Sh b) :
    ((h.wedge hab (x ⊗ₜ[ℝ] y) : ⋀[ℝ]^j (Dual ℝ V)) : ExteriorAlgebra ℝ (Dual ℝ V)) =
      wedgePull D₁ D₂ p₁ p₂ a b x y := by
  have := congrArg Subtype.val ((Submodule.equivMapOfInjective (⋀[ℝ]^j (Dual ℝ V)).subtype
    (Submodule.injective_subtype _) (D.Sh j)).apply_symm_apply
      ⟨wedgePull D₁ D₂ p₁ p₂ a b x y, h.wedgePull_mem hab x y⟩)
  exact this

/-- The map `⨁_{a+b=j} Sh^a(D₁) ⊗ Sh^b(D₂) → Sh^j(D)`, `x ⊗ y ↦ p₁*x ∧ p₂*y`. -/
noncomputable def kunnethMap (j : ℕ) :
    (⨁ p : antidiagonal j, D₁.Sh p.1.1 ⊗[ℝ] D₂.Sh p.1.2) →ₗ[ℝ] D.Sh j :=
  DirectSum.toModule ℝ _ _ fun p => h.wedge (mem_antidiagonal.1 p.2)

theorem kunnethMap_surjective (j : ℕ) : Function.Surjective (h.kunnethMap j) := by
  set f := ((⋀[ℝ]^j (Dual ℝ V)).subtype ∘ₗ (D.Sh j).subtype) ∘ₗ h.kunnethMap j with hf
  have hle : (D.S.map (ExteriorAlgebra.ι ℝ)) ^ j ≤ LinearMap.range f := by
    rw [h.S_eq, Submodule.map_sup]
    refine (sup_pow_le (commute_map_ι _ _) j).trans (iSup₂_le fun p hp => ?_)
    rw [← map_Sh_pow, ← map_Sh_pow]
    refine Submodule.mul_le.2 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨DirectSum.lof ℝ _ (fun p : antidiagonal j => D₁.Sh p.1.1 ⊗[ℝ] D₂.Sh p.1.2) ⟨p, hp⟩
      ((⟨x, hx⟩ : D₁.Sh p.1) ⊗ₜ[ℝ] (⟨y, hy⟩ : D₂.Sh p.2)), ?_⟩
    rw [hf, LinearMap.comp_apply, kunnethMap, DirectSum.toModule_lof]
    exact h.wedge_tmul (mem_antidiagonal.1 hp) _ _
  intro z
  have hz : ((z : ⋀[ℝ]^j (Dual ℝ V)) : ExteriorAlgebra ℝ (Dual ℝ V)) ∈ LinearMap.range f := by
    refine hle ?_
    rw [← WallData.Sh_eq_pow]
    exact ⟨z, z.2, rfl⟩
  obtain ⟨t, ht⟩ := hz
  exact ⟨t, Subtype.ext (Subtype.ext ht)⟩

instance _root_.CompletionMachine.finite_Sh {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (D : WallData ι V) (j : ℕ) : Module.Finite ℝ (D.Sh j) := Module.Finite.equiv (D.shEquiv j)

include h in
/-- The two sides of the Künneth rule have the same dimension, by the Vandermonde identity. -/
lemma finrank_kunneth (j : ℕ) :
    ∑ p : antidiagonal j, finrank ℝ (D₁.Sh p.1.1) * finrank ℝ (D₂.Sh p.1.2) =
      finrank ℝ (D.Sh j) := by
  rw [WallData.finrank_Sh, h.deff_eq, Nat.add_choose_eq,
    ← sum_coe_sort (antidiagonal j) fun p => D₁.deff.choose p.1 * D₂.deff.choose p.2]
  exact sum_congr rfl fun p _ => by rw [WallData.finrank_Sh, WallData.finrank_Sh]

/-- The Künneth isomorphism `⨁_{a+b=j} Sh^a(D₁) ⊗ Sh^b(D₂) ≃ Sh^j(D)`. -/
noncomputable def kunnethEquiv (j : ℕ) :
    (⨁ p : antidiagonal j, D₁.Sh p.1.1 ⊗[ℝ] D₂.Sh p.1.2) ≃ₗ[ℝ] D.Sh j :=
  LinearEquiv.ofBijective (h.kunnethMap j)
    (bijective_of_finrank_eq _ (h.finrank_kunneth j) (h.kunnethMap_surjective j))

/-- The Künneth isomorphism sends `x ⊗ y`, in the summand `(a, b)`, to `p₁*x ∧ p₂*y`. -/
theorem kunnethEquiv_tmul (j : ℕ) (p : antidiagonal j) (x : D₁.Sh p.1.1) (y : D₂.Sh p.1.2) :
    ((h.kunnethEquiv j (DirectSum.lof ℝ _
        (fun p : antidiagonal j => D₁.Sh p.1.1 ⊗[ℝ] D₂.Sh p.1.2) p (x ⊗ₜ[ℝ] y)) :
          ⋀[ℝ]^j (Dual ℝ V)) : ExteriorAlgebra ℝ (Dual ℝ V)) =
      ExteriorAlgebra.map p₁.dualMap ((x : ⋀[ℝ]^p.1.1 (Dual ℝ V₁)) : ExteriorAlgebra ℝ _) *
        ExteriorAlgebra.map p₂.dualMap ((y : ⋀[ℝ]^p.1.2 (Dual ℝ V₂)) : ExteriorAlgebra ℝ _) := by
  change ((h.kunnethMap j _ : ⋀[ℝ]^j (Dual ℝ V)) : ExteriorAlgebra ℝ (Dual ℝ V)) = _
  rw [kunnethMap, DirectSum.toModule_lof]
  exact h.wedge_tmul _ x y

end WallData.IsSum

end

/-! ### Theorem 13.4 -/

section

variable {ι κ V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The projection of `V₋¹ ⊕ V₋²` onto `V₋¹`. -/
noncomputable def Datum.negFst (A : Datum ι V) (B : Datum κ W) : (A.sum B).neg →ₗ[ℝ] A.neg :=
  (LinearMap.fst ℝ V W).restrict fun _ hx => hx.1

/-- The projection of `V₋¹ ⊕ V₋²` onto `V₋²`. -/
noncomputable def Datum.negSnd (A : Datum ι V) (B : Datum κ W) : (A.sum B).neg →ₗ[ℝ] B.neg :=
  (LinearMap.snd ℝ V W).restrict fun _ hx => hx.2

/-- The wall data of `𝔇₁ ⊕ 𝔇₂` on `V₋¹ ⊕ V₋²` are the walls of `𝔇₁` and of `𝔇₂`, each extended by
zero. -/
theorem Datum.isSum (A : Datum ι V) (B : Datum κ W) :
    (A.sum B).wallData.IsSum A.wallData B.wallData (A.negFst B) (A.negSnd B) :=
  ⟨fun x => ⟨⟨(x.1, x.2), x.1.2, x.2.2⟩, rfl⟩, fun _ => rfl, fun _ => rfl⟩

variable [Fintype ι] [Fintype κ]

/-- **Theorem 13.4** (Künneth rule), first and last statement. For broken-lattice data `𝔇₁`, `𝔇₂`
the space `S` of `𝔇₁ ⊕ 𝔇₂` is the direct sum of `S_{𝔇₁}` and `S_{𝔇₂}`, both embedded in
`(V₋¹ ⊕ V₋²)*` by extension by zero, and the effective rank is additive. -/
theorem Datum.kunneth_S (A : Datum ι V) (B : Datum κ W) :
    (A.sum B).wallData.S = A.wallData.S.map (A.negFst B).dualMap ⊔
        B.wallData.S.map (A.negSnd B).dualMap ∧
      Disjoint (A.wallData.S.map (A.negFst B).dualMap) (B.wallData.S.map (A.negSnd B).dualMap) ∧
      (A.sum B).wallData.deff = A.wallData.deff + B.wallData.deff :=
  ⟨(A.isSum B).S_eq, (A.isSum B).S_disjoint, (A.isSum B).deff_eq⟩

/-- **Theorem 13.4** (Künneth rule), the isomorphism
`Sh^j(𝔇₁ ⊕ 𝔇₂) ≅ ⨁_{a+b=j} Sh^a(𝔇₁) ⊗ Sh^b(𝔇₂)` of the ambient shadow towers. Its inverse sends
`x ⊗ y` to the wedge of `x` and `y`, both extended by zero, see `Datum.kunneth_symm_tmul`. -/
noncomputable def Datum.kunneth (A : Datum ι V) (B : Datum κ W) (j : ℕ) :
    (A.sum B).wallData.Sh j ≃ₗ[ℝ]
      ⨁ p : antidiagonal j, A.wallData.Sh p.1.1 ⊗[ℝ] B.wallData.Sh p.1.2 :=
  ((A.isSum B).kunnethEquiv j).symm

/-- **Theorem 13.4**, the map: `x ⊗ y ∈ Sh^a(𝔇₁) ⊗ Sh^b(𝔇₂)` corresponds to the wedge product of the
pullbacks of `x` and `y` along the two projections. -/
theorem Datum.kunneth_symm_tmul (A : Datum ι V) (B : Datum κ W) (j : ℕ) (p : antidiagonal j)
    (x : A.wallData.Sh p.1.1) (y : B.wallData.Sh p.1.2) :
    (((A.kunneth B j).symm (DirectSum.lof ℝ _
        (fun p : antidiagonal j => A.wallData.Sh p.1.1 ⊗[ℝ] B.wallData.Sh p.1.2) p (x ⊗ₜ[ℝ] y)) :
          ⋀[ℝ]^j (Dual ℝ (A.sum B).neg)) : ExteriorAlgebra ℝ (Dual ℝ (A.sum B).neg)) =
      ExteriorAlgebra.map (A.negFst B).dualMap
          ((x : ⋀[ℝ]^p.1.1 (Dual ℝ A.neg)) : ExteriorAlgebra ℝ _) *
        ExteriorAlgebra.map (A.negSnd B).dualMap
          ((y : ⋀[ℝ]^p.1.2 (Dual ℝ B.neg)) : ExteriorAlgebra ℝ _) :=
  (A.isSum B).kunnethEquiv_tmul j p x y

end

end CompletionMachine
