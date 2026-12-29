/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 3.1: for a compact group `G` and a finite-dimensional real `G`-module `W`, the
equivariant trilinear maps `W ⊗ W ⊗ W → W`, the equivariant endomorphisms of `W ⊗ W` and the
invariants of `W ⊗ W ⊗ W ⊗ W` are isomorphic, and they are a product of matrix algebras over the
endomorphism algebras of the irreducible constituents of `W ⊗ W`.

The first part is for a group acting by isometries on an inner product space. An invariant inner
product exists by integration over `G` (`exists_invariant_inner`). The identification `X ⊗ Y ≅
Hom(X, Y)`, `x ⊗ y ↦ ⟨x, ·⟩ y` turns the invariants of `X ⊗ Y` into the equivariant maps.
-/
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

namespace AlbertPairChannels

open Representation TensorProduct Finset
open scoped RealInnerProductSpace

variable {G : Type*} [Group G]

/-! ### Tensors as linear maps -/

section inner

variable {X Y W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The group acts by isometries. -/
def IsOrtho (ρ : Representation ℝ G X) : Prop := ∀ g x y, ⟪ρ g x, ρ g y⟫ = ⟪x, y⟫

omit [FiniteDimensional ℝ X] in
lemma IsOrtho.inv_left {ρ : Representation ℝ G X} (h : IsOrtho ρ) (g : G) (x y : X) :
    ⟪ρ g⁻¹ x, y⟫ = ⟪x, ρ g y⟫ := by
  rw [← h g, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

variable (X Y) in
/-- The identification of `X ⊗ Y` with the linear maps from `X` to `Y`, `x ⊗ y ↦ ⟨x, ·⟩ y`. -/
noncomputable def tensorHom : X ⊗[ℝ] Y ≃ₗ[ℝ] (X →ₗ[ℝ] Y) :=
  (TensorProduct.congr ((InnerProductSpace.toDual ℝ X).toLinearEquiv.trans
    LinearMap.toContinuousLinearMap.symm) (LinearEquiv.refl ℝ Y)).trans (dualTensorHomEquiv ℝ X Y)

omit [FiniteDimensional ℝ Y] in
@[simp] lemma tensorHom_tmul (x z : X) (y : Y) : tensorHom X Y (x ⊗ₜ y) z = ⟪x, z⟫ • y := rfl

omit [FiniteDimensional ℝ Y] in
lemma inner_tensorHom (θ : X ⊗[ℝ] Y) (x : X) (y : Y) : ⟪tensorHom X Y θ x, y⟫ = ⟪θ, x ⊗ₜ y⟫ := by
  induction θ with
  | tmul a b => rw [tensorHom_tmul, inner_tmul, real_inner_smul_left]
  | add a b ha hb => rw [map_add, LinearMap.add_apply, inner_add_left, ha, hb, inner_add_left]

omit [FiniteDimensional ℝ Y] in
lemma tensorHom_map {ξ : Representation ℝ G X} (η : Representation ℝ G Y) (hξ : IsOrtho ξ) (g : G)
    (θ : X ⊗[ℝ] Y) (x : X) :
    tensorHom X Y ((ξ.tprod η) g θ) (ξ g x) = η g (tensorHom X Y θ x) := by
  induction θ with
  | tmul a b => rw [tprod_apply, map_tmul, tensorHom_tmul, tensorHom_tmul, hξ, map_smul]
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, ha, hb, map_add, LinearMap.add_apply, map_add]

omit [FiniteDimensional ℝ Y] in
lemma tensorHom_symm_map {ξ : Representation ℝ G X} (η : Representation ℝ G Y) (hξ : IsOrtho ξ)
    (g : G) (f f' : X →ₗ[ℝ] Y) (h : ∀ x, f' (ξ g x) = η g (f x)) :
    (tensorHom X Y).symm f' = (ξ.tprod η) g ((tensorHom X Y).symm f) := by
  rw [LinearEquiv.symm_apply_eq]
  refine LinearMap.ext fun x => ?_
  have h1 : x = ξ g (ξ g⁻¹ x) := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [h1, tensorHom_map η hξ, h, LinearEquiv.apply_symm_apply]

/-- A linear equivalence of spaces of linear maps that respects equivariance gives an equivalence of
the spaces of equivariant maps. -/
def interCongr {A B C D : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] [AddCommGroup D] [Module ℝ D] {a : Representation ℝ G A}
    {b : Representation ℝ G B} {c : Representation ℝ G C} {d : Representation ℝ G D}
    (e : (A →ₗ[ℝ] B) ≃ₗ[ℝ] (C →ₗ[ℝ] D))
    (h : ∀ f, (∀ g, f ∘ₗ a g = b g ∘ₗ f) ↔ ∀ g, e f ∘ₗ c g = d g ∘ₗ e f) :
    IntertwiningMap a b ≃ₗ[ℝ] IntertwiningMap c d where
  toFun f := ⟨e f.toLinearMap, (h _).1 f.isIntertwining'⟩
  map_add' f f' := IntertwiningMap.ext (by
    simp only [IntertwiningMap.add_toLinearMap]; exact map_add e _ _)
  map_smul' r f := IntertwiningMap.ext (by
    simp only [IntertwiningMap.toLinearMap_smul]; exact map_smul e _ _)
  invFun f := ⟨e.symm f.toLinearMap, (h _).2 (by
    rw [LinearEquiv.apply_symm_apply]; exact f.isIntertwining')⟩
  left_inv f := IntertwiningMap.ext (e.symm_apply_apply _)
  right_inv f := IntertwiningMap.ext (e.apply_symm_apply _)

omit [FiniteDimensional ℝ Y] in
/-- The equivariant maps `X → Y` are the invariants of `X ⊗ Y`. -/
noncomputable def homInvariants (ξ : Representation ℝ G X) (η : Representation ℝ G Y)
    (hξ : IsOrtho ξ) : IntertwiningMap ξ η ≃ₗ[ℝ] (ξ.tprod η).invariants where
  toFun f := ⟨(tensorHom X Y).symm f.toLinearMap, fun g =>
    (tensorHom_symm_map η hξ g _ _ (IntertwiningMap.isIntertwining ξ η f g)).symm⟩
  map_add' f f' := by
    apply Subtype.ext
    simp only [IntertwiningMap.add_toLinearMap, map_add, Submodule.coe_add]
  map_smul' r f := by
    apply Subtype.ext
    simp only [IntertwiningMap.toLinearMap_smul, map_smul, SetLike.val_smul, RingHom.id_apply]
  invFun θ := ⟨tensorHom X Y θ.1, fun g => LinearMap.ext fun x => by
    have := tensorHom_map η hξ g θ.1 x
    rwa [θ.2 g] at this⟩
  left_inv f := IntertwiningMap.ext (LinearEquiv.apply_symm_apply _ _)
  right_inv θ := Subtype.ext (LinearEquiv.symm_apply_apply _ _)

omit [FiniteDimensional ℝ Y] in
lemma inner_homInvariants {ξ : Representation ℝ G X} {η : Representation ℝ G Y} (hξ : IsOrtho ξ)
    (f : IntertwiningMap ξ η) (x : X) (y : Y) :
    ⟪(homInvariants ξ η hξ f : X ⊗[ℝ] Y), x ⊗ₜ y⟫ = ⟪f x, y⟫ := by
  have h : (homInvariants ξ η hξ f : X ⊗[ℝ] Y) = (tensorHom X Y).symm f.toLinearMap := rfl
  rw [← inner_tensorHom, h, LinearEquiv.apply_symm_apply]; rfl

variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

variable (Y W Z) in
/-- Moving one argument of a linear map to the other side. -/
noncomputable def curryHom : (Z ⊗[ℝ] W →ₗ[ℝ] Y) ≃ₗ[ℝ] (Z →ₗ[ℝ] W ⊗[ℝ] Y) :=
  (TensorProduct.lift.equiv (RingHom.id ℝ) Z W Y).symm.trans
    (LinearEquiv.congrRight (tensorHom W Y).symm)

omit [FiniteDimensional ℝ Y] in
lemma tensorHom_curryHom (f : Z ⊗[ℝ] W →ₗ[ℝ] Y) (x : Z) (w : W) :
    tensorHom W Y (curryHom Y W Z f x) w = f (x ⊗ₜ w) := by
  have h : curryHom Y W Z f x = (tensorHom W Y).symm (TensorProduct.curry f x) := rfl
  rw [h, LinearEquiv.apply_symm_apply, TensorProduct.curry_apply]

omit [FiniteDimensional ℝ Y] in
lemma inner_curryHom (f : Z ⊗[ℝ] W →ₗ[ℝ] Y) (x : Z) (w : W) (y : Y) :
    ⟪curryHom Y W Z f x, w ⊗ₜ y⟫ = ⟪f (x ⊗ₜ w), y⟫ := by
  rw [← inner_tensorHom, tensorHom_curryHom]

/-- Moving one argument to the other side: the equivariant maps `Z ⊗ W → Y` are the equivariant
maps `Z → W ⊗ Y`. -/
noncomputable def homCurry (ξ : Representation ℝ G Z) (ρ : Representation ℝ G W)
    (η : Representation ℝ G Y) (hρ : IsOrtho ρ) :
    IntertwiningMap (ξ.tprod ρ) η ≃ₗ[ℝ] IntertwiningMap ξ (ρ.tprod η) :=
  interCongr (curryHom Y W Z) fun f => by
    have key : ∀ (g : G) (x : Z) (w : W), tensorHom W Y ((ρ.tprod η) g (curryHom Y W Z f x))
        (ρ g w) = η g (f (x ⊗ₜ w)) := fun g x w => by
      rw [tensorHom_map η hρ, tensorHom_curryHom]
    constructor
    · refine fun h g => LinearMap.ext fun x => (tensorHom W Y).injective (LinearMap.ext fun w => ?_)
      have h1 : w = ρ g (ρ g⁻¹ w) := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, key, tensorHom_curryHom]
      exact LinearMap.congr_fun (h g) (x ⊗ₜ _)
    · refine fun h g => TensorProduct.ext' fun x w => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, tprod_apply, map_tmul, ← key,
        ← tensorHom_curryHom]
      exact congrArg (fun t => tensorHom W Y t (ρ g w)) (LinearMap.congr_fun (h g) x)

omit [FiniteDimensional ℝ Y] in
lemma inner_homCurry {ξ : Representation ℝ G Z} {ρ : Representation ℝ G W}
    {η : Representation ℝ G Y} (hρ : IsOrtho ρ) (f : IntertwiningMap (ξ.tprod ρ) η) (x : Z) (w : W)
    (y : Y) : ⟪homCurry ξ ρ η hρ f x, w ⊗ₜ y⟫ = ⟪f (x ⊗ₜ w), y⟫ :=
  inner_curryHom f.toLinearMap x w y

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
lemma IsOrtho.tprod {ξ : Representation ℝ G X} {η : Representation ℝ G Y} (hξ : IsOrtho ξ)
    (hη : IsOrtho η) : IsOrtho (ξ.tprod η) := fun g x y => by
  let f : X →ₗᵢ[ℝ] X := (ξ g).isometryOfInner (hξ g)
  let h : Y →ₗᵢ[ℝ] Y := (η g).isometryOfInner (hη g)
  exact inner_map_map f h x y

end inner

/-! ### Sums of irreducible constituents with multiplicities -/

section mult

variable {ι : Type*} {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]

/-- The representation on `⨁ i, (U i)^(m i)`. -/
def multRep (σ : ∀ i, Representation ℝ G (U i)) (m : ι → ℕ) :
    Representation ℝ G (∀ i, Fin (m i) → U i) where
  toFun g := LinearMap.pi fun i => LinearMap.pi fun k =>
    σ i g ∘ₗ LinearMap.proj k ∘ₗ LinearMap.proj i
  map_one' := LinearMap.ext fun x => by ext i k; simp
  map_mul' g h := LinearMap.ext fun x => by ext i k; simp

@[simp] lemma multRep_apply (σ : ∀ i, Representation ℝ G (U i)) (m : ι → ℕ) (g : G)
    (x : ∀ i, Fin (m i) → U i) (i : ι) (k : Fin (m i)) : multRep σ m g x i k = σ i g (x i k) := rfl

variable {σ : ∀ i, Representation ℝ G (U i)} {m : ι → ℕ}

/-- The projection on one summand. -/
def multProj (σ : ∀ i, Representation ℝ G (U i)) (m : ι → ℕ) (i : ι) (k : Fin (m i)) :
    IntertwiningMap (multRep σ m) (σ i) :=
  ⟨LinearMap.proj k ∘ₗ LinearMap.proj i, fun _ => rfl⟩

lemma multProj_apply (i : ι) (k : Fin (m i)) (x : ∀ i, Fin (m i) → U i) :
    multProj σ m i k x = x i k := rfl

/-- A matrix of equivariant maps acts on the sum. -/
def multMat (A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (IntertwiningMap (σ i) (σ i))) :
    IntertwiningMap (multRep σ m) (multRep σ m) :=
  ⟨LinearMap.pi fun i => LinearMap.pi fun k =>
    ∑ l, (A i k l).toLinearMap ∘ₗ LinearMap.proj l ∘ₗ LinearMap.proj i, fun g =>
      LinearMap.ext fun x => by
        ext i k
        simp [IntertwiningMap.isIntertwining, map_sum]⟩

lemma multMat_apply (A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (IntertwiningMap (σ i) (σ i)))
    (x : ∀ i, Fin (m i) → U i) (i : ι) (k : Fin (m i)) :
    multMat A x i k = ∑ l, A i k l (x i l) := by
  change (∑ l, (A i k l).toLinearMap ∘ₗ LinearMap.proj l ∘ₗ LinearMap.proj i) x = _
  simp

/-- Matrices of equivariant maps act on the sum. -/
def multHom (σ : ∀ i, Representation ℝ G (U i)) (m : ι → ℕ) :
    (∀ i, Matrix (Fin (m i)) (Fin (m i)) (IntertwiningMap (σ i) (σ i))) →ₐ[ℝ]
      IntertwiningMap (multRep σ m) (multRep σ m) :=
  AlgHom.ofLinearMap
    { toFun := multMat
      map_add' := fun A B => IntertwiningMap.ext (LinearMap.ext fun x => by
        ext i k
        simp [multMat_apply, Finset.sum_add_distrib])
      map_smul' := fun r A => IntertwiningMap.ext (LinearMap.ext fun x => by
        ext i k
        simp [multMat_apply, Finset.smul_sum]) }
    (IntertwiningMap.ext (LinearMap.ext fun x => by
      ext i k
      refine (multMat_apply _ x i k).trans ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl; simp [Matrix.one_apply_ne hl.symm]
      · simp))
    fun A B => IntertwiningMap.ext (LinearMap.ext fun x => by
      ext i k
      refine (multMat_apply _ x i k).trans (Eq.trans ?_ (multMat_apply A (multMat B x) i k).symm)
      simp only [Pi.mul_apply, Matrix.mul_apply, IntertwiningMap.sum_apply,
        IntertwiningMap.mul_apply, multMat_apply, map_sum]
      exact Finset.sum_comm)

lemma multHom_apply (A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (IntertwiningMap (σ i) (σ i)))
    (x : ∀ i, Fin (m i) → U i) (i : ι) (k : Fin (m i)) :
    multHom σ m A x i k = ∑ l, A i k l (x i l) := multMat_apply A x i k

variable [DecidableEq ι]

/-- The inclusion of one summand. -/
def multIncl (σ : ∀ i, Representation ℝ G (U i)) (m : ι → ℕ) (i : ι) (k : Fin (m i)) :
    IntertwiningMap (σ i) (multRep σ m) :=
  ⟨LinearMap.single ℝ (fun i => Fin (m i) → U i) i ∘ₗ LinearMap.single ℝ (fun _ => U i) k,
    fun g => LinearMap.ext fun x => by
      ext j l
      by_cases hj : j = i
      · subst hj
        by_cases hl : l = k
        · subst hl; simp
        · simp [Pi.single_eq_of_ne hl]
      · simp [Pi.single_eq_of_ne hj]⟩

lemma multIncl_apply (i : ι) (k : Fin (m i)) (x : U i) :
    multIncl σ m i k x = Pi.single i (Pi.single k x) := rfl

variable [Fintype ι]

omit [∀ i, Module ℝ (U i)] in
lemma eq_sum_single (x : ∀ i, Fin (m i) → U i) :
    x = ∑ i, ∑ k, (Pi.single i (Pi.single k (x i k)) : ∀ i, Fin (m i) → U i) := by
  ext j l
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single j]
  · rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single l]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk.symm]
    · simp
  · intro i _ hi
    rw [Finset.sum_apply, Finset.sum_apply]
    simp [Pi.single_eq_of_ne hi.symm]
  · simp

/-- If there is no equivariant map between different summands, the equivariant endomorphisms of
`⨁ i, (U i)^(m i)` are the product of the matrix algebras over the endomorphism algebras. -/
noncomputable def multEnd (h : ∀ i j, i ≠ j → ∀ f : IntertwiningMap (σ i) (σ j), f = 0) :
    (∀ i, Matrix (Fin (m i)) (Fin (m i)) (IntertwiningMap (σ i) (σ i))) ≃ₐ[ℝ]
      IntertwiningMap (multRep σ m) (multRep σ m) :=
  AlgEquiv.ofBijective (multHom σ m) <| by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun A hA => ?_
      refine funext fun i => Matrix.ext fun k l => ?_
      refine IntertwiningMap.ext (LinearMap.ext fun u => ?_)
      have h1 := multHom_apply A (Pi.single i (Pi.single l u)) i k
      rw [hA] at h1
      have h2 : ∑ l', A i k l' ((Pi.single i (Pi.single l u) : ∀ i, Fin (m i) → U i) i l') =
          A i k l u := by
        rw [Finset.sum_eq_single l]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · simp
      rw [h2] at h1
      exact h1.symm
    · intro f
      refine ⟨fun i => Matrix.of fun k l => ((multProj σ m i k).comp f).comp (multIncl σ m i l), ?_⟩
      refine IntertwiningMap.ext (LinearMap.ext fun x => ?_)
      ext i k
      have h0 : ∀ (j : ι) (l : Fin (m j)), j ≠ i →
          f (Pi.single j (Pi.single l (x j l))) i k = 0 := fun j l hj => by
        let F : IntertwiningMap (σ j) (σ i) := ((multProj σ m i k).comp f).comp (multIncl σ m j l)
        have := h j i hj F
        exact congrArg (fun F : IntertwiningMap (σ j) (σ i) => F (x j l)) this
      refine (multHom_apply _ x i k).trans ?_
      conv_rhs => rw [eq_sum_single x]
      rw [IntertwiningMap.toLinearMap_apply, map_sum, Finset.sum_apply, Finset.sum_apply,
        Finset.sum_eq_single i]
      · rw [map_sum, Finset.sum_apply, Finset.sum_apply]; rfl
      · intro j _ hj
        rw [map_sum, Finset.sum_apply, Finset.sum_apply]
        exact Finset.sum_eq_zero fun l _ => h0 j l hj
      · simp

/-- The equivariant maps from one constituent to the sum. -/
def multFrom (h : ∀ i j, i ≠ j → ∀ f : IntertwiningMap (σ i) (σ j), f = 0) (i : ι) :
    IntertwiningMap (σ i) (multRep σ m) ≃ₗ[ℝ] (Fin (m i) → IntertwiningMap (σ i) (σ i)) where
  toFun f k := (multProj σ m i k).comp f
  map_add' f f' := funext fun k => IntertwiningMap.ext rfl
  map_smul' r f := funext fun k => IntertwiningMap.ext rfl
  invFun A := ⟨LinearMap.single ℝ (fun i => Fin (m i) → U i) i ∘ₗ
    LinearMap.pi fun k => (A k).toLinearMap, fun g => LinearMap.ext fun x => by
      ext j l
      by_cases hj : j = i
      · subst hj; simp [IntertwiningMap.isIntertwining]
      · simp [Pi.single_eq_of_ne hj]⟩
  left_inv f := by
    refine IntertwiningMap.ext (LinearMap.ext fun x => ?_)
    ext j l
    by_cases hj : j = i
    · subst hj; simp [multProj_apply]
    · have := congrArg (fun F : IntertwiningMap (σ i) (σ j) => F x)
        (h i j (Ne.symm hj) ((multProj σ m j l).comp f))
      simp only [IntertwiningMap.comp_apply, multProj_apply] at this
      simp [Pi.single_eq_of_ne hj, this]
  right_inv A := funext fun k => IntertwiningMap.ext (LinearMap.ext fun x => by
    simp [multProj_apply])

omit [Fintype ι] [DecidableEq ι] in
/-- Between non-isomorphic irreducible representations there is no equivariant map. -/
lemma schur_ne (hσ : ∀ i, (σ i).IsIrreducible) (h : ∀ i j, i ≠ j → IsEmpty ((σ i).Equiv (σ j)))
    (i j : ι) (hij : i ≠ j) (f : IntertwiningMap (σ i) (σ j)) : f = 0 := by
  have := hσ i
  have := hσ j
  have := h i j hij
  exact Subsingleton.elim _ _

variable [∀ i, FiniteDimensional ℝ (U i)]

instance interFinite {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] (a : Representation ℝ G A)
    (b : Representation ℝ G B) : FiniteDimensional ℝ (IntertwiningMap a b) :=
  FiniteDimensional.of_injective
    ({ toFun := fun f => f.toLinearMap, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      IntertwiningMap a b →ₗ[ℝ] (A →ₗ[ℝ] B)) (IntertwiningMap.toLinearMap_injective a b)

omit [DecidableEq ι] in
/-- The dimension of the space of equivariant endomorphisms. -/
lemma finrank_multEnd (h : ∀ i j, i ≠ j → ∀ f : IntertwiningMap (σ i) (σ j), f = 0) :
    Module.finrank ℝ (IntertwiningMap (multRep σ m) (multRep σ m)) =
      ∑ i, m i ^ 2 * Module.finrank ℝ (IntertwiningMap (σ i) (σ i)) := by
  classical
  rw [← (multEnd h).toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.finrank_matrix, Fintype.card_fin, pow_two]

omit [DecidableEq ι] [Fintype ι] in
/-- The dimension of the space of equivariant maps from one constituent. -/
lemma finrank_multFrom (h : ∀ i j, i ≠ j → ∀ f : IntertwiningMap (σ i) (σ j), f = 0) (i : ι) :
    Module.finrank ℝ (IntertwiningMap (σ i) (multRep σ m)) =
      m i * Module.finrank ℝ (IntertwiningMap (σ i) (σ i)) := by
  classical
  rw [(multFrom h i).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

end mult

/-- Equivalent representations have the same equivariant endomorphisms. -/
def endCongr {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    {a : Representation ℝ G A} {b : Representation ℝ G B} (e : a.Equiv b) :
    IntertwiningMap a a ≃ₐ[ℝ] IntertwiningMap b b where
  toFun f := (e.toIntertwiningMap.comp f).comp e.symm.toIntertwiningMap
  invFun f := (e.symm.toIntertwiningMap.comp f).comp e.toIntertwiningMap
  left_inv f := IntertwiningMap.ext (LinearMap.ext fun x => by simp)
  right_inv f := IntertwiningMap.ext (LinearMap.ext fun x => by simp)
  map_mul' f f' := IntertwiningMap.ext (LinearMap.ext fun x => by simp)
  map_add' f f' := IntertwiningMap.ext (LinearMap.ext fun x => by simp)
  commutes' r := IntertwiningMap.ext (LinearMap.ext fun x => by simp)

/-- Equivalent targets give the same equivariant maps. -/
def interRight {A B C : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] {a : Representation ℝ G A} {b : Representation ℝ G B}
    {c : Representation ℝ G C} (e : b.Equiv c) : IntertwiningMap a b ≃ₗ[ℝ] IntertwiningMap a c where
  toFun f := e.toIntertwiningMap.comp f
  invFun f := e.symm.toIntertwiningMap.comp f
  left_inv f := IntertwiningMap.ext (LinearMap.ext fun x => by simp)
  right_inv f := IntertwiningMap.ext (LinearMap.ext fun x => by simp)
  map_add' f f' := IntertwiningMap.ext (LinearMap.ext fun x => by simp)
  map_smul' r f := IntertwiningMap.ext (LinearMap.ext fun x => by simp)


end AlbertPairChannels
