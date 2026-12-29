/-
"The Albert-Griess Carrier", Definition 3.1 and the second statement of Theorem 4.2: the universal
Albert-Griess carrier is zero.

`Carrier μ kaff σ ν U` is the structure of Definition 3.1 on a vertex algebra `U`: a grading, a
conformal vector `ω` of some central charge, the fields `X_a` of weight 2 and `A_D` of weight 3, and
the relations (12) to (21). The paper takes for `S` one equivariant map `Sym²𝔣₄ → V₄`; here `S` is
any symmetric bilinear map with values in weight four, so nothing is assumed on it. The universal
vertex algebra with these data is the initial one: `IsUniversal` says that there is exactly one
homomorphism to every other vertex algebra with such data that respects them.

Every such `U` is zero (`Carrier.subsingleton`), and the zero algebra is universal
(`exists_universal`), so the universal algebra exists and is zero, for all values of the parameters.
`Carrier.twist` and `Carrier.IsUniversal.exists_action` are the last sentence of Definition 3.1: the
relations are `F₄`-equivariant, so `F₄` acts on the universal algebra.
-/
import AlbertCarrier.NoCarrier
import WeightFourDatum.Commutant
import Mathlib.Algebra.Lie.Killing

namespace AlbertCarrier

noncomputable section

open WeightFourDatum WeightFourDatum.Albert VertexAlgebra
open Representation hiding prod
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [VertexAlgebra U] {μ kaff σ ν : ℂ}

/-- Definition 3.1: a vertex algebra with a conformal vector `ω`, fields `X_a` (`a ∈ V`) of weight 2
and `A_D` (`D ∈ 𝔣₄`) of weight 3, and the relations (12) to (21). -/
structure Carrier (μ kaff σ ν : ℂ) (U : Type*) [AddCommGroup U] [Module ℂ U]
    [VertexAlgebra U] where
  /-- The grading by weight. -/
  gr : Grading U
  /-- The conformal vector. -/
  ω : U
  /-- The central charge. -/
  c : ℂ
  isConformal : gr.IsConformal ω c
  /-- The fields `X_a`. -/
  X : V →ₗ[ℝ] U
  /-- The fields `A_D`. -/
  A : f4 →ₗ[ℝ] U
  /-- The weight-four part of `A_D(1) A_E`, up to the scale `ν`. -/
  S : f4 →ₗ[ℝ] f4 →ₗ[ℝ] U
  X_mem : ∀ a, X a ∈ gr.wt 2
  A_mem : ∀ D, A D ∈ gr.wt 3
  S_mem : ∀ D E, S D E ∈ gr.wt 4
  S_symm : ∀ D E, S D E = S E D
  /-- (12) -/
  X_three_X : ∀ a b, prod 3 (X a) (X b) = ((inner ℝ a b : ℝ) : ℂ) • vac
  /-- (13) -/
  X_two_X : ∀ a b, prod 2 (X a) (X b) = 0
  /-- (14) -/
  X_one_X : ∀ a b, prod 1 (X a) (X b) = X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω
  /-- (15) -/
  X_zero_X : ∀ a b, prod 0 (X a) (X b) =
    (1 / 2 : ℂ) • transl (X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω) + A (dd (a : Albert) b)
  /-- (16) -/
  A_two_X : ∀ D a, prod 2 (A D) (X a) = X (act D a)
  /-- (17) -/
  A_one_X : ∀ D a, prod 1 (A D) (X a) = σ • transl (X (act D a))
  /-- (18) -/
  A_five_A : ∀ D E, prod 5 (A D) (A E) = (kaff * ((killingForm ℝ f4 D E : ℝ) : ℂ)) • vac
  /-- (19) -/
  A_four_A : ∀ D E, prod 4 (A D) (A E) = 0
  /-- (20) -/
  A_two_A : ∀ D E, prod 2 (A D) (A E) = A ⁅D, E⁆
  /-- (21) -/
  A_one_A : ∀ D E, prod 1 (A D) (A E) = ν • S D E + (1 / 2 : ℂ) • transl (A ⁅D, E⁆)

/-- **Theorem 4.2**, second statement: a vertex algebra with the data of Definition 3.1 is zero, for
all values of the parameters. -/
theorem Carrier.subsingleton (C : Carrier μ kaff σ ν U) : Subsingleton U :=
  subsingleton_of_relations C.ω μ C.X C.A C.X_zero_X C.A_two_X C.X_three_X

/-- A homomorphism of vertex algebras. -/
structure IsHom {U' : Type*} [AddCommGroup U'] [Module ℂ U'] [VertexAlgebra U']
    (f : U →ₗ[ℂ] U') : Prop where
  map_vac : f vac = vac
  map_prod : ∀ n u v, f (prod n u v) = prod n (f u) (f v)

/-- `U` with the data `C` is the universal vertex algebra of Definition 3.1: to every vertex algebra
with such data there is exactly one homomorphism that respects them. -/
def Carrier.IsUniversal (C : Carrier μ kaff σ ν U) : Prop :=
  ∀ (U' : Type v) [AddCommGroup U'] [Module ℂ U'] [VertexAlgebra U'] (C' : Carrier μ kaff σ ν U'),
    ∃! f : U →ₗ[ℂ] U', IsHom f ∧ f C.ω = C'.ω ∧ (∀ a, f (C.X a) = C'.X a) ∧
      ∀ D, f (C.A D) = C'.A D

/-- The zero vertex algebra. -/
instance zeroAlgebra : VertexAlgebra PUnit.{1} where
  prod _ := 0
  vac := 0
  truncation _ _ := ⟨0, fun _ _ => rfl⟩
  vac_prod _ _ := Subsingleton.elim _ _
  prod_vac _ := rfl
  prod_vac_nonneg _ _ _ := rfl
  borcherds _ _ _ _ _ _ := Subsingleton.elim _ _

/-- The zero algebra carries the data of Definition 3.1. -/
def zeroCarrier : Carrier μ kaff σ ν PUnit.{1} where
  gr :=
    { wt := fun _ => ⊥
      isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        (fun _ => disjoint_bot_left)
        (eq_top_iff.2 fun x _ => (Submodule.mem_bot ℂ).2 (Subsingleton.elim x 0) |>
          Submodule.mem_iSup_of_mem 0)
      vac_mem := rfl
      prod_mem := fun _ _ _ _ _ => (Submodule.mem_bot ℂ).2 (Subsingleton.elim _ _) }
  ω := 0
  c := 0
  isConformal := ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, rfl, rfl, fun _ _ => rfl⟩
  X := 0
  A := 0
  S := 0
  X_mem _ := rfl
  A_mem _ := rfl
  S_mem _ _ := rfl
  S_symm _ _ := rfl
  X_three_X _ _ := rfl
  X_two_X _ _ := rfl
  X_one_X _ _ := rfl
  X_zero_X _ _ := rfl
  A_two_X _ _ := rfl
  A_one_X _ _ := rfl
  A_five_A _ _ := rfl
  A_four_A _ _ := rfl
  A_two_A _ _ := rfl
  A_one_A _ _ := rfl

/-- **Theorem 4.2**, second statement, for the universal algebra: for all `μ, kaff, σ, ν` the
universal vertex algebra of Definition 3.1 exists and is zero. -/
theorem exists_universal (μ kaff σ ν : ℂ) :
    (∃ C : Carrier μ kaff σ ν PUnit.{1}, Carrier.IsUniversal.{v} C) ∧
      ∀ (U : Type*) [AddCommGroup U] [Module ℂ U] [VertexAlgebra U] (C : Carrier μ kaff σ ν U),
        Carrier.IsUniversal.{v} C → ∀ u : U, u = 0 := by
  refine ⟨⟨zeroCarrier, fun U' _ _ _ C' => ?_⟩, fun U _ _ _ C _ u => ?_⟩
  · have := C'.subsingleton
    exact ⟨0, ⟨⟨Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩, Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
      fun f _ => LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  · have := C.subsingleton
    exact Subsingleton.elim _ _

/-! ### Equivariance of the relations -/

lemma onF_lie (g : F4) (D E : f4) : F4.onF g ⁅D, E⁆ = ⁅F4.onF g D, F4.onF g E⁆ :=
  ev_injective <| LinearMap.ext fun x => by
    rw [ev_lie_apply, F4.ev_onF, ev_lie_apply, F4.ev_onF, F4.ev_onF, F4.ev_onF, F4.ev_onF,
      F4.inv_apply, F4.inv_apply, map_sub]

/-- The Killing form of `𝔣₄` is `F₄`-invariant. -/
lemma killing_onF (g : F4) (D E : f4) :
    killingForm ℝ f4 (F4.onF g D) (F4.onF g E) = killingForm ℝ f4 D E :=
  LieAlgebra.killingForm_of_equiv_apply (R := ℝ) (L := f4) (L' := f4)
    { toLinearMap := F4.onF g
      map_lie' := fun {D E} => onF_lie g D E
      invFun := F4.onF g⁻¹
      left_inv := fun D => by
        change (F4.onF g⁻¹ * F4.onF g) D = D
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      right_inv := fun D => rep_apply_inv F4.onF g D } D E

lemma act_onV (g : F4) (D : f4) (a : V) : act (F4.onF g D) (F4.onV g a) = F4.onV g (act D a) :=
  Subtype.ext (F4.ev_onF' g D a)

/-- Definition 3.1, last sentence: the relations are `F₄`-equivariant. If `X`, `A`, `S` satisfy
them, then so do `X_{ga}`, `A_{gD}`, `S(gD, gE)`, with the same `ω` and the same parameters. -/
def Carrier.twist (C : Carrier μ kaff σ ν U) (g : F4) : Carrier μ kaff σ ν U where
  gr := C.gr
  ω := C.ω
  c := C.c
  isConformal := C.isConformal
  X := C.X ∘ₗ F4.onV g
  A := C.A ∘ₗ F4.onF g
  S := C.S.compl₁₂ (F4.onF g) (F4.onF g)
  X_mem _ := C.X_mem _
  A_mem _ := C.A_mem _
  S_mem _ _ := C.S_mem _ _
  S_symm _ _ := C.S_symm _ _
  X_three_X a b := by
    simp only [LinearMap.comp_apply]; rw [C.X_three_X, inner_onV]
  X_two_X _ _ := C.X_two_X _ _
  X_one_X a b := by
    simp only [LinearMap.comp_apply]; rw [C.X_one_X, inner_onV, onV_vmul]
  X_zero_X a b := by
    simp only [LinearMap.comp_apply]; rw [C.X_zero_X, inner_onV, onV_vmul, onF_dd_V]
  A_two_X D a := by
    simp only [LinearMap.comp_apply]; rw [C.A_two_X, act_onV]
  A_one_X D a := by
    simp only [LinearMap.comp_apply]; rw [C.A_one_X, act_onV]
  A_five_A D E := by
    simp only [LinearMap.comp_apply]; rw [C.A_five_A, killing_onF]
  A_four_A _ _ := C.A_four_A _ _
  A_two_A D E := by
    simp only [LinearMap.comp_apply]; rw [C.A_two_A, onF_lie]
  A_one_A D E := by
    simp only [LinearMap.comp_apply, LinearMap.compl₁₂_apply]; rw [C.A_one_A, onF_lie]

/-- Definition 3.1, last sentence: `F₄` acts on the universal vertex algebra by automorphisms that
fix `ω` and send `X_a` to `X_{ga}` and `A_D` to `A_{gD}`. This is derived from the universal
property and the equivariance of the relations. By Theorem 4.2 the algebra is zero. -/
theorem Carrier.IsUniversal.exists_action {U : Type v} [AddCommGroup U] [Module ℂ U]
    [VertexAlgebra U] {C : Carrier μ kaff σ ν U} (hC : Carrier.IsUniversal.{v} C) :
    ∃ ρ : Representation ℂ F4 U, (∀ g n u v, ρ g (prod n u v) = prod n (ρ g u) (ρ g v)) ∧
      (∀ g, ρ g C.ω = C.ω) ∧ (∀ g a, ρ g (C.X a) = C.X (F4.onV g a)) ∧
        ∀ g D, ρ g (C.A D) = C.A (F4.onF g D) := by
  choose f hf hu using fun g => hC U (C.twist g)
  have hω : ∀ g, f g C.ω = C.ω := fun g => (hf g).2.1
  have hX : ∀ g a, f g (C.X a) = C.X (F4.onV g a) := fun g a => (hf g).2.2.1 a
  have hA : ∀ g D, f g (C.A D) = C.A (F4.onF g D) := fun g D => (hf g).2.2.2 D
  refine ⟨⟨⟨f, ?_⟩, fun g h => ?_⟩, fun g => (hf g).1.map_prod, hω, hX, hA⟩
  · refine (hu 1 1 ⟨⟨rfl, fun _ _ _ => rfl⟩, rfl, fun a => ?_, fun D => ?_⟩).symm
    · change C.X a = C.X (F4.onV 1 a)
      rw [map_one]; rfl
    · change C.A D = C.A (F4.onF 1 D)
      rw [map_one]; rfl
  · refine (hu (g * h) (f g * f h) ⟨⟨?_, fun n u v => ?_⟩, ?_, fun a => ?_, fun D => ?_⟩).symm
    · rw [Module.End.mul_apply, (hf h).1.map_vac, (hf g).1.map_vac]
    · rw [Module.End.mul_apply, (hf h).1.map_prod, (hf g).1.map_prod]; rfl
    · change f g (f h C.ω) = C.ω
      rw [hω, hω]
    · change f g (f h (C.X a)) = C.X (F4.onV (g * h) a)
      rw [hX, hX, map_mul]; rfl
    · change f g (f h (C.A D)) = C.A (F4.onF (g * h) D)
      rw [hA, hA, map_mul]; rfl

end

end AlbertCarrier
