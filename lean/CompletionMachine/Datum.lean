/-
"Ramanujan's Completion Machine", Section 2 and Section 3.2: broken-lattice data (Definition 2.1),
broken objects (Definition 2.2), the wall-realization map of a datum (Definition 2.3), the category
`AdmWall` (Definition 3.3) and the ambient shadow functor (Theorem 3.4).

A lattice `Λ` is given together with its real vector space `V = Λ ⊗ ℝ`, as the `ℤ`-span of a basis
of `V`. A homomorphism `Λ → Λ'` is then the same as a linear map `V → V'` that maps `Λ` into `Λ'`
(`exists_unique_extension`).

The field `level` asks only for `N L_i(Λ) ⊆ ℤ`. Clause (v) of Definition 2.1 asks for more, for
`N Q(Λ^∨) ⊆ ℤ` and `N L_i(Λ^∨) ⊆ ℤ`. It is `Datum.IsLevel` in `Level.lean`, for each coset `Λ + μ`.
-/
import CompletionMachine.Tower
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.CategoryTheory.GradedObject
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Basic

namespace CompletionMachine

open Module exteriorPower Complex

/-! ### Broken-lattice data -/

/-- The core alphabet `Δ_core = {Λ, App, 1/2, sgn, indef}` of **Definition 2.1**(iii). -/
inductive Decoration
  | lambert | appell | half | sign | indef

/-- The rank-one wall factors of **Definition 2.1**(iv), with `q = e^{2πiτ}`:
`W_Λ(x) = (1 - q^x)⁻¹`, `W_App(x) = (1 - z q^x)⁻¹`, `W_{1/2}(x) = 1_{x > 0}`, `W_sgn(x) = sgn x`. A
wall of indefinite type has the factor `sgn x` here. The paper takes these walls in pairs, with the
factor `sgn L_{j,1} - sgn L_{j,2}`; for this kernel see `Datum.isChamberKernel_pairs`. At a pole,
where `q^x = 1` or `z q^x = 1`, the first two factors have the value `0`; the paper does not define
them there. -/
noncomputable def wallFactor (z τ : ℂ) : Decoration → ℝ → ℂ
  | .lambert, x => (1 - cexp (2 * Real.pi * I * τ * x))⁻¹
  | .appell, x => (1 - z * cexp (2 * Real.pi * I * τ * x))⁻¹
  | .half, x => if 0 < x then 1 else 0
  | .sign, x => ((SignType.sign x : ℝ) : ℂ)
  | .indef, x => ((SignType.sign x : ℝ) : ℂ)

/-- **Definition 2.1**: a broken-lattice datum on the real vector space `V = Λ ⊗ ℝ`, with walls
indexed by `ι`. The regularization `𝔟` is left out, since no statement uses it. The anomaly sector
`V₋` can be any subspace. -/
structure Datum (ι V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The lattice `Λ ⊆ V`. -/
  lat : Submodule ℤ V
  isLattice : ∃ (n : ℕ) (b : Basis (Fin n) ℝ V), lat = Submodule.span ℤ (Set.range b)
  /-- The bilinear form `B`. -/
  form : LinearMap.BilinForm ℝ V
  form_symm : ∀ x y, form x y = form y x
  form_nondeg : ∀ x, (∀ y, form x y = 0) → x = 0
  form_integral : ∀ x ∈ lat, ∀ y ∈ lat, ∃ n : ℤ, form x y = n
  /-- The anomaly sector `V₋`. -/
  neg : Submodule ℝ V
  /-- The wall covectors `L_i`. -/
  wall : ι → Dual ℝ V
  wall_rational : ∀ i, ∀ x ∈ lat, ∃ r : ℚ, wall i x = r
  /-- The decorations `δ_i`. -/
  deco : ι → Decoration
  /-- The parameter `z` of the walls of Appell type. -/
  par : ι → ℂ
  /-- The level `N`. -/
  level : ℕ
  level_pos : 0 < level
  level_wall : ∀ i, ∀ x ∈ lat, ∃ n : ℤ, (level : ℝ) * wall i x = n

section

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V] (D : Datum ι V)

omit [Fintype ι] in
include D in
/-- The space `V` of a datum has finite dimension. -/
lemma Datum.finite : Module.Finite ℝ V := by
  obtain ⟨n, b, -⟩ := D.isLattice
  exact Module.Finite.of_basis b

omit [Fintype ι] in
/-- The lattice spans `V` over `ℝ`. -/
lemma Datum.span_lat : Submodule.span ℝ (D.lat : Set V) = ⊤ := by
  obtain ⟨n, b, h⟩ := D.isLattice
  refine eq_top_iff.2 (b.span_eq.symm.le.trans (Submodule.span_mono ?_))
  rw [h]
  exact Submodule.subset_span

/-- The quadratic form `Q(x) = B(x, x)/2`. -/
noncomputable def Datum.quad (x : V) : ℝ := D.form x x / 2

/-- The dual lattice `Λ^∨ ⊆ V`. -/
def Datum.dualLat : Submodule ℤ V where
  carrier := {x | ∀ y ∈ D.lat, ∃ n : ℤ, D.form x y = n}
  add_mem' ha hb y hy := by
    obtain ⟨m, hm⟩ := ha y hy
    obtain ⟨n, hn⟩ := hb y hy
    exact ⟨m + n, by rw [map_add, LinearMap.add_apply, hm, hn]; push_cast; rfl⟩
  zero_mem' y _ := ⟨0, by simp⟩
  smul_mem' t x hx y hy := by
    obtain ⟨m, hm⟩ := hx y hy
    exact ⟨t * m, by rw [map_zsmul, LinearMap.smul_apply, hm]; push_cast; simp⟩

omit [Fintype ι] in
lemma Datum.lat_le_dualLat : D.lat ≤ D.dualLat := fun x hx y hy => D.form_integral x hx y hy

/-- The wall kernel `𝓑(ℓ) = ∏_i W_{δ_i}(L_i(ℓ))` of **Definition 2.1**(iv). -/
noncomputable def Datum.kernel (τ : ℂ) (x : V) : ℂ :=
  ∏ i, wallFactor (D.par i) τ (D.deco i) (D.wall i x)

/-- The term `𝓑(ℓ) q^{Q(ℓ)} e^{2πiB(ℓ,z)}` of the broken object. The elliptic variable
`z ∈ V ⊗ ℂ` is given as the pair of its real and imaginary parts. -/
noncomputable def Datum.term (τ : ℂ) (z : V × V) (x : V) : ℂ :=
  D.kernel τ x * cexp (2 * Real.pi * I * τ * D.quad x) *
    cexp (2 * Real.pi * I * (D.form x z.1 + D.form x z.2 * I))

/-- **Definition 2.2**: the broken object `F_{𝔇,μ}(τ, z) = ∑_{ℓ ∈ Λ+μ} 𝓑(ℓ) q^{Q(ℓ)} e^{2πiB(ℓ,z)}`,
for `μ` in the dual lattice. -/
noncomputable def Datum.broken (μ : V) (τ : ℂ) (z : V × V) : ℂ := ∑' x : D.lat, D.term τ z (x + μ)

/-- The broken object depends only on the coset of `μ` modulo `Λ`. -/
theorem Datum.broken_add (μ : V) {ν : V} (hν : ν ∈ D.lat) (τ : ℂ) (z : V × V) :
    D.broken (μ + ν) τ z = D.broken μ τ z := by
  rw [broken, broken, ← (Equiv.addRight (⟨ν, hν⟩ : D.lat)).tsum_eq fun x : D.lat =>
    D.term τ z (x + μ)]
  refine tsum_congr fun x => ?_
  rw [Equiv.coe_addRight, Submodule.coe_add, add_assoc, add_comm ν μ]

/-- **Definition 2.3**: the covectors `L_i⁻ = L_i|_{V₋}` of the datum. The wall-realization map
`ρ_𝔇`, the effective wall space `S_𝔇` and the effective rank `d_eff(𝔇)` are those of this family. -/
def Datum.wallData : WallData ι D.neg := ⟨fun i => D.wall i ∘ₗ D.neg.subtype⟩

end

/-! ### The category of data and the ambient shadow functor -/

section Morphism

variable {ι κ ν V W X : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup X] [Module ℝ X]

omit [Fintype ι] in
/-- A homomorphism from the lattice `Λ` to a real vector space `W` has exactly one extension to a
linear map `V → W`. So the `ℤ`-linear maps `Λ → Λ'` are the linear maps `V → V'` that map `Λ` into
`Λ'`. -/
theorem Datum.exists_unique_extension (D : Datum ι V) (t : D.lat →ₗ[ℤ] W) :
    ∃! T : V →ₗ[ℝ] W, ∀ x : D.lat, T x = t x := by
  obtain ⟨n, b, h⟩ := D.isLattice
  have hb : ∀ i, b i ∈ D.lat := fun i => by rw [h]; exact Submodule.subset_span ⟨i, rfl⟩
  refine ⟨b.constr ℝ fun i => t ⟨b i, hb i⟩, fun x => ?_, fun T hT => b.ext fun i => ?_⟩
  · obtain ⟨x, hx⟩ := x
    have key : ∀ y, ∀ hy : y ∈ Submodule.span ℤ (Set.range b),
        b.constr ℝ (fun i => t ⟨b i, hb i⟩) y = t ⟨y, h ▸ hy⟩ := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; rw [Basis.constr_basis]
      | zero => rw [map_zero]; exact (map_zero t).symm
      | add y z hy hz h1 h2 =>
        rw [map_add, h1, h2, ← map_add]; rfl
      | smul a y hy h1 =>
        rw [map_zsmul, h1, ← map_zsmul]; rfl
    exact key x (h ▸ hx)
  · rw [Basis.constr_basis]
    exact hT ⟨b i, hb i⟩

/-- **Definition 3.3**: a morphism of broken-lattice data, given by the linear map `V → V'` that
extends `T : Λ → Λ'`. Condition (iv) on the decorations is not used in Theorem 3.4 and is left out,
so this category has more morphisms than that of the paper. -/
@[ext]
structure Datum.Hom (D : Datum ι V) (D' : Datum κ W) where
  /-- The map `T : V → V'`. -/
  toLin : V →ₗ[ℝ] W
  map_lat : ∀ x ∈ D.lat, toLin x ∈ D'.lat
  quad_eq : ∀ x ∈ D.lat, D'.quad (toLin x) = D.quad x
  map_neg : ∀ x ∈ D.neg, toLin x ∈ D'.neg
  pullback : ∀ j, (D'.wallData.wall j) ∘ₗ toLin.restrict map_neg ∈ D.wallData.S

variable {D : Datum ι V} {D' : Datum κ W} {D'' : Datum ν X}

/-- The restriction `T₋ : V₋ → V'₋`. -/
def Datum.Hom.minus (T : D.Hom D') : D.neg →ₗ[ℝ] D'.neg := T.toLin.restrict T.map_neg

/-- The pullback `T₋* : (V'₋)* → V₋*`. -/
def Datum.Hom.minusDual (T : D.Hom D') : Dual ℝ D'.neg →ₗ[ℝ] Dual ℝ D.neg := T.minus.dualMap

/-- `T₋*` maps `S_{𝔇'}` into `S_𝔇`. This is condition (iii), extended linearly. -/
lemma Datum.Hom.minusDual_mem (T : D.Hom D') {x : Dual ℝ D'.neg} (hx : x ∈ D'.wallData.S) :
    T.minusDual x ∈ D.wallData.S := by
  rw [WallData.S_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact T.pullback j
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul t x _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1

/-- The identity morphism. -/
def Datum.Hom.id (D : Datum ι V) : D.Hom D where
  toLin := LinearMap.id
  map_lat _ h := h
  quad_eq _ _ := rfl
  map_neg _ h := h
  pullback j := D.wallData.wall_mem_S j

/-- The composition of morphisms. -/
def Datum.Hom.comp (T : D'.Hom D'') (R : D.Hom D') : D.Hom D'' where
  toLin := T.toLin ∘ₗ R.toLin
  map_lat x h := T.map_lat _ (R.map_lat x h)
  quad_eq x h := by rw [LinearMap.comp_apply, T.quad_eq _ (R.map_lat x h), R.quad_eq x h]
  map_neg x h := T.map_neg _ (R.map_neg x h)
  pullback j := R.minusDual_mem (T.pullback j)

/-- `⋀^j T₋*` maps `Sh^j(𝔇')` into `Sh^j(𝔇)`. -/
lemma Datum.Hom.map_Sh (T : D.Hom D') (j : ℕ) {x : ⋀[ℝ]^j (Dual ℝ D'.neg)}
    (hx : x ∈ D'.wallData.Sh j) : exteriorPower.map j T.minusDual x ∈ D.wallData.Sh j := by
  rw [WallData.Sh_eq] at hx ⊢
  obtain ⟨y, rfl⟩ := hx
  refine ⟨exteriorPower.map j (T.minusDual.restrict fun _ h => T.minusDual_mem h) y, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← exteriorPower.map_comp,
    ← exteriorPower.map_comp]
  rfl

/-- The map `Sh^j(𝔇') → Sh^j(𝔇)` induced by a morphism `T : 𝔇 → 𝔇'`: the restriction of
`⋀^j T₋*`. -/
noncomputable def Datum.Hom.sh (T : D.Hom D') (j : ℕ) : D'.wallData.Sh j →ₗ[ℝ] D.wallData.Sh j :=
  (exteriorPower.map j T.minusDual).restrict fun _ h => T.map_Sh j h

/-- **Theorem 3.4**: the induced map is the exterior pullback. -/
theorem Datum.Hom.sh_coe (T : D.Hom D') (j : ℕ) (x : D'.wallData.Sh j) :
    (T.sh j x : ⋀[ℝ]^j (Dual ℝ D.neg)) = exteriorPower.map j T.minusDual x := rfl

/-- **Theorem 3.4**: `𝒮(id) = id`. -/
theorem Datum.Hom.sh_id (D : Datum ι V) (j : ℕ) : (Datum.Hom.id D).sh j = LinearMap.id := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [sh_coe]
  have : (Datum.Hom.id D).minusDual = LinearMap.id := rfl
  rw [this, exteriorPower.map_id]
  rfl

/-- **Theorem 3.4**: `𝒮(T ∘ T') = 𝒮(T') ∘ 𝒮(T)`. -/
theorem Datum.Hom.sh_comp (T : D'.Hom D'') (R : D.Hom D') (j : ℕ) :
    (T.comp R).sh j = R.sh j ∘ₗ T.sh j := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [sh_coe, LinearMap.comp_apply, sh_coe, sh_coe, ← LinearMap.comp_apply,
    ← exteriorPower.map_comp]
  rfl

end Morphism

section Category

open CategoryTheory Opposite

/-- The objects of the category `AdmWall`: a broken-lattice datum with a finite number `m` of
walls. -/
structure AdmWall where
  /-- The number of walls. -/
  m : ℕ
  /-- The space `V = Λ ⊗ ℝ`. -/
  V : Type
  [grp : AddCommGroup V]
  [mod : Module ℝ V]
  /-- The datum. -/
  datum : Datum (Fin m) V

attribute [instance] AdmWall.grp AdmWall.mod

instance : Category AdmWall where
  Hom A B := A.datum.Hom B.datum
  id A := Datum.Hom.id A.datum
  comp R T := T.comp R

/-- **Theorem 3.4** (Ambient shadow functor): `𝔇 ↦ Sh^•(𝔇)` is a functor from `AdmWallᵒᵖ` to the
graded real vector spaces. On a morphism `T` it is the exterior pullback along `T₋`. -/
noncomputable def shadowFunctor : AdmWallᵒᵖ ⥤ GradedObject ℕ (ModuleCat ℝ) where
  obj A j := ModuleCat.of ℝ (A.unop.datum.wallData.Sh j)
  map T j := ModuleCat.ofHom (Datum.Hom.sh T.unop j)
  map_id A := funext fun j => by
    change ModuleCat.ofHom (Datum.Hom.sh (Datum.Hom.id A.unop.datum) j) = _
    rw [Datum.Hom.sh_id]
    rfl
  map_comp T R := funext fun j => by
    change ModuleCat.ofHom (Datum.Hom.sh (Datum.Hom.comp T.unop R.unop) j) = _
    rw [Datum.Hom.sh_comp]
    rfl

end Category

end CompletionMachine
