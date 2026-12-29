/-
"The Mock Ending Completed", Section 1: decorated broken-lattice data and their broken objects
(Definition 1.1), and the first sentence of Theorem 2.2 (Theorem A): the category `AdmWall` and the
ambient shadow functor.

The definition of this paper is wider than that of the companion paper "Ramanujan's Completion
Machine" (library `CompletionMachine`): the lattice is rational and may be degenerate, there are
eight symbols and any analytic parameters, and the coefficient functional `𝓑` is arbitrary. So the
data, the morphisms and the functor are defined here again. The ambient tower of a family of
covectors is taken from `CompletionMachine`.

A lattice `Λ` is given together with its real vector space `V = Λ ⊗ ℝ`, as the `ℤ`-span of a basis
of `V`. A homomorphism `Λ → Λ'` is then the same as a linear map `V → V'` that maps `Λ` into `Λ'`
(`Datum.exists_unique_extension`).

`level_coset_fails` is about the parenthesis in Definition 1.1: the level makes `q^{L_i(ℓ)}` a power
of `q^{1/N}` for `ℓ ∈ Λ` (`Datum.exp_wall`), but not for `ℓ` in a coset `Λ + μ`.
-/
import CompletionMachine.Tower
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.CategoryTheory.GradedObject
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

namespace MockEnding

open CompletionMachine Module exteriorPower Complex

/-! ### Definition 1.1 -/

/-- The eight symbols `Λ`, `App`, `1/2`, `sgn`, `indef`, `tr`, `Rep`, `def` of the alphabet `Σ_dec`
in **Definition 1.1**. A decoration is a pair of a symbol and analytic parameters, that is an
element of `Face × A`, where `A` is the type of the parameters. -/
inductive Face
  | lam | app | half | sgn | indef | trce | rep | dft

/-- **Definition 1.1**: a decorated broken-lattice datum on the real vector space `V = Λ ⊗ ℝ`, with
`m` walls and with analytic parameters in the type `A`. `Q` is rational on `Λ`; it may be
degenerate, as the paper asks for no more. `V₋` can be any subspace. The coefficient functional `𝓑`
is a function on `V`, because the broken object needs its values on the cosets `Λ + μ`. The entry
`𝔟`, which records conventions on branches, contours and regularization, is left out: no statement
uses it. -/
structure Datum (A : Type*) (m : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The lattice `Λ ⊆ V`. -/
  lat : Submodule ℤ V
  isLattice : ∃ (n : ℕ) (b : Basis (Fin n) ℝ V), lat = Submodule.span ℤ (Set.range b)
  /-- The quadratic form `Q`, on `V`. -/
  quad : QuadraticForm ℝ V
  quad_rational : ∀ x ∈ lat, ∃ r : ℚ, quad x = r
  /-- The negative or broken sector `V₋`. -/
  neg : Submodule ℝ V
  /-- The covectors `L_i`. -/
  wall : Fin m → Dual ℝ V
  /-- The decorations `δ_i`. -/
  deco : Fin m → Face × A
  /-- The coefficient functional `𝓑`. -/
  coeff : V → ℂ
  /-- The level `N`. -/
  level : ℕ
  level_pos : 0 < level
  level_wall : ∀ i, ∀ x ∈ lat, ∃ n : ℤ, (level : ℝ) * wall i x = n

section Broken

variable {A V : Type*} {m : ℕ} [AddCommGroup V] [Module ℝ V] (D : Datum A m V)

/-- The bilinear form `B(x, y) = Q(x + y) - Q(x) - Q(y)` of **Definition 1.1**. -/
noncomputable def Datum.form : LinearMap.BilinForm ℝ V := QuadraticMap.polarBilin D.quad

theorem Datum.form_apply (x y : V) : D.form x y = D.quad (x + y) - D.quad x - D.quad y := rfl

/-- The term `𝓑(ℓ) q^{Q(ℓ)} e^{2πiB(ℓ,z)}` of the broken object, with `q = e^{2πiτ}`. The elliptic
variable `z ∈ V ⊗ ℂ` is given as the pair of its real and imaginary parts. -/
noncomputable def Datum.term (τ : ℂ) (z : V × V) (x : V) : ℂ :=
  D.coeff x * cexp (2 * Real.pi * I * τ * D.quad x) *
    cexp (2 * Real.pi * I * (D.form x z.1 + D.form x z.2 * I))

/-- **Definition 1.1**, equation (18): the broken object
`F_{𝔇,μ}(τ, z) = ∑_{ℓ ∈ Λ+μ} 𝓑(ℓ) q^{Q(ℓ)} e^{2πiB(ℓ,z)}`. It is meant where the series converges
absolutely; elsewhere the value is `0` by the convention of Mathlib. -/
noncomputable def Datum.broken (μ : V) (τ : ℂ) (z : V × V) : ℂ := ∑' x : D.lat, D.term τ z (x + μ)

/-- The broken object depends only on the coset of `μ` modulo `Λ`. -/
theorem Datum.broken_add (μ : V) {ν : V} (hν : ν ∈ D.lat) (τ : ℂ) (z : V × V) :
    D.broken (μ + ν) τ z = D.broken μ τ z := by
  rw [broken, broken, ← (Equiv.addRight (⟨ν, hν⟩ : D.lat)).tsum_eq fun x : D.lat =>
    D.term τ z (x + μ)]
  refine tsum_congr fun x => ?_
  rw [Equiv.coe_addRight, Submodule.coe_add, add_assoc, add_comm ν μ]

/-- **Definition 1.1**, the parenthesis on the level: for `ℓ ∈ Λ` the number `q^{L_i(ℓ)}` is an
integral power of `q^{1/N} = e^{2πiτ/N}`. -/
theorem Datum.exp_wall (i : Fin m) {x : V} (hx : x ∈ D.lat) :
    ∃ n : ℤ, ∀ τ : ℂ, cexp (2 * Real.pi * I * τ * D.wall i x) =
      cexp (2 * Real.pi * I * τ / D.level) ^ n := by
  obtain ⟨n, hn⟩ := D.level_wall i x hx
  refine ⟨n, fun τ => ?_⟩
  have h : (D.level : ℂ) ≠ 0 := Nat.cast_ne_zero.2 D.level_pos.ne'
  have h1 : (D.level : ℂ) * (D.wall i x : ℂ) = n := by exact_mod_cast congrArg ((↑) : ℝ → ℂ) hn
  rw [← Complex.exp_int_mul, ← h1]
  congr 1
  field_simp

/-- The covectors `L_i⁻ = L_i|_{V₋}`. The wall-realization map `ρ_𝔇`, its image `S_𝔇`, the effective
wall rank and the ambient tower `Sh_amb^j(𝔇) = im(⋀^j ρ_𝔇)` are those of this family
(`WallData.rho`, `WallData.S`, `WallData.deff` and `WallData.Sh` in `CompletionMachine`). The field
`K` is `ℝ`. -/
def Datum.wallData : WallData (Fin m) D.neg := ⟨fun i => D.wall i ∘ₗ D.neg.subtype⟩

/-- The lattice `ℤ` with `Q(x) = x²`, one wall `L(x) = x`, `V₋ = V` and level `1`. -/
noncomputable def lineDatum : Datum Unit 1 ℝ where
  lat := Submodule.span ℤ {1}
  isLattice := ⟨1, Basis.singleton (Fin 1) ℝ, by
    congr 1
    ext x
    simp⟩
  quad := QuadraticMap.sq
  quad_rational x hx := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨a * a, by simp⟩
  neg := ⊤
  wall _ := LinearMap.id
  deco _ := (.lam, ())
  coeff _ := 1
  level := 1
  level_pos := one_pos
  level_wall _ x hx := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨a, by simp⟩

/-- **Definition 1.1**, the parenthesis on the level, for the vectors that occur in the broken
object (18): there `ℓ` runs over a coset `Λ + μ`, and `L_i(ℓ)` need not lie in `N⁻¹ℤ`. In this
example `N = 1`, the vector `μ` is in the dual lattice, and `N L(ℓ)` is not an integer for any
`ℓ ∈ Λ + μ`. -/
theorem level_coset_fails : ∃ (D : Datum Unit 1 ℝ) (μ : ℝ),
    (∀ y ∈ D.lat, ∃ n : ℤ, D.form μ y = n) ∧
      ∀ x ∈ D.lat, ∀ n : ℤ, (D.level : ℝ) * D.wall 0 (x + μ) ≠ n := by
  refine ⟨lineDatum, 1 / 2, fun y hy => ?_, fun x hx n h => ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine ⟨a, ?_⟩
    rw [Datum.form_apply]
    simp only [lineDatum, QuadraticMap.sq_apply, zsmul_eq_mul, mul_one]
    ring
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    simp only [lineDatum, zsmul_eq_mul, mul_one, Nat.cast_one, one_mul, LinearMap.id_apply] at h
    have h1 : (2 * a + 1 : ℤ) = 2 * n := by
      have : (2 * a + 1 : ℝ) = 2 * n := by linarith
      exact_mod_cast this
    omega

end Broken

/-! ### The category of data and the ambient shadow functor -/

section Morphism

variable {A V W X : Type*} {l m n : ℕ} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup X] [Module ℝ X]

/-- A homomorphism from the lattice `Λ` to a real vector space `W` has exactly one extension to a
linear map `V → W`. So the `ℤ`-linear maps `Λ → Λ'` are the linear maps `V → V'` that map `Λ` into
`Λ'`. -/
theorem Datum.exists_unique_extension (D : Datum A m V) (t : D.lat →ₗ[ℤ] W) :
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
      | add y z hy hz h1 h2 => rw [map_add, h1, h2, ← map_add]; rfl
      | smul a y hy h1 => rw [map_zsmul, h1, ← map_zsmul]; rfl
    exact key x (h ▸ hx)
  · rw [Basis.constr_basis]
    exact hT ⟨b i, hb i⟩

/-- **Theorem 2.2**, the morphisms of `AdmWall`: a morphism `𝔇 → 𝔇'` is a homomorphism `Λ → Λ'`,
given by its linear extension `T : V → V'`, with `Q'(Tℓ) = Q(ℓ)`, that maps `V₋` into `V'₋` and for
which the pullback `T₋*` along `T₋ : V₋ → V'₋` maps `S_{𝔇'}` into `S_𝔇`. -/
@[ext]
structure Datum.Hom (D : Datum A m V) (D' : Datum A n W) where
  /-- The map `T : V → V'`. -/
  toLin : V →ₗ[ℝ] W
  map_lat : ∀ x ∈ D.lat, toLin x ∈ D'.lat
  quad_eq : ∀ x ∈ D.lat, D'.quad (toLin x) = D.quad x
  map_neg : ∀ x ∈ D.neg, toLin x ∈ D'.neg
  pullback : D'.wallData.S.map (toLin.restrict map_neg).dualMap ≤ D.wallData.S

variable {D : Datum A m V} {D' : Datum A n W} {D'' : Datum A l X}

/-- The pullback `T₋* : (V'₋)* → V₋*`. -/
def Datum.Hom.minusDual (T : D.Hom D') : Dual ℝ D'.neg →ₗ[ℝ] Dual ℝ D.neg :=
  (T.toLin.restrict T.map_neg).dualMap

lemma Datum.Hom.minusDual_mem (T : D.Hom D') {x : Dual ℝ D'.neg} (hx : x ∈ D'.wallData.S) :
    T.minusDual x ∈ D.wallData.S := T.pullback ⟨x, hx, rfl⟩

/-- The identity morphism. -/
def Datum.Hom.id (D : Datum A m V) : D.Hom D where
  toLin := LinearMap.id
  map_lat _ h := h
  quad_eq _ _ := rfl
  map_neg _ h := h
  pullback := by rintro _ ⟨x, hx, rfl⟩; exact hx

/-- The composition of morphisms. -/
def Datum.Hom.comp (T : D'.Hom D'') (R : D.Hom D') : D.Hom D'' where
  toLin := T.toLin ∘ₗ R.toLin
  map_lat x h := T.map_lat _ (R.map_lat x h)
  quad_eq x h := by rw [LinearMap.comp_apply, T.quad_eq _ (R.map_lat x h), R.quad_eq x h]
  map_neg x h := T.map_neg _ (R.map_neg x h)
  pullback := by rintro _ ⟨x, hx, rfl⟩; exact R.minusDual_mem (T.minusDual_mem hx)

lemma Datum.Hom.minusDual_id (D : Datum A m V) : (Datum.Hom.id D).minusDual = LinearMap.id := rfl

lemma Datum.Hom.minusDual_comp (T : D'.Hom D'') (R : D.Hom D') :
    (T.comp R).minusDual = R.minusDual ∘ₗ T.minusDual := rfl

/-- `⋀^j T₋*` maps `Sh_amb^j(𝔇')` into `Sh_amb^j(𝔇)`. -/
lemma Datum.Hom.map_Sh (T : D.Hom D') (j : ℕ) {x : ⋀[ℝ]^j (Dual ℝ D'.neg)}
    (hx : x ∈ D'.wallData.Sh j) : exteriorPower.map j T.minusDual x ∈ D.wallData.Sh j := by
  rw [WallData.Sh_eq] at hx ⊢
  obtain ⟨y, rfl⟩ := hx
  refine ⟨exteriorPower.map j (T.minusDual.restrict fun _ h => T.minusDual_mem h) y, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← exteriorPower.map_comp,
    ← exteriorPower.map_comp]
  rfl

/-- The map `Sh_amb^j(𝔇') → Sh_amb^j(𝔇)` that a morphism `T : 𝔇 → 𝔇'` induces: the restriction of
`⋀^j T₋*`. -/
noncomputable def Datum.Hom.sh (T : D.Hom D') (j : ℕ) : D'.wallData.Sh j →ₗ[ℝ] D.wallData.Sh j :=
  (exteriorPower.map j T.minusDual).restrict fun _ h => T.map_Sh j h

end Morphism

section Category

open CategoryTheory Opposite

universe u

/-- The objects of the category `AdmWall` of **Theorem 2.2**: a datum with a finite number `m` of
walls. The analytic parameters are in a fixed type `A`. -/
structure AdmWall (A : Type u) where
  /-- The number of walls. -/
  m : ℕ
  /-- The space `V = Λ ⊗ ℝ`. -/
  V : Type
  [grp : AddCommGroup V]
  [mod : Module ℝ V]
  /-- The datum. -/
  datum : Datum A m V

attribute [instance] AdmWall.grp AdmWall.mod

instance (A : Type u) : Category (AdmWall A) where
  Hom D D' := D.datum.Hom D'.datum
  id D := Datum.Hom.id D.datum
  comp R T := T.comp R

/-- The ambient shadow functor of **Theorem 2.2**, from `AdmWallᵒᵖ` to the graded real vector
spaces: `𝔇 ↦ Sh_amb^•(𝔇)`, and on a morphism `T` the exterior pullback along `T₋`. -/
noncomputable def shAmb (A : Type u) : (AdmWall A)ᵒᵖ ⥤ GradedObject ℕ (ModuleCat ℝ) where
  obj D j := ModuleCat.of ℝ (D.unop.datum.wallData.Sh j)
  map T j := ModuleCat.ofHom (Datum.Hom.sh T.unop j)
  map_id D := funext fun j => by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact LinearMap.congr_fun (exteriorPower.map_id (n := j) (M := Dual ℝ D.unop.datum.neg)) x.1
  map_comp T R := funext fun j => by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact LinearMap.congr_fun (exteriorPower.map_comp (n := j) (Datum.Hom.minusDual T.unop)
      (Datum.Hom.minusDual R.unop)) x.1

/-- **Theorem 2.2** (Theorem A, strict support functoriality), first sentence. The assignment
`Sh_amb^• : 𝔇 ↦ ⋀^• S_𝔇` is a contravariant functor on `AdmWall`: the functor `shAmb` has the values
`Sh_amb^j(𝔇)`, this space is `⋀^j S_𝔇` (the map `⋀^j S_𝔇 → ⋀^j V₋*` is injective with this image),
and a morphism `T : 𝔇 → 𝔇'` acts by the restriction of `⋀^j T₋*`. -/
theorem support_functoriality (A : Type u) :
    (∀ (D : AdmWall A) (j : ℕ),
      (shAmb A).obj (op D) j = ModuleCat.of ℝ (D.datum.wallData.Sh j)) ∧
    (∀ (D : AdmWall A) (j : ℕ),
      Function.Injective (exteriorPower.map j D.datum.wallData.S.subtype) ∧
        LinearMap.range (exteriorPower.map j D.datum.wallData.S.subtype) = D.datum.wallData.Sh j) ∧
    ∀ {D D' : AdmWall A} (T : D.datum.Hom D'.datum) (j : ℕ) (x : D'.datum.wallData.Sh j),
      (((shAmb A).map (Quiver.Hom.op (X := D) (Y := D') T) j).hom x : D.datum.wallData.Sh j).1 =
        exteriorPower.map j T.minusDual x.1 :=
  ⟨fun _ _ => rfl,
    fun D j => ⟨exteriorPower.map_injective_field D.datum.wallData.S.subtype_injective,
      (D.datum.wallData.Sh_eq j).symm⟩,
    fun _ _ _ => rfl⟩

end Category

end MockEnding
