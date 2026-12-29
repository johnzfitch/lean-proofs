# The Triple Coincidence at c = 26: Bosonic Critical Dimension, Traceless Albert Algebra, and Exceptional Magic Supergravity: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`triple-coincidence`](https://github.com/johnzfitch/triple-coincidence). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Definitions: the Albert algebra, its trace form, its cubic norm and `F₄`

The Albert algebra `J = J₃(𝕆)`, the trace `tr`, the trace form `⟨x, y⟩ = tr(x ∘ y)` (the inner product of `J`), the cubic norm `N` (`nrm`), the adjoint `x#` (`sharp`), `J₀ = ker tr` (`V`), the group `F₄ = Aut(J)` (`F4`), its action on `J₀` (`F4.onV`), the derivations `𝔣₄ = Der(J)` (`DerJ`) and the action of `F₄` on them (`rhoD`) are those of the library `AlbertPairChannels`. The product of `J` is written `*`. The Jordan triple product of Section 2.5 is `triple`.

```lean
-- Peirce.lean
def triple (x y z : A) : A := x * y * z + x * (y * z) - y * (x * z)
```

```lean
-- CubicInvariant.lean
noncomputable def dForm : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => (innerₗ V ((2 : ℝ) • vm x y)))
    (fun x y z => by rw [map_add, LinearMap.add_apply, smul_add, map_add])
    (fun r x y => by rw [map_smul vm, LinearMap.smul_apply, smul_comm, map_smul (innerₗ V)])
    (fun x y z => by rw [map_add, smul_add, map_add])
    (fun r x y => by rw [map_smul (vm x), smul_comm, map_smul (innerₗ V)])

theorem d_self (x : V) : dForm x x x = 6 * nrm (x : J)

theorem d_eq_inner (x y z : V) : dForm x y z = 2 * inner ℝ ((x : J) * y) (z : J)
```

## Proposition 1.1 (What is identified)

(i) The traceless Albert algebra and the tangent space of `E₆₍₋₂₆₎/F₄` at the identity coset are isomorphic as `F₄`-modules, both being the `26`. The ambient `J₃(𝕆)` is `26 ⊕ 1`. (ii) A Euclidean target of dimension 26 can be given the structure of the `26`, and the possible `F₄`-subgroups of `O(26)` form a homogeneous space of dimension 273. A Minkowski target cannot. — Part (i) is Theorem 5.1 with equation (1); `Str` stands for `E₆₍₋₂₆₎`. Part (ii) is Proposition 5.2.

```lean
-- StructureGroup.lean
theorem tangent_iso :
    (∃ e : (redStr ⧸ derStr) ≃ₗ[ℝ] V, (∀ A : redStr, (e (derStr.mkQ A) : J) = A.1 1) ∧
      ∀ g x, e (rhoTan g x) = F4.onV g (e x)) ∧
    repV.IsIrreducible ∧ rhoTan.IsIrreducible ∧
    finrank ℝ redStr = 78 ∧ finrank ℝ DerJ = 52 ∧ finrank ℝ (redStr ⧸ derStr) = 26 ∧
    finrank ℝ V = 26
```

```lean
-- FixedLine.lean
theorem invariant_iff {W : Submodule ℝ J} :
    Invariant W ↔ W = ⊥ ∨ W = Submodule.span ℝ {(1 : J)} ∨ W = V ∨ W = ⊤
```

## Theorem 2.1 (Chevalley–Schafer) and the text after it

`Aut(J₃(𝕆)) ≅ F₄`. — Mathlib has no compact group of type `F₄`. `chevalley_schafer` says that `Aut(J)` is compact and connected, that its Lie algebra is `Der(J)`, of dimension 52, and that `ℂ ⊗ Der(J)` is a simple Lie algebra with the Cartan matrix `F₄` (`IsTypeF4` of the library `F4Rigidity`). After the theorem: `F₄` is the stabilizer of the identity in the group of linear transformations preserving the cubic norm `N`; `F₄` acts faithfully and irreducibly on `J₀`.

```lean
-- Homomorphisms.lean
theorem chevalley_schafer : CompactSpace F4 ∧ ConnectedSpace F4 ∧
    (∀ Y : Module.End ℝ J, Y ∈ DerJ ↔ ∀ t : ℝ, ∃ g : F4, F4.toCLM g = exp (t • toC Y)) ∧
    finrank ℝ DerJ = 52 ∧ IsTypeF4 ℂ (ℂ ⊗[ℝ] DerJ)

theorem isTypeF4_DerJ : IsTypeF4 ℂ (ℂ ⊗[ℝ] DerJ)
```

```lean
-- Exponential.lean
noncomputable instance topF4 : TopologicalSpace F4 := .induced F4.toCLM inferInstance
```

```lean
-- StructureGroup.lean
def Str : Subgroup (J ≃ₗ[ℝ] J) where
  carrier := {g | ∀ x, nrm (g x) = nrm x}
  mul_mem' {f g} hf hg x := (hf (g x)).trans (hg x)
  one_mem' _ := rfl
  inv_mem' {g} hg x := by
    change nrm (g.symm x) = nrm x
    rw [← hg, LinearEquiv.apply_symm_apply]

theorem stab_one {g : J ≃ₗ[ℝ] J} : g ∈ Str ∧ g 1 = 1 ↔ g ∈ F4
```

```lean
-- TangentRep.lean
noncomputable def toO : F4 →* (V ≃ₗᵢ[ℝ] V) where
  toFun := F4.onV
  map_one' := rfl
  map_mul' _ _ := rfl

theorem toO_injective : Function.Injective toO
```

## Theorem 2.1 (Chevalley–Schafer), the lattice fact behind the uniqueness

The compact connected group of type `F₄` is unique because the weight lattice of `F₄` is the root lattice, so that the simply connected group has trivial centre. Lean proves only that every dominant weight is an integer combination of the simple roots. The uniqueness of the group is not proved.

```lean
-- WeylNumerator.lean
theorem highestWt_mem_rootLattice (l : Fin 4 → ℕ) : ∃ c : Fin 4 → ℤ,
    highestWt l = c 0 • simple 0 + c 1 • simple 1 + c 2 • simple 2 + c 3 • simple 3
```

## Proposition 2.2 (The `26` as `F₄`-module)

`J₃(𝕆)₀` is the unique irreducible 26-dimensional representation of `F₄`. — A representation is a continuous homomorphism to the operators of a finite-dimensional space. Every nontrivial one of dimension at most 26 is isomorphic to `J₀ ⊗ ℂ` over `ℂ`, and to `J₀` over `ℝ`. `weylDim_ge` is the statement that Weyl's dimension formula, taken as a definition, has its smallest value at a nonzero weight, 26, only at `(0,0,0,1)`.

```lean
-- FixedLine.lean
noncomputable def repV : Representation ℝ F4 V where
  toFun g := (F4.onV g).toLinearEquiv.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

theorem repV_irreducible : repV.IsIrreducible
```

```lean
-- Homomorphisms.lean
theorem complex_rep_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (π : F4 →* (E →L[ℂ] E)) (hπ : Continuous π) (h1 : π ≠ 1)
    (hE : finrank ℂ E ≤ 26) : finrank ℂ E = 26 ∧ ∃ f : (ℂ ⊗[ℝ] V) ≃ₗ[ℂ] E, ∀ g x,
      f ((repV g).baseChange ℂ x) = π g (f x)

theorem real_rep_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (π : F4 →* (E →L[ℝ] E)) (hπ : Continuous π) (h1 : π ≠ 1)
    (hE : finrank ℝ E ≤ 26) : finrank ℝ E = 26 ∧ ∃ f : V ≃ₗ[ℝ] E, ∀ g x,
      f (F4.onV g x) = π g (f x)
```

```lean
-- Frame.lean
theorem finrank_V : finrank ℝ V = 26
```

```lean
-- Numbers.lean
def weylDim (l : Fin 4 → ℕ) : ℚ := num l / num 0

theorem weylDim_ge {l : Fin 4 → ℕ} (hl : l ≠ 0) :
    26 ≤ weylDim l ∧ (weylDim l = 26 ↔ l = ![0, 0, 0, 1])
```

## Section 2.4, the reduced structure group

The symmetric space `Str(J₃(𝕆)) / Aut(J₃(𝕆))` is the space of the positive elements with cubic norm 1. The full structure group, which preserves `N` up to a factor, has dimension 79. — `Om` is the cone of the positive definite elements in `AlbertPairChannels`. `fullStr` is the Lie algebra of the full structure group.

```lean
-- SymmetricSpace.lean
theorem one_orbit (x : J) : (∃ g ∈ Str, g 1 = x) ↔ x ∈ Om ∧ nrm x = 1

noncomputable def cosetEquiv : Str ⧸ F4.subgroupOf Str ≃ {x : J // x ∈ Om ∧ nrm x = 1} :=
  Equiv.ofBijective
    (Quotient.lift (fun g : Str => ⟨g.1 1, (one_orbit _).1 ⟨g.1, g.2, rfl⟩⟩) fun a b h =>
      Subtype.ext (by
        have h0 : a⁻¹ * b ∈ F4.subgroupOf Str := QuotientGroup.leftRel_apply.1 h
        have h2 : a.1⁻¹ (b.1 1) = 1 := (stab_one.2 h0).2
        calc a.1 1 = a.1 (a.1⁻¹ (b.1 1)) := by rw [h2]
          _ = b.1 1 := a.1.apply_symm_apply _))
    ⟨by
      rintro ⟨a⟩ ⟨b⟩ h
      have h1 : a.1 1 = b.1 1 := congrArg Subtype.val h
      refine Quotient.sound (QuotientGroup.leftRel_apply.2 ?_)
      refine stab_one.1 ⟨(a⁻¹ * b).2, ?_⟩
      change a.1.symm (b.1 1) = 1
      rw [← h1, LinearEquiv.symm_apply_apply], fun x => by
      obtain ⟨g, hg, hx⟩ := (one_orbit x.1).2 x.2
      exact ⟨QuotientGroup.mk ⟨g, hg⟩, Subtype.ext hx⟩⟩

lemma cosetEquiv_mk (g : Str) : (cosetEquiv (QuotientGroup.mk g) : J) = g.1 1

noncomputable def fullStr : Submodule ℝ (Module.End ℝ J) where
  carrier := {A | ∃ c : ℝ, ∀ x, ⟪sharp x, A x⟫ = c * nrm x}
  zero_mem' := ⟨0, fun x => by rw [LinearMap.zero_apply, inner_zero_right, zero_mul]⟩
  add_mem' := by
    rintro A B ⟨c, hc⟩ ⟨c', hc'⟩
    exact ⟨c + c', fun x => by rw [LinearMap.add_apply, inner_add_right, hc, hc', add_mul]⟩
  smul_mem' := by
    rintro r A ⟨c, hc⟩
    exact ⟨r * c, fun x => by rw [LinearMap.smul_apply, inner_smul_right, hc, mul_assoc]⟩

theorem finrank_fullStr : finrank ℝ fullStr = 79
```

## Theorem 5.1 (Albert / supergravity identification)

The traceless Albert algebra and the tangent space at the identity of `E₆₍₋₂₆₎/F₄` are isomorphic as `F₄`-modules, both being realizations of the unique irreducible `26` of `F₄`. — In Lean `Str` is the group of the linear maps that preserve `N`, as in Section 2.4, `redStr` is its Lie algebra, and the tangent space is the quotient of `redStr` by `Der(J)`.

```lean
-- StructureGroup.lean
def Str : Subgroup (J ≃ₗ[ℝ] J) where
  carrier := {g | ∀ x, nrm (g x) = nrm x}
  mul_mem' {f g} hf hg x := (hf (g x)).trans (hg x)
  one_mem' _ := rfl
  inv_mem' {g} hg x := by
    change nrm (g.symm x) = nrm x
    rw [← hg, LinearEquiv.apply_symm_apply]

theorem norm_algebra {A : Module.End ℝ J} : (∀ x, ⟪sharp x, A x⟫ = 0) ↔ A ∈ redStr

theorem exp_mem_Str_iff {A : Module.End ℝ J} :
    (∀ (t : ℝ) x, nrm (exp (t • toC A) x) = nrm x) ↔ A ∈ redStr

noncomputable def derStr : Submodule ℝ redStr := DerJ.toSubmodule.comap redStr.toSubmodule.subtype

noncomputable def rhoStr : Representation ℝ F4 redStr where
  toFun g :=
    { toFun := fun A => ⟨g.1.toLinearMap ∘ₗ A.1 ∘ₗ (g⁻¹).1.toLinearMap, norm_algebra.1 fun x => by
        change ⟪sharp x, g (A.1 (g⁻¹ x))⟫ = 0
        rw [F4.inner_map_right, ← F4.sharp_map]
        exact redStr_sharp A.2 _⟩
      map_add' := fun D E => Subtype.ext (LinearMap.ext fun x => F4.map_add g _ _)
      map_smul' := fun r D => Subtype.ext (LinearMap.ext fun x => F4.map_smul g _ r) }
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def rhoTan : Representation ℝ F4 (redStr ⧸ derStr) where
  toFun g := derStr.mapQ derStr (rhoStr g) (derStr_le g)
  map_one' := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨A, rfl⟩ := derStr.mkQ_surjective x
    rfl
  map_mul' g h := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨A, rfl⟩ := derStr.mkQ_surjective x
    rfl

noncomputable def velocity : redStr →ₗ[ℝ] V where
  toFun A := ⟨A.1 1, by
    obtain ⟨_, u, D, hD, rfl⟩ := A
    change (L (u : J) + D) 1 ∈ V
    rw [L_add_der_one _ hD]; exact u.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tangent_iso :
    (∃ e : (redStr ⧸ derStr) ≃ₗ[ℝ] V, (∀ A : redStr, (e (derStr.mkQ A) : J) = A.1 1) ∧
      ∀ g x, e (rhoTan g x) = F4.onV g (e x)) ∧
    repV.IsIrreducible ∧ rhoTan.IsIrreducible ∧
    finrank ℝ redStr = 78 ∧ finrank ℝ DerJ = 52 ∧ finrank ℝ (redStr ⧸ derStr) = 26 ∧
    finrank ℝ V = 26
```

## Proposition 5.2 (`F₄`-structures on the bosonic target)

(i) Let `E` be a Euclidean space of dimension 26. There is a nontrivial continuous homomorphism `F₄ → O(E)`. Any two have conjugate images, and each makes `E` isometric, up to scale, to `J₀` as an `F₄`-module. The set of these images is `O(26)/(F₄ × {±1})`, of dimension `325 − 52 = 273`, with the tangent representation `273`. (ii) Every continuous homomorphism from a connected real form of `F₄` to `O(25,1)` is trivial. — (ii) is proved for Lie algebras: `L` is a real Lie algebra whose complexification is of type `F₄`, and every homomorphism from `L` to `𝔰𝔬(25,1)` is zero. For the compact group `no_minkowski_group` is the statement for the group.

```lean
-- Homomorphisms.lean
theorem exists_hom (hE : finrank ℝ E = 26) : ∃ π : F4 →* (E ≃ₗᵢ[ℝ] E),
    (∀ x, Continuous fun g => π g x) ∧ Function.Injective π

theorem exists_isometry (hE : finrank ℝ E = 26) (π : F4 →* (E ≃ₗᵢ[ℝ] E))
    (hπ : ∀ x, Continuous fun g => π g x) (h1 : π ≠ 1) :
    ∃ f : V ≃ₗᵢ[ℝ] E, ∀ g x, f (F4.onV g x) = π g (f x)

theorem homs_conjugate (hE : finrank ℝ E = 26) (π π' : F4 →* (E ≃ₗᵢ[ℝ] E))
    (hπ : ∀ x, Continuous fun g => π g x) (hπ' : ∀ x, Continuous fun g => π' g x) (h1 : π ≠ 1)
    (h1' : π' ≠ 1) : ∃ u : E ≃ₗᵢ[ℝ] E, ∀ g, π' g = u * π g * u⁻¹

theorem image_iff (H : Subgroup (V ≃ₗᵢ[ℝ] V)) :
    (∃ π : F4 →* (V ≃ₗᵢ[ℝ] V), (∀ x, Continuous fun g => π g x) ∧ π ≠ 1 ∧ π.range = H) ↔
      ∃ h, H = toO.range.map (MulAut.conj h).toMonoidHom
```

```lean
-- TangentRep.lean
theorem isometry_of_equiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (π : F4 → E ≃ₗᵢ[ℝ] E) (e : V ≃ₗ[ℝ] E) (he : ∀ g x, e (F4.onV g x) = π g (e x)) :
    ∃ f : V ≃ₗᵢ[ℝ] E, ∃ c > (0 : ℝ), (∀ x, e x = c • f x) ∧
      ∀ g x, f (F4.onV g x) = π g (f x)

theorem conjugates_eq_iff (h k : V ≃ₗᵢ[ℝ] V) :
    toO.range.map (MulAut.conj h).toMonoidHom = toO.range.map (MulAut.conj k).toMonoidHom ↔
      ∃ g : F4, (∀ x, k x = h (F4.onV g x)) ∨ ∀ x, k x = -h (F4.onV g x)

noncomputable def soV : Submodule ℝ (Module.End ℝ V) where
  carrier := {T | ∀ x y, ⟪T x, y⟫ = -⟪x, T y⟫}
  zero_mem' x y := by simp
  add_mem' {S T} hS hT x y := by
    rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, hS, hT]; ring
  smul_mem' r T hT x y := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, hT]
    ring

noncomputable def derSo : DerJ →ₗ[ℝ] soV where
  toFun D := ⟨derV D, fun x y => DerJ.inner_left D.2 (x : J) y⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def rhoSo : Representation ℝ F4 soV where
  toFun g :=
    { toFun := fun T => ⟨(F4.onV g).toLinearEquiv.toLinearMap ∘ₗ T.1 ∘ₗ
          (F4.onV g⁻¹).toLinearEquiv.toLinearMap, fun x y => by
        change ⟪F4.onV g (T.1 (F4.onV g⁻¹ x)), y⟫ = -⟪x, F4.onV g (T.1 (F4.onV g⁻¹ y))⟫
        have h : ∀ x y, ⟪F4.onV g x, y⟫ = ⟪x, F4.onV g⁻¹ y⟫ := fun x y =>
          F4.inner_map_left g (x : J) y
        rw [h, T.2, real_inner_comm, ← h, real_inner_comm]⟩
      map_add' := fun S T => Subtype.ext (LinearMap.ext fun x => map_add (F4.onV g) _ _)
      map_smul' := fun r T => Subtype.ext (LinearMap.ext fun x => map_smul (F4.onV g) r _) }
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def rhoSoQ : Representation ℝ F4 (soV ⧸ LinearMap.range derSo) where
  toFun g := (LinearMap.range derSo).mapQ _ (rhoSo g) (range_le g)
  map_one' := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨A, rfl⟩ := (LinearMap.range derSo).mkQ_surjective x
    rfl
  map_mul' g h := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨A, rfl⟩ := (LinearMap.range derSo).mkQ_surjective x
    rfl

theorem tangent_273 :
    (∃ e : (R 3).toSubmodule ≃ₗ[ℝ] (soV ⧸ LinearMap.range derSo),
      ∀ g θ, e (rhoR 3 g θ) = rhoSoQ g (e θ)) ∧ (rhoR 3).IsIrreducible ∧
    finrank ℝ soV = 325 ∧ finrank ℝ (LinearMap.range derSo) = 52 ∧
    finrank ℝ (soV ⧸ LinearMap.range derSo) = 273
```

```lean
-- CubicInvariant.lean
theorem normalizer_iff {h : V ≃ₗᵢ[ℝ] V} :
    (∀ g : F4, ∃ g' : F4, ∀ x, h (F4.onV g x) = F4.onV g' (h x)) ↔
      ∃ g : F4, (∀ x, h x = F4.onV g x) ∨ ∀ x, h x = -F4.onV g x

theorem bilinear_eq {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (h : ∀ (g : F4) x y, B (F4.onV g x) (F4.onV g y) = B x y) :
    ∃ c : ℝ, ∀ x y, B x y = c * inner ℝ x y

theorem invariant_form_definite {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (h : ∀ (g : F4) x y, B (F4.onV g x) (F4.onV g y) = B x y) :
    (∀ x ≠ 0, 0 < B x x) ∨ (∀ x ≠ 0, B x x < 0) ∨ B = 0
```

```lean
-- RealForms.lean
noncomputable def minkowski : LinearMap.BilinForm ℝ ((Fin 25 → ℝ) × ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => ∑ i, x.1 i * y.1 i - x.2 * y.2)
    (fun x x' y => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring)
    (fun r x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum]; ring)
    (fun x y y' => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring)
    (fun r x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_left_comm _ r,
        ← Finset.mul_sum]; ring)

-- assumes [FiniteDimensional ℝ L]
theorem no_minkowski (hL : IsTypeF4 ℂ (ℂ ⊗[ℝ] L))
    (σ : L →ₗ⁅ℝ⁆ Module.End ℝ ((Fin 25 → ℝ) × ℝ))
    (hσ : ∀ D x y, minkowski (σ D x) y = -minkowski x (σ D y)) : σ = 0

-- assumes [FiniteDimensional ℝ L]; [FiniteDimensional ℝ E]
theorem eq_zero_of_lorentz (hL : IsTypeF4 ℂ (ℂ ⊗[ℝ] L)) (hE : finrank ℝ E ≤ 26)
    (B : LinearMap.BilinForm ℝ E) (hs : ∀ x y, B x y = B y x) {t : E} (ht : B t t < 0)
    (hB : ∀ s, B s s < 0 → ∀ y, B s y = 0 → y ≠ 0 → 0 < B y y)
    (σ : L →ₗ⁅ℝ⁆ Module.End ℝ E) (hσ : ∀ D x y, B (σ D x) y = -B x (σ D y)) : σ = 0

theorem no_minkowski_group (π : F4 →* (((Fin 25 → ℝ) × ℝ) →L[ℝ] ((Fin 25 → ℝ) × ℝ)))
    (hπ : Continuous π) (h : ∀ g x y, minkowski (π g x) (π g y) = minkowski x y) : π = 1
```

## Proposition 5.2 (ii), for groups

The paper states that every continuous homomorphism from a connected real form of `F₄`, compact or not, to `O(25,1)` is trivial. Lean proves it for every connected topological group `H` with a covering homomorphism onto a closed group `G` of invertible operators whose Lie algebra is a real form of `𝔣₄`; `G` itself, if connected, is the case `no_minkowski_closed_group`. Not proved: that every connected real form is such an `H` (it covers its image under the adjoint representation).

```lean
-- ClosedLinearGroups.lean
-- assumes [CompleteSpace A]
noncomputable def expUnit (X : A) : Aˣ where
  val := exp X
  inv := exp (-X)
  val_inv := exp_mul_exp_neg X
  inv_val := by simpa using exp_mul_exp_neg (-X)

-- assumes [CompleteSpace A]; [FiniteDimensional ℝ A]
def lieAlg (hA : ‖(1 : A)‖ ≤ 1) (G : Subgroup Aˣ) (hG : IsClosed (G : Set Aˣ)) :
    LieSubalgebra ℝ A :=
  let P : Submodule ℝ A :=
    { carrier := {X | ∀ t : ℝ, expUnit (t • X) ∈ G}
      zero_mem' := fun t => by rw [smul_zero, expUnit_zero]; exact G.one_mem
      smul_mem' := fun r X hX t => by rw [smul_smul]; exact hX _
      add_mem' := fun {X Y} hX hY t => by
        refine expUnit_mem_of_hasDerivAt hA hG
          (c := fun s => expUnit (s • t • X) * expUnit (s • t • Y))
          (fun s => ?_) (by simp [expUnit_zero]) ?_
        · rw [smul_smul, smul_smul]; exact G.mul_mem (hX _) (hY _)
        · refine ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) (t • X) 0).mul
            (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (t • Y) 0)).congr_deriv ?_
          simp only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul, smul_add] }
  { P with
    lie_mem' := fun {X Y} hX hY => by
      have h1 : ∀ t : ℝ, exp (t • X) * Y * exp (t • -X) ∈ P := fun t s => by
        have h2 : s • (exp (t • X) * Y * exp (t • -X)) =
            (expUnit (t • X) : A) * (s • Y) * ↑(expUnit (t • X))⁻¹ := by
          rw [mul_smul_comm, smul_mul_assoc, smul_neg]; rfl
        rw [h2, expUnit_conj]
        exact G.mul_mem (G.mul_mem (hX t) (hY s)) (G.inv_mem (hX t))
      have h3 := hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_conj X Y)
      refine P.closed_of_finiteDimensional.mem_of_tendsto h3 (Eventually.of_forall fun t => ?_)
      exact P.smul_mem _ (P.sub_mem (h1 _) (h1 _)) }

-- assumes [CompleteSpace A]; [FiniteDimensional ℝ A]
theorem eventually_exists_exp (hA : ‖(1 : A)‖ ≤ 1) (hG : IsClosed (G : Set Aˣ)) {U : Set A}
    (hU : U ∈ 𝓝 (0 : A)) :
    ∀ᶠ g : Aˣ in 𝓝 1, g ∈ G → ∃ X ∈ lieAlg hA G hG, X ∈ U ∧ expUnit X = g

-- assumes [CompleteSpace A]; [FiniteDimensional ℝ A]
theorem closure_exp_eq (hA : ‖(1 : A)‖ ≤ 1) (hG : IsClosed (G : Set Aˣ))
    (hc : IsConnected (G : Set Aˣ)) :
    Subgroup.closure {g : Aˣ | ∃ X : lieAlg hA G hG, (g : A) = exp (X : A)} = G
```

```lean
-- RealFormGroups.lean
-- assumes [CompleteSpace A]; [FiniteDimensional ℝ A]; [CompleteSpace C]
theorem exists_differential_linear (hA : ‖(1 : A)‖ ≤ 1) (hC : ‖(1 : C)‖ ≤ 1)
    {𝔤 : LieSubalgebra ℝ A} {G : Subgroup Aˣ}
    (h𝔤 : ∀ X : A, X ∈ 𝔤 ↔ ∀ t : ℝ, ∃ g ∈ G, (g : A) = exp (t • X))
    (π : G →* C) (hπ : Continuous π) :
    ∃ δ : 𝔤 →ₗ⁅ℝ⁆ C, ∀ (X : 𝔤) (g : G), ((g : Aˣ) : A) = exp (X : A) → π g = exp (δ X)

-- assumes [FiniteDimensional ℝ L]
lemma differential_eq_zero (hL : IsTypeF4 ℂ (ℂ ⊗[ℝ] L))
    (δ : L →ₗ⁅ℝ⁆ (((Fin 25 → ℝ) × ℝ) →L[ℝ] ((Fin 25 → ℝ) × ℝ)))
    (h : ∀ D x y, minkowski (exp (δ D) x) (exp (δ D) y) = minkowski x y) : δ = 0

-- assumes [FiniteDimensional ℝ L]
theorem no_minkowski_linear_group {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V] (ι : L →ₗ⁅ℝ⁆ (V →L[ℝ] V))
    (G : Subgroup (V →L[ℝ] V)ˣ)
    (hι : ∀ X : V →L[ℝ] V, X ∈ ι.range ↔ ∀ t : ℝ, ∃ g ∈ G, (g : V →L[ℝ] V) = exp (t • X))
    (hG : Subgroup.closure {g : (V →L[ℝ] V)ˣ | ∃ D : L, (g : V →L[ℝ] V) = exp (ι D)} = G)
    (hL : IsTypeF4 ℂ (ℂ ⊗[ℝ] L))
    (π : G →* (((Fin 25 → ℝ) × ℝ) →L[ℝ] ((Fin 25 → ℝ) × ℝ))) (hπ : Continuous π)
    (h : ∀ g x y, minkowski (π g x) (π g y) = minkowski x y) : π = 1

theorem exists_linear_group_F4 : ∃ (ι : DerJ →ₗ⁅ℝ⁆ (J →L[ℝ] J)) (G : Subgroup (J →L[ℝ] J)ˣ),
    (∀ X : J →L[ℝ] J, X ∈ ι.range ↔ ∀ t : ℝ, ∃ g ∈ G, (g : J →L[ℝ] J) = exp (t • X)) ∧
      Subgroup.closure {g : (J →L[ℝ] J)ˣ | ∃ D : DerJ, (g : J →L[ℝ] J) = exp (ι D)} = G
```

```lean
-- CoveringGroups.lean
-- assumes [CompleteSpace A]; [FiniteDimensional ℝ A]; [CompleteSpace C]; [IsTopologicalGroup H]
theorem exists_differential_covering (hA : ‖(1 : A)‖ ≤ 1) (hG : IsClosed (G : Set Aˣ))
    [ConnectedSpace H] {p : H →* G} (hp : IsCoveringMap p) (π : H →* C) (hπ : Continuous π) :
    ∃ (E : lieAlg hA G hG → H) (δ : lieAlg hA G hG →ₗ⁅ℝ⁆ C),
      (∀ X, ((p (E X) : Aˣ) : A) = exp (X : A)) ∧ Subgroup.closure (Set.range E) = ⊤ ∧
        ∀ X, π (E X) = exp (δ X)

-- assumes [IsTopologicalGroup H]
theorem no_minkowski_covering {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V] {G : Subgroup (V →L[ℝ] V)ˣ}
    (hG : IsClosed (G : Set (V →L[ℝ] V)ˣ))
    (hL : IsTypeF4 ℂ (ℂ ⊗[ℝ] lieAlg ContinuousLinearMap.norm_id_le G hG))
    [ConnectedSpace H] {p : H →* G} (hp : IsCoveringMap p)
    (π : H →* (((Fin 25 → ℝ) × ℝ) →L[ℝ] ((Fin 25 → ℝ) × ℝ))) (hπ : Continuous π)
    (h : ∀ g x y, minkowski (π g x) (π g y) = minkowski x y) : π = 1

theorem no_minkowski_closed_group {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V] {G : Subgroup (V →L[ℝ] V)ˣ}
    (hG : IsClosed (G : Set (V →L[ℝ] V)ˣ)) (hc : IsConnected (G : Set (V →L[ℝ] V)ˣ))
    (hL : IsTypeF4 ℂ (ℂ ⊗[ℝ] lieAlg ContinuousLinearMap.norm_id_le G hG))
    (π : G →* (((Fin 25 → ℝ) × ℝ) →L[ℝ] ((Fin 25 → ℝ) × ℝ))) (hπ : Continuous π)
    (h : ∀ g x y, minkowski (π g x) (π g y) = minkowski x y) : π = 1
```

## Remark 5.2

The subgroup of `O(26)` that fixes the cubic norm is `F₄`. The rest is commentary.

```lean
-- CubicInvariant.lean
theorem fixes_norm_iff {h : V ≃ₗᵢ[ℝ] V} :
    (∀ x : V, nrm (h x : J) = nrm (x : J)) ↔ ∃ g : F4, F4.onV g = h
```

## Sections 6.1 to 6.5, the Peirce decomposition

For an idempotent `p`, `J = V₁(p) ⊕ V_{1/2}(p) ⊕ V₀(p)`, the eigenspaces of `L_p`. For a primitive idempotent of the Albert algebra the dimensions are 1, 16, 10. For a frame, `J = ⨁ ℝ e_i ⊕ ⨁ J_{ij}` with the multiplication rules (Section 6.3). The primitive idempotents are one orbit of `F₄`, and `26 = 16 + 9 + 1` (Section 6.5). The pieces of a frame in `V_{1/2}(p)` and `V₀(p)` (Section 6.4), and `V_{1/2}(p)` as the set of the derivatives `D p` with `D ∈ 𝔣₄`, the tangent space of the orbit (Section 6.5).

```lean
-- Peirce.lean
-- assumes [SMulCommClass k A A]
def peirceSpace (p : A) (a : k) : Submodule k A where
  carrier := {x | p * x = a • x}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [mul_add, hx, hy, smul_add]
  zero_mem' := by simp
  smul_mem' r x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [mul_smul_comm, hx, smul_comm]

-- assumes [SMulCommClass k A A]; [IsCommJordan A]
theorem peirce_decomposition (h2 : (2 : k) ≠ 0) {p : A} (hp : p * p = p) (x : A) :
    (2 : k) • (p * (p * x)) - p * x ∈ peirceSpace k p 1 ∧
      (4 : k) • (p * x - p * (p * x)) ∈ peirceSpace k p (2⁻¹) ∧
      x - (3 : k) • (p * x) + (2 : k) • (p * (p * x)) ∈ peirceSpace k p 0 ∧
      x = ((2 : k) • (p * (p * x)) - p * x) + (4 : k) • (p * x - p * (p * x)) +
        (x - (3 : k) • (p * x) + (2 : k) • (p * (p * x)))

-- assumes [SMulCommClass k A A]
theorem peirce_unique (h2 : (2 : k) ≠ 0) {p a b c : A} (ha : a ∈ peirceSpace k p 1)
    (hb : b ∈ peirceSpace k p (2⁻¹)) (hc : c ∈ peirceSpace k p 0) (h : a + b + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0

-- assumes [IsScalarTower k A A]; [SMulCommClass k A A]; [IsCommJordan A]
theorem half_mul_half_mem (h2 : (2 : k) ≠ 0) {p u v : A} (hp : p * p = p)
    (hu : u ∈ peirceSpace k p (2⁻¹)) (hv : v ∈ peirceSpace k p (2⁻¹)) :
    p * (u * v) ∈ peirceSpace k p 1 ∧ u * v - p * (u * v) ∈ peirceSpace k p 0
```

```lean
-- Frame.lean
theorem isPrimitive_iff_sum {p : J} : IsPrimitive p ↔ p * p = p ∧ p ≠ 0 ∧
    ∀ u v : J, u * u = u → v * v = v → u + v = p → u = 0 ∨ v = 0

theorem primitive_transitive {p q : J} (hp : IsPrimitive p) (hq : IsPrimitive q) :
    ∃ g : F4, g p = q

theorem peirce_dims {p : J} (hp : IsPrimitive p) :
    peirceSpace ℝ p 1 = Submodule.span ℝ {p} ∧ finrank ℝ (peirceSpace ℝ p 1) = 1 ∧
      finrank ℝ (peirceSpace ℝ p (2⁻¹)) = 16 ∧ finrank ℝ (peirceSpace ℝ p 0) = 10

theorem finrank_V : finrank ℝ V = 26

theorem traceless_split {p : J} (hp : IsPrimitive p) :
    peirceSpace ℝ p (2⁻¹) ≤ V ∧ finrank ℝ (peirceSpace ℝ p 0 ⊓ V : Submodule ℝ J) = 9 ∧
      (1 - (3 : ℝ) • p ∈ V ∧ 1 - (3 : ℝ) • p ≠ 0) ∧
      ∀ x ∈ V, ∃! q : J × J × ℝ, q.1 ∈ peirceSpace ℝ p (2⁻¹) ∧
        q.2.1 ∈ peirceSpace ℝ p 0 ⊓ V ∧ x = q.1 + q.2.1 + q.2.2 • (1 - (3 : ℝ) • p)

theorem split_invariant {p : J} {g : F4} (hg : g p = p) {x : J} :
    (x ∈ peirceSpace ℝ p (2⁻¹) → g x ∈ peirceSpace ℝ p (2⁻¹)) ∧
      (x ∈ peirceSpace ℝ p 0 ⊓ V → g x ∈ peirceSpace ℝ p 0 ⊓ V) ∧
      g (1 - (3 : ℝ) • p) = 1 - (3 : ℝ) • p

noncomputable def edge (e : Fin 3 → J) (k : Fin 3) : Submodule ℝ J :=
  peirceSpace ℝ (e (k + 1)) (2⁻¹) ⊓ peirceSpace ℝ (e (k + 2)) (2⁻¹)

theorem finrank_edge {e : Fin 3 → J} (he : IsFrame e) (k : Fin 3) : finrank ℝ (edge e k) = 8

theorem frame_decomposition {e : Fin 3 → J} (he : IsFrame e) (x : J) :
    ∃! q : (Fin 3 → ℝ) × (Fin 3 → J), (∀ k, q.2 k ∈ edge e k) ∧
      x = ∑ i, q.1 i • e i + ∑ k, q.2 k

theorem frame_rules {e : Fin 3 → J} (he : IsFrame e) :
    (∀ i, e i * e i = e i) ∧ (∀ i j, i ≠ j → e i * e j = 0) ∧
      (∀ k i, i ≠ k → ∀ u ∈ edge e k, e i * u = (2⁻¹ : ℝ) • u) ∧
      (∀ k, ∀ u ∈ edge e k, e k * u = 0) ∧
      (∀ k, ∀ u ∈ edge e k, ∀ v ∈ edge e k,
        ∃ r s : ℝ, u * v = r • e (k + 1) + s • e (k + 2)) ∧
      ∀ k, ∀ u ∈ edge e (k + 1), ∀ v ∈ edge e (k + 2), u * v ∈ edge e k

theorem frame_traceless {e : Fin 3 → J} (he : IsFrame e) :
    e 1 + e 2 - (2 : ℝ) • e 0 = 1 - (3 : ℝ) • e 0 ∧ e 1 - e 2 ∈ peirceSpace ℝ (e 0) 0 ⊓ V
```

```lean
-- Pieces.lean
theorem half_eq_edges {e : Fin 3 → J} (he : IsFrame e) (k : Fin 3) :
    peirceSpace ℝ (e k) (2⁻¹) = edge e (k + 1) ⊔ edge e (k + 2) ∧
      Disjoint (edge e (k + 1)) (edge e (k + 2))

theorem zero_eq_edge {e : Fin 3 → J} (he : IsFrame e) (k : Fin 3) :
    peirceSpace ℝ (e k) 0 = Submodule.span ℝ {e (k + 1), e (k + 2)} ⊔ edge e k ∧
      Disjoint (Submodule.span ℝ {e (k + 1), e (k + 2)}) (edge e k) ∧
      LinearIndependent ℝ ![e (k + 1), e (k + 2)]

theorem tangent_eq_half {p : J} (hp : p * p = p) (x : J) :
    (∃ D ∈ DerJ, D p = x) ↔ x ∈ peirceSpace ℝ p (2⁻¹)
```

## Section 6.7, the triple products of two elements of `V_{1/2}(p)` and `p`

For `u, v ∈ V_{1/2}(p)`: `u ∘ v = {u, v, p} + {u, p, v}` with `{u, v, p} = p ∘ (u ∘ v) ∈ V₁(p)` and `{u, p, v} = u ∘ v − p ∘ (u ∘ v) ∈ V₀(p)`.

```lean
-- Peirce.lean
-- assumes [IsScalarTower k A A]; [SMulCommClass k A A]; [IsCommJordan A]
theorem holographic (h2 : (2 : k) ≠ 0) {p u v : A} (hp : p * p = p)
    (hu : u ∈ peirceSpace k p (2⁻¹)) (hv : v ∈ peirceSpace k p (2⁻¹)) :
    u * v = triple u v p + triple u p v ∧
      triple u v p = p * (u * v) ∧ triple u p v = u * v - p * (u * v) ∧
      triple u v p ∈ peirceSpace k p 1 ∧ triple u p v ∈ peirceSpace k p 0
```

```lean
-- Pieces.lean
theorem half_mul_half_components {p : J} (hp : IsPrimitive p) {u v : J}
    (hu : u ∈ peirceSpace ℝ p (2⁻¹)) (hv : v ∈ peirceSpace ℝ p (2⁻¹)) :
    ∃ w ∈ peirceSpace ℝ p 0 ⊓ V, u * v = (⟪u, v⟫ / 2) • p + (⟪u, v⟫ / 4) • (1 - p) + w
```

## Proposition 7.1 (Fixed line)

Every automorphism `φ` satisfies `φ(λ1) = λ1`. The line `ℝ1` is the unique `F₄`-fixed line, and `J₃(𝕆)₀` contains no proper `F₄`-invariant subspace except `{0}`.

```lean
-- FixedLine.lean
def Invariant (W : Submodule ℝ J) : Prop := ∀ (g : F4), ∀ x ∈ W, g x ∈ W

theorem invariant_V : Invariant V

theorem fixed_line (g : F4) (r : ℝ) : g (r • (1 : J)) = r • (1 : J)

theorem invariant_le_V {W : Submodule ℝ J} (hW : Invariant W) (h : W ≤ V) : W = ⊥ ∨ W = V

theorem invariant_iff {W : Submodule ℝ J} :
    Invariant W ↔ W = ⊥ ∨ W = Submodule.span ℝ {(1 : J)} ∨ W = V ∨ W = ⊤

theorem unique_invariant_line : ∃! W : Submodule ℝ J, finrank ℝ W = 1 ∧ Invariant W

theorem fixed_iff {x : J} : (∀ g : F4, g x = x) ↔ x ∈ Submodule.span ℝ {(1 : J)}
```

## Sections 7.1, 7.2 and 8.1

`1` is the unique element with `tr(1) = 3` and `⟨1, 1⟩ = 3` (Section 7.1). The component of `x ∘ y` along the identity is `⟨x, y⟩ / 3` (Section 7.2). The associator `[X, Y, Z]` is alternating in `X`, `Z` and `F₄`-equivariant, `[X, Y, X ∘ X] = 0`, its values are traceless, its full symmetrization is zero, and it is not zero on `J₀` (Section 8.1).

```lean
-- Pieces.lean
theorem one_unique (x : J) : tr x = 3 ∧ ⟪x, x⟫ = 3 ↔ x = 1

theorem mul_component_one (x y : J) : x * y - (⟪x, y⟫ / 3) • (1 : J) ∈ V

noncomputable def assoc (x y z : J) : J := x * y * z - x * (y * z)

theorem associator_facts :
    (∀ x y z, assoc x y z = -assoc z y x) ∧ (∀ x y, assoc x y x = 0) ∧
      (∀ x y, assoc x y (x * x) = 0) ∧
      (∀ (g : F4) x y z, g (assoc x y z) = assoc (g x) (g y) (g z)) ∧
      (∀ x y z, assoc x y z ∈ V) ∧
      ∀ x y z, assoc x y z + assoc y z x + assoc z x y + assoc y x z + assoc x z y +
        assoc z y x = 0

theorem assoc_ne_zero : ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, assoc x y z ≠ 0
```

## Proposition 8.1 (Unique cubic invariant)

The space of `F₄`-invariant symmetric trilinear forms on `J₀` is one-dimensional. A spanning element is the polarized cubic norm `d`.

```lean
-- CubicInvariant.lean
def cubicInvariants : Submodule ℝ (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) where
  carrier := {T | (∀ x y z, T x y z = T y x z) ∧ (∀ x y z, T x y z = T x z y) ∧
    ∀ (g : F4) (x y z), T (F4.onV g x) (F4.onV g y) (F4.onV g z) = T x y z}
  zero_mem' := by simp
  add_mem' {S T} hS hT := by
    refine ⟨fun x y z => ?_, fun x y z => ?_, fun g x y z => ?_⟩
    · simp only [LinearMap.add_apply]; rw [hS.1 x, hT.1 x]
    · simp only [LinearMap.add_apply]; rw [hS.2.1 x, hT.2.1 x]
    · simp only [LinearMap.add_apply]; rw [hS.2.2, hT.2.2]
  smul_mem' r T hT := by
    refine ⟨fun x y z => ?_, fun x y z => ?_, fun g x y z => ?_⟩
    · simp only [LinearMap.smul_apply]; rw [hT.1 x]
    · simp only [LinearMap.smul_apply]; rw [hT.2.1 x]
    · simp only [LinearMap.smul_apply]; rw [hT.2.2]

theorem cubic_eq {T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hT : T ∈ cubicInvariants) :
    ∃ c : ℝ, T = c • dForm

theorem unique_cubic : cubicInvariants = Submodule.span ℝ {dForm} ∧
    finrank ℝ cubicInvariants = 1
```

## Remark 8.1

The trace form and the cubic form generate the whole ring of `F₄`-invariant polynomials on `J₀`.

```lean
-- InvariantRing.lean
theorem invariant_polynomials :
    invV = Algebra.adjoin ℝ {fun x : V => inner ℝ x x, fun x : V => nrm (x : J)} ∧
      AlgebraicIndependent ℝ ![fun x : V => inner ℝ x x, fun x : V => nrm (x : J)]
```

## Section 8.3, equation (8)

`c_k(F₄) = 52k/(k + 9)`; `c₉(F₄) = 26`, and `k = 9` is the only level with this value.

```lean
-- Numbers.lean
def sugawara (dim h k : ℚ) : ℚ := k * dim / (k + h)

theorem sugawara_F4 : sugawara 52 9 9 = 26 ∧
    ∀ k : ℚ, k + 9 ≠ 0 → (sugawara 52 9 k = 26 ↔ k = 9)
```

## Theorem 8.2 (Cubic obstruction in pure affine)

The weight-3 space `V₃^univ` of the universal affine vacuum module of `𝔣₄` decomposes as `1 ⊕ V_(0,0,1,0) ⊕ 2V_(0,1,0,0) ⊕ 3V_(1,0,0,0) ⊕ V_(0,0,0,2) ⊕ V_(2,0,0,0) ⊕ V_(1,0,0,2) ⊕ V_(3,0,0,0)`, of dimensions 1, 273, 1274, 52, 324, 1053, 10829, 12376 with the sum 27560. The `26 = J₀ ⊗ ℂ` has multiplicity zero. Consequently `L₉(𝔣₄)` contains no `J₀`-valued field of weight 3. — Proved: the multiplicity zero and its consequence, for a vacuum module of any level and any quotient (`AffineVacuum`, `multiplicity_zero`), and the numbers. `vacuum κ` is the universal vacuum module at the level `κ`, and `affine_no_26` is the statement for its quotients. The decomposition into the eight kinds of constituents is not proved.

```lean
-- OddMaps.lean
theorem exists_torus (D : DerJ) : ∃ g : F4, (∀ t, rhoD (tor t) (rhoD g D) = rhoD g D) ∧
    ∃ γ : F4, (∀ d, γ (diag d) = diag d) ∧ rhoD γ (rhoD g D) = -rhoD g D

theorem exists_conj_neg (D : DerJ) : ∃ g : F4, rhoD g D = -D

theorem odd_equivariant_eq_zero {c : DerJ → J} (h : ∀ g D, c (rhoD g D) = g (c D))
    (ho : ∀ D, c (-D) = -c D) : c = 0
```

```lean
-- BilinearMaps.lean
theorem bilinear_eq_zero {b : DerJ →ₗ[ℝ] DerJ →ₗ[ℝ] V}
    (hb : ∀ g D F, b (rhoD g D) (rhoD g F) = F4.onV g (b D F)) : b = 0
```

```lean
-- AffineVacuum.lean
structure AffineVacuum (M : Type*) [AddCommGroup M] [Module ℂ M] where
  /-- the level -/
  κ : ℂ
  /-- the modes of the currents -/
  cur : ℤ → DerJ →ₗ[ℝ] Module.End ℂ M
  comm : ∀ (m n : ℤ) (D F : DerJ) (v : M), cur m D (cur n F v) = cur n F (cur m D v) +
    cur (m + n) ⁅D, F⁆ v + (if m + n = 0 then m * κ * (⟪D, F⟫ : ℝ) else 0) • v
  /-- the vacuum -/
  vac : M
  cur_vac : ∀ (n : ℤ) (D : DerJ), 0 ≤ n → cur n D vac = 0
  /-- the action of `F₄` -/
  act : Representation ℂ F4 M
  act_cur : ∀ (g : F4) (n : ℤ) (D : DerJ) (v : M),
    act g (cur n D v) = cur n (rhoD g D) (act g v)
  act_vac : ∀ g : F4, act g vac = vac

def AffineVacuum.word (l : List (ℕ × DerJ)) : M :=
  l.foldr (fun p v => A.cur (-(p.1 : ℤ) - 1) p.2 v) A.vac

def AffineVacuum.weightSpace (n : ℕ) : Submodule ℂ M :=
  Submodule.span ℂ {v | ∃ l : List (ℕ × DerJ), (l.map fun p => p.1 + 1).sum = n ∧ A.word l = v}

theorem AffineVacuum.no_map_to (f : A.weightSpace 3 →ₗ[ℝ] V)
    (hf : ∀ (g : F4) (v : A.weightSpace 3), f ⟨A.act g v, A.act_mem g v.2⟩ = F4.onV g (f v)) :
    f = 0
```

```lean
-- AffineField.lean
theorem AffineVacuum.no_map_from (h : V →ₗ[ℝ] M) (hh : ∀ (g : F4) v, h (F4.onV g v) = A.act g (h v))
    (hw : ∀ v, h v ∈ A.weightSpace 3) : h = 0

theorem AffineVacuum.multiplicity_zero (h : ℂ ⊗[ℝ] V →ₗ[ℂ] M)
    (hh : ∀ (g : F4) x, h ((F4.onV g).toLinearEquiv.toLinearMap.baseChange ℂ x) = A.act g (h x))
    (hw : ∀ x, h x ∈ A.weightSpace 3) : h = 0
```

```lean
-- Numbers.lean
def posRoot : Fin 24 → Fin 4 → ℕ :=
  ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 1, 0],
    ![1, 1, 0, 0], ![0, 1, 1, 1], ![0, 1, 2, 0], ![1, 1, 1, 0], ![0, 1, 2, 1], ![1, 1, 1, 1],
    ![1, 1, 2, 0], ![0, 1, 2, 2], ![1, 1, 2, 1], ![1, 2, 2, 0], ![1, 1, 2, 2], ![1, 2, 2, 1],
    ![1, 2, 2, 2], ![1, 2, 3, 1], ![1, 2, 3, 2], ![1, 2, 4, 2], ![1, 3, 4, 2], ![2, 3, 4, 2]]

def simpleRoot : Fin 4 → Fin 4 → ℤ :=
  ![![0, 2, -2, 0], ![0, 0, 2, -2], ![0, 0, 0, 2], ![1, -1, -1, -1]]

def posVec : List (Fin 4 → ℤ) :=
  [![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2], ![2, 2, 0, 0], ![2, -2, 0, 0],
    ![2, 0, 2, 0], ![2, 0, -2, 0], ![2, 0, 0, 2], ![2, 0, 0, -2], ![0, 2, 2, 0], ![0, 2, -2, 0],
    ![0, 2, 0, 2], ![0, 2, 0, -2], ![0, 0, 2, 2], ![0, 0, 2, -2], ![1, 1, 1, 1], ![1, 1, 1, -1],
    ![1, 1, -1, 1], ![1, 1, -1, -1], ![1, -1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1],
    ![1, -1, -1, -1]]

theorem posRoot_eq (v : Fin 4 → ℤ) :
    (∃ k, ∀ j, ∑ i, (posRoot k i : ℤ) * simpleRoot i j = v j) ↔ v ∈ posVec

def len : Fin 4 → ℕ := ![2, 2, 1, 1]

def num (l : Fin 4 → ℕ) : ℕ := ∏ k, ∑ i, posRoot k i * len i * (l i + 1)

def weylDim (l : Fin 4 → ℕ) : ℚ := num l / num 0

theorem weyl_dimensions : weylDim ![0, 0, 0, 0] = 1 ∧ weylDim ![0, 0, 1, 0] = 273 ∧
    weylDim ![0, 1, 0, 0] = 1274 ∧ weylDim ![1, 0, 0, 0] = 52 ∧ weylDim ![0, 0, 0, 2] = 324 ∧
    weylDim ![2, 0, 0, 0] = 1053 ∧ weylDim ![1, 0, 0, 2] = 10829 ∧
    weylDim ![3, 0, 0, 0] = 12376 ∧ weylDim ![0, 0, 0, 1] = 26

theorem dimension_count :
    1 + 273 + 2 * 1274 + 3 * 52 + 324 + 1053 + 10829 + 12376 = 27560 ∧
    (52 + 2).choose 3 = 24804 ∧ 52 ^ 2 = 2704 ∧ 24804 + 2704 + 52 = 27560
```

```lean
-- VacuumModule.lean
noncomputable def vacuum : AffineVacuum (Vacuum κ) where
  κ := κ
  cur := vcur κ
  comm := vcur_comm κ
  vac := vmk κ 1
  cur_vac n D hn := by
    change vmk κ (gen κ n D * 1) = 0
    rw [mul_one]
    exact (Submodule.Quotient.mk_eq_zero _).2 (gen_mem_vacIdeal κ hn D)
  act := vact κ
  act_cur := vact_cur κ
  act_vac g := by
    change vmk κ (genAct κ g 1) = vmk κ 1
    rw [map_one]

theorem vacuum_universal {M : Type*} [AddCommGroup M] [Module ℂ M] (A : AffineVacuum M) :
    ∃! f : Vacuum A.κ →ₗ[ℂ] M, f (vacuum A.κ).vac = A.vac ∧
      ∀ n D v, f ((vacuum A.κ).cur n D v) = A.cur n D (f v)

def AffineVacuum.quot (A : AffineVacuum M) (N : Submodule ℂ M)
    (hc : ∀ n D, ∀ v ∈ N, A.cur n D v ∈ N) (ha : ∀ g, ∀ v ∈ N, A.act g v ∈ N) :
    AffineVacuum (M ⧸ N) where
  κ := A.κ
  cur n :=
    { toFun := fun D => N.mapQ N (A.cur n D) (hc n D)
      map_add' := fun D F => Submodule.linearMap_qext _ (LinearMap.ext fun v => by
        change N.mkQ (A.cur n (D + F) v) = N.mkQ (A.cur n D v) + N.mkQ (A.cur n F v)
        rw [map_add, LinearMap.add_apply, map_add])
      map_smul' := fun r D => Submodule.linearMap_qext _ (LinearMap.ext fun v => by
        change N.mkQ (A.cur n (r • D) v) = r • N.mkQ (A.cur n D v)
        rw [map_smul]; rfl) }
  comm m n D F v := by
    obtain ⟨v, rfl⟩ := N.mkQ_surjective v
    exact congrArg N.mkQ (A.comm m n D F v)
  vac := N.mkQ A.vac
  cur_vac n D hn := by
    change N.mkQ (A.cur n D A.vac) = 0
    rw [A.cur_vac n D hn, map_zero]
  act :=
    { toFun := fun g => N.mapQ N (A.act g) (ha g)
      map_one' := Submodule.linearMap_qext _ (LinearMap.ext fun v => by
        change N.mkQ (A.act 1 v) = N.mkQ v
        rw [map_one]; rfl)
      map_mul' := fun g h => Submodule.linearMap_qext _ (LinearMap.ext fun v => by
        change N.mkQ (A.act (g * h) v) = N.mkQ (A.act g (A.act h v))
        rw [map_mul]; rfl) }
  act_cur g n D v := by
    obtain ⟨v, rfl⟩ := N.mkQ_surjective v
    exact congrArg N.mkQ (A.act_cur g n D v)
  act_vac g := congrArg N.mkQ (A.act_vac g)

theorem affine_no_26 (N : Submodule ℂ (Vacuum κ)) (hc : ∀ n D, ∀ v ∈ N, (vacuum κ).cur n D v ∈ N)
    (ha : ∀ g, ∀ v ∈ N, (vacuum κ).act g v ∈ N) :
    (∀ f : ((vacuum κ).quot N hc ha).weightSpace 3 →ₗ[ℝ] V,
      (∀ (g : F4) (v : ((vacuum κ).quot N hc ha).weightSpace 3),
        f ⟨((vacuum κ).quot N hc ha).act g v, AffineVacuum.act_mem _ g v.2⟩ = F4.onV g (f v)) →
      f = 0) ∧
    ∀ h : ℂ ⊗[ℝ] V →ₗ[ℂ] Vacuum κ ⧸ N,
      (∀ (g : F4) x, h ((F4.onV g).toLinearEquiv.toLinearMap.baseChange ℂ x) =
        ((vacuum κ).quot N hc ha).act g (h x)) →
      (∀ x, h x ∈ ((vacuum κ).quot N hc ha).weightSpace 3) → h = 0
```

## Theorem 8.2 (Cubic obstruction in pure affine), the decomposition at the level of characters

The paper states that the space of weight 3 is `1 ⊕ V(0,0,1,0) ⊕ 2 V(0,1,0,0) ⊕ 3 V(1,0,0,0) ⊕ V(0,0,0,2) ⊕ V(2,0,0,0) ⊕ V(1,0,0,2) ⊕ V(3,0,0,0)`, and computes the multiplicities as `∑ sgn(w) m(λ + ρ - wρ)`. Lean proves that this sum, taken over the orbit of `ρ` and with the weights of `Sym³ 𝔣₄ ⊕ 𝔣₄ ⊗ 𝔣₄ ⊕ 𝔣₄`, has these values at every dominant weight, and `0` at `(0,0,0,1)`. Not proved: that the sum is the multiplicity of `V_λ` (Weyl's character formula, complete reducibility), and that the space of weight 3 is this module (Poincaré, Birkhoff and Witt).

```lean
-- WeylNumerator.lean
abbrev Wt : Type := ℤ × ℤ × ℤ × ℤ

def wdot (v w : Wt) : ℤ := v.1 * w.1 + v.2.1 * w.2.1 + v.2.2.1 * w.2.2.1 + v.2.2.2 * w.2.2.2

def posRoots : List Wt :=
  [(2, 0, 0, 0), (0, 2, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2), (2, 2, 0, 0), (2, -2, 0, 0),
    (2, 0, 2, 0), (2, 0, -2, 0), (2, 0, 0, 2), (2, 0, 0, -2), (0, 2, 2, 0), (0, 2, -2, 0),
    (0, 2, 0, 2), (0, 2, 0, -2), (0, 0, 2, 2), (0, 0, 2, -2), (1, 1, 1, 1), (1, 1, 1, -1),
    (1, 1, -1, 1), (1, 1, -1, -1), (1, -1, 1, 1), (1, -1, 1, -1), (1, -1, -1, 1),
    (1, -1, -1, -1)]

theorem posRoots_eq : posRoots = posVec.map fun v => (v 0, v 1, v 2, v 3)

def simple : Fin 4 → Wt := ![(0, 2, -2, 0), (0, 0, 2, -2), (0, 0, 0, 2), (1, -1, -1, -1)]

theorem simple_eq (i : Fin 4) :
    simple i = (simpleRoot i 0, simpleRoot i 1, simpleRoot i 2, simpleRoot i 3)

def refl (i : Fin 4) (v : Wt) : Wt :=
  v - (2 * wdot v (simple i) / wdot (simple i) (simple i)) • simple i

def highestWt (l : Fin 4 → ℕ) : Wt :=
  (2 * l 0 + 4 * l 1 + 3 * l 2 + 2 * l 3, 2 * l 0 + 2 * l 1 + l 2, 2 * l 1 + l 2, l 2)

theorem highestWt_pairing (l : Fin 4 → ℕ) (j : Fin 4) :
    2 * wdot (highestWt l) (simple j) = l j * wdot (simple j) (simple j)

def rho : Wt := (11, 5, 3, 1)

theorem rho_eq : rho = highestWt fun _ => 1

theorem two_rho_eq : rho + rho = posRoots.sum

def adWeights : List Wt := posRoots ++ posRoots.map (fun a => -a) ++ List.replicate 4 0

def symStep (a : Wt) (f : ℕ → List Wt) : ℕ → List Wt
  | 0 => f 0
  | k + 1 => (symStep a f k).map (fun b => a + b) ++ f (k + 1)

def symWeights : List Wt → ℕ → List Wt
  | [] => fun k => if k = 0 then [0] else []
  | a :: l => symStep a (symWeights l)

def tensorWeights (l m : List Wt) : List Wt := l.flatMap fun a => m.map fun b => a + b

def weightThree : List Wt :=
  symWeights adWeights 3 ++ tensorWeights adWeights adWeights ++ adWeights

def signs : List (Wt × ℤ) :=
  [((1, 1, 1, 1), 1), ((1, 1, 1, -1), -1), ((1, 1, -1, 1), -1), ((1, 1, -1, -1), 1),
    ((1, -1, 1, 1), -1), ((1, -1, 1, -1), 1), ((1, -1, -1, 1), 1), ((1, -1, -1, -1), -1),
    ((-1, 1, 1, 1), -1), ((-1, 1, 1, -1), 1), ((-1, 1, -1, 1), 1), ((-1, 1, -1, -1), -1),
    ((-1, -1, 1, 1), 1), ((-1, -1, 1, -1), -1), ((-1, -1, -1, 1), -1), ((-1, -1, -1, -1), 1)]

def perms : Wt → List (Wt × ℤ)
  | (a, b, c, d) =>
    [((a, b, c, d), 1), ((a, b, d, c), -1), ((a, c, b, d), -1), ((a, c, d, b), 1),
      ((a, d, b, c), 1), ((a, d, c, b), -1), ((b, a, c, d), -1), ((b, a, d, c), 1),
      ((b, c, a, d), 1), ((b, c, d, a), -1), ((b, d, a, c), -1), ((b, d, c, a), 1),
      ((c, a, b, d), 1), ((c, a, d, b), -1), ((c, b, a, d), -1), ((c, b, d, a), 1),
      ((c, d, a, b), 1), ((c, d, b, a), -1), ((d, a, b, c), -1), ((d, a, c, b), 1),
      ((d, b, a, c), 1), ((d, b, c, a), -1), ((d, c, a, b), -1), ((d, c, b, a), 1)]

def weylOrbit : List (Wt × ℤ) :=
  [((11, 5, 3, 1), 1), ((9, 7, 5, 1), 1), ((10, 6, 4, 2), -1)].flatMap fun b =>
    (perms b.1).flatMap fun p => signs.map fun s =>
      ((s.1.1 * p.1.1, s.1.2.1 * p.1.2.1, s.1.2.2.1 * p.1.2.2.1, s.1.2.2.2 * p.1.2.2.2),
        b.2 * p.2 * s.2)

def weylMult (l : Fin 4 → ℕ) : ℤ :=
  (weylOrbit.map fun p => p.2 * (weightThree.count (highestWt l + rho - p.1) : ℤ)).sum

def tableMult (l : Fin 4 → ℕ) : ℤ :=
  match l 0, l 1, l 2, l 3 with
  | 0, 0, 0, 0 => 1
  | 0, 0, 1, 0 => 1
  | 0, 1, 0, 0 => 2
  | 1, 0, 0, 0 => 3
  | 0, 0, 0, 2 => 1
  | 2, 0, 0, 0 => 1
  | 1, 0, 0, 2 => 1
  | 3, 0, 0, 0 => 1
  | _, _, _, _ => 0
```

```lean
-- WeylOrbit.lean
theorem length_weylOrbit : weylOrbit.length = 1152

theorem rho_mem_weylOrbit : (rho, 1) ∈ weylOrbit

theorem nodup_weylOrbit : (weylOrbit.map Prod.fst).Nodup

theorem refl_mem_weylOrbit {p : Wt × ℤ} (hp : p ∈ weylOrbit) (i : Fin 4) :
    (refl i p.1, -p.2) ∈ weylOrbit

theorem word_mem_weylOrbit (w : List (Fin 4)) :
    (w.foldr refl rho, (-1) ^ w.length) ∈ weylOrbit

theorem exists_word {p : Wt × ℤ} (hp : p ∈ weylOrbit) :
    ∃ w : List (Fin 4), p.1 = w.foldr refl rho ∧ p.2 = (-1) ^ w.length

theorem dominant_weylOrbit :
    ∀ p ∈ weylOrbit, (∀ i, 0 ≤ wdot p.1 (simple i)) → p = (rho, 1)
```

```lean
-- WeylNumeratorDigits.lean
def digit (B N j : ℕ) : ℕ := N / B ^ j % B

theorem digit_sum {B : ℕ} (M : List ℕ) (hM : M.length < B) (j : ℕ) :
    digit B (M.map (B ^ ·)).sum j = M.count j

theorem sum_count_eq_digit {B : ℕ} {L O : List Wt} (hL : ∀ μ ∈ L, Box 6 μ)
    (hO : ∀ v ∈ O, TopWt v) (hB : O.length * L.length < B) {ν : Wt} (hν : Box 17 ν)
    (h11 : 11 ≤ ν.1) :
    (O.map fun v => L.count (ν - v)).sum = digit B (genL B L * genO B O) (cq ν)
```

```lean
-- WeightThreeCharacter.lean
theorem length_weightThree : weightThree.length = 27560

theorem weight_three_decomposition (l : Fin 4 → ℕ) : weylMult l = tableMult l

theorem weight_three_multiplicities : weylMult ![0, 0, 0, 0] = 1 ∧ weylMult ![0, 0, 1, 0] = 1 ∧
    weylMult ![0, 1, 0, 0] = 2 ∧ weylMult ![1, 0, 0, 0] = 3 ∧ weylMult ![0, 0, 0, 2] = 1 ∧
    weylMult ![2, 0, 0, 0] = 1 ∧ weylMult ![1, 0, 0, 2] = 1 ∧ weylMult ![3, 0, 0, 0] = 1 ∧
    weylMult ![0, 0, 0, 1] = 0
```

## Remark 8.2 (Independent argument via invariant degrees)

`(S³𝔣₄*)^{F₄} = 0`. The weight-3 singlet of Theorem 8.2 is `J^a_{-2}J^a_{-1}1`, a multiple of the Virasoro descendant `L_{-1}T`. — The degrees 2, 6, 8, 12 of the invariants are not proved.

```lean
-- OddMaps.lean
theorem odd_invariant_eq_zero {p : DerJ → ℝ} (h : ∀ g D, p (rhoD g D) = p D)
    (ho : ∀ D, p (-D) = -p D) : p = 0
```

```lean
-- AffineSinglet.lean
noncomputable def AffineVacuum.bD := stdOrthonormalBasis ℝ DerJ

noncomputable def AffineVacuum.singlet : M := ∑ a, A.cur (-2) (bD a) (A.cur (-1) (bD a) A.vac)

lemma AffineVacuum.singlet_eq : A.singlet = ∑ a, A.cur (-1) (bD a) (A.cur (-2) (bD a) A.vac)

theorem AffineVacuum.invariant_iff_singlet {w : M} (hw : w ∈ A.weightSpace 3) :
    (∀ g, A.act g w = w) ↔ ∃ c : ℂ, w = c • A.singlet

theorem AffineVacuum.singlet_descendant (δ : Module.End ℂ M) (hv : δ A.vac = 0)
    (hδ : ∀ (n : ℤ) D v, δ (A.cur n D v) = A.cur n D (δ v) - (n : ℂ) • A.cur (n - 1) D v) :
    δ (∑ a, A.cur (-1) (bD a) (A.cur (-1) (bD a) A.vac)) = (2 : ℂ) • A.singlet
```

## Definitions for Theorems 8.3 and 8.4: the Heisenberg vertex algebra

`H_V` for `V = J₀ ⊗ ℂ`, with the currents `a^i(z)`, in the Fock space model: the vector space is the polynomial ring in the variables `X (i, n) = a^i_{-n-1}1`, `Y u v` is the field `Y(u, z)v` by the normal ordering formula, and `nprod n u v` is `u_(n)v`. `T = ½ g_ij :a^i a^j:` is `stateT`, `W_d = ⅙ d_ijk :a^i a^j a^k:` is `Wd`, `a_x` is `cur`, `∂` is `trans`, `x_p · x_q` is `dot`, with `p` and `q` counted from 0.

```lean
-- Fock.lean
abbrev Fock (ι k : Type*) [Field k] := MvPolynomial (ι × ℕ) k

noncomputable def Y : Fock ι k →ₗ[k] Fld ι k :=
  (LinearMap.applyₗ (idFld : Fld ι k)).comp wickHom.toLinearMap

theorem Y_one (v : Fock ι k) : Y 1 v = HahnSeries.C v

theorem Y_X_mul (a : ι × ℕ) (f : Fock ι k) {v : Fock ι k} {M : ℕ}
    (hM : ∀ m, M ≤ m → pderiv (a.1, m) v = 0) :
    Y (X a * f) v =
      cre a * Y f v + ∑ m ∈ Finset.range M, ann ι a.2 m * Y f (pderiv (a.1, m) v)

noncomputable def nprod (n : ℤ) : Fock ι k →ₗ[k] Fock ι k →ₗ[k] Fock ι k :=
  LinearMap.mk₂ k (fun u v => (Y u v).coeff (-n - 1))
    (fun u u' v => by rw [_root_.map_add]; rfl) (fun r u v => by rw [_root_.map_smul]; rfl)
    (fun u v v' => by rw [_root_.map_add]; rfl) (fun r u v => by rw [_root_.map_smul]; rfl)

theorem coeff_Y_X_mul (a : ι × ℕ) (f : Fock ι k) {v : Fock ι k} {M : ℕ}
    (hM : ∀ m, M ≤ m → pderiv (a.1, m) v = 0) (N : ℤ) {K : ℕ}
    (hK : ∀ j : ℕ, K ≤ j → (Y f v).coeff (N - j) = 0) :
    (Y (X a * f) v).coeff N =
      ∑ j ∈ Finset.range K,
        ((j + a.2).choose a.2 : Fock ι k) * X (a.1, j + a.2) * (Y f v).coeff (N - j) +
      ∑ m ∈ Finset.range M,
        cof k a.2 m • (Y f (pderiv (a.1, m) v)).coeff (N + a.2 + m + 2)

noncomputable def mode (i : ι) (m : ℤ) : Fock ι k →ₗ[k] Fock ι k :=
  if m < 0 then LinearMap.mulLeft k (X (i, (-m - 1).toNat))
  else (m : k) • (pderiv (i, (m - 1).toNat)).toLinearMap

theorem coeff_Y_X (i : ι) (v : Fock ι k) (N : ℤ) :
    (Y (X (i, 0)) v).coeff N = mode i (-N - 1) v
```

```lean
-- Modes.lean
structure IsVertexSubalgebra (U : Submodule k (Fock ι k)) : Prop where
  vacuum : 1 ∈ U
  nprod_mem : ∀ u ∈ U, ∀ v ∈ U, ∀ n, nprod n u v ∈ U

noncomputable def generated (S : Set (Fock ι k)) : Submodule k (Fock ι k) :=
  sInf {U | IsVertexSubalgebra U ∧ S ⊆ U}

noncomputable def dot (ι k : Type*) [Field k] [Fintype ι] (p q : ℕ) : Fock ι k :=
  ∑ i, X (i, p) * X (i, q)
```

```lean
-- Generation.lean
noncomputable def cubicState (d : ι → ι → ι → k) : Fock ι k :=
  ∑ i, ∑ j, ∑ l, (6⁻¹ * d i j l) • (X (i, 0) * (X (j, 0) * X (l, 0)))

noncomputable def stateT (ι k : Type*) [Field k] [Fintype ι] : Fock ι k := (2⁻¹ : k) • dot ι k 0 0
```

```lean
-- Conformal.lean
noncomputable def trans (ι k : Type*) [Field k] : Derivation k (Fock ι k) (Fock ι k) :=
  mkDerivation k fun a => ((a.2 : k) + 1) • X (a.1, a.2 + 1)

def wt (a : ι × ℕ) : ℕ := a.2 + 1

theorem nprod_zero_T [CharZero k] (v : Fock ι k) : nprod 0 (stateT ι k) v = trans ι k v

theorem nprod_one_T [CharZero k] {v : Fock ι k} {w : ℕ} (hv : IsWeightedHomogeneous wt v w) :
    nprod 1 (stateT ι k) v = (w : k) • v
```

```lean
-- Equivariance.lean
noncomputable def rot (g : Matrix ι ι k) : Fock ι k →ₐ[k] Fock ι k :=
  aeval fun a => ∑ j, g j a.1 • X (j, a.2)

theorem nprod_rot {g : Matrix ι ι k} (hg : gᵀ * g = 1) (n : ℤ) (u v : Fock ι k) :
    nprod n (rot g u) (rot g v) = rot g (nprod n u v)

def fixedBy (S : Set (Matrix ι ι k)) : Submodule k (Fock ι k) where
  carrier := {v | ∀ g ∈ S, rot g v = v}
  add_mem' hu hv g hg := by rw [_root_.map_add, hu g hg, hv g hg]
  zero_mem' _ _ := _root_.map_zero _
  smul_mem' r v hv g hg := by rw [_root_.map_smul, hv g hg]
```

```lean
-- Lift.lean
noncomputable def dJ (i j l : ι) : ℝ := dForm (e i) (e j) (e l)

noncomputable def matF (g : F4) : Matrix ι ι ℝ :=
  LinearMap.toMatrix e.toBasis e.toBasis (F4.onV g).toLinearEquiv.toLinearMap

def grpF : Set (Matrix ι ι ℝ) := Set.range (matF e)
```

```lean
-- Chiral.lean
noncomputable def Wd : Fock ι ℂ := cubicState fun i j l => (dJ e i j l : ℂ)

noncomputable def cur (x : V) : Fock ι ℂ := ∑ i, ((inner ℝ x (e i) : ℝ) : ℂ) • X (i, 0)

noncomputable def act (g : F4) : Fock ι ℂ →ₐ[ℂ] Fock ι ℂ :=
  rot ((matF e g).map (algebraMap ℝ ℂ))

noncomputable def fixF : Submodule ℂ (Fock ι ℂ) := fixedBy (cxMat (grpF e))

theorem act_nprod (g : F4) (n : ℤ) (u v : Fock ι ℂ) :
    act e g (nprod n u v) = nprod n (act e g u) (act e g v)
```

## Theorem 8.3 (Heisenberg cubic primary)

(i) `H_V` has central charge 26. (ii) `W_d` is an `F₄`-invariant Virasoro primary of conformal weight 3. (iii) The operator product of `W_d` with the currents `a_x` yields the cross product `x × y` with `⟨x × y, z⟩ = d(x, y, z)`, which is `2(x ∘ y − ⅓ tr(x ∘ y) 1)`. (iv) The Jordan triple product on `J₀` is recovered by iterated operator products of `W_d` and the currents. — `crossV` is defined by the second formula of (iii). In (iv) the formula is given.

```lean
-- Conformal.lean
theorem T_conformal [CharZero k] :
    nprod 3 (stateT ι k) (stateT ι k) = ((Fintype.card ι : k) / 2) • 1 ∧
      nprod 2 (stateT ι k) (stateT ι k) = 0 ∧
      nprod 1 (stateT ι k) (stateT ι k) = (2 : k) • stateT ι k ∧
      nprod 0 (stateT ι k) (stateT ι k) = trans ι k (stateT ι k) ∧
      ∀ m, 4 ≤ m → nprod m (stateT ι k) (stateT ι k) = 0

theorem cubic_primary [CharZero k] {d : ι → ι → ι → k} (h1 : ∀ i j l, d i j l = d j i l)
    (h2 : ∀ i j l, d i j l = d i l j) (hd : ∀ i, ∑ j, d i j j = 0) :
    nprod 1 (stateT ι k) (cubicState d) = (3 : k) • cubicState d ∧
      nprod 0 (stateT ι k) (cubicState d) = trans ι k (cubicState d) ∧
      ∀ m, 2 ≤ m → nprod m (stateT ι k) (cubicState d) = 0
```

```lean
-- Chiral.lean
theorem heisenberg_cubic [DecidableEq ι] :
    (nprod 3 (stateT ι ℂ) (stateT ι ℂ) = (26 / 2 : ℂ) • 1 ∧
      nprod 2 (stateT ι ℂ) (stateT ι ℂ) = 0 ∧
      nprod 1 (stateT ι ℂ) (stateT ι ℂ) = (2 : ℂ) • stateT ι ℂ ∧
      nprod 0 (stateT ι ℂ) (stateT ι ℂ) = trans ι ℂ (stateT ι ℂ) ∧
      ∀ m, 4 ≤ m → nprod m (stateT ι ℂ) (stateT ι ℂ) = 0) ∧
    (∀ g : F4, act e g (Wd e) = Wd e) ∧
    nprod 1 (stateT ι ℂ) (Wd e) = (3 : ℂ) • Wd e ∧
    nprod 0 (stateT ι ℂ) (Wd e) = trans ι ℂ (Wd e) ∧
    ∀ m, 2 ≤ m → nprod m (stateT ι ℂ) (Wd e) = 0

theorem ope_currents (x y : V) (n : ℤ) (hn : 0 ≤ n) :
    nprod n (cur e x) (cur e y) = if n = 1 then ((inner ℝ x y : ℝ) : ℂ) • 1 else 0

theorem ope_current (y : V) :
    let q : Fock ι ℂ :=
      (2⁻¹ : ℂ) • ∑ i, ∑ j, ((dForm (e i) (e j) y : ℝ) : ℂ) • (X (i, 0) * X (j, 0))
    nprod 1 (Wd e) (cur e y) = q ∧ nprod 0 (Wd e) (cur e y) = trans ι ℂ q ∧
      ∀ n, 2 ≤ n → nprod n (Wd e) (cur e y) = 0

noncomputable def crossV (x y : V) : V := (2 : ℝ) • pi0 ((x : J) * (y : J))

theorem inner_crossV (x y z : V) : inner ℝ (crossV x y) z = dForm x y z

theorem ope_cross (x y : V) :
    nprod 1 (cur e x) (nprod 1 (Wd e) (cur e y)) = cur e (crossV x y)

noncomputable def star (u v : Fock ι ℂ) : Fock ι ℂ := nprod 1 u (nprod 1 (Wd e) v)

theorem triple_eq (x y z : V) : triple (x : J) (y : J) (z : J) =
    (4⁻¹ : ℝ) • ((crossV (crossV x y) z + crossV x (crossV y z) - crossV y (crossV x z) : V) : J) +
      (3⁻¹ : ℝ) • ((inner ℝ x y • z + inner ℝ y z • x - inner ℝ x z • y : V) : J) +
      (dForm x y z / 6) • (1 : J)

theorem triple_from_ope (x y z : V) :
    cur e (pi0 (triple (x : J) (y : J) (z : J))) =
        (4⁻¹ : ℂ) • (star e (star e (cur e x) (cur e y)) (cur e z) +
          star e (cur e x) (star e (cur e y) (cur e z)) -
            star e (cur e y) (star e (cur e x) (cur e z))) +
          (3⁻¹ : ℂ) • (nprod 1 (cur e x) (cur e y) * cur e z +
            nprod 1 (cur e y) (cur e z) * cur e x - nprod 1 (cur e x) (cur e z) * cur e y) ∧
      (2⁻¹ : ℂ) • nprod 1 (cur e x) (star e (cur e y) (cur e z)) =
        ((tr (triple (x : J) (y : J) (z : J)) : ℝ) : ℂ) • 1
```

## The sentence after Theorem 8.3

`W_d` is up to a factor the only `F₄`-invariant primary field of weight 3 in `H_V`.

```lean
-- LowStates.lean
theorem unique_primary {v : Fock ι ℂ} :
    (v ∈ fixW e 3 ∧ ∀ m, 2 ≤ m → nprod m (stateT ι ℂ) v = 0) ↔ ∃ c : ℂ, v = c • Wd e
```

## Theorem 8.4 (The cubic primary generates the invariants)

`⟨W_d⟩ = H_V^{F₄}`. It contains `T`, so it is a vertex operator algebra of central charge 26, and it is simple. Its weight-one space is zero, its weight-two space is spanned by `T`, and its weight-three space by `∂T` and `W_d`. — `generated_eq_fixed` is the general statement over `ℝ` for a symmetric cubic form, `canonical_lift` the theorem.

```lean
-- FixedAlgebra.lean
theorem generated_eq_fixed (h1 : ∀ i j l, d i j l = d j i l) (h2 : ∀ i j l, d i j l = d i l j)
    (hC : ∀ i j, ∑ m, ∑ n, d i m n * d j m n = if i = j then c else 0)
    (hE : ∑ l, (∑ i, ∑ j, d l i j • (X (i, 0) * X (j, 0) : Fock ι ℝ)) ^ 2 =
      (2 / 3 : ℝ) • dot ι ℝ 0 0 ^ 2) (hc0 : c ≠ 0) (hc : c ≠ 4 / 3) :
    generated {cubicState d} = fixedBy (stab d)
```

```lean
-- BaseChange.lean
theorem complex_generated {S : Set (Matrix ι ι ℝ)} (hS : ∀ g ∈ S, gᵀ * g = 1) {w : Fock ι ℝ}
    (h : generated {w} = fixedBy S) : generated {cx w} = fixedBy (cxMat S)
```

```lean
-- Lift.lean
theorem canonical_lift_real : generated {cubicState (dJ e)} = fixedBy (grpF e)
```

```lean
-- Chiral.lean
theorem canonical_lift [DecidableEq ι] : generated {Wd e} = fixF e

theorem T_mem_fixF : stateT ι ℂ ∈ fixF e

theorem fixed_simple {I : Submodule ℂ (Fock ι ℂ)} (hIU : I ≤ fixF e)
    (hI : ∀ u ∈ fixF e, ∀ v ∈ I, ∀ n, nprod n u v ∈ I) : I = ⊥ ∨ I = fixF e
```

```lean
-- LowWeights.lean
noncomputable def fixW (n : ℕ) : Submodule ℂ (Fock ι ℂ) :=
  fixF e ⊓ weightedHomogeneousSubmodule ℂ wt n
```

```lean
-- LowStates.lean
theorem low_weights : fixW e 0 = Submodule.span ℂ {1} ∧ fixW e 1 = ⊥ ∧
    fixW e 2 = Submodule.span ℂ {stateT ι ℂ} ∧
    fixW e 3 = Submodule.span ℂ {trans ι ℂ (stateT ι ℂ), Wd e}
```

## The proof of Theorem 8.4, the products in Steps 1 and 2

`d_kmn d^mn_l = 28/3 g_kl`, `W_(3)W = 28/3 T`, `W_(1)W = ⅙ (x₁·x₁)² + 14/3 x₁·x₃`, `T_(-1)T = ¼ (x₁·x₁)² + x₁·x₃`, so `W_(1)W − ⅔ T_(-1)T = 4 x₁·x₃`. A vertex subalgebra that contains `x₁·x₁` and `x₁·x₃` contains all `x_p·x_q`.

```lean
-- Lift.lean
theorem contraction_J (i j : ι) :
    ∑ m, ∑ n, dJ e i m n * dJ e j m n = if i = j then 28 / 3 else 0
```

```lean
-- Chiral.lean
theorem step_one : nprod 3 (Wd e) (Wd e) = (28 / 3 : ℂ) • stateT ι ℂ ∧
    nprod 1 (Wd e) (Wd e) = (6⁻¹ : ℂ) • dot ι ℂ 0 0 ^ 2 + (14 / 3 : ℂ) • dot ι ℂ 2 0 ∧
    nprod (-1) (stateT ι ℂ) (stateT ι ℂ) = (4⁻¹ : ℂ) • dot ι ℂ 0 0 ^ 2 + dot ι ℂ 2 0 ∧
    nprod 1 (Wd e) (Wd e) - (2 / 3 : ℂ) • nprod (-1) (stateT ι ℂ) (stateT ι ℂ) =
      (4 : ℂ) • dot ι ℂ 2 0
```

```lean
-- Generation.lean
theorem nprod_difference [CharZero k] {d : ι → ι → ι → k} (h1 : ∀ i j l, d i j l = d j i l)
    (h2 : ∀ i j l, d i j l = d i l j) [DecidableEq ι] {c : k}
    (hC : ∀ i j, ∑ m, ∑ n, d i m n * d j m n = if i = j then c else 0)
    (hE : ∑ l, (∑ i, ∑ j, d l i j • (X (i, 0) * X (j, 0) : Fock ι k)) ^ 2 =
      (2 / 3 : k) • dot ι k 0 0 ^ 2) :
    nprod 1 (cubicState d) (cubicState d) - (2 / 3 : k) • nprod (-1) (stateT ι k) (stateT ι k) =
      (c / 2 - 2 / 3) • dot ι k 2 0

theorem dot_mem [CharZero k] (U : Submodule k (Fock ι k)) (h0 : dot ι k 0 0 ∈ U)
    (hT : ∀ v ∈ U, nprod 0 (dot ι k 0 0) v ∈ U) (hQ : ∀ v ∈ U, nprod 1 (dot ι k 2 0) v ∈ U)
    (p q : ℕ) : dot ι k p q ∈ U
```

## Remark 8.3 (Low weights, and a comparison with `W₃`)

The graded dimensions of `H_V^{F₄}` in weights 0 to 5 are 1, 0, 1, 2, 4, 6. An algebra strongly generated by `T` and `W_d` has in weight 4 at most the states `T_(-1)T`, `∂²T`, `∂W_d`. The fourth state is `x₁ · x₃`, and so `⟨W_d⟩` is not a quotient of Zamolodchikov's `W₃` algebra. — The `W₃` algebra is not defined; proved is that `⟨W_d⟩` is not strongly generated by `T` and `W_d`.

```lean
-- LowWeights.lean
theorem graded_dims : Module.finrank ℂ (fixW e 0) = 1 ∧ Module.finrank ℂ (fixW e 1) = 0 ∧
    Module.finrank ℂ (fixW e 2) = 1 ∧ Module.finrank ℂ (fixW e 3) = 2 ∧
    Module.finrank ℂ (fixW e 4) = 4 ∧ Module.finrank ℂ (fixW e 5) = 6
```

```lean
-- LowStates.lean
noncomputable def strongSpan (S : Set (Fock ι k)) : Submodule k (Fock ι k) :=
  sInf {P | 1 ∈ P ∧ ∀ u ∈ S, ∀ n : ℕ, ∀ v ∈ P, nprod (-1) ((trans ι k)^[n] u) v ∈ P}

theorem strong_weight_four [CharZero k] {W : Fock ι k} (hW : IsWeightedHomogeneous wt W 3)
    {v : Fock ι k} (hv : v ∈ strongSpan {stateT ι k, W}) (hv4 : IsWeightedHomogeneous wt v 4) :
    v ∈ Submodule.span k {nprod (-1) (stateT ι k) (stateT ι k),
      trans ι k (trans ι k (stateT ι k)), trans ι k W}

theorem not_strongly_generated : dot ι ℂ 2 0 ∈ fixW e 4 ∧
    dot ι ℂ 2 0 ∉ strongSpan {stateT ι ℂ, Wd e} ∧ strongSpan {stateT ι ℂ, Wd e} ≠ fixF e
```

## Remark 8.4 (The other division algebras)

The proof works for `J₃(𝕂)` with `𝕂 = ℝ, ℂ, ℍ`. With `ν = dim 𝕂` the rank is `3ν + 2`, `C = ν + 4/3`, and `W_(1)W − ⅔ T_(-1)T = (ν/2) x₁ · x₃`. So `W_d` generates the fixed algebra of `Aut(J₃(𝕂))`, at central charge 5, 8, 14 and 26. For the diagonal matrices, `ν = 0`, the right-hand side vanishes. — `hermModel S` is the traceless part of `J₃(𝕂)` in the library `EiconalAlgebra`.

```lean
-- Eiconal.lean
noncomputable def dE (E : EiconalAlgebra ℝ V) (b : Basis ι ℝ V) (i j l : ι) : ℝ :=
  2 * E.c (b i) (b j) (b l)

def Orthon (E : EiconalAlgebra ℝ V) (b : Basis ι ℝ V) : Prop :=
  ∀ i j, E.B (b i) (b j) = if i = j then 1 else 0

def autMat (E : EiconalAlgebra ℝ V) (b : Basis ι ℝ V) : Set (Matrix ι ι ℝ) :=
  {g | ∃ φ : V ≃ₗ[ℝ] V, (∀ x y, φ (E.mul x y) = E.mul (φ x) (φ y)) ∧
    g = LinearMap.toMatrix b b φ.toLinearMap}

-- assumes [FiniteDimensional ℝ V]; hb : Orthon E b
theorem nprod_three_eiconal (hρ : E.rho hb.nondegenerate = 0) :
    nprod 3 (cubicState (dE E b)) (cubicState (dE E b)) =
      (((Fintype.card ι : ℝ) + 2) / 3) • stateT ι ℝ

-- assumes [FiniteDimensional ℝ V]; hb : Orthon E b
theorem nprod_difference_eiconal (hρ : E.rho hb.nondegenerate = 0) :
    nprod 1 (cubicState (dE E b)) (cubicState (dE E b)) -
        (2 / 3 : ℝ) • nprod (-1) (stateT ι ℝ) (stateT ι ℝ) =
      (((Fintype.card ι : ℝ) - 2) / 6) • dot ι ℝ 2 0

-- assumes [FiniteDimensional ℝ V]
theorem generated_eq_fixed_eiconal (hb : Orthon E b) (hρ : E.rho hb.nondegenerate = 0)
    (hn : 2 < Fintype.card ι) :
    generated {cubicState (dE E b)} = fixedBy (autMat E b)
```

```lean
-- DivisionAlgebras.lean
theorem exists_orthon {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (E : EiconalAlgebra ℝ V) (h : ∀ x ≠ 0, 0 < E.B x x) :
    ∃ b : Basis (Fin (finrank ℝ V)) ℝ V, Orthon E b

-- assumes [FiniteDimensional ℝ C]
theorem other_algebras [Nontrivial C] {b : Basis ι ℝ (ℝ × ℝ × C × C × C)}
    (hb : Orthon (hermModel S) b) (hn : S.n.Nondegenerate) :
    let W : Fock ι ℂ := cx (cubicState (dE (hermModel S) b))
    let ν : ℂ := (finrank ℝ C : ℂ)
    Fintype.card ι = 3 * finrank ℝ C + 2 ∧
      nprod 3 (stateT ι ℂ) (stateT ι ℂ) = ((3 * ν + 2) / 2) • 1 ∧
      nprod 3 W W = (ν + 4 / 3) • stateT ι ℂ ∧
      nprod 1 W W - (2 / 3 : ℂ) • nprod (-1) (stateT ι ℂ) (stateT ι ℂ) = (ν / 2) • dot ι ℂ 2 0 ∧
      generated {W} = fixedBy (cxMat (autMat (hermModel S) b))

theorem four_algebras :
    ((∀ x ≠ 0, 0 < (compOne ℝ).n x x) ∧ finrank ℝ ℝ = 1) ∧
    ((∀ x ≠ 0, 0 < (compTwo ℝ).n x x) ∧ finrank ℝ (ℝ × ℝ) = 2) ∧
    ((∀ x ≠ 0, 0 < (compFour ℝ).n x x) ∧ finrank ℝ ℍ[ℝ] = 4) ∧
    ((∀ x ≠ 0, 0 < (compEight ℝ).n x x) ∧ finrank ℝ (Oct ℝ) = 8)

-- assumes [FiniteDimensional ℝ V]
theorem autMat_eq_jordan {b : Basis ι ℝ V} (hB : E.B.Nondegenerate) (hρ : E.rho hB = 0) :
    autMat E b = {g | ∃ ψ : E.J ≃ₗ[ℝ] E.J, (∀ z w, ψ (z * w) = ψ z * ψ w) ∧
      ∀ i j, g i j = b.repr (ψ (J.ofV E (b j))).im i}

noncomputable def compZero : SymComp ℝ PUnit where
  n := 0
  P := 0
  symm _ _ := rfl
  cyc _ _ _ := rfl
  left _ _ := rfl
  right _ _ := rfl

theorem diagonal_case {b : Basis ι ℝ (ℝ × ℝ × PUnit × PUnit × PUnit)}
    (hb : Orthon (hermModel compZero) b) : Fintype.card ι = 2 ∧
      nprod 1 (cubicState (dE (hermModel compZero) b)) (cubicState (dE (hermModel compZero) b)) =
        (2 / 3 : ℝ) • nprod (-1) (stateT ι ℝ) (stateT ι ℝ)
```

## Theorem 9.1 (Arakawa–Kawasetsu sibling for `E₆`), only the arithmetic

`k = −12/6 − 1 = −3`, `c_{−3}(E₆) = (−3)·78/(−3 + 12) = −26 = −2·12 − 2`. The vertex algebra `L_{−3}(𝔢₆)` is quasi-lisse. — The last sentence, which is the theorem of Arakawa and Kawasetsu, is not proved.

```lean
-- Numbers.lean
theorem sibling_E6 : (-12 / 6 - 1 : ℚ) = -3 ∧ sugawara 78 12 (-3) = -26 ∧
    (-2 * 12 - 2 : ℚ) = -26
```

## Remark 9.1 (`F₄` at the Deligne level), only the arithmetic

`k = −9/6 − 1 = −5/2`, `c = −2·9 − 2 = −20`, and `c_{−3}(F₄) = −26`.

```lean
-- Numbers.lean
theorem sibling_F4 : (-9 / 6 - 1 : ℚ) = -5 / 2 ∧ sugawara 52 9 (-5 / 2) = -20 ∧
    (-2 * 9 - 2 : ℚ) = -20 ∧ sugawara 52 9 (-3) = -26
```

## Sections 8.6 and 9.2, the numbers

`c(L₃(𝔣₄)) = 13` is the central charge of 26 free fermions. In Section 9.2: `c = −26 = −12 · 13/6` and `k = −3 = −½ · 6`.

```lean
-- Numbers.lean
theorem sugawara_fermions : sugawara 52 9 3 = 13

theorem bridge_E6 : (-26 : ℚ) = -12 * (13 / 6) ∧ (-3 : ℚ) = -(1 / 2) * 6
```
