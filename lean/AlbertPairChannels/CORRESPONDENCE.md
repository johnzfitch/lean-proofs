# Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`albert-pair-channels`](https://github.com/johnzfitch/albert-pair-channels). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Definitions 2.1 and 2.2

`J = H₃(𝕆)` with the product `x∘y = (xy + yx)/2`, the trace, the cubic norm `N`, the adjoint `x#`, the cross product, `L_x`, `P(x) = 2L_x² - L_{x²}`; `F₄ = Aut(J)`; the open cone `Ω`; the square root and the exponential of `J`; the structure group `Str(J)`, the subgroup `Str₊(J)` that preserves the cone, which is the path component of the unit, and its positive character `χ` with `N(gx) = χ(g) N(x)`; the traceless module `V`, the product `x*y = π₀(x∘y)`; the Lie algebra of the derivations and the structure algebra.

```lean
-- Basic.lean
def J : Type := H3 .O

def mat (x : J) : Matrix (Fin 3) (Fin 3) Oct := Subtype.val (p := fun y => y ∈ H3 .O) x
```

```lean
-- Norm.lean
noncomputable def tr : J →ₗ[ℝ] ℝ := dgL 0 + dgL 1 + dgL 2

noncomputable def nrm (x : J) : ℝ := x.dg 0 * x.dg 1 * x.dg 2 - x.dg 0 * Oct.normSq (x.en 0) -
  x.dg 1 * Oct.normSq (x.en 1) - x.dg 2 * Oct.normSq (x.en 2) +
  2 * ((x.en 0 * x.en 1) * x.en 2).re

noncomputable def sharp (x : J) : J :=
  mk (fun k => x.dg (k + 1) * x.dg (k + 2) - Oct.normSq (x.en k))
    fun k => star (x.en (k + 1) * x.en (k + 2)) - x.dg k • x.en k

noncomputable def cross (x y : J) : J := sharp (x + y) - sharp x - sharp y

noncomputable def L : J →ₗ[ℝ] J →ₗ[ℝ] J := LinearMap.mul ℝ J

noncomputable def P (x : J) : J →ₗ[ℝ] J := (2 : ℝ) • (L x ∘ₗ L x) - L (x * x)
```

```lean
-- Automorphisms.lean
def F4 : Subgroup (J ≃ₗ[ℝ] J) where
  carrier := {g | ∀ x y, g (x * y) = g x * g y}
  mul_mem' {f g} hf hg x y := by
    change f (g (x * y)) = f (g x) * f (g y)
    rw [hg, hf]
  one_mem' _ _ := rfl
  inv_mem' {g} hg x y := by
    change g.symm (x * y) = g.symm x * g.symm y
    rw [LinearEquiv.symm_apply_eq, hg, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
```

```lean
-- Cone.lean
def Om : Set J := {x | ∀ y : J, y ≠ 0 → 0 < ⟪x * y, y⟫}

noncomputable def sqrtJ : J → J := fc Real.sqrt
```

```lean
-- ConeExp.lean
noncomputable def expJ : J → J := fc Real.exp

theorem Om_eq_interior : Om = interior (Set.range fun y : J => y * y)
```

```lean
-- Polar.lean
def Str : Subgroup (J ≃ₗ[ℝ] J) where
  carrier := {g | ∀ x, P (g x) = g.toLinearMap * P x * adjoint g.toLinearMap}
  one_mem' x := by rw [toLin_one, adj_one, one_mul, mul_one, LinearEquiv.coe_one, id_eq]
  mul_mem' {g h} hg hh x := by
    rw [toLin_mul, adj_mul, LinearEquiv.mul_apply, hg, hh]
    simp only [mul_assoc]
  inv_mem' {g} hg x := by
    have h1 := toLin_inv_mul g
    have h2 : adjoint g.toLinearMap * adjoint g⁻¹.toLinearMap = 1 := by
      rw [← adj_mul, h1, adj_one]
    have h3 := hg (g⁻¹ x)
    rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq] at h3
    rw [h3]
    calc P (g⁻¹ x) = (g⁻¹.toLinearMap * g.toLinearMap) * P (g⁻¹ x) *
          (adjoint g.toLinearMap * adjoint g⁻¹.toLinearMap) := by rw [h1, h2, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]

def StrP : Subgroup (J ≃ₗ[ℝ] J) where
  carrier := {g | g ∈ Str ∧ ∀ x, g x ∈ Om ↔ x ∈ Om}
  one_mem' := ⟨Str.one_mem, fun _ => Iff.rfl⟩
  mul_mem' hg hh := ⟨Str.mul_mem hg.1 hh.1, fun x => (hg.2 _).trans (hh.2 x)⟩
  inv_mem' {g} hg := ⟨Str.inv_mem hg.1, fun x => by
    rw [← hg.2]; rw [show g (g⁻¹ x) = x from g.apply_symm_apply x]⟩
```

```lean
-- Traceless.lean
noncomputable def V : Submodule ℝ J := LinearMap.ker tr

noncomputable def pi0 : J →ₗ[ℝ] V where
  toFun z := ⟨z - (tr z / 3) • (1 : J), by
    rw [mem_V, map_sub, map_smul, tr_one, smul_eq_mul]; ring⟩
  map_add' x y := Subtype.ext (by
    change x + y - (tr (x + y) / 3) • (1 : J) =
      x - (tr x / 3) • (1 : J) + (y - (tr y / 3) • (1 : J))
    rw [map_add]; module)
  map_smul' r x := Subtype.ext (by
    change r • x - (tr (r • x) / 3) • (1 : J) = r • (x - (tr x / 3) • (1 : J))
    rw [map_smul, smul_eq_mul]; module)

noncomputable def vm : V →ₗ[ℝ] V →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (fun x y => pi0 ((x : J) * (y : J)))
    (fun x y z => by rw [Submodule.coe_add, add_mul, map_add])
    (fun r x y => by rw [Submodule.coe_smul, smul_mul_assoc, map_smul])
    (fun x y z => by rw [Submodule.coe_add, mul_add, map_add])
    (fun r x y => by rw [Submodule.coe_smul, mul_smul_comm, map_smul])
```

```lean
-- Derivations.lean
noncomputable abbrev DerJ : LieSubalgebra ℝ (Module.End ℝ J) := EiconalAlgebra.Der ℝ J

noncomputable def br : J →ₗ[ℝ] J →ₗ[ℝ] Module.End ℝ J :=
  LinearMap.mk₂ ℝ (fun x y => L x ∘ₗ L y - L y ∘ₗ L x)
    (fun x y z => by rw [map_add, LinearMap.add_comp, LinearMap.comp_add]; abel)
    (fun r x y => by rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, smul_sub])
    (fun x y z => by rw [map_add, LinearMap.add_comp, LinearMap.comp_add]; abel)
    (fun r x y => by rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, smul_sub])
```

```lean
-- StructureAlgebra.lean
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
```

```lean
-- StructureGroup.lean
theorem StrP.nrm_eq {g : J ≃ₗ[ℝ] J} (hg : g ∈ StrP) :
    0 < nrm (g 1) ∧ ∀ x, nrm (g x) = nrm (g 1) * nrm x

noncomputable def chiN : StrP →* {r : ℝ // 0 < r} where
  toFun g := ⟨nrm (g.1 1), (StrP.nrm_eq g.2).1⟩
  map_one' := Subtype.ext nrm_one
  map_mul' g h := Subtype.ext ((StrP.nrm_eq g.2).2 (h.1 1))

theorem Str_eq (g : J ≃ₗ[ℝ] J) :
    g ∈ Str ↔ g ∈ StrP ∨ ∃ h ∈ StrP, ∀ x, g x = -h x

theorem StrP_component (g : J ≃ₗ[ℝ] J) :
    g ∈ StrP ↔ JoinedIn setStr 1 (toC g.toLinearMap)
```

## Proposition 2.3 (Normalization identities)

`x#∘x = N(x)e`, `x## = N(x)x`, `⟨x#, x⟩ = 3N(x)`, `⟨x, x×v⟩ = 2⟨x#, v⟩`, `P(P(x)y) = P(x)P(y)P(x)`, `N(P(x)y) = N(x)²N(y)`, the Gram matrix `diag(1,1,1,2·I₂₄)`, the Newton identity for `N`, the formula for `x#`, and `tr x# = σ₂(x)`.

```lean
-- Identities.lean
theorem sharp_mul_self (x : J) : sharp x * x = nrm x • (1 : J)

theorem inner_sharp_self (x : J) : inner ℝ (sharp x) x = 3 * nrm x

theorem inner_cross_self (x v : J) : inner ℝ x (cross x v) = 2 * inner ℝ (sharp x) v

theorem newton (x : J) :
    nrm x = (tr x ^ 3 - 3 * tr x * tr (x * x) + 2 * tr (x * (x * x))) / 6

theorem sharp_eq (x : J) : sharp x = x * x - tr x • x + sig x • (1 : J)

theorem tr_sharp (x : J) : tr (sharp x) = sig x
```

```lean
-- Quadratic.lean
theorem sharp_sharp (x : J) : sharp (sharp x) = nrm x • x

theorem fundamental (x y : J) : P (P x y) = P x ∘ₗ P y ∘ₗ P x

theorem nrm_P (x y : J) : nrm (P x y) = nrm x ^ 2 * nrm y

theorem jordan_identity (x y : J) : (x * y) * (x * x) = x * (y * (x * x))
```

```lean
-- Spectra.lean
noncomputable def packB : Module.Basis (Fin 3 ⊕ Fin 3 × (Fin 4 ⊕ Fin 4)) ℝ J :=
  (((Pi.basisFun ℝ (Fin 3)).prod (Pi.basis fun _ : Fin 3 => octB)).map packL.symm).reindex
    ((Equiv.refl _).sumCongr (Equiv.sigmaEquivProd _ _))

theorem gram (i j : Fin 3 ⊕ Fin 3 × (Fin 4 ⊕ Fin 4)) : inner ℝ (packB i) (packB j) =
    if i = j then (if i.isLeft then 1 else 2) else 0
```

## Remark 2.5 (Two normalizations of the cubic form)

`d(x,x,x) = 3N(x)` and the expansion of `N` on `V`.

```lean
-- Traceless.lean
noncomputable def dV (x y z : V) : ℝ := inner ℝ (vm x y) z

theorem d_eq (x y z : V) : dV x y z = 3 * dN (x : J) y z

theorem nrm_add_coe (x y : V) :
    nrm ((x + y : V) : J) - nrm (x : J) - nrm (y : J) = dV x x y + dV x y y
```

## Proposition 2.6 (The shared square)

`Σ_a H_a(π_a r) = r∘r` for `r` in the off-diagonal part, with `H_a(u) = Π⁰_a(u∘u)`.

```lean
-- Frames.lean
noncomputable def peirce0 (p : J) : J →ₗ[ℝ] J := P (1 - p)

noncomputable def peirceHalf (p : J) : J →ₗ[ℝ] J := (4 : ℝ) • (L p - L p ∘ₗ L p)

noncomputable def Eoff (e : Fin 3 → J) : Submodule ℝ J := ⨅ a, LinearMap.ker (peirce1 (e a))

theorem shared_square {e : Fin 3 → J} (he : IsFrame e) {r : J} (hr : r ∈ Eoff e) :
    ∑ a, peirce0 (e a) (peirceHalf (e a) r * peirceHalf (e a) r) = r * r
```

## Proposition 2.7 (The bilinear form is the trace of the cross product)

`tr(x×y) = tr x tr y - ⟨x, y⟩`, so `tr(u×v) = -⟨u, v⟩` on `V`.

```lean
-- Identities.lean
theorem tr_cross (x y : J) : tr (cross x y) = tr x * tr y - inner ℝ x y

theorem tr_cross_of_tr_zero {u v : J} (hu : tr u = 0) :
    tr (cross u v) = -inner ℝ u v
```

## Proposition 2.9 (Identities on the traceless module)

Reconstruction, radial split, gradient, the eikonal reductions, the contractions over an orthonormal basis, and the Peirce triple products.

```lean
-- Traceless.lean
theorem reconstruction (a b : ℝ) (x y : V) :
    (a • (1 : J) + x) * (b • (1 : J) + y) =
      (a * b + inner ℝ x y / 3) • (1 : J) + a • (y : J) + b • (x : J) + vm x y

theorem radial_split (a : ℝ) (x : V) :
    nrm (a • (1 : J) + x) = a ^ 3 - a / 2 * inner ℝ x x + nrm (x : J)

theorem hasGradientAt_nrm (x : V) :
    HasGradientAt (fun x : V => nrm (x : J)) (vm x x) x

theorem d_self (x : V) : dV x x x = 3 * nrm (x : J)

theorem inner_vm_vm (x : V) : inner ℝ (vm x x) (vm x x) = inner ℝ x x ^ 2 / 6

theorem vm_vm_self (x : V) : vm x (vm x x) = (inner ℝ x x / 6 : ℝ) • x

theorem eikonal_polarized (x y z : V) :
    vm (vm x y) z + vm (vm y z) x + vm (vm z x) y =
      (1 / 6 : ℝ) • (inner ℝ x y • z + inner ℝ y z • x + inner ℝ z x • y)
```

```lean
-- Spectra.lean
theorem contraction_one : ∑ i, vm (b i) (b i) = 0

theorem contraction_two (x : V) : ∑ i, vm (b i) (vm x (b i)) = (7 / 3 : ℝ) • x

theorem contraction_three (x y : V) : ∑ i, vm (b i) (vm x (vm y (b i))) = -vm x y

theorem contraction_four (x y : V) : ∑ i, vm (vm x (b i)) (vm y (b i)) = -vm x y
```

```lean
-- Frames.lean
theorem peirce_triple {p u v : J} (hp : IsPrimitive p) (hu : p * u = (1 / 2 : ℝ) • u)
    (hv : p * v = (1 / 2 : ℝ) • v) :
    triple u v p = peirce1 p (u * v) ∧ triple u p v = peirce0 p (u * v)
```

## Proposition 2.10 (Exact operator spectra on the carrier)

The spectra of `L_x` and `P(x)` on `J` from the eigenvalues of `x`, the traces and the determinant, and the characteristic polynomial of `v ↦ x*v` on `V`.

```lean
-- Spectra.lean
structure Scales (f : J →ₗ[ℝ] J) (α β : Fin 3 → ℝ) : Prop where
  diag : ∀ x k, (f x).dg k = α k * x.dg k
  entry : ∀ x k, (f x).en k = β k • x.en k

theorem exists_frame (x : J) :
    ∃ (e : Fin 3 → J) (l : Fin 3 → ℝ), IsFrame e ∧ x = ∑ i, l i • e i

theorem charpoly_L {e : Fin 3 → J} (he : IsFrame e) (l : Fin 3 → ℝ) :
    (L (∑ i, l i • e i)).charpoly =
      (∏ k, (X - C (l k))) * (∏ k, (X - C ((l (k + 1) + l (k + 2)) / 2))) ^ 8

theorem charpoly_P {e : Fin 3 → J} (he : IsFrame e) (l : Fin 3 → ℝ) :
    (P (∑ i, l i • e i)).charpoly =
      (∏ k, (X - C (l k ^ 2))) * (∏ k, (X - C (l (k + 1) * l (k + 2)))) ^ 8

theorem trace_L (x : J) : LinearMap.trace ℝ J (L x) = 9 * tr x

theorem trace_L_cube (x : V) : LinearMap.trace ℝ J (L (x : J) ^ 3) = 0

theorem det_P (x : J) : LinearMap.det (P x) = nrm x ^ 18

theorem charpoly_vm {e : Fin 3 → J} (he : IsFrame e) (l : Fin 3 → ℝ) (x : V)
    (hx : (x : J) = ∑ i, l i • e i) :
    (vm x).charpoly =
      ((X - C √(inner ℝ x x / 6)) * (X + C √(inner ℝ x x / 6))) *
        (∏ k, (X + C (l k / 2))) ^ 8

theorem nrm_eq_trace (x : V) :
    nrm (x : J) = -(1 / 3) * LinearMap.trace ℝ V ((vm x) ^ 3)
```

## Proposition 3.1 (Trilinear maps as the pair centralizer)

For a compact group and a real representation `V`: `Hom_G(V⊗³, V) ≅ End_G(V⊗V)`, a product of matrix algebras over `ℝ`, `ℂ` or `ℍ`; in the multiplicity-free real case the dimension is the number of the constituents.

```lean
-- Centralizer.lean
def multRep (σ : ∀ i, Representation ℝ G (U i)) (m : ι → ℕ) :
    Representation ℝ G (∀ i, Fin (m i) → U i) where
  toFun g := LinearMap.pi fun i => LinearMap.pi fun k =>
    σ i g ∘ₗ LinearMap.proj k ∘ₗ LinearMap.proj i
  map_one' := LinearMap.ext fun x => by ext i k; simp
  map_mul' g h := LinearMap.ext fun x => by ext i k; simp
```

```lean
-- CompactPairs.lean
-- assumes [IsTopologicalGroup G]; [CompactSpace G]; [FiniteDimensional ℝ W]
theorem pair_constituents (ρ : Representation ℝ G W)
    (hρ : ∀ (φ : Module.Dual ℝ W) (x : W), Continuous fun g => φ (ρ g x)) :
    ∃ (n : ℕ) (S : Fin n → Subrepresentation (ρ.tprod ρ)) (m : Fin n → ℕ),
      (∀ i, (S i).toRepresentation.IsIrreducible) ∧
      (∀ i j, i ≠ j → IsEmpty ((S i).toRepresentation.Equiv (S j).toRepresentation)) ∧
      (∀ i, m i ≠ 0) ∧ Nonempty ((ρ.tprod ρ).Equiv (multRep (fun i => (S i).toRepresentation) m)) ∧
      ∀ i, (Nonempty (IntertwiningMap (S i).toRepresentation (S i).toRepresentation ≃ₐ[ℝ] ℝ) ∨
        Nonempty (IntertwiningMap (S i).toRepresentation (S i).toRepresentation ≃ₐ[ℝ] ℂ) ∨
        Nonempty (IntertwiningMap (S i).toRepresentation (S i).toRepresentation ≃ₐ[ℝ] ℍ[ℝ]))

-- assumes [IsTopologicalGroup G]; [CompactSpace G]; [FiniteDimensional ℝ W]
theorem trilinear_centralizer (ρ : Representation ℝ G W)
    (hρ : ∀ (φ : Module.Dual ℝ W) (x : W), Continuous fun g => φ (ρ g x))
    {ι : Type*} [Fintype ι] {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)] (σ : ∀ i, Representation ℝ G (U i)) (m : ι → ℕ)
    (hσ : ∀ i, (σ i).IsIrreducible) (hne : ∀ i j, i ≠ j → IsEmpty ((σ i).Equiv (σ j)))
    (e : (ρ.tprod ρ).Equiv (multRep σ m)) :
    Nonempty (IntertwiningMap ((ρ.tprod ρ).tprod ρ) ρ ≃ₗ[ℝ]
      IntertwiningMap (ρ.tprod ρ) (ρ.tprod ρ)) ∧
    Nonempty (IntertwiningMap (ρ.tprod ρ) (ρ.tprod ρ) ≃ₗ[ℝ]
      ((ρ.tprod ρ).tprod (ρ.tprod ρ)).invariants) ∧
    Nonempty (IntertwiningMap (ρ.tprod ρ) (ρ.tprod ρ) ≃ₐ[ℝ]
      ∀ i, Matrix (Fin (m i)) (Fin (m i)) (IntertwiningMap (σ i) (σ i))) ∧
    Module.finrank ℝ (IntertwiningMap ((ρ.tprod ρ).tprod ρ) ρ) =
      ∑ i, m i ^ 2 * Module.finrank ℝ (IntertwiningMap (σ i) (σ i)) ∧
    ∀ i, Module.finrank ℝ (IntertwiningMap ((σ i).tprod ρ) ρ) =
      m i * Module.finrank ℝ (IntertwiningMap (σ i) (σ i))

-- assumes [IsTopologicalGroup G]; [CompactSpace G]; [FiniteDimensional ℝ W]
theorem trilinear_multiplicity_free (ρ : Representation ℝ G W)
    (hρ : ∀ (φ : Module.Dual ℝ W) (x : W), Continuous fun g => φ (ρ g x))
    {ι : Type*} [Fintype ι] {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)] (σ : ∀ i, Representation ℝ G (U i)) (m : ι → ℕ)
    (hσ : ∀ i, (σ i).IsIrreducible) (hne : ∀ i j, i ≠ j → IsEmpty ((σ i).Equiv (σ j)))
    (e : (ρ.tprod ρ).Equiv (multRep σ m))
    (habs : ∀ i, Module.finrank ℝ (IntertwiningMap (σ i) (σ i)) = 1) :
    Module.finrank ℝ (IntertwiningMap ((ρ.tprod ρ).tprod ρ) ρ) = ∑ i, m i ^ 2 ∧
    ((∀ i, m i = 1) → (∀ i, Module.finrank ℝ (IntertwiningMap ((σ i).tprod ρ) ρ) = 1) ∧
      Module.finrank ℝ (IntertwiningMap ((ρ.tprod ρ).tprod ρ) ρ) = Fintype.card ι)
```

## Theorem 3.2 (The Albert pair decomposition)

`V⊗V = 1 ⊕ 26 ⊕ 52 ⊕ 273 ⊕ 324`, five irreducible, pairwise not isomorphic representations of `F₄`, `Sym²V = 1 ⊕ 26 ⊕ 324`, `Λ²V = 52 ⊕ 273`.

```lean
-- Projectors.lean
noncomputable def Pi1 : Module.End ℝ (V ⊗[ℝ] V) :=
  LinearMap.toSpanSingleton ℝ _ delta ∘ₗ (innerₛₗ ℝ delta)

noncomputable def Pi26 : Module.End ℝ (V ⊗[ℝ] V) := (3 / 28 : ℝ) • (adjoint crossT ∘ₗ crossT)

noncomputable def Pi52 : Module.End ℝ (V ⊗[ℝ] V) := (1 / 9 : ℝ) • (adjoint brT ∘ₗ brT)

noncomputable def Pi273 : Module.End ℝ (V ⊗[ℝ] V) := PiAlt - Pi52

noncomputable def Pi324 : Module.End ℝ (V ⊗[ℝ] V) := PiSym - Pi1 - Pi26

noncomputable def Pr : Fin 5 → Module.End ℝ (V ⊗[ℝ] V) := ![Pi1, Pi26, Pi52, Pi273, Pi324]

theorem trace_Pr (i : Fin 5) : LinearMap.trace ℝ _ (Pr i) = rk i
```

```lean
-- Ledger.lean
noncomputable def rhoV : Representation ℝ F4 V where
  toFun g := (F4.onV g).toLinearEquiv.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable abbrev rhoVV : Representation ℝ F4 (V ⊗[ℝ] V) := rhoV.tprod rhoV

noncomputable def R (i : Fin 5) : Subrepresentation rhoVV := (PrI i).range

noncomputable abbrev rhoR (i : Fin 5) : Representation ℝ F4 (R i).toSubmodule :=
  (R i).toRepresentation

theorem finrank_R (i : Fin 5) : Module.finrank ℝ (R i).toSubmodule = rk i

theorem ledger_isInternal : DirectSum.IsInternal fun i => (R i).toSubmodule

theorem ledger_irreducible (i : Fin 5) : (rhoR i).IsIrreducible

theorem ledger_end (i : Fin 5) : Module.finrank ℝ (IntertwiningMap (rhoR i) (rhoR i)) = 1

theorem ledger_hom_eq_zero {i j : Fin 5} (h : i ≠ j) (f : IntertwiningMap (rhoR i) (rhoR j)) :
    f = 0

theorem ledger_not_iso {i j : Fin 5} (h : i ≠ j) : IsEmpty ((rhoR i).Equiv (rhoR j))

theorem sym_split : Sym2V = (R 0).toSubmodule ⊔ (R 1).toSubmodule ⊔ (R 4).toSubmodule

theorem alt_split : Alt2V = (R 2).toSubmodule ⊔ (R 3).toSubmodule
```

## Corollary 3.4

`dim Hom_{F₄}(1, V⊗³) = 1`; every invariant trilinear form is a multiple of `d_N`, so it is symmetric, and there is no alternating one.

```lean
-- Channels.lean
theorem trilinear_scalar (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hT : ∀ (g : F4) x y z, T (F4.onV g x) (F4.onV g y) (F4.onV g z) = T x y z) :
    ∃ c : ℝ, ∀ x y z, T x y z = c * dN (x : J) y z

theorem finrank_hom_one : Module.finrank ℝ (IntertwiningMap rho1 (rhoVV.tprod rhoV)) = 1

theorem trilinear_symm (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hT : ∀ (g : F4) x y z, T (F4.onV g x) (F4.onV g y) (F4.onV g z) = T x y z) (x y z : V) :
    T x y z = T y x z ∧ T x y z = T y z x

theorem trilinear_alt (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hT : ∀ (g : F4) x y z, T (F4.onV g x) (F4.onV g y) (F4.onV g z) = T x y z)
    (ha : ∀ x y z, T x y z = -T y x z) : T = 0
```

## Corollary 3.5 (Exactly five traceless pair-value channels)

Every `F₄`-equivariant trilinear map `V³ → V` is a combination with unique coefficients of the five channels.

```lean
-- Channels.lean
noncomputable def projR (i : Fin 5) : IntertwiningMap rhoVV (rhoR i) :=
  ⟨(PrI i).toLinearMap.codRestrict (R i).toSubmodule fun θ => ⟨θ, rfl⟩, fun g =>
    LinearMap.ext fun θ => Subtype.ext (IntertwiningMap.isIntertwining _ _ (PrI i) g θ)⟩

noncomputable def AR (i : Fin 5) : IntertwiningMap ((rhoR i).tprod rhoV) rhoV :=
  (homCurry (rhoR i) rhoV rhoV rhoV_ortho).symm (inclR i)

noncomputable def channel (i : Fin 5) (A : IntertwiningMap ((rhoR i).tprod rhoV) rhoV) :
    IntertwiningMap (rhoVV.tprod rhoV) rhoV :=
  ⟨A.toLinearMap ∘ₗ (projR i).toLinearMap.rTensor V, fun g => by
    refine TensorProduct.ext' fun θ z => ?_
    change A (projR i (rhoVV g θ) ⊗ₜ rhoV g z) = rhoV g (A (projR i θ ⊗ₜ z))
    rw [IntertwiningMap.isIntertwining _ _ (projR i)]
    exact IntertwiningMap.isIntertwining _ _ A g (projR i θ ⊗ₜ z)⟩

theorem five_channels (A : ∀ i, IntertwiningMap ((rhoR i).tprod rhoV) rhoV) (hA : ∀ i, A i ≠ 0)
    (Φ : IntertwiningMap (rhoVV.tprod rhoV) rhoV) :
    ∃! c : Fin 5 → ℝ, ∀ x y z : V,
      Φ ((x ⊗ₜ y) ⊗ₜ z) = ∑ i, c i • A i (projR i (x ⊗ₜ y) ⊗ₜ z)

theorem finrank_trilinear : Module.finrank ℝ (IntertwiningMap (rhoVV.tprod rhoV) rhoV) = 5
```

## Corollary 3.6 (Arity does not terminate at three)

The space of the invariant quartic forms on `V` has dimension five; a basis.

```lean
-- Channels.lean
theorem finrank_quartic : Module.finrank ℝ (rhoVV.tprod rhoVV).invariants = 5

theorem quartic_basis (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hT : ∀ (g : F4) x y z w, T (F4.onV g x) (F4.onV g y) (F4.onV g z) (F4.onV g w) = T x y z w) :
    ∃! c : Fin 5 → ℝ, ∀ x y z w,
      T x y z w = ∑ i, c i * ⟪Pr i (x ⊗ₜ y), Pr i (z ⊗ₜ[ℝ] w)⟫
```

## Proposition 3.8 (The single-vector invariant ring is free in degrees two and three)

`ℝ[V]^{F₄} = ℝ[q, N]`, and `q`, `N` are algebraically independent.

```lean
-- InvariantRing.lean
noncomputable def polyV : Subalgebra ℝ (V → ℝ) :=
  Algebra.adjoin ℝ (Set.range fun (l : Module.Dual ℝ V) (x : V) => l x)

noncomputable def invV : Subalgebra ℝ (V → ℝ) where
  carrier := {f | f ∈ polyV ∧ ∀ (g : F4) x, f (F4.onV g x) = f x}
  mul_mem' hf hh := ⟨polyV.mul_mem hf.1 hh.1, fun g x => by
    rw [Pi.mul_apply, hf.2, hh.2, Pi.mul_apply]⟩
  add_mem' hf hh := ⟨polyV.add_mem hf.1 hh.1, fun g x => by
    rw [Pi.add_apply, hf.2, hh.2, Pi.add_apply]⟩
  algebraMap_mem' r := ⟨polyV.algebraMap_mem r, fun _ _ => rfl⟩

noncomputable def qV (x : V) : ℝ := ⟪x, x⟫

noncomputable def nV (x : V) : ℝ := nrm (x : J)

theorem invariant_ring : invV = Algebra.adjoin ℝ {qV, nV} ∧ AlgebraicIndependent ℝ ![qV, nV]
```

## Proposition 3.9 and Appendix B (On the full carrier the trilinear sector is sixteen-dimensional)

`J⊗J = 2·1 ⊕ 3·26 ⊕ 52 ⊕ 273 ⊕ 324`, `End_{F₄}(J⊗J) ≅ M₂ ⊕ M₃ ⊕ ℝ³`, `dim Hom_{F₄}(J⊗³, J) = 16`; the sixteen explicit maps are a basis.

```lean
-- FullCarrier.lean
noncomputable def fullEquiv : rhoJJ.Equiv (multRep rhoR mJJ) :=
  Representation.Equiv.mk (LinearEquiv.ofInjectiveOfFinrankEq allJJ.toLinearMap allJJ_injective (by
    rw [Module.finrank_tensorProduct, finrank_J, Module.finrank_pi_fintype]
    simp only [Module.finrank_pi_fintype, finrank_R, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]
    decide)) allJJ.isIntertwining'

theorem finrank_endJJ : Module.finrank ℝ (IntertwiningMap rhoJJ rhoJJ) = 16

noncomputable def endJJ_algebra : IntertwiningMap rhoJJ rhoJJ ≃ₐ[ℝ]
    ∀ i, Matrix (Fin (mJJ i)) (Fin (mJJ i)) ℝ :=
  ((endCongr fullEquiv).trans (multEnd fun _ _ h f => ledger_hom_eq_zero h f).symm).trans
    (AlgEquiv.piCongrRight fun i => (endR i).mapMatrix)

theorem finrank_trilinear_J :
    Module.finrank ℝ (IntertwiningMap (rhoJJ.tprod rhoJ) rhoJ) = 16

theorem finrank_return_J (i : Fin 5) :
    Module.finrank ℝ (IntertwiningMap ((rhoR i).tprod rhoJ) rhoJ) = mJJ i

abbrev Tri3 : Type := J →ₗ[ℝ] J →ₗ[ℝ] J →ₗ[ℝ] J

def Equi3 : Submodule ℝ Tri3 where
  carrier := {T | ∀ (g : F4) x y z, T (g x) (g y) (g z) = g (T x y z)}
  zero_mem' g x y z := (F4.map_zero g).symm
  add_mem' {S T} hS hT g x y z := by
    change S _ _ _ + T _ _ _ = g (S x y z + T x y z)
    rw [hS, hT, F4.map_add]
  smul_mem' r T hT g x y z := by
    change r • T _ _ _ = g (r • T x y z)
    rw [hT, F4.map_smul]

noncomputable def theta1 (a : Fin 2) : J →ₗ[ℝ] J →ₗ[ℝ] ℝ :=
  TensorProduct.curry (![cEE.toLinearMap, innerₛₗ ℝ delta ∘ₗ cVV.toLinearMap] a)

noncomputable def theta26 (a : Fin 3) : J →ₗ[ℝ] J →ₗ[ℝ] V :=
  TensorProduct.curry (![cEV.toLinearMap, cVE.toLinearMap,
    (e26.symm.toIntertwiningMap.comp ((projR 1).comp cVV)).toLinearMap] a)

noncomputable def ret1 (b : Fin 2) : J →ₗ[ℝ] J :=
  ![(1 / 3 : ℝ) • tr.smulRight (1 : J), V.subtype ∘ₗ pi0] b

noncomputable def ret26 (b : Fin 3) : V →ₗ[ℝ] J →ₗ[ℝ] J :=
  ![LinearMap.mk₂ ℝ (fun θ z => (⟪θ, pi0 z⟫ / 3) • (1 : J))
      (fun x y z => by rw [inner_add_left]; module)
      (fun r x y => by rw [real_inner_smul_left]; module)
      (fun x y z => by rw [map_add, inner_add_right]; module)
      fun r x y => by rw [map_smul, real_inner_smul_right]; module,
    LinearMap.mk₂ ℝ (fun θ z => (tr z / 3) • (θ : J))
      (fun x y z => by rw [Submodule.coe_add]; module)
      (fun r x y => by rw [Submodule.coe_smul]; module)
      (fun x y z => by rw [map_add]; module)
      fun r x y => by rw [map_smul, smul_eq_mul]; module,
    LinearMap.mk₂ ℝ (fun θ z => (crossT (θ ⊗ₜ pi0 z) : J))
      (fun x y z => by rw [add_tmul, map_add]; rfl)
      (fun r x y => by rw [← smul_tmul', map_smul]; rfl)
      (fun x y z => by rw [map_add, tmul_add, map_add]; rfl)
      fun r x y => by rw [map_smul, tmul_smul, map_smul]; rfl] b

noncomputable def chan (i : Fin 5) (x y z : V) : V := AR i (projR i (x ⊗ₜ y) ⊗ₜ z)

abbrev Idx16 : Type := (Fin 2 × Fin 2) ⊕ (Fin 3 × Fin 3) ⊕ Fin 3

noncomputable def sixteen : Idx16 → Tri3
  | .inl (a, b) => (theta1 a).compr₂ (LinearMap.toSpanSingleton ℝ (J →ₗ[ℝ] J) (ret1 b))
  | .inr (.inl (a, b)) => (theta26 a).compr₂ (ret26 b)
  | .inr (.inr i) => (TensorProduct.curry cVV.toLinearMap).compr₂ (ret3 (![2, 3, 4] i))

theorem sixteen_basis : ∃ b : Module.Basis Idx16 ℝ Equi3, ∀ k, (b k : Tri3) = sixteen k
```

## Proposition 3.12 (Four counts on two carriers)

`dim Hom(V⊗³, V) = 5` and `dim Hom(J⊗³, J) = 16` for `F₄`, `181` and `360` for the pointwise stabilizer `H` of a frame, with the tables of the constituents.

```lean
-- FrameBundle.lean
def FrameAut : Subgroup F4 where
  carrier := {g | ∀ i, g (E i) = E i}
  one_mem' _ := rfl
  mul_mem' {g h} hg hh i := by rw [F4.mul_apply, hh i, hg i]
  inv_mem' {g} hg i := F4.injective g (by rw [F4.apply_inv, hg i])
```

```lean
-- FrameTable.lean
inductive Ty
  | one
  | adj
  | oct (k : Fin 3)
  | sym (k : Fin 3)
  | mix (k : Fin 3)
  deriving DecidableEq, Fintype

def TyU : Ty → Type
  | .one => ℝ
  | .adj => derFrS.toSubmodule
  | .oct k => Oc k
  | .sym k => (P3 k).range.toSubmodule
  | .mix k => (Q2 k).range.toSubmodule

noncomputable def sigT : ∀ t, Representation ℝ FrameAut (TyU t)
  | .one => rho0
  | .adj => rhoF
  | .oct k => rhoE k
  | .sym k => (P3 k).range.toRepresentation
  | .mix k => (Q2 k).range.toRepresentation

theorem finrank_TyU : ∀ t, Module.finrank ℝ (TyU t) = dT t

theorem sigT_real : ∀ t, IsReal (sigT t)

theorem sigT_irreducible (t : Ty) : (sigT t).IsIrreducible

theorem sigT_not_iso {s t : Ty} (h : s ≠ t) : IsEmpty ((sigT s).Equiv (sigT t))
```

```lean
-- FrameCounts.lean
def HasTable {A : Type*} [AddCommGroup A] [Module ℝ A] (ρ : Representation ℝ FrameAut A)
    (m : Ty → ℕ) : Prop := Nonempty (ρ.Equiv (multRep sigT m))

def tab (a b c d e : ℕ) : Ty → ℕ
  | .one => a
  | .adj => b
  | .oct _ => c
  | .sym _ => d
  | .mix _ => e

theorem table_J : HasTable (resH rhoJ) (tab 3 0 1 0 0)

theorem table_V : HasTable (resH rhoV) (tab 2 0 1 0 0)

theorem table_JJ : HasTable (resH rhoJJ) (tab 12 3 8 1 2)

theorem table_VV : HasTable (resH rhoVV) (tab 7 3 6 1 2)

theorem finrank_table {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    {a : Representation ℝ FrameAut A} {b : Representation ℝ FrameAut B} {m n : Ty → ℕ}
    (ha : HasTable a m) (hb : HasTable b n) :
    Module.finrank ℝ (IntertwiningMap a b) = ∑ t, m t * n t

theorem frame_ladder :
    Module.finrank ℝ (IntertwiningMap (resH (rhoVV.tprod rhoV)) (resH rhoV)) = 181 ∧
    Module.finrank ℝ (IntertwiningMap (resH (rhoJJ.tprod rhoJ)) (resH rhoJ)) = 360
```

## Proposition 4.1 (The structure algebra as an F₄-module)

`str(J) = ℝI ⊕ L(V) ⊕ Der(J) ≅ 1 ⊕ 26 ⊕ 52`, of dimension `79`, with the reduced algebra of dimension `78`; the decomposition of an element is unique; there is no equivariant map from `273` or `324` to it.

```lean
-- StructureAlgebra.lean
theorem strJ_unique (A : Module.End ℝ J) :
    A ∈ strJ ↔ ∃! p : ℝ × V × DerJ, A = p.1 • LinearMap.id + L (p.2.1 : J) + p.2.2.1

theorem finrank_strJ : Module.finrank ℝ strJ = 79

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

theorem mem_redStr {A : Module.End ℝ J} :
    A ∈ redStr ↔ A ∈ strJ ∧ LinearMap.trace ℝ J A = 0

theorem strJ_eq : strJ.toSubmodule = Submodule.span ℝ {LinearMap.id} ⊔ redStr.toSubmodule ∧
    Disjoint (Submodule.span ℝ {(LinearMap.id : Module.End ℝ J)}) redStr.toSubmodule

theorem finrank_redStr : Module.finrank ℝ redStr = 78

theorem no_equivariant_transport : (∀ f : IntertwiningMap (rhoR 3) rhoS, f = 0) ∧
    ∀ f : IntertwiningMap (rhoR 4) rhoS, f = 0
```

## Lemma 4.2 (The multiplication trace at general rank)

For a simple Euclidean Jordan algebra of rank `r ≥ 2` with Peirce dimension `d`: `dim J = r + d r(r-1)/2` and `tr(L_x L_y) = (1 + d(r-2)/4)⟨x, y⟩ + (d/4) tr x tr y`. In Lean `J` is a Euclidean Jordan algebra of the library `GibbsChart` with the trace form as inner product, `r = rank J`, and `d = finrank ℝ (F.blk k l)` for a frame `F` with two members `k ≠ l`; such a frame exists exactly when `r ≥ 2`, and `finrank_blk_eq_of_isSimple` says that `d` does not depend on the frame and the pair. `trace_L_sq_diag` is the trace of `L_x²` in a frame of `x`, in every Euclidean Jordan algebra. For `H₃(𝕆)`, with `r = 3` and `d = 8`, the formula is `tr(L_x L_y) = 3⟨x, y⟩ + 2 tr x tr y`: `trace_L_mul_L` is this for the `J` of this library, and `albert_trace_L_mul_L` for the model `GibbsChart.Albert`.

```lean
-- GeneralTrace.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem trace_mult [LinearOrder ι] (F : Frame J ι) (m : ι → ι → ℝ) :
    LinearMap.trace ℝ J (F.mult m) =
      ∑ i, m i i + ∑ p : Pair ι, finrank ℝ (F.blk p.1.1 p.1.2) * m p.1.1 p.1.2

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem trace_L_sq_diag [LinearOrder ι] (F : Frame J ι) (a : ι → ℝ) :
    LinearMap.trace ℝ J (L (F.diag a) ∘ₗ L (F.diag a)) = ∑ i, a i ^ 2 +
      ∑ p : Pair ι, finrank ℝ (F.blk p.1.1 p.1.2) * ((a p.1.1 + a p.1.2) / 2) ^ 2

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem finrank_eq_of_isSimple (h : IsSimple J) (F : Frame J ι) {k l : ι} (hkl : k ≠ l) :
    finrank ℝ J = rank J + (rank J).choose 2 * finrank ℝ (F.blk k l)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem finrank_blk_eq_of_isSimple {κ : Type*} [Fintype κ] (h : IsSimple J) (F : Frame J ι)
    (G : Frame J κ) {k l : ι} (hkl : k ≠ l) {i j : κ} (hij : i ≠ j) :
    finrank ℝ (G.blk i j) = finrank ℝ (F.blk k l)

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem trace_L_mul_L_eja (h : IsSimple J) (F : Frame J ι) {k l : ι} (hkl : k ≠ l) (x y : J) :
    LinearMap.trace ℝ J (L x ∘ₗ L y) =
      (1 + finrank ℝ (F.blk k l) * ((rank J : ℝ) - 2) / 4) * ⟪x, y⟫_ℝ +
        (finrank ℝ (F.blk k l) : ℝ) / 4 * (tr x * tr y)

theorem albert_trace_L_mul_L (x y : Albert) :
    LinearMap.trace ℝ Albert (L x ∘ₗ L y) = 3 * ⟪x, y⟫_ℝ + 2 * (tr x * tr y) ∧
    (tr x = 0 → tr y = 0 → LinearMap.trace ℝ Albert (L x ∘ₗ L y) = 3 * ⟪x, y⟫_ℝ)
```

```lean
-- Derivations.lean
theorem trace_L_mul_L (x y : J) :
    LinearMap.trace ℝ J (L x ∘ₗ L y) = 3 * ⟪x, y⟫ + 2 * tr x * tr y
```

## Theorem 4.3 (The bracket is the moment map and 273 is its kernel)

The moment map `μ : V⊗V → Der(J)`, `⟨μ(u⊗v), D⟩ = ⟨Du, v⟩`, is `-β/3` for the bracket `β(u⊗v) = [L_u, L_v]`; `μμ* = 1`, `ββ* = 9`, `CC* = 28/3`; the kernel on `Λ²V` is the constituent `273`.

```lean
-- Projectors.lean
noncomputable def brT : V ⊗[ℝ] V →ₗ[ℝ] DerJ :=
  TensorProduct.lift (LinearMap.mk₂ ℝ (fun x y : V => (⟨br (x : J) y, br_mem_DerJ _ _⟩ : DerJ))
    (fun x y z => Subtype.ext (by simp)) (fun r x y => Subtype.ext (by simp))
    (fun x y z => Subtype.ext (by simp)) fun r x y => Subtype.ext (by simp))

noncomputable def crossT : V ⊗[ℝ] V →ₗ[ℝ] V :=
  TensorProduct.lift ((crossL.compl₁₂ V.subtype V.subtype).compr₂ pi0)

noncomputable def moment : V ⊗[ℝ] V →ₗ[ℝ] DerJ :=
  adjoint (-(1 / 3 : ℝ) • adjoint brT)

theorem inner_moment (u v : V) (D : DerJ) :
    ⟪moment (u ⊗ₜ v), D⟫ = ⟪D.1 (u : J), (v : J)⟫

theorem moment_unique (m : V ⊗[ℝ] V →ₗ[ℝ] DerJ)
    (h : ∀ (u v : V) (D : DerJ), ⟪m (u ⊗ₜ v), D⟫ = ⟪D.1 (u : J), (v : J)⟫) : m = moment

theorem moment_eq : moment = -(1 / 3 : ℝ) • brT

theorem moment_adjoint : moment ∘ₗ adjoint moment = LinearMap.id

theorem brT_adjoint : brT ∘ₗ adjoint brT = (9 : ℝ) • LinearMap.id

theorem crossT_adjoint : crossT ∘ₗ adjoint crossT = (28 / 3 : ℝ) • LinearMap.id

theorem ker_moment : LinearMap.ker moment = LinearMap.ker brT
```

```lean
-- Ledger.lean
theorem ker_brT : (R 3).toSubmodule = Alt2V ⊓ LinearMap.ker brT ∧
    (R 3).toSubmodule = Alt2V ⊓ LinearMap.ker moment
```

## Theorem 4.5 (The type ledger)

Every constituent has a value return `R⊗V → V`, unique up to scale; `1`, `26`, `52` have one transport map into `str(J)` each, up to scale, and `273`, `324` have none; `1 ⊕ 26 ⊕ 52 ≅ str(J)`.

```lean
-- StructureAlgebra.lean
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

theorem transport_maps :
    (B1I ≠ 0 ∧ ∀ f : IntertwiningMap (rhoR 0) rhoS, ∃ c : ℝ, f = c • B1I) ∧
    (B26I ≠ 0 ∧ ∀ f : IntertwiningMap (rhoR 1) rhoS, ∃ c : ℝ, f = c • B26I) ∧
    (B52I ≠ 0 ∧ ∀ f : IntertwiningMap (rhoR 2) rhoS, ∃ c : ℝ, f = c • B52I) ∧
    (∀ θ, ∃ r : ℝ, (B1I θ).1 = r • LinearMap.id) ∧ (∀ θ, ∃ u : V, (B26I θ).1 = L (u : J)) ∧
    ∀ θ, (B52I θ).1 ∈ DerJ

theorem finrank_hom_str (i : Fin 5) :
    Module.finrank ℝ (IntertwiningMap (rhoR i) rhoS) = mS i

theorem type_ledger :
    (∀ i, Module.finrank ℝ (IntertwiningMap ((rhoR i).tprod rhoV) rhoV) = 1) ∧
    (∀ i, Module.finrank ℝ (IntertwiningMap (rhoR i) rhoS) = ![1, 1, 1, 0, 0] i) ∧
    Nonempty (rhoS.Equiv (multRep rhoR ![1, 1, 1, 0, 0]))
```

## Proposition 4.6 (How much the obstruction depends on the group)

`dim Hom(V⊗V, str(J))` is `3` for `F₄`, `19` for the stabilizer `K` of a primitive idempotent, `60` for the stabilizer `H` of a frame; the constituents `273` and `324` have the shares `0, 0`, then `4, 5`, then `17, 21`.

```lean
-- StructureAlgebra.lean
theorem finrank_homVV_str : Module.finrank ℝ (IntertwiningMap rhoVV rhoS) = 3
```

```lean
-- FaceTypes.lean
noncomputable abbrev KF : Subgroup F4 := stF (E 2)

noncomputable abbrev resK {A : Type*} [AddCommGroup A] [Module ℝ A] (ρ : Representation ℝ F4 A) :
    Representation ℝ KF A := ρ.comp KF.subtype

noncomputable def WS : Subrepresentation (resK rhoJ) where
  toSubmodule := W0 (E 2)
  apply_mem_toSubmodule g x hx := (stF_mem g.2).2.1 x hx

noncomputable def HS : Subrepresentation (resK rhoJ) where
  toSubmodule := Jh (E 2)
  apply_mem_toSubmodule g x hx := (stF_mem g.2).2.2 x hx

noncomputable def DS : Subrepresentation (resK rhoD) where
  toSubmodule := (derStab (E 2)).toSubmodule
  apply_mem_toSubmodule g D hD := by
    change g.1 (D.1 (g.1⁻¹ (E 2))) = 0
    rw [show g.1⁻¹ (E 2) = E 2 from inv_mem g.2, show D.1 (E 2) = 0 from hD, F4.map_zero]
```

```lean
-- FaceCounts.lean
inductive TK
  | one
  | vec
  | spin
  | adj
  deriving DecidableEq

def TKU : TK → Type
  | .one => ℝ
  | .vec => WS.toSubmodule
  | .spin => HS.toSubmodule
  | .adj => DS.toSubmodule

noncomputable def sigK : ∀ t, Representation ℝ KF (TKU t)
  | .one => tau1
  | .vec => tau9
  | .spin => tau16
  | .adj => tau36

theorem finrank_TKU : ∀ t, Module.finrank ℝ (TKU t) = dK t

theorem sigK_real : ∀ t, IsReal (sigK t)

theorem sigK_irreducible (t : TK) : (sigK t).IsIrreducible

theorem sigK_hom_zero {s t : TK} (h : s ≠ t) (f : IntertwiningMap (sigK s) (sigK t)) : f = 0

def n3 : TK → TK → TK → ℕ
  | .one, t, u => if t = u then 1 else 0
  | .vec, .one, .vec => 1
  | .vec, .vec, .one => 1
  | .vec, .vec, .adj => 1
  | .vec, .spin, .spin => 1
  | .spin, .one, .spin => 1
  | .spin, .vec, .spin => 1
  | .spin, .spin, .one => 1
  | .spin, .spin, .vec => 1
  | .spin, .spin, .adj => 1
  | _, _, _ => 0

theorem finrank_triple {s t : TK} (hs : s ≠ .adj) (ht : t ≠ .adj) (u : TK) :
    Module.finrank ℝ (IntertwiningMap ((sigK s).tprod (sigK t)) (sigK u)) = n3 s t u
```

```lean
-- FaceLifts.lean
def mVV : TK → ℕ
  | .one => 3
  | .vec => 3
  | .spin => 4
  | .adj => 2

theorem finrank_VV_to (u : TK) : Module.finrank ℝ (IntertwiningMap (resK rhoVV) (sigK u)) =
    mVV u

theorem alt_table :
    Nonempty ((resK AltS.toRepresentation).Equiv (multRep sigA fun _ => 1))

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

theorem face_constituents (i : Fin 5) (u : TK) :
    Module.finrank ℝ (IntertwiningMap (resK (rhoR i)) (sigK u)) = tabK i u

theorem face_lifts :
    Module.finrank ℝ (IntertwiningMap (resK rhoVV) (resK rhoS)) = 19 ∧
    ∀ i, Module.finrank ℝ (IntertwiningMap (resK (rhoR i)) (resK rhoS)) =
      ![2, 5, 3, 4, 5] i
```

```lean
-- FrameCounts.lean
theorem table_S : HasTable (resH rhoS) (tab 3 1 2 0 0)

theorem frame_lifts :
    Module.finrank ℝ (IntertwiningMap (resH rhoVV) (resH rhoS)) = 60 ∧
    ∀ i, Module.finrank ℝ (IntertwiningMap (resH (rhoR i)) (resH rhoS)) =
      ![3, 12, 7, 17, 21] i

theorem frame_constituents (i : Fin 5) (t : Ty) :
    Module.finrank ℝ (IntertwiningMap (sigT t) (resH (rhoR i))) =
      ![tab 1 0 0 0 0, tab 2 0 1 0 0, tab 0 1 1 0 0, tab 1 2 2 0 1, tab 3 0 2 1 1] i t
```

## Corollary 4.7

No nonzero equivariant linear map `273 → str(J)` or `324 → str(J)`.

```lean
-- StructureAlgebra.lean
theorem no_equivariant_transport : (∀ f : IntertwiningMap (rhoR 3) rhoS, f = 0) ∧
    ∀ f : IntertwiningMap (rhoR 4) rhoS, f = 0
```

## Proposition 4.8 (The full linear envelope)

`52 ⊕ 273` acts on `V` as `so(V)`, `1 ⊕ 26 ⊕ 324` as the symmetric operators, and without the constituent `1` one gets `sl(V)`.

```lean
-- Channels.lean
theorem envelope_sym (θ : V ⊗[ℝ] V) :
    θ ∈ (R 0).toSubmodule ⊔ (R 1).toSubmodule ⊔ (R 4).toSubmodule ↔
      adjoint (tensorHom V V θ) = tensorHom V V θ

theorem envelope_so (θ : V ⊗[ℝ] V) :
    θ ∈ (R 2).toSubmodule ⊔ (R 3).toSubmodule ↔
      adjoint (tensorHom V V θ) = -tensorHom V V θ

theorem envelope_sl (θ : V ⊗[ℝ] V) :
    θ ∈ (R 1).toSubmodule ⊔ (R 2).toSubmodule ⊔ (R 3).toSubmodule ⊔ (R 4).toSubmodule ↔
      LinearMap.trace ℝ V (tensorHom V V θ) = 0
```

## Proposition 4.10 (Projector-free value returns)

The five returns `A_R(Π_R(x⊗y)⊗z)` in closed form.

```lean
-- Channels.lean
theorem inner_AR (i : Fin 5) (θ : (R i).toSubmodule) (z w : V) :
    ⟪AR i (θ ⊗ₜ z), w⟫ = ⟪(θ : V ⊗[ℝ] V), Pr i (z ⊗ₜ w)⟫

theorem return_one : AR 0 (projR 0 (x ⊗ₜ y) ⊗ₜ z) = (⟪x, y⟫ / 26) • z

theorem return_shape : (AR 1 (projR 1 (x ⊗ₜ y) ⊗ₜ z) : J) = (3 / 14 : ℝ) •
    ((pi0 (cross (x : J) y) : J) * z - (1 / 3 * ⟪pi0 (cross (x : J) y), z⟫) • (1 : J))

theorem return_rotation :
    (AR 2 (projR 2 (x ⊗ₜ y) ⊗ₜ z) : J) = -(1 / 3 : ℝ) • br (x : J) y z

theorem return_273 : (AR 3 (projR 3 (x ⊗ₜ y) ⊗ₜ z) : J) =
    (1 / 2 : ℝ) • (⟪x, z⟫ • (y : J) - ⟪y, z⟫ • (x : J)) + (1 / 3 : ℝ) • br (x : J) y z

theorem return_324 : (AR 4 (projR 4 (x ⊗ₜ y) ⊗ₜ z) : J) =
    (1 / 2 : ℝ) • (⟪x, z⟫ • (y : J) + ⟪y, z⟫ • (x : J)) - (⟪x, y⟫ / 26) • (z : J) -
      (3 / 14 : ℝ) • ((pi0 (cross (x : J) y) : J) * z -
        (1 / 3 * ⟪pi0 (cross (x : J) y), z⟫) • (1 : J))

theorem coe_pi0_cross : (pi0 (cross (x : J) y) : J) =
    (2 : ℝ) • ((x : J) * y) - (2 / 3 * ⟪x, y⟫) • (1 : J)
```

## Proposition 4.11 (The A–B bridge)

The bridge between the normalized structure maps `B_R` and the value returns: `A₁ = √(27/26) B₁ z`, `A₅₂ = -B₅₂ z`, `A₂₆ = (3/√7) Π_V(B₂₆ z)`.

```lean
-- Channels.lean
noncomputable def Biso1 (θ : (R 0).toSubmodule) : Module.End ℝ J :=
  (1 / √27 * ⟪delta, (θ : V ⊗[ℝ] V)⟫) • LinearMap.id

noncomputable def Biso26 (θ : (R 1).toSubmodule) : Module.End ℝ J :=
  (1 / √3 : ℝ) • L (e26.symm θ : J)

noncomputable def Biso52 (θ : (R 2).toSubmodule) : Module.End ℝ J := (e52.symm θ).1

theorem e_isometry : (∀ r s : ℝ, ⟪(e1 r).1, (e1 s).1⟫ = r * s) ∧
    (∀ x y : V, ⟪(e26 x).1, (e26 y).1⟫ = ⟪x, y⟫) ∧
    ∀ D E : DerJ, ⟪(e52 D).1, (e52 E).1⟫ = ⟪D, E⟫

theorem Biso1_tmul : Biso1 (projR 0 (x ⊗ₜ y)) = (⟪x, y⟫ / √702) • LinearMap.id

theorem Biso26_tmul :
    Biso26 (projR 1 (x ⊗ₜ y)) = (1 / √28 : ℝ) • L (pi0 (cross (x : J) y) : J)

theorem Biso52_tmul : Biso52 (projR 2 (x ⊗ₜ y)) = (1 / 3 : ℝ) • br (x : J) y

theorem bridge_one : (AR 0 (projR 0 (x ⊗ₜ y) ⊗ₜ z) : J) =
    √(27 / 26 : ℝ) • Biso1 (projR 0 (x ⊗ₜ y)) z

theorem bridge_rotation : (AR 2 (projR 2 (x ⊗ₜ y) ⊗ₜ z) : J) =
    -Biso52 (projR 2 (x ⊗ₜ y)) z

theorem bridge_shape : AR 1 (projR 1 (x ⊗ₜ y) ⊗ₜ z) =
    (3 / √7 : ℝ) • pi0 (Biso26 (projR 1 (x ⊗ₜ y)) z)
```

## Theorem 4.13 (The face ladder)

The stabilizer of a primitive idempotent acts on `J₀(p)` with the image `so(9)`, on the half-space by the spinor module; `52 = 36 + 16`; the stabilizer of two orthogonal idempotents and `so(8)`.

```lean
-- Face.lean
noncomputable def J1 (c : J) : Submodule ℝ J := LinearMap.ker (L c - 1)

noncomputable def J0 (c : J) : Submodule ℝ J := LinearMap.ker (L c)

noncomputable def Jh (c : J) : Submodule ℝ J := LinearMap.ker (L c - (1 / 2 : ℝ) • 1)

noncomputable def W0 (p : J) : Submodule ℝ J := J0 p ⊓ V

theorem finrank_peirce (hp : IsPrimitive p) : Module.finrank ℝ (J0 p) = 10 ∧
    Module.finrank ℝ (W0 p) = 9 ∧ Module.finrank ℝ (Jh p) = 16

theorem clifford (hp : IsPrimitive p) (hu : u ∈ W0 p) (hz : z ∈ Jh p) :
    u * (u * z) = (⟪u, u⟫ / 8) • z
```

```lean
-- FaceLadder.lean
def derStab (p : J) : LieSubalgebra ℝ DerJ where
  carrier := {D | D.1 p = 0}
  zero_mem' := rfl
  add_mem' h h' := (congrArg₂ (· + ·) h h').trans (add_zero 0)
  smul_mem' r _ h := (congrArg (r • ·) h).trans (smul_zero r)
  lie_mem' {D D'} h h' := by
    change D.1 (D'.1 p) - D'.1 (D.1 p) = 0
    rw [show D'.1 p = 0 from h', show D.1 p = 0 from h, map_zero, map_zero, sub_zero]

theorem face_so9 (hp : IsPrimitive p) : (∃ (b : OrthonormalBasis (Fin 9) ℝ (W0 p))
    (e : derStab p ≃ₗ⁅ℝ⁆ so (Fin 9) ℝ), ∀ (D : derStab p) (i j : Fin 9),
      (e D : Matrix (Fin 9) (Fin 9) ℝ) i j = ⟪(b i : J), D.1.1 (b j)⟫)

theorem der_split (hp : IsPrimitive p) :
    IsCompl (derStab p).toSubmodule (derHalf p) ∧ Module.finrank ℝ (derStab p) = 36 ∧
      Module.finrank ℝ (derHalf p) = 16 ∧ Module.finrank ℝ DerJ = 52 ∧
      (∀ z ∈ Jh p, brD p z = 0 → z = 0) ∧
      ∀ D ∈ derStab p, ∀ z ∈ Jh p, D.1 z ∈ Jh p ∧ ⁅D, brD p z⁆ = brD p (D.1 z)

noncomputable def gam (u : J) : J →ₗ[ℝ] J := (2 * √2) • L u

theorem spinor_module (hp : IsPrimitive p) :
    (∀ u ∈ W0 p, ∀ z ∈ Jh p, gam u z ∈ Jh p ∧ gam u (gam u z) = ⟪u, u⟫ • z) ∧
    (∀ (b : OrthonormalBasis (Fin 9) ℝ (W0 p)), ∀ D ∈ derStab p, ∀ z ∈ Jh p, D.1 z =
      (1 / 4 : ℝ) • ∑ i, ∑ j, ⟪(b i : J), D.1 (b j)⟫ • gam (b i) (gam (b j) z)) ∧
    ∀ U ≤ Jh p, (∀ D ∈ derStab p, ∀ z ∈ U, D.1 z ∈ U) → U = ⊥ ∨ U = Jh p
```

```lean
-- FrameLadder.lean
theorem frame_so8 (he : IsFrame e) : (∃ (b : OrthonormalBasis (Fin 8) ℝ (J12 e))
    (f : derFr e ≃ₗ⁅ℝ⁆ so (Fin 8) ℝ), ∀ (D : derFr e) (i j : Fin 8),
      (f D : Matrix (Fin 8) (Fin 8) ℝ) i j = ⟪(b i : J), D.1.1 (b j)⟫) ∧
    Module.finrank ℝ (derFr e) = 28 ∧
    ∀ D ∈ derFr e, ∀ x ∈ Submodule.span ℝ (Set.range e), D.1 x = 0
```

## Proposition 4.14 (The rank-two face)

(1) `N` vanishes on `J₁(c)`, and the face lies in the boundary of the cone; (2) the automorphism group of `J₁(c)` is `O(9)`, with identity component `SO(9)`, and the invariants of `SO(9)` on the traceless part are `ℝ[q]`; (3) the stabilizer of the complementary idempotent is a connected double covering of `SO(9)`, and its central element acts as `1` on `J₁(c)` and `-1` on the half-space; (4) the relative eigenvalues are the roots of `det(κ - zq)`, and up to scale there are `r - 1` of them; (5) the polarization `d_N(P, Q, p) = B(P, Q)/3`.

```lean
-- Face.lean
def IsRankTwo (c : J) : Prop := c * c = c ∧ tr c = 2

structure IsPair (p : J) (f : Fin 2 → J) : Prop where
  prim : ∀ i, IsPrimitive (f i)
  mem : ∀ i, f i ∈ J0 p
  orth : f 0 * f 1 = 0
  sum : f 0 + f 1 = 1 - p

theorem face_nrm (hc : IsRankTwo c) (hx : x ∈ J1 c) : nrm x = 0

theorem face_subset_frontier (hc : IsRankTwo c) : (J1 c : Set J) ∩ closure Om ⊆ frontier Om

noncomputable def detB (x y : J) : ℝ := (sig (x + y) - sig x - sig y) / 2

theorem face_polarization (hp : IsPrimitive p) (hx : x ∈ J0 p) (hy : y ∈ J0 p) :
    dN x y p = 1 / 3 * detB x y
```

```lean
-- FaceSpin.lean
def faceAut (p : J) : Subgroup (J0 p ≃ₗ[ℝ] J0 p) where
  carrier := {φ | ∀ x y z : J0 p, (x : J) * y = z ↔ (φ x : J) * φ y = φ z}
  mul_mem' {φ ψ} hφ hψ x y z := (hψ x y z).trans (hφ _ _ _)
  one_mem' _ _ _ := Iff.rfl
  inv_mem' {φ} hφ x y z := by
    have h := hφ (φ.symm x) (φ.symm y) (φ.symm z)
    rw [φ.apply_symm_apply, φ.apply_symm_apply, φ.apply_symm_apply] at h
    exact h.symm

noncomputable def faceRes (hp : IsPrimitive p) : faceAut p →* (W0 p ≃ₗᵢ[ℝ] W0 p) where
  toFun φ :=
    { toFun := fun w => ⟨φ.1 ⟨w, w.2.1⟩, (faceAut_W0 hp φ.2 w).1⟩
      invFun := fun w => ⟨φ.1.symm ⟨w, w.2.1⟩, (faceAut_W0 hp (inv_mem φ.2) w).1⟩
      map_add' := fun x y => Subtype.ext
        (congrArg Subtype.val (map_add φ.1 ⟨x, x.2.1⟩ ⟨y, y.2.1⟩) :)
      map_smul' := fun r x => Subtype.ext (congrArg Subtype.val (map_smul φ.1 r ⟨x, x.2.1⟩) :)
      left_inv := fun x => Subtype.ext (congrArg Subtype.val (φ.1.symm_apply_apply ⟨x, x.2.1⟩) :)
      right_inv := fun x => Subtype.ext (congrArg Subtype.val (φ.1.apply_symm_apply ⟨x, x.2.1⟩) :)
      norm_map' := fun x => (faceAut_W0 hp φ.2 x).2 }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem face_automorphisms (hp : IsPrimitive p) :
    (∃ Φ : faceAut p ≃* (W0 p ≃ₗᵢ[ℝ] W0 p), ∀ φ w, (Φ φ w : J) = φ.1 ⟨w, w.2.1⟩) ∧
    connectedComponentIn (setO (W0 p)) 1 = setSO (W0 p) ∧ Module.finrank ℝ (W0 p) = 9 ∧
    invSO (W0 p) = Algebra.adjoin ℝ {qE (W0 p)} ∧ Transcendental ℝ (qE (W0 p))

theorem face_stabilizer (hp : IsPrimitive p) :
    (∀ T : W0 p ≃ₗᵢ[ℝ] W0 p, (∃ g, resW p g = T) ↔ idet T = 1) ∧
    (∀ g, resW p g = 1 ↔ g = 1 ∨ g = zF hp) ∧
    (∀ g, g ∈ Subgroup.center (stF p) ↔ g = 1 ∨ g = zF hp) ∧
    IsPathConnected (setStF p) ∧ zF hp ≠ 1 ∧ (∀ x ∈ J1 (1 - p), (zF hp).1 x = x) ∧
    ∀ x ∈ Jh p, (zF hp).1 x = -x
```

```lean
-- RotationGroup.lean
noncomputable def polyE : Subalgebra ℝ (E → ℝ) :=
  Algebra.adjoin ℝ (Set.range fun (l : Module.Dual ℝ E) (x : E) => l x)

noncomputable def invSO : Subalgebra ℝ (E → ℝ) where
  carrier := {f | f ∈ polyE E ∧ ∀ T : E ≃ₗᵢ[ℝ] E, idet T = 1 → ∀ x, f (T x) = f x}
  mul_mem' hf hh := ⟨(polyE E).mul_mem hf.1 hh.1, fun T hT x => by
    rw [Pi.mul_apply, hf.2 T hT, hh.2 T hT, Pi.mul_apply]⟩
  add_mem' hf hh := ⟨(polyE E).add_mem hf.1 hh.1, fun T hT x => by
    rw [Pi.add_apply, hf.2 T hT, hh.2 T hT, Pi.add_apply]⟩
  algebraMap_mem' r := ⟨(polyE E).algebraMap_mem r, fun _ _ _ => rfl⟩

-- assumes [FiniteDimensional ℝ E]
theorem invariants_SO (h2 : 2 ≤ finrank ℝ E) :
    invSO E = Algebra.adjoin ℝ {qE E} ∧ Transcendental ℝ (qE E)
```

```lean
-- FaceSpectrum.lean
theorem relspec (hκ : κ ∈ Om) (hrq : P r q = 1) :
    ∃ (g : F4) (l : Fin 3 → ℝ), (∀ i, 0 < l i) ∧ g (P r κ) = diag l ∧
      ∀ z : ℝ, nrm (κ - z • q) = nrm q * ∏ i, (l i - z)

theorem face_relspec (hc : IsRankTwo c) (hq : PosIn (J1 c) q) (hκ : PosIn (J1 c) κ)
    (hr : PosIn (J1 c) r) (hrq : P r q = c) :
    ∃ (f : Fin 2 → J) (l : Fin 2 → ℝ), IsPair (1 - c) f ∧ (∀ i, 0 < l i) ∧
      P r κ = l 0 • f 0 + l 1 • f 1 ∧
      ∀ z : ℝ, sig (κ - z • q) = sig q * ((l 0 - z) * (l 1 - z))

theorem face_relspec_scale {l : Fin 2 → ℝ} {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : ∀ z : ℝ, sig (κ - z • q) = sig q * ((l 0 - z) * (l 1 - z))) (z : ℝ) :
    sig (t • κ - z • s • q) = sig (s • q) * ((t / s * l 0 - z) * (t / s * l 1 - z))

theorem scale_free_count (r : ℕ) (hr : 0 < r) :
    Module.finrank ℝ ((Fin r → ℝ) ⧸ Submodule.span ℝ {(1 : Fin r → ℝ)}) = r - 1

theorem relspec_all (hq : q ∈ Om) {l : Fin 3 → ℝ} (hl : ∀ i, 0 < l i) : ∃ κ ∈ Om,
    ∀ z : ℝ, nrm (κ - z • q) = nrm q * ∏ i, (l i - z)

theorem face_relspec_all (hc : IsRankTwo c) (hq : PosIn (J1 c) q) {l : Fin 2 → ℝ}
    (hl : ∀ i, 0 < l i) : ∃ κ, PosIn (J1 c) κ ∧
      ∀ z : ℝ, sig (κ - z • q) = sig q * ((l 0 - z) * (l 1 - z))
```

## Proposition 4.15 (The minimal unital lift)

`B_c = J₁(c) ⊕ ℝ(e - c)` is a unital subalgebra of dimension `11` and rank three, the smallest unital one that contains `J₁(c)`; if `q` is positive in `J₁(c)`, then `q + ε(e - c)` is positive for `ε > 0`.

```lean
-- Face.lean
noncomputable def liftB (c : J) : Submodule ℝ J := J1 c ⊔ Submodule.span ℝ {1 - c}

theorem liftB_subalgebra (hc : IsRankTwo c) : Module.finrank ℝ (liftB c) = 11 ∧ 1 ∈ liftB c ∧
    (∀ x ∈ J1 c, ∀ y ∈ J1 c, x * y ∈ J1 c) ∧
    (∀ x ∈ J1 c, ∀ y ∈ J1 c, ∀ r s : ℝ,
      (x + r • (1 - c)) * (y + s • (1 - c)) = x * y + (r * s) • (1 - c)) ∧
    ∀ x ∈ liftB c, ∀ y ∈ liftB c, x * y ∈ liftB c

theorem liftB_frame (hc : IsRankTwo c) : ∃ f : Fin 3 → J, IsFrame f ∧ ∀ i, f i ∈ liftB c

theorem liftB_minimal (hc : IsRankTwo c) {A : Submodule ℝ J} (h1 : (1 : J) ∈ A) (h2 : J1 c ≤ A) :
    liftB c ≤ A

def PosIn (A : Submodule ℝ J) (q : J) : Prop := q ∈ A ∧ ∀ y ∈ A, y ≠ 0 → 0 < ⟪q * y, y⟫

theorem liftB_positive (hc : IsRankTwo c) {q : J} (hq : PosIn (J1 c) q) {ε : ℝ} (hε : 0 < ε) :
    PosIn (liftB c) (q + ε • (1 - c)) ∧ q + ε • (1 - c) ∈ Om
```

## Proposition 4.17 (Fixing a frame enlarges the commutant)

`dim End(J) = 2` for `F₄`; `dim End(J) = 12` and `dim End(V) = 7` for the stabilizer of a frame.

```lean
-- FullCarrier.lean
theorem finrank_endJ : Module.finrank ℝ (IntertwiningMap rhoJ rhoJ) = 2
```

```lean
-- FrameCounts.lean
theorem frame_commutant :
    Module.finrank ℝ (IntertwiningMap (resH rhoJ) (resH rhoJ)) = 12 ∧
    Module.finrank ℝ (IntertwiningMap (resH rhoV) (resH rhoV)) = 7
```

## Theorem 5.1 (Scale–shape–rotation factorization)

For every Euclidean Jordan algebra and `q, K ∈ Ω`: `P(q^{1/2})P(K^{1/2}) = P(S^{1/2}) 𝒰(q, K)` with `S = P(q^{1/2})K`, `P(S^{1/2})` positive definite and self-adjoint, `𝒰(q, K) = P(S^{-1/2})P(q^{1/2})P(K^{1/2})` an orthogonal automorphism, in a unique way; and `P(S^{1/2}) = e^δ P(S̃^{1/2})` with `δ = (1/r) log det S`, `S̃ = e^{-δ}S`, `det S̃ = 1`. In Lean `q, K` are elements of the subtype `ocone J`, `S = coneStar q K`, `𝒰(q, K) = Ut q K` is the element of the automorphism group `JAut J` from `GibbsChart`, `det = jdet`, `r = rank J`. The uniqueness is for every positive symmetric `B` and every orthogonal `W` with `A = B W`. The theorems of `Polar.lean` are the same statements for `J = H₃(𝕆)`, with `δ = ⅓ log N(S)`.

```lean
-- GeneralPolar.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
noncomputable def coneStar (x y : ocone J) : ocone J := coneAct (secG x) y

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
noncomputable def scaleLog (q K : ocone J) : ℝ := Real.log (jdet (coneStar q K).1) / rank J

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
noncomputable def shape (q K : ocone J) : J := Real.exp (-scaleLog q K) • (coneStar q K).1

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem polar_eja (q K : ocone J) :
    P (jsqrt q.1) ∘ₗ P (jsqrt K.1) =
      P (jsqrt (coneStar q K).1) ∘ₗ (Ut q K).1.toLinearMap ∧
    (P (jsqrt (coneStar q K).1)).IsPositive ∧
    (∀ v, v ≠ 0 → 0 < ⟪P (jsqrt (coneStar q K).1) v, v⟫_ℝ) ∧
    (∀ y, (Ut q K).1 y = P (jisqrt (coneStar q K).1) (P (jsqrt q.1) (P (jsqrt K.1) y))) ∧
    (∀ y z, ⟪(Ut q K).1 y, (Ut q K).1 z⟫_ℝ = ⟪y, z⟫_ℝ) ∧
    ∀ B W : J →ₗ[ℝ] J, B.IsPositive → (∀ y z, ⟪W y, W z⟫_ℝ = ⟪y, z⟫_ℝ) →
      P (jsqrt q.1) ∘ₗ P (jsqrt K.1) = B ∘ₗ W →
      B = P (jsqrt (coneStar q K).1) ∧ W = (Ut q K).1.toLinearMap

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem scale_shape_rotation_eja (q K : ocone J) :
    jdet (shape q K) = 1 ∧
    P (jsqrt q.1) ∘ₗ P (jsqrt K.1) =
      Real.exp (scaleLog q K) • (P (jsqrt (shape q K)) ∘ₗ (Ut q K).1.toLinearMap)
```

```lean
-- Polar.lean
noncomputable def Ps (x : J) : Module.End ℝ J := P (sqrtJ x)

noncomputable def Pn (x : J) : Module.End ℝ J := P (invJ (sqrtJ x))

noncomputable def Uc (q K : J) : F4 :=
  if h : q ∈ Om ∧ K ∈ Om then (UcL_mem h.1 h.2).choose else 1

theorem polar (hq : q ∈ Om) (hK : K ∈ Om) :
    P (sqrtJ q) * P (sqrtJ K) = P (sqrtJ (P (sqrtJ q) K)) * (Uc q K).1.toLinearMap ∧
    (P (sqrtJ (P (sqrtJ q) K))).IsPositive ∧
    (∀ y, Uc q K y = P (invJ (sqrtJ (P (sqrtJ q) K))) (P (sqrtJ q) (P (sqrtJ K) y))) ∧
    ∀ B W : Module.End ℝ J, B.IsPositive → (∀ y z, ⟪W y, W z⟫ = ⟪y, z⟫) →
      P (sqrtJ q) * P (sqrtJ K) = B * W →
      B = P (sqrtJ (P (sqrtJ q) K)) ∧ W = (Uc q K).1.toLinearMap

noncomputable def dil (q K : J) : ℝ := Real.log (nrm (starJ q K)) / 3

noncomputable def shp (q K : J) : J := Real.exp (-dil q K) • starJ q K

theorem scale_shape_rotation (hq : q ∈ Om) (hK : K ∈ Om) :
    nrm (shp q K) = 1 ∧
    P (sqrtJ q) * P (sqrtJ K) =
      Real.exp (dil q K) • (P (sqrtJ (shp q K)) * (Uc q K).1.toLinearMap)
```

## Proposition 5.2 (The compact factor is the associator of the transvection section)

With `𝔰(x) = P(x^{1/2})` and `x⋆y = P(x^{1/2})y` on `Ω`: `𝔰(x)𝔰(y) = 𝔰(x⋆y)𝒰(x, y)`, `x⋆(y⋆z) = (x⋆y)⋆(𝒰(x, y)z)` and `𝒰(x, y⋆z)𝒰(y, z) = 𝒰(x⋆y, 𝒰(x, y)z)𝒰(x, y)`. In Lean `x⋆y = coneStar x y`, `𝒰(x, y)z = (Ut x y).act z`, and the last identity is an equation in the group `JAut J`. `associator_eja` is for every Euclidean Jordan algebra, `associator` for `J = H₃(𝕆)`.

```lean
-- GeneralPolar.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem associator_eja (x y z : ocone J) :
    P (jsqrt x.1) ∘ₗ P (jsqrt y.1) =
      P (jsqrt (coneStar x y).1) ∘ₗ (Ut x y).1.toLinearMap ∧
    coneStar x (coneStar y z) = coneStar (coneStar x y) ((Ut x y).act z) ∧
    Ut x (coneStar y z) * Ut y z = Ut (coneStar x y) ((Ut x y).act z) * Ut x y
```

```lean
-- Polar.lean
noncomputable def starJ (x y : J) : J := Ps x y

theorem associator (hx : x ∈ Om) (hy : y ∈ Om) (hz : z ∈ Om) :
    (∀ w, Ps x (Ps y w) = Ps (starJ x y) (Uc x y w)) ∧
    starJ x (starJ y z) = starJ (starJ x y) (Uc x y z) ∧
    Uc x (starJ y z) * Uc y z = Uc (starJ x y) (Uc x y z) * Uc x y
```

## Corollary 5.4 (The dilation splits and carries no pair interaction)

`δ(q, K) = (1/r)(log det q + log det K)` for `q, K ∈ Ω`, in every Euclidean Jordan algebra. The paper cites `det(P(x)y) = det(x)² det(y)` from Faraut and Korányi; `jdet_P` proves it for `x, y ∈ Ω`, which is the case that the corollary uses. For `H₃(𝕆)`, where `r = 3`, `dilation_split` is the statement for the `J` of this library, and `albert_dilation_split` for the model `GibbsChart.Albert`.

```lean
-- GeneralDeterminant.lean
-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem jdet_P {x y : J} (hx : x ∈ ocone J) (hy : y ∈ ocone J) :
    jdet (P x y) = jdet x ^ 2 * jdet y

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem jdet_coneStar (q K : ocone J) : jdet (coneStar q K).1 = jdet q.1 * jdet K.1

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem dilation_split_eja (q K : ocone J) :
    scaleLog q K = (Real.log (jdet q.1) + Real.log (jdet K.1)) / rank J
```

```lean
-- GeneralTrace.lean
theorem albert_dilation_split (q K : ocone Albert) :
    scaleLog q K = Real.log (jdet (coneStar q K).1) / 3 ∧
    scaleLog q K = (Real.log (jdet q.1) + Real.log (jdet K.1)) / 3
```

```lean
-- Polar.lean
theorem dilation_split (hq : q ∈ Om) (hK : K ∈ Om) :
    dil q K = (Real.log (nrm q) + Real.log (nrm K)) / 3
```

## Proposition 5.6 (Exchange and geodesic-reversal symmetries)

`𝒰(K, q) = 𝒰(q, K)⁻¹` and `𝒰(q⁻¹, K⁻¹) = 𝒰(q, K)` for `q, K ∈ Ω`. In Lean the inverse `x⁻¹` is `jinv x`, the spectral calculus with `t ↦ t⁻¹`; `jinv_spec` says that on `Ω` it is the inverse of the Jordan algebra (`x ∘ x⁻¹ = e`, `x² ∘ x⁻¹ = x`) and that `P(x⁻¹) = P(x)⁻¹`. `coneInv` is the inverse as a map of the subtype `ocone J`. `symmetries_eja` is for every Euclidean Jordan algebra, `symmetries` for `J = H₃(𝕆)`.

```lean
-- GeneralPolar.lean
-- assumes [FiniteDimensional ℝ J]
noncomputable def jinv (x : J) : J := jfun (fun t => t⁻¹) x

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
noncomputable def coneInv (x : ocone J) : ocone J := ⟨jinv x.1, jinv_mem_ocone x.2⟩

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem jinv_spec {x : J} (hx : x ∈ ocone J) :
    x ∘ⱼ jinv x = e ∧ (x ∘ⱼ x) ∘ⱼ jinv x = x ∧ P (jinv x) ∘ₗ P x = LinearMap.id

-- assumes [FiniteDimensional ℝ J]; [TraceForm J]
theorem symmetries_eja (q K : ocone J) :
    Ut K q = (Ut q K)⁻¹ ∧ Ut (coneInv q) (coneInv K) = Ut q K
```

```lean
-- Polar.lean
theorem symmetries (hq : q ∈ Om) (hK : K ∈ Om) :
    Uc K q = (Uc q K)⁻¹ ∧ Uc (invJ q) (invJ K) = Uc q K
```

## Theorem 5.7 (Bivariate symmetric-pair parity)

In a decomposition `exp(sX)exp(tY) = exp P(s,t) exp K(s,t)` with `X`, `Y`, `P` in the `-1` space and `K` in the `+1` space of an involution, `P` is odd and `K` is even in `(s, t)`, and `K = ½st[X, Y] + O(4)`.

```lean
-- Parity.lean
-- assumes [CompleteSpace 𝔸]
noncomputable def expU (Z : 𝔸) : 𝔸ˣ where
  val := exp Z
  inv := exp (-Z)
  val_inv := by
    let := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl Z)), add_neg_cancel,
      NormedSpace.exp_zero]
  inv_val := by
    let := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl Z)), neg_add_cancel,
      NormedSpace.exp_zero]

noncomputable def cartanMap (Z : 𝔸) : 𝔸 := exp (pm θ Z) * exp (pp θ Z)

-- assumes [CompleteSpace 𝔸]
theorem parity (hθ : ∀ Z, θ (θ Z) = Z) (Θ : 𝔸ˣ →* 𝔸ˣ) (hΘ : ∀ Z, Θ (expU Z) = expU (θ Z))
    {X Y : 𝔸} (hX : θ X = -X) (hY : θ Y = -Y) :
    ∃ Q K : ℝ × ℝ → 𝔸, AnalyticAt ℝ Q 0 ∧ AnalyticAt ℝ K 0 ∧ Q 0 = 0 ∧ K 0 = 0 ∧
      (∀ p, θ (Q p) = -Q p) ∧ (∀ p, θ (K p) = K p) ∧
      (∀ᶠ p in 𝓝 (0 : ℝ × ℝ), exp (p.1 • X) * exp (p.2 • Y) = exp (Q p) * exp (K p)) ∧
      (∃ U ∈ 𝓝 (0 : 𝔸), ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ∀ A ∈ U, ∀ B ∈ U, θ A = -A → θ B = B →
        exp (p.1 • X) * exp (p.2 • Y) = exp A * exp B → A = Q p ∧ B = K p) ∧
      (∀ᶠ p in 𝓝 (0 : ℝ × ℝ), Q (-p) = -Q p) ∧ (∀ᶠ p in 𝓝 (0 : ℝ × ℝ), K (-p) = K p) ∧
      (∀ q : FormalMultilinearSeries ℝ (ℝ × ℝ) 𝔸, HasFPowerSeriesAt Q q 0 → ∀ k,
        Even k → ∀ v, (q k fun _ => v) = 0) ∧
      (∀ q : FormalMultilinearSeries ℝ (ℝ × ℝ) 𝔸, HasFPowerSeriesAt K q 0 → ∀ k,
        Odd k → ∀ v, (q k fun _ => v) = 0) ∧
      (fun p : ℝ × ℝ => K p - (1 / 2 * (p.1 * p.2)) • (X * Y - Y * X)) =O[𝓝 0]
        fun p => ‖p‖ ^ 4
```

## Theorem 5.11 (Small-loop expansion)

`Log 𝒰(exp εu, exp εv) = (ε²/2)[L_u, L_v] + O(ε⁴)`.

```lean
-- SmallLoop.lean
theorem small_loop (hB : IsLogChart B) (u v : V) :
    (∀ᶠ e in 𝓝 (0 : ℝ), ∃ Z ∈ B, exp Z =
      F4.toCLM (Uc (expJ (e • (u : J))) (expJ (e • (v : J))))) ∧
    (fun e : ℝ => logF B (Uc (expJ (e • (u : J))) (expJ (e • (v : J)))) -
      (1 / 2 * e ^ 2) • toC (br (u : J) v)) =O[𝓝 0] (fun e => e ^ 4) ∧
    AnalyticAt ℝ (fun e : ℝ => logF B (Uc (expJ (e • (u : J))) (expJ (e • (v : J))))) 0 ∧
    (∀ e : ℝ, logF B (Uc (expJ ((-e) • (u : J))) (expJ ((-e) • (v : J)))) =
      logF B (Uc (expJ (e • (u : J))) (expJ (e • (v : J))))) ∧
    ∀ k, Odd k → iteratedDeriv k
      (fun e : ℝ => logF B (Uc (expJ (e • (u : J))) (expJ (e • (v : J))))) 0 = 0
```

## Corollary 5.12 (The compact polar jet is the 52 pair channel)

`Log 𝒰(exp εu, exp εv) = (3/2) ε² B₅₂(Π₅₂(u⊗v)) + O(ε⁴)`.

```lean
-- SmallLoop.lean
theorem three_halves (hB : IsLogChart B) (u v : V) :
    (fun e : ℝ => logF B (Uc (expJ (e • (u : J))) (expJ (e • (v : J)))) -
      (3 / 2 * e ^ 2) • toC (Biso52 (projR 2 (u ⊗ₜ v)))) =O[𝓝 0] fun e => e ^ 4
```

## Theorem 5.13 (The mixed Cartan jet is the structure-channel ledger)

The mixed derivatives at the origin: `u∘v` for the residual, `⟨u, v⟩/3` for its trace part, `½Π_V(u×v)` for its traceless part, `½[L_u, L_v]` for the logarithm of the compact factor.

```lean
-- SmallLoop.lean
theorem mixed_jet (hB : IsLogChart B) (u v : V) :
    mix (remR (u : J) v) = (u : J) * v ∧
    mix (fun p => 1 / 3 * tr (remR (u : J) v p)) = 1 / 3 * ⟪(u : J), v⟫ ∧
    mix (fun p => (pi0 (remR (u : J) v p) : J)) = (u : J) * v - (1 / 3 * ⟪(u : J), v⟫) • (1 : J) ∧
    (u : J) * v - (1 / 3 * ⟪(u : J), v⟫) • (1 : J) = (1 / 2 : ℝ) • (pi0 (cross (u : J) v) : J) ∧
    mix (fun p => logF B (Uc (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J))))) =
      (1 / 2 : ℝ) • toC (br (u : J) v)
```

## Proposition 5.15 (The basepoint identity)

The holonomy of the geodesic triangle `e, q, k` is `𝒰(q, P(q^{-1/2})k)`.

```lean
-- Polar.lean
noncomputable def hol (q k : J) : Module.End ℝ J :=
  P (invJ (sqrtJ k)) * P (sqrtJ q) * P (sqrtJ (P (invJ (sqrtJ q)) k))

theorem basepoint {k : J} (hq : q ∈ Om) (hk : k ∈ Om) :
    hol q k = (Uc q (P (invJ (sqrtJ q)) k)).1.toLinearMap
```

## Proposition 5.18 (One automorphism carries the whole normalized effect family)

With `K = Σk_j`, `S = P(q^{1/2})K`, `E_j = P(S^{-1/2})P(q^{1/2})k_j` and `Ê_j = P(K^{-1/2})k_j`: `ΣE_j = e` and `E_j = 𝒰(q, K)Ê_j` with one automorphism for all `j`; the moments are additive.

```lean
-- Polar.lean
theorem effects {ι : Type*} [Fintype ι] [Nonempty ι] (hq : q ∈ Om) {k : ι → J}
    (hk : ∀ j, k j ∈ Om) (hK : K = ∑ j, k j) {S : J} (hS : S = P (sqrtJ q) K) {Ef Eh : ι → J}
    (hEf : ∀ j, Ef j = P (invJ (sqrtJ S)) (P (sqrtJ q) (k j)))
    (hEh : ∀ j, Eh j = P (invJ (sqrtJ K)) (k j)) :
    ∑ j, Ef j = 1 ∧ (∀ j, Ef j = Uc q K (Eh j)) ∧
      ∀ a : ι → ℝ, ∑ j, a j • Ef j = P (invJ (sqrtJ S)) (P (sqrtJ q) (∑ j, a j • k j))

theorem moments_union {ι : Type*} [DecidableEq ι] {B C : Finset ι} (h : Disjoint B C) (k : ι → J)
    (a : ι → ℝ) : ∑ j ∈ B ∪ C, k j = ∑ j ∈ B, k j + ∑ j ∈ C, k j ∧
      ∑ j ∈ B ∪ C, a j • k j = ∑ j ∈ B, a j • k j + ∑ j ∈ C, a j • k j
```

## Proposition 5.20 (Flatness on a shared frame)

`𝒰(q, K) = 1` if and only if `L_q` and `L_K` commute, if and only if `q` and `K` have a common frame.

```lean
-- ConeExp.lean
theorem commute_iff_frame (x y : J) :
    Commute (L x) (L y) ↔ ∃ (g : F4) (d d' : Fin 3 → ℝ), g x = diag d ∧ g y = diag d'
```

```lean
-- FrameBundle.lean
theorem flat_iff (hq : q ∈ Om) (hK : K ∈ Om) :
    (Uc q K = 1 ↔ Commute (L q) (L K)) ∧
    (Commute (L q) (L K) ↔ ∃ (e : Fin 3 → J) (l m : Fin 3 → ℝ), IsFrame e ∧
      q = ∑ i, l i • e i ∧ K = ∑ i, m i • e i)
```

## Proposition 5.21 (The cone-frame bundle and its canonical transport)

The group acts transitively on the pairs of a point of `Ω` and a frame, and `Str₊(J)/H` is the set of these pairs; the transport between the fibres of two points; its covariance; the dimensions.

```lean
-- FrameBundle.lean
theorem cone_homogeneous : (∀ x : J, x ∈ Om ↔ ∃ g ∈ StrP, g 1 = x) ∧
    ∀ g : J ≃ₗ[ℝ] J, (g ∈ StrP ∧ g 1 = 1) ↔ g ∈ F4

noncomputable def coneEquiv : StrP ⧸ F4.subgroupOf StrP ≃ Om :=
  Equiv.ofBijective (fun c => Quotient.liftOn' c (fun g => (⟨g.1 1, (g.2.2 1).2 one_mem_Om⟩ : Om))
    fun g h hgh => Subtype.ext (by
      have h1 : g⁻¹ * h ∈ F4.subgroupOf StrP := QuotientGroup.leftRel_apply.1 hgh
      have h2 : (g⁻¹ * h).1 1 = 1 := F4.map_one ⟨_, h1⟩
      have h3 := congrArg g.1 h2
      change (g.1 * (g.1⁻¹ * h.1)) 1 = g.1 1 at h3
      rw [mul_inv_cancel_left] at h3
      exact h3.symm)) (by
    constructor
    · rintro ⟨g⟩ ⟨h⟩ hgh
      refine QuotientGroup.eq.2 ?_
      refine (cone_homogeneous.2 _).1 ⟨(g⁻¹ * h).2, ?_⟩
      have h1 : g.1 1 = h.1 1 := congrArg Subtype.val hgh
      change (g.1⁻¹ * h.1) 1 = 1
      rw [LinearEquiv.mul_apply, ← h1, ← LinearEquiv.mul_apply, inv_mul_cancel]; rfl
    · rintro ⟨x, hx⟩
      obtain ⟨g, hg, h⟩ := (cone_homogeneous.1 x).1 hx
      exact ⟨QuotientGroup.mk ⟨g, hg⟩, Subtype.ext h⟩)

noncomputable def frameEquiv : F4 ⧸ FrameAut ≃ {e : Fin 3 → J // IsFrame e} :=
  Equiv.ofBijective (fun c => Quotient.liftOn' c
    (fun g => (⟨fun i => g (E i), isFrame_E.map g⟩ : {e : Fin 3 → J // IsFrame e}))
    fun g h hgh => Subtype.ext (funext fun i => by
      have h1 : g⁻¹ * h ∈ FrameAut := QuotientGroup.leftRel_apply.1 hgh
      have h2 := congrArg g (h1 i)
      rw [F4.mul_apply, F4.apply_inv] at h2
      exact h2.symm)) (by
    constructor
    · rintro ⟨g⟩ ⟨h⟩ hgh
      refine QuotientGroup.eq.2 fun i => ?_
      have h1 : g (E i) = h (E i) := congrFun (congrArg Subtype.val hgh) i
      rw [F4.mul_apply, ← h1, F4.inv_apply]
    · rintro ⟨e, he⟩
      obtain ⟨g, hg⟩ := frame_conj he
      exact ⟨QuotientGroup.mk g⁻¹, Subtype.ext (funext fun i => by
        change g⁻¹ (E i) = e i
        rw [← hg, F4.inv_apply])⟩)

theorem cone_frame_bundle :
    (∀ g ∈ StrP, ∑ i, g (E i) = g 1 ∧ ∑ i, g (E i) ∈ Om) ∧
    (∀ g ∈ StrP, (∀ i, g (E i) = E i) ↔ ∃ h : g ∈ F4, (⟨g, h⟩ : F4) ∈ FrameAut) ∧
    ∀ e : Fin 3 → J, (∃ g ∈ StrP, (∀ i, g (E i) = e i) ∧ ∑ i, e i = 1) ↔ IsFrame e

noncomputable def tauE (x y : J) (hx : x ∈ Om) (hy : y ∈ Om) : J ≃ₗ[ℝ] J :=
  PsE x hx * PsE (Pn x y) (Pn_mem_Om hx hy) * (PsE x hx)⁻¹

theorem transport (hx : x ∈ Om) (hy : y ∈ Om) :
    tauE x y hx hy ∈ StrP ∧ tauE x y hx hy x = y ∧
    (∀ z, P (invJ (sqrtJ y)) (tauE x y hx hy (P (sqrtJ x) z)) =
      Uc x (P (invJ (sqrtJ x)) y) z) ∧
    ∀ z, P (invJ (sqrtJ y)) (tauE x y hx hy (P (sqrtJ x) z)) = hol x y z

theorem transport_covariance (hx : x ∈ Om) (hy : y ∈ Om) {gx gy : J ≃ₗ[ℝ] J} (hgx : gx ∈ StrP)
    (hgy : gy ∈ StrP) (h1 : gx 1 = x) (h2 : gy 1 = y) :
    (gy⁻¹ * tauE x y hx hy * gx) 1 = 1 ∧ gy⁻¹ * tauE x y hx hy * gx ∈ F4 ∧
    ∀ a b : FrameAut, (gx * a.1.1) 1 = x ∧ (gy * b.1.1) 1 = y ∧
      (gy * b.1.1)⁻¹ * tauE x y hx hy * (gx * a.1.1) =
        b.1.1⁻¹ * (gy⁻¹ * tauE x y hx hy * gx) * a.1.1

theorem finrank_derFrame : Module.finrank ℝ derFrame = 28

theorem bundle_dimensions :
    Module.finrank ℝ strJ - Module.finrank ℝ derFrame = 51 ∧ Module.finrank ℝ J = 27 ∧
      Module.finrank ℝ DerJ - Module.finrank ℝ derFrame = 24
```

```lean
-- StructureGroup.lean
def FrameStab : Subgroup StrP where
  carrier := {g | ∀ i, g.1 (E i) = E i}
  one_mem' _ := rfl
  mul_mem' {g h} hg hh i := by
    change g.1 (h.1 (E i)) = E i
    rw [hh i, hg i]
  inv_mem' {g} hg i := by
    change g.1⁻¹ (E i) = E i
    conv_lhs => rw [← hg i]
    rw [← LinearEquiv.mul_apply, inv_mul_cancel]; rfl

lemma mem_FrameStab {g : StrP} : g ∈ FrameStab ↔ ∃ h : g.1 ∈ F4, (⟨g.1, h⟩ : F4) ∈ FrameAut

noncomputable def coneFrameEquiv : StrP ⧸ FrameStab ≃ Om × {e : Fin 3 → J // IsFrame e} :=
  Equiv.ofBijective (fun c => Quotient.liftOn' c
    (fun g => ((⟨g.1 1, (g.2.2 1).2 one_mem_Om⟩ : Om),
      (⟨fun i => Pn (g.1 1) (g.1 (E i)), by
        obtain ⟨h1, ⟨φ, h2, -⟩, -⟩ := StrP.decomposition g.2
        have h3 : (fun i => Pn (g.1 1) (g.1 (E i))) = fun i => φ (E i) :=
          funext fun i => by rw [h2 (E i), Pn_Ps h1]
        rw [h3]; exact isFrame_E.map φ⟩ : {e : Fin 3 → J // IsFrame e})))
    fun g h hgh => by
      have h1 : g⁻¹ * h ∈ FrameStab := QuotientGroup.leftRel_apply.1 hgh
      have h2 : ∀ i, h.1 (E i) = g.1 (E i) := fun i => by
        have h3 := congrArg g.1 (h1 i)
        change (g.1 * (g.1⁻¹ * h.1)) (E i) = g.1 (E i) at h3
        rwa [mul_inv_cancel_left] at h3
      have h3 : h.1 1 = g.1 1 := by
        rw [← sum_E, map_sum, map_sum]; exact sum_congr rfl fun i _ => h2 i
      refine Prod.ext (Subtype.ext h3.symm) (Subtype.ext (funext fun i => ?_))
      change Pn (g.1 1) (g.1 (E i)) = Pn (h.1 1) (h.1 (E i))
      rw [h3, h2]) (by
    constructor
    · rintro ⟨g⟩ ⟨h⟩ hgh
      refine QuotientGroup.eq.2 fun i => ?_
      have h1 : g.1 1 = h.1 1 := congrArg Subtype.val (Prod.ext_iff.1 hgh).1
      have h2 : Pn (g.1 1) (g.1 (E i)) = Pn (h.1 1) (h.1 (E i)) :=
        congrFun (congrArg Subtype.val (Prod.ext_iff.1 hgh).2) i
      have h3 : g.1 (E i) = h.1 (E i) := by
        have hO : g.1 1 ∈ Om := (g.2.2 1).2 one_mem_Om
        have h4 := congrArg (Ps (g.1 1)) h2
        rwa [Ps_Pn hO, ← h1, Ps_Pn hO] at h4
      change (g.1⁻¹ * h.1) (E i) = E i
      rw [LinearEquiv.mul_apply, ← h3, ← LinearEquiv.mul_apply, inv_mul_cancel]; rfl
    · rintro ⟨⟨x, hx⟩, ⟨e, he⟩⟩
      obtain ⟨g, hg⟩ := frame_conj he
      refine ⟨QuotientGroup.mk ⟨PsE x hx * (g⁻¹).1,
        StrP.mul_mem (PsE_mem hx) (F4_le_StrP (g⁻¹).2)⟩, ?_⟩
      have h1 : (PsE x hx * (g⁻¹).1) 1 = x := by
        change Ps x (g⁻¹ 1) = x
        rw [F4.map_one, Ps_one hx]
      refine Prod.ext (Subtype.ext h1) (Subtype.ext (funext fun i => ?_))
      change Pn ((PsE x hx * (g⁻¹).1) 1) (Ps x (g⁻¹ (E i))) = e i
      rw [h1, Pn_Ps hx, ← hg, F4.inv_apply])

lemma coneFrameEquiv_mk (g : StrP) :
    ((coneFrameEquiv (QuotientGroup.mk g)).1 : J) = g.1 1 ∧
    ∀ i, (coneFrameEquiv (QuotientGroup.mk g)).2.1 i = P (invJ (sqrtJ (g.1 1))) (g.1 (E i))
```

## Definition 5.23 (The logarithm)

An invariant neighbourhood of zero in `f₄` on which the exponential is a diffeomorphism onto its image, and the inverse map; on a chart with elements of norm less than `π` it is the principal matrix logarithm.

```lean
-- LogChart.lean
noncomputable def derC : Submodule ℝ (J →L[ℝ] J) where
  carrier := {Z | ∀ x y, Z (x * y) = Z x * y + x * Z y}
  zero_mem' x y := by
    change (0 : J) = 0 * y + x * 0
    rw [zero_mul, mul_zero, add_zero]
  add_mem' {A B} hA hB x y := by
    change A (x * y) + B (x * y) = (A x + B x) * y + x * (A y + B y)
    rw [hA, hB, add_mul, mul_add]; abel
  smul_mem' r A hA x y := by
    change r • A (x * y) = (r • A x) * y + x * r • A y
    rw [hA, smul_add, smul_mul_assoc, mul_smul_comm]

structure IsLogChart (B : Set (J →L[ℝ] J)) : Prop where
  open_nhds : ∃ U, IsOpen U ∧ B = U ∩ derC
  zero_mem : 0 ∈ B
  conj : ∀ (g : F4), ∀ Z ∈ B, F4.toCLM g * Z * F4.toCLM g⁻¹ ∈ B
  injOn : Set.InjOn exp B
  image : ∃ N, IsOpen N ∧ ∀ g : F4, F4.toCLM g ∈ N ↔ ∃ Z ∈ B, exp Z = F4.toCLM g
  inverse : ∃ l : (J →L[ℝ] J) → J →L[ℝ] J, ∀ Z ∈ B, l (exp Z) = Z ∧ AnalyticAt ℝ l (exp Z)

noncomputable def logF (B : Set (J →L[ℝ] J)) (g : F4) : J →L[ℝ] J := by
  classical exact if h : ∃ Z ∈ B, exp Z = F4.toCLM g then h.choose else 0

theorem exists_logChart : ∃ r > 0, ∀ r', 0 < r' → r' ≤ r →
    IsLogChart (Metric.ball (0 : J →L[ℝ] J) r' ∩ derC)
```

```lean
-- PrincipalLog.lean
-- assumes [FiniteDimensional ℝ H]
theorem skew_log_unique {X Z : H →L[ℝ] H} (hX : ∀ x y, ⟪X x, y⟫ = -⟪x, X y⟫)
    (hZ : ∀ x y, ⟪Z x, y⟫ = -⟪x, Z y⟫) (hXn : ‖X‖ < Real.pi) (hZn : ‖Z‖ < Real.pi)
    (h : exp X = exp Z) : X = Z

theorem logF_principal {B : Set (J →L[ℝ] J)} (hB : IsLogChart B) (hn : ∀ Z ∈ B, ‖Z‖ < Real.pi)
    {g : F4} (h : ∃ Z ∈ B, exp Z = F4.toCLM g) :
    ((∀ x y, ⟪logF B g x, y⟫ = -⟪x, logF B g y⟫) ∧ ‖logF B g‖ < Real.pi ∧
      exp (logF B g) = F4.toCLM g) ∧
    ∀ X : J →L[ℝ] J, (∀ x y, ⟪X x, y⟫ = -⟪x, X y⟫) → ‖X‖ < Real.pi → exp X = F4.toCLM g →
      X = logF B g

theorem exists_logChart_principal : ∃ B, IsLogChart B ∧ ∀ Z ∈ B, ‖Z‖ < Real.pi
```

## Definition 5.24 (The logarithm chart)

The pairs of `Ω × Ω` whose compact factor lies in the image of the chart of the logarithm. The set is open and invariant and contains the pairs with a common frame; on it the logarithm of the compact factor is analytic and equivariant.

```lean
-- LogDomain.lean
def Dlog (B : Set (J →L[ℝ] J)) : Set (J × J) :=
  {p | p.1 ∈ Om ∧ p.2 ∈ Om ∧ ∃ Z ∈ B, exp Z = F4.toCLM (Uc p.1 p.2)}

theorem isOpen_Dlog (hB : IsLogChart B) : IsOpen (Dlog B)

theorem logF_Uc (hB : IsLogChart B) {p : J × J} (hp : p ∈ Dlog B) :
    logF B (Uc p.1 p.2) ∈ B ∧ exp (logF B (Uc p.1 p.2)) = F4.toCLM (Uc p.1 p.2) ∧
    AnalyticAt ℝ (fun p : J × J => logF B (Uc p.1 p.2)) p

theorem Dlog_map (hB : IsLogChart B) (g : F4) (q K : J) :
    ((g q, g K) ∈ Dlog B ↔ (q, K) ∈ Dlog B) ∧
    logF B (Uc (g q) (g K)) = F4.toCLM g * logF B (Uc q K) * F4.toCLM g⁻¹

theorem flat_mem_Dlog (hB : IsLogChart B) {q K : J} (hq : q ∈ Om) (hK : K ∈ Om)
    (h : Commute (L q) (L K)) : (q, K) ∈ Dlog B
```

## Proposition 6.1 (Equivariance and the global class ceiling)

(1) `𝒰(gq, gK) = g 𝒰(q, K) g⁻¹`. (2) Two elements of the maximal torus are conjugate in `F₄` exactly if an element of the normalizer of the torus conjugates one to the other (`isConj_torF_iff`), and this conjugation depends only on the class modulo the torus, that is on the element of the Weyl group (`conj_mul_torusF`). The continuous class functions on `F₄` are the continuous functions on the torus `torF t`, `t ∈ ℝ⁴`, that are invariant under the normalizer (`class_functions_weyl`). The differential of finitely many `C¹` class functions has rank at most four. `torGen` is the Lie algebra of the torus: `torF τ = exp (torGenE τ)`, and its image is the centralizer `torDer` of the torus. That the quotient `T/W` is an alcove is not formalized.

```lean
-- Separation.lean
theorem Uc_map (g : F4) (q K : J) : Uc (g q) (g K) = g * Uc q K * g⁻¹
```

```lean
-- ClassTorus.lean
@[instance_reducible] noncomputable def F4.topology : TopologicalSpace F4 :=
  TopologicalSpace.induced F4.toCLM inferInstance

theorem class_functions_torus {Y : Type*} [TopologicalSpace Y] (φ : (Fin 4 → ℝ) → Y) :
    (Continuous φ ∧ ∀ t t', IsConj (torF t) (torF t') → φ t = φ t') ↔
      ∃! f : F4 → Y, Continuous f ∧ (∀ g u, f (g * u * g⁻¹) = f u) ∧ ∀ t, f (torF t) = φ t

theorem class_of_Uc {Y : Type*} (f : F4 → Y) (hf : ∀ g u, f (g * u * g⁻¹) = f u) (q K : J) :
    ∃ t : Fin 4 → ℝ, f (Uc q K) = f (torF t)

theorem class_rank_le_four {ι : Type*} {f : ι → F4 → ℝ} (hf : ∀ i, IsC1Class (f i)) (u : F4) :
    ∃ T : DerJ →ₗ[ℝ] (ι → ℝ), (∀ (D : DerJ) (c : ℝ → F4),
      (∀ s, F4.toCLM (c s) = F4.toCLM u * exp (s • toC (D : Module.End ℝ J))) →
        ∀ i, HasDerivAt (fun s => f i (c s)) (T D i) 0) ∧
    Module.finrank ℝ (LinearMap.range T) ≤ 4
```

```lean
-- TorusGenerator.lean
noncomputable def torGenE (τ : Fin 4 → ℝ) : Module.End ℝ J :=
  torE.symm.conj (LinearMap.prodMap 0
    (mulV fun p => (RotationSeparation.ang p τ : ℂ) * Complex.I))

noncomputable def torGen : (Fin 4 → ℝ) →ₗ[ℝ] DerJ where
  toFun τ := ⟨torGenE τ, torGenE_mem τ⟩
  map_add' τ τ' := Subtype.ext (LinearMap.ext fun x => torE.injective (by
    change torE (torGenE (τ + τ') x) = torE (torGenE τ x + torGenE τ' x)
    rw [map_add, torE_torGenE, torE_torGenE, torE_torGenE]
    refine Prod.ext (by simp) (funext fun p => ?_)
    simp [ang_add]; ring))
  map_smul' r τ := Subtype.ext (LinearMap.ext fun x => torE.injective (by
    change torE (torGenE (r • τ) x) = torE (r • torGenE τ x)
    rw [map_smul, torE_torGenE, torE_torGenE]
    refine Prod.ext (by simp) (funext fun p => ?_)
    simp [ang_smul]; ring))

theorem toCLM_torF (τ : Fin 4 → ℝ) :
    F4.toCLM (torF τ) = NormedSpace.exp (toC (torGenE τ))

theorem range_torGen : LinearMap.range torGen = torDer

theorem exists_aeval_torGenE (t : Fin 4 → ℝ) :
    ∃ P : ℝ[X], aeval (torGenE tau0) P = F4.toEnd (torF t)

theorem commute_torF_of_commute {M : Module.End ℝ J} (h : Commute M (torGenE tau0))
    (t : Fin 4 → ℝ) : Commute M (F4.toEnd (torF t))

theorem mem_torDer_of_commute {D : DerJ} (h : Commute (D : Module.End ℝ J) (torGenE tau0)) :
    D ∈ torDer
```

```lean
-- WeylConj.lean
noncomputable def torusF : Subgroup F4 where
  carrier := Set.range torF
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s + t, torF_add s t⟩
  one_mem' := ⟨0, torF_zero⟩
  inv_mem' := by
    rintro _ ⟨s, rfl⟩
    refine ⟨-s, eq_inv_of_mul_eq_one_left ?_⟩
    rw [← torF_add, neg_add_cancel, torF_zero]

theorem exists_conj_regular {t t' : Fin 4 → ℝ} {g : F4} (hg : g * torF t * g⁻¹ = torF t') :
    ∃ n : F4, n * torF t * n⁻¹ = torF t' ∧ AdJ n (torGen tau0) ∈ torDer

lemma conj_mul_torusF (n : F4) {s u : F4} (hs : s ∈ torusF) (hu : u ∈ torusF) :
    n * s * u * (n * s)⁻¹ = n * u * n⁻¹

theorem isConj_torF_iff (t t' : Fin 4 → ℝ) : IsConj (torF t) (torF t') ↔
    ∃ n ∈ Subgroup.normalizer (torusF : Set F4), n * torF t * n⁻¹ = torF t'

theorem class_functions_weyl {Y : Type*} [TopologicalSpace Y] (φ : (Fin 4 → ℝ) → Y) :
    (Continuous φ ∧ ∀ t t', (∃ n ∈ Subgroup.normalizer (torusF : Set F4),
        n * torF t * n⁻¹ = torF t') → φ t = φ t') ↔
      ∃! f : F4 → Y, Continuous f ∧ (∀ g u, f (g * u * g⁻¹) = f u) ∧ ∀ t, f (torF t) = φ t
```

## Corollary 6.2, the restriction of the invariant functions to the torus

The paper: the invariant polynomials on `f₄` form a polynomial ring with generators of the degrees 2, 6, 8, 12. In Lean there is only the restriction to the torus. Every element of `f₄` is conjugate to an element `torGen τ` of the Lie algebra of the torus, so an invariant function on `f₄` is determined by its values at `torGen τ`, `τ ∈ ℝ⁴`. The power sum `trPow k D = tr(D^k)` is invariant and homogeneous of degree `k`; at `torGen τ` it is `2(-1)^m ∑ α_p(τ)^{2m}` for `k = 2m`, `m ≠ 0`, with the sum over the twelve angles. The four generators are not formalized.

```lean
-- LieTorus.lean
noncomputable def trPow (k : ℕ) (D : DerJ) : ℝ := LinearMap.trace ℝ J ((D : Module.End ℝ J) ^ k)

theorem exists_AdJ_eq_torGen (D : DerJ) : ∃ (g : F4) (τ : Fin 4 → ℝ), AdJ g D = torGen τ

theorem invariant_eq_of_torGen {Y : Type*} {f f' : DerJ → Y} (hf : ∀ g D, f (AdJ g D) = f D)
    (hf' : ∀ g D, f' (AdJ g D) = f' D) (h : ∀ τ, f (torGen τ) = f' (torGen τ)) : f = f'

lemma trPow_AdJ (k : ℕ) (g : F4) (D : DerJ) : trPow k (AdJ g D) = trPow k D

lemma trPow_smul (k : ℕ) (r : ℝ) (D : DerJ) : trPow k (r • D) = r ^ k * trPow k D

theorem trPow_torGen {m : ℕ} (hm : m ≠ 0) (τ : Fin 4 → ℝ) : trPow (2 * m) (torGen τ) =
    2 * (-1) ^ m * ∑ p, RotationSeparation.ang p τ ^ (2 * m)
```

## Theorem 6.3 (Generic pairs and triples)

On an open dense set of full measure the stabilizer of a pair is `SU(3)`, the orbit has dimension `44` and the quotient `10`, and the ten pair words have independent differentials; a generic triple has a trivial stabilizer, an orbit of dimension `52` and a quotient of dimension `29`, `21` of which are supplied by the unary and pairwise words.

```lean
-- Words.lean
noncomputable def pairWords (x : J × J) : Fin 3 ⊕ Fin 7 → ℝ := Sum.elim (w3 x.2) (w7 x.1 x.2)

noncomputable def tripleWords (x : J × J × J) : Fin 3 ⊕ Fin 7 ⊕ Fin 11 → ℝ :=
  Sum.elim (w3 x.2.2) (Sum.elim (w7 x.2.1 x.2.2) (w11 x.1 x.2.1 x.2.2))

theorem dPair_independent {x : J × J} (h1 : LinearIndependent ℝ (g3 x.2))
    (h2 : LinearIndependent ℝ (g7 x.1 x.2)) : LinearIndependent ℝ (dPair x)

theorem dTriple_independent {x : J × J × J} (h1 : LinearIndependent ℝ (g3 x.2.2))
    (h2 : LinearIndependent ℝ (g7 x.2.1 x.2.2)) (h3 : LinearIndependent ℝ (g11 x.1 x.2.1 x.2.2)) :
    LinearIndependent ℝ (dTriple x)
```

```lean
-- Witness.lean
theorem witness_two :
    (tr zp2.toJ = 25 ∧ sig zp2.toJ = 178 ∧ nrm zp2.toJ = 354) ∧
    (tr zq2.toJ = 28 ∧ sig zq2.toJ = 204 ∧ nrm zq2.toJ = 286) ∧
    zp2.toJ ∈ Om ∧ zq2.toJ ∈ Om ∧
    (pairMinor (zp2.toJ, zq2.toJ) (fun i => i) (fun i => i)).det = 4520192 / 3 ∧
    LinearIndependent ℝ (dPair (zp2.toJ, zq2.toJ))

theorem pair_words_independent :
    IsOpen {x : J × J | LinearIndependent ℝ (dPair x)} ∧
    Dense {x : J × J | LinearIndependent ℝ (dPair x)} ∧
    ∀ [MeasurableSpace (J × J)] [BorelSpace (J × J)] (μ : MeasureTheory.Measure (J × J))
      [μ.IsAddHaarMeasure], μ {x | ¬ LinearIndependent ℝ (dPair x)} = 0

theorem witness_one :
    (tr zp1.toJ = 25 ∧ sig zp1.toJ = 151 ∧ nrm zp1.toJ = 52) ∧
    (tr zq1.toJ = 29 ∧ sig zq1.toJ = 225 ∧ nrm zq1.toJ = 328) ∧
    (tr zk1.toJ = 22 ∧ sig zk1.toJ = 120 ∧ nrm zk1.toJ = 101) ∧
    zp1.toJ ∈ Om ∧ zq1.toJ ∈ Om ∧ zk1.toJ ∈ Om ∧
    (tripleMinor (zp1.toJ, zq1.toJ, zk1.toJ) (fun i => i) (fun i => i) (fun i => i)).det =
      67109845982021353472 / 243 ∧
    LinearIndependent ℝ (dTriple (zp1.toJ, zq1.toJ, zk1.toJ))

theorem triple_words_independent :
    IsOpen {x : J × J × J | LinearIndependent ℝ (dTriple x)} ∧
    Dense {x : J × J × J | LinearIndependent ℝ (dTriple x)} ∧
    ∀ [MeasurableSpace (J × J × J)] [BorelSpace (J × J × J)]
      (μ : MeasureTheory.Measure (J × J × J)) [μ.IsAddHaarMeasure],
      μ {x | ¬ LinearIndependent ℝ (dTriple x)} = 0
```

```lean
-- GenericPairs.lean
noncomputable def nineWords (q K : J) : Fin 9 → J :=
  ![1, q, q * q, K, K * K, q * K, (q * q) * K, q * (K * K), (q * q) * (K * K)]

def IsGeneric (q K : J) : Prop := LinearIndependent ℝ (nineWords q K)

theorem generic_open_dense : IsOpen {p : J × J | IsGeneric p.1 p.2} ∧
    Dense {p : J × J | IsGeneric p.1 p.2}

theorem generic_ae [MeasurableSpace (J × J)] [BorelSpace (J × J)]
    (μ : MeasureTheory.Measure (J × J)) [μ.IsAddHaarMeasure] :
    μ {p | ¬ IsGeneric p.1 p.2} = 0

def stabPair (q K : J) : Subgroup F4 where
  carrier := {f | f q = q ∧ f K = K}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' {f g} hf hg := by
    refine ⟨?_, ?_⟩
    · rw [F4.mul_apply, hg.1, hf.1]
    · rw [F4.mul_apply, hg.2, hf.2]
  inv_mem' {f} hf := by
    refine ⟨?_, ?_⟩
    · nth_rw 1 [← hf.1]; rw [F4.inv_apply]
    · nth_rw 1 [← hf.2]; rw [F4.inv_apply]

theorem generic_stabilizer {q K : J} (h : IsGeneric q K) :
    (∃ g : F4, g q ∈ HC ∧ g K ∈ HC ∧
      ∀ f, f ∈ stabPair q K ↔ ∃ h : SU3, f = g⁻¹ * act (1, h) * g) ∧
    Nonempty (SU3 ≃* stabPair q K)
```

```lean
-- Torus.lean
theorem pathConnected_SU3 : PathConnectedSpace SU3
```

```lean
-- Complement.lean
noncomputable def stabDer (q K : J) : Submodule ℝ DerJ where
  carrier := {D | (D : Module.End ℝ J) q = 0 ∧ (D : Module.End ℝ J) K = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {D D'} h h' := ⟨by
    change (D : Module.End ℝ J) q + (D' : Module.End ℝ J) q = 0
    rw [h.1, h'.1, add_zero], by
    change (D : Module.End ℝ J) K + (D' : Module.End ℝ J) K = 0
    rw [h.2, h'.2, add_zero]⟩
  smul_mem' r D h := ⟨by
    change r • (D : Module.End ℝ J) q = 0
    rw [h.1, smul_zero], by
    change r • (D : Module.End ℝ J) K = 0
    rw [h.2, smul_zero]⟩

theorem generic_pair_dims {q K : J} (h : IsGeneric q K) :
    Module.finrank ℝ (stabDer q K) = 8 ∧
    Module.finrank ℝ (LinearMap.range (((LinearMap.applyₗ q).prod (LinearMap.applyₗ K)) ∘ₗ
      DerJ.toSubmodule.subtype : DerJ →ₗ[ℝ] J × J)) = 44 ∧
    Module.finrank ℝ (J × J) = 54
```

```lean
-- Triples.lean
noncomputable def trWords (x : J × J × J) :
    Fin 9 ⊕ Fin 9 ⊕ (Fin 9 × Fin 9) ⊕ (Fin 9 × Fin 9 × Fin 9) → J :=
  Sum.elim (nineWords x.1 x.2.1) (Sum.elim (fun i => nineWords x.1 x.2.1 i * x.2.2)
    (Sum.elim (fun i => nineWords x.1 x.2.1 i.1 * (nineWords x.1 x.2.1 i.2 * x.2.2))
      fun i => nineWords x.1 x.2.1 i.1 *
        (nineWords x.1 x.2.1 i.2.1 * (nineWords x.1 x.2.1 i.2.2 * x.2.2))))

def IsGenericTriple (x : J × J × J) : Prop := Submodule.span ℝ (Set.range (trWords x)) = ⊤

theorem generic_triples_open_dense :
    IsOpen {x : J × J × J | IsGenericTriple x} ∧ Dense {x : J × J × J | IsGenericTriple x} ∧
    ∀ [MeasurableSpace (J × J × J)] [BorelSpace (J × J × J)]
      (μ : MeasureTheory.Measure (J × J × J)) [μ.IsAddHaarMeasure],
      μ {x | ¬ IsGenericTriple x} = 0

theorem generic_triple_stabilizer {x : J × J × J} (h : IsGenericTriple x) {g : F4}
    (h1 : g x.1 = x.1) (h2 : g x.2.1 = x.2.1) (h3 : g x.2.2 = x.2.2) : g = 1

theorem pair_words_coordinates {x : J × J} (h1 : IsGeneric x.1 x.2)
    (h2 : LinearIndependent ℝ (dPair x)) :
    (⨅ i, LinearMap.ker (dPair x i).toLinearMap) = LinearMap.range (orb2 x) ∧
    Module.finrank ℝ (LinearMap.range (orb2 x)) = 44 ∧
    Module.finrank ℝ ((J × J) ⧸ LinearMap.range (orb2 x)) = 10

theorem triple_dims {x : J × J × J} (h : IsGenericTriple x) :
    Module.finrank ℝ (LinearMap.range (orb3 x)) = 52 ∧
    Module.finrank ℝ ((J × J × J) ⧸ LinearMap.range (orb3 x)) = 29 ∧
    LinearMap.range (orb3 x) ≤ ⨅ i, LinearMap.ker (dTriple x i).toLinearMap ∧
    (LinearIndependent ℝ (dTriple x) →
      Module.finrank ℝ (⨅ i, LinearMap.ker (dTriple x i).toLinearMap : Submodule ℝ (J × J × J)) =
        Module.finrank ℝ (LinearMap.range (orb3 x)) + 8)
```

## Remark 6.5, the ten words separate the orbits, first step

Two pairs with the same ten words lie in one orbit of `F₄`, if one element has three distinct eigenvalues. In Lean the hypothesis is that `e, p, p²` are linearly independent (`pairWords_separate`), or the same for the second element (`pairWords_separate'`). It holds for the generic pairs. `exists_normal_form` gives the step of the proof that moves the other element: an automorphism that preserves the diagonal entries and the norms of the off-diagonal entries of every element (`IsDN`) takes `x` to the element with the entries `nfEn`, which depend only on the three norms and on the real part of the product of the three entries. The second step, for two elements that both have a repeated eigenvalue, is not formalized.

```lean
-- OrbitSeparation.lean
structure IsDN (g : F4) : Prop where
  dg : ∀ x k, (g x).dg k = x.dg k
  nsq : ∀ x k, Oct.normSq ((g x).en k) = Oct.normSq (x.en k)

noncomputable def nfEn (n : Fin 3 → ℝ) (τ : ℝ) : Fin 3 → Oct :=
  if n 0 = 0 ∨ n 1 = 0 then fun k => ofR √(n k)
  else ![ofR √(n 0), ofR √(n 1),
    oc ⟨τ / (√(n 0) * √(n 1)), √(n 2 - (τ / (√(n 0) * √(n 1))) ^ 2)⟩ 0]

theorem exists_normal_form (x : J) : ∃ g : F4, IsDN g ∧ ∀ k, (g x).en k =
    nfEn (fun k => Oct.normSq (x.en k)) (((x.en 0 * x.en 1) * x.en 2).re) k

theorem pairWords_separate {p q p' q' : J} (hp : LinearIndependent ℝ ![1, p, p * p])
    (h : pairWords (p, q) = pairWords (p', q')) : ∃ g : F4, g p = p' ∧ g q = q'

theorem pairWords_separate' {p q p' q' : J} (hq : LinearIndependent ℝ ![1, q, q * q])
    (h : pairWords (p, q) = pairWords (p', q')) : ∃ g : F4, g p = p' ∧ g q = q'

theorem pairWords_eq_iff {x : J × J} (hx : LinearIndependent ℝ ![1, x.1, x.1 * x.1])
    (x' : J × J) : pairWords x' = pairWords x ↔ ∃ g : F4, x' = (g x.1, g x.2)

theorem IsGeneric.pairWords_eq_iff (h : IsGeneric q K) (p : J × J) :
    pairWords p = pairWords (q, K) ↔ ∃ g : F4, p = (g q, g K)
```

## Theorem 6.6 (Invariant-matched transport separation)

For `g` in `Stab(q)` the pairs `(q, K)` and `(q, gK)` have the same invariants and conjugate compact factors; if `g` does not commute with `𝒰(q, K)`, the transports differ at every `w` outside of a proper subspace.

```lean
-- Separation.lean
theorem separation_invariants (hg : g q = q) {α : Type*} (f : J → J → α)
    (hf : ∀ (h : F4) (x y : J), f (h x) (h y) = f x y) : f q (g K) = f q K

theorem separation_class (hg : g q = q) :
    Uc q (g K) = g * Uc q K * g⁻¹ ∧
    (∀ {α : Type*} (χ : F4 → α), (∀ h u : F4, χ (h * u * h⁻¹) = χ u) →
      χ (Uc q (g K)) = χ (Uc q K)) ∧
    (∀ {W : Type*} [AddCommGroup W] [Module ℝ W] (ρ : Representation ℝ F4 W) (k : ℕ),
      LinearMap.trace ℝ W (ρ (Uc q (g K)) ^ k) = LinearMap.trace ℝ W (ρ (Uc q K) ^ k)) ∧
    LinearMap.trace ℝ J (adjoint (1 - (Uc q (g K)).1.toLinearMap) *
        (1 - (Uc q (g K)).1.toLinearMap)) =
      LinearMap.trace ℝ J (adjoint (1 - (Uc q K).1.toLinearMap) *
        (1 - (Uc q K).1.toLinearMap))

theorem separation_kernel (hc : ¬ Commute g (Uc q K)) {A : Module.End ℝ J}
    (hA : A = (Uc q K).1.toLinearMap - (g * Uc q K * g⁻¹).1.toLinearMap) :
    (∀ w ∉ LinearMap.ker A, Uc q K w ≠ (g * Uc q K * g⁻¹) w) ∧ LinearMap.ker A ≠ ⊤ ∧
    IsClosed (LinearMap.ker A : Set J) ∧ interior (LinearMap.ker A : Set J) = ∅ ∧
    ∀ [MeasurableSpace J] [BorelSpace J] (μ : MeasureTheory.Measure J) [μ.IsAddHaarMeasure],
      μ (LinearMap.ker A : Set J) = 0

theorem exists_separated_pair : ∃ q ∈ Om, ∃ K ∈ Om, ∃ g : F4, g q = q ∧ ¬ Commute g (Uc q K)
```

## Corollary 6.8 (The separation rank has a universal ceiling)

`rank(g₁ - g₂) ≤ 24` for two automorphisms, with equality if and only if no short root is trivial at the torus element of `g₂⁻¹g₁`.

```lean
-- FixedFrame.lean
noncomputable def torF (t : Fin 4 → ℝ) : F4 := F4.ofAut (torAut .O t)

theorem exists_torF (g : F4) : ∃ (h : F4) (t : Fin 4 → ℝ), g = h * torF t * h⁻¹

theorem finrank_fix_roots {g h : F4} {t : Fin 4 → ℝ} (e : g = h * torF t * h⁻¹) :
    Module.finrank ℝ (fixJ g) =
      3 + 2 * Nat.card {p : Pl // ∃ n : ℤ, ang p t = 2 * Real.pi * n}

theorem ker_sub_eq (U₁ U₂ : F4) :
    LinearMap.ker (F4.toEnd U₁ - F4.toEnd U₂) = fixJ (U₂⁻¹ * U₁)

theorem rank_sub_le (U₁ U₂ : F4) :
    Module.finrank ℝ (LinearMap.range (F4.toEnd U₁ - F4.toEnd U₂)) ≤ 24 ∧
      (Module.finrank ℝ (LinearMap.range (F4.toEnd U₁ - F4.toEnd U₂)) = 24 ↔
        Module.finrank ℝ (fixJ (U₂⁻¹ * U₁)) = 3)

theorem rank_sub_eq_iff_roots {U₁ U₂ h : F4} {t : Fin 4 → ℝ}
    (e : U₂⁻¹ * U₁ = h * torF t * h⁻¹) :
    Module.finrank ℝ (LinearMap.range (F4.toEnd U₁ - F4.toEnd U₂)) = 24 ↔
      ∀ p : Pl, ¬ ∃ n : ℤ, ang p t = 2 * Real.pi * n

theorem rank_sub_eq_iff_SU3 {U₁ U₂ h : F4} {W : SU3} {w : Fin 3 → ℂ} (hw : IsEig W w)
    (e : U₂⁻¹ * U₁ = h * act (W, 1) * h⁻¹) :
    Module.finrank ℝ (LinearMap.range (F4.toEnd U₁ - F4.toEnd U₂)) = 24 ↔
      (∀ k, w k ≠ 1) ∧ ∀ i j, i ≠ j → w i ≠ w j
```

## Corollary 6.9 (Exact probe counts)

The map `D ↦ (D p₁, …, D p_m)` in general position: the kernels have the dimensions `28, 8, 0` on `Der(J)` (injective from `m = 3`) and `52, 28, 8, 0` on `str(J)` (injective from `m = 4`).

```lean
-- Probes.lean
def GenPos : {m : ℕ} → (Fin m → J) → Prop
  | 0, _ => True
  | 1, x => IsRegular (x 0)
  | 2, x => IsGeneric (x 0) (x 1)
  | _ + 3, x => IsGenericTriple (x 0, x 1, x 2)

def annDim : ℕ → ℕ
  | 0 => 52
  | 1 => 28
  | 2 => 8
  | _ + 3 => 0

theorem genPos_open_dense (m : ℕ) : IsOpen {x : Fin m → J | GenPos x} ∧
    Dense {x : Fin m → J | GenPos x} ∧
    ∀ [MeasurableSpace (Fin m → J)] [BorelSpace (Fin m → J)]
      (μ : MeasureTheory.Measure (Fin m → J)) [μ.IsAddHaarMeasure],
      μ {x | ¬ GenPos x} = 0

theorem probes_der (m : ℕ) :
    (∀ x : Fin m → J, GenPos x → Module.finrank ℝ (derAnn x) = annDim m ∧
      (Function.Injective (fun (D : DerJ) (i : Fin m) => D.1 (x i)) ↔ 3 ≤ m)) ∧
    (m ≤ 2 → ∀ x : Fin m → J,
      ¬ Function.Injective (fun (D : DerJ) (i : Fin m) => D.1 (x i)))

def GenPosS {m : ℕ} (y : J × (Fin m → J)) : Prop :=
  y.1 ∈ Om ∧ GenPos fun i => Pn y.1 (y.2 i)

theorem genPosS_open_dense (m : ℕ) : IsOpen {y : J × (Fin m → J) | GenPosS y} ∧
    Om ×ˢ Set.univ ⊆ closure {y : J × (Fin m → J) | GenPosS y} ∧
    ∀ [MeasurableSpace (J × (Fin m → J))] [BorelSpace (J × (Fin m → J))]
      (μ : MeasureTheory.Measure (J × (Fin m → J))) [μ.IsAddHaarMeasure],
      μ {y | y.1 ∈ Om ∧ ¬ GenPosS y} = 0

theorem probes_str (m : ℕ) :
    (∀ y : J × (Fin m → J), GenPosS y →
      Module.finrank ℝ (strAnn (Fin.cons y.1 y.2 : Fin (m + 1) → J)) = annDim m ∧
      (Function.Injective (fun (A : strJ) (i : Fin (m + 1)) =>
        A.1 ((Fin.cons y.1 y.2 : Fin (m + 1) → J) i)) ↔ 4 ≤ m + 1)) ∧
    (m + 1 ≤ 3 → ∀ y : J × (Fin m → J), y.1 ∈ Om →
      ¬ Function.Injective (fun (A : strJ) (i : Fin (m + 1)) =>
        A.1 ((Fin.cons y.1 y.2 : Fin (m + 1) → J) i)))
```

```lean
-- StructureStab.lean
def strAnn {ι : Type*} (x : ι → J) : Submodule ℝ strJ where
  carrier := {A | ∀ i, A.1 (x i) = 0}
  zero_mem' _ := rfl
  add_mem' {A B} hA hB i := by
    change A.1 (x i) + B.1 (x i) = 0
    rw [hA i, hB i, add_zero]
  smul_mem' r A hA i := by
    change r • A.1 (x i) = 0
    rw [hA i, smul_zero]

theorem strAnn_invertible {p : J} (hp : nrm p ≠ 0) :
    Module.finrank ℝ (strAnn fun _ : Fin 1 => p) = 52

theorem strAnn_conj {p : J} (hN : nrm p ≠ 0) :
    (∃ T ∈ StrP, ∀ A ∈ strJ, A p = 0 ↔ T⁻¹.toLinearMap * A * T.toLinearMap ∈ DerJ) ↔
      p ∈ Om ∨ -p ∈ Om
```

## Proposition 6.12 (The compact factor lies in the complementary SU(3))

The centralizer of the stabilizer of a generic pair is `SU(3)`, it contains `𝒰(q, K)`, and its Lie algebra contains the logarithm.

```lean
-- Decomposition.lean
noncomputable def derEquiv : DerData ≃ₗ[ℝ] DerJ :=
  LinearEquiv.ofBijective cder ⟨cder_injective, by
    have h : Module.finrank ℝ DerData = Module.finrank ℝ DerJ := by
      rw [finrank_DerJ, Module.finrank_prod, Module.finrank_prod, finrank_su3,
        Module.finrank_pi_fintype]
      simp [finrank_Sym3]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1 cder_injective⟩
```

```lean
-- PairFactor.lean
theorem centralizer_h {D : DerJ} :
    (∀ X, ⁅D, hInc X⁆ = 0) ↔ D ∈ LinearMap.range hInc'

theorem centralizer_H {g : F4} :
    (∀ h : SU3, g * act (1, h) = act (1, h) * g) ↔ ∃ W : SU3, g = act (W, 1)

theorem generic_pair_factors {q K : J} (h : IsGeneric q K) : ∃ g : F4, g q ∈ HC ∧ g K ∈ HC ∧
    (∀ f, f ∈ stabPair q K ↔ ∃ a : SU3, f = g⁻¹ * act (1, a) * g) ∧
    (∀ f, (∀ a ∈ stabPair q K, f * a = a * f) ↔ ∃ W : SU3, f = g⁻¹ * act (W, 1) * g) ∧
    (∀ D, D ∈ stabDer q K ↔ ∃ X, D = AdJ g⁻¹ (hInc X)) ∧
    (∀ D, D ∈ cenDer q K ↔ ∃ Z, D = AdJ g⁻¹ (hInc' Z))

theorem Uc_commutes {q K : J} {f : F4} (hf : f ∈ stabPair q K) : f * Uc q K = Uc q K * f

theorem log_Uc_mem {q K : J} (h : IsGeneric q K) {B : Set (J →L[ℝ] J)} (hB : IsLogChart B) :
    ∃ D ∈ cenDer q K, toC (D : Module.End ℝ J) = logF B (Uc q K)

theorem cenDer_finrank {q K : J} (h : IsGeneric q K) :
    Module.finrank ℝ (stabDer q K) = 8 ∧ Module.finrank ℝ (cenDer q K) = 8
```

## Proposition 6.14 (The weights that control the stratum)

The eigenvalues of the compact factor on `J` and on `f₄` from the eigenvalues `w₁, w₂, w₃` of `W`; the decomposition of `J` and of `f₄ = 𝔥 ⊕ 𝔥' ⊕ 𝔪`; the dimensions of the fixed spaces on `𝔥'` and on `𝔪`; the three criteria.

```lean
-- ModelSpectrum.lean
def HasSpec (f : Module.End ℝ E) (w : Fin 3 → ℂ) : Prop :=
  ∃ e : E ≃ₗ[ℝ] Mod27, f = e.symm.conj (modA (cf w))

theorem HasSpec.charpoly [Module.Finite ℝ E] (h : HasSpec f w) : f.charpoly =
    (X - 1) ^ 3 * ((∏ k, quadP (w (k + 1) * conj (w (k + 2)))) * (∏ k, quadP (w k)) ^ 3)
```

```lean
-- PolarSpectrum.lean
def PolarEig (q K : J) (w : Fin 3 → ℂ) : Prop :=
  ∃ (g : F4) (a b s : M3) (W : SU3), a.PosDef ∧ b.PosDef ∧ s.PosDef ∧ a * b = s * (W : M3) ∧
    g q = phi (a * a) ∧ g K = phi (b * b) ∧ IsEig W w

theorem exists_polarEig {q K : J} (hq : q ∈ Om) (hK : K ∈ Om) : ∃ w, PolarEig q K w

theorem polar_charpoly (h : PolarEig q K w) :
    (F4.toEnd (Uc q K)).charpoly.map (algebraMap ℝ ℂ) =
      (X - 1) ^ 3 * ((∏ k, ((X - C (w (k + 1) / w (k + 2))) * (X - C (w (k + 2) / w (k + 1))))) *
        (∏ k, ((X - C (w k)) * (X - C (w k)⁻¹))) ^ 3)

theorem finrank_fix_eq_three_iff (h : PolarEig q K w) :
    Module.finrank ℝ (LinearMap.ker (F4.toEnd (Uc q K) - 1)) = 3 ↔
      (∀ k, w k ≠ 1) ∧ ∀ i j, i ≠ j → w i ≠ w j
```

```lean
-- AdjointSpectrum.lean
theorem charpoly_Ad (h : PolarEig q K w) : (AdJ (Uc q K)).toLinearMap.charpoly =
    (X - 1) ^ 10 * ((∏ k, quadP (w (k + 1) * conj (w (k + 2)))) *
      (∏ k, quadP (w k ^ 2) * quadP (w k)) ^ 3)
```

```lean
-- ComplexCopy.lean
lemma act_phi (W h : SU3) {y : M3} (hy : y.IsHermitian) :
    act (W, h) (phi y) = phi ((W : M3) * y * (W : M3)ᴴ)

lemma act_psi (W h : SU3) (m : M3) :
    act (W, h) (psi m) = psi (cj (W : M3) * m * (h : M3)ᴴ)
```

```lean
-- WeightSplit.lean
noncomputable def mDer (q K : J) : Submodule ℝ DerJ := (stabDer q K ⊔ cenDer q K)ᗮ

theorem weights_finrank (hg : IsGeneric q K) (hw : PolarEig q K w) :
    IsCompl (stabDer q K ⊔ cenDer q K) (mDer q K) ∧ Disjoint (stabDer q K) (cenDer q K) ∧
    Module.finrank ℝ (stabDer q K) = 8 ∧ Module.finrank ℝ (cenDer q K) = 8 ∧
    Module.finrank ℝ (mDer q K) = 36 ∧
    Module.finrank ℝ ((cenDer q K ⊓ zDer (Uc q K) : Submodule ℝ DerJ)) =
      2 + 2 * #{k | w (k + 1) = w (k + 2)} ∧
    Module.finrank ℝ ((mDer q K ⊓ zDer (Uc q K) : Submodule ℝ DerJ)) =
      6 * (#{k | w k = 1} + #{k | w k ^ 2 = 1})

theorem weights_criteria (hg : IsGeneric q K) {t : Fin 3 → ℝ} (hw : PolarEig q K (tor t)) :
    (Module.finrank ℝ ((cenDer q K ⊓ zDer (Uc q K) : Submodule ℝ DerJ)) = 2 ↔
      ∀ i j, i ≠ j → ¬ ∃ n : ℤ, t i - t j = n) ∧
    (mDer q K ⊓ zDer (Uc q K) = ⊥ ↔ ∀ k, ¬ ∃ n : ℤ, t k = n / 2) ∧
    (Module.finrank ℝ (LinearMap.ker (F4.toEnd (Uc q K) - 1)) = 3 ↔
      (∀ k, ¬ ∃ n : ℤ, t k = n) ∧ ∀ i j, i ≠ j → ¬ ∃ n : ℤ, t i - t j = n)

theorem weights_torus (hg : IsGeneric q K) (hw : PolarEig q K w) :
    ∃ T : Submodule ℝ DerJ, Module.finrank ℝ T = 2 ∧ T ≤ cenDer q K ⊓ zDer (Uc q K) ∧
      (∀ D ∈ T, ∀ D' ∈ T, ⁅D, D'⁆ = 0) ∧
      (∀ D ∈ cenDer q K, (∀ D' ∈ T, ⁅D, D'⁆ = 0) → D ∈ T) ∧
      (cenDer q K ⊓ zDer (Uc q K) = T ↔ ∀ i j, i ≠ j → w i ≠ w j)
```

## Theorem 6.15 (Every pair lies in a copy of H₃(ℂ))

(1)–(3) The fixed subalgebra of the stabilizer of a generic pair is isomorphic to `H₃(ℂ)` and contains the pair; under every isomorphism the compact factor is `W·W*`, with `W` the unitary factor of `q^{1/2}K^{1/2}`; the spectrum of `𝒰`, and the angles for every isomorphism. (4) Every pair of elements of `J`, generic or not, lies in a copy of `H₃(ℂ)` (`exists_copy_mem`). Two subalgebras with unit `e` that are isomorphic to `H₃(ℂ)` are conjugate under `F₄` (`copy_conj`), and two embeddings `χ, χ'` satisfy `g ∘ χ = χ'` for some `g` in `F₄` (`IsCopy.conj`). For a pair of `Ω × Ω` in the image of any embedding, `𝒰` is conjugate to `act (W, 1)` with the unitary factor `W` (`IsCopy.Uc_conj`), so its characteristic polynomial is given by the eigenvalues of `W` (`IsCopy.polarEig`, `polar_charpoly`).

```lean
-- ComplexCopy.lean
noncomputable def phi : M3 →ₗ[ℝ] J where
  toFun y := J.mk (fun k => (y k k).re) fun k => oc (y (k + 1) (k + 2)) 0
  map_add' x y := J.ext (fun k => by simp) fun k => by simp [oc_add]
  map_smul' r y := J.ext (fun k => by simp) fun k => by simp [oc_smul]

noncomputable def psi : M3 →ₗ[ℝ] J where
  toFun m := J.mk 0 fun k => oc 0 (m k)
  map_add' x y := J.ext (fun k => by simp) fun k => by simp [oc_add]; rfl
  map_smul' r y := J.ext (fun k => by simp) fun k => by simp [oc_smul]; rfl

noncomputable def act : SU3 × SU3 →* F4 where
  toFun p := actF p.1 p.2
  map_one' := F4.ext fun x => by
    rw [actF_apply]; exact actL_one x
  map_mul' p p' := F4.ext fun x => by
    rw [F4.mul_apply, actF_apply, actF_apply, actF_apply, actL_mul]; rfl

theorem P_phi {x y : M3} (hx : x.IsHermitian) (hy : y.IsHermitian) :
    P (phi x) (phi y) = phi (x * y * x)

theorem P_phi_psi {x : M3} (hx : x.IsHermitian) (m : M3) :
    P (phi x) (psi m) = psi (cj (adjugate x) * m)
```

```lean
-- PairCopy.lean
theorem exists_pair_copy (x y : J) : ∃ g : F4, (∃ d, g x = diag d) ∧ mp (g x) = 0 ∧
    mp (g y) = 0

theorem polar_factor {a b s W : M3} (ha : a.PosDef) (hb : b.PosDef) (hs : s.PosDef)
    (hW : W ∈ unitaryGroup (Fin 3) ℂ) (h : a * b = s * W) :
    s * s = a * (b * b) * a ∧ W ∈ specialUnitaryGroup (Fin 3) ℂ

theorem Uc_copy {a b s : M3} {W : SU3} (ha : a.PosDef) (hb : b.PosDef) (hs : s.PosDef)
    (h : a * b = s * (W : M3)) : Uc (phi (a * a)) (phi (b * b)) = act (W, 1)

theorem exists_Uc_copy {q K : J} (hq : q ∈ Om) (hK : K ∈ Om) :
    ∃ (g : F4) (a b s : M3) (W : SU3), a.PosDef ∧ b.PosDef ∧ s.PosDef ∧ a * b = s * (W : M3) ∧
      g q = phi (a * a) ∧ g K = phi (b * b) ∧ g * Uc q K * g⁻¹ = act (W, 1)
```

```lean
-- PairFactor.lean
def fixStab (q K : J) : Submodule ℝ J where
  carrier := {x | ∀ f ∈ stabPair q K, f x = x}
  zero_mem' f _ := F4.map_zero f
  add_mem' {x y} h h' f hf := by rw [F4.map_add, h f hf, h' f hf]
  smul_mem' r x h f hf := by rw [F4.map_smul, h f hf]

theorem fixStab_generic {q K : J} (h : IsGeneric q K) :
    (∃ g : F4, ∀ x, x ∈ fixStab q K ↔ g x ∈ HC) ∧ Module.finrank ℝ (fixStab q K) = 9 ∧
    1 ∈ fixStab q K ∧ q ∈ fixStab q K ∧ K ∈ fixStab q K ∧
    ∀ x ∈ fixStab q K, ∀ y ∈ fixStab q K, x * y ∈ fixStab q K
```

```lean
-- PolarSpectrum.lean
theorem polar_charpoly (h : PolarEig q K w) :
    (F4.toEnd (Uc q K)).charpoly.map (algebraMap ℝ ℂ) =
      (X - 1) ^ 3 * ((∏ k, ((X - C (w (k + 1) / w (k + 2))) * (X - C (w (k + 2) / w (k + 1))))) *
        (∏ k, ((X - C (w k)) * (X - C (w k)⁻¹))) ^ 3)
```

```lean
-- CopyIso.lean
def Herm3 : Submodule ℝ M3 where
  carrier := {y | y.IsHermitian}
  zero_mem' := conjTranspose_zero
  add_mem' h h' := h.add h'
  smul_mem' r _ h := herm_rsmul r h

noncomputable def hmul (x y : Herm3) : Herm3 :=
  ⟨(1 / 2 : ℝ) • ((x : M3) * y + (y : M3) * x), herm_jmul x.2 y.2⟩

structure IsCopy (χ : Herm3 →ₗ[ℝ] J) : Prop where
  map_one : χ hone = 1
  map_mul : ∀ x y, χ (hmul x y) = χ x * χ y

theorem fixStab_iso {q K : J} (h : IsGeneric q K) :
    ∃ (g : F4) (χ : Herm3 ≃ₗ[ℝ] fixStab q K),
      IsCopy ((fixStab q K).subtype ∘ₗ χ.toLinearMap) ∧ ∀ y, (χ y : J) = g⁻¹ (phi (y : M3))

theorem generic_Uc_iso {q K : J} (hq : q ∈ Om) (hK : K ∈ Om) (χ : Herm3 ≃ₗ[ℝ] fixStab q K)
    (hχ : IsCopy ((fixStab q K).subtype ∘ₗ χ.toLinearMap)) :
    ∃ (a b s : Herm3) (W : M3), (a : M3).PosDef ∧ (b : M3).PosDef ∧ (s : M3).PosDef ∧
      q = χ (hsq a) ∧ K = χ (hsq b) ∧
      (a : M3) * b = (s : M3) * W ∧ (s : M3) * s = (a : M3) * ((b : M3) * b) * a ∧
      W ∈ specialUnitaryGroup (Fin 3) ℂ ∧
      ∀ y : Herm3, Uc q K (χ y) = χ (hconj W y)
```

```lean
-- CopyAngles.lean
noncomputable def hermEquiv : Herm3 ≃ₗ[ℝ] (Fin 3 → ℝ) × (Fin 3 → ℂ) where
  toFun y := (fun i => ((y : M3) i i).re, fun k => (y : M3) (k + 1) (k + 2))
  map_add' x y := rfl
  map_smul' r x := Prod.ext (funext fun i => by
    change ((r • (x : M3)) i i).re = r * ((x : M3) i i).re
    rw [Matrix.smul_apply, Complex.smul_re, smul_eq_mul]) rfl
  invFun p := ⟨!![(p.1 0 : ℂ), p.2 2, conj (p.2 1); conj (p.2 2), p.1 1, p.2 0;
    p.2 1, conj (p.2 0), p.1 2], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [conjTranspose]⟩
  left_inv y := Subtype.ext (by
    have h : ∀ i j, conj ((y : M3) i j) = (y : M3) j i := fun i j =>
      congrFun (congrFun (show (y : M3)ᴴ = y from y.2) j) i
    ext i j
    fin_cases i <;> fin_cases j
    · exact (herm_diag_re y 0).symm
    · rfl
    · exact h 2 0
    · exact h 0 1
    · exact (herm_diag_re y 1).symm
    · rfl
    · rfl
    · exact h 1 2
    · exact (herm_diag_re y 2).symm)
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i <;> simp
    · fin_cases i <;> rfl

theorem generic_Uc_angles (hq : q ∈ Om) (hK : K ∈ Om) (hg : IsGeneric q K)
    (χ : Herm3 ≃ₗ[ℝ] fixStab q K) (hχ : IsCopy ((fixStab q K).subtype ∘ₗ χ.toLinearMap))
    {a b s : Herm3} {W : SU3} (ha : (a : M3).PosDef) (hb : (b : M3).PosDef)
    (hs : (s : M3).PosDef) (hqa : q = χ (hsq a)) (hKb : K = χ (hsq b))
    (hp : (a : M3) * b = (s : M3) * W) {w : Fin 3 → ℂ} (hw : IsEig W w) :
    (∃ g : F4, g * Uc q K * g⁻¹ = act (W, 1)) ∧
    (F4.toEnd (Uc q K)).charpoly.map (algebraMap ℝ ℂ) = (Polynomial.X - 1) ^ 3 *
      ((∏ k, ((Polynomial.X - Polynomial.C (w (k + 1) / w (k + 2))) *
        (Polynomial.X - Polynomial.C (w (k + 2) / w (k + 1))))) *
      (∏ k, ((Polynomial.X - Polynomial.C (w k)) *
        (Polynomial.X - Polynomial.C (w k)⁻¹))) ^ 3) ∧
    ∀ (χ' : Herm3 ≃ₗ[ℝ] fixStab q K), IsCopy ((fixStab q K).subtype ∘ₗ χ'.toLinearMap) →
      ∀ (a' b' s' : Herm3) (W' : SU3), (a' : M3).PosDef → (b' : M3).PosDef → (s' : M3).PosDef →
        q = χ' (hsq a') → K = χ' (hsq b') → (a' : M3) * b' = (s' : M3) * W' →
        IsEig W' w ∨ IsEig W' fun k => (w k)⁻¹
```

```lean
-- CopyConj.lean
theorem exists_copy_mem (q K : J) : ∃ χ : Herm3 →ₗ[ℝ] J, IsCopy χ ∧
    q ∈ LinearMap.range χ ∧ K ∈ LinearMap.range χ

theorem IsCopy.exists_conj (h : IsCopy χ) : ∃ g : F4, ∀ y : Herm3, g (χ y) = phi (y : M3)

theorem IsCopy.conj (h : IsCopy χ) (h' : IsCopy χ') : ∃ g : F4, ∀ y : Herm3, g (χ y) = χ' y

theorem IsCopy.injective (h : IsCopy χ) : Function.Injective χ

theorem IsCopy.range_conj (h : IsCopy χ) :
    ∃ g : F4, ∀ x, x ∈ LinearMap.range χ ↔ g x ∈ HC

theorem copy_conj {B B' : Submodule ℝ J} (χ : Herm3 ≃ₗ[ℝ] B)
    (hχ : IsCopy (B.subtype ∘ₗ χ.toLinearMap)) (χ' : Herm3 ≃ₗ[ℝ] B')
    (hχ' : IsCopy (B'.subtype ∘ₗ χ'.toLinearMap)) : ∃ g : F4, ∀ x, x ∈ B ↔ g x ∈ B'

theorem IsCopy.Uc_conj (h : IsCopy χ) {q K : J} (hq : q ∈ Om) (hK : K ∈ Om)
    (hq' : q ∈ LinearMap.range χ) (hK' : K ∈ LinearMap.range χ) :
    ∃ (g : F4) (a b s : Herm3) (W : SU3), (∀ y : Herm3, g (χ y) = phi (y : M3)) ∧
      (a : M3).PosDef ∧ (b : M3).PosDef ∧ (s : M3).PosDef ∧ (a : M3) * b = (s : M3) * W ∧
      q = χ (hsq a) ∧ K = χ (hsq b) ∧ g * Uc q K * g⁻¹ = act (W, 1)

theorem IsCopy.polarEig (h : IsCopy χ) {a b s : Herm3} {W : SU3} (ha : (a : M3).PosDef)
    (hb : (b : M3).PosDef) (hs : (s : M3).PosDef) (hp : (a : M3) * b = (s : M3) * W)
    {w : Fin 3 → ℂ} (hw : IsEig W w) : PolarEig (χ (hsq a)) (χ (hsq b)) w
```

## Corollary 6.17

At most `13` distinct eigenvalues; the minimal polynomial has degree at most `13`; the powers, the convergent power series and the logarithm are polynomials of degree at most `12` in `𝒰`; the recurrence for the traces.

```lean
-- PolarSpectrum.lean
theorem polar_minpoly (hq : q ∈ Om) (hK : K ∈ Om) :
    (((F4.toEnd (Uc q K)).charpoly.map (algebraMap ℝ ℂ)).roots.toFinset).card ≤ 13 ∧
      (minpoly ℝ (F4.toEnd (Uc q K))).natDegree ≤ 13

theorem polar_poly_mem (hq : q ∈ Om) (hK : K ∈ Om) (p : Polynomial ℝ) :
    Polynomial.aeval (F4.toEnd (Uc q K)) p ∈ poly12 (F4.toEnd (Uc q K))

theorem polar_closure_mem (hq : q ∈ Om) (hK : K ∈ Om) {Z : J →L[ℝ] J}
    (hZ : Z ∈ closure {A : J →L[ℝ] J | ∃ p : Polynomial ℝ,
      A = Polynomial.aeval (F4.toCLM (Uc q K)) p}) :
    ∃ p : Polynomial ℝ, p.degree < 13 ∧ Z = Polynomial.aeval (F4.toCLM (Uc q K)) p

theorem polar_trace_recurrence (hq : q ∈ Om) (hK : K ∈ Om) :
    (minpoly ℝ (F4.toEnd (Uc q K))).natDegree ≤ 13 ∧
    (minpoly ℝ (F4.toEnd (Uc q K))).Monic ∧ ∀ m,
      ∑ i ∈ range ((minpoly ℝ (F4.toEnd (Uc q K))).natDegree + 1),
        (minpoly ℝ (F4.toEnd (Uc q K))).coeff i *
          LinearMap.trace ℝ J (F4.toEnd (Uc q K) ^ (m + i)) = 0
```

```lean
-- LogPolynomial.lean
-- assumes [FiniteDimensional ℝ H]
theorem skew_mem_adjoin {Z : H →L[ℝ] H} (hs : ∀ x y, ⟪Z x, y⟫ = -⟪x, Z y⟫) (hn : ‖Z‖ < Real.pi) :
    ∃ p : Polynomial ℝ, Z.toLinearMap = Polynomial.aeval (exp Z).toLinearMap p

theorem polar_log_mem {q K : J} (hq : q ∈ Om) (hK : K ∈ Om) {Z : J →L[ℝ] J} (hZ : Z ∈ derC)
    (hn : ‖Z‖ < Real.pi) (h : exp Z = F4.toCLM (Uc q K)) :
    ∃ p : Polynomial ℝ, p.degree < 13 ∧ Z.toLinearMap = Polynomial.aeval (F4.toEnd (Uc q K)) p

theorem polar_logF_mem {q K : J} (hq : q ∈ Om) (hK : K ∈ Om) {B : Set (J →L[ℝ] J)}
    (hB : IsLogChart B) (hn : ∀ Z ∈ B, ‖Z‖ < Real.pi)
    (h : ∃ Z ∈ B, exp Z = F4.toCLM (Uc q K)) :
    ∃ p : Polynomial ℝ, p.degree < 13 ∧
      (logF B (Uc q K)).toLinearMap = Polynomial.aeval (F4.toEnd (Uc q K)) p
```

## Definition 6.18 (Ambiently strongly regular)

`w_i ≠ w_j` for `i ≠ j` and `w_k² ≠ 1`.

```lean
-- AdjointSpectrum.lean
def StronglyRegular (q K : J) : Prop :=
  ∃ t : Fin 3 → ℝ, PolarEig q K (tor t) ∧ (∀ i j, i ≠ j → ¬ ∃ n : ℤ, t i - t j = n) ∧
    ∀ k, ¬ ∃ n : ℤ, t k = n / 2
```

## Corollary 6.20 (At most two class coordinates)

A class function of the compact factor is a function of two real numbers of the pair, and the differential of finitely many `C¹` class functions has rank at most two; the four traces satisfy two polynomial relations, one monic in `tr 𝒰³` and one monic in `tr 𝒰⁴`.

```lean
-- ClassAngles.lean
noncomputable def sPair (q K : J) : ℝ :=
  2 * tr ((invJ (sqrtJ (starJ q K)) * sqrtJ q) * sqrtJ K)

noncomputable def rPair (q K : J) : ℝ := LinearMap.trace ℝ J (F4.toEnd (Uc q K)) - 3 * sPair q K

theorem class_of_sr (h : PolarEig q K w) (h' : PolarEig q' K' w') (hs : sR w = sR w')
    (hr : rR w = rR w') : ∃ g : F4, Uc q' K' = g * Uc q K * g⁻¹
```

```lean
-- ClassRank.lean
def IsC1Class (f : F4 → ℝ) : Prop :=
  (∀ g u, f (g * u * g⁻¹) = f u) ∧
    ∃ F : (J →L[ℝ] J) → ℝ, ContDiff ℝ 1 F ∧ ∀ u, f u = F (F4.toCLM u)

theorem class_rank_le_two [Finite ι] {f : ι → F4 → ℝ} (hf : ∀ i, IsC1Class (f i)) {p : J × J}
    (hp : p ∈ Om ×ˢ Om) :
    Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun p : J × J => fun i => f i (Uc p.1 p.2)) p).toLinearMap) ≤ 2

theorem trace_rank_le_two {p : J × J} (hp : p ∈ Om ×ˢ Om) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (fun p : J × J => fun m : Fin 4 =>
      LinearMap.trace ℝ J (F4.toEnd (Uc p.1 p.2) ^ (m + 1 : ℕ))) p).toLinearMap) ≤ 2
```

```lean
-- TraceRelations.lean
theorem trace_integral (m : ℕ) : ∃ P : Polynomial (MvPolynomial (Fin 2) ℝ), P.Monic ∧
    ∀ p ∈ Om ×ˢ Om, (P.map (MvPolynomial.eval ![trU 1 p, trU 2 p])).eval (trU m p) = 0

theorem trace_relations : ∃ P Q : Polynomial (MvPolynomial (Fin 2) ℝ), P.Monic ∧ Q.Monic ∧
    (∀ p ∈ Om ×ˢ Om, (P.map (MvPolynomial.eval ![trU 1 p, trU 2 p])).eval (trU 3 p) = 0 ∧
      (Q.map (MvPolynomial.eval ![trU 1 p, trU 2 p])).eval (trU 4 p) = 0) ∧
    ∀ y : Fin 2 → ℝ, {z : ℝ × ℝ | (P.map (MvPolynomial.eval y)).eval z.1 = 0 ∧
      (Q.map (MvPolynomial.eval y)).eval z.2 = 0}.Finite
```

## Proposition 6.21 (Every element of a compact group fixes a point of G/H for H of maximal rank)

For `F₄`: if a subgroup `H` contains a conjugate of the torus `torF t`, then every element of `F₄` fixes a point of `F₄/H` (`exists_fixed_coset`). For every group `G`: `g` fixes a point of `G/H` exactly if it is conjugate to an element of `H`, and `exists_fixed_coset_of_conj` is the statement of the paper with the two consequences of the maximal torus theorem as hypotheses: every element of `G` is conjugate to an element of `T`, and `H` contains a conjugate of `T`. For a compact connected Lie group these are not proved here.

```lean
-- FixedFrame.lean
noncomputable def torF (t : Fin 4 → ℝ) : F4 := F4.ofAut (torAut .O t)

theorem exists_torF (g : F4) : ∃ (h : F4) (t : Fin 4 → ℝ), g = h * torF t * h⁻¹
```

```lean
-- ClassTorus.lean
theorem exists_fixed_coset (H : Subgroup F4) (c : F4) (hH : ∀ t, c * torF t * c⁻¹ ∈ H) (g : F4) :
    ∃ x : F4 ⧸ H, g • x = x
```

```lean
-- MaximalRank.lean
theorem exists_fixed_coset_iff (H : Subgroup G) (g : G) :
    (∃ x : G ⧸ H, g • x = x) ↔ ∃ c : G, c⁻¹ * g * c ∈ H

theorem exists_fixed_coset_of_conj (T H : Subgroup G) (hT : ∀ g : G, ∃ c : G, c⁻¹ * g * c ∈ T)
    (hH : ∃ a : G, ∀ t ∈ T, a * t * a⁻¹ ∈ H) (g : G) : ∃ x : G ⧸ H, g • x = x
```

## Theorem 6.22 (Every element of F₄ fixes a Jordan frame)

Every automorphism fixes the elements of a Jordan frame; `dim Fix_J(g) ≥ 3`.

```lean
-- FixedFrame.lean
theorem exists_fixed_frame (g : F4) : ∃ c : Fin 3 → J, IsFrame c ∧ ∀ i, g (c i) = c i

noncomputable def fixJ (g : F4) : Submodule ℝ J := LinearMap.ker (F4.toEnd g - 1)

theorem fixJ_subalgebra (g : F4) : 1 ∈ fixJ g ∧ ∀ x ∈ fixJ g, ∀ y ∈ fixJ g, x * y ∈ fixJ g

theorem three_le_finrank_fixJ (g : F4) : 3 ≤ Module.finrank ℝ (fixJ g)
```

## Lemma 6.23 (The centralizer bound and the adjoint certificate)

The centralizer of `𝒰` in `f₄` has dimension at least `10`, with equality if and only if `𝒰` is ambiently strongly regular, if and only if `rank(Ad 𝒰 - 1) ≥ 42`, if and only if a minor of size `42` is not zero; this locus is open and dense.

```lean
-- AdjointSpectrum.lean
noncomputable def zDer (U : F4) : Submodule ℝ DerJ :=
  LinearMap.ker ((AdJ U).toLinearMap - LinearMap.id)

theorem mem_zDer_act (W : SU3) (p : DerData) : cder p ∈ zDer (act (W, 1)) ↔
    (W : M3) * p.1.1 * (W : M3)ᴴ = p.1.1 ∧ ∀ l, (W : M3) * p.2 l * (W : M3)ᵀ = p.2 l

theorem finrank_zDer (h : PolarEig q K w) : Module.finrank ℝ (zDer (Uc q K)) =
    10 + 2 * #{k | w (k + 1) = w (k + 2)} + 6 * (#{k | w k = 1} + #{k | w k ^ 2 = 1})

theorem ten_le_finrank_zDer (hq : q ∈ Om) (hK : K ∈ Om) :
    10 ≤ Module.finrank ℝ (zDer (Uc q K))

theorem stronglyRegular_iff_ten (hq : q ∈ Om) (hK : K ∈ Om) :
    StronglyRegular q K ↔ Module.finrank ℝ (zDer (Uc q K)) = 10

theorem stronglyRegular_iff_rank (hq : q ∈ Om) (hK : K ∈ Om) : StronglyRegular q K ↔
    42 ≤ Module.finrank ℝ (LinearMap.range ((AdJ (Uc q K)).toLinearMap - LinearMap.id))

theorem stronglyRegular_iff_minors (hq : q ∈ Om) (hK : K ∈ Om)
    (b : Module.Basis (Fin 52) ℝ DerJ) : StronglyRegular q K ↔
    minorSum (LinearMap.toMatrix b b ((AdJ (Uc q K)).toLinearMap - LinearMap.id)) 42 ≠ 0
```

```lean
-- Minors.lean
theorem le_rank_iff_minor (M : Matrix n n ℝ) (k : ℕ) :
    k ≤ M.rank ↔ ∃ I L, minorOf M k I L ≠ 0
```

```lean
-- StrongCentralizer.lean
theorem zDer_split (hq : q ∈ Om) (hK : K ∈ Om) (h : IsGeneric q K) :
    ∃ (g : F4) (w : Fin 3 → ℂ), PolarEig q K w ∧
      (∀ D, D ∈ stabDer q K ↔ ∃ X, AdJ g D = hInc X) ∧
      (∀ D, D ∈ cenDer q K ↔ ∃ Z, AdJ g D = hInc' Z) ∧
      ∀ p : DerData, (AdJ g).symm (cder p) ∈ zDer (Uc q K) ↔
        diagonal w * p.1.1 * (diagonal w)ᴴ = (p.1.1 : M3) ∧
          ∀ l, diagonal w * p.2 l * (diagonal w)ᵀ = (p.2 l : M3)
```

```lean
-- Stratum.lean
theorem minorSum_analytic (b : Module.Basis (Fin 52) ℝ DerJ) :
    AnalyticOnNhd ℝ (fun p => minorSum (adMat b p) 42) (Om ×ˢ Om)

theorem stronglyRegular_open_dense {V : Set (J × J)} (hV : IsOpen V) (hVO : V ⊆ Om ×ˢ Om) :
    IsOpen {p ∈ V | StronglyRegular p.1 p.2} ∧ V ⊆ closure {p ∈ V | StronglyRegular p.1 p.2} ∧
      ∀ [MeasurableSpace (J × J)] [BorelSpace (J × J)] (μ : MeasureTheory.Measure (J × J))
        [μ.IsAddHaarMeasure], μ {p ∈ V | ¬ StronglyRegular p.1 p.2} = 0
```

## Theorem 6.25 (A necessary and sufficient scalar regularity test)

`det(I + 𝒰)` and the coefficient `e₂₄` of the characteristic polynomial of `I - 𝒰` in the eigenvalues; `𝒰` is ambiently strongly regular if and only if both are not zero.

```lean
-- RegularityTest.lean
theorem det_one_add_Uc (h : PolarEig q K w) :
    ((LinearMap.det (1 + F4.toEnd (Uc q K)) : ℝ) : ℂ) =
      8 * (2 + sw w + conj (sw w)) ^ 6 * (sw w * conj (sw w) - 1) ^ 2

theorem e24_Uc (h : PolarEig q K w) :
    ((e24 (F4.toEnd (Uc q K)) : ℝ) : ℂ) =
      (sw w - conj (sw w)) ^ 6 * discr3 (sw w) (conj (sw w))

theorem det_one_add_Uc_cos {t : Fin 3 → ℝ} (h : PolarEig q K (tor t)) :
    LinearMap.det (1 + F4.toEnd (Uc q K)) = 2 ^ 27 * (∏ k, Real.cos (Real.pi * t k) ^ 6) *
      ∏ k, Real.cos (Real.pi * (t (k + 1) - t (k + 2))) ^ 2

theorem e24_Uc_sin {t : Fin 3 → ℝ} (h : PolarEig q K (tor t)) :
    e24 (F4.toEnd (Uc q K)) = 2 ^ 24 * (∏ k, Real.sin (Real.pi * t k) ^ 6) *
      ∏ k, Real.sin (Real.pi * (t (k + 1) - t (k + 2))) ^ 2

theorem e24_ne_zero_iff (h : PolarEig q K w) : e24 (F4.toEnd (Uc q K)) ≠ 0 ↔
    Module.finrank ℝ (LinearMap.ker (F4.toEnd (Uc q K) - 1)) = 3

theorem stronglyRegular_iff_scalar (hq : q ∈ Om) (hK : K ∈ Om) (h : PolarEig q K w) :
    StronglyRegular q K ↔ (sw w - conj (sw w)) * (sw w + conj (sw w) + 2) *
      discr3 (sw w) (conj (sw w)) ≠ 0

theorem e24_Uc_real (h : PolarEig q K w) : e24 (F4.toEnd (Uc q K)) =
    (4 * rR w - sR w ^ 2) ^ 3 *
      (27 - 18 * rR w + 4 * sR w ^ 3 - 12 * sR w * rR w - rR w ^ 2)

theorem e24_eq_esymm (f : Module.End ℝ J) :
    ((e24 f : ℝ) : ℂ) = ((f - 1).charpoly.map (algebraMap ℝ ℂ)).roots.esymm 24

theorem e24_eq_deriv (h : PolarEig q K w) : e24 (F4.toEnd (Uc q K)) =
    ((Polynomial.derivative^[3]) (F4.toEnd (Uc q K)).charpoly).eval 1 / (3).factorial
```

## Corollary 6.27

`tr 𝒰^m = |p_m|² + 6 Re p_m`, the recurrence for `p_m`, and the traces as polynomials in `s` and `r`.

```lean
-- RegularityTest.lean
theorem trace_Uc_pow (h : PolarEig q K w) (m : ℕ) :
    ((LinearMap.trace ℝ J (F4.toEnd (Uc q K) ^ m) : ℝ) : ℂ) =
      psum w m * conj (psum w m) + 3 * (psum w m + conj (psum w m))

theorem polar_psum_rec (h : PolarEig q K w) (m : ℕ) :
    psum w (m + 3) = sw w * psum w (m + 2) - conj (sw w) * psum w (m + 1) + psum w m

theorem trace_Uc (h : PolarEig q K w) :
    LinearMap.trace ℝ J (F4.toEnd (Uc q K)) = rR w + 3 * sR w ∧
    LinearMap.trace ℝ J (F4.toEnd (Uc q K) ^ 2) =
      LinearMap.trace ℝ J (F4.toEnd (Uc q K)) ^ 2 - 2 * LinearMap.trace ℝ J (F4.toEnd (Uc q K)) -
        2 * sR w ^ 2 * (sR w + 3)

theorem trace_Uc_pow_poly (h : PolarEig q K w) (m : ℕ) :
    LinearMap.trace ℝ J (F4.toEnd (Uc q K) ^ m) =
      MvPolynomial.aeval ![sR w, rR w] (trPoly m)
```

```lean
-- TraceAlgebra.lean
def psum (w : Fin 3 → ℂ) (m : ℕ) : ℂ := ∑ k, w k ^ m

noncomputable def trPoly (m : ℕ) : MvPolynomial (Fin 2) ℤ :=
  (psAB m).1 ^ 2 + (psAB m).1 * (psAB m).2 * MvPolynomial.X 0 +
    (psAB m).2 ^ 2 * MvPolynomial.X 1 + 3 * (2 * (psAB m).1 + (psAB m).2 * MvPolynomial.X 0)

theorem IsTor.trPoly_eq (h : IsTor w) (m : ℕ) :
    Complex.normSq (psum w m) + 6 * (psum w m).re =
      MvPolynomial.aeval ![sR w, rR w] (trPoly m)
```

## Proposition 6.28 (Rank of the class map)

If the differentials of `f₁(𝒰)` and `f₂(𝒰)` are independent at a pair `p₀` for two `C¹` class functions, then near `p₀` the differential of `f(𝒰)` is a linear combination of them for every `C¹` class function `f`. (The last part of the Lean statement is Theorem 6.30.)

```lean
-- ClassCeiling.lean
theorem class_map_rank {V : Set (J × J)} (hV : IsOpen V) (hVO : V ⊆ Om ×ˢ Om) {f : Fin 2 → F4 → ℝ}
    (hf : ∀ i, IsC1Class (f i)) {p₀ : J × J} (hp₀ : p₀ ∈ V)
    (h : LinearIndependent ℝ fun i => fderiv ℝ (fun p : J × J => f i (Uc p.1 p.2)) p₀) :
    (∀ᶠ p in 𝓝 p₀, LinearIndependent ℝ (fun i => fderiv ℝ (fun p : J × J => f i (Uc p.1 p.2)) p) ∧
      ∀ g, IsC1Class g → fderiv ℝ (fun p : J × J => g (Uc p.1 p.2)) p ∈
        Submodule.span ℝ (Set.range fun i => fderiv ℝ (fun p : J × J => f i (Uc p.1 p.2)) p)) ∧
    IsOpen {p ∈ V | StronglyRegular p.1 p.2} ∧ V ⊆ closure {p ∈ V | StronglyRegular p.1 p.2} ∧
      ∀ [MeasurableSpace (J × J)] [BorelSpace (J × J)] (μ : MeasureTheory.Measure (J × J))
        [μ.IsAddHaarMeasure], μ {p ∈ V | ¬ StronglyRegular p.1 p.2} = 0
```

## Theorem 6.30 (Ambient strong regularity is generic)

The set of the pairs with an ambiently strongly regular compact factor is open and dense in `Ω × Ω`, with a complement of measure zero.

```lean
-- AnalyticPolar.lean
theorem Uc_analytic : AnalyticOnNhd ℝ (fun p : J × J => F4.toCLM (Uc p.1 p.2)) (Om ×ˢ Om)
```

```lean
-- Stratum.lean
noncomputable def regFun (p : J × J) : ℝ :=
  e24 (F4.toEnd (Uc p.1 p.2)) * LinearMap.det (1 + F4.toEnd (Uc p.1 p.2))

theorem regFun_witness : (phi (witA * witA), phi (witB * witB)) ∈ Om ×ˢ Om ∧
    regFun (phi (witA * witA), phi (witB * witB)) ≠ 0

theorem regFun_analytic : AnalyticOnNhd ℝ regFun (Om ×ˢ Om)

theorem stronglyRegular_of_regFun {q K : J} (hq : q ∈ Om) (hK : K ∈ Om)
    (h : regFun (q, K) ≠ 0) : StronglyRegular q K

theorem stronglyRegular_generic {V : Set (J × J)} (hV : IsOpen V) (hVO : V ⊆ Om ×ˢ Om) :
    (∀ p ∈ V, regFun p ≠ 0 → StronglyRegular p.1 p.2) ∧
    IsOpen {p ∈ V | regFun p ≠ 0} ∧ V ⊆ closure {p ∈ V | regFun p ≠ 0} ∧
      ∀ [MeasurableSpace (J × J)] [BorelSpace (J × J)] (μ : MeasureTheory.Measure (J × J))
        [μ.IsAddHaarMeasure], μ {p ∈ V | regFun p = 0} = 0
```

## Corollary 6.32

On an open dense set of full measure `tr 𝒰` and `tr 𝒰²` have independent differentials, so the bound two of Corollary 6.20 is attained.

```lean
-- ClassWitness.lean
noncomputable def trU (m : ℕ) (p : J × J) : ℝ :=
  LinearMap.trace ℝ J (F4.toEnd (Uc p.1 p.2) ^ m)

lemma trU_two {p : J × J} (hp : p ∈ Om ×ˢ Om) : trU 2 p =
    trU 1 p ^ 2 - 2 * trU 1 p - 2 * sPair p.1 p.2 ^ 2 * (sPair p.1 p.2 + 3)

lemma exists_minor : ∃ v₁ v₂ : J × J, fderiv ℝ (trU 1) witP v₁ * fderiv ℝ (trU 2) witP v₂ -
    fderiv ℝ (trU 1) witP v₂ * fderiv ℝ (trU 2) witP v₁ ≠ 0
```

```lean
-- ClassCeiling.lean
theorem ceiling_attained {V : Set (J × J)} (hV : IsOpen V) (hVO : V ⊆ Om ×ˢ Om) :
    IsOpen {p ∈ V | LinearIndependent ℝ ![fderiv ℝ (trU 1) p, fderiv ℝ (trU 2) p]} ∧
    V ⊆ closure {p ∈ V | LinearIndependent ℝ ![fderiv ℝ (trU 1) p, fderiv ℝ (trU 2) p]} ∧
    ∀ [MeasurableSpace (J × J)] [BorelSpace (J × J)] (μ : MeasureTheory.Measure (J × J))
      [μ.IsAddHaarMeasure],
      μ {p ∈ V | ¬ LinearIndependent ℝ ![fderiv ℝ (trU 1) p, fderiv ℝ (trU 2) p]} = 0

theorem traces_are_coordinates {p : J × J} (hp : p ∈ Om ×ˢ Om)
    (h : LinearIndependent ℝ ![fderiv ℝ (trU 1) p, fderiv ℝ (trU 2) p]) {g : F4 → ℝ}
    (hg : IsC1Class g) : fderiv ℝ (fun p : J × J => g (Uc p.1 p.2)) p ∈
      Submodule.span ℝ {fderiv ℝ (trU 1) p, fderiv ℝ (trU 2) p}
```

## Corollary 6.34

On this set the centralizer of `𝒰` in `f₄` is `h ⊕ t'`, of dimension `10`, and the orbit of `𝒰` under conjugation has dimension `42`.

```lean
-- StrongCentralizer.lean
theorem strong_centralizer (hq : q ∈ Om) (hK : K ∈ Om) (h : IsGeneric q K)
    (hr : StronglyRegular q K) :
    zDer (Uc q K) = stabDer q K ⊔ (cenDer q K ⊓ zDer (Uc q K)) ∧
    Disjoint (stabDer q K) (cenDer q K ⊓ zDer (Uc q K)) ∧
    (∀ D ∈ cenDer q K ⊓ zDer (Uc q K), ∀ D' ∈ cenDer q K ⊓ zDer (Uc q K), ⁅D, D'⁆ = 0) ∧
    (∀ D ∈ cenDer q K, (∀ D' ∈ cenDer q K ⊓ zDer (Uc q K), ⁅D, D'⁆ = 0) →
      D ∈ cenDer q K ⊓ zDer (Uc q K)) ∧
    (∀ D, (D ∈ zDer (Uc q K) ∧ ∀ D' ∈ zDer (Uc q K), ⁅D, D'⁆ = 0) ↔
      D ∈ cenDer q K ⊓ zDer (Uc q K)) ∧
    Module.finrank ℝ (zDer (Uc q K)) = 10 ∧ Module.finrank ℝ (stabDer q K) = 8 ∧
    Module.finrank ℝ ((cenDer q K ⊓ zDer (Uc q K) : Submodule ℝ DerJ)) = 2 ∧
    Module.finrank ℝ (LinearMap.range ((AdJ (Uc q K)).toLinearMap - LinearMap.id)) = 42
```

## Corollary 6.35

On this set `dim Fix_J 𝒰(q, K) = 3`, and the fixed space is a subalgebra that contains `e`.

```lean
-- StrongCentralizer.lean
theorem strong_fix (hq : q ∈ Om) (hK : K ∈ Om) (hr : StronglyRegular q K) :
    Module.finrank ℝ (LinearMap.ker (F4.toEnd (Uc q K) - 1)) = 3 ∧ Uc q K 1 = 1 ∧
      ∀ x y, Uc q K x = x → Uc q K y = y → Uc q K (x * y) = x * y
```

## Corollary 6.36 (The invariants and the compact operator together miss two pair directions)

A pair has the same ten words and the same compact factor as the generic pair `(q, K)` exactly if it is `(g q, g K)` with `g` in the centralizer of `𝒰(q, K)` (`combined_fiber_words`), and these pairs form the coset space `Z(𝒰)/H`; at a generic pair the common kernel of the differentials of the ten words and of `𝒰` has dimension `dim z(𝒰) - 8 ≥ 2`, with equality exactly for a strongly regular compact factor; the connected component of the pair in the fiber is its orbit under the two-dimensional torus `T'`, and `T' ∩ H` is finite.

```lean
-- OrbitSeparation.lean
theorem combined_fiber_words (h : IsGeneric q K) (p : J × J) :
    (pairWords p = pairWords (q, K) ∧ Uc p.1 p.2 = Uc q K) ↔
      ∃ g ∈ Subgroup.centralizer {Uc q K}, p = (g q, g K)
```

```lean
-- CombinedFiber.lean
theorem combined_fiber (p : J × J) :
    ((∃ g : F4, p = (g q, g K)) ∧ Uc p.1 p.2 = Uc q K) ↔
      ∃ g ∈ Subgroup.centralizer {Uc q K}, p = (g q, g K)

theorem same_orbit_iff (p p' : J × J) : (∃ g : F4, p' = (g p.1, g p.2)) ↔
    ∀ f : J × J → ℝ, (∀ (g : F4) (x : J × J), f (g x.1, g x.2) = f x) → f p' = f p

noncomputable def fiberEquiv (q K : J) : Subgroup.centralizer {Uc q K} ⧸
    (stabPair q K).subgroupOf (Subgroup.centralizer {Uc q K}) ≃
      {p : J × J // (∃ g : F4, p = (g q, g K)) ∧ Uc p.1 p.2 = Uc q K} :=
  Equiv.ofBijective (fun c => Quotient.liftOn' c
    (fun g => ⟨(g.1 q, g.1 K), (combined_fiber _).2 ⟨g.1, g.2, rfl⟩⟩)
    fun g h hgh => Subtype.ext (by
      have h1 : g⁻¹ * h ∈ (stabPair q K).subgroupOf _ := QuotientGroup.leftRel_apply.1 hgh
      have h2 : g.1⁻¹ * h.1 ∈ stabPair q K := h1
      have h3 : ∀ x, (g.1⁻¹ * h.1) x = x → g.1 x = h.1 x := fun x hx => by
        have h4 := congrArg g.1 hx
        rw [F4.mul_apply, F4.apply_inv] at h4
        exact h4.symm
      exact Prod.ext (h3 q h2.1) (h3 K h2.2))) (by
    constructor
    · rintro ⟨g⟩ ⟨h⟩ hgh
      refine QuotientGroup.eq.2 ?_
      have h1 : (g.1 q, g.1 K) = (h.1 q, h.1 K) := congrArg Subtype.val hgh
      have h2 : g.1 q = h.1 q := congrArg Prod.fst h1
      have h3 : g.1 K = h.1 K := congrArg Prod.snd h1
      change g.1⁻¹ * h.1 ∈ stabPair q K
      refine ⟨?_, ?_⟩
      · rw [F4.mul_apply, ← h2, F4.inv_apply]
      · rw [F4.mul_apply, ← h3, F4.inv_apply]
    · rintro ⟨p, hp⟩
      obtain ⟨g, hg, rfl⟩ := (combined_fiber p).1 hp
      exact ⟨QuotientGroup.mk ⟨g, hg⟩, rfl⟩)

lemma fderiv_Uc_orbit {x : J × J} (hx : x ∈ Om ×ˢ Om) (D : DerJ) :
    fderiv ℝ (fun p : J × J => F4.toCLM (Uc p.1 p.2)) x (orb2 x D) =
      toC D.1 * F4.toCLM (Uc x.1 x.2) - F4.toCLM (Uc x.1 x.2) * toC D.1

theorem combined_kernel {x : J × J} (hx : x ∈ Om ×ˢ Om) (h1 : IsGeneric x.1 x.2)
    (h2 : LinearIndependent ℝ (dPair x)) {N : Submodule ℝ (J × J)}
    (hN : N = (⨅ i, LinearMap.ker (dPair x i).toLinearMap) ⊓
      LinearMap.ker (fderiv ℝ (fun p : J × J => F4.toCLM (Uc p.1 p.2)) x).toLinearMap) :
    N = (zDer (Uc x.1 x.2)).map (orb2 x) ∧
    Module.finrank ℝ N + 8 = Module.finrank ℝ (zDer (Uc x.1 x.2)) ∧ 2 ≤ Module.finrank ℝ N ∧
    (Module.finrank ℝ N = 2 ↔ StronglyRegular x.1 x.2)
```

```lean
-- FiberTorus.lean
def fiberPair (q K : J) : Set (J × J) :=
  {p | (∃ g : F4, p = (g q, g K)) ∧ Uc p.1 p.2 = Uc q K}

noncomputable def torPair (q K : J) : Subgroup F4 :=
  Subgroup.centralizer (stabPair q K : Set F4) ⊓ Subgroup.centralizer {Uc q K}

theorem torPair_eq (hq : q ∈ Om) (hK : K ∈ Om) (h : IsGeneric q K) (hr : StronglyRegular q K) :
    ∃ g : F4, (∀ t, t ∈ torPair q K ↔
      ∃ (v : Fin 3 → ℂ) (hv : IsTor v), t = g⁻¹ * act (dS v hv, 1) * g) ∧
    ∀ (v : Fin 3 → ℂ) (hv : IsTor v),
      g⁻¹ * act (dS v hv, 1) * g ∈ stabPair q K ↔ ∀ i j, v i = v j

theorem card_torPair_inf (hq : q ∈ Om) (hK : K ∈ Om) (h : IsGeneric q K)
    (hr : StronglyRegular q K) : Nat.card (torPair q K ⊓ stabPair q K : Subgroup F4) = 3

theorem fiber_component (hq : q ∈ Om) (hK : K ∈ Om) (h : IsGeneric q K)
    (hr : StronglyRegular q K) : connectedComponentIn (fiberPair q K) (q, K) =
      {p | ∃ t ∈ torPair q K, p = (t q, t K)}
```

## Proposition 7.1 (The polynomial unary covariant module is free of rank two)

The equivariant polynomial maps `V → V` are `a(q, N)x + b(q, N)x*x` with unique `a, b`; the multiplicities by degree.

```lean
-- InvariantRing.lean
noncomputable def cov : Submodule ℝ (V → V) where
  carrier := {f | (∀ l : Module.Dual ℝ V, (fun x => l (f x)) ∈ polyV) ∧
    ∀ (g : F4) x, f (F4.onV g x) = F4.onV g (f x)}
  zero_mem' := ⟨fun l => by
    have h : (fun x => l ((0 : V → V) x)) = 0 := funext fun x => map_zero l
    rw [h]; exact polyV.zero_mem, fun g x => (map_zero (F4.onV g)).symm⟩
  add_mem' hf hh := ⟨fun l => by
    have h := polyV.add_mem (hf.1 l) (hh.1 l)
    convert h using 1
    funext x; exact map_add l _ _, fun g x => by
      rw [Pi.add_apply, hf.2, hh.2, Pi.add_apply, map_add]⟩
  smul_mem' r f hf := ⟨fun l => by
    have h := polyV.smul_mem (hf.1 l) r
    convert h using 1
    funext x; exact map_smul l _ _, fun g x => by
      rw [Pi.smul_apply, hf.2, Pi.smul_apply, map_smul]⟩

noncomputable def covMap (a b : MvPolynomial (Fin 2) ℝ) (x : V) : V :=
  eval ![qV x, nV x] a • x + eval ![qV x, nV x] b • vm x x

theorem cov_free (f : V → V) : f ∈ cov ↔
    ∃! ab : MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ, f = covMap ab.1 ab.2

theorem generators_gradient (x : V) :
    HasGradientAt qV ((2 : ℝ) • x) x ∧ HasGradientAt nV (vm x x) x

noncomputable def covK (k : ℕ) : Submodule ℝ (V → V) where
  carrier := {f | f ∈ cov ∧ ∀ (r : ℝ) x, f (r • x) = r ^ k • f x}
  zero_mem' := ⟨cov.zero_mem, fun r x => (smul_zero _).symm⟩
  add_mem' hf hh := ⟨cov.add_mem hf.1 hh.1, fun r x => by
    rw [Pi.add_apply, hf.2, hh.2, Pi.add_apply, smul_add]⟩
  smul_mem' c f hf := ⟨cov.smul_mem c hf.1, fun r x => by
    rw [Pi.smul_apply, hf.2, Pi.smul_apply, smul_comm]⟩

theorem finrank_covK (k : ℕ) (hk : 1 ≤ k) : Module.finrank ℝ (covK k) = (k + 2) / 3
```

## Proposition 7.4 (Arity counts and where the inventory catches up)

The stabilizer of a generic `n`-tuple has dimension `28, 8, 0`; the numbers `P_n` and `Q_n` of words and their comparison with `27n - 52`.

```lean
-- Probes.lean
noncomputable def orbN {n : ℕ} (x : Fin n → J) : DerJ →ₗ[ℝ] Fin n → J :=
  LinearMap.pi fun i => (LinearMap.applyₗ (x i)) ∘ₗ DerJ.toSubmodule.subtype

theorem arity_stabilizer {n : ℕ} (hn : 3 ≤ n) {x : Fin n → J} (h : GenPos x) :
    (∀ g : F4, (∀ i, g (x i) = x i) → g = 1) ∧
    Module.finrank ℝ (LinearMap.range (orbN x)) = 52 ∧
    (Module.finrank ℝ ((Fin n → J) ⧸ LinearMap.range (orbN x)) : ℤ) = 27 * n - 52

def Pw (n : ℕ) : ℤ := 3 * n + 4 * (n.choose 2 : ℕ)

def Qw (n : ℕ) : ℤ := 27 * n - 52

theorem arity_counts :
    (∀ n, Pw n = 2 * (n : ℤ) ^ 2 + n) ∧
    (∀ n, Pw n - Qw n = 2 * ((n : ℤ) ^ 2 - 13 * n + 26)) ∧
    (∀ t : ℝ, t ^ 2 - 13 * t + 26 = 0 ↔ t = (13 + √65) / 2 ∨ t = (13 - √65) / 2) ∧
    (∀ n, 3 ≤ n → n ≤ 10 → Pw n < Qw n) ∧ (∀ n, 11 ≤ n → Qw n < Pw n) ∧
    Qw 10 = 218 ∧ Pw 10 = 210 ∧ Pw 11 = 253 ∧ Qw 11 = 245 ∧ Qw 3 - Pw 3 = 8
```

## Proposition 7.6 (The generic rank of the pair words)

For every `n ≥ 3` the generic rank of the differential of the word map on `J^n` is `min(P_n, Q_n)` with `P_n = 2n² + n` and `Q_n = 27n - 52`; for `3 ≤ n ≤ 10` the words are independent, and for `n ≥ 11` they separate nearby generic orbits. In Lean `wordsN` is the word map, `wordRank x` is the rank of its derivative at `x`, and generic means: on an open dense set of full measure. The rank is never larger than the minimum. For `3 ≤ n ≤ 10` the differentials are linearly independent exactly at these points, and the words are algebraically independent. For `n ≥ 11` every point where the rank is the generic one has a neighbourhood in which two points have the same words if and only if they are in one orbit of `F₄`. The ranks at the integer witness are proved modulo two.

```lean
-- ArityWords.lean
abbrev WordIdx (n : ℕ) : Type := (Fin n × Fin 3) ⊕ ({p : Fin n × Fin n // p.1 < p.2} × Fin 4)

noncomputable def w4 (x y : J) : Fin 4 → ℝ :=
  ![⟪x, y⟫, dN x x y, dN x y y, ⟪sharp x, sharp y⟫]

noncomputable def wordsN {n : ℕ} (x : Fin n → J) : WordIdx n → ℝ :=
  Sum.elim (fun k => w3 (x k.1) k.2) fun k => w4 (x k.1.1.1) (x k.1.1.2) k.2

theorem card_wordIdx (n : ℕ) : Fintype.card (WordIdx n) = 2 * n ^ 2 + n

theorem card_wordIdx_eq_Pw (n : ℕ) : (Fintype.card (WordIdx n) : ℤ) = Pw n

theorem wordsN_two : ∃ e : Fin 3 ⊕ Fin 7 ≃ WordIdx 2, ∀ (p q : J) (i : Fin 3 ⊕ Fin 7),
    wordsN ![p, q] (e i) = pairWords (p, q) i

theorem wordsN_three : ∃ e : Fin 3 ⊕ Fin 7 ⊕ Fin 11 ≃ WordIdx 3,
    ∀ (p q r : J) (i : Fin 3 ⊕ Fin 7 ⊕ Fin 11),
      wordsN ![p, q, r] (e i) = tripleWords (p, q, r) i

theorem wordsN_map {n : ℕ} (g : F4) (x : Fin n → J) : wordsN (fun i => g (x i)) = wordsN x

noncomputable def dWords (x : Fin n → J) (k : WordIdx n) : (Fin n → J) →L[ℝ] ℝ :=
  fderiv ℝ (fun y => wordsN y k) x

noncomputable def wordRank (x : Fin n → J) : ℕ :=
  Module.finrank ℝ (LinearMap.range (fderiv ℝ wordsN x).toLinearMap)
```

```lean
-- ArityStabilizer.lean
theorem five_le_finrank_range {D : DerJ} (hD : D ≠ 0) :
    5 ≤ Module.finrank ℝ (LinearMap.range D.1)
```

```lean
-- ArityWitness.lean
noncomputable def arityPt (i : Fin 11) : J := (zArity i).toJ

theorem independent_245 :
    LinearIndependent ℝ fun k : {k : WordIdx 11 // wordNum k < 245} => dWords arityPt k.1

theorem last_span {v : J} (h1 : ∀ t, ⟪g3 (arityPt 10) t, v⟫ = 0)
    (h2 : ∀ (i : Fin 6) (t : Fin 4), ⟪h4 (arityPt (i.castLE (by decide))) (arityPt 10) t, v⟫ = 0) :
    v = 0
```

```lean
-- ArityRank.lean
theorem arityMin_eq {n : ℕ} (hn : 3 ≤ n) :
    ((min (2 * n ^ 2 + n) (27 * n - 52) : ℕ) : ℤ) = min (Pw n) (Qw n)

theorem arity_rank {n : ℕ} (hn : 3 ≤ n) :
    (∀ x : Fin n → J, wordRank x ≤ min (2 * n ^ 2 + n) (27 * n - 52)) ∧
    IsOpen {x : Fin n → J | wordRank x = min (2 * n ^ 2 + n) (27 * n - 52)} ∧
    Dense {x : Fin n → J | wordRank x = min (2 * n ^ 2 + n) (27 * n - 52)} ∧
    ∀ [MeasurableSpace (Fin n → J)] [BorelSpace (Fin n → J)]
      (μ : MeasureTheory.Measure (Fin n → J)) [μ.IsAddHaarMeasure],
      μ {x | wordRank x ≠ min (2 * n ^ 2 + n) (27 * n - 52)} = 0

theorem arity_independent {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 10) :
    (∀ x : Fin n → J, LinearIndependent ℝ (dWords x) ↔
      wordRank x = min (2 * n ^ 2 + n) (27 * n - 52)) ∧
    IsOpen {x : Fin n → J | LinearIndependent ℝ (dWords x)} ∧
    Dense {x : Fin n → J | LinearIndependent ℝ (dWords x)} ∧
    (∀ [MeasurableSpace (Fin n → J)] [BorelSpace (Fin n → J)]
      (μ : MeasureTheory.Measure (Fin n → J)) [μ.IsAddHaarMeasure],
      μ {x | ¬ LinearIndependent ℝ (dWords x)} = 0) ∧
    AlgebraicIndependent ℝ fun (k : WordIdx n) (x : Fin n → J) => wordsN x k

theorem arity_separation {n : ℕ} (hn : 11 ≤ n) {x : Fin n → J}
    (hx : wordRank x = min (2 * n ^ 2 + n) (27 * n - 52)) :
    LinearMap.range (orbN x) = LinearMap.ker (fderiv ℝ wordsN x).toLinearMap ∧
    Module.finrank ℝ (LinearMap.range (orbN x)) = 52 ∧
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      (wordsN y = wordsN z ↔ ∃ g : F4, ∀ i, g (y i) = z i)
```

## Proposition D.1 (Saturated sparse Jacobian certificate)

The Jacobian matrix of the eleven words at an integral witness, its Smith form `1³, 2⁸`, and full row rank over every field of characteristic not two.

```lean
-- Saturated.lean
def satA : Matrix (Fin 11) (Fin 27) ℤ :=
  !![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; -1, -1, 0, 0,
    0, -2, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -2, 0, 0, 0, -2, 2, 0, 0, 0, 0; -1, -2, -2, 2, 2, 0, 0,
    -2, -2, 0, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, -2, 2, -2, 2, 0, 0, 0; 0, 0, 0, 0, 2, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 2, 0, 0, 0, 0; 0, 0, 2, -2, 0, 2, 0, -2, 4, 0, 2, 0, 2, 2,
    4, 0, 0, 0, 0, 0, -2, 2, 2, 0, -2, 0, 2; -1, -1, -2, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, -2, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 2, 0; 1, 1, 0, 0, -2, 0, 2, 0, -2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 0,
    0, -4, 0, 2, 2, 2; 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0,
    0, 0; 0, 0, 0, 2, -2, 0, 2, 0, 0, 2, 0, 0, 0, 4, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2; -1, -1,
    -1, 0, 0, -2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0; 3, 1, 2, -2, 0, 0,
    -2, 0, 2, 0, 0, 2, 4, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, -2, 0, 0, 0]

theorem satA_jacobian (i : Fin 11) (j : Fin 27) :
    dTriple (zps.toJ, zqs.toJ, zrs.toJ) (.inr (.inr i)) (pb j, 0, 0) = s11 i * (satA i j : ℝ)

theorem saturated :
    (∃ U V, IsUnit U.det ∧ IsUnit V.det ∧ U * satA * V = satD) ∧
    Nonempty (((Fin 11 → ℤ) ⧸ LinearMap.range satA.mulVecLin) ≃ₗ[ℤ] (Fin 8 → ZMod 2)) ∧
    Nat.card ((Fin 11 → ℤ) ⧸ LinearMap.range satA.mulVecLin) = 2 ^ 8 ∧
    (∀ (F : Type) [Field F], ringChar F ≠ 2 →
      LinearIndependent F (satA.map (Int.cast : ℤ → F)).row) ∧
    (satA.submatrix id ![0, 1, 2, 4, 5, 6, 7, 8, 9, 13, 24]).det = 256 ∧
    (blockR (g11 zps.toJ zqs.toJ zrs.toJ) colS).det = 256 / 81 ∧
    (tripleMinor (zps.toJ, zqs.toJ, zrs.toJ) colR colQ colS).det = 4 * (32 / 9) * (256 / 81) ∧
    (tripleMinor (zps.toJ, zqs.toJ, zrs.toJ) colR colQ colS).det = 32768 / 729

theorem sparse_witness :
    (tr zps.toJ = -1 ∧ sig zps.toJ = -5 ∧ nrm zps.toJ = 2) ∧
    (tr zqs.toJ = 0 ∧ sig zqs.toJ = -4 ∧ nrm zqs.toJ = 0) ∧
    (tr zrs.toJ = 0 ∧ sig zrs.toJ = -3 ∧ nrm zrs.toJ = 0) ∧
    (blockR (g11 zps.toJ zqs.toJ zrs.toJ) colP).det = 1792 / 81 ∧
    (tripleMinor (zps.toJ, zqs.toJ, zrs.toJ) colR colQ colP).det = 229376 / 729 ∧
    (pairMinor (zps.toJ, zqs.toJ) ![0, 2, 4] (fun i => i)).det = 32 / 9
```
