# The Weight-Four Datum: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`weight-four-datum`](https://github.com/johnzfitch/weight-four-datum). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Section 2.1 (the Albert algebra)

`J = H₃(𝕆)` with `x ∘ y = ½ (xy + yx)` and `T(x, y) = tr(x ∘ y)`, `V = J°` its traceless part, `D_{x,y} = [L_x, L_y]`, `𝔣₄ = Der(J)`, `⟨D, E⟩_rt = -tr(DE)/6`. The Jordan product is written `x * y`, the trace form is `inner ℝ x y`, and `toMatrix` is in the namespace `Albert`.

```lean
-- Octonions.lean
def Oct : Type := ℍ[ℝ] × ℍ[ℝ]
```

```lean
-- Albert.lean
def Albert : Type := (Fin 3 → ℝ) × (Fin 3 → Oct)

theorem Albert.inner_eq_tr (x y : Albert) : (inner ℝ x y : ℝ) = tr (x * y)

theorem Albert.cubic (x : Albert) : x * (x * x) = tr x • (x * x) -
    (2⁻¹ * (tr x ^ 2 - inner ℝ x x)) • x + norm3 x • (1 : Albert)
```

```lean
-- MatrixModel.lean
def Albert.toMatrix (x : Albert) : Matrix (Fin 3) (Fin 3) Oct :=
  !![x.d 0 • 1, x.o 2, star (x.o 1);
     star (x.o 2), x.d 1 • 1, x.o 0;
     x.o 1, star (x.o 0), x.d 2 • 1]

theorem Albert.range_toMatrix : Set.range toMatrix = {X | Xᴴ = X}

theorem Albert.toMatrix_mul (x y : Albert) : toMatrix (x * y) =
    (2⁻¹ : ℝ) • (toMatrix x * toMatrix y + toMatrix y * toMatrix x)
```

```lean
-- InnerDer.lean
-- assumes [SMulCommClass ℝ A A]; [IsScalarTower ℝ A A]
def L : A →ₗ[ℝ] Module.End ℝ A := LinearMap.mul ℝ A

-- assumes [SMulCommClass ℝ A A]; [IsScalarTower ℝ A A]
def D (x y : A) : Module.End ℝ A := ⁅L x, L y⁆
```

```lean
-- Derivations.lean
def f4 : LieSubalgebra ℝ (Module.End ℝ Albert) where
  carrier := {D | ∀ x y, D (x * y) = D x * y + x * D y}
  add_mem' {D D'} h h' x y := by
    simp only [LinearMap.add_apply, h x y, h' x y, add_mul, mul_add]; abel
  zero_mem' x y := by simp
  smul_mem' a D h x y := by
    simp only [LinearMap.smul_apply, h x y, smul_add, smul_mul_assoc, mul_smul_comm]
  lie_mem' {D D'} h h' x y := by
    simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, h x y, h' x y, map_add,
      h _ _, h' _ _, sub_mul, mul_sub]
    abel

def rt (X Y : f4) : ℝ := -(6⁻¹ * trace ℝ Albert (ev X * ev Y))

theorem inner_f4 (X Y : f4) : (inner ℝ X Y : ℝ) = -(6⁻¹ * trace ℝ Albert (ev X * ev Y))

theorem killing (X Y : f4) :
    trace ℝ f4 (LieAlgebra.ad ℝ f4 X * LieAlgebra.ad ℝ f4 Y) = -(18 * inner ℝ X Y)

def dd : Albert →ₗ[ℝ] Albert →ₗ[ℝ] f4 :=
  LinearMap.mk₂ ℝ (fun a b => (⟨D a b, D_mem_f4 a b⟩ : f4))
    (fun _ _ _ => Subtype.ext (D_add_left _ _ _)) (fun _ _ _ => Subtype.ext (D_smul_left _ _ _))
    (fun _ _ _ => Subtype.ext (D_add_right _ _ _)) (fun _ _ _ => Subtype.ext (D_smul_right _ _ _))

def curv (a b : Albert) : ℝ := inner ℝ (a * a) (b * b) - inner ℝ (a * b) (a * b)

theorem inner_dd_self (a b : Albert) : (inner ℝ (dd a b) (dd a b) : ℝ) = 2⁻¹ * curv a b

theorem finrank_f4 : Module.finrank ℝ f4 = 52
```

```lean
-- Target.lean
abbrev V : Submodule ℝ Albert := LinearMap.ker tr

def act : f4 →ₗ[ℝ] Albert →ₗ[ℝ] V where
  toFun X := LinearMap.codRestrict V (ev X) (tr_ev X)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev T : Type := f4 ⊗[ℝ] V
```

```lean
-- CubicForm.lean
lemma norm3_onV (g : F4) (a : V) : norm3 (F4.onV g a : V) = norm3 (a : Albert)

theorem cubic_unique (C : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h : ∀ (g : F4) a, C (F4.onV g a) (F4.onV g a) (F4.onV g a) = C a a a) :
    ∃ r : ℝ, ∀ a, C a a a = r * norm3 (a : Albert)
```

```lean
-- Identities.lean
def ofReal3 (M : Matrix (Fin 3) (Fin 3) ℝ) : Albert :=
  Albert.mk (fun i => M i i) fun i => M (i + 1) (i + 2) • 1

lemma toMatrix_ofReal3 {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    toMatrix (ofReal3 M) = M.map fun r => r • (1 : Oct)

theorem dd_real {A B C : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hC : C.IsSymm) : ev (dd (ofReal3 A) (ofReal3 B)) (ofReal3 C) =
      ofReal3 ((4⁻¹ : ℝ) • ((A * B - B * A) * C - C * (A * B - B * A)))

theorem dd_ne_commutator : ∃ x y z : Albert, toMatrix (ev (dd x y) z) ≠
    (4⁻¹ : ℝ) • ((toMatrix x * toMatrix y - toMatrix y * toMatrix x) * toMatrix z -
      toMatrix z * (toMatrix x * toMatrix y - toMatrix y * toMatrix x))

def star0 (x y : Albert) : Albert := x * y - (3⁻¹ * tr (x * y)) • 1

def dN (x y z : Albert) : ℝ := 6⁻¹ * (norm3 (x + y + z) - norm3 (x + y) - norm3 (y + z) -
  norm3 (x + z) + norm3 x + norm3 y + norm3 z)

lemma dN_self (x : Albert) : dN x x x = norm3 x

theorem freudenthal (x y z : V) :
    (inner ℝ ((2 : ℝ) • star0 x y) (z : Albert) : ℝ) = 6 * dN x y z
```

## (1) and (2) (the two branchings)

`𝔣₄ ⊗ V = 26 ⊕ 273 ⊕ 1053` and `Λ³V = 273 ⊕ 1053 ⊕ 1274`. The summands are defined here as eigenspaces of the cross operators `Δ` and `Ω`, of Lemma 3.2. Their dimensions and the decompositions are proved, that they are invariant, and that all of them except the **1274** are irreducible. The **1274** is irreducible too: `irreducible_La1274` in the library `AlbertModules`. `V` and `𝔣₄` are irreducible too.

```lean
-- Channels.lean
def Ch26 : Submodule ℝ T := eigenspace cross (-9)

def Ch273 : Submodule ℝ T := eigenspace cross (-3)

def Ch1053 : Submodule ℝ T := eigenspace cross 1

theorem finrank_T : finrank ℝ T = 1352

theorem finrank_channels : finrank ℝ Ch26 = 26 ∧ finrank ℝ Ch273 = 273 ∧
    finrank ℝ Ch1053 = 1053

theorem projectors_symm : Pi26.IsSymmetric ∧ Pi273.IsSymmetric ∧ Pi1053.IsSymmetric
```

```lean
-- Domain.lean
def La273 : Submodule ℝ (⋀[ℝ]^3 V) := eigenspace Om (-6)

def La1053 : Submodule ℝ (⋀[ℝ]^3 V) := eigenspace Om (-2)

def La1274 : Submodule ℝ (⋀[ℝ]^3 V) := eigenspace Om 0

theorem sup_La : La273 ⊔ La1053 ⊔ La1274 = ⊤

theorem finrank_La : finrank ℝ La273 = 273 ∧ finrank ℝ La1053 = 1053 ∧
    finrank ℝ La1274 = 1274
```

```lean
-- SchurForm.lean
def F4.onL : Representation ℝ F4 (⋀[ℝ]^3 V) where
  toFun g := exteriorPower.map 3 (F4.onV g)
  map_one' := by rw [map_one, Module.End.one_eq_id, exteriorPower.map_id]; rfl
  map_mul' g h := by
    rw [_root_.map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, exteriorPower.map_comp]

theorem channels_invariant :
    (∀ S ∈ ({Ch26, Ch273, Ch1053} : Set (Submodule ℝ T)),
      (∀ g, ∀ t ∈ S, F4.onT g t ∈ S) ∧ ∀ Z, ∀ t ∈ S, lieT Z t ∈ S) ∧
    ∀ S ∈ ({La273, La1053, La1274} : Set (Submodule ℝ (⋀[ℝ]^3 V))),
      (∀ g, ∀ x ∈ S, F4.onL g x ∈ S) ∧ ∀ Z, ∀ x ∈ S, lieL Z x ∈ S
```

```lean
-- Irreducible.lean
def repT (r : ℝ) : Subrepresentation F4.onT :=
  ⟨Module.End.eigenspace cross r, fun g t ht => by
    rw [Module.End.mem_eigenspace_iff] at ht ⊢
    rw [F4.cross_onT, ht, map_smul]⟩

def repL (r : ℝ) : Subrepresentation F4.onL :=
  ⟨Module.End.eigenspace Om r, fun g x hx => by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [Om_onL, hx, map_smul]⟩

theorem channel_sub {S U : Submodule ℝ T} (hS : S = Ch26 ∨ S = Ch273 ∨ S = Ch1053) (hUS : U ≤ S)
    (hU : ∀ g, ∀ t ∈ U, F4.onT g t ∈ U) : U = ⊥ ∨ U = S

theorem irreducible_channels : (repT (-9)).toRepresentation.IsIrreducible ∧
    (repT (-3)).toRepresentation.IsIrreducible ∧ (repT 1).toRepresentation.IsIrreducible

theorem irreducible_La : (repL (-6)).toRepresentation.IsIrreducible ∧
    (repL (-2)).toRepresentation.IsIrreducible

theorem irreducible_V : F4.onV.IsIrreducible

theorem irreducible_f4 : F4.onF.IsIrreducible
```

## Lemma 2.1 (The two appearances of 1053 are the same irrep)

The **1053** in `𝔣₄ ⊗ V` and the **1053** in `Λ³V` are both `V_{ω₁+ω₄}`. Proved: they are isomorphic as `𝔣₄`-modules, by `𝒪`, irreducible (see above), with `C₂ = 32`; and the arithmetic of the paper's proof with Weyl's formula. The highest weight is proved in the library `AlbertModules` (`lemma21`).

```lean
-- Branching.lean
def lieT (Z : f4) : Module.End ℝ T :=
  TensorProduct.map (LieAlgebra.ad ℝ f4 Z) LinearMap.id + TensorProduct.map LinearMap.id (actV Z)

def lieL (Z : f4) : Module.End ℝ (⋀[ℝ]^3 V) := der3 (actV Z)

theorem same1053 : (∀ Z, ∀ x ∈ La1053, lieL Z x ∈ La1053) ∧ (∀ Z, ∀ u ∈ Ch1053, lieT Z u ∈ Ch1053) ∧
    ∃ f : La1053 ≃ₗ[ℝ] Ch1053, (∀ x, (f x : T) = ObL x) ∧
      ∀ (Z : f4) (x y : La1053), (y : ⋀[ℝ]^3 V) = lieL Z x → (f y : T) = lieT Z (f x)
```

```lean
-- Weyl.lean
def Weyl.weylDim (n : Fin 4 → ℤ) : ℚ :=
  (posRoots.map fun a => (pair (n + rho) a : ℚ) / pair rho a).prod

theorem Weyl.dimensions : weylDim 0 = 1 ∧ weylDim ![0, 0, 0, 1] = 26 ∧ weylDim ![1, 0, 0, 0] = 52 ∧
    weylDim ![0, 0, 1, 0] = 273 ∧ weylDim ![0, 0, 0, 2] = 324 ∧ weylDim ![1, 0, 0, 1] = 1053 ∧
    weylDim ![2, 0, 0, 0] = 1053 ∧ weylDim ![0, 1, 0, 0] = 1274

theorem Weyl.label_1053 : (∀ x : ℚ, 26 * 12 + 273 * 24 + 1053 * x = 1352 * 30 ↔ x = 32) ∧
    (∀ x : ℚ, 273 * 24 + 1053 * x + 1274 * 36 = 86112 ↔ x = 32) ∧
    52 * Nat.choose 24 2 * 6 = 86112 ∧ cas ![1, 0, 0, 1] = 32 ∧
    wt (![2, 0, 0, 0] + rho) = ![15, 9, 3, 1] ∧ cas ![2, 0, 0, 0] = 79 - 39 ∧
    52 * 26 = 26 + 273 + 1053 ∧ Nat.choose 26 3 = 273 + 1053 + 1274
```

## Lemma 2.2 (The diagonal 1053 is not the hook 1053)

The summand of dimension 1053 in `Sym² 𝔣₄` is not isomorphic to the **1053** in `𝔣₄ ⊗ V` and `Λ³V`, and `Hom_{F₄}(Sym² 𝔣₄, 𝔣₄ ⊗ V) = 0`. The label `V_{2ω₁}` is proved in the library `AlbertModules` (`lemma22`).

```lean
-- GroupHom.lean
theorem symSq_group_hom_eq_zero (B : f4 →ₗ[ℝ] f4 →ₗ[ℝ] T) (hB : ∀ X Y, B X Y = B Y X)
    (h : ∀ (g : F4) X Y, F4.onT g (B X Y) = B (F4.onF g X) (F4.onF g Y)) : B = 0
```

```lean
-- Branching.lean
theorem symSq_hom_eq_zero (B : f4 →ₗ[ℝ] f4 →ₗ[ℝ] T) (hB : ∀ X Y, B X Y = B Y X)
    (h : ∀ Z X Y, lieT Z (B X Y) = B ⁅Z, X⁆ Y + B X ⁅Z, Y⁆) : B = 0
```

```lean
-- SymOperators.lean
def Sy : Submodule ℝ (Module.End ℝ f4) where
  carrier := {S | ∀ X Y, (inner ℝ (S X) Y : ℝ) = inner ℝ X (S Y)}
  add_mem' {S S'} h h' X Y := by
    simp only [LinearMap.add_apply, inner_add_left, inner_add_right, h X Y, h' X Y]
  zero_mem' X Y := by simp
  smul_mem' r S h X Y := by
    simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, h X Y]

def lieE (Z : f4) : Module.End ℝ (Module.End ℝ f4) :=
  LinearMap.mulLeft ℝ (LieAlgebra.ad ℝ f4 Z) - LinearMap.mulRight ℝ (LieAlgebra.ad ℝ f4 Z)

def opA : Module.End ℝ (Module.End ℝ f4) :=
  -∑ c, LinearMap.mulLeft ℝ (LieAlgebra.ad ℝ f4 (stdOrthonormalBasis ℝ f4 c)) *
    LinearMap.mulRight ℝ (LieAlgebra.ad ℝ f4 (stdOrthonormalBasis ℝ f4 c))

theorem casimir_opA (S : Module.End ℝ f4) :
    (-∑ c, lieE (stdOrthonormalBasis ℝ f4 c) * lieE (stdOrthonormalBasis ℝ f4 c)) S =
      (36 : ℝ) • S - (2 : ℝ) • opA S

def Sy0 : Submodule ℝ (Module.End ℝ f4) := Sy ⊓ LinearMap.ker (trace ℝ f4)

theorem opA_quadratic {S : Module.End ℝ f4} (hS : S ∈ Sy0) :
    opA (opA S) = (3 : ℝ) • opA S + (10 : ℝ) • S
```

```lean
-- SymChannels.lean
def Sy1 : Submodule ℝ (Module.End ℝ f4) := Submodule.span ℝ {1}

def Sy324 : Submodule ℝ (Module.End ℝ f4) := Sy0 ⊓ Module.End.eigenspace opA 5

def Sy1053 : Submodule ℝ (Module.End ℝ f4) := Sy0 ⊓ Module.End.eigenspace opA (-2)

theorem sup_Sy : Sy1 ⊔ Sy324 ⊔ Sy1053 = Sy

theorem finrank_Sy : finrank ℝ Sy1 = 1 ∧ finrank ℝ Sy324 = 324 ∧ finrank ℝ Sy1053 = 1053

theorem casimir_Sy : (∀ S ∈ Sy1, (-∑ c, lieE (stdOrthonormalBasis ℝ f4 c) *
      lieE (stdOrthonormalBasis ℝ f4 c)) S = 0) ∧
    (∀ S ∈ Sy324, (-∑ c, lieE (stdOrthonormalBasis ℝ f4 c) *
      lieE (stdOrthonormalBasis ℝ f4 c)) S = (26 : ℝ) • S) ∧
    ∀ S ∈ Sy1053, (-∑ c, lieE (stdOrthonormalBasis ℝ f4 c) *
      lieE (stdOrthonormalBasis ℝ f4 c)) S = (40 : ℝ) • S

theorem diag1053 : finrank ℝ Sy1053 = 1053 ∧ (∀ Z, ∀ S ∈ Sy1053, lieE Z S ∈ Sy1053) ∧
    (∀ f : Sy1053 →ₗ[ℝ] T, (∀ (Z : f4) (S S' : Sy1053), (S' : Module.End ℝ f4) = lieE Z S →
      f S' = lieT Z (f S)) → f = 0) ∧
    ∀ f : Sy1053 →ₗ[ℝ] ⋀[ℝ]^3 V, (∀ (Z : f4) (S S' : Sy1053), (S' : Module.End ℝ f4) = lieE Z S →
      f S' = lieL Z (f S)) → f = 0
```

```lean
-- Quartic.lean
theorem quartic (Z : f4) : 12 * trace ℝ Albert (ev Z * (ev Z * (ev Z * ev Z))) =
    trace ℝ Albert (ev Z * ev Z) ^ 2
```

```lean
-- Weyl.lean
theorem Weyl.symSq_values : cas 0 = 0 ∧ cas ![0, 0, 0, 2] = 26 ∧ cas ![2, 0, 0, 0] = 40 ∧
    52 * 53 / 2 = 1 + 324 + 1053
```

## Section 2.3: (3), (4) and (5)

The absorption map `q(D ⊗ c) = Dc`, `q q* = 12`, `Π₂₆ = q* q/12`, and the cross operator `Δ`. It does not depend on the orthonormal basis of `𝔣₄`, and it commutes with `F₄`. (4): the endomorphisms of `𝔣₄ ⊗ V` that commute with `F₄` are the combinations of the three projectors, which are linearly independent, and they are the polynomials in `Δ`.

```lean
-- Target.lean
def q : T →ₗ[ℝ] V := TensorProduct.lift actV

def cross : Module.End ℝ T :=
  -∑ c, TensorProduct.map (LieAlgebra.ad ℝ f4 (stdOrthonormalBasis ℝ f4 c))
    (actV (stdOrthonormalBasis ℝ f4 c))

theorem cross_eq {κ : Type*} [Fintype κ] (t : OrthonormalBasis κ ℝ f4) :
    cross = -∑ c, TensorProduct.map (LieAlgebra.ad ℝ f4 (t c)) (actV (t c))

def qq : Module.End ℝ T := LinearMap.adjoint q ∘ₗ q

theorem q_adjoint_q : q ∘ₗ LinearMap.adjoint q = (12 : ℝ) • LinearMap.id
```

```lean
-- Channels.lean
theorem Pi26_eq : Pi26 = (12 : ℝ)⁻¹ • qq
```

```lean
-- Vanishing.lean
def F4 : Subgroup (Albert ≃ₗ[ℝ] Albert) where
  carrier := {g | ∀ x y, g (x * y) = g x * g y}
  mul_mem' {g h} hg hh x y := by
    rw [LinearEquiv.mul_apply, hh x y, hg]; rfl
  one_mem' _ _ := rfl
  inv_mem' {g} hg x y := by
    refine g.injective ?_
    rw [hg]
    have h : ∀ z, g (g⁻¹ z) = z := g.apply_symm_apply
    rw [h, h, h]

def onV : Representation ℝ F4 V where
  toFun g := (g.1 : Albert →ₗ[ℝ] Albert).restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    exact (tr_map g x).trans hx
  map_one' := rfl
  map_mul' _ _ := rfl

def onF : Representation ℝ F4 f4 where
  toFun g := ((g.1.conj : Module.End ℝ Albert →ₗ[ℝ] Module.End ℝ Albert).restrict
    (p := f4.toSubmodule) (q := f4.toSubmodule) fun X hX x y => by
      have h : ∀ z, g.1.conj X z = g.1 (X ((g⁻¹).1 z)) := fun z => rfl
      simp only [LinearEquiv.coe_coe, h]
      rw [map_mul, mem_f4.1 hX, map_add, map_mul, map_mul, apply_inv, apply_inv])
  map_one' := rfl
  map_mul' _ _ := rfl

def onT : Representation ℝ F4 T := onF.tprod onV

theorem F4.cross_onT (g : F4) (t : T) : cross (onT g t) = onT g (cross t)
```

```lean
-- Commutant.lean
theorem commutant (Φ : Module.End ℝ T) : (∀ (g : F4) (t : T), Φ (F4.onT g t) = F4.onT g (Φ t)) ↔
    Φ ∈ Submodule.span ℝ {Pi26, Pi273, Pi1053}

theorem projectors_independent : LinearIndependent ℝ ![Pi26, Pi273, Pi1053]

theorem commutant_adjoin (Φ : Module.End ℝ T) :
    (∀ (g : F4) (t : T), Φ (F4.onT g t) = F4.onT g (Φ t)) ↔ Φ ∈ Algebra.adjoin ℝ {cross}
```

## Definition 3.1 (Chiral cubic carrier), the Heisenberg vertex algebra 𝒲

`𝒲` is the Heisenberg vertex algebra on `V` with the form `T`. A Heisenberg vertex algebra on a Euclidean space `E` is a vertex algebra with a linear map `h` from `E` such that `h_a(1) h_b = ⟨a, b⟩ vac`, the other products `h_a(n) h_b`, `n ≥ 0`, are zero, the `h_a` generate, and `vac ≠ 0`. It exists: on polynomials in the variables `x_{i,k}`, which stand for `hᵢ(-k-1) vac`. The fields `X_a`, `A_D` and `B_u` of the definition are not constructed. By Remark 7.1 (below) `X` and `A` are zero without `B`.

```lean
-- VertexAlgebra.lean
class VertexAlgebra (U : Type*) [AddCommGroup U] [Module ℝ U] where
  /-- The product `a_(n) b`. -/
  prod : ℤ → U →ₗ[ℝ] U →ₗ[ℝ] U
  /-- The vacuum. -/
  vac : U
  truncation : ∀ a b : U, ∃ N : ℤ, ∀ n, N ≤ n → prod n a b = 0
  vac_prod : ∀ (n : ℤ) (a : U), prod n vac a = if n = -1 then a else 0
  prod_vac : ∀ a : U, prod (-1) a vac = a
  prod_vac_nonneg : ∀ (n : ℤ) (a : U), 0 ≤ n → prod n a vac = 0
  borcherds : ∀ (m n r : ℤ) (a b c : U),
    ∑ᶠ j : ℕ, Ring.choose m j • prod (m + n - j) (prod (r + j) a b) c =
      ∑ᶠ j : ℕ, ((-1) ^ j * Ring.choose r j) •
        (prod (m + r - j) a (prod (n + j) b c) -
          (r.negOnePow : ℤ) • prod (n + r - j) b (prod (m + j) a c))
```

```lean
-- Heisenberg.lean
structure IsHeisenberg (h : E →ₗ[ℝ] U) : Prop where
  /-- The coefficient of the second-order pole is the form: `κ₂ = 1`. -/
  prod_one : ∀ a b, prod 1 (h a) (h b) = (inner ℝ a b : ℝ) • vac
  prod_zero : ∀ a b, prod 0 (h a) (h b) = 0
  prod_of_two_le : ∀ (n : ℤ) (a b), 2 ≤ n → prod n (h a) (h b) = 0
  /-- `U` is spanned by the elements `h_{a₁}(n₁) ⋯ h_{a_k}(n_k) vac`. -/
  generates : ∀ S : Submodule ℝ U, vac ∈ S → (∀ a (n : ℤ), ∀ u ∈ S, prod n (h a) u ∈ S) → S = ⊤
  vac_ne_zero : (vac : U) ≠ 0

def omega (h : E →ₗ[ℝ] U) : U := (2⁻¹ : ℝ) • ∑ i, prod (-1) (h (e i)) (h (e i))

def cubicState (h : E →ₗ[ℝ] U) (t : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : U :=
  ∑ i, ∑ j, ∑ k, t (e i) (e j) (e k) • cub h (e i) (e j) (e k)

def dV : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => (3⁻¹ : ℝ) • (innerₛₗ ℝ ((x : Albert) * y)) ∘ₗ V.subtype)
    (fun x y z => LinearMap.ext fun w => by
      change (3⁻¹ : ℝ) * (inner ℝ (((x : Albert) + (y : Albert)) * (z : Albert)) (w : Albert) : ℝ) =
        3⁻¹ * (inner ℝ ((x : Albert) * z) (w : Albert) : ℝ) +
        3⁻¹ * (inner ℝ ((y : Albert) * z) (w : Albert) : ℝ)
      rw [add_mul, inner_add_left, mul_add])
    (fun r x y => LinearMap.ext fun w => by
      change (3⁻¹ : ℝ) * (inner ℝ ((r • (x : Albert)) * (y : Albert)) (w : Albert) : ℝ) =
        r * (3⁻¹ * (inner ℝ ((x : Albert) * y) (w : Albert) : ℝ))
      rw [smul_mul_assoc, real_inner_smul_left, mul_left_comm])
    (fun x y z => LinearMap.ext fun w => by
      change (3⁻¹ : ℝ) * (inner ℝ ((x : Albert) * ((y : Albert) + (z : Albert))) (w : Albert) : ℝ) =
        3⁻¹ * (inner ℝ ((x : Albert) * y) (w : Albert) : ℝ) +
        3⁻¹ * (inner ℝ ((x : Albert) * z) (w : Albert) : ℝ)
      rw [mul_add, inner_add_left, mul_add])
    (fun r x y => LinearMap.ext fun w => by
      change (3⁻¹ : ℝ) * (inner ℝ ((x : Albert) * (r • (y : Albert))) (w : Albert) : ℝ) =
        r * (3⁻¹ * (inner ℝ ((x : Albert) * y) (w : Albert) : ℝ))
      rw [mul_smul_comm, real_inner_smul_left, mul_left_comm])
```

```lean
-- HeisenbergFock.lean
abbrev Fock (ι : Type*) : Type _ := MvPolynomial (ι × ℕ) ℝ

def mode (i : ι) : ℤ → Module.End ℝ (Fock ι)
  | .negSucc k => LinearMap.mulLeft ℝ (x i k)
  | .ofNat 0 => 0
  | .ofNat (k + 1) => ((k : ℝ) + 1) • (pd i k).toLinearMap

def heis (e : OrthonormalBasis ι ℝ E) : E →ₗ[ℝ] Fock ι := e.toBasis.constr ℝ fun i => x i 0

theorem exists_heisenberg (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℝ U)
      (_ : VertexAlgebra U) (h : E →ₗ[ℝ] U), IsHeisenberg h

theorem exists_carrier_heisenberg : ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℝ U)
    (_ : VertexAlgebra U) (h : V →ₗ[ℝ] U), IsHeisenberg h ∧
      ∀ (ι : Type) [Fintype ι] (v : OrthonormalBasis ι ℝ V),
        VertexAlgebra.prod 3 (omega v h) (omega v h) = (26 / 2 : ℝ) • (VertexAlgebra.vac : U) ∧
        cubicState v h dV ≠ 0 ∧
        VertexAlgebra.prod 1 (omega v h) (cubicState v h dV) = (3 : ℝ) • cubicState v h dV ∧
        ∀ n : ℤ, 2 ≤ n → VertexAlgebra.prod n (omega v h) (cubicState v h dV) = 0
```

## Proposition 3.1 (Settled symmetric sector)

(i) The `D_{a,b}` span `𝔣₄`, of dimension 52, they are derivations and kill the unit; from the proof, the kernel of `Λ²V → 𝔣₄` has dimension 273. (ii) `𝒲` has `c = 26`: for `ω = ½ ∑ hᵢ(-1) hᵢ`, `ω_(3) ω = (26/2) vac`, and the modes of `ω` satisfy the Virasoro relations. The normalization `κ₂ = 1` is the coefficient in `h_a(1) h_b = T(a, b) vac`. (iii) The trace `d_{ijj}` is zero, by Schur's lemma for `26 → 1`. So the cubic state `W_d` is primary of weight three, and the fourth-order pole `ω_(3) W_d` is zero; also `W_d ≠ 0`.

```lean
-- Symmetric.lean
theorem settled : Submodule.span ℝ (Set.range fun p : V × V => dd (p.1 : Albert) p.2) = ⊤ ∧
    finrank ℝ f4 = 52 ∧ (∀ a b x y : Albert,
      ev (dd a b) (x * y) = ev (dd a b) x * y + x * ev (dd a b) y) ∧
    (∀ a b : Albert, ev (dd a b) 1 = 0) ∧ Function.Surjective D2 ∧ finrank ℝ W273 = 273

theorem cubic_trace {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ V) (y : V) :
    ∑ i, (inner ℝ ((v i : Albert) * v i) (y : Albert) : ℝ) = 0

theorem invariant_form_eq_zero (f : V →ₗ[ℝ] ℝ) (h : ∀ (X : f4) (c : V), f (act X c) = 0) :
    f = 0
```

```lean
-- Heisenberg.lean
-- assumes H : IsHeisenberg h
theorem IsHeisenberg.omega_comm (m n : ℤ) (a : E) (c : U) :
    prod m (omega e h) (prod n (h a) c) = prod n (h a) (prod m (omega e h) c) -
      (n : ℝ) • prod (m + n - 1) (h a) c

-- assumes H : IsHeisenberg h
theorem IsHeisenberg.omega_zero (u : U) : prod 0 (omega e h) u = transl u

-- assumes H : IsHeisenberg h
theorem IsHeisenberg.virasoro (m n : ℤ) (u : U) :
    prod (m + 1) (omega e h) (prod (n + 1) (omega e h) u) -
        prod (n + 1) (omega e h) (prod (m + 1) (omega e h) u) =
      ((m : ℝ) - n) • prod (m + n + 1) (omega e h) u +
        if m + n = 0 then ((Fintype.card ι : ℝ) / 12 * ((m : ℝ) ^ 3 - m)) • u else 0

theorem central_charge {h : V →ₗ[ℝ] U} (H : IsHeisenberg h) (v : OrthonormalBasis ι ℝ V) :
    prod 3 (omega v h) (omega v h) = (26 / 2 : ℝ) • (vac : U) ∧ ∀ (m n : ℤ) (u : U),
      prod (m + 1) (omega v h) (prod (n + 1) (omega v h) u) -
          prod (n + 1) (omega v h) (prod (m + 1) (omega v h) u) =
        ((m : ℝ) - n) • prod (m + n + 1) (omega v h) u +
          if m + n = 0 then ((26 : ℝ) / 12 * ((m : ℝ) ^ 3 - m)) • u else 0

def contraction (t : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (y : E) : ℝ :=
  ∑ i, (t (e i) (e i) y + t (e i) y (e i) + t y (e i) (e i))

-- assumes H : IsHeisenberg h
theorem IsHeisenberg.omega_cubicState (t : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    prod 1 (omega e h) (cubicState e h t) = (3 : ℝ) • cubicState e h t ∧
    prod 2 (omega e h) (cubicState e h t) = 0 ∧
    prod 3 (omega e h) (cubicState e h t) = ∑ k, contraction e t (e k) • h (e k) ∧
    ∀ n : ℤ, 4 ≤ n → prod n (omega e h) (cubicState e h t) = 0

theorem cubic_primary {h : V →ₗ[ℝ] U} (H : IsHeisenberg h) (v : OrthonormalBasis ι ℝ V) :
    cubicState v h dV ≠ 0 ∧ prod 1 (omega v h) (cubicState v h dV) = (3 : ℝ) • cubicState v h dV ∧
    ∀ n : ℤ, 2 ≤ n → prod n (omega v h) (cubicState v h dV) = 0
```

## Lemma 3.2 (Casimir eigenvalues from the Weyl vector)

The Weyl vector, the table of `|λ + ρ|²` and `C₂`, `Δ = ½ (C₂ - 30)` with the eigenvalues `-9, -3, 1` and `(Δ + 9)(Δ + 3)(Δ - 1) = 0`, and `Ω = ½ (C₂ - 36)` with the eigenvalues `-6, -2, 0`. The statements on `Δ` and `Ω` are proved for the operators, without weights.

```lean
-- Weyl.lean
def Weyl.posRoots : List (Fin 4 → ℤ) :=
  [![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2],
    ![1, 1, 1, 1], ![1, 1, 1, -1], ![1, 1, -1, 1], ![1, 1, -1, -1],
    ![1, -1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1], ![1, -1, -1, -1],
    ![2, 2, 0, 0], ![2, -2, 0, 0], ![2, 0, 2, 0], ![2, 0, -2, 0], ![2, 0, 0, 2], ![2, 0, 0, -2],
    ![0, 2, 2, 0], ![0, 2, -2, 0], ![0, 2, 0, 2], ![0, 2, 0, -2], ![0, 0, 2, 2], ![0, 0, 2, -2]]

def Weyl.simple : Fin 4 → Fin 4 → ℤ :=
  ![![0, 2, -2, 0], ![0, 0, 2, -2], ![0, 0, 0, 2], ![1, -1, -1, -1]]

def Weyl.om : Fin 4 → Fin 4 → ℤ := ![![2, 2, 0, 0], ![4, 2, 2, 0], ![3, 1, 1, 1], ![2, 0, 0, 0]]

def Weyl.ip (x y : Fin 4 → ℤ) : ℚ := (dot x y : ℚ) / 4

def Weyl.rho : Fin 4 → ℤ := ![1, 1, 1, 1]

def Weyl.cas (n : Fin 4 → ℤ) : ℚ := ip (wt (n + rho)) (wt (n + rho)) - ip (wt rho) (wt rho)

theorem Weyl.root_data : posRoots.length = 24 ∧ posRoots.Nodup ∧ (∀ i, simple i ∈ posRoots) ∧
    (∀ i j, 2 * dot (simple i) (simple j) = CartanMatrix.F₄ i j * dot (simple j) (simple j)) ∧
    (∀ a ∈ posRoots, ∀ j, a j = ∑ i, co a i * simple i j) ∧ (∀ a ∈ posRoots, ∀ i, 0 ≤ co a i) ∧
    ∀ a ∈ posRoots, ∀ i, refl i a ∈ posRoots ∨ -refl i a ∈ posRoots

theorem Weyl.fundamental : (∀ i j, 2 * dot (om i) (simple j) =
      (if i = j then 1 else 0) * dot (simple j) (simple j)) ∧
    ∀ a ∈ posRoots, ∀ i, cr a i * dot a a = 2 * dot (om i) a

theorem Weyl.weyl_vector : posRoots.sum = 2 • ![11, 5, 3, 1] ∧ wt rho = ![11, 5, 3, 1] ∧
    ip (wt rho) (wt rho) = 39 ∧ (39 : ℚ) = 3 * 13 ∧ (39 : ℚ) = 9 * 52 / 12

theorem Weyl.casimir_table :
    (wt (![0, 0, 0, 1] + rho) = ![13, 5, 3, 1] ∧
      ip (wt (![0, 0, 0, 1] + rho)) (wt (![0, 0, 0, 1] + rho)) = 51 ∧ cas ![0, 0, 0, 1] = 12) ∧
    (wt (![1, 0, 0, 0] + rho) = ![13, 7, 3, 1] ∧
      ip (wt (![1, 0, 0, 0] + rho)) (wt (![1, 0, 0, 0] + rho)) = 57 ∧ cas ![1, 0, 0, 0] = 18) ∧
    (wt (![0, 0, 1, 0] + rho) = ![14, 6, 4, 2] ∧
      ip (wt (![0, 0, 1, 0] + rho)) (wt (![0, 0, 1, 0] + rho)) = 63 ∧ cas ![0, 0, 1, 0] = 24) ∧
    (wt (![1, 0, 0, 1] + rho) = ![15, 7, 3, 1] ∧
      ip (wt (![1, 0, 0, 1] + rho)) (wt (![1, 0, 0, 1] + rho)) = 71 ∧ cas ![1, 0, 0, 1] = 32) ∧
    (wt (![0, 1, 0, 0] + rho) = ![15, 7, 5, 1] ∧
      ip (wt (![0, 1, 0, 0] + rho)) (wt (![0, 1, 0, 0] + rho)) = 75 ∧ cas ![0, 1, 0, 0] = 36)

theorem Weyl.cross_values : (cas ![0, 0, 0, 1] - (cas ![1, 0, 0, 0] + cas ![0, 0, 0, 1])) / 2 = -9 ∧
    (cas ![0, 0, 1, 0] - (cas ![1, 0, 0, 0] + cas ![0, 0, 0, 1])) / 2 = -3 ∧
    (cas ![1, 0, 0, 1] - (cas ![1, 0, 0, 0] + cas ![0, 0, 0, 1])) / 2 = 1 ∧
    (cas ![0, 0, 1, 0] - 3 * cas ![0, 0, 0, 1]) / 2 = -6 ∧
    (cas ![1, 0, 0, 1] - 3 * cas ![0, 0, 0, 1]) / 2 = -2 ∧
    (cas ![0, 1, 0, 0] - 3 * cas ![0, 0, 0, 1]) / 2 = 0
```

```lean
-- Derivations.lean
theorem sum_lie_lie (X : f4) : ∑ c, ⁅t c, ⁅t c, X⁆⁆ = -((18 : ℝ) • X)

theorem sum_ev_ev (x y : Albert) :
    ∑ c, (inner ℝ (ev (t c) x) (ev (t c) y) : ℝ) = 12 * inner ℝ x y - 4 * (tr x * tr y)
```

```lean
-- Branching.lean
theorem cross_eq_casimir {κ : Type*} [Fintype κ] (t : OrthonormalBasis κ ℝ f4) :
    cross = (2⁻¹ : ℝ) • (-∑ c, lieT (t c) * lieT (t c) - (30 : ℝ) • 1)

theorem casimir_channels {κ : Type*} [Fintype κ] (t : OrthonormalBasis κ ℝ f4) :
    (∀ u ∈ Ch26, (-∑ c, lieT (t c) * lieT (t c)) u = (12 : ℝ) • u) ∧
      (∀ u ∈ Ch273, (-∑ c, lieT (t c) * lieT (t c)) u = (24 : ℝ) • u) ∧
        ∀ u ∈ Ch1053, (-∑ c, lieT (t c) * lieT (t c)) u = (32 : ℝ) • u
```

```lean
-- Target.lean
theorem cross_cubic : (cross + (9 : ℝ) • 1) * (cross + (3 : ℝ) • 1) * (cross - 1) = 0
```

```lean
-- Domain.lean
def Om : Module.End ℝ (⋀[ℝ]^3 V) := -∑ i, pair3 (actV (stdOrthonormalBasis ℝ f4 i))

theorem Om_eq : Om = (2⁻¹ : ℝ) • (-∑ i, der3 (actV (stdOrthonormalBasis ℝ f4 i)) *
    der3 (actV (stdOrthonormalBasis ℝ f4 i)) - (36 : ℝ) • 1)

theorem Om_cubic : Om * (Om + (2 : ℝ) • 1) * (Om + (6 : ℝ) • 1) = 0
```

## Remark 3.2 (13 = h + 1 and the alcove wall)

The numbers `(ρ, α^∨)` run over `1, …, 11`. So 13 divides the dimension if and only if it divides some `(λ + ρ, α^∨)`. This happens for exactly one positive root for **26**, **52**, **273**, **1053**, **1274**, and for none for **1** and **324**.

```lean
-- Weyl.lean
def Weyl.pair (n a : Fin 4 → ℤ) : ℤ := ∑ i, n i * cr a i

theorem Weyl.rho_values : (∀ k : ℤ, k ∈ posRoots.map (pair rho) ↔ k ∈ Finset.Icc 1 11) ∧
    2 * posRoots.length = 4 * 12 ∧ 4 + 2 * posRoots.length = 4 * (12 + 1)

theorem Weyl.thirteen_dvd (n : Fin 4 → ℤ) (N : ℤ) (hN : weylDim n = N) :
    13 ∣ N ↔ ∃ a ∈ posRoots, 13 ∣ pair (n + rho) a

theorem Weyl.thirteen : (∀ n ∈ [![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 1],
      ![0, 1, 0, 0]], (posRoots.filter fun a => pair (n + rho) a = 13).length = 1 ∧
        ∀ a ∈ posRoots, 1 ≤ pair (n + rho) a ∧ pair (n + rho) a ≤ 15) ∧
    ∀ n ∈ [0, ![0, 0, 0, 2]], ∀ a ∈ posRoots, ¬13 ∣ pair (n + rho) a

theorem Weyl.thirty_nine : 273 = 39 * 7 ∧ 1053 = 39 * 27
```

## Proposition 3.3 (Channel projectors by Lagrange interpolation)

`Π₂₆ = (Δ + 3)(Δ - 1)/60`, `Π₂₇₃ = (Δ + 9)(Δ - 1)/(-24)`, `Π₁₀₅₃ = (Δ + 9)(Δ + 3)/40` are orthogonal idempotents with sum 1.

```lean
-- Channels.lean
def Pi26 : Module.End ℝ T := (60 : ℝ)⁻¹ • ((cross + (3 : ℝ) • 1) * (cross - 1))

def Pi273 : Module.End ℝ T := (-24 : ℝ)⁻¹ • ((cross + (9 : ℝ) • 1) * (cross - 1))

def Pi1053 : Module.End ℝ T := (40 : ℝ)⁻¹ • ((cross + (9 : ℝ) • 1) * (cross + (3 : ℝ) • 1))

theorem projectors : IsIdempotentElem Pi26 ∧ IsIdempotentElem Pi273 ∧ IsIdempotentElem Pi1053 ∧
    Pi26 + Pi273 + Pi1053 = 1 ∧ Pi26 * Pi273 = 0 ∧ Pi273 * Pi26 = 0 ∧ Pi26 * Pi1053 = 0 ∧
    Pi1053 * Pi26 = 0 ∧ Pi273 * Pi1053 = 0 ∧ Pi1053 * Pi273 = 0
```

## Remark 3.3 (Restriction to ker q)

On `ker q = 273 ⊕ 1053` the projectors are `Π₂₇₃ = (1 - Δ)/4` and `Π₁₀₅₃ = (Δ + 3)/4`.

```lean
-- Channels.lean
theorem projectors_ker {t : T} (h : q t = 0) : Pi26 t = 0 ∧
    Pi273 t = (4 : ℝ)⁻¹ • (t - cross t) ∧ Pi1053 t = (4 : ℝ)⁻¹ • (cross t + (3 : ℝ) • t)

theorem ker_q : LinearMap.ker q = Ch273 ⊔ Ch1053

theorem finrank_ker_q : finrank ℝ (LinearMap.ker q) = 1326
```

## Lemma 4.1 (Composite and descendant span)

The `L_{-1}`-descendants of `ω`, `X`, `A`, `B` and the `X × X` composites at weight four have content in `{1, 26, 52, 273, 324}`. So there is no **1053**, and the **273** consists of the `L_{-1} B_u`. Without `B` the content is contained in `{1, 26, 52, 324}`, and the **52** does not occur either, because `L_{-1} A_D = 0`. With `B ≠ 0` the **273** occurs. `M` is `fourSpan`, the span of the vectors in the paper's proof. In the carriers of Theorem 5.3 of "The Albert-Griess Carrier" with central charge `c ≠ -6` the content is exactly `{1, 26, 52, 273, 324}` (`span_exact`); that these carriers exist is not proved here.

```lean
-- EquivariantMaps.lean
def starV : V →ₗ[ℝ] V →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (fun a b => traceless ((a : Albert) * b))
    (fun a b c => by rw [Submodule.coe_add, add_mul, map_add])
    (fun r a b => by rw [Submodule.coe_smul, smul_mul_assoc, map_smul])
    (fun a b c => by rw [Submodule.coe_add, mul_add, map_add])
    (fun r a b => by rw [Submodule.coe_smul, mul_smul_comm, map_smul])

def HasCasimir (σ : Representation ℝ F4 R) (l : ℝ) : Prop :=
  ∃ τ : f4 → Module.End ℝ R, (∀ Z r, HasDerivAt (fun s => σ (flow Z s) r) (τ Z r) 0) ∧
    ∀ r, ∑ c, τ (stdOrthonormalBasis ℝ f4 c) (τ (stdOrthonormalBasis ℝ f4 c) r) = -l • r

theorem hasCasimir_repT (r : ℝ) : HasCasimir (repT r).toRepresentation (30 + 2 * r)

theorem HasCasimir.hom_sym (hσ : HasCasimir σ l) {β : V →ₗ[ℝ] V →ₗ[ℝ] R}
    (hβ : ∀ a b, β a b = β b a) (h : ∀ g a b, σ g (β a b) = β (F4.onV g a) (F4.onV g b))
    (h0 : l ≠ 0) (h12 : l ≠ 12) (h26 : l ≠ 26) : β = 0

theorem HasCasimir.hom_alt (hσ : HasCasimir σ l) {β : V →ₗ[ℝ] V →ₗ[ℝ] R}
    (hβ : ∀ a b, β a b = -β b a) (h : ∀ g a b, σ g (β a b) = β (F4.onV g a) (F4.onV g b))
    (h18 : l ≠ 18) (h24 : l ≠ 24) : β = 0
```

```lean
-- SymSquareV.lean
def swapV : V ⊗[ℝ] V →ₗ[ℝ] V ⊗[ℝ] V := (TensorProduct.comm ℝ V V).toLinearMap

def formV : V ⊗[ℝ] V →ₗ[ℝ] ℝ := TensorProduct.lift (innerₗ V)

def mulV : V ⊗[ℝ] V →ₗ[ℝ] V := TensorProduct.lift starV

def S324 : Submodule ℝ (V ⊗[ℝ] V) :=
  LinearMap.ker (swapV - LinearMap.id) ⊓ LinearMap.ker formV ⊓ LinearMap.ker mulV

def tens0 : V ⊗[ℝ] V := ∑ i, stdOrthonormalBasis ℝ V i ⊗ₜ[ℝ] stdOrthonormalBasis ℝ V i

def tens26 : V →ₗ[ℝ] V ⊗[ℝ] V :=
  ∑ i, TensorProduct.mk ℝ V V (stdOrthonormalBasis ℝ V i) ∘ₗ starV (stdOrthonormalBasis ℝ V i)

theorem sym_decomp {x : V ⊗[ℝ] V} (hx : swapV x = x) : ∃ u ∈ S324,
    x = (26⁻¹ * formV x : ℝ) • tens0 + tens26 ((3 / 7 : ℝ) • mulV x) + u

theorem finrank_S324 : finrank ℝ S324 = 324

def onVV : Representation ℝ F4 (V ⊗[ℝ] V) := F4.onV.tprod F4.onV

theorem onVV_S324 (g : F4) {x : V ⊗[ℝ] V} (hx : x ∈ S324) : onVV g x ∈ S324

theorem casimir_S324 {κ : Type*} [Fintype κ] (t : OrthonormalBasis κ ℝ f4) :
    (∀ Z, ∀ x ∈ S324, lie2 Z x ∈ S324) ∧
      ∀ x ∈ S324, (-∑ c, lie2 (t c) * lie2 (t c)) x = (26 : ℝ) • x
```

```lean
-- CompositeSpan.lean
structure XProducts (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U) (B : W273 →ₗ[ℝ] U) (w : U) (r m : ℝ) :
    Prop where
  prod_ge_four : ∀ (n : ℤ) (a b : V), 4 ≤ n → prod n (X a) (X b) = 0
  prod_three : ∀ a b : V, prod 3 (X a) (X b) = (r * inner ℝ a b : ℝ) • vac
  prod_two : ∀ a b : V, prod 2 (X a) (X b) = 0
  prod_one : ∀ a b : V, prod 1 (X a) (X b) = X (starV a b) + (m * inner ℝ a b : ℝ) • w
  prod_zero : ∀ a b : V, prod 0 (X a) (X b) = (2⁻¹ : ℝ) • transl (X (starV a b) +
    (m * inner ℝ a b : ℝ) • w) + A (dd (a : Albert) b) + B (pi273 (wedge2 a b))

theorem composite_commutator (h : XProducts X A B w r m) (a b : V) :
    prod (-1) (X a) (X b) - prod (-1) (X b) (X a) =
      transl (A (dd (a : Albert) b)) + transl (B (pi273 (wedge2 a b)))

def compX (X : V →ₗ[ℝ] U) : V ⊗[ℝ] V →ₗ[ℝ] U :=
  TensorProduct.lift ((prod (-1) ∘ₗ X).compl₂ X)

def fourSpan (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U) (B : W273 →ₗ[ℝ] U) (w : U) : Submodule ℝ U :=
  LinearMap.range (compX X) ⊔ Submodule.span ℝ {prod (-1) w w, transl (transl w)} ⊔
    LinearMap.range (prod (-1) w ∘ₗ X) ⊔
      LinearMap.range ((transl : U →ₗ[ℝ] U) ∘ₗ (transl : U →ₗ[ℝ] U) ∘ₗ X) ⊔
        LinearMap.range ((transl : U →ₗ[ℝ] U) ∘ₗ A) ⊔ LinearMap.range ((transl : U →ₗ[ℝ] U) ∘ₗ B)

def fourSpan0 (X : V →ₗ[ℝ] U) (w : U) : Submodule ℝ U :=
  Submodule.span ℝ {prod (-1) w w, transl (transl w), compX X tens0} ⊔
    LinearMap.range (prod (-1) w ∘ₗ X) ⊔
      LinearMap.range ((transl : U →ₗ[ℝ] U) ∘ₗ (transl : U →ₗ[ℝ] U) ∘ₗ X) ⊔
        LinearMap.range (compX X ∘ₗ tens26) ⊔ S324.map (compX X)

theorem composite_span (h : XProducts X A B w r m) : fourSpan X A B w = fourSpan0 X w ⊔
    LinearMap.range ((transl : U →ₗ[ℝ] U) ∘ₗ A) ⊔ LinearMap.range ((transl : U →ₗ[ℝ] U) ∘ₗ B)

structure Acts (ρ : Representation ℝ F4 U) (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U) (w : U) : Prop where
  prod : ∀ g n a b, ρ g (prod n a b) = VertexAlgebra.prod n (ρ g a) (ρ g b)
  vac : ∀ g, ρ g VertexAlgebra.vac = VertexAlgebra.vac
  X : ∀ g a, ρ g (X a) = X (F4.onV g a)
  A : ∀ g D, ρ g (A D) = A (F4.onF g D)
  w : ∀ g, ρ g w = w

theorem no_other_channel (h : XProducts X A B w r m) (hρ : Acts ρ X A w) (hσ : HasCasimir σ l)
    (h0 : l ≠ 0) (h12 : l ≠ 12) (h18 : l ≠ 18) (h26 : l ≠ 26) (h24 : l ≠ 24 ∨ B = 0)
    (φ : fourSpan X A B w →ₗ[ℝ] R)
    (hφ : ∀ g (x : fourSpan X A B w), φ ⟨ρ g x, hρ.fourSpan h g x.2⟩ = σ g (φ x)) : φ = 0

theorem no_1053 (h : XProducts X A B w r m) (hρ : Acts ρ X A w)
    (φ : fourSpan X A B w →ₗ[ℝ] (repT 1).toSubmodule) (hφ : ∀ g (x : fourSpan X A B w),
      φ ⟨ρ g x, hρ.fourSpan h g x.2⟩ = (repT 1).toRepresentation g (φ x)) : φ = 0

theorem no_273 (h : XProducts X A 0 w r m) (hρ : Acts ρ X A w)
    (φ : fourSpan X A 0 w →ₗ[ℝ] (repT (-3)).toSubmodule) (hφ : ∀ g (x : fourSpan X A 0 w),
      φ ⟨ρ g x, hρ.fourSpan h g x.2⟩ = (repT (-3)).toRepresentation g (φ x)) : φ = 0

theorem no_52 (h : XProducts X A 0 w r m) : (∀ D, transl (A D) = 0) ∧
    ∀ (ρ : Representation ℝ F4 U) (hρ : Acts ρ X A w) (φ : fourSpan X A 0 w →ₗ[ℝ] f4),
      (∀ g (x : fourSpan X A 0 w), φ ⟨ρ g x, hρ.fourSpan h g x.2⟩ = F4.onF g (φ x)) → φ = 0

theorem span_minimal (h : XProducts X A 0 w r m)
    (hw0 : ∀ a, prod 0 w (X a) = transl (X a)) (hw1 : ∀ a, prod 1 w (X a) = (2 : ℝ) • X a)
    (hw2 : ∀ (n : ℤ) (a : V), 2 ≤ n → prod n w (X a) = 0)
    (hA : ∀ D, prod 1 w (A D) = (3 : ℝ) • A D) : X = 0 ∧ A = 0 ∧
      fourSpan X A 0 w = Submodule.span ℝ {prod (-1) w w, transl (transl w)}

theorem transl_B_mem (h : XProducts X A B w r m) (u : W273) : transl (B u) ∈
    Submodule.span ℝ {x | ∃ a b : V, x = prod (-1) (X a) (X b) - prod (-1) (X b) (X a)}

theorem transl_B_ne_zero (B : W273 →ₗ[ℝ] U) (hB : B ≠ 0) {v : U} {r : ℝ} (hr : r ≠ 0)
    (hv : ∀ u, prod 1 v (B u) = r • B u) : (∀ u, transl (B u) = 0 → B u = 0) ∧
      ∃ u, transl (B u) ≠ 0
```

```lean
-- VertexFormulas.lean
theorem VertexAlgebra.eq_zero_of_transl_eq_zero {u w : U} {r : ℝ} (hr : r ≠ 0)
    (hw : prod 1 w u = r • u) (hu : transl u = 0) : u = 0
```

```lean
-- ExactSpan.lean
theorem onVV_tens (g : F4) :
    onVV g tens0 = tens0 ∧ ∀ c, onVV g (tens26 c) = tens26 (F4.onV g c)

lemma Acts.compX (hρ : Acts ρ X A w) (g : F4) (x : V ⊗[ℝ] V) :
    ρ g (WeightFourDatum.compX X x) = WeightFourDatum.compX X (onVV g x)

theorem span_maps_equivariant (hρ : Acts ρ X A w) (g : F4) :
    ρ g (prod (-1) w w) = prod (-1) w w ∧ ρ g (transl (transl w)) = transl (transl w) ∧
    ρ g (compX X tens0) = compX X tens0 ∧
    (∀ a, ρ g (prod (-1) w (X a)) = prod (-1) w (X (F4.onV g a))) ∧
    (∀ a, ρ g (transl (transl (X a))) = transl (transl (X (F4.onV g a)))) ∧
    (∀ c, ρ g (compX X (tens26 c)) = compX X (tens26 (F4.onV g c))) ∧
    (∀ x ∈ S324, onVV g x ∈ S324 ∧ ρ g (compX X x) = compX X (onVV g x)) ∧
    ∀ D, ρ g (transl (A D)) = transl (A (F4.onF g D))

theorem transl_B_equivariant (h : XProducts X A B w r m) (hρ : Acts ρ X A w) (g : F4)
    (x : ⋀[ℝ]^2 V) : ρ g (transl (B (pi273 x))) = transl (B (pi273 (F4.on2 g x)))

def contrV (a : V) : V ⊗[ℝ] V →ₗ[ℝ] V :=
  TensorProduct.lift ((LinearMap.lsmul ℝ V : ℝ →ₗ[ℝ] V →ₗ[ℝ] V) ∘ₗ innerₗ V a)

lemma prod_three_comp (h : XProducts X A B w r m) (hw : ∀ a, prod 1 w (X a) = (2 : ℝ) • X a)
    (hA : ∀ (D : f4) (a : V), prod 2 (A D) (X a) = X (act D a))
    (hB : ∀ u a, prod 2 (B u) (X a) = 0) (a c d : V) :
    prod 3 (X a) (prod (-1) (X c) (X d)) = X ((r * inner ℝ a d : ℝ) • c +
      ((r + 4 * m) * inner ℝ a c : ℝ) • d + (2 : ℝ) • starV (starV a c) d +
      act (dd (a : Albert) c) d) + (2 * m * inner ℝ (starV a c) d : ℝ) • w

theorem prod_three_S324 (h : XProducts X A B w r m) (hw : ∀ a, prod 1 w (X a) = (2 : ℝ) • X a)
    (hA : ∀ (D : f4) (a : V), prod 2 (A D) (X a) = X (act D a))
    (hB : ∀ u a, prod 2 (B u) (X a) = 0) (a : V) {x : V ⊗[ℝ] V} (hx : x ∈ S324) :
    prod 3 (X a) (compX X x) = (2 * r + 4 * m - 6⁻¹ : ℝ) • X (contrV a x)

theorem span_exact (h : XProducts X A B w r m) (hX : Function.Injective X)
    (hA : Function.Injective A) (hB : Function.Injective B)
    (hw0 : ∀ u, prod 0 w u = transl u) (hww : prod 1 w w = (2 : ℝ) • w)
    (hwX : ∀ a, prod 1 w (X a) = (2 : ℝ) • X a) (hwA : ∀ D, prod 1 w (A D) = (3 : ℝ) • A D)
    (hwB : ∀ u, prod 1 w (B u) = (3 : ℝ) • B u)
    (hA2 : ∀ (D : f4) (a : V), prod 2 (A D) (X a) = X (act D a))
    (hB2 : ∀ u a, prod 2 (B u) (X a) = 0) (hr : 2 * r + 4 * m ≠ 6⁻¹) :
    transl (transl w) ≠ 0 ∧
    Function.Injective ((transl : U →ₗ[ℝ] U) ∘ₗ (transl : U →ₗ[ℝ] U) ∘ₗ X) ∧
    Function.Injective ((transl : U →ₗ[ℝ] U) ∘ₗ A) ∧
    Function.Injective ((transl : U →ₗ[ℝ] U) ∘ₗ B) ∧ ∀ x ∈ S324, compX X x = 0 → x = 0
```

## Lemma 4.1, second sentence, and Proposition I.1 (ii), (iii) (The mixed and the diagonal products)

the mixed products `A × X` go to `26 ⊕ 273 ⊕ 1053`, and the diagonal products `A × A` to `V_{2ω₁}`, the other **1053**; a **1053** in them, and a **273** other than `L_{-1} B`, would be new. Proposition I.1: `A_D(0) X_c` spans a quotient of `𝔣₄ ⊗ V`, and on the span of the `A_D(1) A_E` the Casimir operator is `0`, `26`, `40` or `18`, `36`. Lean: `mixedAX` is `D ⊗ c ↦ A_D(0) X_c` on `𝔣₄ ⊗ V`, it commutes with `F₄`, and its range is the sum of the images of the three channels. `diagSpan` is the span of the `A_D(1) A_E`. An equivariant map from it to a representation with Casimir scalar `l` is zero unless `l` is one of `0`, `18`, `26`, `36`, `40`; so every equivariant map to the channel **1053** of `𝔣₄ ⊗ V` (`C₂ = 32`) or to the **273** (`C₂ = 24`) is zero. That the span `M` has no such channel either is `no_other_channel` in `CompositeSpan.lean`. The paper speaks of summands, Lean of equivariant maps to the channel.

```lean
-- DiagonalProducts.lean
def mixedAX (A : f4 →ₗ[ℝ] U) (X : V →ₗ[ℝ] U) : T →ₗ[ℝ] U :=
  TensorProduct.lift ((prod 0 ∘ₗ A).compl₂ X)

def diagSpan (A : f4 →ₗ[ℝ] U) : Submodule ℝ U :=
  Submodule.span ℝ (Set.range fun p : f4 × f4 => prod 1 (A p.1) (A p.2))

theorem mixedAX_equivariant (hρ : Acts ρ X A w) (g : F4) (u : T) :
    ρ g (mixedAX A X u) = mixedAX A X (F4.onT g u)

theorem range_mixedAX (A : f4 →ₗ[ℝ] U) (X : V →ₗ[ℝ] U) : LinearMap.range (mixedAX A X) =
    Ch26.map (mixedAX A X) ⊔ Ch273.map (mixedAX A X) ⊔ Ch1053.map (mixedAX A X)

theorem HasCasimir.hom_symF (hσ : HasCasimir σ l) {β : f4 →ₗ[ℝ] f4 →ₗ[ℝ] R}
    (hβ : ∀ X Y, β X Y = β Y X) (h : ∀ g X Y, σ g (β X Y) = β (F4.onF g X) (F4.onF g Y))
    (h0 : l ≠ 0) (h26 : l ≠ 26) (h40 : l ≠ 40) : β = 0

theorem HasCasimir.hom_altF (hσ : HasCasimir σ l) {β : f4 →ₗ[ℝ] f4 →ₗ[ℝ] R}
    (hβ : ∀ X Y, β X Y = -β Y X) (h : ∀ g X Y, σ g (β X Y) = β (F4.onF g X) (F4.onF g Y))
    (h18 : l ≠ 18) (h36 : l ≠ 36) : β = 0

theorem HasCasimir.hom_bilF (hσ : HasCasimir σ l) {β : f4 →ₗ[ℝ] f4 →ₗ[ℝ] R}
    (h : ∀ g X Y, σ g (β X Y) = β (F4.onF g X) (F4.onF g Y)) (h0 : l ≠ 0) (h18 : l ≠ 18)
    (h26 : l ≠ 26) (h36 : l ≠ 36) (h40 : l ≠ 40) : β = 0

lemma Acts.diagSpan (hρ : Acts ρ X A w) (g : F4) {x : U} (hx : x ∈ diagSpan A) :
    ρ g x ∈ WeightFourDatum.diagSpan A

theorem diag_no_other_channel (hρ : Acts ρ X A w) (hσ : HasCasimir σ l) (h0 : l ≠ 0)
    (h18 : l ≠ 18) (h26 : l ≠ 26) (h36 : l ≠ 36) (h40 : l ≠ 40) (φ : diagSpan A →ₗ[ℝ] R)
    (hφ : ∀ g (x : diagSpan A), φ ⟨ρ g x, hρ.diagSpan g x.2⟩ = σ g (φ x)) : φ = 0

theorem diag_no_1053 (hρ : Acts ρ X A w) (φ : diagSpan A →ₗ[ℝ] (repT 1).toSubmodule)
    (hφ : ∀ g (x : diagSpan A),
      φ ⟨ρ g x, hρ.diagSpan g x.2⟩ = (repT 1).toRepresentation g (φ x)) : φ = 0

theorem diag_no_273 (hρ : Acts ρ X A w) (φ : diagSpan A →ₗ[ℝ] (repT (-3)).toSubmodule)
    (hφ : ∀ g (x : diagSpan A),
      φ ⟨ρ g x, hρ.diagSpan g x.2⟩ = (repT (-3)).toRepresentation g (φ x)) : φ = 0
```

## Definition 5.1 (Cyclic Jacobi tensor), Lemma 5.1 (Alternation)

`𝒪(a, b, c) = D_{a,b} ⊗ c + D_{b,c} ⊗ a + D_{c,a} ⊗ b` is alternating, so it factors through `Λ³V`, and it is equivariant.

```lean
-- Cyclic.lean
def Ob (a b c : V) : T :=
  dd (a : Albert) b ⊗ₜ[ℝ] c + dd (b : Albert) c ⊗ₜ[ℝ] a + dd (c : Albert) a ⊗ₜ[ℝ] b

lemma Ob_rotate (a b c : V) : Ob b c a = Ob a b c

lemma Ob_swap (a b c : V) : Ob b a c = -Ob a b c

def ObL : ⋀[ℝ]^3 V →ₗ[ℝ] T := exteriorPower.alternatingMapLinearEquiv ObAlt

def wedge (a b c : V) : ⋀[ℝ]^3 V := exteriorPower.ιMulti ℝ 3 ![a, b, c]

@[simp] lemma ObL_wedge (a b c : V) : ObL (wedge a b c) = Ob a b c
```

```lean
-- Vanishing.lean
theorem F4.onT_Ob (g : F4) (a b c : V) : onT g (Ob a b c) = Ob (onV g a) (onV g b) (onV g c)
```

```lean
-- Branching.lean
theorem ObL_lieL (Z : f4) (x : ⋀[ℝ]^3 V) : ObL (lieL Z x) = lieT Z (ObL x)
```

```lean
-- SchurForm.lean
theorem ObL_onL (g : F4) (x : ⋀[ℝ]^3 V) : ObL (F4.onL g x) = F4.onT g (ObL x)
```

## Lemma 5.2 (The absorbed channel vanishes)

`q 𝒪 = 0`.

```lean
-- Cyclic.lean
theorem q_Ob (a b c : V) : q (Ob a b c) = 0
```

## Theorem 5.3 (Cyclic Jacobi obstruction target)

`𝒪` maps the **273** and the **1053** of `Λ³V` to the summands with the same name by scalars, and kills the **1274**. The scalars are `√(3/2)` and `√(1/2)`, for equivariant isometries between the channels with the same name.

```lean
-- SchurForm.lean
theorem schur_form : ∃ (φ : La273 ≃ₗᵢ[ℝ] Ch273) (ψ : La1053 ≃ₗᵢ[ℝ] Ch1053),
    (∀ x : La273, ObL x = √(3 / 2) • (φ x : T)) ∧
    (∀ x : La1053, ObL x = √(1 / 2) • (ψ x : T)) ∧ (∀ x ∈ La1274, ObL x = 0) ∧
    (∀ (g : F4) (x y : La273), (y : ⋀[ℝ]^3 V) = F4.onL g x → (φ y : T) = F4.onT g (φ x)) ∧
    ∀ (g : F4) (x y : La1053), (y : ⋀[ℝ]^3 V) = F4.onL g x → (ψ y : T) = F4.onT g (ψ x)
```

```lean
-- Domain.lean
theorem map_ObL_channels : La273.map ObL = Ch273 ∧ La1053.map ObL = Ch1053 ∧
    La1274.map ObL = ⊥

theorem norm_ObL_channels (x : ⋀[ℝ]^3 V) : (x ∈ La273 → ‖ObL x‖ ^ 2 = 3 / 2 * ‖x‖ ^ 2) ∧
    (x ∈ La1053 → ‖ObL x‖ ^ 2 = 1 / 2 * ‖x‖ ^ 2) ∧ (x ∈ La1274 → ‖ObL x‖ ^ 2 = 0)
```

## Lemma 5.4 (Channel weights from one scalar)

For `Θ = 𝒪(a, b, c)` and `η = M₁/M₀`: `w₂₇₃/M₀ = (1 - η)/4` and `w₁₀₅₃/M₀ = (3 + η)/4`.

```lean
-- Rayleigh.lean
def w273 (t : T) : ℝ := ‖Pi273 t‖ ^ 2

def w1053 (t : T) : ℝ := ‖Pi1053 t‖ ^ 2

theorem weights_Ob (a b c : V) (h : Ob a b c ≠ 0) :
    w273 (Ob a b c) / ‖Ob a b c‖ ^ 2 =
        (1 - inner ℝ (Ob a b c) (cross (Ob a b c)) / ‖Ob a b c‖ ^ 2) / 4 ∧
      w1053 (Ob a b c) / ‖Ob a b c‖ ^ 2 =
        (3 + inner ℝ (Ob a b c) (cross (Ob a b c)) / ‖Ob a b c‖ ^ 2) / 4
```

## Theorem 5.5 (Abstract obstruction is nonzero)

The witness has `M₀ = 3`, `M₁ = -3/2`, `w₂₇₃ = 9/8`, `w₁₀₅₃ = 15/8`. The image of `𝒪` is `273 ⊕ 1053`, its kernel is the **1274**, and the images of `Π₂₇₃ 𝒪` and `Π₁₀₅₃ 𝒪` are the two channels.

```lean
-- Witness.lean
def wa : V := ⟨rl ![1, -1, 0] ![0, 0, 0], by rw [LinearMap.mem_ker, rl_tr]; norm_num⟩

def wb : V := ⟨rl ![0, 0, 0] ![0, 0, 1], by rw [LinearMap.mem_ker, rl_tr]; norm_num⟩

def wc : V := ⟨rl ![0, 0, 0] ![0, 1, 0], by rw [LinearMap.mem_ker, rl_tr]; norm_num⟩

theorem toMatrix_witness : toMatrix wa = !![1, 0, 0; 0, -1, 0; 0, 0, 0] ∧
    toMatrix wb = !![0, 1, 0; 1, 0, 0; 0, 0, 0] ∧ toMatrix wc = !![0, 0, 1; 0, 0, 0; 1, 0, 0] ∧
      toMatrix wd = !![1, 0, 0; 0, 1, 0; 0, 0, -2]

theorem witness_moments : ‖Ob wa wb wc‖ ^ 2 = 3 ∧
    (inner ℝ (Ob wa wb wc) (cross (Ob wa wb wc)) : ℝ) = -3 / 2

theorem witness_weights : w273 (Ob wa wb wc) = 9 / 8 ∧ w1053 (Ob wa wb wc) = 15 / 8
```

```lean
-- Cyclic.lean
theorem range_ObL : LinearMap.range ObL = LinearMap.ker q

theorem finrank_range_ObL : finrank ℝ (LinearMap.range ObL) = 1326

theorem finrank_ker_ObL : finrank ℝ (LinearMap.ker ObL) = 1274
```

```lean
-- Domain.lean
theorem ker_ObL : LinearMap.ker ObL = La1274

theorem range_projected : LinearMap.range (Pi273 ∘ₗ ObL) = Ch273 ∧
    LinearMap.range (Pi1053 ∘ₗ ObL) = Ch1053
```

```lean
-- SchurForm.lean
theorem witness_eta : (inner ℝ (Ob wa wb wc) (cross (Ob wa wb wc)) : ℝ) / ‖Ob wa wb wc‖ ^ 2 =
    -1 / 2

theorem projected_ne_zero : Pi273 ∘ₗ ObL ≠ 0 ∧ Pi1053 ∘ₗ ObL ≠ 0
```

## Remark 5.2 (Domain form of d₂₇₃)

`Π₂₇₃ 𝒪 = ¼ (1 - Δ) 𝒪 = 𝒪 Ω(Ω + 2)/24`.

```lean
-- Domain.lean
theorem domain_form : Pi273 ∘ₗ ObL = (4 : ℝ)⁻¹ • ((1 - cross) ∘ₗ ObL) ∧
    Pi273 ∘ₗ ObL = (24 : ℝ)⁻¹ • (ObL ∘ₗ (Om * (Om + (2 : ℝ) • 1)))
```

## Lemma 6.1 (First moment vanishes; slaving)

For `Θ = D_{a,b} ⊗ c`: `M₁ = 0` and `w₁₀₅₃ = 9 w₂₆ + 3 w₂₇₃`.

```lean
-- Rayleigh.lean
def w26 (t : T) : ℝ := ‖Pi26 t‖ ^ 2

theorem moment_tmul (X : f4) (c : V) :
    (inner ℝ (X ⊗ₜ[ℝ] c) (cross (X ⊗ₜ[ℝ] c)) : ℝ) = 0

theorem slaving (a b c : V) : w1053 (dd (a : Albert) b ⊗ₜ[ℝ] c) =
    9 * w26 (dd (a : Albert) b ⊗ₜ[ℝ] c) + 3 * w273 (dd (a : Albert) b ⊗ₜ[ℝ] c)
```

## Lemma 6.2 (Rayleigh range, weights, and floor)

`r = 2 ‖D_{a,b} c‖²/(𝒜(a, b) ‖c‖²)` lies in `[0, 1]`, the weights are `(r/12, (6 - 5r)/24, (6 + r)/8)`, `w₂₇₃/M₀ ≥ 1/24`, and the mean of `r` over an orthonormal basis is `3/13`.

```lean
-- Rayleigh.lean
def ray (a b c : V) : ℝ :=
  2 * ‖act (dd (a : Albert) b) c‖ ^ 2 / (curv a b * ‖c‖ ^ 2)

theorem rayleigh (a b c : V) (hab : curv a b ≠ 0) (hc : c ≠ 0) :
    (0 ≤ ray a b c ∧ ray a b c ≤ 1) ∧
      (w26 (dd (a : Albert) b ⊗ₜ[ℝ] c) / ‖dd (a : Albert) b ⊗ₜ[ℝ] c‖ ^ 2 = ray a b c / 12 ∧
        w273 (dd (a : Albert) b ⊗ₜ[ℝ] c) / ‖dd (a : Albert) b ⊗ₜ[ℝ] c‖ ^ 2 =
          (6 - 5 * ray a b c) / 24 ∧
        w1053 (dd (a : Albert) b ⊗ₜ[ℝ] c) / ‖dd (a : Albert) b ⊗ₜ[ℝ] c‖ ^ 2 =
          (6 + ray a b c) / 8) ∧
      1 / 24 ≤ w273 (dd (a : Albert) b ⊗ₜ[ℝ] c) / ‖dd (a : Albert) b ⊗ₜ[ℝ] c‖ ^ 2 ∧
      (w273 (dd (a : Albert) b ⊗ₜ[ℝ] c) / ‖dd (a : Albert) b ⊗ₜ[ℝ] c‖ ^ 2 = 1 / 24 ↔
        ray a b c = 1)

theorem ray_mean {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V) (a b : V)
    (hab : curv a b ≠ 0) : (∑ i, ray a b (e i)) / Fintype.card ι = 3 / 13
```

## Example 6.1 (Three witnesses, by hand)

`r = 1, 0, ¼` for `c = a`, `diag(1, 1, -2)`, `E₁₃ + E₃₁`, with the weights.

```lean
-- Witness.lean
def wd : V := ⟨rl ![1, 1, -2] ![0, 0, 0], by rw [LinearMap.mem_ker, rl_tr]; norm_num⟩

theorem example_ray : ray wa wb wa = 1 ∧ ray wa wb wd = 0 ∧ ray wa wb wc = 1 / 4

theorem example_weights :
    (w26 (dd (wa : Albert) wb ⊗ₜ[ℝ] wa) / ‖dd (wa : Albert) wb ⊗ₜ[ℝ] wa‖ ^ 2 = 1 / 12 ∧
      w273 (dd (wa : Albert) wb ⊗ₜ[ℝ] wa) / ‖dd (wa : Albert) wb ⊗ₜ[ℝ] wa‖ ^ 2 = 1 / 24 ∧
      w1053 (dd (wa : Albert) wb ⊗ₜ[ℝ] wa) / ‖dd (wa : Albert) wb ⊗ₜ[ℝ] wa‖ ^ 2 = 7 / 8) ∧
    (w26 (dd (wa : Albert) wb ⊗ₜ[ℝ] wd) / ‖dd (wa : Albert) wb ⊗ₜ[ℝ] wd‖ ^ 2 = 0 ∧
      w273 (dd (wa : Albert) wb ⊗ₜ[ℝ] wd) / ‖dd (wa : Albert) wb ⊗ₜ[ℝ] wd‖ ^ 2 = 1 / 4 ∧
      w1053 (dd (wa : Albert) wb ⊗ₜ[ℝ] wd) / ‖dd (wa : Albert) wb ⊗ₜ[ℝ] wd‖ ^ 2 = 3 / 4) ∧
    w273 (dd (wa : Albert) wb ⊗ₜ[ℝ] wc) / ‖dd (wa : Albert) wb ⊗ₜ[ℝ] wc‖ ^ 2 = 19 / 96
```

## Remark 6.1

The means of the weights are `26/1352`, `273/1352`, `1053/1352`, and `M₂/M₀ = 3 + 5r` lies in `[3, 8]`.

```lean
-- Rayleigh.lean
theorem weights_mean {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V) (a b : V)
    (hab : curv a b ≠ 0) :
    (∑ i, w26 (dd (a : Albert) b ⊗ₜ[ℝ] e i) / ‖dd (a : Albert) b ⊗ₜ[ℝ] e i‖ ^ 2) /
        Fintype.card ι = 26 / 1352 ∧
      (∑ i, w273 (dd (a : Albert) b ⊗ₜ[ℝ] e i) / ‖dd (a : Albert) b ⊗ₜ[ℝ] e i‖ ^ 2) /
        Fintype.card ι = 273 / 1352 ∧
      (∑ i, w1053 (dd (a : Albert) b ⊗ₜ[ℝ] e i) / ‖dd (a : Albert) b ⊗ₜ[ℝ] e i‖ ^ 2) /
        Fintype.card ι = 1053 / 1352

theorem second_moment (a b c : V) (hab : curv a b ≠ 0) (hc : c ≠ 0) :
    (inner ℝ (dd (a : Albert) b ⊗ₜ[ℝ] c) (cross (cross (dd (a : Albert) b ⊗ₜ[ℝ] c))) : ℝ) /
        ‖dd (a : Albert) b ⊗ₜ[ℝ] c‖ ^ 2 = 3 + 5 * ray a b c ∧
      3 ≤ 3 + 5 * ray a b c ∧ 3 + 5 * ray a b c ≤ 8
```

## Theorem 7.1 (Cyclic reduction)

Under the mode identity `b_(0) c = ½ L_{-1}(b ∘ c) + A_{D_{b,c}}` the datum is antisymmetric in `(a, b)`, its cyclic sum is an `L_{-1}`-descendant, (i) its alternating part has zero image in the quotient, and (ii) the cyclic sum puts no condition on the hook part. The cyclic sum acts as 3 on the alternating part and as 0 on the hook part. The mode identity is a hypothesis, as in the paper. That the cyclic sum is a descendant is proved from it, as the paper says for `B = 0`; for `B ≠ 0` see Proposition 7.4 (i). `Q₄` is replaced by `U/L_{-1}U`.

```lean
-- Hook.lean
def wedge2 (a b : V) : ⋀[ℝ]^2 V := exteriorPower.ιMulti ℝ 2 ![a, b]

def mul3 : (⋀[ℝ]^2 V) ⊗[ℝ] V →ₗ[ℝ] ⋀[ℝ]^3 V :=
  TensorProduct.lift <| lift2
    (fun a b =>
      { toFun := fun c => wedge a b c
        map_add' := fun c c' => wedge_add_right a b c c'
        map_smul' := fun r c => wedge_smul_right r a b c })
    (fun a a' b => LinearMap.ext fun c => wedge_add_left a a' b c)
    (fun r a b => LinearMap.ext fun c => wedge_smul_left r a b c)
    (fun a b => LinearMap.ext fun c => wedge_swap a b c)
    (fun a => LinearMap.ext fun c => wedge_self a c)

def J3 : ⋀[ℝ]^3 V →ₗ[ℝ] (⋀[ℝ]^2 V) ⊗[ℝ] V :=
  liftWedge (fun a b c => wedge2 a b ⊗ₜ[ℝ] c + wedge2 b c ⊗ₜ[ℝ] a + wedge2 c a ⊗ₜ[ℝ] b)
    (fun a a' b c => by
      rw [wedge2_swap (a + a') c, wedge2_add_left, wedge2_add_left, wedge2_swap a c,
        wedge2_swap a' c]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.neg_tmul]
      abel)
    (fun r a b c => by
      rw [wedge2_swap (r • a) c, wedge2_smul_left, wedge2_smul_left, wedge2_swap a c]
      simp only [TensorProduct.tmul_smul, TensorProduct.neg_tmul, TensorProduct.smul_tmul',
        smul_add, smul_neg])
    (fun a b c => by abel)
    (fun a c => by rw [wedge2_self, wedge2_swap a c, TensorProduct.zero_tmul,
      TensorProduct.neg_tmul]; abel)

def alt : Module.End ℝ ((⋀[ℝ]^2 V) ⊗[ℝ] V) := (3⁻¹ : ℝ) • (J3 ∘ₗ mul3)

def hook : Submodule ℝ ((⋀[ℝ]^2 V) ⊗[ℝ] V) := LinearMap.ker mul3
```

```lean
-- TwoFields.lean
def cyc : Module.End ℝ ((⋀[ℝ]^2 V) ⊗[ℝ] V) := J3 ∘ₗ mul3

theorem cyc_eigen : (∀ x ∈ LinearMap.range alt, cyc x = (3 : ℝ) • x) ∧ (∀ x ∈ hook, cyc x = 0) ∧
    IsCompl (LinearMap.range alt) hook
```

```lean
-- Reduction.lean
theorem B_cyc (x : (⋀[ℝ]^2 V) ⊗[ℝ] V) : B (cyc x) = (3 : ℝ) • BLambda x

theorem cyclic_reduction (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U)
    (h : ∀ b c : V, prod 0 (X b) (X c) - A (dd (b : Albert) c) ∈
      LinearMap.range (transl : U →ₗ[ℝ] U)) :
    (∀ a b c : V, prod 0 (A (dd (b : Albert) a)) (X c) = -prod 0 (A (dd (a : Albert) b)) (X c)) ∧
    (∀ a b c : V, prod 0 (A (dd (a : Albert) b)) (X c) =
      prod 0 (X a) (prod 0 (X b) (X c)) - prod 0 (X b) (prod 0 (X a) (X c))) ∧
    (∀ a b c : V, prod 0 (A (dd (a : Albert) b)) (X c) + prod 0 (A (dd (b : Albert) c)) (X a) +
      prod 0 (A (dd (c : Albert) a)) (X b) ∈ LinearMap.range (transl : U →ₗ[ℝ] U)) ∧
    (∀ a b c : V, classMap A X (B (wedge2 a b ⊗ₜ[ℝ] c)) =
      Submodule.Quotient.mk (prod 0 (A (dd (a : Albert) b)) (X c))) ∧
    classMap A X ∘ₗ BLambda = 0 ∧
    ∀ {M : Type*} [AddCommGroup M] [Module ℝ M] (Y : T →ₗ[ℝ] M),
      (∀ x, Y (B (cyc x)) = 0) ↔ Y ∘ₗ BLambda = 0
```

## Remark 7.1 (On the grading of X and A)

With `λ(b, c) = A_{D_{b,c}}` alone the mode identity forces `L_{-1} A_D = 0`, so `(A_D)_(0) = 0` and the datum is zero outright. The paper cites this from Theorem 4.2 of the companion paper; here it is proved over `ℝ`. If the `X_a` are primary of weight 2 and the `A_D` have weight 3, then `X = 0` and `A = 0`. The remark has the same conclusion, with the product `X_a(1) X_b = X_{a*b} + μ T(a, b) ω` as hypothesis instead of primary.

```lean
-- NoCarrier.lean
theorem transl_A_eq_zero (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U) (w : U) (m : ℝ)
    (h0 : ∀ a b : V, prod 0 (X a) (X b) = (2⁻¹ : ℝ) • transl (X (starV a b) +
      (m * inner ℝ a b : ℝ) • w) + A (dd (a : Albert) b)) (D : f4) : transl (A D) = 0

theorem datum_zero (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U) (w : U) (m : ℝ)
    (h0 : ∀ a b : V, prod 0 (X a) (X b) = (2⁻¹ : ℝ) • transl (X (starV a b) +
      (m * inner ℝ a b : ℝ) • w) + A (dd (a : Albert) b)) (D : f4) (u : U) :
    prod 0 (A D) u = 0

theorem no_carrier (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U) (w : U) (m : ℝ)
    (h0 : ∀ a b : V, prod 0 (X a) (X b) = (2⁻¹ : ℝ) • transl (X (starV a b) +
      (m * inner ℝ a b : ℝ) • w) + A (dd (a : Albert) b))
    (hw0 : ∀ a, prod 0 w (X a) = transl (X a)) (hw1 : ∀ a, prod 1 w (X a) = (2 : ℝ) • X a)
    (hw2 : ∀ (n : ℤ) (a : V), 2 ≤ n → prod n w (X a) = 0)
    (hA : ∀ D, prod 1 w (A D) = (3 : ℝ) • A D) : X = 0 ∧ A = 0
```

```lean
-- Trilinear.lean
def trip (f : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] M) : f4 →ₗ[ℝ] M where
  toFun X := ∑ j, ∑ k, f (act X (starV (stdOrthonormalBasis ℝ V j) (stdOrthonormalBasis ℝ V k) : V))
    (stdOrthonormalBasis ℝ V j) (stdOrthonormalBasis ℝ V k)
  map_add' X Y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, LinearMap.add_apply]
  map_smul' r X := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]

def jac : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] f4 := cmp ddV starV - (cmp ddV starV).flip

lemma trip_jac (X : f4) : trip jac X = (7 / 2 : ℝ) •
    ∑ i, ddV (act X (stdOrthonormalBasis ℝ V i)) (stdOrthonormalBasis ℝ V i)

lemma trip_jac_surjective : Function.Surjective (trip jac)
```

## Theorem 7.2 (Hook concordance)

The symbol is `σ(a, b, c) = D_{a,b} ⊗ c`. `σ^Λ = ⅓ 𝒪` has the image `273 ⊕ 1053`, and `σ^hook = σ - ⅓ 𝒪` has the image `26 ⊕ 273 ⊕ 1053`, all of `𝔣₄ ⊗ V`. The Lean names `B`, `BLambda` and `Bhook` are the paper's `σ`, `σ^Λ` and `σ^hook`. From the proof: the energy identity (6) and the energies on the witness.

```lean
-- Hook.lean
def D2 : ⋀[ℝ]^2 V →ₗ[ℝ] f4 :=
  lift2 (fun a b => dd (a : Albert) b)
    (fun _ _ _ => by simp only [Submodule.coe_add, map_add, LinearMap.add_apply])
    (fun _ _ _ => by simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply])
    (fun _ _ => dd_swap _ _) (fun _ => dd_self _)

def B : (⋀[ℝ]^2 V) ⊗[ℝ] V →ₗ[ℝ] T := TensorProduct.map D2 LinearMap.id

def BLambda : (⋀[ℝ]^2 V) ⊗[ℝ] V →ₗ[ℝ] T := B ∘ₗ alt

def Bhook : (⋀[ℝ]^2 V) ⊗[ℝ] V →ₗ[ℝ] T := B ∘ₗ (1 - alt)

theorem BLambda_tmul (a b c : V) : BLambda (wedge2 a b ⊗ₜ[ℝ] c) = (3⁻¹ : ℝ) • Ob a b c

theorem Bhook_tmul (a b c : V) : Bhook (wedge2 a b ⊗ₜ[ℝ] c) =
    dd (a : Albert) b ⊗ₜ[ℝ] c - (3⁻¹ : ℝ) • Ob a b c

theorem range_BLambda : LinearMap.range BLambda = LinearMap.range ObL ∧
    LinearMap.range BLambda = Ch273 ⊔ Ch1053

theorem range_Bhook : LinearMap.range Bhook = ⊤
```

```lean
-- Witness.lean
theorem energy_identity {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P : E →ₗ[ℝ] F) (B : Fin 3 → E) :
    ∑ i, ‖P (B i - (3⁻¹ : ℝ) • ∑ j, B j)‖ ^ 2 =
      ∑ i, ‖P (B i)‖ ^ 2 - 3⁻¹ * ‖P (∑ j, B j)‖ ^ 2

def Bpl : Fin 3 → T :=
  ![dd (wa : Albert) wb ⊗ₜ[ℝ] wc, dd (wb : Albert) wc ⊗ₜ[ℝ] wa, dd (wc : Albert) wa ⊗ₜ[ℝ] wb]

theorem hook_energies : ∑ i, w26 (Bpl i - (3⁻¹ : ℝ) • Ob wa wb wc) = 1 / 16 ∧
    ∑ i, w273 (Bpl i - (3⁻¹ : ℝ) • Ob wa wb wc) = 7 / 32 ∧
    ∑ i, w1053 (Bpl i - (3⁻¹ : ℝ) • Ob wa wb wc) = 55 / 32
```

```lean
-- SchurForm.lean
theorem hook_projected : LinearMap.range (Pi26 ∘ₗ Bhook) = Ch26 ∧
    LinearMap.range (Pi273 ∘ₗ Bhook) = Ch273 ∧ LinearMap.range (Pi1053 ∘ₗ Bhook) = Ch1053 ∧
    Pi26 ∘ₗ Bhook ≠ 0 ∧ Pi273 ∘ₗ Bhook ≠ 0 ∧ Pi1053 ∘ₗ Bhook ≠ 0
```

## Theorem 7.3 (Weight-four vanishing)

An equivariant map `Y` from `𝔣₄ ⊗ V` to an `F₄`-module with `Y ∘ 𝒪 = 0` is zero on `273 ⊕ 1053`, and `Y = Y' ∘ q` for a unique equivariant `Y'`. For the datum in a vertex algebra (`datum_vanishing`) the hypothesis is written out.

```lean
-- Vanishing.lean
theorem weight_four_vanishing {M : Type*} [AddCommGroup M] [Module ℝ M]
    (ρ : Representation ℝ F4 M) (Y : F4.onT.IntertwiningMap ρ)
    (hY : ∀ a b c : V, Y (dd (a : Albert) b ⊗ₜ[ℝ] c) + Y (dd (b : Albert) c ⊗ₜ[ℝ] a) +
      Y (dd (c : Albert) a ⊗ₜ[ℝ] b) = 0) :
    (∀ t ∈ Ch273 ⊔ Ch1053, Y t = 0) ∧
      ∃! Y' : F4.onV.IntertwiningMap ρ, ∀ t, Y t = Y' (q t)
```

```lean
-- VertexAlgebra.lean
class VertexAlgebra (U : Type*) [AddCommGroup U] [Module ℝ U] where
  /-- The product `a_(n) b`. -/
  prod : ℤ → U →ₗ[ℝ] U →ₗ[ℝ] U
  /-- The vacuum. -/
  vac : U
  truncation : ∀ a b : U, ∃ N : ℤ, ∀ n, N ≤ n → prod n a b = 0
  vac_prod : ∀ (n : ℤ) (a : U), prod n vac a = if n = -1 then a else 0
  prod_vac : ∀ a : U, prod (-1) a vac = a
  prod_vac_nonneg : ∀ (n : ℤ) (a : U), 0 ≤ n → prod n a vac = 0
  borcherds : ∀ (m n r : ℤ) (a b c : U),
    ∑ᶠ j : ℕ, Ring.choose m j • prod (m + n - j) (prod (r + j) a b) c =
      ∑ᶠ j : ℕ, ((-1) ^ j * Ring.choose r j) •
        (prod (m + r - j) a (prod (n + j) b c) -
          (r.negOnePow : ℤ) • prod (n + r - j) b (prod (m + j) a c))

def transl : U →ₗ[ℝ] U := (prod (-2)).flip vac
```

```lean
-- TwoFields.lean
abbrev Quot (U : Type*) [AddCommGroup U] [Module ℝ U] [VertexAlgebra U] : Type _ :=
  U ⧸ LinearMap.range (transl : U →ₗ[ℝ] U)

def classMap {E : Type*} [AddCommGroup E] [Module ℝ E] (A : E →ₗ[ℝ] U) (X : V →ₗ[ℝ] U) :
    E ⊗[ℝ] V →ₗ[ℝ] Quot U :=
  TensorProduct.lift ((((prod 0 : U →ₗ[ℝ] U →ₗ[ℝ] U).compl₁₂ A X)).compr₂
    (LinearMap.range (transl : U →ₗ[ℝ] U)).mkQ)

theorem datum_vanishing (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U)
    (h : ∀ a b : V, prod 0 (X a) (X b) - A (dd (a : Albert) b) ∈
      LinearMap.range (transl : U →ₗ[ℝ] U)) :
    (∀ t ∈ Ch273 ⊔ Ch1053, classMap A X t = 0) ∧ ∃! Y' : V →ₗ[ℝ] Quot U, ∀ (D : f4) (c : V),
      (Submodule.Quotient.mk (prod 0 (A D) (X c)) : Quot U) = Y' (act D c)
```

## Proposition 7.4 (The A-part and the B-part)

(i) `Y_A ∘ 𝒪 + Y_B ∘ 𝒪' = 0`; (ii) `𝒪'` is injective and `Y_B ∘ 𝒪'` is zero on the **1274**; (iii) `Y_A` is zero on `R` if and only if `Y_B` is zero on `𝒪'(R)`, for `R = 273, 1053`.

```lean
-- TwoFields.lean
def W273 : Submodule ℝ (⋀[ℝ]^2 V) := LinearMap.ker D2

theorem finrank_W273 : finrank ℝ W273 = 273

def pi273 : ⋀[ℝ]^2 V →ₗ[ℝ] W273 :=
  LinearMap.codRestrict W273 (LinearMap.id - (4 * 3⁻¹ : ℝ) • (LinearMap.adjoint D2 ∘ₗ D2))
    fun x => by
      have h := LinearMap.congr_fun D2_adjoint (D2 x)
      rw [LinearMap.comp_apply] at h
      rw [W273, LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.smul_apply, map_smul,
        LinearMap.comp_apply, h, LinearMap.smul_apply, smul_smul]
      norm_num

theorem pi273_eq (x : ⋀[ℝ]^2 V) : pi273 x = W273.orthogonalProjectionOnto x

theorem pi273_on2 (g : F4) (x : ⋀[ℝ]^2 V) :
    (pi273 (F4.on2 g x) : ⋀[ℝ]^2 V) = F4.on2 g (pi273 x : ⋀[ℝ]^2 V)

def Ob' (a b c : V) : W273 ⊗[ℝ] V :=
  pi273 (wedge2 a b) ⊗ₜ[ℝ] c + pi273 (wedge2 b c) ⊗ₜ[ℝ] a + pi273 (wedge2 c a) ⊗ₜ[ℝ] b

def ObL' : ⋀[ℝ]^3 V →ₗ[ℝ] W273 ⊗[ℝ] V := TensorProduct.map pi273 LinearMap.id ∘ₗ J3

theorem two_fields (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U) (B' : W273 →ₗ[ℝ] U)
    (h : ∀ a b : V, prod 0 (X a) (X b) - A (dd (a : Albert) b) - B' (pi273 (wedge2 a b)) ∈
      LinearMap.range (transl : U →ₗ[ℝ] U)) :
    classMap A X ∘ₗ ObL + classMap B' X ∘ₗ ObL' = 0

theorem ObL'_injective : Function.Injective ObL'

theorem two_fields_1274 (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U) (B' : W273 →ₗ[ℝ] U)
    (h : ∀ a b : V, prod 0 (X a) (X b) - A (dd (a : Albert) b) - B' (pi273 (wedge2 a b)) ∈
      LinearMap.range (transl : U →ₗ[ℝ] U)) (x : ⋀[ℝ]^3 V) (hx : x ∈ La1274) :
    classMap B' X (ObL' x) = 0

theorem two_fields_iff (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U) (B' : W273 →ₗ[ℝ] U)
    (h : ∀ a b : V, prod 0 (X a) (X b) - A (dd (a : Albert) b) - B' (pi273 (wedge2 a b)) ∈
      LinearMap.range (transl : U →ₗ[ℝ] U)) :
    ((∀ t ∈ Ch273, classMap A X t = 0) ↔ ∀ s ∈ La273.map ObL', classMap B' X s = 0) ∧
      ((∀ t ∈ Ch1053, classMap A X t = 0) ↔ ∀ s ∈ La1053.map ObL', classMap B' X s = 0)
```

## Appendix E, the identities for the traceless product

`x * (x * x) = ⅙ ‖x‖² x` with its polarization, and the curvature form `⟨D_{a,b} c, d⟩`. `star0` is the traceless product.

```lean
-- Identities.lean
theorem star0_cube (x : V) : star0 x (star0 x x) = (6⁻¹ * ‖x‖ ^ 2 : ℝ) • (x : Albert)

theorem star0_polar (a b c : V) : star0 a (star0 b c) + star0 b (star0 c a) + star0 c (star0 a b) =
    (6⁻¹ : ℝ) • ((inner ℝ a b : ℝ) • (c : Albert) + (inner ℝ b c : ℝ) • (a : Albert) +
      (inner ℝ c a : ℝ) • (b : Albert))

theorem curvature_form (a b c d : V) : (inner ℝ (ev (dd (a : Albert) b) c) (d : Albert) : ℝ) =
    inner ℝ (star0 a d) (star0 b c) - inner ℝ (star0 b d) (star0 a c) +
      3⁻¹ * (inner ℝ b c * inner ℝ a d - inner ℝ a c * inner ℝ b d)
```

## Proposition H.1 (The norm of the cyclic tensor)

`‖𝒪ξ‖² = -¼ ⟨ξ, Ωξ⟩`. From the proof and the text after it: `κ₀ = ¾`, and the split `8 = 3/4 + 15/4 + 7/2` for the witness. The values `3/2`, `1/2`, `0` are in Theorem 5.3 above.

```lean
-- Domain.lean
theorem norm_ObL_sq (x : ⋀[ℝ]^3 V) : ‖ObL x‖ ^ 2 = -(4⁻¹ * inner ℝ x (Om x))

theorem adjoint_ObL_comp : LinearMap.adjoint ObL ∘ₗ ObL = (-4⁻¹ : ℝ) • Om
```

```lean
-- TwoFields.lean
theorem D2_adjoint : D2 ∘ₗ LinearMap.adjoint D2 = (3 * 4⁻¹ : ℝ) • LinearMap.id
```

```lean
-- Eighth.lean
theorem witness_split : ‖wedge wa wb wc‖ ^ 2 = 8 ∧ ∀ x ∈ La273, ∀ y ∈ La1053, ∀ z ∈ La1274,
    x + y + z = wedge wa wb wc → ‖x‖ ^ 2 = 3 / 4 ∧ ‖y‖ ^ 2 = 15 / 4 ∧ ‖z‖ ^ 2 = 7 / 2
```

## Theorem H.2 (At least one eighth lies in the 273)

For linearly independent `a, b, c`: `𝒪(a, b, c) ≠ 0`, `η ≤ ½`, equivalently `w₂₇₃ ≥ M₀/8`. The bound is sharp, and no nonzero `a ∧ b ∧ c` lies in `1053 ⊕ 1274`.

```lean
-- Eighth.lean
theorem eighth (a b c : V) (h : LinearIndependent ℝ ![a, b, c]) :
    Ob a b c ≠ 0 ∧ inner ℝ (Ob a b c) (cross (Ob a b c)) / ‖Ob a b c‖ ^ 2 ≤ 1 / 2 ∧
      1 / 8 * ‖Ob a b c‖ ^ 2 ≤ w273 (Ob a b c)

theorem eighth_iff (a b c : V) (h : Ob a b c ≠ 0) :
    inner ℝ (Ob a b c) (cross (Ob a b c)) / ‖Ob a b c‖ ^ 2 ≤ 1 / 2 ↔
      1 / 8 * ‖Ob a b c‖ ^ 2 ≤ w273 (Ob a b c)

def sa : V := ⟨diag ![1, 1, -2], by
  rw [LinearMap.mem_ker, tr_three _ 0]; simp; norm_num⟩

def sb : V := ⟨Albert.mk 0 ![1, 1, (2 : ℝ) • 1], by
  rw [LinearMap.mem_ker, tr_three _ 0]; simp⟩

def sc : V := ⟨Albert.mk 0 ![uo, uo, (2 : ℝ) • uo], by
  rw [LinearMap.mem_ker, tr_three _ 0]; simp⟩

theorem eighth_sharp : LinearIndependent ℝ ![sa, sb, sc] ∧
    ‖Ob sa sb sc‖ ^ 2 = 2 * inner ℝ (Ob sa sb sc) (cross (Ob sa sb sc)) ∧
    w273 (Ob sa sb sc) = 1 / 8 * ‖Ob sa sb sc‖ ^ 2

theorem grassmannian (a b c : V) (h : LinearIndependent ℝ ![a, b, c]) :
    wedge a b c ∉ La1053 ⊔ La1274
```

## The proof of Theorem H.2: the good frame, (7) and the estimate

An automorphism makes `a` diagonal and gives `b`, `c` zero diagonal. For such a triple (7) is a formula for `M₀ - 2 M₁` in the octonion entries, and the right side is not negative.

```lean
-- Frame.lean
theorem exists_frame {a b c : Albert} (ha0 : a ≠ 0) (ha : tr a = 0) (hb : tr b = 0) (hc : tr c = 0)
    (hab : (inner ℝ a b : ℝ) = 0) (hac : (inner ℝ a c : ℝ) = 0)
    (hab' : (inner ℝ (a * a) b : ℝ) = 0) (hac' : (inner ℝ (a * a) c : ℝ) = 0) :
    ∃ g : Albert →L[ℝ] Albert, IsAut g ∧ ∃ (α : Fin 3 → ℝ) (x y : Fin 3 → Oct),
      α 0 + α 1 + α 2 = 0 ∧ g a = diag α ∧ g b = Albert.mk 0 x ∧ g c = Albert.mk 0 y
```

```lean
-- Moments.lean
def M0A (a b c : Albert) : ℝ :=
  inner ℝ (dd a b) (dd a b) * inner ℝ c c + inner ℝ (dd b c) (dd b c) * inner ℝ a a +
    inner ℝ (dd c a) (dd c a) * inner ℝ b b +
    2 * (inner ℝ (dd a b) (dd b c) * inner ℝ c a + inner ℝ (dd b c) (dd c a) * inner ℝ a b +
      inner ℝ (dd c a) (dd a b) * inner ℝ b c)

def M1A (a b c : Albert) : ℝ :=
  2 * (inner ℝ (ev (dd b c) c) (ev (dd a b) a) - inner ℝ (ev (dd a b) c) (ev (dd b c) a) +
    (inner ℝ (ev (dd c a) a) (ev (dd b c) b) - inner ℝ (ev (dd b c) a) (ev (dd c a) b)) +
    (inner ℝ (ev (dd a b) b) (ev (dd c a) c) - inner ℝ (ev (dd c a) b) (ev (dd a b) c)))

lemma norm_Ob_eq (a b c : V) : ‖Ob a b c‖ ^ 2 = M0A a b c

lemma moment_Ob_eq (a b c : V) :
    (inner ℝ (Ob a b c) (cross (Ob a b c)) : ℝ) = M1A a b c

def del (i : Fin 3) : ℝ := 2⁻¹ * (α (i + 1) - α (i + 2))

def nsq (i : Fin 3) : ℝ := inner ℝ (b i) (b i)

def sip (i : Fin 3) : ℝ := inner ℝ (b i) (c i)

def zip (i : Fin 3) : ℝ := inner ℝ (b (i + 1) * c (i + 2)) (c (i + 1) * b (i + 2))

theorem formula_seven (hα : α 0 + α 1 + α 2 = 0) :
    M0A (diag α) (Albert.mk 0 b) (Albert.mk 0 c) -
        2 * M1A (diag α) (Albert.mk 0 b) (Albert.mk 0 c) =
      4 / 3 * ∑ i, ((∑ j, del α j ^ 2) + 21 * del α i ^ 2) * (nsq b i * nsq c i - sip b c i ^ 2) +
      8 / 3 * ∑ i, (2 * (∑ j, del α j ^ 2) - 3 * del α i ^ 2) *
        (nsq b (i + 1) * nsq c (i + 2) + nsq b (i + 2) * nsq c (i + 1)) +
      4 / 3 * ∑ i, (7 * (∑ j, del α j ^ 2) - 6 * del α i ^ 2) *
        (sip b c (i + 1) * sip b c (i + 2)) -
      4 * ∑ i, (5 * (∑ j, del α j ^ 2) - 6 * del α i ^ 2) * zip b c i

theorem moments_nonneg (α : Fin 3 → ℝ) (b c : Fin 3 → Oct) (hα : α 0 + α 1 + α 2 = 0) :
    0 ≤ M0A (diag α) (Albert.mk 0 b) (Albert.mk 0 c) -
      2 * M1A (diag α) (Albert.mk 0 b) (Albert.mk 0 c)
```

## Section 8, (O2)

Over `ℝ`, `η ≥ -2` for linearly independent `a, b, c`, equivalently `w₂₇₃ ≤ ¾ M₀`. The bound is attained, and the values of `η` are exactly the interval `[-2, ½]`. Over `ℂ` the intersection is not empty: there are linearly independent `x, y, z` in `ℂ ⊗ V` with `x ∧ y ∧ z` in the **1274**.

```lean
-- LowerBound.lean
theorem eta_lower (a b c : V) (h : LinearIndependent ℝ ![a, b, c]) :
    -2 ≤ inner ℝ (Ob a b c) (cross (Ob a b c)) / ‖Ob a b c‖ ^ 2 ∧
      w273 (Ob a b c) ≤ 3 / 4 * ‖Ob a b c‖ ^ 2 ∧ 1 / 4 * ‖Ob a b c‖ ^ 2 ≤ w1053 (Ob a b c)

def pa (s : ℝ) : V := ⟨diag ![s, 1, -1 - s], by
  rw [LinearMap.mem_ker, tr_three _ 0]; simp; ring⟩

def pb (s : ℝ) : V := ⟨Albert.mk 0 ![1, s • 1, (2 * s) • 1], by
  rw [LinearMap.mem_ker, tr_three _ 0]; simp⟩

def pc (s : ℝ) : V := ⟨Albert.mk 0 ![uo, s • uo, (2 * s) • uo], by
  rw [LinearMap.mem_ker, tr_three _ 0]; simp⟩

theorem eta_lower_sharp : LinearIndependent ℝ ![pa 0, pb 0, pc 0] ∧
    inner ℝ (Ob (pa 0) (pb 0) (pc 0)) (cross (Ob (pa 0) (pb 0) (pc 0))) =
      -2 * ‖Ob (pa 0) (pb 0) (pc 0)‖ ^ 2 ∧
    w273 (Ob (pa 0) (pb 0) (pc 0)) = 3 / 4 * ‖Ob (pa 0) (pb 0) (pc 0)‖ ^ 2

theorem eta_range : {η : ℝ | ∃ a b c : V, LinearIndependent ℝ ![a, b, c] ∧
    η = inner ℝ (Ob a b c) (cross (Ob a b c)) / ‖Ob a b c‖ ^ 2} = Set.Icc (-2) (1 / 2)
```

```lean
-- ComplexTriple.lean
abbrev VC : Type := ℂ ⊗[ℝ] V

def wedgeC (x y z : VC) : ⋀[ℂ]^3 VC := exteriorPower.ιMulti ℂ 3 ![x, y, z]

def cx : ⋀[ℝ]^3 V →ₗ[ℝ] ⋀[ℂ]^3 VC :=
  liftWedge (fun a b c => wedgeC (1 ⊗ₜ a) (1 ⊗ₜ b) (1 ⊗ₜ c))
    (fun a a' b c => by rw [TensorProduct.tmul_add, wedgeC_add_left])
    (fun r a b c => by
      rw [TensorProduct.tmul_smul, ← algebraMap_smul ℂ r ((1 : ℂ) ⊗ₜ[ℝ] a), wedgeC_smul_left,
        algebraMap_smul])
    (fun a b c => wedgeC_rotate _ _ _) (fun a c => wedgeC_self _ _)

def cplx (S : Submodule ℝ (⋀[ℝ]^3 V)) : Submodule ℂ (⋀[ℂ]^3 VC) := Submodule.span ℂ (cx '' S)

theorem channels_complex : finrank ℂ (cplx La273) = 273 ∧ finrank ℂ (cplx La1053) = 1053 ∧
    finrank ℂ (cplx La1274) = 1274 ∧ cplx La273 ⊔ cplx La1053 ⊔ cplx La1274 = ⊤ ∧
    finrank ℂ (⋀[ℂ]^3 VC) = 2600

def nil (i : Fin 3) : VC := (1 : ℂ) ⊗ₜ[ℝ] pr i + Complex.I ⊗ₜ[ℝ] pi i

theorem complex_grassmannian : ∃ x y z : VC, LinearIndependent ℂ ![x, y, z] ∧
    wedgeC x y z ≠ 0 ∧ wedgeC x y z ∈ cplx La1274 ∧ wedgeC x y z ∈ cplx (La1053 ⊔ La1274)
```

## Appendix I and Proposition I.1 (i) (The products of weight four, mode by mode)

The paper lists the products of two generators that have weight four and exchanges the two factors of each, with all terms of skew-symmetry. Lean has one theorem for each exchange: the weight of a product; skew-symmetry with five terms; `X_a(-1) ω = ω(-1) X_a`; `ω(2) A_D = ω(2) B_u = 0`; `u(0) ω = 2 L_{-1} u`; `X_c(0) u = -u(0) X_c + L_{-1}(u(1) X_c) - ½ L_{-1}²(u(2) X_c)`; the three exchange formulas for two vectors of weight three and `u(1) v - v(1) u = L_{-1} N`. The identity for `X_a(-1) X_b - X_b(-1) X_a` is `composite_commutator` in `CompositeSpan.lean`. The vanishing of products of weight one and of negative weight, which the paper gets from the grading of `U`, is a hypothesis of each theorem. Part (i) of the proposition is not one Lean statement; it is these cases.

```lean
-- SpanModes.lean
theorem weight_prod {w : U} (hw0 : ∀ u, prod 0 w u = transl u) {u v : U} {p q : ℝ}
    (hu : prod 1 w u = p • u) (hv : prod 1 w v = q • v) (n : ℤ) :
    prod 1 w (prod n u v) = (p + q - n - 1) • prod n u v

lemma skew_five (n : ℤ) (a b : U) (hN : ∀ k : ℤ, n + 5 ≤ k → prod k a b = 0) :
    prod n b a = -((n.negOnePow : ℤ) • (prod n a b - transl (prod (n + 1) a b) +
      (2⁻¹ : ℝ) • transl (transl (prod (n + 2) a b)) -
      (6⁻¹ : ℝ) • transl (transl (transl (prod (n + 3) a b))) +
      (24⁻¹ : ℝ) • transl (transl (transl (transl (prod (n + 4) a b))))))

theorem comp_w_comm {w : U} (hw0 : ∀ u, prod 0 w u = transl u) {u : U}
    (h1 : prod 1 w u = (2 : ℝ) • u) (h2 : prod 2 w u = 0) {s : ℝ} (h3 : prod 3 w u = s • vac)
    (h4 : ∀ k : ℤ, 4 ≤ k → prod k w u = 0) : prod (-1) u w = prod (-1) w u

theorem prod_zero_w {w : U} (hw0 : ∀ u, prod 0 w u = transl u) {u : U}
    (h1 : prod 1 w u = (3 : ℝ) • u) (h2 : prod 2 w u = 0) (h3 : prod 3 w u = 0) {s : ℝ}
    (h4 : prod 4 w u = s • vac) (h5 : ∀ k : ℤ, 5 ≤ k → prod k w u = 0) :
    prod 0 u w = (2 : ℝ) • transl u

theorem prod_zero_swap {u v : U} (h3 : prod 3 u v = 0) {s : ℝ} (h4 : prod 4 u v = s • vac)
    (h5 : ∀ k : ℤ, 5 ≤ k → prod k u v = 0) : prod 0 v u =
    -prod 0 u v + transl (prod 1 u v) - (2⁻¹ : ℝ) • transl (transl (prod 2 u v))

lemma diag_swap {u v : U} (h4 : prod 4 u v = 0) {s : ℝ} (h5 : prod 5 u v = s • vac)
    (h6 : ∀ k : ℤ, 6 ≤ k → prod k u v = 0) :
    prod 1 v u = prod 1 u v - transl (prod 2 u v) + (2⁻¹ : ℝ) • transl (transl (prod 3 u v)) ∧
      prod 2 v u = -prod 2 u v + transl (prod 3 u v) ∧ prod 3 v u = prod 3 u v

theorem diag_antisymm {u v : U} (h4 : prod 4 u v = 0) {s : ℝ} (h5 : prod 5 u v = s • vac)
    (h6 : ∀ k : ℤ, 6 ≤ k → prod k u v = 0) :
    prod 2 v u - (2⁻¹ : ℝ) • transl (prod 3 v u) =
        -(prod 2 u v - (2⁻¹ : ℝ) • transl (prod 3 u v)) ∧
      prod 1 v u - prod 1 u v = transl (prod 2 v u - (2⁻¹ : ℝ) • transl (prod 3 v u))

theorem w_two_A_B (h : XProducts X A B w r m) (hw0 : ∀ u, prod 0 w u = transl u)
    (hww1 : prod 1 w w = (2 : ℝ) • w) (hww2 : prod 2 w w = 0)
    (hw1 : ∀ a, prod 1 w (X a) = (2 : ℝ) • X a) (hw2 : ∀ a, prod 2 w (X a) = 0)
    (hw4 : ∀ (k : ℤ) (a : V), 4 ≤ k → prod k w (X a) = 0) :
    (∀ D, prod 2 w (A D) = 0) ∧ ∀ u, prod 2 w (B u) = 0
```

## Proposition I.2 (The datum as a double product)

With `F_{a,b} = A_{D_{a,b}} + B_{π(a ∧ b)}`: `F_{a,b}(0) X_c = X_a(0) X_b(0) X_c - X_b(0) X_a(0) X_c`, and the cyclic sum of the `F_{a,b}(0) X_c` is `⅔ L_{-1}` of the cyclic sum of the `F_{a,b}(1) X_c`. Lean: the same two formulas. The second has as hypotheses `F_{a,b}(2) X_c = X_{D_{a,b} c}`, `F_{a,b}(3) X_c = 0`, `F_{a,b}(4) X_c` a multiple of the vacuum and `F_{a,b}(k) X_c = 0` for `k ≥ 5`, which in the paper follow from the relations and the grading of the carrier.

```lean
-- SpanModes.lean
theorem datum_eq (h : XProducts X A B w r m) (a b c : V) :
    prod 0 (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) (X c) =
      prod 0 (X a) (prod 0 (X b) (X c)) - prod 0 (X b) (prod 0 (X a) (X c))

theorem cyclic_descendant (h : XProducts X A B w r m)
    (hF2 : ∀ a b c : V, prod 2 (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) (X c) =
      X (act (dd (a : Albert) b) c))
    (hF3 : ∀ a b c : V, prod 3 (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) (X c) = 0)
    (hF4 : ∀ a b c : V, ∃ s : ℝ,
      prod 4 (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) (X c) = s • vac)
    (hF5 : ∀ (k : ℤ) (a b c : V), 5 ≤ k →
      prod k (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) (X c) = 0) (a b c : V) :
    prod 0 (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) (X c) +
      prod 0 (A (dd (b : Albert) c) + B (pi273 (wedge2 b c))) (X a) +
      prod 0 (A (dd (c : Albert) a) + B (pi273 (wedge2 c a))) (X b) =
    (2 / 3 : ℝ) • transl (prod 1 (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) (X c) +
      prod 1 (A (dd (b : Albert) c) + B (pi273 (wedge2 b c))) (X a) +
      prod 1 (A (dd (c : Albert) a) + B (pi273 (wedge2 c a))) (X b))
```

## Proposition I.3 (The content of the span), every central charge

for every `c ≠ 0` the modules `1`, **26**, **52**, **273** occur in `M`; `X_a(3) ∑ X_b(-1) X_d = (c+6)/12 ∑ T(a,b) X_d` on the **324**, so the **324** occurs for `c ≠ -6`; for `c = -6` the composites from the **324** are all zero or span a **324**, and they are annihilated by `ω(2)`, `ω(3)` and all `X_a(3)`. Lean: `span_occur` uses no condition on `r = c/24` and `m = 1/6`. The formula is `prod_three_S324` in `ExactSpan.lean`, with the factor `2r + 4m - 1/6`; `prod_three_S324_critical` is the case `2r + 4m = 1/6`. `span_324_dichotomy` takes the irreducibility of `S324` as a hypothesis, because it is proved in `AlbertModules`, which imports this library; `composites_324_dichotomy` there has no such hypothesis.

```lean
-- SpanAllCharges.lean
def prodXX (n : ℤ) (X : V →ₗ[ℝ] U) : V ⊗[ℝ] V →ₗ[ℝ] U :=
  TensorProduct.lift ((prod n ∘ₗ X).compl₂ X)

theorem span_occur (hX : Function.Injective X) (hA : Function.Injective A)
    (hB : Function.Injective B) (hw0 : ∀ u, prod 0 w u = transl u)
    (hww : prod 1 w w = (2 : ℝ) • w) (hwX : ∀ a, prod 1 w (X a) = (2 : ℝ) • X a)
    (hwA : ∀ D, prod 1 w (A D) = (3 : ℝ) • A D) (hwB : ∀ u, prod 1 w (B u) = (3 : ℝ) • B u) :
    transl (transl w) ≠ 0 ∧
    Function.Injective ((transl : U →ₗ[ℝ] U) ∘ₗ (transl : U →ₗ[ℝ] U) ∘ₗ X) ∧
    Function.Injective ((transl : U →ₗ[ℝ] U) ∘ₗ A) ∧
    Function.Injective ((transl : U →ₗ[ℝ] U) ∘ₗ B)

lemma w_modes_comp (hw0 : ∀ u, prod 0 w u = transl u) (hw1 : ∀ a, prod 1 w (X a) = (2 : ℝ) • X a)
    (hw2 : ∀ a, prod 2 w (X a) = 0) (hw3 : ∀ a, prod 3 w (X a) = 0)
    (hw4 : ∀ (k : ℤ) (a : V), 4 ≤ k → prod k w (X a) = 0) (c d : V) :
    prod 2 w (prod (-1) (X c) (X d)) = (3 : ℝ) • prod 0 (X c) (X d) ∧
      prod 3 w (prod (-1) (X c) (X d)) = (4 : ℝ) • prod 1 (X c) (X d)

lemma prodXX_S324 (h : XProducts X A B w r m) {x : V ⊗[ℝ] V} (hx : x ∈ S324) :
    prodXX 1 X x = 0 ∧ prodXX 0 X x = 0

theorem comp_S324_primary (h : XProducts X A B w r m) (hw0 : ∀ u, prod 0 w u = transl u)
    (hw1 : ∀ a, prod 1 w (X a) = (2 : ℝ) • X a) (hw2 : ∀ a, prod 2 w (X a) = 0)
    (hw3 : ∀ a, prod 3 w (X a) = 0) (hw4 : ∀ (k : ℤ) (a : V), 4 ≤ k → prod k w (X a) = 0)
    {x : V ⊗[ℝ] V} (hx : x ∈ S324) :
    prod 2 w (compX X x) = 0 ∧ prod 3 w (compX X x) = 0

theorem prod_three_S324_critical (h : XProducts X A B w r m)
    (hw : ∀ a, prod 1 w (X a) = (2 : ℝ) • X a)
    (hA : ∀ (D : f4) (a : V), prod 2 (A D) (X a) = X (act D a))
    (hB : ∀ u a, prod 2 (B u) (X a) = 0) (hr : 2 * r + 4 * m = 6⁻¹) (a : V) {x : V ⊗[ℝ] V}
    (hx : x ∈ S324) : prod 3 (X a) (compX X x) = 0

theorem ker_compX_invariant (hρ : Acts ρ X A w) (g : F4) {x : V ⊗[ℝ] V} (hx : compX X x = 0) :
    compX X (onVV g x) = 0

theorem span_324_dichotomy (hρ : Acts ρ X A w)
    (hirr : ∀ S : Submodule ℝ (V ⊗[ℝ] V), S ≤ S324 → (∀ g, ∀ x ∈ S, onVV g x ∈ S) →
      S = ⊥ ∨ S = S324) :
    (∀ x ∈ S324, compX X x = 0) ∨ ∀ x ∈ S324, compX X x = 0 → x = 0
```
