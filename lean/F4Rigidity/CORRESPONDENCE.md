# Eiconal Algebras in Dimension Twenty-Six, Sections 11 and 12: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`eiconal-algebras`](https://github.com/johnzfitch/eiconal-algebras). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Lemma 11.1, the facts quoted from the classification, for root systems

The paper reads off the list of simple Lie algebras that none has dimension 49 and that only `𝔣₄` has dimension 52. For an irreducible reduced crystallographic root system of rank `r` with `N` roots this says that `r + N` is not 49, and that `r + N = 52` only for `F₄`. The Lean statement has no classification in its proof, and it also excludes 50 and 51. In the case 52 the roots are, in coordinates, the 48 vectors of `F₄`: `X a` is the coordinate vector of the root `a` in a scale in which the long roots have squared length 8 and the short roots have squared length 4.

```lean
-- FourthMoment.lean
theorem fourth_moment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (x : ι → E) (t : ℝ) :
    0 ≤ (∑ a, ∑ b, ⟪x a, x b⟫ ^ 4) - 6 * t * ∑ a, ⟪x a, x a⟫ ^ 2 +
      t ^ 2 * (3 * (Module.finrank ℝ E : ℝ) ^ 2 + 6 * Module.finrank ℝ E)
```

```lean
-- RootCount.lean
structure RootSet (ι E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- the roots -/
  x : ι → E
  /-- the integers `2⟪x i, x j⟫/⟪x j, x j⟫` -/
  n : ι → ι → ℤ
  /-- the reflections -/
  s : ι → ι → ι
  inj : Function.Injective x
  span_eq_top : Submodule.span ℝ (Set.range x) = ⊤
  n_mul : ∀ i j, (n i j : ℝ) * ⟪x j, x j⟫ = 2 * ⟪x i, x j⟫
  x_s : ∀ i j, x (s j i) = x i - (n i j : ℝ) • x j
  norm_eq : ∀ i, ⟪x i, x i⟫ = 1 ∨ ⟪x i, x i⟫ = 2
  exists_long : ∃ i, ⟪x i, x i⟫ = 2
  irred : ∀ A : Set ι, A.Nonempty → (∀ i ∈ A, ∀ j ∉ A, ⟪x i, x j⟫ = 0) → A = Set.univ

theorem RootSet.count {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : RootSet ι E)
    [Fintype ι] [FiniteDimensional ℝ E] (h : 49 ≤ Module.finrank ℝ E + Fintype.card ι)
    (h' : Module.finrank ℝ E + Fintype.card ι ≤ 52) :
    Module.finrank ℝ E = 4 ∧ (R.ofNorm 2).card = 24 ∧ (R.ofNorm 1).card = 24 ∧
      (∀ j, ⟪R.x j, R.x j⟫ = 2 → R.cnt 2 j 1 = 8 ∧ R.cnt 1 j 1 = 6)
```

```lean
-- RootSets.lean
-- assumes [CharZero K]; [P.IsRootSystem]; [P.IsNotG2]
theorem exists_rootSet : ∃ (E : Submodule ℝ (EuclideanSpace ℝ ι)) (R : RootSet ι E),
    finrank ℝ E = finrank K M ∧ ∀ i j, R.n i j = P.pairingIn ℤ i j
```

```lean
-- Coordinates.lean
def IsF4Root (v : Fin 4 → ℤ) : Prop :=
  ((∀ i, 2 ∣ v i) ∧ (∑ i, v i ^ 2 = 4 ∨ ∑ i, v i ^ 2 = 8)) ∨ ∀ i, v i = 1 ∨ v i = -1

def f4Roots : Finset (Fin 4 → ℤ) := (Fintype.piFinset fun _ => Icc (-2) 2).filter IsF4Root

lemma mem_f4Roots {v : Fin 4 → ℤ} : v ∈ f4Roots ↔ IsF4Root v

lemma card_f4Roots : f4Roots.card = 48

theorem RootSet.exists_coordinates {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : RootSet ι E) [Fintype ι] [FiniteDimensional ℝ E]
    (h : Module.finrank ℝ E + Fintype.card ι = 52) :
    ∃ X : ι → Fin 4 → ℤ, Function.Injective X ∧ Set.range X = {v | IsF4Root v} ∧
      ∀ i j, R.n i j * ∑ k, X j k ^ 2 = 2 * ∑ k, X i k * X j k
```

```lean
-- TypeF4.lean
-- assumes [P.IsCrystallographic]
def HasF4Coordinates (X : ι → Fin 4 → ℤ) : Prop :=
  Function.Injective X ∧ Set.range X = {v | IsF4Root v} ∧
    ∀ a b, P.pairingIn ℤ a b * ∑ k, X b k ^ 2 = 2 * ∑ k, X a k * X b k

-- assumes [Finite ι]; [CharZero K]; [P.IsRootSystem]; [P.IsCrystallographic]
theorem root_count [P.IsReduced] [P.IsIrreducible] :
    (finrank K M + Nat.card ι < 49 ∨ 52 ≤ finrank K M + Nat.card ι) ∧
      (finrank K M + Nat.card ι = 52 → ∃ X, HasF4Coordinates P X)

-- assumes [Finite ι]; [CharZero K]; [P.IsRootSystem]; [P.IsCrystallographic];
--   hX : HasF4Coordinates P X
theorem HasF4Coordinates.exists_base :
    ∃ (b : P.Base) (e : Fin 4 ≃ b.support), (∀ i, X (e i) = simpleRoot i) ∧
      ∀ i j, b.cartanMatrix (e i) (e j) = CartanMatrix.F₄ i j
```

## Lemma 11.1, the facts quoted from the classification, for Lie algebras

No simple Lie algebra over an algebraically closed field of characteristic zero has dimension 49 (or 50, 51); a simple one of dimension 52 is `𝔣₄`; `𝔣₄` has one irreducible module of dimension 26. In Lean, `L` is of type `F₄` if it is simple and the root system has a base with Mathlib's Cartan matrix `CartanMatrix.F₄`.

```lean
-- ModuleWeights.lean
-- assumes [IsAlgClosed k]; [CharZero k]; [FiniteDimensional k L]; [H.IsCartanSubalgebra]
theorem finrank_eq_rank_add_card [IsKilling k L] [Nontrivial L] :
    finrank k L = finrank k H + Nat.card H.root
```

```lean
-- Simple.lean
-- assumes [IsAlgClosed k]; [CharZero k]; [FiniteDimensional k L]
theorem finrank_ne_of_isSimple [IsSimple k L] : finrank k L < 49 ∨ 52 ≤ finrank k L

-- assumes [IsAlgClosed k]; [CharZero k]; [FiniteDimensional k L]
def IsTypeF4 : Prop :=
  ∃ _ : IsSimple k L, ∃ (H : LieSubalgebra k L) (_ : H.IsCartanSubalgebra)
    (b : (rootSystem H).Base) (e : Fin 4 ≃ b.support),
    ∀ i j, b.cartanMatrix (e i) (e j) = CartanMatrix.F₄ i j

-- assumes [IsAlgClosed k]; [CharZero k]; [FiniteDimensional k L]
theorem isTypeF4_of_finrank [IsSimple k L] (h : finrank k L = 52) : IsTypeF4 k L

-- assumes [IsAlgClosed k]; [CharZero k]; [FiniteDimensional k L]
theorem IsTypeF4.nonempty_equiv {L' : Type*} [LieRing L'] [LieAlgebra k L'] [FiniteDimensional k L']
    (h : IsTypeF4 k L) (h' : IsTypeF4 k L') : Nonempty (L ≃ₗ⁅k⁆ L')
```

```lean
-- Rigidity.lean
-- assumes [CharZero k]; [IsAlgClosed k]; [FiniteDimensional k L]
theorem IsTypeF4.finrank_eq (hL : IsTypeF4 k L) : finrank k L = 52

-- assumes [CharZero k]; [IsAlgClosed k]; [FiniteDimensional k V]; [FiniteDimensional k L]
theorem IsTypeF4.finrank_module (hL : IsTypeF4 k L) (ρ : L →ₗ⁅k⁆ Module.End k V) (hirr : Irr ρ)
    (h0 : ρ ≠ 0) (hV : finrank k V ≤ 26) : finrank k V = 26

-- assumes [CharZero k]; [IsAlgClosed k]; [FiniteDimensional k V]; [FiniteDimensional k L];
--   [FiniteDimensional k V']
theorem IsTypeF4.exists_equiv (hL : IsTypeF4 k L) (ρ : L →ₗ⁅k⁆ Module.End k V)
    (ρ' : L →ₗ⁅k⁆ Module.End k V') (hirr : Irr ρ) (hirr' : Irr ρ') (h0 : ρ ≠ 0) (h0' : ρ' ≠ 0)
    (hV : finrank k V ≤ 26) (hV' : finrank k V' ≤ 26) :
    ∃ g : V ≃ₗ[k] V', ∀ x v, g (ρ x v) = ρ' x (g v)
```

## Lemma 11.1 (Dimension-52 rigidity), the steps of the proof

A Lie algebra of operators that acts irreducibly and contains no nonzero scalar is semisimple. An irreducible module of a direct sum of two ideals is an outer tensor product, `V = V₁ ⊗ V₂`; the Lean statement gives faithful irreducible representations of the ideals on spaces of dimensions `p` and `q` with `p q = dim V`. If `dim V = 26` and the dimension of the Lie algebra is 52, it is simple.

```lean
-- TensorFactor.lean
def Irr (ρ : L →ₗ⁅k⁆ Module.End k V) : Prop :=
  ∀ U : Submodule k V, (∀ x, ∀ u ∈ U, ρ x u ∈ U) → U = ⊥ ∨ U = ⊤

-- assumes [CharZero k]
theorem isKilling_of_irr [IsAlgClosed k] {V : Type w} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Nontrivial V] (h : LieSubalgebra k (Module.End k V))
    (hirr : ∀ U : Submodule k V, (∀ X ∈ h, ∀ u ∈ U, X u ∈ U) → U = ⊥ ∨ U = ⊤)
    (hs : ∀ a : k, a • (1 : Module.End k V) ∈ h → a = 0) : IsKilling k h

-- assumes [CharZero k]; [FiniteDimensional k L]; [LieAlgebra.IsKilling k L]
theorem finrank_add_one_le {p : ℕ} (hp : p ≠ 0) (ρ : L →ₗ⁅k⁆ Module.End k (Fin p → k))
    (hρ : Function.Injective ρ) : finrank k L + 1 ≤ p * p

-- assumes [IsAlgClosed k]; [FiniteDimensional k V]; [Nontrivial V]
theorem exists_factors (ρ : L →ₗ⁅k⁆ Module.End k V) (hinj : Function.Injective ρ) (hirr : Irr ρ)
    (I J : LieIdeal k L) (hIJ : IsCompl I J) :
    ∃ (p q : ℕ) (σ : I →ₗ⁅k⁆ Module.End k (Fin p → k)) (τ : J →ₗ⁅k⁆ Module.End k (Fin q → k)),
      p * q = finrank k V ∧ Function.Injective σ ∧ Function.Injective τ ∧ Irr σ ∧ Irr τ
```

```lean
-- Simple.lean
-- assumes [IsAlgClosed k]; [CharZero k]; [FiniteDimensional k L]; [LieAlgebra.IsKilling k L];
--   [FiniteDimensional k V]
theorem isSimple_of_prime (ρ : L →ₗ⁅k⁆ Module.End k V) (hinj : Function.Injective ρ)
    (hirr : Irr ρ) (hV : (finrank k V).Prime) : IsSimple k L

-- assumes [IsAlgClosed k]; [CharZero k]; [FiniteDimensional k L]; [LieAlgebra.IsKilling k L];
--   [FiniteDimensional k V]
theorem isSimple_of_finrank (ρ : L →ₗ⁅k⁆ Module.End k V) (hinj : Function.Injective ρ)
    (hirr : Irr ρ) (hV : finrank k V = 26) (hL : finrank k L = 52) : IsSimple k L
```

## Lemma 11.1, the module `V_{ω₄}`

The minimal 26-dimensional module of `𝔣₄`. In Lean it is the space `Std k` of the elements of trace zero of the Albert algebra `H₃(𝕆)`, and `𝔣₄` is the Lie algebra `f4 k` of its derivations. It is irreducible, `f4 k` has dimension 52 and is of type `F₄`. Two nonzero irreducible modules of dimension at most 26 of a Lie algebra of type `F₄` are isomorphic, because their nonzero weights are the 24 short roots. (The two theorems from `ModuleWeights.lean` have the hypotheses `hX` and `hs` of their section: `X` gives `F₄` coordinates of the roots, and `s` lists the four roots with the coordinates `2e_i`.)

```lean
-- StringSets.lean
def StringClosed (S : Finset (Fin 4 → ℤ)) : Prop :=
  ∀ v ∈ S, ∀ a ∈ f4Roots, ∃ n : ℤ, n * ∑ k, a k ^ 2 = 2 * ∑ k, v k * a k ∧
    ∀ i : ℕ, (i : ℤ) ≤ n → (fun k => v k - i * a k) ∈ S

def shortRoots : Finset (Fin 4 → ℤ) := f4Roots.filter fun v => ∑ k, v k ^ 2 = 4

lemma card_shortRoots : shortRoots.card = 24

-- assumes hS : StringClosed S
theorem StringClosed.eq_zero_or_short (hc : S.card ≤ 26) {v : Fin 4 → ℤ} (hv : v ∈ S) :
    v = 0 ∨ v ∈ shortRoots
```

```lean
-- ModuleWeights.lean
-- assumes [IsAlgClosed k]; [CharZero k]; [FiniteDimensional k L]; [LieAlgebra.IsKilling k L];
--   [H.IsCartanSubalgebra]; hX : HasF4Coordinates (LieAlgebra.IsKilling.rootSystem H) X;
--   hs : ∀ (i : Fin 4), X (s i) = fun j ↦ if j = i then 2 else 0; [LieModule k L M];
--   [FiniteDimensional k M]
theorem weights_of_finrank_le [IsSimple k L] (hM : finrank k M ≤ 26)
    (h : ∃ (x : L) (m : M), ⁅x, m⁆ ≠ 0) :
    (∀ χ : Weight k H M, coords s χ = 0 ∨ coords s χ ∈ shortRoots) ∧
      (∀ w ∈ shortRoots, ∃ χ : Weight k H M, coords s χ = w) ∧ 24 ≤ finrank k M

-- assumes [IsAlgClosed k]; [CharZero k]; [FiniteDimensional k L]; [LieAlgebra.IsKilling k L];
--   [H.IsCartanSubalgebra]; hX : HasF4Coordinates (LieAlgebra.IsKilling.rootSystem H) X;
--   hs : ∀ (i : Fin 4), X (s i) = fun j ↦ if j = i then 2 else 0; [LieModule k L M];
--   [FiniteDimensional k M]
theorem nonempty_equiv_of_finrank_le [IsSimple k L] {M' : Type*} [AddCommGroup M'] [Module k M']
    [LieRingModule L M'] [LieModule k L M'] [FiniteDimensional k M']
    [LieModule.IsIrreducible k L M] [LieModule.IsIrreducible k L M']
    (hM : finrank k M ≤ 26) (h : ∃ (x : L) (m : M), ⁅x, m⁆ ≠ 0)
    (hM' : finrank k M' ≤ 26) (h' : ∃ (x : L) (m : M'), ⁅x, m⁆ ≠ 0) :
    Nonempty (M ≃ₗ⁅k, L⁆ M')
```

```lean
-- HighestWeight.lean
-- assumes [LieModule k L M]; [LieModule k L M']
theorem nonempty_equiv_of_highest [LieModule.IsIrreducible k L M] [LieModule.IsIrreducible k L M']
    {n b : Submodule k L} (hnb : n ⊔ b = ⊤) {v : M} {v' : M'}
    (hb : ∀ x ∈ b, ∃ c : k, ⁅x, v⁆ = c • v ∧ ⁅x, v'⁆ = c • v')
    {K : Submodule k M} {K' : Submodule k M'} (hv : v ∉ K) (hv' : v' ∉ K')
    (hn : ∀ x ∈ n, ∀ m : M, ⁅x, m⁆ ∈ K) (hn' : ∀ x ∈ n, ∀ m : M', ⁅x, m⁆ ∈ K') :
    Nonempty (M ≃ₗ⁅k, L⁆ M')
```

```lean
-- F4Module.lean
-- assumes [CharZero k]
theorem albertModel_irreducible (U : Submodule k (k × k × Oct k × Oct k × Oct k))
    (hU : ∀ X ∈ (albertModel k).kerDefect, ∀ u ∈ U, X u ∈ U) : U = ⊥ ∨ U = ⊤

-- assumes [CharZero k]
theorem finrank_albertModel_kerDefect : finrank k (albertModel k).kerDefect = 52
```

```lean
-- Rigidity.lean
abbrev Std : Type _ := k × k × Oct k × Oct k × Oct k

-- assumes [CharZero k]
abbrev f4 : LieSubalgebra k (Module.End k (Std k)) := (albertModel k).kerDefect

-- assumes [CharZero k]; [IsAlgClosed k]
theorem isTypeF4_f4 : IsTypeF4 k (f4 k)
```

## Lemma 11.1 (Dimension-52 rigidity)

Let `k` be algebraically closed of characteristic zero, `V` a 26-dimensional `k`-space, and `𝔥 ⊆ 𝔤𝔩(V)` a Lie subalgebra that acts irreducibly on `V`, contains no nonzero scalar, and has `dim 𝔥 = 52`. Then `𝔥 ≅ 𝔣₄` and `V` is its minimal 26-dimensional module `V_{ω₄}`.

```lean
-- Rigidity.lean
def ActsIrr (h : LieSubalgebra k (Module.End k V)) : Prop :=
  ∀ U : Submodule k V, (∀ X ∈ h, ∀ u ∈ U, X u ∈ U) → U = ⊥ ∨ U = ⊤

-- assumes [CharZero k]; [IsAlgClosed k]; [FiniteDimensional k V]
theorem rigidity (hV : finrank k V = 26) (h : LieSubalgebra k (Module.End k V))
    (hirr : ActsIrr h) (hs : ∀ a : k, a • (1 : Module.End k V) ∈ h → a = 0)
    (hd : finrank k h = 52) :
    IsTypeF4 k h ∧ Nonempty (h ≃ₗ⁅k⁆ f4 k) ∧
      ∃ g : V ≃ₗ[k] Std k, ∀ X : Module.End k V, X ∈ h ↔ g.conj X ∈ f4 k
```

## Theorem 11.2 (The 52-plane constructor)

Let `(V, B)` be a 26-dimensional nondegenerate quadratic space over an algebraically closed field of characteristic zero, and `𝔥 ⊆ 𝔰𝔬(V, B)` with `dim 𝔥 = 52`, `[𝔥, 𝔥] ⊆ 𝔥` and `V` irreducible under `𝔥`. Then `𝔥 ≅ 𝔣₄`, `V ≅ V_{ω₄}`, `dim (Sym² V*)^𝔥 = dim (Sym³ V*)^𝔥 = 1`, and every nonzero `𝔥`-invariant cubic `C₀` constructs an Albert algebra: `x ⋆₀ (x ⋆₀ x) = r₀ B(x,x) x` with `r₀ ≠ 0`, and with `t² r₀ = 1/6` the algebra `(V, B, t ⋆₀)` is a nondegenerate eiconal algebra and `ke ⊕ V` is Albert. The two choices of `t` give isomorphic algebras through `ae + x ↦ ae - x`. (`exists_ratio` is stated for an isomorphism `g` of `V` with `Std k` that carries `𝔥` onto `f4 k`, the hypothesis `hg` of its section. Lemma 11.1 gives such a `g`.)

```lean
-- FiftyTwo.lean
def invForms2 (h : LieSubalgebra k (Module.End k V)) : Submodule k (LinearMap.BilinForm k V) where
  carrier := {Q | (∀ x y, Q x y = Q y x) ∧ ∀ X ∈ h, ∀ x y, Q (X x) y + Q x (X y) = 0}
  add_mem' {Q R} hQ hR := ⟨fun x y => by
      simp only [LinearMap.add_apply]; rw [hQ.1, hR.1],
    fun A hA x y => by
      simp only [LinearMap.add_apply]
      linear_combination hQ.2 A hA x y + hR.2 A hA x y⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ => add_zero 0⟩
  smul_mem' a Q hQ := ⟨fun x y => by
      simp only [LinearMap.smul_apply]; rw [hQ.1],
    fun A hA x y => by
      simp only [LinearMap.smul_apply, smul_eq_mul]
      linear_combination a * hQ.2 A hA x y⟩

def invForms3 (h : LieSubalgebra k (Module.End k V)) :
    Submodule k (V →ₗ[k] V →ₗ[k] V →ₗ[k] k) where
  carrier := {F | (∀ x y z, F x y z = F y x z) ∧ (∀ x y z, F x y z = F x z y) ∧
    ∀ X ∈ h, ∀ x y z, F (X x) y z + F x (X y) z + F x y (X z) = 0}
  add_mem' {Q R} hQ hR := ⟨fun x y z => by
      simp only [LinearMap.add_apply]; rw [hQ.1, hR.1],
    fun x y z => by simp only [LinearMap.add_apply]; rw [hQ.2.1, hR.2.1],
    fun A hA x y z => by
      simp only [LinearMap.add_apply]
      linear_combination hQ.2.2 A hA x y z + hR.2.2 A hA x y z⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => by simp⟩
  smul_mem' a Q hQ := ⟨fun x y z => by simp only [LinearMap.smul_apply]; rw [hQ.1],
    fun x y z => by simp only [LinearMap.smul_apply]; rw [hQ.2.1],
    fun A hA x y z => by
      simp only [LinearMap.smul_apply, smul_eq_mul]
      linear_combination a * hQ.2.2 A hA x y z⟩

-- assumes [CharZero k]; hg : ∀ (X : Module.End k V), X ∈ h ↔ g.conj X ∈ f4 k
lemma exists_ratio (A : MetricAlgebra k V) (h2 : A.B ∈ invForms2 h) (h20 : A.B ≠ 0)
    (h3 : A.cTri ∈ invForms3 h) (h30 : A.cTri ≠ 0) :
    ∃ r₀ : k, r₀ ≠ 0 ∧ ∀ x, A.mul x (A.mul x x) = (r₀ * A.B x x) • x

-- assumes [CharZero k]
def ConstructsAlbert (A : MetricAlgebra k V) : Prop :=
  ∃ (r₀ : k) (hr : ∀ x, A.mul x (A.mul x x) = (r₀ * A.B x x) • x), r₀ ≠ 0 ∧
    (∃ t : k, t ^ 2 * r₀ = 1 / 6) ∧
    (∀ (t : k) (ht : t ^ 2 * r₀ = 1 / 6),
      (fiftyTwo A hr ht).B.Nondegenerate ∧ IsAlbert k (fiftyTwo A hr ht).J) ∧
    ∀ (t : k) (ht : t ^ 2 * r₀ = 1 / 6) (ht' : (-t) ^ 2 * r₀ = 1 / 6),
      ∃ φ : JordanEquiv k (fiftyTwo A hr ht).J (fiftyTwo A hr ht').J,
        ∀ z, φ.toLinearEquiv z = ⟨z.re, -z.im⟩

-- assumes [CharZero k]; [FiniteDimensional k V]
def FiftyTwoConclusion {B : LinearMap.BilinForm k V} (hs : ∀ x y, B x y = B y x)
    (hB : B.Nondegenerate) (h : LieSubalgebra k (Module.End k V)) [IsAlgClosed k] : Prop :=
  (IsTypeF4 k h ∧ Nonempty (h ≃ₗ⁅k⁆ f4 k) ∧
    ∃ g : V ≃ₗ[k] Std k, ∀ X : Module.End k V, X ∈ h ↔ g.conj X ∈ f4 k) ∧
  (finrank k (invForms2 h) = 1 ∧ B ∈ invForms2 h ∧ finrank k (invForms3 h) = 1) ∧
  ∀ (F : V →ₗ[k] V →ₗ[k] V →ₗ[k] k) (hF : F ∈ invForms3 h), F ≠ 0 →
    ConstructsAlbert (MetricAlgebra.ofCubic B hB hs F hF.1 hF.2.1)

-- assumes [CharZero k]; [FiniteDimensional k V]
theorem fiftyTwo_plane [IsAlgClosed k] (hV : finrank k V = 26) {B : LinearMap.BilinForm k V}
    (hs : ∀ x y, B x y = B y x) (hB : B.Nondegenerate) (h : LieSubalgebra k (Module.End k V))
    (hso : h ≤ skewAdjointLieSubalgebra B) (hd : finrank k h = 52) (hirr : ActsIrr h) :
    FiftyTwoConclusion hs hB h
```

## Corollary 11.3 (Projector)

Let `P : Λ²V → Λ²V` satisfy `P² = P` and `rank P = 52`, and put `𝔥 = im P`. If `𝔥` is bracket closed and acts irreducibly on `V`, then Theorem 11.2 applies and `P` constructs an Albert algebra. Bracket closure is the condition (41), `(I - P)[PX, PY] = 0` for all `X`, `Y`. Self-adjointness of `P` is not needed for the reconstruction; it is needed only if one also wants `ker P = 𝔥^⊥` and the orthogonal reading `Λ²V = 52 ⊕ 273`.

```lean
-- Constructions.lean
def ofClosed {B : LinearMap.BilinForm k V} (W : Submodule k (skewAdjointLieSubalgebra B))
    (hW : ∀ X ∈ W, ∀ Y ∈ W, ⁅X, Y⁆ ∈ W) : LieSubalgebra k (Module.End k V) :=
  { W.map (skewAdjointLieSubalgebra B).toSubmodule.subtype with
    lie_mem' := by
      rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
      let X' : skewAdjointLieSubalgebra B := ⟨X.1, X.2⟩
      let Y' : skewAdjointLieSubalgebra B := ⟨Y.1, Y.2⟩
      exact ⟨⁅X', Y'⁆, hW X' hX Y' hY, rfl⟩ }

-- assumes [CharZero k]; [IsAlgClosed k]; [FiniteDimensional k V]; hV : Module.finrank k V = 26;
--   hs : ∀ (x y : V), (B x) y = (B y) x; hB : B.Nondegenerate
theorem projector (P : Module.End k (skewAdjointLieSubalgebra B)) (hP : P * P = P)
    (hr : finrank k (LinearMap.range P) = 52) :
    ((∀ X ∈ LinearMap.range P, ∀ Y ∈ LinearMap.range P, ⁅X, Y⁆ ∈ LinearMap.range P) ↔
      ∀ X Y, (1 - P) ⁅P X, P Y⁆ = 0) ∧
    ∀ hc : ∀ X ∈ LinearMap.range P, ∀ Y ∈ LinearMap.range P, ⁅X, Y⁆ ∈ LinearMap.range P,
      ActsIrr (ofClosed (LinearMap.range P) hc) →
        FiftyTwoConclusion hs hB (ofClosed (LinearMap.range P) hc)
```

```lean
-- SelfAdjoint.lean
-- assumes [CharZero k]; [FiniteDimensional k V]
theorem projector_orthogonal (hV : finrank k V = 26) (hs : ∀ x y, B x y = B y x)
    (hB : B.Nondegenerate) (P : Module.End k (skewAdjointLieSubalgebra B)) (hP : P * P = P)
    (hr : finrank k (LinearMap.range P) = 52) :
    IsCompl (LinearMap.range P) (LinearMap.ker P) ∧ finrank k (LinearMap.ker P) = 273 ∧
      (LinearMap.ker P = (quad B hs).pair.orthogonal (LinearMap.range P) ↔
        ∀ X Y, (quad B hs).pair (P X) Y = (quad B hs).pair X (P Y))
```

## Corollary 11.4 (Embedded 273)

Let `W ⊆ Λ²V` have `dim W = 273` and put `𝔥 = W^⊥`. Then `dim 𝔥 = 325 - 273 = 52` whether or not `W` is nondegenerate. If `𝔥` is bracket closed and acts irreducibly on `V`, then `W` constructs an Albert algebra.

```lean
-- Constructions.lean
def quad (B : LinearMap.BilinForm k V) (hs : ∀ x y, B x y = B y x) : MetricAlgebra k V where
  B := B
  mul := 0
  symm := hs
  comm _ _ := rfl
  assoc_form x y z := by simp

-- assumes [CharZero k]; [IsAlgClosed k]; [FiniteDimensional k V]; hV : Module.finrank k V = 26;
--   hB : B.Nondegenerate
theorem embedded (W : Submodule k (skewAdjointLieSubalgebra B)) (hW : finrank k W = 273) :
    finrank k ((quad B hs).pair.orthogonal W) = 52 ∧
    ∀ hc : ∀ X ∈ (quad B hs).pair.orthogonal W, ∀ Y ∈ (quad B hs).pair.orthogonal W,
        ⁅X, Y⁆ ∈ (quad B hs).pair.orthogonal W,
      ActsIrr (ofClosed (B := B) ((quad B hs).pair.orthogonal W) hc) →
        FiftyTwoConclusion hs hB (ofClosed (B := B) ((quad B hs).pair.orthogonal W) hc)
```

## Corollary 11.5 (Two-level operator)

Let `K : Λ²V → Λ²V` be self-adjoint with `(K - αI)(K - βI) = 0` and `α ≠ β`. If the `α`-eigenspace has dimension 52, is bracket closed and acts irreducibly on `V`, then `P = (K - βI)/(α - β)` is a projector as in Corollary 11.3 and `K` constructs an Albert algebra.

```lean
-- Constructions.lean
-- assumes [CharZero k]; [IsAlgClosed k]; [FiniteDimensional k V]; hV : Module.finrank k V = 26;
--   hs : ∀ (x y : V), (B x) y = (B y) x; hB : B.Nondegenerate
theorem two_level (K : Module.End k (skewAdjointLieSubalgebra B)) {α β : k} (hαβ : α ≠ β)
    (hK : (K - α • (1 : Module.End k (skewAdjointLieSubalgebra B))) *
      (K - β • (1 : Module.End k (skewAdjointLieSubalgebra B))) = 0)
    (hd : finrank k (Module.End.eigenspace K α) = 52)
    (hc : ∀ X ∈ Module.End.eigenspace K α, ∀ Y ∈ Module.End.eigenspace K α,
      ⁅X, Y⁆ ∈ Module.End.eigenspace K α)
    (hirr : ActsIrr (ofClosed (Module.End.eigenspace K α) hc)) :
    (∃ P : Module.End k (skewAdjointLieSubalgebra B),
      P = (α - β)⁻¹ • (K - β • (1 : Module.End k (skewAdjointLieSubalgebra B))) ∧ P * P = P ∧
      LinearMap.range P = Module.End.eigenspace K α ∧ finrank k (LinearMap.range P) = 52) ∧
    FiftyTwoConclusion hs hB (ofClosed (Module.End.eigenspace K α) hc)
```

## Corollary 11.6 (Curvature)

Let `R : Λ²V → Λ²V` be a self-adjoint algebraic curvature operator with `R² = κR`, `κ ≠ 0`, and `rank R = 52`. If `im R` is bracket closed and acts irreducibly on `V`, then `P = κ⁻¹R` constructs an Albert algebra. If `R = R_*` arises from an eiconal product, bracket closure is automatic and `rank R = 52` alone proves Albert.

```lean
-- Constructions.lean
-- assumes [CharZero k]; [IsAlgClosed k]; [FiniteDimensional k V]; hV : Module.finrank k V = 26;
--   hs : ∀ (x y : V), (B x) y = (B y) x; hB : B.Nondegenerate
theorem curvature (R : Module.End k (skewAdjointLieSubalgebra B)) {κ : k} (hκ : κ ≠ 0)
    (hR : R * R = κ • R) (hd : finrank k (LinearMap.range R) = 52)
    (hc : ∀ X ∈ LinearMap.range R, ∀ Y ∈ LinearMap.range R, ⁅X, Y⁆ ∈ LinearMap.range R)
    (hirr : ActsIrr (ofClosed (LinearMap.range R) hc)) :
    ((κ⁻¹ • R) * (κ⁻¹ • R) = κ⁻¹ • R ∧ LinearMap.range (κ⁻¹ • R) = LinearMap.range R) ∧
    FiftyTwoConclusion hs hB (ofClosed (LinearMap.range R) hc)

-- assumes [CharZero k]; [FiniteDimensional k V]
theorem curvature_of_eiconal (E : EiconalAlgebra k V) (hB : E.B.Nondegenerate)
    (hn : finrank k V = 26) :
    (∀ X ∈ LinearMap.range (Rstar hB), ∀ Y ∈ LinearMap.range (Rstar hB),
      ⁅X, Y⁆ ∈ LinearMap.range (Rstar hB)) ∧
    (finrank k (LinearMap.range (Rstar hB)) = 52 → IsAlbert k E.J)
```

## Corollary 11.7 (Defect only)

Let `(V, B)` be a 26-dimensional nondegenerate quadratic space, `C` an arbitrary nonzero cubic form, `⋆` defined by `B(x ⋆ x, y) = dC_x(y)`, and `D_c` the associated defect. If `dim ker D_c = 52` and `ker D_c` acts irreducibly on `V`, then the line `kC`, after normalization, constructs an Albert algebra. (The sentences of the proof on the spectrum of `D_c* D_c` are in the library `EiconalAlgebra`: `defect_projector`, `defect_scaled`.)

```lean
-- Constructions.lean
-- assumes [CharZero k]; [IsAlgClosed k]; [FiniteDimensional k V]; hV : Module.finrank k V = 26
theorem defect_only (A : MetricAlgebra k V) (hB : A.B.Nondegenerate) (hC : ∃ x, A.C x ≠ 0)
    (hd : finrank k A.kerDefect = 52) (hirr : ActsIrr A.kerDefect) :
    FiftyTwoConclusion A.symm hB A.kerDefect ∧
      (∀ F ∈ invForms3 A.kerDefect, ∃ t : k, F = t • A.cTri) ∧ ConstructsAlbert A
```

## Remark 11.1 (When irreducibility is needed), the irreducibility

For an arbitrary cubic tensor the irreducibility hypothesis is needed. The Lean statement is an example, over every field of characteristic zero: a nondegenerate quadratic space of dimension 26 and a nonzero cubic form with `dim ker D_c = 52` that does not construct an Albert algebra. It is `C(x) = x_0 ∑ m_i x_i²` on `k²⁶` with the form `∑ x_i y_i`, where `m_i` is `blockNo i`.

```lean
-- Reducible.lean
def blockNo : Fin 26 → ℕ :=
  ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 5, 5, 6, 7, 8]

lemma blockAlgebra_c (x y z : Fin 26 → k) : (blockAlgebra k).c x y z =
    x 0 * blockForm k y z + y 0 * blockForm k x z + blockForm k x y * z 0

-- assumes [CharZero k]
lemma mem_kerDefect_block (N : Matrix (Fin 26) (Fin 26) k) :
    Matrix.toLin' N ∈ (blockAlgebra k).kerDefect ↔
      (∀ i j, N i j = -N j i) ∧ ∀ i j, blockNo i ≠ blockNo j → N i j = 0

-- assumes [CharZero k]
lemma finrank_kerDefect_block : finrank k (blockAlgebra k).kerDefect = 52

-- assumes [CharZero k]
theorem irreducibility_needed : ∃ A : MetricAlgebra k (Fin 26 → k), A.B.Nondegenerate ∧
    (∃ x, A.C x ≠ 0) ∧ finrank k A.kerDefect = 52 ∧ (∃ x, x ≠ 0 ∧ ∀ X ∈ A.kerDefect, X x = 0) ∧
    (∀ r : k, (∀ x, A.mul x (A.mul x x) = (r * A.B x x) • x) → r = 0) ∧ ¬ ConstructsAlbert A
```

## Remark 11.1 (When irreducibility is needed), the case of `ℝ`

Over `ℝ` with `B` positive definite, irreducibility may be replaced by (42), `dim (Sym² V*)^𝔥 = 1`. The irreducibility obtained this way is over `ℝ`, but with `dim 𝔥 = 52` it persists over `ℂ`, as Theorem 11.2 requires. (The first sentence of the remark is `EiconalAlgebra.central_constructor`.)

```lean
-- Complexify.lean
def complexify (h : LieSubalgebra ℝ (Module.End ℝ V)) :
    LieSubalgebra ℂ (Module.End ℂ (ℂ ⊗[ℝ] V)) where
  carrier := {Z | ∃ X ∈ h, ∃ Y ∈ h, Z = X.baseChange ℂ + Complex.I • Y.baseChange ℂ}
  add_mem' := by
    rintro _ _ ⟨X, hX, Y, hY, rfl⟩ ⟨X', hX', Y', hY', rfl⟩
    refine ⟨X + X', h.add_mem hX hX', Y + Y', h.add_mem hY hY', ?_⟩
    rw [LinearMap.baseChange_add, LinearMap.baseChange_add]
    module
  zero_mem' := ⟨0, h.zero_mem, 0, h.zero_mem, by simp⟩
  smul_mem' := by
    rintro a _ ⟨X, hX, Y, hY, rfl⟩
    refine ⟨a.re • X - a.im • Y, h.sub_mem (h.smul_mem _ hX) (h.smul_mem _ hY),
      a.re • Y + a.im • X, h.add_mem (h.smul_mem _ hY) (h.smul_mem _ hX), ?_⟩
    rw [LinearMap.baseChange_add, LinearMap.baseChange_sub, baseChange_smul', baseChange_smul',
      baseChange_smul', baseChange_smul']
    have h1 : a = a.re + a.im * Complex.I := (Complex.re_add_im a).symm
    nth_rw 1 [h1]
    have h2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (norm := module) (a.im : ℂ) • congrArg (· • Y.baseChange ℂ) h2
  lie_mem' := by
    rintro _ _ ⟨X, hX, Y, hY, rfl⟩ ⟨X', hX', Y', hY', rfl⟩
    refine ⟨⁅X, X'⁆ - ⁅Y, Y'⁆, h.sub_mem (h.lie_mem hX hX') (h.lie_mem hY hY'),
      ⁅X, Y'⁆ + ⁅Y, X'⁆, h.add_mem (h.lie_mem hX hY') (h.lie_mem hY hX'), ?_⟩
    simp only [LieRing.of_associative_ring_bracket, LinearMap.baseChange_add,
      LinearMap.baseChange_sub, LinearMap.baseChange_mul, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm]
    have h2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (norm := module) congrArg
      (· • (Y.baseChange ℂ * Y'.baseChange ℂ - Y'.baseChange ℂ * Y.baseChange ℂ)) h2

theorem complexify_eq_span (h : LieSubalgebra ℝ (Module.End ℝ V)) :
    (complexify h).toSubmodule = Submodule.span ℂ
      ((fun X : Module.End ℝ V => X.baseChange ℂ) '' (h : Set (Module.End ℝ V)))

theorem finrank_complexify [FiniteDimensional ℝ V] (h : LieSubalgebra ℝ (Module.End ℝ V)) :
    finrank ℂ (complexify h) = finrank ℝ h
```

```lean
-- RealForm.lean
-- assumes [IsAlgClosed k]; [CharZero k]; [FiniteDimensional k V]
theorem finrank_ne_of_thirteen (hV : finrank k V = 13) (h : LieSubalgebra k (Module.End k V))
    (hirr : ActsIrr h) : finrank k h ≠ 52

-- assumes [FiniteDimensional ℝ V]
theorem complexify_actsIrr (hV : finrank ℝ V = 26) {B : LinearMap.BilinForm ℝ V}
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) (h : LieSubalgebra ℝ (Module.End ℝ V))
    (hso : h ≤ skewAdjointLieSubalgebra B) (hd : finrank ℝ h = 52) (hirr : ActsIrr h) :
    ActsIrr (complexify h)

-- assumes [FiniteDimensional ℝ V]
theorem real_fiftyTwo (hV : finrank ℝ V = 26) {B : LinearMap.BilinForm ℝ V}
    (hs : ∀ x y, B x y = B y x) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (h : LieSubalgebra ℝ (Module.End ℝ V)) (hso : h ≤ skewAdjointLieSubalgebra B)
    (hd : finrank ℝ h = 52) (h1 : finrank ℝ (invForms2 h) = 1) :
    ActsIrr h ∧ ActsIrr (complexify h) ∧
      FiftyTwoConclusion (baseChange_symm hs) (baseChange_nondegenerate hs hpos)
        (complexify h)
```

## Corollary 11.8 (From an abstract `F₄`)

Let `𝔤` be a simple Lie algebra of type `F₄` over an algebraically closed field of characteristic zero. Build its minimal module `V = L(ω₄)` of dimension 26, solve the invariant linear equations for `B ∈ (Sym² V*)^𝔤` and `C ∈ (Sym³ V*)^𝔤` (both spaces are one-dimensional), normalize by (E), and apply Theorem 3.1. The result is an Albert algebra.

```lean
-- Constructions.lean
-- assumes [CharZero k]; [IsAlgClosed k]; [FiniteDimensional k V]; [FiniteDimensional k L]
theorem abstract_module (hL : IsTypeF4 k L) :
    ∃ ρ : L →ₗ⁅k⁆ Module.End k (Std k), Irr ρ ∧ finrank k (Std k) = 26 ∧
      ∀ σ : L →ₗ⁅k⁆ Module.End k V, Irr σ → finrank k V = 26 →
        ∃ g : V ≃ₗ[k] Std k, ∀ x v, g (σ x v) = ρ x (g v)

-- assumes [CharZero k]; [IsAlgClosed k]; [FiniteDimensional k V]; hV : Module.finrank k V = 26;
--   [FiniteDimensional k L]
theorem abstract_construct (hL : IsTypeF4 k L) (ρ : L →ₗ⁅k⁆ Module.End k V) (hirr : Irr ρ) :
    finrank k (invForms2 ρ.range) = 1 ∧ finrank k (invForms3 ρ.range) = 1 ∧
    ∀ B (h2 : B ∈ invForms2 ρ.range), B ≠ 0 → ∃ hB : B.Nondegenerate,
      ∀ F (h3 : F ∈ invForms3 ρ.range), F ≠ 0 →
        ConstructsAlbert (MetricAlgebra.ofCubic B hB h2.1 F h3.1 h3.2.1)
```

## Theorem 12.1 (Bare cubic on a 26-space)

Let `k` be algebraically closed of characteristic zero, `V` 26-dimensional, and `C ∈ Sym³ V*` nonzero with infinitesimal stabilizer `𝔥_C`. Assume `dim 𝔥_C = 52` and that `𝔥_C` acts irreducibly on `V`. Then `𝔥_C ≅ 𝔣₄`, the space `(Sym² V*)^{𝔥_C}` is a line spanned by a nondegenerate form `B₀`, and `C` determines an Albert algebra up to isomorphism after a choice of cube root `λ³ = 6 r₀`. The isomorphism class does not depend on that choice.

```lean
-- BareCubic.lean
def cubicStab (F : V →ₗ[k] V →ₗ[k] V →ₗ[k] k) : LieSubalgebra k (Module.End k V) where
  carrier := {X | ∀ x y z, F (X x) y z + F x (X y) z + F x y (X z) = 0}
  add_mem' {X Y} hX hY x y z := by
    have h1 := hX x y z
    have h2 := hY x y z
    simp only [LinearMap.add_apply, map_add]
    linear_combination h1 + h2
  zero_mem' x y z := by simp
  smul_mem' a X hX x y z := by
    have h1 := hX x y z
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    linear_combination a * h1
  lie_mem' {X Y} hX hY x y z := by
    have h1 := hX (Y x) y z
    have h2 := hX x (Y y) z
    have h3 := hX x y (Y z)
    have h4 := hY (X x) y z
    have h5 := hY x (X y) z
    have h6 := hY x y (X z)
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
      map_sub]
    linear_combination h1 + h2 + h3 - h4 - h5 - h6

-- assumes [CharZero k]
theorem mem_cubicStab_iff {F : V →ₗ[k] V →ₗ[k] V →ₗ[k] k} (h12 : ∀ x y z, F x y z = F y x z)
    (h23 : ∀ x y z, F x y z = F x z y) (X : Module.End k V) :
    X ∈ cubicStab F ↔ ∀ x, F x x (X x) = 0

-- assumes [CharZero k]
def BareConstructsAlbert (A : MetricAlgebra k V) : Prop :=
  ∃ (r₀ : k) (hr : ∀ x, A.mul x (A.mul x x) = (r₀ * A.B x x) • x) (h0 : r₀ ≠ 0),
    (∃ l : k, l ^ 3 = 6 * r₀) ∧
    (∀ (l : k) (hl : l ^ 3 = 6 * r₀), (bareCubic A hr h0 hl).B.Nondegenerate ∧
      (∀ x, (bareCubic A hr h0 hl).C x = A.C x) ∧ IsAlbert k (bareCubic A hr h0 hl).J) ∧
    ∀ (l l' : k) (hl : l ^ 3 = 6 * r₀) (hl' : l' ^ 3 = 6 * r₀), (l' / l) ^ 3 = 1 ∧
      ∃ φ : JordanEquiv k (bareCubic A hr h0 hl).J (bareCubic A hr h0 hl').J,
        ∀ z, φ.toLinearEquiv z = ⟨z.re, (l' / l) • z.im⟩

-- assumes [CharZero k]; [FiniteDimensional k V]
theorem bare_cubic [IsAlgClosed k] (hV : finrank k V = 26) (F : V →ₗ[k] V →ₗ[k] V →ₗ[k] k)
    (h12 : ∀ x y z, F x y z = F y x z) (h23 : ∀ x y z, F x y z = F x z y) (hF : F ≠ 0)
    (hd : finrank k (cubicStab F) = 52) (hirr : ActsIrr (cubicStab F)) :
    (IsTypeF4 k (cubicStab F) ∧ Nonempty (cubicStab F ≃ₗ⁅k⁆ f4 k) ∧
      ∃ g : V ≃ₗ[k] Std k, ∀ X : Module.End k V, X ∈ cubicStab F ↔ g.conj X ∈ f4 k) ∧
    finrank k (invForms2 (cubicStab F)) = 1 ∧
    ∀ B₀ (h2 : B₀ ∈ invForms2 (cubicStab F)), B₀ ≠ 0 → ∃ hB : B₀.Nondegenerate,
      BareConstructsAlbert (MetricAlgebra.ofCubic B₀ hB h2.1 F h12 h23)

-- assumes [CharZero k]; [FiniteDimensional k V]
theorem bare_cubic_unique [IsAlgClosed k] (hV : finrank k V = 26)
    (F : V →ₗ[k] V →ₗ[k] V →ₗ[k] k) (h12 : ∀ x y z, F x y z = F y x z)
    (h23 : ∀ x y z, F x y z = F x z y) (hF : F ≠ 0) (hd : finrank k (cubicStab F) = 52)
    (hirr : ActsIrr (cubicStab F)) (E E' : EiconalAlgebra k V) (hB : E.B.Nondegenerate)
    (hB' : E'.B.Nondegenerate) (hE : ∀ x y z, E.c x y z = F x y z)
    (hE' : ∀ x y z, E'.c x y z = F x y z) : Nonempty (JordanEquiv k E.J E'.J)
```
