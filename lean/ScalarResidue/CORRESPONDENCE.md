# The Scalar Residue Completion Theorem: A modular proof with Albert, Peirce, Virasoro, and transport realizations: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`scalar-residue-completion`](https://github.com/johnzfitch/scalar-residue-completion). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Definitions 1.1 and 1.2 (Split unital algebra with trace; scalar residue form and visible projected product)

`A` is a unital algebra over `𝕜`, not necessarily associative or commutative, `τ : A → 𝕜` is linear with `τ(1) = 1`, and the visible sector is `V = ker τ`. For `x, y ∈ V`, `B(x, y) = τ(x ∘ y)` and `x ∗ y = x ∘ y - B(x, y) 1`. — In Lean the definitions are for a bilinear product `μ` on a vector space `A` over any field and a marked vector `e` with `τ e = 1`. A unital algebra is `[NonAssocRing A] [Module 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]`, its product is `μ = LinearMap.mul 𝕜 A`, and `e = 1`; the last two lemmas say what the definitions are then.

```lean
-- Completion.lean
def visible (τ : A →ₗ[𝕜] 𝕜) : Submodule 𝕜 A := LinearMap.ker τ

def residue (μ : A →ₗ[𝕜] A →ₗ[𝕜] A) (τ : A →ₗ[𝕜] 𝕜) (x y : A) : 𝕜 := τ (μ x y)

def vprod (μ : A →ₗ[𝕜] A →ₗ[𝕜] A) (τ : A →ₗ[𝕜] 𝕜) (e x y : A) : A := μ x y - residue μ τ x y • e

def ClosedUnder (μ : A →ₗ[𝕜] A →ₗ[𝕜] A) (W : Submodule 𝕜 A) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, μ x y ∈ W

-- assumes [IsScalarTower 𝕜 A A]; [SMulCommClass 𝕜 A A]
lemma residue_mul (x y : A) : residue (LinearMap.mul 𝕜 A) τ x y = τ (x * y)

-- assumes [IsScalarTower 𝕜 A A]; [SMulCommClass 𝕜 A A]
lemma vprod_mul (x y : A) :
    vprod (LinearMap.mul 𝕜 A) τ 1 x y = x * y - τ (x * y) • (1 : A)
```

## Lemma 1.1 (Linear splitting)

`A = V ⊕ 𝕜1`. — `splitting` is the statement for a marked vector `e` with `τ e = 1`.

```lean
-- Completion.lean
theorem linear_splitting (h1 : τ 1 = 1) : IsCompl (visible τ) (𝕜 ∙ (1 : A)) ∧
    ∀ a : A, a - τ a • (1 : A) ∈ visible τ ∧ a = (a - τ a • (1 : A)) + τ a • (1 : A)

theorem splitting (he : τ e = 1) : IsCompl (visible τ) (𝕜 ∙ e) ∧
    ∀ a : A, a - τ a • e ∈ visible τ ∧ a = (a - τ a • e) + τ a • e
```

## Lemma 1.2 (Residue projection)

For all `x, y ∈ V`, `x ∗ y ∈ V`, and `x ∘ y = x ∗ y + B(x, y) 1`. — `residue_projection` is the statement for a marked vector, with the uniqueness of the two parts.

```lean
-- Completion.lean
-- assumes [IsScalarTower 𝕜 A A]; [SMulCommClass 𝕜 A A]
theorem residue_projection_one (h1 : τ 1 = 1) {x y : A} (_ : x ∈ visible τ) (_ : y ∈ visible τ) :
    vprod (LinearMap.mul 𝕜 A) τ 1 x y ∈ visible τ ∧
      x * y = vprod (LinearMap.mul 𝕜 A) τ 1 x y + residue (LinearMap.mul 𝕜 A) τ x y • (1 : A)

theorem residue_projection (he : τ e = 1) (x y : A) :
    vprod μ τ e x y ∈ visible τ ∧ μ x y = vprod μ τ e x y + residue μ τ x y • e ∧
      ∀ v ∈ visible τ, ∀ s : 𝕜, μ x y = v + s • e → v = vprod μ τ e x y ∧ s = residue μ τ x y
```

## Lemma 1.3 (Non-closure criterion)

`V` is closed under `∘` if and only if `B ≡ 0`.

```lean
-- Completion.lean
-- assumes [IsScalarTower 𝕜 A A]; [SMulCommClass 𝕜 A A]
theorem closed_iff_one : (∀ x ∈ visible τ, ∀ y ∈ visible τ, x * y ∈ visible τ) ↔
    ∀ x ∈ visible τ, ∀ y ∈ visible τ, residue (LinearMap.mul 𝕜 A) τ x y = 0

theorem closed_iff : ClosedUnder μ (visible τ) ↔
    ∀ x ∈ visible τ, ∀ y ∈ visible τ, residue μ τ x y = 0
```

## Proposition 1.4 (Minimal scalar completion)

Suppose `B ≢ 0`. Then `V` is not closed under `∘`, but `V ∘ V ⊆ V ⊕ 𝕜1`. Moreover, a line has to be added to `V`, and nothing smaller than `V ⊕ 𝕜1` will do: if `B(x₀, y₀) ≠ 0`, then `x₀ ∘ y₀ ∉ V`, so no subspace `W` with `V ⊆ W ⊊ V ⊕ 𝕜1` contains all products of elements of `V`. So `V ⊕ 𝕜1` is the least subspace of `A` that contains `V` and all products of elements of `V` (`least_completion_one`). — `minimal_completion`, `eq_top_of_contains` and `least_completion` are the statements for a marked vector.

```lean
-- Completion.lean
-- assumes [IsScalarTower 𝕜 A A]; [SMulCommClass 𝕜 A A]
theorem minimal_completion_one (h1 : τ 1 = 1)
    (hB : ∃ x ∈ visible τ, ∃ y ∈ visible τ, residue (LinearMap.mul 𝕜 A) τ x y ≠ 0) :
    (¬ ∀ x ∈ visible τ, ∀ y ∈ visible τ, x * y ∈ visible τ) ∧
      (∀ x ∈ visible τ, ∀ y ∈ visible τ, x * y ∈ visible τ ⊔ 𝕜 ∙ (1 : A)) ∧
      (∀ x₀ ∈ visible τ, ∀ y₀ ∈ visible τ, residue (LinearMap.mul 𝕜 A) τ x₀ y₀ ≠ 0 →
        x₀ * y₀ ∉ visible τ) ∧
      ∀ W : Submodule 𝕜 A, visible τ ≤ W → W < visible τ ⊔ 𝕜 ∙ (1 : A) →
        ¬ ∀ x ∈ visible τ, ∀ y ∈ visible τ, x * y ∈ W

-- assumes [IsScalarTower 𝕜 A A]; [SMulCommClass 𝕜 A A]
theorem least_completion_one (h1 : τ 1 = 1)
    (hB : ∃ x ∈ visible τ, ∃ y ∈ visible τ, residue (LinearMap.mul 𝕜 A) τ x y ≠ 0) :
    IsLeast {W : Submodule 𝕜 A | visible τ ≤ W ∧
      ∀ x ∈ visible τ, ∀ y ∈ visible τ, x * y ∈ W} (visible τ ⊔ 𝕜 ∙ (1 : A))

theorem minimal_completion (he : τ e = 1)
    (hB : ∃ x ∈ visible τ, ∃ y ∈ visible τ, residue μ τ x y ≠ 0) :
    ¬ ClosedUnder μ (visible τ) ∧
      (∀ x ∈ visible τ, ∀ y ∈ visible τ, μ x y ∈ visible τ ⊔ 𝕜 ∙ e) ∧
      ∀ x₀ ∈ visible τ, ∀ y₀ ∈ visible τ, residue μ τ x₀ y₀ ≠ 0 → μ x₀ y₀ ∉ visible τ ∧
        ∀ W : Submodule 𝕜 A, visible τ ≤ W → W < visible τ ⊔ 𝕜 ∙ e → μ x₀ y₀ ∉ W

theorem eq_top_of_contains {x y : A} (he : τ e = 1) (hB : residue μ τ x y ≠ 0)
    {W : Submodule 𝕜 A} (hV : visible τ ≤ W) (hW : μ x y ∈ W) : W = ⊤

theorem least_completion (he : τ e = 1) :
    ((∃ x ∈ visible τ, ∃ y ∈ visible τ, residue μ τ x y ≠ 0) →
      IsLeast {W : Submodule 𝕜 A | visible τ ≤ W ∧ ∀ x ∈ visible τ, ∀ y ∈ visible τ, μ x y ∈ W}
        (visible τ ⊔ 𝕜 ∙ e)) ∧
    ((∀ x ∈ visible τ, ∀ y ∈ visible τ, residue μ τ x y = 0) →
      IsLeast {W : Submodule 𝕜 A | visible τ ≤ W ∧ ∀ x ∈ visible τ, ∀ y ∈ visible τ, μ x y ∈ W}
        (visible τ))
```

## Remark 1.2 (Which line is added)

`V + 𝕜u` contains all products of elements of `V`, for `B ≢ 0`, if and only if `τ(u) ≠ 0`; then `A = V ⊕ 𝕜u`.

```lean
-- Completion.lean
theorem any_line {u : A} (hu : τ u ≠ 0) : IsCompl (visible τ) (𝕜 ∙ u)

theorem line_iff (he : τ e = 1) (hB : ∃ x ∈ visible τ, ∃ y ∈ visible τ, residue μ τ x y ≠ 0)
    (u : A) : (∀ x ∈ visible τ, ∀ y ∈ visible τ, μ x y ∈ visible τ ⊔ 𝕜 ∙ u) ↔ τ u ≠ 0
```

## Remark 1.3 (A marked vector in place of the unit)

Lemmas 1.1 to 1.3 and Proposition 1.4 hold for a bilinear product on a vector space `A`, a linear form `τ` and a vector `e` with `τ(e) = 1` in place of the unit.

```lean
-- Completion.lean
theorem splitting (he : τ e = 1) : IsCompl (visible τ) (𝕜 ∙ e) ∧
    ∀ a : A, a - τ a • e ∈ visible τ ∧ a = (a - τ a • e) + τ a • e

theorem residue_projection (he : τ e = 1) (x y : A) :
    vprod μ τ e x y ∈ visible τ ∧ μ x y = vprod μ τ e x y + residue μ τ x y • e ∧
      ∀ v ∈ visible τ, ∀ s : 𝕜, μ x y = v + s • e → v = vprod μ τ e x y ∧ s = residue μ τ x y

theorem closed_iff : ClosedUnder μ (visible τ) ↔
    ∀ x ∈ visible τ, ∀ y ∈ visible τ, residue μ τ x y = 0

theorem minimal_completion (he : τ e = 1)
    (hB : ∃ x ∈ visible τ, ∃ y ∈ visible τ, residue μ τ x y ≠ 0) :
    ¬ ClosedUnder μ (visible τ) ∧
      (∀ x ∈ visible τ, ∀ y ∈ visible τ, μ x y ∈ visible τ ⊔ 𝕜 ∙ e) ∧
      ∀ x₀ ∈ visible τ, ∀ y₀ ∈ visible τ, residue μ τ x₀ y₀ ≠ 0 → μ x₀ y₀ ∉ visible τ ∧
        ∀ W : Submodule 𝕜 A, visible τ ≤ W → W < visible τ ⊔ 𝕜 ∙ e → μ x₀ y₀ ∉ W

theorem least_completion (he : τ e = 1) :
    ((∃ x ∈ visible τ, ∃ y ∈ visible τ, residue μ τ x y ≠ 0) →
      IsLeast {W : Submodule 𝕜 A | visible τ ≤ W ∧ ∀ x ∈ visible τ, ∀ y ∈ visible τ, μ x y ∈ W}
        (visible τ ⊔ 𝕜 ∙ e)) ∧
    ((∀ x ∈ visible τ, ∀ y ∈ visible τ, residue μ τ x y = 0) →
      IsLeast {W : Submodule 𝕜 A | visible τ ≤ W ∧ ∀ x ∈ visible τ, ∀ y ∈ visible τ, μ x y ∈ W}
        (visible τ))
```

## Definition 2.1 (Albert visible sector)

`J = H₃(𝕆)` is the exceptional Albert algebra of the hermitian `3 × 3` matrices of octonions with the Jordan product `X ∘ Y = (XY + YX)/2`, the unit `1 = I₃` and the trace functional `τ(X) = tr(X)/3`. The traceless Albert sector is `J° = ker τ = {X ∈ J : tr(X) = 0}`. The normalization `τ(1) = 1` holds. — `J`, its product (written `*`), the matrix `J.mat` of an element and `tr` are those of the library `AlbertPairChannels`; `V` there is the space `J°`. `albert_exceptional` is the word "exceptional": `J` does not embed in an associative algebra with the product `(ab + ba)/2`. `albert_jordan` is "a unital non-associative Jordan algebra" in the text after Proposition 4.1.

```lean
-- Albert.lean
theorem albert_model :
    (∀ X : J, X.mat.conjTranspose = X.mat) ∧ Function.Injective J.mat ∧
      (∀ M : Matrix (Fin 3) (Fin 3) Oct, M.conjTranspose = M → ∃ X : J, X.mat = M) ∧
      (∀ X Y : J, (X + Y).mat = X.mat + Y.mat) ∧
      (∀ (r : ℝ) (X : J), (r • X).mat = r • X.mat) ∧
      (∀ X Y : J, (X * Y).mat = (1 / 2 : ℝ) • (X.mat * Y.mat + Y.mat * X.mat)) ∧
      (1 : J).mat = 1 ∧ ∀ X : J, X.mat.trace = ofR (tr X)

theorem albert_jordan : (∀ X Y : J, X * Y = Y * X) ∧
    (∀ X Y : J, (X * Y) * (X * X) = X * (Y * (X * X))) ∧
    (∀ X : J, 1 * X = X) ∧ ∃ X Y Z : J, (X * Y) * Z ≠ X * (Y * Z)

noncomputable def tau : J →ₗ[ℝ] ℝ := (1 / 3 : ℝ) • tr

theorem tau_one : tau 1 = 1

theorem visible_tau : visible tau = V ∧ ∀ X : J, X ∈ visible tau ↔ tr X = 0
```

```lean
-- Exceptional.lean
theorem albert_exceptional {A : Type*} [Ring A] [Algebra ℝ A] (φ : J →ₗ[ℝ] A)
    (hφ : Function.Injective φ) :
    ¬ ∀ X Y, φ (X * Y) = (1 / 2 : ℝ) • (φ X * φ Y + φ Y * φ X)
```

## Lemma 2.1 (Albert dimension split)

`H₃(𝕆) = J° ⊕ ℝ1`, and `dim J° = 26`.

```lean
-- Albert.lean
theorem albert_split : IsCompl (visible tau) (ℝ ∙ (1 : J)) ∧ finrank ℝ J = 27 ∧
    finrank ℝ (visible tau) = 26 ∧ finrank ℝ (ℝ ∙ (1 : J)) = 1
```

## Lemma 2.2 (Albert scalar residue formula)

For `X, Y ∈ J°`, `X ∘ Y = (X ∘ Y)° + (1/3) tr(X ∘ Y) 1`, where `(X ∘ Y)° = X ∘ Y - (1/3) tr(X ∘ Y) 1 ∈ J°`.

```lean
-- Albert.lean
theorem albert_residue {X Y : J} (hX : X ∈ visible tau) (hY : Y ∈ visible tau) :
    X * Y - (1 / 3 * tr (X * Y)) • (1 : J) ∈ visible tau ∧
      X * Y = (X * Y - (1 / 3 * tr (X * Y)) • (1 : J)) + (1 / 3 * tr (X * Y)) • (1 : J)
```

## Lemma 2.3 (Non-closure of the traceless Albert sector)

`J° ∘ J° ⊈ J°`. — `albert_witness` is the matrix `diag(1, -1, 0)` of the proof.

```lean
-- Albert.lean
theorem albert_not_closed : ¬ ∀ X ∈ visible tau, ∀ Y ∈ visible tau, X * Y ∈ visible tau

theorem albert_witness : ∃ X : J, X.mat = !![1, 0, 0; 0, -1, 0; 0, 0, 0] ∧ X ∈ visible tau ∧
    (X * X).mat = !![1, 0, 0; 0, 1, 0; 0, 0, 0] ∧ tr (X * X) = 2 ∧ X * X ∉ visible tau
```

## Proposition 2.4 (Albert closure-residue)

`J° ∘ J° ⊆ J° ⊕ ℝ1`, and a line has to be added to `J°`. — `albert_products_span` says that the products of the elements of `J°` span `J`.

```lean
-- Albert.lean
theorem albert_closure :
    (∀ X ∈ visible tau, ∀ Y ∈ visible tau, X * Y ∈ visible tau ⊔ ℝ ∙ (1 : J)) ∧
      (∀ W : Submodule ℝ J, visible tau ≤ W → W < visible tau ⊔ ℝ ∙ (1 : J) →
        ¬ ∀ X ∈ visible tau, ∀ Y ∈ visible tau, X * Y ∈ W) ∧
      IsLeast {W : Submodule ℝ J | visible tau ≤ W ∧
        ∀ X ∈ visible tau, ∀ Y ∈ visible tau, X * Y ∈ W} (visible tau ⊔ ℝ ∙ (1 : J))

theorem albert_products_span :
    span ℝ {Z : J | ∃ X ∈ visible tau, ∃ Y ∈ visible tau, Z = X * Y} = ⊤
```

## Definition 3.1 (Peirce spaces)

`p ∈ J` is a primitive idempotent if `p ∘ p = p`, `p ≠ 0`, and `p` admits no nontrivial decomposition into mutually orthogonal idempotents. For `λ ∈ ℝ`, `J_λ(p) = {X ∈ J : p ∘ X = λX}`. — `J_λ(p)` is `peirceSpace ℝ p λ` of the library `TripleCoincidence`. `IsPrimitive` of `AlbertPairChannels` is used in the results. `PrintedPrimitive` is the condition without `p ≠ 0`, as it was printed in May 2026; `zero_printed_primitive` says that `0` satisfies it and that the results are false for `0`. `printed_iff_family` says that decompositions into any finite number of idempotents give the same notion.

```lean
-- Peirce.lean
def PrintedPrimitive (p : J) : Prop :=
  p * p = p ∧ ∀ u v : J, u * u = u → v * v = v → u * v = 0 → u + v = p → u = 0 ∨ v = 0

theorem printed_iff_family {p : J} : PrintedPrimitive p ↔ p * p = p ∧
    ∀ (n : ℕ) (u : Fin n → J), (∀ i, u i * u i = u i) → (∀ i j, i ≠ j → u i * u j = 0) →
      ∑ i, u i = p → ∀ i j, i ≠ j → u i = 0 ∨ u j = 0

theorem isPrimitive_iff_printed {p : J} :
    (IsPrimitive p ↔ PrintedPrimitive p ∧ p ≠ 0) ∧ (IsPrimitive p ↔ p * p = p ∧ tr p = 1)

theorem zero_printed_primitive : PrintedPrimitive (0 : J) ∧ peirceSpace ℝ (0 : J) 1 = ⊥ ∧
    peirceSpace ℝ (0 : J) (2⁻¹) = ⊥ ∧ peirceSpace ℝ (0 : J) 0 = ⊤ ∧
    hP 0 ∉ visible tau
```

## Lemma 3.1 (Peirce decomposition of `J`)

For any primitive idempotent `p ∈ J`, `J = J₁(p) ⊕ J_{1/2}(p) ⊕ J₀(p)`, `dim = 1 + 16 + 10 = 27`. Explicitly, `J₁(p) = ℝp`, `J_{1/2}(p) ≅ 𝕆²` as a real vector space, and `J₀(p) ≅ H₂(𝕆)` as a Jordan algebra. — `H2` is the space of the hermitian `2 × 2` matrices of octonions; `H2.coe_mul` is its product.

```lean
-- Peirce.lean
theorem peirce {p : J} (hp : IsPrimitive p) :
    DirectSum.IsInternal (fun i : Fin 3 => peirceSpace ℝ p (![1, 2⁻¹, 0] i)) ∧
      finrank ℝ (peirceSpace ℝ p 1) = 1 ∧ finrank ℝ (peirceSpace ℝ p (2⁻¹)) = 16 ∧
      finrank ℝ (peirceSpace ℝ p 0) = 10 ∧ finrank ℝ J = 1 + 16 + 10 ∧
      peirceSpace ℝ p 1 = ℝ ∙ p

theorem half_equiv {p : J} (hp : IsPrimitive p) :
    Nonempty (peirceSpace ℝ p (2⁻¹) ≃ₗ[ℝ] Oct × Oct)

noncomputable def H2 : Submodule ℝ (Matrix (Fin 2) (Fin 2) Oct) where
  carrier := {x | x.conjTranspose = x}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [Matrix.conjTranspose_add, hx, hy]
  smul_mem' r x hx := by
    refine Matrix.ext fun i j => ?_
    have h := congrFun (congrFun hx i) j
    rw [Matrix.conjTranspose_apply] at h ⊢
    rw [Matrix.smul_apply, Matrix.smul_apply, ← h, RotationSeparation.oct_star_smul]

lemma H2.coe_mul (x y : H2) :
    ((x * y : H2) : Matrix (Fin 2) (Fin 2) Oct) = (1 / 2 : ℝ) • (x.1 * y.1 + y.1 * x.1)

lemma H2.coe_one : ((1 : H2) : Matrix (Fin 2) (Fin 2) Oct) = 1

theorem zero_equiv {p : J} (hp : IsPrimitive p) : ∃ φ : peirceSpace ℝ p 0 ≃ₗ[ℝ] H2,
    (∀ x y : peirceSpace ℝ p 0, ∃ h : (x : J) * y ∈ peirceSpace ℝ p 0,
      φ ⟨x * y, h⟩ = φ x * φ y) ∧
    (∃ h : 1 - p ∈ peirceSpace ℝ p 0, φ ⟨1 - p, h⟩ = 1) ∧
    ∀ x : peirceSpace ℝ p 0, (1 - p) * (x : J) = x

theorem finrank_H2O : finrank ℝ H2 = 10
```

## The proof of Lemma 3.1

For `p = E₁₁` the Peirce spaces are given by matrices. All primitive idempotents in `H₃(𝕆)` are conjugate under the automorphisms of `J`. — `primitive_conj` is this statement, with the group `F4 = Aut J`. The version printed in May 2026 took the structure group and said that it preserves the eigenvalue spectrum of `L_p`; `structure_group_spectrum` says that this is false, with the map `P(diag(2, 1, 1/2))`. `Str` is the structure group and `nrm` the cubic norm in `AlbertPairChannels`.

```lean
-- Peirce.lean
theorem peirce_E11 : (E 0).mat = !![1, 0, 0; 0, 0, 0; 0, 0, 0] ∧
    (∀ x : J, x ∈ peirceSpace ℝ (E 0) 1 ↔
      ∃ a : ℝ, x.mat = !![ofR a, 0, 0; 0, 0, 0; 0, 0, 0]) ∧
    (∀ x : J, x ∈ peirceSpace ℝ (E 0) (2⁻¹) ↔
      ∃ a b : Oct, x.mat = !![0, star a, star b; a, 0, 0; b, 0, 0]) ∧
    ∀ x : J, x ∈ peirceSpace ℝ (E 0) 0 ↔ ∀ i, x.mat i 0 = 0 ∧ x.mat 0 i = 0

theorem structure_group_spectrum : ∃ g : J ≃ₗ[ℝ] J, (∀ x, g x = P (diag ![2, 1, 1 / 2]) x) ∧
    g ∈ Str ∧ (∀ x, nrm (g x) = nrm x) ∧
    g (E 0) = (4 : ℝ) • E 0 ∧ g (E 0) * g (E 0) ≠ g (E 0) ∧
    g (E 0) * E 0 = (4 : ℝ) • E 0

theorem primitive_conj {p q : J} (hp : IsPrimitive p) (hq : IsPrimitive q) :
    ∃ g : F4, g p = q ∧ (∀ X, q * g X = g (p * X)) ∧
      ∀ a : ℝ, peirceSpace ℝ q a = (peirceSpace ℝ p a).map (g.1 : J →ₗ[ℝ] J)
```

## Lemma 3.2 (The global identity is not the local Peirce anchor)

For every primitive idempotent `p ∈ J`, `ℝ1 ≠ J₁(p) = ℝp`. After the lemma: the two lines share no element other than zero. — `one_sub_idem` is the step "`1 - p` is a nonzero idempotent (its trace is 2)" of the proof.

```lean
-- Peirce.lean
theorem lines_ne {p : J} (hp : IsPrimitive p) : peirceSpace ℝ p 1 = ℝ ∙ p ∧
    (ℝ ∙ (1 : J)) ≠ peirceSpace ℝ p 1 ∧ Disjoint (ℝ ∙ (1 : J)) (ℝ ∙ p)

theorem one_sub_idem {p : J} (hp : IsPrimitive p) :
    (1 - p) * (1 - p) = 1 - p ∧ tr (1 - p) = 2 ∧ 1 - p ≠ 0
```

## Lemma 3.3 (Local refinement of the visible sector)

Let `p ∈ J` be primitive, `h_p = p - (1/3) 1` and `J₀°(p) = J₀(p) ∩ J°`. Then `h_p ∈ J°`, `dim J₀°(p) = 9`, and `J° = J_{1/2}(p) ⊕ J₀°(p) ⊕ ℝh_p`, `dim = 16 + 9 + 1 = 26`. — `pairwise_not_direct` is about the step "Directness" of the proof.

```lean
-- Peirce.lean
noncomputable def hP (p : J) : J := p - (1 / 3 : ℝ) • (1 : J)

theorem refinement {p : J} (hp : IsPrimitive p) :
    hP p ∈ visible tau ∧
      iSupIndep ![peirceSpace ℝ p (2⁻¹), peirceSpace ℝ p 0 ⊓ visible tau, ℝ ∙ hP p] ∧
      peirceSpace ℝ p (2⁻¹) ⊔ (peirceSpace ℝ p 0 ⊓ visible tau) ⊔ ℝ ∙ hP p = visible tau ∧
      finrank ℝ (peirceSpace ℝ p (2⁻¹)) = 16 ∧
      finrank ℝ (peirceSpace ℝ p 0 ⊓ visible tau : Submodule ℝ J) = 9 ∧
      finrank ℝ (ℝ ∙ hP p) = 1 ∧ finrank ℝ (visible tau) = 16 + 9 + 1

theorem refinement_unique {p : J} (hp : IsPrimitive p) {X : J} (hX : X ∈ visible tau) :
    ∃! q : J × J × ℝ, q.1 ∈ peirceSpace ℝ p (2⁻¹) ∧
      q.2.1 ∈ peirceSpace ℝ p 0 ⊓ visible tau ∧ X = q.1 + q.2.1 + q.2.2 • hP p

theorem pairwise_not_direct : ∃ A : Fin 3 → Submodule ℝ (ℝ × ℝ),
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ ¬ iSupIndep A
```

## Remark 3.1

`1` and `p` are not in `J°`. What survives inside `J°` is their traceless combination `h_p = p - (1/3) 1`, the unique scalar Peirce direction with zero global trace.

```lean
-- Peirce.lean
theorem span_pair_inf {p : J} (hp : IsPrimitive p) :
    span ℝ {1, p} ⊓ visible tau = ℝ ∙ hP p ∧ (1 : J) ∉ visible tau ∧ p ∉ visible tau
```

## Remark 3.2 (The line `ℝ1` among the complements of `J°`)

Every line `ℝu` with `tr(u) ≠ 0` is a complement of `J°` in `J`, for example `ℝE₁₁`. The line `ℝ1` is the only one that every automorphism of `J` maps to itself.

```lean
-- Albert.lean
theorem albert_line :
    (∀ X ∈ visible tau, ∀ Y ∈ visible tau, X * Y ∈ visible tau ⊔ ℝ ∙ E 0) ∧
      (ℝ ∙ E 0) ≠ ℝ ∙ (1 : J) ∧
      ∀ W : Submodule ℝ J, (IsCompl (visible tau) W ∧ ∀ (g : F4), ∀ x ∈ W, g x ∈ W) ↔
        W = ℝ ∙ (1 : J)
```

## Proposition 4.1 (Virasoro is the scalar-line completion of Witt): the Witt algebra and the cocycle

`Witt = ⨁_{n ∈ ℤ} ℂ L_n` with the strict bracket `[L_m, L_n] = (m - n) L_{m+n}`; the 2-cocycle `ω(L_m, L_n) = (1/12)(m³ - m) δ_{m+n,0}`. — `om` is the bilinear form and `omC` the same as an element of Mathlib's space of 2-cocycles. `witt_derivations` says that this is the Lie algebra of the derivations of `ℂ[T, T⁻¹]`, `L_n = -T^{n+1} d/dT`.

```lean
-- Witt.lean
def Witt : Type := ℤ →₀ ℂ

noncomputable def wittBasis : Basis ℤ ℂ Witt := (Finsupp.basisSingleOne : Basis ℤ ℂ (ℤ →₀ ℂ))

noncomputable def L (n : ℤ) : Witt := wittBasis n

noncomputable def wbr : Witt →ₗ[ℂ] Witt →ₗ[ℂ] Witt :=
  wittBasis.constr ℂ fun m => wittBasis.constr ℂ fun n => ((m : ℂ) - n) • L (m + n)

theorem witt_bracket (m n : ℤ) : ⁅L m, L n⁆ = ((m : ℂ) - n) • L (m + n)

noncomputable def om : Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ :=
  wittBasis.constr ℂ fun m => wittBasis.constr ℂ fun n =>
    if m + n = 0 then ((m : ℂ) ^ 3 - m) / 12 else 0

theorem om_L (m n : ℤ) : om (L m) (L n) = if m + n = 0 then ((m : ℂ) ^ 3 - m) / 12 else 0

theorem om_cocycle (x y z : Witt) : om x ⁅y, z⁆ = om ⁅x, y⁆ z + om y ⁅x, z⁆

abbrev Triv : Type := TrivialLieModule ℂ Witt ℂ

noncomputable def cocycleOf (β : Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ) (h : ∀ x, β x x = 0)
    (h' : ∀ x y z, β x ⁅y, z⁆ = β ⁅x, y⁆ z + β y ⁅x, z⁆) : twoCocycle ℂ Witt Triv :=
  ⟨⟨β.compr₂ (TrivialLieModule.equiv ℂ Witt ℂ).symm.toLinearMap, h⟩,
    (mem_twoCocycle_iff_of_trivial ..).2 h'⟩

noncomputable def omC : twoCocycle ℂ Witt Triv := cocycleOf om om_self om_cocycle
```

```lean
-- WittDerivations.lean
theorem witt_derivations : ∃ φ : Witt ≃ₗ⁅ℂ⁆ Derivation ℂ Lau Lau,
    ∀ n k : ℤ, φ (L n) (T k) = -(k : ℂ) • T (n + k)
```

## Proposition 4.1: the Virasoro algebra as a central extension

`Vir = Witt ⊕ ℂC` with the bracket `[L_m, L_n] = (m - n) L_{m+n} + (c/12)(m³ - m) δ_{m+n,0} C`, `[L_m, C] = 0`, is a central extension of the Witt algebra, with the one-dimensional center `ℂC`. — `iota c` is the inclusion `L_n ↦ L_n`, `C c` the central element, `cc c` its coordinate, `proj c` the projection to `Witt`.

```lean
-- Virasoro.lean
abbrev Vir (c : ℂ) : Type := LieAlgebra.ofTwoCocycle (c • omC)

noncomputable def virProd (c : ℂ) : (Witt × ℂ) ≃ₗ[ℂ] Vir c where
  toFun q := LieAlgebra.ofProd (c • omC) (q.1, (TrivialLieModule.equiv ℂ Witt ℂ).symm q.2)
  invFun x := (((LieAlgebra.ofProd (c • omC)).symm x).1,
    TrivialLieModule.equiv ℂ Witt ℂ ((LieAlgebra.ofProd (c • omC)).symm x).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def iota (c : ℂ) : Witt →ₗ[ℂ] Vir c :=
  (virProd c).toLinearMap ∘ₗ LinearMap.inl ℂ Witt ℂ

noncomputable def C (c : ℂ) : Vir c := virProd c (0, 1)

noncomputable def cc (c : ℂ) : Vir c →ₗ[ℂ] ℂ :=
  LinearMap.snd ℂ Witt ℂ ∘ₗ (virProd c).symm.toLinearMap

noncomputable def projL (c : ℂ) : Vir c →ₗ[ℂ] Witt :=
  LinearMap.fst ℂ Witt ℂ ∘ₗ (virProd c).symm.toLinearMap

noncomputable def proj (c : ℂ) : Vir c →ₗ⁅ℂ⁆ Witt :=
  { projL c with map_lie' := fun {x y} => projL_lie x y }

noncomputable def inclC (c : ℂ) : ℂ →ₗ⁅ℂ⁆ Vir c :=
  { LinearMap.toSpanSingleton ℂ (Vir c) (C c) with
    map_lie' := fun {a b} => by
      change ⁅a, b⁆ • C c = ⁅a • C c, b • C c⁆
      rw [lie_smul, lie_C, smul_zero, LieRing.of_associative_ring_bracket, mul_comm a b, sub_self,
        zero_smul] }

theorem vir_bracket (c : ℂ) (m n : ℤ) :
    ⁅iota c (L m), iota c (L n)⁆ = ((m : ℂ) - n) • iota c (L (m + n)) +
        (c / 12 * ((m : ℂ) ^ 3 - m) * if m + n = 0 then 1 else 0) • C c ∧
      ⁅iota c (L m), C c⁆ = 0

theorem vir_lie (x y : Vir c) :
    ⁅x, y⁆ = iota c ⁅projL c x, projL c y⁆ + (c * om (projL c x) (projL c y)) • C c

theorem vir_extension (c : ℂ) :
    LieAlgebra.IsExtension (inclC c) (proj c) ∧
      Function.Injective (iota c) ∧ (∀ x, proj c (iota c x) = x) ∧
      IsCompl (LinearMap.range (iota c)) (ℂ ∙ C c) ∧
      (∀ x : Vir c, ⁅x, C c⁆ = 0) ∧
      (LieAlgebra.center ℂ (Vir c)).toSubmodule = ℂ ∙ C c ∧ finrank ℂ (ℂ ∙ C c) = 1

theorem vir_center (c : ℂ) : (LieAlgebra.center ℂ (Vir c)).toSubmodule = ℂ ∙ C c
```

## Proposition 4.1, proof: the class of the cocycle

`ω` is the unique nontrivial element of `H²(Witt, ℂ)` up to a coboundary and a scalar factor. — `H2Witt` is the space of 2-cocycles modulo 2-coboundaries, for Mathlib's cochains with values in the trivial module `ℂ`. The class of `ω` is not zero and spans this space, which has dimension `1`. `two_classes`: the class of `2ω` is another one that is not zero.

```lean
-- WittCohomology.lean
theorem cocycle_form (h0 : ∀ x, β x x = 0)
    (h : ∀ x y z, β x ⁅y, z⁆ = β ⁅x, y⁆ z + β y ⁅x, z⁆) :
    ∃! q : ℂ × (Witt →ₗ[ℂ] ℂ), ∀ x y, β x y = q.1 * om x y + q.2 ⁅x, y⁆

noncomputable def coboundaries : Submodule ℂ (twoCocycle ℂ Witt Triv) :=
  (LinearMap.range (d₁₂ ℂ Witt Triv)).submoduleOf (twoCocycle ℂ Witt Triv)

abbrev H2Witt : Type := twoCocycle ℂ Witt Triv ⧸ coboundaries

theorem omC_class_ne_zero : (Submodule.Quotient.mk omC : H2Witt) ≠ 0

theorem finrank_H2 : finrank ℂ H2Witt = 1 ∧
    ∀ a : H2Witt, ∃! c : ℂ, a = c • (Submodule.Quotient.mk omC : H2Witt)

theorem two_classes : (Submodule.Quotient.mk ((2 : ℂ) • omC) : H2Witt) ≠ 0 ∧
    (Submodule.Quotient.mk ((2 : ℂ) • omC) : H2Witt) ≠ Submodule.Quotient.mk omC
```

## Proposition 4.2 (The closure-residue grammar of the Virasoro algebra), and Theorem 6.1 (D)

Take the bracket of `Vir_c` for the product, `C` for the marked vector and the coordinate of `C` for `τ`. Then the visible sector is `Witt` and `Vir_c = Witt ⊕ ℂC`; the scalar residue is `c ω(x, y)`, and the visible projected product is the strict bracket; `Witt` is closed under the bracket of `Vir_c` if and only if `c = 0`; for `c ≠ 0`, `Witt ⊕ ℂC` is the least subspace that contains `Witt` and all brackets of its elements; and `Vir_c` is a `ℤ`-graded Lie algebra with `L_n` in degree `n` and `C` in degree `0`. — `vbr c` is the bracket of `Vir c` as a bilinear map.

```lean
-- Grammar.lean
noncomputable def vbr (c : ℂ) : Vir c →ₗ[ℂ] Vir c →ₗ[ℂ] Vir c :=
  LinearMap.mk₂ ℂ (fun x y => ⁅x, y⁆) add_lie smul_lie lie_add fun r x y => lie_smul r x y

theorem vir_grammar (c : ℂ) :
    cc c (C c) = 1 ∧ visible (cc c) = LinearMap.range (iota c) ∧
      IsCompl (visible (cc c)) (ℂ ∙ C c) ∧
      (∀ x y : Witt, vprod (vbr c) (cc c) (C c) (iota c x) (iota c y) = iota c ⁅x, y⁆ ∧
        residue (vbr c) (cc c) (iota c x) (iota c y) = c * om x y ∧
        ⁅iota c x, iota c y⁆ = iota c ⁅x, y⁆ + (c * om x y) • C c) ∧
      (ClosedUnder (vbr c) (visible (cc c)) ↔ c = 0) ∧
      (c ≠ 0 → IsLeast {W : Submodule ℂ (Vir c) | visible (cc c) ≤ W ∧
        ∀ x ∈ visible (cc c), ∀ y ∈ visible (cc c), ⁅x, y⁆ ∈ W} (visible (cc c) ⊔ ℂ ∙ C c))

noncomputable def deg (c : ℂ) (n : ℤ) : Submodule ℂ (Vir c) :=
  Module.End.eigenspace (vbr c (iota c (L 0))) (-(n : ℂ))

theorem vir_deg (c : ℂ) : (∀ n : ℤ, n ≠ 0 → deg c n = ℂ ∙ iota c (L n)) ∧
    deg c 0 = span ℂ {iota c (L 0), C c}

theorem vir_graded (c : ℂ) :
    DirectSum.IsInternal (deg c) ∧ SetLike.GradedBracket (deg c) (deg c) ∧
      Nonempty (GradedLieAlgebra (deg c)) ∧
      (∀ n, iota c (L n) ∈ deg c n) ∧ C c ∈ deg c 0
```

## Remark 4.1 (The number `c`)

For `c ≠ 0` the algebras `Vir_c` are all isomorphic, by `L_n ↦ L_n` and `C ↦ c⁻¹ C`. The extension splits if and only if `c = 0`.

```lean
-- Virasoro.lean
theorem vir_rescale (hc : c ≠ 0) :
    ∃ φ : Vir c ≃ₗ⁅ℂ⁆ Vir 1, (∀ x, φ (iota c x) = iota 1 x) ∧ φ (C c) = c⁻¹ • C 1

theorem vir_splits_iff (c : ℂ) :
    (∃ s : Witt →ₗ⁅ℂ⁆ Vir c, ∀ x, proj c (s x) = x) ↔ c = 0
```

## Proposition 4.3 (The closure defect of a projective Witt action)

Let `ρ` be a projective action of `Witt` on a complex vector space `M ≠ 0`. Then there are exactly one number `c` and one linear form `f` on `Witt` such that `[ρ(x), ρ(y)] - ρ([x, y]) = (c ω(x, y) + f([x, y])) id_M` for all `x, y`. For these, `ρ + f` on `Witt` and `C ↦ id_M` give a representation of `Vir_c`. — `IsProjectiveAction` is the paper's definition of a projective action. `oscillator` is an example with `c = 1` that is not in the paper.

```lean
-- ProjectiveAction.lean
def IsProjectiveAction (ρ : Witt →ₗ[ℂ] Module.End ℂ M) : Prop :=
  ∀ x y, ∃ a : ℂ, ⁅ρ x, ρ y⁆ - ρ ⁅x, y⁆ = a • (1 : Module.End ℂ M)

-- assumes [Nontrivial M]
theorem projective_defect {ρ : Witt →ₗ[ℂ] Module.End ℂ M} (hρ : IsProjectiveAction ρ) :
    ∃! q : ℂ × (Witt →ₗ[ℂ] ℂ), ∀ x y,
      ⁅ρ x, ρ y⁆ - ρ ⁅x, y⁆ = (q.1 * om x y + q.2 ⁅x, y⁆) • (1 : Module.End ℂ M)

-- assumes [Nontrivial M]
theorem projective_action {ρ : Witt →ₗ[ℂ] Module.End ℂ M} (hρ : IsProjectiveAction ρ) :
    ∃! q : ℂ × (Witt →ₗ[ℂ] ℂ), ∃ π : Vir q.1 →ₗ⁅ℂ⁆ Module.End ℂ M,
      (∀ x, π (iota q.1 x) = ρ x + q.2 x • (1 : Module.End ℂ M)) ∧ π (C q.1) = 1

-- assumes [Nontrivial M]
theorem projective_action_one {ρ : Witt →ₗ[ℂ] Module.End ℂ M} (hρ : IsProjectiveAction ρ) :
    ∃! q : ℂ × (Witt →ₗ[ℂ] ℂ), ∃ π : Vir 1 →ₗ⁅ℂ⁆ Module.End ℂ M,
      (∀ x, π (iota 1 x) = ρ x + q.2 x • (1 : Module.End ℂ M)) ∧
        π (C 1) = q.1 • (1 : Module.End ℂ M)

theorem projective_of_vir {M : Type*} [AddCommGroup M] [Module ℂ M] {c d : ℂ}
    (π : Vir c →ₗ⁅ℂ⁆ Module.End ℂ M) (hC : π (C c) = d • (1 : Module.End ℂ M)) :
    IsProjectiveAction ((π : Vir c →ₗ[ℂ] Module.End ℂ M) ∘ₗ iota c)
```

```lean
-- Oscillator.lean
theorem oscillator : ∃ ρ : Witt →ₗ[ℂ] Module.End ℂ (MvPolynomial ℕ ℂ), IsProjectiveAction ρ ∧
    (∃ (f : Witt →ₗ[ℂ] ℂ) (π : Vir 1 →ₗ⁅ℂ⁆ Module.End ℂ (MvPolynomial ℕ ℂ)),
      (∀ x, π (iota 1 x) = ρ x + f x • (1 : Module.End ℂ (MvPolynomial ℕ ℂ))) ∧ π (C 1) = 1) ∧
    ¬ ∃ (f : Witt →ₗ[ℂ] ℂ) (σ : Witt →ₗ⁅ℂ⁆ Module.End ℂ (MvPolynomial ℕ ℂ)),
      ∀ x, σ x = ρ x + f x • (1 : Module.End ℂ (MvPolynomial ℕ ℂ))
```

## Proposition 5.1 (Projective transport residues form a scalar 2-cocycle)

Let `V_i` be vector spaces over `𝕜` that are not zero, and let `{R_{i←j}}` be a family of invertible linear maps, one for each pair of indices, satisfying `R_{i←j} R_{j←k} = ω_{ijk} R_{i←k}` for scalars `ω_{ijk} ∈ 𝕜^×`. Then `ω` satisfies the 2-cocycle identity `ω_{ijk} ω_{ikl} = ω_{jkl} ω_{ijl}`, and the maps determine the scalars (`transport_residue_unique`). — One space that is not zero is enough. `cocycle_four` is the version for six maps between four spaces. `𝕜` is any field.

```lean
-- Transport.lean
def ProjTransport (R : ∀ i j, V j ≃ₗ[𝕜] V i) (ω : ι → ι → ι → 𝕜ˣ) : Prop :=
  ∀ i j k, ∀ x : V k, R i j (R j k x) = (ω i j k : 𝕜) • R i k x

theorem transport_cocycle {R : ∀ i j, V j ≃ₗ[𝕜] V i} {ω : ι → ι → ι → 𝕜ˣ}
    (h : ProjTransport R ω) {o : ι} [Nontrivial (V o)] (i j k l : ι) :
    ω i j k * ω i k l = ω j k l * ω i j l

theorem cocycle_four {V₁ V₂ V₃ V₄ : Type*} [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
    [AddCommGroup V₄] [Module 𝕜 V₁] [Module 𝕜 V₂] [Module 𝕜 V₃] [Module 𝕜 V₄] [Nontrivial V₄]
    (f₁₂ : V₂ ≃ₗ[𝕜] V₁) (f₂₃ : V₃ ≃ₗ[𝕜] V₂) (f₃₄ : V₄ ≃ₗ[𝕜] V₃) (f₁₃ : V₃ ≃ₗ[𝕜] V₁)
    (f₂₄ : V₄ ≃ₗ[𝕜] V₂) (f₁₄ : V₄ ≃ₗ[𝕜] V₁) {a b c d : 𝕜}
    (ha : ∀ x, f₁₂ (f₂₃ x) = a • f₁₃ x) (hb : ∀ x, f₁₃ (f₃₄ x) = b • f₁₄ x)
    (hc : ∀ x, f₂₃ (f₃₄ x) = c • f₂₄ x) (hd : ∀ x, f₁₂ (f₂₄ x) = d • f₁₄ x) : a * b = c * d

theorem transport_residue_unique {R : ∀ i j, V j ≃ₗ[𝕜] V i} {ω ω' : ι → ι → ι → 𝕜ˣ}
    (h : ProjTransport R ω) (h' : ProjTransport R ω') {o : ι} [Nontrivial (V o)] : ω = ω'
```

## Remark 5.1 (Zero spaces, and removing the scalars)

The spaces in Proposition 5.1 must not be zero: on the zero space every family of scalars satisfies the hypothesis, and the cocycle identity can fail. The family has a map for every pair of indices, and then the scalars can be removed: the maps `ω_{ijo}⁻¹ R_{i←j}`, with a fixed index `o`, compose strictly. `transport_of_strict` is the converse.

```lean
-- Transport.lean
theorem transport_zero_space :
    ∃ (R : ∀ _ _ : Fin 2, PUnit.{1} ≃ₗ[ℝ] PUnit.{1}) (ω : Fin 2 → Fin 2 → Fin 2 → ℝˣ),
      ProjTransport (V := fun _ : Fin 2 => PUnit.{1}) R ω ∧
        ¬ ∀ i j k l, ω i j k * ω i k l = ω j k l * ω i j l

theorem transport_strict {R : ∀ i j, V j ≃ₗ[𝕜] V i} {ω : ι → ι → ι → 𝕜ˣ}
    (h : ProjTransport R ω) (o : ι) [Nontrivial (V o)] :
    (∀ i j k, ω i j k = ω i j o * ω j k o * (ω i k o)⁻¹) ∧
      ∀ i j k, ∀ x : V k, (ω i j o)⁻¹ • R i j ((ω j k o)⁻¹ • R j k x) =
        (ω i k o)⁻¹ • R i k x

theorem transport_of_strict {S : ∀ i j, V j ≃ₗ[𝕜] V i}
    (h : ∀ i j k, ∀ x : V k, S i j (S j k x) = S i k x) (φ : ι → ι → 𝕜ˣ) :
    ProjTransport (fun i j => (S i j).trans (LinearEquiv.smulOfUnit (φ i j)))
      fun i j k => φ i j * φ j k * (φ i k)⁻¹
```

## Theorem 6.1 (Scalar Residue Completion)

(A) Abstract decomposition. `A = V ⊕ 𝕜1`, and for all `x, y ∈ V`, `x ∘ y = x ∗ y + B(x, y) 1` with `x ∗ y ∈ V`. The sector `V` is closed under `∘` if and only if `B ≡ 0`. If `B ≢ 0`, then `V ⊕ 𝕜1` is the minimal scalar-line completion of `V` inside `A`. (B) Albert realization. `H₃(𝕆) = J°₂₆ ⊕ ℝ1`, `J° ∘ J° ⊆ J° ⊕ ℝ1`, with nonzero scalar residue `(1/3) tr(X ∘ Y) 1`. (C) Peirce refinement. For any primitive idempotent `p ∈ J` and `h_p = p - (1/3) 1`, `J = J₁(p) ⊕ J_{1/2}(p) ⊕ J₀(p)`, `27 = 1 + 16 + 10`, `J° = J_{1/2}(p) ⊕ J₀°(p) ⊕ ℝh_p`, `26 = 16 + 9 + 1`. The line `ℝ1` is distinct from `ℝp`; their traceless combination `h_p` supplies the scalar Peirce direction inside `J°`. (D) Virasoro realization. For `c ≠ 0`, `Vir_c = Witt ⊕ ℂC` exhibits the same closure-residue grammar as (A) in the category of `ℤ`-graded Lie algebras, with residue valued in the central line `ℂC`. (E) Transport realization. A family of invertible linear maps between spaces that are not zero, closing only up to scalars `ω_{ijk}` has `ω` a 2-cocycle on the index set, with residue valued one scalar per pairing.

```lean
-- Main.lean
theorem scalar_residue_completion :
    -- (A)
    (∀ (𝕜 : Type u) (A : Type v) [Field 𝕜] [NonAssocRing A] [Module 𝕜 A] [IsScalarTower 𝕜 A A]
        [SMulCommClass 𝕜 A A] (τ : A →ₗ[𝕜] 𝕜), τ 1 = 1 →
      IsCompl (visible τ) (𝕜 ∙ (1 : A)) ∧
      (∀ x ∈ visible τ, ∀ y ∈ visible τ,
        x * y - τ (x * y) • (1 : A) ∈ visible τ ∧
          x * y = (x * y - τ (x * y) • (1 : A)) + τ (x * y) • (1 : A)) ∧
      ((∀ x ∈ visible τ, ∀ y ∈ visible τ, x * y ∈ visible τ) ↔
        ∀ x ∈ visible τ, ∀ y ∈ visible τ, τ (x * y) = 0) ∧
      ((∃ x ∈ visible τ, ∃ y ∈ visible τ, τ (x * y) ≠ 0) →
        IsLeast {W : Submodule 𝕜 A | visible τ ≤ W ∧
          ∀ x ∈ visible τ, ∀ y ∈ visible τ, x * y ∈ W} (visible τ ⊔ 𝕜 ∙ (1 : A)))) ∧
    -- (B)
    (IsCompl (visible tau) (ℝ ∙ (1 : J)) ∧ finrank ℝ (visible tau) = 26 ∧
      (∀ X ∈ visible tau, ∀ Y ∈ visible tau, X * Y ∈ visible tau ⊔ ℝ ∙ (1 : J)) ∧
      ∃ X ∈ visible tau, ∃ Y ∈ visible tau, 1 / 3 * tr (X * Y) ≠ 0) ∧
    -- (C)
    (∀ p : J, IsPrimitive p →
      DirectSum.IsInternal (fun i : Fin 3 => peirceSpace ℝ p (![1, 2⁻¹, 0] i)) ∧
      finrank ℝ (peirceSpace ℝ p 1) = 1 ∧ finrank ℝ (peirceSpace ℝ p (2⁻¹)) = 16 ∧
      finrank ℝ (peirceSpace ℝ p 0) = 10 ∧
      iSupIndep ![peirceSpace ℝ p (2⁻¹), peirceSpace ℝ p 0 ⊓ visible tau, ℝ ∙ hP p] ∧
      peirceSpace ℝ p (2⁻¹) ⊔ (peirceSpace ℝ p 0 ⊓ visible tau) ⊔ ℝ ∙ hP p = visible tau ∧
      finrank ℝ (peirceSpace ℝ p 0 ⊓ visible tau : Submodule ℝ J) = 9 ∧
      finrank ℝ (ℝ ∙ hP p) = 1 ∧
      peirceSpace ℝ p 1 = ℝ ∙ p ∧ (ℝ ∙ (1 : J)) ≠ ℝ ∙ p ∧
      span ℝ {1, p} ⊓ visible tau = ℝ ∙ hP p) ∧
    -- (D)
    (∀ c : ℂ, cc c (C c) = 1 ∧ visible (cc c) = LinearMap.range (iota c) ∧
      IsCompl (visible (cc c)) (ℂ ∙ C c) ∧
      (∀ x y : Witt, vprod (vbr c) (cc c) (C c) (iota c x) (iota c y) = iota c ⁅x, y⁆ ∧
        residue (vbr c) (cc c) (iota c x) (iota c y) = c * om x y) ∧
      (∀ m n : ℤ, ⁅iota c (L m), iota c (L n)⁆ = ((m : ℂ) - n) • iota c (L (m + n)) +
        (c / 12 * ((m : ℂ) ^ 3 - m) * if m + n = 0 then 1 else 0) • C c) ∧
      (∀ x : Vir c, ⁅x, C c⁆ = 0) ∧
      (ClosedUnder (vbr c) (visible (cc c)) ↔ c = 0) ∧
      (c ≠ 0 → IsLeast {W : Submodule ℂ (Vir c) | visible (cc c) ≤ W ∧
        ∀ x ∈ visible (cc c), ∀ y ∈ visible (cc c), ⁅x, y⁆ ∈ W} (visible (cc c) ⊔ ℂ ∙ C c)) ∧
      Nonempty (GradedLieAlgebra (deg c)) ∧ (∀ n, iota c (L n) ∈ deg c n) ∧ C c ∈ deg c 0) ∧
    -- (E)
    (∀ (𝕜 : Type u) (ι : Type w) (V : ι → Type x) [Field 𝕜] [∀ i, AddCommGroup (V i)]
        [∀ i, Module 𝕜 (V i)] (R : ∀ i j, V j ≃ₗ[𝕜] V i) (ω : ι → ι → ι → 𝕜ˣ),
      ProjTransport R ω → (∃ o, Nontrivial (V o)) →
        (∀ i j k l, ω i j k * ω i k l = ω j k l * ω i j l) ∧
          ∀ ω' : ι → ι → ι → 𝕜ˣ, ProjTransport R ω' → ω' = ω)
```
