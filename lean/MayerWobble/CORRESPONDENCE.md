# The Wobble Bound for Mayer Partitions: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`mayer-wobble`](https://github.com/johnzfitch/mayer-wobble). `README.md` in this
folder says where the two differ.

## Definitions

A point of the plane is `(s, c)`, a partition is a map `π` to three labels, and the
Mayer matrix has rows `(1, m_k)`, where `m_k` is the centroid of group `k`.

```lean
-- Basic.lean
noncomputable def pt (φ : ℝ) : Plane := !₂[Real.sin φ, Real.cos φ]

def group (π : ι → Fin 3) (k : Fin 3) : Finset ι := univ.filter fun i => π i = k

def IsEqualPartition (m : ℕ) (π : ι → Fin 3) : Prop := ∀ k, (group π k).card = m

noncomputable def centroid (m : ℕ) (v : ι → Plane) (π : ι → Fin 3) (k : Fin 3) : Plane :=
  (1 / (m : ℝ)) • ∑ i ∈ group π k, v i

def rows (p : Fin 3 → Plane) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k => ![1, p k 0, p k 1]

noncomputable def mayer (m : ℕ) (v : ι → Plane) (π : ι → Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  rows (centroid m v π)

def reduction (π : ι → Fin 3) : Matrix (Fin 3) ι ℝ :=
  Matrix.of fun k i => if π i = k then 1 else 0

def observation (v : ι → Plane) : Matrix ι (Fin 3) ℝ :=
  Matrix.of fun i => ![1, v i 0, v i 1]

def cross (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

noncomputable def signedArea (a b c : Plane) : ℝ :=
  ((b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1)) / 2

structure EquilateralOnCircle (a b c : Plane) : Prop where
  norm_a : ‖a‖ = 1
  norm_b : ‖b‖ = 1
  norm_c : ‖c‖ = 1
  ab_bc : dist a b = dist b c
  bc_ca : dist b c = dist c a
  ne : a ≠ b
```

## Equation (2)

The Mayer matrix is the grouped average `(1/m) P A` of the observation matrix.

```lean
-- Basic.lean
theorem mayer_eq_reduction {m : ℕ} (hm : 0 < m) (v : ι → Plane) {π : ι → Fin 3}
    (hπ : IsEqualPartition m π) :
    mayer m v π = (1 / (m : ℝ)) • (reduction π * observation v)
```

## Lemma 2.1

`det M = 2 · signed area` of the triangle of centroids.

```lean
-- Basic.lean
theorem det_eq_two_signedArea (p : Fin 3 → Plane) :
    (rows p).det = 2 * signedArea (p 0) (p 1) (p 2)
```

## Lemma 3.1 and Corollary 3.2

`‖m_k‖ ≤ 1`, with equality exactly when all points of the group coincide.

```lean
-- Basic.lean
theorem norm_centroid_le_one {m : ℕ} (hm : 0 < m) {v : ι → Plane} (hv : ∀ i, ‖v i‖ = 1)
    {π : ι → Fin 3} (hπ : IsEqualPartition m π) (k : Fin 3) : ‖centroid m v π k‖ ≤ 1

theorem norm_centroid_eq_one_iff {m : ℕ} (hm : 0 < m) {v : ι → Plane} (hv : ∀ i, ‖v i‖ = 1)
    {π : ι → Fin 3} (hπ : IsEqualPartition m π) (k : Fin 3) :
    ‖centroid m v π k‖ = 1 ↔ ∀ i ∈ group π k, ∀ j ∈ group π k, v i = v j
```

## Remark 3.1

The three centroids of Mayer's groups lie strictly inside the unit circle.

```lean
-- Limit.lean
theorem norm_centroid_mayer_lt_one (k : Fin 3) : ‖centroid 9 circlePt mayerPartition k‖ < 1
```

## Theorem 4.1

A triangle in the closed unit disk has area at most `3√3/4`, with equality exactly for an
equilateral triangle inscribed in the circle, which is a rotation of the cube roots of unity.

```lean
-- Basic.lean
theorem abs_signedArea_le {a b c : Plane} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    |signedArea a b c| ≤ 3 * √3 / 4

theorem abs_signedArea_eq_iff {a b c : Plane} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    |signedArea a b c| = 3 * √3 / 4 ↔ EquilateralOnCircle a b c

theorem equilateral_iff_rotation {a b c : Plane} :
    EquilateralOnCircle a b c ↔ ∃ θ, a = pt θ ∧
      ((b = pt (θ + 2 * Real.pi / 3) ∧ c = pt (θ + 4 * Real.pi / 3)) ∨
        (b = pt (θ + 4 * Real.pi / 3) ∧ c = pt (θ + 2 * Real.pi / 3)))
```

## Corollary 4.2

`|det M(π)| ≤ 3√3/2`, with equality exactly when the centroids are equilateral on the circle.

```lean
-- Basic.lean
theorem wobble_bound {m : ℕ} (hm : 0 < m) {v : ι → Plane} (hv : ∀ i, ‖v i‖ = 1)
    {π : ι → Fin 3} (hπ : IsEqualPartition m π) : |(mayer m v π).det| ≤ 3 * √3 / 2

theorem wobble_bound_eq_iff {m : ℕ} (hm : 0 < m) {v : ι → Plane} (hv : ∀ i, ‖v i‖ = 1)
    {π : ι → Fin 3} (hπ : IsEqualPartition m π) :
    |(mayer m v π).det| = 3 * √3 / 2 ↔
      EquilateralOnCircle (centroid m v π 0) (centroid m v π 1) (centroid m v π 2)
```

## Theorem 5.1 and Remark 5.1

At the optimum `MᵀM = diag(3, 3/2, 3/2)`, the singular values are `√3, √(3/2), √(3/2)`, and
`κ = √2`. That is the least possible condition number, and only the optimum has it.

```lean
-- Spectral.lean
noncomputable def sv (M : Matrix (Fin 3) (Fin 3) ℝ) (i : ℕ) : ℝ :=
  (Matrix.toEuclideanLin M).singularValues i

noncomputable def condNumber (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := sv M 0 / sv M 2

theorem gram_optimal :
    (rows optimal).transpose * rows optimal = Matrix.diagonal ![3, 3/2, 3/2]

theorem sv_optimal : sv (rows optimal) 0 = √3 ∧ sv (rows optimal) 1 = √(3 / 2) ∧
    sv (rows optimal) 2 = √(3 / 2)

theorem condNumber_optimal : condNumber (rows optimal) = √2

theorem abs_det_optimal : |(rows optimal).det| = 3 * √3 / 2

theorem sqrt_two_le_condNumber {p : Fin 3 → Plane} (hp : ∀ k, ‖p k‖ ≤ 1)
    (hd : (rows p).det ≠ 0) : √2 ≤ condNumber (rows p)

theorem condNumber_eq_sqrt_two_iff {p : Fin 3 → Plane} (hp : ∀ k, ‖p k‖ ≤ 1)
    (hd : (rows p).det ≠ 0) :
    condNumber (rows p) = √2 ↔ EquilateralOnCircle (p 0) (p 1) (p 2)
```

## Remark 6.1

The wobble ratio lies in `[0, 1]`. It is `1` exactly when the centroids form an equilateral triangle on the
circle, and for the table it is `0.5405` to four digits.

```lean
-- Basic.lean
theorem wobbleRatio_mem {m : ℕ} (hm : 0 < m) {v : ι → Plane} (hv : ∀ i, ‖v i‖ = 1)
    {π : ι → Fin 3} (hπ : IsEqualPartition m π) :
    0 ≤ wobbleRatio m v π ∧ wobbleRatio m v π ≤ 1

theorem wobbleRatio_eq_one_iff {m : ℕ} (hm : 0 < m) {v : ι → Plane} (hv : ∀ i, ‖v i‖ = 1)
    {π : ι → Fin 3} (hπ : IsEqualPartition m π) :
    wobbleRatio m v π = 1 ↔
      EquilateralOnCircle (centroid m v π 0) (centroid m v π 1) (centroid m v π 2)
```

```lean
-- Data.lean
theorem wobbleRatio_table :
    0.5404 < wobbleRatio 9 tablePt mayerPartition ∧
      wobbleRatio 9 tablePt mayerPartition < 0.5405
```

## Proposition 6.1

`0 < |det M| < 3√3/2` for Mayer's partition, because each centroid is strictly inside the
circle.

```lean
-- Data.lean
noncomputable def tablePt (i : Fin 27) : Plane := !₂[(S i : ℝ) / 10000, (C i : ℝ) / 10000]

noncomputable def angle (i : Fin 27) : ℝ := Complex.arg ⟨C i, S i⟩

noncomputable def circlePt (i : Fin 27) : Plane := pt (angle i)

def mayerPartition : Fin 27 → Fin 3 := fun i => if i.val < 9 then 0 else if i.val < 18 then 1 else 2

theorem mayer_open_neighborhood : 0 < |(mayer 9 circlePt mayerPartition).det| ∧
    |(mayer 9 circlePt mayerPartition).det| < 3 * √3 / 2
```

## Proposition 6.2

If `π` maximizes `|det M|` and the maximum is not zero, then at least two of its groups are
arcs of `m` consecutive points in the cyclic order. In Lean there is an
enumeration `e` of the points with increasing angles in `[0, 2π)`, which also fixes the order of
coincident points, and the two groups are arcs in that enumeration.

```lean
-- Cyclic.lean
def IsArc {n : ℕ} (m : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ a < n, ∀ j : Fin n, j ∈ S ↔ ∃ t < m, j.val = (a + t) % n

def colour {n : ℕ} (χ : Fin n → Fin 3) (p : Fin 3) : Finset (Fin n) := univ.filter fun j => χ j = p
```

```lean
-- Arcs.lean
theorem arcs_of_maximizer {m : ℕ} (φ : ι → ℝ) (hcard : Fintype.card ι = 3 * m) {π : ι → Fin 3}
    (hπ : IsEqualPartition m π)
    (hmax : ∀ π', IsEqualPartition m π' →
      |(mayer m (pt ∘ φ) π').det| ≤ |(mayer m (pt ∘ φ) π).det|)
    (hne : ∃ π', IsEqualPartition m π' ∧ (mayer m (pt ∘ φ) π').det ≠ 0) :
    ∃ (e : Fin (3 * m) ≃ ι) (θ : Fin (3 * m) → ℝ),
      Monotone θ ∧ (∀ j, θ j ∈ Set.Ico 0 (2 * Real.pi)) ∧ (∀ j, pt (θ j) = pt (φ (e j))) ∧
      ∃ p q : Fin 3, p ≠ q ∧ IsArc m (colour (π ∘ e) p) ∧ IsArc m (colour (π ∘ e) q)
```

## Corollary 6.3

Among all partitions of the 27 observations into three groups of nine, Mayer's has the
largest `|det M|`, and it is the only one that does.

```lean
-- Data.lean
def SamePartition {ι : Type*} (π π' : ι → Fin 3) : Prop := ∀ i j, π i = π j ↔ π' i = π' j

theorem mayer_optimal_table {π : Fin 27 → Fin 3} (hπ : IsEqualPartition 9 π) :
    |(mayer 9 tablePt π).det| ≤ |(mayer 9 tablePt mayerPartition).det| ∧
      (|(mayer 9 tablePt π).det| = |(mayer 9 tablePt mayerPartition).det| ↔
        SamePartition π mayerPartition)

theorem mayer_optimal_circle {π : Fin 27 → Fin 3} (hπ : IsEqualPartition 9 π) :
    |(mayer 9 circlePt π).det| ≤ |(mayer 9 circlePt mayerPartition).det| ∧
      (|(mayer 9 circlePt π).det| = |(mayer 9 circlePt mayerPartition).det| ↔
        SamePartition π mayerPartition)
```

## Section 8, the factorization `A = QR`

A matrix of full rank has a factorization `A = QR`, unique up to signs. `R` has the singular values of `A`, so
`κ(R) = κ(A)`, and `x` is a least-squares solution of `A x = b` exactly when `R x = Qᵀ b`.

```lean
-- Condition.lean
noncomputable def svN (A : Matrix ι (Fin 3) ℝ) (i : ℕ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues i

noncomputable def condN (A : Matrix ι (Fin 3) ℝ) : ℝ := svN A 0 / svN A 2
```

```lean
-- QR.lean
structure IsQR (A Q : Matrix ι (Fin 3) ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  eq : A = Q * R
  orth : Qᵀ * Q = 1
  upper : ∀ i j, j < i → R i j = 0

noncomputable def colVec (A : Matrix ι (Fin 3) ℝ) (j : Fin 3) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => A i j

theorem exists_isQR {A : Matrix ι (Fin 3) ℝ} (hA : LinearIndependent ℝ (colVec A)) :
    ∃ Q R, IsQR A Q R

theorem IsQR.unique {A Q Q' : Matrix ι (Fin 3) ℝ} {R R' : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : LinearIndependent ℝ (colVec A)) (h : IsQR A Q R) (h' : IsQR A Q' R') :
    ∃ d : Fin 3 → ℝ, (∀ j, d j = 1 ∨ d j = -1) ∧ (∀ i j, Q' i j = Q i j * d j) ∧
      ∀ i j, R' i j = d i * R i j

theorem IsQR.svN_eq {A Q : Matrix ι (Fin 3) ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : IsQR A Q R) :
    svN R = svN A

theorem IsQR.condN_eq {A Q : Matrix ι (Fin 3) ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : IsQR A Q R) :
    condNumber R = condN A

def IsLeastSquares (A : Matrix ι (Fin 3) ℝ) (b : ι → ℝ) (x : Fin 3 → ℝ) : Prop :=
  ∀ y, ∑ i, ((A *ᵥ x - b) i) ^ 2 ≤ ∑ i, ((A *ᵥ y - b) i) ^ 2

theorem IsQR.isLeastSquares_iff {A Q : Matrix ι (Fin 3) ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsQR A Q R) (hA : LinearIndependent ℝ (colVec A)) (b : ι → ℝ) (x : Fin 3 → ℝ) :
    IsLeastSquares A b x ↔ R *ᵥ x = Qᵀ *ᵥ b
```

## Section 8, Mayer's reduction

The rows of the partition operator `P` are orthogonal, but they do not in general span the column space of `A`,
and the solution of `P A x = P b` differs in general from the least-squares solution. Lean proves the two
negative statements for the 27 tabulated rows and Mayer's partition.

```lean
-- QR.lean
theorem reduction_mul_transpose {m : ℕ} {π : ι → Fin 3} (hπ : IsEqualPartition m π) :
    reduction π * (reduction π)ᵀ = (m : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem mayer_rows_not_span : ¬ ∃ T : Matrix (Fin 3) (Fin 3) ℝ,
    observation tablePt = (reduction mayerPartition)ᵀ * T

theorem mayer_solution_ne_leastSquares :
    ∃ b : Fin 27 → ℝ, IsLeastSquares (observation tablePt) b 0 ∧
      (∃! x, (reduction mayerPartition * observation tablePt) *ᵥ x =
        reduction mayerPartition *ᵥ b) ∧
      ∀ x, (reduction mayerPartition * observation tablePt) *ᵥ x = reduction mayerPartition *ᵥ b →
        ¬ IsLeastSquares (observation tablePt) b x
```

## Remark 8.1, the condition numbers

`κ(M) ≈ 2.90` for Mayer's partition, the gap `κ(M) - √2 ≈ 1.49`, `κ(A) ≈ 2.08` for the 27 rows, and the bound
`4.03`. Each number is proved for the tabulated values and for the points on the circle, the bound for the table.

```lean
-- Condition.lean
theorem condNumber_mayer_table :
    2.9009 < condNumber (mayer 9 tablePt mayerPartition) ∧
      condNumber (mayer 9 tablePt mayerPartition) < 2.9011

theorem condNumber_mayer_circle :
    2.900 < condNumber (mayer 9 circlePt mayerPartition) ∧
      condNumber (mayer 9 circlePt mayerPartition) < 2.902

theorem condNumber_gap :
    (1.485 < condNumber (mayer 9 tablePt mayerPartition) - √2 ∧
      condNumber (mayer 9 tablePt mayerPartition) - √2 < 1.495) ∧
    1.485 < condNumber (mayer 9 circlePt mayerPartition) - √2 ∧
      condNumber (mayer 9 circlePt mayerPartition) - √2 < 1.495

theorem condN_observation_table :
    2.0792 < condN (observation tablePt) ∧ condN (observation tablePt) < 2.0793

theorem condN_observation_circle :
    2.078 < condN (observation circlePt) ∧ condN (observation circlePt) < 2.080

theorem bound_table :
    4.025 < √(128 / 27) / wobbleRatio 9 tablePt mayerPartition ∧
      √(128 / 27) / wobbleRatio 9 tablePt mayerPartition < 4.035
```

## Remark 8.1, the gap

The gap `κ(M) - √2` is positive when `ρ < 1`, and it vanishes in the limit where the centroids approach the
optimal triangle. Lean proves more, that `ρ → 1` is enough.

```lean
-- Limit.lean
theorem sqrt_two_lt_condNumber_iff {m : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι] {v : ι → Plane}
    (hv : ∀ i, ‖v i‖ = 1) {π : ι → Fin 3} (hπ : IsEqualPartition m π) (hd : (mayer m v π).det ≠ 0) :
    √2 < condNumber (mayer m v π) ↔ wobbleRatio m v π < 1

theorem tendsto_condNumber_of_ratio {α : Type*} {l : Filter α} {p : α → Fin 3 → Plane}
    (hp : ∀ᶠ a in l, ∀ k, ‖p a k‖ ≤ 1)
    (h : Tendsto (fun a => |(rows (p a)).det| / (3 * √3 / 2)) l (𝓝 1)) :
    Tendsto (fun a => condNumber (rows (p a))) l (𝓝 √2)

theorem tendsto_condNumber {α : Type*} {l : Filter α} {p : α → Fin 3 → Plane} {q : Fin 3 → Plane}
    (hp : ∀ᶠ a in l, ∀ k, ‖p a k‖ ≤ 1) (hq : EquilateralOnCircle (q 0) (q 1) (q 2))
    (h : Tendsto p l (𝓝 q)) :
    Tendsto (fun a => condNumber (rows (p a)) - √2) l (𝓝 0)
```

## Remark 8.1, the bound on the condition number

`κ(M(π)) ≤ √(128/27) / ρ(π)`.

```lean
-- Basic.lean
noncomputable def wobbleRatio (m : ℕ) (v : ι → Plane) (π : ι → Fin 3) : ℝ :=
  |(mayer m v π).det| / (3 * √3 / 2)
```

```lean
-- Spectral.lean
theorem condNumber_le_div_ratio {p : Fin 3 → Plane} (hp : ∀ k, ‖p k‖ ≤ 1)
    (hd : (rows p).det ≠ 0) :
    condNumber (rows p) ≤ √(128 / 27) / (|(rows p).det| / (3 * √3 / 2))
```
