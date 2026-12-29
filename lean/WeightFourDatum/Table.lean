/-
"The Weight-Four Datum", Section 3: the integer computation behind the cubic equation of the cross
operator (Lemma 3.2). It is used in `DiagonalIdentity.lean`, which explains what it means.

The matrix units of the Albert algebra are numbered by `Idx`. A combination of them with integer
coefficients is a list. `col p c` is four times the value of the derivation `D(p)` on the unit `c`,
for a pair `p` of units, and `gram p q c` is the trace form of `col p c` and `col q c`. For 52 pairs
`p` (`pivots`) the kernel checks an identity between these integers, for all pairs of pairs
(`check_pairs`).
-/
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Sum

namespace WeightFourDatum

open Sum

/-! ### Integer tables -/

namespace Table

/-- Indices of the matrix units: `inl i` for a diagonal idempotent, `inr (i, k)` for the unit
octonion `u k` in the place `i`. -/
abbrev Idx : Type := Fin 3 ⊕ Fin 3 × Fin 8

/-- Signs of the products of unit octonions: `u i * u j = sg i j • u (i xor j)`. -/
def sgT : List (List ℤ) :=
  [[1, 1, 1, 1, 1, 1, 1, 1], [1, -1, 1, -1, 1, -1, -1, 1], [1, -1, -1, 1, 1, 1, -1, -1],
    [1, 1, -1, -1, 1, -1, 1, -1], [1, -1, -1, -1, -1, 1, 1, 1], [1, 1, -1, 1, -1, -1, -1, 1],
    [1, 1, 1, -1, -1, 1, -1, -1], [1, -1, 1, 1, -1, -1, 1, -1]]

/-- The sign of `u i * u j`. -/
def sg (i j : Fin 8) : ℤ := (sgT.getD i []).getD j 0

/-- Bitwise addition of indices. -/
def xr (i j : Fin 8) : Fin 8 := ⟨i.1 ^^^ j.1, Nat.xor_lt_two_pow (n := 3) i.2 j.2⟩

/-- The sign of the conjugate of `u k`. -/
def cs (k : Fin 8) : ℤ := if k = 0 then 1 else -1

/-- The list of places. -/
def fin3 : List (Fin 3) := [0, 1, 2]

/-- The list of indices of unit octonions. -/
def fin8 : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

/-- Integer combinations of matrix units. -/
abbrev Sparse := List (Idx × ℤ)

/-- Twice the product of two matrix units. -/
def prod2 : Idx → Idx → Sparse
  | inl i, inl j => if i = j then [(inl i, 2)] else []
  | inl i, inr (j, k) => if i = j then [] else [(inr (j, k), 1)]
  | inr (j, k), inl i => if i = j then [] else [(inr (j, k), 1)]
  | inr (i, k), inr (j, l) =>
    if i = j then if k = l then [(inl (i + 1), 2), (inl (i + 2), 2)] else []
    else if j = i + 1 then [(inr (i + 2, xr k l), sg k l * cs (xr k l))]
    else [(inr (j + 2, xr l k), sg l k * cs (xr l k))]

/-- Twice the product of a matrix unit with a combination. -/
def mulL (a : Idx) (l : Sparse) : Sparse :=
  l.flatMap fun p => (prod2 a p.1).map fun q => (q.1, p.2 * q.2)

/-- `4 D(p) c` for a pair `p` of matrix units and a matrix unit `c`. -/
def col (p : Idx × Idx) (c : Idx) : Sparse :=
  mulL p.1 (prod2 p.2 c) ++ (mulL p.2 (prod2 p.1 c)).map fun q => (q.1, -q.2)

/-- Squared lengths of the matrix units. -/
def nrm : Idx → ℤ
  | inl _ => 1
  | inr _ => 2

/-- The trace form of two combinations. -/
def dot (l l' : Sparse) : ℤ :=
  l.foldr (fun p s => l'.foldr (fun q s => if p.1 = q.1 then p.2 * q.2 * nrm p.1 + s else s) s) 0

/-- `16 T(D(p) c, D(q) c)`. -/
def gram (p q : Idx × Idx) (c : Idx) : ℤ := dot (col p c) (col q c)

/-- Sixteen times the left side of `table_identity`. -/
def lhs (p q : Idx × Idx) (i : Fin 3) : ℤ :=
  fin8.foldr (fun k s => gram p q (inr (i, k)) + s) 0 +
    2 * (gram p q (inl (i + 1)) + gram p q (inl (i + 2)) - gram p q (inl i))

/-- The index pairs of the basis: 24 of the form `(E, u)` and 28 of the form `(u, u)`. -/
def pivots : List (Idx × Idx) :=
  (fin3.flatMap fun i => fin8.map fun k => (inl (i + 1), inr (i, k))) ++
    fin8.flatMap fun k => (fin8.filter (k < ·)).map fun l =>
      (inr (0, k), inr (0, l))

/-- The value of `64 ⟨D(p), D(q)⟩` on pairs of the basis. -/
def rhs (p q : Idx × Idx) : ℤ :=
  if p = q then match p.1 with
    | inl _ => 16
    | inr _ => 64
  else 0

/-- The test for a pair of basis elements. -/
def ok (p q : Idx × Idx) : Bool := fin3.all fun i => lhs p q i == rhs p q

/-- The test for all pairs from a list, the first not later than the second. -/
def pairs : List (Idx × Idx) → Bool
  | [] => true
  | p :: l => (p :: l).all (fun q => ok p q) && pairs l

theorem check_pairs : pairs pivots = true := by decide +kernel

theorem pivots_length : pivots.length = 52 := by decide +kernel

theorem pivots_nodup : pivots.Nodup := by decide +kernel

end Table

end WeightFourDatum
