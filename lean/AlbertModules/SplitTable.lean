/-
"Eiconal Algebras in Dimension Twenty-Six" and "The Weight-Four Datum": the split form of the
Albert algebra. The trace-zero elements have a basis `v₀, …, v₂₅` for which the numbers `6 vᵢ ⋆ vⱼ`
and `B(vᵢ, vⱼ)` are integral: `v₀, v₁` span the diagonal matrices, and `v₂, …, v₂₅` are the
standard basis of three copies of the split octonions in Zorn's form.

The file has the integer tables of the product and of the form, and the checks by the kernel that
the form is symmetric and nondegenerate, that the product is commutative and associative for the
form, that `x ⋆ (x ⋆ x) = ⅙ B(x, x) x`, and that `ρ = 0`. `SplitModel.lean` draws the conclusions.
-/
import AlbertModules.Comb

namespace AlbertModules

/-! ### The tables -/

/-- The multiplication table. The list with the number `i` contains the triples `(j, k, c)` with
`c ≠ 0` for which `c v_k` occurs in `6 vᵢ ⋆ vⱼ`. -/
def rows : List (List (ℕ × ℕ × ℤ)) := [
  [(0, 0, 2), (0, 1, -4), (1, 0, -2), (1, 1, -2), (2, 2, -3), (3, 3, -3), (4, 4, -3), (5, 5, -3),
    (6, 6, -3), (7, 7, -3), (8, 8, -3), (9, 9, -3), (18, 18, 3), (19, 19, 3), (20, 20, 3),
    (21, 21, 3), (22, 22, 3), (23, 23, 3), (24, 24, 3), (25, 25, 3)],
  [(0, 0, -2), (0, 1, -2), (1, 0, -4), (1, 1, 2), (10, 10, -3), (11, 11, -3), (12, 12, -3),
    (13, 13, -3), (14, 14, -3), (15, 15, -3), (16, 16, -3), (17, 17, -3), (18, 18, 3),
    (19, 19, 3), (20, 20, 3), (21, 21, 3), (22, 22, 3), (23, 23, 3), (24, 24, 3), (25, 25, 3)],
  [(0, 2, -3), (9, 0, -2), (9, 1, 1), (10, 25, 3), (11, 19, -3), (12, 20, -3), (13, 21, -3),
    (18, 17, 3), (22, 14, -3), (23, 15, -3), (24, 16, -3)],
  [(0, 3, -3), (6, 0, 2), (6, 1, -1), (12, 24, -3), (13, 23, 3), (14, 25, 3), (17, 19, -3),
    (18, 11, -3), (20, 16, 3), (21, 15, -3), (22, 10, 3)],
  [(0, 4, -3), (7, 0, 2), (7, 1, -1), (11, 24, 3), (13, 22, -3), (15, 25, 3), (17, 20, -3),
    (18, 12, -3), (19, 16, -3), (21, 14, 3), (23, 10, 3)],
  [(0, 5, -3), (8, 0, 2), (8, 1, -1), (11, 23, -3), (12, 22, 3), (16, 25, 3), (17, 21, -3),
    (18, 13, -3), (19, 15, 3), (20, 14, -3), (24, 10, 3)],
  [(0, 6, -3), (3, 0, 2), (3, 1, -1), (10, 22, -3), (11, 18, 3), (15, 21, 3), (16, 20, -3),
    (19, 17, 3), (23, 13, -3), (24, 12, 3), (25, 14, -3)],
  [(0, 7, -3), (4, 0, 2), (4, 1, -1), (10, 23, -3), (12, 18, 3), (14, 21, -3), (16, 19, 3),
    (20, 17, 3), (22, 13, 3), (24, 11, -3), (25, 15, -3)],
  [(0, 8, -3), (5, 0, 2), (5, 1, -1), (10, 24, -3), (13, 18, 3), (14, 20, 3), (15, 19, -3),
    (21, 17, 3), (22, 12, -3), (23, 11, 3), (25, 16, -3)],
  [(0, 9, -3), (2, 0, -2), (2, 1, 1), (14, 22, -3), (15, 23, -3), (16, 24, -3), (17, 18, 3),
    (19, 11, -3), (20, 12, -3), (21, 13, -3), (25, 10, 3)],
  [(1, 10, -3), (2, 25, 3), (6, 22, -3), (7, 23, -3), (8, 24, -3), (17, 0, 1), (17, 1, -2),
    (18, 9, 3), (19, 3, -3), (20, 4, -3), (21, 5, -3)],
  [(1, 11, -3), (2, 19, -3), (4, 24, 3), (5, 23, -3), (6, 18, 3), (14, 0, -1), (14, 1, 2),
    (20, 8, -3), (21, 7, 3), (22, 9, 3), (25, 3, -3)],
  [(1, 12, -3), (2, 20, -3), (3, 24, -3), (5, 22, 3), (7, 18, 3), (15, 0, -1), (15, 1, 2),
    (19, 8, 3), (21, 6, -3), (23, 9, 3), (25, 4, -3)],
  [(1, 13, -3), (2, 21, -3), (3, 23, 3), (4, 22, -3), (8, 18, 3), (16, 0, -1), (16, 1, 2),
    (19, 7, -3), (20, 6, 3), (24, 9, 3), (25, 5, -3)],
  [(1, 14, -3), (3, 25, 3), (7, 21, -3), (8, 20, 3), (9, 22, -3), (11, 0, -1), (11, 1, 2),
    (18, 6, -3), (19, 2, 3), (23, 5, 3), (24, 4, -3)],
  [(1, 15, -3), (4, 25, 3), (6, 21, 3), (8, 19, -3), (9, 23, -3), (12, 0, -1), (12, 1, 2),
    (18, 7, -3), (20, 2, 3), (22, 5, -3), (24, 3, 3)],
  [(1, 16, -3), (5, 25, 3), (6, 20, -3), (7, 19, 3), (9, 24, -3), (13, 0, -1), (13, 1, 2),
    (18, 8, -3), (21, 2, 3), (22, 4, 3), (23, 3, -3)],
  [(1, 17, -3), (3, 19, -3), (4, 20, -3), (5, 21, -3), (9, 18, 3), (10, 0, 1), (10, 1, -2),
    (22, 6, -3), (23, 7, -3), (24, 8, -3), (25, 2, 3)],
  [(0, 18, 3), (1, 18, 3), (2, 17, 3), (3, 11, -3), (4, 12, -3), (5, 13, -3), (10, 9, 3),
    (14, 6, -3), (15, 7, -3), (16, 8, -3), (25, 0, 1), (25, 1, 1)],
  [(0, 19, 3), (1, 19, 3), (4, 16, -3), (5, 15, 3), (6, 17, 3), (9, 11, -3), (10, 3, -3),
    (12, 8, 3), (13, 7, -3), (14, 2, 3), (22, 0, -1), (22, 1, -1)],
  [(0, 20, 3), (1, 20, 3), (3, 16, 3), (5, 14, -3), (7, 17, 3), (9, 12, -3), (10, 4, -3),
    (11, 8, -3), (13, 6, 3), (15, 2, 3), (23, 0, -1), (23, 1, -1)],
  [(0, 21, 3), (1, 21, 3), (3, 15, -3), (4, 14, 3), (8, 17, 3), (9, 13, -3), (10, 5, -3),
    (11, 7, 3), (12, 6, -3), (16, 2, 3), (24, 0, -1), (24, 1, -1)],
  [(0, 22, 3), (1, 22, 3), (2, 14, -3), (3, 10, 3), (7, 13, 3), (8, 12, -3), (11, 9, 3),
    (15, 5, -3), (16, 4, 3), (17, 6, -3), (19, 0, -1), (19, 1, -1)],
  [(0, 23, 3), (1, 23, 3), (2, 15, -3), (4, 10, 3), (6, 13, -3), (8, 11, 3), (12, 9, 3),
    (14, 5, 3), (16, 3, -3), (17, 7, -3), (20, 0, -1), (20, 1, -1)],
  [(0, 24, 3), (1, 24, 3), (2, 16, -3), (5, 10, 3), (6, 12, 3), (7, 11, -3), (13, 9, 3),
    (14, 4, -3), (15, 3, 3), (17, 8, -3), (21, 0, -1), (21, 1, -1)],
  [(0, 25, 3), (1, 25, 3), (6, 14, -3), (7, 15, -3), (8, 16, -3), (9, 10, 3), (11, 3, -3),
    (12, 4, -3), (13, 5, -3), (17, 2, 3), (18, 0, 1), (18, 1, 1)]]

/-- The product `6 vᵢ ⋆ vⱼ`. -/
def prod (i j : ℕ) : Comb :=
  (rows.getD i []).filterMap fun t => bif t.1 == j then some t.2 else none

/-- For `i ≥ 2` the only basis vector that is not orthogonal to `vᵢ`, with the number `B` of the
two. -/
def oppData : List (ℕ × ℤ) := [(0, 1), (1, 1), (9, 1), (6, -1), (7, -1), (8, -1), (3, -1), (4, -1),
  (5, -1), (2, 1), (17, 1), (14, -1), (15, -1), (16, -1), (11, -1), (12, -1), (13, -1), (10, 1),
  (25, 1), (22, -1), (23, -1), (24, -1), (19, -1), (20, -1), (21, -1), (18, 1)]

/-- The index of the opposite weight. -/
def opp (i : ℕ) : ℕ := (oppData.getD i (0, 0)).1

/-- The form `B(vᵢ, vⱼ)`. -/
def gram (i j : ℕ) : ℤ :=
  bif Nat.blt i 2 && Nat.blt j 2 then (bif i == j then 2 else 1) else
    bif opp i == j then (oppData.getD i (0, 0)).2 else 0

/-- Three times the dual basis for the form `B`. -/
def dual (i : ℕ) : Comb := match i with
  | 0 => [(0, 2), (1, -1)]
  | 1 => [(0, -1), (1, 2)]
  | i => [(opp i, 3 * (oppData.getD i (0, 0)).2)]

/-- The combination `6 vᵢ ⋆ l`. -/
def mulLeft (i : ℕ) (l : Comb) : Comb := l.bind (prod i)

/-- The number `B(l, v_k)`. -/
def pairing (l : Comb) (k : ℕ) : ℤ := l.foldr (fun x s => x.2 * gram x.1 k + s) 0

/-- The sum of `f 0, …, f (n - 1)`. -/
def total (n : ℕ) (f : ℕ → Comb) : Comb := (List.range n).flatMap f

/-! ### The checks -/

/-- The polarized eiconal identity for `vᵢ, vⱼ, v_k`, multiplied by 36. -/
def eic (i j k : ℕ) : Bool := Comb.isZero
  (mulLeft i (prod j k) ++ (mulLeft j (prod k i) ++ (mulLeft k (prod i j) ++
    [(k, -6 * gram i j), (i, -6 * gram j k), (j, -6 * gram k i)])))

/-- `f i` holds for all `i < n`. -/
def allB (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).all f

lemma allB_iff {n : ℕ} {f : ℕ → Bool} : allB n f = true ↔ ∀ i < n, f i = true := by
  simp [allB]

lemma range_check : allB 26 fun i => Nat.blt (opp i) 26 &&
    (rows.getD i []).all fun t => Nat.blt t.1 26 && Nat.blt t.2.1 26 := by
  decide +kernel

lemma prod_comm_check : allB 26 fun i => allB 26 fun j => Comb.same (prod i j) (prod j i) := by
  decide +kernel

lemma gram_comm_check : allB 26 fun i => allB 26 fun j => gram i j == gram j i := by
  decide +kernel

lemma prod_assoc_check : allB 26 fun i => allB 26 fun j => allB 26 fun k =>
    pairing (prod i j) k == pairing (prod j k) i := by
  decide +kernel

lemma eic_check : allB 26 fun i => allB 26 fun j => allB 26 fun k =>
    bif Nat.ble i j && Nat.ble j k then eic i j k else true := by
  decide +kernel

lemma dual_check : allB 26 fun i => allB 26 fun j =>
    pairing (dual i) j == bif i == j then 3 else 0 := by
  decide +kernel

lemma rho_check : Comb.isZero (total 26 fun i => mulLeft i (dual i)) := by decide +kernel

/-! ### The opposite basis -/

/-- The sign in the basis `v₀, v₁, ±vᵢ'`, where `vᵢ'` has the weight opposite to that of `vᵢ`. -/
def sgn (i : ℕ) : ℤ :=
  bif i == 3 || i == 6 || i == 11 || i == 14 || i == 19 || i == 22 then -1 else 1

/-- The linear map `vₘ ↦ ±vₘ'` on combinations. -/
def swap (l : Comb) : Comb := l.map fun x => (opp x.1, sgn x.1 * x.2)

lemma swap_check : allB 26 fun i => allB 26 fun j =>
    Comb.same (Comb.scale (sgn i * sgn j) (prod (opp i) (opp j))) (swap (prod i j)) &&
      sgn i * sgn j * gram (opp i) (opp j) == gram i j := by
  decide +kernel

lemma opp_opp : ∀ i < 26, opp (opp i) = i := by decide +kernel

end AlbertModules
