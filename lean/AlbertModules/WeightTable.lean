/-
"Eiconal Algebras in Dimension Twenty-Six" and "The Weight-Four Datum": the weights of the split
basis of the Albert algebra and the finite computations with the operators `δ(vₚ, v_q)`.

The derivations `δ(x, y) = [L_x, L_y] + ⅓ x ∧ y` span the Lie algebra of type `F₄`. On the split
basis all of them are given by integer tables. The checks in this file are: the four operators
`H₁, …, H₄` are diagonal with the listed weights; `δ(vₚ, v_q)` is a combination of the `Hⱼ` when the
weights of `vₚ` and `v_q` add up to zero, and zero when the sum of the two weights is neither zero
nor a root; and the sum of the commutators `[δ(vₚ, v_q), δ(vᵖ, v^q)]` over all pairs with a
positive sum of weights is a multiple of the Weyl vector. Weights are written in the coordinates
`e₁, …, e₄` and multiplied by 2, as in `WeightFourDatum/Weyl.lean`.
-/
import AlbertModules.SplitTable

namespace AlbertModules

/-! ### Weights -/

/-- The weights of the 26 basis vectors, multiplied by 2. -/
def wtData : List (List ℤ) := [[0, 0, 0, 0], [0, 0, 0, 0], [2, 0, 0, 0], [0, 2, 0, 0],
  [0, 0, 2, 0], [0, 0, 0, 2], [0, -2, 0, 0], [0, 0, -2, 0], [0, 0, 0, -2], [-2, 0, 0, 0],
  [-1, 1, 1, 1], [-1, 1, -1, -1], [-1, -1, 1, -1], [-1, -1, -1, 1], [1, -1, 1, 1], [1, 1, -1, 1],
  [1, 1, 1, -1], [1, -1, -1, -1], [-1, -1, -1, -1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1],
  [-1, -1, 1, 1], [-1, 1, -1, 1], [-1, 1, 1, -1], [1, 1, 1, 1]]

/-- The coordinate `j` of the weight of `vᵢ`, multiplied by 2. -/
def wt (i j : ℕ) : ℤ := (wtData.getD i []).getD j 0

/-- A linear function that is positive on the positive roots. -/
def ht (w : ℕ → ℤ) : ℤ := 262144 * w 0 + 4096 * w 1 + 64 * w 2 + w 3

/-- The height of the sum of the weights of `vₚ` and `v_q`. -/
def ht2 (p q : ℕ) : ℤ := ht fun j => wt p j + wt q j

/-- The sum of the weights of `vₚ` and `v_q` is zero. -/
def isOpp (p q : ℕ) : Bool := allB 4 fun j => wt p j + wt q j == 0

/-- `36 δ(vₚ, v_q) v_k`. -/
def deltaC (p q k : ℕ) : Comb := mulLeft p (prod q k) ++ (Comb.scale (-1) (mulLeft q (prod p k)) ++
  [(p, 12 * gram q k), (q, -12 * gram p k)])

/-- The operator `Hⱼ` is `c δ(vₚ, v_q)` for the triple `(p, q, c)` in the list. -/
def cartanData : List (ℕ × ℕ × ℤ) := [(2, 9, 2), (3, 6, -2), (4, 7, -2), (5, 8, -2)]

/-- The list of the roots of `F₄` and zero, multiplied by 2: sums of squares are `8`, `4` or
`0`. -/
def isRootOrZero (w : ℕ → ℤ) : Bool :=
  let n := w 0 * w 0 + w 1 * w 1 + w 2 * w 2 + w 3 * w 3
  let even := allB 4 fun j => w j % 2 == 0
  let odd := allB 4 fun j => w j % 2 == 1
  bif even then n == 8 || n == 4 || n == 0 else odd && n == 4

/-- Twice the Weyl vector is `(11, 5, 3, 1)`. -/
def weylVec (j : ℕ) : ℤ := [11, 5, 3, 1].getD j 0

/-- The combination of the `Hⱼ` that is `4 δ(l, l')`, if the weights in `l` and `l'` are opposite to
each other. -/
def cart (l l' : Comb) : Comb := l.flatMap fun x => l'.flatMap fun y =>
  (List.range 4).map fun j => (j, x.2 * y.2 * gram x.1 y.1 * wt x.1 j)

/-- All weights in `l` are opposite to all weights in `l'`, apart from terms with the
coefficient `0`. -/
def oppAll (l l' : Comb) : Bool :=
  l.all fun x => l'.all fun y => x.2 * y.2 == 0 || isOpp x.1 y.1

/-- `108 δ(vₚ, v_q) v^m` for the dual basis `v^m`. -/
def deltaD (p q m : ℕ) : Comb := (dual m).bind (deltaC p q)

/-- The commutator `[δ(vₚ, v_q), δ(vᵖ, v^q)]`, multiplied by 1296. -/
def commC (p q : ℕ) : Comb := cart (deltaD p q p) (dual q) ++ cart (dual p) (deltaD p q q)

/-! ### The checks -/

lemma cartan_check : allB 4 fun j => allB 26 fun k =>
    let t := cartanData.getD j (0, 0, 0)
    Comb.same (Comb.scale t.2.2 (deltaC t.1 t.2.1 k)) [(k, 18 * wt k j)] := by
  decide +kernel

lemma opp_check : allB 26 fun p => allB 26 fun q => bif isOpp p q then
    (allB 26 fun k => Comb.same (Comb.scale 2 (deltaC p q k)) [(k, 9 * gram p q *
      (wt p 0 * wt k 0 + wt p 1 * wt k 1 + wt p 2 * wt k 2 + wt p 3 * wt k 3))]) else true := by
  decide +kernel

lemma root_check : allB 26 fun p => allB 26 fun q =>
    bif Nat.blt p q && !isRootOrZero (fun j => wt p j + wt q j) then
      (allB 26 fun k => Comb.isZero (deltaC p q k)) else true := by
  decide +kernel

lemma ht_check : allB 26 fun p => allB 26 fun q => bif ht2 p q == 0 then isOpp p q else true := by
  decide +kernel

lemma dual_wt_check : allB 26 fun p => (dual p).all fun x => isOpp p x.1 && Nat.blt x.1 26 := by
  decide +kernel

lemma comm_check : allB 26 fun p => allB 26 fun q => bif decide (0 < ht2 p q) then
    oppAll (deltaD p q p) (dual q) && oppAll (dual p) (deltaD p q q) else true := by
  decide +kernel

lemma weyl_check : allB 4 fun j => Comb.coef (total 26 fun p => total 26 fun q =>
    bif decide (0 < ht2 p q) then commC p q else []) j == -1944 * weylVec j := by
  decide +kernel

/-- The sum of `f 0, …, f (n - 1)`. -/
def sumZ (n : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range n).map f).sum

lemma dual_opp_check : allB 26 fun p => allB 26 fun q =>
    bif isOpp p q then oppAll (dual p) (dual q) else true := by
  decide +kernel

lemma zero_check : allB 4 fun i => allB 4 fun j => sumZ 26 (fun p => sumZ 26 fun q =>
    bif isOpp p q then gram p q * wt p i * Comb.coef (cart (dual p) (dual q)) j else 0) ==
      bif i == j then -216 else 0 := by
  decide +kernel

end AlbertModules
