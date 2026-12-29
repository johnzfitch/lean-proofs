/-
The table of the root vectors of `RootVectors.lean`, with the integer computations that they need.

`rootTab` lists for each of the 24 positive roots `α` of `F₄` two numbers `p, q` with
`wt p + wt q = α`. The checks say that every pair of indices with a positive root as weight is one
of these pairs up to a factor in `δ(vₚ, v_q)`, and compute the commutator of `δ(vₚ, v_q)` with the
same expression in the opposite basis vectors.
-/
import AlbertModules.WeightTable

namespace AlbertModules

/-! ### The table of the root vectors -/

/-- For each positive root `α` the entry `(p, q, c, k, l, d)`: `wt p + wt q = α`, the commutator of
`δ(vₚ, v_q)` with its opposite is `c/144 ∑ αⱼ Hⱼ`, and `d/36` is the coefficient of `v_l` in
`δ(vₚ, v_q) v_k`. -/
def rootTab : List (ℕ × ℕ × ℤ × ℕ × ℕ × ℤ) :=
  [(14, 19, -9, 0, 2, 9), (10, 19, 9, 0, 3, -9), (10, 20, 9, 0, 4, -9), (10, 21, 9, 0, 5, -9),
    (2, 10, -9, 0, 25, 9), (2, 24, 9, 0, 16, -18), (2, 23, 9, 0, 15, -18), (2, 11, 9, 0, 19, -9),
    (2, 22, 9, 0, 14, -18), (2, 12, 9, 0, 20, -9), (2, 13, 9, 0, 21, -9), (2, 18, -9, 0, 17, 18),
    (2, 3, 18, 6, 2, -18), (2, 6, 18, 3, 2, -18), (2, 4, 18, 7, 2, -18), (2, 7, 18, 4, 2, -18),
    (2, 5, 18, 8, 2, -18), (2, 8, 18, 5, 2, -18), (3, 4, -18, 6, 4, 18), (3, 7, -18, 4, 3, -18),
    (3, 5, -18, 6, 5, 18), (3, 8, -18, 5, 3, -18), (4, 5, -18, 7, 5, 18), (4, 8, -18, 5, 4, -18)]

/-- The entry of a root. -/
def rootE' (i : ℕ) : ℕ × ℕ × ℤ × ℕ × ℕ × ℤ := rootTab.getD i (0, 0, 0, 0, 0, 0)

/-- The first index of the root vector `E_α`. -/
def rp (i : ℕ) : ℕ := (rootE' i).1

/-- The second index of the root vector `E_α`. -/
def rq (i : ℕ) : ℕ := (rootE' i).2.1

/-- The factor in the commutator of a root vector with its opposite. -/
def rc (i : ℕ) : ℤ := (rootE' i).2.2.1

/-- `36 δ(vₚ, v_q) v_k` and `36 δ(v_r, v_s) v_k` are proportional for the given factors. -/
def propC (p q r s : ℕ) (a c : ℤ) : Bool := allB 26 fun k =>
  Comb.same (Comb.scale a (deltaC p q k)) (Comb.scale c (deltaC r s k))

/-- The weight of the pair `(p, q)` is the root `i`. -/
def isRootNo (p q i : ℕ) : Bool := allB 4 fun j => wt p j + wt q j == wt (rp i) j + wt (rq i) j

lemma root_prop_check : allB 24 fun i => allB 26 fun p => allB 26 fun q =>
    bif Nat.blt p q && isRootNo p q i then propC p q (rp i) (rq i) (rootE' i).2.2.2.2.2
      (Comb.coef (deltaC p q (rootE' i).2.2.2.1) (rootE' i).2.2.2.2.1) else true := by
  decide +kernel

lemma root_exists_check : allB 26 fun p => allB 26 fun q =>
    bif decide (0 < ht2 p q) && isRootOrZero (fun j => wt p j + wt q j) then
      (List.range 24).any fun i => isRootNo p q i else true := by
  decide +kernel

lemma root_comm_check : allB 24 fun i =>
    oppAll (deltaC (rp i) (rq i) (opp (rp i))) [(opp (rq i), 1)] &&
    oppAll [(opp (rp i), 1)] (deltaC (rp i) (rq i) (opp (rq i))) &&
    allB 4 fun j => Comb.coef (cart (deltaC (rp i) (rq i) (opp (rp i))) [(opp (rq i), 1)] ++
      cart [(opp (rp i), 1)] (deltaC (rp i) (rq i) (opp (rq i)))) j ==
        rc i * (wt (rp i) j + wt (rq i) j) := by
  decide +kernel

lemma root_range_check : allB 24 fun i => Nat.blt (rp i) 26 && (Nat.blt (rq i) 26 &&
    (!(rc i == 0) && (!((rootE' i).2.2.2.2.2 == 0) && decide (0 < ht2 (rp i) (rq i))))) := by
  decide +kernel

lemma opp_wt_check : allB 26 fun i => allB 4 fun j => wt (opp i) j == -wt i j := by decide +kernel

end AlbertModules
