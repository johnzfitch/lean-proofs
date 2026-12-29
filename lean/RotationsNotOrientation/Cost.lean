/-
"Rotation Maps and Copying", the paragraph after Proposition 3.5: the operation counts `2.145M` and
`2.146M` per query.

The paper describes the algorithm in words. Here the count is written out for it: for a query and
full windows of `w₁` first keys and `w₂` second keys,
  * `op(q_i, k_j)` is formed once per first key, at the cost `op`;
  * every pair of keys takes one dot product of length `d` (`d` multiplications and `d` additions);
  * the value path `∑_j v_j ⊙ ∑_l P_{ijl} v'_l` takes `2d` operations for every pair (scale `v'_l`
    and add) and `2d` for every first key (multiply by `v_j` and add).

For the determinant `op` is a cross product on every chunk of three coordinates, `6` multiplications
and `3` subtractions; for the Hadamard form it is `d` multiplications. The windows are
`(w₁, w₂) = (256, 32)`, from Section 2. The softmax is not counted, as in the paper.
-/
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic

namespace RotationsNotOrientation

/-- The operations for `op(q, k)` with the determinant on chunks of three: `9` per chunk. -/
def detOpCost (d : ℕ) : ℕ := 9 * (d / 3)

/-- The operations for `op(q, k)` with the Hadamard form: one multiplication per coordinate. -/
def hadOpCost (d : ℕ) : ℕ := d

/-- The operations of the logit path for one query: `op(q, k_j)` for every first key and a dot
product of length `d` for every pair of keys. -/
def logitCost (w₁ w₂ d op : ℕ) : ℕ := w₁ * op + w₁ * w₂ * (2 * d)

/-- The operations of the value path `∑_j v_j ⊙ ∑_l P_{ijl} v'_l` for one query. -/
def valueCost (w₁ w₂ d : ℕ) : ℕ := w₁ * w₂ * (2 * d) + w₁ * (2 * d)

/-- The operations per query. -/
def queryCost (w₁ w₂ d op : ℕ) : ℕ := logitCost w₁ w₂ d op + valueCost w₁ w₂ d

/-- **After Proposition 3.5**, the counts: a determinant head of width `63` costs `2 145 024`
operations per query and a Hadamard head of width `64` costs `2 146 304`. The third count,
`3 521 280` for a Hadamard head of the containment width `105`, is not in the paper. -/
theorem queryCost_values :
    queryCost 256 32 63 (detOpCost 63) = 2145024 ∧
      queryCost 256 32 64 (hadOpCost 64) = 2146304 ∧
      queryCost 256 32 105 (hadOpCost 105) = 3521280 := by decide

/-- The two counts of the paper, `2.145M` and `2.146M`, are the values rounded to three decimals. -/
theorem queryCost_rounded :
    |(queryCost 256 32 63 (detOpCost 63) : ℝ) / 10 ^ 6 - 2.145| < 0.0005 ∧
      |(queryCost 256 32 64 (hadOpCost 64) : ℝ) / 10 ^ 6 - 2.146| < 0.0005 := by
  rw [queryCost_values.1, queryCost_values.2.1]
  constructor <;> rw [abs_lt] <;> constructor <;> norm_num

end RotationsNotOrientation
