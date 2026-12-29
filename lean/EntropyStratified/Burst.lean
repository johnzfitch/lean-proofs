/-
"Entropy-Stratified Filesystem Reconstruction", Section 2.3: the gap sequence and the bursts of
Definition 2.9. The definition cuts the collection into pieces: every file lies in one burst.
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Rat.Floor

namespace EntropyStratified

/-- Definition 2.9, the gap `Δ_i = off(f_{i+1}) - off(f_i) - ⌈size(f_i) / s⌉` between file `i` and
the next one, in sectors. The files are numbered in the order of their sector offsets, and `s` is
the size of a sector. -/
def gap (off size : ℕ → ℕ) (s i : ℕ) : ℤ := off (i + 1) - off i - ⌈(size i : ℚ) / s⌉

/-- The files `a, …, b` among the files `0, …, n - 1` form a run: no gap between two neighbours
exceeds the threshold `θ`. -/
structure IsRun (Δ : ℕ → ℤ) (θ : ℤ) (n a b : ℕ) : Prop where
  le : a ≤ b
  lt : b < n
  gap_le : ∀ i, a ≤ i → i < b → Δ i ≤ θ

/-- Definition 2.9: a burst is a maximal run. -/
structure IsBurst (Δ : ℕ → ℤ) (θ : ℤ) (n a b : ℕ) : Prop where
  run : IsRun Δ θ n a b
  maximal : ∀ a' b', IsRun Δ θ n a' b' → a' ≤ a → b ≤ b' → a' = a ∧ b' = b

variable {Δ : ℕ → ℤ} {θ : ℤ} {n : ℕ}

/-- Two runs that share a file join to one run. -/
lemma IsRun.union {a b a' b' i : ℕ} (h : IsRun Δ θ n a b) (h' : IsRun Δ θ n a' b') (h1 : a ≤ i)
    (h2 : i ≤ b) (h1' : a' ≤ i) (h2' : i ≤ b') : IsRun Δ θ n (min a a') (max b b') := by
  refine ⟨by omega, max_lt h.lt h'.lt, fun j hj hj' => ?_⟩
  by_cases hab : a ≤ j ∧ j < b
  · exact h.gap_le j hab.1 hab.2
  · exact h'.gap_le j (by omega) (by omega)

/-- The bursts cut the collection into consecutive pieces: every file lies in exactly one burst. -/
theorem existsUnique_burst {i : ℕ} (hi : i < n) :
    ∃! p : ℕ × ℕ, IsBurst Δ θ n p.1 p.2 ∧ p.1 ≤ i ∧ i ≤ p.2 := by
  classical
  have hi0 : IsRun Δ θ n i i := ⟨le_rfl, hi, fun j h1 h2 => absurd h1 (not_le.2 h2)⟩
  -- the burst goes from the least start to the greatest end of a run that contains `i`
  let A := fun a => a ≤ i ∧ IsRun Δ θ n a i
  let B := fun b => i ≤ b ∧ IsRun Δ θ n i b
  have hA : ∃ a, A a := ⟨i, le_rfl, hi0⟩
  have hB := Nat.findGreatest_spec (P := B) hi.le ⟨le_rfl, hi0⟩
  have key : ∀ a b, IsRun Δ θ n a b → a ≤ i → i ≤ b →
      Nat.find hA ≤ a ∧ b ≤ Nat.findGreatest B n := fun a b h h1 h2 =>
    ⟨Nat.find_min' hA ⟨h1, h1, hi, fun j hj hj' => h.gap_le j hj (hj'.trans_le h2)⟩,
      Nat.le_findGreatest h.lt.le ⟨h2, h2, h.lt, fun j hj hj' => h.gap_le j (h1.trans hj) hj'⟩⟩
  have hr : IsRun Δ θ n (Nat.find hA) (Nat.findGreatest B n) := by
    have := (Nat.find_spec hA).2.union hB.2 (Nat.find_spec hA).1 le_rfl le_rfl hB.1
    rwa [min_eq_left (Nat.find_spec hA).1, max_eq_right hB.1] at this
  refine ⟨(Nat.find hA, Nat.findGreatest B n), ⟨⟨hr, fun a' b' h h1 h2 => ?_⟩,
    (Nat.find_spec hA).1, hB.1⟩, ?_⟩
  · have := key a' b' h (h1.trans (Nat.find_spec hA).1) (hB.1.trans h2)
    omega
  · rintro ⟨a, b⟩ ⟨h, h1, h2⟩
    have h3 := key a b h.run h1 h2
    have h4 := h.maximal _ _ hr h3.1 h3.2
    exact Prod.ext h4.1.symm h4.2.symm

end EntropyStratified
