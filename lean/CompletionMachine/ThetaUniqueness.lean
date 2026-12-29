/-
A periodic odd sequence is determined by its unary theta series.
Extract the least nonzero term on the positive imaginary axis.
-/
import CompletionMachine.ThetaLaw
import Mathlib.Analysis.Normed.Group.Tannery

namespace CompletionMachine
open Complex Filter Topology
noncomputable section

private lemma first_exponential {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖)
    {b : ℕ → ℝ} (hb : StrictMono b)
    (hz : ∀ t : ℝ, 0 ≤ t → ∑' n, a n * (Real.exp (-b n * t) : ℂ) = 0) :
    ∀ n, a n = 0 := by
  classical
  by_contra! h
  let k := Nat.find h
  have hk : a k ≠ 0 := Nat.find_spec h
  have he (n : ℕ) (hn : n < k) : a n = 0 := not_ne_iff.mp (Nat.find_min h hn)
  let F (t : ℝ) (n : ℕ) := a n * (Real.exp ((b k - b n) * t) : ℂ)
  have ht : Tendsto (fun t => ∑' n, F t n) atTop (𝓝 (a k)) := by
    have key := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := F) (g := fun n => if n = k then a k else 0) ha ?_ ?_
    · rwa [tsum_ite_eq] at key
    · intro n
      rcases lt_trichotomy n k with hn | rfl | hn
      · simp [F, he n hn, hn.ne]
      · simp [F]
      have hl : Tendsto (fun t : ℝ => Real.exp ((b k - b n) * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr (hb hn)))
      simpa [F, hn.ne'] using (continuous_ofReal.continuousAt.tendsto.comp hl).const_mul (a n)
    · filter_upwards [eventually_ge_atTop 0] with t ht n
      rcases lt_or_ge n k with hn | hn
      · simp [F, he n hn]
      unfold F; rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hb.monotone hn)) ht))
  apply hk
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  calc
    _ = (∑' n, a n * (Real.exp (-b n * t) : ℂ)) * Real.exp (b k * t) := by rw [hz t ht, zero_mul]
    _ = _ := by
      rw [← tsum_mul_right]
      refine tsum_congr fun n => ?_
      unfold F; rw [mul_assoc, ← ofReal_mul, ← Real.exp_add]
      ring_nf

/-- Injectivity on odd functions on a finite cyclic group. -/
theorem unaryTheta_zero_iff {q : ℕ} [NeZero q] (A : ZMod q → ℂ) (ho : Function.Odd A) :
    (∀ z : UpperHalfPlane, unaryTheta (fun n => A n) z = 0) ↔ A = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; simp [unaryTheta]⟩
  have hod (n : ℤ) : A (-n : ℤ) = -A n := by rw [Int.cast_neg, ho]
  obtain ⟨C,hC⟩ := Set.finite_range (fun n => ‖A n‖) |>.bddAbove
  have hA (n : ℤ) : ‖A n‖ ≤ C := hC (Set.mem_range_self _)
  let a (n : ℕ) := ((n + 1 : ℤ) : ℂ) * A (n + 1 : ℤ) * qSq (n + 1) I
  let b (n : ℕ) := 2 * Real.pi * ((n : ℝ) + 1) ^ 2
  have hs : Summable fun n => ‖a n‖ := (summable_theta_term (χ := fun n => A n)
    hA (show 0 < I.im by simp)).norm
  have hb : StrictMono b := by
    intro m n hmn
    unfold b
    gcongr
  have ha : ∀ n, a n = 0 := by
    apply first_exponential hs hb
    intro t ht
    have hi : 0 < (I + t * I).im := by simp; linarith
    have he := h ⟨_, hi⟩
    change unaryTheta (fun n => A n) (I + t * I) = 0 at he
    rw [unaryTheta_eq hod hA hi, mul_eq_zero] at he
    refine Eq.trans (tsum_congr fun n => ?_) (he.resolve_left two_ne_zero)
    rw [qSq_ray]
    simp only [a, b, Int.cast_add, Int.cast_natCast, Int.cast_one, neg_mul, mul_assoc]
  funext x
  have hh : ∀ n : ℕ, A (n + 1 : ℤ) = 0 := fun n =>
    (mul_eq_zero.mp ((mul_eq_zero.mp (ha n)).resolve_right (exp_ne_zero _))).resolve_left
      (by exact_mod_cast (show (n : ℤ) + 1 ≠ 0 by omega))
  simpa using hh (x - 1).val

end
end CompletionMachine
