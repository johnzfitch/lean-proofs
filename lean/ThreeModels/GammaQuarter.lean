/-
"Three Models, One Forcing", Theorem 7.1: a numerical enclosure of `Γ(1/4)`, needed for the
decimals of `Δ_{3/2}(0)`.

Euler's product gives `Γ(1/4)⁴ = lim n Q(n)` with the rational numbers
`Q(n) = (n!/∏_{j≤n}(1/4+j))⁴`. The corrected products `(w + b/w) Q(n)`, `w = n + 5/8`, have the
same limit. They decrease for `b = 5/128` and increase from `n = 5` on for `b = 77/2000`, so the
terms with `n = 5` are an upper and a lower bound.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

namespace ThreeModels

open Filter Topology

/-- `Q(n) = (n!/∏_{j=0}^n (1/4+j))⁴`. -/
noncomputable def eulerQ (n : ℕ) : ℝ :=
  ((n.factorial : ℝ) / ∏ j ∈ Finset.range (n + 1), (1 / 4 + (j : ℝ))) ^ 4

lemma eulerQ_pos (n : ℕ) : 0 < eulerQ n := by
  have : 0 < ∏ j ∈ Finset.range (n + 1), (1 / 4 + (j : ℝ)) :=
    Finset.prod_pos fun j _ => by positivity
  have h2 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  exact pow_pos (div_pos h2 this) 4

lemma eulerQ_succ (n : ℕ) :
    eulerQ (n + 1) = eulerQ n * (((n : ℝ) + 1) / (n + 5 / 4)) ^ 4 := by
  have : ∏ j ∈ Finset.range (n + 1), (1 / 4 + (j : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun j _ => by positivity).ne'
  have h2 : (n : ℝ) + 5 / 4 ≠ 0 := by positivity
  rw [eulerQ, eulerQ, ← mul_pow, Finset.prod_range_succ _ (n + 1), Nat.factorial_succ]
  congr 1
  push_cast
  rw [show (1 / 4 + ((n : ℝ) + 1)) = n + 5 / 4 by ring]
  field_simp

/-- The corrected factor `w + b/w`, `w = n + 5/8`. -/
noncomputable def corr (b : ℝ) (n : ℕ) : ℝ := (n + 5 / 8) + b / (n + 5 / 8)

lemma tendsto_corr (b : ℝ) :
    Tendsto (fun n => corr b n * eulerQ n) atTop (𝓝 (Real.Gamma (1 / 4) ^ 4)) := by
  have h1 := (Real.GammaSeq_tendsto_Gamma (1 / 4)).pow 4
  have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ => (1 + 5 / 8 * (n : ℝ)⁻¹) +
      b * (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ / (1 + 5 / 8 * (n : ℝ)⁻¹))) atTop (𝓝 1) := by
    have h3 : Tendsto (fun n : ℕ => 1 + 5 / 8 * (n : ℝ)⁻¹) atTop (𝓝 (1 + 5 / 8 * 0)) :=
      (h0.const_mul _).const_add _
    have h4 := h3.add ((h0.const_mul b).mul (h0.div h3 (by norm_num)))
    simpa using h4
  have h3 := h2.mul h1
  rw [one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have h5 : Real.GammaSeq (1 / 4) n ^ 4 = n * eulerQ n := by
    rw [Real.GammaSeq, eulerQ, mul_div_assoc, mul_pow, h4]
  rw [h5, corr, ← mul_assoc]
  congr 1
  have h6 : (n : ℝ) + 5 / 8 ≠ 0 := by positivity
  have h7 : 1 + 5 / 8 * (n : ℝ)⁻¹ ≠ 0 := by positivity
  field_simp

lemma corr_sub (b : ℝ) (n : ℕ) :
    corr b n * eulerQ n - corr b (n + 1) * eulerQ (n + 1) =
      eulerQ n / ((n + 5 / 8) * (n + 13 / 8) * (n + 5 / 4) ^ 4 * 131072) *
      (2048 * (128 * b - 5) * n ^ 4 + 9216 * (128 * b - 5) * n ^ 3 +
        32 * (62656 * b - 2351) * n ^ 2 + 72 * (21184 * b - 731) * n +
        5 * (87616 * b - 2639)) := by
  have h1 : (n : ℝ) + 5 / 8 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 13 / 8 ≠ 0 := by positivity
  have h3 : (n : ℝ) + 5 / 4 ≠ 0 := by positivity
  rw [eulerQ_succ, corr, corr]
  push_cast
  rw [show ((n : ℝ) + 1 + 5 / 8) = n + 13 / 8 by ring]
  field_simp
  ring

/-- `Γ(1/4)⁴` lies between the two corrected Euler products with `n = 5`. -/
theorem Gamma_quarter_bounds :
    corr (77 / 2000) 5 * eulerQ 5 ≤ Real.Gamma (1 / 4) ^ 4 ∧
      Real.Gamma (1 / 4) ^ 4 ≤ corr (5 / 128) 5 * eulerQ 5 := by
  constructor
  · have hm : Monotone fun n => corr (77 / 2000) (n + 5) * eulerQ (n + 5) := by
      refine monotone_nat_of_le_succ fun n => ?_
      rw [← sub_nonpos, show n + 1 + 5 = (n + 5) + 1 by ring, corr_sub]
      refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg (eulerQ_pos _).le (by positivity)) ?_
      push_cast
      have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      nlinarith [pow_nonneg hn 2, pow_nonneg hn 3, pow_nonneg hn 4]
    exact hm.ge_of_tendsto ((tendsto_add_atTop_iff_nat 5).2 (tendsto_corr _)) 0
  · have hm : Antitone fun n => corr (5 / 128) n * eulerQ n := by
      refine antitone_nat_of_succ_le fun n => ?_
      rw [← sub_nonneg, corr_sub]
      refine mul_nonneg (div_nonneg (eulerQ_pos _).le (by positivity)) ?_
      have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      nlinarith [pow_nonneg hn 2]
    exact hm.le_of_tendsto (tendsto_corr _) 5

/-- `172.789 < Γ(1/4)⁴ < 172.794`. -/
theorem Gamma_quarter_num :
    172.789 < Real.Gamma (1 / 4) ^ 4 ∧ Real.Gamma (1 / 4) ^ 4 < 172.794 := by
  obtain ⟨h1, h2⟩ := Gamma_quarter_bounds
  constructor
  · refine lt_of_lt_of_le ?_ h1
    norm_num [corr, eulerQ, Finset.prod_range_succ, Nat.factorial]
  · refine lt_of_le_of_lt h2 ?_
    norm_num [corr, eulerQ, Finset.prod_range_succ, Nat.factorial]

end ThreeModels
