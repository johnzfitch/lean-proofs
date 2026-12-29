/-
"Every Context Casts a Shadow", the text after Theorem 5.9, and "Mock Modular Forms and the
Geometry of Forgetting: Classical Foundations", the text after Theorem 5.13: for `k = 3/2` and
`λ = 0.1` the resolution thresholds are `L*_0, …, L*_3 ≈ 0.28, 2.36, 4.59, 6.82`.

`L*_n(λ)` is the smallest length `L` with `F_n ≥ 1/2` (`EichlerKernel.Lstar`), so it lies between
`L₁` and `L₂` if `σ_n(L₁) < λ ≤ σ_n(L₂)`. The two lengths are `0.005` below and above the printed
number.

"Shadow KV", Section 3, the text before the table for `λ = 1`: direction, the mode 1, is resolved
from `L ≈ 10.3` on.
-/
import EichlerKernel.Thresholds
import KernelCertificates.Data.Pt1025Bounds
import KernelCertificates.Data.Pt1035Bounds
import KernelCertificates.Data.ThresholdShort
import KernelCertificates.Data.ThresholdTwo
import KernelCertificates.Data.ThresholdThree
import KernelCertificates.Fidelity

namespace KernelCertificates

open EichlerKernel Set

/-- The threshold lies between `L₁` and `L₂` if `σ_n(L₁) < λ ≤ σ_n(L₂)`. -/
lemma Lstar_mem {k lam L₁ L₂ : ℝ} (hk : 0 < k) (hl : 0 < lam) {n : ℕ} (h1 : 0 < L₁)
    (h2 : 0 < L₂) (a : sigma k 0 0 L₁ n < lam) (b : lam ≤ sigma k 0 0 L₂ n) :
    L₁ < Lstar k lam n ∧ Lstar k lam n ≤ L₂ := by
  have hs : sigma k 0 0 L₂ n < symb k 0 := sigma_lt_symb hk h2 n
  obtain ⟨-, -, h⟩ := Lstar_spec hk hl (b.trans_lt hs) n
  constructor
  · by_contra! h3
    have := (half_le_fid (sigma_pos hk h1 0 n) hl).1 ((h L₁ h1).2 h3)
    linarith
  · exact (h L₂ h2).1 ((half_le_fid (sigma_pos hk h2 0 n) hl).2 b)

/-- **The resolution thresholds** at `k = 3/2`, `λ = 0.1`: `L*_0, …, L*_3` are
`0.28, 2.36, 4.59, 6.82` to two decimals. -/
theorem thresholds :
    |Lstar (3 / 2) 0.1 0 - 0.28| ≤ 0.005 ∧ |Lstar (3 / 2) 0.1 1 - 2.36| ≤ 0.005 ∧
    |Lstar (3 / 2) 0.1 2 - 4.59| ≤ 0.005 ∧ |Lstar (3 / 2) 0.1 3 - 6.82| ≤ 0.005 := by
  have hk : (0 : ℝ) < 3 / 2 := by norm_num
  have hl : (0 : ℝ) < 0.1 := by norm_num
  have a := Lstar_mem (n := 0) hk hl (by norm_num) (by norm_num)
    (sigma_thr0275.2.trans_lt (by norm_num)) (le_trans (by norm_num) sigma_thr0285.1)
  have b := Lstar_mem (n := 1) hk hl (by norm_num) (by norm_num)
    (sigma_thr2355.2.2.trans_lt (by norm_num)) (le_trans (by norm_num) sigma_thr2365.2.1)
  have c := Lstar_mem (n := 2) hk hl (by norm_num) (by norm_num)
    (sigma_thr4585.2.2.2.trans_lt (by norm_num)) (le_trans (by norm_num) sigma_thr4595.2.2.1)
  have d := Lstar_mem (n := 3) hk hl (by norm_num) (by norm_num)
    (sigma_thr6815.2.2.2.2.trans_lt (by norm_num)) (le_trans (by norm_num) sigma_thr6825.2.2.2.1)
  norm_num at a b c d ⊢
  exact ⟨abs_le.2 ⟨by linarith [a.1], by linarith [a.2]⟩,
    abs_le.2 ⟨by linarith [b.1], by linarith [b.2]⟩,
    abs_le.2 ⟨by linarith [c.1], by linarith [c.2]⟩,
    abs_le.2 ⟨by linarith [d.1], by linarith [d.2]⟩⟩

/-- **Extreme compression**, `λ = 1`: the mode 1 crosses `F_1 = 1/2` at `L = 10.3`, to one
decimal. -/
theorem threshold_direction : |Lstar (3 / 2) 1 1 - 10.3| ≤ 0.05 := by
  have a := Lstar_mem (n := 1) (by norm_num) one_pos (by norm_num) (by norm_num)
    (sigma_pt1025.2.2.trans_lt (by norm_num)) (le_trans (by norm_num) sigma_pt1035.2.1)
  norm_num at a ⊢
  exact abs_le.2 ⟨by linarith [a.1], by linarith [a.2]⟩

/-- The three gaps `L*_{n+1} - L*_n` between the first four thresholds at `k = 3/2`, `λ = 0.1` lie
within `0.01` of `2.08`, `2.23` and `2.23`. The paper prints `2.23` for the limit of the average
gap, which is `π/ξ_λ`; this value of the limit is not proved here. -/
theorem threshold_gaps :
    |Lstar (3 / 2) 0.1 1 - Lstar (3 / 2) 0.1 0 - 2.08| ≤ 0.01 ∧
    |Lstar (3 / 2) 0.1 2 - Lstar (3 / 2) 0.1 1 - 2.23| ≤ 0.01 ∧
    |Lstar (3 / 2) 0.1 3 - Lstar (3 / 2) 0.1 2 - 2.23| ≤ 0.01 := by
  obtain ⟨a, b, c, d⟩ := thresholds
  rw [abs_le] at a b c d
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
    abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **The number of resolved modes between the thresholds**, at `k = 3/2`, `λ = 0.1`: one for
`0.285 ≤ L < 2.355`, two for `2.365 ≤ L < 4.585`, three for `4.595 ≤ L < 6.815`. In particular a
history with `L ≈ 2` resolves a single band (the remark on the two axes of memory quality after
Table 1). -/
theorem resolved_bands (L : ℝ) :
    (L ∈ Ico 0.285 2.355 → ∀ n, 1 / 2 ≤ ptFid L 0.1 n ↔ n < 1) ∧
    (L ∈ Ico 2.365 4.585 → ∀ n, 1 / 2 ≤ ptFid L 0.1 n ↔ n < 2) ∧
    (L ∈ Ico 4.595 6.815 → ∀ n, 1 / 2 ≤ ptFid L 0.1 n ↔ n < 3) := by
  have hk : (0 : ℝ) < 3 / 2 := by norm_num
  have hl : (0 : ℝ) < 0.1 := by norm_num
  have hs : (0.1 : ℝ) < symb (3 / 2) 0 :=
    (lt_of_lt_of_le (by norm_num) sigma_thr0285.1).trans
      (sigma_lt_symb hk (by norm_num : (0 : ℝ) < 0.285) 0)
  have key : ∀ N : ℕ, 0 < L → (∀ n < N, Lstar (3 / 2) 0.1 n ≤ L) → L < Lstar (3 / 2) 0.1 N →
      ∀ n, 1 / 2 ≤ ptFid L 0.1 n ↔ n < N := by
    intro N hL h1 h2 n
    rw [ptFid, (Lstar_spec hk hl hs n).2.2 L hL]
    refine ⟨fun h => ?_, h1 n⟩
    by_contra! hn
    exact absurd h (not_le.2 (h2.trans_le ((Lstar_strictMono hk hl hs).monotone hn)))
  obtain ⟨a, b, c, d⟩ := thresholds
  rw [abs_le] at a b c d
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · refine key 1 (by linarith [h.1]) (fun n hn => ?_) (by linarith [h.2, b.1])
    interval_cases n
    linarith [h.1, a.2]
  · refine key 2 (by linarith [h.1]) (fun n hn => ?_) (by linarith [h.2, c.1])
    interval_cases n
    exacts [by linarith [h.1, a.2], by linarith [h.1, b.2]]
  · refine key 3 (by linarith [h.1]) (fun n hn => ?_) (by linarith [h.2, d.1])
    interval_cases n
    exacts [by linarith [h.1, a.2], by linarith [h.1, b.2], by linarith [h.1, c.2]]

end KernelCertificates
