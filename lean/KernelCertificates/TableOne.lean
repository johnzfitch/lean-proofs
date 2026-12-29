/-
"Every Context Casts a Shadow", Table 1 (Section 5), and the same table in
"Mock Modular Forms and the Geometry of Forgetting: Classical Foundations", Section 5: the
fidelities `F_0, …, F_3` at `k = 3/2`, `λ = 0.1`, and the number of resolved bands. All rows are
proved to the two decimals that are printed. At the end are the numbers in the text of the papers
for the same `k` and `λ`: the gap `F_0 - F_1`, and `F_0`, `F_1` to three decimals for a history that
goes back to recency `1/100`.

The table prints `L` and `e^L`, both rounded. For the rows 1, 3 and 4 the numbers are the same for
both readings, and they are proved for all `L` in between: from `0.69` to `log 2`, from `4.605` to
`4.61`, which contains `log 100`, and from `log 1000` to `6.91`. The second row is for `L = 2.66`;
there `e^L = 14.3`.
-/
import KernelCertificates.Data.Pt069
import KernelCertificates.Data.PtLogTwo
import KernelCertificates.Data.Pt266
import KernelCertificates.Data.PtLogHundred
import KernelCertificates.Data.Pt4605
import KernelCertificates.Data.Pt461
import KernelCertificates.Data.PtLogThousand
import KernelCertificates.Data.Pt691
import KernelCertificates.Data.ThresholdTwo
import KernelCertificates.Data.ThresholdThree
import KernelCertificates.Fidelity

namespace KernelCertificates

open EichlerKernel Set

/-- **Table 1, row 1**: `L = 0.69`, `e^L = 2`, the fidelities `0.71, 0.03, 0.00, 0.00`, one
resolved band. The row holds for `0.69 ≤ L ≤ log 2`. -/
theorem table_one_two {L : ℝ} (hL : L ∈ Icc 0.69 (Real.log 2)) :
    IsRow L 0.1 ![0.71, 0.03, 0, 0] 0.005 1 := by
  obtain ⟨a0, a1, a2, a3⟩ := sigma_pt069
  obtain ⟨b0, b1, b2, b3⟩ := sigma_ptLogTwo
  refine isRow_of_bounds (lo := ![0.2404231, 0.0034944, 0, 0])
    (hi := ![0.2414882, 0.0035413, 0.0000348, 0.0000004]) (by norm_num) hL (by norm_num) ?_ ?_ ?_
    ?_ (fun n hn => ?_) (b1.2.trans_lt (by norm_num))
  · intro i; fin_cases i <;> norm_num
  · intro i
    fin_cases i
    exacts [a0.1, a1.1, le_trans (by norm_num) a2.1, le_trans (by norm_num) a3.1]
  · intro i; fin_cases i; exacts [b0.2, b1.2, b2.2, b3.2]
  · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
  · interval_cases n; exact le_trans (by norm_num) a0.1

/-- **Table 1, row 2**: `L = 2.66`, the fidelities `0.89, 0.57, 0.13, 0.02`, two resolved
bands. -/
theorem table_one_fourteen : IsRow 2.66 0.1 ![0.89, 0.57, 0.13, 0.02] 0.005 2 := by
  obtain ⟨a0, a1, a2, a3⟩ := sigma_pt266
  refine isRow_of_bounds (lo := ![0.7913831, 0.1317928, 0.0154735, 0.0016232])
    (hi := ![0.7913832, 0.1317929, 0.0154736, 0.0016233]) (L₁ := 2.66) (L₂ := 2.66) (by norm_num)
    ⟨le_rfl, le_rfl⟩ (by norm_num) ?_ ?_ ?_ ?_ (fun n hn => ?_) (a2.2.trans_lt (by norm_num))
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i; exacts [a0.1, a1.1, a2.1, a3.1]
  · intro i; fin_cases i; exacts [a0.2, a1.2, a2.2, a3.2]
  · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
  · interval_cases n; exacts [le_trans (by norm_num) a0.1, le_trans (by norm_num) a1.1]

/-- **Table 1, row 3**: `L = 4.61`, `e^L = 100`, the fidelities `0.92, 0.79, 0.50, 0.19`, three
resolved bands. The row holds for `4.605 ≤ L ≤ 4.61`. -/
theorem table_one_hundred {L : ℝ} (hL : L ∈ Icc 4.605 4.61) :
    IsRow L 0.1 ![0.92, 0.79, 0.50, 0.19] 0.005 3 := by
  obtain ⟨a0, a1, a2, a3, -⟩ := sigma_pt4605
  obtain ⟨b0, b1, b2, b3, -⟩ := sigma_pt461
  refine isRow_of_bounds (lo := ![1.1103839, 0.3867556, 0.1009023, 0.0234835])
    (hi := ![1.1109938, 0.3874471, 0.1012233, 0.0235917]) (by norm_num) hL (by norm_num) ?_ ?_ ?_
    ?_ (fun n hn => ?_) (b3.2.trans_lt (by norm_num))
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i; exacts [a0.1, a1.1, a2.1, a3.1]
  · intro i; fin_cases i; exacts [b0.2, b1.2, b2.2, b3.2]
  · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
  · interval_cases n
    exacts [le_trans (by norm_num) a0.1, le_trans (by norm_num) a1.1, le_trans (by norm_num) a2.1]

/-- **Table 1, row 4**: `L = 6.91`, `e^L = 1000`, the fidelities `0.93, 0.87, 0.74, 0.51`, four
resolved bands. The row holds for `log 1000 ≤ L ≤ 6.91`. -/
theorem table_one_thousand {L : ℝ} (hL : L ∈ Icc (Real.log 1000) 6.91) :
    IsRow L 0.1 ![0.93, 0.87, 0.74, 0.51] 0.005 4 := by
  obtain ⟨a0, a1, a2, a3⟩ := sigma_ptLogThousand
  obtain ⟨b0, b1, b2, b3, b4⟩ := sigma_pt691
  refine isRow_of_bounds (lo := ![1.3183476, 0.6833954, 0.2816754, 0.1040322])
    (hi := ![1.3185405, 0.6837011, 0.2819185, 0.1041909]) (Real.log_pos (by norm_num)) hL
    (by norm_num) ?_ ?_ ?_ ?_ (fun n hn => ?_) (b4.2.trans_lt (by norm_num))
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i; exacts [a0.1, a1.1, a2.1, a3.1]
  · intro i; fin_cases i; exacts [b0.2, b1.2, b2.2, b3.2]
  · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
  · interval_cases n
    exacts [le_trans (by norm_num) a0.1, le_trans (by norm_num) a1.1, le_trans (by norm_num) a2.1,
      le_trans (by norm_num) a3.1]

lemma log_two_ge : 0.69 ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le

lemma log_hundred_mem : Real.log 100 ∈ Icc (4.605 : ℝ) 4.61 := by
  refine ⟨?_, ptLogHundred_length.trans (by norm_num)⟩
  have h := Real.log_ten_eq
  have h2 := Real.log_two_gt_d9
  have h5 := Real.log_five_gt_d9
  rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.log_pow]
  push_cast
  linarith

lemma log_thousand_le : Real.log 1000 ≤ 6.91 := ptLogThousand_length.trans (by norm_num)

/-- **Table 1**, the four rows with `L` as printed. -/
theorem table_one :
    IsRow 0.69 0.1 ![0.71, 0.03, 0.00, 0.00] 0.005 1 ∧
    IsRow 2.66 0.1 ![0.89, 0.57, 0.13, 0.02] 0.005 2 ∧
    IsRow 4.61 0.1 ![0.92, 0.79, 0.50, 0.19] 0.005 3 ∧
    IsRow 6.91 0.1 ![0.93, 0.87, 0.74, 0.51] 0.005 4 := by
  have h := table_one_two ⟨le_rfl, log_two_ge⟩
  refine ⟨?_, table_one_fourteen, table_one_hundred ⟨by norm_num, le_rfl⟩,
    table_one_thousand ⟨log_thousand_le, le_rfl⟩⟩
  norm_num at h ⊢
  exact h

/-- **Table 1**, the rows 1, 3 and 4 with `L = log 2`, `L = log 100` and `L = log 1000`. -/
theorem table_one_log :
    IsRow (Real.log 2) 0.1 ![0.71, 0.03, 0, 0] 0.005 1 ∧
    IsRow (Real.log 100) 0.1 ![0.92, 0.79, 0.50, 0.19] 0.005 3 ∧
    IsRow (Real.log 1000) 0.1 ![0.93, 0.87, 0.74, 0.51] 0.005 4 :=
  ⟨table_one_two ⟨log_two_ge, le_rfl⟩, table_one_hundred log_hundred_mem,
    table_one_thousand ⟨le_rfl, log_thousand_le⟩⟩

/-- Bounds for one fidelity at all lengths between `L₁` and `L₂`. -/
lemma abs_ptFid_sub_le {L₁ L₂ L lam lo hi r d : ℝ} {n : ℕ} (h0 : 0 < L₁) (hL : L ∈ Icc L₁ L₂)
    (hl : 0 < lam) (hlo : 0 ≤ lo) (h1 : lo ≤ sigma (3 / 2) 0 0 L₁ n)
    (h2 : sigma (3 / 2) 0 0 L₂ n ≤ hi) (h3 : (r - d) * (lo + lam) ≤ lo)
    (h4 : hi ≤ (r + d) * (hi + lam)) : |ptFid L lam n - r| ≤ d :=
  abs_fid_sub_le hl hlo (h1.trans (sigma_mono_length h0 hL.1 n))
    ((sigma_mono_length (h0.trans_le hL.1) hL.2 n).trans h2) h3 h4

/-- **The gap `F_0 - F_1`** at `k = 3/2`, `λ = 0.1` (the text after Theorem 5.13 of the paper
"Classical Foundations"): it is `0.12` for `4.595 ≤ L ≤ 4.61`, so at `L = 4.6`, and `0.06` for
`6.825 ≤ L ≤ 6.91`, so at `L = 6.9`. The largest value `0.69`, which the paper gives at `L ≈ 0.9`,
is not proved. -/
theorem fidelity_gap {L : ℝ} :
    (L ∈ Icc 4.595 4.61 → |ptFid L 0.1 0 - ptFid L 0.1 1 - 0.12| ≤ 0.005) ∧
    (L ∈ Icc 6.825 6.91 → |ptFid L 0.1 0 - ptFid L 0.1 1 - 0.06| ≤ 0.005) := by
  obtain ⟨a0, a1, -⟩ := sigma_thr4595
  obtain ⟨b0, b1, -⟩ := sigma_pt461
  obtain ⟨c0, c1, -⟩ := sigma_thr6825
  obtain ⟨d0, d1, -⟩ := sigma_pt691
  constructor
  · intro hL
    have h0 := abs_ptFid_sub_le (r := 0.9174) (d := 0.0005) (by norm_num) hL (lam := 0.1)
      (by norm_num) (by norm_num) a0.1 b0.2 (by norm_num) (by norm_num)
    have h1 := abs_ptFid_sub_le (r := 0.7944) (d := 0.0005) (by norm_num) hL (lam := 0.1)
      (by norm_num) (by norm_num) a1.1 b1.2 (by norm_num) (by norm_num)
    rw [abs_le] at *
    norm_num at h0 h1 ⊢
    exact ⟨by linarith [h0.1, h1.2], by linarith [h0.2, h1.1]⟩
  · intro hL
    have h0 := abs_ptFid_sub_le (r := 0.9294) (d := 0.0005) (by norm_num) hL (lam := 0.1)
      (by norm_num) (by norm_num) c0.1 d0.2 (by norm_num) (by norm_num)
    have h1 := abs_ptFid_sub_le (r := 0.8716) (d := 0.001) (by norm_num) hL (lam := 0.1)
      (by norm_num) (by norm_num) c1.1 d1.2 (by norm_num) (by norm_num)
    rw [abs_le] at *
    norm_num at h0 h1 ⊢
    exact ⟨by linarith [h0.1, h1.2], by linarith [h0.2, h1.1]⟩

/-- **A history that goes back to recency `1/100`**, at `k = 3/2`, `λ = 0.1`: `F_0 = 0.917` and
`F_1 = 0.795`. The numbers are in "Ground-State Absoluteness", before Corollary 3.2, and `F_0` also
in "Shadow Tokens: proofs", Remark 4.2, and in "Classical Foundations", Remark 5.8. They hold for
`4.605 ≤ L ≤ 4.61`, and `L = log 100` lies in this interval (`log_hundred_mem`). -/
theorem example_history {L : ℝ} (hL : L ∈ Icc 4.605 4.61) :
    |ptFid L 0.1 0 - 0.917| ≤ 0.0005 ∧ |ptFid L 0.1 1 - 0.795| ≤ 0.0005 := by
  obtain ⟨a0, a1, -⟩ := sigma_pt4605
  obtain ⟨b0, b1, -⟩ := sigma_pt461
  exact ⟨abs_ptFid_sub_le (by norm_num) hL (by norm_num) (by norm_num) a0.1 b0.2 (by norm_num)
      (by norm_num),
    abs_ptFid_sub_le (by norm_num) hL (by norm_num) (by norm_num) a1.1 b1.2 (by norm_num)
      (by norm_num)⟩

end KernelCertificates
