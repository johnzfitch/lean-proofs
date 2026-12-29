/-
"Shadow KV", Section 3, "The Design Specification": the four tables of the fidelities `F_0, …, F_3`
at `k = 3/2` for `λ = 0.01, 0.1, 0.5, 1` and the lengths `L = 0.69, 1.50, 2.66, 4.61, 6.91, 10.0`.
All printed numbers, with three decimals, and the last column, which says how many modes are
resolved, are proved. The words of the last column stand for the modes: subject is mode 0,
direction mode 1, location mode 2 and fine detail mode 3.
-/
import KernelCertificates.Data.Pt069
import KernelCertificates.Data.Pt150
import KernelCertificates.Data.Pt266
import KernelCertificates.Data.Pt461
import KernelCertificates.Data.Pt691
import KernelCertificates.Data.Pt1000Bounds
import KernelCertificates.Fidelity

namespace KernelCertificates

open EichlerKernel Set

/-- A row for one length `L`, from the bounds of a certificate. -/
lemma isRow_of_mem {L lam d : ℝ} {r lo hi : Fin 4 → ℝ} {N : ℕ} (h0 : 0 < L) (hl : 0 < lam)
    (h : ∀ i : Fin 4, sigma (3 / 2) 0 0 L i ∈ Icc (lo i) (hi i)) (hlo : ∀ i, 0 ≤ lo i)
    (h3 : ∀ i, (r i - d) * (lo i + lam) ≤ lo i ∧ hi i ≤ (r i + d) * (hi i + lam))
    (hN : ∀ n < N, lam ≤ sigma (3 / 2) 0 0 L n) (hN' : sigma (3 / 2) 0 0 L N < lam) :
    IsRow L lam r d N :=
  isRow_of_bounds h0 ⟨le_rfl, le_rfl⟩ hl hlo (fun i => (h i).1) (fun i => (h i).2) h3 hN hN'

/-- **The table for light compression**, `λ = 0.01`, to three decimals. The last number of a row
is the number of resolved modes. -/
theorem design_light :
    IsRow 0.69 0.01 ![0.960, 0.259, 0.003, 0] 0.0005 1 ∧
    IsRow 1.5 0.01 ![0.980, 0.759, 0.120, 0.005] 0.0005 2 ∧
    IsRow 2.66 0.01 ![0.988, 0.929, 0.607, 0.140] 0.0005 3 ∧
    IsRow 4.61 0.01 ![0.991, 0.975, 0.910, 0.702] 0.0005 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨a0, a1, a2, a3⟩ := sigma_pt069
    refine isRow_of_mem (lo := ![0.2404231, 0.0034944, 0.0000340, 0.0000002])
      (hi := ![0.2404232, 0.0034945, 0.0000341, 0.0000003]) (by norm_num) (by norm_num) ?_ ?_ ?_
      (fun n hn => ?_) (a1.2.trans_lt (by norm_num))
    · intro i; fin_cases i; exacts [a0, a1, a2, a3]
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
    · interval_cases n
      exacts [le_trans (by norm_num) a0.1]
  · obtain ⟨a0, a1, a2, a3⟩ := sigma_pt150
    refine isRow_of_mem (lo := ![0.4973873, 0.0315268, 0.0013611, 0.0000527])
      (hi := ![0.4973874, 0.0315269, 0.0013612, 0.0000528]) (by norm_num) (by norm_num) ?_ ?_ ?_
      (fun n hn => ?_) (a2.2.trans_lt (by norm_num))
    · intro i; fin_cases i; exacts [a0, a1, a2, a3]
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
    · interval_cases n
      exacts [le_trans (by norm_num) a0.1, le_trans (by norm_num) a1.1]
  · obtain ⟨a0, a1, a2, a3⟩ := sigma_pt266
    refine isRow_of_mem (lo := ![0.7913831, 0.1317928, 0.0154735, 0.0016232])
      (hi := ![0.7913832, 0.1317929, 0.0154736, 0.0016233]) (by norm_num) (by norm_num) ?_ ?_ ?_
      (fun n hn => ?_) (a3.2.trans_lt (by norm_num))
    · intro i; fin_cases i; exacts [a0, a1, a2, a3]
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
    · interval_cases n
      exacts [le_trans (by norm_num) a0.1, le_trans (by norm_num) a1.1, le_trans (by norm_num) a2.1]
  · obtain ⟨a0, a1, a2, a3, a4⟩ := sigma_pt461
    refine isRow_of_mem (lo := ![1.1109927, 0.3874460, 0.1012222, 0.0235905])
      (hi := ![1.1109938, 0.3874471, 0.1012233, 0.0235917]) (by norm_num) (by norm_num) ?_ ?_ ?_
      (fun n hn => ?_) (a4.2.trans_lt (by norm_num))
    · intro i; fin_cases i; exacts [a0, a1, a2, a3]
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
    · interval_cases n
      exacts [le_trans (by norm_num) a0.1, le_trans (by norm_num) a1.1, le_trans (by norm_num) a2.1,
        le_trans (by norm_num) a3.1]

/-- **The table for moderate compression**, `λ = 0.1`, to three decimals. The last number of a row
is the number of resolved modes. -/
theorem design_moderate :
    IsRow 0.69 0.1 ![0.706, 0.034, 0, 0] 0.0005 1 ∧
    IsRow 1.5 0.1 ![0.833, 0.240, 0.013, 0.001] 0.0005 1 ∧
    IsRow 2.66 0.1 ![0.888, 0.569, 0.134, 0.016] 0.0005 2 ∧
    IsRow 4.61 0.1 ![0.917, 0.795, 0.503, 0.191] 0.0005 3 ∧
    IsRow 6.91 0.1 ![0.930, 0.872, 0.738, 0.510] 0.0005 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a0, a1, a2, a3⟩ := sigma_pt069
    refine isRow_of_mem (lo := ![0.2404231, 0.0034944, 0.0000340, 0.0000002])
      (hi := ![0.2404232, 0.0034945, 0.0000341, 0.0000003]) (by norm_num) (by norm_num) ?_ ?_ ?_
      (fun n hn => ?_) (a1.2.trans_lt (by norm_num))
    · intro i; fin_cases i; exacts [a0, a1, a2, a3]
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
    · interval_cases n
      exacts [le_trans (by norm_num) a0.1]
  · obtain ⟨a0, a1, a2, a3⟩ := sigma_pt150
    refine isRow_of_mem (lo := ![0.4973873, 0.0315268, 0.0013611, 0.0000527])
      (hi := ![0.4973874, 0.0315269, 0.0013612, 0.0000528]) (by norm_num) (by norm_num) ?_ ?_ ?_
      (fun n hn => ?_) (a1.2.trans_lt (by norm_num))
    · intro i; fin_cases i; exacts [a0, a1, a2, a3]
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
    · interval_cases n
      exacts [le_trans (by norm_num) a0.1]
  · obtain ⟨a0, a1, a2, a3⟩ := sigma_pt266
    refine isRow_of_mem (lo := ![0.7913831, 0.1317928, 0.0154735, 0.0016232])
      (hi := ![0.7913832, 0.1317929, 0.0154736, 0.0016233]) (by norm_num) (by norm_num) ?_ ?_ ?_
      (fun n hn => ?_) (a2.2.trans_lt (by norm_num))
    · intro i; fin_cases i; exacts [a0, a1, a2, a3]
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
    · interval_cases n
      exacts [le_trans (by norm_num) a0.1, le_trans (by norm_num) a1.1]
  · obtain ⟨a0, a1, a2, a3, a4⟩ := sigma_pt461
    refine isRow_of_mem (lo := ![1.1109927, 0.3874460, 0.1012222, 0.0235905])
      (hi := ![1.1109938, 0.3874471, 0.1012233, 0.0235917]) (by norm_num) (by norm_num) ?_ ?_ ?_
      (fun n hn => ?_) (a3.2.trans_lt (by norm_num))
    · intro i; fin_cases i; exacts [a0, a1, a2, a3]
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
    · interval_cases n
      exacts [le_trans (by norm_num) a0.1, le_trans (by norm_num) a1.1, le_trans (by norm_num) a2.1]
  · obtain ⟨a0, a1, a2, a3, a4⟩ := sigma_pt691
    refine isRow_of_mem (lo := ![1.3184952, 0.6836558, 0.2818733, 0.1041456])
      (hi := ![1.3185405, 0.6837011, 0.2819185, 0.1041909]) (by norm_num) (by norm_num) ?_ ?_ ?_
      (fun n hn => ?_) (a4.2.trans_lt (by norm_num))
    · intro i; fin_cases i; exacts [a0, a1, a2, a3]
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
    · interval_cases n
      exacts [le_trans (by norm_num) a0.1, le_trans (by norm_num) a1.1, le_trans (by norm_num) a2.1,
        le_trans (by norm_num) a3.1]

/-- **The table for heavy compression**, `λ = 0.5`, to three decimals. The last number of a row
is the number of resolved modes. -/
theorem design_heavy :
    IsRow 0.69 0.5 ![0.325, 0.007, 0, 0] 0.0005 0 ∧
    IsRow 2.66 0.5 ![0.613, 0.209, 0.030, 0.003] 0.0005 1 ∧
    IsRow 4.61 0.5 ![0.690, 0.437, 0.168, 0.045] 0.0005 1 ∧
    IsRow 6.91 0.5 ![0.725, 0.578, 0.361, 0.172] 0.0005 2 ∧
    IsRow 10 0.5 ![0.745, 0.662, 0.525, 0.362] 0.0005 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a0, a1, a2, a3⟩ := sigma_pt069
    refine isRow_of_mem (lo := ![0.2404231, 0.0034944, 0.0000340, 0.0000002])
      (hi := ![0.2404232, 0.0034945, 0.0000341, 0.0000003]) (by norm_num) (by norm_num) ?_ ?_ ?_
      (fun n hn => ?_) (a0.2.trans_lt (by norm_num))
    · intro i; fin_cases i; exacts [a0, a1, a2, a3]
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
    · exact absurd hn (Nat.not_lt_zero n)
  · obtain ⟨a0, a1, a2, a3⟩ := sigma_pt266
    refine isRow_of_mem (lo := ![0.7913831, 0.1317928, 0.0154735, 0.0016232])
      (hi := ![0.7913832, 0.1317929, 0.0154736, 0.0016233]) (by norm_num) (by norm_num) ?_ ?_ ?_
      (fun n hn => ?_) (a1.2.trans_lt (by norm_num))
    · intro i; fin_cases i; exacts [a0, a1, a2, a3]
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
    · interval_cases n
      exacts [le_trans (by norm_num) a0.1]
  · obtain ⟨a0, a1, a2, a3, a4⟩ := sigma_pt461
    refine isRow_of_mem (lo := ![1.1109927, 0.3874460, 0.1012222, 0.0235905])
      (hi := ![1.1109938, 0.3874471, 0.1012233, 0.0235917]) (by norm_num) (by norm_num) ?_ ?_ ?_
      (fun n hn => ?_) (a1.2.trans_lt (by norm_num))
    · intro i; fin_cases i; exacts [a0, a1, a2, a3]
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
    · interval_cases n
      exacts [le_trans (by norm_num) a0.1]
  · obtain ⟨a0, a1, a2, a3, a4⟩ := sigma_pt691
    refine isRow_of_mem (lo := ![1.3184952, 0.6836558, 0.2818733, 0.1041456])
      (hi := ![1.3185405, 0.6837011, 0.2819185, 0.1041909]) (by norm_num) (by norm_num) ?_ ?_ ?_
      (fun n hn => ?_) (a2.2.trans_lt (by norm_num))
    · intro i; fin_cases i; exacts [a0, a1, a2, a3]
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
    · interval_cases n
      exacts [le_trans (by norm_num) a0.1, le_trans (by norm_num) a1.1]
  · obtain ⟨a0, a1, a2, a3⟩ := sigma_pt1000
    refine isRow_of_mem (lo := ![1.462952, 0.979792, 0.553451, 0.283428])
      (hi := ![1.463203, 0.980043, 0.553702, 0.283680]) (by norm_num) (by norm_num) ?_ ?_ ?_
      (fun n hn => ?_) (a3.2.trans_lt (by norm_num))
    · intro i; fin_cases i; exacts [a0, a1, a2, a3]
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
    · interval_cases n
      exacts [le_trans (by norm_num) a0.1, le_trans (by norm_num) a1.1, le_trans (by norm_num) a2.1]

/-- **The table for extreme compression**, `λ = 1`, to three decimals. The last number of a row
is the number of resolved modes. -/
theorem design_extreme :
    IsRow 0.69 1 ![0.194, 0.003, 0, 0] 0.0005 0 ∧
    IsRow 2.66 1 ![0.442, 0.116, 0.015, 0.002] 0.0005 0 ∧
    IsRow 4.61 1 ![0.526, 0.279, 0.092, 0.023] 0.0005 1 ∧
    IsRow 6.91 1 ![0.569, 0.406, 0.220, 0.094] 0.0005 1 ∧
    IsRow 10 1 ![0.594, 0.495, 0.356, 0.221] 0.0005 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a0, a1, a2, a3⟩ := sigma_pt069
    refine isRow_of_mem (lo := ![0.2404231, 0.0034944, 0.0000340, 0.0000002])
      (hi := ![0.2404232, 0.0034945, 0.0000341, 0.0000003]) (by norm_num) (by norm_num) ?_ ?_ ?_
      (fun n hn => ?_) (a0.2.trans_lt (by norm_num))
    · intro i; fin_cases i; exacts [a0, a1, a2, a3]
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
    · exact absurd hn (Nat.not_lt_zero n)
  · obtain ⟨a0, a1, a2, a3⟩ := sigma_pt266
    refine isRow_of_mem (lo := ![0.7913831, 0.1317928, 0.0154735, 0.0016232])
      (hi := ![0.7913832, 0.1317929, 0.0154736, 0.0016233]) (by norm_num) (by norm_num) ?_ ?_ ?_
      (fun n hn => ?_) (a0.2.trans_lt (by norm_num))
    · intro i; fin_cases i; exacts [a0, a1, a2, a3]
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
    · exact absurd hn (Nat.not_lt_zero n)
  · obtain ⟨a0, a1, a2, a3, a4⟩ := sigma_pt461
    refine isRow_of_mem (lo := ![1.1109927, 0.3874460, 0.1012222, 0.0235905])
      (hi := ![1.1109938, 0.3874471, 0.1012233, 0.0235917]) (by norm_num) (by norm_num) ?_ ?_ ?_
      (fun n hn => ?_) (a1.2.trans_lt (by norm_num))
    · intro i; fin_cases i; exacts [a0, a1, a2, a3]
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
    · interval_cases n
      exacts [le_trans (by norm_num) a0.1]
  · obtain ⟨a0, a1, a2, a3, a4⟩ := sigma_pt691
    refine isRow_of_mem (lo := ![1.3184952, 0.6836558, 0.2818733, 0.1041456])
      (hi := ![1.3185405, 0.6837011, 0.2819185, 0.1041909]) (by norm_num) (by norm_num) ?_ ?_ ?_
      (fun n hn => ?_) (a1.2.trans_lt (by norm_num))
    · intro i; fin_cases i; exacts [a0, a1, a2, a3]
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
    · interval_cases n
      exacts [le_trans (by norm_num) a0.1]
  · obtain ⟨a0, a1, a2, a3⟩ := sigma_pt1000
    refine isRow_of_mem (lo := ![1.462952, 0.979792, 0.553451, 0.283428])
      (hi := ![1.463203, 0.980043, 0.553702, 0.283680]) (by norm_num) (by norm_num) ?_ ?_ ?_
      (fun n hn => ?_) (a1.2.trans_lt (by norm_num))
    · intro i; fin_cases i; exacts [a0, a1, a2, a3]
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [Matrix.cons_val]
    · interval_cases n
      exacts [le_trans (by norm_num) a0.1]

/-- **The row worked out by hand** in Section 3: at `L = 2.66` the eigenvalues are
`σ_0 = 0.791`, `σ_1 = 0.132`, `σ_2 = 0.0155`. -/
theorem worked_row :
    |sigma (3 / 2) 0 0 2.66 0 - 0.791| ≤ 0.0005 ∧ |sigma (3 / 2) 0 0 2.66 1 - 0.132| ≤ 0.0005 ∧
    |sigma (3 / 2) 0 0 2.66 2 - 0.0155| ≤ 0.00005 := by
  obtain ⟨a0, a1, a2, -⟩ := sigma_pt266
  rw [abs_le, abs_le, abs_le]
  norm_num at a0 a1 a2 ⊢
  exact ⟨⟨by linarith [a0.1], by linarith [a0.2]⟩, ⟨by linarith [a1.1], by linarith [a1.2]⟩,
    by linarith [a2.1], by linarith [a2.2]⟩

/-- **The ratios `F_0/F_1` in the text of Section 3.** For `λ = 0.01` they are `1.29` at `L = 1.5`,
`1.06` at `L = 2.66` and `1.02` at `L = 4.61`; for `λ = 0.1` they are `1.56` at `L = 2.66`, `1.15`
at `L = 4.61` and `1.07` at `L = 6.91`, the three rows where the mode 1 is resolved. -/
theorem design_ratios :
    |ptFid 1.5 0.01 0 / ptFid 1.5 0.01 1 - 1.29| ≤ 0.005 ∧
    |ptFid 2.66 0.01 0 / ptFid 2.66 0.01 1 - 1.06| ≤ 0.005 ∧
    |ptFid 4.61 0.01 0 / ptFid 4.61 0.01 1 - 1.02| ≤ 0.005 ∧
    |ptFid 2.66 0.1 0 / ptFid 2.66 0.1 1 - 1.56| ≤ 0.005 ∧
    |ptFid 4.61 0.1 0 / ptFid 4.61 0.1 1 - 1.15| ≤ 0.005 ∧
    |ptFid 6.91 0.1 0 / ptFid 6.91 0.1 1 - 1.07| ≤ 0.005 := by
  obtain ⟨a0, a1, -⟩ := sigma_pt150
  obtain ⟨b0, b1, -⟩ := sigma_pt266
  obtain ⟨c0, c1, -⟩ := sigma_pt461
  obtain ⟨d0, d1, -⟩ := sigma_pt691
  refine ⟨abs_fid_div_sub_le ?_ ?_ ?_ a0 a1 ?_ ?_ ?_ ?_,
    abs_fid_div_sub_le ?_ ?_ ?_ b0 b1 ?_ ?_ ?_ ?_, abs_fid_div_sub_le ?_ ?_ ?_ c0 c1 ?_ ?_ ?_ ?_,
    abs_fid_div_sub_le ?_ ?_ ?_ b0 b1 ?_ ?_ ?_ ?_, abs_fid_div_sub_le ?_ ?_ ?_ c0 c1 ?_ ?_ ?_ ?_,
    abs_fid_div_sub_le ?_ ?_ ?_ d0 d1 ?_ ?_ ?_ ?_⟩ <;> norm_num

/-- **The ratio `F_0/F_1` for `λ = 0.01` on a longer history.** Before 25 December 2026
the paper said that it is `1.02` to `1.06` for `L ≥ 2.66`. This is so for the rows `L = 2.66` and
`L = 4.61` of the table. At `L = 6.91`, the next length of the other tables, the ratio is
`1.007`. -/
theorem design_ratio_long : |ptFid 6.91 0.01 0 / ptFid 6.91 0.01 1 - 1.007| ≤ 0.0005 := by
  obtain ⟨a0, a1, -⟩ := sigma_pt691
  exact abs_fid_div_sub_le (by norm_num) (by norm_num) (by norm_num) a0 a1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end KernelCertificates
