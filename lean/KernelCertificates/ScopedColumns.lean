/-
"Scoped Spectral Memory", Appendix B: the columns `F_3` and `F_4` that the two
tables print at `k = 1.5`, `L = log 100`, the entries `F_1`, `F_3` of the role row and `F_3` of
the user row, and the bound of Section 5.4 for the last resolved mode. Everything follows from
the certified eigenvalues `sigma_ptLogHundred`, `sigma_roleLevel` and `sigma_userLevel`. Not
covered: `F_4` of the user and role rows (`0.07`, `0.11`), because the certificates at
`L = log 1000` stop at `σ_3`.
-/
import KernelCertificates.ScopedTables

namespace KernelCertificates

open EichlerKernel Set

/-- **The columns `F_3` and `F_4`** at `k = 1.5`, `L = log 100`: `F_3 = 0.70, 0.19, 0.04, 0.02` for
`λ = 0.01, 0.1, 0.5, 1`, and `F_4 = 0.34, 0.05` for `λ = 0.01, 0.1`. -/
theorem lambda_table_F3_F4 :
    |ptFid (Real.log 100) 0.01 3 - 0.70| ≤ 0.005 ∧ |ptFid (Real.log 100) 0.1 3 - 0.19| ≤ 0.005 ∧
    |ptFid (Real.log 100) 0.5 3 - 0.04| ≤ 0.005 ∧ |ptFid (Real.log 100) 1 3 - 0.02| ≤ 0.005 ∧
    |ptFid (Real.log 100) 0.01 4 - 0.34| ≤ 0.005 ∧ |ptFid (Real.log 100) 0.1 4 - 0.05| ≤ 0.005 := by
  obtain ⟨-, -, -, a3, a4⟩ := sigma_ptLogHundred
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact abs_fid_sub_le (by norm_num) (by norm_num) a3.1 a3.2 (by norm_num) (by norm_num)
  · exact abs_fid_sub_le (by norm_num) (by norm_num) a3.1 a3.2 (by norm_num) (by norm_num)
  · exact abs_fid_sub_le (by norm_num) (by norm_num) a3.1 a3.2 (by norm_num) (by norm_num)
  · exact abs_fid_sub_le (by norm_num) (by norm_num) a3.1 a3.2 (by norm_num) (by norm_num)
  · exact abs_fid_sub_le (by norm_num) (by norm_num) a4.1 a4.2 (by norm_num) (by norm_num)
  · exact abs_fid_sub_le (by norm_num) (by norm_num) a4.1 a4.2 (by norm_num) (by norm_num)

/-- **The role row and the column `F_3` of the user row** of the first table, at `L = log 1000`:
the role level (`k = 1.75`, `λ = 0.3`) has `F_1 = 0.66` and `F_3 = 0.26`, and the user level
(`k = 1.9`, `λ = 0.5`) has `F_3 = 0.17`. -/
theorem role_user_columns :
    |fid (sigma (7 / 4) 0 0 (Real.log 1000) 1) 0.3 - 0.66| ≤ 0.005 ∧
    |fid (sigma (7 / 4) 0 0 (Real.log 1000) 3) 0.3 - 0.26| ≤ 0.005 ∧
    |fid (sigma (19 / 10) 0 0 (Real.log 1000) 3) 0.5 - 0.17| ≤ 0.005 := by
  obtain ⟨-, a1, -, a3⟩ := sigma_roleLevel
  obtain ⟨-, -, -, b3⟩ := sigma_userLevel
  refine ⟨?_, ?_, ?_⟩
  · exact abs_fid_sub_le (by norm_num) (by norm_num) a1.1 a1.2 (by norm_num) (by norm_num)
  · exact abs_fid_sub_le (by norm_num) (by norm_num) a3.1 a3.2 (by norm_num) (by norm_num)
  · exact abs_fid_sub_le (by norm_num) (by norm_num) b3.1 b3.2 (by norm_num) (by norm_num)

/-- **The last resolved mode** (Section 5.4): if `σ' < λ ≤ σ`, where `σ` is the eigenvalue of the
last resolved mode and `σ'` the next one, then the fidelity `σ/(σ+λ)` lies in
`[1/2, σ/(σ+σ'))`. -/
theorem last_resolved_fid {s s' lam : ℝ} (hs' : 0 < s') (h1 : s' < lam) (h2 : lam ≤ s) :
    1 / 2 ≤ s / (s + lam) ∧ s / (s + lam) < s / (s + s') := by
  have hs : 0 < s := by linarith
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- **The upper end for four resolved modes** at `k = 1.5`, `L = log 100`:
`σ_3/(σ_3+σ_4) = 0.82`. -/
theorem last_resolved_bound_log_hundred :
    |sigma (3 / 2) 0 0 (Real.log 100) 3 /
        (sigma (3 / 2) 0 0 (Real.log 100) 3 + sigma (3 / 2) 0 0 (Real.log 100) 4) - 0.82| ≤
      0.005 := by
  obtain ⟨-, -, -, a3, a4⟩ := sigma_ptLogHundred
  have h3 := a3.1
  have h3' := a3.2
  have h4 := a4.1
  have h4' := a4.2
  have hpos : 0 < sigma (3 / 2) 0 0 (Real.log 100) 3 + sigma (3 / 2) 0 0 (Real.log 100) 4 := by
    linarith
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hpos]; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hpos]; linarith

end KernelCertificates
