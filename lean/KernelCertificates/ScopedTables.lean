/-
"Scoped Spectral Memory", Appendix B, "Computed Fidelity Tables", and the numbers of Section 5
that are taken from it. The paper computes the project level and the session level at `k = 1.5`,
`L = log 100`, the user level at `k = 1.9`, `L = log 1000`, and the role level at `k = 1.75`,
`L = log 1000`. All fidelities, all numbers of resolved modes and all ratios `F_0/F_1` of the two
tables are proved to the printed decimals.
-/
import KernelCertificates.TableOne
import KernelCertificates.TraceSum
import KernelCertificates.Data.Pt070
import KernelCertificates.Data.RoleLevel
import KernelCertificates.Data.UserLevel

namespace KernelCertificates

open EichlerKernel Set

/-- **The eigenvalue ratio at `k = 3/2`, `L = log 100`**: `σ_0/σ_1 = 2.87`. -/
theorem eigenvalue_ratio_log_hundred :
    |sigma (3 / 2) 0 0 (Real.log 100) 0 / sigma (3 / 2) 0 0 (Real.log 100) 1 - 2.87| ≤ 0.005 := by
  obtain ⟨a0, a1, -⟩ := sigma_ptLogHundred
  exact abs_div_sub_le (by norm_num) a0 a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The project level**: `k = 1.5`, `λ = 0.1`, `L = log 100`. The fidelities are
`0.92, 0.79, 0.50`, and three modes are resolved. -/
theorem project_level :
    |ptFid (Real.log 100) 0.1 0 - 0.92| ≤ 0.005 ∧ |ptFid (Real.log 100) 0.1 1 - 0.79| ≤ 0.005 ∧
    |ptFid (Real.log 100) 0.1 2 - 0.50| ≤ 0.005 ∧
    ∀ n, 1 / 2 ≤ ptFid (Real.log 100) 0.1 n ↔ n < 3 := by
  obtain ⟨h, h'⟩ := table_one_hundred log_hundred_mem
  exact ⟨h 0, h 1, h 2, h'⟩

/-- **The session level**: `k = 1.5`, `λ = 0.01`, `L = log 100`. The fidelities are
`0.99, 0.97, 0.91`, and four modes are resolved. -/
theorem session_level :
    |ptFid (Real.log 100) 0.01 0 - 0.99| ≤ 0.005 ∧
    |ptFid (Real.log 100) 0.01 1 - 0.97| ≤ 0.005 ∧
    |ptFid (Real.log 100) 0.01 2 - 0.91| ≤ 0.005 ∧
    ∀ n, 1 / 2 ≤ ptFid (Real.log 100) 0.01 n ↔ n < 4 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := sigma_ptLogHundred
  have hL : 0 < Real.log 100 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_, resolved_iff hL (by norm_num) (fun n hn => ?_)
    (a4.2.trans_lt (by norm_num))⟩
  · exact abs_fid_sub_le (by norm_num) (by norm_num) a0.1 a0.2 (by norm_num) (by norm_num)
  · exact abs_fid_sub_le (by norm_num) (by norm_num) a1.1 a1.2 (by norm_num) (by norm_num)
  · exact abs_fid_sub_le (by norm_num) (by norm_num) a2.1 a2.2 (by norm_num) (by norm_num)
  · interval_cases n
    exacts [le_trans (by norm_num) a0.1, le_trans (by norm_num) a1.1, le_trans (by norm_num) a2.1,
      le_trans (by norm_num) a3.1]

/-- **The user level**: `k = 1.9`, `λ = 0.5`, `L = log 1000`. The fidelities are
`0.64, 0.52, 0.33`, and two modes are resolved. -/
theorem user_level :
    |fid (sigma (19 / 10) 0 0 (Real.log 1000) 0) 0.5 - 0.64| ≤ 0.005 ∧
    |fid (sigma (19 / 10) 0 0 (Real.log 1000) 1) 0.5 - 0.52| ≤ 0.005 ∧
    |fid (sigma (19 / 10) 0 0 (Real.log 1000) 2) 0.5 - 0.33| ≤ 0.005 ∧
    ∀ n, 1 / 2 ≤ fid (sigma (19 / 10) 0 0 (Real.log 1000) n) 0.5 ↔ n < 2 := by
  obtain ⟨a0, a1, a2, -⟩ := sigma_userLevel
  have hL : 0 < Real.log 1000 := Real.log_pos (by norm_num)
  have hk : (0 : ℝ) < 19 / 10 := by norm_num
  refine ⟨?_, ?_, ?_, fun n => ?_⟩
  · exact abs_fid_sub_le (by norm_num) (by norm_num) a0.1 a0.2 (by norm_num) (by norm_num)
  · exact abs_fid_sub_le (by norm_num) (by norm_num) a1.1 a1.2 (by norm_num) (by norm_num)
  · exact abs_fid_sub_le (by norm_num) (by norm_num) a2.1 a2.2 (by norm_num) (by norm_num)
  · rw [half_le_fid (sigma_pos hk hL 0 n) (by norm_num)]
    constructor
    · intro h
      by_contra! hn
      have := ((sigma_strictAnti hk hL 0).antitone hn).trans a2.2
      norm_num at h this
      linarith
    · intro hn
      interval_cases n
      exacts [le_trans (by norm_num) a0.1, le_trans (by norm_num) a1.1]

/-- **The user level at `λ = 1`**: `F_0 = 0.48`, below one half; and at `λ = 0.5` the exponent
`k = 1.5` gives `F_0 = 0.73`. -/
theorem user_level_choice :
    |fid (sigma (19 / 10) 0 0 (Real.log 1000) 0) 1 - 0.48| ≤ 0.005 ∧
    fid (sigma (19 / 10) 0 0 (Real.log 1000) 0) 1 < 1 / 2 ∧
    |ptFid (Real.log 1000) 0.5 0 - 0.73| ≤ 0.005 := by
  obtain ⟨a0, -⟩ := sigma_userLevel
  obtain ⟨b0, -⟩ := sigma_ptLogThousand
  have h := abs_fid_sub_le (r := 0.48) (d := 0.005) (lam := 1) (by norm_num) (by norm_num) a0.1
    a0.2 (by norm_num) (by norm_num)
  refine ⟨h, ?_, ?_⟩
  · have := (abs_le.1 h).2
    norm_num at this ⊢
    linarith
  · exact abs_fid_sub_le (by norm_num) (by norm_num) b0.1 b0.2 (by norm_num) (by norm_num)

/-- **The role level**: `k = 1.75`, `λ = 0.3`, `L = log 1000`. The first fidelity is `F_0 = 0.78`,
two modes are resolved, and the next fidelity is `F_2 = 0.47`. -/
theorem role_level :
    |fid (sigma (7 / 4) 0 0 (Real.log 1000) 0) 0.3 - 0.78| ≤ 0.005 ∧
    |fid (sigma (7 / 4) 0 0 (Real.log 1000) 2) 0.3 - 0.47| ≤ 0.005 ∧
    ∀ n, 1 / 2 ≤ fid (sigma (7 / 4) 0 0 (Real.log 1000) n) 0.3 ↔ n < 2 := by
  obtain ⟨a0, a1, a2, -⟩ := sigma_roleLevel
  have hL : 0 < Real.log 1000 := Real.log_pos (by norm_num)
  have hk : (0 : ℝ) < 7 / 4 := by norm_num
  refine ⟨abs_fid_sub_le (by norm_num) (by norm_num) a0.1 a0.2 (by norm_num) (by norm_num),
    abs_fid_sub_le (by norm_num) (by norm_num) a2.1 a2.2 (by norm_num) (by norm_num),
    fun n => ?_⟩
  rw [half_le_fid (sigma_pos hk hL 0 n) (by norm_num)]
  constructor
  · intro h
    by_contra! hn
    have := ((sigma_strictAnti hk hL 0).antitone hn).trans a2.2
    norm_num at h this
    linarith
  · intro hn
    interval_cases n
    exacts [le_trans (by norm_num) a0.1, le_trans (by norm_num) a1.1]

/-- **The next tokens of the example configuration** (Section 5, "Token Budget Allocation"). The
largest fidelity that is not resolved is `F_2 = 0.47` at the role level, `F_4 = 0.34` at the
session level, `F_2 = 0.33` at the user level and `F_3 = 0.19` at the project level, in this
order. -/
theorem next_tokens :
    |fid (sigma (7 / 4) 0 0 (Real.log 1000) 2) 0.3 - 0.47| ≤ 0.005 ∧
    |ptFid (Real.log 100) 0.01 4 - 0.34| ≤ 0.005 ∧
    |fid (sigma (19 / 10) 0 0 (Real.log 1000) 2) 0.5 - 0.33| ≤ 0.005 ∧
    |ptFid (Real.log 100) 0.1 3 - 0.19| ≤ 0.005 ∧
    ptFid (Real.log 100) 0.1 3 < fid (sigma (19 / 10) 0 0 (Real.log 1000) 2) 0.5 ∧
    fid (sigma (19 / 10) 0 0 (Real.log 1000) 2) 0.5 < ptFid (Real.log 100) 0.01 4 ∧
    ptFid (Real.log 100) 0.01 4 < fid (sigma (7 / 4) 0 0 (Real.log 1000) 2) 0.3 := by
  obtain ⟨-, -, a, -⟩ := sigma_roleLevel
  obtain ⟨-, -, -, c, b⟩ := sigma_ptLogHundred
  obtain ⟨-, -, d, -⟩ := sigma_userLevel
  have h1 := abs_fid_sub_le (lam := 0.3) (r := 0.467) (d := 0.001) (by norm_num) (by norm_num)
    a.1 a.2 (by norm_num) (by norm_num)
  have h2 : |ptFid (Real.log 100) 0.01 4 - 0.3415| ≤ 0.001 := abs_fid_sub_le (by norm_num)
    (by norm_num) b.1 b.2 (by norm_num) (by norm_num)
  have h3 := abs_fid_sub_le (lam := 0.5) (r := 0.332) (d := 0.001) (by norm_num) (by norm_num)
    d.1 d.2 (by norm_num) (by norm_num)
  have h4 : |ptFid (Real.log 100) 0.1 3 - 0.19| ≤ 0.005 := abs_fid_sub_le (by norm_num)
    (by norm_num) c.1 c.2 (by norm_num) (by norm_num)
  rw [abs_le] at h1 h2 h3 h4
  simp only [abs_le]
  norm_num at h1 h2 h3 h4 ⊢
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- **The project level by hand** (Section 2): at `k = 1.5`, `L = log 100` the eigenvalues are
`σ_0 = 1.110`, `σ_1 = 0.387`, `σ_2 = 0.101`, and `F_3 = 0.19` at `λ = 0.1`. The three other
fidelities are in `project_level`. -/
theorem project_by_hand :
    |sigma (3 / 2) 0 0 (Real.log 100) 0 - 1.110| ≤ 0.0005 ∧
    |sigma (3 / 2) 0 0 (Real.log 100) 1 - 0.387| ≤ 0.0005 ∧
    |sigma (3 / 2) 0 0 (Real.log 100) 2 - 0.101| ≤ 0.0005 ∧
    |ptFid (Real.log 100) 0.1 3 - 0.19| ≤ 0.005 := by
  obtain ⟨a0, a1, a2, a3, -⟩ := sigma_ptLogHundred
  refine ⟨?_, ?_, ?_, abs_fid_sub_le (by norm_num) (by norm_num) a3.1 a3.2 (by norm_num)
    (by norm_num)⟩ <;> rw [abs_le] <;> constructor <;>
    linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2]

/-- **A change of the user shadow of norm 1** (Section 3, the example after the theorem). It changes
the reconstruction of the role by at most `F_0 = 0.78` (`role_level`), and the bounds for the
project and the session are the products `0.71` and `0.71` of the first fidelities. -/
theorem change_bounds :
    |fid (sigma (7 / 4) 0 0 (Real.log 1000) 0) 0.3 * ptFid (Real.log 100) 0.1 0 - 0.71| ≤ 0.005 ∧
    |fid (sigma (7 / 4) 0 0 (Real.log 1000) 0) 0.3 * ptFid (Real.log 100) 0.1 0 *
      ptFid (Real.log 100) 0.01 0 - 0.71| ≤ 0.005 := by
  obtain ⟨a, -⟩ := sigma_roleLevel
  obtain ⟨b, -⟩ := sigma_ptLogHundred
  have h1 := fid_bounds (lam := 0.3) (by norm_num) (by norm_num) a
  have h2 : _ ≤ ptFid (Real.log 100) 0.1 0 ∧ ptFid (Real.log 100) 0.1 0 ≤ _ :=
    fid_bounds (lam := 0.1) (by norm_num) (by norm_num) b
  have h3 : _ ≤ ptFid (Real.log 100) 0.01 0 ∧ ptFid (Real.log 100) 0.01 0 ≤ _ :=
    fid_bounds (lam := 0.01) (by norm_num) (by norm_num) b
  have l1 := mul_le_mul h1.1 h2.1 (by norm_num) (le_trans (by norm_num) h1.1)
  have u1 := mul_le_mul h1.2 h2.2 (le_trans (by norm_num) h2.1) (by norm_num)
  have l2 := mul_le_mul l1 h3.1 (by norm_num) (le_trans (by norm_num) l1)
  have u2 := mul_le_mul u1 h3.2 (le_trans (by norm_num) h3.1) (by norm_num)
  norm_num at l1 u1 l2 u2 ⊢
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **A short span** (Section 5.4): at `k = 1.5`, `L = 0.7` the sum of all eigenvalues is
`2^{-k} L = 0.247`, and `σ_0 = 0.244`. -/
theorem short_span :
    HasSum (fun n => sigma (3 / 2) 0 0 0.7 n) (2 ^ (-(3 / 2) : ℝ) * 0.7) ∧
    |(2 : ℝ) ^ (-(3 / 2) : ℝ) * 0.7 - 0.247| ≤ 0.0005 ∧
    |sigma (3 / 2) 0 0 0.7 0 - 0.244| ≤ 0.0005 := by
  obtain ⟨a, -⟩ := sigma_pt070
  refine ⟨hasSum_sigma_zero (by norm_num) (by norm_num), ?_, ?_⟩
  · have h := two_rpow_three_halves_bounds
    have h0 : (0 : ℝ) < 2 ^ (3 / 2 : ℝ) := by positivity
    have h1 : (2 : ℝ) ^ (-(3 / 2) : ℝ) * 2 ^ (3 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    have h2 : (0 : ℝ) < 2 ^ (-(3 / 2) : ℝ) := by positivity
    rw [abs_le]
    constructor <;> nlinarith [h.1, h.2]
  · rw [abs_le]
    constructor <;> linarith [a.1, a.2]

/-- **The ratio `F_0/F_1` for two values of `k`** at `λ = 0.5`, `L = log 1000`: it lies between
`1.25` and `1.26` for `k = 1.5` and for `k = 1.9`. The paper says this for all `k` in
`[1.2, 2.0]`; only these two values are proved. -/
theorem ratio_two_exponents :
    ptFid (Real.log 1000) 0.5 0 / ptFid (Real.log 1000) 0.5 1 ∈ Icc 1.25 1.26 ∧
    fid (sigma (19 / 10) 0 0 (Real.log 1000) 0) 0.5 /
      fid (sigma (19 / 10) 0 0 (Real.log 1000) 1) 0.5 ∈ Icc 1.25 1.26 := by
  obtain ⟨a0, a1, -⟩ := sigma_userLevel
  obtain ⟨b0, b1, -⟩ := sigma_ptLogThousand
  have h := abs_le.1 (abs_fid_div_sub_le (lam := 0.5) (r := 1.255) (d := 0.005) (by norm_num)
    (by norm_num) (by norm_num) a0 a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h' := abs_le.1 (abs_fid_div_sub_le (lam := 0.5) (r := 1.255) (d := 0.005) (by norm_num)
    (by norm_num) (by norm_num) b0 b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  unfold ptFid
  norm_num at h h' ⊢
  exact ⟨⟨by linarith [h'.1], by linarith [h'.2]⟩, by linarith [h.1], by linarith [h.2]⟩

/-- **The table for `λ`** at `k = 1.5`, `L = log 100`: the fidelities `F_0, F_1, F_2`. -/
theorem lambda_table :
    (|ptFid (Real.log 100) 0.01 0 - 0.99| ≤ 0.005 ∧ |ptFid (Real.log 100) 0.01 1 - 0.97| ≤ 0.005 ∧
      |ptFid (Real.log 100) 0.01 2 - 0.91| ≤ 0.005) ∧
    (|ptFid (Real.log 100) 0.1 0 - 0.92| ≤ 0.005 ∧ |ptFid (Real.log 100) 0.1 1 - 0.79| ≤ 0.005 ∧
      |ptFid (Real.log 100) 0.1 2 - 0.50| ≤ 0.005) ∧
    (|ptFid (Real.log 100) 0.5 0 - 0.69| ≤ 0.005 ∧ |ptFid (Real.log 100) 0.5 1 - 0.44| ≤ 0.005 ∧
      |ptFid (Real.log 100) 0.5 2 - 0.17| ≤ 0.005) ∧
    (|ptFid (Real.log 100) 1 0 - 0.53| ≤ 0.005 ∧ |ptFid (Real.log 100) 1 1 - 0.28| ≤ 0.005 ∧
      |ptFid (Real.log 100) 1 2 - 0.09| ≤ 0.005) := by
  obtain ⟨a0, a1, a2, -⟩ := sigma_ptLogHundred
  obtain ⟨s0, s1, s2, -⟩ := session_level
  obtain ⟨p0, p1, p2, -⟩ := project_level
  refine ⟨⟨s0, s1, s2⟩, ⟨p0, p1, p2⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact abs_fid_sub_le (by norm_num) (by norm_num) a0.1 a0.2 (by norm_num) (by norm_num)
  · exact abs_fid_sub_le (by norm_num) (by norm_num) a1.1 a1.2 (by norm_num) (by norm_num)
  · exact abs_fid_sub_le (by norm_num) (by norm_num) a2.1 a2.2 (by norm_num) (by norm_num)
  · exact abs_fid_sub_le (by norm_num) (by norm_num) a0.1 a0.2 (by norm_num) (by norm_num)
  · exact abs_fid_sub_le (by norm_num) (by norm_num) a1.1 a1.2 (by norm_num) (by norm_num)
  · exact abs_fid_sub_le (by norm_num) (by norm_num) a2.1 a2.2 (by norm_num) (by norm_num)

/-- **The ratios `F_0/F_1`** at `k = 1.5`, `L = log 100`: `1.02`, `1.15`, `1.58` and `1.89` for
`λ = 0.01, 0.1, 0.5, 1`. -/
theorem lambda_ratios :
    |ptFid (Real.log 100) 0.01 0 / ptFid (Real.log 100) 0.01 1 - 1.02| ≤ 0.005 ∧
    |ptFid (Real.log 100) 0.1 0 / ptFid (Real.log 100) 0.1 1 - 1.15| ≤ 0.005 ∧
    |ptFid (Real.log 100) 0.5 0 / ptFid (Real.log 100) 0.5 1 - 1.58| ≤ 0.005 ∧
    |ptFid (Real.log 100) 1 0 / ptFid (Real.log 100) 1 1 - 1.89| ≤ 0.005 := by
  obtain ⟨a0, a1, -⟩ := sigma_ptLogHundred
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  exact abs_fid_div_sub_le (by norm_num) (by norm_num) (by norm_num) a0 a1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end KernelCertificates
