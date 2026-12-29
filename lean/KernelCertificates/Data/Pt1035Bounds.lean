/-
"Shadow KV", Section 3, the table for `λ = 1`: the length where the mode 1 is resolved.

The length `10.35`, just above the length where `σ_1 = 1`.

The bounds for the eigenvalues that follow from the certificate in `Data/Pt1035.lean`. The
computation is in a file of its own, which imports only the program, to save memory.
-/
import KernelCertificates.Data.Pt1035
import KernelCertificates.Enclosure
import KernelCertificates.Packed

namespace KernelCertificates

open EichlerKernel

theorem pt1035_check : pt1035.check pt1035Bounds = true :=
  Cert.check_of_checkP pt1035_checkP

lemma pt1035_exp : 13.296488795032782567142153440541881036 ≤ Real.exp ((10.35 : ℝ) / 4) ∧
    Real.exp ((10.35 : ℝ) / 4) ≤ 13.296488795032782567142153440541881057 := by
  constructor
  · refine le_exp_of_taylor 16 30 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 16 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma pt1035_fits : pt1035.toParams.Fits (10.35 : ℝ) := by
  refine Params.fits_pt (P := pt1035.toParams) (by norm_num)
    le_rfl rfl rfl rfl (by norm_num [pt1035]) (by norm_num [pt1035])
    (by norm_num) pt1035_exp rfl ?_ ?_ ?_ ?_ ?_ <;> norm_num [pt1035]

/-- **The eigenvalues of `T_PT` at `k = 3/2`, `L = 10.35`.** -/
theorem sigma_pt1035 :
    sigma (3 / 2) 0 0 (10.35 : ℝ) 0 ∈ Set.Icc (1.4739 : ℝ) 1.4808 ∧
    sigma (3 / 2) 0 0 (10.35 : ℝ) 1 ∈ Set.Icc (1.0061 : ℝ) 1.0131 := by
  refine ⟨?_, ?_⟩
  · exact Cert.sigma_pt_bounds pt1035_check pt1035_fits le_rfl
      rfl rfl rfl 0 (by simp [pt1035Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt1035, pt1035Bounds])
      (by norm_num [pt1035, pt1035Bounds])
  · exact Cert.sigma_pt_bounds pt1035_check pt1035_fits le_rfl
      rfl rfl rfl 1 (by simp [pt1035Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt1035, pt1035Bounds])
      (by norm_num [pt1035, pt1035Bounds])

end KernelCertificates
