/-
"Shadow KV", Section 3, the table for `λ = 1`: the length where the mode 1 is resolved.

The length `10.25`, just below the length where `σ_1 = 1`.

The bounds for the eigenvalues that follow from the certificate in `Data/Pt1025.lean`. The
computation is in a file of its own, which imports only the program, to save memory.
-/
import KernelCertificates.Data.Pt1025
import KernelCertificates.Enclosure
import KernelCertificates.Packed

namespace KernelCertificates

open EichlerKernel

theorem pt1025_check : pt1025.check pt1025Bounds = true :=
  Cert.check_of_checkP pt1025_checkP

lemma pt1025_exp : 12.9681973169691342136066496000410793076828 ≤ Real.exp ((10.25 : ℝ) / 4) ∧
    Real.exp ((10.25 : ℝ) / 4) ≤ 12.9681973169691342136066496000410793076849 := by
  constructor
  · refine le_exp_of_taylor 16 30 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 16 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma pt1025_fits : pt1025.toParams.Fits (10.25 : ℝ) := by
  refine Params.fits_pt (P := pt1025.toParams) (by norm_num)
    le_rfl rfl rfl rfl (by norm_num [pt1025]) (by norm_num [pt1025])
    (by norm_num) pt1025_exp rfl ?_ ?_ ?_ ?_ ?_ <;> norm_num [pt1025]

/-- **The eigenvalues of `T_PT` at `k = 3/2`, `L = 10.25`.** -/
theorem sigma_pt1025 :
    sigma (3 / 2) 0 0 (10.25 : ℝ) 0 ∈ Set.Icc (1.470909 : ℝ) 1.471619 ∧
    sigma (3 / 2) 0 0 (10.25 : ℝ) 1 ∈ Set.Icc (0.998825 : ℝ) 0.999535 := by
  refine ⟨?_, ?_⟩
  · exact Cert.sigma_pt_bounds pt1025_check pt1025_fits le_rfl
      rfl rfl rfl 0 (by simp [pt1025Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt1025, pt1025Bounds])
      (by norm_num [pt1025, pt1025Bounds])
  · exact Cert.sigma_pt_bounds pt1025_check pt1025_fits le_rfl
      rfl rfl rfl 1 (by simp [pt1025Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt1025, pt1025Bounds])
      (by norm_num [pt1025, pt1025Bounds])

end KernelCertificates
