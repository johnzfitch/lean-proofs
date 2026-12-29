/-
"Shadow KV", Section 3: the length `10`.

The bounds for the eigenvalues that follow from the certificate in `Data/Pt1000.lean`. The
computation is in a file of its own, which imports only the program, to save memory.
-/
import KernelCertificates.Data.Pt1000
import KernelCertificates.Enclosure
import KernelCertificates.Packed

namespace KernelCertificates

open EichlerKernel

theorem pt1000_check : pt1000.check pt1000Bounds = true :=
  Cert.check_of_checkP pt1000_checkP

lemma pt1000_exp : 12.182493960703473438070175951167966183182757 ≤ Real.exp ((10 : ℝ) / 4) ∧
    Real.exp ((10 : ℝ) / 4) ≤ 12.182493960703473438070175951167966183182778 := by
  constructor
  · refine le_exp_of_taylor 16 30 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 16 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma pt1000_fits : pt1000.toParams.Fits (10 : ℝ) := by
  refine Params.fits_pt (P := pt1000.toParams) (by norm_num)
    le_rfl rfl rfl rfl (by norm_num [pt1000]) (by norm_num [pt1000])
    (by norm_num) pt1000_exp rfl ?_ ?_ ?_ ?_ ?_ <;> norm_num [pt1000]

/-- **The eigenvalues of `T_PT` at `k = 3/2`, `L = 10`.** -/
theorem sigma_pt1000 :
    sigma (3 / 2) 0 0 (10 : ℝ) 0 ∈ Set.Icc (1.462952 : ℝ) 1.463203 ∧
    sigma (3 / 2) 0 0 (10 : ℝ) 1 ∈ Set.Icc (0.979792 : ℝ) 0.980043 ∧
    sigma (3 / 2) 0 0 (10 : ℝ) 2 ∈ Set.Icc (0.553451 : ℝ) 0.553702 ∧
    sigma (3 / 2) 0 0 (10 : ℝ) 3 ∈ Set.Icc (0.283428 : ℝ) 0.283680 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Cert.sigma_pt_bounds pt1000_check pt1000_fits le_rfl
      rfl rfl rfl 0 (by simp [pt1000Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt1000, pt1000Bounds])
      (by norm_num [pt1000, pt1000Bounds])
  · exact Cert.sigma_pt_bounds pt1000_check pt1000_fits le_rfl
      rfl rfl rfl 1 (by simp [pt1000Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt1000, pt1000Bounds])
      (by norm_num [pt1000, pt1000Bounds])
  · exact Cert.sigma_pt_bounds pt1000_check pt1000_fits le_rfl
      rfl rfl rfl 2 (by simp [pt1000Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt1000, pt1000Bounds])
      (by norm_num [pt1000, pt1000Bounds])
  · exact Cert.sigma_pt_bounds pt1000_check pt1000_fits le_rfl
      rfl rfl rfl 3 (by simp [pt1000Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt1000, pt1000Bounds])
      (by norm_num [pt1000, pt1000Bounds])

end KernelCertificates
