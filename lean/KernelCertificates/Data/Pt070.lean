/-
"Scoped Spectral Memory", Section 5.4: the length `0.7`.

The certificate for `k = 3/2`, `α = 0` and `L = 0.7`. The rows of `Q` are the
coefficients of 6 test vectors, approximations of the eigenfunctions, which were found with
floating point numbers. Nothing is assumed about them: `pt070_check` is a computation with
integers in the kernel of Lean, and `Cert.sound` says what it proves.
-/
import KernelCertificates.Enclosure

namespace KernelCertificates

open EichlerKernel

/-- The data for `L = 0.7`. -/
def pt070 : Cert where
  p := 3
  q := 2
  an := 0
  ad := 1
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨173235157834660115588354595039, 2⟩
  be := ⟨0, 0⟩
  bo := ⟨1910647626367556931179450025244, 2⟩
  W := 1
  steps := 40
  M := 10
  R := 2872
  Q := [[12041065500, 0, 224967838, 0, 5313319, 0],
    [0, 120599749760, 0, 3161600010, 0, 83900692],
    [-13428455416, 0, 1346815693415, 0, 45479449267, 0],
    [0, 275682169861, 0, -15322186929384, 0, -632874311069],
    [-13517965338, 0, 4515759584852, 0, -175742452306432, 0],
    [0, -431911196262, 0, 67260367575231, 0, -2018741860329789]]
  g := 100000000005405009838125457549160109015398591562195
  tr := 7000000000040542771566196664651767003703 * 10 ^ 55
  K := 10 ^ 10
  r := 40000000000

/-- The pairs of integers that give the bounds for `σ_0, …, σ_3`. -/
def pt070Bounds : List (ℕ × ℕ) :=
  [(6895873449, 6895873450), (103084581, 103084582), (1032588, 1032590),
    (9300, 9301)]

set_option maxRecDepth 100000 in
theorem pt070_check : pt070.check pt070Bounds = true := by decide +kernel

lemma pt070_exp : 1.19124621661235812223365467213962 ≤ Real.exp ((0.7 : ℝ) / 4) ∧
    Real.exp ((0.7 : ℝ) / 4) ≤ 1.19124621661235812223365467213983 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma pt070_fits : pt070.toParams.Fits (0.7 : ℝ) := by
  refine Params.fits_pt (P := pt070.toParams) (by norm_num)
    le_rfl rfl rfl rfl (by norm_num [pt070]) (by norm_num [pt070])
    (by norm_num) pt070_exp rfl ?_ ?_ ?_ ?_ ?_ <;> norm_num [pt070]

/-- **The eigenvalues of `T_PT` at `k = 3/2`, `L = 0.7`.** -/
theorem sigma_pt070 :
    sigma (3 / 2) 0 0 (0.7 : ℝ) 0 ∈ Set.Icc (0.2438059 : ℝ) 0.2438060 ∧
    sigma (3 / 2) 0 0 (0.7 : ℝ) 1 ∈ Set.Icc (0.0036445 : ℝ) 0.0036446 ∧
    sigma (3 / 2) 0 0 (0.7 : ℝ) 2 ∈ Set.Icc (0.0000365 : ℝ) 0.0000366 ∧
    sigma (3 / 2) 0 0 (0.7 : ℝ) 3 ∈ Set.Icc (0.0000003 : ℝ) 0.0000004 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Cert.sigma_pt_bounds pt070_check pt070_fits le_rfl
      rfl rfl rfl 0 (by simp [pt070Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt070, pt070Bounds])
      (by norm_num [pt070, pt070Bounds])
  · exact Cert.sigma_pt_bounds pt070_check pt070_fits le_rfl
      rfl rfl rfl 1 (by simp [pt070Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt070, pt070Bounds])
      (by norm_num [pt070, pt070Bounds])
  · exact Cert.sigma_pt_bounds pt070_check pt070_fits le_rfl
      rfl rfl rfl 2 (by simp [pt070Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt070, pt070Bounds])
      (by norm_num [pt070, pt070Bounds])
  · exact Cert.sigma_pt_bounds pt070_check pt070_fits le_rfl
      rfl rfl rfl 3 (by simp [pt070Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt070, pt070Bounds])
      (by norm_num [pt070, pt070Bounds])

end KernelCertificates
