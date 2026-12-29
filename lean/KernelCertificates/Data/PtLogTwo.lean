/-
"Every Context Casts a Shadow", Table 1: the length `log 2`.

The certificate for `k = 3/2`, `α = 0` and `L = log 2`. The rows of `Q` are the
coefficients of 6 test vectors, approximations of the eigenfunctions, which were found with
floating point numbers. Nothing is assumed about them: `ptLogTwo_check` is a computation with
integers in the kernel of Lean, and `Cert.sound` says what it proves.
-/
import KernelCertificates.Enclosure

namespace KernelCertificates

open EichlerKernel

/-- The data for `L = log 2`. -/
def ptLogTwo : Cert where
  p := 3
  q := 2
  an := 0
  ad := 1
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨171572875253809902396622551581, 2⟩
  be := ⟨0, 0⟩
  bo := ⟨1912341383603313035827888613436, 2⟩
  W := 1
  steps := 40
  M := 10
  R := 2872
  Q := [[12098753682, 0, 221744563, 0, 5137126, 0],
    [0, 122348082980, 0, 3146271212, 0, 81896587],
    [-13493426526, 0, 1379613703801, 0, 45695906730, 0],
    [0, 279691046856, 0, -15847717573432, 0, -642045201996],
    [-13583162732, 0, 4625680194280, 0, -183521842629579, 0],
    [0, -438188384907, 0, 69564760441131, 0, -2128528261578576]]
  g := 100000000012681289170390307194005129779539729487574
  tr := 6931471806115023046199054739353286887681 * 10 ^ 55
  K := 10 ^ 10
  r := 40000000000

/-- The pairs of integers that give the bounds for `σ_0, …, σ_3`. -/
def ptLogTwoBounds : List (ℕ × ℕ) :=
  [(6830317629, 6830317630), (100161292, 100161293), (984114, 984118),
    (8694, 8695)]

set_option maxRecDepth 100000 in
theorem ptLogTwo_check : ptLogTwo.check ptLogTwoBounds = true := by decide +kernel

lemma ptLogTwo_exp : 1.18920711500272106671749997056037 ≤ Real.exp (Real.log 2 / 4) ∧
    Real.exp (Real.log 2 / 4) ≤ 1.18920711500272106671749997056058 :=
  exp_log_quarter_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma ptLogTwo_length : (Real.log 2 : ℝ) ≤ 0.6931471808 := by
  exact Real.log_two_lt_d9.le

lemma ptLogTwo_fits : ptLogTwo.toParams.Fits (Real.log 2) := by
  refine Params.fits_pt (P := ptLogTwo.toParams) (Real.log_pos (by norm_num))
    ptLogTwo_length rfl rfl rfl (by norm_num [ptLogTwo]) (by norm_num [ptLogTwo])
    (by norm_num) ptLogTwo_exp rfl ?_ ?_ ?_ ?_ ?_ <;> norm_num [ptLogTwo]

/-- **The eigenvalues of `T_PT` at `k = 3/2`, `L = log 2`.** -/
theorem sigma_ptLogTwo :
    sigma (3 / 2) 0 0 (Real.log 2) 0 ∈ Set.Icc (0.2414881 : ℝ) 0.2414882 ∧
    sigma (3 / 2) 0 0 (Real.log 2) 1 ∈ Set.Icc (0.0035412 : ℝ) 0.0035413 ∧
    sigma (3 / 2) 0 0 (Real.log 2) 2 ∈ Set.Icc (0.0000347 : ℝ) 0.0000348 ∧
    sigma (3 / 2) 0 0 (Real.log 2) 3 ∈ Set.Icc (0.0000003 : ℝ) 0.0000004 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Cert.sigma_pt_bounds ptLogTwo_check ptLogTwo_fits ptLogTwo_length
      rfl rfl rfl 0 (by simp [ptLogTwoBounds]) (by norm_num) (by norm_num)
      (by norm_num [ptLogTwo, ptLogTwoBounds])
      (by norm_num [ptLogTwo, ptLogTwoBounds])
  · exact Cert.sigma_pt_bounds ptLogTwo_check ptLogTwo_fits ptLogTwo_length
      rfl rfl rfl 1 (by simp [ptLogTwoBounds]) (by norm_num) (by norm_num)
      (by norm_num [ptLogTwo, ptLogTwoBounds])
      (by norm_num [ptLogTwo, ptLogTwoBounds])
  · exact Cert.sigma_pt_bounds ptLogTwo_check ptLogTwo_fits ptLogTwo_length
      rfl rfl rfl 2 (by simp [ptLogTwoBounds]) (by norm_num) (by norm_num)
      (by norm_num [ptLogTwo, ptLogTwoBounds])
      (by norm_num [ptLogTwo, ptLogTwoBounds])
  · exact Cert.sigma_pt_bounds ptLogTwo_check ptLogTwo_fits ptLogTwo_length
      rfl rfl rfl 3 (by simp [ptLogTwoBounds]) (by norm_num) (by norm_num)
      (by norm_num [ptLogTwo, ptLogTwoBounds])
      (by norm_num [ptLogTwo, ptLogTwoBounds])

end KernelCertificates
