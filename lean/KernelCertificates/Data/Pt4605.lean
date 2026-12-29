/-
"The Measure Deformation Bridge", Section 2 and Appendix A: the operator
`T_PT`, `α = 0`.

The certificate for `k = 3/2`, `α = 0` and `L = 4.605`. The rows of `Q` are the
coefficients of 11 test vectors, approximations of the eigenfunctions, which were found with
floating point numbers. Nothing is assumed about them: `pt4605_check` is a computation with
integers in the kernel of Lean, and `Cert.sound` says what it proves.
-/
import KernelCertificates.Enclosure

namespace KernelCertificates

open EichlerKernel

/-- The data for `L = 4.605`. -/
def pt4605 : Cert where
  p := 3
  q := 2
  an := 0
  ad := 1
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨818167752734504111943080881508, 2⟩
  be := ⟨0, 0⟩
  bo := ⟨380178262183361053949115675545, 2⟩
  W := 5
  steps := 260
  M := 70
  R := 289213872148
  Q := [[5356886041, 0, 2148586370, 0, 1068193100, 0, 854663023, 0, -272544625, 0, 911326403],
    [0, -10163262216, 0, -5814319973, 0, -4339116742, 0, 700264972, 0, -4776419996, 0],
    [5727569016, 0, -18401834782, 0, -13723141219, 0, -14698652102, 0, 6833100434, 0,
      -18421590294],
    [0, 22236005892, 0, -28304247655, 0, -47362687689, 0, 22477865097, 0, -77316955064, 0],
    [-5778732310, 0, 64606740450, 0, -28383385885, 0, -141836701682, 0, 139754171243, 0,
      -261949185160],
    [0, 35248818628, 0, -187011672949, 0, 209301491360, 0, -454029577898, 0, 825593283023,
      0],
    [-5860859434, 0, 145605587000, 0, -506897431778, 0, 750588175728, 0, -1949455839868, 0,
      2466567416392],
    [0, -41486479592, 0, 286301334880, 0, 633338893493, 0, -4759054915105, 0, 5126341354250,
      0],
    [-5363765997, 0, 186251121150, 0, -406696672765, 0, -4240854356869, 0, 15629211218832,
      0, -13643770769079],
    [0, 91008812158, 0, -1870200803659, 0, 10424450765333, 0, -21536818667189, 0,
      14820411364110, 0],
    [8369098260, 0, -631809644780, 0, 7716015870200, 0, -33129590108982, 0, 58154948547399,
      0, -35739778749228]]
  g := 100000000024895969961358099932576391168782272068163
  tr := 4604997111584941235365818726952933596653 * 10 ^ 56
  K := 10 ^ 10
  r := 40000000000

/-- The pairs of integers that give the bounds for `σ_0, …, σ_4`. -/
def pt4605Bounds : List (ℕ × ℕ) :=
  [(31406399657, 31406399658), (10939101947, 10939101948), (2853950406, 2853950408),
    (664214181, 664214183), (146599189, 146599194)]

set_option maxRecDepth 100000 in
theorem pt4605_check : pt4605.check pt4605Bounds = true := by decide +kernel

lemma pt4605_exp : 3.16214311919346946803527969739142 ≤ Real.exp ((4.605 : ℝ) / 4) ∧
    Real.exp ((4.605 : ℝ) / 4) ≤ 3.16214311919346946803527969739163 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma pt4605_fits : pt4605.toParams.Fits (4.605 : ℝ) := by
  refine Params.fits_pt (P := pt4605.toParams) (by norm_num)
    le_rfl rfl rfl rfl (by norm_num [pt4605]) (by norm_num [pt4605])
    (by norm_num) pt4605_exp rfl ?_ ?_ ?_ ?_ ?_ <;> norm_num [pt4605]

/-- **The eigenvalues of `T_PT` at `k = 3/2`, `L = 4.605`.** -/
theorem sigma_pt4605 :
    sigma (3 / 2) 0 0 (4.605 : ℝ) 0 ∈ Set.Icc (1.1103839 : ℝ) 1.1103850 ∧
    sigma (3 / 2) 0 0 (4.605 : ℝ) 1 ∈ Set.Icc (0.3867556 : ℝ) 0.3867567 ∧
    sigma (3 / 2) 0 0 (4.605 : ℝ) 2 ∈ Set.Icc (0.1009023 : ℝ) 0.1009035 ∧
    sigma (3 / 2) 0 0 (4.605 : ℝ) 3 ∈ Set.Icc (0.0234835 : ℝ) 0.0234846 ∧
    sigma (3 / 2) 0 0 (4.605 : ℝ) 4 ∈ Set.Icc (0.0051830 : ℝ) 0.0051841 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Cert.sigma_pt_bounds pt4605_check pt4605_fits le_rfl
      rfl rfl rfl 0 (by simp [pt4605Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt4605, pt4605Bounds])
      (by norm_num [pt4605, pt4605Bounds])
  · exact Cert.sigma_pt_bounds pt4605_check pt4605_fits le_rfl
      rfl rfl rfl 1 (by simp [pt4605Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt4605, pt4605Bounds])
      (by norm_num [pt4605, pt4605Bounds])
  · exact Cert.sigma_pt_bounds pt4605_check pt4605_fits le_rfl
      rfl rfl rfl 2 (by simp [pt4605Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt4605, pt4605Bounds])
      (by norm_num [pt4605, pt4605Bounds])
  · exact Cert.sigma_pt_bounds pt4605_check pt4605_fits le_rfl
      rfl rfl rfl 3 (by simp [pt4605Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt4605, pt4605Bounds])
      (by norm_num [pt4605, pt4605Bounds])
  · exact Cert.sigma_pt_bounds pt4605_check pt4605_fits le_rfl
      rfl rfl rfl 4 (by simp [pt4605Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt4605, pt4605Bounds])
      (by norm_num [pt4605, pt4605Bounds])

end KernelCertificates
