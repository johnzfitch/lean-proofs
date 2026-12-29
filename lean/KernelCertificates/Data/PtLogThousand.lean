/-
"Every Context Casts a Shadow", Table 1, and "Scoped Spectral Memory", Section 5: the length
`log 1000`.

The certificate for `k = 3/2`, `α = 0` and `L = log 1000`. The rows of `Q` are the
coefficients of 13 test vectors, approximations of the eigenfunctions, which were found with
floating point numbers. Nothing is assumed about them: `ptLogThousand_check` is a computation with
integers in the kernel of Lean, and `Cert.sound` says what it proves.
-/
import KernelCertificates.Enclosure

namespace KernelCertificates

open EichlerKernel

/-- The data for `L = log 1000`. -/
def ptLogThousand : Cert where
  p := 3
  q := 2
  an := 0
  ad := 1
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨938693139936568982342364493605, 2⟩
  be := ⟨0, 0⟩
  bo := ⟨81951558353641751381951219640, 2⟩
  W := 7
  steps := 780
  M := 100
  R := 35478367382410
  Q := [[4594996435, 0, 2388613013, 0, 3457141827, 0, -10304910685, 0, 35120883514, 0,
      -46087008525, 0, 25627172594],
    [0, -6234573612, 0, -7163331042, 0, 15488934920, 0, -72870373081, 0, 107685001447, 0,
      -67988012818, 0],
    [4814790922, 0, -5604205222, 0, -24105809701, 0, 100669516174, 0, -323867064826, 0,
      428152062769, 0, -234291157153],
    [0, 14065740038, 0, -18834967694, 0, 132792718808, 0, -516664774682, 0, 781787152017, 0,
      -476923753696, 0],
    [4937892694, 0, -32737885522, 0, 97971266072, 0, -688479735898, 0, 2038153607918, 0,
      -2721160956916, 0, 1437980198863],
    [0, 18424068275, 0, 42339140416, 0, -766777334643, 0, 2587311098615, 0, -3995380442549,
      0, 2296800764726, 0],
    [4673401275, 0, -31294232966, 0, -448428626315, 0, 3257574896394, 0, -9165737313937, 0,
      12218195869609, 0, -6119668954223],
    [0, -38462581462, 0, 431007465722, 0, -2599053904919, 0, 8804839584744, 0,
      -13381356852457, 0, 7077432521768, 0],
    [5808180976, 0, -193813610211, 0, 1813976839086, 0, -9885453358238, 0, 27946244415160,
      0, -36052836776464, 0, 16795148108800],
    [0, -16997994057, 0, -384593741332, 0, 5542083429114, 0, -20094985310154, 0,
      27801065656169, 0, -13150054166537, 0],
    [3626163067, 0, 16854172502, 0, -2624123996122, 0, 20432714729731, 0, -57041096470711,
      0, 67210818409947, 0, -28412585660995],
    [0, -105570909650, 0, 2175259170681, 0, -12978885487177, 0, 32265871904441, 0,
      -35571345754757, 0, 14393510310046, 0],
    [9859607902, 0, -703900005321, 0, 8510335980352, 0, -38655964113387, 0, 80786185264908,
      0, -78779642847376, 0, 29065070490167]]
  g := 100000006324338933811735352375200204198102327407782
  tr := 6907225222316050378532694702249592534131 * 10 ^ 56
  K := 10 ^ 10
  r := 40000000000

/-- The pairs of integers that give the bounds for `σ_0, …, σ_3`. -/
def ptLogThousandBounds : List (ℕ × ℕ) :=
  [(37288501279, 37288501283), (19329341873, 19329341875), (7966986004, 7966986009),
    (2942475576, 2942475580)]

set_option maxRecDepth 100000 in
theorem ptLogThousand_check : ptLogThousand.check ptLogThousandBounds = true := by decide +kernel

lemma ptLogThousand_exp : 5.62341325190349080394951039776471 ≤ Real.exp (Real.log 1000 / 4) ∧
    Real.exp (Real.log 1000 / 4) ≤ 5.62341325190349080394951039776492 :=
  exp_log_quarter_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma ptLogThousand_length : (Real.log 1000 : ℝ) ≤ 6.9077552805 := by
  have h := Real.log_ten_eq
  have h2 := Real.log_two_lt_d9
  have h5 := Real.log_five_lt_d9
  rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, Real.log_pow]
  push_cast
  linarith

lemma ptLogThousand_fits : ptLogThousand.toParams.Fits (Real.log 1000) := by
  refine Params.fits_pt (P := ptLogThousand.toParams) (Real.log_pos (by norm_num))
    ptLogThousand_length rfl rfl rfl (by norm_num [ptLogThousand]) (by norm_num [ptLogThousand])
    (by norm_num) ptLogThousand_exp rfl ?_ ?_ ?_ ?_ ?_ <;> norm_num [ptLogThousand]

/-- **The eigenvalues of `T_PT` at `k = 3/2`, `L = log 1000`.** -/
theorem sigma_ptLogThousand :
    sigma (3 / 2) 0 0 (Real.log 1000) 0 ∈ Set.Icc (1.3183476 : ℝ) 1.3185352 ∧
    sigma (3 / 2) 0 0 (Real.log 1000) 1 ∈ Set.Icc (0.6833954 : ℝ) 0.6835830 ∧
    sigma (3 / 2) 0 0 (Real.log 1000) 2 ∈ Set.Icc (0.2816754 : ℝ) 0.2818631 ∧
    sigma (3 / 2) 0 0 (Real.log 1000) 3 ∈ Set.Icc (0.1040322 : ℝ) 0.1042198 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Cert.sigma_pt_bounds ptLogThousand_check ptLogThousand_fits ptLogThousand_length
      rfl rfl rfl 0 (by simp [ptLogThousandBounds]) (by norm_num) (by norm_num)
      (by norm_num [ptLogThousand, ptLogThousandBounds])
      (by norm_num [ptLogThousand, ptLogThousandBounds])
  · exact Cert.sigma_pt_bounds ptLogThousand_check ptLogThousand_fits ptLogThousand_length
      rfl rfl rfl 1 (by simp [ptLogThousandBounds]) (by norm_num) (by norm_num)
      (by norm_num [ptLogThousand, ptLogThousandBounds])
      (by norm_num [ptLogThousand, ptLogThousandBounds])
  · exact Cert.sigma_pt_bounds ptLogThousand_check ptLogThousand_fits ptLogThousand_length
      rfl rfl rfl 2 (by simp [ptLogThousandBounds]) (by norm_num) (by norm_num)
      (by norm_num [ptLogThousand, ptLogThousandBounds])
      (by norm_num [ptLogThousand, ptLogThousandBounds])
  · exact Cert.sigma_pt_bounds ptLogThousand_check ptLogThousand_fits ptLogThousand_length
      rfl rfl rfl 3 (by simp [ptLogThousandBounds]) (by norm_num) (by norm_num)
      (by norm_num [ptLogThousand, ptLogThousandBounds])
      (by norm_num [ptLogThousand, ptLogThousandBounds])

end KernelCertificates
