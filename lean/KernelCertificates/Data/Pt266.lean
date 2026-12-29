/-
"Every Context Casts a Shadow", Table 1, and "Shadow KV", Section 3: the length `2.66`.

The certificate for `k = 3/2`, `α = 0` and `L = 2.66`. The rows of `Q` are the
coefficients of 9 test vectors, approximations of the eigenfunctions, which were found with
floating point numbers. Nothing is assumed about them: `pt266_check` is a computation with
integers in the kernel of Lean, and `Cert.sound` says what it proves.
-/
import KernelCertificates.Enclosure

namespace KernelCertificates

open EichlerKernel

/-- The data for `L = 2.66`. -/
def pt266 : Cert where
  p := 3
  q := 2
  an := 0
  ad := 1
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨581681269573873381685560338405, 2⟩
  be := ⟨0, 0⟩
  bo := ⟨1076389417495067788458256710772, 2⟩
  W := 3
  steps := 130
  M := 36
  R := 50760
  Q := [[6606657185, 0, 1350469661, 0, 354508652, 0, 98528682, 0, 38828655],
    [0, -19454310909, 0, -5693298422, 0, -1656859034, 0, -646831938, 0],
    [7210498871, 0, -61074597574, 0, -23318599642, 0, -7584362568, 0, -3341293081],
    [0, -43562477778, 0, 193005459533, 0, 89045221856, 0, 44850798540, 0],
    [7264031259, 0, -205678954625, 0, 603831107584, 0, 331643940188, 0, 200413941332],
    [0, 67527091208, 0, -861918312669, 0, 1715796404710, 0, 1806010505614, 0],
    [-7255293700, 0, 427993230271, 0, -3403680015051, 0, 4825711565163, 0, 7014222551779],
    [0, -100614462667, 0, 2669417020561, 0, -17333539216535, 0, 31687789364943, 0],
    [7861392004, 0, -830930135994, 0, 13455657952540, 0, -68761770193080, 0,
      108683085210292]]
  g := 100000000023197847240629880566268621459719527362659
  tr := 2659999993834219008525328531148666046152 * 10 ^ 56
  K := 10 ^ 10
  r := 40000000000

/-- The pairs of integers that give the bounds for `σ_0, …, σ_3`. -/
def pt266Bounds : List (ℕ × ℕ) :=
  [(22383695294, 22383695295), (3727664703, 3727664704), (437658732, 437658735),
    (45912550, 45912551)]

set_option maxRecDepth 100000 in
theorem pt266_check : pt266.check pt266Bounds = true := by decide +kernel

lemma pt266_exp : 1.94449052133683098234772075686640 ≤ Real.exp ((2.66 : ℝ) / 4) ∧
    Real.exp ((2.66 : ℝ) / 4) ≤ 1.94449052133683098234772075686661 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma pt266_fits : pt266.toParams.Fits (2.66 : ℝ) := by
  refine Params.fits_pt (P := pt266.toParams) (by norm_num)
    le_rfl rfl rfl rfl (by norm_num [pt266]) (by norm_num [pt266])
    (by norm_num) pt266_exp rfl ?_ ?_ ?_ ?_ ?_ <;> norm_num [pt266]

/-- **The eigenvalues of `T_PT` at `k = 3/2`, `L = 2.66`.** -/
theorem sigma_pt266 :
    sigma (3 / 2) 0 0 (2.66 : ℝ) 0 ∈ Set.Icc (0.7913831 : ℝ) 0.7913832 ∧
    sigma (3 / 2) 0 0 (2.66 : ℝ) 1 ∈ Set.Icc (0.1317928 : ℝ) 0.1317929 ∧
    sigma (3 / 2) 0 0 (2.66 : ℝ) 2 ∈ Set.Icc (0.0154735 : ℝ) 0.0154736 ∧
    sigma (3 / 2) 0 0 (2.66 : ℝ) 3 ∈ Set.Icc (0.0016232 : ℝ) 0.0016233 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Cert.sigma_pt_bounds pt266_check pt266_fits le_rfl
      rfl rfl rfl 0 (by simp [pt266Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt266, pt266Bounds])
      (by norm_num [pt266, pt266Bounds])
  · exact Cert.sigma_pt_bounds pt266_check pt266_fits le_rfl
      rfl rfl rfl 1 (by simp [pt266Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt266, pt266Bounds])
      (by norm_num [pt266, pt266Bounds])
  · exact Cert.sigma_pt_bounds pt266_check pt266_fits le_rfl
      rfl rfl rfl 2 (by simp [pt266Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt266, pt266Bounds])
      (by norm_num [pt266, pt266Bounds])
  · exact Cert.sigma_pt_bounds pt266_check pt266_fits le_rfl
      rfl rfl rfl 3 (by simp [pt266Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt266, pt266Bounds])
      (by norm_num [pt266, pt266Bounds])

end KernelCertificates
