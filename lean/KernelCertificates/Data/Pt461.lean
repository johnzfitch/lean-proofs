/-
"Every Context Casts a Shadow", Table 1, and "Shadow KV", Section 3: the length `4.61`.

The certificate for `k = 3/2`, `α = 0` and `L = 4.61`. The rows of `Q` are the
coefficients of 11 test vectors, approximations of the eigenfunctions, which were found with
floating point numbers. Nothing is assumed about them: `pt461_check` is a computation with
integers in the kernel of Lean, and `Cert.sound` says what it proves.
-/
import KernelCertificates.Enclosure

namespace KernelCertificates

open EichlerKernel

/-- The data for `L = 4.61`. -/
def pt461 : Cert where
  p := 3
  q := 2
  an := 0
  ad := 1
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨818580582225249606537456369857, 2⟩
  be := ⟨0, 0⟩
  bo := ⟨379013320286355128801105666655, 2⟩
  W := 5
  steps := 260
  M := 70
  R := 329746282348
  Q := [[5354709439, 0, 2149950763, 0, 1069500725, 0, 859158153, 0, -278169225, 0, 918836085],
    [0, -10150475741, 0, -5811930778, 0, -4350692600, 0, 721333616, 0, -4805921057, 0],
    [-5724982594, 0, 18356454923, 0, 13695863775, 0, 14743492596, 0, -6937852631, 0,
      18526039623],
    [0, 22206314595, 0, -28161570847, 0, -47386989037, 0, 22807038248, 0, -77581952449, 0],
    [-5776101669, 0, 64451815214, 0, -27992985612, 0, -142064661233, 0, 141024430993, 0,
      -262705915592],
    [0, 35208097043, 0, -186571236672, 0, 209551094009, 0, -456650108338, 0, 826105644412,
      0],
    [-5858763808, 0, 145341352362, 0, -505776809861, 0, 752953313738, 0, -1956706488134, 0,
      2466730717313],
    [0, -41405100919, 0, 284378367953, 0, 640342094184, 0, -4759817412774, 0, 5114812516069,
      0],
    [-5359450262, 0, 185565952060, 0, -399134304936, 0, -4257473582683, 0, 15617006412768,
      0, -13605260666495],
    [0, -90977301939, 0, 1867299217773, 0, -10396334811874, 0, 21454844923938, 0,
      -14747925565126, 0],
    [8371779716, 0, -631216170413, 0, 7699636443091, 0, -33021579779460, 0, 57900972988989,
      0, -35544899490630]]
  g := 100000000035914051133260861954085933266372700548906
  tr := 4609997054445929966003121273467891155974 * 10 ^ 56
  K := 10 ^ 10
  r := 40000000000

/-- The pairs of integers that give the bounds for `σ_0, …, σ_4`. -/
def pt461Bounds : List (ℕ × ℕ) :=
  [(31423619954, 31423619955), (10958629240, 10958629241), (2862996581, 2862996588),
    (667242801, 667242802), (147470913, 147470915)]

set_option maxRecDepth 100000 in
theorem pt461_check : pt461.check pt461Bounds = true := by decide +kernel

lemma pt461_exp : 3.16609826954643838831395929964074 ≤ Real.exp ((4.61 : ℝ) / 4) ∧
    Real.exp ((4.61 : ℝ) / 4) ≤ 3.16609826954643838831395929964095 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma pt461_fits : pt461.toParams.Fits (4.61 : ℝ) := by
  refine Params.fits_pt (P := pt461.toParams) (by norm_num)
    le_rfl rfl rfl rfl (by norm_num [pt461]) (by norm_num [pt461])
    (by norm_num) pt461_exp rfl ?_ ?_ ?_ ?_ ?_ <;> norm_num [pt461]

/-- **The eigenvalues of `T_PT` at `k = 3/2`, `L = 4.61`.** -/
theorem sigma_pt461 :
    sigma (3 / 2) 0 0 (4.61 : ℝ) 0 ∈ Set.Icc (1.1109927 : ℝ) 1.1109938 ∧
    sigma (3 / 2) 0 0 (4.61 : ℝ) 1 ∈ Set.Icc (0.3874460 : ℝ) 0.3874471 ∧
    sigma (3 / 2) 0 0 (4.61 : ℝ) 2 ∈ Set.Icc (0.1012222 : ℝ) 0.1012233 ∧
    sigma (3 / 2) 0 0 (4.61 : ℝ) 3 ∈ Set.Icc (0.0235905 : ℝ) 0.0235917 ∧
    sigma (3 / 2) 0 0 (4.61 : ℝ) 4 ∈ Set.Icc (0.0052138 : ℝ) 0.0052150 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Cert.sigma_pt_bounds pt461_check pt461_fits le_rfl
      rfl rfl rfl 0 (by simp [pt461Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt461, pt461Bounds])
      (by norm_num [pt461, pt461Bounds])
  · exact Cert.sigma_pt_bounds pt461_check pt461_fits le_rfl
      rfl rfl rfl 1 (by simp [pt461Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt461, pt461Bounds])
      (by norm_num [pt461, pt461Bounds])
  · exact Cert.sigma_pt_bounds pt461_check pt461_fits le_rfl
      rfl rfl rfl 2 (by simp [pt461Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt461, pt461Bounds])
      (by norm_num [pt461, pt461Bounds])
  · exact Cert.sigma_pt_bounds pt461_check pt461_fits le_rfl
      rfl rfl rfl 3 (by simp [pt461Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt461, pt461Bounds])
      (by norm_num [pt461, pt461Bounds])
  · exact Cert.sigma_pt_bounds pt461_check pt461_fits le_rfl
      rfl rfl rfl 4 (by simp [pt461Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt461, pt461Bounds])
      (by norm_num [pt461, pt461Bounds])

end KernelCertificates
