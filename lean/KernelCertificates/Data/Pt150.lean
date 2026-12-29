/-
"Shadow KV", Section 3: the length `1.5`.

The certificate for `k = 3/2`, `α = 0` and `L = 1.5`. The rows of `Q` are the
coefficients of 8 test vectors, approximations of the eigenfunctions, which were found with
floating point numbers. Nothing is assumed about them: `pt150_check` is a computation with
integers in the kernel of Lean, and `Cert.sound` says what it proves.
-/
import KernelCertificates.Enclosure

namespace KernelCertificates

open EichlerKernel

/-- The data for `L = 1.5`. -/
def pt150 : Cert where
  p := 3
  q := 2
  an := 0
  ad := 1
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨358357398350785946319360231553, 2⟩
  be := ⟨0, 0⟩
  bo := ⟨1627387069731268288194091534464, 2⟩
  W := 2
  steps := 70
  M := 20
  R := 11788
  Q := [[-8416904133, 0, -665210328, 0, -66803860, 0, -7477488, 0],
    [0, 40838034088, 0, 4560104086, 0, 515628289, 0, 61611653],
    [9315584222, 0, -218568449535, 0, -31479186793, 0, -4128301476, 0],
    [0, 92683750155, 0, -1190957783629, 0, -210289641780, 0, -31014873082],
    [-9376182935, 0, 730908256537, 0, -6514193320072, 0, -1418835061412, 0],
    [0, -144793449045, 0, 5233682578561, 0, -35663872000152, 0, -9094300772446],
    [9474536229, 0, -1557509474110, 0, 36494890586685, 0, -208808361707060, 0],
    [0, 199473333942, 0, -14024903420325, 0, 240770797081015, 0, -1162346127039557]]
  g := 100000000015783406338833485213694186061874998694220
  tr := 1500000000127853321046425791273415395874 * 10 ^ 56
  K := 10 ^ 10
  r := 40000000000

/-- The pairs of integers that give the bounds for `σ_0, …, σ_3`. -/
def pt150Bounds : List (ℕ × ℕ) :=
  [(14068237421, 14068237422), (891714230, 891714231), (38500530, 38500531),
    (1490831, 1490833)]

set_option maxRecDepth 100000 in
theorem pt150_check : pt150.check pt150Bounds = true := by decide +kernel

lemma pt150_exp : 1.45499141461820133605379369198741 ≤ Real.exp ((1.5 : ℝ) / 4) ∧
    Real.exp ((1.5 : ℝ) / 4) ≤ 1.45499141461820133605379369198762 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma pt150_fits : pt150.toParams.Fits (1.5 : ℝ) := by
  refine Params.fits_pt (P := pt150.toParams) (by norm_num)
    le_rfl rfl rfl rfl (by norm_num [pt150]) (by norm_num [pt150])
    (by norm_num) pt150_exp rfl ?_ ?_ ?_ ?_ ?_ <;> norm_num [pt150]

/-- **The eigenvalues of `T_PT` at `k = 3/2`, `L = 1.5`.** -/
theorem sigma_pt150 :
    sigma (3 / 2) 0 0 (1.5 : ℝ) 0 ∈ Set.Icc (0.4973873 : ℝ) 0.4973874 ∧
    sigma (3 / 2) 0 0 (1.5 : ℝ) 1 ∈ Set.Icc (0.0315268 : ℝ) 0.0315269 ∧
    sigma (3 / 2) 0 0 (1.5 : ℝ) 2 ∈ Set.Icc (0.0013611 : ℝ) 0.0013612 ∧
    sigma (3 / 2) 0 0 (1.5 : ℝ) 3 ∈ Set.Icc (0.0000527 : ℝ) 0.0000528 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Cert.sigma_pt_bounds pt150_check pt150_fits le_rfl
      rfl rfl rfl 0 (by simp [pt150Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt150, pt150Bounds])
      (by norm_num [pt150, pt150Bounds])
  · exact Cert.sigma_pt_bounds pt150_check pt150_fits le_rfl
      rfl rfl rfl 1 (by simp [pt150Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt150, pt150Bounds])
      (by norm_num [pt150, pt150Bounds])
  · exact Cert.sigma_pt_bounds pt150_check pt150_fits le_rfl
      rfl rfl rfl 2 (by simp [pt150Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt150, pt150Bounds])
      (by norm_num [pt150, pt150Bounds])
  · exact Cert.sigma_pt_bounds pt150_check pt150_fits le_rfl
      rfl rfl rfl 3 (by simp [pt150Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt150, pt150Bounds])
      (by norm_num [pt150, pt150Bounds])

end KernelCertificates
