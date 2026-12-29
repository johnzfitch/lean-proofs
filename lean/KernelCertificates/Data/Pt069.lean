/-
"Every Context Casts a Shadow", Table 1, and "Shadow KV", Section 3: the length `0.69`.

The certificate for `k = 3/2`, `α = 0` and `L = 0.69`. The rows of `Q` are the
coefficients of 6 test vectors, approximations of the eigenfunctions, which were found with
floating point numbers. Nothing is assumed about them: `pt069_check` is a computation with
integers in the kernel of Lean, and `Cert.sound` says what it proves.
-/
import KernelCertificates.Enclosure

namespace KernelCertificates

open EichlerKernel

/-- The data for `L = 0.69`. -/
def pt069 : Cert where
  p := 3
  q := 2
  an := 0
  ad := 1
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨170809138258930179235541553434, 2⟩
  be := ⟨0, 0⟩
  bo := ⟨1913114272526796454923054810739, 2⟩
  W := 1
  steps := 40
  M := 10
  R := 2872
  Q := [[12125542421, 0, 220268762, 0, 5057590, 0],
    [0, 123165640804, 0, 3139204215, 0, 80985607],
    [13523594288, 0, -1395058694666, 0, -45796438035, 0],
    [0, 281565665117, 0, -16096942288823, 0, -646333858287],
    [13613437795, 0, -4677444139479, 0, 187237108888526, 0],
    [0, -441123773373, 0, 70657594965741, 0, -2181329039216751]]
  g := 100000000002424581019026661413624434260214792738766
  tr := 6899999999762072437096556266822442205171 * 10 ^ 55
  K := 10 ^ 10
  r := 40000000000

/-- The pairs of integers that give the bounds for `σ_0, …, σ_3`. -/
def pt069Bounds : List (ℕ × ℕ) :=
  [(6800192257, 6800192258), (98836782, 98836783), (962462, 962463),
    (8427, 8428)]

set_option maxRecDepth 100000 in
theorem pt069_check : pt069.check pt069Bounds = true := by decide +kernel

lemma pt069_exp : 1.18827182061498835972333979557208 ≤ Real.exp ((0.69 : ℝ) / 4) ∧
    Real.exp ((0.69 : ℝ) / 4) ≤ 1.18827182061498835972333979557229 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma pt069_fits : pt069.toParams.Fits (0.69 : ℝ) := by
  refine Params.fits_pt (P := pt069.toParams) (by norm_num)
    le_rfl rfl rfl rfl (by norm_num [pt069]) (by norm_num [pt069])
    (by norm_num) pt069_exp rfl ?_ ?_ ?_ ?_ ?_ <;> norm_num [pt069]

/-- **The eigenvalues of `T_PT` at `k = 3/2`, `L = 0.69`.** -/
theorem sigma_pt069 :
    sigma (3 / 2) 0 0 (0.69 : ℝ) 0 ∈ Set.Icc (0.2404231 : ℝ) 0.2404232 ∧
    sigma (3 / 2) 0 0 (0.69 : ℝ) 1 ∈ Set.Icc (0.0034944 : ℝ) 0.0034945 ∧
    sigma (3 / 2) 0 0 (0.69 : ℝ) 2 ∈ Set.Icc (0.0000340 : ℝ) 0.0000341 ∧
    sigma (3 / 2) 0 0 (0.69 : ℝ) 3 ∈ Set.Icc (0.0000002 : ℝ) 0.0000003 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Cert.sigma_pt_bounds pt069_check pt069_fits le_rfl
      rfl rfl rfl 0 (by simp [pt069Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt069, pt069Bounds])
      (by norm_num [pt069, pt069Bounds])
  · exact Cert.sigma_pt_bounds pt069_check pt069_fits le_rfl
      rfl rfl rfl 1 (by simp [pt069Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt069, pt069Bounds])
      (by norm_num [pt069, pt069Bounds])
  · exact Cert.sigma_pt_bounds pt069_check pt069_fits le_rfl
      rfl rfl rfl 2 (by simp [pt069Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt069, pt069Bounds])
      (by norm_num [pt069, pt069Bounds])
  · exact Cert.sigma_pt_bounds pt069_check pt069_fits le_rfl
      rfl rfl rfl 3 (by simp [pt069Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt069, pt069Bounds])
      (by norm_num [pt069, pt069Bounds])

end KernelCertificates
