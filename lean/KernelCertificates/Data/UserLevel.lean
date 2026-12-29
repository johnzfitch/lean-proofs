/-
"Scoped Spectral Memory", Appendix B: the user level, `k = 1.9`, `L = log 1000`.

The certificate for `k = 19/10`, `α = 0` and `L = log 1000`. The rows of `Q` are the
coefficients of 13 test vectors, approximations of the eigenfunctions, which were found with
floating point numbers. Nothing is assumed about them: `userLevel_check` is a computation with
integers in the kernel of Lean, and `Cert.sound` says what it proves.
-/
import KernelCertificates.Enclosure

namespace KernelCertificates

open EichlerKernel

/-- The data for `L = log 1000`. -/
def userLevel : Cert where
  p := 19
  q := 10
  an := 0
  ad := 1
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨938693139936568982342364493605, 2⟩
  be := ⟨0, 0⟩
  bo := ⟨34959440638510806888809834796, 2⟩
  W := 7
  steps := 820
  M := 100
  R := 27232001615909
  Q := [[4684846539, 0, 3162100268, 0, 6455712334, 0, -23539870337, 0, 79054098733, 0,
      -106132192498, 0, 59237453649],
    [0, -6466178743, 0, -10487569227, 0, 31973664625, 0, -142921400281, 0, 217520278200, 0,
      -137636789844, 0],
    [4822119436, 0, -4589449381, 0, -37740900282, 0, 184028251534, 0, -589157687637, 0,
      795615436052, 0, -437069099937],
    [0, -14617322670, 0, 25579784371, 0, -215132996558, 0, 829524089255, 0, -1286763184017,
      0, 787522225659, 0],
    [-4963343872, 0, 35425062311, 0, -144500232627, 0, 1045390998419, 0, -3129377978877, 0,
      4253905195820, 0, -2259168582782],
    [0, 18017006575, 0, 71745313647, 0, -1042424106868, 0, 3603104515004, 0, -5665473884937,
      0, 3274781468596, 0],
    [4628832082, 0, -24676823499, 0, -605074749997, 0, 4325045185554, 0, -12434754899250, 0,
      16813312363760, 0, -8478078556600],
    [0, 40485189503, 0, -489455253079, 0, 3157189747632, 0, -11008259123687, 0,
      16941608387569, 0, -9034003692679, 0],
    [-5932255403, 0, 209580866528, 0, -2097308952394, 0, 11931667273421, 0, -34415568344866,
      0, 44914567396381, 0, -21103619595736],
    [0, -16250098407, 0, -451342543155, 0, 6362972368926, 0, -23264145299377, 0,
      32532787074933, 0, -15547325789280, 0],
    [3594845678, 0, 27399100963, 0, -2978977298766, 0, 23274531691025, 0, -65655867699990,
      0, 78191721561062, 0, -33382744126030],
    [0, -108881330401, 0, 2305211163862, 0, -14048567208739, 0, 35532693474405, 0,
      -39742973780192, 0, 16281339671535, 0],
    [-9984739161, 0, 734084067270, 0, -9077914348635, 0, 41993924816467, 0, -89110326135531,
      0, 88034859010253, 0, -32848196584520]]
  g := 100000006284181428015044375709885668731626934848701
  tr := 6906501210956952050421147473247641004377 * 10 ^ 56
  K := 10 ^ 10
  r := 40000000000

/-- The pairs of integers that give the bounds for `σ_0, …, σ_3`. -/
def userLevelBounds : List (ℕ × ℕ) :=
  [(33892018301, 33892018305), (19832936319, 19832936323), (9276032852, 9276032861),
    (3810099136, 3810099144)]

set_option maxRecDepth 100000 in
theorem userLevel_check : userLevel.check userLevelBounds = true := by decide +kernel

lemma userLevel_exp : 5.62341325190349080394951039776471 ≤ Real.exp (Real.log 1000 / 4) ∧
    Real.exp (Real.log 1000 / 4) ≤ 5.62341325190349080394951039776492 :=
  exp_log_quarter_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma userLevel_length : (Real.log 1000 : ℝ) ≤ 6.9077552805 := by
  have h := Real.log_ten_eq
  have h2 := Real.log_two_lt_d9
  have h5 := Real.log_five_lt_d9
  rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, Real.log_pow]
  push_cast
  linarith

lemma userLevel_k : userLevel.k = 19 / 10 := by norm_num [Params.k, userLevel]

lemma userLevel_cosh :
    0.01747972031925540344440491739808 ≤ Real.cosh (Real.log 1000 / 4) ^ (-(2 * userLevel.k)) ∧
    Real.cosh (Real.log 1000 / 4) ^ (-(2 * userLevel.k)) ≤ 0.01747972031925540344440491739829 := by
  have h := cosh_rpow_bounds 19 5 (z₁ := 0.01747972031925540344440491739808)
    (z₂ := 0.01747972031925540344440491739829) (by norm_num) (by norm_num)
    userLevel_exp (by norm_num) (by norm_num) (by norm_num)
  have e : -(((19 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) = -(2 * userLevel.k) := by
    rw [userLevel_k]; norm_num
  rwa [e] at h

lemma userLevel_fits : userLevel.toParams.Fits (Real.log 1000) := by
  refine Params.fits_of_bounds (P := userLevel.toParams) (w₁ := 1) (w₂ := 1)
    (Real.log_pos (by norm_num)) userLevel_length (by norm_num [userLevel])
    (by norm_num [userLevel]) (by norm_num [userLevel]) (by norm_num [userLevel])
    (tanh_bounds (by norm_num) userLevel_exp.1 userLevel_exp.2) (by norm_num)
    userLevel_cosh le_rfl (by norm_num [Params.α, userLevel]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  norm_num [userLevel]

lemma userLevel_two_rpow :
    3.732131966147229 ≤ (2 : ℝ) ^ (19 / 10 : ℝ) ∧ (2 : ℝ) ^ (19 / 10 : ℝ) ≤ 3.732131966147230 := by
  have h : ((2 : ℝ) ^ (19 / 10 : ℝ)) ^ 10 = 2 ^ 19 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast]; norm_num
  have h0 : (0 : ℝ) ≤ 2 ^ (19 / 10 : ℝ) := by positivity
  constructor
  · refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) h0 ?_
    rw [h]; norm_num
  · refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by norm_num) ?_
    rw [h]; norm_num

/-- **The eigenvalues of `T_PT` at `k = 19/10`, `L = log 1000`.** -/
theorem sigma_userLevel :
    sigma (19 / 10) 0 0 (Real.log 1000) 0 ∈ Set.Icc (0.9081141 : ℝ) 0.9084503 ∧
    sigma (19 / 10) 0 0 (Real.log 1000) 1 ∈ Set.Icc (0.5314103 : ℝ) 0.5317466 ∧
    sigma (19 / 10) 0 0 (Real.log 1000) 2 ∈ Set.Icc (0.2485451 : ℝ) 0.2488813 ∧
    sigma (19 / 10) 0 0 (Real.log 1000) 3 ∈ Set.Icc (0.1020890 : ℝ) 0.1024253 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Cert.sigma_zero_bounds userLevel_check userLevel_fits userLevel_length
      userLevel_k rfl userLevel_two_rpow 0 (by simp [userLevelBounds]) (by norm_num) (by norm_num)
      (by norm_num [userLevel, userLevelBounds])
      (by norm_num [userLevel, userLevelBounds])
  · exact Cert.sigma_zero_bounds userLevel_check userLevel_fits userLevel_length
      userLevel_k rfl userLevel_two_rpow 1 (by simp [userLevelBounds]) (by norm_num) (by norm_num)
      (by norm_num [userLevel, userLevelBounds])
      (by norm_num [userLevel, userLevelBounds])
  · exact Cert.sigma_zero_bounds userLevel_check userLevel_fits userLevel_length
      userLevel_k rfl userLevel_two_rpow 2 (by simp [userLevelBounds]) (by norm_num) (by norm_num)
      (by norm_num [userLevel, userLevelBounds])
      (by norm_num [userLevel, userLevelBounds])
  · exact Cert.sigma_zero_bounds userLevel_check userLevel_fits userLevel_length
      userLevel_k rfl userLevel_two_rpow 3 (by simp [userLevelBounds]) (by norm_num) (by norm_num)
      (by norm_num [userLevel, userLevelBounds])
      (by norm_num [userLevel, userLevelBounds])

end KernelCertificates
