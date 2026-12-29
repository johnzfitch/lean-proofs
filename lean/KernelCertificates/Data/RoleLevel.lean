/-
"Scoped Spectral Memory", Section 5: the role level, `k = 1.75`, `L = log 1000`.

The certificate for `k = 7/4`, `α = 0` and `L = log 1000`. The rows of `Q` are the
coefficients of 13 test vectors, approximations of the eigenfunctions, which were found with
floating point numbers. Nothing is assumed about them: `roleLevel_check` is a computation with
integers in the kernel of Lean, and `Cert.sound` says what it proves.
-/
import KernelCertificates.Enclosure

namespace KernelCertificates

open EichlerKernel

/-- The data for `L = log 1000`. -/
def roleLevel : Cert where
  p := 7
  q := 4
  an := 0
  ad := 1
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨938693139936568982342364493605, 2⟩
  be := ⟨0, 0⟩
  bo := ⟨48118463715222733382312466633, 2⟩
  W := 7
  steps := 820
  M := 100
  R := 12101030983985
  Q := [[4654040796, 0, 2874060764, 0, 5154966395, 0, -17529088502, 0, 59113426974, 0,
      -78699142328, 0, 43854400149],
    [0, -6388862515, 0, -9112714758, 0, 24663582782, 0, -111991858830, 0, 168632029923, 0,
      -106582174047, 0],
    [4818697967, 0, -5013499516, 0, -31940033233, 0, 147757392540, 0, -473417819265, 0,
      634332989436, 0, -347884597129],
    [0, 14404471973, 0, -22712368272, 0, 180479588342, 0, -697196540780, 0, 1071720610364,
      0, -654938998184, 0],
    [4952716365, 0, -34339811191, 0, 125147986281, 0, -896839165211, 0, 2672397458271, 0,
      -3608556598956, 0, 1912497417141],
    [0, 18186034058, 0, 59991633174, 0, -931286104334, 0, 3189677528916, 0, -4981809881569,
      0, 2873072878006, 0],
    [4645797515, 0, -27306640541, 0, -542768089606, 0, 3896597621745, 0, -11112777549126, 0,
      14945633433107, 0, -7516186802359],
    [0, 39713536732, 0, -466860344052, 0, 2938878203429, 0, -10139567872771, 0,
      15529942552410, 0, -8254728343154, 0],
    [5884944137, 0, -203556342758, 0, 1987723333410, 0, -11132678400567, 0, 31872085711935,
      0, -41412205168799, 0, 19393636865826],
    [0, 16524121280, 0, 426031358768, 0, -6047872096319, 0, 22037934589221, 0,
      -30690917308505, 0, 14609631240425, 0],
    [3605895952, 0, 23451467928, 0, -2843788190299, 0, 22181756468031, 0, -62320978589646,
      0, 73918417591454, 0, -31440161607421],
    [0, 107641758169, 0, -2255936902132, 0, 13639528604118, 0, -34275335217261, 0,
      38128897025275, 0, -15547694898456, 0],
    [9938421343, 0, -722706792183, 0, 8861957286274, 0, -40714960648499, 0, 85902979390150,
      0, -84452170892903, 0, 31377966929797]]
  g := 100000002536155064969516238742734645806183326390485
  tr := 6906834328798932178792063646979754660675 * 10 ^ 56
  K := 10 ^ 10
  r := 40000000000

/-- The pairs of integers that give the bounds for `σ_0, …, σ_3`. -/
def roleLevelBounds : List (ℕ × ℕ) :=
  [(35061336991, 35061336993), (19710769267, 19710769269), (8827020544, 8827020548),
    (3491605587, 3491605591)]

set_option maxRecDepth 100000 in
theorem roleLevel_check : roleLevel.check roleLevelBounds = true := by decide +kernel

lemma roleLevel_exp : 5.62341325190349080394951039776471 ≤ Real.exp (Real.log 1000 / 4) ∧
    Real.exp (Real.log 1000 / 4) ≤ 5.62341325190349080394951039776492 :=
  exp_log_quarter_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma roleLevel_length : (Real.log 1000 : ℝ) ≤ 6.9077552805 := by
  have h := Real.log_ten_eq
  have h2 := Real.log_two_lt_d9
  have h5 := Real.log_five_lt_d9
  rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, Real.log_pow]
  push_cast
  linarith

lemma roleLevel_k : roleLevel.k = 7 / 4 := by norm_num [Params.k, roleLevel]

lemma roleLevel_cosh :
    0.02405923185761136669115623331640 ≤ Real.cosh (Real.log 1000 / 4) ^ (-(2 * roleLevel.k)) ∧
    Real.cosh (Real.log 1000 / 4) ^ (-(2 * roleLevel.k)) ≤ 0.02405923185761136669115623331661 := by
  have h := cosh_rpow_bounds 7 2 (z₁ := 0.02405923185761136669115623331640)
    (z₂ := 0.02405923185761136669115623331661) (by norm_num) (by norm_num)
    roleLevel_exp (by norm_num) (by norm_num) (by norm_num)
  have e : -(((7 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = -(2 * roleLevel.k) := by
    rw [roleLevel_k]; norm_num
  rwa [e] at h

lemma roleLevel_fits : roleLevel.toParams.Fits (Real.log 1000) := by
  refine Params.fits_of_bounds (P := roleLevel.toParams) (w₁ := 1) (w₂ := 1)
    (Real.log_pos (by norm_num)) roleLevel_length (by norm_num [roleLevel])
    (by norm_num [roleLevel]) (by norm_num [roleLevel]) (by norm_num [roleLevel])
    (tanh_bounds (by norm_num) roleLevel_exp.1 roleLevel_exp.2) (by norm_num)
    roleLevel_cosh le_rfl (by norm_num [Params.α, roleLevel]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  norm_num [roleLevel]

lemma roleLevel_two_rpow :
    3.363585661014858 ≤ (2 : ℝ) ^ (7 / 4 : ℝ) ∧ (2 : ℝ) ^ (7 / 4 : ℝ) ≤ 3.363585661014859 := by
  have h : ((2 : ℝ) ^ (7 / 4 : ℝ)) ^ 4 = 2 ^ 7 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast]; norm_num
  have h0 : (0 : ℝ) ≤ 2 ^ (7 / 4 : ℝ) := by positivity
  constructor
  · refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) h0 ?_
    rw [h]; norm_num
  · refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
    rw [h]; norm_num

/-- **The eigenvalues of `T_PT` at `k = 7/4`, `L = log 1000`.** -/
theorem sigma_roleLevel :
    sigma (7 / 4) 0 0 (Real.log 1000) 0 ∈ Set.Icc (1.0423797 : ℝ) 1.0426537 ∧
    sigma (7 / 4) 0 0 (Real.log 1000) 1 ∈ Set.Icc (0.5860046 : ℝ) 0.5862786 ∧
    sigma (7 / 4) 0 0 (Real.log 1000) 2 ∈ Set.Icc (0.2624288 : ℝ) 0.2627028 ∧
    sigma (7 / 4) 0 0 (Real.log 1000) 3 ∈ Set.Icc (0.1038060 : ℝ) 0.1040800 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Cert.sigma_zero_bounds roleLevel_check roleLevel_fits roleLevel_length
      roleLevel_k rfl roleLevel_two_rpow 0 (by simp [roleLevelBounds]) (by norm_num) (by norm_num)
      (by norm_num [roleLevel, roleLevelBounds])
      (by norm_num [roleLevel, roleLevelBounds])
  · exact Cert.sigma_zero_bounds roleLevel_check roleLevel_fits roleLevel_length
      roleLevel_k rfl roleLevel_two_rpow 1 (by simp [roleLevelBounds]) (by norm_num) (by norm_num)
      (by norm_num [roleLevel, roleLevelBounds])
      (by norm_num [roleLevel, roleLevelBounds])
  · exact Cert.sigma_zero_bounds roleLevel_check roleLevel_fits roleLevel_length
      roleLevel_k rfl roleLevel_two_rpow 2 (by simp [roleLevelBounds]) (by norm_num) (by norm_num)
      (by norm_num [roleLevel, roleLevelBounds])
      (by norm_num [roleLevel, roleLevelBounds])
  · exact Cert.sigma_zero_bounds roleLevel_check roleLevel_fits roleLevel_length
      roleLevel_k rfl roleLevel_two_rpow 3 (by simp [roleLevelBounds]) (by norm_num) (by norm_num)
      (by norm_num [roleLevel, roleLevelBounds])
      (by norm_num [roleLevel, roleLevelBounds])

end KernelCertificates
