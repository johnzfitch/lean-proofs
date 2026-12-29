/-
"Every Context Casts a Shadow", Table 1, and "Scoped Spectral Memory", Appendix B: the length
`log 100`.

The certificate for `k = 3/2`, `α = 0` and `L = log 100`. The rows of `Q` are the
coefficients of 11 test vectors, approximations of the eigenfunctions, which were found with
floating point numbers. Nothing is assumed about them: `ptLogHundred_check` is a computation with
integers in the kernel of Lean, and `Cert.sound` says what it proves.
-/
import KernelCertificates.Enclosure

namespace KernelCertificates

open EichlerKernel

/-- The data for `L = log 100`. -/
def ptLogHundred : Cert where
  p := 3
  q := 2
  an := 0
  ad := 1
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨818181818181818181818181818182, 2⟩
  be := ⟨0, 0⟩
  bo := ⟨380138561703186095507004483177, 2⟩
  W := 5
  steps := 260
  M := 70
  R := 290509466772
  Q := [[5356811903, 0, 2148632859, 0, 1068237733, 0, 854815533, 0, -272735037, 0, 911581149],
    [0, 10162826501, 0, 5814238934, 0, 4339509706, 0, -700979018, 0, 4777421674, 0],
    [-5727480917, 0, 18400287674, 0, 13722213703, 0, 14700172682, 0, -6836653260, 0,
      18425137425],
    [0, 22234994219, 0, -28299383931, 0, -47363501182, 0, 22489047297, 0, -77325962770, 0],
    [-5778642714, 0, 64601460009, 0, -28370079143, 0, -141844400556, 0, 139797341654, 0,
      -261974910952],
    [0, 35247430427, 0, -186996635177, 0, 209309876442, 0, -454118795478, 0, 825610689135,
      0],
    [-5860788000, 0, 145596573475, 0, -506859100133, 0, 750668408590, 0, -1949702773985, 0,
      2466572846970],
    [0, 41483707627, 0, -286235782588, 0, -633577828587, 0, 4759081217147, 0,
      -5125947990806, 0],
    [-5363619071, 0, 186227772750, 0, -406438764753, 0, -4241421814333, 0, 15628795862496,
      0, -13642456560437],
    [0, 91007737322, 0, -1870101849378, 0, 10423491448310, 0, -21534020261611, 0,
      14817935558997, 0],
    [-8369189498, 0, 631789409180, 0, -7715457158501, 0, 33125903895312, 0, -58146276177465,
      0, 35733120791484]]
  g := 100000000033085524844087535327304617623261087391505
  tr := 4605167296081251142617106624797898503589 * 10 ^ 56
  K := 10 ^ 10
  r := 40000000000

/-- The pairs of integers that give the bounds for `σ_0, …, σ_4`. -/
def ptLogHundredBounds : List (ℕ × ℕ) :=
  [(31406986192, 31406986193), (10939766631, 10939766632), (2854258107, 2854258111),
    (664317127, 664317130), (146628802, 146628805)]

set_option maxRecDepth 100000 in
theorem ptLogHundred_check : ptLogHundred.check ptLogHundredBounds = true := by decide +kernel

lemma ptLogHundred_exp : 3.16227766016837933199889354443261 ≤ Real.exp (Real.log 100 / 4) ∧
    Real.exp (Real.log 100 / 4) ≤ 3.16227766016837933199889354443282 :=
  exp_log_quarter_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma ptLogHundred_length : (Real.log 100 : ℝ) ≤ 4.6051701870 := by
  have h := Real.log_ten_eq
  have h2 := Real.log_two_lt_d9
  have h5 := Real.log_five_lt_d9
  rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.log_pow]
  push_cast
  linarith

lemma ptLogHundred_fits : ptLogHundred.toParams.Fits (Real.log 100) := by
  refine Params.fits_pt (P := ptLogHundred.toParams) (Real.log_pos (by norm_num))
    ptLogHundred_length rfl rfl rfl (by norm_num [ptLogHundred]) (by norm_num [ptLogHundred])
    (by norm_num) ptLogHundred_exp rfl ?_ ?_ ?_ ?_ ?_ <;> norm_num [ptLogHundred]

/-- **The eigenvalues of `T_PT` at `k = 3/2`, `L = log 100`.** -/
theorem sigma_ptLogHundred :
    sigma (3 / 2) 0 0 (Real.log 100) 0 ∈ Set.Icc (1.1104046 : ℝ) 1.1104057 ∧
    sigma (3 / 2) 0 0 (Real.log 100) 1 ∈ Set.Icc (0.3867791 : ℝ) 0.3867802 ∧
    sigma (3 / 2) 0 0 (Real.log 100) 2 ∈ Set.Icc (0.1009132 : ℝ) 0.1009143 ∧
    sigma (3 / 2) 0 0 (Real.log 100) 3 ∈ Set.Icc (0.0234871 : ℝ) 0.0234882 ∧
    sigma (3 / 2) 0 0 (Real.log 100) 4 ∈ Set.Icc (0.0051841 : ℝ) 0.0051852 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Cert.sigma_pt_bounds ptLogHundred_check ptLogHundred_fits ptLogHundred_length
      rfl rfl rfl 0 (by simp [ptLogHundredBounds]) (by norm_num) (by norm_num)
      (by norm_num [ptLogHundred, ptLogHundredBounds])
      (by norm_num [ptLogHundred, ptLogHundredBounds])
  · exact Cert.sigma_pt_bounds ptLogHundred_check ptLogHundred_fits ptLogHundred_length
      rfl rfl rfl 1 (by simp [ptLogHundredBounds]) (by norm_num) (by norm_num)
      (by norm_num [ptLogHundred, ptLogHundredBounds])
      (by norm_num [ptLogHundred, ptLogHundredBounds])
  · exact Cert.sigma_pt_bounds ptLogHundred_check ptLogHundred_fits ptLogHundred_length
      rfl rfl rfl 2 (by simp [ptLogHundredBounds]) (by norm_num) (by norm_num)
      (by norm_num [ptLogHundred, ptLogHundredBounds])
      (by norm_num [ptLogHundred, ptLogHundredBounds])
  · exact Cert.sigma_pt_bounds ptLogHundred_check ptLogHundred_fits ptLogHundred_length
      rfl rfl rfl 3 (by simp [ptLogHundredBounds]) (by norm_num) (by norm_num)
      (by norm_num [ptLogHundred, ptLogHundredBounds])
      (by norm_num [ptLogHundred, ptLogHundredBounds])
  · exact Cert.sigma_pt_bounds ptLogHundred_check ptLogHundred_fits ptLogHundred_length
      rfl rfl rfl 4 (by simp [ptLogHundredBounds]) (by norm_num) (by norm_num)
      (by norm_num [ptLogHundred, ptLogHundredBounds])
      (by norm_num [ptLogHundred, ptLogHundredBounds])

end KernelCertificates
