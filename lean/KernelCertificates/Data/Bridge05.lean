/-
"The Measure Deformation Bridge", Appendix A: `α = 0.5`.

The certificate for `k = 3/2`, `α = 1 / 2` and `L = 4.605`. The rows of `Q` are the
coefficients of 14 test vectors, approximations of the eigenfunctions, which were found with
floating point numbers. Nothing is assumed about them: `bridge05_check` is a computation with
integers in the kernel of Lean, and `Cert.sound` says what it proves.
-/
import KernelCertificates.Enclosure

namespace KernelCertificates

open EichlerKernel

/-- The data for `L = 4.605`. -/
def bridge05 : Cert where
  p := 3
  q := 2
  an := 1
  ad := 2
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨818167752734504111943080881508, 2⟩
  be := ⟨-540975019059303280672875793196, 2⟩
  bo := ⟨661203056770742678508100071969, 2⟩
  W := 15
  steps := 320
  M := 90
  R := 109336805
  Q := [[-4060242927, 2056494910, -2056321721, 1267284574, -1186714210, 813461303, -599610143,
      231562996, -857390191, 1072913587, 606429715, -1039272547, -920298871, 954726668],
    [-4820704510, -8234000428, 1870375577, -5475460322, 2036830328, -3642229165, 1192627837,
      -1187538910, 2306968686, -4691298899, -1899242784, 4467568695, 2677575267,
      -4345285228],
    [3509484546, -10917975713, -15842155352, 375888593, -13700820457, 3326511556,
      -7712413892, -773391581, -14488599842, 12763642137, 11852205727, -14553965919,
      -16736740972, 11469755850],
    [4329282840, 16844867807, -22474689060, -26342628740, -4052954160, -32597374794,
      -285979456, -8706549473, 18753572261, -70450648252, -23297029792, 73894061214,
      27160845003, -70603523864],
    [-3906007068, 18976823629, 52788469067, -44516466561, -39090486310, -10663921446,
      -31971593502, -48599208113, -182473673417, 150937565949, 201385538305, -202099714079,
      -246169365836, 137925199341],
    [-4215051987, -25837449664, 60603069156, 139571276984, -75755761254, -58333593483,
      -86506067590, 102267609642, 115622596942, -839707424536, -253206901024, 1061505454052,
      226199880963, -932630452788],
    [3994171403, -27281339563, -106812725188, 161469457750, 279706990466, -35546414906,
      406698742976, -665284590734, -1639709228380, 1473566752714, 2647065778112,
      -2201927798917, -2669787414863, 1284036392791],
    [-4176954798, -34248116544, 118279698893, 346186443179, -441334262549, -334030421523,
      344642958196, -2537169900769, -494975771668, 7519662910457, 1680999781389,
      -11671354842455, -997303806020, 9079510583676],
    [4131394379, -37061259688, -196186714935, 464740223648, 1423170484447, -1688111178588,
      -4261950953908, 4252822186825, 11405418001708, -11289854741489, -24241900860172,
      16544826372807, 19722069021500, -8086443487468],
    [4133147858, 46255779989, -190395625806, -909497443443, 1226361134093, 5326057178286,
      -1691295105355, -18243262105817, -1594933054007, 51545281150326, 2159769575765,
      -89960169449742, 1461643984481, 60459928967927],
    [-3613237334, 38517233480, 199975120141, -524830383575, -757306742464, -289019986102,
      -10150379541333, 17703787296858, 67388340530340, -59716897362407, -135101784851577,
      72216866864654, 88019899515294, -28461500333631],
    [-3978438493, -40443341201, 263185356905, 630972291183, -2417194658082, 3113057930679,
      4223053964822, -63330345843890, 15054297515009, 262540125237176, -51461727195452,
      -427067924512289, 39570551415339, 244010707302044],
    [-6692310966, 77618754655, 755861162073, -2500090118520, -13803537150062,
      23025225303851, 91944247349057, -89499920262099, -276072585845146, 163327274700409,
      381071632714878, -133757628266578, -196779177271134, 36580278598609],
    [5102778776, 116779018868, -557205907802, -5051390023022, 9931573185766, 62453745560895,
      -64944508432005, -330717553299884, 192188640710834, 850389825150114, -262178031554323,
      -1048246968531537, 134071339099085, 496313752188819]]
  g := 100000000087248687117671368930364823764618576719984
  tr := 5691803732655043132308600625506923815041 * 10 ^ 56
  K := 10 ^ 10
  r := 200000000000

/-- The pairs of integers that give the bounds for `σ_0, …, σ_4`. -/
def bridge05Bounds : List (ℕ × ℕ) :=
  [(42650431414, 42650431416), (10648398397, 10648398432), (2777902126, 2777902165),
    (655979628, 655979647), (145713477, 145713494)]

set_option maxRecDepth 100000 in
theorem bridge05_check : bridge05.check bridge05Bounds = true := by decide +kernel

lemma bridge05_exp : 3.16214311919346946803527969739142 ≤ Real.exp ((4.605 : ℝ) / 4) ∧
    Real.exp ((4.605 : ℝ) / 4) ≤ 3.16214311919346946803527969739163 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma bridge05_exp_half : 3.16214311919346946803527969739142 ≤ Real.exp (1 / 2 * (4.605 : ℝ) / 2) ∧
    Real.exp (1 / 2 * (4.605 : ℝ) / 2) ≤ 3.16214311919346946803527969739163 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma bridge05_alpha : bridge05.α = 1 / 2 := by norm_num [Params.α, bridge05]

lemma bridge05_fits : bridge05.toParams.Fits (4.605 : ℝ) := by
  refine Params.fits_three_halves (P := bridge05.toParams) (by norm_num) le_rfl
    rfl rfl (by norm_num [bridge05]) bridge05_alpha (by norm_num [bridge05])
    (by norm_num) bridge05_exp (by norm_num) bridge05_exp_half ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  norm_num [bridge05]

/-- **The eigenvalues of `T_α` on `[-L, 0]`** at `k = 3/2`, `α = 1 / 2`, `L = 4.605`. -/
theorem sigma_bridge05 :
    sigma (3 / 2) (1 / 2) (-4.605) 0 0 ∈ Set.Icc (4.7682603 : ℝ) 4.7682604 ∧
    sigma (3 / 2) (1 / 2) (-4.605) 0 1 ∈ Set.Icc (1.1904764 : ℝ) 1.1904766 ∧
    sigma (3 / 2) (1 / 2) (-4.605) 0 2 ∈ Set.Icc (0.3105656 : ℝ) 0.3105658 ∧
    sigma (3 / 2) (1 / 2) (-4.605) 0 3 ∈ Set.Icc (0.0733376 : ℝ) 0.0733378 ∧
    sigma (3 / 2) (1 / 2) (-4.605) 0 4 ∈ Set.Icc (0.0162905 : ℝ) 0.0162907 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Cert.sigma_alpha_bounds bridge05_check bridge05_fits rfl rfl bridge05_alpha
      (by norm_num) bridge05_exp_half 0 (by simp [bridge05Bounds]) (by norm_num) (by norm_num)
      (by norm_num [bridge05, bridge05Bounds])
      (by norm_num [bridge05, bridge05Bounds])
  · exact Cert.sigma_alpha_bounds bridge05_check bridge05_fits rfl rfl bridge05_alpha
      (by norm_num) bridge05_exp_half 1 (by simp [bridge05Bounds]) (by norm_num) (by norm_num)
      (by norm_num [bridge05, bridge05Bounds])
      (by norm_num [bridge05, bridge05Bounds])
  · exact Cert.sigma_alpha_bounds bridge05_check bridge05_fits rfl rfl bridge05_alpha
      (by norm_num) bridge05_exp_half 2 (by simp [bridge05Bounds]) (by norm_num) (by norm_num)
      (by norm_num [bridge05, bridge05Bounds])
      (by norm_num [bridge05, bridge05Bounds])
  · exact Cert.sigma_alpha_bounds bridge05_check bridge05_fits rfl rfl bridge05_alpha
      (by norm_num) bridge05_exp_half 3 (by simp [bridge05Bounds]) (by norm_num) (by norm_num)
      (by norm_num [bridge05, bridge05Bounds])
      (by norm_num [bridge05, bridge05Bounds])
  · exact Cert.sigma_alpha_bounds bridge05_check bridge05_fits rfl rfl bridge05_alpha
      (by norm_num) bridge05_exp_half 4 (by simp [bridge05Bounds]) (by norm_num) (by norm_num)
      (by norm_num [bridge05, bridge05Bounds])
      (by norm_num [bridge05, bridge05Bounds])

end KernelCertificates
