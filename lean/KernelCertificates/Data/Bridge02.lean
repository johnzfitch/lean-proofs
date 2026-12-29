/-
"The Measure Deformation Bridge", Appendix A: `α = 0.2`.

The certificate for `k = 3/2`, `α = 1 / 5` and `L = 4.605`. The rows of `Q` are the
coefficients of 14 test vectors, approximations of the eigenfunctions, which were found with
floating point numbers. Nothing is assumed about them: `bridge02_check` is a computation with
integers in the kernel of Lean, and `Cert.sound` says what it proves.
-/
import KernelCertificates.Enclosure

namespace KernelCertificates

open EichlerKernel

/-- The data for `L = 4.605`. -/
def bridge02 : Cert where
  p := 3
  q := 2
  an := 1
  ad := 5
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨818167752734504111943080881508, 2⟩
  be := ⟨-181325668097416134865762966120, 2⟩
  bo := ⟨421206017226409923373199241702, 2⟩
  W := 8
  steps := 320
  M := 90
  R := 12348475
  Q := [[-5076754836, 1159654095, -2138367135, 689676904, -1138279448, 428194658, -553117249,
      147367708, -753388490, 488950775, 517600588, -449739617, -783177724, 447285377],
    [-2285486841, -9814549748, 722349560, -5823409584, 805508949, -3564045276, 463954417,
      -1475560576, 915310635, -3475558744, -758435686, 2968692416, 1045002635, -3358850244],
    [5349074948, -4609169213, -17950311874, 162316934, -14538680641, 1330450700,
      -7939020245, -186304993, -14031817115, 4762158207, 11098457503, -5357747239,
      -15677193911, 4318583720],
    [1923482668, 21398874746, -9360230041, -29375388828, -1601425715, -33841865331,
      -135213074, -13714966585, 7811161847, -58480822209, -9644920227, 57483171562,
      11027202317, -61112988592],
    [-5470244537, 8137670703, 63343520141, -18497669870, -42899257123, -4532447676,
      -35644154462, -18462197771, -185805646822, 57969034001, 199624554527, -77369380505,
      -243509490952, 53473213698],
    [-1855198984, -33136661524, 25665686268, 162421217723, -31390111739, -53077746194,
      -36324104369, 51439967830, 50184803069, -728070863405, -106860604922, 901473749150,
      93973309061, -852540115713],
    [5485587504, -11769073288, -131700640606, 68163561553, 325834040239, -16905687956,
      433045866949, -263003301046, -1712641392544, 575641241419, 2718463085319,
      -862251502030, -2728057333049, 505096066649],
    [-1833228945, -44522918549, 50520553881, 424317548859, -186193843432, -483254321304,
      150980221450, -2268498677120, -229455849429, 6712925388319, 726266390417,
      -10604630627829, -429387044406, 8617852192649],
    [5606022398, -15994414638, -243512892207, 195882855190, 1653952315942, -693411321752,
      -4667110152671, 1698939217113, 12099401218964, -4489383093427, -25533745190881,
      6587274854664, 20597390236069, -3214916083497],
    [1807757876, 58921969498, -81238258496, -1058806569073, 510829723450, 5581486467177,
      -657105285003, -17223161007259, -820849750605, 48058389636092, 1132505643430,
      -86359797271772, 458414266993, 59098905608336],
    [-4969349544, 16785016995, 261555918121, -227835400454, -1076518373413, -72437390304,
      -10678117504478, 7143570109148, 72738527713812, -24168273626620, -144508963336906,
      29120094922500, 92992964125195, -11412735261509],
    [-1743567825, -56302399600, 113888784431, 954811646299, -1046055947272, 1378562139480,
      1946501877238, -60124804926439, 5663994065347, 261114285586900, -20357490037336,
      -427659198663933, 15756799286828, 243721579843642],
    [-8390346027, 33002595506, 899091803469, -1048095912053, -15793936435684, 9547015062762,
      102083942244348, -36777755110908, -299217663419887, 66601531700756, 404924531653909,
      -54159769188592, -205660569297550, 14698683536309],
    [2163470862, 135837197614, -232786815315, -5646475909537, 4102534493987, 67695903757657,
      -26586715582048, -349753677717786, 78099314213082, 881323238918274, -105886372304625,
      -1068118207676701, 53865193930919, 498480111602965]]
  g := 100000000062215583831735728207858291945316331205761
  tr := 4769490629452798293366454667664465844440 * 10 ^ 56
  K := 10 ^ 10
  r := 200000000000

/-- The pairs of integers that give the bounds for `σ_0, …, σ_4`. -/
def bridge02Bounds : List (ℕ × ℕ) :=
  [(33173030507, 33173030509), (10832069772, 10832069791), (2840714438, 2840714440),
    (662915706, 662915725), (146461377, 146461385)]

set_option maxRecDepth 100000 in
theorem bridge02_check : bridge02.check bridge02Bounds = true := by decide +kernel

lemma bridge02_exp : 3.16214311919346946803527969739142 ≤ Real.exp ((4.605 : ℝ) / 4) ∧
    Real.exp ((4.605 : ℝ) / 4) ≤ 3.16214311919346946803527969739163 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma bridge02_exp_half : 1.58486622002923280701948975839329 ≤ Real.exp (1 / 5 * (4.605 : ℝ) / 2) ∧
    Real.exp (1 / 5 * (4.605 : ℝ) / 2) ≤ 1.58486622002923280701948975839350 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma bridge02_alpha : bridge02.α = 1 / 5 := by norm_num [Params.α, bridge02]

lemma bridge02_fits : bridge02.toParams.Fits (4.605 : ℝ) := by
  refine Params.fits_three_halves (P := bridge02.toParams) (by norm_num) le_rfl
    rfl rfl (by norm_num [bridge02]) bridge02_alpha (by norm_num [bridge02])
    (by norm_num) bridge02_exp (by norm_num) bridge02_exp_half ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  norm_num [bridge02]

/-- **The eigenvalues of `T_α` on `[-L, 0]`** at `k = 3/2`, `α = 1 / 5`, `L = 4.605`. -/
theorem sigma_bridge02 :
    sigma (3 / 2) (1 / 5) (-4.605) 0 0 ∈ Set.Icc (1.8588004 : ℝ) 1.8588005 ∧
    sigma (3 / 2) (1 / 5) (-4.605) 0 1 ∈ Set.Icc (0.6069585 : ℝ) 0.6069587 ∧
    sigma (3 / 2) (1 / 5) (-4.605) 0 2 ∈ Set.Icc (0.1591751 : ℝ) 0.1591752 ∧
    sigma (3 / 2) (1 / 5) (-4.605) 0 3 ∈ Set.Icc (0.0371454 : ℝ) 0.0371456 ∧
    sigma (3 / 2) (1 / 5) (-4.605) 0 4 ∈ Set.Icc (0.0082067 : ℝ) 0.0082068 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Cert.sigma_alpha_bounds bridge02_check bridge02_fits rfl rfl bridge02_alpha
      (by norm_num) bridge02_exp_half 0 (by simp [bridge02Bounds]) (by norm_num) (by norm_num)
      (by norm_num [bridge02, bridge02Bounds])
      (by norm_num [bridge02, bridge02Bounds])
  · exact Cert.sigma_alpha_bounds bridge02_check bridge02_fits rfl rfl bridge02_alpha
      (by norm_num) bridge02_exp_half 1 (by simp [bridge02Bounds]) (by norm_num) (by norm_num)
      (by norm_num [bridge02, bridge02Bounds])
      (by norm_num [bridge02, bridge02Bounds])
  · exact Cert.sigma_alpha_bounds bridge02_check bridge02_fits rfl rfl bridge02_alpha
      (by norm_num) bridge02_exp_half 2 (by simp [bridge02Bounds]) (by norm_num) (by norm_num)
      (by norm_num [bridge02, bridge02Bounds])
      (by norm_num [bridge02, bridge02Bounds])
  · exact Cert.sigma_alpha_bounds bridge02_check bridge02_fits rfl rfl bridge02_alpha
      (by norm_num) bridge02_exp_half 3 (by simp [bridge02Bounds]) (by norm_num) (by norm_num)
      (by norm_num [bridge02, bridge02Bounds])
      (by norm_num [bridge02, bridge02Bounds])
  · exact Cert.sigma_alpha_bounds bridge02_check bridge02_fits rfl rfl bridge02_alpha
      (by norm_num) bridge02_exp_half 4 (by simp [bridge02Bounds]) (by norm_num) (by norm_num)
      (by norm_num [bridge02, bridge02Bounds])
      (by norm_num [bridge02, bridge02Bounds])

end KernelCertificates
