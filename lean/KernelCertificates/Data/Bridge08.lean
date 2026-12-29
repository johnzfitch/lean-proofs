/-
"The Measure Deformation Bridge", Appendix A: `α = 0.8`.

The certificate for `k = 3/2`, `α = 4 / 5` and `L = 4.605`. The rows of `Q` are the
coefficients of 15 test vectors, approximations of the eigenfunctions, which were found with
floating point numbers. Nothing is assumed about them: `bridge08_check` is a computation with
integers in the kernel of Lean, and `Cert.sound` says what it proves.
-/
import KernelCertificates.Enclosure

namespace KernelCertificates

open EichlerKernel

/-- The data for `L = 4.605`. -/
def bridge08 : Cert where
  p := 3
  q := 2
  an := 4
  ad := 5
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨818167752734504111943080881508, 2⟩
  be := ⟨-1169170541365049355881900498012, 2⟩
  bo := ⟨1229428837238090411549459859844, 2⟩
  W := 30
  steps := 320
  M := 90
  R := 1031146556
  Q := [[3033031650, -2113081295, 1854540122, -1368756970, 1129139685, -877325374, 797249963,
      -406811141, -28392904, -832881770, 1541930477, 688403333, -1570821955, -860159727,
      1163882281],
    [6027249206, 5952385458, -2724285846, 5008977534, -2944554098, 3641225150, -2730192769,
      1701193271, 683083188, 4132727638, -7165179468, -3638259125, 7607417044, 4397796838,
      -5412456881],
    [-717131355, 15610492780, 12068321451, -566461106, 11786595085, -4513883572,
      10962341032, -2216289132, -2041932590, -11031470653, 28275582720, 11384055205,
      -30060330783, -12774015528, 22342854360],
    [-5609152618, -8993629793, 33141954912, 21110429815, 7647736205, 28019297424,
      -10650121049, 12321345904, 24075838070, 57702460666, -89595622654, -59595632184,
      104444913695, 66271388688, -67350864701],
    [1382725037, -26443626841, -34157902275, 65414337083, 27419793220, 25952685233,
      76404137664, 23477833116, -64552849302, -92720913111, 372333019001, 134378537574,
      -427430176276, -127712348455, 310756831306],
    [5584421264, 13530957693, -87215731538, -97712132912, 125361173252, 42315269239,
      4907816023, -48308327037, 417711154387, 648911555400, -1015612194018, -847116280495,
      1291094638802, 830379084473, -747469488599],
    [1589811387, -37841556528, -66415755409, 242005676429, 256102228891, -160955511182,
      -215834142458, -390512141401, 1211157007027, 569060913763, -4005879236089,
      -1222813785723, 5114994668337, 918770239854, -3520873624312],
    [5546170096, 17478451015, -162967530333, -228047841153, 537026099616, 290958520267,
      557125425154, 1782092146602, -4251286550339, -5629848362786, 9282687289254,
      9298468447381, -12289737908217, -7804883929243, 6278159667472],
    [1632682902, -49505720027, -98691794280, 594761478740, 543841723486, -1528321033909,
      1295423272046, 932589227027, -12775940694957, -2282755522569, 33168186718144,
      6096478173316, -46772042417629, -2947268722431, 29796662760912],
    [-5668662186, -23220154125, 289480249738, 560523070391, -2384115853081, -3632872534198,
      8584718993215, 13011879926062, -26028443647187, -38710617165726, 64108926135295,
      71882786729142, -80758426668665, -50854590540673, 35649036377720],
    [1942066830, -61177979702, -194544546086, 1159972399567, 2968970698378, -5275904848000,
      -18955261756026, 6465709398908, 76178670999351, 97746410766, -204224875729143,
      6719505086578, 301086588583600, -13993471510486, -174417553043320],
    [4980467272, 18808332180, -300094562823, -340535965284, 1586366509616, -2371284307109,
      12828593993404, 46972759723019, -111874693247335, -204125418245950, 290396879679142,
      346440298472529, -308451475429237, -205107228441309, 112687074769727],
    [-1153006825, 67225718824, 73712597673, -1663418371290, 1121854337657, 8519528140387,
      -37626019243884, 6422102512640, 279115888718142, -126086088979278, -866872627570564,
      269134980568368, 1211556718637993, -173420163215297, -628489331558247],
    [7941768951, 70069865676, -923661712285, -3418685284434, 17601986874902, 45966047161901,
      -124747462537195, -259067131692953, 412344533003001, 699185288083434,
      -673543244899305, -895938160527257, 509390854526941, 437916728662377,
      -131672420702628],
    [4977612050, -119968507000, -832874243279, 5184909325773, 22063297084371,
      -64108954041168, -215117771943935, 339654562928276, 986215375172628, -873991064782818,
      -2299739929883499, 1078197654794967, 2640635064958405, -510912808529228,
      -1184582133928934]]
  g := 100000000238564150373677098197448833524768054007907
  tr := 7688304768255996290392287054751200381564 * 10 ^ 56
  K := 10 ^ 10
  r := 200000000000

/-- The pairs of integers that give the bounds for `σ_0, …, σ_4`. -/
def bridge08Bounds : List (ℕ × ℕ) :=
  [(62213249577, 62213249579), (11141592299, 11141592310), (2701350306, 2701350325),
    (643208304, 643208343), (144235101, 144235120)]

set_option maxRecDepth 100000 in
theorem bridge08_check : bridge08.check bridge08Bounds = true := by decide +kernel

lemma bridge08_exp : 3.16214311919346946803527969739142 ≤ Real.exp ((4.605 : ℝ) / 4) ∧
    Real.exp ((4.605 : ℝ) / 4) ≤ 3.16214311919346946803527969739163 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma bridge08_exp_half : 6.30914393902481590400635507341597 ≤ Real.exp (4 / 5 * (4.605 : ℝ) / 2) ∧
    Real.exp (4 / 5 * (4.605 : ℝ) / 2) ≤ 6.30914393902481590400635507341618 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma bridge08_alpha : bridge08.α = 4 / 5 := by norm_num [Params.α, bridge08]

lemma bridge08_fits : bridge08.toParams.Fits (4.605 : ℝ) := by
  refine Params.fits_three_halves (P := bridge08.toParams) (by norm_num) le_rfl
    rfl rfl (by norm_num [bridge08]) bridge08_alpha (by norm_num [bridge08])
    (by norm_num) bridge08_exp (by norm_num) bridge08_exp_half ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  norm_num [bridge08]

/-- **The eigenvalues of `T_α` on `[-L, 0]`** at `k = 3/2`, `α = 4 / 5`, `L = 4.605`. -/
theorem sigma_bridge08 :
    sigma (3 / 2) (4 / 5) (-4.605) 0 0 ∈ Set.Icc (13.8774070 : ℝ) 13.8774072 ∧
    sigma (3 / 2) (4 / 5) (-4.605) 0 1 ∈ Set.Icc (2.4852650 : ℝ) 2.4852651 ∧
    sigma (3 / 2) (4 / 5) (-4.605) 0 2 ∈ Set.Icc (0.6025683 : ℝ) 0.6025685 ∧
    sigma (3 / 2) (4 / 5) (-4.605) 0 3 ∈ Set.Icc (0.1434752 : ℝ) 0.1434754 ∧
    sigma (3 / 2) (4 / 5) (-4.605) 0 4 ∈ Set.Icc (0.0321733 : ℝ) 0.0321735 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Cert.sigma_alpha_bounds bridge08_check bridge08_fits rfl rfl bridge08_alpha
      (by norm_num) bridge08_exp_half 0 (by simp [bridge08Bounds]) (by norm_num) (by norm_num)
      (by norm_num [bridge08, bridge08Bounds])
      (by norm_num [bridge08, bridge08Bounds])
  · exact Cert.sigma_alpha_bounds bridge08_check bridge08_fits rfl rfl bridge08_alpha
      (by norm_num) bridge08_exp_half 1 (by simp [bridge08Bounds]) (by norm_num) (by norm_num)
      (by norm_num [bridge08, bridge08Bounds])
      (by norm_num [bridge08, bridge08Bounds])
  · exact Cert.sigma_alpha_bounds bridge08_check bridge08_fits rfl rfl bridge08_alpha
      (by norm_num) bridge08_exp_half 2 (by simp [bridge08Bounds]) (by norm_num) (by norm_num)
      (by norm_num [bridge08, bridge08Bounds])
      (by norm_num [bridge08, bridge08Bounds])
  · exact Cert.sigma_alpha_bounds bridge08_check bridge08_fits rfl rfl bridge08_alpha
      (by norm_num) bridge08_exp_half 3 (by simp [bridge08Bounds]) (by norm_num) (by norm_num)
      (by norm_num [bridge08, bridge08Bounds])
      (by norm_num [bridge08, bridge08Bounds])
  · exact Cert.sigma_alpha_bounds bridge08_check bridge08_fits rfl rfl bridge08_alpha
      (by norm_num) bridge08_exp_half 4 (by simp [bridge08Bounds]) (by norm_num) (by norm_num)
      (by norm_num [bridge08, bridge08Bounds])
      (by norm_num [bridge08, bridge08Bounds])

end KernelCertificates
