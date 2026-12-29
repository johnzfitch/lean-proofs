/-
"The Measure Deformation Bridge", Section 2 and Appendix A: the operator `T_K`,
`α = 1`.

The certificate for `k = 3/2`, `α = 1` and `L = 4.605`. The rows of `Q` are the
coefficients of 15 test vectors, approximations of the eigenfunctions, which were found with
floating point numbers. Nothing is assumed about them: `bridge10_check` is a computation with
integers in the kernel of Lean, and `Cert.sound` says what it proves.
-/
import KernelCertificates.Enclosure

namespace KernelCertificates

open EichlerKernel

/-- The data for `L = 4.605`. -/
def bridge10 : Cert where
  p := 3
  q := 2
  an := 1
  ad := 1
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨818167752734504111943080881508, 2⟩
  be := ⟨-1881719034562292343273124505110, 2⟩
  bo := ⟨1919740095968932452819268331490, 2⟩
  W := 47
  steps := 320
  M := 90
  R := 4527153282
  Q := [[2469060661, -1943586337, 1673912000, -1301456771, 1055191395, -847374314, 781348531,
      -414677981, -116893497, -781531775, 1718197859, 629651495, -1791845640, -833941901,
      1264283468],
    [6215584024, 4405537263, -2940075246, 4638149638, -3307568536, 3648749641, -3256141161,
      1832148275, 1260229073, 4316837806, -9592111205, -3807372983, 10366701132, 4812506706,
      -7109039023],
    [1247362219, 17454698031, 8882633945, -562629204, 10364301121, -5313390134, 11343070774,
      -2948419050, -5242644873, -12969752773, 37011805613, 13366300104, -40597825132,
      -15740628613, 28246262661],
    [-5653110857, -2505627166, 38221703810, 16503760625, 9553503074, 24591278308,
      -13605293319, 11605919345, 34471501950, 56700780482, -122013264401, -60246544954,
      143401451448, 69012082926, -90578296707],
    [-535359306, -28786747904, -18448895774, 76037800914, 21328996429, 32152879307,
      76681300359, 25475405016, -103198503816, -102607732715, 457428786516, 152722713862,
      -535515273487, -151594739805, 365573002071],
    [5768223068, 3604096807, -97781371162, -62567534090, 147220345097, 36611425604,
      -3348980941, -45161140875, 549852956535, 600201555759, -1339061329020, -811095554396,
      1704011418063, 814572510926, -975423207906],
    [-265932609, -40896713999, -31350607600, 275385694841, 189159206917, -194281605927,
      -290028484485, -426367652505, 1531581185861, 573811227132, -4722823109743,
      -1341957195201, 6025707206032, 1045474934920, -3936043378725],
    [5772340017, 3997408795, -179744268274, -124493033623, 605667797649, 187549841485,
      734361056837, 1505738178242, -5402180612006, -5007831795915, 11936613908533,
      8534528548081, -15775951847770, -7325734420672, 8035553546834],
    [-206847650, -53155945596, -34385318720, 662681157330, 217302812925, -1706231914239,
      1930005257389, 783926332863, -14444790209068, -1852880043264, 37610367958479,
      6161227215605, -51970628127297, -2944916073001, 31923311558947],
    [-5944637317, -5523346541, 319790781519, 301008561347, -2750142230213, -2584748703843,
      10382625414657, 10699667445521, -32483179090799, -33503281980307, 80352682500676,
      63725169567216, -101341953721647, -46174443988557, 44922565907389],
    [155299611, -66086432405, -101137108121, 1310728381280, 2331848539950, -6303847068175,
      -18642415663701, 9194339405269, 82051091583028, -4612245969376, -219320989496121,
      14335790540213, 315508853102117, -20073800953556, -179832980826443],
    [5168318791, 424154077, -319165896214, -27904607096, 1588450166608, -2873747794966,
      16308789030392, 39810320378781, -136605035056072, -172845279735730, 355172063140328,
      301506879136726, -380034945540587, -183644195561317, 140188784298147],
    [625498119, 71147552300, -65981657087, -1779163929830, 2791152440707, 8713579510233,
      -43973865313105, 13040230385978, 286308854652302, -163340233297473, -863085356848839,
      339425203755330, 1203775210334132, -217687404130245, -628762559239175],
    [8721877295, 36563524894, -1045598502600, -2247027216484, 20382826316099,
      34274740147536, -147058350620061, -209477986318457, 493271276430951, 598505327006056,
      -815952368439496, -800227149273552, 624315069257441, 404272259210555,
      -163432468162973],
    [3001579941, -136819935401, -603743115895, 6050127400907, 17767813489114,
      -76147039866640, -185671077840956, 409217350222791, 894503482472123,
      -1065374865081958, -2165524422789394, 1327229260966894, 2560757853620783,
      -634174817336059, -1176378138228395]]
  g := 100000001047559282735189749931940842316979635977650
  tr := 9899140570964844155828454340499405256112 * 10 ^ 56
  K := 10 ^ 10
  r := 200000000000

/-- The pairs of integers that give the bounds for `σ_0, …, σ_4`. -/
def bridge10Bounds : List (ℕ × ℕ) :=
  [(83440106226, 83440106230), (12057530268, 12057530283), (2679180229, 2679180248),
    (632572483, 632572522), (142801932, 142801951)]

set_option maxRecDepth 100000 in
theorem bridge10_check : bridge10.check bridge10Bounds = true := by decide +kernel

lemma bridge10_exp : 3.16214311919346946803527969739142 ≤ Real.exp ((4.605 : ℝ) / 4) ∧
    Real.exp ((4.605 : ℝ) / 4) ≤ 3.16214311919346946803527969739163 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma bridge10_exp_half : 9.99914910626260445520613072375574 ≤ Real.exp (1 * (4.605 : ℝ) / 2) ∧
    Real.exp (1 * (4.605 : ℝ) / 2) ≤ 9.99914910626260445520613072375595 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma bridge10_alpha : bridge10.α = 1 := by norm_num [Params.α, bridge10]

lemma bridge10_fits : bridge10.toParams.Fits (4.605 : ℝ) := by
  refine Params.fits_three_halves (P := bridge10.toParams) (by norm_num) le_rfl
    rfl rfl (by norm_num [bridge10]) bridge10_alpha (by norm_num [bridge10])
    (by norm_num) bridge10_exp (by norm_num) bridge10_exp_half ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  norm_num [bridge10]

/-- **The eigenvalues of `T_α` on `[-L, 0]`** at `k = 3/2`, `α = 1`, `L = 4.605`. -/
theorem sigma_bridge10 :
    sigma (3 / 2) 1 (-4.605) 0 0 ∈ Set.Icc (29.4980222 : ℝ) 29.4980228 ∧
    sigma (3 / 2) 1 (-4.605) 0 1 ∈ Set.Icc (4.2626179 : ℝ) 4.2626185 ∧
    sigma (3 / 2) 1 (-4.605) 0 2 ∈ Set.Icc (0.9471526 : ℝ) 0.9471532 ∧
    sigma (3 / 2) 1 (-4.605) 0 3 ∈ Set.Icc (0.2236291 : ℝ) 0.2236296 ∧
    sigma (3 / 2) 1 (-4.605) 0 4 ∈ Set.Icc (0.0504838 : ℝ) 0.0504843 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Cert.sigma_alpha_bounds bridge10_check bridge10_fits rfl rfl bridge10_alpha
      (by norm_num) bridge10_exp_half 0 (by simp [bridge10Bounds]) (by norm_num) (by norm_num)
      (by norm_num [bridge10, bridge10Bounds])
      (by norm_num [bridge10, bridge10Bounds])
  · exact Cert.sigma_alpha_bounds bridge10_check bridge10_fits rfl rfl bridge10_alpha
      (by norm_num) bridge10_exp_half 1 (by simp [bridge10Bounds]) (by norm_num) (by norm_num)
      (by norm_num [bridge10, bridge10Bounds])
      (by norm_num [bridge10, bridge10Bounds])
  · exact Cert.sigma_alpha_bounds bridge10_check bridge10_fits rfl rfl bridge10_alpha
      (by norm_num) bridge10_exp_half 2 (by simp [bridge10Bounds]) (by norm_num) (by norm_num)
      (by norm_num [bridge10, bridge10Bounds])
      (by norm_num [bridge10, bridge10Bounds])
  · exact Cert.sigma_alpha_bounds bridge10_check bridge10_fits rfl rfl bridge10_alpha
      (by norm_num) bridge10_exp_half 3 (by simp [bridge10Bounds]) (by norm_num) (by norm_num)
      (by norm_num [bridge10, bridge10Bounds])
      (by norm_num [bridge10, bridge10Bounds])
  · exact Cert.sigma_alpha_bounds bridge10_check bridge10_fits rfl rfl bridge10_alpha
      (by norm_num) bridge10_exp_half 4 (by simp [bridge10Bounds]) (by norm_num) (by norm_num)
      (by norm_num [bridge10, bridge10Bounds])
      (by norm_num [bridge10, bridge10Bounds])

end KernelCertificates
