/-
"Every Context Casts a Shadow", the threshold `L*_3` at `k = 3/2` and `λ = 0.1`, printed
after Theorem 5.9.

The certificates for `k = 3/2`, `α = 0` and the lengths `6.815` and `6.825`, which lie just below
and just above the threshold. How a certificate works is explained in `Program.lean` and
`Soundness.lean`.
-/
import KernelCertificates.Enclosure

namespace KernelCertificates

open EichlerKernel

/-- The data for `L = 6.815`. -/
def thr6815 : Cert where
  p := 3
  q := 2
  an := 0
  ad := 1
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨935876216780335684402112281003, 2⟩
  be := ⟨0, 0⟩
  bo := ⟨87473212805931027322144566761, 2⟩
  W := 7
  steps := 650
  M := 100
  R := 14287830960777602
  Q := [[4618890839, 0, 2396956632, 0, 3198240165, 0, -8796895380, 0, 30831215535, 0,
      -40624975396, 0, 22932431009],
    [0, -6346061886, 0, -6942007172, 0, 13257037282, 0, -65364227520, 0, 96771187939, 0,
      -62095352072, 0],
    [4844090851, 0, -5976894080, 0, -22380988919, 0, 88601061851, 0, -291091459606, 0,
      386843177079, 0, -214790312226],
    [0, 14245692339, 0, -17732596750, 0, 119560350941, 0, -475549931133, 0, 722994659322, 0,
      -447768117355, 0],
    [4960617805, 0, -33010441286, 0, 88657467325, 0, -628966027392, 0, 1883451451835, 0,
      -2533044488961, 0, 1356770128802],
    [0, 18972821821, 0, 34429462304, 0, -722076977316, 0, 2449612001493, 0, -3815135434354,
      0, 2222580061936, 0],
    [4717679103, 0, -34930613049, 0, -413252220055, 0, 3084429695882, 0, -8731357633099, 0,
      11749441440511, 0, -5956005532486],
    [0, -38463599286, 0, 425234739730, 0, -2527348495032, 0, 8602030063413, 0,
      -13218839140363, 0, 7070154815547, 0],
    [-5788610150, 0, 193070148272, 0, -1779141258601, 0, 9655571000882, 0, -27506725767102,
      0, 35861007397911, 0, -16879660611591],
    [0, 17843229215, 0, 366128765993, 0, -5493399753246, 0, 20223647439680, 0,
      -28286496906125, 0, 13504527250110, 0],
    [-3666386435, 0, -10657063617, 0, 2570483536833, 0, -20439831554717, 0, 57781215005480,
      0, -68772476222133, 0, 29333695152577],
    [0, -105823575842, 0, 2201954249819, 0, -13256025652318, 0, 33231375319886, 0,
      -36928131986319, 0, 15057203369342, 0],
    [-9830710235, 0, 709254987885, 0, -8656394075582, 0, 39665032929324, 0, -83583686918680,
      0, 82155781089109, 0, -30543410391083]]
  g := 100002683586782004457248339856193055850313784449429
  tr := 6814579144806798163838562310865040044453 * 10 ^ 56
  K := 10 ^ 10
  r := 40000000000

/-- The pairs of integers that give the bounds for `σ_0, …, σ_3`. -/
def thr6815Bounds : List (ℕ × ℕ) :=
  [(37113954391, 37113955415), (19024270091, 19024271116), (7737358898, 7737359925),
    (2819071654, 2819072681)]

set_option maxRecDepth 100000 in
theorem thr6815_check : thr6815.check thr6815Bounds = true := by decide +kernel

lemma thr6815_exp : 5.49451323129477837511414601855638 ≤ Real.exp ((6.815 : ℝ) / 4) ∧
    Real.exp ((6.815 : ℝ) / 4) ≤ 5.49451323129477837511414601855659 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma thr6815_fits : thr6815.toParams.Fits (6.815 : ℝ) := by
  refine Params.fits_pt (P := thr6815.toParams) (by norm_num)
    le_rfl rfl rfl rfl (by norm_num [thr6815]) (by norm_num [thr6815])
    (by norm_num) thr6815_exp rfl ?_ ?_ ?_ ?_ ?_ <;> norm_num [thr6815]

/-- **The eigenvalues of `T_PT` at `k = 3/2`, `L = 6.815`.** -/
theorem sigma_thr6815 :
    sigma (3 / 2) 0 0 (6.815 : ℝ) 0 ∈ Set.Icc (1.3121764 : ℝ) 1.3123900 ∧
    sigma (3 / 2) 0 0 (6.815 : ℝ) 1 ∈ Set.Icc (0.6726095 : ℝ) 0.6728231 ∧
    sigma (3 / 2) 0 0 (6.815 : ℝ) 2 ∈ Set.Icc (0.2735569 : ℝ) 0.2737705 ∧
    sigma (3 / 2) 0 0 (6.815 : ℝ) 3 ∈ Set.Icc (0.0996692 : ℝ) 0.0998828 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Cert.sigma_pt_bounds thr6815_check thr6815_fits le_rfl
      rfl rfl rfl 0 (by simp [thr6815Bounds]) (by norm_num) (by norm_num)
      (by norm_num [thr6815, thr6815Bounds])
      (by norm_num [thr6815, thr6815Bounds])
  · exact Cert.sigma_pt_bounds thr6815_check thr6815_fits le_rfl
      rfl rfl rfl 1 (by simp [thr6815Bounds]) (by norm_num) (by norm_num)
      (by norm_num [thr6815, thr6815Bounds])
      (by norm_num [thr6815, thr6815Bounds])
  · exact Cert.sigma_pt_bounds thr6815_check thr6815_fits le_rfl
      rfl rfl rfl 2 (by simp [thr6815Bounds]) (by norm_num) (by norm_num)
      (by norm_num [thr6815, thr6815Bounds])
      (by norm_num [thr6815, thr6815Bounds])
  · exact Cert.sigma_pt_bounds thr6815_check thr6815_fits le_rfl
      rfl rfl rfl 3 (by simp [thr6815Bounds]) (by norm_num) (by norm_num)
      (by norm_num [thr6815, thr6815Bounds])
      (by norm_num [thr6815, thr6815Bounds])

/-- The data for `L = 6.825`. -/
def thr6825 : Cert where
  p := 3
  q := 2
  an := 0
  ad := 1
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨936185831001004888873225891623, 2⟩
  be := ⟨0, 0⟩
  bo := ⟨86861280885314093039529712447, 2⟩
  W := 7
  steps := 650
  M := 100
  R := 17714985933928450
  Q := [[4613344311, 0, 2672037114, 0, -870878592, 0, 12957318102, 0, -21088666377, 0,
      15957369548, 0],
    [0, 6333945873, 0, 6964575363, 0, -13487429124, 0, 66141814746, 0, -97905370446, 0,
      62710654592],
    [4868589993, 0, -8513432708, 0, 15692528400, 0, -114768306867, 0, 194563697684, 0,
      -142634541231, 0],
    [0, 14225775556, 0, -17844725131, 0, 120947804725, 0, -479863742836, 0, 729188038891, 0,
      -450850620597],
    [4788133471, 0, -16810746512, 0, -150890423281, 0, 651818899385, 0, -1177339690136, 0,
      806893365626, 0],
    [0, 18913527302, 0, 35277971152, 0, -726833782123, 0, 2464299295572, 0, -3834446577888,
      0, 2230547487517],
    [5515008696, 0, -106097966513, 0, 635026992077, 0, -2521695897234, 0, 4680802352032, 0,
      -2902522336476, 0],
    [0, -38462600846, 0, 425845447353, 0, -2535111595014, 0, 8624191903158, 0,
      -13236736798619, 0, 7070996147576],
    [3820184335, 0, 5665026221, 0, -1254636001649, 0, 6663523871658, 0, -11322898113004, 0,
      6141882267067, 0],
    [0, 17750370404, 0, 368172498050, 0, -5498916368342, 0, 20209915469236, 0,
      -28233287469117, 0, 13465364035735],
    [9396600783, 0, -483418739915, 0, 4156571505860, 0, -12812918798479, 0, 16358130149489,
      0, -7378737458521, 0],
    [0, -105796105963, 0, 2199021062972, 0, -13225424804068, 0, 33124317518319, 0,
      -36777101834713, 0, 14983052690311]]
  g := 100000519973283373681448256269368627638075325913475
  tr := 6824100383920734699414728712983920617058 * 10 ^ 56
  K := 10 ^ 10
  r := 40000000000

/-- The pairs of integers that give the bounds for `σ_0, …, σ_3`. -/
def thr6825Bounds : List (ℕ × ℕ) :=
  [(37132958326, 37132958582), (19057313388, 19057313901), (7761893784, 7761894043),
    (2832265284, 2832265803)]

set_option maxRecDepth 100000 in
theorem thr6825_check : thr6825.check thr6825Bounds = true := by decide +kernel

lemma thr6825_exp : 5.50826669904443868967031557528066 ≤ Real.exp ((6.825 : ℝ) / 4) ∧
    Real.exp ((6.825 : ℝ) / 4) ≤ 5.50826669904443868967031557528087 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma thr6825_fits : thr6825.toParams.Fits (6.825 : ℝ) := by
  refine Params.fits_pt (P := thr6825.toParams) (by norm_num)
    le_rfl rfl rfl rfl (by norm_num [thr6825]) (by norm_num [thr6825])
    (by norm_num) thr6825_exp rfl ?_ ?_ ?_ ?_ ?_ <;> norm_num [thr6825]

/-- **The eigenvalues of `T_PT` at `k = 3/2`, `L = 6.825`.** -/
theorem sigma_thr6825 :
    sigma (3 / 2) 0 0 (6.825 : ℝ) 0 ∈ Set.Icc (1.3128483 : ℝ) 1.3131790 ∧
    sigma (3 / 2) 0 0 (6.825 : ℝ) 1 ∈ Set.Icc (0.6737777 : ℝ) 0.6741085 ∧
    sigma (3 / 2) 0 0 (6.825 : ℝ) 2 ∈ Set.Icc (0.2744243 : ℝ) 0.2747551 ∧
    sigma (3 / 2) 0 0 (6.825 : ℝ) 3 ∈ Set.Icc (0.1001356 : ℝ) 0.1004664 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Cert.sigma_pt_bounds thr6825_check thr6825_fits le_rfl
      rfl rfl rfl 0 (by simp [thr6825Bounds]) (by norm_num) (by norm_num)
      (by norm_num [thr6825, thr6825Bounds])
      (by norm_num [thr6825, thr6825Bounds])
  · exact Cert.sigma_pt_bounds thr6825_check thr6825_fits le_rfl
      rfl rfl rfl 1 (by simp [thr6825Bounds]) (by norm_num) (by norm_num)
      (by norm_num [thr6825, thr6825Bounds])
      (by norm_num [thr6825, thr6825Bounds])
  · exact Cert.sigma_pt_bounds thr6825_check thr6825_fits le_rfl
      rfl rfl rfl 2 (by simp [thr6825Bounds]) (by norm_num) (by norm_num)
      (by norm_num [thr6825, thr6825Bounds])
      (by norm_num [thr6825, thr6825Bounds])
  · exact Cert.sigma_pt_bounds thr6825_check thr6825_fits le_rfl
      rfl rfl rfl 3 (by simp [thr6825Bounds]) (by norm_num) (by norm_num)
      (by norm_num [thr6825, thr6825Bounds])
      (by norm_num [thr6825, thr6825Bounds])

end KernelCertificates
