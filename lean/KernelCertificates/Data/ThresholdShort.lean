/-
"Every Context Casts a Shadow", the thresholds `L*_0` and `L*_1` at `k = 3/2` and `λ = 0.1`,
printed after Theorem 5.9.

The certificates for `k = 3/2`, `α = 0` and the lengths `0.275`, `0.285`, `2.355` and `2.365`,
which lie just below and just above the thresholds. How a certificate works is explained in
`Program.lean` and `Soundness.lean`.
-/
import KernelCertificates.Enclosure

namespace KernelCertificates

open EichlerKernel

/-- The data for `L = 0.275`. -/
def thr0275 : Cert where
  p := 3
  q := 2
  an := 0
  ad := 1
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨68641887338609209411564835668, 2⟩
  be := ⟨0, 0⟩
  bo := ⟨1985881537155183567660894819781, 2⟩
  W := 1
  steps := 30
  M := 8
  R := 1634
  Q := [[19091677974, 0, 56187182, 0],
    [0, 481891388009, 0, 1986226704],
    [21336692200, 0, -13593826454141, 0],
    [0, -1103753529425, 0, 390533886175467]]
  g := 100000000000896541494556619915937479969673928060487
  tr := 2749999999897092443691981801728437196048 * 10 ^ 55
  K := 10 ^ 10
  r := 40000000000

/-- The pair of integers that gives the bounds for `σ_0`. -/
def thr0275Bounds : List (ℕ × ℕ) :=
  [(2743530503, 2743530504)]

set_option maxRecDepth 100000 in
theorem thr0275_check : thr0275.check thr0275Bounds = true := by decide +kernel

lemma thr0275_exp : 1.07116838357565063029664648978138 ≤ Real.exp ((0.275 : ℝ) / 4) ∧
    Real.exp ((0.275 : ℝ) / 4) ≤ 1.07116838357565063029664648978159 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma thr0275_fits : thr0275.toParams.Fits (0.275 : ℝ) := by
  refine Params.fits_pt (P := thr0275.toParams) (by norm_num)
    le_rfl rfl rfl rfl (by norm_num [thr0275]) (by norm_num [thr0275])
    (by norm_num) thr0275_exp rfl ?_ ?_ ?_ ?_ ?_ <;> norm_num [thr0275]

/-- **The eigenvalue `σ_0` of `T_PT` at `k = 3/2`, `L = 0.275`.** -/
theorem sigma_thr0275 :
    sigma (3 / 2) 0 0 (0.275 : ℝ) 0 ∈ Set.Icc (0.0969984 : ℝ) 0.0969985 :=
  Cert.sigma_pt_bounds thr0275_check thr0275_fits le_rfl
    rfl rfl rfl 0 (by simp [thr0275Bounds]) (by norm_num) (by norm_num)
    (by norm_num [thr0275, thr0275Bounds])
    (by norm_num [thr0275, thr0275Bounds])

/-- The data for `L = 0.285`. -/
def thr0285 : Cert where
  p := 3
  q := 2
  an := 0
  ad := 1
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨71129675967707873702983851236, 2⟩
  be := ⟨0, 0⟩
  bo := ⟨1984840922189831763244614720355, 2⟩
  W := 1
  steps := 30
  M := 8
  R := 1634
  Q := [[18755368425, 0, 59268371, 0],
    [0, 456855328625, 0, 2021968987],
    [20960235818, 0, -12436768288797, 0],
    [0, -1046382627190, 0, 344796178042289]]
  g := 100000000001219118540566843788694832044573730430548
  tr := 2849999999974554713341237777153404199401 * 10 ^ 55
  K := 10 ^ 10
  r := 40000000000

/-- The pair of integers that gives the bounds for `σ_0`. -/
def thr0285Bounds : List (ℕ × ℕ) :=
  [(2842801183, 2842801184)]

set_option maxRecDepth 100000 in
theorem thr0285_check : thr0285.check thr0285Bounds = true := by decide +kernel

lemma thr0285_exp : 1.07384965472703373988224881783009 ≤ Real.exp ((0.285 : ℝ) / 4) ∧
    Real.exp ((0.285 : ℝ) / 4) ≤ 1.07384965472703373988224881783030 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma thr0285_fits : thr0285.toParams.Fits (0.285 : ℝ) := by
  refine Params.fits_pt (P := thr0285.toParams) (by norm_num)
    le_rfl rfl rfl rfl (by norm_num [thr0285]) (by norm_num [thr0285])
    (by norm_num) thr0285_exp rfl ?_ ?_ ?_ ?_ ?_ <;> norm_num [thr0285]

/-- **The eigenvalue `σ_0` of `T_PT` at `k = 3/2`, `L = 0.285`.** -/
theorem sigma_thr0285 :
    sigma (3 / 2) 0 0 (0.285 : ℝ) 0 ∈ Set.Icc (0.1005081 : ℝ) 0.1005082 :=
  Cert.sigma_pt_bounds thr0285_check thr0285_fits le_rfl
    rfl rfl rfl 0 (by simp [thr0285Bounds]) (by norm_num) (by norm_num)
    (by norm_num [thr0285, thr0285Bounds])
    (by norm_num [thr0285, thr0285Bounds])

/-- The data for `L = 2.355`. -/
def thr2355 : Cert where
  p := 3
  q := 2
  an := 0
  ad := 1
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨528995998816291064435360950940, 2⟩
  be := ⟨0, 0⟩
  bo := ⟨1222296065422647468309153699898, 2⟩
  W := 3
  steps := 90
  M := 20
  R := 212337484
  Q := [[-6938817399, 0, -1175825549, 0, -280900141, 0],
    [0, 22626426156, 0, 5457586594, 0, 1512915420],
    [-7597385153, 0, 79277495208, 0, 27882860701, 0],
    [0, 50771937457, 0, -280498309936, 0, -127155577683],
    [7909932973, 0, -285941093286, 0, 1198866944336, 0],
    [0, -83378498024, 0, 1397498830644, 0, -4508351511489]]
  g := 100000000021242280992943778046750577077537149242245
  tr := 2354998496916961747931247579051623792545 * 10 ^ 56
  K := 10 ^ 10
  r := 40000000000

/-- The pairs of integers that give the bounds for `σ_0` and `σ_1`. -/
def thr2355Bounds : List (ℕ × ℕ) :=
  [(20443607563, 20443607565), (2811232444, 2811232445)]

set_option maxRecDepth 100000 in
theorem thr2355_check : thr2355.check thr2355Bounds = true := by decide +kernel

lemma thr2355_exp : 1.80173483865750680184864855299806 ≤ Real.exp ((2.355 : ℝ) / 4) ∧
    Real.exp ((2.355 : ℝ) / 4) ≤ 1.80173483865750680184864855299827 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma thr2355_fits : thr2355.toParams.Fits (2.355 : ℝ) := by
  refine Params.fits_pt (P := thr2355.toParams) (by norm_num)
    le_rfl rfl rfl rfl (by norm_num [thr2355]) (by norm_num [thr2355])
    (by norm_num) thr2355_exp rfl ?_ ?_ ?_ ?_ ?_ <;> norm_num [thr2355]

/-- **The eigenvalues of `T_PT` at `k = 3/2`, `L = 2.355`.** -/
theorem sigma_thr2355 :
    sigma (3 / 2) 0 0 (2.355 : ℝ) 0 ∈ Set.Icc (0.7227906 : ℝ) 0.7227913 ∧
    sigma (3 / 2) 0 0 (2.355 : ℝ) 1 ∈ Set.Icc (0.0993920 : ℝ) 0.0993927 := by
  refine ⟨?_, ?_⟩
  · exact Cert.sigma_pt_bounds thr2355_check thr2355_fits le_rfl
      rfl rfl rfl 0 (by simp [thr2355Bounds]) (by norm_num) (by norm_num)
      (by norm_num [thr2355, thr2355Bounds])
      (by norm_num [thr2355, thr2355Bounds])
  · exact Cert.sigma_pt_bounds thr2355_check thr2355_fits le_rfl
      rfl rfl rfl 1 (by simp [thr2355Bounds]) (by norm_num) (by norm_num)
      (by norm_num [thr2355, thr2355Bounds])
      (by norm_num [thr2355, thr2355Bounds])

/-- The data for `L = 2.365`. -/
def thr2365 : Cert where
  p := 3
  q := 2
  an := 0
  ad := 1
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨530794025281480415119297372366, 2⟩
  be := ⟨0, 0⟩
  bo := ⟨1217448037306408477840217759797, 2⟩
  W := 3
  steps := 90
  M := 20
  R := 288166004
  Q := [[-6926838490, 0, -1181542071, 0, -284549049, 0],
    [0, 22506554159, 0, 5464779413, 0, 1527850973],
    [7583240930, 0, -78540469050, 0, -27858616446, 0],
    [0, 50494904601, 0, -276722719432, 0, -126614515155],
    [-7899002326, 0, 283610398926, 0, -1181056582993, 0],
    [0, -82983769197, 0, 1381429764746, 0, -4426305426960]]
  g := 100000000006428531851332607103507465314570215303340
  tr := 2364998421883429828911277220200810350884 * 10 ^ 56
  K := 10 ^ 10
  r := 40000000000

/-- The pairs of integers that give the bounds for `σ_0` and `σ_1`. -/
def thr2365Bounds : List (ℕ × ℕ) :=
  [(20509912550, 20509912551), (2839617784, 2839617785)]

set_option maxRecDepth 100000 in
theorem thr2365_check : thr2365.check thr2365Bounds = true := by decide +kernel

lemma thr2365_exp : 1.80624481087047316056330076063538 ≤ Real.exp ((2.365 : ℝ) / 4) ∧
    Real.exp ((2.365 : ℝ) / 4) ≤ 1.80624481087047316056330076063559 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma thr2365_fits : thr2365.toParams.Fits (2.365 : ℝ) := by
  refine Params.fits_pt (P := thr2365.toParams) (by norm_num)
    le_rfl rfl rfl rfl (by norm_num [thr2365]) (by norm_num [thr2365])
    (by norm_num) thr2365_exp rfl ?_ ?_ ?_ ?_ ?_ <;> norm_num [thr2365]

/-- **The eigenvalues of `T_PT` at `k = 3/2`, `L = 2.365`.** -/
theorem sigma_thr2365 :
    sigma (3 / 2) 0 0 (2.365 : ℝ) 0 ∈ Set.Icc (0.7251349 : ℝ) 0.7251355 ∧
    sigma (3 / 2) 0 0 (2.365 : ℝ) 1 ∈ Set.Icc (0.1003956 : ℝ) 0.1003963 := by
  refine ⟨?_, ?_⟩
  · exact Cert.sigma_pt_bounds thr2365_check thr2365_fits le_rfl
      rfl rfl rfl 0 (by simp [thr2365Bounds]) (by norm_num) (by norm_num)
      (by norm_num [thr2365, thr2365Bounds])
      (by norm_num [thr2365, thr2365Bounds])
  · exact Cert.sigma_pt_bounds thr2365_check thr2365_fits le_rfl
      rfl rfl rfl 1 (by simp [thr2365Bounds]) (by norm_num) (by norm_num)
      (by norm_num [thr2365, thr2365Bounds])
      (by norm_num [thr2365, thr2365Bounds])

end KernelCertificates
