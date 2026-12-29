/-
"Every Context Casts a Shadow", the threshold `L*_2` at `k = 3/2` and `λ = 0.1`, printed
after Theorem 5.9.

The certificates for `k = 3/2`, `α = 0` and the lengths `4.585` and `4.595`, which lie just below
and just above the threshold. How a certificate works is explained in `Program.lean` and
`Soundness.lean`.
-/
import KernelCertificates.Enclosure

namespace KernelCertificates

open EichlerKernel

/-- The data for `L = 4.585`. -/
def thr4585 : Cert where
  p := 3
  q := 2
  an := 0
  ad := 1
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨816507969016512312663368149755, 2⟩
  be := ⟨0, 0⟩
  bo := ⟨384867969305166006915769427234, 2⟩
  W := 5
  steps := 260
  M := 50
  R := 170575850204
  Q := [[5365765427, 0, 2131060075, 0, 1223855639, 0, 96552765, 0, 1121845428],
    [0, -10193069402, 0, -6316743634, 0, -1332901681, 0, -5855820361, 0],
    [5735083624, 0, -18339029945, 0, -17119015361, 0, 598388360, 0, -21608088544],
    [0, -22710097617, 0, 36947857216, 0, -1167575446, 0, 84760338673, 0],
    [5830763067, 0, -68768168484, 0, 77215190811, 0, -76408033904, 0, 268267656686],
    [0, 31670769070, 0, -102393167791, 0, -313351632129, 0, 699791215362, 0],
    [-5491609367, 0, 113554250875, 0, -64202032297, 0, -1325023389544, 0, 1916353751174],
    [0, -69048598146, 0, 887499979386, 0, -2840081229397, 0, 2582202727951, 0],
    [7982600293, 0, -400815726447, 0, 3158897942246, 0, -7958412892005, 0, 6249442059033]]
  g := 100000000008723962159188605511403215543174295348477
  tr := 4584962537447380144231779843545584033606 * 10 ^ 56
  K := 10 ^ 10
  r := 40000000000

/-- The pairs of integers that give the bounds for `σ_0, …, σ_2`. -/
def thr4585Bounds : List (ℕ × ℕ) :=
  [(31337271994, 31337271996), (10860974441, 10860974442), (2817889490, 2817889493)]

set_option maxRecDepth 100000 in
theorem thr4585_check : thr4585.check thr4585Bounds = true := by decide +kernel

lemma thr4585_exp : 3.14637186459077558735868590805346 ≤ Real.exp ((4.585 : ℝ) / 4) ∧
    Real.exp ((4.585 : ℝ) / 4) ≤ 3.14637186459077558735868590805367 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma thr4585_fits : thr4585.toParams.Fits (4.585 : ℝ) := by
  refine Params.fits_pt (P := thr4585.toParams) (by norm_num)
    le_rfl rfl rfl rfl (by norm_num [thr4585]) (by norm_num [thr4585])
    (by norm_num) thr4585_exp rfl ?_ ?_ ?_ ?_ ?_ <;> norm_num [thr4585]

/-- **The eigenvalues of `T_PT` at `k = 3/2`, `L = 4.585`.** -/
theorem sigma_thr4585 :
    sigma (3 / 2) 0 0 (4.585 : ℝ) 0 ∈ Set.Icc (1.1079398 : ℝ) 1.1079532 ∧
    sigma (3 / 2) 0 0 (4.585 : ℝ) 1 ∈ Set.Icc (0.3839934 : ℝ) 0.3840067 ∧
    sigma (3 / 2) 0 0 (4.585 : ℝ) 2 ∈ Set.Icc (0.0996274 : ℝ) 0.0996407 := by
  refine ⟨?_, ?_, ?_⟩
  · exact Cert.sigma_pt_bounds thr4585_check thr4585_fits le_rfl
      rfl rfl rfl 0 (by simp [thr4585Bounds]) (by norm_num) (by norm_num)
      (by norm_num [thr4585, thr4585Bounds])
      (by norm_num [thr4585, thr4585Bounds])
  · exact Cert.sigma_pt_bounds thr4585_check thr4585_fits le_rfl
      rfl rfl rfl 1 (by simp [thr4585Bounds]) (by norm_num) (by norm_num)
      (by norm_num [thr4585, thr4585Bounds])
      (by norm_num [thr4585, thr4585Bounds])
  · exact Cert.sigma_pt_bounds thr4585_check thr4585_fits le_rfl
      rfl rfl rfl 2 (by simp [thr4585Bounds]) (by norm_num) (by norm_num)
      (by norm_num [thr4585, thr4585Bounds])
      (by norm_num [thr4585, thr4585Bounds])

/-- The data for `L = 4.595`. -/
def thr4595 : Cert where
  p := 3
  q := 2
  an := 0
  ad := 1
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨817339556630585598300025486916, 2⟩
  be := ⟨0, 0⟩
  bo := ⟨382517119167166978371529925968, 2⟩
  W := 5
  steps := 260
  M := 50
  R := 222259709876
  Q := [[5361393295, 0, 2133512818, 0, 1230171229, 0, 90043914, 0, 1136613796],
    [0, -10166841483, 0, -6321168662, 0, -1306943230, 0, -5908480274, 0],
    [5729821946, 0, -18242426361, 0, -17122115030, 0, 744315550, 0, -21780089221],
    [0, -22655512181, 0, 36762851298, 0, -1650701725, 0, 85051315169, 0],
    [-5826131998, 0, 68503852663, 0, -76982276092, 0, 78103481224, 0, -268893908847],
    [0, -31555127311, 0, 100880493198, 0, 315595833730, 0, -698208778240, 0],
    [-5483751627, 0, 112756283604, 0, -59190375730, 0, -1328825705213, 0, 1909849277862],
    [0, -68991703202, 0, 884668156918, 0, -2824648604330, 0, 2562558803960, 0],
    [7986740003, 0, -400022476427, 0, 3145291626257, 0, -7906349193125, 0, 6194959304928]]
  g := 100000000013529794135574075993338832626187828154706
  tr := 4594961304278071057012994324683316178655 * 10 ^ 56
  K := 10 ^ 10
  r := 40000000000

/-- The pairs of integers that give the bounds for `σ_0, …, σ_2`. -/
def thr4595Bounds : List (ℕ × ℕ) :=
  [(31371885191, 31371885192), (10900041095, 10900041096), (2835894695, 2835894700)]

set_option maxRecDepth 100000 in
theorem thr4595_check : thr4595.check thr4595Bounds = true := by decide +kernel

lemma thr4595_exp : 3.15424763486312971275387307873181 ≤ Real.exp ((4.595 : ℝ) / 4) ∧
    Real.exp ((4.595 : ℝ) / 4) ≤ 3.15424763486312971275387307873202 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma thr4595_fits : thr4595.toParams.Fits (4.595 : ℝ) := by
  refine Params.fits_pt (P := thr4595.toParams) (by norm_num)
    le_rfl rfl rfl rfl (by norm_num [thr4595]) (by norm_num [thr4595])
    (by norm_num) thr4595_exp rfl ?_ ?_ ?_ ?_ ?_ <;> norm_num [thr4595]

/-- **The eigenvalues of `T_PT` at `k = 3/2`, `L = 4.595`.** -/
theorem sigma_thr4595 :
    sigma (3 / 2) 0 0 (4.595 : ℝ) 0 ∈ Set.Icc (1.1091636 : ℝ) 1.1091774 ∧
    sigma (3 / 2) 0 0 (4.595 : ℝ) 1 ∈ Set.Icc (0.3853746 : ℝ) 0.3853884 ∧
    sigma (3 / 2) 0 0 (4.595 : ℝ) 2 ∈ Set.Icc (0.1002640 : ℝ) 0.1002777 := by
  refine ⟨?_, ?_, ?_⟩
  · exact Cert.sigma_pt_bounds thr4595_check thr4595_fits le_rfl
      rfl rfl rfl 0 (by simp [thr4595Bounds]) (by norm_num) (by norm_num)
      (by norm_num [thr4595, thr4595Bounds])
      (by norm_num [thr4595, thr4595Bounds])
  · exact Cert.sigma_pt_bounds thr4595_check thr4595_fits le_rfl
      rfl rfl rfl 1 (by simp [thr4595Bounds]) (by norm_num) (by norm_num)
      (by norm_num [thr4595, thr4595Bounds])
      (by norm_num [thr4595, thr4595Bounds])
  · exact Cert.sigma_pt_bounds thr4595_check thr4595_fits le_rfl
      rfl rfl rfl 2 (by simp [thr4595Bounds]) (by norm_num) (by norm_num)
      (by norm_num [thr4595, thr4595Bounds])
      (by norm_num [thr4595, thr4595Bounds])

end KernelCertificates
