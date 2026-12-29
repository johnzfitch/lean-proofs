/-
"Every Context Casts a Shadow", Table 1, and "Shadow KV", Section 3: the length `6.91`.

The certificate for `k = 3/2`, `α = 0` and `L = 6.91`. The rows of `Q` are the
coefficients of 15 test vectors, approximations of the eigenfunctions, which were found with
floating point numbers. Nothing is assumed about them: `pt691_check` is a computation with
integers in the kernel of Lean, and `Cert.sound` says what it proves.
-/
import KernelCertificates.Enclosure

namespace KernelCertificates

open EichlerKernel

/-- The data for `L = 6.91`. -/
def pt691 : Cert where
  p := 3
  q := 2
  an := 0
  ad := 1
  S := 10 ^ 30
  Sc := 10 ^ 15
  x := ⟨938759803997767593196546377644, 2⟩
  be := ⟨0, 0⟩
  bo := ⟨81822145685998011137784000395, 2⟩
  W := 7
  steps := 880
  M := 100
  R := 80899243482
  Q := [[4593307356, 0, 2527142757, 0, 688479766, 0, 10228259925, 0, -36702246919, 0,
      81898829974, 0, -86746350051, 0, 38558095674],
    [0, 6325363483, 0, 3851014973, 0, 17602592987, 0, -67214877310, 0, 177908737463, 0,
      -209369840715, 0, 102954711554, 0],
    [4824601898, 0, -6904847104, 0, 2045623562, 0, -93201450573, 0, 354281379331, 0,
      -780201303177, 0, 826593891863, 0, -363968874084],
    [0, 13363563580, 0, 5876220292, 0, -114040441416, 0, 528321357008, 0, -1348596396665, 0,
      1592021184095, 0, -767930141906, 0],
    [4867062806, 0, -24055134544, 0, -75258228937, 0, 595940186986, 0, -2454798002061, 0,
      5284635757400, 0, -5590847538623, 0, 2411336145949],
    [0, 22165060083, 0, -91890118610, 0, 576700259433, 0, -3101422824161, 0, 7605579685255,
      0, -8973319327205, 0, 4184130295833, 0],
    [5001431957, 0, -73272737236, 0, 395784410102, 0, -3007115007521, 0, 12753078110345, 0,
      -26850260858936, 0, 28191423370153, 0, -11773208533902],
    [0, 23595233099, 0, 82847187574, 0, -2507079763130, 0, 12805847357077, 0,
      -30696356589800, 0, 35721294829729, 0, -15869345399785, 0],
    [4557458231, 0, -46433142568, 0, -1089591502301, 0, 11574816322040, 0, -47095008034951,
      0, 97617324165176, 0, -100434704347386, 0, 40140862791793],
    [0, 51777471613, 0, -908950951167, 0, 7567761423789, 0, -35283276273466, 0,
      83971941633209, 0, -93916285422335, 0, 39135588828416, 0],
    [6118616959, 0, -313986971318, 0, 4169541040780, 0, -30123668124020, 0, 118401629319807,
      0, -241151892416417, 0, 237915030158381, 0, -89788434714979],
    [0, 19011003620, 0, 635464007155, 0, -12728150789420, 0, 68111100578993, 0,
      -154841168418891, 0, 159070223474014, 0, -60826420084654, 0],
    [-3496105686, 0, -26619877381, 0, 4818582381813, 0, -51877731062690, 0, 211617329749058,
      0, -406266977492606, 0, 370372761169954, 0, -129390156611360],
    [0, 128606418974, 0, -3618630190896, 0, 30101885761988, 0, -109753678084390, 0,
      197588605768518, 0, -172685142865546, 0, 58537951609479, 0],
    [-10245784729, 0, 975624251509, 0, -15825557636679, 0, 98970803758256, 0,
      -300466646081653, 0, 474837805282121, 0, -376007733550726, 0, 117913933067799]]
  g := 100000000574242130715640398798262685029268205637254
  tr := 6909872289271689829645567642428808059584 * 10 ^ 56
  K := 10 ^ 10
  r := 40000000000

/-- The pairs of integers that give the bounds for `σ_0, …, σ_4`. -/
def pt691Bounds : List (ℕ × ℕ) :=
  [(37292676843, 37292676845), (19336708127, 19336708128), (7972581048, 7972581052),
    (2945684688, 2945684690), (1030340957, 1030340962)]

set_option maxRecDepth 100000 in
theorem pt691_check : pt691.check pt691Bounds = true := by decide +kernel

lemma pt691_exp : 5.62656988602068711096753048485114 ≤ Real.exp ((6.91 : ℝ) / 4) ∧
    Real.exp ((6.91 : ℝ) / 4) ≤ 5.62656988602068711096753048485135 := by
  constructor
  · refine le_exp_of_taylor 8 24 (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_le_of_taylor 8 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma pt691_fits : pt691.toParams.Fits (6.91 : ℝ) := by
  refine Params.fits_pt (P := pt691.toParams) (by norm_num)
    le_rfl rfl rfl rfl (by norm_num [pt691]) (by norm_num [pt691])
    (by norm_num) pt691_exp rfl ?_ ?_ ?_ ?_ ?_ <;> norm_num [pt691]

/-- **The eigenvalues of `T_PT` at `k = 3/2`, `L = 6.91`.** -/
theorem sigma_pt691 :
    sigma (3 / 2) 0 0 (6.91 : ℝ) 0 ∈ Set.Icc (1.3184952 : ℝ) 1.3185405 ∧
    sigma (3 / 2) 0 0 (6.91 : ℝ) 1 ∈ Set.Icc (0.6836558 : ℝ) 0.6837011 ∧
    sigma (3 / 2) 0 0 (6.91 : ℝ) 2 ∈ Set.Icc (0.2818733 : ℝ) 0.2819185 ∧
    sigma (3 / 2) 0 0 (6.91 : ℝ) 3 ∈ Set.Icc (0.1041456 : ℝ) 0.1041909 ∧
    sigma (3 / 2) 0 0 (6.91 : ℝ) 4 ∈ Set.Icc (0.0364280 : ℝ) 0.0364733 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Cert.sigma_pt_bounds pt691_check pt691_fits le_rfl
      rfl rfl rfl 0 (by simp [pt691Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt691, pt691Bounds])
      (by norm_num [pt691, pt691Bounds])
  · exact Cert.sigma_pt_bounds pt691_check pt691_fits le_rfl
      rfl rfl rfl 1 (by simp [pt691Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt691, pt691Bounds])
      (by norm_num [pt691, pt691Bounds])
  · exact Cert.sigma_pt_bounds pt691_check pt691_fits le_rfl
      rfl rfl rfl 2 (by simp [pt691Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt691, pt691Bounds])
      (by norm_num [pt691, pt691Bounds])
  · exact Cert.sigma_pt_bounds pt691_check pt691_fits le_rfl
      rfl rfl rfl 3 (by simp [pt691Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt691, pt691Bounds])
      (by norm_num [pt691, pt691Bounds])
  · exact Cert.sigma_pt_bounds pt691_check pt691_fits le_rfl
      rfl rfl rfl 4 (by simp [pt691Bounds]) (by norm_num) (by norm_num)
      (by norm_num [pt691, pt691Bounds])
      (by norm_num [pt691, pt691Bounds])

end KernelCertificates
