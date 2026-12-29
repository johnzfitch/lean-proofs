/-
The energy `∫ y^k |R'(y)|² dy` of a function on `[ε, Y]`, and the gap inequality of the recency
operator: the squared norm of `R` minus its mean is at most the energy divided by `λ_1`.

The proof is the one of the papers. The energy is `∑_{n ≥ 1} λ_n c_n²`, where `c_n` are the
coefficients of `R` in the eigenbasis of `L_k`, and this holds for every `R ∈ H¹` without boundary
conditions. The functions may take values in `ℝ^d`.
-/
import RecencyOperator.Eigen
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace RecencyOperator

open Real Set MeasureTheory

/-! ### The energy -/

/-- The defect energy `E(R) = ∫_ε^Y y^k ‖R'(y)‖² dy`. -/
noncomputable def energy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k ε Y : ℝ)
    (R : ℝ → E) : ℝ := ∫ y in ε..Y, y ^ k * ‖deriv R y‖ ^ 2

/-- The form domain `H¹`: `R` is absolutely continuous on `[ε, Y]` and its energy is finite. No
boundary condition is imposed. Finiteness has to be stated, because in Lean the integral of a
function that is not integrable is zero. -/
structure FormDom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k ε Y : ℝ) (R : ℝ → E) :
    Prop where
  ac : AbsolutelyContinuousOnInterval R ε Y
  int : IntervalIntegrable (fun y => y ^ k * ‖deriv R y‖ ^ 2) volume ε Y

lemma hasSum_tail_le {f g : ℕ → ℝ} {r : ℕ} {a b : ℝ} (hg : ∀ n, 0 ≤ g n)
    (h : ∀ n, f n ≤ g (n + r)) (hf : HasSum f a) (hs : HasSum g b) : a ≤ b :=
  hasSum_le_inj (fun n => n + r) (add_left_injective r) (fun n _ => hg n) h hf hs

section

variable {k ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y)

include hε in
lemma weight_eq (k : ℝ) {y : ℝ} (hy : y ∈ Ioc ε Y) (r : ℝ) :
    y ^ (k - 2) * (y * r) ^ 2 = y ^ k * ‖r‖ ^ 2 := by
  have h := hε.trans hy.1
  rw [Real.norm_eq_abs, sq_abs, mul_pow, ← mul_assoc, ← rpow_natCast, ← rpow_add h]
  norm_num

include hε hY in
lemma FormDom.memLp {R : ℝ → ℝ} (h : FormDom k ε Y R) :
    MemLp (fun y => y * deriv R y) 2 (muP k ε Y) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop), integrable_muP hε]
  have h1 := h.int
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le] at h1
  refine h1.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact (weight_eq hε k hy _).symm

include hε hY in
lemma energy_eq (R : ℝ → ℝ) : energy k ε Y R = ∫ y, (y * deriv R y) ^ 2 ∂muP k ε Y := by
  rw [integral_muP hε hY, energy, intervalIntegral.integral_of_le hY.le,
    intervalIntegral.integral_of_le hY.le]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [← weight_eq hε k hy]; ring

include hε hY in
/-- In the variable `t` the energy is `∫ (v' - ((k-1)/2) v)² dt` with `v = U R`. -/
lemma deriv_liou_ae {R : ℝ → ℝ} (hR : AbsolutelyContinuousOnInterval R ε Y) :
    ∀ᵐ t ∂lebI (log (Y / ε)), deriv (liou k ε R) t - shift k * liou k ε R t =
      liou k ε (fun y => y * deriv R y) t := by
  have h1 : ∀ᵐ y ∂muP k ε Y, HasDerivAt R (deriv R y) y :=
    (ae_muP_iff hε).2 (ae_hasDerivAt hY.le hR)
  rw [muP_eq hε hY, ae_muOn hε measurableSet_Ioc] at h1
  filter_upwards [h1] with t ht
  exact deriv_liou_sub hε ht

include hε hY in
lemma ac_liou {R : ℝ → ℝ} (h : AbsolutelyContinuousOnInterval R ε Y) :
    AbsolutelyContinuousOnInterval (liou k ε R) 0 (log (Y / ε)) := by
  have h1 := ac_comp_dil hε hY ((ac_rpow hε hY (shift k)).mul h)
  exact h1

/-- **The energy in the eigenbasis**: `E(R) = ∑_n λ_n c_n²`, for every `R` in the form domain, with
`λ_0 = 0` and no boundary condition on `R`. -/
theorem hasSum_energy_real (hε : 0 < ε) (hY : ε < Y) {R : ℝ → ℝ} (h : FormDom k ε Y R) :
    HasSum (fun n => lam k (log (Y / ε)) n * pip k ε Y R (phi k ε Y n) ^ 2) (energy k ε Y R) := by
  have hL := span_pos hε hY
  have hv := ac_liou (k := k) hε hY h.ac
  have h1 := h.memLp hε hY
  rw [muP_eq hε hY, memLp_liou hε measurableSet_Ioc] at h1
  have hae := deriv_liou_ae (k := k) hε hY h.ac
  have h2 : MemLp (deriv (liou k ε R)) 2 (lebI (log (Y / ε))) := by
    have h2 := h1.add ((ac_memLp hL.le hv).const_mul (shift k))
    refine h2.ae_eq ?_
    filter_upwards [hae] with t ht
    simp only [Pi.add_apply]; rw [← ht]; ring
  have h3 := hasSum_energy (β := shift k) hL hv h2
  simp_rw [pip_phi hε hY]
  convert! h3 using 1
  have h4 := integral_liou_mul_liou (k := k) hε (measurableSet_Ioc (a := 0) (b := log (Y / ε)))
    (fun y => y * deriv R y) (fun y => y * deriv R y)
  rw [energy_eq hε hY, muP_eq hε hY]
  simp_rw [← sq] at h4
  rw [← h4]
  refine integral_congr_ae ?_
  filter_upwards [hae] with t ht
  rw [ht]

include hε hY in
lemma RecencyDom.ac_fun {u u' : ℝ → ℝ} (h : RecencyDom k ε Y u u') :
    AbsolutelyContinuousOnInterval u ε Y ∧ ContinuousOn u' (Icc ε Y) := by
  have h1 : ContinuousOn u' (Icc ε Y) := by
    have h1 := (ac_rpow hε hY (-k)).continuousOn.mul h.ac.continuousOn
    rw [uIcc_of_le hY.le] at h1
    refine h1.congr fun y hy => ?_
    have := hε.trans_le hy.1
    change u' y = y ^ (-k) * (y ^ k * u' y)
    rw [← mul_assoc, ← rpow_add this]; simp
  exact ⟨ac_of_hasDerivWithinAt hY.le h.hasDeriv h1, h1⟩

include hε hY in
/-- The domain of the operator is contained in the form domain. -/
lemma RecencyDom.formDom {u u' : ℝ → ℝ} (h : RecencyDom k ε Y u u') : FormDom k ε Y u := by
  obtain ⟨h1, h2⟩ := h.ac_fun hε hY
  refine ⟨h1, ?_⟩
  have h3 : IntervalIntegrable (fun y => y ^ k * ‖u' y‖ ^ 2) volume ε Y := by
    refine ContinuousOn.intervalIntegrable ?_
    have h4 := (ac_rpow hε hY k).continuousOn
    rw [uIcc_of_le hY.le] at h4 ⊢
    exact h4.mul (h2.norm.pow 2)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le] at h3 ⊢
  refine h3.congr ?_
  filter_upwards [ae_deriv_eq h.hasDeriv] with y hy
  rw [hy]

/-- `E(u) = ⟨L_k u, u⟩` for `u` in the domain of `L_k`, that is for functions that satisfy the
Neumann conditions. -/
theorem RecencyDom.energy_eq_pip (hε : 0 < ε) (hY : ε < Y)
    {u u' : ℝ → ℝ} (h : RecencyDom k ε Y u u') :
    energy k ε Y u = pip k ε Y (recencyOp k u') u := by
  have h1 := hasSum_energy_real hε hY (h.formDom hε hY)
  have h2 := (isL2Basis_phi hε hY).hasSum_mul h.sq (h.memLp hε hY)
  rw [pip_eq hε hY]
  refine h1.unique (h2.congr_fun fun n => ?_)
  rw [← pip_eq hε hY, ← pip_eq hε hY, h.pip_op_phi hε hY]; ring

/-! ### Functions with values in `ℝ^d` -/

variable {d : ℕ}

include hε hY in
lemma integral_muP_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ y, f y ∂muP k ε Y = ∫ y in ε..Y, y ^ (k - 2) • f y := by
  rw [muP, muOn, integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop)
    (.of_forall fun t => by simp), intervalIntegral.integral_of_le hY.le]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [ENNReal.toReal_ofReal (rpow_pos_of_pos (hε.trans hy.1) _).le]

/-- The coefficient of an `ℝ^d`-valued function on the normalized eigenfunction `φ_n`:
`∫ φ_n R dμ_k`, a vector of `ℝ^d`. -/
noncomputable def vcoeff (k ε Y : ℝ) (R : ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    EuclideanSpace ℝ (Fin d) := ∫ y in ε..Y, y ^ (k - 2) • phi k ε Y n y • R y

/-- The mean of an `ℝ^d`-valued function over `[ε, Y]` with respect to `y^{k-2} dy`. -/
noncomputable def vmean (k ε Y : ℝ) (R : ℝ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (∫ y in ε..Y, y ^ (k - 2))⁻¹ • ∫ y in ε..Y, y ^ (k - 2) • R y

include hε hY in
lemma vcoeff_eq (R : ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    vcoeff k ε Y R n = ∫ y, phi k ε Y n y • R y ∂muP k ε Y := (integral_muP_vec hε hY _).symm

/-- The projection on the ground state is the mean, for `ℝ^d`-valued functions. -/
theorem vproj_const (hε : 0 < ε) (hY : ε < Y) (R : ℝ → EuclideanSpace ℝ (Fin d)) {y : ℝ}
    (hy : 0 < y) : phi k ε Y 0 y • vcoeff k ε Y R 0 = vmean k ε Y R := by
  have h0 := pip_one_pos (k := k) hε hY
  set M := pip k ε Y (fun _ => 1) (fun _ => 1) with hM
  have hM2 : M = ∫ y in ε..Y, y ^ (k - 2) := by simp [hM, pip]
  have h1 : vcoeff k ε Y R 0 = (1 / √M) • ∫ y in ε..Y, y ^ (k - 2) • R y := by
    rw [vcoeff, ← intervalIntegral.integral_smul, intervalIntegral.integral_of_le hY.le,
      intervalIntegral.integral_of_le hY.le]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [phi_zero hε hY (hε.trans hy.1), smul_comm]
  rw [h1, phi_zero hε hY hy, vmean, smul_smul, ← hM2]
  congr 1
  rw [← mul_div_mul_comm, mul_self_sqrt h0.le]; simp

include hε hY in
lemma isFiniteMeasure_muP : IsFiniteMeasure (muP k ε Y) := by
  have h1 : Integrable (fun _ => (1 : ℝ)) (muP k ε Y) := by
    rw [integrable_muP hε, ← intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le]
    exact (by simpa using (ac_rpow hε hY (k - 2)).continuousOn : ContinuousOn
      (fun y : ℝ => y ^ (k - 2) • (1 : ℝ)) (uIcc ε Y)).intervalIntegrable
  exact (integrable_const_iff.1 h1).resolve_left one_ne_zero

include hε hY in
lemma memLp_vec {R : ℝ → EuclideanSpace ℝ (Fin d)} (hR : AbsolutelyContinuousOnInterval R ε Y) :
    MemLp R 2 (muP k ε Y) := by
  have hc := hR.continuousOn
  obtain ⟨C, hC⟩ := hR.exists_bound
  rw [uIcc_of_le hY.le] at hc hC
  have hac : muP k ε Y ≪ volume.restrict (Ioc ε Y) := withDensity_absolutelyContinuous _ _
  have := isFiniteMeasure_muP (k := k) hε hY
  refine MemLp.of_bound (((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioc).mono_ac hac) C ((ae_muP_iff hε).2 ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact hC y (Ioc_subset_Icc_self hy)

include hY in
lemma ac_apply {R : ℝ → EuclideanSpace ℝ (Fin d)} (hR : AbsolutelyContinuousOnInterval R ε Y) :
    (∀ i, AbsolutelyContinuousOnInterval (fun y => R y i) ε Y) ∧
      ∀ᵐ y ∂volume.restrict (Ioc ε Y), ∀ i, deriv (fun y => R y i) y = deriv R y i := by
  have h1 : ∀ i, AbsolutelyContinuousOnInterval (fun y => R y i) ε Y := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).lipschitzWith.comp_absolutelyContinuousOnInterval hR
  refine ⟨h1, ?_⟩
  filter_upwards [ae_all_iff.2 fun i => ae_hasDerivAt hY.le (h1 i)] with y hy i
  have h2 : DifferentiableAt ℝ R y := differentiableAt_euclidean.2 fun i =>
    (hy i).differentiableAt
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt y h2.hasDerivAt).deriv

/-- A function with values in `ℝ^d` is absolutely continuous if its components are. -/
lemma ac_of_apply {a b : ℝ} {R : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, AbsolutelyContinuousOnInterval (fun y => R y i) a b) :
    AbsolutelyContinuousOnInterval R a b := by
  classical
  have h0 : ∀ c : EuclideanSpace ℝ (Fin d),
      AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a b := fun c =>
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  have h1 : ∀ s : Finset (Fin d), AbsolutelyContinuousOnInterval
      (fun y => ∑ i ∈ s, R y i • EuclideanSpace.single i (1 : ℝ)) a b := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using h0 0
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((h i).smul (h0 _)).add ih
  refine (h1 Finset.univ).congr fun y _ => ?_
  ext j
  simp [Pi.single_apply]

include hε hY in
/-- The components of a function in the form domain lie in the form domain, and the energies add
up. -/
lemma FormDom.apply {R : ℝ → EuclideanSpace ℝ (Fin d)} (h : FormDom k ε Y R) :
    (∀ i, FormDom k ε Y fun y => R y i) ∧
      energy k ε Y R = ∑ i, energy k ε Y fun y => R y i := by
  obtain ⟨h1, h2⟩ := ac_apply hY h.ac
  have h3 := h.int
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le] at h3
  have h4 : ∀ i, FormDom k ε Y fun y => R y i := fun i => by
    refine ⟨h1 i, ?_⟩
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le]
    have hc := (ac_rpow hε hY k).continuousOn
    rw [uIcc_of_le hY.le] at hc
    refine Integrable.mono' h3 (((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc).mul (by fun_prop)) ?_
    filter_upwards [h2, ae_restrict_mem measurableSet_Ioc] with y hy hy2
    have h0 := rpow_pos_of_pos (hε.trans hy2.1) k
    rw [hy i, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (PiLp.norm_apply_le (deriv R y) i) 2) h0.le
  refine ⟨h4, ?_⟩
  simp only [energy]
  rw [← intervalIntegral.integral_finsetSum fun i _ => (h4 i).int,
    intervalIntegral.integral_of_le hY.le, intervalIntegral.integral_of_le hY.le]
  refine integral_congr_ae ?_
  filter_upwards [h2] with y hy
  simp only [hy, ← Finset.mul_sum]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp

/-- **The energy in the eigenbasis**, for `ℝ^d`-valued functions: `E(R) = ∑_n λ_n ‖a_n‖²`, where
`a_n` is the coefficient of `R` on the eigenfunction number `n` of `L_k` and `λ_0 = 0`. -/
theorem hasSum_energy_vec (hε : 0 < ε) (hY : ε < Y)
    {R : ℝ → EuclideanSpace ℝ (Fin d)} (h : FormDom k ε Y R) :
    HasSum (fun n => lam k (log (Y / ε)) n * ‖vcoeff k ε Y R n‖ ^ 2) (energy k ε Y R) := by
  obtain ⟨h1, h2⟩ := h.apply hε hY
  rw [h2]
  have h3 := hasSum_sum (s := Finset.univ) fun i _ => hasSum_energy_real hε hY (h1 i)
  refine h3.congr_fun fun n => ?_
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vcoeff_eq hε hY, (isL2Basis_phi hε hY).coeff_apply (memLp_vec hε hY h.ac), pip_eq hε hY]

include hε hY in
lemma integral_norm_sq_muP (R : ℝ → EuclideanSpace ℝ (Fin d)) :
    ∫ y in ε..Y, ‖R y‖ ^ 2 * y ^ (k - 2) = ∫ y, ‖R y‖ ^ 2 ∂muP k ε Y :=
  (integral_muP hε hY _).symm

/-- The remainder of `R` after `r` modes. -/
noncomputable def remainder (k ε Y : ℝ) (R : ℝ → EuclideanSpace ℝ (Fin d)) (r : ℕ) (y : ℝ) :
    EuclideanSpace ℝ (Fin d) := R y - ∑ n ∈ Finset.range r, phi k ε Y n y • vcoeff k ε Y R n

/-- **Parseval's identity**: the squared norm of the remainder after `r` modes is
`∑_{n ≥ r} ‖c_n‖²`. -/
theorem hasSum_remainder (hε : 0 < ε) (hY : ε < Y)
    {R : ℝ → EuclideanSpace ℝ (Fin d)} (h : MemLp R 2 (muP k ε Y)) (r : ℕ) :
    HasSum (fun n => ‖vcoeff k ε Y R (n + r)‖ ^ 2)
      (∫ y in ε..Y, ‖remainder k ε Y R r y‖ ^ 2 * y ^ (k - 2)) := by
  rw [integral_norm_sq_muP hε hY]
  have h1 := (isL2Basis_phi hε hY).hasSum_tail_vec h r
  simp only [← vcoeff_eq hε hY] at h1
  exact h1

/-- The remainder after the first mode is `R` minus its mean. -/
lemma remainder_one (hε : 0 < ε) (hY : ε < Y) (R : ℝ → EuclideanSpace ℝ (Fin d)) {y : ℝ}
    (hy : 0 < y) : remainder k ε Y R 1 y = R y - vmean k ε Y R := by
  rw [remainder, Finset.sum_range_one, vproj_const hε hY R hy]

/-- The remainder of a function of finite energy after `r ≥ 1` modes has squared norm at most
`E / λ_r`. -/
theorem remainder_le_energy (hε : 0 < ε) (hY : ε < Y)
    {R : ℝ → EuclideanSpace ℝ (Fin d)} (h : FormDom k ε Y R) {r : ℕ}
    (hr : r ≠ 0) : ∫ y in ε..Y, ‖remainder k ε Y R r y‖ ^ 2 * y ^ (k - 2) ≤
      energy k ε Y R / lam k (log (Y / ε)) r := by
  have hL := span_pos hε hY
  have hl := lam_pos k hL hr
  rw [le_div_iff₀ hl, mul_comm]
  have h1 := (hasSum_remainder hε hY (memLp_vec (k := k) hε hY h.ac) r).mul_left
    (lam k (log (Y / ε)) r)
  have h2 := hasSum_energy_vec hε hY h
  have h3 : ∀ n, 0 ≤ lam k (log (Y / ε)) n := fun n => by
    simpa using (lam_strictMono k hL).monotone (Nat.zero_le n)
  have h4 : ∀ n, lam k (log (Y / ε)) r ≤ lam k (log (Y / ε)) (n + r) := fun n =>
    (lam_strictMono k hL).monotone (Nat.le_add_left r n)
  have h5 : ∀ n, 0 ≤ lam k (log (Y / ε)) n * ‖vcoeff k ε Y R n‖ ^ 2 := fun n =>
    mul_nonneg (h3 n) (sq_nonneg _)
  exact hasSum_tail_le h5 (fun n => mul_le_mul_of_nonneg_right (h4 n) (sq_nonneg _)) h1 h2

/-- **The gap inequality.** For every `R : [ε, Y] → ℝ^d` with finite energy, with or without
boundary conditions, `∫ ‖R - mean R‖² dμ_k ≤ E(R) / λ_1`. -/
theorem gap (hε : 0 < ε) (hY : ε < Y) {R : ℝ → EuclideanSpace ℝ (Fin d)} (h : FormDom k ε Y R) :
    ∫ y in ε..Y, ‖R y - vmean k ε Y R‖ ^ 2 * y ^ (k - 2) ≤
      energy k ε Y R / lam k (log (Y / ε)) 1 := by
  refine le_trans (le_of_eq ?_) (remainder_le_energy hε hY h one_ne_zero)
  rw [intervalIntegral.integral_of_le hY.le, intervalIntegral.integral_of_le hY.le]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [remainder_one hε hY R (hε.trans hy.1)]

/-- The gap inequality for real-valued functions. -/
theorem gap_real (hε : 0 < ε) (hY : ε < Y) {R : ℝ → ℝ} (h : FormDom k ε Y R) :
    ∫ y in ε..Y, (R y - mean k ε Y R) ^ 2 * y ^ (k - 2) ≤
      energy k ε Y R / lam k (log (Y / ε)) 1 := by
  have hL := span_pos hε hY
  have hl := lam_pos k hL one_ne_zero
  have hR : MemLp R 2 (muP k ε Y) := by
    rw [muP_eq hε hY, memLp_liou hε measurableSet_Ioc]
    exact ac_memLp hL.le (ac_liou hε hY h.ac)
  have h1 := (isL2Basis_phi hε hY).hasSum_tail hR 1
  simp only [Finset.sum_range_one, ← pip_eq hε hY] at h1
  have h2 := hasSum_energy_real hε hY h
  have h3 : ∀ n, 0 ≤ lam k (log (Y / ε)) n := fun n => by
    simpa using (lam_strictMono k hL).monotone (Nat.zero_le n)
  rw [← integral_muP hε hY, le_div_iff₀ hl, mul_comm]
  have h4 : ∫ y, (R y - mean k ε Y R) ^ 2 ∂muP k ε Y =
      ∫ y, (R y - pip k ε Y R (phi k ε Y 0) * phi k ε Y 0 y) ^ 2 ∂muP k ε Y := by
    refine integral_congr_ae ((ae_muP_iff hε).2 ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [proj_const hε hY R (hε.trans hy.1)]
  rw [h4]
  have h5 : ∀ n, lam k (log (Y / ε)) 1 ≤ lam k (log (Y / ε)) (n + 1) := fun n =>
    (lam_strictMono k hL).monotone (Nat.le_add_left 1 n)
  have h6 : ∀ n, 0 ≤ lam k (log (Y / ε)) n * pip k ε Y R (phi k ε Y n) ^ 2 := fun n =>
    mul_nonneg (h3 n) (sq_nonneg _)
  exact hasSum_tail_le h6 (fun n => mul_le_mul_of_nonneg_right (h5 n) (sq_nonneg _))
    (h1.mul_left (lam k (log (Y / ε)) 1)) h2

/-- The gap inequality is sharp: the first eigenfunction has mean zero, norm one and energy
`λ_1`. -/
theorem gap_sharp (hε : 0 < ε) (hY : ε < Y) :
    FormDom k ε Y (phi k ε Y 1) ∧ mean k ε Y (phi k ε Y 1) = 0 ∧
    pip k ε Y (phi k ε Y 1) (phi k ε Y 1) = 1 ∧
      energy k ε Y (phi k ε Y 1) = lam k (log (Y / ε)) 1 := by
  obtain ⟨u', h, he⟩ := recencyDom_phi (k := k) hε hY 1
  have hb := isL2Basis_phi (k := k) hε hY
  have h1 : pip k ε Y (phi k ε Y 1) (phi k ε Y 1) = 1 := by
    rw [pip_eq hε hY, hb.ortho]; rfl
  refine ⟨h.formDom hε hY, ?_, h1, ?_⟩
  · rw [← proj_const hε hY (phi k ε Y 1) hε, pip_eq hε hY, hb.ortho]; simp
  · rw [h.energy_eq_pip hε hY, ← mul_one (lam k (log (Y / ε)) 1), ← h1, pip_eq hε hY, pip_eq hε hY,
      ← integral_const_mul]
    refine integral_congr_ae ((ae_muP_iff hε).2 ?_)
    filter_upwards [he] with y hy
    rw [hy]; ring

end

end RecencyOperator
