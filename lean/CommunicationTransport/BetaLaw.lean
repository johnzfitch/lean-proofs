/-
"Beyond the Communication Map", Proposition 4.4, the Beta law on the carrier `Sym(d)`, `d ≥ 2`
(Peirce constant `a = 1`, rank `r = d`): for primitive idempotents `c`, `c'` and Haar-distributed
`R ∈ SO(d)` the pairing `⟨c, R c' Rᵀ⟩` has the law `Beta(1/2, (d-1)/2)`.

The paper uses polar coordinates on the rank-one symmetric space of the primitive idempotents. The
proof here compares moments. With `c' = v vᵀ` and `w = R v`, the integral of `(y ⬝ w)^(2m)` depends
on the length of `y` only, so it is `|y|^(2m) c_m`. The coefficient of `t²` in the identity for
`y = e_i + t e_j` gives `(2m + 1) ∫ w_i^(2m) w_j² = c_(m+1)`, and the sum over `j` gives
`(d + 2m) c_(m+1) = (2m + 1) c_m`, the recursion of the moments of the Beta law. By the theorem of
Weierstrass a measure on `[0, 1]` is determined by its moments.
-/
import CommunicationTransport.Plane
import CommunicationTransport.SymNull
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Distributions.Beta
import Mathlib.Topology.ContinuousMap.Weierstrass

namespace CommunicationTransport

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped MatrixOrder

/-! ### Moments of the Beta law, and uniqueness -/

/-- The moments of the Beta law. -/
theorem integral_pow_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m : ℕ) :
    ∫ x, x ^ m ∂(betaMeasure α β) = beta (α + m) β / beta α β := by
  have hαm : 0 < α + m := by positivity
  have h0 : ∀ a b x : ℝ, 0 < a → 0 < b → 0 ≤ betaPDFReal a b x := by
    intro a b x ha hb
    by_cases hx : 0 < x ∧ x < 1
    · exact (betaPDFReal_pos hx.1 hx.2 ha hb).le
    · rw [betaPDFReal, ite_eq_right hx]
  have h1 : ∀ x, (betaPDF α β x).toReal • x ^ m =
      beta (α + m) β / beta α β * betaPDFReal (α + m) β x := by
    intro x
    rw [betaPDF, ENNReal.toReal_ofReal (h0 _ _ _ hα hβ), smul_eq_mul]
    by_cases hx : 0 < x ∧ x < 1
    · rw [betaPDFReal, betaPDFReal, ite_eq_left hx, ite_eq_left hx]
      have h2 : x ^ (α + m - 1) = x ^ (α - 1) * x ^ m := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hx.1]; ring_nf
      have h3 := (beta_pos hα hβ).ne'
      have h4 := (beta_pos hαm hβ).ne'
      rw [h2]; field_simp
    · rw [betaPDFReal, betaPDFReal, ite_eq_right hx, ite_eq_right hx, zero_mul, mul_zero]
  have h5 : ∫ x, betaPDFReal (α + m) β x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => h0 _ _ x hαm hβ)
      (measurable_betaPDFReal _ _).aestronglyMeasurable]
    change (∫⁻ x, betaPDF (α + m) β x).toReal = 1
    rw [lintegral_betaPDF_eq_one hαm hβ, ENNReal.toReal_one]
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul
    (f := betaPDF α β) (measurable_betaPDFReal _ _).ennreal_ofReal
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp_rw [h1]
  rw [integral_const_mul, h5, mul_one]

/-- The recursion of the moments. -/
theorem moment_betaMeasure_succ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m : ℕ) :
    (α + β + m) * ∫ x, x ^ (m + 1) ∂(betaMeasure α β) =
      (α + m) * ∫ x, x ^ m ∂(betaMeasure α β) := by
  rw [integral_pow_betaMeasure hα hβ, integral_pow_betaMeasure hα hβ]
  have h1 : 0 < α + m := by positivity
  have h2 : 0 < α + m + β := by positivity
  have h3 : Real.Gamma (α + m + 1) = (α + m) * Real.Gamma (α + m) := Real.Gamma_add_one h1.ne'
  have h4 : Real.Gamma (α + m + β + 1) = (α + m + β) * Real.Gamma (α + m + β) :=
    Real.Gamma_add_one h2.ne'
  have h5 : beta (α + (m + 1 : ℕ)) β = (α + m) / (α + m + β) * beta (α + m) β := by
    rw [beta, beta, Nat.cast_add, Nat.cast_one, ← add_assoc, h3,
      show α + m + 1 + β = α + m + β + 1 by ring, h4]
    have := (Real.Gamma_pos_of_pos h2).ne'
    field_simp
  rw [h5]
  field_simp
  ring

/-- The Beta law is carried by the unit interval. -/
lemma betaMeasure_compl {α β : ℝ} : betaMeasure α β (Set.Icc 0 1)ᶜ = 0 := by
  rw [betaMeasure, withDensity_apply _ measurableSet_Icc.compl]
  refine setLIntegral_eq_zero measurableSet_Icc.compl fun x hx => ?_
  by_cases h : 0 ≤ x
  · exact betaPDF_eq_zero_of_one_le (not_lt.1 fun h' => hx ⟨h, h'.le⟩)
  · exact betaPDF_eq_zero_of_nonpos (not_le.1 h).le

/-- Two probability measures on `[0, 1]` with the same moments are equal. -/
theorem ext_of_moments {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (h : ∀ m : ℕ, ∫ x, x ^ m ∂μ = ∫ x, x ^ m ∂ν) : μ = ν := by
  have hpow : ∀ {ρ : Measure ℝ} [IsProbabilityMeasure ρ], ρ (Set.Icc 0 1)ᶜ = 0 →
      ∀ m : ℕ, Integrable (fun x : ℝ => x ^ m) ρ := by
    intro ρ _ hρ m
    refine Integrable.of_bound (continuous_pow m).aestronglyMeasurable 1 ?_
    filter_upwards [mem_ae_iff.2 hρ] with x hx
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hx.1]
    exact pow_le_one₀ hx.1 hx.2
  have hpoly : ∀ {ρ : Measure ℝ} [IsProbabilityMeasure ρ], ρ (Set.Icc 0 1)ᶜ = 0 →
      ∀ p : Polynomial ℝ, Integrable (fun x => p.eval x) ρ ∧
        ∫ x, p.eval x ∂ρ = ∑ i ∈ range (p.natDegree + 1), p.coeff i * ∫ x, x ^ i ∂ρ := by
    intro ρ _ hρ p
    simp_rw [Polynomial.eval_eq_sum_range]
    refine ⟨integrable_finsetSum _ fun i _ => (hpow hρ i).const_mul _, ?_⟩
    rw [integral_finsetSum _ fun i _ => (hpow hρ i).const_mul _]
    exact sum_congr rfl fun i _ => integral_const_mul _ _
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f f.continuous.continuousOn (ε / 2)
    (half_pos hε)
  have key : ∀ {ρ : Measure ℝ} [IsProbabilityMeasure ρ], ρ (Set.Icc 0 1)ᶜ = 0 →
      ‖∫ x, f x ∂ρ - ∫ x, p.eval x ∂ρ‖ ≤ ε / 2 := by
    intro ρ _ hρ
    rw [← integral_sub (f.integrable ρ) (hpoly hρ p).1]
    refine (norm_integral_le_of_norm_le_const (C := ε / 2) ?_).trans (by simp)
    filter_upwards [mem_ae_iff.2 hρ] with x hx
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hp x hx).le
  have hpq : ∫ x, p.eval x ∂μ = ∫ x, p.eval x ∂ν := by
    rw [(hpoly hμ p).2, (hpoly hν p).2]
    exact sum_congr rfl fun i _ => by rw [h i]
  have h1 := key hμ
  have h2 := key hν
  rw [hpq] at h1
  rw [dist_eq_norm]
  calc _ = ‖(∫ x, f x ∂μ - ∫ x, p.eval x ∂ν) - (∫ x, f x ∂ν - ∫ x, p.eval x ∂ν)‖ := by
        rw [sub_sub_sub_cancel_right]
    _ ≤ ε / 2 + ε / 2 := (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = ε := add_halves ε

/-! ### Moments of the squared coordinates of a random unit vector -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every rank-one matrix `u uᵀ` with `|u| = 1` is `R E_ii Rᵀ` with `R ∈ SO(d)`. -/
lemma exists_special_single {u : n → ℝ} (hu : u ⬝ᵥ u = 1) (i : n) :
    ∃ R ∈ specialOrthogonalGroup n ℝ, R * diagonal (Pi.single i 1) * Rᵀ = vecMulVec u u := by
  have : Nonempty n := ⟨i⟩
  let v : n → EuclideanSpace ℝ n := fun _ => WithLp.toLp 2 u
  have hv : Orthonormal ℝ (({i} : Set n).domRestrict v) := by
    refine ⟨fun j => ?_, fun j k hjk => absurd (Subsingleton.elim j k) hjk⟩
    change ‖WithLp.toLp 2 u‖ = 1
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, ← hu]
    exact sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let U : Matrix n n ℝ := Matrix.of fun a j => b j a
  have hU : Uᵀ * U = 1 := by
    ext j k
    have h1 := orthonormal_iff_ite.1 b.orthonormal j k
    rw [Matrix.one_apply, ← h1, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    exact sum_congr rfl fun a _ => mul_comm _ _
  obtain ⟨R, hR, h1⟩ := exists_special
    ((mem_orthogonalGroup_iff _ _).2 (mul_eq_one_comm.1 hU) : U ∈ orthogonalGroup n ℝ)
  refine ⟨R, hR, (h1 _).trans ?_⟩
  have h2 : ∀ a, U a i = u a := fun a => by
    change b i a = u a
    rw [hb i rfl]
  ext a c
  rw [Matrix.mul_apply, sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp [vecMulVec_apply, h2]

section Moments

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [ContinuousMul G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {φ : G →* orthogonalGroup n ℝ} {v : n → ℝ}

omit [ContinuousMul G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma continuous_coord (hφ : Continuous φ) (v : n → ℝ) (i : n) :
    Continuous fun g => ((φ g : Matrix n n ℝ) *ᵥ v) i :=
  (continuous_apply i).comp ((continuous_subtype_val.comp hφ).matrix_mulVec continuous_const)

omit [CompactSpace G] [IsProbabilityMeasure μ] in
/-- The integral of `(y ⬝ Rv)^(2m)` depends on the length of `y` only. -/
lemma integral_dotProduct_pow (hrange : ∀ R ∈ specialOrthogonalGroup n ℝ, ∃ g,
    (φ g : Matrix n n ℝ) = R) {y : n → ℝ} (hy : 0 < y ⬝ᵥ y) (i : n) (m : ℕ) :
    ∫ g, (y ⬝ᵥ ((φ g : Matrix n n ℝ) *ᵥ v)) ^ (2 * m) ∂μ =
      (y ⬝ᵥ y) ^ m * ∫ g, ((φ g : Matrix n n ℝ) *ᵥ v) i ^ (2 * m) ∂μ := by
  set s := y ⬝ᵥ y with hs
  have hs0 := Real.sqrt_pos.2 hy
  set u : n → ℝ := (Real.sqrt s)⁻¹ • y with hu
  have hu1 : u ⬝ᵥ u = 1 := by
    rw [hu, smul_dotProduct, dotProduct_smul, ← hs, smul_eq_mul, smul_eq_mul]
    nth_rewrite 3 [← Real.mul_self_sqrt hy.le]
    field_simp
  obtain ⟨R, hR, hRu⟩ := exists_special_single hu1 i
  obtain ⟨h, hh⟩ := hrange R hR
  have hR1 := mul_eq_one_comm.1
    ((mem_orthogonalGroup_iff _ _).1 (mem_specialOrthogonalGroup_iff.1 hR).1)
  have hE : diagonal (Pi.single i 1) = Rᵀ * vecMulVec u u * R := by
    rw [← hRu]
    calc _ = (Rᵀ * R) * diagonal (Pi.single i 1) * (Rᵀ * R) := by
          rw [hR1, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hsq : ∀ w : n → ℝ, (y ⬝ᵥ (R *ᵥ w)) ^ 2 = s * w i ^ 2 := by
    intro w
    have h1 : w ⬝ᵥ (diagonal (Pi.single i 1) *ᵥ w) = w i ^ 2 := by
      rw [dotProduct, sum_eq_single i (fun k _ hk => by simp [mulVec_diagonal, hk]) (by simp)]
      simp [mulVec_diagonal, sq]
    have h2 : w ⬝ᵥ ((Rᵀ * vecMulVec u u * R) *ᵥ w) = (u ⬝ᵥ (R *ᵥ w)) ^ 2 := by
      have h4 : vecMulVec u u *ᵥ (R *ᵥ w) = (u ⬝ᵥ (R *ᵥ w)) • u := by
        rw [vecMulVec_mulVec]; ext a; simp [mul_comm]
      have h5 : w ⬝ᵥ (Rᵀ *ᵥ u) = u ⬝ᵥ (R *ᵥ w) := by
        rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
      rw [← mulVec_mulVec, ← mulVec_mulVec, h4, mulVec_smul, dotProduct_smul, h5, sq, smul_eq_mul]
    have h3 : u ⬝ᵥ (R *ᵥ w) = (Real.sqrt s)⁻¹ * (y ⬝ᵥ (R *ᵥ w)) := by
      rw [hu, smul_dotProduct, smul_eq_mul]
    rw [← h1, hE, h2, h3, mul_pow, inv_pow, Real.sq_sqrt hy.le]
    field_simp
  rw [← integral_mul_left_eq_self
    (fun g => (y ⬝ᵥ ((φ g : Matrix n n ℝ) *ᵥ v)) ^ (2 * m)) h, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  change (y ⬝ᵥ ((φ (h * g) : Matrix n n ℝ) *ᵥ v)) ^ (2 * m) = _
  rw [map_mul, Submonoid.coe_mul, hh, ← mulVec_mulVec, pow_mul, hsq, mul_pow, ← pow_mul]

/-- `(d + 2m) c_(m+1) = (2m + 1) c_m` for the moments `c_m = ∫ (Rv)_i^(2m)`, `|v| = 1`. -/
theorem coord_moment_succ (hφ : Continuous φ) (hrange : ∀ R ∈ specialOrthogonalGroup n ℝ, ∃ g,
    (φ g : Matrix n n ℝ) = R) (hv : v ⬝ᵥ v = 1) (i : n) (m : ℕ) :
    ((Fintype.card n : ℝ) + 2 * m) * ∫ g, ((φ g : Matrix n n ℝ) *ᵥ v) i ^ (2 * (m + 1)) ∂μ =
      (2 * m + 1) * ∫ g, ((φ g : Matrix n n ℝ) *ᵥ v) i ^ (2 * m) ∂μ := by
  set w : G → n → ℝ := fun g => (φ g : Matrix n n ℝ) *ᵥ v with hw
  have hwc : ∀ j, Continuous fun g => w g j := continuous_coord hφ v
  set c : ℕ → ℝ := fun m => ∫ g, w g i ^ (2 * m) ∂μ with hc
  -- the mixed moment
  have hmix : ∀ j, j ≠ i →
      (2 * (m : ℝ) + 1) * ∫ g, w g i ^ (2 * m) * w g j ^ 2 ∂μ = c (m + 1) := by
    intro j hji
    set N := 2 * (m + 1) with hN
    set I : ℕ → ℝ := fun k => ∫ g, w g j ^ k * w g i ^ (N - k) ∂μ with hI
    let p : Polynomial ℝ := ∑ k ∈ range (N + 1),
      Polynomial.C ((N.choose k : ℝ) * I k) * Polynomial.X ^ k
    let q : Polynomial ℝ :=
      Polynomial.C (c (m + 1)) * Polynomial.expand ℝ 2 ((1 + Polynomial.X) ^ (m + 1))
    have hpq : p = q := by
      refine Polynomial.funext fun t => ?_
      set y : n → ℝ := Pi.single i 1 + t • Pi.single j 1 with hy
      have hyw : ∀ x : n → ℝ, y ⬝ᵥ x = t * x j + x i := by
        intro x
        rw [hy, add_dotProduct, smul_dotProduct, single_one_dotProduct, single_one_dotProduct,
          smul_eq_mul, add_comm]
      have hyy : y ⬝ᵥ y = 1 + t ^ 2 := by
        rw [hyw, hy]; simp [hji, hji.symm]; ring
      have h1 := integral_dotProduct_pow (μ := μ) (φ := φ) (v := v) hrange
        (y := y) (by rw [hyy]; positivity) i (m + 1)
      have h2 : ∀ g, (y ⬝ᵥ w g) ^ N =
          ∑ k ∈ range (N + 1), t ^ k * N.choose k * (w g j ^ k * w g i ^ (N - k)) := by
        intro g
        rw [hyw, add_pow]
        exact sum_congr rfl fun k _ => by ring
      have h3 : ∫ g, (y ⬝ᵥ w g) ^ N ∂μ = ∑ k ∈ range (N + 1), t ^ k * N.choose k * I k := by
        simp_rw [h2]
        have h4 : ∀ k ∈ range (N + 1), Integrable
            (fun g => t ^ k * N.choose k * (w g j ^ k * w g i ^ (N - k))) μ := fun k _ =>
          (integrable_of_continuous (((hwc j).pow _).mul ((hwc i).pow _))).const_mul _
        rw [integral_finsetSum _ h4]
        exact sum_congr rfl fun k _ => integral_const_mul _ _
      have h5 : p.eval t = ∑ k ∈ range (N + 1), t ^ k * N.choose k * I k := by
        simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        exact sum_congr rfl fun k _ => by ring
      have h6 : q.eval t = (1 + t ^ 2) ^ (m + 1) * c (m + 1) := by
        simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.expand_eval,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
        ring
      rw [h5, h6, ← h3, ← hyy]
      exact h1
    have h1 := congrArg (fun r : Polynomial ℝ => r.coeff 2) hpq
    have h2 : p.coeff 2 = (N.choose 2 : ℝ) * I 2 := by
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [sum_eq_single 2 (fun k _ hk => by simp [hk.symm])
        (fun h => absurd (mem_range.2 (by omega)) h)]
      simp
    have h3 : q.coeff 2 = c (m + 1) * (m + 1) := by
      simp only [q, Polynomial.coeff_C_mul]
      have h4 := Polynomial.coeff_expand_mul (R := ℝ) (p := 2) (by norm_num)
        ((1 + Polynomial.X) ^ (m + 1)) 1
      rw [one_mul] at h4
      rw [h4, Polynomial.coeff_one_add_X_pow]
      simp
    have h4 : (N.choose 2 : ℝ) = (m + 1) * (2 * m + 1) := by
      rw [Nat.cast_choose_two, hN]; push_cast; ring
    have h5 : I 2 = ∫ g, w g i ^ (2 * m) * w g j ^ 2 ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun g => by
        change w g j ^ 2 * w g i ^ (N - 2) = w g i ^ (2 * m) * w g j ^ 2
        rw [mul_comm, show N - 2 = 2 * m by omega])
    change p.coeff 2 = q.coeff 2 at h1
    rw [h2, h3, h4, h5] at h1
    have h6 : (m : ℝ) + 1 ≠ 0 := by positivity
    exact mul_left_cancel₀ h6 (by linarith)
  have hsum : ∀ g, ∑ j, w g j ^ 2 = 1 := by
    intro g
    have h1 := mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 (φ g).2)
    have h2 : w g ⬝ᵥ w g = 1 := by
      rw [hw]
      change ((φ g : Matrix n n ℝ) *ᵥ v) ⬝ᵥ ((φ g : Matrix n n ℝ) *ᵥ v) = 1
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h1, one_mulVec, hv]
    rw [← h2]
    exact sum_congr rfl fun j _ => sq _
  have h1 : c m = ∑ j, ∫ g, w g i ^ (2 * m) * w g j ^ 2 ∂μ := by
    have h2 : ∀ j ∈ (univ : Finset n), Integrable (fun g => w g i ^ (2 * m) * w g j ^ 2) μ :=
      fun j _ => integrable_of_continuous (((hwc i).pow _).mul ((hwc j).pow _))
    rw [← integral_finsetSum _ h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    change w g i ^ (2 * m) = ∑ j, w g i ^ (2 * m) * w g j ^ 2
    rw [← mul_sum, hsum, mul_one]
  have h2 : ∫ g, w g i ^ (2 * m) * w g i ^ 2 ∂μ = c (m + 1) :=
    integral_congr_ae (Filter.Eventually.of_forall fun g => by
      change w g i ^ (2 * m) * w g i ^ 2 = w g i ^ (2 * (m + 1))
      ring)
  change ((Fintype.card n : ℝ) + 2 * m) * c (m + 1) = (2 * m + 1) * c m
  have h3 : (2 * (m : ℝ) + 1) * c m =
      (2 * m + 1) * c (m + 1) + ((Fintype.card n : ℝ) - 1) * c (m + 1) := by
    rw [h1, ← add_sum_erase _ _ (mem_univ i), h2, mul_add, mul_sum,
      sum_congr rfl fun j hj => hmix j (ne_of_mem_erase hj), sum_const,
      card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
      Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i⟩), Nat.cast_one]
  rw [h3]; ring

/-- Proposition 4.4, the Beta law on `Sym(d)`, `d ≥ 2`: for primitive idempotents `c`, `c'` and the
random orthogonal matrix `R = φ(g)` of `sym_null` (Haar measure on `SO(d)` or on `O(d)`), the
pairing `⟨c, R c' Rᵀ⟩` has the law `Beta(1/2, (d-1)/2)`. -/
theorem beta_law [Nontrivial n] (hφ : Continuous φ)
    (hrange : ∀ R ∈ specialOrthogonalGroup n ℝ, ∃ g, (φ g : Matrix n n ℝ) = R)
    {c c' : Matrix n n ℝ} (hc : IsPrimitive c) (hc' : IsPrimitive c') :
    μ.map (fun g => trace (c * ((φ g : Matrix n n ℝ) * c' * (φ g : Matrix n n ℝ)ᵀ))) =
      betaMeasure (1 / 2) (((Fintype.card n : ℝ) - 1) / 2) := by
  have hvec : ∀ {c : Matrix n n ℝ}, IsPrimitive c → ∃ u : n → ℝ, u ⬝ᵥ u = 1 ∧
      c = vecMulVec u u := by
    intro c hc
    obtain ⟨B, hB⟩ := hc.1.exists_basis (κ := Unit) (by
      rw [(isPrimitive_iff hc.1).1 hc]; simp)
    refine ⟨B.col (), ?_, ?_⟩
    · have : B.col () ⬝ᵥ B.col () = (Bᵀ * B) () () := rfl
      rw [this, hB.1, one_apply_eq]
    · rw [← hB.2]; ext a b; simp [Matrix.mul_apply, vecMulVec_apply]
  obtain ⟨u, hu, rfl⟩ := hvec hc
  obtain ⟨v, hv, rfl⟩ := hvec hc'
  let i : n := Classical.arbitrary n
  have hd : (2 : ℝ) ≤ Fintype.card n := by
    have : 2 ≤ Fintype.card n := Fintype.one_lt_card
    exact_mod_cast this
  set w : G → n → ℝ := fun g => (φ g : Matrix n n ℝ) *ᵥ v with hw
  have hwc : ∀ j, Continuous fun g => w g j := continuous_coord hφ v
  have hX : ∀ g, trace (vecMulVec u u * ((φ g : Matrix n n ℝ) * vecMulVec v v *
      (φ g : Matrix n n ℝ)ᵀ)) = (u ⬝ᵥ w g) ^ 2 := by
    intro g
    have h1 : (φ g : Matrix n n ℝ) * vecMulVec v v * (φ g : Matrix n n ℝ)ᵀ =
        vecMulVec (w g) (w g) := by
      rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
    rw [h1, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul, sq]
  simp_rw [hX]
  have hXc : Continuous fun g => (u ⬝ᵥ w g) ^ 2 := by
    refine Continuous.pow ?_ 2
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (hwc j)
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : 0 < ((Fintype.card n : ℝ) - 1) / 2 := by linarith
  have := isProbabilityMeasureBeta hα hβ
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hXc.aemeasurable).2 inferInstance
  refine ext_of_moments ?_ betaMeasure_compl fun m => ?_
  · rw [Measure.map_apply hXc.measurable measurableSet_Icc.compl]
    convert measure_empty (μ := μ)
    refine Set.eq_empty_of_forall_notMem fun g hg => hg ⟨sq_nonneg _, ?_⟩
    have h1 : w g ⬝ᵥ w g = 1 := by
      have h1 := mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 (φ g).2)
      change ((φ g : Matrix n n ℝ) *ᵥ v) ⬝ᵥ ((φ g : Matrix n n ℝ) *ᵥ v) = 1
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h1, one_mulVec, hv]
    have h2 := sum_mul_sq_le_sq_mul_sq univ u (w g)
    have h3 : ∑ j, u j ^ 2 = 1 := by
      rw [← hu]; exact sum_congr rfl fun j _ => sq _
    have h4 : ∑ j, w g j ^ 2 = 1 := by
      rw [← h1]; exact sum_congr rfl fun j _ => sq _
    rw [h3, h4, mul_one] at h2
    exact h2
  · rw [integral_map hXc.aemeasurable (continuous_pow m).aestronglyMeasurable]
    have h1 : ∫ g, ((u ⬝ᵥ w g) ^ 2) ^ m ∂μ = ∫ g, w g i ^ (2 * m) ∂μ := by
      simp_rw [← pow_mul]
      have := integral_dotProduct_pow (μ := μ) (v := v) hrange (y := u)
        (by rw [hu]; norm_num) i m
      rwa [hu, one_pow, one_mul] at this
    rw [h1]
    clear h1
    induction m with
    | zero => simp only [mul_zero, pow_zero, integral_const, probReal_univ]
    | succ m ih =>
      have h2 := coord_moment_succ (μ := μ) hφ hrange hv i m
      have h3 := moment_betaMeasure_succ hα hβ m
      have h4 : (0 : ℝ) < Fintype.card n + 2 * m := by positivity
      refine mul_left_cancel₀ h4.ne' (h2.trans ?_)
      rw [ih]
      linarith

end Moments

/-- The Beta law for Haar measure on `SO(d)`, `d ≥ 2`. -/
theorem beta_law_haar [MeasurableSpace (specialOrthogonalGroup n ℝ)]
    [BorelSpace (specialOrthogonalGroup n ℝ)] [Nontrivial n] {c c' : Matrix n n ℝ}
    (hc : IsPrimitive c) (hc' : IsPrimitive c') :
    haarSO.map (fun R : specialOrthogonalGroup n ℝ =>
        trace (c * ((R : Matrix n n ℝ) * c' * (R : Matrix n n ℝ)ᵀ))) =
      betaMeasure (1 / 2) (((Fintype.card n : ℝ) - 1) / 2) :=
  beta_law (φ := soInclusion n) (continuous_subtype_val.subtype_mk _) (fun R hR => ⟨⟨R, hR⟩, rfl⟩)
    hc hc'

end CommunicationTransport
