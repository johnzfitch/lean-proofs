/-
"Every Context Casts a Shadow", the text after Theorem 4.3: Bernstein's theorem on completely
monotone functions, which the paper cites from Widder and from Berg, Christensen and Ressel.

A smooth function `φ` on `(0, ∞)` with `(-1)^n φ^{(n)} ≥ 0` for all `n` is the Laplace transform of
a measure on `[0, ∞)` (`bernstein`). The proof goes through the moment problem of Hausdorff.

1. The differences `φ(x) - φ(x+h)` are completely monotone again, so all alternating differences of
   the sequence `φ(a + mh)` are nonnegative.
2. They are the weights of a discrete measure on `[0, 1]`, as in the proof with Bernstein
   polynomials: with the points `j/N` it has the moments `φ(a + mh)` up to an error `2m²/N`
   (`sum_bernWeight`, `choose_ratio`). For `h = 1/(r+1)!` and the points `(j/N)^{1/h}` a limit point
   of these measures satisfies `∫ u^s = φ(a + s)`, first for rational `s > 0` and then for all.
3. The measures for different `a`, multiplied by `u^{1-a}`, have the same moments, so they are equal
   by the theorem of Weierstrass (`ext_of_moments`). With `u = e^{-t}` they give the measure `μ`.
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Weierstrass

namespace ContextShadow

open Set Filter Topology
open scoped ContDiff

/-- A completely monotone function on `(0, ∞)`: a smooth function with `(-1)^n φ^{(n)} ≥ 0` for all
`n`. -/
structure CompletelyMonotone (φ : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ φ (Ioi 0)
  sign : ∀ n : ℕ, ∀ y, 0 < y → 0 ≤ (-1) ^ n * iteratedDeriv n φ y

variable {φ ψ : ℝ → ℝ}

lemma CompletelyMonotone.contDiffAt (h : CompletelyMonotone φ) {y : ℝ} (hy : 0 < y) :
    ContDiffAt ℝ ∞ φ y := h.smooth.contDiffAt (Ioi_mem_nhds hy)

lemma CompletelyMonotone.hasDerivAt (h : CompletelyMonotone φ) (n : ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (iteratedDeriv n φ) (iteratedDeriv (n + 1) φ y) y := by
  rw [iteratedDeriv_succ]
  have h1 := h.smooth.differentiableOn_iteratedDerivWithin (m := n)
    (by exact_mod_cast ENat.natCast_lt_top n) (uniqueDiffOn_Ioi 0)
  exact ((h1.congr fun z hz => (iteratedDerivWithin_of_isOpen isOpen_Ioi hz).symm).differentiableAt
    (Ioi_mem_nhds hy)).hasDerivAt

lemma CompletelyMonotone.antitoneOn (h : CompletelyMonotone φ) (n : ℕ) :
    AntitoneOn (fun y => (-1) ^ n * iteratedDeriv n φ y) (Ioi 0) := by
  have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun y => (-1) ^ n * iteratedDeriv n φ y)
      ((-1) ^ n * iteratedDeriv (n + 1) φ y) y := fun y hy => (h.hasDerivAt n hy).const_mul _
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt) (fun y hy => ?_) fun y hy => ?_
  · rw [interior_Ioi] at hy
    exact (hd y hy).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi] at hy
    rw [(hd y hy).deriv]
    have := h.sign (n + 1) y hy
    rw [pow_succ] at this
    linarith

lemma CompletelyMonotone.nonneg (h : CompletelyMonotone φ) {y : ℝ} (hy : 0 < y) : 0 ≤ φ y := by
  simpa using h.sign 0 y hy

lemma CompletelyMonotone.anti (h : CompletelyMonotone φ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    φ y ≤ φ x := by
  simpa using h.antitoneOn 0 hx (hx.trans_le hxy : (0 : ℝ) < y) hxy

/-- The difference `φ(x) - φ(x + h)` is completely monotone. -/
lemma CompletelyMonotone.sub_shift (hφ : CompletelyMonotone φ) {h : ℝ} (hh : 0 ≤ h) :
    CompletelyMonotone fun x => φ x - φ (x + h) := by
  have h1 : ContDiffOn ℝ ∞ (fun x => φ (x + h)) (Ioi 0) :=
    hφ.smooth.comp (by fun_prop) fun x hx => add_pos_of_pos_of_nonneg hx hh
  refine ⟨hφ.smooth.sub h1, fun n y hy => ?_⟩
  have h2 : iteratedDeriv n (fun x => φ x - φ (x + h)) y =
      iteratedDeriv n φ y - iteratedDeriv n φ (y + h) := by
    rw [iteratedDeriv_fun_sub ((hφ.contDiffAt hy).of_le (by exact_mod_cast le_top))
      ((h1.contDiffAt (Ioi_mem_nhds hy)).of_le (by exact_mod_cast le_top)),
      iteratedDeriv_comp_add_const]
  have h3 := hφ.antitoneOn n (a := y) (b := y + h) hy (add_pos_of_pos_of_nonneg hy hh) (by linarith)
  simp only at h3
  rw [h2, mul_sub]
  linarith

/-! ### Alternating differences -/

/-- The shift `(Eφ)(x) = φ(x + h)`. -/
def shiftOp (h : ℝ) : Module.End ℝ (ℝ → ℝ) := LinearMap.funLeft ℝ ℝ (· + h)

/-- The difference `(Dφ)(x) = φ(x) - φ(x + h)`. -/
def diffOp (h : ℝ) : Module.End ℝ (ℝ → ℝ) := 1 - shiftOp h

lemma shiftOp_pow (h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (x : ℝ) : (shiftOp h ^ n) φ x = φ (x + n * h) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ((shiftOp h ^ n) φ) (x + h) = _
    rw [ih]; congr 1; push_cast; ring

lemma CompletelyMonotone.diffOp_pow (hφ : CompletelyMonotone φ) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    CompletelyMonotone ((diffOp h ^ n) φ) := by
  induction n with
  | zero => simpa using hφ
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact ih.sub_shift hh

/-- The binomial formula for `1 = (E + D)^n`. -/
lemma eq_sum_diffOp (h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (x : ℝ) :
    φ x = ∑ p ∈ Finset.range (n + 1), (n.choose p : ℝ) * (diffOp h ^ (n - p)) φ (x + p * h) := by
  have hc : Commute (shiftOp h) (diffOp h) := (Commute.one_right _).sub_right (Commute.refl _)
  have h1 := hc.add_pow n
  rw [show shiftOp h + diffOp h = 1 by rw [diffOp]; abel, one_pow] at h1
  have h2 := congrFun (LinearMap.congr_fun h1 φ) x
  rw [Module.End.one_apply, LinearMap.sum_apply, Finset.sum_apply] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, shiftOp_pow, Module.End.natCast_apply, map_nsmul,
    Pi.smul_apply, nsmul_eq_mul]

/-- The weights of the Bernstein polynomials. -/
noncomputable def bernWeight (φ : ℝ → ℝ) (a h : ℝ) (N j : ℕ) : ℝ :=
  N.choose j * (diffOp h ^ (N - j)) φ (a + j * h)

lemma bernWeight_nonneg (hφ : CompletelyMonotone φ) {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (N j : ℕ) :
    0 ≤ bernWeight φ a h N j :=
  mul_nonneg (Nat.cast_nonneg _) ((hφ.diffOp_pow hh _).nonneg (by positivity))

/-- The values `φ(a + mh)` are moments of the weights, with `C(j,m)/C(N,m)` in place of
`(j/N)^m`. -/
lemma sum_bernWeight (φ : ℝ → ℝ) (a h : ℝ) {N m : ℕ} (hm : m ≤ N) :
    ∑ j ∈ Finset.range (N + 1), bernWeight φ a h N j * ((j.choose m : ℝ) / N.choose m) =
      φ (a + m * h) := by
  rw [show N + 1 = m + (N - m + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero fun j hj => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hj)]; simp, zero_add,
    eq_sum_diffOp h (N - m) φ (a + m * h)]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp := Finset.mem_range.1 hp
  have h0 : (N.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  have h1 : (N.choose (m + p) : ℝ) * (m + p).choose m = N.choose m * (N - m).choose p := by
    have := Nat.choose_mul (n := N) (k := m + p) (s := m) (by omega)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  rw [bernWeight, show N - (m + p) = N - m - p by omega,
    show a + ((m + p : ℕ) : ℝ) * h = a + m * h + p * h by push_cast; ring]
  generalize (diffOp h ^ (N - m - p)) φ (a + m * h + p * h) = z
  field_simp
  linear_combination z * h1

/-- `C(j,m)/C(N,m)` is near `(j/N)^m`. -/
lemma choose_ratio {N j : ℕ} (hj : j ≤ N) {m : ℕ} (hm : 2 * m ≤ N) :
    0 ≤ (j.choose m : ℝ) / N.choose m ∧ (j.choose m : ℝ) / N.choose m ≤ 1 ∧
      |((j : ℝ) / N) ^ m - (j.choose m : ℝ) / N.choose m| ≤ 2 * m ^ 2 / N := by
  refine ⟨by positivity, ?_, ?_⟩
  · refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast Nat.choose_le_choose m hj
  induction m with
  | zero => simp
  | succ m ih =>
    have ih := ih (by omega)
    have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hmN : 2 * ((m : ℝ) + 1) ≤ N := by exact_mod_cast hm
    have hmN' : (0 : ℝ) < N - m := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hjN : (j : ℝ) ≤ N := by exact_mod_cast hj
    set R := (j.choose m : ℝ) / N.choose m with hR
    have hR0 : 0 ≤ R := by positivity
    have hR1 : R ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
      exact_mod_cast Nat.choose_le_choose m hj
    set x := (j : ℝ) / N with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := div_le_one_of_le₀ hjN hN.le
    -- the recursion
    have cs : ∀ n : ℕ, ((n.choose (m + 1) : ℕ) : ℝ) * (m + 1) = n.choose m * ((n : ℝ) - m) :=
      fun n => by
      rcases le_or_gt m n with h | h
      · have := Nat.choose_succ_right_eq n m
        have h2 : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := by push_cast [h]; ring
        rw [← h2]; exact_mod_cast this
      · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
    have hc0 : (N.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hc1 : (N.choose (m + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hrec : (j.choose (m + 1) : ℝ) / N.choose (m + 1) = R * (((j : ℝ) - m) / (N - m)) := by
      have e1 := cs j
      have e2 := cs N
      rw [hR, div_mul_div_comm, ← e1, ← e2, mul_div_mul_right _ _ hm1]
    rw [hrec]
    -- one factor
    have h1 : R * |x - ((j : ℝ) - m) / (N - m)| ≤ 2 * m / N := by
      rcases le_or_gt m j with h | h
      · have h2 : (m : ℝ) ≤ j := by exact_mod_cast h
        have h3 : x - ((j : ℝ) - m) / (N - m) = m * (N - j) / (N * (N - m)) := by
          rw [hx]; field_simp; ring
        have h4 : 0 ≤ (m : ℝ) * (N - j) / (N * (N - m)) := by
          have : (0 : ℝ) ≤ N - j := by linarith
          positivity
        rw [h3, abs_of_nonneg h4]
        refine (mul_le_of_le_one_left h4 hR1).trans ?_
        rw [div_le_div_iff₀ (by positivity) hN]
        have h5 : (N : ℝ) - j ≤ 2 * (N - m) := by linarith
        have h6 : 0 ≤ (m : ℝ) * N := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h5 h6]
      · rw [hR, Nat.choose_eq_zero_of_lt h]
        simp only [Nat.cast_zero, zero_div, zero_mul]
        positivity
    have h2 : x ^ (m + 1) - R * (((j : ℝ) - m) / (N - m)) =
        x * (x ^ m - R) + R * (x - ((j : ℝ) - m) / (N - m)) := by ring
    rw [h2]
    calc _ ≤ |x * (x ^ m - R)| + |R * (x - ((j : ℝ) - m) / (N - m))| := abs_add_le _ _
      _ = x * |x ^ m - R| + R * |x - ((j : ℝ) - m) / (N - m)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_nonneg hR0]
      _ ≤ 1 * (2 * m ^ 2 / N) + 2 * m / N := by gcongr
      _ ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / N := by
          rw [one_mul, ← add_div]
          gcongr
          push_cast; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-! ### The moments on `[0, 1]` -/

open MeasureTheory

/-- The unit interval as a type. -/
abbrev UnitI := Icc (0 : ℝ) 1

lemma continuous_rpow_unitI {s : ℝ} (hs : 0 ≤ s) : Continuous fun u : UnitI => (u : ℝ) ^ s :=
  continuous_subtype_val.rpow_const fun _ => .inr hs

lemma rpow_unitI_le (u : UnitI) {s : ℝ} (hs : 0 ≤ s) : (u : ℝ) ^ s ≤ 1 :=
  Real.rpow_le_one u.2.1 u.2.2 hs

/-- The discrete measure on `[0, 1]` with the weights `W j / A` at the points `(j/N)^q`. -/
noncomputable def discreteMeasure (W : ℕ → ℝ) (A : ℝ) (N q : ℕ) : Measure UnitI :=
  ∑ j ∈ Finset.range (N + 1), ENNReal.ofReal (W j / A) •
    Measure.dirac (projIcc (0 : ℝ) 1 zero_le_one (((j : ℝ) / N) ^ q))

lemma integral_discreteMeasure {W : ℕ → ℝ} (hW : ∀ j, 0 ≤ W j) {A : ℝ} (hA : 0 < A) {N : ℕ} (q : ℕ)
    (g : ℝ → ℝ) :
    ∫ u, g u ∂discreteMeasure W A N q =
      ∑ j ∈ Finset.range (N + 1), W j / A * g (((j : ℝ) / N) ^ q) := by
  rw [discreteMeasure, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have h1 : (j : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h2 : ((j : ℝ) / N) ^ q ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, pow_le_one₀ (by positivity) (div_le_one_of_le₀ h1 (Nat.cast_nonneg _))⟩
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (div_nonneg (hW j) hA.le),
      smul_eq_mul, projIcc_of_mem _ h2]
  · exact fun j _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma isProbabilityMeasure_discreteMeasure {W : ℕ → ℝ} (hW : ∀ j, 0 ≤ W j) {A : ℝ} (hA : 0 < A)
    {N : ℕ} (q : ℕ) (h : ∑ j ∈ Finset.range (N + 1), W j = A) :
    IsProbabilityMeasure (discreteMeasure W A N q) := by
  refine ⟨?_⟩
  rw [discreteMeasure, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => div_nonneg (hW j) hA.le, ← Finset.sum_div, h,
    div_self hA.ne', ENNReal.ofReal_one]

/-- **The Hausdorff moment problem for `φ`.** For `a > 0` there is a finite measure on `[0, 1]` with
`∫ u^s = φ(a + s)` for all `s > 0`. -/
lemma CompletelyMonotone.exists_measure (hφ : CompletelyMonotone φ) {a : ℝ} (ha : 0 < a) :
    ∃ ρ : Measure UnitI, IsFiniteMeasure ρ ∧ ∀ s, 0 < s → ∫ u, (u : ℝ) ^ s ∂ρ = φ (a + s) := by
  rcases (hφ.nonneg ha).eq_or_lt with h0 | hA
  · refine ⟨0, inferInstance, fun s hs => ?_⟩
    rw [integral_zero_measure]
    exact le_antisymm (hφ.nonneg (by linarith)) (h0 ▸ hφ.anti ha (by linarith))
  set A := φ a
  -- the discrete measures
  set q : ℕ → ℕ := fun r => (r + 1).factorial with hq
  have hq0 : ∀ r, (0 : ℝ) < q r := fun r => by exact_mod_cast Nat.factorial_pos _
  have hqr : ∀ r : ℕ, ((r : ℝ) + 1) ≤ q r := fun r => by
    exact_mod_cast Nat.self_le_factorial (r + 1)
  set W : ℕ → ℕ → ℝ := fun r => bernWeight φ a (1 / q r) (q r ^ 3) with hW
  have hW0 : ∀ r j, 0 ≤ W r j := fun r j =>
    bernWeight_nonneg hφ ha (by have := hq0 r; positivity) _ _
  have hWsum : ∀ r, ∑ j ∈ Finset.range (q r ^ 3 + 1), W r j = A := fun r => by
    have := sum_bernWeight φ a (1 / q r) (N := q r ^ 3) (m := 0) (Nat.zero_le _)
    simp only [Nat.choose_zero_right, Nat.cast_one, div_one, mul_one, Nat.cast_zero, zero_mul,
      add_zero] at this
    exact this
  set P : ℕ → ProbabilityMeasure UnitI := fun r => ⟨discreteMeasure (W r) A (q r ^ 3) (q r),
    isProbabilityMeasure_discreteMeasure (hW0 r) hA _ (hWsum r)⟩ with hP
  -- a limit point
  obtain ⟨P₀, -, hP₀⟩ := isCompact_univ.ultrafilter_le_nhds ((hyperfilter ℕ).map P) (by simp)
  have hlim : Tendsto P (hyperfilter ℕ) (𝓝 P₀) := hP₀
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hlim
  -- the moments for rational exponents
  have hrat : ∀ s : ℚ, 0 < s → ∫ u, (u : ℝ) ^ (s : ℝ) ∂(P₀ : Measure UnitI) = φ (a + s) / A := by
    intro s hs
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    set g : BoundedContinuousFunction UnitI ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨_, continuous_rpow_unitI hs'.le⟩
    have h1 := hlim g
    have h2 : Tendsto (fun r => ∫ u, g u ∂(P r : Measure UnitI)) atTop (𝓝 (φ (a + s) / A)) := by
      have h3 : Tendsto (fun r : ℕ => 2 * (s : ℝ) ^ 2 * (1 / ((r : ℝ) + 1))) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * (s : ℝ) ^ 2)
        rwa [mul_zero] at this
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h3
      filter_upwards [eventually_ge_atTop s.den, tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (2 * (s : ℝ)))] with r hr hr2
      have hq1 := hq0 r
      -- the integer `m = s q`
      obtain ⟨t, ht⟩ : s.den ∣ q r := Nat.dvd_factorial s.pos (by omega)
      set m : ℕ := s.num.toNat * t with hm
      have hmq : (m : ℝ) = s * q r := by
        have h4 : ((s.num.toNat : ℕ) : ℝ) = s * s.den := by
          have h5 : ((s.num.toNat : ℕ) : ℤ) = s.num := Int.toNat_of_nonneg (Rat.num_pos.2 hs).le
          have h6 : ((s.num.toNat : ℕ) : ℝ) = ((s.num : ℤ) : ℝ) := by exact_mod_cast h5
          rw [h6]; exact_mod_cast (Rat.mul_den_eq_num s).symm
        rw [hm, ht]; push_cast; rw [h4]; ring
      have hq1' : (1 : ℝ) ≤ q r := by
        have := hqr r
        linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      have hmN : 2 * m ≤ q r ^ 3 := by
        have : 2 * (m : ℝ) ≤ (q r : ℝ) ^ 3 := by
          rw [hmq]
          have h4 : 2 * (s : ℝ) ≤ q r := by have := hqr r; linarith
          calc 2 * ((s : ℝ) * q r) = 2 * s * q r * 1 := by ring
            _ ≤ q r * q r * q r := by gcongr
            _ = _ := by ring
        exact_mod_cast this
      have h5 : ∫ u, g u ∂(P r : Measure UnitI) =
          ∑ j ∈ Finset.range (q r ^ 3 + 1), W r j / A * ((j : ℝ) / (q r ^ 3 : ℕ)) ^ m := by
        have := integral_discreteMeasure (hW0 r) hA (N := q r ^ 3) (q r)
          fun x => x ^ (s : ℝ)
        refine this.trans (Finset.sum_congr rfl fun j _ => ?_)
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm, ← hmq,
          Real.rpow_natCast]
      have h6 : φ (a + s) / A = ∑ j ∈ Finset.range (q r ^ 3 + 1),
          W r j / A * ((j.choose m : ℝ) / (q r ^ 3).choose m) := by
        have := sum_bernWeight φ a (1 / q r) (N := q r ^ 3) (m := m) (by omega)
        rw [show a + s = a + m * (1 / q r) by rw [hmq]; field_simp, ← this, Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by rw [hW]; ring
      rw [h5, h6, ← Finset.sum_sub_distrib, Real.norm_eq_abs]
      calc _ ≤ ∑ j ∈ Finset.range (q r ^ 3 + 1), W r j / A * (2 * m ^ 2 / (q r ^ 3 : ℕ)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
            have hWA : 0 ≤ W r j / A := div_nonneg (hW0 r j) hA.le
            rw [← mul_sub, abs_mul, abs_of_nonneg hWA]
            exact mul_le_mul_of_nonneg_left
              (choose_ratio (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hmN).2.2 hWA
        _ = 2 * (s : ℝ) ^ 2 * (1 / q r) := by
            rw [← Finset.sum_mul, ← Finset.sum_div, hWsum, div_self hA.ne', hmq]
            push_cast; field_simp
        _ ≤ _ := by gcongr; exact hqr r
    exact tendsto_nhds_unique h1 (h2.mono_left Nat.hyperfilter_le_atTop)
  -- all exponents, by continuity
  have hall : ∀ s : ℝ, 0 < s → ∫ u, (u : ℝ) ^ s ∂(P₀ : Measure UnitI) = φ (a + s) / A := by
    intro s hs
    have h1 : ContinuousAt (fun s : ℝ => ∫ u, (u : ℝ) ^ s ∂(P₀ : Measure UnitI)) s := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
        (integrable_const _) (.of_forall fun u => Real.continuousAt_const_rpow' hs.ne')
      · filter_upwards [Ioi_mem_nhds hs] with t ht
        exact (continuous_rpow_unitI (le_of_lt ht)).aestronglyMeasurable
      · filter_upwards [Ioi_mem_nhds hs] with t ht
        refine .of_forall fun u => ?_
        rw [Real.norm_of_nonneg (Real.rpow_nonneg u.2.1 _)]
        exact rpow_unitI_le u (le_of_lt ht)
    have h2 : ContinuousAt (fun s : ℝ => φ (a + s) / A) s := by
      have h3 : ContinuousAt φ (a + s) := (hφ.contDiffAt (by linarith)).continuousAt
      exact (ContinuousAt.comp (f := fun s : ℝ => a + s) h3 (by fun_prop)).div_const _
    by_contra hne
    have h3 := ((h1.sub h2).eventually_ne (sub_ne_zero.2 hne)).and (Ioi_mem_nhds hs)
    obtain ⟨U, hU, hUo, hsU⟩ := eventually_nhds_iff.1 h3
    obtain ⟨x, hxU, r, rfl⟩ := Rat.denseRange_cast.inter_open_nonempty U hUo ⟨s, hsU⟩
    have h4 := hU _ hxU
    have h5 : 0 < r := by exact_mod_cast (h4.2 : (0 : ℝ) < r)
    exact h4.1 (sub_eq_zero.2 (hrat r h5))
  refine ⟨ENNReal.ofReal A • (P₀ : Measure UnitI), Measure.smul_finite _ ENNReal.ofReal_ne_top,
    fun s hs => ?_⟩
  rw [integral_smul_measure, hall s hs, ENNReal.toReal_ofReal hA.le, smul_eq_mul]
  field_simp

/-! ### The measure on the half-line -/

/-- A finite measure on `[0, 1]` is determined by its moments. -/
lemma ext_of_moments {μ ν : Measure UnitI} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ m : ℕ, ∫ u, (u : ℝ) ^ m ∂μ = ∫ u, (u : ℝ) ^ m ∂ν) : μ = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hint : ∀ (ρ : Measure UnitI) [IsFiniteMeasure ρ] (g : C(UnitI, ℝ)), Integrable g ρ :=
    fun ρ _ g => (BoundedContinuousFunction.mkOfCompact g).integrable ρ
  -- polynomials
  have hpoly : ∀ p : Polynomial ℝ, ∫ u, p.eval (u : ℝ) ∂μ = ∫ u, p.eval (u : ℝ) ∂ν := fun p => by
    simp only [Polynomial.eval_eq_sum_range]
    have hi : ∀ (ρ : Measure UnitI) [IsFiniteMeasure ρ] (i : ℕ),
        Integrable (fun u : UnitI => p.coeff i * (u : ℝ) ^ i) ρ := fun ρ _ i =>
      hint ρ ⟨fun u : UnitI => p.coeff i * (u : ℝ) ^ i, by fun_prop⟩
    rw [integral_finsetSum _ fun i _ => hi μ i, integral_finsetSum _ fun i _ => hi ν i]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, integral_const_mul, h]
  -- approximation
  set c := μ.real univ + ν.real univ with hc
  have hc0 : 0 ≤ c := by positivity
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 (f : C(UnitI, ℝ)) (ε / (c + 1))
    (by positivity)
  set P : C(UnitI, ℝ) := p.toContinuousMapOn _
  have h1 : ∀ (ρ : Measure UnitI) [IsFiniteMeasure ρ],
      |∫ u, p.eval (u : ℝ) ∂ρ - ∫ u, f u ∂ρ| ≤ ε / (c + 1) * ρ.real univ := fun ρ _ => by
    have h2 : ∫ u, p.eval (u : ℝ) ∂ρ - ∫ u, f u ∂ρ = ∫ u, (P - (f : C(UnitI, ℝ))) u ∂ρ :=
      (integral_sub (hint ρ P) (hint ρ (f : C(UnitI, ℝ)))).symm
    rw [h2, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const
      (.of_forall fun u => ((P - (f : C(UnitI, ℝ))).norm_coe_le_norm u).trans hp.le)
  have h2 := h1 μ
  have h3 := h1 ν
  rw [hpoly p] at h2
  rw [Real.dist_eq]
  have h4 : ε / (c + 1) * μ.real univ + ε / (c + 1) * ν.real univ ≤ ε := by
    rw [← mul_add, ← hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [abs_le] at h2 h3 ⊢
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- The measures for different `a` come from one measure `σ` with `∫_{u>0} u^{y-1} dσ = φ(y)`. -/
lemma CompletelyMonotone.exists_measure_unitI (hφ : CompletelyMonotone φ) :
    ∃ σ : Measure UnitI, IsFiniteMeasure σ ∧ ∀ y, 0 < y →
      ∫⁻ u in {u : UnitI | 0 < (u : ℝ)}, ENNReal.ofReal ((u : ℝ) ^ (y - 1)) ∂σ =
        ENNReal.ofReal (φ y) := by
  have hmeas : ∀ s : ℝ, Measurable fun u : UnitI => ENNReal.ofReal ((u : ℝ) ^ s) := fun s => by
    fun_prop
  -- the measures `u^{1-a} dρ_a`
  have key : ∀ a : ℝ, 0 < a → a < 1 → ∃ σ : Measure UnitI, IsFiniteMeasure σ ∧
      (∀ m : ℕ, ∫ u, (u : ℝ) ^ m ∂σ = φ (m + 1)) ∧ ∀ y, a < y →
      ∫⁻ u in {u : UnitI | 0 < (u : ℝ)}, ENNReal.ofReal ((u : ℝ) ^ (y - 1)) ∂σ =
        ENNReal.ofReal (φ y) := by
    intro a ha ha1
    obtain ⟨ρ, hρ, h1⟩ := hφ.exists_measure ha
    have hint : ∀ s : ℝ, 0 ≤ s → Integrable (fun u : UnitI => (u : ℝ) ^ s) ρ := fun s hs =>
      (BoundedContinuousFunction.mkOfCompact ⟨_, continuous_rpow_unitI hs⟩).integrable ρ
    have h2 : ∀ s : ℝ, 0 < s → ∫⁻ u, ENNReal.ofReal ((u : ℝ) ^ s) ∂ρ =
        ENNReal.ofReal (φ (a + s)) := fun s hs => by
      rw [← h1 s hs, ofReal_integral_eq_lintegral_ofReal (hint s hs.le)
        (.of_forall fun u => Real.rpow_nonneg u.2.1 _)]
    refine ⟨ρ.withDensity fun u => ENNReal.ofReal ((u : ℝ) ^ (1 - a)),
      isFiniteMeasure_withDensity (by rw [h2 _ (by linarith)]; exact ENNReal.ofReal_ne_top),
      fun m => ?_, fun y hy => ?_⟩
    · rw [integral_withDensity_eq_integral_toReal_smul (hmeas _)
        (.of_forall fun _ => ENNReal.ofReal_lt_top),
        show φ (m + 1) = φ (a + (1 - a + m)) by congr 1; ring,
        ← h1 _ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])]
      refine integral_congr_ae (.of_forall fun u => ?_)
      simp only
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg u.2.1 _), smul_eq_mul,
        Real.rpow_add_of_nonneg u.2.1 (by linarith) (Nat.cast_nonneg m), Real.rpow_natCast]
    · have hset : MeasurableSet {u : UnitI | 0 < (u : ℝ)} :=
        measurableSet_lt measurable_const measurable_subtype_coe
      rw [setLIntegral_withDensity_eq_setLIntegral_mul _ (hmeas _) (hmeas _) hset,
        show φ y = φ (a + (y - a)) by congr 1; ring, ← h2 _ (by linarith),
        ← lintegral_indicator hset]
      refine lintegral_congr fun u => ?_
      by_cases hu : 0 < (u : ℝ)
      · rw [indicator_of_mem (by exact hu), Pi.mul_apply,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _), ← Real.rpow_add hu]
        congr 2; ring
      · rw [indicator_of_notMem (by exact hu), le_antisymm (not_lt.1 hu) u.2.1,
          Real.zero_rpow (by linarith), ENNReal.ofReal_zero]
  obtain ⟨σ, hσ, hm, h1⟩ := key (1 / 2) (by norm_num) (by norm_num)
  refine ⟨σ, hσ, fun y hy => ?_⟩
  have ha : 0 < min y 1 / 2 := by positivity
  obtain ⟨σ', hσ', hm', h2⟩ := key (min y 1 / 2) ha (by linarith [min_le_right y 1])
  have h3 : σ = σ' := ext_of_moments fun m => by rw [hm, hm']
  rw [h3]
  exact h2 y (by linarith [min_le_left y 1])

/-- **Bernstein's theorem.** A completely monotone function `φ` on `(0, ∞)` is the Laplace transform
of a measure on `[0, ∞)`: `φ(y) = ∫ e^{-yt} dμ(t)` for all `y > 0`. The paper cites Widder and Berg,
Christensen and Ressel for it in the text after Theorem 4.3. -/
theorem bernstein (hφ : ContDiffOn ℝ ∞ φ (Ioi 0))
    (h : ∀ n : ℕ, ∀ y, 0 < y → 0 ≤ (-1) ^ n * iteratedDeriv n φ y) :
    ∃ μ : Measure ℝ, μ (Iio 0) = 0 ∧ ∀ y, 0 < y →
      Integrable (fun t => Real.exp (-(y * t))) μ ∧ φ y = ∫ t, Real.exp (-(y * t)) ∂μ := by
  have hcm : CompletelyMonotone φ := ⟨hφ, h⟩
  obtain ⟨σ, hσ, h1⟩ := hcm.exists_measure_unitI
  have hset : MeasurableSet {u : UnitI | 0 < (u : ℝ)} :=
    measurableSet_lt measurable_const measurable_subtype_coe
  have hlog : Measurable fun u : UnitI => -Real.log (u : ℝ) := by fun_prop
  have hd : Measurable fun u : UnitI => ENNReal.ofReal ((u : ℝ) ^ (-1 : ℝ)) := by fun_prop
  set μ : Measure ℝ := ((σ.restrict {u : UnitI | 0 < (u : ℝ)}).withDensity
    fun u => ENNReal.ofReal ((u : ℝ) ^ (-1 : ℝ))).map fun u : UnitI => -Real.log (u : ℝ) with hμ
  have h2 : ∀ y, 0 < y → ∫⁻ t, ENNReal.ofReal (Real.exp (-(y * t))) ∂μ = ENNReal.ofReal (φ y) := by
    intro y hy
    rw [hμ, lintegral_map (by fun_prop) hlog,
      lintegral_withDensity_eq_lintegral_mul _ hd (by fun_prop), ← h1 y hy]
    refine setLIntegral_congr_fun hset fun u hu => ?_
    have hu : 0 < (u : ℝ) := hu
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _),
      show Real.exp (-(y * -Real.log (u : ℝ))) = (u : ℝ) ^ y by
        rw [Real.rpow_def_of_pos hu]; congr 1; ring, ← Real.rpow_add hu]
    congr 2; ring
  refine ⟨μ, ?_, fun y hy => ?_⟩
  · rw [hμ, Measure.map_apply hlog measurableSet_Iio]
    have : (fun u : UnitI => -Real.log (u : ℝ)) ⁻¹' Iio 0 = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu => ?_
      have hu : -Real.log (u : ℝ) < 0 := hu
      linarith [Real.log_nonpos u.2.1 u.2.2]
    rw [this, measure_empty]
  · have hm : AEStronglyMeasurable (fun t => Real.exp (-(y * t))) μ := by fun_prop
    have hpos : 0 ≤ᵐ[μ] fun t => Real.exp (-(y * t)) := .of_forall fun t => (Real.exp_pos _).le
    refine ⟨⟨hm, ?_⟩, ?_⟩
    · rw [hasFiniteIntegral_iff_ofReal hpos, h2 y hy]
      exact ENNReal.ofReal_lt_top
    · rw [integral_eq_lintegral_of_nonneg_ae hpos hm, h2 y hy,
        ENNReal.toReal_ofReal (hcm.nonneg hy)]

end ContextShadow
