/-
"Shadow Tokens: Mathematical Proofs", Section 2: Theorem 2.1 (exact accumulation) and Corollary 2.2.

The step shadow is `g = ∑_j h_j 1_{[y_{j-1}, y_j)}` with `ε ≤ y_0 ≤ y_1 ≤ ⋯ ≤ y_N ≤ Y` and vectors
`h_j ∈ ℝ^d`. Its inner product with a function `v` in `L²([ε, Y], y^{k-2} dy)` is the sum
`∑_j h_j ∫_{y_{j-1}}^{y_j} v(y) y^{k-2} dy`. In the Lean files `h_1, …, h_N` are `h 0, …, h (N-1)`.
-/
import RecencyOperator.Truncation
import ShadowTokens.KernelModes

namespace ShadowTokens

open MeasureTheory Set Filter Topology
open RecencyOperator (step phi vcoeff continuousOn_phi)

variable {k ε Y : ℝ} {d N : ℕ}

/-- The step shadow `g_S(y) = ∑_j h_j 1_{[y_{j-1}, y_j)}(y)` with values in `ℝ^d`. -/
noncomputable def stepShadow (y : ℕ → ℝ) (h : Fin N → EuclideanSpace ℝ (Fin d)) :
    ℝ → EuclideanSpace ℝ (Fin d) := step (fun j : Fin N => y j) (fun j => y (j + 1)) h

/-- The inner product `⟨g, v⟩_{μ_k} = ∫_ε^Y v(y) g(y) y^{k-2} dy ∈ ℝ^d` of a function `g` with
values in `ℝ^d` and a real function `v`. -/
noncomputable def coeff (k ε Y : ℝ) (v : ℝ → ℝ) (g : ℝ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := ∫ z in ε..Y, (v z * z ^ (k - 2)) • g z

/-- The number `Φ_j = ∫_{y_{j-1}}^{y_j} v(y) y^{k-2} dy`. -/
noncomputable def mass (k : ℝ) (v : ℝ → ℝ) (y : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∫ z in y j..y (j + 1), v z * z ^ (k - 2)

/-- The accumulator `ĉ = ∑_{j=1}^N h_j ∫_{y_{j-1}}^{y_j} v(y) y^{k-2} dy`. -/
noncomputable def accumulator (k : ℝ) (v : ℝ → ℝ) (y : ℕ → ℝ)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin N, mass k v y j • h j

/-- `ε ≤ y_0 ≤ y_1 ≤ ⋯ ≤ y_N ≤ Y`. -/
structure IsPartition (ε Y : ℝ) (N : ℕ) (y : ℕ → ℝ) : Prop where
  left : ε ≤ y 0
  mono : ∀ j < N, y j ≤ y (j + 1)
  right : y N ≤ Y

lemma IsPartition.le {y : ℕ → ℝ} (hy : IsPartition ε Y N y) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    y i ≤ y j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (hy.mono j (by omega))

lemma IsPartition.mem {y : ℕ → ℝ} (hy : IsPartition ε Y N y) (j : Fin N) :
    ε ≤ y j ∧ y j ≤ y (j + 1) ∧ y (j + 1) ≤ Y :=
  ⟨hy.left.trans (hy.le (Nat.zero_le _) j.2.le), hy.mono j j.2, (hy.le j.2 le_rfl).trans hy.right⟩

/-- On `[y_{j-1}, y_j)` the step shadow has the value `h_j`. -/
lemma stepShadow_eq {y : ℕ → ℝ} (hy : IsPartition ε Y N y)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) {z : ℝ}
    (hz : z ∈ Ico (y j) (y (j + 1))) : stepShadow y h z = h j := by
  rw [stepShadow, step, Finset.sum_eq_single j, indicator_of_mem hz]
  · intro i _ hij
    refine indicator_of_notMem (fun hi => ?_) _
    rcases lt_or_gt_of_ne hij with h1 | h1
    · have := hy.le (i := i + 1) (j := j) (by simpa [Nat.succ_le_iff] using h1) j.2.le
      exact absurd (hi.2.trans_le this) (not_lt.2 hz.1)
    · have := hy.le (i := j + 1) (j := i) (by simpa [Nat.succ_le_iff] using h1) i.2.le
      exact absurd (hz.2.trans_le this) (not_lt.2 hi.1)
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Theorem 2.1 (exact accumulation)** for every function `v` for which `v(y) y^{k-2}` is
integrable on `[ε, Y]`: the inner product of the step shadow with `v` exists and is equal to the
accumulator. -/
theorem accumulation_of_integrable (hY : ε ≤ Y) {y : ℕ → ℝ} (hy : IsPartition ε Y N y)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) {v : ℝ → ℝ}
    (hv : IntegrableOn (fun z => v z * z ^ (k - 2)) (Ioc ε Y)) :
    IntervalIntegrable (fun z => (v z * z ^ (k - 2)) • stepShadow y h z) volume ε Y ∧
      coeff k ε Y v (stepShadow y h) = accumulator k v y h := by
  have e : ∀ z, (v z * z ^ (k - 2)) • stepShadow y h z =
      ∑ j : Fin N, (Ico (y j) (y (j + 1))).indicator (fun z => (v z * z ^ (k - 2)) • h j) z :=
    fun z => by
      rw [stepShadow, step, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hz : z ∈ Ico (y j) (y (j + 1))
      · rw [indicator_of_mem hz, indicator_of_mem hz]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, smul_zero]
  have hi : ∀ j : Fin N, IntegrableOn ((Ico (y j) (y (j + 1))).indicator
      fun z => (v z * z ^ (k - 2)) • h j) (Ioc ε Y) := fun j =>
    (hv.smul_const (h j)).indicator measurableSet_Ico
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY]
    simp_rw [e]
    exact integrable_finsetSum _ fun j _ => hi j
  · rw [coeff, intervalIntegral.integral_of_le hY]
    simp_rw [e]
    rw [integral_finsetSum _ fun j _ => hi j]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨h1, h2, h3⟩ := hy.mem j
    have h4 : (Ioc ε Y ∩ Ico (y j) (y (j + 1)) : Set ℝ) =ᵐ[volume] Ioc (y j) (y (j + 1)) := by
      rw [← inter_eq_right.2 (Ioc_subset_Ioc h1 h3)]
      exact Filter.EventuallyEqSet.inter .rfl Ico_ae_eq_Ioc
    rw [setIntegral_indicator measurableSet_Ico, setIntegral_congr_set h4, integral_smul_const,
      mass, intervalIntegral.integral_of_le h2]

/-- **Theorem 2.1 (exact accumulation)** for every bounded function `v` on `[ε, Y]` (bounded and
measurable): `ĉ = ⟨g_S, v⟩_{μ_k}`, with no error. -/
theorem accumulation (hε : 0 < ε) (hY : ε ≤ Y) {y : ℕ → ℝ} (hy : IsPartition ε Y N y)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) {v : ℝ → ℝ} {C : ℝ}
    (hm : AEStronglyMeasurable v (volume.restrict (Ioc ε Y))) (hC : ∀ z ∈ Icc ε Y, |v z| ≤ C) :
    coeff k ε Y v (stepShadow y h) = accumulator k v y h := by
  refine (accumulation_of_integrable hY hy h ?_).2
  have h1 : IntegrableOn (fun z : ℝ => z ^ (k - 2)) (Ioc ε Y) :=
    (ContinuousOn.integrableOn_Icc (continuousOn_id.rpow_const fun z hz =>
      .inl (hε.trans_le hz.1).ne')).mono_set Ioc_subset_Icc_self
  refine h1.bdd_mul hm (c := C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  exact hC z (Ioc_subset_Icc_self hz)

/-- **Theorem 2.1** for continuous functions. -/
theorem accumulation_of_continuousOn (hε : 0 < ε) (hY : ε ≤ Y) {y : ℕ → ℝ}
    (hy : IsPartition ε Y N y) (h : Fin N → EuclideanSpace ℝ (Fin d)) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc ε Y)) :
    coeff k ε Y v (stepShadow y h) = accumulator k v y h := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  exact accumulation hε hY hy h ((hv.mono Ioc_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioc) hC

/-- **Theorem 2.1 for the eigenfunctions `v_n` of `L_k`**: `ĉ_n = c_n` in the basis of the
normalized Robin modes. Here `phi k ε Y n` is `v_n(y)`. -/
theorem accumulation_robin (hε : 0 < ε) (hY : ε < Y) {y : ℕ → ℝ} (hy : IsPartition ε Y N y)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    coeff k ε Y (phi k ε Y n) (stepShadow y h) = accumulator k (phi k ε Y n) y h :=
  accumulation_of_continuousOn hε hY.le hy h (continuousOn_phi hε n)

/-- **Theorem 2.1 for the eigenfunctions `ψ_n` of `T_PT`.** -/
theorem accumulation_kernel (hε : 0 < ε) (hY : ε < Y) {y : ℕ → ℝ} (hy : IsPartition ε Y N y)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    coeff k ε Y (psiY k ε Y n) (stepShadow y h) = accumulator k (psiY k ε Y n) y h :=
  accumulation_of_continuousOn hε hY.le hy h (continuousOn_psiY hε hY n)

/-- The coefficient of the library `RecencyOperator` is the inner product with `v_n`. -/
lemma vcoeff_eq_coeff (g : ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    vcoeff k ε Y g n = coeff k ε Y (phi k ε Y n) g := by
  rw [vcoeff, coeff]
  simp_rw [smul_smul, mul_comm (phi k ε Y n _)]

/-- **Corollary 2.2 (incremental computation).** A new session `[y_N, y_{N+1})` with the vector
`h_{N+1}` changes the accumulator by `h_{N+1} Φ_{N+1}`. -/
theorem accumulator_succ (v : ℝ → ℝ) (y : ℕ → ℝ) (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) :
    accumulator k v y h =
      accumulator k v y (fun j : Fin N => h j.castSucc) + mass k v y N • h (Fin.last N) := by
  rw [accumulator, Fin.sum_univ_castSucc]; rfl

/-- **Corollary 2.2**, for the inner products: after the new session the inner product of the step
shadow with `v` is the old one plus `h_{N+1} Φ_{N+1}`. -/
theorem coeff_succ (hε : 0 < ε) (hY : ε ≤ Y) {y : ℕ → ℝ} (hy : IsPartition ε Y (N + 1) y)
    (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) {v : ℝ → ℝ} (hv : ContinuousOn v (Icc ε Y)) :
    coeff k ε Y v (stepShadow y h) =
      coeff k ε Y v (stepShadow y fun j : Fin N => h j.castSucc) +
        mass k v y N • h (Fin.last N) := by
  have hy' : IsPartition ε Y N y := ⟨hy.left, fun j hj => hy.mono j (by omega),
    (hy.mono N (by omega)).trans hy.right⟩
  rw [accumulation_of_continuousOn hε hY hy h hv, accumulator_succ,
    accumulation_of_continuousOn hε hY hy' _ hv]

end ShadowTokens
