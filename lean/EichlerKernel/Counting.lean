/-
The counting law of the eigenvalues of `T_PT` and the asymptotic law of the resolution thresholds:
"Every Context", Theorem 5.9(c), formula (28), and the last statement of Corollary 5.11.

For `ε > 0` there is a number `r` such that for all large `L` and all `n`
`σ̂((n+r)π/L) - ε ≤ σ_n(L)` and `σ_{n+r}(L) ≤ σ̂(nπ/L) + ε`. The operator on `[0, L]` is compared
with the convolution of the even extension of period `2L`, for which the cosines `cos(jπt/L)` are
eigenfunctions with the eigenvalues `σ̂(jπ/L)`. The difference is small on the functions that
satisfy `r` linear conditions near the ends of the interval (`Corner.lean`), and `r` conditions move
the index of an eigenvalue by at most `r`. The paper derives the law from the theory of truncated
convolution operators instead.
-/
import EichlerKernel.Corner

namespace EichlerKernel

open MeasureTheory Filter Topology Function Finset
open scoped InnerProductSpace

variable {k L lam : ℝ}

/-! ### The functionals at the ends of the interval -/

/-- The indicator function of the cell `(i/q, (i+1)/q]`. -/
noncomputable def cellF (q i : ℕ) : ℝ → ℝ :=
  (Set.Ioc (i / q : ℝ) ((i + 1 : ℕ) / q : ℝ)).indicator fun _ => 1

lemma measurable_cellF (q i : ℕ) : Measurable (cellF q i) :=
  measurable_const.indicator measurableSet_Ioc

lemma norm_cellF_le (q i : ℕ) (s : ℝ) : ‖cellF q i s‖ ≤ 1 := by
  rw [cellF]
  by_cases h : s ∈ Set.Ioc (i / q : ℝ) ((i + 1 : ℕ) / q : ℝ)
  · rw [Set.indicator_of_mem h, norm_one]
  · rw [Set.indicator_of_notMem h, norm_zero]; exact zero_le_one

lemma memLp_cellF (L : ℝ) (q i : ℕ) : MemLp (cellF q i) 2 (lebI 0 L) :=
  MemLp.of_bound (measurable_cellF q i).aestronglyMeasurable 1 (.of_forall (norm_cellF_le q i))

lemma memLp_cellF' (L : ℝ) (q i : ℕ) : MemLp (fun s => cellF q i (L - s)) 2 (lebI 0 L) :=
  MemLp.of_bound ((measurable_cellF q i).comp (by fun_prop)).aestronglyMeasurable 1
    (.of_forall fun _ => norm_cellF_le q i _)

/-- The integral over a cell is a linear functional on `L²([0, L])`. -/
lemma integral_cell {R q i : ℕ} (hq : 0 < q) (hi : i < R * q) (hRL : (R : ℝ) ≤ L) (g : ℝ → ℝ) :
    ∫ s in (i / q : ℝ)..((i + 1 : ℕ) / q : ℝ), g s = ∫ s, cellF q i s * g s ∂(lebI 0 L) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hle : (i / q : ℝ) ≤ ((i + 1 : ℕ) / q : ℝ) := by push_cast; gcongr; linarith
  have hsub : Set.Ioc (i / q : ℝ) ((i + 1 : ℕ) / q : ℝ) ⊆ Set.Ioc 0 L := by
    refine Set.Ioc_subset_Ioc (by positivity) (le_trans ?_ hRL)
    rw [div_le_iff₀ hq']
    exact_mod_cast hi
  have h1 : ∀ s, cellF q i s * g s =
      (Set.Ioc (i / q : ℝ) ((i + 1 : ℕ) / q : ℝ)).indicator g s := by
    intro s
    rw [cellF]
    by_cases h : s ∈ Set.Ioc (i / q : ℝ) ((i + 1 : ℕ) / q : ℝ)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  simp_rw [h1]
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left hsub, intervalIntegral.integral_of_le hle]

lemma integral_cell' {R q i : ℕ} (hq : 0 < q) (hi : i < R * q) (hRL : (R : ℝ) ≤ L) (hL : 0 < L)
    (g : ℝ → ℝ) : ∫ s in (i / q : ℝ)..((i + 1 : ℕ) / q : ℝ), g (L - s) =
      ∫ s, cellF q i (L - s) * g s ∂(lebI 0 L) := by
  rw [integral_cell hq hi hRL, integral_lebI hL.le, integral_lebI hL.le]
  have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := L)
    (fun s => cellF q i (L - s) * g s) L
  rw [sub_self, sub_zero] at h1
  rw [← h1]
  simp only [sub_sub_cancel]

/-- The sum of the absolute values of the functionals. -/
noncomputable def cellSum (L : ℝ) (R q : ℕ) (v : Lp ℝ 2 (lebI 0 L)) : ℝ :=
  ∑ i ∈ range (R * q), |⟪(memLp_cellF L q i).toLp _, v⟫_ℝ| +
    ∑ i ∈ range (R * q), |⟪(memLp_cellF' L q i).toLp _, v⟫_ℝ|

lemma continuous_cellSum (L : ℝ) (R q : ℕ) : Continuous (cellSum L R q) := by
  unfold cellSum
  fun_prop

/-! ### The form on cosine polynomials -/

lemma sum_cosE_ae (hL : 0 < L) (x : ℕ → ℝ) (M : ℕ) :
    (∑ j ∈ range M, x j • cosE hL j : Lp ℝ 2 (lebI 0 L)) =ᵐ[lebI 0 L] cpoly L x M := by
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h1 : ∀ᵐ t ∂(lebI 0 L), ∀ j ∈ range M, (x j • cosE hL j : Lp ℝ 2 (lebI 0 L)) t =
      x j * cosN L j t := by
    rw [Filter.eventually_all_finset]
    intro j _
    filter_upwards [Lp.coeFn_smul (x j) (cosE hL j), (memLp_cosN hL j).coeFn_toLp] with t h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul]
    congr 1
  filter_upwards [h1] with t ht
  rw [Finset.sum_apply, cpoly]
  exact sum_congr rfl ht

lemma norm_sum_cosE (hL : 0 < L) (x : ℕ → ℝ) (M : ℕ) :
    ‖∑ j ∈ range M, x j • cosE hL j‖ ^ 2 = ∑ j ∈ range M, x j ^ 2 := by
  have h1 := integral_cpoly_mul hL x x M
  rw [norm_sq_eq_integral]
  simp only [← sq] at h1
  rw [← h1]
  refine integral_congr_ae ?_
  filter_upwards [sum_cosE_ae hL x M] with t ht
  rw [ht]

/-- **The form of `T_PT` on a cosine polynomial** is `∑ σ̂(jπ/L) x_j²` up to a small multiple of the
square of the norm and the functionals at the ends of the interval. -/
theorem form_cosines (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ R q : ℕ, 0 < R ∧ ∀ L : ℝ, ∀ hL : 0 < L, (R : ℝ) ≤ L → ∀ (x : ℕ → ℝ) (M : ℕ),
      ∀ v : Lp ℝ 2 (lebI 0 L), v = ∑ j ∈ range M, x j • cosE hL j →
      |⟪Top k 0 0 L v, v⟫_ℝ - ∑ j ∈ range M, symb k (j * Real.pi / L) * x j ^ 2| ≤
        ε * ‖v‖ ^ 2 + 2 ^ (-k) * cellSum L R q v * (Real.sqrt L * ‖v‖) := by
  obtain ⟨R, q, hq, hR, hb⟩ := corner_bound hk (half_pos hε)
  refine ⟨R, q, hR, fun L hL hRL x M v hv => ?_⟩
  have hae : v =ᵐ[lebI 0 L] cpoly L x M := by rw [hv]; exact sum_cosE_ae hL x M
  have hg := evenPer_cpoly hL x M
  have hN : ∫ s in (0 : ℝ)..L, cpoly L x M s ^ 2 = ‖v‖ ^ 2 := by
    rw [← integral_lebI hL.le, norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hae] with t ht
    rw [ht]
  have hN' : ∫ s in (0 : ℝ)..L, cpoly L x M (L - s) ^ 2 = ‖v‖ ^ 2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun s => cpoly L x M s ^ 2), sub_self, sub_zero,
      hN]
  have h1 := hb L hRL _ hg ‖v‖ (norm_nonneg _) hN.le
  have h2 := hb L hRL _ hg.reflect ‖v‖ (norm_nonneg _) hN'.le
  have hconv : ∀ t, ∫ s, ptKer k t s * cpoly L x M s =
      cpoly L (fun j => symb k (j * Real.pi / L) * x j) M t := conv_cpoly hk x M
  have hform := qform_eq_sub_corner hk hg hL (by simp_rw [hconv]; fun_prop)
  simp_rw [hconv] at hform
  rw [integral_cpoly_mul hL] at hform
  have hT : ⟪Top k 0 0 L v, v⟫_ℝ = qform (lebI 0 L) (ptKer k) (cpoly L x M) := by
    rw [← qform_congr hae, ← aKer_zero_eq]
    exact inner_intOp (sqKer_aKer k 0 0 L) v v
  have hc : cellSum L R q v =
      ∑ i ∈ range (R * q), |∫ s in (i / q : ℝ)..((i + 1 : ℕ) / q : ℝ), cpoly L x M s| +
      ∑ i ∈ range (R * q), |∫ s in (i / q : ℝ)..((i + 1 : ℕ) / q : ℝ), cpoly L x M (L - s)| := by
    rw [cellSum]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      rw [integral_cell hq (mem_range.1 hi) hRL, inner_eq_integral]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hae, (memLp_cellF L q i).coeFn_toLp] with t h3 h4
      rw [h3, h4]
    · refine sum_congr rfl fun i hi => ?_
      rw [integral_cell' hq (mem_range.1 hi) hRL hL, inner_eq_integral]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hae, (memLp_cellF' L q i).coeFn_toLp] with t h3 h4
      rw [h3, h4]
  have h3 : ⟪Top k 0 0 L v, v⟫_ℝ - ∑ j ∈ range M, symb k (j * Real.pi / L) * x j ^ 2 =
      -(corner k L (cpoly L x M) + corner k L fun t => cpoly L x M (L - t)) := by
    rw [hT, hform]
    have : ∑ j ∈ range M, symb k (j * Real.pi / L) * x j * x j =
        ∑ j ∈ range M, symb k (j * Real.pi / L) * x j ^ 2 :=
      sum_congr rfl fun j _ => by ring
    rw [this]; ring
  rw [h3, abs_neg]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  rw [hc]; ring

/-! ### Two-sided bounds for the eigenvalues -/

lemma symb_antitone (hk : 0 < k) (hL : 0 < L) {i j : ℕ} (h : i ≤ j) :
    symb k (j * Real.pi / L) ≤ symb k (i * Real.pi / L) := by
  have h0 : ∀ i : ℕ, (0 : ℝ) ≤ i * Real.pi / L := fun i => by positivity
  refine (symb_strictAntiOn hk).antitoneOn (h0 i) (h0 j) ?_
  gcongr

/-- **Lower bound**: `σ̂((n+r)π/L) - ε ≤ σ_n(L)`, with `r` independent of `n` and `L`. -/
theorem symb_sub_le_sigma (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ r R : ℕ, 0 < R ∧ ∀ L : ℝ, (R : ℝ) ≤ L → ∀ n : ℕ,
      symb k ((n + r : ℕ) * Real.pi / L) - ε ≤ sigma k 0 0 L n := by
  obtain ⟨R, q, hR, hb⟩ := form_cosines hk hε
  refine ⟨R * q + R * q, R, hR, fun L hRL n => ?_⟩
  have hL : 0 < L := lt_of_lt_of_le (by exact_mod_cast hR) hRL
  have he := eigenSeq_sigma hk hL 0
  set r := R * q + R * q with hr
  let G : ℕ → Lp ℝ 2 (lebI 0 L) := fun i => if i < n then psi k 0 0 L i else
    if i < n + R * q then (memLp_cellF L q (i - n)).toLp _ else
      (memLp_cellF' L q (i - n - R * q)).toLp _
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_of_linear (n := n + r + 1) (m := n + r) (by omega)
    fun i j => ⟪G i, cosE hL j⟫_ℝ
  set y : ℕ → ℝ := fun j => if h : j < n + r + 1 then x ⟨j, h⟩ else 0 with hy
  have hyx : ∀ j : Fin (n + r + 1), y j = x j := fun j => by
    simp only [hy, j.2, dite_true]
  set v := ∑ j ∈ range (n + r + 1), y j • cosE hL j with hv
  have hvin : ∀ i < n + r, ⟪G i, v⟫_ℝ = 0 := by
    intro i hi
    rw [hv, sum_range, _root_.inner_sum]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) (hx ⟨i, hi⟩)
    rw [real_inner_smul_right, hyx]
  have hcell : cellSum L R q v = 0 := by
    rw [cellSum, sum_eq_zero, sum_eq_zero, add_zero]
    · intro i hi
      have hi' := mem_range.1 hi
      have h1 := hvin (n + R * q + i) (by omega)
      have h2 : G (n + R * q + i) = (memLp_cellF' L q i).toLp _ := by
        simp only [G]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        congr 1
        · rw [show n + R * q + i - n - R * q = i by omega]
      rw [← h2, h1, abs_zero]
    · intro i hi
      have hi' := mem_range.1 hi
      have h1 := hvin (n + i) (by omega)
      have h2 : G (n + i) = (memLp_cellF L q i).toLp _ := by
        simp only [G]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        congr 1
        · rw [show n + i - n = i by omega]
      rw [← h2, h1, abs_zero]
  have h1 := hb L hL hRL y (n + r + 1) v hv
  rw [hcell, mul_zero, zero_mul, add_zero] at h1
  have h2 : ⟪Top k 0 0 L v, v⟫_ℝ ≤ sigma k 0 0 L n * ‖v‖ ^ 2 := he.inner_le fun i hi => by
    have h3 := hvin i (by omega)
    have h4 : G i = psi k 0 0 L i := by simp only [G]; rw [ite_eq_left hi]
    rwa [h4] at h3
  have hnorm : ‖v‖ ^ 2 = ∑ j ∈ range (n + r + 1), y j ^ 2 := norm_sum_cosE hL y _
  have h3 : symb k ((n + r : ℕ) * Real.pi / L) * ‖v‖ ^ 2 ≤
      ∑ j ∈ range (n + r + 1), symb k (j * Real.pi / L) * y j ^ 2 := by
    rw [hnorm, mul_sum]
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact symb_antitone hk hL (Nat.lt_succ_iff.1 (mem_range.1 hj))
  have hpos : 0 < ‖v‖ ^ 2 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
    rw [hnorm]
    refine sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_range.2 j.2, ?_⟩
    rw [hyx]
    have : x j ≠ 0 := hj
    positivity
  have h4 := (abs_le.1 h1).1
  refine le_of_mul_le_mul_right ?_ hpos
  rw [sub_mul]
  linarith

/-- **Upper bound**: `σ_{n+r}(L) ≤ σ̂(nπ/L) + ε`, with `r` independent of `n` and `L`. -/
theorem sigma_le_symb_add (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ r R : ℕ, 0 < R ∧ ∀ L : ℝ, (R : ℝ) ≤ L → ∀ n : ℕ,
      sigma k 0 0 L (n + r) ≤ symb k (n * Real.pi / L) + ε := by
  obtain ⟨R, q, hR, hb⟩ := form_cosines hk hε
  refine ⟨R * q + R * q, R, hR, fun L hRL n => ?_⟩
  have hL : 0 < L := lt_of_lt_of_le (by exact_mod_cast hR) hRL
  have he := eigenSeq_sigma hk hL 0
  let G : ℕ → Lp ℝ 2 (lebI 0 L) := fun i => if i < n then cosE hL i else
    if i < n + R * q then (memLp_cellF L q (i - n)).toLp _ else
      (memLp_cellF' L q (i - n - R * q)).toLp _
  refine he.le_of_conditions (n := n + (R * q + R * q)) (fun i => G i) fun u hu => ?_
  have hG : ∀ i < n + (R * q + R * q), ⟪G i, u⟫_ℝ = 0 := fun i hi => hu ⟨i, hi⟩
  have hcell : cellSum L R q u = 0 := by
    rw [cellSum, sum_eq_zero, sum_eq_zero, add_zero]
    · intro i hi
      have hi' := mem_range.1 hi
      have h1 := hG (n + R * q + i) (by omega)
      have h2 : G (n + R * q + i) = (memLp_cellF' L q i).toLp _ := by
        simp only [G]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        congr 1
        · rw [show n + R * q + i - n - R * q = i by omega]
      rw [← h2, h1, abs_zero]
    · intro i hi
      have hi' := mem_range.1 hi
      have h1 := hG (n + i) (by omega)
      have h2 : G (n + i) = (memLp_cellF L q i).toLp _ := by
        simp only [G]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        congr 1
        · rw [show n + i - n = i by omega]
      rw [← h2, h1, abs_zero]
  set x : ℕ → ℝ := fun j => ⟪cosE hL j, u⟫_ℝ with hx
  have hx0 : ∀ j < n, x j = 0 := by
    intro j hj
    have h1 := hG j (by omega)
    have h2 : G j = cosE hL j := by simp only [G]; rw [ite_eq_left hj]
    rwa [h2] at h1
  set v : ℕ → Lp ℝ 2 (lebI 0 L) := fun M => ∑ j ∈ range M, x j • cosE hL j with hv
  have hlim : Tendsto v atTop (𝓝 u) := by
    have h1 := ((cosBasis hL).hasSum_repr u).tendsto_sum_nat
    simpa only [HilbertBasis.repr_apply_apply, cosBasis_apply] using h1
  have hbound : ∀ M, ⟪Top k 0 0 L (v M), v M⟫_ℝ ≤ (symb k (n * Real.pi / L) + ε) * ‖v M‖ ^ 2 +
      2 ^ (-k) * cellSum L R q (v M) * (Real.sqrt L * ‖v M‖) := by
    intro M
    have h1 := (abs_le.1 (hb L hL hRL x M (v M) rfl)).2
    have h2 : ∑ j ∈ range M, symb k (j * Real.pi / L) * x j ^ 2 ≤
        symb k (n * Real.pi / L) * ‖v M‖ ^ 2 := by
      rw [hv, norm_sum_cosE hL, mul_sum]
      refine sum_le_sum fun j _ => ?_
      rcases lt_or_ge j n with hj | hj
      · rw [hx0 j hj]; simp
      · exact mul_le_mul_of_nonneg_right (symb_antitone hk hL hj) (sq_nonneg _)
    linarith
  have h1 : Tendsto (fun M => ⟪Top k 0 0 L (v M), v M⟫_ℝ) atTop (𝓝 ⟪Top k 0 0 L u, u⟫_ℝ) :=
    (((Top k 0 0 L).continuous.tendsto u).comp hlim).inner hlim
  have h2 : Tendsto (fun M => (symb k (n * Real.pi / L) + ε) * ‖v M‖ ^ 2 +
      2 ^ (-k) * cellSum L R q (v M) * (Real.sqrt L * ‖v M‖)) atTop
      (𝓝 ((symb k (n * Real.pi / L) + ε) * ‖u‖ ^ 2 +
        2 ^ (-k) * cellSum L R q u * (Real.sqrt L * ‖u‖))) :=
    ((hlim.norm.pow 2).const_mul _).add
      ((((continuous_cellSum L R q).tendsto u).comp hlim).const_mul _ |>.mul
        (hlim.norm.const_mul _))
  rw [hcell, mul_zero, zero_mul, add_zero] at h2
  exact le_of_tendsto_of_tendsto' h1 h2 hbound

/-! ### The symbol takes every value between `0` and its maximum once -/

theorem continuous_symb (hk : 0 < k) : Continuous (symb k) := by
  have h1 : ∀ ξ : ℝ, ContinuousAt (fun ξ : ℝ => Complex.Gamma (k / 2 + ξ * Complex.I)) ξ := by
    intro ξ
    refine ContinuousAt.comp (f := fun ξ : ℝ => (k / 2 + ξ * Complex.I : ℂ))
      (Complex.continuousAt_Gamma _ fun m hm => ?_) (by fun_prop)
    have h2 := congrArg Complex.re hm
    simp at h2
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h3 : Continuous fun ξ : ℝ => Complex.Gamma (k / 2 + ξ * Complex.I) :=
    continuous_iff_continuousAt.2 h1
  unfold symb
  fun_prop

theorem symb_tendsto_zero (hk : 0 < k) : Tendsto (symb k) atTop (𝓝 0) := by
  set C := ‖Complex.Gamma (((k / 2 + 1 : ℝ) : ℂ) + (0 : ℝ) * Complex.I)‖ with hC
  have h1 : ∀ᶠ ξ in atTop, symb k ξ ≤ C ^ 2 / Real.Gamma k * (ξ ^ 2)⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with ξ hξ
    have hne : (k / 2 + ξ * Complex.I : ℂ) ≠ 0 := by
      intro h0
      have h1 : (k / 2 + ξ * Complex.I : ℂ).im = 0 := by rw [h0, Complex.zero_im]
      exact hξ.ne' (by simpa using h1)
    have h2 := norm_Gamma_le (x := k / 2 + 1) (ξ := 0) (η := ξ) (by positivity)
      (by rw [abs_zero]; exact abs_nonneg _)
    have h3 : (((k / 2 + 1 : ℝ) : ℂ) + ξ * Complex.I) = (k / 2 + ξ * Complex.I) + 1 := by
      push_cast; ring
    rw [h3, Complex.Gamma_add_one _ hne, norm_mul, ← hC] at h2
    have h4 : ξ ≤ ‖(k / 2 + ξ * Complex.I : ℂ)‖ := by
      have h1 : (k / 2 + ξ * Complex.I : ℂ).im = ξ := by simp
      have h2 := Complex.abs_im_le_norm (k / 2 + ξ * Complex.I : ℂ)
      rw [h1] at h2
      exact (le_abs_self ξ).trans h2
    have h5 : ξ * ‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ≤ C :=
      (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)).trans h2
    have h6 := pow_le_pow_left₀ (by positivity) h5 2
    have h7 := Real.Gamma_pos_of_pos hk
    rw [symb, div_mul_eq_mul_div, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ h7.le
    rw [le_div_iff₀ (by positivity)]
    rw [mul_pow] at h6
    linarith
  have h2 : Tendsto (fun ξ : ℝ => C ^ 2 / Real.Gamma k * (ξ ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (two_ne_zero))).const_mul
      (C ^ 2 / Real.Gamma k)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (.of_forall fun ξ => (symb_pos hk ξ).le) h1

/-- The number `ξ_λ`: for `0 < λ < σ̂(0)` the equation `σ̂(ξ) = λ` has exactly one positive
solution. -/
theorem exists_unique_xi (hk : 0 < k) (hl : 0 < lam) (hl2 : lam < symb k 0) :
    ∃! ξ, 0 < ξ ∧ symb k ξ = lam := by
  obtain ⟨X, h1, hX⟩ := (((symb_tendsto_zero hk).eventually (gt_mem_nhds hl)).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨ξ, hξ, h2⟩ := intermediate_value_Icc' hX.le (continuous_symb hk).continuousOn
    ⟨h1.le, hl2.le⟩
  have h3 : 0 < ξ := by
    refine lt_of_le_of_ne hξ.1 fun h => ?_
    rw [← h] at h2
    exact hl2.ne' h2
  refine ⟨ξ, ⟨h3, h2⟩, fun η ⟨h4, h5⟩ => ?_⟩
  exact (symb_strictAntiOn hk).injOn h4.le h3.le (h5.trans h2.symm)

/-! ### The counting law -/

/-- **`σ_n(L) → σ̂(πx)`** if `L → ∞` and `n/L → x ≥ 0` ("Every Context", Appendix C.1). -/
theorem sigma_tendsto_of_ratio (hk : 0 < k) {ι : Type*} {l : Filter ι} {n : ι → ℕ} {L : ι → ℝ}
    {x : ℝ} (hL : Tendsto L l atTop) (hn : Tendsto (fun i => n i / L i) l (𝓝 x)) :
    Tendsto (fun i => sigma k 0 0 (L i) (n i)) l (𝓝 (symb k (x * Real.pi))) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hc := continuous_symb hk
  have hr : ∀ r : ℝ, Tendsto (fun i => symb k ((n i + r) * Real.pi / L i)) l
      (𝓝 (symb k (x * Real.pi))) := by
    intro r
    refine (hc.tendsto _).comp ?_
    have h1 : Tendsto (fun i => r / L i) l (𝓝 0) := hL.const_div_atTop r
    have h2 := (hn.add h1).mul_const Real.pi
    rw [add_zero] at h2
    refine h2.congr fun i => ?_
    ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r1, R1, -, h1⟩ := symb_sub_le_sigma hk (half_pos hε)
  obtain ⟨r2, R2, -, h2⟩ := sigma_le_symb_add hk (half_pos hε)
  have hup : ∀ᶠ i in l, sigma k 0 0 (L i) (n i) < symb k (x * Real.pi) + ε := by
    rcases eq_or_ne x 0 with rfl | hx
    · filter_upwards [hL.eventually_gt_atTop 0] with i hi
      have := sigma_lt_symb hk hi (n i)
      rw [zero_mul]; linarith
    · have hx' : 0 < x := by
        refine lt_of_le_of_ne ?_ hx.symm
        refine ge_of_tendsto hn ?_
        filter_upwards [hL.eventually_gt_atTop 0] with i hi
        positivity
      -- `n i ≥ r2` in the end
      have hn' : ∀ᶠ i in l, (r2 : ℝ) ≤ n i := by
        have h3 := (hn.pos_mul_atTop hx' hL).eventually_ge_atTop (r2 : ℝ)
        filter_upwards [h3, hL.eventually_gt_atTop 0] with i hi hi2
        rwa [div_mul_cancel₀ _ hi2.ne'] at hi
      have h4 := (hr (-r2)).eventually (gt_mem_nhds
        (show symb k (x * Real.pi) < symb k (x * Real.pi) + ε / 2 by linarith))
      filter_upwards [hn', h4, hL.eventually_ge_atTop (R2 : ℝ)] with i hi hi2 hi3
      have h5 := h2 (L i) hi3 (n i - r2)
      have h6 : r2 ≤ n i := by exact_mod_cast hi
      rw [Nat.sub_add_cancel h6, Nat.cast_sub h6, sub_eq_add_neg] at h5
      linarith
  have hlo : ∀ᶠ i in l, symb k (x * Real.pi) - ε < sigma k 0 0 (L i) (n i) := by
    have h4 := (hr r1).eventually (lt_mem_nhds
      (show symb k (x * Real.pi) - ε / 2 < symb k (x * Real.pi) by linarith))
    filter_upwards [h4, hL.eventually_ge_atTop (R1 : ℝ)] with i hi hi2
    have h5 := h1 (L i) hi2 (n i)
    push_cast at h5
    linarith
  filter_upwards [hup, hlo] with i h3 h4
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma ncard_ge_of_sigma (hk : 0 < k) (hL : 0 < L) (hl : 0 < lam) {n : ℕ}
    (h : ∀ m < n, lam ≤ sigma k 0 0 L m) :
    n ≤ {n | 1 / 2 ≤ fid (sigma k 0 0 L n) lam}.ncard := by
  have h1 : (↑(range n) : Set ℕ) ⊆ {n | 1 / 2 ≤ fid (sigma k 0 0 L n) lam} := by
    intro m hm
    rw [Set.mem_ofPred_eq, half_le_fid (sigma_pos hk hL 0 m) hl]
    exact h m (mem_range.1 (Finset.mem_coe.1 hm))
  have h2 := Set.ncard_le_ncard h1 (resolved_finite hk hL hl)
  rwa [Set.ncard_coe_finset, card_range] at h2

lemma ncard_le_of_sigma (hk : 0 < k) (hL : 0 < L) (hl : 0 < lam) {n : ℕ}
    (h : sigma k 0 0 L n < lam) :
    {n | 1 / 2 ≤ fid (sigma k 0 0 L n) lam}.ncard ≤ n := by
  have h1 : {n | 1 / 2 ≤ fid (sigma k 0 0 L n) lam} ⊆ (↑(range n) : Set ℕ) := by
    intro m hm
    rw [Set.mem_ofPred_eq, half_le_fid (sigma_pos hk hL 0 m) hl] at hm
    rw [Finset.mem_coe, mem_range]
    by_contra h2
    exact absurd (hm.trans ((sigma_strictAnti hk hL 0).antitone (not_lt.1 h2))) (not_le.2 h)
  have h2 := Set.ncard_le_ncard h1 (Finset.finite_toSet _)
  rwa [Set.ncard_coe_finset, card_range] at h2

/-- **The counting law** ("Every Context", Appendix C.1 and Corollary 5.11): the number of resolved
modes, that is of the `n` with `σ_n(L) ≥ λ`, grows like `ξ_λ L/π`. -/
theorem resolved_ncard_div_tendsto (hk : 0 < k) (hl : 0 < lam) {ξ : ℝ} (hξ : 0 < ξ)
    (h : symb k ξ = lam) :
    Tendsto (fun L => ({n | 1 / 2 ≤ fid (sigma k 0 0 L n) lam}.ncard : ℝ) / L) atTop
      (𝓝 (ξ / Real.pi)) := by
  have hπ := Real.pi_pos
  rw [tendsto_order]
  constructor
  · -- below: `n ≈ (ξ - δ) L / π`
    intro a ha
    obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt ha (div_pos hξ hπ))
    have hab : a < b := (le_max_left _ _).trans_lt hb1
    have hb0 : 0 < b := (le_max_right _ _).trans_lt hb1
    have h1 : Tendsto (fun L : ℝ => ⌊b * L⌋₊ / L) atTop (𝓝 b) :=
      tendsto_nat_floor_mul_div_atTop hb0.le
    have h2 := sigma_tendsto_of_ratio hk tendsto_id h1
    have h3 : lam < symb k (b * Real.pi) := by
      rw [← h]
      exact symb_strictAntiOn hk (mul_pos hb0 hπ).le hξ.le ((lt_div_iff₀ hπ).1 hb2)
    filter_upwards [h2.eventually (lt_mem_nhds h3), h1.eventually (lt_mem_nhds hab),
      eventually_gt_atTop 0] with L h4 h5 hL
    refine h5.trans_le (div_le_div_of_nonneg_right ?_ hL.le)
    exact_mod_cast ncard_ge_of_sigma hk hL hl fun m hm =>
      h4.le.trans ((sigma_strictAnti hk hL 0).antitone hm.le)
  · intro a ha
    obtain ⟨b, hb1, hb2⟩ := exists_between ha
    have hb0 : 0 < b := (div_pos hξ hπ).trans hb1
    have h1 : Tendsto (fun L : ℝ => ⌊b * L⌋₊ / L) atTop (𝓝 b) :=
      tendsto_nat_floor_mul_div_atTop hb0.le
    have h2 := sigma_tendsto_of_ratio hk tendsto_id h1
    have h3 : symb k (b * Real.pi) < lam := by
      rw [← h]
      exact symb_strictAntiOn hk hξ.le (mul_pos hb0 hπ).le ((div_lt_iff₀ hπ).1 hb1)
    filter_upwards [h2.eventually (gt_mem_nhds h3), h1.eventually (gt_mem_nhds hb2),
      eventually_gt_atTop 0] with L h4 h5 hL
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ hL.le) h5
    exact_mod_cast ncard_le_of_sigma hk hL hl h4

/-- The thresholds tend to infinity. -/
theorem Lstar_tendsto_atTop (hk : 0 < k) (hl : 0 < lam) (hl2 : lam < symb k 0) :
    Tendsto (Lstar k lam) atTop atTop := by
  refine (Lstar_strictMono hk hl hl2).monotone.tendsto_atTop_atTop fun B => ?_
  by_contra! h
  have hB : 0 < max B 1 := lt_max_of_lt_right one_pos
  refine Set.infinite_univ (α := ℕ) ((resolved_finite hk hB hl).subset fun n _ => ?_)
  rw [Set.mem_ofPred_eq, (Lstar_spec hk hl hl2 n).2.2 _ hB]
  exact (h n).le.trans (le_max_left _ _)

/-- **The spacing of the thresholds** ("Every Context", Theorem 5.9(c), formula (28)):
`L*_n(λ)/n → π/ξ_λ`, where `σ̂(ξ_λ) = λ` and `ξ_λ > 0`. -/
theorem Lstar_div_tendsto (hk : 0 < k) (hl : 0 < lam) {ξ : ℝ} (hξ : 0 < ξ) (h : symb k ξ = lam) :
    Tendsto (fun n : ℕ => Lstar k lam n / n) atTop (𝓝 (Real.pi / ξ)) := by
  have hl2 : lam < symb k 0 := by
    rw [← h]; exact symb_strictAntiOn hk Set.self_mem_Ici hξ.le hξ
  have h1 := Lstar_tendsto_atTop hk hl hl2
  have h2 := (resolved_ncard_div_tendsto hk hl hξ h).comp h1
  have hcard : ∀ n, {m | 1 / 2 ≤ fid (sigma k 0 0 (Lstar k lam n) m) lam}.ncard = n + 1 := by
    intro n
    obtain ⟨h0, h3, -⟩ := Lstar_spec hk hl hl2 n
    refine le_antisymm (ncard_le_of_sigma hk h0 hl ?_) (ncard_ge_of_sigma hk h0 hl fun m hm => ?_)
    · have := sigma_strictAnti hk h0 0 (Nat.lt_succ_self n)
      rwa [h3] at this
    · have := (sigma_strictAnti hk h0 0).antitone (Nat.lt_succ_iff.1 hm)
      rwa [h3] at this
  have h4 : Tendsto (fun n : ℕ => (n : ℝ) / Lstar k lam n) atTop (𝓝 (ξ / Real.pi)) := by
    have h5 : Tendsto (fun n : ℕ => (1 : ℝ) / Lstar k lam n) atTop (𝓝 0) := h1.const_div_atTop 1
    have h6 := h2.sub h5
    rw [sub_zero] at h6
    refine h6.congr fun n => ?_
    simp only [Function.comp_apply, hcard]
    push_cast; ring
  have h5 := h4.inv₀ (div_pos hξ Real.pi_pos).ne'
  simpa only [inv_div] using h5

end EichlerKernel
