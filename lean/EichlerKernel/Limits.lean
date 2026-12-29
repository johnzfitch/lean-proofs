/-
The eigenvalues of `T_PT` and `T_α` as the length `L` of the history varies.

For `T_PT`: `σ_n < σ̂(0)`, `σ_n ≤ 2^{-k} L`, and `σ_n ≥ σ̂(0) - 16 (n+1) / (k² L)`, so `σ_n → 0` as
`L → 0` and `σ_n → σ̂(0) = Γ(k/2)²/Γ(k)` as `L → ∞`. The upper bounds are the Schur test with the
constant function. The lower bound uses the indicator functions of `n + 1` adjacent blocks as test
functions; the papers argue with stretched smooth functions, which gives the limit but no rate.
For `T_α` with `α > 0` on `[-L, 0]` every `σ_n` tends to `∞`.
-/
import EichlerKernel.Compare
import EichlerKernel.Symbol

namespace EichlerKernel

open MeasureTheory Filter Topology Function Finset
open scoped InnerProductSpace

variable {k a b : ℝ}

/-! ### Upper bounds -/

lemma aKer_zero_eq (k : ℝ) : aKer k 0 = ptKer k := by funext t s; exact aKer_zero k t s

/-- The Schur test with the constant function: `σ_n` is at most the largest row integral. -/
theorem sigma_le_of_row (hk : 0 < k) (hab : a < b) (n : ℕ) {C : ℝ}
    (hC : ∀ t ∈ Set.Icc a b, ∫ s in Set.Ioc a b, ptKer k t s ≤ C) : sigma k 0 a b n ≤ C := by
  have hμ := intervalMeasure_volume hab
  set f := psiFun k 0 a b n with hf
  have hfc : Continuous f := continuous_psiFun hab n
  have hfm := hμ.memLp hfc
  have h1 : ∫ s, f s ^ 2 ∂(lebI a b) = 1 := by
    have := psiFun_orthonormal (α := 0) hk hab n n
    simpa [sq] using this
  have h2 : ∫ t, (∫ s, ptKer k t s * f s ∂(lebI a b)) * f t ∂(lebI a b) = sigma k 0 a b n := by
    have h3 := psiFun_eq (α := 0) hk hab n
    simp only [aKer_zero] at h3
    simp_rw [hf, h3]
    have : ∀ t, sigma k 0 a b n * psiFun k 0 a b n t * psiFun k 0 a b n t =
        sigma k 0 a b n * f t ^ 2 := fun t => by rw [hf]; ring
    simp_rw [this]
    rw [integral_const_mul, h1, mul_one]
  have hsq : SqKer (lebI a b) (ptKer k) := hμ.sqKer (continuous_ptKer k)
  have hrow : Continuous fun t => ∫ s, ptKer k t s ∂(lebI a b) := by
    have := hμ.continuous_integral (continuous_ptKer k) (integrable_const (1 : ℝ))
    simpa using this
  have hi : Integrable (fun t => (∫ s, ptKer k t s ∂(lebI a b)) * f t ^ 2) (lebI a b) :=
    hμ.integrable (hrow.mul (hfc.pow 2))
  have h4 := schur_le (h := fun _ => 1) (w := fun t => ∫ s, ptKer k t s ∂(lebI a b)) hsq
    (ptKer_symm k) (hμ.memLp continuous_const) (Eventually.of_forall fun _ => one_ne_zero)
    (Eventually.of_forall fun p => by
      simp only [mul_one]; exact (ptKer_pos k _ _).le)
    (Eventually.of_forall fun t => by simp) hfm hi
  rw [h2] at h4
  refine h4.trans ?_
  calc ∫ t, (∫ s, ptKer k t s ∂(lebI a b)) * f t ^ 2 ∂(lebI a b)
      ≤ ∫ t, C * f t ^ 2 ∂(lebI a b) := by
        refine integral_mono_ae hi (hfm.integrable_sq.const_mul C) ?_
        filter_upwards [hμ.ae_mem] with t ht
        exact mul_le_mul_of_nonneg_right (hC t ht) (sq_nonneg _)
    _ = C := by rw [integral_const_mul, h1, mul_one]

lemma integrable_ptKer (hk : 0 < k) (t : ℝ) : Integrable (ptKer k t) := by
  have := (integrable_ptFun hk).comp_sub_left t
  exact this

lemma integral_ptKer (hk : 0 < k) (t : ℝ) : ∫ s, ptKer k t s = symb k 0 := by
  rw [← integral_ptFun hk, ← integral_sub_left_eq_self (ptFun k) volume t]
  rfl

/-- The row integral over a bounded interval is smaller than the integral over the line. -/
lemma row_lt (hk : 0 < k) (t : ℝ) : ∫ s in Set.Ioc a b, ptKer k t s < symb k 0 := by
  rw [← integral_ptKer hk t, ← integral_add_compl (measurableSet_Ioc (a := a) (b := b))
    (integrable_ptKer hk t)]
  refine lt_add_of_pos_right _ ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun s => (ptKer_pos k t s).le) (integrable_ptKer hk t).integrableOn]
  have : support (ptKer k t) = Set.univ := by
    ext s; simp [(ptKer_pos k t s).ne']
  rw [this, Set.univ_inter]
  refine (lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioi b) fun s hs hs' => ?_))
  · simp
  · exact absurd hs'.2 (not_le.2 hs)

/-- **`σ_n < σ̂(0)`** for every bounded history. -/
theorem sigma_lt_symb (hk : 0 < k) (hab : a < b) (n : ℕ) : sigma k 0 a b n < symb k 0 := by
  have hμ := intervalMeasure_volume hab
  have hrow : Continuous fun t => ∫ s, ptKer k t s ∂(lebI a b) := by
    have := hμ.continuous_integral (continuous_ptKer k) (integrable_const (1 : ℝ))
    simpa using this
  obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hab.le)
    hrow.continuousOn
  exact (sigma_le_of_row hk hab n fun t ht => hmax ht).trans_lt (row_lt hk t0)

/-- **`σ_n ≤ 2^{-k} L`**, so all eigenvalues tend to `0` with the length of the history. -/
theorem sigma_le_length (hk : 0 < k) (hab : a < b) (n : ℕ) :
    sigma k 0 a b n ≤ 2 ^ (-k) * (b - a) := by
  refine sigma_le_of_row hk hab n fun t _ => ?_
  calc ∫ s in Set.Ioc a b, ptKer k t s ≤ ∫ _s in Set.Ioc a b, (2 : ℝ) ^ (-k) :=
        integral_mono_ae (integrable_ptKer hk t).integrableOn (integrable_const _)
          (Eventually.of_forall fun s => ptKer_le hk.le t s)
    _ = 2 ^ (-k) * (b - a) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith), mul_comm]

/-- **`σ_n → 0` as `L → 0`.** -/
theorem sigma_tendsto_zero_length (hk : 0 < k) (n : ℕ) :
    Tendsto (fun L => sigma k 0 0 L n) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun L : ℝ => (2 : ℝ) ^ (-k) * L) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun L : ℝ => (2 : ℝ) ^ (-k) * L) (𝓝 0) (𝓝 ((2 : ℝ) ^ (-k) * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [self_mem_nhdsWithin] with L hL using (sigma_pos hk hL 0 n).le
  · filter_upwards [self_mem_nhdsWithin] with L hL
    simpa using sigma_le_length hk hL n

/-! ### The lower bound -/

/-- The part of the row integral to the left and to the right of a block. -/
lemma row_ge (hk : 0 < k) {c d t : ℝ} (ht : t ∈ Set.Icc c d) :
    symb k 0 - (2 / k) * (Real.exp (-(k / 2) * (t - c)) + Real.exp (-(k / 2) * (d - t))) ≤
      ∫ s in Set.Ioc c d, ptKer k t s := by
  have hi := integrable_ptKer hk t
  have hcd : c ≤ d := ht.1.trans ht.2
  have h1 : symb k 0 = (∫ s in Set.Iic c, ptKer k t s) + (∫ s in Set.Ioc c d, ptKer k t s) +
      ∫ s in Set.Ioi d, ptKer k t s := by
    rw [← integral_ptKer hk t, ← setIntegral_union (by
      rw [Set.disjoint_left]; intro s h1 h2; exact absurd h2.1 (not_lt.2 h1)) measurableSet_Ioc
      hi.integrableOn hi.integrableOn, Set.Iic_union_Ioc_eq_Iic hcd, ← Set.compl_Iic,
      integral_add_compl measurableSet_Iic hi]
  have h2 : ∫ s in Set.Iic c, ptKer k t s ≤ 2 / k * Real.exp (-(k / 2) * (t - c)) := by
    have h3 := integral_exp_mul_Iic (a := k / 2) (by positivity) c
    have h4 : IntegrableOn (fun s : ℝ => Real.exp (-(k / 2) * t) * Real.exp (k / 2 * s))
        (Set.Iic c) := (integrableOn_exp_mul_Iic (by positivity) c).const_mul _
    calc ∫ s in Set.Iic c, ptKer k t s
        ≤ ∫ s in Set.Iic c, Real.exp (-(k / 2) * t) * Real.exp (k / 2 * s) := by
          refine setIntegral_mono_on hi.integrableOn h4 measurableSet_Iic fun s hs => ?_
          refine (ptFun_le_exp hk.le (t - s)).trans (le_of_eq ?_)
          rw [abs_of_nonneg (by linarith [ht.1, Set.mem_Iic.1 hs]), ← Real.exp_add]
          congr 1; ring
      _ = 2 / k * Real.exp (-(k / 2) * (t - c)) := by
          rw [integral_const_mul, h3, mul_div_assoc', ← Real.exp_add,
            show -(k / 2) * t + k / 2 * c = -(k / 2) * (t - c) by ring]
          field_simp
  have h5 : ∫ s in Set.Ioi d, ptKer k t s ≤ 2 / k * Real.exp (-(k / 2) * (d - t)) := by
    have h3 := integral_exp_mul_Ioi (a := -(k / 2)) (by linarith) d
    have h4 : IntegrableOn (fun s : ℝ => Real.exp (k / 2 * t) * Real.exp (-(k / 2) * s))
        (Set.Ioi d) := (integrableOn_exp_mul_Ioi (by linarith) d).const_mul _
    calc ∫ s in Set.Ioi d, ptKer k t s
        ≤ ∫ s in Set.Ioi d, Real.exp (k / 2 * t) * Real.exp (-(k / 2) * s) := by
          refine setIntegral_mono_on hi.integrableOn h4 measurableSet_Ioi fun s hs => ?_
          refine (ptFun_le_exp hk.le (t - s)).trans (le_of_eq ?_)
          rw [abs_of_nonpos (by linarith [ht.2, Set.mem_Ioi.1 hs]), ← Real.exp_add]
          congr 1; ring
      _ = 2 / k * Real.exp (-(k / 2) * (d - t)) := by
          rw [integral_const_mul, h3, neg_div_neg_eq, mul_div_assoc', ← Real.exp_add,
            show k / 2 * t + -(k / 2) * d = -(k / 2) * (d - t) by ring]
          field_simp
  linarith

/-- The mass of the kernel on a square is at least `ℓ σ̂(0) - 8/k²`. -/
lemma block_ge (hk : 0 < k) {c d : ℝ} (hcd : c < d) :
    (d - c) * symb k 0 - 8 / k ^ 2 ≤ ∫ t in Set.Ioc c d, ∫ s in Set.Ioc c d, ptKer k t s := by
  have hμ := intervalMeasure_volume hcd
  have hrow : Continuous fun t => ∫ s, ptKer k t s ∂(lebI c d) := by
    have := hμ.continuous_integral (continuous_ptKer k) (integrable_const (1 : ℝ))
    simpa using this
  have e1 : ∫ t in Set.Ioc c d, Real.exp (-(k / 2) * (t - c)) ≤ 2 / k := by
    have h3 := integral_exp_mul_Ioi (a := -(k / 2)) (by linarith) c
    have h4 := integrableOn_exp_mul_Ioi (a := -(k / 2)) (by linarith) c
    calc ∫ t in Set.Ioc c d, Real.exp (-(k / 2) * (t - c))
        = ∫ t in Set.Ioc c d, Real.exp (k / 2 * c) * Real.exp (-(k / 2) * t) := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          simp only; rw [← Real.exp_add]; congr 1; ring
      _ ≤ ∫ t in Set.Ioi c, Real.exp (k / 2 * c) * Real.exp (-(k / 2) * t) :=
          setIntegral_mono_set (h4.const_mul _) (Eventually.of_forall fun t =>
            (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le) Set.Ioc_subset_Ioi_self.eventuallyLE
      _ = 2 / k := by
          rw [integral_const_mul, h3, neg_div_neg_eq, mul_div_assoc', ← Real.exp_add,
            show k / 2 * c + -(k / 2) * c = 0 by ring, Real.exp_zero]
          field_simp
  have e2 : ∫ t in Set.Ioc c d, Real.exp (-(k / 2) * (d - t)) ≤ 2 / k := by
    have h3 := integral_exp_mul_Iic (a := k / 2) (by positivity) d
    have h4 := integrableOn_exp_mul_Iic (a := k / 2) (by positivity) d
    calc ∫ t in Set.Ioc c d, Real.exp (-(k / 2) * (d - t))
        = ∫ t in Set.Ioc c d, Real.exp (-(k / 2) * d) * Real.exp (k / 2 * t) := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          simp only; rw [← Real.exp_add]; congr 1; ring
      _ ≤ ∫ t in Set.Iic d, Real.exp (-(k / 2) * d) * Real.exp (k / 2 * t) :=
          setIntegral_mono_set (h4.const_mul _) (Eventually.of_forall fun t =>
            (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le) Set.Ioc_subset_Iic_self.eventuallyLE
      _ = 2 / k := by
          rw [integral_const_mul, h3, mul_div_assoc', ← Real.exp_add,
            show -(k / 2) * d + k / 2 * d = 0 by ring, Real.exp_zero]
          field_simp
  have i1 : Integrable (fun t => Real.exp (-(k / 2) * (t - c))) (lebI c d) :=
    hμ.integrable (by fun_prop)
  have i2 : Integrable (fun t => Real.exp (-(k / 2) * (d - t))) (lebI c d) :=
    hμ.integrable (by fun_prop)
  have i3 : Integrable (fun t => Real.exp (-(k / 2) * (t - c)) +
    Real.exp (-(k / 2) * (d - t))) (lebI c d) := i1.add i2
  calc (d - c) * symb k 0 - 8 / k ^ 2
      ≤ (d - c) * symb k 0 - 2 / k * ((∫ t in Set.Ioc c d, Real.exp (-(k / 2) * (t - c))) +
          ∫ t in Set.Ioc c d, Real.exp (-(k / 2) * (d - t))) := by
        have h := mul_le_mul_of_nonneg_left (add_le_add e1 e2) (by positivity : 0 ≤ 2 / k)
        have : 2 / k * (2 / k + 2 / k) = 8 / k ^ 2 := by field_simp; ring
        linarith
    _ = ∫ t in Set.Ioc c d, (symb k 0 - (2 / k) * (Real.exp (-(k / 2) * (t - c)) +
          Real.exp (-(k / 2) * (d - t)))) := by
        rw [integral_sub (integrable_const _) (i3.const_mul _), integral_const_mul,
          integral_add i1 i2, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith)]
    _ ≤ _ := by
        refine integral_mono_ae ((integrable_const _).sub (i3.const_mul _))
          (hμ.integrable hrow) ?_
        filter_upwards [hμ.ae_mem] with t ht using row_ge hk ht

/-- A symmetric matrix with nonnegative entries: the diagonal minus the rest of the row bounds the
quadratic form from below. -/
lemma form_ge {n : ℕ} {m : Fin n → Fin n → ℝ} (hs : ∀ i j, m i j = m j i) (h0 : ∀ i j, 0 ≤ m i j)
    (x : Fin n → ℝ) :
    ∑ i, x i ^ 2 * (2 * m i i - ∑ j, m i j) ≤ ∑ i, ∑ j, x i * x j * m i j := by
  have h1 : ∀ i j, 0 ≤ x i * x j * m i j + (x i ^ 2 + x j ^ 2) / 2 * m i j -
      if i = j then 2 * x i ^ 2 * m i i else 0 := by
    intro i j
    split_ifs with h
    · subst h; apply le_of_eq; ring
    · have := mul_nonneg (sq_nonneg (x i + x j)) (h0 i j)
      nlinarith
  have h2 : 0 ≤ ∑ i, ∑ j, (x i * x j * m i j + (x i ^ 2 + x j ^ 2) / 2 * m i j -
      if i = j then 2 * x i ^ 2 * m i i else 0) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => h1 i j
  simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ, ite_true] at h2
  have h3 : ∑ i, ∑ j, (x i ^ 2 + x j ^ 2) / 2 * m i j = ∑ i, ∑ j, x i ^ 2 * m i j := by
    have h4 : ∀ i j, (x i ^ 2 + x j ^ 2) / 2 * m i j = x i ^ 2 / 2 * m i j + x j ^ 2 / 2 * m i j :=
      fun i j => by ring
    simp_rw [h4, sum_add_distrib]
    rw [sum_comm (f := fun i j => x j ^ 2 / 2 * m i j)]
    simp_rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hs j i]; ring
  rw [h3] at h2
  have h5 : ∑ i, x i ^ 2 * (2 * m i i - ∑ j, m i j) =
      ∑ i, 2 * x i ^ 2 * m i i - ∑ i, ∑ j, x i ^ 2 * m i j := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sub, mul_sum]; ring
  rw [h5]; linarith

/-- **The lower bound** `σ_n ≥ σ̂(0) - 16 (n+1) / (k² L)`. -/
theorem sigma_ge (hk : 0 < k) (hab : a < b) (n : ℕ) :
    symb k 0 - 16 * (n + 1) / (k ^ 2 * (b - a)) ≤ sigma k 0 a b n := by
  have hμ := intervalMeasure_volume hab
  have hn : (0 : ℝ) < n + 1 := by positivity
  set ℓ : ℝ := (b - a) / (n + 1) with hℓ
  have hℓ0 : 0 < ℓ := div_pos (sub_pos.2 hab) hn
  set c : ℕ → ℝ := fun i => a + i * ℓ with hc
  have hcs : ∀ i, c (i + 1) = c i + ℓ := fun i => by simp only [hc]; push_cast; ring
  have hclt : ∀ i, c i < c (i + 1) := fun i => by rw [hcs]; linarith
  have hcm : Monotone c := monotone_nat_of_le_succ fun i => (hclt i).le
  have hc0 : c 0 = a := by simp [hc]
  have hcn : c (n + 1) = b := by simp only [hc, hℓ]; push_cast; field_simp; ring
  set I : ℕ → Set ℝ := fun i => Set.Ioc (c i) (c (i + 1)) with hI
  have hIm : ∀ i, MeasurableSet (I i) := fun i => measurableSet_Ioc
  have hIsub : ∀ i : Fin (n + 1), I i ⊆ Set.Ioc a b := fun i =>
    Set.Ioc_subset_Ioc (hc0 ▸ hcm (Nat.zero_le _)) (hcn ▸ hcm i.2)
  have hdis : Pairwise (Disjoint on I) := by
    refine (pairwise_disjoint_on I).2 fun i j hij => ?_
    rw [Set.disjoint_left]
    intro s h1 h2
    exact absurd h2.1 (not_lt.2 (h1.2.trans (hcm hij)))
  have hunion : ⋃ i ∈ range (n + 1), I i = Set.Ioc a b := by
    ext s
    simp only [Set.mem_iUnion, mem_range, exists_prop]
    constructor
    · rintro ⟨i, hi, h1⟩
      exact hIsub ⟨i, hi⟩ h1
    · intro h1
      have hex : ∃ i, s ≤ c (i + 1) := ⟨n, by rw [hcn]; exact h1.2⟩
      classical
      refine ⟨Nat.find hex, Nat.lt_succ_of_le (Nat.find_min' hex (by rw [hcn]; exact h1.2)), ?_,
        Nat.find_spec hex⟩
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h2 | h2
      · rw [h2, hc0]; exact h1.1
      · have h3 := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        rw [Nat.sub_add_cancel h2] at h3
        exact not_le.1 h3
  have hwm : ∀ i, MemLp ((I i).indicator fun _ => (1 : ℝ)) 2 (lebI a b) := fun i =>
    (memLp_const (1 : ℝ)).indicator (hIm i).nullMeasurableSet
  have hsq : SqKer (lebI a b) (ptKer k) := hμ.sqKer (continuous_ptKer k)
  set m : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j => ∫ t in I i, ∫ s in I j, ptKer k t s with hm
  have hres : ∀ (i : Fin (n + 1)) (g : ℝ → ℝ),
      ∫ s, (I i).indicator g s ∂(lebI a b) = ∫ s in I i, g s := by
    intro i g
    rw [integral_indicator (hIm i), lebI, Measure.restrict_restrict (hIm i),
      Set.inter_eq_self_of_subset_left (hIsub i)]
  have hTw : ∀ i j : Fin (n + 1),
      ⟪intOp (lebI a b) (ptKer k) ((hwm j).toLp _), (hwm i).toLp _⟫_ℝ = m i j := by
    intro i j
    rw [inner_intOp_toLp hsq]
    have h1 : ∀ t, ∫ s, ptKer k t s * (I j).indicator (fun _ => (1 : ℝ)) s ∂(lebI a b) =
        ∫ s in I j, ptKer k t s := by
      intro t
      simp_rw [mul_indicator, mul_one]
      exact hres j _
    simp_rw [h1]
    refine Eq.trans ?_ (hres i fun t => ∫ s in I j, ptKer k t s)
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ I i <;> simp [ht]
  have hww : ∀ i j : Fin (n + 1), ⟪(hwm i).toLp _, (hwm j).toLp _⟫_ℝ = if i = j then ℓ else 0 := by
    intro i j
    rw [inner_toLp]
    simp_rw [mul_indicator, mul_one, Set.indicator_indicator]
    split_ifs with h
    · subst h
      rw [Set.inter_self, hres i, setIntegral_const, smul_eq_mul, mul_one, Measure.real, hI,
        Real.volume_Ioc, hcs, add_sub_cancel_left, ENNReal.toReal_ofReal hℓ0.le]
    · have : I j ∩ I i = ∅ := (hdis fun e => h (Fin.ext e.symm)).inter_eq
      rw [this]; simp
  have hms : ∀ i j, m i j = m j i := by
    intro i j
    rw [← hTw, ← hTw, real_inner_comm]
    exact ((intOp_isSymmetric hsq (ptKer_symm k)) _ _).symm
  have hm0 : ∀ i j, 0 ≤ m i j := fun i j =>
    integral_nonneg fun t => integral_nonneg fun s => (ptKer_pos k t s).le
  have hdiag : ∀ i, ℓ * symb k 0 - 8 / k ^ 2 ≤ m i i := by
    intro i
    have := block_ge hk (hclt i)
    rwa [hcs, add_sub_cancel_left, ← hcs] at this
  have hrow : ∀ i, ∑ j, m i j ≤ ℓ * symb k 0 := by
    intro i
    have hfin : ∀ j, IntegrableOn (fun t => ∫ s in I j, ptKer k t s) (I i) := by
      intro j
      have h1 := (intervalMeasure_volume (hclt j)).continuous_integral (continuous_ptKer k)
        (integrable_const (1 : ℝ))
      simp only [mul_one] at h1
      exact (intervalMeasure_volume (hclt i)).integrable h1
    rw [hm, ← integral_finsetSum _ fun (j : Fin (n + 1)) _ => hfin j]
    calc ∫ t in I i, ∑ j : Fin (n + 1), ∫ s in I j, ptKer k t s ≤ ∫ _t in I i, symb k 0 := by
          refine integral_mono (integrable_finsetSum _ fun (j : Fin (n + 1)) _ => hfin j)
            (integrable_const _) fun t => ?_
          simp only
          rw [Fin.sum_univ_eq_sum_range (fun j => ∫ s in I j, ptKer k t s) (n + 1),
            ← integral_biUnion_finset _ (fun j _ => hIm j) (fun i _ j _ hij => hdis hij)
            fun j _ => (integrable_ptKer hk t).integrableOn, hunion]
          exact (row_lt hk t).le
      _ = ℓ * symb k 0 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, hcs,
            add_sub_cancel_left, ENNReal.toReal_ofReal hℓ0.le]
  have he := eigenSeq_sigma hk hab 0
  rw [Top, aKer_zero_eq] at he
  refine he.le_of_family (fun i : Fin (n + 1) => (hwm i).toLp _) fun x hx => ?_
  have hnorm : ‖∑ i : Fin (n + 1), x i • (hwm i).toLp _‖ ^ 2 = ℓ * ∑ i, x i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, _root_.sum_inner, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [_root_.inner_sum]
    simp_rw [real_inner_smul_left, real_inner_smul_right, hww]
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    ring
  have hform : ⟪intOp (lebI a b) (ptKer k) (∑ i : Fin (n + 1), x i • (hwm i).toLp _),
      ∑ i : Fin (n + 1), x i • (hwm i).toLp _⟫_ℝ = ∑ i, ∑ j, x i * x j * m i j := by
    rw [_root_.inner_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_sum, _root_.sum_inner]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, hTw]
    ring
  have hpos : 0 < ∑ i, x i ^ 2 := by
    refine lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) fun h1 => hx ?_
    rw [eq_comm, sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h1
    funext i
    exact pow_eq_zero_iff two_ne_zero |>.1 (h1 i (mem_univ i))
  refine ⟨fun h => ?_, ?_⟩
  · rw [h, norm_zero, zero_pow two_ne_zero] at hnorm
    exact (mul_pos hℓ0 hpos).ne hnorm
  · rw [hnorm, hform]
    refine le_trans ?_ (form_ge hms hm0 x)
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h1 : (symb k 0 - 16 * (n + 1) / (k ^ 2 * (b - a))) * (ℓ * x i ^ 2) =
        x i ^ 2 * (ℓ * symb k 0 - 16 / k ^ 2) := by
      have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
      rw [hℓ]; field_simp
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h2 := hdiag i
    have h3 := hrow i
    have h4 : 16 / k ^ 2 = 2 * (8 / k ^ 2) := by ring
    rw [h4]; linarith

/-- **`σ_n → σ̂(0) = Γ(k/2)²/Γ(k)` as `L → ∞`**, for every `n`. -/
theorem sigma_tendsto_symb (hk : 0 < k) (n : ℕ) :
    Tendsto (fun L => sigma k 0 0 L n) atTop (𝓝 (symb k 0)) := by
  have h1 : Tendsto (fun L : ℝ => symb k 0 - 16 * (n + 1) / (k ^ 2 * L)) atTop
      (𝓝 (symb k 0 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_id.const_mul_atTop (by positivity)))
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL
    simpa using sigma_ge hk hL n
  · filter_upwards [eventually_gt_atTop 0] with L hL using (sigma_lt_symb hk hL n).le

/-- **`σ_n(T_α) → ∞` as `L → ∞`** for `α > 0` on `[-L, 0]` ("The Measure Deformation Bridge",
Theorem 4.2(iv)). -/
theorem sigma_tendsto_atTop (hk : 0 < k) {α : ℝ} (hα : 0 < α) (n : ℕ) :
    Tendsto (fun L => sigma k α (-L) 0 n) atTop atTop := by
  have hs := sigma_pos hk (show (-1 : ℝ) < 0 by norm_num) (-α) n
  have h1 : Tendsto (fun L : ℝ => Real.exp (α * L) * sigma k (-α) (-1) 0 n) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hα)).atTop_mul_const hs
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [eventually_ge_atTop 1] with L hL
  rw [sigma_reflect' hk (by linarith) α n]
  exact mul_le_mul_of_nonneg_left
    (sigma_le_of_subset hk (by norm_num) (by linarith) le_rfl (-α) n) (Real.exp_pos _).le

end EichlerKernel
