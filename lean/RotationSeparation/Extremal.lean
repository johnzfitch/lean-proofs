/-
"How many points can a rotation separate?", Definition 6.1 (first half), Lemma 7.1 and Lemma 7.2:
the least mean square `κ_m(μ)` of a monic polynomial of degree `m` on `[-1, 1]`.

The minimum is attained by a product of real linear factors with roots in `[-1, 1]`
(`exists_opt`): moving a root of a monic polynomial to the nearest point of `[-1, 1]` makes the
polynomial smaller everywhere on `[-1, 1]`.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Support

namespace RotationSeparation

open MeasureTheory Polynomial Finset

/-- The measure is carried by `[-1, 1]`. -/
def OnUnit (μ : Measure ℝ) : Prop := μ (Set.Icc (-1) 1)ᶜ = 0

/-- `κ_m(μ)`, the least value of `∫ q² dμ` over the real monic polynomials `q` of degree `m`.
The value is attained: see `exists_isMin_kappa`. -/
noncomputable def kappa (m : ℕ) (μ : Measure ℝ) : ℝ :=
  sInf {r | ∃ q : ℝ[X], q.Monic ∧ q.natDegree = m ∧ r = ∫ x, q.eval x ^ 2 ∂μ}

variable {μ : Measure ℝ} {m : ℕ}

lemma OnUnit.ae (h : OnUnit μ) : ∀ᵐ x ∂μ, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [ae_iff]; exact h

lemma OnUnit.integrable [IsFiniteMeasure μ] (h : OnUnit μ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (h.ae.mono fun x hx => hC x hx)

lemma OnUnit.integral_mono [IsFiniteMeasure μ] (h : OnUnit μ) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hfg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x ≤ g x) :
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ :=
  integral_mono_ae (h.integrable hf) (h.integrable hg) (h.ae.mono fun x hx => hfg x hx)

lemma kappa_bddBelow (m : ℕ) (μ : Measure ℝ) :
    BddBelow {r | ∃ q : ℝ[X], q.Monic ∧ q.natDegree = m ∧ r = ∫ x, q.eval x ^ 2 ∂μ} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨q, -, -, rfl⟩
  exact integral_nonneg fun x => sq_nonneg _

lemma kappa_set_nonempty (m : ℕ) (μ : Measure ℝ) :
    {r | ∃ q : ℝ[X], q.Monic ∧ q.natDegree = m ∧ r = ∫ x, q.eval x ^ 2 ∂μ}.Nonempty :=
  ⟨_, X ^ m, monic_X_pow m, natDegree_X_pow m, rfl⟩

lemma kappa_le {q : ℝ[X]} (hq : q.Monic) (hm : q.natDegree = m) :
    kappa m μ ≤ ∫ x, q.eval x ^ 2 ∂μ := csInf_le (kappa_bddBelow m μ) ⟨q, hq, hm, rfl⟩

lemma le_kappa {a : ℝ} (h : ∀ q : ℝ[X], q.Monic → q.natDegree = m → a ≤ ∫ x, q.eval x ^ 2 ∂μ) :
    a ≤ kappa m μ := by
  refine le_csInf (kappa_set_nonempty m μ) ?_
  rintro _ ⟨q, hq, hm, rfl⟩
  exact h q hq hm

lemma kappa_nonneg (m : ℕ) (μ : Measure ℝ) : 0 ≤ kappa m μ :=
  le_kappa fun _ _ _ => integral_nonneg fun _ => sq_nonneg _

/-! ### Roots in `[-1, 1]` -/

/-- A complex polynomial is its leading coefficient times a product of linear factors. -/
lemma exists_fin_prod (P : ℂ[X]) {n : ℕ} (hn : P.natDegree = n) :
    ∃ z : Fin n → ℂ, P = C P.leadingCoeff * ∏ i, (X - C (z i)) := by
  have h := (IsAlgClosed.splits P).eq_prod_roots
  have hc := (IsAlgClosed.splits P).natDegree_eq_card_roots
  obtain ⟨l, hl⟩ := Quot.exists_rep P.roots
  have hl' : (l : Multiset ℂ) = P.roots := hl
  have hlen : l.length = n := by rw [← hn, hc, ← hl', Multiset.coe_card]
  subst hlen
  refine ⟨l.get, ?_⟩
  conv_lhs => rw [h, ← hl']
  rw [Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
  congr 2
  exact List.ext_getElem (by simp) fun i h1 h2 => by simp

/-- The nearest point of `[-1, 1]`. -/
noncomputable def clamp (a : ℝ) : ℝ := max (-1) (min 1 a)

lemma clamp_mem (a : ℝ) : clamp a ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clamp_of_mem {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) : clamp a = a := by
  rw [clamp, min_eq_right ha.2, max_eq_right ha.1]

lemma abs_sub_clamp_le {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (a : ℝ) :
    |x - clamp a| ≤ |x - a| := by
  obtain ⟨h1, h2⟩ := hx
  unfold clamp
  rcases le_total a 1 with h | h
  · rw [min_eq_right h]
    rcases le_total (-1) a with h' | h'
    · rw [max_eq_right h']
    · rw [max_eq_left h', abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [min_eq_left h, max_eq_right (by norm_num), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; linarith

lemma abs_sub_re_le (x : ℝ) (z : ℂ) : |x - z.re| ≤ ‖(x : ℂ) - z‖ := by
  have := Complex.abs_re_le_norm ((x : ℂ) - z)
  simpa using this

/-- Moving the roots of a monic polynomial to the nearest points of `[-1, 1]` makes it smaller
on `[-1, 1]`. -/
lemma exists_clamped {q : ℝ[X]} (hq : q.Monic) (hm : q.natDegree = m) :
    ∃ y : Fin m → ℝ, (∀ i, y i ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |∏ i, (x - y i)| ≤ |q.eval x| := by
  obtain ⟨z, hz⟩ := exists_fin_prod (q.map (algebraMap ℝ ℂ)) (n := m) (by rw [natDegree_map, hm])
  refine ⟨fun i => clamp (z i).re, fun _ => clamp_mem _, fun x hx => ?_⟩
  have h1 : ‖(q.map (algebraMap ℝ ℂ)).eval (x : ℂ)‖ = |q.eval x| := by
    rw [show (x : ℂ) = algebraMap ℝ ℂ x from rfl, eval_map_algebraMap, aeval_algebraMap_apply,
      norm_algebraMap', Real.norm_eq_abs]; rfl
  rw [← h1, hz, (hq.map _).leadingCoeff, C_1, one_mul, eval_prod, norm_prod, abs_prod]
  refine prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [eval_sub, eval_X, eval_C]
  exact (abs_sub_clamp_le hx _).trans (abs_sub_re_le x (z i))

/-- The monic polynomial with the real roots `y i`. -/
noncomputable def rootPoly (y : Fin m → ℝ) : ℝ[X] := ∏ i, (X - C (y i))

lemma rootPoly_monic (y : Fin m → ℝ) : (rootPoly y).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

lemma rootPoly_natDegree (y : Fin m → ℝ) : (rootPoly y).natDegree = m := by
  rw [rootPoly, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp

lemma rootPoly_eval (y : Fin m → ℝ) (x : ℝ) : (rootPoly y).eval x = ∏ i, (x - y i) := by
  simp [rootPoly, eval_prod]

/-- The minimum in `κ_m(μ)` is attained, by a polynomial with all its roots in `[-1, 1]`. -/
theorem exists_opt [IsFiniteMeasure μ] (h : OnUnit μ) (m : ℕ) :
    ∃ y : Fin m → ℝ, (∀ i, y i ∈ Set.Icc (-1 : ℝ) 1) ∧
      kappa m μ = ∫ x, (∏ i, (x - y i)) ^ 2 ∂μ := by
  set K : Set (Fin m → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1 with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hKn : K.Nonempty := ⟨fun _ => 0, fun _ _ => by simp⟩
  have hcont : ContinuousOn (fun y : Fin m → ℝ => ∫ x, (∏ i, (x - y i)) ^ 2 ∂μ) K := by
    refine continuousOn_of_dominated (bound := fun _ => ((2 : ℝ) ^ m) ^ 2)
      (fun y _ => ?_) (fun y hy => ?_) (integrable_const _)
      (Filter.Eventually.of_forall fun x => ?_)
    · exact (by fun_prop : Continuous fun x : ℝ => (∏ i, (x - y i)) ^ 2).aestronglyMeasurable
    · refine h.ae.mono fun x hx => ?_
      rw [Real.norm_eq_abs, abs_pow, abs_prod]
      refine pow_le_pow_left₀ (prod_nonneg fun i _ => abs_nonneg _) ?_ 2
      have h1 : ∀ i : Fin m, |x - y i| ≤ 2 := fun i => by
        have := hy i (Set.mem_univ i)
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2, this.1, this.2]
      calc ∏ i, |x - y i| ≤ ∏ _i : Fin m, (2 : ℝ) :=
            prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => h1 i
        _ = 2 ^ m := by simp
    · fun_prop
  obtain ⟨y, hy, hmin⟩ := hKc.exists_isMinOn hKn hcont
  refine ⟨y, fun i => hy i (Set.mem_univ i), le_antisymm ?_ (le_kappa fun q hq hm => ?_)⟩
  · have := kappa_le (μ := μ) (rootPoly_monic y) (rootPoly_natDegree y)
    simpa only [rootPoly_eval] using this
  · obtain ⟨w, hw, hle⟩ := exists_clamped hq hm
    refine (hmin (a := w) fun i _ => hw i).trans ?_
    refine h.integral_mono (by fun_prop) (by fun_prop) fun x hx => ?_
    exact sq_le_sq.2 (hle x hx)

/-- **Definition 6.1**: the infimum in `κ_m(μ)` is a minimum. -/
theorem exists_isMin_kappa [IsFiniteMeasure μ] (h : OnUnit μ) (m : ℕ) :
    ∃ q : ℝ[X], q.Monic ∧ q.natDegree = m ∧ kappa m μ = ∫ x, q.eval x ^ 2 ∂μ := by
  obtain ⟨y, -, hy⟩ := exists_opt h m
  exact ⟨rootPoly y, rootPoly_monic y, rootPoly_natDegree y, by simpa only [rootPoly_eval] using hy⟩

lemma kappa_le_prod (y : Fin m → ℝ) : kappa m μ ≤ ∫ x, (∏ i, (x - y i)) ^ 2 ∂μ := by
  have := kappa_le (μ := μ) (rootPoly_monic y) (rootPoly_natDegree y)
  simpa only [rootPoly_eval] using this

/-- `κ_m(μ)` decreases in `m`, because `|x| ≤ 1` on the support. -/
lemma kappa_anti [IsFiniteMeasure μ] (h : OnUnit μ) {n : ℕ} (hn : n ≤ m) :
    kappa m μ ≤ kappa n μ := by
  refine le_kappa fun q hq hqn => ?_
  have h1 := kappa_le (μ := μ) (m := m) ((monic_X_pow (m - n)).mul hq)
    (by rw [(monic_X_pow (m - n)).natDegree_mul hq, natDegree_X_pow, hqn]; omega)
  refine h1.trans (h.integral_mono (by fun_prop) (by fun_prop) fun x hx => ?_)
  rw [eval_mul, eval_pow, eval_X, mul_pow]
  have : (x ^ (m - n)) ^ 2 ≤ 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_one₀ (sq_nonneg x) (by nlinarith [hx.1, hx.2])
  nlinarith [sq_nonneg (q.eval x)]

/-- A measure carried by at most `m` points has `κ_m = 0`. -/
lemma kappa_eq_zero_of_finset (S : Finset ℝ) (hS : μ (S : Set ℝ)ᶜ = 0) (hm : #S ≤ m) :
    kappa m μ = 0 := by
  refine le_antisymm ?_ (kappa_nonneg m μ)
  have hmon : (∏ s ∈ S, (X - C s) : ℝ[X]).Monic :=
    monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hdeg : (∏ s ∈ S, (X - C s) : ℝ[X]).natDegree = #S := by
    rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp
  have h1 := kappa_le (μ := μ) (m := m) ((monic_X_pow (m - #S)).mul hmon)
    (by rw [(monic_X_pow (m - #S)).natDegree_mul hmon, natDegree_X_pow, hdeg]; omega)
  refine h1.trans (le_of_eq ?_)
  rw [integral_eq_zero_of_ae]
  have : ∀ᵐ x ∂μ, x ∈ (S : Set ℝ) := by rw [ae_iff]; exact hS
  refine this.mono fun x hx => ?_
  have : ∏ s ∈ S, (x - s) = 0 := prod_eq_zero hx (sub_self x)
  simp [eval_prod, this]

/-! ### The Chebyshev bound for `κ_m` -/

/-- The monic Chebyshev polynomial `2^{1-m} T_m`. -/
noncomputable def monicT (m : ℕ) : ℝ[X] := C ((2 ^ (m - 1) : ℝ)⁻¹) * Chebyshev.T ℝ m

lemma monicT_monic (m : ℕ) : (monicT m).Monic := by
  rw [Monic, monicT, leadingCoeff_mul, leadingCoeff_C, Chebyshev.leadingCoeff_T, Int.natAbs_natCast]
  exact inv_mul_cancel₀ (by positivity)

lemma monicT_natDegree (m : ℕ) : (monicT m).natDegree = m := by
  rw [monicT, natDegree_C_mul (by positivity), Chebyshev.natDegree_T, Int.natAbs_natCast]

lemma four_zpow (hm : 1 ≤ m) : (4 : ℝ) ^ (1 - (m : ℤ)) = ((2 ^ (m - 1) : ℝ)⁻¹) ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show (1 : ℤ) - ((1 + n : ℕ) : ℤ) = -(n : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    Nat.add_sub_cancel_left, inv_pow, ← pow_mul, mul_comm n 2, pow_mul]
  norm_num

lemma kappa_le_T [IsProbabilityMeasure μ] (hm : 1 ≤ m) :
    kappa m μ ≤ 4 ^ (1 - (m : ℤ)) * ∫ x, (Chebyshev.T ℝ m).eval x ^ 2 ∂μ := by
  refine (kappa_le (μ := μ) (monicT_monic m) (monicT_natDegree m)).trans (le_of_eq ?_)
  rw [four_zpow hm, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [monicT, eval_mul, eval_C]; ring

lemma T_sq_le_one (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (Chebyshev.T ℝ m).eval x ^ 2 ≤ 1 := by
  have := Chebyshev.abs_eval_T_real_le_one m (abs_le.2 hx)
  rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this

/-- **Lemma 7.1, the inequality**: `κ_m(μ) ≤ 4^{1-m}` for every probability measure on
`[-1, 1]`. -/
theorem kappa_le_four_zpow [IsProbabilityMeasure μ] (h : OnUnit μ) (hm : 1 ≤ m) :
    kappa m μ ≤ 4 ^ (1 - (m : ℤ)) := by
  refine (kappa_le_T hm).trans ?_
  have : ∫ x, (Chebyshev.T ℝ m).eval x ^ 2 ∂μ ≤ ∫ _x, (1 : ℝ) ∂μ :=
    h.integral_mono (by fun_prop) (by fun_prop) fun x hx => T_sq_le_one m hx
  rw [integral_const, probReal_univ, one_smul] at this
  exact mul_le_of_le_one_right (by positivity) this

/-- The extreme points `cos (j π / m)`, `0 ≤ j ≤ m`, of `T_m`. -/
noncomputable def chebPts (m : ℕ) : Finset ℝ :=
  (range (m + 1)).image fun j : ℕ => Real.cos (j * Real.pi / m)

lemma mem_chebPts {x : ℝ} : x ∈ chebPts m ↔ ∃ j ≤ m, x = Real.cos (j * Real.pi / m) := by
  simp only [chebPts, mem_image, mem_range, Nat.lt_succ_iff]
  exact exists_congr fun j => and_congr_right fun _ => eq_comm

lemma card_chebPts_le (m : ℕ) : #(chebPts m) ≤ m + 1 := card_image_le.trans (by simp)

/-- If `T_m²` has mean `1`, the measure is carried by the extreme points of `T_m`. -/
lemma ae_mem_chebPts [IsProbabilityMeasure μ] (h : OnUnit μ) (hm : 1 ≤ m)
    (hT : ∫ x, (Chebyshev.T ℝ m).eval x ^ 2 ∂μ = 1) : μ (chebPts m : Set ℝ)ᶜ = 0 := by
  have hi : Integrable (fun x => 1 - (Chebyshev.T ℝ m).eval x ^ 2) μ :=
    h.integrable (by fun_prop)
  have h0 : ∫ x, (1 - (Chebyshev.T ℝ m).eval x ^ 2) ∂μ = 0 := by
    rw [integral_sub (integrable_const _) (h.integrable (by fun_prop)), hT]; simp
  rw [integral_eq_zero_iff_of_nonneg_ae
    (h.ae.mono fun x hx => sub_nonneg.2 (T_sq_le_one m hx)) hi] at h0
  have : ∀ᵐ x ∂μ, x ∈ (chebPts m : Set ℝ) := by
    refine h0.mono fun x hx => ?_
    have h1 : (Chebyshev.T ℝ m).eval x ^ 2 = 1 := (sub_eq_zero.1 hx).symm
    have h2 : |(Chebyshev.T ℝ m).eval x| = 1 := by rwa [← sq_eq_sq₀ (abs_nonneg _) zero_le_one,
      sq_abs, one_pow]
    exact mem_chebPts.2 ((Chebyshev.abs_eval_T_real_eq_one_iff (by omega) x).1 h2)
  rw [ae_iff] at this; exact this

/-- **Lemma 7.1, the case of equality**: if `κ_m(μ) = 4^{1-m}`, the support of `μ` is exactly the
set of extreme points `cos (j π / m)` of `T_m`. -/
theorem support_of_kappa_eq [IsProbabilityMeasure μ] (h : OnUnit μ) (hm : 1 ≤ m)
    (he : kappa m μ = 4 ^ (1 - (m : ℤ))) :
    μ.support = {x | ∃ j ≤ m, x = Real.cos (j * Real.pi / m)} := by
  have hT : ∫ x, (Chebyshev.T ℝ m).eval x ^ 2 ∂μ = 1 := by
    refine le_antisymm ?_ ?_
    · have : ∫ x, (Chebyshev.T ℝ m).eval x ^ 2 ∂μ ≤ ∫ _x, (1 : ℝ) ∂μ :=
        h.integral_mono (by fun_prop) (by fun_prop) fun x hx => T_sq_le_one m hx
      simpa using this
    · have := kappa_le_T (μ := μ) hm
      rw [he] at this
      have h4 : (0 : ℝ) < 4 ^ (1 - (m : ℤ)) := by positivity
      nlinarith
  have hX := ae_mem_chebPts h hm hT
  have hset : {x | ∃ j ≤ m, x = Real.cos (j * Real.pi / m)} = (chebPts m : Set ℝ) := by
    ext x; simp only [Set.mem_ofPred_eq, mem_coe, mem_chebPts]
  rw [hset]
  refine Set.Subset.antisymm (Measure.support_subset_of_isClosed (chebPts m).finite_toSet.isClosed
    (by rw [mem_ae_iff]; exact hX)) fun x hx => ?_
  by_contra hns
  have hns' : μ (Measure.support μ)ᶜ = 0 := Measure.measure_compl_support
  have h0 : kappa m μ = 0 := by
    refine kappa_eq_zero_of_finset ((chebPts m).erase x) ?_ ?_
    · refine measure_mono_null (t := (chebPts m : Set ℝ)ᶜ ∪ (Measure.support μ)ᶜ) ?_
        (measure_union_null hX hns')
      intro y hy
      simp only [coe_erase, Set.mem_compl_iff, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff,
        not_and, not_not] at hy
      by_cases hy' : y ∈ chebPts m
      · right; rw [hy hy']; exact hns
      · left; exact hy'
    · rw [card_erase_of_mem (by exact_mod_cast hx)]
      have := card_chebPts_le m; omega
  rw [he] at h0
  exact absurd h0 (by positivity)

end RotationSeparation
