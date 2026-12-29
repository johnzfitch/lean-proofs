/-
"Softmax Beyond the Simplex", Corollary 7.15: the image of the centered softmax is the Ehrhart
simplex.

The gradient of the normalized potential along `J₀` is computed for every Euclidean Jordan algebra;
it is an analytic diffeomorphism from `J₀` onto the interior of `r Δ - e`. For `ℝ^r`, `r = m + 1`,
the body is a simplex. Its volume is the volume of its coordinates in a basis of the root lattice
times the covolume. The coordinate set is a translated and scaled standard simplex, whose volume
`1/m!` is found by induction on the dimension (Fubini). The barycenter is fixed by all permutations
of the coordinates, so it is zero.
-/
import GibbsChart.MongeAmpere
import GibbsChart.Softmax
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Average

namespace GibbsChart

open scoped InnerProductSpace Topology Nat Pointwise
open Finset Module MeasureTheory

/-! ### The gradient of the potential -/

section Gradient

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] [TraceForm J] [Nontrivial J]

/-- The trace-orthogonal projection onto `J₀`, `x ↦ x - (tr x / r) e`. -/
noncomputable def projJ0 : J →L[ℝ] J0 J := LinearMap.toContinuousLinearMap
  (LinearMap.codRestrict (J0 J) (LinearMap.id - (rank J : ℝ)⁻¹ • (trL J).smulRight e) fun x => by
    have hr : (rank J : ℝ) ≠ 0 := by exact_mod_cast (rank_pos (J := J)).ne'
    rw [mem_J0]
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, trL_apply, tr_sub, tr_smul, tr_e]
    field_simp; ring)

lemma projJ0_coe (x : J) : (projJ0 x : J) = x - (tr x / rank J) • e := by
  change x - (rank J : ℝ)⁻¹ • (tr x • e) = _
  rw [smul_smul, inv_mul_eq_div]

/-- `projJ0` is the orthogonal projection: `⟨x, y⟩ = ⟨π x, y⟩` for `y ∈ J₀`. -/
lemma inner_projJ0 (x : J) (y : J0 J) : ⟪(projJ0 x : J), (y : J)⟫_ℝ = ⟪x, (y : J)⟫_ℝ := by
  have h : ⟪(e : J), (y : J)⟫_ℝ = 0 := by rw [real_inner_comm]; exact mem_J0.1 y.2
  rw [projJ0_coe, inner_sub_left, inner_smul_left, h, mul_zero, sub_zero]

/-- The centered Gibbs map `x ↦ r Γ_J(x) - e` on `J₀`. -/
noncomputable def centered (x : J0 J) : J0 J := projJ0 ((rank J : ℝ) • gibbs (x : J))

lemma centered_coe (x : J0 J) : (centered x : J) = (rank J : ℝ) • gibbs (x : J) - e := by
  have hr : (rank J : ℝ) ≠ 0 := by exact_mod_cast (rank_pos (J := J)).ne'
  rw [centered, projJ0_coe, tr_smul, tr_gibbs, mul_one, div_self hr, one_smul]

/-- The gradient of `φ_J` along `J₀` is the projection of the ambient gradient `r Γ_J(x)`, that is
`r Γ_J(x) - e`. -/
theorem hasGradientAt_potential (x : J0 J) : HasGradientAt (potential J) (centered x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_potential x).congr_fderiv ?_
  ext y
  change (rank J : ℝ) * ⟪gibbs (x : J), (y : J)⟫_ℝ = ⟪(centered x : J), (y : J)⟫_ℝ
  rw [centered, inner_projJ0, inner_smul_left]; rfl

/-- The inverse of the centered Gibbs map. -/
noncomputable def centeredInv (y : J0 J) : J0 J :=
  projJ0 (gibbsInv ((rank J : ℝ)⁻¹ • ((y : J) + e)))

/-- `x ↦ r Γ_J(x) - e` is a real-analytic diffeomorphism from `J₀` onto `{y ∈ J₀ | y + e ∈ Ω}`, the
interior of `r Δ_J - e`. -/
theorem centered_diffeo : AnalyticDiffeoOn (centered : J0 J → J0 J) centeredInv Set.univ
    {y : J0 J | (y : J) + e ∈ ocone J} := by
  have hr0 : (0 : ℝ) < rank J := by exact_mod_cast rank_pos (J := J)
  have hst : ∀ y : J0 J, (y : J) + e ∈ ocone J → (rank J : ℝ)⁻¹ • ((y : J) + e) ∈ stateO J :=
    fun y hy => ⟨smul_mem_ocone (inv_pos.2 hr0) hy, by
      rw [tr_smul, tr_add, mem_J0.1 y.2, tr_e, zero_add, inv_mul_cancel₀ hr0.ne']⟩
  have hproj : ∀ x : J, tr x = 0 → (projJ0 x : J) = x := fun x hx => by
    rw [projJ0_coe, hx, zero_div, zero_smul, sub_zero]
  refine ⟨fun x _ => ?_, fun _ _ => Set.mem_univ _, fun x _ => ?_, fun y hy => ?_, fun x _ => ?_,
    fun y hy => ?_⟩
  · change (centered x : J) + e ∈ ocone J
    rw [centered_coe, sub_add_cancel]
    exact smul_mem_ocone hr0 (gibbs_mem_stateO _).1
  · refine Subtype.ext ?_
    rw [centeredInv, centered_coe, sub_add_cancel, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul,
      gibbsInv_gibbs (mem_J0.1 x.2), hproj _ (mem_J0.1 x.2)]
  · refine Subtype.ext ?_
    rw [centered_coe, centeredInv, hproj _ (tr_gibbsInv _), gibbs_gibbsInv (hst y hy), smul_smul,
      mul_inv_cancel₀ hr0.ne', one_smul, add_sub_cancel_right]
  · have h1 : AnalyticAt ℝ (fun x : J0 J => gibbs (x : J)) x :=
      (analyticAt_gibbs (x : J)).comp ((J0 J).subtypeL.analyticAt x)
    exact ((projJ0 (J := J)).analyticAt _).comp ((analyticAt_const (v := (rank J : ℝ))).smul h1)
  · have h1 : AnalyticAt ℝ (fun y : J0 J => (rank J : ℝ)⁻¹ • ((y : J) + e)) y :=
      analyticAt_const.smul (((J0 J).subtypeL.analyticAt y).add analyticAt_const)
    have h2 : AnalyticAt ℝ (fun y : J0 J => gibbsInv ((rank J : ℝ)⁻¹ • ((y : J) + e))) y :=
      AnalyticAt.comp (g := gibbsInv) (f := fun y : J0 J => (rank J : ℝ)⁻¹ • ((y : J) + e)) (x := y)
        (analyticAt_gibbsInv (hst y hy).1) h1
    exact ((projJ0 (J := J)).analyticAt _).comp h2

end Gradient

/-! ### The volume of the standard simplex -/

lemma isClosed_simplex (m : ℕ) (t : ℝ) :
    IsClosed {x : Fin m → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ t} := by
  have : {x : Fin m → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ t} =
      (⋂ i, {x | 0 ≤ x i}) ∩ {x | ∑ i, x i ≤ t} := by ext; simp
  rw [this]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (by fun_prop) continuous_const)

/-- The volume of `{x ∈ ℝ^m | x_i ≥ 0, ∑ x_i ≤ t}` is `t^m / m!`. -/
theorem volume_simplex (m : ℕ) : ∀ {t : ℝ}, 0 ≤ t →
    volume {x : Fin m → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ t} = ENNReal.ofReal (t ^ m / m !) := by
  induction m with
  | zero =>
    intro t ht
    have : {x : Fin 0 → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ t} = Set.univ := by
      ext x; simp [ht]
    rw [this, volume_pi, Measure.pi_of_empty]; simp
  | succ m ih =>
    intro t ht
    have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    have hS := (isClosed_simplex (m + 1) t).measurableSet
    rw [← h1.measure_preimage hS.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply (h1.measurable hS)]
    have h2 : ∀ s : ℝ, volume (Prod.mk s ⁻¹'
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm ⁻¹'
          {x : Fin (m + 1) → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ t})) =
        (Set.Icc 0 t).indicator (fun s => ENNReal.ofReal ((t - s) ^ m / m !)) s := fun s => by
      have e1 : (Prod.mk s ⁻¹'
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm ⁻¹'
            {x : Fin (m + 1) → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ t})) =
          {x : Fin m → ℝ | 0 ≤ s ∧ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ t - s} := by
        ext x
        simp only [Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.insertNth_zero, Set.mem_ofPred_eq, Fin.forall_fin_succ,
          Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, and_assoc, le_sub_iff_add_le', cast_eq]
      rw [e1]
      by_cases hs : s ∈ Set.Icc 0 t
      · rw [Set.indicator_of_mem hs, ← ih (sub_nonneg.2 hs.2)]
        congr 1; ext x; simp [hs.1]
      · rw [Set.indicator_of_notMem hs]
        have : {x : Fin m → ℝ | 0 ≤ s ∧ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ t - s} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
          intro h0 hx
          by_contra hcon
          exact hs ⟨h0, by linarith [sum_nonneg fun i (_ : i ∈ univ) => hx i]⟩
        rw [this, measure_empty]
    simp only [h2]
    rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
        intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun s => s ^ m) t,
        sub_self, sub_zero, integral_pow, Nat.factorial_succ]
      push_cast
      have : (m ! : ℝ) ≠ 0 := by positivity
      field_simp
      rw [zero_pow (Nat.succ_ne_zero m), sub_zero]
    · exact (by fun_prop : Continuous fun s : ℝ => (t - s) ^ m / m !).integrableOn_Icc
    · refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun s hs => ?_)
      have := sub_nonneg.2 hs.2
      exact div_nonneg (pow_nonneg this m) (Nat.cast_nonneg _)

/-! ### The simplex and the lattice -/

/-- `ℝ^r` with `r = m + 1`. -/
abbrev Coord (m : ℕ) : Type := EuclideanSpace ℝ (Fin (m + 1))

/-- The body `K_r = conv {r c_1 - e, …, r c_r - e}`, `r = m + 1`. -/
noncomputable def ehrhartSimplex (m : ℕ) : Set (Coord m) :=
  convexHull ℝ (Set.range fun i => ((m + 1 : ℕ) : ℝ) • (stdFrame (ι := Fin (m + 1))).c i - e)

/-- The root lattice `A_{r-1} = ℤ^r ∩ J₀`, as a lattice in `J₀`. -/
def rootLattice (m : ℕ) : Submodule ℤ (J0 (Coord m)) where
  carrier := {x | ∀ i, ∃ n : ℤ, (x : Coord m) i = n}
  add_mem' := fun {x y} hx hy i => by
    obtain ⟨a, ha⟩ := hx i
    obtain ⟨b, hb⟩ := hy i
    exact ⟨a + b, by push_cast; rw [← ha, ← hb]; rfl⟩
  zero_mem' := fun i => ⟨0, by simp⟩
  smul_mem' := fun c x hx i => by
    obtain ⟨a, ha⟩ := hx i
    refine ⟨c * a, ?_⟩
    push_cast
    rw [← ha, ← zsmul_eq_mul]; rfl

variable {m : ℕ}

lemma coord_mem_J0 {x : Coord m} : x ∈ J0 (Coord m) ↔ ∑ i, x i = 0 := by rw [mem_J0, eucl_tr]

lemma vertex_apply (i j : Fin (m + 1)) :
    ((((m + 1 : ℕ) : ℝ) • (stdFrame (ι := Fin (m + 1))).c i - e : Coord m)) j =
      (if j = i then ((m + 1 : ℕ) : ℝ) else 0) - 1 := by
  change ((m + 1 : ℕ) : ℝ) * (stdFrame (ι := Fin (m + 1))).c i j - 1 = _
  rw [stdFrame_c_apply]
  split_ifs <;> simp_all

/-- `K_r` is the set of points of `J₀` with all coordinates at least `-1`. -/
theorem ehrhartSimplex_eq (m : ℕ) :
    ehrhartSimplex m = {x | x ∈ J0 (Coord m) ∧ ∀ i, -1 ≤ x i} := by
  have hr : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  refine Set.Subset.antisymm (convexHull_min ?_ ?_) fun x hx => ?_
  · rintro _ ⟨i, rfl⟩
    refine ⟨?_, fun j => ?_⟩
    · rw [coord_mem_J0]
      simp only [vertex_apply]
      simp
    · rw [vertex_apply]
      split_ifs
      · have : (0 : ℝ) ≤ (m + 1 : ℕ) := by positivity
        linarith
      · simp
  · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
    refine ⟨(J0 (Coord m)).add_mem ((J0 _).smul_mem a hx) ((J0 _).smul_mem b hy), fun i => ?_⟩
    change -1 ≤ a * x i + b * y i
    nlinarith [mul_le_mul_of_nonneg_left (hx' i) ha, mul_le_mul_of_nonneg_left (hy' i) hb]
  · have h1 : ∑ i, (x i + 1) / ((m + 1 : ℕ) : ℝ) = 1 := by
      rw [← sum_div, sum_add_distrib, coord_mem_J0.1 hx.1]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, zero_add]
      exact div_self hr
    have h2 : x = ∑ i, ((x i + 1) / ((m + 1 : ℕ) : ℝ)) •
        (((m + 1 : ℕ) : ℝ) • (stdFrame (ι := Fin (m + 1))).c i - e : Coord m) := by
      ext j
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      change x j = ∑ i, (x i + 1) / ((m + 1 : ℕ) : ℝ) *
        ((((m + 1 : ℕ) : ℝ) • (stdFrame (ι := Fin (m + 1))).c i - e : Coord m)) j
      simp only [vertex_apply, mul_sub, mul_one, sum_sub_distrib, h1, mul_ite, mul_zero,
        sum_ite_eq, mem_univ, ite_true]
      field_simp; ring
    rw [h2]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) h1 fun i _ =>
      subset_convexHull ℝ _ ⟨i, rfl⟩
    exact div_nonneg (by linarith [hx.2 i]) (by positivity)

/-- `K_r` as a subset of `J₀`. -/
def ehrhartBody (m : ℕ) : Set (J0 (Coord m)) := {x | (x : Coord m) ∈ ehrhartSimplex m}

lemma mem_ehrhartBody {x : J0 (Coord m)} : x ∈ ehrhartBody m ↔ ∀ i, -1 ≤ (x : Coord m) i := by
  change (x : Coord m) ∈ ehrhartSimplex m ↔ _
  rw [ehrhartSimplex_eq]
  exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩

lemma continuous_coord (i : Fin (m + 1)) : Continuous fun x : J0 (Coord m) => (x : Coord m) i := by
  fun_prop

lemma isClosed_ehrhartBody : IsClosed (ehrhartBody m) := by
  have : ehrhartBody m = ⋂ i, {x : J0 (Coord m) | -1 ≤ (x : Coord m) i} := by
    ext x; simp [mem_ehrhartBody]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_coord i)

/-- The interior of `K_r` relative to `J₀`. -/
theorem interior_ehrhartBody :
    interior (ehrhartBody m) = {x : J0 (Coord m) | ∀ i, -1 < (x : Coord m) i} := by
  refine Set.Subset.antisymm (fun x hx i => ?_) (interior_maximal ?_ ?_)
  · have h1 : ContinuousAt (fun t : ℝ => t • x) 1 := by fun_prop
    have h2 : ∀ᶠ t in 𝓝 (1 : ℝ), t • x ∈ ehrhartBody m :=
      h1.eventually (by
        change ehrhartBody m ∈ 𝓝 ((1 : ℝ) • x)
        rw [one_smul]; exact mem_interior_iff_mem_nhds.1 hx)
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
    have h4 := mem_ehrhartBody.1 (h3 (y := 1 + ε / 2) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)) i
    change -1 ≤ (1 + ε / 2) * (x : Coord m) i at h4
    by_contra hcon
    push Not at hcon
    nlinarith
  · exact fun x hx => mem_ehrhartBody.2 fun i => (hx i).le
  · have : {x : J0 (Coord m) | ∀ i, -1 < (x : Coord m) i} =
        ⋂ i, {x : J0 (Coord m) | -1 < (x : Coord m) i} := by ext x; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_coord i)

/-- Corollary 7.15, the map: the gradient of `φ` along `J₀` at `x` is `r softmax(x) - e`, the
projection of the ambient gradient `r softmax(x)`, and it is a real-analytic diffeomorphism from
`J₀` onto the interior of `K_r`. -/
theorem centered_softmax :
    (∀ x : J0 (Coord m), HasGradientAt (potential (Coord m)) (centered x) x ∧
        (centered x : Coord m) = ((m + 1 : ℕ) : ℝ) • softmax (x : Coord m) - e) ∧
      AnalyticDiffeoOn (centered : J0 (Coord m) → J0 (Coord m)) centeredInv Set.univ
        (interior (ehrhartBody m)) := by
  refine ⟨fun x => ⟨hasGradientAt_potential x, ?_⟩, ?_⟩
  · rw [centered_coe, gibbs_eq_softmax, eucl_rank, Fintype.card_fin]
  · have h1 : interior (ehrhartBody m) =
        {y : J0 (Coord m) | (y : Coord m) + e ∈ ocone (Coord m)} := by
      rw [interior_ehrhartBody, softmax_is_gibbs.2.2.2.1]
      ext y
      change (∀ i, -1 < (y : Coord m) i) ↔ ∀ i, 0 < (y : Coord m) i + 1
      exact forall_congr' fun i => by rw [neg_lt_iff_pos_add]
    rw [h1]; exact centered_diffeo

/-- Corollary 7.15(a), second half: `0` is the only lattice point in the interior of `K_r`. -/
theorem ehrhart_lattice_point : interior (ehrhartBody m) ∩ (rootLattice m : Set (J0 (Coord m))) =
    {0} := by
  rw [interior_ehrhartBody]
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ∀ i, 0 ≤ (x : Coord m) i := fun i => by
      obtain ⟨n, hn⟩ := h2 i
      have h4 := h1 i
      rw [hn] at h4 ⊢
      have h5 : ((-1 : ℤ) : ℝ) < n := by push_cast; exact h4
      have h6 := Int.cast_lt.1 h5
      exact Int.cast_nonneg (by omega)
    have h5 := (sum_eq_zero_iff_of_nonneg fun i _ => h3 i).1 (coord_mem_J0.1 x.2)
    exact Subtype.ext (by ext i; exact h5 i (mem_univ i))
  · rintro rfl
    exact ⟨fun i => by simp, (rootLattice m).zero_mem⟩

/-! ### Volumes -/

/-- The coordinates `x_2, …, x_r` on `J₀`. -/
noncomputable def coordEquiv (m : ℕ) : J0 (Coord m) ≃ₗ[ℝ] (Fin m → ℝ) where
  toFun x i := (x : Coord m) i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨WithLp.toLp 2 (Fin.cons (-∑ i, y i) y), by
    rw [coord_mem_J0, Fin.sum_univ_succ]; simp⟩
  left_inv x := by
    have h := coord_mem_J0.1 x.2
    rw [Fin.sum_univ_succ] at h
    refine Subtype.ext (PiLp.ext fun i => ?_)
    refine Fin.cases ?_ (fun i => rfl) i
    change -∑ i : Fin m, (x : Coord m) i.succ = (x : Coord m) 0
    linarith
  right_inv y := rfl

/-- The basis `c_i - c_1`, `i ≥ 2`, of `J₀`. -/
noncomputable def rootBasis (m : ℕ) : Basis (Fin m) ℝ (J0 (Coord m)) :=
  Basis.ofEquivFun (coordEquiv m)

lemma rootBasis_repr (x : J0 (Coord m)) (i : Fin m) :
    (rootBasis m).repr x i = (x : Coord m) i.succ := rfl

lemma rootBasis_inner (i j : Fin m) :
    ⟪rootBasis m i, rootBasis m j⟫_ℝ = (if i = j then 1 else 0) + 1 := by
  have h1 : ∀ i : Fin m, rootBasis m i = (coordEquiv m).symm (Pi.single i 1) := fun i => by
    rw [rootBasis, Basis.coe_ofEquivFun]
  rw [h1, h1]
  change ⟪(WithLp.toLp 2
      (Fin.cons (-∑ k, (Pi.single i 1 : Fin m → ℝ) k) (Pi.single i 1)) : Coord m),
    WithLp.toLp 2 (Fin.cons (-∑ k, (Pi.single j 1 : Fin m → ℝ) k) (Pi.single j 1))⟫_ℝ = _
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp [Pi.single_apply, add_comm, eq_comm]

/-- The root lattice is spanned by the vectors `c_i - c_1`. -/
lemma rootLattice_eq : rootLattice m = Submodule.span ℤ (Set.range (rootBasis m)) := by
  ext x
  rw [Basis.mem_span_iff_repr_mem]
  simp only [rootBasis_repr]
  constructor
  · intro h i
    obtain ⟨n, hn⟩ := h i.succ
    exact ⟨n, by rw [hn]; simp⟩
  · intro h
    choose n hn using h
    refine Fin.cases ⟨-∑ i, n i, ?_⟩ fun i => ⟨n i, by rw [← hn]; simp⟩
    have h1 := coord_mem_J0.1 x.2
    rw [Fin.sum_univ_succ] at h1
    simp only [← hn] at h1
    push_cast
    simp only [algebraMap_int_eq, eq_intCast] at h1
    linarith

instance : DiscreteTopology (rootLattice m) := by rw [rootLattice_eq]; infer_instance

instance : IsZLattice ℝ (rootLattice m) := by
  refine ⟨?_⟩
  rw [rootLattice_eq, Submodule.span_span_of_tower, (rootBasis m).span_eq]

/-- The lattice basis of `A_{r-1}`. -/
noncomputable def latticeBasis (m : ℕ) : Basis (Fin m) ℤ (rootLattice m) :=
  ((rootBasis m).restrictScalars ℤ).map (LinearEquiv.ofEq _ _ rootLattice_eq.symm)

lemma latticeBasis_coe (i : Fin m) : (latticeBasis m i : J0 (Coord m)) = rootBasis m i := by
  rw [latticeBasis, Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.restrictScalars_apply]

/-- Corollary 7.15(b): the covolume of the root lattice is `√r`. -/
theorem covolume_rootLattice : ZLattice.covolume (rootLattice m) = √((m + 1 : ℕ) : ℝ) := by
  have hfin : finrank ℝ (J0 (Coord m)) = m := by
    rw [finrank_eq_card_basis (rootBasis m), Fintype.card_fin]
  let o : OrthonormalBasis (Fin m) ℝ (J0 (Coord m)) :=
    (stdOrthonormalBasis ℝ (J0 (Coord m))).reindex (finCongr hfin)
  have h1 : volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume),
      measureReal_def, OrthonormalBasis.coe_toBasis, o.volume_parallelepiped, ENNReal.toReal_one]
  rw [ZLattice.covolume_eq_det_mul_measureReal _ volume (latticeBasis m) o.toBasis, h1, mul_one]
  have h2 : ((↑) ∘ latticeBasis m : Fin m → J0 (Coord m)) = rootBasis m :=
    funext latticeBasis_coe
  rw [h2, ← Real.sqrt_sq_eq_abs, sq, Basis.det_apply]
  congr 1
  have h3 : (o.toBasis.toMatrix (rootBasis m)).transpose * o.toBasis.toMatrix (rootBasis m) =
      1 + Matrix.replicateCol Unit (fun _ : Fin m => (1 : ℝ)) *
        Matrix.replicateRow Unit fun _ : Fin m => (1 : ℝ) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    have h4 := o.sum_inner_mul_inner (rootBasis m i) (rootBasis m j)
    rw [rootBasis_inner] at h4
    rw [sum_congr rfl fun k _ => by rw [real_inner_comm (rootBasis m i)], h4]
    simp [Matrix.one_apply, Matrix.mul_apply]
  have h5 := congrArg Matrix.det h3
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one_add_replicateCol_mul_replicateRow] at h5
  rw [h5]
  simp [dotProduct, add_comm]

/-- Corollary 7.15(b): the lattice-normalized volume of `K_r` is `r^{r-1}/(r-1)! = (m+1)^m/m!`. -/
theorem ehrhart_normalized_volume :
    volume.real (ehrhartBody m) / ZLattice.covolume (rootLattice m) =
      ((m + 1 : ℕ) : ℝ) ^ m / m ! := by
  have hr : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hc := ZLattice.covolume_pos (rootLattice m) volume
  have h1 := ZLattice.volume_image_eq_volume_div_covolume' (rootLattice m) (latticeBasis m)
    isClosed_ehrhartBody.measurableSet.nullMeasurableSet
  have h2 : (latticeBasis m).ofZLatticeBasis ℝ = rootBasis m := by
    refine Basis.eq_of_apply_eq fun i => ?_
    rw [Basis.ofZLatticeBasis_apply, latticeBasis_coe]
  have h3 : (rootBasis m).equivFun '' ehrhartBody m =
      (fun y : Fin m → ℝ => y + fun _ => 1) ⁻¹'
        (((m + 1 : ℕ) : ℝ) • {x : Fin m → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}) := by
    rw [LinearEquiv.image_eq_preimage_symm]
    ext y
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne',
      mem_ehrhartBody, Fin.forall_fin_succ]
    change (-1 ≤ -∑ i, y i ∧ ∀ i, -1 ≤ y i) ↔
      (∀ i, 0 ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * (y i + 1)) ∧ ∑ i, ((m + 1 : ℕ) : ℝ)⁻¹ * (y i + 1) ≤ 1
    rw [← mul_sum, inv_mul_le_iff₀ hr, sum_add_distrib, and_comm]
    refine and_congr (forall_congr' fun i => ?_) ?_
    · rw [mul_nonneg_iff_of_pos_left (inv_pos.2 hr), neg_le_iff_add_nonneg]
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast
      constructor <;> intro h <;> linarith
  rw [h2, h3, measure_preimage_add_right, Measure.addHaar_smul, volume_simplex m zero_le_one,
    one_pow, finrank_fin_fun, abs_of_pos (pow_pos hr m), ← ENNReal.ofReal_mul (by positivity)] at h1
  have h4 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_div, ENNReal.toReal_ofReal hc.le] at h4
  rw [measureReal_def, ← h4]
  ring

/-- Corollary 7.15(b): the volume of `K_r` in the trace metric is `r^{r-1} √r / (r-1)!`. -/
theorem ehrhart_volume : volume.real (ehrhartBody m) =
    ((m + 1 : ℕ) : ℝ) ^ m * √((m + 1 : ℕ) : ℝ) / m ! := by
  have h1 := ehrhart_normalized_volume (m := m)
  rw [covolume_rootLattice, div_eq_iff (by positivity)] at h1
  rw [h1]; ring

/-- The permutation of the coordinates, on `J₀`. -/
noncomputable def permJ0 (s : Equiv.Perm (Fin (m + 1))) : J0 (Coord m) →ₗᵢ[ℝ] J0 (Coord m) where
  toLinearMap := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ s).toLinearMap.restrict fun x hx => by
    rw [coord_mem_J0] at hx ⊢
    rw [← hx]
    exact Equiv.sum_comp s.symm fun i => x i
  norm_map' x := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ s).norm_map (x : Coord m)

lemma permJ0_apply (s : Equiv.Perm (Fin (m + 1))) (x : J0 (Coord m)) (i : Fin (m + 1)) :
    (permJ0 s x : Coord m) i = (x : Coord m) (s.symm i) := rfl

/-- `K_r` is compact. -/
lemma isCompact_ehrhartBody : IsCompact (ehrhartBody m) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_ehrhartBody ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2
    ⟨√(∑ _i : Fin (m + 1), ((m : ℝ) + 1) ^ 2), fun x hx => ?_⟩
  rw [mem_closedBall_zero_iff]
  change ‖(x : Coord m)‖ ≤ _
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (sum_le_sum fun i _ => ?_)
  have h1 := mem_ehrhartBody.1 hx
  have h2 := coord_mem_J0.1 x.2
  have h3 : (x : Coord m) i ≤ m := by
    rw [← add_sum_erase _ _ (mem_univ i)] at h2
    have h4 : ∑ _j ∈ univ.erase i, (-1 : ℝ) ≤ ∑ j ∈ univ.erase i, (x : Coord m) j :=
      sum_le_sum fun j _ => h1 j
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h4
    simp only [Nat.add_sub_cancel] at h4
    linarith
  rw [Real.norm_eq_abs, sq_abs]
  have h5 := h1 i
  have h6 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact sq_le_sq' (by linarith) (by linarith)

/-- The integral in the barycenter exists. -/
lemma integrableOn_ehrhartBody : IntegrableOn (fun x : J0 (Coord m) => x) (ehrhartBody m) :=
  continuous_id.continuousOn.integrableOn_compact isCompact_ehrhartBody

/-- Corollary 7.15(a), first half: the barycenter of `K_r` is `0`. The function `x ↦ x` is
integrable on `K_r`, and the volume of `K_r` is positive and finite (`ehrhart_volume`), so the
average is a proper one. -/
theorem ehrhart_barycenter : IntegrableOn (fun x : J0 (Coord m) => x) (ehrhartBody m) ∧
    ⨍ x in ehrhartBody m, x = 0 := by
  refine ⟨integrableOn_ehrhartBody, ?_⟩
  rw [setAverage_eq]
  set I := ∫ x in ehrhartBody m, x with hI
  have h1 : ∀ s : Equiv.Perm (Fin (m + 1)), permJ0 s I = I := fun s => by
    let g : J0 (Coord m) ≃ₗᵢ[ℝ] J0 (Coord m) :=
      LinearIsometryEquiv.ofSurjective (permJ0 s) fun y => ⟨permJ0 s⁻¹ y, by
        refine Subtype.ext (PiLp.ext fun i => ?_)
        rw [permJ0_apply, permJ0_apply]
        exact congrArg (y : Coord m) (s.apply_symm_apply i)⟩
    have h2 : g ⁻¹' ehrhartBody m = ehrhartBody m := by
      ext x
      rw [Set.mem_preimage, mem_ehrhartBody, mem_ehrhartBody]
      refine ⟨fun h i => ?_, fun h i => h _⟩
      have h3 := h (s i)
      change -1 ≤ (x : Coord m) (s.symm (s i)) at h3
      rwa [s.symm_apply_apply] at h3
    have h3 := g.measurePreserving.setIntegral_preimage_emb
      g.toHomeomorph.measurableEmbedding (fun x => x) (ehrhartBody m)
    rw [h2] at h3
    rw [hI, ← (permJ0 s).integral_comp_comm]
    exact h3
  have h2 : ∀ i, (I : Coord m) i = (I : Coord m) 0 := fun i => by
    have h3 := congrArg (fun x : J0 (Coord m) => (x : Coord m) i) (h1 (Equiv.swap 0 i))
    simp only [permJ0_apply, Equiv.symm_swap, Equiv.swap_apply_right] at h3
    exact h3.symm
  have h3 : I = 0 := by
    have h4 := coord_mem_J0.1 I.2
    rw [sum_congr rfl fun i _ => h2 i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    have h5 := (mul_eq_zero.1 h4).resolve_left (by positivity)
    exact Subtype.ext (PiLp.ext fun i => (h2 i).trans h5)
  rw [h3, smul_zero]

end GibbsChart
