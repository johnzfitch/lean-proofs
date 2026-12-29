/-
"Spectral Foundations of the Bridge Theorem" (supplement to "The Measure Deformation Bridge"),
Definition 1.1 and Lemma 1.4 for the self-adjoint operators.

* `recency k` is the recency operator of Definition 1.1: the Friedrichs extension of the form
  `∫_0^∞ |f'(y)|² y^k dy` on `C_c^∞((0,∞))` in `L²((0,∞), y^{k-2}dy)`. The form is closable
  (`isClosable_recForm`), and the operator is self-adjoint and positive
  (`recency_isSelfAdjoint`, `recency_nonneg`). On `C_c^∞((0,∞))` it is the differential expression
  `-y^{2-k} (y^k f')'` (`recency_test`).
* `liouville_normal_form` is Lemma 1.4: the Liouville unitary `U` takes `L_k` to the operator
  `-∂_t² + V_0(k)` on `L²(ℝ)`, `V_0(k) = (k-1)²/4`. The equality includes the domains. The operator
  on the right side has the largest possible domain, see `mem_schroedinger_graph`.

Idea of the proof: with `U` for the weights `k` and `k+2` the derivative on `C_c^∞((0,∞))` becomes
`g ↦ g' - (k-1)/2 g` on `C_c^∞(ℝ)`. The Friedrichs extensions of both forms correspond, and the one
on the line is computed in `Schroedinger.lean`.
-/
import MeasureDeformation.Liouville
import MeasureDeformation.Schroedinger

namespace MeasureDeformation

open MeasureTheory Filter Topology Set LinearPMap
open scoped InnerProductSpace ContDiff ComplexConjugate

variable {k : ℝ}

/-! ### Test functions under `U` -/

/-- `U` takes `C_c^∞((0,∞))` to `C_c^∞(ℝ)`. -/
noncomputable def testLio (k : ℝ) (f : TestFun (Ioi 0)) : TestFun univ :=
  ⟨lio k f, (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => Real.exp ((k - 1) * t / 2)).smul
      ((test_contDiff f).comp Real.contDiff_exp), by
    refine HasCompactSupport.intro
      ((test_compact f).isCompact.image_of_continuousOn (f := Real.log) (Real.continuousOn_log.mono
        fun y hy => (mem_Ioi.1 (test_tsupport_subset f hy)).ne')) fun t ht => ?_
    have h : Real.exp t ∉ tsupport (f : ℝ → ℂ) := fun h => ht ⟨_, h, Real.log_exp t⟩
    rw [lio, image_eq_zero_of_notMem_tsupport h, smul_zero], subset_univ _⟩

/-- `U⁻¹ g` on `(0,∞)`, extended by zero. -/
noncomputable def lioExt (k : ℝ) (g : ℝ → ℂ) (y : ℝ) : ℂ := if 0 < y then lioInv k g y else 0

lemma lioExt_mem (k : ℝ) (g : TestFun univ) : lioExt k (g : ℝ → ℂ) ∈ TestFun (Ioi 0) := by
  set K := Real.exp '' tsupport (g : ℝ → ℂ) with hK
  have hKc : IsCompact K := (test_compact g).isCompact.image Real.continuous_exp
  have hK0 : K ⊆ Ioi 0 := by rintro _ ⟨t, -, rfl⟩; exact Real.exp_pos t
  have hz : ∀ y ∉ K, lioExt k (g : ℝ → ℂ) y = 0 := fun y hy => by
    rw [lioExt]
    split_ifs with h
    · have h1 : Real.log y ∉ tsupport (g : ℝ → ℂ) := fun h1 => hy ⟨_, h1, Real.exp_log h⟩
      rw [lioInv, image_eq_zero_of_notMem_tsupport h1, smul_zero]
    · rfl
  have hs : tsupport (lioExt k (g : ℝ → ℂ)) ⊆ K :=
    closure_minimal (fun y hy => by_contra fun h => hy (hz y h)) hKc.isClosed
  refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, HasCompactSupport.intro hKc hz, hs.trans hK0⟩
  by_cases h : 0 < y
  · have h1 : ContDiffAt ℝ ∞ Real.log y := Real.contDiffAt_log.2 h.ne'
    have h2 : ContDiffAt ℝ ∞ (lioInv k (g : ℝ → ℂ)) y :=
      ((((contDiffAt_const (c := k - 1)).mul h1).div_const 2).neg.exp).smul
        ((test_contDiff g).contDiffAt.comp y h1)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds h] with z hz
    rw [lioExt, ite_eq_left hz]
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds fun h1 => h (hK0 h1)] with z hz'
    exact hz z hz'

/-- `U⁻¹` on `C_c^∞(ℝ)`. -/
noncomputable def testLioInv (k : ℝ) (g : TestFun univ) : TestFun (Ioi 0) :=
  ⟨_, lioExt_mem k g⟩

lemma testLio_testLioInv (k : ℝ) (g : TestFun univ) : testLio k (testLioInv k g) = g := by
  ext t
  have h := congrFun (lio_lioInv k (g : ℝ → ℂ)) t
  rw [← h]
  change lio k (lioExt k (g : ℝ → ℂ)) t = _
  simp only [lio, lioExt, ite_eq_left (Real.exp_pos t)]

lemma memLp_petersson (k : ℝ) (f : TestFun (Ioi 0)) :
    MemLp (f : ℝ → ℂ) 2 (petersson k) := by
  have h := memLp_lioInv k (test_memLp (testLio k f))
  refine h.ae_eq ?_
  rw [EventuallyEq, ae_petersson]
  exact .of_forall fun t => lioInv_lio k _ (Real.exp_pos t)

/-- The class of a test function in `L²((0,∞), y^{k-2}dy)`. -/
noncomputable def toPet (k : ℝ) : TestFun (Ioi 0) →ₗ[ℂ] Lp ℂ 2 (petersson k) where
  toFun f := (memLp_petersson k f).toLp _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma lioU_toPet (k : ℝ) (f : TestFun (Ioi 0)) : lioU ℂ k (toPet k f) = toL2 (testLio k f) :=
  lioU_toLp k (memLp_petersson k f)

lemma toPet_injective (k : ℝ) : Function.Injective (toPet k) := fun f g h => by
  have h1 : testLio k f = testLio k g := toL2_injective (by rw [← lioU_toPet, h, lioU_toPet])
  have h2 : ∀ (f : TestFun (Ioi 0)) y, y ∉ Ioi (0 : ℝ) → (f : ℝ → ℂ) y = 0 := fun f y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (test_tsupport_subset f h)
  ext y
  by_cases hy : y ∈ Ioi (0 : ℝ)
  · have h3 := congrArg (fun F : TestFun univ => lioInv k (F : ℝ → ℂ) y) h1
    change lioInv k (lio k (f : ℝ → ℂ)) y = lioInv k (lio k (g : ℝ → ℂ)) y at h3
    rwa [lioInv_lio k _ hy, lioInv_lio k _ hy] at h3
  · rw [h2 f y hy, h2 g y hy]

/-! ### The form and its Friedrichs extension -/

/-- The operator `f ↦ f'` from `L²((0,∞), y^{k-2}dy)` to `L²((0,∞), y^k dy)` with the domain
`C_c^∞((0,∞))`. The form of Definition 1.1 is `∫_0^∞ |f'|² y^k dy = ‖f'‖²` in the second space. -/
noncomputable def recForm (k : ℝ) : Lp ℂ 2 (petersson k) →ₗ.[ℂ] Lp ℂ 2 (petersson (k + 2)) :=
  opOf (toPet k) (toPet (k + 2) ∘ₗ testD (Ioi 0))

/-- The value of the form on a test function is `∫_0^∞ |f'(y)|² y^k dy`. -/
theorem recForm_norm_sq (k : ℝ) (f : TestFun (Ioi 0)) :
    ‖toPet (k + 2) (testD (Ioi 0) f)‖ ^ 2 =
      ∫ y in Ioi (0 : ℝ), ‖deriv (f : ℝ → ℂ) y‖ ^ 2 * y ^ k := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
  have h1 : ∫ y, ⟪(toPet (k + 2) (testD (Ioi 0) f) : ℝ → ℂ) y,
      (toPet (k + 2) (testD (Ioi 0) f) : ℝ → ℂ) y⟫_ℂ ∂petersson (k + 2) =
        ((∫ y, ‖deriv (f : ℝ → ℂ) y‖ ^ 2 ∂petersson (k + 2) : ℝ) : ℂ) := by
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (f := fun y => ‖deriv (f : ℝ → ℂ) y‖ ^ 2))
    refine integral_congr_ae ?_
    filter_upwards [(memLp_petersson (k + 2) (testD (Ioi 0) f)).coeFn_toLp] with y hy
    change ⟪((memLp_petersson (k + 2) (testD (Ioi 0) f)).toLp _ : ℝ → ℂ) y, _⟫_ℂ = _
    rw [show (toPet (k + 2) (testD (Ioi 0) f) : ℝ → ℂ) y = _ from hy, hy, testD_apply,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h1, integral_petersson_eq]
  change ((_ : ℝ) : ℂ).re = _
  rw [Complex.ofReal_re]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  simp only [smul_eq_mul]
  rw [show k + 2 - 2 = k by ring, mul_comm]

/-- **The recency operator of Definition 1.1** on `L²((0,∞), y^{k-2}dy)`: the Friedrichs extension
of the form `∫_0^∞ |f'(y)|² y^k dy` on `C_c^∞((0,∞))`. -/
noncomputable def recency (k : ℝ) : Lp ℂ 2 (petersson k) →ₗ.[ℂ] Lp ℂ 2 (petersson k) :=
  friedrichs (recForm k)

/-- `(U f)' - (k-1)/2 U f = U_{k+2} f'`. -/
lemma testLio_deriv (k : ℝ) (f : TestFun (Ioi 0)) :
    firstTest ((k - 1) / 2) (testLio k f) = testLio (k + 2) (testD (Ioi 0) f) := by
  ext t
  have h1 : HasDerivAt (fun t : ℝ => Real.exp ((k - 1) * t / 2))
      (Real.exp ((k - 1) * t / 2) * ((k - 1) / 2)) t :=
    ((((hasDerivAt_id t).const_mul (k - 1)).div_const 2).exp).congr_deriv (by simp)
  have h2 : HasDerivAt (fun t => (f : ℝ → ℂ) (Real.exp t))
      (Real.exp t • (testD (Ioi 0) f : ℝ → ℂ) (Real.exp t)) t :=
    (test_hasDerivAt f _).scomp t (Real.hasDerivAt_exp t)
  have h3 : deriv (lio k (f : ℝ → ℂ)) t = _ := (h1.smul h2).deriv
  change deriv (lio k (f : ℝ → ℂ)) t - (((k - 1) / 2 : ℝ) : ℂ) * lio k f t =
    lio (k + 2) (testD (Ioi 0) f : ℝ → ℂ) t
  rw [h3, lio, lio, smul_smul, ← Real.exp_add]
  have e : (k + 2 - 1) * t / 2 = (k - 1) * t / 2 + t := by ring
  rw [e]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- `U` carries the operator `f ↦ f'` to `g ↦ g' - (k-1)/2 g`. -/
lemma recForm_graph (k : ℝ) (u : Lp ℂ 2 (petersson k)) (g : Lp ℂ 2 (petersson (k + 2))) :
    (u, g) ∈ (recForm k).graph ↔
      (lioU ℂ k u, lioU ℂ (k + 2) g) ∈ (firstOrder ((k - 1) / 2)).graph := by
  rw [recForm, firstOrder, mem_opOf (toPet_injective k), mem_opOf toL2_injective]
  constructor
  · rintro ⟨f, rfl, rfl⟩
    refine ⟨testLio k f, (lioU_toPet k f).symm, ?_⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, lioU_toPet, testLio_deriv]
  · rintro ⟨f, h1, h2⟩
    rw [← testLio_testLioInv k f] at h1 h2
    rw [← lioU_toPet] at h1
    rw [LinearMap.comp_apply, testLio_deriv, ← lioU_toPet] at h2
    exact ⟨testLioInv k f, (lioU ℂ k).injective h1, (lioU ℂ (k + 2)).injective h2⟩

lemma range_toPet (k : ℝ) :
    (LinearMap.range (toPet k) : Set (Lp ℂ 2 (petersson k))) =
      lioU ℂ k ⁻¹' (LinearMap.range toL2 : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  ext u
  simp only [SetLike.mem_coe, LinearMap.mem_range, mem_preimage]
  constructor
  · rintro ⟨f, rfl⟩; exact ⟨testLio k f, (lioU_toPet k f).symm⟩
  · rintro ⟨g, hg⟩
    refine ⟨testLioInv k g, (lioU ℂ k).injective ?_⟩
    rw [lioU_toPet, testLio_testLioInv, hg]

/-- `C_c^∞((0,∞))` is dense in `L²((0,∞), y^{k-2}dy)`. -/
lemma dense_toPet (k : ℝ) :
    Dense (LinearMap.range (toPet k) : Set (Lp ℂ 2 (petersson k))) := by
  rw [range_toPet]
  exact dense_test.preimage (lioU ℂ k).toHomeomorph.isOpenMap

lemma dense_recForm (k : ℝ) : Dense ((recForm k).domain : Set (Lp ℂ 2 (petersson k))) := by
  rw [recForm, opOf_domain]; exact dense_toPet k

/-- **The form of Definition 1.1 is closable.** -/
theorem isClosable_recForm (k : ℝ) : (recForm k).IsClosable := by
  have h0 : ∀ x ∈ (recForm k).graph.topologicalClosure, x.1 = 0 → x.2 = 0 := by
    rintro ⟨u, g⟩ hx hu
    simp only at hu ⊢
    subst hu
    have h1 := closure_graph_congr (lioU ℂ k) (lioU ℂ (k + 2)) (recForm_graph k) hx
    rw [_root_.map_zero] at h1
    have h2 := closable_zero (isClosable_firstOrder _) h1
    exact (lioU ℂ (k + 2)).injective (h2.trans (_root_.map_zero _).symm)
  exact ⟨(recForm k).graph.topologicalClosure.toLinearPMap,
    (Submodule.toLinearPMap_graph_eq _ h0).symm⟩

/-- **The recency operator is self-adjoint** (Definition 1.1), for every real `k`. -/
theorem recency_isSelfAdjoint (k : ℝ) : IsSelfAdjoint (recency k) :=
  friedrichs_isSelfAdjoint (dense_recForm k) (isClosable_recForm k)

/-- **The recency operator is positive** (Definition 1.1). -/
theorem recency_nonneg (k : ℝ) (u : (recency k).domain) :
    ⟪(u : Lp ℂ 2 (petersson k)), recency k u⟫_ℂ =
        ((⟪(u : Lp ℂ 2 (petersson k)), recency k u⟫_ℂ).re : ℂ) ∧
      0 ≤ (⟪(u : Lp ℂ 2 (petersson k)), recency k u⟫_ℂ).re :=
  friedrichs_nonneg (dense_recForm k) (isClosable_recForm k) u

/-! ### Lemma 1.4 -/

/-- **Lemma 1.4 (Liouville normal form)**: `U L_k U⁻¹ = -∂_t² + V_0(k)` on `L²(ℝ, dt)`, as an
equality of unbounded operators with their domains: `(u, w)` is in the graph of `L_k` exactly when
`(U u, U w)` is in the graph of `-∂_t² + V_0(k)`. Here `L_k` is the Friedrichs extension of
Definition 1.1, and `-∂_t² + V_0(k)` acts in the sense of distributions on its largest domain. -/
theorem liouville_normal_form (k : ℝ) (u w : Lp ℂ 2 (petersson k)) :
    (u, w) ∈ (recency k).graph ↔ (lioU ℂ k u, lioU ℂ k w) ∈ (schroedinger (V0 k)).graph := by
  have h := friedrichs_congr (dense_recForm k) (isClosable_recForm k)
    (dense_firstOrder ((k - 1) / 2)) (isClosable_firstOrder _) (lioU ℂ k) (lioU ℂ (k + 2))
    (recForm_graph k) u w
  rw [friedrichs_firstOrder] at h
  rw [recency, h, V0]
  congr! 4
  ring

/-- Lemma 1.4 with the domains written out: `u` is in the domain of `L_k` exactly when `U u` is in
the domain of `-∂_t² + V_0(k)`, and then `U (L_k u) = (-∂_t² + V_0(k)) (U u)`. -/
theorem liouville_normal_form_apply (k : ℝ) :
    (∀ u, u ∈ (recency k).domain ↔ lioU ℂ k u ∈ (schroedinger (V0 k)).domain) ∧
      ∀ (u : (recency k).domain) (h : lioU ℂ k u ∈ (schroedinger (V0 k)).domain),
        lioU ℂ k (recency k u) = schroedinger (V0 k) ⟨lioU ℂ k u, h⟩ := by
  constructor
  · intro u
    rw [mem_domain_iff, mem_domain_iff]
    constructor
    · rintro ⟨w, hw⟩; exact ⟨_, (liouville_normal_form k u w).1 hw⟩
    · rintro ⟨w, hw⟩
      refine ⟨(lioU ℂ k).symm w, (liouville_normal_form k u _).2 ?_⟩
      rwa [LinearIsometryEquiv.apply_symm_apply]
  · intro u h
    have h1 := (liouville_normal_form k _ _).1 (mem_graph _ u)
    exact mem_graph_snd_inj _ h1 (mem_graph _ ⟨_, h⟩) rfl

/-- **`L_k` on test functions**: for `f ∈ C_c^∞((0,∞))` the operator of Definition 1.1 gives the
class of `-y^{2-k} (y^k f')'`. -/
theorem recency_test (k : ℝ) (f : TestFun (Ioi 0)) :
    ∃ h : MemLp (recExpr k (f : ℝ → ℂ)) 2 (petersson k),
      (toPet k f, h.toLp _) ∈ (recency k).graph := by
  set G := schroedingerTest (V0 k) (testLio k f) with hG
  have h1 : ∀ y, 0 < y → recExpr k (f : ℝ → ℂ) y = lioInv k (G : ℝ → ℂ) y := fun y hy => by
    have h2 := recExpr_lioInv k (g := testLio k f) (test_hasDerivAt (testLio k f))
      (test_hasDerivAt (testD univ (testLio k f))) hy
    have h3 : (fun t => -(testD univ (testD univ (testLio k f)) : ℝ → ℂ) t +
        V0 k • (testLio k f : ℝ → ℂ) t) = (G : ℝ → ℂ) := by
      funext t
      rw [Complex.real_smul]; rfl
    rw [h3] at h2
    rw [← h2]
    have h4 : (f : ℝ → ℂ) =ᶠ[𝓝 y] lioInv k (testLio k f : ℝ → ℂ) := by
      filter_upwards [eventually_gt_nhds hy] with z hz
      exact (lioInv_lio k _ hz).symm
    have h5 : (fun z => z ^ k • deriv (f : ℝ → ℂ) z) =ᶠ[𝓝 y]
        fun z => z ^ k • deriv (lioInv k (testLio k f : ℝ → ℂ)) z := by
      filter_upwards [h4.eventuallyEq_nhds] with z hz
      rw [hz.deriv_eq]
    rw [recExpr, recExpr, h5.deriv_eq]
  have h2 : recExpr k (f : ℝ → ℂ) =ᵐ[petersson k] lioInv k (G : ℝ → ℂ) := by
    rw [EventuallyEq, ae_petersson]
    exact .of_forall fun t => h1 _ (Real.exp_pos t)
  have h3 : MemLp (lioInv k (G : ℝ → ℂ)) 2 (petersson k) := memLp_lioInv k (test_memLp G)
  refine ⟨h3.ae_eq h2.symm, ?_⟩
  rw [liouville_normal_form, lioU_toPet, MemLp.toLp_congr (h3.ae_eq h2.symm) h3 h2, lioU_toLp]
  have h4 : (memLp_lio k h3).toLp (lio k (lioInv k (G : ℝ → ℂ))) = toL2 G := by
    refine (MemLp.toLp_eq_toLp_iff _ (test_memLp G)).2 ?_
    rw [lio_lioInv]
  rw [h4]
  have h5 : (toL2 (testLio k f), toL2 G) ∈ (schroedingerMin (V0 k)).graph :=
    (mem_opOf toL2_injective).2 ⟨_, rfl, rfl⟩
  have h6 : schroedingerMin (V0 k) ≤ schroedinger (V0 k) := by
    have h7 := schroedingerMin_le ((k - 1) / 2)
    rw [friedrichs_firstOrder] at h7
    have e : ((k - 1) / 2) ^ 2 = V0 k := by rw [V0]; ring
    rwa [e] at h7
  exact le_graph_of_le h6 h5

end MeasureDeformation
