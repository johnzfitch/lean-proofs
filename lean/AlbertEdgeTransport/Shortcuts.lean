/-
Appendix A.1 of "Exactly Three Channels Generate F₄-Equivariant Pair Transport": Proposition A.1 (1)
to (4), the exact shortcuts.

Parts (1) and (2) are proved in the paper on the Gibbs chart for every Euclidean Jordan algebra;
here they are derived for `J` from the library `GibbsChart` of that paper with the identifications
of `JordanInstance.lean`. The product of the singular values in (2) is computed here, in the metric
`⟨A, B⟩ = tr_J(A* B)` on the operators, from an orthonormal basis of `E_off` adapted to the frame.
Part (4) is Proposition 2.14, which is proved in the library `AlbertPairChannels`.
-/
import AlbertEdgeTransport.JordanInstance
import AlbertPairChannels.ConeExp
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.SpecialFunctions.Artanh

namespace AlbertEdgeTransport

open AlbertPairChannels AlbertPairChannels.J
open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X tr
open Finset Module
open LinearMap (adjoint)
open scoped RealInnerProductSpace Topology

/-! ### The Peirce spaces of a pair of the frame -/

/-- The Peirce space `J_ij` of a frame: `c_i ∘ x = x/2` and `c_j ∘ x = x/2`. -/
noncomputable def Jij (c : Fin 3 → J) (i j : Fin 3) : Submodule ℝ J := Jh (c i) ⊓ Jh (c j)

lemma mem_Jij {c : Fin 3 → J} {i j : Fin 3} {x : J} :
    x ∈ Jij c i j ↔ c i * x = (1 / 2 : ℝ) • x ∧ c j * x = (1 / 2 : ℝ) • x := by
  rw [Jij, Submodule.mem_inf, mem_Jh, mem_Jh]

/-- The pairs `i < j` of indices. -/
abbrev Pr3 : Type := GibbsChart.Pair (Fin 3)

variable {c : Fin 3 → J} (hc : IsFrame c)

lemma frameOf_blk (i j : Fin 3) : (frameOf hc).blk i j = Jij c i j :=
  Submodule.ext fun _ => GibbsChart.Frame.mem_blk.trans mem_Jij.symm

include hc in
/-- The Peirce spaces `J_ij` have dimension eight. -/
theorem finrank_Jij {i j : Fin 3} (hij : i ≠ j) : finrank ℝ (Jij c i j) = 8 := by
  obtain ⟨g, hg, -⟩ := frame_diag hc
  have h1 : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ l, l ≠ k → l = i ∨ l = j := by decide
  obtain ⟨k, hki, hkj, hk⟩ := h1 i j hij
  have h2 : Jij E i j = Oc k := by
    refine Submodule.ext fun x => ⟨fun h => ?_, fun h => mem_Jij.2 ⟨?_, ?_⟩⟩
    · obtain ⟨h3, h4⟩ := mem_Jij.1 h
      have key : ∀ m, E m * x = (1 / 2 : ℝ) • x → (∀ l, x.dg l = 0) ∧ x.en m = 0 := fun m hm => by
        refine ⟨fun l => ?_, ?_⟩
        · have h5 := congrArg (fun y => y.dg l) hm
          simp only [dg_E_mul, J.dg_smul] at h5
          split_ifs at h5 <;> linarith
        · have h5 := congrArg (fun y => y.en m) hm
          simp only [en_E_mul, J.en_smul, ite_true] at h5
          exact (smul_eq_zero.1 h5.symm).resolve_left (by norm_num)
      refine ⟨x.en k, J.ext (fun l => ?_) fun l => ?_⟩
      · rw [cellL_apply, dg_cell, (key i h3).1]
      · rw [cellL_apply, en_cell]
        split_ifs with h5
        · rw [h5]
        · rcases hk l h5 with rfl | rfl
          · exact (key _ h3).2.symm
          · exact (key _ h4).2.symm
    · rw [E_mul_Oc h, ite_eq_right hki.symm]
    · rw [E_mul_Oc h, ite_eq_right hkj.symm]
  rw [finrank_transport g (A := Jij c i j) (B := Jij E i j) fun x => by
    rw [mem_Jij, mem_Jij, ← hg, ← hg, ← F4.map_mul, ← F4.map_mul, ← F4.map_smul]
    exact and_congr ⟨fun h => F4.injective g h, fun h => by rw [h]⟩
      ⟨fun h => F4.injective g h, fun h => by rw [h]⟩, h2, finrank_Oc]

/-! ### Proposition A.1 (1) -/

/-- The Gibbs chart `Γ_J(x) = exp_J(x) / tr exp_J(x)`. -/
noncomputable def gam (x : J) : J := (tr (expJ x))⁻¹ • expJ x

lemma gam_eq : (GibbsChart.gibbs : J → J) = gam := funext fun x => by
  rw [GibbsChart.gibbs, GibbsChart.normalize, jexp_eq, jtr]; rfl

/-- The derivative of the Gibbs chart maps `J` to the traceless elements. -/
lemma tr_fderiv_gam (x h : J) : tr (fderiv ℝ gam x h) = 0 := by
  rw [← jtr, ← gam_eq]; exact GibbsChart.tr_fderiv_gibbs x h

/-- The restriction of the derivative of the Gibbs chart to `J° = V`. -/
noncomputable def gamD (x : J) : V →ₗ[ℝ] V :=
  (fderiv ℝ gam x).toLinearMap.restrict fun h _ => mem_V.2 (tr_fderiv_gam x h)

/-- The logarithmic mean `L(u, v) = (u - v)/(log u - log v)`, with `L(u, u) = u`. -/
noncomputable def logMean (u v : ℝ) : ℝ :=
  if u = v then u else (u - v) / (Real.log u - Real.log v)

lemma univ_pr3 : (univ : Finset Pr3) =
    {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by decide

lemma prod_pr3 (f : Pr3 → ℝ) : ∏ p : Pr3, f p =
    f ⟨(0, 1), by decide⟩ * f ⟨(0, 2), by decide⟩ * f ⟨(1, 2), by decide⟩ := by
  rw [univ_pr3, prod_insert (by decide), prod_insert (by decide), prod_singleton, ← mul_assoc]

lemma sum_pair3 {M : Type*} [AddCommMonoid M] (f : Fin 3 → Fin 3 → M) :
    ∑ p : Pr3, f p.1.1 p.1.2 = f 0 1 + f 0 2 + f 1 2 := by
  rw [univ_pr3, sum_insert (by decide), sum_insert (by decide), sum_singleton, ← add_assoc]

lemma prod_pair3 (f : Fin 3 → Fin 3 → ℝ) : ∏ p : Pr3, f p.1.1 p.1.2 = f 0 1 * f 0 2 * f 1 2 :=
  prod_pr3 fun p => f p.1.1 p.1.2

include hc in
/-- **Proposition A.1 (1)**, the Jacobian of the Gibbs chart: for a Jordan frame `c`,
`x = ∑ λ_i c_i` and `w_i = e^{λ_i} / ∑_k e^{λ_k}`, the derivative of `Γ_J` at `x`, restricted to the
traceless elements, has the determinant
`3 w₁ w₂ w₃ [L(w₁, w₂) L(w₁, w₃) L(w₂, w₃)]⁸`. -/
theorem gibbs_chart_jacobian (l w : Fin 3 → ℝ)
    (hw : ∀ i, w i = Real.exp (l i) / ∑ k, Real.exp (l k)) :
    LinearMap.det (gamD (∑ i, l i • c i)) =
      3 * (w 0 * w 1 * w 2) *
        (logMean (w 0) (w 1) * logMean (w 0) (w 2) * logMean (w 1) (w 2)) ^ 8 := by
  have hw' : GibbsChart.weights l = w := funext fun i => (hw i).symm
  have h := GibbsChart.gibbs_jacobian (frameOf hc) l
  rw [hw', jrank, Fin.prod_univ_three, frameOf_diag] at h
  have hJ : GibbsChart.J0 J = V := Submodule.ext fun x => by
    rw [GibbsChart.mem_J0, mem_V, jtr]
  have h1 : LinearMap.det (gamD (∑ i, l i • c i)) =
      LinearMap.det (GibbsChart.gibbsDeriv0 (∑ i, l i • c i)) := by
    rw [← LinearMap.det_conj _ (LinearEquiv.ofEq _ _ hJ)]
    congr 1
    refine LinearMap.ext fun x => Subtype.ext ?_
    change fderiv ℝ gam _ (x : J) = fderiv ℝ GibbsChart.gibbs _ (x : J)
    rw [gam_eq]
  rw [h1, h]
  have h2 : ∀ p : Pr3, GibbsChart.Lm (w p.1.1) (w p.1.2) ^
      finrank ℝ ((frameOf hc).blk p.1.1 p.1.2) = logMean (w p.1.1) (w p.1.2) ^ 8 := fun p => by
    rw [frameOf_blk, finrank_Jij hc p.ne]; rfl
  rw [prod_congr rfl fun p _ => h2 p, prod_pair3 fun i j => logMean (w i) (w j) ^ 8]
  push_cast
  ring

/-! ### Proposition A.1 (2) -/

/-- The derivative of `q ↦ 𝒰(q, K)` at the unit. -/
noncomputable def dUc (K : J) : J →L[ℝ] J →L[ℝ] J := fderiv ℝ (fun q => F4.toCLM (Uc q K)) 1

/-- The gain `α = ½ tanh((log a - log b)/4)`. -/
noncomputable def gain (a b : ℝ) : ℝ := 1 / 2 * Real.tanh ((Real.log a - Real.log b) / 4)

lemma dUc_eventually {K : J} (hK : K ∈ Om) :
    (fun q => GibbsChart.UL q K) =ᶠ[𝓝 1] fun q => F4.toCLM (Uc q K) := by
  filter_upwards [isOpen_Om.mem_nhds one_mem_Om] with q hq
  exact ContinuousLinearMap.ext fun x => transporter_eq hq hK x

lemma dUc_eq {K : J} (hK : K ∈ Om) : dUc K = GibbsChart.Ac K := (dUc_eventually hK).fderiv_eq.symm

lemma hasFDerivAt_dUc {K : J} (hK : K ∈ Om) :
    HasFDerivAt (fun q => F4.toCLM (Uc q K)) (dUc K) 1 := by
  rw [dUc_eq hK]
  exact (GibbsChart.hasFDerivAt_UL (by rw [jocone]; exact hK)).congr_of_eventuallyEq
    (dUc_eventually hK).symm

lemma gain_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : GibbsChart.contrast a b = gain a b :=
  GibbsChart.contrast_eq_tanh ha hb

section polar

variable {k : Fin 3 → ℝ} (hk : ∀ i, 0 < k i)

include hc hk in
lemma sum_mem_Om : ∑ i, k i • c i ∈ Om := (mem_Om_frame hc k).2 hk

include hc hk in
/-- **Proposition A.1 (2)**, the derivative of the polar factor at the unit: for a Jordan frame `c`,
`K = ∑ κ_i c_i` with `κ_i > 0` and `h = ∑_{i<j} h_ij` with `h_ij ∈ J_ij`, the function
`q ↦ 𝒰(q, K)` is differentiable at `e`, and its derivative is `∑_{i<j} 4 [L_{z_ij}, L_{c_i}]` with
`z_ij = α_ij h_ij`, `α_ij = ½ tanh((log κ_i - log κ_j)/4)`. The diagonal directions contribute
zero. -/
theorem polar_derivative_unit :
    HasFDerivAt (fun q => F4.toCLM (Uc q (∑ i, k i • c i))) (dUc (∑ i, k i • c i)) 1 ∧
    (∀ a : Fin 3 → ℝ, dUc (∑ i, k i • c i) (∑ i, a i • c i) = 0) ∧
    ∀ h : Fin 3 → Fin 3 → J, (∀ i j, i < j → h i j ∈ Jij c i j) →
      dUc (∑ i, k i • c i) (h 0 1 + h 0 2 + h 1 2) =
        (4 : ℝ) • toC (br (gain (k 0) (k 1) • h 0 1) (c 0)) +
        (4 : ℝ) • toC (br (gain (k 0) (k 2) • h 0 2) (c 0)) +
        (4 : ℝ) • toC (br (gain (k 1) (k 2) • h 1 2) (c 1)) := by
  have hK := sum_mem_Om hc hk
  refine ⟨hasFDerivAt_dUc hK, fun a => ?_, fun h hh => ?_⟩
  · rw [dUc_eq hK, ← frameOf_diag hc, ← frameOf_diag hc]
    exact GibbsChart.Ac_diag _ hk a
  · have key : ∀ p : Pr3, dUc (∑ i, k i • c i) (h p.1.1 p.1.2) =
        (4 : ℝ) • toC (br (gain (k p.1.1) (k p.1.2) • h p.1.1 p.1.2) (c p.1.1)) := fun p => by
      have h1 := GibbsChart.Ac_blk (frameOf hc) hk p (h := h p.1.1 p.1.2) (by
        rw [frameOf_blk]; exact hh _ _ p.2)
      rw [gain_eq (hk _) (hk _), frameOf_diag, ← dUc_eq hK] at h1
      exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun h1 x
    rw [map_add, map_add]
    exact congrArg₂ _ (congrArg₂ _ (key ⟨(0, 1), by decide⟩) (key ⟨(0, 2), by decide⟩))
      (key ⟨(1, 2), by decide⟩)

include hc in
lemma mem_Eoff_inner {h : J} : h ∈ Eoff c ↔ ∀ a, ⟪h, c a⟫ = 0 := by
  rw [mem_Eoff]
  refine forall_congr' fun a => ?_
  rw [peirce1_eq (hc.prim a), smul_eq_zero]
  exact or_iff_left (hc.prim a).2.1

lemma inner_blk_ne {p q : Pr3} (h : p ≠ q) {x y : J} (hx : x ∈ (frameOf hc).blk p.1.1 p.1.2)
    (hy : y ∈ (frameOf hc).blk q.1.1 q.1.2) : ⟪x, y⟫ = 0 := by
  refine (frameOf hc).inner_blk_blk p.ne q.ne ?_ ?_ hx hy
  · exact fun h' => h (Subtype.ext (Prod.ext h'.1 h'.2))
  · rintro ⟨h1, h2⟩
    have h3 := p.2
    rw [h1, h2] at h3
    exact absurd h3 q.2.not_gt

/-- The sum of the components in the Peirce spaces `J_ij`, as an isomorphism onto `E_off`. -/
noncomputable def offEquiv : (frameOf hc).Blocks ≃ₗ[ℝ] Eoff c :=
  LinearEquiv.ofBijective ((frameOf hc).offDiag.codRestrict (Eoff c) fun z => by
    rw [mem_Eoff_inner hc, GibbsChart.Frame.offDiag_apply]
    intro a
    rw [_root_.sum_inner]
    refine sum_eq_zero fun p _ => ?_
    rw [real_inner_comm]
    exact (frameOf hc).inner_c_blk p.ne a (z p).2) (by
    constructor
    · intro z z' h
      have h1 : (frameOf hc).coord (0, z) = (frameOf hc).coord (0, z') := by
        change (frameOf hc).diag 0 + _ = (frameOf hc).diag 0 + _
        congr 1
        exact congrArg Subtype.val h
      exact (Prod.ext_iff.1 ((frameOf hc).coord.injective h1)).2
    · rintro ⟨h, hh⟩
      obtain ⟨⟨a, z⟩, rfl⟩ := (frameOf hc).coord.surjective h
      refine ⟨z, Subtype.ext ?_⟩
      change ∑ p, (z p : J) = (frameOf hc).diag a + ∑ p, (z p : J)
      have h1 : a = 0 := by
        funext i
        have h2 := (mem_Eoff_inner hc).1 hh i
        change ⟪(frameOf hc).diag a + ∑ p, (z p : J), (frameOf hc).c i⟫ = 0 at h2
        rw [inner_add_left, (frameOf hc).inner_diag_c, _root_.sum_inner,
          sum_eq_zero fun p _ => by
            rw [real_inner_comm]; exact (frameOf hc).inner_c_blk p.ne i (z p).2, add_zero] at h2
        exact h2
      rw [h1, frameOf_diag]
      simp)

lemma coe_offEquiv (z : (frameOf hc).Blocks) : (offEquiv hc z : J) = ∑ p, (z p : J) := rfl

include hc in
/-- `E_off` has dimension 24. -/
lemma finrank_Eoff : finrank ℝ (Eoff c) = 24 := by
  rw [← (offEquiv hc).finrank_eq, (frameOf hc).finrank_blocks, finrank_J, Fintype.card_fin]

lemma dUc_offEquiv (hk : ∀ i, 0 < k i) (z : (frameOf hc).Blocks) :
    dUc (∑ i, k i • c i) (offEquiv hc z) = GibbsChart.AcBlk (frameOf hc) k z := by
  rw [dUc_eq (sum_mem_Om hc hk), GibbsChart.AcBlk_apply, frameOf_diag]; rfl

include hc hk in
lemma map_dUc_Eoff : (Eoff c).map (dUc (∑ i, k i • c i)).toLinearMap =
    LinearMap.range (GibbsChart.AcBlk (frameOf hc) k) := by
  refine Submodule.ext fun A => ⟨?_, ?_⟩
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨z, hz⟩ := (offEquiv hc).surjective ⟨h, hh⟩
    exact ⟨z, by rw [← dUc_offEquiv hc hk, hz]; rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨offEquiv hc z, (offEquiv hc z).2, dUc_offEquiv hc hk z⟩

include hc hk in
lemma range_dUc : (Eoff c).map (dUc (∑ i, k i • c i)).toLinearMap =
    LinearMap.range (dUc (∑ i, k i • c i)).toLinearMap := by
  refine le_antisymm LinearMap.map_le_range ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨⟨a, z⟩, rfl⟩ := (frameOf hc).coord.surjective x
  refine ⟨offEquiv hc z, (offEquiv hc z).2, ?_⟩
  change dUc _ (offEquiv hc z : J) = dUc _ ((frameOf hc).diag a + (offEquiv hc z : J))
  rw [map_add, frameOf_diag, (polar_derivative_unit hc hk).2.1, zero_add]

/-- The number of the pairs `i < j` with `κ_i ≠ κ_j`. -/
lemma card_pairs (k : Fin 3 → ℝ) : (univ.filter fun p : Pr3 => k p.1.1 ≠ k p.1.2).card =
    (if k 0 ≠ k 1 then 1 else 0) + (if k 0 ≠ k 2 then 1 else 0) +
      if k 1 ≠ k 2 then 1 else 0 := by
  rw [card_filter]
  exact sum_pair3 fun i j => if k i ≠ k j then 1 else 0

include hc hk in
/-- **Proposition A.1 (2)**, the kernel and the rank. On `E_off` the kernel of the derivative is the
sum of the `J_ij` with `κ_i = κ_j`. The rank is `8 #{ij : κ_i ≠ κ_j}`; it is `0` if all three
eigenvalues are equal, `16` for exactly one repeat and `24` for three distinct eigenvalues, and it
has no other value. -/
theorem polar_kernel_rank :
    LinearMap.ker (dUc (∑ i, k i • c i)).toLinearMap ⊓ Eoff c =
      ⨆ p : {p : Pr3 // k p.1.1 = k p.1.2}, Jij c p.1.1.1 p.1.1.2 ∧
    (Eoff c).map (dUc (∑ i, k i • c i)).toLinearMap =
      LinearMap.range (dUc (∑ i, k i • c i)).toLinearMap ∧
    finrank ℝ (LinearMap.range (dUc (∑ i, k i • c i)).toLinearMap) =
      8 * (univ.filter fun p : Pr3 => k p.1.1 ≠ k p.1.2).card ∧
    (k 0 = k 1 → k 1 = k 2 →
      finrank ℝ (LinearMap.range (dUc (∑ i, k i • c i)).toLinearMap) = 0) ∧
    ((∃ i j l : Fin 3, i ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k i = k j ∧ k l ≠ k i) →
      finrank ℝ (LinearMap.range (dUc (∑ i, k i • c i)).toLinearMap) = 16) ∧
    (Function.Injective k →
      finrank ℝ (LinearMap.range (dUc (∑ i, k i • c i)).toLinearMap) = 24) ∧
    finrank ℝ (LinearMap.range (dUc (∑ i, k i • c i)).toLinearMap) ∈ ({0, 16, 24} : Set ℕ) := by
  have h1 : finrank ℝ (LinearMap.range (dUc (∑ i, k i • c i)).toLinearMap) =
      8 * (univ.filter fun p : Pr3 => k p.1.1 ≠ k p.1.2).card := by
    rw [← range_dUc hc hk, map_dUc_Eoff hc hk, GibbsChart.finrank_AcBlk _ hk,
      sum_congr rfl fun p _ => by rw [frameOf_blk, finrank_Jij hc p.ne], sum_const, smul_eq_mul,
      mul_comm]
  refine ⟨le_antisymm ?_ ?_, range_dUc hc hk, h1, ?_, ?_, ?_, ?_⟩
  · rintro h ⟨h2, h3⟩
    obtain ⟨z, hz⟩ := (offEquiv hc).surjective ⟨h, h3⟩
    have h4 : (offEquiv hc z : J) = h := congrArg Subtype.val hz
    have h5 : dUc (∑ i, k i • c i) h = 0 := h2
    rw [← h4, dUc_offEquiv hc hk, GibbsChart.AcBlk_eq_zero _ hk] at h5
    rw [← h4, coe_offEquiv]
    refine Submodule.sum_mem _ fun p _ => ?_
    by_cases hp : k p.1.1 = k p.1.2
    · refine Submodule.mem_iSup_of_mem (⟨p, hp⟩ : {p : Pr3 // k p.1.1 = k p.1.2}) ?_
      rw [← frameOf_blk hc]; exact (z p).2
    · rw [h5 p hp]; exact Submodule.zero_mem _
  · refine iSup_le fun ⟨p, hp⟩ x hx => ?_
    rw [← frameOf_blk hc] at hx
    have h2 : (offEquiv hc (Pi.single p ⟨x, hx⟩) : J) = x := by
      rw [coe_offEquiv, sum_eq_single p]
      · rw [Pi.single_eq_same]
      · intro q _ hq
        rw [Pi.single_eq_of_ne hq]; rfl
      · simp
    rw [← h2]
    refine ⟨?_, (offEquiv hc _).2⟩
    change dUc (∑ i, k i • c i) _ = 0
    rw [dUc_offEquiv hc hk, GibbsChart.AcBlk_eq_zero _ hk]
    intro q hq
    exact Pi.single_eq_of_ne (fun h => hq (by rw [h]; exact hp)) _
  · intro h2 h3
    rw [h1, card_pairs, h2, h3]; simp
  · rintro ⟨i, j, l, h2, h3, h4, h5, h6⟩
    rw [h1, card_pairs]
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all [eq_comm]
  · intro h2
    rw [h1, card_pairs, ite_eq_left (h2.ne (by decide)), ite_eq_left (h2.ne (by decide)),
      ite_eq_left (h2.ne (by decide))]
  · rw [h1, card_pairs]
    by_cases h2 : k 0 = k 1 <;> by_cases h3 : k 0 = k 2 <;> by_cases h4 : k 1 = k 2 <;> simp_all

/-! ### The singular values -/

/-- An operator `A` on `J` as the tuple `(A b_i)` for an orthonormal basis `b` of `J`. The inner
product of the tuples is the invariant metric `⟨A, B⟩ = tr_J(A* B)` on the operators. -/
noncomputable def hsMap : (J →L[ℝ] J) →ₗ[ℝ] PiLp 2 fun _ : Fin (finrank ℝ J) => J where
  toFun A := WithLp.toLp 2 fun i => A (stdOrthonormalBasis ℝ J i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma inner_hsMap (A B : J →L[ℝ] J) :
    ⟪hsMap A, hsMap B⟫ = LinearMap.trace ℝ J (adjoint A.toLinearMap ∘ₗ B.toLinearMap) := by
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ J), PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  rfl

/-- The derivative `D_q 𝒰(e, K)` on `E_off`, with values in the operators with the metric
`tr_J(A* B)`. -/
noncomputable def polarOff (c : Fin 3 → J) (K : J) :
    Eoff c →ₗ[ℝ] PiLp 2 fun _ : Fin (finrank ℝ J) => J :=
  hsMap ∘ₗ (dUc K).toLinearMap ∘ₗ (Eoff c).subtype

include hc hk in
/-- The metric of the derivative on the Peirce components: `∑_{i<j} 3 tanh² ⟨h_ij, h'_ij⟩`. -/
lemma inner_polarOff (z z' : (frameOf hc).Blocks) :
    ⟪polarOff c (∑ i, k i • c i) (offEquiv hc z), polarOff c (∑ i, k i • c i) (offEquiv hc z')⟫ =
      ∑ p : Pr3, 3 * Real.tanh ((Real.log (k p.1.1) - Real.log (k p.1.2)) / 4) ^ 2 *
        ⟪(z p : J), (z' p : J)⟫ := by
  change ⟪hsMap (dUc _ (offEquiv hc z : J)), hsMap (dUc _ (offEquiv hc z' : J))⟫ = _
  rw [inner_hsMap, dUc_offEquiv hc hk, dUc_offEquiv hc hk]
  obtain ⟨w, hw⟩ : ∃ w, w = (frameOf hc).filter k z := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = (frameOf hc).filter k z' := ⟨_, rfl⟩
  have e1 : (GibbsChart.AcBlk (frameOf hc) k z).toLinearMap = (frameOf hc).tanDer w := by
    rw [hw]; exact GibbsChart.contrast_filter (frameOf hc) hk z
  have e2 : (GibbsChart.AcBlk (frameOf hc) k z').toLinearMap = (frameOf hc).tanDer w' := by
    rw [hw']; exact GibbsChart.contrast_filter (frameOf hc) hk z'
  have hD : (frameOf hc).tanDer w ∈ DerJ := (frameOf hc).tanDer_mem _
  rw [e1, e2, DerJ.adjoint hD]
  have e3 : (frameOf hc).tanDer w' = ∑ p : Pr3, (4 : ℝ) • br (w' p : J) (c p.1.1) := rfl
  have e6 : (frameOf hc).tanDer w ∘ₗ ∑ p : Pr3, (4 : ℝ) • br (w' p : J) (c p.1.1) =
      ∑ p : Pr3, (frameOf hc).tanDer w ∘ₗ ((4 : ℝ) • br (w' p : J) (c p.1.1)) :=
    Finset.mul_sum _ _ _
  rw [e3, LinearMap.neg_comp, map_neg, e6, map_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun p _ => ?_
  have e4 : (frameOf hc).tanDer w (c p.1.1) = (frameOf hc).tangent w p.1.1 :=
    (frameOf hc).tanDer_c _ _
  have e5 : ⟪(w' p : J), (frameOf hc).tangent w p.1.1⟫ = ⟪(w' p : J), w p⟫ := by
    change ⟪(w' p : J), ∑ q : Pr3, ((if p.1.1 = q.1.1 then (1 : ℝ) else 0) -
      if p.1.1 = q.1.2 then 1 else 0) • (w q : J)⟫ = _
    rw [inner_sum, sum_eq_single p]
    · rw [ite_eq_left rfl, ite_eq_right p.ne, sub_zero, one_smul]
    · intro q _ hq
      rw [inner_smul_right, inner_blk_ne hc hq.symm (w' p).2 (w q).2, mul_zero]
    · simp
  rw [LinearMap.comp_smul, map_smul, trace_der_br hD, DerJ.inner_left hD, e4, e5, hw, hw',
    GibbsChart.Frame.filter_apply, GibbsChart.Frame.filter_apply, gain_eq (hk _) (hk _),
    inner_smul_left, inner_smul_right, gain, real_inner_comm (z p : J)]
  simp only [smul_eq_mul, RCLike.conj_to_real]
  ring

/-- **Proposition A.1 (2)**, the singular values: there is an orthonormal basis `b` of `E_off`, with
eight elements in every `J_ij`, that the derivative carries to pairwise orthogonal operators, of the
squared norm `3 tanh²((log κ_i - log κ_j)/4)` for the elements in `J_ij`. So the derivative acts by
three scalar gains on three eight-dimensional blocks. -/
theorem polar_singular_vectors (hc : IsFrame c) (hk : ∀ i, 0 < k i) :
    ∃ b : OrthonormalBasis (Pr3 × Fin 8) ℝ (Eoff c), (∀ x, (b x : J) ∈ Jij c x.1.1.1 x.1.1.2) ∧
      ∀ x y, LinearMap.trace ℝ J (adjoint (dUc (∑ i, k i • c i) (b x)).toLinearMap ∘ₗ
        (dUc (∑ i, k i • c i) (b y)).toLinearMap) =
        if x = y then
          (√3 * |Real.tanh ((Real.log (k x.1.1.1) - Real.log (k x.1.1.2)) / 4)|) ^ 2
        else 0 := by
  classical
  let F := frameOf hc
  let b0 : ∀ p : Pr3, OrthonormalBasis (Fin 8) ℝ (F.blk p.1.1 p.1.2) := fun p =>
    (stdOrthonormalBasis ℝ _).reindex (finCongr (by
      rw [frameOf_blk, finrank_Jij hc p.ne]))
  let v : Pr3 × Fin 8 → Eoff c := fun x => offEquiv hc (Pi.single x.1 (b0 x.1 x.2))
  have hv : ∀ x, (v x : J) = b0 x.1 x.2 := fun x => by
    rw [coe_offEquiv, sum_eq_single x.1]
    · rw [Pi.single_eq_same]
    · intro q _ hq
      rw [Pi.single_eq_of_ne hq]; rfl
    · simp
  have hin : ∀ x y, ⟪(v x : J), v y⟫ = if x = y then 1 else 0 := by
    rintro ⟨p, i⟩ ⟨q, j⟩
    rw [hv, hv]
    by_cases hpq : p = q
    · subst hpq
      have h1 := orthonormal_iff_ite.1 (b0 p).orthonormal i j
      change ⟪(b0 p i : J), b0 p j⟫ = _ at h1
      rw [h1]
      simp
    · rw [inner_blk_ne hc hpq (b0 p i).2 (b0 q j).2, ite_eq_right (by simp [hpq])]
  have ho : Orthonormal ℝ v := orthonormal_iff_ite.2 hin
  have hcard : Fintype.card (Pr3 × Fin 8) = finrank ℝ (Eoff c) := by
    rw [finrank_Eoff hc, Fintype.card_prod, Fintype.card_fin]; decide
  have : Nonempty (Pr3 × Fin 8) := ⟨⟨(0, 1), by decide⟩, 0⟩
  let b := (basisOfOrthonormalOfCardEqFinrank ho hcard).toOrthonormalBasis (by
    rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact ho)
  have hb : ∀ x, b x = v x := fun x => by
    rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  refine ⟨b, fun x => ?_, fun x y => ?_⟩
  · rw [hb, hv, ← frameOf_blk hc]; exact (b0 x.1 x.2).2
  · rw [hb, hb, ← inner_hsMap]
    refine (inner_polarOff hc hk _ _).trans ?_
    obtain ⟨p, i⟩ := x
    obtain ⟨q, j⟩ := y
    rw [sum_eq_single p]
    · rw [Pi.single_eq_same]
      by_cases hpq : q = p
      · subst hpq
        have h1 := orthonormal_iff_ite.1 (b0 q).orthonormal i j
        change ⟪(b0 q i : J), b0 q j⟫ = _ at h1
        rw [Pi.single_eq_same, h1, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
        by_cases hij : i = j
        · rw [ite_eq_left hij, ite_eq_left (by rw [hij]), mul_one]
        · rw [ite_eq_right hij, ite_eq_right (by simp [hij]), mul_zero]
      · rw [Pi.single_eq_of_ne (Ne.symm hpq), ite_eq_right (by simp [Ne.symm hpq])]
        change _ * ⟪_, (0 : J)⟫ = 0
        rw [inner_zero_right, mul_zero]
    · intro l _ hl
      rw [Pi.single_eq_of_ne hl]
      change _ * ⟪(0 : J), _⟫ = 0
      rw [inner_zero_left, mul_zero]
    · simp

/-- **Proposition A.1 (2)**, the product of the singular values: with the metric `tr_J(A* B)` on the
operators and the trace form on `E_off`, the product of the 24 singular values of `D_q 𝒰(e, K)` on
`E_off` is `3¹² ∏_{i<j} |tanh((log κ_i - log κ_j)/4)|⁸`. For distinct eigenvalues all of them are
positive. -/
theorem polar_jacobian (hc : IsFrame c) (hk : ∀ i, 0 < k i) :
    ∏ i ∈ range 24, (polarOff c (∑ i, k i • c i)).singularValues i =
      3 ^ 12 * ∏ p : Pr3, |Real.tanh ((Real.log (k p.1.1) - Real.log (k p.1.2)) / 4)| ^ 8 ∧
    (Function.Injective k →
      ∀ i < 24, 0 < (polarOff c (∑ i, k i • c i)).singularValues i) := by
  classical
  obtain ⟨b, -, hb⟩ := polar_singular_vectors hc hk
  obtain ⟨T, hT⟩ : ∃ T, T = polarOff c (∑ i, k i • c i) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Pr3 → ℝ, t = fun p =>
    |Real.tanh ((Real.log (k p.1.1) - Real.log (k p.1.2)) / 4)| := ⟨_, rfl⟩
  have ht0 : ∀ p, 0 ≤ t p := fun p => by rw [ht]; exact abs_nonneg _
  have h1 : Matrix.gram ℝ (fun x => T (b x)) =
      Matrix.diagonal fun x : Pr3 × Fin 8 => (√3 * t x.1) ^ 2 := by
    ext x y
    rw [Matrix.gram_apply, Matrix.diagonal_apply, hT, ht]
    refine Eq.trans ?_ (hb x y)
    exact inner_hsMap _ _
  have h2 : T.normDet ^ 2 = (3 ^ 12 * ∏ p : Pr3, t p ^ 8) ^ 2 := by
    have h3 := LinearMap.normDet_sq_eq_det_gram T b
    rw [h1, Matrix.det_diagonal, Fintype.prod_prod_type] at h3
    refine Eq.trans h3 ?_
    simp only [prod_const, card_univ, Fintype.card_fin]
    rw [prod_pr3, prod_pr3]
    simp only [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    ring
  have h3 : T.normDet = 3 ^ 12 * ∏ p : Pr3, t p ^ 8 :=
    (sq_eq_sq₀ T.normDet_nonneg (mul_nonneg (by norm_num)
      (prod_nonneg fun p _ => pow_nonneg (ht0 p) 8))).1 h2
  refine ⟨?_, fun hi => ?_⟩
  · have h4 := T.normDet_eq_prod_singularValues
    rw [finrank_Eoff hc, h3] at h4
    rw [← hT, ← h4, ht]
  · have h4 : T.normDet ≠ 0 := by
      rw [h3]
      refine mul_ne_zero (by norm_num) (prod_ne_zero_iff.2 fun p _ => pow_ne_zero _ ?_)
      rw [ht]
      refine abs_ne_zero.2 fun h => ?_
      have h6 := Real.tanh_injective (h.trans Real.tanh_zero.symm)
      have h7 : Real.log (k p.1.1) = Real.log (k p.1.2) := by linarith
      exact p.ne (hi (Real.log_injOn_pos (hk _) (hk _) h7))
    have h5 := (T.normDet_ne_zero_tfae.out 1 5).1 h4
    rw [LinearMap.injective_iff_forall_lt_finrank_singularValues_pos, finrank_Eoff hc] at h5
    rw [← hT]; exact h5

end polar

/-- The function `tanh y / y`, with the value one at zero. -/
noncomputable def tanhc (y : ℝ) : ℝ := dslope Real.tanh 0 y

lemma hasDerivAt_tanh_zero : HasDerivAt Real.tanh 1 0 := by
  have h := (Real.hasDerivAt_sinh 0).fun_div (Real.hasDerivAt_cosh 0) (Real.cosh_pos 0).ne'
  have h1 : (fun y => Real.sinh y / Real.cosh y) = Real.tanh :=
    funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
  rw [h1] at h
  simpa using h

lemma tanh_eq_mul (y : ℝ) : Real.tanh y = y * tanhc y := by
  have h := sub_smul_dslope Real.tanh 0 y
  rw [sub_zero, Real.tanh_zero, sub_zero] at h
  exact h.symm

/-- `tanh y / y` is continuous with the value one at zero, and it lies in `(0, 1)` for `y ≠ 0`. -/
lemma tanhc_props : Continuous tanhc ∧ tanhc 0 = 1 ∧ ∀ y, y ≠ 0 → 0 < tanhc y ∧ tanhc y < 1 := by
  have hc : Continuous Real.tanh := by
    have h1 : (fun y => Real.sinh y / Real.cosh y) = Real.tanh :=
      funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
    rw [← h1]
    exact Real.continuous_sinh.div Real.continuous_cosh fun y => (Real.cosh_pos y).ne'
  have hpos : ∀ y, 0 < y → 0 < tanhc y ∧ tanhc y < 1 := fun y hy => by
    have h1 : tanhc y = Real.sinh y / Real.cosh y / y := by
      rw [← Real.tanh_eq_sinh_div_cosh, tanh_eq_mul, mul_div_cancel_left₀ _ hy.ne']
    have h2 : Real.sinh y < Real.cosh y * y := by
      have h3 : StrictMonoOn (fun x => Real.cosh x * x - Real.sinh x) (Set.Ici 0) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun x hx => ?_
        rw [interior_Ici, Set.mem_Ioi] at hx
        have h4 := ((Real.hasDerivAt_cosh x).mul (hasDerivAt_id x)).sub (Real.hasDerivAt_sinh x)
        have h5 : deriv (fun x => Real.cosh x * x - Real.sinh x) x = Real.sinh x * x := by
          refine Eq.trans h4.deriv ?_
          simp
        rw [h5]
        exact mul_pos (Real.sinh_pos_iff.2 hx) hx
      have h4 := h3 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy.le) hy
      simp only [Real.sinh_zero, mul_zero, sub_zero] at h4
      linarith
    rw [h1]
    refine ⟨div_pos (div_pos (Real.sinh_pos_iff.2 hy) (Real.cosh_pos y)) hy, ?_⟩
    rwa [div_div, div_lt_one (mul_pos (Real.cosh_pos y) hy)]
  refine ⟨continuous_iff_continuousAt.2 fun y => ?_, ?_, fun y hy => ?_⟩
  · by_cases hy : y = 0
    · subst hy
      exact continuousAt_dslope_same.2 hasDerivAt_tanh_zero.differentiableAt
    · exact (continuousAt_dslope_of_ne hy).2 hc.continuousAt
  · exact (dslope_same _ _).trans hasDerivAt_tanh_zero.deriv
  · rcases lt_or_gt_of_ne hy with h | h
    · have h1 : tanhc y = tanhc (-y) := by
        have h2 := tanh_eq_mul (-y)
        rw [Real.tanh_neg, tanh_eq_mul y] at h2
        have h3 : y * (tanhc y - tanhc (-y)) = 0 := by linarith
        exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hy)
      rw [h1]; exact hpos _ (neg_pos.2 h)
    · exact hpos y h

/-- **Proposition A.1 (2)**, the degeneration near a collision, as an identity. With
`J_pol(K) = 3¹² ∏_{i<j} |tanh((log κ_i - log κ_j)/4)|⁸` and the discriminant
`3¹² 4⁻²⁴ |∏_{i<j} (log κ_i - log κ_j)|⁸`,
`J_pol(K) = 3¹² 4⁻²⁴ |∏ (log κ_i - log κ_j)|⁸ ∏_{i<j} φ((log κ_i - log κ_j)/4)⁸`,
where `φ(y) = tanh y / y` is continuous, `φ(0) = 1` and `0 < φ(y) < 1` for `y ≠ 0`
(`tanhc_props`). So the quotient of `J_pol` and the discriminant tends to one where all three
eigenvalues collide. Where only two of them collide it tends to the number
`φ((log κ_i - log κ_l)/4)¹⁶ < 1`, with `κ_l` the third eigenvalue. -/
theorem polar_jacobian_discriminant (k : Fin 3 → ℝ) :
    3 ^ 12 * ∏ p : Pr3, |Real.tanh ((Real.log (k p.1.1) - Real.log (k p.1.2)) / 4)| ^ 8 =
      3 ^ 12 / 4 ^ 24 * |∏ p : Pr3, (Real.log (k p.1.1) - Real.log (k p.1.2))| ^ 8 *
        ∏ p : Pr3, tanhc ((Real.log (k p.1.1) - Real.log (k p.1.2)) / 4) ^ 8 := by
  have e : ∀ x : ℝ, |x| ^ 8 = x ^ 8 := fun x => Even.pow_abs (by decide) x
  simp only [e, prod_pr3, tanh_eq_mul (_ / 4)]
  ring

/-- **Proposition A.1 (2)**, the limits of the quotient of `J_pol` and the discriminant
`3¹² 4⁻²⁴ |∏ (log κ_i - log κ_j)|⁸` along distinct eigenvalues: at every `κ⁰` with positive entries
the limit is `∏_{i<j} φ((log κ⁰_i - log κ⁰_j)/4)⁸`. It is one exactly if the three entries of `κ⁰`
are equal. -/
theorem polar_jacobian_collision {k0 : Fin 3 → ℝ} (h0 : ∀ i, 0 < k0 i) :
    Filter.Tendsto (fun k : Fin 3 → ℝ =>
        (3 ^ 12 * ∏ p : Pr3, |Real.tanh ((Real.log (k p.1.1) - Real.log (k p.1.2)) / 4)| ^ 8) /
          (3 ^ 12 / 4 ^ 24 * |∏ p : Pr3, (Real.log (k p.1.1) - Real.log (k p.1.2))| ^ 8))
      (𝓝[{k | (∀ i, 0 < k i) ∧ Function.Injective k}] k0)
      (𝓝 (∏ p : Pr3, tanhc ((Real.log (k0 p.1.1) - Real.log (k0 p.1.2)) / 4) ^ 8)) ∧
    (∏ p : Pr3, tanhc ((Real.log (k0 p.1.1) - Real.log (k0 p.1.2)) / 4) ^ 8 = 1 ↔
      k0 0 = k0 1 ∧ k0 1 = k0 2) := by
  obtain ⟨hcont, hz, hlt⟩ := tanhc_props
  refine ⟨?_, ?_⟩
  · have h1 : Filter.Tendsto (fun k : Fin 3 → ℝ => ∏ p : Pr3,
        tanhc ((Real.log (k p.1.1) - Real.log (k p.1.2)) / 4) ^ 8) (𝓝 k0)
        (𝓝 (∏ p : Pr3, tanhc ((Real.log (k0 p.1.1) - Real.log (k0 p.1.2)) / 4) ^ 8)) := by
      refine tendsto_finsetProd _ fun p _ => Filter.Tendsto.pow ?_ 8
      refine (hcont.tendsto _).comp (Filter.Tendsto.div_const (Filter.Tendsto.sub ?_ ?_) 4)
      · exact (Real.continuousAt_log (h0 _).ne').tendsto.comp ((continuous_apply _).tendsto k0)
      · exact (Real.continuousAt_log (h0 _).ne').tendsto.comp ((continuous_apply _).tendsto k0)
    refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [polar_jacobian_discriminant, mul_div_cancel_left₀]
    refine mul_ne_zero (by norm_num) (pow_ne_zero _ (abs_ne_zero.2 (prod_ne_zero_iff.2 ?_)))
    intro p _ h
    exact p.ne (hk.2 (Real.log_injOn_pos (hk.1 _) (hk.1 _) (sub_eq_zero.1 h)))
  · have h1 : ∀ y, 0 < tanhc y ∧ tanhc y ≤ 1 := fun y => by
      by_cases hy : y = 0
      · rw [hy, hz]; exact ⟨one_pos, le_rfl⟩
      · exact ⟨(hlt y hy).1, (hlt y hy).2.le⟩
    have h2 : ∀ p ∈ (univ : Finset Pr3), 0 < tanhc ((Real.log (k0 p.1.1) -
        Real.log (k0 p.1.2)) / 4) ^ 8 := fun p _ => pow_pos (h1 _).1 8
    have h3 : ∀ p ∈ (univ : Finset Pr3), tanhc ((Real.log (k0 p.1.1) -
        Real.log (k0 p.1.2)) / 4) ^ 8 ≤ 1 := fun p _ => pow_le_one₀ (h1 _).1.le (h1 _).2
    constructor
    · intro h
      have h4 : ∀ p : Pr3, k0 p.1.1 = k0 p.1.2 := fun p => by
        by_contra hne
        have h5 : tanhc ((Real.log (k0 p.1.1) - Real.log (k0 p.1.2)) / 4) ^ 8 < 1 := by
          refine pow_lt_one₀ (h1 _).1.le (hlt _ fun h6 => hne ?_).2 (by norm_num)
          exact Real.log_injOn_pos (h0 _) (h0 _) (by linarith)
        have h6 := mul_le_of_le_one_right (h2 p (mem_univ p)).le
          (prod_le_one₀ (s := univ.erase p) (fun q hq => (h2 q (mem_univ q)).le)
            fun q hq => h3 q (mem_univ q))
        have h7 := mul_prod_erase univ (fun q : Pr3 => tanhc ((Real.log (k0 q.1.1) -
          Real.log (k0 q.1.2)) / 4) ^ 8) (mem_univ p)
        rw [h7, h] at h6
        exact absurd h6 (not_le.2 h5)
      exact ⟨h4 ⟨(0, 1), by decide⟩, h4 ⟨(1, 2), by decide⟩⟩
    · rintro ⟨h4, h5⟩
      rw [prod_pr3]
      simp only [h4, h5, sub_self, zero_div, hz, one_pow, mul_one]

/-! ### Proposition A.1 (3) and (4) -/

/-- **Proposition A.1 (3)**, the exchange of two idempotents: for a Jordan frame `c`, `i ≠ j` and
`z ∈ J_ij` with `⟨z, z⟩ = 2`, the operator `D = 4 [L_z, L_{c_i}]` is a derivation, and with
`a = c_i - c_j`, `s = c_i + c_j`,
`e^{tD} c_i = s/2 + (cos 2t / 2) a + (sin 2t / 2) z`,
`e^{tD} c_j = s/2 - (cos 2t / 2) a - (sin 2t / 2) z`, and the third idempotent is fixed. So
`e^{(π/2) D}` exchanges `c_i` and `c_j`. -/
theorem rank_two_exchange {c : Fin 3 → J} (hc : IsFrame c) {i j : Fin 3} (hij : i ≠ j) {z : J}
    (hz : z ∈ Jij c i j) (hn : ⟪z, z⟫ = 2) :
    let D : Module.End ℝ J := (4 : ℝ) • br z (c i)
    let s := c i + c j
    let a := c i - c j
    D ∈ DerJ ∧
    (∀ t : ℝ, NormedSpace.exp (t • toC D) (c i) =
      (1 / 2 : ℝ) • s + (Real.cos (2 * t) / 2) • a + (Real.sin (2 * t) / 2) • z) ∧
    (∀ t : ℝ, NormedSpace.exp (t • toC D) (c j) =
      (1 / 2 : ℝ) • s - (Real.cos (2 * t) / 2) • a - (Real.sin (2 * t) / 2) • z) ∧
    (∀ t : ℝ, ∀ l, l ≠ i → l ≠ j → NormedSpace.exp (t • toC D) (c l) = c l) ∧
    NormedSpace.exp ((Real.pi / 2) • toC D) (c i) = c j ∧
    NormedSpace.exp ((Real.pi / 2) • toC D) (c j) = c i := by
  intro D s a
  have hz' : z ∈ (frameOf hc).blk i j := by rw [frameOf_blk]; exact hz
  have hn' : ‖z‖ ^ 2 = 2 := by rw [← real_inner_self_eq_norm_sq, hn]
  have key : ∀ (t : ℝ) (x : J), NormedSpace.exp (t • toC D) x =
      (GibbsChart.expGroup (GibbsChart.frameDer_mem z ((frameOf hc).c i)) t).1 x := fun t x => by
    rw [GibbsChart.expGroup_apply, GibbsChart.opExp_apply]
    rfl
  have hr := fun t => GibbsChart.exchange_rotation (frameOf hc) hij hz' hn' t
  have h1 : ∀ t : ℝ, NormedSpace.exp (t • toC D) (c i) =
      (1 / 2 : ℝ) • s + (Real.cos (2 * t) / 2) • a + (Real.sin (2 * t) / 2) • z := fun t => by
    rw [key]; exact (hr t).1
  have h2 : ∀ t : ℝ, NormedSpace.exp (t • toC D) (c j) =
      (1 / 2 : ℝ) • s - (Real.cos (2 * t) / 2) • a - (Real.sin (2 * t) / 2) • z := fun t => by
    rw [key]; exact (hr t).2.1
  have h3 : 2 * (Real.pi / 2) = Real.pi := by ring
  refine ⟨GibbsChart.frameDer_mem z (c i), h1, h2, fun t l hli hlj => ?_, ?_, ?_⟩
  · rw [key]; exact (hr t).2.2 l hli hlj
  · rw [h1, h3, Real.cos_pi, Real.sin_pi]
    change (1 / 2 : ℝ) • (c i + c j) + (-1 / 2 : ℝ) • (c i - c j) + (0 / 2 : ℝ) • z = c j
    module
  · rw [h2, h3, Real.cos_pi, Real.sin_pi]
    change (1 / 2 : ℝ) • (c i + c j) - (-1 / 2 : ℝ) • (c i - c j) - (0 / 2 : ℝ) • z = c i
    module

end AlbertEdgeTransport
