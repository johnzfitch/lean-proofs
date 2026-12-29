/-
"Research Note: The Transformer as Harmonic Completion Solver", Section 2.5: the space `M_{2-k}`
from which the shadow `g` is prescribed. The note takes `1 < k ≤ 2`. For `k > 2` the weight `2 - k`
is negative and the space is zero, so a shadow other than zero can be prescribed only for `k ≤ 2`.
For `k = 3/2`, the case of the note, there is one: `η(Nτ)` for `Γ₀(N)`.

Mathlib has the vanishing of modular forms of negative weight for integer weights and without a
multiplier. The proof here is for every real weight and every multiplier of modulus one. Moving `τ`
to the fundamental domain gives `|g(τ)| ≤ C (4 Im τ)^{-w/2}` for the weight `w < 0`. So `g` is small
on the line `Im τ = δ`, and by the theorem of Phragmen and Lindelöf it has the same bound above
this line. Let `δ → 0`.
-/
import ContextShadow.EtaCusp
import ContextShadow.FiniteDimension

namespace HarmonicCompletion

open Complex Set Filter Topology ComplexConjugate MatrixGroups ContextShadow
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {k w : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {f g : ℂ → ℂ}

/-- A form of weight `w ≤ 0` is at most `C (4 Im τ)^{-w/2}` on the upper half-plane. -/
lemma bound_of_nonpos_weight [Γ.FiniteIndex] (hw : w ≤ 0) (h : IsModular w ν Γ g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℂ, 0 < τ.im → ‖g τ‖ ≤ (4 * τ.im) ^ (-w / 2) * C := by
  classical
  have : Fintype (SL(2, ℤ) ⧸ Γ) := Fintype.ofFinite _
  -- a common bound for all cosets
  have start : ∀ q : SL(2, ℤ) ⧸ Γ, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℂ, 3 / 4 ≤ τ.im →
      ‖atCusp w g q.out⁻¹ τ‖ ≤ C := fun q => by
    obtain ⟨L, hL, u, hu, h1⟩ := atCusp_add h.norm_mult h.law q.out⁻¹
    obtain ⟨C, Y, h2⟩ := h.bdd q.out⁻¹
    exact bounded_of_quasiperiodic (h.differentiableOn_atCusp _).continuousOn hL hu h1
      (by norm_num) h2
  choose C hC0 hC using start
  refine ⟨∑ q, C q, Finset.sum_nonneg fun q _ => hC0 q, fun τ hτ => ?_⟩
  obtain ⟨B, hB⟩ := ModularGroup.exists_smul_mem_fd ⟨τ, hτ⟩
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hB
  have h4 : (B • (⟨τ, hτ⟩ : UpperHalfPlane)).im = (act B τ).im := by
    rw [← UpperHalfPlane.coe_im, ← act_coe]
  rw [h4] at h3
  have h5 := act_im_pos B hτ
  have h6 : 3 / 4 ≤ (act B τ).im := by nlinarith
  obtain ⟨q, γ, hγ, hq⟩ := exists_rep Γ B⁻¹
  have h7 := norm_atCusp_mul (k := w) (f := g) B⁻¹ B hτ
  rw [inv_mul_cancel, atCusp_one, hq, h.norm_atCusp_left hγ _ h5] at h7
  rw [h7]
  have hd : 0 < ‖den B τ‖ := norm_pos_iff.2 (den_ne_zero B hτ.ne')
  -- `|cτ+d|² = Im τ / Im Bτ`
  have h8 : ‖den B τ‖ ^ 2 ≤ 4 * τ.im := by
    rw [act_im, normSq_eq_norm_sq, le_div_iff₀ (by positivity)] at h6
    linarith
  have h9 : ‖den B τ‖ ^ (-w) = (‖den B τ‖ ^ 2) ^ (-w / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]
    congr 1; push_cast; ring
  refine mul_le_mul ?_ ((hC q _ h6).trans
    (Finset.single_le_sum (fun q _ => hC0 q) (Finset.mem_univ q))) (norm_nonneg _) (by positivity)
  rw [h9]
  exact Real.rpow_le_rpow (by positivity) h8 (by linarith)

/-- **A modular form of negative weight is zero**, for every real weight `w < 0`, every multiplier
of modulus one and every subgroup of finite index. -/
theorem modular_eq_zero_of_neg_weight [Γ.FiniteIndex] (hw : w < 0) (h : IsModular w ν Γ g) :
    ∀ τ : ℂ, 0 < τ.im → g τ = 0 := by
  obtain ⟨C, hC0, hC⟩ := bound_of_nonpos_weight hw.le h
  obtain ⟨C₁, hC₁⟩ := h.bounded 1
  simp only [atCusp_one] at hC₁
  have hw2 : 0 < -w / 2 := by linarith
  -- `g` is bounded on the upper half-plane
  have hb : ∀ τ : ℂ, 0 < τ.im → ‖g τ‖ ≤ max C₁ (4 ^ (-w / 2) * C) := fun τ hτ => by
    rcases le_total 1 τ.im with h1 | h1
    · exact (hC₁ τ h1).trans (le_max_left _ _)
    · refine (hC τ hτ).trans (le_trans ?_ (le_max_right _ _))
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (by linarith) hw2.le) hC0
  intro τ hτ
  -- the bound on the line `Im τ = δ` holds above it
  have key : ∀ δ ∈ Ioo 0 τ.im, ‖g τ‖ ≤ (4 * δ) ^ (-w / 2) * C := by
    intro δ hδ
    have him : ∀ z : ℂ, (I * (z + δ)).im = z.re + δ := fun z => by simp
    have hd : DifferentiableOn ℂ (fun z => g (I * (z + δ))) {z | -δ < z.re} :=
      h.holo.comp (by fun_prop) fun z hz => by
        have hz : -δ < z.re := hz
        change 0 < (I * (z + δ)).im
        rw [him]; linarith
    have hcl : closure {z : ℂ | 0 < z.re} ⊆ {z | -δ < z.re} := fun z hz => by
      rw [Complex.closure_setOfPred_lt_re] at hz
      have hz : 0 ≤ z.re := hz
      change -δ < z.re
      linarith [hδ.1]
    have h1 := PhragmenLindelof.right_half_plane_of_bounded_on_real
      (f := fun z => g (I * (z + δ))) (C := (4 * δ) ^ (-w / 2) * C) (z := -I * τ - δ)
      ⟨hd.mono (subset_closure.trans hcl), (hd.mono hcl).continuousOn⟩
      ⟨0, two_pos, 0, Asymptotics.IsBigO.of_bound (max C₁ (4 ^ (-w / 2) * C))
        (eventually_inf_principal.2 (.of_forall fun z hz => by
          have hz : 0 < z.re := hz
          simpa using hb _ (by rw [him]; linarith [hδ.1])))⟩
      (isBoundedUnder_of_eventually_le ((eventually_gt_atTop (0 : ℝ)).mono fun x hx =>
        hb _ (by rw [him]; simpa using add_pos hx hδ.1)))
      (fun x => by
        have h2 : (I * ((x : ℂ) * I + δ)).im = δ := by simp
        have h3 := hC (I * ((x : ℂ) * I + δ)) (by rw [h2]; exact hδ.1)
        rwa [h2] at h3) (by simpa using hδ.2.le)
    have h2 : I * (-I * τ - δ + δ) = τ := by linear_combination -τ * I_sq
    simp only [h2] at h1
    exact h1
  have hlim : Tendsto (fun δ : ℝ => (4 * δ) ^ (-w / 2) * C) (𝓝[>] 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun δ : ℝ => (4 * δ) ^ (-w / 2) * C) 0 :=
      ((continuousAt_const.mul continuousAt_id).rpow_const (.inr hw2.le)).mul_const C
    have h2 := h1.tendsto
    simp only [mul_zero, Real.zero_rpow hw2.ne', zero_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  exact norm_le_zero_iff.1 (ge_of_tendsto hlim
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hτ) key))

/-- **Section 2.5, the reason for `k ≤ 2`: `M_{2-k} = 0` for `k > 2`.** If `k > 2` and
`g ∈ M_{2-k}`, then `g = 0`, and the completion `f + g*` is `f` itself. -/
theorem shadow_eq_zero_of_two_lt [Γ.FiniteIndex] (hk : 2 < k)
    (hg : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g) :
    (∀ τ : ℂ, 0 < τ.im → g τ = 0) ∧
      ∀ f : ℂ → ℂ, ∀ τ : ℂ, 0 < τ.im → completion k f g τ = f τ := by
  have h0 := modular_eq_zero_of_neg_weight (by linarith) hg
  refine ⟨h0, fun f τ hτ => ?_⟩
  have h1 : eichler k g τ = 0 := by
    rw [eichler, rayInt, MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      (g := fun _ => (0 : ℂ)) fun s hs => ?_]
    · simp
    · have hs : 0 < s := hs
      simp only [form]
      rw [h0 _ (by simp; linarith)]
      simp
  rw [completion, h1, add_zero]

/-- **Section 2.5, a shadow for `k = 3/2`.** For every `N ≥ 1` there are a multiplier `ν` and a cusp
form of weight `2 - 3/2 = 1/2` for `Γ₀(N)` that vanishes nowhere on the upper half-plane:
`η(Nτ)`. So the hypotheses on `g` in the theorems on the completion hold for a form that is not
zero. -/
theorem exists_shadow_three_halves {N : ℕ} (hN : 0 < N) : ∃ (ν : SL(2, ℤ) → ℂ) (g : ℂ → ℂ),
    IsCuspForm (2 - 3 / 2) (fun γ => conj (ν γ)) (CongruenceSubgroup.Gamma0 N) g ∧
      ∀ τ : ℂ, 0 < τ.im → g τ ≠ 0 := by
  obtain ⟨ν, h⟩ := eta_isCuspForm hN
  refine ⟨fun γ => conj (ν γ), fun τ => ModularForm.eta (N * τ), ?_, fun τ hτ =>
    ModularForm.eta_ne_zero ?_⟩
  · simp only [conj_conj]
    rw [show (2 - 3 / 2 : ℝ) = 1 / 2 by norm_num]
    exact h
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    change 0 < ((N : ℂ) * τ).im
    simpa using mul_pos hN' hτ

end HarmonicCompletion
