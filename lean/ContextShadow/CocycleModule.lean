/-
"Every Context Casts a Shadow", Proposition 7.4: the values `P_γ` of the period cocycle lie in the
coefficient module of the first cohomology, the holomorphic functions of polynomial growth on the
upper half-plane.

`P_γ` is an integral over the vertical ray above the cusp `γ⁻¹ i∞`. On this ray `|z + τ|` and
`|z + i|` differ at most by the factor `X = (2 + |τ|)(1 + 1/Im τ)`, so `|P_γ(τ)| ≤ C X^{|k|}`, and
the integral may be differentiated in `τ`.

The last theorem is a statement of Remark 2.7: the periods `P_γ` determine the shadow. It follows
from Proposition 7.4 for the difference of two shadows, because `P_γ` is linear in the shadow up to
complex conjugation.
-/
import ContextShadow.Splitting

namespace ContextShadow

open Complex MeasureTheory Set Filter Topology ComplexConjugate MatrixGroups
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {k : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {f g p : ℂ → ℂ}

/-! ### The cocycle has values in the module -/

/-- On the ray over a real number `a` the powers of `z + τ` and `z + i` are comparable. -/
lemma norm_ray_cpow_le (k a : ℝ) {s : ℝ} (hs : 0 < s) {τ : ℂ} (hτ : 0 < τ.im) {X : ℝ}
    (hX : (2 + ‖τ‖) * (1 + τ.im⁻¹) ≤ X) :
    ‖((a : ℂ) + s * I + τ) ^ (-(k : ℂ))‖ ≤ X ^ |k| * ‖((a : ℂ) + s * I + I) ^ (-(k : ℂ))‖ := by
  set z : ℂ := (a : ℂ) + s * I with hz
  have him : ∀ w : ℂ, s + w.im ≤ ‖z + w‖ := fun w => by
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (abs_im_le_norm (z + w)))
    simp [hz]
  have h1 : τ.im ≤ ‖z + τ‖ := by linarith [him τ]
  have h2 : 1 ≤ ‖z + I‖ := by have := him I; simp only [I_im] at this; linarith
  have hT := norm_nonneg τ
  have h3 : ‖τ - I‖ ≤ ‖τ‖ + 1 := by simpa using norm_sub_le τ I
  have hy : 0 < τ.im⁻¹ := inv_pos.2 hτ
  have h7 : 2 + ‖τ‖ ≤ X := by nlinarith
  have h4 : ‖z + τ‖ ≤ X * ‖z + I‖ := by
    have : ‖z + τ‖ ≤ ‖z + I‖ + ‖τ - I‖ := by
      refine le_trans (le_of_eq ?_) (norm_add_le _ _); congr 1; ring
    nlinarith
  have h5 : ‖z + I‖ ≤ X * ‖z + τ‖ := by
    have : ‖z + I‖ ≤ ‖z + τ‖ + ‖τ - I‖ := by
      refine le_trans (le_of_eq ?_) (norm_sub_le _ _); congr 1; ring
    have h8 : 1 ≤ τ.im⁻¹ * ‖z + τ‖ := by
      rw [inv_mul_eq_div, one_le_div₀ hτ]; exact h1
    have h9 : (2 + ‖τ‖) * (1 + τ.im⁻¹) * ‖z + τ‖ ≤ X * ‖z + τ‖ :=
      mul_le_mul_of_nonneg_right hX (norm_nonneg _)
    nlinarith
  rw [← ofReal_neg, norm_cpow_real, norm_cpow_real]
  exact rpow_neg_le_of_comparable (by linarith) (by linarith)
    (by rw [div_le_iff₀' (by linarith)]; exact h5) h4

/-- **Proposition 7.4, the coefficient module.** For a cusp form `g` of weight `2 - k`, or a modular
form and `k > 1`, every value `P_γ` of the period cocycle is a holomorphic function of polynomial
growth on the upper half-plane. -/
theorem cocycle_mem_module [Γ.FiniteIndex] (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) :
    DifferentiableOn ℂ (cocycle k g γ) upperHalfPlaneSet ∧ PolyGrowth (cocycle k g γ) := by
  by_cases hc0 : γ 1 0 = 0
  · have h0 : cocycle k g γ = fun _ => 0 := funext fun τ => by simp [cocycle, hc0]
    rw [h0]
    exact ⟨differentiableOn_const _, 0, 0, 0, le_rfl, le_rfl, le_rfl, fun τ _ => by simp⟩
  obtain ⟨h1, h2⟩ := h.shadowLaw hγ
  have h3 := h.shadowDecay hc
  set a : ℝ := (γ 1 1 / γ 1 0 : ℝ) with ha
  have hint : ∀ τ : ℂ, 0 < τ.im →
      IntegrableOn (fun s : ℝ => form k g τ ((a : ℂ) + s * I)) (Ioi 0) := fun τ hτ =>
    integrableOn_form_cusp h3 h3 h1 h2 hc0 hτ
  have hI := hint I (by simp)
  have hval : ∀ τ : ℂ, cocycle k g γ τ = ck k * ∫ s in Ioi (0 : ℝ), form k g τ (a + s * I) * I :=
    fun τ => by rw [cocycle, ite_eq_right hc0, rayInt]
  -- the bound of the integrand
  have hform : ∀ τ : ℂ, 0 < τ.im → ∀ X : ℝ, (2 + ‖τ‖) * (1 + τ.im⁻¹) ≤ X → ∀ s : ℝ, 0 < s →
      ‖form k g τ (a + s * I)‖ ≤ X ^ |k| * ‖form k g I (a + s * I)‖ := by
    intro τ hτ X hX s hs
    rw [form, form, norm_mul, norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (norm_ray_cpow_le k a hs hτ hX) (norm_nonneg _)
  constructor
  · intro τ₀ hτ₀
    have hτ₀ : 0 < τ₀.im := hτ₀
    set y := τ₀.im / 2 with hy
    have hy0 : 0 < y := by positivity
    set X : ℝ := (2 + (‖τ₀‖ + y)) * (1 + y⁻¹) with hX
    have hball : ∀ τ ∈ Metric.ball τ₀ y, y ≤ τ.im ∧ (2 + ‖τ‖) * (1 + τ.im⁻¹) ≤ X := by
      intro τ hτ
      rw [mem_ball_iff_norm] at hτ
      have e1 : |τ.im - τ₀.im| ≤ ‖τ - τ₀‖ := by simpa using abs_im_le_norm (τ - τ₀)
      have e2 : ‖τ‖ ≤ ‖τ₀‖ + ‖τ - τ₀‖ := by
        refine le_trans (le_of_eq ?_) (norm_add_le _ _); congr 1; ring
      have e3 : y ≤ τ.im := by
        have := (abs_le.1 e1).1
        rw [hy] at hτ ⊢
        linarith
      have e4 : τ.im⁻¹ ≤ y⁻¹ := inv_anti₀ hy0 e3
      have e5 : 0 < τ.im⁻¹ := inv_pos.2 (hy0.trans_le e3)
      exact ⟨e3, mul_le_mul (by linarith) (by linarith) (by linarith)
        (by have := norm_nonneg τ₀; linarith)⟩
    set F' : ℂ → ℝ → ℂ := fun τ s =>
      conj (g (-conj ((a : ℂ) + s * I))) * (-(k : ℂ) * ((a : ℂ) + s * I + τ) ^ (-(k : ℂ) - 1)) * I
      with hF'
    have hder : ∀ s : ℝ, 0 < s → ∀ τ : ℂ, 0 < τ.im →
        HasDerivAt (fun τ => form k g τ ((a : ℂ) + s * I) * I) (F' τ s) τ := by
      intro s hs τ hτ
      have e1 : (a : ℂ) + s * I + τ ∈ slitPlane := Or.inr (by
        have : ((a : ℂ) + s * I + τ).im = s + τ.im := by simp
        rw [this]; exact (add_pos hs hτ).ne')
      have e2 := (((hasDerivAt_id' τ).const_add ((a : ℂ) + s * I)).cpow_const
        (c := -(k : ℂ)) e1).const_mul (conj (g (-conj ((a : ℂ) + s * I))))
      refine (e2.mul_const I).congr_deriv ?_
      rw [hF']; simp only; ring
    have hmeas : ∀ τ : ℂ, 0 < τ.im → AEStronglyMeasurable
        (fun s : ℝ => form k g τ ((a : ℂ) + s * I) * I) (volume.restrict (Ioi 0)) := fun τ hτ =>
      (hint τ hτ).aestronglyMeasurable.mul_const I
    have hcont : ContinuousOn (F' τ₀) (Ioi 0) := by
      have e1 : ContinuousOn (fun s : ℝ => conj (g (-conj ((a : ℂ) + s * I)))) (Ioi 0) := by
        refine continuous_conj.comp_continuousOn (h.holo.continuousOn.comp (by fun_prop) ?_)
        intro s hs
        rw [mem_uhp]
        simpa using hs
      refine (e1.mul (ContinuousOn.mul continuousOn_const
        (ContinuousOn.cpow_const (by fun_prop) fun s hs => Or.inr ?_))).mul continuousOn_const
      have : ((a : ℂ) + s * I + τ₀).im = s + τ₀.im := by simp
      rw [this]
      exact (add_pos (mem_Ioi.1 hs) hτ₀).ne'
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun τ s => form k g τ ((a : ℂ) + s * I) * I)
      (F' := F') (x₀ := τ₀) (s := Metric.ball τ₀ y)
      (bound := fun s => |k| * y⁻¹ * (X ^ |k| * ‖form k g I ((a : ℂ) + s * I)‖))
      (Metric.ball_mem_nhds _ hy0)
      (by
        filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hτ₀] with τ hτ using hmeas τ hτ)
      ((hint τ₀ hτ₀).mul_const I) (hcont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs τ hτ => by
        obtain ⟨e1, e2⟩ := hball τ hτ
        have hs : 0 < s := hs
        have hτ0 := hy0.trans_le e1
        have e3 : (a : ℂ) + s * I + τ ≠ 0 := fun h0 => by
          have := congrArg im h0
          simp at this
          linarith
        have e4 : y ≤ ‖(a : ℂ) + s * I + τ‖ := by
          refine le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm _))
          have : ((a : ℂ) + s * I + τ).im = s + τ.im := by simp
          rw [this]; linarith
        have e5 := hform τ hτ0 X e2 s hs
        have e6 : F' τ s = -(k : ℂ) * ((a : ℂ) + s * I + τ)⁻¹ * form k g τ (a + s * I) * I := by
          rw [hF', form]; simp only
          rw [cpow_sub _ _ e3, cpow_one]; ring
        rw [e6, norm_mul, norm_I, mul_one, norm_mul, norm_mul, norm_neg, norm_real, norm_inv,
          Real.norm_eq_abs]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ hy0 e4) (abs_nonneg _)) e5
          (norm_nonneg _) (by positivity)))
      ((hI.norm.const_mul _).const_mul _)
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs τ hτ =>
        hder s hs τ (hy0.trans_le (hball τ hτ).1)))
    refine (DifferentiableAt.congr_of_eventuallyEq (key.2.const_mul (ck k)).differentiableAt
      (.of_forall hval)).differentiableWithinAt
  · set J := ∫ s in Ioi (0 : ℝ), ‖form k g I ((a : ℂ) + s * I)‖ with hJ
    have hJ0 : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
    refine ⟨‖ck k‖ * (6 ^ |k| * J), 2 * |k|, 2 * |k|, by positivity, by positivity,
      by positivity, fun τ hτ => ?_⟩
    have hT := norm_nonneg τ
    have hyT : τ.im ≤ ‖τ‖ := (le_abs_self _).trans (abs_im_le_norm τ)
    have hy : 0 < τ.im⁻¹ := inv_pos.2 hτ
    set S := ‖τ‖ ^ (2 * |k|) + τ.im ^ (-(2 * |k|)) with hS
    have s1 : max 1 ‖τ‖ ^ (2 * |k|) ≤ S := by
      rcases le_total 1 ‖τ‖ with h4 | h4
      · rw [max_eq_right h4]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hτ.le _)
      · rw [max_eq_left h4, Real.one_rpow]
        have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ (hyT.trans h4)
          (by have := abs_nonneg k; linarith : -(2 * |k|) ≤ 0)
        exact this.trans (le_add_of_nonneg_left (Real.rpow_nonneg hT _))
    have s2 : max 1 τ.im⁻¹ ^ (2 * |k|) ≤ S := by
      rcases le_total 1 τ.im⁻¹ with h4 | h4
      · rw [max_eq_right h4, Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le]
        exact le_add_of_nonneg_left (Real.rpow_nonneg hT _)
      · rw [max_eq_left h4, Real.one_rpow]
        have h5 : 1 ≤ ‖τ‖ := ((inv_le_one₀ hτ).1 h4).trans hyT
        exact (Real.one_le_rpow h5 (by positivity)).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg hτ.le _))
    have s3 : ((2 + ‖τ‖) * (1 + τ.im⁻¹)) ^ |k| ≤ 6 ^ |k| * S := by
      set m₁ := max 1 ‖τ‖ with hm₁
      set m₂ := max 1 τ.im⁻¹ with hm₂
      have a1 : 1 ≤ m₁ := le_max_left _ _
      have a2 : 1 ≤ m₂ := le_max_left _ _
      have b1 : ‖τ‖ ≤ m₁ := le_max_right _ _
      have b2 : τ.im⁻¹ ≤ m₂ := le_max_right _ _
      have e1 : (2 + ‖τ‖) * (1 + τ.im⁻¹) ≤ 6 * (m₁ * m₂) := by
        have := mul_le_mul (show 2 + ‖τ‖ ≤ 3 * m₁ by linarith)
          (show 1 + τ.im⁻¹ ≤ 2 * m₂ by linarith) (by linarith) (by linarith)
        linarith
      refine (Real.rpow_le_rpow (by positivity) e1 (abs_nonneg k)).trans ?_
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by linarith) (by linarith)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have e2 : ∀ m : ℝ, 1 ≤ m → m ^ (2 * |k|) = (m ^ |k|) ^ 2 := fun m hm => by
        rw [mul_comm, Real.rpow_mul (by linarith)]; norm_num
      rw [e2 _ a1] at s1
      rw [e2 _ a2] at s2
      nlinarith [sq_nonneg (m₁ ^ |k| - m₂ ^ |k|)]
    rw [hval, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖∫ s in Ioi (0 : ℝ), form k g τ (a + s * I) * I‖ ≤
          ∫ s in Ioi (0 : ℝ), ((2 + ‖τ‖) * (1 + τ.im⁻¹)) ^ |k| * ‖form k g I (a + s * I)‖ := by
          refine norm_integral_le_of_norm_le (hI.norm.const_mul _) ?_
          refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs => ?_)
          rw [norm_mul, norm_I, mul_one]
          exact hform τ hτ _ le_rfl s hs
      _ = ((2 + ‖τ‖) * (1 + τ.im⁻¹)) ^ |k| * J := by rw [integral_const_mul]
      _ ≤ 6 ^ |k| * S * J := mul_le_mul_of_nonneg_right s3 hJ0
      _ = 6 ^ |k| * J * S := by ring

/-! ### The shadow is determined by its periods -/

lemma IsCuspForm.sub {w : ℝ} {g' : ℂ → ℂ} (h : IsCuspForm w ν Γ g) (h' : IsCuspForm w ν Γ g') :
    IsCuspForm w ν Γ (fun τ => g τ - g' τ) := by
  have h1 : IsCuspForm w ν Γ (fun τ => -g' τ) := by
    have e : ∀ A τ, ‖atCusp w (fun τ => -g' τ) A τ‖ = ‖atCusp w g' A τ‖ := fun A τ => by
      simp [atCusp]
    refine ⟨⟨h'.holo.neg, h'.norm_mult, fun γ hγ τ hτ => ?_, fun A => ?_⟩, fun A ε hε => ?_⟩
    · rw [h'.law γ hγ τ hτ]; ring
    · simpa only [e] using h'.bdd A
    · simpa only [e] using h'.zero A ε hε
  simpa only [sub_eq_add_neg] using h.add h1

/-- **Remark 2.7, the period data determine the shadow.** Two cusp forms of weight `2 - k` with the
same multiplier and the same periods `P_γ`, `γ ∈ Γ`, are equal. The paper cites the isomorphism of
Eichler and Shimura for integer weights `2 - k ≥ 2`. The statement holds for every real `k`. -/
theorem shadow_eq_of_cocycle_eq [Γ.FiniteIndex] {g₁ g₂ : ℂ → ℂ}
    (h₁ : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g₁)
    (h₂ : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g₂)
    (h : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → cocycle k g₁ γ τ = cocycle k g₂ γ τ) {τ : ℂ}
    (hτ : 0 < τ.im) : g₁ τ = g₂ τ := by
  have key : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → cocycle k (fun τ => g₁ τ - g₂ τ) γ τ = 0 := by
    intro γ hγ τ hτ
    have h3 := h γ hγ τ hτ
    by_cases hc : γ 1 0 = 0
    · simp [cocycle, hc]
    have hi : ∀ {g : ℂ → ℂ}, IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g →
        IntegrableOn (fun s : ℝ => form k g τ ((γ 1 1 / γ 1 0 : ℝ) + s * I)) (Ioi 0) := by
      intro g hg
      have hd := hg.toIsModular.shadowDecay (k := k) (.inl hg)
      obtain ⟨a1, a2⟩ := hg.toIsModular.shadowLaw hγ
      exact integrableOn_form_cusp hd hd a1 a2 hc hτ
    rw [cocycle, cocycle, ite_eq_right hc, ite_eq_right hc] at h3
    rw [cocycle, ite_eq_right hc]
    have h4 : rayInt (form k (fun τ => g₁ τ - g₂ τ) τ) ((γ 1 1 / γ 1 0 : ℝ) : ℂ) =
        rayInt (form k g₁ τ) ((γ 1 1 / γ 1 0 : ℝ) : ℂ) -
          rayInt (form k g₂ τ) ((γ 1 1 / γ 1 0 : ℝ) : ℂ) := by
      rw [rayInt, rayInt, rayInt, ← integral_sub ((hi h₁).mul_const I) ((hi h₂).mul_const I)]
      refine integral_congr_ae (.of_forall fun s => ?_)
      simp only [form, map_sub]
      ring
    rw [h4, mul_sub, h3, sub_self]
  refine sub_eq_zero.1 ((extension_trivial_iff (ν := ν) (h₁.sub h₂)).1
    ⟨fun _ => 0, differentiableOn_const _, ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, by simp⟩,
      fun γ hγ τ hτ => ?_⟩ τ hτ)
  rw [key γ hγ τ hτ, slash]
  simp

end ContextShadow
