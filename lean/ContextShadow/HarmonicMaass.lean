/-
"Every Context Casts a Shadow", Definitions 3.4, 7.1 and 7.5, Remark 3.5 and Theorems 7.2 and 7.6:
harmonic Maass forms, the vector-valued packaging and the bisection space.

Condition (iii) of Definition 3.4 is a growth condition at the cusps, and Definition 3.1 (iii) asks
for it of the completion. Without it the completion need not be a harmonic Maass form
(`Examples.lean`). `IsMock` does not contain it, so here Remark 3.5 and Theorem 7.6 have the
hypothesis that the holomorphic part has at most linear exponential growth at each cusp. That is the
same condition, because the Eichler integral always has this growth (`eichler_growth`).
-/
import ContextShadow.Mock
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

namespace ContextShadow

open Complex MeasureTheory Set Filter Topology ComplexConjugate MatrixGroups
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {k : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {f g : ℂ → ℂ}

/-- **Definition 3.4.** A harmonic Maass form of weight `k` with multiplier `ν` on `Γ`: a smooth
function on the upper half-plane with the transformation law of weight `k`, with `Δ_k F = 0`, and
with at most linear exponential growth at each cusp. -/
structure IsHarmonicMaass (k : ℝ) (ν : SL(2, ℤ) → ℂ) (Γ : Subgroup SL(2, ℤ)) (F : ℂ → ℂ) :
    Prop where
  smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F upperHalfPlaneSet
  law : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → F (act γ τ) = ν γ * den γ τ ^ (k : ℂ) * F τ
  harmonic : ∀ τ : ℂ, 0 < τ.im → laplacian k F τ = 0
  growth : ∀ A : SL(2, ℤ), ∃ C c Y : ℝ, ∀ τ : ℂ, Y ≤ τ.im →
    ‖atCusp k F A τ‖ ≤ C * Real.exp (c * τ.im)

/-- At most linear exponential growth at each cusp, on vertical strips. For a function that is not
invariant under `Γ`, such as the holomorphic part of a mock modular form, the constants may depend
on the strip. -/
def StripGrowth (k : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ A : SL(2, ℤ), ∀ X : ℝ, ∃ C c Y : ℝ, ∀ τ : ℂ, |τ.re| ≤ X → Y ≤ τ.im →
    ‖atCusp k f A τ‖ ≤ C * Real.exp (c * τ.im)

lemma StripGrowth.add {f₁ f₂ : ℂ → ℂ} (h₁ : StripGrowth k f₁) (h₂ : StripGrowth k f₂) :
    StripGrowth k (fun τ => f₁ τ + f₂ τ) := by
  intro A X
  obtain ⟨C₁, c₁, Y₁, h1⟩ := h₁ A X
  obtain ⟨C₂, c₂, Y₂, h2⟩ := h₂ A X
  refine ⟨|C₁| + |C₂|, max c₁ c₂, max (max Y₁ Y₂) 0, fun τ hX hτ => ?_⟩
  have h0 : 0 ≤ τ.im := (le_max_right _ _).trans hτ
  have h3 := (le_max_left _ _).trans ((le_max_left _ _).trans hτ)
  have h4 := (le_max_right _ _).trans ((le_max_left _ _).trans hτ)
  have h5 : ∀ {C c : ℝ}, c ≤ max c₁ c₂ → C * Real.exp (c * τ.im) ≤
      |C| * Real.exp (max c₁ c₂ * τ.im) := fun {C c} hc =>
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc h0))
        (abs_nonneg C))
  have h6 : atCusp k (fun τ => f₁ τ + f₂ τ) A τ = atCusp k f₁ A τ + atCusp k f₂ A τ := by
    simp only [atCusp]; ring
  rw [h6, add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((h1 τ hX h3).trans (h5 (le_max_left _ _)))
    ((h2 τ hX h4).trans (h5 (le_max_right _ _))))

/-- Near the cusp `A(i∞)` the Eichler integral of `g` is the Eichler integral of the expansion of
`g` there, minus a cocycle. -/
lemma atCusp_eichler (A : SL(2, ℤ)) (h : ShadowDecay k g)
    (h₁ : ShadowDecay k (atCusp (2 - k) g A)) {τ : ℂ} (hτ : 0 < τ.im) :
    atCusp k (eichler k g) A τ =
      eichler k (atCusp (2 - k) g A) τ - cocycle k (atCusp (2 - k) g A) A τ := by
  have hd := den_ne_zero A hτ.ne'
  have hlaw : ShadowLaw k 1 A g (atCusp (2 - k) g A) := by
    intro w hw
    have h1 := den_ne_zero A hw.ne'
    rw [atCusp, map_one, one_mul, ← mul_assoc, ← cpow_add _ _ h1]
    simp
  have h2 := rayInt_act h h₁ (by simp) hlaw hτ
  have h3 : den A τ ^ (-(k : ℂ)) * den A τ ^ (k : ℂ) = 1 := by
    rw [← cpow_add _ _ hd]; simp
  rw [atCusp, eichler, h2, eichler, cocycle]
  split_ifs
  · linear_combination (ck k * rayInt (form k (atCusp (2 - k) g A) τ) (-conj τ)) * h3
  · linear_combination (ck k * (rayInt (form k (atCusp (2 - k) g A) τ) (-conj τ) -
      rayInt (form k (atCusp (2 - k) g A) τ) ((A 1 1 / A 1 0 : ℝ) : ℂ))) * h3

/-- The Eichler integral is bounded on `1 ≤ Im τ`. -/
lemma eichler_bounded (h : ShadowDecay k g) :
    ∃ C : ℝ, ∀ τ : ℂ, 1 ≤ τ.im → ‖eichler k g τ‖ ≤ C := by
  obtain ⟨C, r, hr, hd⟩ := h.decay
  refine ⟨‖ck k‖ * ∫ s in Ioi (0 : ℝ), |C| * 2 ^ |k| * (1 + s) ^ (-(k + r)), fun τ hτ => ?_⟩
  have h0 : 0 < τ.im := by linarith
  rw [eichler, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [rayInt]
  refine norm_integral_le_of_norm_le (integrable_shift_rpow one_pos hr _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
  have hs : 0 < s := hs
  rw [form_ray, norm_mul, norm_mul, norm_I, mul_one, RCLike.norm_conj,
    norm_mul_I_cpow (by linarith)]
  have h1 := hd (τ + s * I) (by simp; linarith)
  have h2 : (τ + s * I).im = τ.im + s := by simp
  rw [h2] at h1
  have h3 : 0 < τ.im + s := by linarith
  have h4 : (2 * τ.im + s) ^ (-k) ≤ 2 ^ |k| * (τ.im + s) ^ (-k) :=
    rpow_neg_le_of_comparable h3 two_pos (by linarith) (by linarith)
  calc _ ≤ (|C| * (τ.im + s) ^ (-r)) * (2 ^ |k| * (τ.im + s) ^ (-k)) := by
        refine mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
          h4 (by positivity) (by positivity)
    _ = |C| * 2 ^ |k| * (τ.im + s) ^ (-(k + r)) := by rw [neg_add, Real.rpow_add h3]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)) (by positivity)

/-- The Eichler integral has at most linear exponential growth at each cusp, on vertical strips. -/
theorem eichler_growth (hg : ∀ A : SL(2, ℤ), ShadowDecay k (atCusp (2 - k) g A)) :
    StripGrowth k (eichler k g) := by
  intro A X
  have h1 : ShadowDecay k g := by
    have h2 : atCusp (2 - k) g 1 = g := funext (atCusp_one _ g)
    simpa only [h2] using hg 1
  set g₁ := atCusp (2 - k) g A with hg₁
  obtain ⟨C, hC⟩ := eichler_bounded (hg A)
  by_cases hc : A 1 0 = 0
  · refine ⟨C, 0, 1, fun τ _ hτ => ?_⟩
    rw [atCusp_eichler A h1 (hg A) (by linarith), cocycle, ite_eq_left hc, sub_zero, zero_mul,
      Real.exp_zero, mul_one]
    exact hC τ hτ
  -- the cocycle is compared with its value at `τ = i`
  have hlaw : ShadowLaw k 1 A g g₁ := by
    intro w hw
    have h1 := den_ne_zero A hw.ne'
    rw [hg₁, atCusp, map_one, one_mul, ← mul_assoc, ← cpow_add _ _ h1]
    simp
  have hint := integrableOn_form_cusp h1 (hg A) (by simp) hlaw hc (τ := I) (by simp)
  set x : ℝ := (A 1 1 : ℝ) / A 1 0 with hx
  set K : ℝ := |X| + |x| + 2 with hK
  have hK1 : 2 ≤ K := by rw [hK]; linarith [abs_nonneg X, abs_nonneg x]
  set M : ℝ := ∫ s in Ioi (0 : ℝ), ‖form k g₁ I (x + s * I)‖ with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hcoc : ∀ τ : ℂ, |τ.re| ≤ X → 1 ≤ τ.im →
      ‖cocycle k g₁ A τ‖ ≤ ‖ck k‖ * ((K * τ.im) ^ |k| * M) := by
    intro τ hX hτ
    have hτ0 : 0 < τ.im := by linarith
    rw [cocycle, ite_eq_right hc, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [rayInt, hM, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hint.norm.const_mul _) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    have hs : 0 < s := hs
    rw [norm_mul, norm_I, mul_one, form, form, norm_mul, norm_mul, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← ofReal_neg, norm_cpow_real, norm_cpow_real]
    have e1 : ((x : ℂ) + s * I + I).im = s + 1 := by simp
    have e2 : ((x : ℂ) + s * I + τ).im = s + τ.im := by simp
    have e3 : ((x : ℂ) + s * I + I).re = x := by simp
    have e4 : ((x : ℂ) + s * I + τ).re = x + τ.re := by simp
    have l1 : s + 1 ≤ ‖(x : ℂ) + s * I + I‖ := by
      have := abs_im_le_norm ((x : ℂ) + s * I + I)
      rw [e1, abs_of_pos (by linarith)] at this
      exact this
    have l2 : s + τ.im ≤ ‖(x : ℂ) + s * I + τ‖ := by
      have := abs_im_le_norm ((x : ℂ) + s * I + τ)
      rw [e2, abs_of_pos (by linarith)] at this
      exact this
    have u1 : ‖(x : ℂ) + s * I + I‖ ≤ |x| + (s + 1) := by
      have := norm_le_abs_re_add_abs_im ((x : ℂ) + s * I + I)
      rwa [e1, e3, abs_of_pos (by linarith : (0 : ℝ) < s + 1)] at this
    have u2 : ‖(x : ℂ) + s * I + τ‖ ≤ |x| + |X| + (s + τ.im) := by
      have := norm_le_abs_re_add_abs_im ((x : ℂ) + s * I + τ)
      rw [e2, e4, abs_of_pos (by linarith : (0 : ℝ) < s + τ.im)] at this
      linarith [abs_add_le x τ.re, hX.trans (le_abs_self X)]
    have hKτ : K ≤ K * τ.im := le_mul_of_one_le_right (by linarith) hτ
    refine rpow_neg_le_of_comparable (by linarith) (by positivity) ?_ ?_
    · rw [div_le_iff₀ (by positivity)]
      have h3 : 1 * K ≤ (s + τ.im) * (K * τ.im) :=
        mul_le_mul (by linarith) hKτ (by linarith) (by linarith)
      have h4 : s * 1 ≤ s * (K * τ.im) := mul_le_mul_of_nonneg_left (by linarith) hs.le
      have h5 : 1 * K ≤ τ.im * (K * τ.im) := mul_le_mul hτ hKτ (by linarith) (by linarith)
      have h6 : (s + τ.im) * (K * τ.im) ≤ ‖(x : ℂ) + s * I + τ‖ * (K * τ.im) :=
        mul_le_mul_of_nonneg_right l2 (by positivity)
      rw [hK] at h5
      linarith [abs_nonneg X]
    · have h3 : (K * τ.im) * (s + 1) ≤ (K * τ.im) * ‖(x : ℂ) + s * I + I‖ :=
        mul_le_mul_of_nonneg_left l1 (by positivity)
      have h4 : s * 1 ≤ s * (K * τ.im) := mul_le_mul_of_nonneg_left (by linarith) hs.le
      have h5 : (|X| + |x| + 1) * 1 ≤ (|X| + |x| + 1) * τ.im :=
        mul_le_mul_of_nonneg_left hτ (by positivity)
      have h6 : K * τ.im = (|X| + |x| + 1) * τ.im + τ.im := by rw [hK]; ring
      nlinarith
  refine ⟨|C| + ‖ck k‖ * (K ^ |k| * M) * Real.exp (|k| ), |k|, 1, fun τ hX hτ => ?_⟩
  have hτ0 : 0 < τ.im := by linarith
  have h3 : τ.im ^ |k| ≤ Real.exp (|k| * τ.im) := by
    rw [Real.rpow_def_of_pos hτ0, mul_comm]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (abs_nonneg k))
    linarith [Real.log_le_sub_one_of_pos hτ0]
  have h4 : 1 ≤ Real.exp (|k| * τ.im) := Real.one_le_exp (by positivity)
  rw [atCusp_eichler A h1 (hg A) hτ0]
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · calc _ ≤ C := hC τ hτ
      _ ≤ |C| * 1 := by rw [mul_one]; exact le_abs_self C
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (abs_nonneg C)
  · refine (hcoc τ hX hτ).trans ?_
    rw [Real.mul_rpow (by linarith) hτ0.le]
    have h5 : 1 ≤ Real.exp |k| := Real.one_le_exp (abs_nonneg k)
    calc ‖ck k‖ * (K ^ |k| * τ.im ^ |k| * M) = ‖ck k‖ * (K ^ |k| * M) * 1 * τ.im ^ |k| := by ring
      _ ≤ _ := by gcongr

/-- **Remark 3.5.** If the holomorphic part of a mock modular form has at most linear exponential
growth at each cusp, the completion is a harmonic Maass form. -/
theorem IsMock.isHarmonicMaass [Γ.FiniteIndex] (hf : IsMock k ν Γ f g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) (hgr : StripGrowth k f) :
    IsHarmonicMaass k ν Γ (completion k f g) := by
  refine ⟨contDiffOn_completion hf.holo (hf.shadow.shadowDecay hc), hf.law,
    fun τ hτ => hf.laplacian_eq_zero hc hτ, fun A => ?_⟩
  obtain ⟨M, hM, u, hu, hper⟩ := atCusp_add (g := completion k f g)
    (fun γ hγ => (hf.shadow.shadowLaw hγ).1) hf.law A
  obtain ⟨C, c, Y, hb⟩ := (hgr.add (eichler_growth (hf.shadow.shadowDecay_atCusp hc))) A M
  refine ⟨C, c, max Y 1, fun τ hτ => ?_⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ∀ n : ℕ, ∀ τ : ℂ, 0 < τ.im →
      ‖atCusp k (completion k f g) A (τ + n * M)‖ = ‖atCusp k (completion k f g) A τ‖ := by
    intro n
    induction n with
    | zero => intro τ _; simp
    | succ n ih =>
      intro τ hτ
      have h2 : τ + ((n + 1 : ℕ) : ℂ) * M = (τ + n * M) + M := by push_cast; ring
      rw [h2, hper _ (by simpa using hτ), norm_mul, hu, one_mul, ih τ hτ]
  have hτ0 : 0 < τ.im := one_pos.trans_le ((le_max_right _ _).trans hτ)
  have h3 : ∀ m : ℤ, ‖atCusp k (completion k f g) A (τ + m * M)‖ =
      ‖atCusp k (completion k f g) A τ‖ := by
    intro m
    obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
    · exact_mod_cast h1 n τ hτ0
    · have h4 := h1 n (τ + ((-(n : ℤ) : ℤ) : ℂ) * M) (by simpa using hτ0)
      rw [← h4]
      congr 2
      push_cast; ring
  rw [← h3 (-⌊τ.re / M⌋)]
  have h4 := Int.floor_le (τ.re / M)
  have h5 := Int.lt_floor_add_one (τ.re / M)
  rw [le_div_iff₀ hM'] at h4
  rw [div_lt_iff₀ hM'] at h5
  have h6 : (τ + ((-⌊τ.re / M⌋ : ℤ) : ℂ) * M).im = τ.im := by simp
  have h7 := hb (τ + ((-⌊τ.re / M⌋ : ℤ) : ℂ) * M) (by
    simp only [add_re, mul_re, intCast_re, natCast_re, intCast_im, natCast_im, mul_zero, sub_zero]
    push_cast
    rw [abs_le]; constructor <;> linarith) (by rw [h6]; exact (le_max_left _ _).trans hτ)
  rw [h6] at h7
  exact h7

/-! ### Definition 7.5 and Theorem 7.6 -/

/-- **Definition 7.5.** The bisection function
`f_A + f_B + c_k ∫_{-τ̄}^{i∞} [conj(g_A(-z̄)) + conj(g_B(-z̄))] (z+τ)^{-k} dz`. -/
noncomputable def bisection (k : ℝ) (fA gA fB gB : ℂ → ℂ) (τ : ℂ) : ℂ :=
  fA τ + fB τ + ck k * rayInt (fun z =>
    (conj (gA (-conj z)) + conj (gB (-conj z))) * (z + τ) ^ (-(k : ℂ))) (-conj τ)

lemma bisection_eq (k : ℝ) (fA gA fB gB : ℂ → ℂ) :
    bisection k fA gA fB gB = completion k (fun τ => fA τ + fB τ) (fun τ => gA τ + gB τ) := by
  funext τ
  rw [bisection, completion, eichler]
  congr 3
  funext z
  rw [form, map_add]

/-- The bisection function is the sum of the two completions. -/
theorem bisection_eq_add {fA gA fB gB : ℂ → ℂ} (hA : ShadowDecay k gA) (hB : ShadowDecay k gB)
    {τ : ℂ} (hτ : 0 < τ.im) :
    bisection k fA gA fB gB τ = completion k fA gA τ + completion k fB gB τ := by
  have h1 : ∀ {g : ℂ → ℂ}, ShadowDecay k g →
      IntegrableOn (fun s : ℝ => form k g τ (-conj τ + s * I) * I) (Ioi 0) := by
    intro g hg
    obtain ⟨ρ, hρ, hd⟩ := form_decay hg hτ
    exact (integrableOn_vertical (differentiableOn_form k hg.holo hτ).continuousOn hρ hd
      (by simpa using hτ)).mul_const I
  have h2 : rayInt (fun z => (conj (gA (-conj z)) + conj (gB (-conj z))) *
      (z + τ) ^ (-(k : ℂ))) (-conj τ) =
      rayInt (form k gA τ) (-conj τ) + rayInt (form k gB τ) (-conj τ) := by
    rw [rayInt, rayInt, rayInt, ← integral_add (h1 hA) (h1 hB)]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [form]; ring
  rw [bisection, h2, completion, completion, eichler, eichler]
  ring

lemma IsModular.mono {w : ℝ} {Γ' : Subgroup SL(2, ℤ)} (h : IsModular w ν Γ g) (hΓ : Γ' ≤ Γ) :
    IsModular w ν Γ' g :=
  ⟨h.holo, fun γ hγ => h.norm_mult γ (hΓ hγ), fun γ hγ => h.law γ (hΓ hγ), h.bdd⟩

lemma IsModular.add {w : ℝ} {g' : ℂ → ℂ} (h : IsModular w ν Γ g) (h' : IsModular w ν Γ g') :
    IsModular w ν Γ (fun τ => g τ + g' τ) := by
  refine ⟨h.holo.add h'.holo, h.norm_mult, fun γ hγ τ hτ => ?_, fun A => ?_⟩
  · rw [h.law γ hγ τ hτ, h'.law γ hγ τ hτ]; ring
  · obtain ⟨C, Y, h1⟩ := h.bdd A
    obtain ⟨C', Y', h2⟩ := h'.bdd A
    refine ⟨C + C', max Y Y', fun τ hτ => ?_⟩
    have h3 : atCusp w (fun τ => g τ + g' τ) A τ = atCusp w g A τ + atCusp w g' A τ := by
      simp only [atCusp]; ring
    rw [h3]
    exact (norm_add_le _ _).trans (add_le_add (h1 τ ((le_max_left _ _).trans hτ))
      (h2 τ ((le_max_right _ _).trans hτ)))

lemma IsCuspForm.add {w : ℝ} {g' : ℂ → ℂ} (h : IsCuspForm w ν Γ g) (h' : IsCuspForm w ν Γ g') :
    IsCuspForm w ν Γ (fun τ => g τ + g' τ) := by
  refine ⟨h.toIsModular.add h'.toIsModular, fun A ε hε => ?_⟩
  obtain ⟨Y, h1⟩ := h.zero A (ε / 2) (by positivity)
  obtain ⟨Y', h2⟩ := h'.zero A (ε / 2) (by positivity)
  refine ⟨max Y Y', fun τ hτ => ?_⟩
  have h3 : atCusp w (fun τ => g τ + g' τ) A τ = atCusp w g A τ + atCusp w g' A τ := by
    simp only [atCusp]; ring
  rw [h3]
  exact (norm_add_le _ _).trans ((add_le_add (h1 τ ((le_max_left _ _).trans hτ))
    (h2 τ ((le_max_right _ _).trans hτ))).trans (by linarith))

/-- `Γ₀(M) ∩ Γ₀(N) = Γ₀(lcm(M, N))`. -/
theorem Gamma0_inf (M N : ℕ) : CongruenceSubgroup.Gamma0 M ⊓ CongruenceSubgroup.Gamma0 N =
    CongruenceSubgroup.Gamma0 (Nat.lcm M N) := by
  ext γ
  simp only [Subgroup.mem_inf, CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨h1, h2⟩
    rw [Int.natCast_dvd] at *
    exact Nat.lcm_dvd h1 h2
  · intro h
    exact ⟨(Int.natCast_dvd_natCast.2 (Nat.dvd_lcm_left M N)).trans h,
      (Int.natCast_dvd_natCast.2 (Nat.dvd_lcm_right M N)).trans h⟩

/-- **Theorem 7.6.** Let `f_A` and `f_B` be mock modular forms of weight `k` on `Γ₀(N_A)` and
`Γ₀(N_B)`, with the same multiplier. Each shadow is a cusp form or `k > 1`, and the holomorphic
parts have at most linear exponential growth at each cusp. Then the bisection function is a
harmonic Maass form of weight `k` for `Γ₀(lcm(N_A, N_B))`. -/
theorem bisection_isHarmonicMaass {NA NB : ℕ} [NeZero NA] [NeZero NB] {fA gA fB gB : ℂ → ℂ}
    (hA : IsMock k ν (CongruenceSubgroup.Gamma0 NA) fA gA)
    (hB : IsMock k ν (CongruenceSubgroup.Gamma0 NB) fB gB)
    (hcA : IsCuspForm (2 - k) (fun γ => conj (ν γ)) (CongruenceSubgroup.Gamma0 NA) gA ∨ 1 < k)
    (hcB : IsCuspForm (2 - k) (fun γ => conj (ν γ)) (CongruenceSubgroup.Gamma0 NB) gB ∨ 1 < k)
    (hgA : StripGrowth k fA) (hgB : StripGrowth k fB) :
    IsHarmonicMaass k ν (CongruenceSubgroup.Gamma0 (Nat.lcm NA NB)) (bisection k fA gA fB gB) := by
  have : NeZero (Nat.lcm NA NB) := ⟨Nat.lcm_ne_zero (NeZero.ne NA) (NeZero.ne NB)⟩
  have hle := Gamma0_inf NA NB
  have hlA : CongruenceSubgroup.Gamma0 (Nat.lcm NA NB) ≤ CongruenceSubgroup.Gamma0 NA :=
    hle ▸ inf_le_left
  have hlB : CongruenceSubgroup.Gamma0 (Nat.lcm NA NB) ≤ CongruenceSubgroup.Gamma0 NB :=
    hle ▸ inf_le_right
  have hmock : IsMock k ν (CongruenceSubgroup.Gamma0 (Nat.lcm NA NB)) (fun τ => fA τ + fB τ)
      (fun τ => gA τ + gB τ) := by
    refine ⟨hA.holo.add hB.holo, (hA.shadow.mono hlA).add (hB.shadow.mono hlB),
      fun γ hγ τ hτ => ?_⟩
    have e : ∀ τ : ℂ, 0 < τ.im → completion k (fun τ => fA τ + fB τ) (fun τ => gA τ + gB τ) τ =
        completion k fA gA τ + completion k fB gB τ := fun τ hτ => by
      rw [← bisection_eq, bisection_eq_add (hA.shadow.shadowDecay hcA)
        (hB.shadow.shadowDecay hcB) hτ]
    rw [e τ hτ, e _ (act_im_pos γ hτ), hA.law γ (hlA hγ) τ hτ, hB.law γ (hlB hγ) τ hτ]
    ring
  rw [bisection_eq]
  refine hmock.isHarmonicMaass ?_ (hgA.add hgB)
  rcases hcA with hcA | hk
  · rcases hcB with hcB | hk
    · have h1 : IsCuspForm (2 - k) (fun γ => conj (ν γ))
          (CongruenceSubgroup.Gamma0 (Nat.lcm NA NB)) gA :=
        ⟨hcA.toIsModular.mono hlA, hcA.zero⟩
      have h2 : IsCuspForm (2 - k) (fun γ => conj (ν γ))
          (CongruenceSubgroup.Gamma0 (Nat.lcm NA NB)) gB :=
        ⟨hcB.toIsModular.mono hlB, hcB.zero⟩
      exact Or.inl (h1.add h2)
    · exact Or.inr hk
  · exact Or.inr hk

/-! ### Definition 7.1 and Theorem 7.2 -/

/-- The matrix `D(γ,τ) = diag(ν_i(γ) (cτ+d)^{k_i})` of Definition 7.1, with a multiplier in each
entry. -/
noncomputable def autD {p : Type*} [DecidableEq p] (ks : p → ℝ) (νs : p → SL(2, ℤ) → ℂ)
    (γ : SL(2, ℤ)) (τ : ℂ) : Matrix p p ℂ :=
  Matrix.diagonal fun i => νs i γ * den γ τ ^ (ks i : ℂ)

/-- **Definition 7.1.** The mixed-weight slash action
`(F|γ)(τ) = D(γ,τ)^{-1} ρ(γ)^{-1} F(γτ)`. -/
noncomputable def vvSlash {p : Type*} [Fintype p] [DecidableEq p] (ks : p → ℝ)
    (νs : p → SL(2, ℤ) → ℂ) (ρ : SL(2, ℤ) → Matrix p p ℂ) (F : ℂ → p → ℂ) (γ : SL(2, ℤ)) (τ : ℂ) :
    p → ℂ :=
  Matrix.mulVec ((autD ks νs γ τ)⁻¹ * (ρ γ)⁻¹) (F (act γ τ))

/-- `φ_g(γ,τ) = (cτ+d)^k r_γ(τ) / g(γτ)`, with `r_γ = f|_k γ - f`. -/
noncomputable def packPhi (k : ℝ) (ν : SL(2, ℤ) → ℂ) (f g : ℂ → ℂ) (γ : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  ν γ * den γ τ ^ (k : ℂ) * (slash k ν f γ τ - f τ) / g (act γ τ)

/-- **Theorem 7.2.** For `F = (f, g)` and `M_g(γ,τ) = (1, φ_g(γ,τ); 0, 1)`,
`D(γ,τ)^{-1} M_g(γ,τ)^{-1} F(γτ) = F(τ)` at every `τ` with `g(τ) ≠ 0`. Only the modularity of `g`
is used. -/
theorem mock_packaging (hg : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ) {τ : ℂ} (hτ : 0 < τ.im) (h0 : g τ ≠ 0) :
    vvSlash ![k, 2 - k] ![ν, fun γ => conj (ν γ)] (fun γ => !![1, packPhi k ν f g γ τ; 0, 1])
      (fun τ => ![f τ, g τ]) γ τ = ![f τ, g τ] := by
  have hd := den_ne_zero γ hτ.ne'
  have hν0 : ν γ ≠ 0 := fun h => by simpa [h] using (hg.shadowLaw hγ).1
  have hν1 : conj (ν γ) ≠ 0 := by simpa using hν0
  have h1 : den γ τ ^ (k : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, hd]
  have h2 : den γ τ ^ ((2 - k : ℝ) : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, hd]
  have hlaw := hg.law γ hγ τ hτ
  have h3 : g (act γ τ) ≠ 0 := by
    rw [hlaw]; exact mul_ne_zero (mul_ne_zero hν1 h2) h0
  set a : ℂ := ν γ * den γ τ ^ (k : ℂ) with ha
  set b : ℂ := conj (ν γ) * den γ τ ^ ((2 - k : ℝ) : ℂ) with hb
  have ha0 : a ≠ 0 := mul_ne_zero hν0 h1
  have hb0 : b ≠ 0 := mul_ne_zero hν1 h2
  set φ : ℂ := packPhi k ν f g γ τ with hφ
  have hD : autD ![k, 2 - k] ![ν, fun γ => conj (ν γ)] γ τ = !![a, 0; 0, b] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [autD, ha, hb]
  have hinv : (!![1, φ; 0, 1] * !![a, 0; 0, b])⁻¹ = !![a⁻¹, -a⁻¹ * φ; 0, b⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.one_fin_two]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha0, hb0]
  have h4 : φ * g (act γ τ) = a * (a⁻¹ * f (act γ τ) - f τ) := by
    rw [hφ, packPhi, div_mul_cancel₀ _ h3, slash, cpow_neg, ← mul_inv]
  rw [vvSlash, hD, ← Matrix.mul_inv_rev, hinv, Matrix.mulVec_eq_sum]
  ext i
  fin_cases i
  · have : a⁻¹ * f (act γ τ) + -a⁻¹ * φ * g (act γ τ) = f τ := by
      rw [mul_assoc, h4]; field_simp; ring
    simpa [Fin.sum_univ_two, mul_comm] using this
  · have : b⁻¹ * g (act γ τ) = g τ := by
      rw [hlaw]; field_simp
    simpa [Fin.sum_univ_two, mul_comm] using this

end ContextShadow
