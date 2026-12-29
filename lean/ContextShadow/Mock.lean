/-
"Every Context Casts a Shadow", Definition 3.1, Theorems 2.5, 3.6, 3.8 and 3.9, Remarks 3.10 and
4.9 and Propositions 4.7 and 4.15: mock modular forms and their defect.

The definition follows Definition 3.1, with a multiplier as in Remark 3.2. The theorems assume that
the shadow is a cusp form or that `k > 1`, which the paper has in condition (i) of the definition.
Without this the integral that defines the completion need not converge.
-/
import ContextShadow.Maass
import ContextShadow.Modular

namespace ContextShadow

open Complex MeasureTheory Set Filter Topology ComplexConjugate MatrixGroups
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-! ### Definitions -/

/-- The weight-`k` slash operator with multiplier:
`(F|_k γ)(τ) = ν(γ)^{-1} (cτ+d)^{-k} F(γτ)`. -/
noncomputable def slash (k : ℝ) (ν : SL(2, ℤ) → ℂ) (F : ℂ → ℂ) (γ : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  (ν γ)⁻¹ * den γ τ ^ (-(k : ℂ)) * F (act γ τ)

/-- The Eichler cocycle `P_γ(τ) = c_k ∫_{d/c}^{i∞} conj(g(-z̄)) (z+τ)^{-k} dz`, and `0` if
`c = 0`. -/
noncomputable def cocycle (k : ℝ) (g : ℂ → ℂ) (γ : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  if γ 1 0 = 0 then 0 else ck k * rayInt (form k g τ) ((γ 1 1 / γ 1 0 : ℝ) : ℂ)

/-- The period function `Φ_m(τ) = c_k ∫_{1/m}^{i∞} conj(g(-z̄)) (z+τ)^{-k} dz` of equation (7). -/
noncomputable def periodFun (k : ℝ) (g : ℂ → ℂ) (m : ℕ) (τ : ℂ) : ℂ :=
  ck k * rayInt (form k g τ) ((1 / m : ℝ) : ℂ)

/-- The context shift `γ_m = (1, 0; m, 1)`. -/
def shift (m : ℕ) : SL(2, ℤ) := ⟨!![1, 0; (m : ℤ), 1], by simp [Matrix.det_fin_two_of]⟩

/-- **Definition 3.1**, with the multiplier of Remark 3.2. A holomorphic function `f` is a mock
modular form of weight `k` with shadow `g` for the subgroup `Γ` and the multiplier `ν` if `g` is a
modular form of weight `2-k` with the conjugate multiplier and the completion `f + g*` satisfies the
transformation law of weight `k`.

The paper also asks that `g` is a cusp form if `k ≤ 1`, and that the completion has at most linear
exponential growth at each cusp. Here these are hypotheses of the theorems that need them. Without
the first the integral `g*` need not converge, and an integral that does not converge has the value
`0` in Lean. -/
structure IsMock (k : ℝ) (ν : SL(2, ℤ) → ℂ) (Γ : Subgroup SL(2, ℤ)) (f g : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ f upperHalfPlaneSet
  shadow : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g
  law : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im →
    completion k f g (act γ τ) = ν γ * den γ τ ^ (k : ℂ) * completion k f g τ

/-! ### The defect of the Eichler integral -/

variable {k : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {f g : ℂ → ℂ}

lemma slash_eq_iff {F : ℂ → ℂ} {γ : SL(2, ℤ)} (hν : ν γ ≠ 0) {τ a : ℂ} (hτ : 0 < τ.im) :
    slash k ν F γ τ = a ↔ F (act γ τ) = ν γ * den γ τ ^ (k : ℂ) * a := by
  have h1 := den_ne_zero γ hτ.ne'
  have h2 : den γ τ ^ (k : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, h1]
  rw [slash, cpow_neg]
  constructor
  · rintro rfl
    field_simp
  · intro h
    rw [h]
    field_simp

/-- **The key formula of the proof of Theorem 3.9**: `g*|_k γ - g* = -P_γ`. -/
theorem slash_eichler (h : ShadowDecay k g) {γ : SL(2, ℤ)} (hν : ‖ν γ‖ = 1)
    (hg : ShadowLaw k (ν γ) γ g g) {τ : ℂ} (hτ : 0 < τ.im) :
    slash k ν (eichler k g) γ τ - eichler k g τ = -cocycle k g γ τ := by
  have hν0 : ν γ ≠ 0 := fun h => by rw [h] at hν; simp at hν
  have h1 : slash k ν (eichler k g) γ τ = eichler k g τ - cocycle k g γ τ := by
    rw [slash_eq_iff hν0 hτ, eichler, rayInt_act h h hν hg hτ, eichler, cocycle]
    split_ifs <;> ring
  rw [h1]; ring

lemma IsModular.shadowLaw (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ) : ‖ν γ‖ = 1 ∧ ShadowLaw k (ν γ) γ g g :=
  ⟨by simpa using h.norm_mult γ hγ, fun τ hτ => h.law γ hγ τ hτ⟩

/-- **Theorem 3.9**, the computed content: the completion satisfies `F̂|_k γ = F̂` at `τ` if and
only if `f|_k γ - f = P_γ` at `τ`. -/
theorem slash_completion_iff [Γ.FiniteIndex] (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) {τ : ℂ}
    (hτ : 0 < τ.im) : slash k ν (completion k f g) γ τ = completion k f g τ ↔
      slash k ν f γ τ - f τ = cocycle k g γ τ := by
  obtain ⟨h1, h2⟩ := h.shadowLaw hγ
  have h3 := slash_eichler (h.shadowDecay hc) h1 h2 hτ
  have h4 : slash k ν (completion k f g) γ τ =
      slash k ν f γ τ + slash k ν (eichler k g) γ τ := by
    simp only [slash, completion]; ring
  rw [h4, completion]
  constructor <;> intro h5
  · linear_combination h5 - h3
  · linear_combination h5 + h3

/-- **Theorem 3.9.** The completion of a mock modular form satisfies the transformation law, and
condition (ii) of Definition 3.1 says exactly that the defect `f|_k γ - f` is the Eichler cocycle
`P_γ` of the shadow. -/
theorem isMock_iff [Γ.FiniteIndex]
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) :
    IsMock k ν Γ f g ↔ DifferentiableOn ℂ f upperHalfPlaneSet ∧
      IsModular (2 - k) (fun γ => conj (ν γ)) Γ g ∧
      ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → slash k ν f γ τ - f τ = cocycle k g γ τ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun γ hγ τ hτ => ?_⟩
    have hν0 : ν γ ≠ 0 := fun h => by simpa [h] using (h2.shadowLaw hγ).1
    exact (slash_completion_iff h2 hc hγ hτ).1 ((slash_eq_iff hν0 hτ).2 (h3 γ hγ τ hτ))
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun γ hγ τ hτ => ?_⟩
    have hν0 : ν γ ≠ 0 := fun h => by simpa [h] using (h2.shadowLaw hγ).1
    exact (slash_eq_iff hν0 hτ).1 ((slash_completion_iff h2 hc hγ hτ).2 (h3 γ hγ τ hτ))

lemma cocycle_shift (k : ℝ) (g : ℂ → ℂ) {m : ℕ} (hm : 1 ≤ m) (τ : ℂ) :
    cocycle k g (shift m) τ = periodFun k g m τ := by
  have h : m ≠ 0 := by omega
  simp [cocycle, periodFun, shift, h]

/-- **Theorem 2.5.** Let `f` be a mock modular form of weight `k` with shadow `g`, where `g` is a
cusp form or `k > 1`, and let `γ_m ∈ Γ` with `m ≥ 1`. Then `f|_k γ_m - f = Φ_m`. -/
theorem period_defect [Γ.FiniteIndex] (hf : IsMock k ν Γ f g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {m : ℕ} (hm : 1 ≤ m)
    (hγ : shift m ∈ Γ) {τ : ℂ} (hτ : 0 < τ.im) :
    slash k ν f (shift m) τ - f τ = periodFun k g m τ := by
  rw [((isMock_iff hc).1 hf).2.2 _ hγ τ hτ, cocycle_shift k g hm]

/-- Equation (6): `f(τ/(1+mτ)) = (1+mτ)^k (f(τ) + Φ_m(τ))`, up to the multiplier. -/
theorem shift_defect [Γ.FiniteIndex] (hf : IsMock k ν Γ f g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {m : ℕ} (hm : 1 ≤ m)
    (hγ : shift m ∈ Γ) {τ : ℂ} (hτ : 0 < τ.im) :
    f (τ / (1 + m * τ)) = ν (shift m) * (1 + m * τ) ^ (k : ℂ) * (f τ + periodFun k g m τ) := by
  have hν0 : ν (shift m) ≠ 0 := fun h => by simpa [h] using (hf.shadow.shadowLaw hγ).1
  have h1 := period_defect hf hc hm hγ hτ
  have h2 := (slash_eq_iff hν0 hτ).1 (sub_eq_iff_eq_add'.1 h1)
  have h3 : den (shift m) τ = 1 + m * τ := by simp [den, shift, add_comm]
  have h4 : act (shift m) τ = τ / (1 + m * τ) := by rw [act, h3]; simp [shift]
  rwa [h3, h4] at h2

/-! ### Theorems 3.6 and 3.8 for mock modular forms -/

/-- **Theorem 3.6.** The completion of a mock modular form is harmonic: `Δ_k F̂ = 0`. -/
theorem IsMock.laplacian_eq_zero [Γ.FiniteIndex] (hf : IsMock k ν Γ f g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {τ : ℂ} (hτ : 0 < τ.im) :
    laplacian k (completion k f g) τ = 0 :=
  laplacian_completion hf.holo (hf.shadow.shadowDecay hc) hτ

/-- **Theorem 3.8.** `ξ_k(F̂) = ξ_k(g*) = -g` for the completion of a mock modular form. -/
theorem IsMock.xi_eq [Γ.FiniteIndex] (hf : IsMock k ν Γ f g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {τ : ℂ} (hτ : 0 < τ.im) :
    xi k (completion k f g) τ = xi k (eichler k g) τ ∧ xi k (completion k f g) τ = -g τ :=
  xi_completion hf.holo (hf.shadow.shadowDecay hc) hτ

/-! ### The cocycle relation -/

/-- The consistency condition of a multiplier system: the factors `ν(γ)(cτ+d)^k` multiply. -/
def IsMultiplier (k : ℝ) (ν : SL(2, ℤ) → ℂ) (Γ : Subgroup SL(2, ℤ)) : Prop :=
  ∀ A ∈ Γ, ∀ B ∈ Γ, ∀ τ : ℂ, 0 < τ.im → ν (A * B) * den (A * B) τ ^ (k : ℂ) =
    ν A * den A (act B τ) ^ (k : ℂ) * (ν B * den B τ ^ (k : ℂ))

/-- For a multiplier system the slash operator is an action. -/
lemma slash_mul (hm : IsMultiplier k ν Γ) (hν : ∀ γ ∈ Γ, ‖ν γ‖ = 1) {A B : SL(2, ℤ)} (hA : A ∈ Γ)
    (hB : B ∈ Γ) (F : ℂ → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    slash k ν F (A * B) τ = slash k ν (slash k ν F A) B τ := by
  have h0 : ∀ γ ∈ Γ, ν γ ≠ 0 := fun γ hγ h => by simpa [h] using hν γ hγ
  have h1 : ∀ (γ : SL(2, ℤ)) {τ : ℂ}, 0 < τ.im → den γ τ ^ (k : ℂ) ≠ 0 := fun γ τ hτ => by
    simp [cpow_eq_zero_iff, den_ne_zero γ hτ.ne']
  have hAB := h0 _ (Γ.mul_mem hA hB)
  rw [slash_eq_iff hAB hτ, hm A hA B hB τ hτ, act_mul A B hτ, slash, slash, cpow_neg, cpow_neg]
  have h2 := h0 A hA
  have h3 := h0 B hB
  have h4 := h1 B hτ
  have h5 := h1 A (act_im_pos B hτ)
  field_simp

/-- **Remark 3.10.** The map `γ ↦ P_γ` is a cocycle: `P_{AB} = P_A|_k B + P_B`. -/
theorem cocycle_mul [Γ.FiniteIndex] (hm : IsMultiplier k ν Γ)
    (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {A B : SL(2, ℤ)} (hA : A ∈ Γ)
    (hB : B ∈ Γ) {τ : ℂ} (hτ : 0 < τ.im) :
    cocycle k g (A * B) τ = slash k ν (cocycle k g A) B τ + cocycle k g B τ := by
  have key : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im →
      slash k ν (eichler k g) γ τ = eichler k g τ - cocycle k g γ τ := by
    intro γ hγ τ hτ
    obtain ⟨h1, h2⟩ := h.shadowLaw hγ
    linear_combination slash_eichler (h.shadowDecay hc) h1 h2 hτ
  have h1 := slash_mul hm (fun γ hγ => (h.shadowLaw hγ).1) hA hB (eichler k g) hτ
  rw [key _ (Γ.mul_mem hA hB) τ hτ] at h1
  have h2 : slash k ν (slash k ν (eichler k g) A) B τ =
      slash k ν (eichler k g) B τ - slash k ν (cocycle k g A) B τ := by
    rw [slash, key A hA _ (act_im_pos B hτ), slash, slash]; ring
  rw [h2, key B hB τ hτ] at h1
  linear_combination -h1

/-! ### Propositions 4.7 and 4.15 -/

/-- The squared norm `∫_ε^Y |F(iy)|² y^{k-2} dy` of equation (8). -/
noncomputable def intervalNormSq (k ε Y : ℝ) (F : ℂ → ℂ) : ℝ :=
  ∫ y in Ioc ε Y, ‖F (y * I)‖ ^ 2 * y ^ (k - 2)

/-- **Propositions 4.7 and 4.15.** The defect of a mock modular form under `γ_m`, measured on the
recency interval, is the norm of the period function `Φ_m` of its shadow. -/
theorem defect_norm [Γ.FiniteIndex] (hf : IsMock k ν Γ f g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {m : ℕ} (hm : 1 ≤ m)
    (hγ : shift m ∈ Γ) {ε : ℝ} (hε : 0 ≤ ε) (Y : ℝ) :
    intervalNormSq k ε Y (fun τ => slash k ν f (shift m) τ - f τ) =
      intervalNormSq k ε Y (periodFun k g m) := by
  refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
  have hy0 : 0 < ((y : ℂ) * I).im := by simpa using hε.trans_lt hy.1
  simp only
  rw [period_defect hf hc hm hγ hy0]

/-- **Propositions 4.7 and 4.15**, the independence: two mock modular forms with the same shadow
have the same defect. -/
theorem defect_norm_indep [Γ.FiniteIndex] {f₁ f₂ : ℂ → ℂ} (h₁ : IsMock k ν Γ f₁ g)
    (h₂ : IsMock k ν Γ f₂ g) (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {m : ℕ}
    (hm : 1 ≤ m) (hγ : shift m ∈ Γ) {ε : ℝ} (hε : 0 ≤ ε) (Y : ℝ) :
    intervalNormSq k ε Y (fun τ => slash k ν f₁ (shift m) τ - f₁ τ) =
      intervalNormSq k ε Y (fun τ => slash k ν f₂ (shift m) τ - f₂ τ) := by
  rw [defect_norm h₁ hc hm hγ hε, defect_norm h₂ hc hm hγ hε]

/-! ### Remark 4.9: the period integral over the whole axis -/

/-- `c_k ∫_0^∞ conj(g(it)) i^{1-k} (t+y)^{-k} dt`, the integral of Theorem 4.8. -/
noncomputable def axisIntegral (k : ℝ) (g : ℂ → ℂ) (a y : ℝ) : ℂ :=
  ck k * ∫ t in Ioi a, conj (g (t * I)) * I ^ (1 - (k : ℂ)) * ((t + y : ℝ) : ℂ) ^ (-(k : ℂ))

lemma form_axis (k : ℝ) (g : ℂ → ℂ) {t y : ℝ} (h : 0 < t + y) :
    form k g (y * I) (t * I) * I =
      conj (g (t * I)) * I ^ (1 - (k : ℂ)) * ((t + y : ℝ) : ℂ) ^ (-(k : ℂ)) := by
  have h1 : (t : ℂ) * I + y * I = ((t + y : ℝ) : ℂ) * I := by push_cast; ring
  have h2 : I ^ (1 - (k : ℂ)) = I * I ^ (-(k : ℂ)) := by
    rw [sub_eq_add_neg, cpow_add _ _ I_ne_zero, cpow_one]
  rw [form, h1, ofReal_mul_cpow h I_ne_zero, h2]
  have h3 : -conj ((t : ℂ) * I) = t * I := by simp
  rw [h3]; ring

/-- **Remark 4.9.** The integral over the whole recency axis is the Eichler cocycle at `S`. -/
theorem axisIntegral_eq_cocycle (k : ℝ) (g : ℂ → ℂ) {y : ℝ} (hy : 0 < y) :
    axisIntegral k g 0 y = cocycle k g ModularGroup.S (y * I) := by
  have h1 : (ModularGroup.S 1 0 : ℤ) = 1 := by simp [ModularGroup.S]
  have h2 : (ModularGroup.S 1 1 : ℤ) = 0 := by simp [ModularGroup.S]
  rw [cocycle, h1, h2, ite_eq_right one_ne_zero, axisIntegral, rayInt]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht : 0 < t := ht
  simp only [Int.cast_zero, Int.cast_one, zero_div, ofReal_zero, zero_add]
  exact (form_axis k g (by linarith)).symm

/-- **Remark 4.9.** The completion term `g*(iy)` is the part `t > y` of the same integral. -/
theorem eichler_axis (k : ℝ) (g : ℂ → ℂ) {y : ℝ} (hy : 0 < y) :
    eichler k g (y * I) = axisIntegral k g y y := by
  have h1 : -conj ((y : ℂ) * I) = y * I := by simp
  rw [eichler, axisIntegral, rayInt, h1]
  congr 1
  have h3 := (measurePreserving_add_right volume y).setIntegral_preimage_emb
    (measurableEmbedding_addRight y) (fun t : ℝ => form k g (y * I) (t * I) * I) (Ioi y)
  have h4 : (fun s : ℝ => s + y) ⁻¹' Ioi y = Ioi 0 := by ext s; simp
  rw [h4] at h3
  have h5 : ∫ t in Ioi y, form k g (y * I) (t * I) * I = ∫ t in Ioi y,
      conj (g (t * I)) * I ^ (1 - (k : ℂ)) * ((t + y : ℝ) : ℂ) ^ (-(k : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : y < t := ht
    exact form_axis k g (by linarith)
  rw [← h5, ← h3]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  congr 2
  push_cast; ring

/-- **Remark 4.9.** If `S ∈ Γ`, the integral over the axis is the amount by which `f` fails to be
modular under `τ ↦ -1/τ`. -/
theorem defect_S [Γ.FiniteIndex] (hf : IsMock k ν Γ f g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) (hS : ModularGroup.S ∈ Γ) {y : ℝ}
    (hy : 0 < y) : (ν ModularGroup.S)⁻¹ * (y * I) ^ (-(k : ℂ)) * f (-1 / (y * I)) - f (y * I) =
      axisIntegral k g 0 y := by
  have h1 := ((isMock_iff hc).1 hf).2.2 _ hS (y * I) (by simpa using hy)
  rw [axisIntegral_eq_cocycle k g hy, ← h1, slash]
  simp [den, act, ModularGroup.S]

end ContextShadow
