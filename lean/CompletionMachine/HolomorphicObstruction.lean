/-
"Ramanujan's Completion Machine", Remark 7.9, first row: enlargement of the module of holomorphic
functions by a nonholomorphic Eichler integral.

`Γ ⊆ SL₂(ℤ)` has finite index and acts on functions on the upper half-plane by a slash of weight `k`
with a unitary multiplier. `𝔐_hol` is the space of holomorphic functions of moderate growth. Let `F`
be holomorphic and `F + g*` invariant, where `g ≠ 0` is a cusp form of weight `2 - k` and `g*` its
nonholomorphic Eichler integral. Then the class of the defect of `F` in `H¹(Γ, 𝔐_hol)` is not zero,
and its class in `H¹(Γ, 𝔐_hol ⊕ ℂ g*)` is zero.

The analytic part is in the library `ContextShadow`: a holomorphic completion of moderate growth
exists only if `g = 0` (`ContextShadow.IsMock.shadow_eq_zero`), and the period cocycle of `g` has
values in `𝔐_hol` (`ContextShadow.cocycle_mem_module`). This file shows that `𝔐_hol` is stable under
the slash action, and states the result with the classes of Section 7.
-/
import CompletionMachine.Slash
import ContextShadow.CocycleModule

namespace CompletionMachine

open MulOpposite Complex ContextShadow ComplexConjugate MatrixGroups
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-! ### Moderate growth -/

section Growth

variable {p q : ℂ → ℂ}

/-- The function `1 + |τ| + 1/Im τ`, whose powers measure moderate growth. -/
noncomputable def growthFun (τ : ℂ) : ℝ := 1 + ‖τ‖ + τ.im⁻¹

lemma one_le_growthFun {τ : ℂ} (hτ : 0 < τ.im) : 1 ≤ growthFun τ := by
  have h1 := norm_nonneg τ
  have h2 := inv_pos.2 hτ
  unfold growthFun; linarith

lemma one_le_norm_rpow_add {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) {τ : ℂ} (hτ : 0 < τ.im) :
    1 ≤ ‖τ‖ ^ ρ + τ.im ^ (-σ) := by
  rcases le_total 1 τ.im with h | h
  · have h2 : 1 ≤ ‖τ‖ := h.trans ((le_abs_self _).trans (abs_im_le_norm τ))
    linarith [Real.one_le_rpow h2 hρ, Real.rpow_pos_of_pos hτ (-σ)]
  · linarith [Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ h (neg_nonpos.2 hσ),
      Real.rpow_nonneg (norm_nonneg τ) ρ]

/-- Polynomial growth, as a bound by a power of `1 + |τ| + 1/Im τ`. -/
lemma polyGrowth_iff_growthFun : PolyGrowth p ↔
    ∃ C n : ℝ, 0 ≤ C ∧ 0 ≤ n ∧ ∀ τ : ℂ, 0 < τ.im → ‖p τ‖ ≤ C * growthFun τ ^ n := by
  constructor
  · rintro ⟨K, ρ, σ, hK, hρ, hσ, h⟩
    refine ⟨2 * K, ρ + σ, by positivity, by positivity, fun τ hτ => (h τ hτ).trans ?_⟩
    have h1 := one_le_growthFun hτ
    have h2 := inv_pos.2 hτ
    have h3 : ‖τ‖ ^ ρ ≤ growthFun τ ^ (ρ + σ) :=
      (Real.rpow_le_rpow (norm_nonneg τ) (by unfold growthFun; linarith) hρ).trans
        (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
    have h4 : τ.im ^ (-σ) ≤ growthFun τ ^ (ρ + σ) := by
      rw [Real.rpow_neg_eq_inv_rpow]
      exact (Real.rpow_le_rpow h2.le
        (by unfold growthFun; linarith [norm_nonneg τ]) hσ).trans
        (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
    nlinarith
  · rintro ⟨C, n, hC, hn, h⟩
    refine ⟨2 * (C * 3 ^ n), n, n, by positivity, hn, hn, fun τ hτ => (h τ hτ).trans ?_⟩
    have h0 := norm_nonneg τ
    have h1 := inv_pos.2 hτ
    have h2 := one_le_norm_rpow_add hn hn hτ
    have h3 : 0 ≤ ‖τ‖ ^ n := by positivity
    have h4 : 0 < τ.im ^ (-n) := Real.rpow_pos_of_pos hτ _
    obtain ⟨m, hm0, hm, hmn⟩ : ∃ m : ℝ, 0 ≤ m ∧ growthFun τ ≤ 3 * m ∧
        m ^ n ≤ ‖τ‖ ^ n + τ.im ^ (-n) := by
      rcases le_total ‖τ‖ τ.im⁻¹ with h5 | h5
      · rcases le_total 1 τ.im⁻¹ with h6 | h6
        · refine ⟨τ.im⁻¹, h1.le, by unfold growthFun; linarith, ?_⟩
          rw [← Real.rpow_neg_eq_inv_rpow]; linarith
        · exact ⟨1, zero_le_one, by unfold growthFun; linarith, by rwa [Real.one_rpow]⟩
      · rcases le_total 1 ‖τ‖ with h6 | h6
        · exact ⟨‖τ‖, h0, by unfold growthFun; linarith, by linarith⟩
        · exact ⟨1, zero_le_one, by unfold growthFun; linarith, by rwa [Real.one_rpow]⟩
    have h5 : growthFun τ ^ n ≤ 3 ^ n * m ^ n := by
      rw [← Real.mul_rpow (by norm_num) hm0]
      exact Real.rpow_le_rpow (zero_le_one.trans (one_le_growthFun hτ)) hm hn
    calc C * growthFun τ ^ n ≤ C * (3 ^ n * (‖τ‖ ^ n + τ.im ^ (-n))) :=
          mul_le_mul_of_nonneg_left (h5.trans (by gcongr)) hC
      _ ≤ 2 * (C * 3 ^ n) * (‖τ‖ ^ n + τ.im ^ (-n)) := by
          have : 0 ≤ C * 3 ^ n * (‖τ‖ ^ n + τ.im ^ (-n)) := by positivity
          linarith

/-- The growth condition of Section 18.1: `|p(τ)| ≤ C(1 + |τ|^a + y^{-b})` with `a, b, C > 0`. It is
the same as the condition `PolyGrowth` of the library `ContextShadow`. -/
theorem polyGrowth_iff : PolyGrowth p ↔ ∃ C a b : ℝ, 0 < C ∧ 0 < a ∧ 0 < b ∧
    ∀ τ : ℂ, 0 < τ.im → ‖p τ‖ ≤ C * (1 + ‖τ‖ ^ a + τ.im ^ (-b)) := by
  constructor
  · rintro ⟨K, ρ, σ, hK, hρ, hσ, h⟩
    refine ⟨2 * K + 1, ρ + 1, σ + 1, by positivity, by positivity, by positivity,
      fun τ hτ => (h τ hτ).trans ?_⟩
    have key : ∀ x r : ℝ, 0 ≤ x → 0 ≤ r → x ^ r ≤ 1 + x ^ (r + 1) := by
      intro x r hx hr
      rcases le_total x 1 with h1 | h1
      · linarith [Real.rpow_le_one hx h1 hr, Real.rpow_nonneg hx (r + 1)]
      · linarith [Real.rpow_le_rpow_of_exponent_le h1 (by linarith : r ≤ r + 1)]
    have h1 := key ‖τ‖ ρ (norm_nonneg τ) hρ
    have h2 := key τ.im⁻¹ σ (inv_pos.2 hτ).le hσ
    rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_neg_eq_inv_rpow] at h2
    have h3 : 0 ≤ ‖τ‖ ^ (ρ + 1) := by positivity
    have h4 : 0 < τ.im ^ (-(σ + 1)) := Real.rpow_pos_of_pos hτ _
    calc K * (‖τ‖ ^ ρ + τ.im ^ (-σ))
        ≤ K * (2 * (1 + ‖τ‖ ^ (ρ + 1) + τ.im ^ (-(σ + 1)))) :=
          mul_le_mul_of_nonneg_left (by linarith) hK
      _ ≤ _ := by nlinarith
  · rintro ⟨C, a, b, hC, ha, hb, h⟩
    refine ⟨2 * C, a, b, by positivity, ha.le, hb.le, fun τ hτ => (h τ hτ).trans ?_⟩
    have h1 := one_le_norm_rpow_add ha.le hb.le hτ
    nlinarith

lemma polyGrowth_zero : PolyGrowth fun _ => 0 :=
  ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, fun τ _ => by simp⟩

lemma polyGrowth_add (hp : PolyGrowth p) (hq : PolyGrowth q) : PolyGrowth fun τ => p τ + q τ := by
  obtain ⟨C, n, hC, hn, h1⟩ := polyGrowth_iff_growthFun.1 hp
  obtain ⟨C', n', hC', hn', h2⟩ := polyGrowth_iff_growthFun.1 hq
  refine polyGrowth_iff_growthFun.2 ⟨C + C', n + n', by positivity, by positivity, fun τ hτ => ?_⟩
  have h3 := one_le_growthFun hτ
  calc ‖p τ + q τ‖ ≤ C * growthFun τ ^ n + C' * growthFun τ ^ n' :=
        (norm_add_le _ _).trans (add_le_add (h1 τ hτ) (h2 τ hτ))
    _ ≤ C * growthFun τ ^ (n + n') + C' * growthFun τ ^ (n + n') := by
        gcongr <;> linarith
    _ = _ := by ring

lemma polyGrowth_const_mul (c : ℂ) (hp : PolyGrowth p) : PolyGrowth fun τ => c * p τ := by
  obtain ⟨K, ρ, σ, hK, hρ, hσ, h⟩ := hp
  refine ⟨‖c‖ * K, ρ, σ, by positivity, hρ, hσ, fun τ hτ => ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h τ hτ) (norm_nonneg c)

/-- For `γ ∈ SL₂(ℤ)` the numbers `|cτ + d|`, `1/|cτ + d|` and `growthFun (γτ)` are bounded by powers
of `growthFun τ`. -/
lemma growthFun_act (γ : SL(2, ℤ)) : ∃ A : ℝ, 1 ≤ A ∧ ∀ τ : ℂ, 0 < τ.im →
    ‖den γ τ‖ ≤ A * growthFun τ ∧ ‖den γ τ‖⁻¹ ≤ A * growthFun τ ∧
      growthFun (act γ τ) ≤ 3 * A ^ 2 * growthFun τ ^ 3 := by
  set A := 1 + |(γ 0 0 : ℝ)| + |(γ 0 1 : ℝ)| + |(γ 1 0 : ℝ)| + |(γ 1 1 : ℝ)| with hA
  have a0 := abs_nonneg (γ 0 0 : ℝ)
  have b0 := abs_nonneg (γ 0 1 : ℝ)
  have c0 := abs_nonneg (γ 1 0 : ℝ)
  have d0 := abs_nonneg (γ 1 1 : ℝ)
  have hA1 : 1 ≤ A := by linarith
  refine ⟨A, hA1, fun τ hτ => ?_⟩
  have hM := one_le_growthFun hτ
  have hy := inv_pos.2 hτ
  have hle : 1 + ‖τ‖ ≤ growthFun τ := by unfold growthFun; linarith
  have hyM : τ.im⁻¹ ≤ growthFun τ := by unfold growthFun; linarith [norm_nonneg τ]
  set M := growthFun τ with hMdef
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  have hlin : ∀ u v : ℤ, |(u : ℝ)| ≤ A → |(v : ℝ)| ≤ A → ‖(u : ℂ) * τ + v‖ ≤ A * M := by
    intro u v hu hv
    calc ‖(u : ℂ) * τ + v‖ ≤ |(u : ℝ)| * ‖τ‖ + |(v : ℝ)| := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_mul, norm_intCast, norm_intCast]
      _ ≤ A * ‖τ‖ + A := by gcongr
      _ = A * (1 + ‖τ‖) := by ring
      _ ≤ A * M := by gcongr
  have hden0 : 0 < ‖den γ τ‖ := norm_pos_iff.2 (den_ne_zero γ hτ.ne')
  have h1 : ‖den γ τ‖ ≤ A * M := hlin _ _ (by linarith) (by linarith)
  have h2 : ‖den γ τ‖⁻¹ ≤ M := by
    by_cases hc : γ 1 0 = 0
    · have h2 := γ.det_coe
      rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at h2
      have h4 := congrArg abs h2
      rw [abs_mul, abs_one] at h4
      have h5 : |(γ 1 1 : ℝ)| = 1 := by
        exact_mod_cast Int.eq_one_of_mul_eq_one_left (abs_nonneg _) h4
      have h6 : ‖den γ τ‖ = 1 := by
        rw [den, hc]
        simp only [Int.cast_zero, zero_mul, zero_add, norm_intCast]
        exact h5
      rw [h6, inv_one]; exact hM
    · have h3 : (1 : ℝ) ≤ |(γ 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc
      have h4 : τ.im ≤ ‖den γ τ‖ := by
        refine le_trans ?_ (abs_im_le_norm _)
        rw [den_im, abs_mul, abs_of_pos hτ]
        nlinarith
      exact (inv_anti₀ hτ h4).trans hyM
  have hAM : M ≤ A * M := le_mul_of_one_le_left hM0.le hA1
  refine ⟨h1, h2.trans hAM, ?_⟩
  have h3 : ‖act γ τ‖ ≤ A * M * M := by
    rw [act, norm_div, div_eq_mul_inv]
    exact mul_le_mul (hlin _ _ (by linarith) (by linarith)) h2 (inv_nonneg.2 hden0.le)
      (by positivity)
  have h4 : (act γ τ).im⁻¹ ≤ (A * M) ^ 2 * M := by
    rw [act_im, inv_div, div_eq_mul_inv, normSq_eq_norm_sq]
    exact mul_le_mul (pow_le_pow_left₀ hden0.le h1 2) hyM hy.le (by positivity)
  have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA1
  have h5 : 1 ≤ A ^ 2 * M ^ 3 := by nlinarith
  have h6 : A * M * M ≤ A ^ 2 * M ^ 3 := by
    have h7 : A * M * M ≤ A * M * M * (A * M) :=
      le_mul_of_one_le_right (by positivity) (by nlinarith)
    linarith [h7, (by ring : A * M * M * (A * M) = A ^ 2 * M ^ 3)]
  have h8 : growthFun (act γ τ) = 1 + ‖act γ τ‖ + (act γ τ).im⁻¹ := rfl
  rw [h8]
  linarith [(by ring : (A * M) ^ 2 * M = A ^ 2 * M ^ 3)]

/-- The slash operator preserves polynomial growth. -/
theorem polyGrowth_slash (k : ℝ) {ν : SL(2, ℤ) → ℂ} {γ : SL(2, ℤ)} (hν : ‖ν γ‖ = 1)
    (hp : PolyGrowth p) : PolyGrowth (ContextShadow.slash k ν p γ) := by
  obtain ⟨C, n, hC, hn, h⟩ := polyGrowth_iff_growthFun.1 hp
  obtain ⟨A, hA, hγ⟩ := growthFun_act γ
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  refine polyGrowth_iff_growthFun.2 ⟨A ^ |k| * (C * (3 * A ^ 2) ^ n), |k| + 3 * n, by positivity,
    by positivity, fun τ hτ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hγ τ hτ
  have hM := one_le_growthFun hτ
  have hM0 : 0 < growthFun τ := zero_lt_one.trans_le hM
  have hd : 0 < ‖den γ τ‖ := norm_pos_iff.2 (den_ne_zero γ hτ.ne')
  have h4 : ‖den γ τ ^ (-(k : ℂ))‖ ≤ (A * growthFun τ) ^ |k| := by
    rw [← ofReal_neg, norm_cpow_real]
    rcases le_total 0 k with hk | hk
    · rw [abs_of_nonneg hk, Real.rpow_neg_eq_inv_rpow]
      exact Real.rpow_le_rpow (inv_nonneg.2 hd.le) h2 hk
    · rw [abs_of_nonpos hk]
      exact Real.rpow_le_rpow hd.le h1 (neg_nonneg.2 hk)
  have h5 : ‖p (act γ τ)‖ ≤ C * (3 * A ^ 2 * growthFun τ ^ 3) ^ n := by
    refine (h _ (act_im_pos γ hτ)).trans ?_
    gcongr
    exact zero_le_one.trans (one_le_growthFun (act_im_pos γ hτ))
  rw [ContextShadow.slash, norm_mul, norm_mul, norm_inv, hν, inv_one, one_mul]
  refine (mul_le_mul h4 h5 (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow hA0.le hM0.le, Real.mul_rpow (by positivity) (by positivity), Real.rpow_add hM0,
    ← Real.rpow_natCast_mul hM0.le]
  push_cast
  ring

/-- The slash operator preserves holomorphic functions on the upper half-plane. -/
theorem differentiableOn_slash (k : ℝ) (ν : SL(2, ℤ) → ℂ) (γ : SL(2, ℤ))
    (hp : DifferentiableOn ℂ p upperHalfPlaneSet) :
    DifferentiableOn ℂ (ContextShadow.slash k ν p γ) upperHalfPlaneSet := by
  have h1 : DifferentiableOn ℂ (fun τ => den γ τ ^ (-(k : ℂ))) upperHalfPlaneSet := by
    by_cases hc : γ 1 0 = 0
    · have h : (fun τ => den γ τ ^ (-(k : ℂ))) = fun _ => (γ 1 1 : ℂ) ^ (-(k : ℂ)) := by
        funext τ; simp [den, hc]
      rw [h]; exact differentiableOn_const _
    · refine DifferentiableOn.cpow_const ?_ fun τ hτ => Or.inr ?_
      · unfold den; fun_prop
      · rw [den_im]
        exact mul_ne_zero (by exact_mod_cast hc) (ne_of_gt hτ)
  have h2 : DifferentiableOn ℂ (fun τ => p (act γ τ)) upperHalfPlaneSet :=
    hp.comp (fun τ hτ => (hasDerivAt_act γ hτ).differentiableAt.differentiableWithinAt)
      fun τ hτ => act_im_pos γ hτ
  exact (h1.const_mul (ν γ)⁻¹).mul h2

end Growth

/-! ### The module of holomorphic functions of moderate growth -/

section Module

variable {k : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)}

/-- The automorphy factor `ν(γ)(cτ + d)^k` of the slash action of weight `k` with the unitary
multiplier `ν`, on the group `Γ` and the upper half-plane. -/
noncomputable def weightFactor (k : ℝ) (hν : ∀ γ ∈ Γ, ‖ν γ‖ = 1) (γ : Γ) (τ : UpperHalfPlane) :
    ℂˣ :=
  Units.mk0 (ν γ * den γ τ ^ (k : ℂ)) <| mul_ne_zero
    (fun h => by simpa [h] using hν γ γ.2)
    (by simp [cpow_eq_zero_iff, den_ne_zero (γ : SL(2, ℤ)) τ.im_pos.ne'])

lemma weightFactor_isAutomorphyFactor (hm : IsMultiplier k ν Γ) (hν : ∀ γ ∈ Γ, ‖ν γ‖ = 1) :
    IsAutomorphyFactor (weightFactor k hν) := fun A B τ => by
  refine Units.ext ?_
  have h := hm A A.2 B B.2 τ τ.im_pos
  rw [act_coe] at h
  exact h

/-- A function on `ℂ`, restricted to the upper half-plane. -/
def onHalfPlane {J : Γ → UpperHalfPlane → ℂˣ} (hJ : IsAutomorphyFactor J) (p : ℂ → ℂ) :
    SlashFun hJ := fun τ => p τ

variable (hm : IsMultiplier k ν Γ) (hν : ∀ γ ∈ Γ, ‖ν γ‖ = 1)

/-- The slash action of Section 7 on restrictions is the slash operator of `ContextShadow`. -/
lemma smul_onHalfPlane (p : ℂ → ℂ) (γ : Γ) :
    op γ • onHalfPlane (weightFactor_isAutomorphyFactor hm hν) p =
      onHalfPlane (weightFactor_isAutomorphyFactor hm hν) (ContextShadow.slash k ν p γ) := by
  funext τ
  rw [slash_apply]
  change (ν γ * den γ τ ^ (k : ℂ))⁻¹ * p ((γ : SL(2, ℤ)) • τ : UpperHalfPlane) =
    (ν γ)⁻¹ * den γ τ ^ (-(k : ℂ)) * p (act γ τ)
  rw [act_coe, cpow_neg, mul_inv]

/-- **Remark 7.9**: the module `𝔐_hol` of holomorphic functions of moderate growth on the upper
half-plane. -/
def holModule : Submodule ℂ (SlashFun (weightFactor_isAutomorphyFactor hm hν)) where
  carrier := {F | ∃ p : ℂ → ℂ, DifferentiableOn ℂ p upperHalfPlaneSet ∧ PolyGrowth p ∧
    F = onHalfPlane _ p}
  zero_mem' := ⟨fun _ => 0, differentiableOn_const _, polyGrowth_zero, rfl⟩
  add_mem' := by
    rintro _ _ ⟨p, h1, h2, rfl⟩ ⟨q, h3, h4, rfl⟩
    exact ⟨fun τ => p τ + q τ, h1.add h3, polyGrowth_add h2 h4, rfl⟩
  smul_mem' := by
    rintro c _ ⟨p, h1, h2, rfl⟩
    exact ⟨fun τ => c * p τ, h1.const_mul c, polyGrowth_const_mul c h2, rfl⟩

/-- `𝔐_hol` is stable under the slash action. -/
theorem holModule_stable (γ : Γ) {F : SlashFun (weightFactor_isAutomorphyFactor hm hν)}
    (hF : F ∈ holModule hm hν) : op γ • F ∈ holModule hm hν := by
  obtain ⟨p, h1, h2, rfl⟩ := hF
  exact ⟨_, differentiableOn_slash k ν γ h1, polyGrowth_slash k (hν γ γ.2) h2,
    smul_onHalfPlane hm hν p γ⟩

variable {f g : ℂ → ℂ}

/-- Two functions that agree on the upper half-plane. -/
lemma onHalfPlane_inj {p q : ℂ → ℂ} {J : Γ → UpperHalfPlane → ℂˣ} (hJ : IsAutomorphyFactor J) :
    onHalfPlane hJ p = onHalfPlane hJ q ↔ ∀ τ : ℂ, 0 < τ.im → p τ = q τ :=
  ⟨fun h τ hτ => congrFun h ⟨τ, hτ⟩, fun h => funext fun τ => h τ τ.im_pos⟩

/-- **Remark 7.9**, first row (also Theorem 8.2(iii) of *The Mock Ending Completed*). Let `Γ` have
finite index in `SL₂(ℤ)` and act by a slash of weight `k` with a unitary multiplier. Let `F` be
holomorphic on the upper half-plane and `F + g*` invariant, where `g ≠ 0` is a cusp form of weight
`2 - k` and `g*` its nonholomorphic Eichler integral. Then

* `𝔐_hol` is a coefficient module of `F`, the class of `D(F)` in `H¹(Γ, 𝔐_hol)` is not zero, and `F`
  has no completion in `𝔐_hol`;
* `𝔐_hol ⊕ ℂ g*` is a coefficient module of `F`, the class of `D(F)` in it is zero, and `g*` is a
  completion;
* neither `g*` nor `F` is in `𝔐_hol`, and `F` is not in `𝔐_hol ⊕ ℂ g*`. So the sum is direct, and
  the class does not vanish for the trivial reason `F ∈ 𝔐`. -/
theorem holomorphic_obstructed [Γ.FiniteIndex]
    (hF : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hg : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g) (hne : ∃ τ : ℂ, 0 < τ.im ∧ g τ ≠ 0)
    (hinv : ∀ γ : Γ, op γ • onHalfPlane (weightFactor_isAutomorphyFactor hm hν) (completion k f g) =
      onHalfPlane (weightFactor_isAutomorphyFactor hm hν) (completion k f g)) :
    let F := onHalfPlane (weightFactor_isAutomorphyFactor hm hν) f
    let gs := onHalfPlane (weightFactor_isAutomorphyFactor hm hν) (eichler k g)
    (∃ h : IsCoefficientModule Γ (holModule hm hν) F, defClass h ≠ 0 ∧
      Comp Γ (holModule hm hν) F = ∅) ∧
    (∃ h : IsCoefficientModule Γ (holModule hm hν ⊔ Submodule.span ℂ {gs}) F, defClass h = 0 ∧
      gs ∈ Comp Γ (holModule hm hν ⊔ Submodule.span ℂ {gs}) F) ∧
    gs ∉ holModule hm hν ∧ F ∉ holModule hm hν ∧
      F ∉ holModule hm hν ⊔ Submodule.span ℂ {gs} := by
  intro F gs
  obtain ⟨τ₀, hτ₀, hg0⟩ := hne
  have hdec : ShadowDecay k g := hg.toIsModular.shadowDecay (.inl hg)
  have hsum : F + gs = onHalfPlane _ (completion k f g) := rfl
  -- a completion of `f` in the module `𝔐_hol` forces `g = 0`
  have key : ∀ p : ℂ → ℂ, DifferentiableOn ℂ p upperHalfPlaneSet → PolyGrowth p →
      (∀ γ : Γ, op γ • onHalfPlane (weightFactor_isAutomorphyFactor hm hν) (completion k p g) =
        onHalfPlane (weightFactor_isAutomorphyFactor hm hν) (completion k p g)) → False := by
    intro p h1 h2 h3
    refine hg0 (IsMock.shadow_eq_zero (k := k) (ν := ν) (Γ := Γ) (p := p)
      ⟨h1, hg.toIsModular, fun γ hγ τ hτ => ?_⟩ hg h2 τ₀ hτ₀)
    have h4 := h3 ⟨γ, hγ⟩
    rw [smul_onHalfPlane hm hν, onHalfPlane_inj] at h4
    exact (slash_eq_iff (fun h => by simpa [h] using hν γ hγ) hτ).1 (h4 τ hτ)
  -- the defects
  have hdefF : ∀ γ : Γ, defect F γ = onHalfPlane _ (cocycle k g γ) := by
    intro γ
    have h1 : IsMock k ν Γ f g := ⟨hF, hg.toIsModular, fun γ hγ τ hτ => by
      have h4 := hinv ⟨γ, hγ⟩
      rw [smul_onHalfPlane hm hν, onHalfPlane_inj] at h4
      exact (slash_eq_iff (fun h => by simpa [h] using hν γ hγ) hτ).1 (h4 τ hτ)⟩
    have h2 := ((isMock_iff (.inl hg)).1 h1).2.2 γ γ.2
    rw [defect, smul_onHalfPlane hm hν]
    exact (onHalfPlane_inj _).2 h2
  have hcoc : ∀ γ : Γ, onHalfPlane (weightFactor_isAutomorphyFactor hm hν) (cocycle k g γ) ∈
      holModule hm hν := fun γ => by
    obtain ⟨h1, h2⟩ := cocycle_mem_module (k := k) (ν := ν) hg.toIsModular (.inl hg) γ.2
    exact ⟨_, h1, h2, rfl⟩
  have hdefg : ∀ γ : Γ, defect gs γ = -onHalfPlane _ (cocycle k g γ) := by
    intro γ
    have h1 : defect (F + gs) γ = 0 := by rw [hsum, defect_eq_zero_iff]; exact hinv γ
    rw [defect_add, hdefF] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hN : IsCoefficientModule Γ (holModule hm hν) F :=
    ⟨fun γ a ha => holModule_stable hm hν γ ha, fun γ => by rw [hdefF]; exact hcoc γ⟩
  have hgs : gs ∈ holModule hm hν ⊔ Submodule.span ℂ {gs} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self gs)
  have hN' : IsCoefficientModule Γ (holModule hm hν ⊔ Submodule.span ℂ {gs}) F := by
    refine ⟨fun γ a ha => ?_, fun γ => Submodule.mem_sup_left (hN.defect_mem γ)⟩
    obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
    have h1 : op γ • gs = gs + defect gs γ := by rw [defect]; abel
    rw [smul_add, smul_comm (op γ) t gs, h1]
    refine add_mem (Submodule.mem_sup_left (holModule_stable hm hν γ hb))
      (Submodule.smul_mem _ _ (add_mem hgs (Submodule.mem_sup_left ?_)))
    rw [hdefg]; exact neg_mem (hcoc γ)
  have hempty : Comp Γ (holModule hm hν) F = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro A hA
    obtain ⟨⟨p, h1, h2, rfl⟩, h3⟩ := hA
    -- `-p` is mock with shadow `g`
    refine key (fun τ => (-1) * p τ) (h1.const_mul _) (polyGrowth_const_mul _ h2) fun γ => ?_
    have h4 : onHalfPlane (weightFactor_isAutomorphyFactor hm hν)
        (completion k (fun τ => (-1) * p τ) g) = -onHalfPlane _ p + gs := by
      funext τ
      change (-1) * p τ + eichler k g τ = -p τ + eichler k g τ
      ring
    rw [h4, ← defect_eq_zero_iff, defect_add, defect_neg, h3, hdefF, hdefg]
    abel
  have hcomp : gs ∈ Comp Γ (holModule hm hν ⊔ Submodule.span ℂ {gs}) F :=
    ⟨hgs, fun γ => by rw [hdefg, hdefF]⟩
  have hFn : F ∉ holModule hm hν := fun h => by
    have := (defClass_eq_zero_of_mem hN h).1
    rw [hempty] at this
    exact this
  -- `g*` is not holomorphic
  have hgn : ∀ p : ℂ → ℂ, DifferentiableOn ℂ p upperHalfPlaneSet →
      ¬ ∀ τ : ℂ, 0 < τ.im → eichler k g τ = p τ := by
    intro p h1 h2
    have h3 : dbar (eichler k g) τ₀ = 0 := by
      rw [dbar_congr (Filter.eventuallyEq_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hτ₀) h2)]
      exact dbar_of_differentiableAt (h1.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hτ₀))
    rw [dbar_eichler' hdec hτ₀] at h3
    have h4 : (τ₀.im ^ (-k) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hτ₀ _).ne'
    simp [h4, hg0] at h3
  refine ⟨⟨hN, fun h => ?_, hempty⟩, ⟨hN', (nonempty_Comp_iff hN').1 ⟨_, hcomp⟩, hcomp⟩, ?_, hFn,
    ?_⟩
  · obtain ⟨A, hA⟩ := (nonempty_Comp_iff hN).2 h
    rw [hempty] at hA
    exact hA
  · rintro ⟨p, h1, -, h3⟩
    exact hgn p h1 ((onHalfPlane_inj _).1 h3)
  · intro h
    obtain ⟨b, ⟨p, h1, h2, rfl⟩, c, hc, h3⟩ := Submodule.mem_sup.1 h
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
    have h4 : ∀ τ : ℂ, 0 < τ.im → p τ + t * eichler k g τ = f τ := fun τ hτ =>
      congrFun h3 ⟨τ, hτ⟩
    by_cases ht : t = 0
    · refine hFn ⟨p, h1, h2, ?_⟩
      exact (onHalfPlane_inj _).2 fun τ hτ => by rw [← h4 τ hτ, ht]; ring
    · refine hgn (fun τ => t⁻¹ * (f τ - p τ)) ((hF.sub h1).const_mul _) fun τ hτ => ?_
      rw [← h4 τ hτ]
      field_simp
      ring

end Module

end CompletionMachine
