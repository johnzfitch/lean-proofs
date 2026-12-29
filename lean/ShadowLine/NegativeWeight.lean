/-
"The Shadow Line", Proposition 4.1 (`ξ`-duality on the Weyl-vector channels).

Modular forms of real weight with a unitary multiplier on a subgroup of finite index of `SL(2,ℤ)`,
harmonic Maass forms and the operator `ξ_k` are those of the library `ContextShadow`. The file
proves that there are no cusp forms of negative weight (`cuspForm_eq_zero`), so that `ξ_k` is zero
on `H_k` for `k > 2` and `H_k = M_k^!` (`harmonic_iff_weaklyHolomorphic`), with the weights `5/2`
and `11/2` of the paper as special cases (`xi_duality`). At the weights `1/2` and `3/2` the dual
weights are positive and there are nonzero cusp forms, `η` and `η³` (`exists_cuspForm_bottom`).

The paper shows that every Fourier coefficient is zero. Here the maximum principle is used
instead: `|g(τ)| ≤ C y^{-w/2}` holds on the horizontal line at height `y`, so it holds above this
line as well, and the right side tends to `0` with `y`.
-/
import ContextShadow.EtaCusp
import ContextShadow.FiniteDimension
import ContextShadow.HarmonicMaass

namespace ShadowLine

open Complex Set Filter Topology ComplexConjugate MatrixGroups ContextShadow
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {k w : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {F g : ℂ → ℂ}

/-! ### No cusp forms of negative weight -/

/-- The invariance of `|g(τ)|² (Im τ)^w`: its value at `Aw` is the value for the expansion of `g` at
the cusp `A(i∞)`. -/
lemma norm_sq_act (A : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖g (act A τ)‖ ^ 2 * (act A τ).im ^ w = ‖atCusp w g A τ‖ ^ 2 * τ.im ^ w := by
  have hd : 0 < ‖den A τ‖ := norm_pos_iff.2 (den_ne_zero A hτ.ne')
  have h1 := Real.rpow_pos_of_pos hd w
  have h2 : (‖den A τ‖ ^ 2) ^ w = (‖den A τ‖ ^ w) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hd.le, ← Real.rpow_mul hd.le,
      mul_comm]
  rw [norm_atCusp, act_im, normSq_eq_norm_sq, Real.div_rpow hτ.le (by positivity),
    Real.rpow_neg hd.le, h2]
  field_simp

/-- For a cusp form of weight `w ≤ 0` the function `|g(τ)|² (Im τ)^w` is bounded on the upper
half-plane. -/
lemma exists_bound [Γ.FiniteIndex] (hw : w ≤ 0) (hg : IsCuspForm w ν Γ g) :
    ∃ C : ℝ, ∀ τ : ℂ, 0 < τ.im → ‖g τ‖ ^ 2 * τ.im ^ w ≤ C := by
  have : Fintype (SL(2, ℤ) ⧸ Γ) := Fintype.ofFinite _
  choose C c hC hc hb using fun q : SL(2, ℤ) ⧸ Γ => hg.exp_decay q.out⁻¹ (y₁ := 3 / 4) (by norm_num)
  refine ⟨∑ q, C q ^ 2 * (3 / 4) ^ w, fun τ hτ => ?_⟩
  obtain ⟨B, hB⟩ := ModularGroup.exists_smul_mem_fd ⟨τ, hτ⟩
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hB
  have h4 : (B • (⟨τ, hτ⟩ : UpperHalfPlane)).im = (act B τ).im := by
    rw [← UpperHalfPlane.coe_im, ← act_coe]
  rw [h4] at h3
  have h5 := act_im_pos B hτ
  have h6 : 3 / 4 ≤ (act B τ).im := by nlinarith
  obtain ⟨q, γ, hγ, hq⟩ := exists_rep Γ B⁻¹
  have h7 : τ = act B⁻¹ (act B τ) := by
    rw [← act_mul _ _ hτ, inv_mul_cancel]
    simp [act, den]
  rw [h7, norm_sq_act _ h5, hq, hg.norm_atCusp_left hγ _ h5]
  refine le_trans ?_ (Finset.single_le_sum (f := fun q => C q ^ 2 * (3 / 4 : ℝ) ^ w)
    (fun q _ => by positivity) (Finset.mem_univ q))
  have h8 : ‖atCusp w g q.out⁻¹ (act B τ)‖ ≤ C q :=
    (hb q _ h6).trans (mul_le_of_le_one_right (hC q) (Real.exp_le_one_iff.2 (by
      nlinarith [hc q])))
  have h9 : (act B τ).im ^ w ≤ (3 / 4 : ℝ) ^ w :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) h6 hw
  gcongr

/-- A holomorphic function on the upper half-plane that is bounded above every horizontal line, with
`|g(τ)|² ≤ C (Im τ)^s` for some `s > 0`, is zero. -/
lemma eq_zero_of_bound (hg : DifferentiableOn ℂ g upperHalfPlaneSet) {C s : ℝ} (hs : 0 < s)
    (hb : ∀ y : ℝ, 0 < y → ∃ B : ℝ, ∀ τ : ℂ, y ≤ τ.im → ‖g τ‖ ≤ B)
    (hC : ∀ τ : ℂ, 0 < τ.im → ‖g τ‖ ^ 2 ≤ C * τ.im ^ s) {τ : ℂ} (hτ : 0 < τ.im) : g τ = 0 := by
  -- the bound on the line at height `y` holds above the line
  have key : ∀ y : ℝ, 0 < y → y ≤ τ.im → ‖g τ‖ ≤ √(C * y ^ s) := by
    intro y hy hyτ
    set a : ℝ := 4 / 3 * y with ha
    have ha0 : 0 < a := by positivity
    have him : ∀ z : ℂ, ((a : ℂ) * z).im = a * z.im := fun z => by simp
    obtain ⟨B, hB⟩ := hb y hy
    have h1 := bound_of_line (F := fun z => g (a * z)) (C := B) (C' := √(C * y ^ s))
      (hg.comp (by fun_prop) fun z hz => by
        change 0 < ((a : ℂ) * z).im
        rw [him]; exact mul_pos ha0 hz)
      (fun z hz => hB _ (by rw [him, ha]; nlinarith))
      (fun x => by
        have h2 : ((a : ℂ) * (x + (3 / 4 : ℝ) * I)).im = y := by
          rw [him]; simp [ha]; ring
        have h3 := hC _ (h2.symm ▸ hy)
        rw [h2] at h3
        exact Real.le_sqrt_of_sq_le h3)
      (τ := τ / a) (by
        have h2 : (τ / a).im = τ.im / a := by simp
        rw [h2, le_div_iff₀ ha0, ha]; linarith)
    simpa only [mul_div_cancel₀ τ (show (a : ℂ) ≠ 0 by exact_mod_cast ha0.ne')] using h1
  have h1 : Tendsto (fun y : ℝ => √(C * y ^ s)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun y : ℝ => √(C * y ^ s)) (𝓝 0) (𝓝 (√(C * 0 ^ s))) :=
      ((Real.continuous_sqrt.comp (continuous_const.mul
        (Real.continuous_rpow_const hs.le))).tendsto 0)
    rw [Real.zero_rpow hs.ne', mul_zero, Real.sqrt_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have h2 : ‖g τ‖ ≤ 0 := ge_of_tendsto h1 (by
    filter_upwards [Ioo_mem_nhdsGT hτ] with y hy using key y hy.1 hy.2.le)
  exact norm_le_zero_iff.1 h2

/-- There are no cusp forms of negative weight: `S_w = 0` for every real `w < 0`, every subgroup of
finite index and every unitary multiplier. -/
theorem cuspForm_eq_zero [Γ.FiniteIndex] (hw : w < 0) (hg : IsCuspForm w ν Γ g) {τ : ℂ}
    (hτ : 0 < τ.im) : g τ = 0 := by
  obtain ⟨C, hC⟩ := exists_bound hw.le hg
  refine eq_zero_of_bound hg.holo (s := -w) (C := C) (by linarith) (fun y hy => ?_)
    (fun z hz => ?_) hτ
  · obtain ⟨C', c, h0, hc, h1⟩ := hg.exp_decay 1 hy
    refine ⟨C', fun z hz => ?_⟩
    have h2 := h1 z hz
    rw [atCusp_one] at h2
    exact h2.trans (mul_le_of_le_one_right h0 (Real.exp_le_one_iff.2 (by nlinarith)))
  · have h1 := hC z hz
    rw [Real.rpow_neg hz.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hz _)]
    exact h1

/-! ### The spaces `H_k` and `M_k^!` -/

/-- `H_k`: the harmonic Maass forms of weight `k` with cuspidal shadow. `ξ_k F` is a cusp form of
weight `2 - k` with the conjugate multiplier. -/
structure HasCuspidalShadow (k : ℝ) (ν : SL(2, ℤ) → ℂ) (Γ : Subgroup SL(2, ℤ)) (F : ℂ → ℂ) :
    Prop where
  harmonic : IsHarmonicMaass k ν Γ F
  shadow : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ (xi k F)

/-- `M_k^!`: the weakly holomorphic forms of weight `k` with multiplier `ν` on `Γ`. They are
holomorphic on the upper half-plane, have the transformation law of weight `k`, and have at most
linear exponential growth at each cusp, which means that they have at most a pole there. -/
structure IsWeaklyHolomorphic (k : ℝ) (ν : SL(2, ℤ) → ℂ) (Γ : Subgroup SL(2, ℤ)) (F : ℂ → ℂ) :
    Prop where
  holo : DifferentiableOn ℂ F upperHalfPlaneSet
  law : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → F (act γ τ) = ν γ * den γ τ ^ (k : ℂ) * F τ
  growth : ∀ A : SL(2, ℤ), ∃ C c Y : ℝ, ∀ τ : ℂ, Y ≤ τ.im →
    ‖atCusp k F A τ‖ ≤ C * Real.exp (c * τ.im)

/-- `ξ_k F = 0` at a point means `∂F/∂τ̄ = 0`. -/
lemma xi_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) : xi k F τ = 0 ↔ dbar F τ = 0 := by
  have h1 : (((τ.im ^ k : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos hτ k).ne'
  simp [xi, h1, I_ne_zero]

/-- A real differentiable function with `∂F/∂τ̄ = 0` at a point is complex differentiable there. -/
lemma differentiableAt_of_dbar {τ : ℂ} (h : DifferentiableAt ℝ F τ) (h0 : dbar F τ = 0) :
    DifferentiableAt ℂ F τ := by
  have h1 := hasFDerivAt_wirtinger h
  rw [h0, zero_smul, zero_add] at h1
  have h2 : HasFDerivAt F (dtau F τ • ContinuousLinearMap.id ℂ ℂ) τ :=
    hasFDerivAt_of_restrictScalars ℝ h1 rfl
  exact h2.differentiableAt

/-- The zero function is a cusp form, and so is every function that vanishes on the upper
half-plane. -/
lemma isCuspForm_zero (hν : ∀ γ ∈ Γ, ‖ν γ‖ = 1) (h : ∀ τ : ℂ, 0 < τ.im → g τ = 0) :
    IsCuspForm w ν Γ g := by
  have h1 : ∀ (A : SL(2, ℤ)) (τ : ℂ), 1 ≤ τ.im → atCusp w g A τ = 0 := fun A τ hτ => by
    rw [atCusp, h _ (act_im_pos A (by linarith)), mul_zero]
  refine ⟨⟨(differentiableOn_const 0).congr h, hν, fun γ _ τ hτ => ?_,
    fun A => ⟨0, 1, fun τ hτ => ?_⟩⟩, fun A ε hε => ⟨1, fun τ hτ => ?_⟩⟩
  · rw [h _ (act_im_pos γ hτ), h τ hτ, mul_zero]
  · rw [h1 A τ hτ, norm_zero]
  · rw [h1 A τ hτ, norm_zero]; exact hε.le

/-- **The kernel of `ξ_k` is `M_k^!`**, for every weight `k`: a form in `H_k` with `ξ_k F = 0` is
weakly holomorphic, and a weakly holomorphic form is in `H_k` and has `ξ_k F = 0`. -/
theorem ker_xi (hν : ∀ γ ∈ Γ, ‖ν γ‖ = 1) : (HasCuspidalShadow k ν Γ F ∧
    ∀ τ : ℂ, 0 < τ.im → xi k F τ = 0) ↔ IsWeaklyHolomorphic k ν Γ F := by
  constructor
  · rintro ⟨h, h0⟩
    refine ⟨fun τ hτ => (differentiableAt_of_dbar ?_ ((xi_eq_zero_iff hτ).1 (h0 τ hτ)))
      |>.differentiableWithinAt, h.harmonic.law, h.harmonic.growth⟩
    exact ((h.harmonic.smooth.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)).differentiableAt
      (by simp))
  · intro h
    have hd : ∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℂ F τ := fun τ hτ =>
      h.holo.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)
    have h0 : ∀ τ : ℂ, 0 < τ.im → xi k F τ = 0 := fun τ hτ => xi_holo k (hd τ hτ)
    refine ⟨⟨⟨contDiffOn_of_holo h.holo _, h.law, fun τ hτ => ?_, h.growth⟩,
      isCuspForm_zero (fun γ hγ => by rw [RCLike.norm_conj, hν γ hγ]) h0⟩, h0⟩
    have h1 : dbar F =ᶠ[𝓝 τ] fun _ => 0 := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hτ] with z hz using
        dbar_of_differentiableAt (hd z hz)
    have h2 : ContDiffAt ℝ 2 F τ := (contDiffOn_of_holo h.holo 2).contDiffAt
      (isOpen_upperHalfPlaneSet.mem_nhds hτ)
    rw [laplacian_eq_complex k h2, h1.eq_of_nhds, dtau_congr h1]
    simp [dtau, dx, dy]

/-- For `k > 2` the operator `ξ_k` vanishes on `H_k`. -/
theorem xi_eq_zero [Γ.FiniteIndex] (hk : 2 < k) (hF : HasCuspidalShadow k ν Γ F) {τ : ℂ}
    (hτ : 0 < τ.im) : xi k F τ = 0 :=
  cuspForm_eq_zero (by linarith) hF.shadow hτ

/-- For `k > 2` every harmonic Maass form with cuspidal shadow is weakly holomorphic:
`H_k = M_k^!`. -/
theorem harmonic_iff_weaklyHolomorphic [Γ.FiniteIndex] (hν : ∀ γ ∈ Γ, ‖ν γ‖ = 1) (hk : 2 < k) :
    HasCuspidalShadow k ν Γ F ↔ IsWeaklyHolomorphic k ν Γ F := by
  rw [← ker_xi hν]
  exact ⟨fun h => ⟨h, fun _ hτ => xi_eq_zero hk h hτ⟩, fun h => h.1⟩

/-- **Proposition 4.1** (`ξ`-duality on the Weyl-vector channels), for a subgroup `Γ` of finite
index of `SL(2,ℤ)` and a unitary multiplier.

The map `k ↦ 2 - k` exchanges `3/2` and `1/2`, so `ξ_{3/2}` maps `H_{3/2}` to `S_{1/2}` and
`ξ_{1/2}` maps `H_{1/2}` to `S_{3/2}`. There are no cusp forms of the weights `-1/2` and `-7/2`.
Hence `ξ_{5/2}` and `ξ_{11/2}` vanish, and `H_{5/2} = M_{5/2}^!` and `H_{11/2} = M_{11/2}^!`. -/
theorem xi_duality [Γ.FiniteIndex] (hν : ∀ γ ∈ Γ, ‖ν γ‖ = 1) :
    (∀ F, HasCuspidalShadow (3 / 2) ν Γ F →
      IsCuspForm (1 / 2) (fun γ => conj (ν γ)) Γ (xi (3 / 2) F)) ∧
    (∀ F, HasCuspidalShadow (1 / 2) ν Γ F →
      IsCuspForm (3 / 2) (fun γ => conj (ν γ)) Γ (xi (1 / 2) F)) ∧
    (∀ g, IsCuspForm (-1 / 2) ν Γ g → ∀ τ : ℂ, 0 < τ.im → g τ = 0) ∧
    (∀ g, IsCuspForm (-7 / 2) ν Γ g → ∀ τ : ℂ, 0 < τ.im → g τ = 0) ∧
    (∀ F, HasCuspidalShadow (5 / 2) ν Γ F → ∀ τ : ℂ, 0 < τ.im → xi (5 / 2) F τ = 0) ∧
    (∀ F, HasCuspidalShadow (11 / 2) ν Γ F → ∀ τ : ℂ, 0 < τ.im → xi (11 / 2) F τ = 0) ∧
    (∀ F, HasCuspidalShadow (5 / 2) ν Γ F ↔ IsWeaklyHolomorphic (5 / 2) ν Γ F) ∧
    (∀ F, HasCuspidalShadow (11 / 2) ν Γ F ↔ IsWeaklyHolomorphic (11 / 2) ν Γ F) := by
  refine ⟨fun F h => ?_, fun F h => ?_, fun g h τ hτ => cuspForm_eq_zero (by norm_num) h hτ,
    fun g h τ hτ => cuspForm_eq_zero (by norm_num) h hτ,
    fun F h τ hτ => xi_eq_zero (by norm_num) h hτ, fun F h τ hτ => xi_eq_zero (by norm_num) h hτ,
    fun F => harmonic_iff_weaklyHolomorphic hν (by norm_num),
    fun F => harmonic_iff_weaklyHolomorphic hν (by norm_num)⟩
  · have := h.shadow
    rwa [show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num] at this
  · have := h.shadow
    rwa [show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num] at this

/-! ### Cusp forms at the dual weights of the bottom pair -/

/-- The product of two cusp forms is a cusp form, with the sum of the weights and the product of the
multipliers. -/
lemma isCuspForm_mul {w' : ℝ} {ν' : SL(2, ℤ) → ℂ} {g' : ℂ → ℂ} (h : IsCuspForm w ν Γ g)
    (h' : IsCuspForm w' ν' Γ g') :
    IsCuspForm (w + w') (fun γ => ν γ * ν' γ) Γ (fun τ => g τ * g' τ) := by
  have h1 : ∀ (A : SL(2, ℤ)) (τ : ℂ), 0 < τ.im →
      atCusp (w + w') (fun τ => g τ * g' τ) A τ = atCusp w g A τ * atCusp w' g' A τ := by
    intro A τ hτ
    rw [atCusp, atCusp, atCusp, ofReal_add, neg_add, cpow_add _ _ (den_ne_zero A hτ.ne')]
    ring
  refine ⟨⟨h.holo.mul h'.holo, fun γ hγ => ?_, fun γ hγ τ hτ => ?_, fun A => ?_⟩,
    fun A ε hε => ?_⟩
  · rw [norm_mul, h.norm_mult γ hγ, h'.norm_mult γ hγ, one_mul]
  · rw [h.law γ hγ τ hτ, h'.law γ hγ τ hτ, ofReal_add, cpow_add _ _ (den_ne_zero γ hτ.ne')]
    ring
  · obtain ⟨C, Y, hC⟩ := h.bdd A
    obtain ⟨C', Y', hC'⟩ := h'.bdd A
    refine ⟨|C| * |C'|, max (max Y Y') 1, fun τ hτ => ?_⟩
    have h2 := (le_max_left _ _).trans hτ
    rw [h1 A τ (one_pos.trans_le ((le_max_right _ _).trans hτ)), norm_mul]
    exact mul_le_mul ((hC τ ((le_max_left _ _).trans h2)).trans (le_abs_self _))
      ((hC' τ ((le_max_right _ _).trans h2)).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
  · obtain ⟨Y, hY⟩ := h.zero A ε hε
    obtain ⟨Y', hY'⟩ := h'.zero A 1 one_pos
    refine ⟨max (max Y Y') 1, fun τ hτ => ?_⟩
    have h2 := (le_max_left _ _).trans hτ
    rw [h1 A τ (one_pos.trans_le ((le_max_right _ _).trans hτ)), norm_mul]
    simpa using mul_le_mul (hY τ ((le_max_left _ _).trans h2)) (hY' τ ((le_max_right _ _).trans h2))
      (norm_nonneg _) hε.le

/-- The remark after Proposition 4.1: at the dual weights `1/2` and `3/2` of the bottom pair there
are nonzero cusp forms for suitable multipliers, already on the full modular group. The examples
are `η` and `η³`; they have no zeros in the upper half-plane. -/
theorem exists_cuspForm_bottom : ∃ ν : SL(2, ℤ) → ℂ,
    IsCuspForm (1 / 2) ν ⊤ ModularForm.eta ∧
    IsCuspForm (3 / 2) (fun γ => ν γ ^ 3) ⊤ (fun τ => ModularForm.eta τ ^ 3) ∧
    ∀ τ : ℂ, 0 < τ.im → ModularForm.eta τ ≠ 0 := by
  obtain ⟨ν, h⟩ := eta_isCuspForm (N := 1) one_pos
  have h1 : CongruenceSubgroup.Gamma0 1 = ⊤ := by
    ext γ
    simp [CongruenceSubgroup.Gamma0_mem, Subsingleton.elim _ (0 : ZMod 1)]
  rw [h1] at h
  have h2 : (fun τ => ModularForm.eta (((1 : ℕ) : ℂ) * τ)) = ModularForm.eta := by
    funext τ; rw [Nat.cast_one, one_mul]
  rw [h2] at h
  refine ⟨ν, h, ?_, fun τ hτ => ModularForm.eta_ne_zero hτ⟩
  have h3 := isCuspForm_mul (isCuspForm_mul h h) h
  rw [show (1 / 2 + 1 / 2 + 1 / 2 : ℝ) = 3 / 2 by norm_num] at h3
  have h4 : (fun γ => ν γ * ν γ * ν γ) = fun γ => ν γ ^ 3 := by funext γ; ring
  have h5 : (fun τ => ModularForm.eta τ * ModularForm.eta τ * ModularForm.eta τ) =
      fun τ => ModularForm.eta τ ^ 3 := by funext γ; ring
  rwa [h4, h5] at h3

end ShadowLine
