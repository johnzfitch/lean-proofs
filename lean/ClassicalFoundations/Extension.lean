/-
"Classical Foundations", Theorem 3.5, parts (i) to (iv): the holomorphic extension of the Wiener
reconstruction, its cocycle, and the completion by a prescribed shadow.

The reconstruction is `f*(y) = ∑ α_j (y + y_j)^{-k}` and its extension is
`f̂*(τ) = i^k ∑ α_j (τ + i y_j)^{-k}`. It is holomorphic and bounded on the upper half-plane, so it
lies in the coefficient module of functions of polynomial growth, and its defect
`Φ_γ = f̂*|_k γ - f̂*` is a coboundary there. A cusp form whose period cocycle differs from `Φ` by
a coboundary of the module is zero. This replaces the paper's appeal to the isomorphism of Eichler
cohomology: the library `ContextShadow` proves the injectivity that is needed.

The modulus `|f̂*(τ + n)|` tends to `0` for `n → ∞`. An invariance under a translation, up to a
factor of modulus one, would make it constant in `n`. So `f̂* + g*` never satisfies the
transformation law unless `f̂* = 0`.

The weight is any real `k > 0`, the group is a subgroup `Γ` of finite index of `SL(2,ℤ)`, and `ν` is
a multiplier of modulus one. The membership of `f̂*` in the Bergman space is in `Bergman.lean`.
-/
import ContextShadow.CocycleModule
import ContextShadow.Kernel

namespace ClassicalFoundations

open Complex Set Filter Topology ComplexConjugate MatrixGroups ContextShadow
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-! ### Definitions -/

variable {ι : Type*} [Fintype ι]

/-- The Wiener reconstruction `f*(t) = ∑ α_j (t + y_j)^{-k}` on the recency axis. -/
noncomputable def reconstruction (k : ℝ) (α : ι → ℂ) (y : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ j, α j * ((t + y j) ^ (-k) : ℝ)

/-- Its extension `f̂*(τ) = i^k ∑ α_j (τ + i y_j)^{-k}`, with the principal branch. -/
noncomputable def extension (k : ℝ) (α : ι → ℂ) (y : ι → ℝ) (τ : ℂ) : ℂ :=
  I ^ (k : ℂ) * ∑ j, α j * (τ + y j * I) ^ (-(k : ℂ))

variable {k : ℝ} {α : ι → ℂ} {y : ι → ℝ}

/-! ### Part (i): the extension -/

omit [Fintype ι] in
lemma add_mul_I_im (τ : ℂ) (s : ℝ) : (τ + s * I).im = τ.im + s := by simp

/-- **Theorem 3.5(i).** The extension agrees with the reconstruction on the imaginary axis:
`f̂*(it) = f*(t)` for `t > 0`. -/
theorem extension_axis (hy : ∀ j, 0 < y j) {t : ℝ} (ht : 0 < t) :
    extension k α y (t * I) = reconstruction k α y t := by
  rw [extension, reconstruction, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h0 : 0 < t + y j := add_pos ht (hy j)
  have h1 : (t : ℂ) * I + y j * I = ((t + y j : ℝ) : ℂ) * I := by push_cast; ring
  rw [h1, ofReal_mul_cpow h0 I_ne_zero, ofReal_cpow h0.le, ofReal_neg]
  have h2 : I ^ (k : ℂ) * I ^ (-(k : ℂ)) = 1 := by
    rw [← cpow_add _ _ I_ne_zero]; simp
  linear_combination α j * ((t + y j : ℝ) : ℂ) ^ (-(k : ℂ)) * h2

/-- **Theorem 3.5(i).** The extension is holomorphic on the upper half-plane. -/
theorem extension_differentiableOn (hy : ∀ j, 0 < y j) :
    DifferentiableOn ℂ (extension k α y) upperHalfPlaneSet := by
  unfold extension
  refine DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun j _ => ?_) _
  refine DifferentiableOn.const_mul (DifferentiableOn.cpow (by fun_prop) (by fun_prop) ?_) _
  intro τ hτ
  have hτ : 0 < τ.im := hτ
  exact Or.inr (by rw [add_mul_I_im]; exact (add_pos hτ (hy j)).ne')

omit [Fintype ι] in
/-- The identity theorem on the upper half-plane, for functions that agree on the imaginary axis. -/
lemma eqOn_of_axis {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hG : DifferentiableOn ℂ G upperHalfPlaneSet) (h : ∀ t : ℝ, 0 < t → F (t * I) = G (t * I)) :
    EqOn F G upperHalfPlaneSet := by
  have h1 : IsPreconnected upperHalfPlaneSet := (convex_halfSpace_im_gt 0).isPreconnected
  refine (hF.analyticOnNhd isOpen_upperHalfPlaneSet).eqOn_of_preconnected_of_frequently_eq
    (hG.analyticOnNhd isOpen_upperHalfPlaneSet) h1 (z₀ := I) (by rw [mem_uhp]; simp) ?_
  have h2 : Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop (𝓝[≠] I) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => ?_⟩
    · have h3 : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.const_add 1
      have h4 := ((continuous_ofReal.tendsto _).comp h3).mul_const I
      simpa using h4
    · simp only [mem_compl_iff, mem_singleton_iff]
      intro h3
      have h4 := congrArg im h3
      have h5 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [im_ofReal_mul, I_im, mul_one] at h4
      linarith
  exact h2.frequently (.of_forall fun n => h _ (by positivity))

/-- **Theorem 3.5(i), uniqueness.** A holomorphic function on the upper half-plane that agrees with
the reconstruction on the imaginary axis is the extension `f̂*`. -/
theorem extension_unique (hy : ∀ j, 0 < y j) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (h : ∀ t : ℝ, 0 < t → F (t * I) = reconstruction k α y t) :
    EqOn F (extension k α y) upperHalfPlaneSet :=
  eqOn_of_axis hF (extension_differentiableOn hy) fun t ht => by
    rw [h t ht, extension_axis hy ht]

omit [Fintype ι] in
lemma norm_cpow_shift {τ : ℂ} (hτ : 0 < τ.im) {s : ℝ} (hs : 0 < s) (k : ℝ) :
    ‖(τ + s * I) ^ (-(k : ℂ))‖ = ‖τ + s * I‖ ^ (-k) := by
  have h : τ + s * I ≠ 0 := fun h => by
    have := congrArg im h
    rw [add_mul_I_im, zero_im] at this
    linarith
  rw [norm_cpow_of_ne_zero h]
  simp [Real.rpow_neg]

omit [Fintype ι] in
lemma norm_I_cpow (k : ℝ) : ‖I ^ (k : ℂ)‖ = Real.exp 0 := by
  rw [norm_cpow_of_ne_zero I_ne_zero]; simp

/-- **Theorem 3.5, step 4 of the proof.** `f̂*` is bounded on the upper half-plane by
`∑ |α_j| y_j^{-k}`, because `|τ + i y_j| ≥ y_j` there. -/
theorem norm_extension_le (hk : 0 ≤ k) (hy : ∀ j, 0 < y j) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖extension k α y τ‖ ≤ ∑ j, ‖α j‖ * y j ^ (-k) := by
  rw [extension, norm_mul, norm_I_cpow, Real.exp_zero, one_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_cpow_shift hτ (hy j)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine Real.rpow_le_rpow_of_nonpos (hy j) ?_ (by linarith)
  have h := abs_im_le_norm (τ + y j * I)
  rw [add_mul_I_im, abs_of_pos (add_pos hτ (hy j))] at h
  linarith

/-- `f̂*(τ + x) → 0` as `x → ∞` along the reals. -/
theorem extension_tendsto (hk : 0 < k) (hy : ∀ j, 0 < y j) {τ : ℂ} (hτ : 0 < τ.im) :
    Tendsto (fun x : ℝ => extension k α y (τ + x)) atTop (𝓝 0) := by
  have h1 : ∀ j, Tendsto (fun x : ℝ => α j * (τ + x + y j * I) ^ (-(k : ℂ))) atTop (𝓝 0) := by
    intro j
    rw [← mul_zero (α j)]
    refine Tendsto.const_mul _ (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
    have h2 : ∀ x : ℝ, ‖(τ + x + y j * I) ^ (-(k : ℂ))‖ = ‖τ + x + y j * I‖ ^ (-k) :=
      fun x => norm_cpow_shift (by simpa using hτ) (hy j) k
    simp_rw [h2]
    refine (tendsto_rpow_neg_atTop hk).comp ?_
    refine tendsto_atTop_mono (f := fun x : ℝ => x + τ.re) (fun x => ?_)
      (tendsto_atTop_add_const_right _ _ tendsto_id)
    refine le_trans (le_abs_self _) (le_trans (le_of_eq ?_) (abs_re_le_norm _))
    simp [add_comm]
  have h3 := (tendsto_finsetSum Finset.univ fun j _ => h1 j).const_mul (I ^ (k : ℂ))
  simpa [extension] using h3

/-- **Theorem 3.5(iv), the last step.** If `|f̂*|` is invariant under a translation `τ ↦ τ + h` with
`h > 0`, then `f̂* = 0`: the values `|f̂*(τ + nh)|` are constant in `n` and tend to `0`. -/
theorem extension_eq_zero_of_periodic (hk : 0 < k) (hy : ∀ j, 0 < y j) {h : ℝ} (hh : 0 < h)
    (hp : ∀ τ : ℂ, 0 < τ.im → ‖extension k α y (τ + h)‖ = ‖extension k α y τ‖) {τ : ℂ}
    (hτ : 0 < τ.im) : extension k α y τ = 0 := by
  have h1 : ∀ n : ℕ, ‖extension k α y (τ + (n * h : ℝ))‖ = ‖extension k α y τ‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : τ + (((n + 1 : ℕ) : ℝ) * h : ℝ) = (τ + (n * h : ℝ)) + h := by push_cast; ring
      rw [h2, hp _ (by simpa using hτ), ih]
  have h2 : Tendsto (fun n : ℕ => (n * h : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hh
  have h3 := ((extension_tendsto (α := α) hk hy hτ).comp h2).norm
  simp only [Function.comp_def, h1, norm_zero] at h3
  exact norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h3)

/-! ### Part (ii): the cocycle -/

variable {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {g : ℂ → ℂ}

/-- The defect `Φ_γ = f̂*|_k γ - f̂*`. -/
noncomputable def defect (k : ℝ) (ν : SL(2, ℤ) → ℂ) (α : ι → ℂ) (y : ι → ℝ) (γ : SL(2, ℤ))
    (τ : ℂ) : ℂ :=
  slash k ν (extension k α y) γ τ - extension k α y τ

omit [Fintype ι] in
lemma slash_differentiableOn {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (γ : SL(2, ℤ)) : DifferentiableOn ℂ (slash k ν F γ) upperHalfPlaneSet := by
  have h1 : DifferentiableOn ℂ (fun τ => den γ τ ^ (-(k : ℂ))) upperHalfPlaneSet := by
    refine (((differentiableOn_log_den γ).const_mul (-(k : ℂ))).cexp).congr fun τ hτ => ?_
    rw [cpow_def_of_ne_zero (den_ne_zero γ (ne_of_gt hτ)), mul_comm]
  exact (h1.const_mul _).mul (hF.comp (differentiableOn_act γ) fun τ hτ => act_im_pos γ hτ)

omit [Fintype ι] in
/-- A bounded function lies in the coefficient module, and so does its image under the slash
operator. -/
lemma polyGrowth_of_bounded {F : ℂ → ℂ} {C : ℝ} (hC : ∀ τ : ℂ, 0 < τ.im → ‖F τ‖ ≤ C) :
    PolyGrowth F := by
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC I (by simp))
  refine ⟨C, 0, 0, h0, le_rfl, le_rfl, fun τ hτ => (hC τ hτ).trans ?_⟩
  simp only [neg_zero, Real.rpow_zero]
  linarith

omit [Fintype ι] in
lemma polyGrowth_slash_of_bounded (hk : 0 ≤ k) {F : ℂ → ℂ} {C : ℝ}
    (hC : ∀ τ : ℂ, 0 < τ.im → ‖F τ‖ ≤ C) (γ : SL(2, ℤ)) : PolyGrowth (slash k ν F γ) := by
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC I (by simp))
  have h1 : ∀ τ : ℂ, 0 < τ.im → ‖den γ τ ^ (-(k : ℂ))‖ ≤ 1 + τ.im ^ (-k) := by
    intro τ hτ
    have h2 := den_ne_zero γ hτ.ne'
    have h3 : ‖den γ τ ^ (-(k : ℂ))‖ = ‖den γ τ‖ ^ (-k) := by
      rw [norm_cpow_of_ne_zero h2]; simp [Real.rpow_neg]
    have h4 : 0 ≤ τ.im ^ (-k) := Real.rpow_nonneg hτ.le _
    rw [h3]
    by_cases hc : γ 1 0 = 0
    · have h5 : den γ τ = (γ 1 1 : ℂ) := by simp [den, hc]
      have h6 : (1 : ℝ) ≤ ‖den γ τ‖ := by
        rw [h5, norm_intCast]
        have h7 : γ 1 1 ≠ 0 := fun h => h2 (by rw [h5, h]; simp)
        exact_mod_cast Int.one_le_abs h7
      have := Real.rpow_le_one_of_one_le_of_nonpos h6 (by linarith : -k ≤ 0)
      linarith
    · have h5 : τ.im ≤ ‖den γ τ‖ := by
        refine le_trans ?_ (abs_im_le_norm _)
        rw [den_im, abs_mul, abs_of_pos hτ]
        have h6 : (1 : ℝ) ≤ |(γ 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc
        nlinarith
      have := Real.rpow_le_rpow_of_nonpos hτ h5 (by linarith : -k ≤ 0)
      linarith
  refine ⟨‖(ν γ)⁻¹‖ * C, 0, k, by positivity, le_rfl, hk, fun τ hτ => ?_⟩
  rw [slash, norm_mul, norm_mul, Real.rpow_zero]
  have h2 := hC _ (act_im_pos γ hτ)
  have h3 := h1 τ hτ
  calc _ ≤ ‖(ν γ)⁻¹‖ * (1 + τ.im ^ (-k)) * C := by gcongr
    _ = _ := by ring

omit [Fintype ι] in
lemma polyGrowth_sub {p q : ℂ → ℂ} (hp : PolyGrowth p) (hq : PolyGrowth q) :
    PolyGrowth (fun τ => p τ - q τ) := by
  obtain ⟨K₁, ρ₁, σ₁, a1, a2, a3, h1⟩ := hp
  obtain ⟨K₂, ρ₂, σ₂, b1, b2, b3, h2⟩ := hq
  have key : ∀ {x r s : ℝ}, 0 < x → 0 ≤ r → r ≤ s → x ^ r ≤ 1 + x ^ s := by
    intro x r s hx hr hrs
    have h3 : 0 ≤ x ^ s := Real.rpow_nonneg hx.le _
    rcases le_total 1 x with h | h
    · linarith [Real.rpow_le_rpow_of_exponent_le h hrs]
    · linarith [Real.rpow_le_one hx.le h hr]
  have key' : ∀ {r s : ℝ}, 0 ≤ r → r ≤ s → ∀ τ : ℂ, 0 < τ.im →
      τ.im ^ (-r) ≤ 1 + τ.im ^ (-s) := by
    intro r s hr hrs τ hτ
    have := key (inv_pos.2 hτ) hr hrs
    rwa [Real.inv_rpow hτ.le, Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le,
      ← Real.rpow_neg hτ.le] at this
  have one : ∀ {r s : ℝ}, 0 ≤ r → 0 ≤ s → ∀ τ : ℂ, 0 < τ.im →
      1 ≤ ‖τ‖ ^ r + τ.im ^ (-s) := by
    intro r s hr hs τ hτ
    have h3 : 0 ≤ ‖τ‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
    have h4 : 0 ≤ τ.im ^ (-s) := Real.rpow_nonneg hτ.le _
    rcases le_total 1 τ.im with h | h
    · have h5 : 1 ≤ ‖τ‖ := h.trans ((le_abs_self _).trans (abs_im_le_norm τ))
      linarith [Real.one_le_rpow h5 hr]
    · linarith [Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ h (by linarith : -s ≤ 0)]
  set ρ := max ρ₁ ρ₂
  set σ := max σ₁ σ₂
  have hρ : 0 ≤ ρ := a2.trans (le_max_left _ _)
  have hσ : 0 ≤ σ := a3.trans (le_max_left _ _)
  refine ⟨3 * (K₁ + K₂), ρ, σ, by positivity, hρ, hσ, fun τ hτ => ?_⟩
  have hτ0 : 0 < ‖τ‖ := hτ.trans_le ((le_abs_self _).trans (abs_im_le_norm τ))
  have e0 := one hρ hσ τ hτ
  have e1 := key hτ0 a2 (le_max_left ρ₁ ρ₂)
  have e2 := key hτ0 b2 (le_max_right ρ₁ ρ₂)
  have e3 := key' a3 (le_max_left σ₁ σ₂) τ hτ
  have e4 := key' b3 (le_max_right σ₁ σ₂) τ hτ
  set S := ‖τ‖ ^ ρ + τ.im ^ (-σ) with hS
  have f1 : ‖τ‖ ^ ρ₁ + τ.im ^ (-σ₁) ≤ 3 * S := by linarith
  have f2 : ‖τ‖ ^ ρ₂ + τ.im ^ (-σ₂) ≤ 3 * S := by linarith
  calc _ ≤ ‖p τ‖ + ‖q τ‖ := norm_sub_le _ _
    _ ≤ K₁ * (3 * S) + K₂ * (3 * S) :=
      add_le_add ((h1 τ hτ).trans (mul_le_mul_of_nonneg_left f1 a1))
        ((h2 τ hτ).trans (mul_le_mul_of_nonneg_left f2 b1))
    _ = _ := by ring

/-- **Theorem 3.5(ii), the cocycle condition** `Φ_{γδ} = Φ_γ|_k δ + Φ_δ`, for a multiplier
system `ν` on `Γ`. -/
theorem defect_mul (hm : IsMultiplier k ν Γ) (hν : ∀ γ ∈ Γ, ‖ν γ‖ = 1) {A B : SL(2, ℤ)}
    (hA : A ∈ Γ) (hB : B ∈ Γ) {τ : ℂ} (hτ : 0 < τ.im) :
    defect k ν α y (A * B) τ = slash k ν (defect k ν α y A) B τ + defect k ν α y B τ := by
  have h1 := slash_mul hm hν hA hB (extension k α y) hτ
  have h2 : slash k ν (defect k ν α y A) B τ =
      slash k ν (slash k ν (extension k α y) A) B τ - slash k ν (extension k α y) B τ := by
    simp only [slash, defect]; ring
  rw [h2, ← h1, defect, defect]; ring

/-- **Theorem 3.5(ii), the coefficient module.** `f̂*` and every `Φ_γ` are holomorphic functions of
polynomial growth on the upper half-plane. So `Φ` is a coboundary in the module `P` of these
functions, and in particular it is parabolic: `Φ_γ = p|_k γ - p` for every parabolic `γ`, here
with the same `p = f̂*` for all `γ`. -/
theorem defect_mem_module (hk : 0 ≤ k) (hy : ∀ j, 0 < y j) (γ : SL(2, ℤ)) :
    (DifferentiableOn ℂ (extension k α y) upperHalfPlaneSet ∧ PolyGrowth (extension k α y)) ∧
      DifferentiableOn ℂ (defect k ν α y γ) upperHalfPlaneSet ∧ PolyGrowth (defect k ν α y γ) := by
  have h1 := extension_differentiableOn (k := k) (α := α) hy
  have h2 : ∀ τ : ℂ, 0 < τ.im → ‖extension k α y τ‖ ≤ ∑ j, ‖α j‖ * y j ^ (-k) :=
    fun τ hτ => norm_extension_le hk hy hτ
  exact ⟨⟨h1, polyGrowth_of_bounded h2⟩, (slash_differentiableOn h1 γ).sub h1,
    polyGrowth_sub (polyGrowth_slash_of_bounded hk h2 γ) (polyGrowth_of_bounded h2)⟩

/-! ### Part (iii): the cohomology class -/

/-- **Theorem 3.5(iii).** Eichler cohomology assigns `f̂*` the zero shadow. If `g` is a cusp form of
weight `2 - k` whose period cocycle `C_γ = cocycle k g γ` has the same class as `Φ_γ` in the module
of holomorphic functions of polynomial growth, that is `C_γ - Φ_γ = p|_k γ - p` for some `p` in the
module, then `g = 0`. The sign of the cocycle has no effect, because `Φ` is a coboundary. -/
theorem shadow_of_extension_eq_zero [Γ.FiniteIndex] (hk : 0 ≤ k) (hy : ∀ j, 0 < y j)
    (hg : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g)
    (h : ∃ p : ℂ → ℂ, DifferentiableOn ℂ p upperHalfPlaneSet ∧ PolyGrowth p ∧ ∀ γ ∈ Γ, ∀ τ : ℂ,
      0 < τ.im → cocycle k g γ τ - defect k ν α y γ τ = slash k ν p γ τ - p τ) :
    ∀ τ : ℂ, 0 < τ.im → g τ = 0 := by
  obtain ⟨p, h1, h2, h3⟩ := h
  have h4 := (defect_mem_module (ν := ν) (α := α) hk hy 1).1
  have h5 : PolyGrowth fun τ => p τ - -extension k α y τ := by
    obtain ⟨K, ρ, σ, a1, a2, a3, a4⟩ := h4.2
    exact polyGrowth_sub h2 ⟨K, ρ, σ, a1, a2, a3, fun τ hτ => by simpa using a4 τ hτ⟩
  refine (extension_trivial_iff hg).1 ⟨fun τ => p τ - -extension k α y τ, h1.sub h4.1.neg, h5,
    fun γ hγ τ hτ => ?_⟩
  have h6 := h3 γ hγ τ hτ
  simp only [defect, slash] at h6 ⊢
  linear_combination h6

/-! ### Part (iv): the completion by a prescribed shadow -/

/-- **Theorem 3.5(iv), harmonicity.** For every shadow `g` for which the Eichler integral converges,
`F̂ = f̂* + g*` satisfies `Δ_k F̂ = 0`. By `IsModular.shadowDecay` this covers every cusp form, and
every modular form if `k > 1`. -/
theorem completion_harmonic (hy : ∀ j, 0 < y j) (hg : ShadowDecay k g) {τ : ℂ} (hτ : 0 < τ.im) :
    laplacian k (completion k (extension k α y) g) τ = 0 :=
  laplacian_completion (extension_differentiableOn hy) hg hτ

/-- **Theorem 3.5(iv), the defect of the completion**:
`F̂|_k γ - F̂ = Φ_γ + (g*|_k γ - g*)`, and `g*|_k γ - g*` is `-cocycle k g γ`, the negative of the
period integral `c_k ∫_{d/c}^{i∞} conj(g(-z̄)) (z+τ)^{-k} dz`. The paper writes `P_γ` for
`g*|_k γ - g*` itself, in the proof of Theorem 2.9, so its `P_γ` is `-cocycle k g γ`. -/
theorem completion_defect [Γ.FiniteIndex] (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    slash k ν (completion k (extension k α y) g) γ τ - completion k (extension k α y) g τ =
      defect k ν α y γ τ + (slash k ν (eichler k g) γ τ - eichler k g τ) ∧
    slash k ν (completion k (extension k α y) g) γ τ - completion k (extension k α y) g τ =
      defect k ν α y γ τ - cocycle k g γ τ := by
  obtain ⟨h1, h2⟩ := h.shadowLaw hγ
  have h3 := slash_eichler (h.shadowDecay hc) h1 h2 hτ
  have h4 : slash k ν (completion k (extension k α y) g) γ τ -
      completion k (extension k α y) g τ =
      defect k ν α y γ τ + (slash k ν (eichler k g) γ τ - eichler k g τ) := by
    simp only [defect, slash, completion]; ring
  exact ⟨h4, by rw [h4, h3]; ring⟩

/-- **Theorem 3.5(iv), the defect under a translation.** For `T^h ∈ Γ` the Eichler integral is
invariant, and the defect of the completion is `ν(T^h)^{-1} f̂*(τ + h) - f̂*(τ)`. With `h = 1` and
`ν(T) = 1` this is the formula `f̂*(τ + 1) - f̂*(τ)` of the paper. -/
theorem completion_defect_T [Γ.FiniteIndex] (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {h' : ℕ}
    (hγ : ModularGroup.T ^ h' ∈ Γ) {τ : ℂ} (hτ : 0 < τ.im) :
    slash k ν (eichler k g) (ModularGroup.T ^ h') τ = eichler k g τ ∧
    slash k ν (completion k (extension k α y) g) (ModularGroup.T ^ h') τ -
      completion k (extension k α y) g τ =
      (ν (ModularGroup.T ^ h'))⁻¹ * extension k α y (τ + h') - extension k α y τ := by
  obtain ⟨h1, h2⟩ := h.shadowLaw hγ
  obtain ⟨h3, h4⟩ := T_pow_apply h'
  have h5 := ModularGroup.coe_T_zpow h'
  rw [zpow_natCast] at h5
  have h6 : (ModularGroup.T ^ h' : SL(2, ℤ)) 1 0 = 0 := by simp [h5]
  have h7 := slash_eichler (h.shadowDecay hc) h1 h2 hτ
  rw [cocycle, ite_eq_left h6, neg_zero] at h7
  refine ⟨sub_eq_zero.1 h7, ?_⟩
  rw [(completion_defect h hc hγ hτ).1, h7, defect, slash, h3, h4, one_cpow]
  ring

/-- **Theorem 3.5(iv), the main point.** If the reconstruction is not identically zero, the
completion `f̂* + g*` violates the transformation law already for some translation `T^h ∈ Γ`,
whatever the prescribed shadow `g` is. If `T ∈ Γ`, then `h = 1` can be taken. -/
theorem completion_not_invariant [Γ.FiniteIndex] (hk : 0 < k) (hy : ∀ j, 0 < y j)
    (hne : ∃ t : ℝ, 0 < t ∧ reconstruction k α y t ≠ 0)
    (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) {h' : ℕ} (hh : 0 < h')
    (hγ : ModularGroup.T ^ h' ∈ Γ) :
    ∃ τ : ℂ, 0 < τ.im ∧ slash k ν (completion k (extension k α y) g) (ModularGroup.T ^ h') τ ≠
      completion k (extension k α y) g τ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht, h1⟩ := hne
  refine h1 ?_
  rw [← extension_axis hy ht]
  refine extension_eq_zero_of_periodic hk hy (h := h') (by exact_mod_cast hh) (fun τ hτ => ?_)
    (by simpa using ht)
  have h2 := (completion_defect_T (α := α) (y := y) h hc hγ hτ).2
  rw [hcon τ hτ, sub_self, eq_comm, sub_eq_zero] at h2
  have h3 := congrArg norm h2
  rwa [norm_mul, norm_inv, (h.shadowLaw hγ).1, inv_one, one_mul] at h3

/-- **Theorem 3.5(iv), the conclusion.** If the reconstruction is not identically zero, `f̂* + g*`
is not a harmonic Maass form for any subgroup `Γ` of finite index, any multiplier `ν` of modulus one
and any prescribed shadow `g`: it is harmonic, but the transformation law fails. -/
theorem completion_not_isHarmonicMaass [Γ.FiniteIndex] (hk : 0 < k) (hy : ∀ j, 0 < y j)
    (hne : ∃ t : ℝ, 0 < t ∧ reconstruction k α y t ≠ 0)
    (h : IsModular (2 - k) (fun γ => conj (ν γ)) Γ g)
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g ∨ 1 < k) :
    ¬ IsHarmonicMaass k ν Γ (completion k (extension k α y) g) := by
  intro hF
  obtain ⟨M, hM, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := Γ)) ModularGroup.T
  obtain ⟨τ, hτ, h1⟩ := completion_not_invariant hk hy hne h hc hM hmem
  have hν : ν (ModularGroup.T ^ M) ≠ 0 := fun h2 => by
    simpa [h2] using (h.shadowLaw hmem).1
  exact h1 ((slash_eq_iff hν hτ).2 (hF.law _ hmem τ hτ))

/-- The reconstruction is not identically zero as soon as the points `y_j > 0` are distinct and some
coefficient is not zero, since the functions `(t + y_j)^{-k}` are linearly independent. -/
theorem reconstruction_ne_zero (hk : 0 < k) (hy : ∀ j, 0 < y j) (hinj : Function.Injective y)
    (hα : α ≠ 0) : ∃ t : ℝ, 0 < t ∧ reconstruction k α y t ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := eichler_quadratic_form hk hinj hy (fun i => conj (α i))
  have h3 := h2 fun h => hα (funext fun i => by simpa using congrFun h i)
  have h4 : ∑ i, ∑ j, conj (α i) * conj (conj (α j)) * (((y i + y j) ^ (-k) : ℝ) : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h5 := hcon (y i) (hy i)
    rw [reconstruction] at h5
    have h6 : ∑ j, conj (α i) * conj (conj (α j)) * (((y i + y j) ^ (-k) : ℝ) : ℂ) =
        conj (α i) * ∑ j, α j * (((y i + y j) ^ (-k) : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [conj_conj]; ring
    rw [h6, h5, mul_zero]
  rw [h4] at h1
  exact h3.ne' (ofReal_eq_zero.1 h1.symm)

end ClassicalFoundations
