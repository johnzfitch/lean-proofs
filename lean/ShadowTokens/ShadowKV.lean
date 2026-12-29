/-
"Shadow KV" (paper 02 of the series), Appendix A: Theorems A.1-A.6 and Remark A.7, and from the
body the description of the modes in Section 2 and Remark 6.2. The appendix states the theorems of
"Shadow Tokens: Mathematical Proofs" in shorter form, and most of the proofs here are references to
the other files of this library.

Theorem A.4 needs the hypothesis `r ≥ 1`. Without it the inequality is false
(`kv_truncation_false_at_zero`).
-/
import ShadowTokens.Analytic
import ShadowTokens.Boundary
import ShadowTokens.Guarantee

namespace ShadowTokens

open MeasureTheory Filter Topology EichlerKernel
open RecencyOperator hiding lebI
open scoped InnerProductSpace

variable {k ε Y : ℝ} {d : ℕ}

/-! ### Section 2 -/

/-- **Section 2, the modes.** On a history `[a, b]` in the variable `t = log y`, the eigenfunction
`ψ_0` of `T_PT` has one sign; `ψ_n` has exactly `n` zeros, all inside the interval, and changes its
sign at each of them; and the one zero of `ψ_1` is the midpoint `(a + b)/2`. -/
theorem kv_modes (hk : 0 < k) {a b : ℝ} (hab : a < b) :
    ((∀ t ∈ Set.Icc a b, 0 < psiFun k 0 a b 0 t) ∨ ∀ t ∈ Set.Icc a b, psiFun k 0 a b 0 t < 0) ∧
      (∀ n, HasNodes (psiFun k 0 a b n) a b n) ∧
      ∀ t ∈ Set.Icc a b, psiFun k 0 a b 1 t = 0 ↔ t = (a + b) / 2 := by
  refine ⟨psiFun_zero_sign hk hab 0, psiFun_hasNodes hk hab 0, fun t ht => ?_⟩
  have h1 : psiFun k 0 a b 1 ((a + b) / 2) = 0 := by
    have h := psiFun_reflect hk hab 1 ((a + b) / 2)
    rw [sub_half, pow_one] at h
    linarith
  refine ⟨fun h => ?_, fun h => h ▸ h1⟩
  have h2 := psiFun_ncard_zeros hk hab 0 1
  obtain ⟨z, hz⟩ := Set.ncard_eq_one.1 h2
  have h3 : t ∈ ({z} : Set ℝ) := hz ▸ ⟨ht, h⟩
  have h4 : (a + b) / 2 ∈ ({z} : Set ℝ) := hz ▸ ⟨⟨by linarith, by linarith⟩, h1⟩
  exact (Set.mem_singleton_iff.1 h3).trans (Set.mem_singleton_iff.1 h4).symm

/-! ### Section 6 -/

/-- **Remark 6.2.** In the variable `t` the operator `T_K` is `D T_PT D` with `D = e^{-t/2}`, and if
the newest session has `y = Y ≤ 1`, then `σ_n(T_PT) ≤ σ_n(T_K)` and `F_n(T_PT) ≤ F_n(T_K)` for every
`λ > 0`. The inequalities are strict. -/
theorem kv_conservative (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) (hY1 : Y ≤ 1) :
    Top k 1 (Real.log ε) (Real.log Y) = mulD 1 (Real.log ε) (Real.log Y) ∘L
        Top k 0 (Real.log ε) (Real.log Y) ∘L mulD 1 (Real.log ε) (Real.log Y) ∧
      ∀ l : ℝ, 0 < l → ∀ n,
        sigma k 0 (Real.log ε) (Real.log Y) n < sigma k 1 (Real.log ε) (Real.log Y) n ∧
          fid (sigma k 0 (Real.log ε) (Real.log Y) n) l <
            fid (sigma k 1 (Real.log ε) (Real.log Y) n) l :=
  ⟨(hierarchy_along_deformation hk (Real.log_lt_log hε hY) 1 one_pos).1,
    fun _ hl n => fidelity_lower_bound hk hε hY hY1 hl n⟩

/-! ### Appendix A -/

/-- **Theorem A.1.** For the piecewise constant session shadow `g_S = ∑_j h_j 1_{[y_{j-1}, y_j)}`:
`ĉ_n = ∑_j h_j ∫_{y_{j-1}}^{y_j} ψ_n y^{k-2} dy = c_n` exactly, and likewise with `v_n` in place of
`ψ_n`. -/
theorem kv_accumulation (hε : 0 < ε) (hY : ε < Y) {N : ℕ} {y : ℕ → ℝ} (hy : IsPartition ε Y N y)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    (∑ j : Fin N, (∫ z in y j..y (j + 1), psiY k ε Y n z * z ^ (k - 2)) • h j =
      ∫ z in ε..Y, (psiY k ε Y n z * z ^ (k - 2)) • stepShadow y h z) ∧
    ∑ j : Fin N, (∫ z in y j..y (j + 1), phi k ε Y n z * z ^ (k - 2)) • h j =
      ∫ z in ε..Y, (phi k ε Y n z * z ^ (k - 2)) • stepShadow y h z :=
  ⟨(accumulation_kernel hε hY hy h n).symm, (accumulation_robin hε hY hy h n).symm⟩

/-- **Theorem A.2.** Let the `y_j` be the `(j - 1/2)/N` quantiles of `μ_k` on `[ε, Y]`. With the
Petersson weights `w_j = y_j^{2-k} / ∑_i y_i^{2-k}` the sum `∑_j w_j φ(y_j)` is the mean of `φ ∈ C²`
with respect to `dy`, up to `O(δ²)`, where `δ` is the largest spacing (so `N ≥ 2`). Among weights
proportional to a continuous positive function `ω` of `y_j` they are the only ones whose sums tend
to that mean for every continuous `φ`. -/
theorem kv_weights (hε : 0 < ε) (hY : ε < Y) (k : ℝ) :
    (∀ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Set.Icc ε Y) →
      ∃ C, ∀ (N : ℕ) (y : ℕ → ℝ) (δ : ℝ), IsQuantiles (fun y => y ^ (k - 2)) ε Y N y →
        IsGreatest (spacings y N) δ →
        |∑ j ∈ Finset.range N, y j ^ (2 - k) / (∑ i ∈ Finset.range N, y i ^ (2 - k)) * φ (y j) -
          1 / (Y - ε) * ∫ z in ε..Y, φ z| ≤ C * δ ^ 2) ∧
    ∀ (ω : ℝ → ℝ) (y : ℕ → ℕ → ℝ), ContinuousOn ω (Set.Icc ε Y) →
      (∀ x ∈ Set.Icc ε Y, 0 < ω x) →
      (∀ N, IsQuantiles (fun x => x ^ (k - 2)) ε Y N (y N)) →
      ((∀ φ, ContinuousOn φ (Set.Icc ε Y) → Tendsto (fun N => ∑ j ∈ Finset.range N,
          ω (y N j) / (∑ i ∈ Finset.range N, ω (y N i)) * φ (y N j)) atTop
            (𝓝 (1 / (Y - ε) * ∫ x in ε..Y, φ x))) ↔
        ∃ c > 0, ∀ x ∈ Set.Icc ε Y, ω x = c * x ^ (2 - k)) :=
  ⟨fun _ hφ => petersson_quadrature hε hY k hφ,
    fun _ _ hω hω0 h => petersson_unique hε hY k hω hω0 h⟩

/-- **The text after Theorem A.2.** For sessions equally spaced in time, which have the density
`dy/y`, the weights `y_j^{k-1}` give the mean with respect to `dμ_k`, and they are the Petersson
weights exactly at `k = 3/2`. -/
theorem kv_equal_spacing (hε : 0 < ε) (hY : ε < Y) (k : ℝ) :
    (∀ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Set.Icc ε Y) →
      ∃ C, ∀ (N : ℕ) (y : ℕ → ℝ) (δ : ℝ), IsQuantiles (fun y => 1 / y) ε Y N y →
        IsGreatest (spacings y N) δ →
        |∑ j ∈ Finset.range N, y j ^ (k - 1) / (∑ i ∈ Finset.range N, y i ^ (k - 1)) * φ (y j) -
          (∫ z in ε..Y, φ z * z ^ (k - 2)) / ∫ z in ε..Y, z ^ (k - 2)| ≤ C * δ ^ 2) ∧
    ((∃ c, ∀ y ∈ Set.Icc ε Y, y ^ (k - 1) = c * y ^ (2 - k)) ↔ k = 3 / 2) :=
  ⟨fun _ hφ => equal_spacing_quadrature hε hY k hφ, (equal_spacing_eq_petersson_iff hε hY k).1⟩

/-- **Theorem A.3**, for `T_PT` (`opB`) and for `T_K` (`opK`). For every complete list of
eigenvalues and eigenfunctions the eigenvalues are positive and strictly decreasing, the
eigenfunction of index `n` has exactly `n` zeros, and `F_n = σ_n / (σ_n + λ)` is strictly decreasing
in `n` for every `λ > 0`. -/
theorem kv_hierarchy (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) {σ : ℕ → ℝ}
    {ψ : ℕ → Lp ℝ 2 (measK k ε Y)} :
    (EigenSeq (opB k ε Y) σ ψ → (∀ n, 0 < σ n) ∧ StrictAnti σ ∧
      (∀ n, HasNodes (efun (measK k ε Y) (kerB k) (σ n) (ψ n)) ε Y n) ∧
        ∀ l, 0 < l → StrictAnti fun n => σ n / (σ n + l)) ∧
    (EigenSeq (opK k ε Y) σ ψ → (∀ n, 0 < σ n) ∧ StrictAnti σ ∧
      (∀ n, HasNodes (efun (measK k ε Y) (kerK k) (σ n) (ψ n)) ε Y n) ∧
        ∀ l, 0 < l → StrictAnti fun n => σ n / (σ n + l)) := by
  refine ⟨fun he => ?_, fun he => ?_⟩
  · obtain ⟨-, h1, h2, h3, h4⟩ := opB_hierarchy hk hε hY he
    exact ⟨h2, h1, h3, h4⟩
  · obtain ⟨-, h1, h2, h3, h4⟩ := opK_hierarchy hk hε hY he
    exact ⟨h2, h1, h3, h4⟩

/-- **Theorem A.4.** For `ĝ` in the domain of `L_k` and `r ≥ 1`,
`‖ĝ - ĝ^{(r)}‖² ≤ λ_r^{-2} ‖L_k ĝ‖²` with `λ_r = (k-1)²/4 + r²π²/L²`, `L = log(Y/ε)`, and the
error is `O(r^{-4})`. -/
theorem kv_truncation (hε : 0 < ε) (hY : ε < Y) {g g' : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, RecencyDom k ε Y (fun y => g y i) fun y => g' y i) :
    (∀ r : ℕ, 1 ≤ r → normSq k ε Y (fun y => g y - robinTrunc k ε Y g r y) ≤
      (((k - 1) ^ 2 / 4 + r ^ 2 * Real.pi ^ 2 / Real.log (Y / ε) ^ 2) ^ 2)⁻¹ *
        ∑ i, ∫ y in ε..Y, recencyOp k (fun y => g' y i) y ^ 2 * y ^ (k - 2)) ∧
    ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r →
      normSq k ε Y (fun y => g y - robinTrunc k ε Y g r y) ≤ C / r ^ 4 := by
  have hL : 0 < Real.log (Y / ε) := Real.log_pos ((one_lt_div hε).2 hY)
  have h1 : ∀ r : ℕ, 1 ≤ r → normSq k ε Y (fun y => g y - robinTrunc k ε Y g r y) ≤
      (((k - 1) ^ 2 / 4 + r ^ 2 * Real.pi ^ 2 / Real.log (Y / ε) ^ 2) ^ 2)⁻¹ *
        ∑ i, ∫ y in ε..Y, recencyOp k (fun y => g' y i) y ^ 2 * y ^ (k - 2) := fun r hr => by
    have h2 := truncation_bound_one hε hY hr h
    rwa [lam_of_ne_zero k _ (Nat.one_le_iff_ne_zero.1 hr)] at h2
  refine ⟨h1, (Real.log (Y / ε) / Real.pi) ^ 4 *
    ∑ i, ∫ y in ε..Y, recencyOp k (fun y => g' y i) y ^ 2 * y ^ (k - 2),
    fun r hr => (h1 r hr).trans ?_⟩
  have h3 : 0 ≤ ∑ i, ∫ y in ε..Y, recencyOp k (fun y => g' y i) y ^ 2 * y ^ (k - 2) :=
    Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg hY.le fun y hy =>
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hε.le.trans hy.1) _)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hπ := Real.pi_pos
  rw [mul_div_right_comm ((Real.log (Y / ε) / Real.pi) ^ 4)]
  refine mul_le_mul_of_nonneg_right ?_ h3
  have h4 : (r ^ 2 * Real.pi ^ 2 / Real.log (Y / ε) ^ 2) ^ 2 ≤
      ((k - 1) ^ 2 / 4 + r ^ 2 * Real.pi ^ 2 / Real.log (Y / ε) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by positivity)) 2
  refine (inv_anti₀ (by positivity) h4).trans (le_of_eq ?_)
  field_simp

/-- **The bound of Theorem A.4 is false for `r = 0`**: there is a `ĝ` in the domain of `L_k` for
which `‖ĝ - ĝ^{(0)}‖²` is larger than every multiple of `‖L_k ĝ‖²` (a constant function, with
`L_k ĝ = 0`). -/
theorem kv_truncation_false_at_zero (hε : 0 < ε) (hY : ε < Y) :
    ∃ g g' : ℝ → EuclideanSpace ℝ (Fin 1),
      (∀ i, RecencyDom k ε Y (fun y => g y i) fun y => g' y i) ∧
      ∀ C : ℝ, C * ∑ i, ∫ y in ε..Y, recencyOp k (fun y => g' y i) y ^ 2 * y ^ (k - 2) <
        normSq k ε Y fun y => g y - robinTrunc k ε Y g 0 y := by
  have h1 : recencyOp k (fun _ => 0) = fun _ => 0 := by
    funext y; simp [recencyOp]
  have h2 : RecencyDom k ε Y (fun _ => 1) fun _ => 0 := by
    refine ⟨fun y _ => hasDerivWithinAt_const _ _ _, ?_, ?_, rfl, rfl⟩
    · simp only [mul_zero]
      exact ac_of_hasDerivAt hY.le (f' := fun _ => 0) (fun t => hasDerivAt_const _ _)
        continuous_const
    · rw [h1]; exact MemLp.zero'
  refine ⟨fun _ => EuclideanSpace.single 0 1, fun _ => 0, fun i => ?_, fun C => ?_⟩
  · have e : i = 0 := Subsingleton.elim _ _
    subst e
    simpa using h2
  · simpa [normSq, robinTrunc, h1] using (truncation_zero (k := k) hε hY).2.1

/-- **The text after Theorem A.4**: the step shadow of Theorem A.1 with a jump is not in the domain
of `L_k`, and the squared norm of its truncation error is `O(r^{-1})`. -/
theorem kv_step_shadow (hε : 0 < ε) (hY : ε < Y) {N : ℕ} {y : ℕ → ℝ} (hy : IsPartition ε Y N y)
    (h : Fin N → EuclideanSpace ℝ (Fin d)) :
    (∀ i j : Fin N, (j : ℕ) = i + 1 → y i < y (i + 1) → y (i + 1) < y (i + 2) → h i ≠ h j →
      ∃ l, ¬ ∃ u u', RecencyDom k ε Y u u' ∧
        (fun z => stepShadow y h z l) =ᵐ[volume.restrict (Set.Ioc ε Y)] u) ∧
    ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r → normSq k ε Y (fun z => stepShadow y h z -
      robinTrunc k ε Y (stepShadow y h) r z) ≤ C / r := by
  refine ⟨fun i j hij h1 h2 hne => stepShadow_not_mem hy h hij h1 h2 hne, ?_⟩
  obtain ⟨C, -, hC⟩ := stepShadow_tail (k := k) hε hY hy h
  exact ⟨C, hC⟩

lemma lam_one_ge (hε : 0 < ε) (hY : ε < Y) :
    (k - 1) ^ 2 / 4 ≤ lam k (Real.log (Y / ε)) 1 := by
  have := Real.log_pos ((one_lt_div hε).2 hY)
  rw [lam_of_ne_zero k _ one_ne_zero]
  exact le_add_of_nonneg_right (by positivity)

/-- **Theorem A.5.** Decompose `R = R_0 v_0 + R_⊥`. Then (a) `‖R_0‖ ≤ ‖R‖`; (b)
`‖R_⊥‖² ≤ λ_1^{-1} ⟨L_k R, R⟩` for `R` in the form domain, where the form is `∫ y^k ‖R'‖² dy`, and
it is `⟨L_k R, R⟩` for `R` in the domain of `L_k`; (c) `λ_1 ≥ (k-1)²/4`; (d) for `r ≥ 1` truncation
contributes no error in the ground state. -/
theorem kv_ground_state (hε : 0 < ε) (hY : ε < Y) :
    (∀ R : ℝ → EuclideanSpace ℝ (Fin d), MemLp R 2 (muP k ε Y) →
      ‖robinCoeff k ε Y R 0‖ ≤ √(normSq k ε Y R)) ∧
    (∀ R : ℝ → EuclideanSpace ℝ (Fin d), FormDom k ε Y R →
      normSq k ε Y (fun y => R y - phi k ε Y 0 y • robinCoeff k ε Y R 0) ≤
        (lam k (Real.log (Y / ε)) 1)⁻¹ * energy k ε Y R) ∧
    (∀ R R' : ℝ → EuclideanSpace ℝ (Fin d),
      (∀ i, RecencyDom k ε Y (fun y => R y i) fun y => R' y i) → FormDom k ε Y R ∧
        energy k ε Y R =
          ∑ i, ∫ y in ε..Y, recencyOp k (fun y => R' y i) y * R y i * y ^ (k - 2)) ∧
    (k - 1) ^ 2 / 4 ≤ lam k (Real.log (Y / ε)) 1 ∧
    ∀ R : ℝ → EuclideanSpace ℝ (Fin d), MemLp R 2 (muP k ε Y) → ∀ r : ℕ, 1 ≤ r →
      robinCoeff k ε Y (fun y => R y - robinTrunc k ε Y R r y) 0 = 0 :=
  ⟨fun _ hR => ground_state_bessel hε hY hR, fun _ hR => ground_state_gap hε hY hR,
    fun _ _ h => energy_eq_inner_op hε hY h,
    lam_one_ge hε hY,
    fun _ hR _ hr => (ground_state_retained hε hY hR hR hr).1⟩

/-- **The text after Theorem A.5**: truncation in the basis `ψ_n` with `r ≥ 1` keeps the coefficient
on `ψ_0`, and `F_0 > F_n` for `n ≥ 1`. -/
theorem kv_subject (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) {σ : ℕ → ℝ}
    {ψ : ℕ → Lp ℝ 2 (measK k ε Y)} (he : EigenSeq (opB k ε Y) σ ψ) {l : ℝ} (hl : 0 < l)
    {g : ℝ → EuclideanSpace ℝ (Fin d)} (hg : MemLp g 2 (measK k ε Y)) {r : ℕ} (hr : 1 ≤ r) :
    modeCoeff ψ (modeTrunc ψ g r) 0 = modeCoeff ψ g 0 ∧ ∀ n, 1 ≤ n → fid (σ n) l < fid (σ 0) l :=
  identity_retained hk hε hY he hl hg hr

/-- **Theorem A.6(a).** Let `k > 0`. On the whole line the convolution `T_PT` by
`(2 cosh(u/2))^{-k}` is the unique bounded operator that commutes with translations and has the
symbol `σ̂(ξ) = |Γ(k/2 + iξ)|² / Γ(k)`. It equals `h(L_k)`: with `R = (L_k + 1)⁻¹`,
`L_k = -∂² + V_0` in the variable `t`, `T_PT = H(R)` where `H(x) = h(1/x - 1)` on the spectrum of
`R`, and `h(λ) = |Γ(k/2 + i√(λ - V_0))|² / Γ(k)`, `V_0 = (k-1)²/4`. And `σ̂` is strictly decreasing
in `|ξ|`. -/
theorem kv_symbol (hk : 0 < k) :
    (∃! T : L2C →L[ℂ] L2C, IsConvolution k T) ∧ (∃! R : L2C →L[ℂ] L2C, IsResolvent k R) ∧
      (∀ T : L2C →L[ℂ] L2C, IsConvolution k T ↔ CommutesWithTranslations T ∧ HasSymbol T fun ξ =>
        ((‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k : ℝ) : ℂ)) ∧
      (∀ T R : L2C →L[ℂ] L2C, IsConvolution k T → IsResolvent k R → T = cfc (hresC k) R) ∧
      (∀ x : ℝ, 0 < x → x ≤ (1 + V0 k)⁻¹ → hresC k x = ((‖Complex.Gamma (k / 2 +
        √(1 / x - 1 - V0 k) * Complex.I)‖ ^ 2 / Real.Gamma k : ℝ) : ℂ)) ∧
      ∀ ξ η : ℝ, |ξ| < |η| → ‖Complex.Gamma (k / 2 + η * Complex.I)‖ ^ 2 / Real.Gamma k <
        ‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := whole_line hk
  refine ⟨h1, h2, h3, h4, fun x hx _ => ?_, h5⟩
  rw [hresC, Complex.ofReal_re, hres, ite_eq_right hx.not_ge, one_div]
  rfl

/-- **Theorem A.6(b).** On `[a, b] = [log ε, log Y]` the operator `T_PT` is the compression of the
operator on the line. Its eigenvalues are simple, decay geometrically and are strictly ordered. For
`k > 1` neither `T_PT` nor `T_K` commutes with `L_k`. -/
theorem kv_bounded (hk : 1 < k) (hε : 0 < ε) (hY : ε < Y) :
    (∀ T : L2C →L[ℂ] L2C, IsConvolution k T → ∀ u, ∀ᵐ t ∂(lebI (Real.log ε) (Real.log Y)),
      T ((memLp_extend u).toLp _) t = (Top k 0 (Real.log ε) (Real.log Y) u t : ℂ)) ∧
    (∀ n u, Top k 0 (Real.log ε) (Real.log Y) u = sigma k 0 (Real.log ε) (Real.log Y) n • u →
      ∃ c : ℝ, u = c • psi k 0 (Real.log ε) (Real.log Y) n) ∧
    StrictAnti (sigma k 0 (Real.log ε) (Real.log Y)) ∧
    (∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n, sigma k 0 (Real.log ε) (Real.log Y) n ≤ C * q ^ n) ∧
    ¬ CommutesWithRecency k ε Y (opB k ε Y) ∧ ¬ CommutesWithRecency k ε Y (opK k ε Y) := by
  have hk0 : 0 < k := one_pos.trans hk
  have hab : Real.log ε < Real.log Y := Real.log_lt_log hε hY
  have h1 := bounded_spectrum hk0 hab one_pos
  refine ⟨fun T hT u => compression hT u, h1.2.2.1, h1.1, ?_, (opB_not_commute hk0 hk.ne' hε hY).1,
    (opK_not_commute hk0 hε hY).1⟩
  exact sigma_le_geometric hk0 hab 0

/-- **Theorem A.6(c).** The functions of the reproducing kernel spaces of `T_PT` (`α = 0`) and `T_K`
(`α = 1`), in the variable `t`, are the restrictions to `[a, b]` of functions analytic in the strip
`|Im t| < π/2`. -/
theorem kv_analytic (hk : 0 < k) {a b : ℝ} (α : ℝ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Set.Icc a b) ℝ]
    (hH : IsKernelSpace (aKer k α) a b H) (f : H) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {t | |t.im| < Real.pi / 2} ∧
      ∀ t : Set.Icc a b, F (t : ℝ) = f t :=
  kernelSpace_analyticOnNhd hk α hH f

/-- **Remark A.7.** `T_K` is not an inverse of `L_k`, from the left or from the right, and
`σ_n λ_n → 0` for the eigenvalues `σ_n` of `T_K`, while they would be `1/λ_n` for a Green's
function. The products are at most `C qⁿ` with some `q < 1`. -/
theorem kv_not_green (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ¬ IsLeftInverse k ε Y (opK k ε Y) ∧ ¬ IsRightInverse k ε Y (opK k ε Y) ∧
      ∀ σ ψ, EigenSeq (opK k ε Y) σ ψ →
        Tendsto (fun n => σ n * lam k (Real.log (Y / ε)) n) atTop (𝓝 0) ∧
          ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n, σ n * lam k (Real.log (Y / ε)) n ≤ C * q ^ n := by
  refine ⟨(eichler_ne_green hk hε hY).2.2.2.1, (eichler_ne_green hk hε hY).2.2.2.2,
    fun σ ψ he => ?_⟩
  rw [(opK_hierarchy hk hε hY he).1]
  exact ⟨(sigma_mul_lam_tendsto_zero hk hε hY zero_le_one).1, (sigma_mul_lam_decay hk hε hY 1).1⟩

end ShadowTokens
