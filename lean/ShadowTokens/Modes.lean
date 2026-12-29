/-
"Shadow Tokens: Mathematical Proofs", Section 1: the operator `U L_k U⁻¹ = -∂_t² + V_0`, the Robin
conditions, Definition 1.1 and Remark 1.2.

The eigenvalues and eigenfunctions of `L_k` are computed in the library `RecencyOperator`. This file
states the result with the formulas of the paper on `[a, b] = [log ε, log Y]`, and proves the
formula for the overlap of `v_n` with the Neumann cosine `cos(nπ(t-a)/L)`.
-/
import RecencyOperator.Eigen

namespace ShadowTokens

open Real Set MeasureTheory Filter Topology
open RecencyOperator hiding muP

/-- The potential `V_0 = (k-1)²/4`. -/
noncomputable def V0 (k : ℝ) : ℝ := (k - 1) ^ 2 / 4

/-- The Liouville map `(U f)(t) = e^{(k-1)t/2} f(e^t)`. -/
noncomputable def liouU (k : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := exp ((k - 1) * t / 2) * f (exp t)

lemma liouU_eq (k : ℝ) (f : ℝ → ℝ) : liouU k f = liou k 1 f := by
  funext t; rw [liou_eq k one_pos]; simp [liouU]

/-- **Equation (1)**, `U L_k U⁻¹ = -∂_t² + V_0`: at the point `y = e^t`, where `f` is twice
differentiable, `U (L_k f) = -(U f)'' + V_0 (U f)`. Here `recencyOp k f'` is
`L_k f = -y^{2-k}(y^k f')'` for a function `f` with the derivative `f'`. -/
theorem schrodinger_form {k : ℝ} {f f' : ℝ → ℝ} {t : ℝ}
    (hf : ∀ᶠ y in 𝓝 (exp t), HasDerivAt f (f' y) y) (hf' : DifferentiableAt ℝ f' (exp t)) :
    liouU k (recencyOp k f') t = -deriv (deriv (liouU k f)) t + V0 k * liouU k f t := by
  have h : dil 1 t = exp t := by simp [dil]
  rw [liouU_eq, liouU_eq]
  exact liouville_normal_form one_pos (by rwa [h]) (by rwa [h])

/-- **Equation (2)**: the Neumann condition `f'(y) = 0` at `y = e^t` becomes the Robin condition
`(U f)'(t) = ((k-1)/2) (U f)(t)`. -/
theorem robin_iff_neumann {k : ℝ} {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' (exp t)) :
    deriv (liouU k f) t = (k - 1) / 2 * liouU k f t ↔ f' = 0 := by
  have h : dil 1 t = exp t := by simp [dil]
  have h1 := deriv_liou_sub (k := k) one_pos (f := f) (f' := f') (t := t) (by rwa [h])
  rw [← liouU_eq, h, shift] at h1
  have h2 := exp_pos t
  have h3 : 0 < exp t ^ ((k - 1) / 2) := rpow_pos_of_pos h2 _
  rw [← sub_eq_zero, h1]
  simp [h2.ne', h3.ne']

/-- **Definition 1.1 (Robin eigenfunctions).** On `[a, a + L]`: `v_0(t) = e^{(k-1)(t-a)/2}` and
`v_n(t) = cos(nπ(t-a)/L) + ((k-1)L/(2nπ)) sin(nπ(t-a)/L)` for `n ≥ 1`. -/
noncomputable def robinMode (k a L : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if n = 0 then exp ((k - 1) * (t - a) / 2) else
    cos (n * π * (t - a) / L) + (k - 1) * L / (2 * n * π) * sin (n * π * (t - a) / L)

lemma robinMode_eq (k a L : ℝ) (n : ℕ) (t : ℝ) :
    robinMode k a L n t = mode (shift k) L n (t - a) := by
  rw [robinMode]
  split_ifs with h
  · subst h; simp only [mode, shift]; congr 1; ring
  · rw [mode_eq _ _ h, shift]; ring

lemma hasDerivAt_robinMode (k a : ℝ) {L : ℝ} (hL : 0 < L) (n : ℕ) (t : ℝ) :
    HasDerivAt (robinMode k a L n) (dmode (shift k) L n (t - a)) t := by
  rw [show robinMode k a L n = fun t => mode (shift k) L n (t - a) from
    funext (robinMode_eq k a L n)]
  exact (hasDerivAt_mode (shift k) hL n (t - a)).comp_sub_const t a

/-- **Definition 1.1**, "these are exact": on `[a, b]`, `L = b - a`, the function `v_n` satisfies
`-v_n'' + V_0 v_n = λ_n v_n` and the Robin conditions (2) at both ends, where `λ_0 = 0` and
`λ_n = (k-1)²/4 + n²π²/L²` for `n ≥ 1`. -/
theorem robinMode_eigen (k : ℝ) {a b : ℝ} (hab : a < b) (n : ℕ) :
    (∀ t, -deriv (deriv (robinMode k a (b - a) n)) t + V0 k * robinMode k a (b - a) n t =
      (if n = 0 then 0 else (k - 1) ^ 2 / 4 + n ^ 2 * π ^ 2 / (b - a) ^ 2) *
        robinMode k a (b - a) n t) ∧
      deriv (robinMode k a (b - a) n) a = (k - 1) / 2 * robinMode k a (b - a) n a ∧
      deriv (robinMode k a (b - a) n) b = (k - 1) / 2 * robinMode k a (b - a) n b := by
  have hL := sub_pos.2 hab
  have h1 : deriv (robinMode k a (b - a) n) = fun t => dmode (shift k) (b - a) n (t - a) :=
    funext fun t => (hasDerivAt_robinMode k a hL n t).deriv
  have hl : (if n = 0 then 0 else (k - 1) ^ 2 / 4 + n ^ 2 * π ^ 2 / (b - a) ^ 2) =
      lam k (b - a) n := by
    split_ifs with h
    · subst h; simp
    · rw [lam_of_ne_zero k _ h]
  refine ⟨fun t => ?_, ?_, ?_⟩
  · have h2 := ((hasDerivAt_dmode (shift k) (shift k) hL n (t - a)).comp_sub_const t a).deriv
    rw [h1, hl, h2, robinMode_eq, lam, V0, shift]; ring
  · rw [h1, robinMode_eq]
    simpa [shift] using dmode_zero (shift k) (b - a) n
  · rw [h1, robinMode_eq]
    simpa [shift] using dmode_length (shift k) hL n

/-- **Definition 1.1**, the eigenvalues (4): the eigenvalues of `L_k` on `[ε, Y]` with Neumann
conditions are `λ_0 = 0` and `λ_n = (k-1)²/4 + n²π²/L²`, `n ≥ 1`, `L = log(Y/ε)`, and no others. -/
theorem recency_eigenvalues {k ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) (l : ℝ) :
    (∃ u u', RecencyDom k ε Y u u' ∧ (∃ y ∈ Icc ε Y, u y ≠ 0) ∧
      ∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k u' y = l * u y) ↔
      l = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ l = (k - 1) ^ 2 / 4 + n ^ 2 * π ^ 2 / log (Y / ε) ^ 2 := by
  rw [recency_eigen_iff hε hY]
  constructor
  · rintro ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact .inl (lam_zero _ _)
    · exact .inr ⟨n, hn, lam_of_ne_zero _ _ hn.ne'⟩
  · rintro (rfl | ⟨n, hn, rfl⟩)
    · exact ⟨0, (lam_zero _ _).symm⟩
    · exact ⟨n, (lam_of_ne_zero _ _ (by omega)).symm⟩

/-- **Definition 1.1**, the eigenfunctions: the normalized `v_n` lies in the domain of `L_k` and
satisfies `L_k v_n = λ_n v_n`, and every eigenfunction for the eigenvalue `λ_n` is a multiple of
`v_n` on `[ε, Y]`. So the eigenvalues are simple. -/
theorem recency_eigenfunctions {k ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) (n : ℕ) :
    (∃ u', RecencyDom k ε Y (phi k ε Y n) u' ∧ ∀ᵐ y ∂volume.restrict (Ioc ε Y),
      recencyOp k u' y = lam k (log (Y / ε)) n * phi k ε Y n y) ∧
    ∀ u u', RecencyDom k ε Y u u' → (∀ᵐ y ∂volume.restrict (Ioc ε Y),
      recencyOp k u' y = lam k (log (Y / ε)) n * u y) →
      ∃ c : ℝ, ∀ y ∈ Icc ε Y, u y = c * phi k ε Y n y := by
  refine ⟨recencyDom_phi hε hY n, fun u u' h he => ?_⟩
  obtain ⟨c, hc⟩ := recency_eigenspace hε hY h he
  set N := √(pip k ε Y (ymode k ε Y n) (ymode k ε Y n)) with hN
  have hN0 : N ≠ 0 := fun h0 => by
    have h1 := (isL2Basis_phi (k := k) hε hY).ortho n n
    rw [ite_eq_left rfl, integral_congr_ae (g := fun _ => (0 : ℝ))] at h1
    · simp at h1
    · refine (ae_muP_iff hε).2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [phi_eq hε hY n (hε.trans hy.1), ← hN, h0]; simp
  refine ⟨c * N, fun y hy => ?_⟩
  rw [hc y hy, phi_eq hε hY n (hε.trans_le hy.1), ← hN]
  field_simp

lemma integral_robinMode_mul (k a b : ℝ) (n : ℕ) (g : ℝ → ℝ) :
    ∫ t in a..b, robinMode k a (b - a) n t * g (t - a) =
      ∫ t in 0..(b - a), mode (shift k) (b - a) n t * g t := by
  simp_rw [robinMode_eq]
  rw [intervalIntegral.integral_comp_sub_right (fun t => mode (shift k) (b - a) n t * g t) a,
    sub_self]

lemma integral_robinMode_sq (k a b : ℝ) (n : ℕ) :
    ∫ t in a..b, robinMode k a (b - a) n t ^ 2 =
      ∫ t in 0..(b - a), mode (shift k) (b - a) n t ^ 2 := by
  simp_rw [robinMode_eq]
  rw [intervalIntegral.integral_comp_sub_right (fun t => mode (shift k) (b - a) n t ^ 2) a,
    sub_self]

/-- The norms after Definition 1.1: `‖v_0‖² = (e^{(k-1)L} - 1)/(k-1)` for `k ≠ 1`, and
`‖v_n‖² = (L/2)(1 + (k-1)²L²/(4n²π²))` for `n ≥ 1`. -/
theorem robinMode_norms (k : ℝ) {a b : ℝ} (hab : a < b) :
    (k ≠ 1 → ∫ t in a..b, robinMode k a (b - a) 0 t ^ 2 =
      (exp ((k - 1) * (b - a)) - 1) / (k - 1)) ∧
    ∀ n : ℕ, n ≠ 0 → ∫ t in a..b, robinMode k a (b - a) n t ^ 2 =
      (b - a) / 2 * (1 + (k - 1) ^ 2 * (b - a) ^ 2 / (4 * n ^ 2 * π ^ 2)) := by
  refine ⟨fun hk => ?_, fun n hn => ?_⟩
  · have h : shift k ≠ 0 := by rw [shift]; exact div_ne_zero (sub_ne_zero.2 hk) two_ne_zero
    rw [integral_robinMode_sq, integral_mode_zero_sq h, shift]; ring_nf
  · rw [integral_robinMode_sq, integral_mode_sq _ (sub_pos.2 hab) hn, shift]; ring

lemma integral_robinMode_sq_pos (k : ℝ) {a b : ℝ} (hab : a < b) (n : ℕ) :
    0 < ∫ t in a..b, robinMode k a (b - a) n t ^ 2 := by
  rw [integral_robinMode_sq]
  exact integral_mode_sq_pos _ (sub_pos.2 hab) n

/-- The normalized mode in the coordinate `y`: `v_n(y) = (U⁻¹ v_n)(y) / ‖v_n‖`, with
`(U⁻¹ g)(y) = y^{-(k-1)/2} g(log y)`. This is the function `phi k ε Y n` of the library
`RecencyOperator`. -/
theorem phi_eq_robinMode {k ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) (n : ℕ) {y : ℝ} (hy : 0 < y) :
    phi k ε Y n y = y ^ (-((k - 1) / 2)) * (robinMode k (log ε) (log Y - log ε) n (log y) /
      √(∫ t in log ε..log Y, robinMode k (log ε) (log Y - log ε) n t ^ 2)) := by
  rw [phi, linv, nmode, integral_robinMode_sq, robinMode_eq, log_div hy.ne' hε.ne',
    log_div (hε.trans hY).ne' hε.ne', shift]

/-- In the coordinate `y` the ground state `v_0` is constant. -/
theorem phi_zero_const {k ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y) {y y' : ℝ} (hy : 0 < y)
    (hy' : 0 < y') : phi k ε Y 0 y = phi k ε Y 0 y' := by
  rw [phi_zero hε hY hy, phi_zero hε hY hy']

/-! ### Remark 1.2 -/

/-- The Neumann cosine `φ_n(t) = cos(nπ(t-a)/L)`. -/
noncomputable def neumannCos (a L : ℝ) (n : ℕ) (t : ℝ) : ℝ := cos (n * π * (t - a) / L)

/-- The normalized overlap `⟨v_n, φ_n⟩ / (‖v_n‖ ‖φ_n‖)` in `L²([a, b], dt)`. -/
noncomputable def overlap (k a b : ℝ) (n : ℕ) : ℝ :=
  (∫ t in a..b, robinMode k a (b - a) n t * neumannCos a (b - a) n t) /
    (√(∫ t in a..b, robinMode k a (b - a) n t ^ 2) * √(∫ t in a..b, neumannCos a (b - a) n t ^ 2))

/-- **Remark 1.2.** For `n ≥ 1` the normalized overlap of `v_n` with the Neumann cosine is
`(1 + (k-1)²L²/(4n²π²))^{-1/2}`. -/
theorem overlap_eq (k : ℝ) {a b : ℝ} (hab : a < b) {n : ℕ} (hn : n ≠ 0) :
    |overlap k a b n| = (1 + (k - 1) ^ 2 * (b - a) ^ 2 / (4 * n ^ 2 * π ^ 2)) ^ (-(1 / 2) : ℝ) := by
  have hL := sub_pos.2 hab
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  set L := b - a with hLd
  set μ := n * π / L with hμ
  have hμ0 : 0 < μ := by positivity
  have hs : sin (μ * L) = 0 := by
    rw [hμ, div_mul_cancel₀ _ hL.ne']; exact sin_nat_mul_pi n
  have hv : ∀ c : ℝ, ∫ t in a..b, (cos (n * π * (t - a) / L) +
      c * sin (n * π * (t - a) / L)) * cos (n * π * (t - a) / L) = L / 2 := fun c => by
    have h1 : ∀ t, HasDerivAt (fun t => (t - a) / 2 +
        sin (μ * (t - a)) * cos (μ * (t - a)) / (2 * μ) + c * sin (μ * (t - a)) ^ 2 / (2 * μ))
        ((cos (n * π * (t - a) / L) + c * sin (n * π * (t - a) / L)) *
          cos (n * π * (t - a) / L)) t := fun t => by
      have e : n * π * (t - a) / L = μ * (t - a) := by rw [hμ]; ring
      have h0 : HasDerivAt (fun t => μ * (t - a)) μ t := by
        simpa using ((hasDerivAt_id t).sub_const a).const_mul μ
      have h2 := ((((hasDerivAt_id t).sub_const a).div_const 2).add
        ((h0.sin.mul h0.cos).div_const (2 * μ))).add
          (((h0.sin.pow 2).const_mul c).div_const (2 * μ))
      refine h2.congr_deriv ?_
      rw [e]
      have := sin_sq_add_cos_sq (μ * (t - a))
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp
      linear_combination -this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t)
      (Continuous.intervalIntegrable (by fun_prop) _ _), ← hLd, hs]
    simp
  have h1 : ∫ t in a..b, robinMode k a L n t * neumannCos a L n t = L / 2 := by
    simp only [robinMode, ite_eq_right hn, neumannCos]; exact hv _
  have h2 : ∫ t in a..b, neumannCos a L n t ^ 2 = L / 2 := by
    have := hv 0
    simp only [zero_mul, add_zero, ← sq] at this
    exact this
  have h3 := (robinMode_norms k hab).2 n hn
  rw [← hLd] at h3
  have hx : 0 < 1 + (k - 1) ^ 2 * L ^ 2 / (4 * n ^ 2 * π ^ 2) := by positivity
  have hL2 : 0 < L / 2 := by positivity
  rw [overlap, ← hLd, h1, h2, h3, abs_of_nonneg (by positivity), sqrt_mul hL2.le, rpow_neg hx.le,
    ← sqrt_eq_rpow]
  have h4 := mul_self_sqrt hL2.le
  have h5 := sqrt_pos.2 hx
  have h6 := sqrt_pos.2 hL2
  rw [div_eq_iff (by positivity)]
  set r := √(1 + (k - 1) ^ 2 * L ^ 2 / (4 * n ^ 2 * π ^ 2))
  calc L / 2 = r⁻¹ * r * (√(L / 2) * √(L / 2)) := by rw [inv_mul_cancel₀ h5.ne', h4, one_mul]
    _ = _ := by ring

/-- **Remark 1.2**, the estimate: `1 - (k-1)²L²/(8n²π²) ≤ |⟨v_n, φ_n⟩| ≤ 1` for the normalized
functions, so the overlap is `1 - O((k-1)²L²/(n²π²))`. -/
theorem overlap_bounds (k : ℝ) {a b : ℝ} (hab : a < b) {n : ℕ} (hn : n ≠ 0) :
    1 - (k - 1) ^ 2 * (b - a) ^ 2 / (8 * n ^ 2 * π ^ 2) ≤ |overlap k a b n| ∧
      |overlap k a b n| ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [overlap_eq k hab hn]
  set x := (k - 1) ^ 2 * (b - a) ^ 2 / (4 * n ^ 2 * π ^ 2) with hx
  have hx0 : 0 ≤ x := by positivity
  constructor
  · rw [show (k - 1) ^ 2 * (b - a) ^ 2 / (8 * n ^ 2 * π ^ 2) = x / 2 by rw [hx]; ring,
      rpow_neg (by linarith), ← sqrt_eq_rpow]
    have h1 : √(1 + x) ≤ 1 + x / 2 := sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have h2 : 0 < √(1 + x) := sqrt_pos.2 (by linarith)
    rw [← one_div, le_div_iff₀ h2]
    nlinarith [sq_nonneg (√(1 + x) - 1), mul_nonneg hx0 h2.le]
  · exact rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)

/-- **Remark 1.2**, after the formula: the two families agree as `n → ∞` at fixed `L`, and for `k ≠ 1`
they separate as `L → ∞` at fixed `n ≥ 1`: the overlap tends to `1` and to `0`. -/
theorem overlap_limits (k : ℝ) :
    (∀ {a b : ℝ}, a < b → Tendsto (fun n => |overlap k a b n|) atTop (𝓝 1)) ∧
      (k ≠ 1 → ∀ {n : ℕ}, n ≠ 0 → Tendsto (fun L => |overlap k 0 L n|) atTop (𝓝 0)) := by
  constructor
  · intro a b hab
    have h1 : Tendsto (fun n : ℕ => 1 - (k - 1) ^ 2 * (b - a) ^ 2 / (8 * (n : ℝ) ^ 2 * π ^ 2)) atTop
        (𝓝 1) := by
      have h2 : Tendsto (fun n : ℕ => (k - 1) ^ 2 * (b - a) ^ 2 / (8 * π ^ 2) *
          ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 ((k - 1) ^ 2 * (b - a) ^ 2 / (8 * π ^ 2) * 0)) :=
        (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
          tendsto_natCast_atTop_atTop)).const_mul _
      have h3 := h2.const_sub 1
      rw [mul_zero, sub_zero] at h3
      refine h3.congr fun n => ?_
      rw [← div_eq_mul_inv, div_div]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ne_atTop 0] with n hn using (overlap_bounds k hab hn).1
    · filter_upwards [eventually_ne_atTop 0] with n hn using (overlap_bounds k hab hn).2
  · intro hk n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hc : 0 < (k - 1) ^ 2 / (4 * n ^ 2 * π ^ 2) := by
      have := sub_ne_zero.2 hk
      positivity
    have h1 : Tendsto (fun L : ℝ => 1 + (k - 1) ^ 2 / (4 * n ^ 2 * π ^ 2) * L ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hc)
    refine ((tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).comp h1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [overlap_eq k hL hn, sub_zero, Function.comp_apply]
    ring_nf

end ShadowTokens
