/-
"Every Context Casts a Shadow", Theorem 5.9, Corollary 5.11 and Appendix C.1: the fidelity of the
modes of the kernel operator.

The operator `T_PT` on `L²([a,b], dt)` has the kernel `(2cosh((t-s)/2))^{-k}`. It is
`Top k 0 a b` in the library `EichlerKernel`, with the eigenvalues `sigma k 0 a b n` and the
orthonormal eigenfunctions `psi k 0 a b n`, whose continuous representatives are `psiFun k 0 a b n`.
That library proves every fact used here: strict total positivity of the kernel, the theorem of
Gantmacher, Krein and Kellogg, the dependence of the eigenvalues on the length of the interval, and
the counting law. This file states them in the form of the paper.
-/
import EichlerKernel.Balanced
import EichlerKernel.Counting
import EichlerKernel.Determinants
import EichlerKernel.Truncation

namespace ContextShadow

open MeasureTheory Set Filter Topology EichlerKernel
open scoped InnerProductSpace

variable {k a b lam : ℝ}

/-! ### The operator and the filter -/

/-- **Theorem 5.9, the operator.** `T_PT` has the kernel `K(t-s)` with `K(u) = (2cosh(u/2))^{-k}`,
its eigenvalues are the numbers `σ_n`, the `ψ_n` are orthonormal eigenfunctions, and every
`f ∈ L²([a,b])` is the sum of its components `⟨ψ_n, f⟩ ψ_n`. -/
theorem kernel_operator (hk : 0 < k) (hab : a < b) :
    (∀ f, Top k 0 a b f =ᵐ[lebI a b]
        fun t => ∫ s in Ioc a b, (2 * Real.cosh ((t - s) / 2)) ^ (-k) * f s) ∧
      (∀ l, (∃ u ≠ 0, Top k 0 a b u = l • u) ↔ ∃ n, l = sigma k 0 a b n) ∧
      Orthonormal ℝ (psi k 0 a b) ∧
      (∀ n, Top k 0 a b (psi k 0 a b n) = sigma k 0 a b n • psi k 0 a b n) ∧
      ∀ f, HasSum (fun n => ⟪psi k 0 a b n, f⟫_ℝ • psi k 0 a b n) f := by
  have h := eigenSeq_sigma hk hab 0
  refine ⟨fun f => (Top_ae f).trans (Eventually.of_forall fun t => ?_), eigenvalue_iff hk hab 0,
    h.orth, h.eig, fun f => ?_⟩
  · refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [aKer_zero, ptKer]
  · have h1 := (h.basis (Top_isCompact k 0 a b) fun _ => Top_injective hk hab).hasSum_repr f
    simpa [HilbertBasis.repr_apply_apply] using h1

/-- **Theorem 5.9, the balanced kernel.** The map `(U f)(t) = e^{(k-1)t/2} f(e^t)` is unitary from
`L²([ε,Y], y^{k-2} dy)` to `L²([log ε, log Y], dt)`, and it carries the operator with the balanced
kernel `(yy')^{1/2} (y+y')^{-k}` to `T_PT`. -/
theorem balanced_conjugate {ε Y : ℝ} (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ U : Lp ℝ 2 (measK k ε Y) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI (Real.log ε) (Real.log Y)),
      (∀ f, U f =ᵐ[lebI (Real.log ε) (Real.log Y)]
        fun t => Real.exp ((k - 1) * t / 2) * f (Real.exp t)) ∧
      ∀ f, U (opB k ε Y f) = Top k 0 (Real.log ε) (Real.log Y) (U f) := by
  obtain ⟨U, h1, h2, -⟩ := opB_unitary hk.le hε hY
  exact ⟨U, h1, h2⟩

/-- **Theorem 5.9, the optimal reconstruction.** For `λ > 0` the function
`g_λ = T_PT (T_PT + λ)⁻¹ g` is the only minimizer of `‖f - g‖² + λ ‖f‖²_H` over the functions `f`
with finite norm `‖f‖²_H = ∑ ⟨ψ_n, f⟩² / σ_n`, which is the norm of the reproducing kernel space
of `T_PT` (Corollary 4.4). The operator `T_PT + λ` is invertible. -/
theorem tikhonov_filter (hk : 0 < k) (hab : a < b) (hl : 0 < lam) (g : Lp ℝ 2 (lebI a b)) :
    IsUnit (Top k 0 a b + lam • (1 : Lp ℝ 2 (lebI a b) →L[ℝ] Lp ℝ 2 (lebI a b))) ∧
      Summable (fun n => ⟪psi k 0 a b n, filterOp (Top k 0 a b) lam g⟫_ℝ ^ 2 / sigma k 0 a b n) ∧
      ∀ f, Summable (fun n => ⟪psi k 0 a b n, f⟫_ℝ ^ 2 / sigma k 0 a b n) →
        f ≠ filterOp (Top k 0 a b) lam g →
        ‖filterOp (Top k 0 a b) lam g - g‖ ^ 2 +
            lam * ∑' n, ⟪psi k 0 a b n, filterOp (Top k 0 a b) lam g⟫_ℝ ^ 2 / sigma k 0 a b n <
          ‖f - g‖ ^ 2 + lam * ∑' n, ⟪psi k 0 a b n, f⟫_ℝ ^ 2 / sigma k 0 a b n := by
  have h := eigenSeq_sigma hk hab 0
  have hc := Top_isCompact k 0 a b
  have hs := Top_isSymmetric k 0 a b
  have hi : ∀ u, Top k 0 a b u = 0 → u = 0 := fun _ => Top_injective hk hab
  exact ⟨h.isUnit_add hc hs hl, (h.regular hc hs hi hl g).2.1,
    fun f hf hne => h.tikhonov hc hs hi hl g hf hne⟩

/-- **Equation (27).** The fidelity `F(φ) = ⟨T_PT (T_PT + λ)⁻¹ φ, φ⟩` of a vector is
`∑ σ_j / (σ_j + λ) ⟨φ, ψ_j⟩²`, and the fidelity of the `n`-th mode is
`F_n = F(ψ_n) = σ_n / (σ_n + λ)`. -/
theorem fidelity_formula (hk : 0 < k) (hab : a < b) (hl : 0 < lam) :
    (∀ φ, HasSum (fun j => sigma k 0 a b j / (sigma k 0 a b j + lam) * ⟪psi k 0 a b j, φ⟫_ℝ ^ 2)
        ⟪filterOp (Top k 0 a b) lam φ, φ⟫_ℝ) ∧
      (∀ φ, fidelity (sigma k 0 a b) (psi k 0 a b) lam φ =
        ⟪filterOp (Top k 0 a b) lam φ, φ⟫_ℝ) ∧
      ∀ n, fidelity (sigma k 0 a b) (psi k 0 a b) lam (psi k 0 a b n) =
        sigma k 0 a b n / (sigma k 0 a b n + lam) := by
  have h := eigenSeq_sigma hk hab 0
  have hc := Top_isCompact k 0 a b
  have hs := Top_isSymmetric k 0 a b
  have hi : ∀ u, Top k 0 a b u = 0 → u = 0 := fun _ => Top_injective hk hab
  exact ⟨h.hasSum_fidelity hc hs hi hl, h.fidelity_eq hc hs hi hl, h.fidelity_mode⟩

/-! ### Theorem 5.9(a) and (b) -/

/-- **Theorem 5.9(a), identity is preserved best.** `σ_0` is a simple eigenvalue, `ψ_0` has one
sign on the closed interval `[a,b]` (so `ψ_0 > 0` after a choice of sign), and
`F(φ) < F_0` for every unit vector `φ` that is not a multiple of `ψ_0`. -/
theorem identity_preserved_best (hk : 0 < k) (hab : a < b) (hl : 0 < lam) :
    (∀ u, Top k 0 a b u = sigma k 0 a b 0 • u → ∃ c : ℝ, u = c • psi k 0 a b 0) ∧
      psi k 0 a b 0 =ᵐ[lebI a b] psiFun k 0 a b 0 ∧ Continuous (psiFun k 0 a b 0) ∧
      ((∀ t ∈ Icc a b, 0 < psiFun k 0 a b 0 t) ∨ ∀ t ∈ Icc a b, psiFun k 0 a b 0 t < 0) ∧
      ∀ φ, ‖φ‖ = 1 → (∀ c : ℝ, φ ≠ c • psi k 0 a b 0) →
        fidelity (sigma k 0 a b) (psi k 0 a b) lam φ <
          fidelity (sigma k 0 a b) (psi k 0 a b) lam (psi k 0 a b 0) := by
  refine ⟨fun u hu => eigenspace_line hk hab hu, psi_ae hk hab 0, continuous_psiFun hab 0,
    psiFun_zero_sign hk hab 0, fun φ hφ hne => ?_⟩
  rw [(eigenSeq_sigma hk hab 0).fidelity_mode]
  exact fidelity_lt_top hk hab 0 hl hφ (by simpa using hne 1) (by simpa using hne (-1))

/-- **Theorem 5.9(b), full hierarchy.** The eigenvalues are positive, simple and strictly
decreasing, the fidelities `F_0 > F_1 > F_2 > ⋯` are strictly decreasing, and `ψ_n` has exactly `n`
zeros on `[a,b]`, all of them in `(a,b)`, and changes its sign at each. -/
theorem full_hierarchy (hk : 0 < k) (hab : a < b) (hl : 0 < lam) :
    StrictAnti (sigma k 0 a b) ∧ (∀ n, 0 < sigma k 0 a b n) ∧
      (∀ n u, Top k 0 a b u = sigma k 0 a b n • u → ∃ c : ℝ, u = c • psi k 0 a b n) ∧
      Tendsto (sigma k 0 a b) atTop (𝓝 0) ∧
      (StrictAnti fun n => sigma k 0 a b n / (sigma k 0 a b n + lam)) ∧
      ∀ n, psi k 0 a b n =ᵐ[lebI a b] psiFun k 0 a b n ∧ Continuous (psiFun k 0 a b n) ∧
        HasNodes (psiFun k 0 a b n) a b n :=
  ⟨sigma_strictAnti hk hab 0, sigma_pos hk hab 0, fun _ _ hu => eigenspace_line hk hab hu,
    sigma_tendsto_zero hk hab 0, fidelity_hierarchy hk hab 0 hl, fun n =>
    ⟨psi_ae hk hab n, continuous_psiFun hab n, psiFun_hasNodes hk hab 0 n⟩⟩

/-! ### Theorem 5.9(c) and Corollary 5.11 -/

/-- **Theorem 5.9(c), progressive resolution, the eigenvalues.** `σ_n` depends on the interval only
through `L = b - a`. It is continuous and strictly increasing in `L`, with limits `0` for `L → 0`
and `σ̂(0) = Γ(k/2)² / Γ(k)` for `L → ∞`. -/
theorem progressive_resolution (hk : 0 < k) (n : ℕ) :
    (∀ a b, a < b → sigma k 0 a b n = sigma k 0 0 (b - a) n) ∧
      ContinuousOn (fun L => sigma k 0 0 L n) (Ioi 0) ∧
      StrictMonoOn (fun L => sigma k 0 0 L n) (Ioi 0) ∧
      Tendsto (fun L => sigma k 0 0 L n) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun L => sigma k 0 0 L n) atTop (𝓝 (Real.Gamma (k / 2) ^ 2 / Real.Gamma k)) := by
  refine ⟨fun a b hab => sigma_zero_eq hk hab n,
    fun L hL => (sigma_continuousAt hk hL n).continuousWithinAt, sigma_strictMonoOn hk n,
    sigma_tendsto_zero_length hk n, ?_⟩
  rw [← symb_zero]
  exact sigma_tendsto_symb hk n

/-- **Theorem 5.9(c), the thresholds, and equation (28).** For `0 < λ < σ̂(0)` there are numbers
`0 < L*_0 < L*_1 < ⋯` such that `F_n ≥ 1/2` exactly when `L ≥ L*_n`. The equation `σ̂(ξ) = λ` has
exactly one solution `ξ_λ > 0`, and `L*_n / n → π / ξ_λ`. -/
theorem resolution_thresholds (hk : 0 < k) (hl : 0 < lam)
    (hl2 : lam < Real.Gamma (k / 2) ^ 2 / Real.Gamma k) :
    ∃ Ls : ℕ → ℝ, 0 < Ls 0 ∧ StrictMono Ls ∧
      (∀ n a b, a < b →
        (1 / 2 ≤ sigma k 0 a b n / (sigma k 0 a b n + lam) ↔ Ls n ≤ b - a)) ∧
      ∃! ξ, (0 < ξ ∧ symb k ξ = lam) ∧
        Tendsto (fun n : ℕ => Ls n / n) atTop (𝓝 (Real.pi / ξ)) := by
  rw [← symb_zero] at hl2
  refine ⟨Lstar k lam, (Lstar_spec hk hl hl2 0).1, Lstar_strictMono hk hl hl2,
    fun n a b hab => ?_, ?_⟩
  · rw [sigma_zero_eq hk hab]
    exact (Lstar_spec hk hl hl2 n).2.2 _ (sub_pos.2 hab)
  · obtain ⟨ξ, hξ, huniq⟩ := exists_unique_xi hk hl hl2
    exact ⟨ξ, ⟨hξ, Lstar_div_tendsto hk hl hξ.1 hξ.2⟩, fun η hη => huniq η hη.1⟩

/-- **Theorem 5.9(c), the last statement.** More history does not sharpen the gap between the
modes: `F_0 - F_n → 0` as `L → ∞`, because every `F_n` tends to `σ̂(0) / (σ̂(0) + λ)`. -/
theorem fidelity_gap_closes (hk : 0 < k) (hl : 0 < lam) (n : ℕ) :
    Tendsto (fun L => sigma k 0 0 L n / (sigma k 0 0 L n + lam)) atTop
        (𝓝 (symb k 0 / (symb k 0 + lam))) ∧
      Tendsto (fun L => sigma k 0 0 L 0 / (sigma k 0 0 L 0 + lam) -
        sigma k 0 0 L n / (sigma k 0 0 L n + lam)) atTop (𝓝 0) :=
  ⟨(sigma_tendsto_symb hk n).div ((sigma_tendsto_symb hk n).add_const lam)
    (add_pos (symb_pos hk 0) hl).ne', fid_sub_tendsto_zero hk hl 0 n⟩

/-- **Corollary 5.11, the thresholds.** The minimum in the definition (29) of
`L*_n(λ) = min {L > 0 : F_n(L, λ) ≥ 1/2}` exists for `0 < λ < σ̂(0)`, `L*_0 < L*_1 < ⋯`, and the
`n`-th mode is resolved exactly when `L ≥ L*_n`. -/
theorem resolution_threshold_isLeast (hk : 0 < k) (hl : 0 < lam)
    (hl2 : lam < Real.Gamma (k / 2) ^ 2 / Real.Gamma k) :
    (∀ n, IsLeast {L | 0 < L ∧ 1 / 2 ≤ sigma k 0 0 L n / (sigma k 0 0 L n + lam)}
        (Lstar k lam n)) ∧
      StrictMono (Lstar k lam) ∧
      ∀ n L, 0 < L →
        (1 / 2 ≤ sigma k 0 0 L n / (sigma k 0 0 L n + lam) ↔ Lstar k lam n ≤ L) := by
  rw [← symb_zero] at hl2
  exact ⟨Lstar_isLeast hk hl hl2, Lstar_strictMono hk hl hl2,
    fun n => (Lstar_spec hk hl hl2 n).2.2⟩

/-- **Corollary 5.11, the number of resolved modes.** The number of `n` with `F_n ≥ 1/2` is finite,
does not decrease in `L`, does not increase in `λ`, and grows like `ξ_λ L / π`. -/
theorem resolved_count (hk : 0 < k) :
    (∀ L lam : ℝ, 0 < L → 0 < lam →
        {n | 1 / 2 ≤ sigma k 0 0 L n / (sigma k 0 0 L n + lam)}.Finite) ∧
      (∀ L L' lam lam' : ℝ, 0 < L → L ≤ L' → 0 < lam' → lam' ≤ lam →
        {n | 1 / 2 ≤ sigma k 0 0 L n / (sigma k 0 0 L n + lam)}.ncard ≤
          {n | 1 / 2 ≤ sigma k 0 0 L' n / (sigma k 0 0 L' n + lam')}.ncard) ∧
      ∀ lam ξ : ℝ, 0 < lam → 0 < ξ → symb k ξ = lam →
        Tendsto (fun L : ℝ =>
          ({n | 1 / 2 ≤ sigma k 0 0 L n / (sigma k 0 0 L n + lam)}.ncard : ℝ) / L) atTop
            (𝓝 (ξ / Real.pi)) :=
  ⟨fun _ _ hL hl => resolved_finite hk hL hl,
    fun _ _ _ _ hL hLL hl' hll => resolved_ncard_mono hk hL hLL hl' hll,
    fun _ _ hl hξ h => resolved_ncard_div_tendsto hk hl hξ h⟩

/-! ### Appendix C.1 -/

/-- **Appendix C.1, strict total positivity.** The determinants of the Eichler kernel for increasing
points of `(0,∞)`, and those of the kernel `(2cosh((t-s)/2))^{-k}` for increasing real points, are
positive for every `k > 0`. -/
theorem kernel_det_pos (hk : 0 < k) {m : ℕ} :
    (∀ x z : Fin m → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < z i) → StrictMono x → StrictMono z →
        0 < (Matrix.of fun i j => (x i + z j) ^ (-k)).det) ∧
      ∀ t s : Fin m → ℝ, StrictMono t → StrictMono s →
        0 < (Matrix.of fun i j => (2 * Real.cosh ((t i - s j) / 2)) ^ (-k)).det :=
  ⟨fun x z hx hz hx1 hz1 => stp_eichler hk m x z hx hz hx1 hz1,
    fun t s ht hs => stp_ptKer hk m t s (fun _ => mem_univ _) (fun _ => mem_univ _) ht hs⟩

/-- **Appendix C.1, the determinant formula**, and the sign of the two determinants on its right
side: for increasing `y` and `s` the sign of `det[e^{-y_i s_l}]` is `(-1)^{m(m-1)/2}`. -/
theorem kernel_det_formula (hk : 0 < k) {m : ℕ} :
    (∀ x z : Fin m → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < z i) →
        (Matrix.of fun i j => (x i + z j) ^ (-k)).det = (Real.Gamma k ^ m)⁻¹ *
          ∫ u : Fin m → ℝ in {u | (∀ l, 0 < u l) ∧ StrictMono u},
            (Matrix.of fun i l => Real.exp (-(x i * u l))).det *
              (Matrix.of fun j l => Real.exp (-(z j * u l))).det * ∏ l, u l ^ (k - 1)) ∧
      ∀ x u : Fin m → ℝ, StrictMono x → StrictMono u →
        0 < (-1) ^ (m * (m - 1) / 2) * (Matrix.of fun i l => Real.exp (-(x i * u l))).det :=
  ⟨fun _ _ hx hz => det_eichler_eq hk hx hz, fun _ _ hx hu => exp_det_sign hx hu⟩

/-- **Appendix C.1, the determinants of the eigenfunctions.** With suitable signs `e_i = ±1`,
`det[e_i ψ_i(t_j)] > 0` for all `n` and all increasing points of `[a,b]`. -/
theorem eigenfunction_det_pos (hk : 0 < k) (hab : a < b) :
    ∃ e : ℕ → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧ ∀ (n : ℕ) (t : Fin n → ℝ), StrictMono t →
      (∀ i, t i ∈ Icc a b) →
        0 < (Matrix.of fun i j : Fin n => e i * psiFun k 0 a b i (t j)).det :=
  psiFun_det_pos hk hab 0

/-- **Appendix C.1, the counting law.** `#{n : σ_n(L) ≥ λ} = (ξ_λ/π) L + o(L)` with
`σ̂(ξ_λ) = λ`, and `σ_n(L) → σ̂(πx)` whenever `L → ∞` and `n/L → x`. -/
theorem counting_law (hk : 0 < k) :
    (∀ lam ξ : ℝ, 0 < lam → 0 < ξ → symb k ξ = lam →
        (fun L : ℝ => ({n | lam ≤ sigma k 0 0 L n}.ncard : ℝ) - ξ / Real.pi * L)
          =o[atTop] fun L => L) ∧
      ∀ (n : ℕ → ℕ) (L : ℕ → ℝ) (x : ℝ), Tendsto L atTop atTop →
        Tendsto (fun i => n i / L i) atTop (𝓝 x) →
        Tendsto (fun i => sigma k 0 0 (L i) (n i)) atTop (𝓝 (symb k (Real.pi * x))) := by
  refine ⟨fun lam ξ hl hξ h => ?_, fun n L x hL hn => ?_⟩
  · have h1 := resolved_ncard_div_tendsto hk hl hξ h
    rw [Asymptotics.isLittleO_iff_tendsto' ((eventually_gt_atTop 0).mono fun L hL h0 =>
      absurd h0 (ne_of_gt hL))]
    have h2 := h1.sub_const (ξ / Real.pi)
    rw [sub_self] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have h3 : {n | 1 / 2 ≤ fid (sigma k 0 0 L n) lam} = {n | lam ≤ sigma k 0 0 L n} := by
      ext n
      exact half_le_fid (sigma_pos hk hL 0 n) hl
    rw [h3, sub_div, mul_div_assoc, div_self hL.ne', mul_one]
  · rw [mul_comm]
    exact sigma_tendsto_of_ratio hk hL hn

end ContextShadow
