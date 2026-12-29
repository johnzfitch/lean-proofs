/-
"Classical Foundations", Section 5: Lemma 5.9, Theorem 5.10 and Corollaries 5.11 and 5.12 in the
formulation of this paper.

The first paper has the same results with the norm `‖R‖² + E(R) + ‖L_k R‖²`. Here the graph norm is
`‖R‖² + ‖L_k R‖²`, the energy `E(R)` is bounded separately, and Corollary 5.12 assumes `‖R‖ ≤ η` and
`E(R) ≤ η²` only. All of it follows from Parseval's identity and `E(R) = Σ λ_n |c_n|²`, which are in
the library `ContextShadow`. The last section shows that the inequality of Corollary 5.11 needs an
error in `H¹`: a step function has `R' = 0` almost everywhere.
-/
import ContextShadow.Residual
import RecencyOperator.Isolation

namespace ClassicalFoundations

open Real Set MeasureTheory RecencyOperator ContextShadow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {k ε Y : ℝ}

/-! ### Lemma 5.9 -/

/-- **Lemma 5.9.** Let `g` be a cusp form of weight `2-k` for `Γ₀(N)` whose multiplier is trivial
at `(1,1;0,1)` and `(1,0;-N,1)`, and `0 < ε < Y`. There is a constant `K`, which depends on `k`,
`ε`, `Y` and `g`, such that for every partition of `[ε, Y]` with steps at most `δ` the quadrature
residual `R = 𝒢_M - 𝒢` is in `H²`, and `‖R‖² + ‖L_k R‖²` and the energy `E(R) = ∫ |R'|² y^k dy`
are at most
`K (δ² + e^{-2πY} + e^{-2π/(Nε)})²`. This holds for every real `k`. -/
theorem graph_norm_control {g : ℂ → ℂ} {N : ℕ} (hN : 0 < N)
    {ν : Matrix.SpecialLinearGroup (Fin 2) ℤ → ℂ}
    (h : IsCuspForm (2 - k) ν (CongruenceSubgroup.Gamma0 N) g) (hνT : ν ModularGroup.T = 1)
    (hνL : ν (lowerN N) = 1) (hε : 0 < ε) (hY : ε < Y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (δ : ℝ) (M : ℕ) (r : ℕ → ℝ), IsMesh M r ε Y δ →
      H2Dom k ε Y (shadowResidual k g M r) (deriv (shadowResidual k g M r)) ∧
      normSq k ε Y (shadowResidual k g M r) +
          normSq k ε Y (recOp k (deriv (shadowResidual k g M r))) ≤ K * errScale N ε Y δ ^ 2 ∧
      energy k ε Y (shadowResidual k g M r) ≤ K * errScale N ε Y δ ^ 2 := by
  obtain ⟨K, hK, hb⟩ := graph_norm_residual hN h hνT hνL hε hY
  refine ⟨K, hK, fun δ M r hr => ?_⟩
  obtain ⟨h1, h2⟩ := hb δ M r hr
  have e1 := normSq_nonneg (k := k) hε hY (shadowResidual k g M r)
  have e2 := normSq_nonneg (k := k) hε hY (recOp k (deriv (shadowResidual k g M r)))
  have e3 := energy_nonneg (k := k) hε hY (shadowResidual k g M r)
  rw [graphNormSq] at h2
  exact ⟨h1, by linarith, by linarith⟩

/-! ### Theorem 5.10 -/

/-- **Theorem 5.10, the second bound.** If `R` satisfies the Neumann conditions `R'(ε) = R'(Y) = 0`,
then `Σ_{λ_n > Λ} |c_n|² ≤ Λ⁻² (‖R‖² + ‖L_k R‖²)`. The first bound,
`Σ_{λ_n > Λ} |c_n|² ≤ Λ⁻¹ E(R)` without a condition at the endpoints, is
`ContextShadow.spectral_tail`, and with the bound of `E(R)` for the quadrature residual it is
`ContextShadow.spectral_concentration`. That the Neumann conditions are needed is
`ContextShadow.neumann_needed`. -/
theorem spectral_tail_graph (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R')
    (h0 : R' ε = 0) (h1 : R' Y = 0) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∑' n, {n | Λ < lam k (log (Y / ε)) n}.indicator (fun n => ‖coef k ε Y R n‖ ^ 2) n ≤
      (Λ ^ 2)⁻¹ * (normSq k ε Y R + normSq k ε Y (recOp k R')) := by
  refine (spectral_tail_neumann hε hY h h0 h1 hΛ).2.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [normSq_nonneg (k := k) hε hY R]

/-! ### Corollary 5.12 -/

lemma memLp_of_formDom (hε : 0 < ε) (hY : ε < Y) {R : ℝ → E} (h : FormDom k ε Y R) :
    MemLp R 2 (muP k ε Y) := by
  have h1 := memLp_vec (k := k) hε hY (formDom_coords h).ac
  have h2 := (coords E).symm.lipschitzWith.comp_memLp (map_zero _) h1
  simpa [Function.comp_def] using h2

/-- **Corollary 5.12.** Let `R ∈ H¹([ε, Y])` with `‖R‖ ≤ η` and `E(R) ≤ η²`, and let `c_n` be its
coefficients in the eigenbasis of `L_k`. (i) `|c_n| ≤ λ_n^{-1/2} η` for `n ≥ 1`.
(ii) `Σ_{n≥1} |c_n|² ≤ λ_1⁻¹ η²`. (iii) `Σ_{λ_n > Λ} |c_n|² ≤ η²/Λ`. The last part is the text after
the corollary: `|c_n| ≤ η` for every `n`, in particular for `n = 0`. -/
theorem mode_hierarchy (hε : 0 < ε) (hY : ε < Y) {R : ℝ → E} (h : FormDom k ε Y R) {η : ℝ}
    (hη : 0 ≤ η) (h1 : √(normSq k ε Y R) ≤ η) (h2 : energy k ε Y R ≤ η ^ 2) :
    (∀ n, n ≠ 0 → ‖coef k ε Y R n‖ ≤ lam k (log (Y / ε)) n ^ (-(1 / 2) : ℝ) * η) ∧
    ∑' n, ‖coef k ε Y R (n + 1)‖ ^ 2 ≤ (lam k (log (Y / ε)) 1)⁻¹ * η ^ 2 ∧
    (∀ Λ : ℝ, 0 < Λ → ∑' n, {n | Λ < lam k (log (Y / ε)) n}.indicator
      (fun n => ‖coef k ε Y R n‖ ^ 2) n ≤ η ^ 2 / Λ) ∧
    ∀ n, ‖coef k ε Y R n‖ ≤ η := by
  have hR := memLp_of_formDom hε hY h
  have hE := hasSum_energy hε hY h
  have hl := lam_nonneg (k := k) hε hY
  refine ⟨fun n hn => ?_, ?_, fun Λ hΛ => ?_, fun n => ?_⟩
  · have hln : 0 < lam k (log (Y / ε)) n := lam_pos k (span_pos hε hY) hn
    have h3 : lam k (log (Y / ε)) n * ‖coef k ε Y R n‖ ^ 2 ≤ η ^ 2 :=
      (le_hasSum hE n fun m _ => mul_nonneg (hl m) (sq_nonneg _)).trans h2
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, ← rpow_mul_natCast hln.le]
    norm_num
    rw [rpow_neg_one, inv_mul_eq_div, le_div_iff₀ hln, mul_comm]
    exact h3
  · rw [(hasSum_nonHarmonic hε hY hR).tsum_eq]
    refine (gap_coercivity hε hY h).trans (mul_le_mul_of_nonneg_left h2 ?_)
    exact inv_nonneg.2 (hl 1)
  · rw [div_eq_inv_mul (η ^ 2)]
    exact (spectral_tail hε hY h hΛ).2.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  · have h3 := le_hasSum (hasSum_normSq hε hY hR) n fun m _ => sq_nonneg _
    exact (le_sqrt_of_sq_le h3).trans h1

/-- **Corollary 5.12(i), under the Neumann conditions**: `|c_n| ≤ λ_n⁻¹ ‖L_k R‖`. -/
theorem mode_decay_recOp (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → E} (h : H2Dom k ε Y R R')
    (h0 : R' ε = 0) (h1 : R' Y = 0) {n : ℕ} (hn : n ≠ 0) :
    ‖coef k ε Y R n‖ ≤ (lam k (log (Y / ε)) n)⁻¹ * √(normSq k ε Y (recOp k R')) := by
  have hln : 0 < lam k (log (Y / ε)) n := lam_pos k (span_pos hε hY) hn
  have h3 := coef_recOp hε hY h n
  rw [h0, h1, smul_zero, smul_zero, smul_zero, smul_zero, sub_zero, add_zero] at h3
  have h4 := le_hasSum (hasSum_normSq hε hY h.sq) n fun m _ => sq_nonneg _
  rw [← h3, norm_smul, norm_of_nonneg hln.le] at h4
  have h5 := le_sqrt_of_sq_le h4
  rwa [inv_mul_eq_div, le_div_iff₀' hln]

/-! ### Corollary 5.11 -/

/-- **Corollary 5.11.** For `R ∈ H¹([ε, Y])`, without a condition at the endpoints,
`‖P^⊥ R‖² ≤ λ_1⁻¹ E(R)`, where `P^⊥` is the projection on the orthogonal complement of the
constants, and `λ_1 > 0`. If `R` satisfies the Neumann conditions, `E(R) = ⟨L_k R, R⟩`. -/
theorem gap_stability (hε : 0 < ε) (hY : ε < Y) :
    0 < lam k (log (Y / ε)) 1 ∧
    (∀ R : ℝ → E, FormDom k ε Y R →
      normSq k ε Y (nonHarmonic k ε Y R) ≤ (lam k (log (Y / ε)) 1)⁻¹ * energy k ε Y R) ∧
    ∀ R R' : ℝ → E, H2Dom k ε Y R R' → R' ε = 0 → R' Y = 0 →
      energy k ε Y R = ∫ y in ε..Y, inner ℝ (recOp k R' y) (R y) * y ^ (k - 2) :=
  ⟨lam_pos k (span_pos hε hY) one_ne_zero, fun _ h => gap_coercivity hε hY h,
    fun _ _ h h0 h1 => energy_eq_inner_recOp hε hY h h0 h1⟩

/-- **Corollary 5.11 needs an error in `H¹`.** There is a step function `R` on `[ε, Y]` with
`R' = 0` almost everywhere, so that `∫ |R'|² y^k dy = 0`, for which `P^⊥ R` is square integrable and
`‖P^⊥ R‖ > 0`. -/
theorem gap_stability_fails (hε : 0 < ε) (hY : ε < Y) (k : ℝ) : ∃ R : ℝ → ℝ,
    (∀ᵐ y, HasDerivAt R 0 y) ∧ energy k ε Y R = 0 ∧
      IntervalIntegrable (fun y => ‖nonHarmonic k ε Y R y‖ ^ 2 * y ^ (k - 2)) volume ε Y ∧
      ¬ normSq k ε Y (nonHarmonic k ε Y R) ≤ (lam k (log (Y / ε)) 1)⁻¹ * energy k ε Y R := by
  obtain ⟨R, h1, h2, h3⟩ := isolation_step hε hY k
  have h6 : 0 < normSq k ε Y (nonHarmonic k ε Y R) := by
    refine h3.trans_le (le_of_eq ?_)
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hY.le] at hy
    have h4 := proj_const (k := k) hε hY R (hε.trans_le hy.1)
    have h5 : coef k ε Y R 0 = pip k ε Y R (phi k ε Y 0) := by
      rw [coef, pip]
      refine intervalIntegral.integral_congr fun z _ => ?_
      simp only [smul_eq_mul]; ring
    rw [nonHarmonic, h5, ← h4, norm_eq_abs, sq_abs, smul_eq_mul]
    ring
  refine ⟨R, h1, h2, ?_, by rwa [h2, mul_zero, not_le]⟩
  by_contra h7
  exact h6.ne' (intervalIntegral.integral_undef h7)

end ClassicalFoundations
