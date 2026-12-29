/-
"The Measure Deformation Bridge", Proposition 6.3: the truncated Wiener filter as a Galerkin
solution, and the error of the truncation in the eigenbasis of `L_k`.

* `galerkin` is the first statement, for `T_K` on `L²([ε,Y], y^{k-2}dy)`.
* `truncation_bound`, `truncation_isBigO` are the bound (4) and its rate `O(r^{-4m})`, for functions
  with values in `ℝ^d`. The bound needs `r ≥ 1`, as in the paper;
  `truncation_bound_fails` shows that it is false for `r = 0`.
* The last statement of the proposition, on the reproducing kernel space, is `rkhs_tail` in
  `Reproducing.lean`.

The work is done in the libraries `EichlerKernel` and `RecencyOperator`. In the second one the
domain of `L_k` on `[ε, Y]` consists of functions with `u'(ε) = u'(Y) = 0`, and
`IsIter k ε Y m u w` says that `u` lies in the domain of `L_k^m` and `w = L_k^m u`.
-/
import MeasureDeformation.Reproducing
import RecencyOperator.Truncation

namespace MeasureDeformation

open MeasureTheory Filter Topology Function Finset Asymptotics
open EichlerKernel (EigenSeq trunc measK opK filterOp)
open RecencyOperator (IsIter remainder vcoeff phi lam)
open scoped InnerProductSpace

variable {k ε Y : ℝ}

/-- The form `a(u,v) = ⟨T_K u, v⟩_μ + λ ⟨u, v⟩_μ` of Proposition 6.3 on `L²([ε,Y], y^{k-2}dy)`. -/
noncomputable def tikhonovForm (k ε Y lam : ℝ) (u v : Lp ℝ 2 (measK k ε Y)) : ℝ :=
  ⟪opK k ε Y u, v⟫_ℝ + lam * ⟪u, v⟫_ℝ

/-- **Proposition 6.3, first statement.** Let `ψ_n` be the eigenbasis of `T_K` with the
eigenvalues `σ_n`, and `V_r = span {ψ_0, …, ψ_{r-1}}`. The problem `a(u,v) = ⟨T_K ĝ, v⟩_μ` for all
`v ∈ V_r` has exactly one solution `u ∈ V_r`. It is the truncation of the Wiener filter
`T_K (T_K + λ)⁻¹ ĝ`, and it multiplies mode `n` of `ĝ` by `σ_n/(σ_n+λ)`. -/
theorem galerkin (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) {σ : ℕ → ℝ}
    {ψ : ℕ → Lp ℝ 2 (measK k ε Y)} (he : EigenSeq (opK k ε Y) σ ψ) {l : ℝ} (hl : 0 < l)
    (g : Lp ℝ 2 (measK k ε Y)) (r : ℕ) :
    (∀ u ∈ Submodule.span ℝ (ψ '' Set.Iio r),
      (∀ v ∈ Submodule.span ℝ (ψ '' Set.Iio r), tikhonovForm k ε Y l u v = ⟪opK k ε Y g, v⟫_ℝ) ↔
        u = trunc ψ r (filterOp (opK k ε Y) l g)) ∧
    trunc ψ r (filterOp (opK k ε Y) l g) ∈ Submodule.span ℝ (ψ '' Set.Iio r) ∧
    trunc ψ r (filterOp (opK k ε Y) l g) =
      ∑ n ∈ range r, (σ n / (σ n + l) * ⟪ψ n, g⟫_ℝ) • ψ n := by
  obtain ⟨hc, hs, -⟩ := EichlerKernel.opK_compact hk hε hY
  obtain ⟨h1, h2⟩ := he.galerkin hc hs hl g r
  exact ⟨h2, h1, he.trunc_filterOp hc hs hl g r⟩

variable {d : ℕ}

/-- **Proposition 6.3, the bound (4)**, for `r ≥ 1`. Let `ĝ : [ε,Y] → ℝ^d` lie in the domain of
`L_k^m`, which includes the Neumann conditions, and let `ĝ^{(r)}` be its truncation to
`span {v_0, …, v_{r-1}}`, with the eigenbasis `v_n = phi k ε Y n` of `L_k`. Then
`‖ĝ - ĝ^{(r)}‖² ≤ λ_r^{-2m} ‖L_k^m ĝ‖²` in `L²(y^{k-2}dy)`. -/
theorem truncation_bound (hε : 0 < ε) (hY : ε < Y) {m r : ℕ} (hr : 1 ≤ r)
    {g w : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, IsIter k ε Y m (fun y => g y i) (fun y => w y i)) :
    ∫ y in ε..Y, ‖g y - ∑ n ∈ range r, phi k ε Y n y • vcoeff k ε Y g n‖ ^ 2 * y ^ (k - 2) ≤
      lam k (Real.log (Y / ε)) r ^ (-(2 * m : ℤ)) * ∫ y in ε..Y, ‖w y‖ ^ 2 * y ^ (k - 2) := by
  have h1 := (RecencyOperator.truncation hε hY hr h).2
  rw [div_eq_inv_mul] at h1
  have e : lam k (Real.log (Y / ε)) r ^ (-(2 * m : ℤ)) =
      (lam k (Real.log (Y / ε)) r ^ (2 * m))⁻¹ := by
    rw [zpow_neg]; norm_cast
  rw [e]
  exact h1

/-- **Proposition 6.3, the rate in (4)**: the squared error is `O(r^{-4m})` as `r → ∞`. -/
theorem truncation_isBigO (hε : 0 < ε) (hY : ε < Y) {m : ℕ}
    {g w : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, IsIter k ε Y m (fun y => g y i) (fun y => w y i)) :
    (fun r : ℕ => ∫ y in ε..Y, ‖g y - ∑ n ∈ range r, phi k ε Y n y • vcoeff k ε Y g n‖ ^ 2 *
      y ^ (k - 2)) =O[atTop] fun r : ℕ => (r : ℝ) ^ (-(4 * m : ℤ)) := by
  have hint : ∀ f : ℝ → EuclideanSpace ℝ (Fin d), 0 ≤ ∫ y in ε..Y, ‖f y‖ ^ 2 * y ^ (k - 2) :=
    fun f => intervalIntegral.integral_nonneg hY.le fun y hy =>
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hε.le.trans hy.1) _)
  refine IsBigO.of_bound ((Real.log (Y / ε) / Real.pi) ^ (4 * m) *
    ∫ y in ε..Y, ‖w y‖ ^ 2 * y ^ (k - 2)) ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have h1 := RecencyOperator.truncation_rate hε hY hr h
  rw [Real.norm_of_nonneg (hint _), Real.norm_of_nonneg (by positivity)]
  refine h1.trans_eq ?_
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hr)
  have e : (r : ℝ) ^ (-(4 * m : ℤ)) = ((r : ℝ) ^ (4 * m))⁻¹ := by
    rw [zpow_neg]; norm_cast
  rw [e, show Real.log (Y / ε) / (r * Real.pi) = Real.log (Y / ε) / Real.pi * (r : ℝ)⁻¹ by
    field_simp, mul_pow, inv_pow]
  ring

/-- **Proposition 6.3, the case `m = 2`**: the rate is `O(r^{-8})`. -/
theorem truncation_isBigO_two (hε : 0 < ε) (hY : ε < Y) {g w : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, IsIter k ε Y 2 (fun y => g y i) (fun y => w y i)) :
    (fun r : ℕ => ∫ y in ε..Y, ‖g y - ∑ n ∈ range r, phi k ε Y n y • vcoeff k ε Y g n‖ ^ 2 *
      y ^ (k - 2)) =O[atTop] fun r : ℕ => (r : ℝ) ^ (-8 : ℤ) := by
  simpa using truncation_isBigO hε hY h

/-- **The bound (4) is false for `r = 0`**, so the condition `r ≥ 1` is needed. For `ĝ = 1`
and `m = 1`, `L_k ĝ = 0`, so for every value of the factor the right side is `0`, but the left side
is the mass `∫_ε^Y y^{k-2} dy > 0`. (With `λ_0 = 0` the factor `λ_0^{-2}` is not defined.) -/
theorem truncation_bound_fails (hε : 0 < ε) (hY : ε < Y) :
    lam k (Real.log (Y / ε)) 0 = 0 ∧ IsIter k ε Y 1 (fun _ => 1) (fun _ => 0) ∧
      ∀ C : ℝ, C * ∫ y in ε..Y, (0 : ℝ) ^ 2 * y ^ (k - 2) <
        ∫ y in ε..Y, (1 : ℝ) ^ 2 * y ^ (k - 2) := by
  obtain ⟨h1, -, h2⟩ := RecencyOperator.truncation_zero (k := k) hε hY
  refine ⟨by simp, h1, fun C => ?_⟩
  by_contra h
  exact h2 ⟨C, not_lt.1 h⟩

end MeasureDeformation
