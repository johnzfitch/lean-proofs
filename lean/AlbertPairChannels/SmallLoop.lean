/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Section 5: the small-loop expansion of the compact polar factor (Theorem 5.11), its form with the
channel of dimension 52 (Corollary 5.12) and the mixed second derivatives (Theorem 5.13).

For `q = exp_J(s u)` and `K = exp_J(t v)` the operator `𝔰(q) 𝔰(K)` is `exp(s L_u) exp(t L_v)`, so
the compact factor is `exp(K(s, t))` with the function `K` of Theorem 5.7 for the involution
`Z ↦ -Z*` of the operators of `J`. The mixed derivative of the logarithm is read off from the
expansion: a function of two variables that vanishes to third order has no mixed derivative.
-/
import AlbertPairChannels.LogChart
import AlbertPairChannels.Polar
import AlbertPairChannels.Channels
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J TensorProduct
open Filter Topology Asymptotics
open NormedSpace (exp)
open scoped RealInnerProductSpace

/-! ### Mixed second derivatives -/

section mixed

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- The mixed derivative `∂_s ∂_t f` at the origin. -/
noncomputable def mix (f : ℝ × ℝ → W) : W := deriv (fun s => deriv (fun t => f (s, t)) 0) 0

omit [CompleteSpace W] in
lemma mix_congr {f g : ℝ × ℝ → W} (h : ∀ᶠ p in 𝓝 0, f p = g p) : mix f = mix g := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ), f (s, t) = g (s, t) := by
    have : 𝓝 (0 : ℝ × ℝ) = 𝓝 (0 : ℝ) ×ˢ 𝓝 (0 : ℝ) := nhds_prod_eq
    rw [this] at h
    exact h.curry
  refine EventuallyEq.deriv_eq (h1.mono fun s hs => ?_)
  exact EventuallyEq.deriv_eq hs

/-- The mixed derivative of an analytic function is a value of the second derivative. -/
lemma mix_eq {f : ℝ × ℝ → W} (hf : AnalyticAt ℝ f 0) :
    mix f = fderiv ℝ (fderiv ℝ f) 0 (1, 0) (0, 1) := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), deriv (fun t => f (s, t)) 0 = fderiv ℝ f (s, 0) (0, 1) := by
    have h2 : Tendsto (fun s : ℝ => (s, (0 : ℝ))) (𝓝 0) (𝓝 0) := by
      have : Continuous fun s : ℝ => (s, (0 : ℝ)) := by fun_prop
      exact this.tendsto 0
    filter_upwards [h2.eventually hf.eventually_analyticAt] with s hs
    have h3 : HasDerivAt (fun t : ℝ => (s, t)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact (hs.differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3).deriv
  rw [mix, EventuallyEq.deriv_eq h1]
  have h3 : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) 0 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have h4 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) 0) ((0 : ℝ), (0 : ℝ)) :=
    hf.fderiv.differentiableAt.hasFDerivAt
  have h5 := (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℝ))) 0 h4 h3).clm_apply
    (hasDerivAt_const (0 : ℝ) ((0 : ℝ), (1 : ℝ)))
  refine h5.deriv.trans ?_
  rw [map_zero, add_zero]

/-- An analytic function that vanishes to third order has the mixed derivative zero. -/
lemma mix_eq_zero {f : ℝ × ℝ → W} (hf : AnalyticAt ℝ f 0) (h : f =O[𝓝 0] fun p => ‖p‖ ^ 3) :
    mix f = 0 := by
  rw [mix_eq hf]
  obtain ⟨p, hp⟩ := id hf
  obtain ⟨r, hr⟩ := id hp
  have h1 : ∀ v, fderiv ℝ (fderiv ℝ f) 0 v v = 0 := fun v => by
    have h2 := hr.factorial_smul v 2
    rw [taylor_eq_zero hp h (by norm_num) v, smul_zero, iteratedFDeriv_two_apply] at h2
    exact h2.symm
  have h2 : fderiv ℝ (fderiv ℝ f) 0 (0, 1) (1, 0) = fderiv ℝ (fderiv ℝ f) 0 (1, 0) (0, 1) := by
    have h3 : IsSymmSndFDerivAt ℝ f 0 :=
      (hf.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)
    exact h3 _ _
  have h4 := h1 ((1, 0) + (0, 1))
  rw [map_add, map_add, _root_.add_apply, _root_.add_apply, h1, h1, h2, zero_add, add_zero,
    ← two_smul ℝ] at h4
  exact (smul_eq_zero.1 h4).resolve_left two_ne_zero

lemma mix_eq_of_isBigO {f g : ℝ × ℝ → W} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (h : (fun p => f p - g p) =O[𝓝 0] fun p => ‖p‖ ^ 3) : mix f = mix g := by
  have h1 := mix_eq_zero (hf.sub hg) h
  rw [mix_eq (hf.sub hg)] at h1
  rw [mix_eq hf, mix_eq hg, ← sub_eq_zero, ← h1]
  have h2 : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), fderiv ℝ (f - g) p = fderiv ℝ f p - fderiv ℝ g p := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with p h3 h4
    exact fderiv_sub h3.differentiableAt h4.differentiableAt
  rw [EventuallyEq.fderiv_eq h2, fderiv_fun_sub hf.fderiv.differentiableAt
    hg.fderiv.differentiableAt]
  rfl

omit [CompleteSpace W] in
lemma mix_mul (w : W) : mix (fun p => (p.1 * p.2) • w) = w := by
  have h1 : ∀ s : ℝ, deriv (fun t : ℝ => (s * t) • w) 0 = s • w := fun s => by
    have h2 := ((hasDerivAt_id (0 : ℝ)).const_mul s).smul_const w
    rw [mul_one] at h2
    exact h2.deriv
  rw [mix]
  simp only [h1]
  have h2 := (hasDerivAt_id (0 : ℝ)).smul_const w
  rw [one_smul] at h2
  exact h2.deriv

end mixed

/-! ### The involution of the operators -/

/-- The involution `Z ↦ -Z*` of the operators. -/
noncomputable def θJ : (J →L[ℝ] J) →L[ℝ] (J →L[ℝ] J) where
  toFun Z := -star Z
  map_add' A B := by rw [star_add, neg_add]
  map_smul' r A := by rw [star_smul, star_trivial, smul_neg]; rfl
  cont := continuous_star.neg

lemma θJ_apply (Z : J →L[ℝ] J) : θJ Z = -star Z := rfl

/-- The automorphism `g ↦ (g*)⁻¹` of the invertible operators. -/
noncomputable def ΘJ : (J →L[ℝ] J)ˣ →* (J →L[ℝ] J)ˣ where
  toFun g :=
    { val := star (g⁻¹).val
      inv := star g.val
      val_inv := by rw [← star_mul, Units.mul_inv, star_one]
      inv_val := by rw [← star_mul, Units.inv_mul, star_one] }
  map_one' := Units.ext (star_one (J →L[ℝ] J))
  map_mul' g h := Units.ext (by
    change star ((g * h)⁻¹).val = star (g⁻¹).val * star (h⁻¹).val
    rw [mul_inv_rev, Units.val_mul, star_mul])

lemma star_exp' (Z : J →L[ℝ] J) : star (exp Z) = exp (star Z) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (J →L[ℝ] J)
  exact NormedSpace.star_exp Z

lemma ΘJ_expU (Z : J →L[ℝ] J) : ΘJ (expU Z) = expU (θJ Z) := Units.ext (by
  change star (exp (-Z)) = exp (-star Z)
  rw [star_exp', star_neg])

lemma star_inner (A : J →L[ℝ] J) (x y : J) : ⟪star A x, y⟫ = ⟪x, A y⟫ :=
  ContinuousLinearMap.adjoint_inner_left A y x

lemma star_L (x : J) : star (toC (L x)) = toC (L x) := by
  refine ContinuousLinearMap.ext fun y => ext_inner_right ℝ fun z => ?_
  rw [star_inner, toC_apply, toC_apply, L_apply, L_apply, inner_mul_right, mul_comm y x]

/-- The exponential of a symmetric operator is positive. -/
lemma exp_isPositive {Q : J →L[ℝ] J} (hQ : star Q = Q) :
    (exp Q : J →L[ℝ] J).toLinearMap.IsPositive := by
  have h1 : exp Q = exp ((1 / 2 : ℝ) • Q) * exp ((1 / 2 : ℝ) • Q) := by
    let := NormedAlgebra.restrictScalars ℚ ℝ (J →L[ℝ] J)
    rw [← NormedSpace.exp_add_of_commute (Commute.refl _), ← add_smul]
    norm_num
  have h2 : star (exp ((1 / 2 : ℝ) • Q)) = exp ((1 / 2 : ℝ) • Q) := by
    rw [star_exp', star_smul, star_trivial, hQ]
  have h3 : star (exp Q) = exp Q := by rw [star_exp', hQ]
  rw [LinearMap.isPositive_iff]
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · change ⟪exp Q x, y⟫ = ⟪x, exp Q y⟫
    rw [← star_inner, h3]
  · change 0 ≤ ⟪exp Q x, x⟫
    rw [h1]
    change 0 ≤ ⟪exp ((1 / 2 : ℝ) • Q) (exp ((1 / 2 : ℝ) • Q) x), x⟫
    rw [← h2, star_inner, h2]
    exact real_inner_self_nonneg

/-- The exponential of a skew operator is orthogonal. -/
lemma exp_orthogonal {K : J →L[ℝ] J} (hK : star K = -K) (x y : J) :
    ⟪exp K x, exp K y⟫ = ⟪x, y⟫ := by
  rw [← star_inner, star_exp', hK, exp_neg_apply]

/-! ### The compact factor of two exponentials -/

/-- `𝔰(exp_J(s u)) 𝔰(exp_J(t v)) = exp(s L_u) exp(t L_v)`. -/
lemma Ps_expJ (s : ℝ) (u : J) : toC (Ps (expJ (s • u))) = exp (s • toC (L u)) := by
  rw [Ps, P_sqrtJ_expJ, map_smul, map_smul]

/-- For small `(s, t)` the compact factor of `exp_J(s u)`, `exp_J(t v)` is the exponential of the
function `K` of Theorem 5.7. -/
theorem compact_factor (u v : J) : ∃ K : ℝ × ℝ → J →L[ℝ] J, AnalyticAt ℝ K 0 ∧ K 0 = 0 ∧
    (∀ᶠ p in 𝓝 0, F4.toCLM (Uc (expJ (p.1 • u)) (expJ (p.2 • v))) = exp (K p)) ∧
    (∀ᶠ p in 𝓝 0, K (-p) = K p) ∧
    (∀ q : FormalMultilinearSeries ℝ (ℝ × ℝ) (J →L[ℝ] J), HasFPowerSeriesAt K q 0 → ∀ k,
      Odd k → ∀ v, (q k fun _ => v) = 0) ∧
    (fun p : ℝ × ℝ => K p - (1 / 2 * (p.1 * p.2)) • toC (br u v)) =O[𝓝 0] fun p => ‖p‖ ^ 4 := by
  have hX : ∀ x, θJ (toC (L x)) = -toC (L x) := fun x => by rw [θJ_apply, star_L]
  obtain ⟨Q, K, -, h1, -, h2, h3, h4, h5, -, -, h6, -, h7, h8⟩ :=
    parity θJ (fun Z => by rw [θJ_apply, θJ_apply, star_neg, star_star, neg_neg]) ΘJ ΘJ_expU
      (hX u) (hX v)
  refine ⟨K, h1, h2, ?_, h6, h7, ?_⟩
  · filter_upwards [h5] with p hp
    have hQ : star (Q p) = Q p := by
      have := h3 p
      rw [θJ_apply] at this; exact neg_injective this
    have hK : star (K p) = -K p := by
      have := h4 p
      rw [θJ_apply] at this; exact neg_eq_iff_eq_neg.1 this
    have hq := expJ_mem (p.1 • u)
    have hk := expJ_mem (p.2 • v)
    have h9 := (polar hq hk).2.2.2 (exp (Q p) : J →L[ℝ] J).toLinearMap
      (exp (K p) : J →L[ℝ] J).toLinearMap (exp_isPositive hQ) (exp_orthogonal hK) (by
        refine toC_injective ?_
        rw [map_mul]
        change toC (Ps _) * toC (Ps _) = exp (Q p) * exp (K p)
        rw [Ps_expJ, Ps_expJ, hp])
    refine ContinuousLinearMap.ext fun x => ?_
    exact (LinearMap.congr_fun h9.2 x).symm
  · refine h8.congr_left fun p => ?_
    rfl

/-- The compact factor is even in both parameters together, for all `(s, t)`. -/
theorem compact_factor_even (u v : J) (s t : ℝ) :
    Uc (expJ ((-s) • u)) (expJ ((-t) • v)) = Uc (expJ (s • u)) (expJ (t • v)) := by
  rw [neg_smul, neg_smul, ← invJ_expJ, ← invJ_expJ]
  exact (symmetries (expJ_mem _) (expJ_mem _)).2

section log

variable {B : Set (J →L[ℝ] J)}

/-- The logarithm of the compact factor near the origin. -/
lemma log_compact (hB : IsLogChart B) (u v : J) : ∃ K : ℝ × ℝ → J →L[ℝ] J,
    AnalyticAt ℝ K 0 ∧ (∀ᶠ p in 𝓝 0, K p ∈ B ∧
      F4.toCLM (Uc (expJ (p.1 • u)) (expJ (p.2 • v))) = exp (K p) ∧
      logF B (Uc (expJ (p.1 • u)) (expJ (p.2 • v))) = K p) ∧
    ((fun p : ℝ × ℝ => K p - (1 / 2 * (p.1 * p.2)) • toC (br u v)) =O[𝓝 0] fun p => ‖p‖ ^ 4) ∧
    (∀ q : FormalMultilinearSeries ℝ (ℝ × ℝ) (J →L[ℝ] J), HasFPowerSeriesAt K q 0 → ∀ k,
      Odd k → ∀ v, (q k fun _ => v) = 0) := by
  obtain ⟨K, h1, h2, h3, -, h4, h5⟩ := compact_factor u v
  obtain ⟨r, hr, h6⟩ := exists_defect_eq_zero mulC
  obtain ⟨U, hU, hU'⟩ := hB.open_nhds
  have h7 : Tendsto K (𝓝 0) (𝓝 0) := by
    conv_rhs => rw [← h2]
    exact h1.continuousAt.tendsto
  have h0 : (0 : J →L[ℝ] J) ∈ U := by
    have := hB.zero_mem
    rw [hU'] at this; exact this.1
  refine ⟨K, h1, ?_, h5, h4⟩
  filter_upwards [h3, h7.eventually (hU.mem_nhds h0),
    h7.eventually (Metric.ball_mem_nhds 0 hr)] with p h8 h9 h10
  have h11 : K p ∈ B := by
    rw [hU']
    refine ⟨h9, mem_derC_iff.2 (h6 _ (mem_ball_zero_iff.1 h10) fun x y => ?_)⟩
    rw [← h8]; exact F4.map_mul _ x y
  exact ⟨h11, h8, logF_eq hB h11 h8⟩

lemma tendsto_diag : Tendsto (fun e : ℝ => (e, e)) (𝓝 0) (𝓝 (0 : ℝ × ℝ)) := by
  have : Continuous fun e : ℝ => (e, e) := by fun_prop
  exact this.tendsto 0

/-- **Theorem 5.11**: for `u, v` in `V`, a logarithm of `F₄` in the sense of Definition 5.23 and
small `ε` the compact factor `𝒰(exp_J(ε u), exp_J(ε v))` is in the domain of the logarithm, its
logarithm is `½ ε² [L_u, L_v] + O(ε⁴)`, it is an analytic function of `ε` near zero, and it is
even; its Taylor coefficients of odd order are zero. -/
theorem small_loop (hB : IsLogChart B) (u v : V) :
    (∀ᶠ e in 𝓝 (0 : ℝ), ∃ Z ∈ B, exp Z =
      F4.toCLM (Uc (expJ (e • (u : J))) (expJ (e • (v : J))))) ∧
    (fun e : ℝ => logF B (Uc (expJ (e • (u : J))) (expJ (e • (v : J)))) -
      (1 / 2 * e ^ 2) • toC (br (u : J) v)) =O[𝓝 0] (fun e => e ^ 4) ∧
    AnalyticAt ℝ (fun e : ℝ => logF B (Uc (expJ (e • (u : J))) (expJ (e • (v : J))))) 0 ∧
    (∀ e : ℝ, logF B (Uc (expJ ((-e) • (u : J))) (expJ ((-e) • (v : J)))) =
      logF B (Uc (expJ (e • (u : J))) (expJ (e • (v : J))))) ∧
    ∀ k, Odd k → iteratedDeriv k
      (fun e : ℝ => logF B (Uc (expJ (e • (u : J))) (expJ (e • (v : J))))) 0 = 0 := by
  obtain ⟨K, h1, h2, h3, -⟩ := log_compact hB (u : J) v
  have h4 := tendsto_diag.eventually h2
  have even : ∀ e : ℝ, logF B (Uc (expJ ((-e) • (u : J))) (expJ ((-e) • (v : J)))) =
      logF B (Uc (expJ (e • (u : J))) (expJ (e • (v : J)))) := fun e => by
    rw [compact_factor_even]
  have an : AnalyticAt ℝ
      (fun e : ℝ => logF B (Uc (expJ (e • (u : J))) (expJ (e • (v : J))))) 0 := by
    have h5 : AnalyticAt ℝ (fun e : ℝ => K (e, e)) 0 := by
      have h6 : AnalyticAt ℝ (fun e : ℝ => (e, e)) 0 := analyticAt_id.prod analyticAt_id
      exact AnalyticAt.comp_of_eq (g := K) h1 h6 rfl
    exact h5.congr (h4.mono fun e he => he.2.2.symm)
  refine ⟨h4.mono fun e he => ⟨_, he.1, he.2.1.symm⟩, ?_, an, even, fun k hk => ?_⟩
  · refine ((h3.comp_tendsto tendsto_diag).congr' ?_ (Eventually.of_forall fun e => ?_)).trans
      (isBigO_refl _ _)
    · filter_upwards [h4] with e he
      rw [Function.comp_apply, he.2.2, pow_two]
    · change ‖((e, e) : ℝ × ℝ)‖ ^ 4 = e ^ 4
      rw [Prod.norm_mk, max_self, Real.norm_eq_abs, Even.pow_abs (by decide)]
  · obtain ⟨p, hp⟩ := an
    obtain ⟨r, hr⟩ := id hp
    have h5 := hr.factorial_smul 1 k
    rw [taylor_odd_eq_zero hp (Eventually.of_forall even) hk, smul_zero] at h5
    rw [iteratedDeriv_eq_iteratedFDeriv]
    exact h5.symm

/-- **Corollary 5.12**: `Log 𝒰(exp_J(ε u), exp_J(ε v)) = (3/2) ε² B₅₂(Π₅₂(u ⊗ v)) + O(ε⁴)`. -/
theorem three_halves (hB : IsLogChart B) (u v : V) :
    (fun e : ℝ => logF B (Uc (expJ (e • (u : J))) (expJ (e • (v : J)))) -
      (3 / 2 * e ^ 2) • toC (Biso52 (projR 2 (u ⊗ₜ v)))) =O[𝓝 0] fun e => e ^ 4 := by
  refine (small_loop hB u v).2.1.congr_left fun e => ?_
  rw [Biso52_tmul, map_smul, smul_smul]
  congr 2; ring

/-- The remainder `R(s, t) = P(q_s^{1/2}) k_t - q_s - k_t + e` for `q_s = exp_J(s u)` and
`k_t = exp_J(t v)`. -/
noncomputable def remR (u v : J) (p : ℝ × ℝ) : J :=
  P (sqrtJ (expJ (p.1 • u))) (expJ (p.2 • v)) - expJ (p.1 • u) - expJ (p.2 • v) + 1

lemma expJ_smul (s : ℝ) (u : J) : expJ (s • u) = exp (s • toC (L u)) 1 := by
  rw [expJ_eq, map_smul, map_smul]

/-- The mixed derivative of a linear function of the remainder. -/
lemma mix_remR {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (T : J →L[ℝ] W) (u v : J) :
    mix (fun p => T (remR u v p)) = T (u * v) := by
  have h1 : ∀ s : ℝ, deriv (fun t : ℝ => T (remR u v (s, t))) 0 =
      T (exp (s • toC (L u)) v - v) := fun s => by
    have h2 : HasDerivAt (fun t : ℝ => expJ (t • v)) v 0 := by
      have h3 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (toC (L v)) 0).clm_apply
        (hasDerivAt_const (0 : ℝ) (1 : J))
      refine (h3.congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun t => expJ_smul t v)
      rw [zero_smul, NormedSpace.exp_zero, mul_one, map_zero, add_zero]
      change v * 1 = v
      exact mul_one v
    have h4 : HasDerivAt (fun t : ℝ => remR u v (s, t)) (exp (s • toC (L u)) v - v) 0 := by
      have h5 := ((((toC (Ps (expJ (s • u)))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2).sub_const
        (expJ (s • u))).sub h2).add_const (1 : J)
      rw [Ps_expJ] at h5
      refine h5.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      rw [← Ps_expJ]; rfl
    exact (T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4).deriv
  rw [mix]
  simp only [h1]
  have h3 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (toC (L u)) 0).clm_apply
    (hasDerivAt_const (0 : ℝ) v)
  have h4 := (T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h3.sub_const v)).deriv
  refine h4.trans ?_
  rw [zero_smul, NormedSpace.exp_zero, mul_one, map_zero, add_zero]
  rfl

/-- **Theorem 5.13**: with `R(s, t) = P(q_s^{1/2}) k_t - q_s - k_t + e`, `ξ(s, t) = Log 𝒰(q_s, k_t)`
and `u, v` in `V`, the mixed derivatives at the origin are `∂_s ∂_t R = u ∘ v`,
`∂_s ∂_t (⅓ tr R) = ⅓ ⟨u, v⟩`, `∂_s ∂_t (Π_V R) = u ∘ v - ⅓ ⟨u, v⟩ e = ½ Π_V(u × v)` and
`∂_s ∂_t ξ = ½ [L_u, L_v]`. -/
theorem mixed_jet (hB : IsLogChart B) (u v : V) :
    mix (remR (u : J) v) = (u : J) * v ∧
    mix (fun p => 1 / 3 * tr (remR (u : J) v p)) = 1 / 3 * ⟪(u : J), v⟫ ∧
    mix (fun p => (pi0 (remR (u : J) v p) : J)) = (u : J) * v - (1 / 3 * ⟪(u : J), v⟫) • (1 : J) ∧
    (u : J) * v - (1 / 3 * ⟪(u : J), v⟫) • (1 : J) = (1 / 2 : ℝ) • (pi0 (cross (u : J) v) : J) ∧
    mix (fun p => logF B (Uc (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J))))) =
      (1 / 2 : ℝ) • toC (br (u : J) v) := by
  refine ⟨mix_remR (ContinuousLinearMap.id ℝ J) _ _, ?_, ?_, ?_, ?_⟩
  · have h := mix_remR (LinearMap.toContinuousLinearMap ((1 / 3 : ℝ) • tr)) (u : J) v
    refine h.trans ?_
    change (1 / 3 : ℝ) * tr ((u : J) * v) = _
    rw [inner_eq]
  · have h := mix_remR (LinearMap.toContinuousLinearMap (V.subtype ∘ₗ pi0)) (u : J) v
    refine h.trans ?_
    change (pi0 ((u : J) * v) : J) = _
    rw [coe_pi0, inner_eq]
    congr 2; ring
  · rw [coe_pi0, cross_eq, tr_coe, tr_coe]
    simp only [map_add, map_smul, zero_smul, sub_zero, zero_mul, zero_sub, tr_one, smul_eq_mul,
      inner_eq]
    module
  · obtain ⟨K, h1, h2, h3, -⟩ := log_compact hB (u : J) v
    rw [mix_congr (h2.mono fun p hp => hp.2.2), ← mix_mul ((1 / 2 : ℝ) • toC (br (u : J) v))]
    refine mix_eq_of_isBigO h1 ?_ ?_
    · exact (analyticAt_fst.mul analyticAt_snd).smul analyticAt_const
    · refine (h3.trans ?_).congr_left fun p => ?_
      · refine IsBigO.of_bound 1 ?_
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) one_pos] with z hz
        rw [one_mul, norm_pow, norm_pow, norm_norm]
        exact pow_le_pow_of_le_one (norm_nonneg _) (mem_ball_zero_iff.1 hz).le (by norm_num)
      · rw [smul_smul]; congr 2; ring

end log

end AlbertPairChannels
