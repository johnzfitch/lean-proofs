/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Theorem 5.7 (parity for a symmetric pair) for the group of the invertible elements of a real Banach
algebra, for example of all operators of a finite-dimensional space.

The group is `G = 𝔸ˣ` with the Lie algebra `𝔸`, and `Θ` is an automorphism of `G` with
`Θ(exp Z) = exp(θ Z)` for a continuous linear involution `θ`. The paper has a general connected Lie
group. The map `Z ↦ exp(Z₋) exp(Z₊)`, for the parts of `Z` in the eigenspaces of `θ`, has the
derivative `Z` at zero, so it has an analytic inverse near `1`; this gives the local Cartan
decomposition, and the parity follows from its uniqueness as in the paper. The quadratic term is
computed from the expansion of the exponential to second order, without the
Baker-Campbell-Hausdorff formula: the even part of `P + K` is `K`.
-/
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.NoncommRing

namespace AlbertPairChannels

open Filter Asymptotics Topology
open NormedSpace (exp)

/-! ### Even analytic functions -/

section even

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {p : FormalMultilinearSeries ℝ E F}

/-- The Taylor terms of an analytic function below its order of vanishing are zero. -/
lemma taylor_eq_zero (hf : HasFPowerSeriesAt f p 0) {n : ℕ} (h : f =O[𝓝 0] fun y => ‖y‖ ^ n)
    {k : ℕ} (hk : k < n) (y : E) : (p k fun _ => y) = 0 := by
  induction k using Nat.strong_induction_on generalizing y with
  | _ k ih =>
    have h1 : p.partialSum (k + 1) = fun y => p k fun _ => y := by
      funext z
      refine Finset.sum_eq_single _ (fun b hb hnb => ?_) fun hn => ?_
      · have := Finset.mem_range_succ_iff.1 hb
        exact ih b (this.lt_of_ne hnb) ((this.lt_of_ne hnb).trans hk) z
      · exact absurd (Finset.mem_range.2 (Nat.lt_succ_self k)) hn
    have h2 := hf.isBigO_sub_partialSum_pow (k + 1)
    simp only [zero_add, h1] at h2
    have h3 : (fun y : E => ‖y‖ ^ n) =O[𝓝 0] fun y => ‖y‖ ^ (k + 1) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : E) one_pos] with z hz
      rw [one_mul, norm_pow, norm_pow, norm_norm]
      exact pow_le_pow_of_le_one (norm_nonneg _) (mem_ball_zero_iff.1 hz).le hk
    have h4 : (fun y : E => p k fun _ => y) =O[𝓝 0] fun y => ‖y‖ ^ (k + 1) := by
      refine ((h.trans h3).sub h2).congr_left fun y => ?_
      rw [sub_sub_cancel]
    exact h4.continuousMultilinearMap_apply_eq_zero y

/-- The Taylor terms of `y ↦ f(-y)`. -/
lemma taylor_neg (hf : HasFPowerSeriesAt f p 0) : ∃ q : FormalMultilinearSeries ℝ E F,
    HasFPowerSeriesAt (fun y => f (-y)) q 0 ∧
      ∀ k y, (q k fun _ => y) = (-1 : ℝ) ^ k • p k fun _ => y := by
  have h0 : HasFPowerSeriesAt f p ((-ContinuousLinearMap.id ℝ E) 0) := by
    rw [map_zero]; exact hf
  refine ⟨_, h0.compContinuousLinearMap, fun k y => ?_⟩
  have h1 := (p k).map_smul_univ (fun _ => (-1 : ℝ)) fun _ => y
  rw [Finset.prod_const, Finset.card_fin] at h1
  rw [← h1]
  change (p k) (fun _ => -y) = _
  simp

/-- The homogeneous Taylor terms of odd degree of an even function are zero. -/
lemma taylor_odd_eq_zero (hf : HasFPowerSeriesAt f p 0) (he : ∀ᶠ y in 𝓝 0, f (-y) = f y) {k : ℕ}
    (hk : Odd k) (y : E) : (p k fun _ => y) = 0 := by
  obtain ⟨q, hq, h1⟩ := taylor_neg hf
  have h2 : HasFPowerSeriesAt (0 : E → F) (p - q) 0 :=
    (hf.sub hq).congr (he.mono fun y hy => by
      rw [Pi.sub_apply, hy, sub_self]; rfl)
  have h3 := h2.apply_eq_zero k y
  change (p k fun _ => y) - (q k fun _ => y) = 0 at h3
  rw [h1, hk.neg_one_pow, neg_one_smul, sub_neg_eq_add, ← two_smul ℝ] at h3
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

/-- The homogeneous Taylor terms of even degree of an odd function are zero. -/
lemma taylor_even_eq_zero (hf : HasFPowerSeriesAt f p 0) (he : ∀ᶠ y in 𝓝 0, f (-y) = -f y) {k : ℕ}
    (hk : Even k) (y : E) : (p k fun _ => y) = 0 := by
  obtain ⟨q, hq, h1⟩ := taylor_neg hf
  have h2 : HasFPowerSeriesAt (0 : E → F) (p + q) 0 :=
    (hf.add hq).congr (he.mono fun y hy => by
      rw [Pi.add_apply, hy, add_neg_cancel]; rfl)
  have h3 := h2.apply_eq_zero k y
  change (p k fun _ => y) + (q k fun _ => y) = 0 at h3
  rw [h1, hk.neg_one_pow, one_smul, ← two_smul ℝ] at h3
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

/-- An even analytic function that vanishes to an odd order vanishes to the next order. -/
lemma even_order (hf : AnalyticAt ℝ f 0) (he : ∀ᶠ y in 𝓝 0, f (-y) = f y) {n : ℕ} (hn : Odd n)
    (h : f =O[𝓝 0] fun y => ‖y‖ ^ n) : f =O[𝓝 0] fun y => ‖y‖ ^ (n + 1) := by
  obtain ⟨p, hp⟩ := hf
  have h1 := hp.isBigO_sub_partialSum_pow (n + 1)
  refine h1.congr_left fun y => ?_
  have h2 : p.partialSum (n + 1) y = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rcases (Finset.mem_range_succ_iff.1 hk).lt_or_eq with h3 | h3
    · exact taylor_eq_zero hp h h3 y
    · exact taylor_odd_eq_zero hp he (h3 ▸ hn) y
  rw [zero_add, h2, sub_zero]

end even

/-! ### The exponential to second order -/

section expansion

variable {𝔸 P : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma exp_expansion : (fun z : 𝔸 => exp z - (1 + z + (1 / 2 : ℝ) • (z * z))) =O[𝓝 0]
    fun z => ‖z‖ ^ 3 := by
  have h := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := 𝔸)).isBigO_sub_partialSum_pow 3
  refine h.congr_left fun z => ?_
  rw [zero_add, FormalMultilinearSeries.partialSum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, NormedSpace.expSeries_apply_eq]
  norm_num [Nat.factorial, pow_two]

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [NormedSpace ℝ P] in
lemma pow_mul_isBigO {a b : P → 𝔸} {m n k : ℕ} (hk : k ≤ m + n)
    (ha : a =O[𝓝 0] fun p => ‖p‖ ^ m) (hb : b =O[𝓝 0] fun p => ‖p‖ ^ n) :
    (fun p => a p * b p) =O[𝓝 0] fun p => ‖p‖ ^ k := by
  refine (ha.mul hb).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [Metric.ball_mem_nhds (0 : P) one_pos] with z hz
  rw [one_mul, ← pow_add, norm_pow, norm_pow, norm_norm]
  exact pow_le_pow_of_le_one (norm_nonneg _) (mem_ball_zero_iff.1 hz).le hk

omit [NormedSpace ℝ P] in
/-- The product of two exponentials to second order. -/
lemma exp_mul_exp_expansion {a b : P → 𝔸} (ha : a =O[𝓝 0] fun p => ‖p‖ ^ 1)
    (hb : b =O[𝓝 0] fun p => ‖p‖ ^ 1) :
    (fun p => exp (a p) * exp (b p) - (1 + a p + b p + (1 / 2 : ℝ) • (a p * a p) + a p * b p +
      (1 / 2 : ℝ) • (b p * b p))) =O[𝓝 0] fun p => ‖p‖ ^ 3 := by
  have t0 : Tendsto (fun p : P => ‖p‖ ^ 1) (𝓝 0) (𝓝 0) := by
    have : Continuous fun p : P => ‖p‖ ^ 1 := by fun_prop
    simpa using this.tendsto 0
  have key : ∀ {a : P → 𝔸}, a =O[𝓝 0] (fun p => ‖p‖ ^ 1) →
      (fun p => exp (a p) - (1 + a p + (1 / 2 : ℝ) • (a p * a p))) =O[𝓝 0] fun p => ‖p‖ ^ 3 := by
    intro a ha
    refine (exp_expansion.comp_tendsto (ha.trans_tendsto t0)).trans ?_
    refine (ha.norm_left.pow 3).congr_right fun p => ?_
    ring
  have hc : ∀ c : 𝔸, (fun _ : P => c) =O[𝓝 0] fun p => ‖p‖ ^ 0 := fun c => by
    simpa using isBigO_const_const c (one_ne_zero (α := ℝ)) (𝓝 (0 : P))
  have hle : ∀ {m n : ℕ}, m ≤ n → (fun p : P => ‖p‖ ^ n) =O[𝓝 0] fun p => ‖p‖ ^ m := by
    intro m n h
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : P) one_pos] with z hz
    rw [one_mul, norm_pow, norm_pow, norm_norm]
    exact pow_le_pow_of_le_one (norm_nonneg _) (mem_ball_zero_iff.1 hz).le h
  have hea : (fun p => exp (b p)) =O[𝓝 0] fun p => ‖p‖ ^ 0 := by
    have h1 := ((key hb).trans (hle (Nat.zero_le 3))).add ((hc 1).add ((hb.trans
      (hle zero_le_one)).add ((pow_mul_isBigO (Nat.zero_le _) hb hb).const_smul_left (1 / 2 : ℝ))))
    refine h1.congr_left fun p => ?_
    simp only [Pi.smul_apply]
    abel
  have haa := pow_mul_isBigO (k := 2) le_rfl ha ha
  have hbb := pow_mul_isBigO (k := 2) le_rfl hb hb
  have h1a : (fun p => 1 + a p + (1 / 2 : ℝ) • (a p * a p)) =O[𝓝 0] fun p => ‖p‖ ^ 0 :=
    ((hc 1).add (ha.trans (hle zero_le_one))).add
      ((haa.trans (hle (Nat.zero_le 2))).const_smul_left (1 / 2 : ℝ))
  have r1 := pow_mul_isBigO (k := 3) le_rfl (key ha) hea
  have r2 := pow_mul_isBigO (k := 3) le_rfl h1a (key hb)
  have r3 := (pow_mul_isBigO (k := 3) le_rfl ha hbb).const_smul_left (1 / 2 : ℝ)
  have r4 := (pow_mul_isBigO (k := 3) le_rfl haa hb).const_smul_left (1 / 2 : ℝ)
  have r5 := (pow_mul_isBigO (k := 3) (by norm_num) haa hbb).const_smul_left (1 / 4 : ℝ)
  refine ((((r1.add r2).add r3).add r4).add r5).congr_left fun p => ?_
  simp only [Pi.smul_apply]
  simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    mul_assoc]
  module

end expansion

/-! ### The local Cartan decomposition -/

section cartan

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- The exponential as an element of the group `𝔸ˣ`. -/
noncomputable def expU (Z : 𝔸) : 𝔸ˣ where
  val := exp Z
  inv := exp (-Z)
  val_inv := by
    let := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl Z)), add_neg_cancel,
      NormedSpace.exp_zero]
  inv_val := by
    let := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl Z)), neg_add_cancel,
      NormedSpace.exp_zero]

@[simp] lemma coe_expU (Z : 𝔸) : (expU Z : 𝔸) = exp Z := rfl

variable (θ : 𝔸 →L[ℝ] 𝔸)

/-- The projection to the `(-1)`-eigenspace of `θ`. -/
noncomputable def pm : 𝔸 →L[ℝ] 𝔸 := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ 𝔸 - θ)

/-- The projection to the `(+1)`-eigenspace of `θ`. -/
noncomputable def pp : 𝔸 →L[ℝ] 𝔸 := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ 𝔸 + θ)

omit [CompleteSpace 𝔸] in
lemma pm_apply (Z : 𝔸) : pm θ Z = (1 / 2 : ℝ) • (Z - θ Z) := rfl
omit [CompleteSpace 𝔸] in
lemma pp_apply (Z : 𝔸) : pp θ Z = (1 / 2 : ℝ) • (Z + θ Z) := rfl

/-- The map `Z ↦ exp(Z₋) exp(Z₊)`. -/
noncomputable def cartanMap (Z : 𝔸) : 𝔸 := exp (pm θ Z) * exp (pp θ Z)

lemma cartanMap_analytic : AnalyticAt ℝ (cartanMap θ) 0 :=
  ((NormedSpace.exp_analytic (𝕂 := ℝ) _).comp ((pm θ).analyticAt _)).mul
    ((NormedSpace.exp_analytic (𝕂 := ℝ) _).comp ((pp θ).analyticAt _))

omit [CompleteSpace 𝔸] in
lemma cartanMap_zero : cartanMap θ 0 = 1 := by
  rw [cartanMap, map_zero, map_zero, NormedSpace.exp_zero, mul_one]

lemma cartanMap_deriv : HasStrictFDerivAt (cartanMap θ)
    ((ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 ≃L[ℝ] 𝔸) : 𝔸 →L[ℝ] 𝔸) 0 := by
  have h : ∀ A : 𝔸 →L[ℝ] 𝔸, HasStrictFDerivAt (fun Z => exp (A Z)) A 0 := fun A => by
    have h1 : HasStrictFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (A 0) := by
      rw [map_zero]; exact hasStrictFDerivAt_exp_zero
    exact h1.comp 0 A.hasStrictFDerivAt
  refine ((h (pm θ)).mul' (h (pp θ))).congr_fderiv (ContinuousLinearMap.ext fun Z => ?_)
  change exp (pm θ 0) • pp θ Z + pm θ Z • exp (pp θ 0) = Z
  rw [map_zero, map_zero, NormedSpace.exp_zero, one_smul, smul_eq_mul, mul_one, pm_apply, pp_apply]
  module

/-- The local inverse of `cartanMap` near `1`. -/
noncomputable def cartanInv : 𝔸 → 𝔸 := (cartanMap_deriv θ).localInverse _ _ _

lemma cartanInv_analytic : AnalyticAt ℝ (cartanInv θ) 1 := by
  have h := ((cartanMap_deriv θ).toOpenPartialHomeomorph (cartanMap θ)).analyticAt_symm'
    (i := ContinuousLinearEquiv.refl ℝ 𝔸)
    (cartanMap_deriv θ).mem_toOpenPartialHomeomorph_source (cartanMap_analytic θ)
    (cartanMap_deriv θ).hasFDerivAt.fderiv
  rw [HasStrictFDerivAt.toOpenPartialHomeomorph_coe, cartanMap_zero] at h
  exact h

lemma cartanInv_one : cartanInv θ 1 = 0 := by
  have h := (cartanMap_deriv θ).localInverse_apply_image
  rwa [cartanMap_zero] at h

lemma cartan_left : ∀ᶠ Z in 𝓝 0, cartanInv θ (cartanMap θ Z) = Z :=
  (cartanMap_deriv θ).eventually_left_inverse

lemma cartan_right : ∀ᶠ g in 𝓝 1, cartanMap θ (cartanInv θ g) = g := by
  have h := (cartanMap_deriv θ).eventually_right_inverse
  rwa [cartanMap_zero] at h

/-- **Theorem 5.7**, for the group `G = 𝔸ˣ` of a real Banach algebra: let `Θ` be an automorphism
of `G` with `Θ(exp Z) = exp(θ Z)`, where `θ` is a continuous linear involution of `𝔸`, and let
`θ X = -X` and `θ Y = -Y`. Then for small `(s, t)` there is a decomposition
`exp(s X) exp(t Y) = exp(P(s, t)) exp(K(s, t))` with `θ P = -P` and `θ K = K`; it is unique for
small `P, K`; the functions `P, K` are analytic, `P` is odd and `K` is even, the Taylor terms of
even degree of `P` and of odd degree of `K` are zero, and
`K(s, t) = ½ s t [X, Y] + O(‖(s, t)‖⁴)`. -/
theorem parity (hθ : ∀ Z, θ (θ Z) = Z) (Θ : 𝔸ˣ →* 𝔸ˣ) (hΘ : ∀ Z, Θ (expU Z) = expU (θ Z))
    {X Y : 𝔸} (hX : θ X = -X) (hY : θ Y = -Y) :
    ∃ Q K : ℝ × ℝ → 𝔸, AnalyticAt ℝ Q 0 ∧ AnalyticAt ℝ K 0 ∧ Q 0 = 0 ∧ K 0 = 0 ∧
      (∀ p, θ (Q p) = -Q p) ∧ (∀ p, θ (K p) = K p) ∧
      (∀ᶠ p in 𝓝 (0 : ℝ × ℝ), exp (p.1 • X) * exp (p.2 • Y) = exp (Q p) * exp (K p)) ∧
      (∃ U ∈ 𝓝 (0 : 𝔸), ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ∀ A ∈ U, ∀ B ∈ U, θ A = -A → θ B = B →
        exp (p.1 • X) * exp (p.2 • Y) = exp A * exp B → A = Q p ∧ B = K p) ∧
      (∀ᶠ p in 𝓝 (0 : ℝ × ℝ), Q (-p) = -Q p) ∧ (∀ᶠ p in 𝓝 (0 : ℝ × ℝ), K (-p) = K p) ∧
      (∀ q : FormalMultilinearSeries ℝ (ℝ × ℝ) 𝔸, HasFPowerSeriesAt Q q 0 → ∀ k,
        Even k → ∀ v, (q k fun _ => v) = 0) ∧
      (∀ q : FormalMultilinearSeries ℝ (ℝ × ℝ) 𝔸, HasFPowerSeriesAt K q 0 → ∀ k,
        Odd k → ∀ v, (q k fun _ => v) = 0) ∧
      (fun p : ℝ × ℝ => K p - (1 / 2 * (p.1 * p.2)) • (X * Y - Y * X)) =O[𝓝 0]
        fun p => ‖p‖ ^ 4 := by
  -- the product as a function of the parameters
  obtain ⟨a, ha⟩ : ∃ a : ℝ × ℝ → 𝔸, a = fun p => exp (p.1 • X) * exp (p.2 • Y) := ⟨_, rfl⟩
  have lin : ∀ (l : ℝ × ℝ →L[ℝ] ℝ) (W : 𝔸), AnalyticAt ℝ (fun p => exp (l p • W)) 0 := fun l W =>
    (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp ((l.smulRight W).analyticAt _)
  have aan : AnalyticAt ℝ a 0 := by
    rw [ha]
    exact (lin (ContinuousLinearMap.fst ℝ ℝ ℝ) X).mul (lin (ContinuousLinearMap.snd ℝ ℝ ℝ) Y)
  have a0 : a 0 = 1 := by rw [ha]; simp
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ × ℝ → 𝔸, Z = fun p => cartanInv θ (a p) := ⟨_, rfl⟩
  have Zan : AnalyticAt ℝ Z 0 := by
    rw [hZ]
    have h : AnalyticAt ℝ (cartanInv θ) (a 0) := by rw [a0]; exact cartanInv_analytic θ
    exact h.comp aan
  have Z0 : Z 0 = 0 := by rw [hZ]; change cartanInv θ (a 0) = 0; rw [a0, cartanInv_one]
  have at1 : Tendsto a (𝓝 0) (𝓝 1) := by rw [← a0]; exact aan.continuousAt.tendsto
  have Zt : Tendsto Z (𝓝 0) (𝓝 0) := by
    conv_rhs => rw [← Z0]
    exact Zan.continuousAt.tendsto
  have aZ : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), cartanMap θ (Z p) = a p := by
    rw [hZ]; exact at1.eventually (cartan_right θ)
  -- `θ` reverses both parameters
  have hneg : ∀ {W : 𝔸} (r : ℝ), θ W = -W → Θ (expU (r • W)) = expU ((-r) • W) := by
    intro W r h
    rw [hΘ, map_smul, h, smul_neg, neg_smul]
  have pmθ : ∀ W, pm θ (θ W) = -pm θ W := fun W => by rw [pm_apply, pm_apply, hθ]; module
  have ppθ : ∀ W, pp θ (θ W) = pp θ W := fun W => by rw [pp_apply, pp_apply, hθ, add_comm]
  have θpm : ∀ W, θ (pm θ W) = -pm θ W := fun W => by
    rw [pm_apply, map_smul, map_sub, hθ]; module
  have θpp : ∀ W, θ (pp θ W) = pp θ W := fun W => by
    rw [pp_apply, map_smul, map_add, hθ, add_comm]
  have Zneg : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), Z (-p) = θ (Z p) := by
    have h1 : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), cartanInv θ (cartanMap θ (θ (Z p))) = θ (Z p) := by
      have : Tendsto (fun p => θ (Z p)) (𝓝 0) (𝓝 0) := by
        have h2 := (θ.continuous.tendsto 0).comp Zt
        rwa [map_zero] at h2
      exact this.eventually (cartan_left θ)
    filter_upwards [h1, aZ] with p h2 h3
    rw [← h2]
    have h4 : a (-p) = cartanMap θ (θ (Z p)) := by
      have h5 : expU (pm θ (Z p)) * expU (pp θ (Z p)) = expU (p.1 • X) * expU (p.2 • Y) :=
        Units.ext (h3.trans (by rw [ha]; rfl))
      have h6 := congrArg Θ h5
      rw [map_mul, map_mul, hΘ, hΘ, hneg _ hX, hneg _ hY, θpm, θpp] at h6
      rw [cartanMap, pmθ, ppθ, ha]
      exact (congrArg Units.val h6).symm
    rw [← h4, hZ]
  -- the two factors
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ × ℝ → 𝔸, Q = fun p => pm θ (Z p) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ × ℝ → 𝔸, K = fun p => pp θ (Z p) := ⟨_, rfl⟩
  have QKZ : ∀ p, Q p + K p = Z p := fun p => by
    simp only [hQ, hK, pm_apply, pp_apply]; module
  have Qan : AnalyticAt ℝ Q 0 := by rw [hQ]; exact ((pm θ).analyticAt _).comp Zan
  have Kan : AnalyticAt ℝ K 0 := by rw [hK]; exact ((pp θ).analyticAt _).comp Zan
  have Q0 : Q 0 = 0 := by simp only [hQ, Z0, map_zero]
  have K0 : K 0 = 0 := by simp only [hK, Z0, map_zero]
  have Qodd : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), Q (-p) = -Q p := by
    filter_upwards [Zneg] with p h
    simp only [hQ, h, pmθ]
  have Keven : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), K (-p) = K p := by
    filter_upwards [Zneg] with p h
    simp only [hK, h, ppθ]
  have hdec : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), a p = exp (Q p) * exp (K p) := by
    filter_upwards [aZ] with p h
    rw [← h, hQ, hK]; rfl
  refine ⟨Q, K, Qan, Kan, Q0, K0, fun p => by rw [hQ]; exact θpm _, fun p => by
    rw [hK]; exact θpp _, by rw [ha] at hdec; exact hdec, ?_, Qodd, Keven,
    fun q hq k hk v => taylor_even_eq_zero hq Qodd hk v,
    fun q hq k hk v => taylor_odd_eq_zero hq Keven hk v, ?_⟩
  · -- uniqueness
    obtain ⟨r, hr, hU⟩ := Metric.eventually_nhds_iff_ball.1 (cartan_left θ)
    refine ⟨Metric.ball 0 (r / 2), Metric.ball_mem_nhds _ (by positivity), ?_⟩
    refine Eventually.of_forall fun p A hA B hB h1 h2 h3 => ?_
    have h4 : pm θ (A + B) = A := by rw [pm_apply, map_add, h1, h2]; module
    have h5 : pp θ (A + B) = B := by rw [pp_apply, map_add, h1, h2]; module
    have h6 : A + B ∈ Metric.ball (0 : 𝔸) r := by
      rw [mem_ball_zero_iff] at hA hB ⊢
      linarith [norm_add_le A B]
    have h7 : Z p = A + B := by
      rw [← hU _ h6, hZ, cartanMap, h4, h5, ← h3, ha]
    simp only [hQ, hK, h7, h4, h5, and_self]
  · -- the quadratic term
    have O1 : ∀ {f : ℝ × ℝ → 𝔸}, AnalyticAt ℝ f 0 → f 0 = 0 → f =O[𝓝 0] fun p => ‖p‖ ^ 1 := by
      intro f hf h0
      have h1 := hf.differentiableAt.isBigO_sub
      simpa [h0] using h1.norm_right
    have hle : ∀ {m n : ℕ}, m ≤ n → (fun p : ℝ × ℝ => ‖p‖ ^ n) =O[𝓝 0] fun p => ‖p‖ ^ m := by
      intro m n h
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) one_pos] with z hz
      rw [one_mul, norm_pow, norm_pow, norm_norm]
      exact pow_le_pow_of_le_one (norm_nonneg _) (mem_ball_zero_iff.1 hz).le h
    have oQ := O1 Qan Q0
    have oK : K =O[𝓝 0] fun p => ‖p‖ ^ 2 := even_order Kan Keven odd_one (O1 Kan K0)
    have lin' : ∀ (l : ℝ × ℝ →L[ℝ] ℝ) (W : 𝔸), (fun p => l p • W) =O[𝓝 0] fun p => ‖p‖ ^ 1 :=
      fun l W => O1 ((l.smulRight W).analyticAt _) (map_zero (l.smulRight W))
    have oX := lin' (ContinuousLinearMap.fst ℝ ℝ ℝ) X
    have oY := lin' (ContinuousLinearMap.snd ℝ ℝ ℝ) Y
    have e1 := exp_mul_exp_expansion oX oY
    have e2 := exp_mul_exp_expansion oQ (oK.trans (hle one_le_two))
    -- the two expansions agree
    obtain ⟨A, hA⟩ : ∃ A : ℝ × ℝ → 𝔸, A = fun p => p.1 • X + p.2 • Y := ⟨_, rfl⟩
    have oA : A =O[𝓝 0] fun p => ‖p‖ ^ 1 := by rw [hA]; exact oX.add oY
    have e3 : (fun p => (Q p + K p + (1 / 2 : ℝ) • (Q p * Q p) + Q p * K p +
        (1 / 2 : ℝ) • (K p * K p)) - (A p + (1 / 2 : ℝ) • ((p.1 • X) * (p.1 • X)) +
        (p.1 • X) * (p.2 • Y) + (1 / 2 : ℝ) • ((p.2 • Y) * (p.2 • Y)))) =O[𝓝 0]
        fun p => ‖p‖ ^ 3 := by
      refine (e1.sub e2).congr' ?_ EventuallyEq.rfl
      filter_upwards [hdec] with p h
      rw [ha] at h
      replace h : exp (p.1 • X) * exp (p.2 • Y) = exp (Q p) * exp (K p) := h
      change exp (p.1 • X) * exp (p.2 • Y) - _ - _ = _
      rw [h, hA]
      simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      abel
    have oKK := pow_mul_isBigO (k := 3) (by norm_num) oK oK
    have oQK := pow_mul_isBigO (k := 3) le_rfl oQ oK
    have oQQ := pow_mul_isBigO (k := 2) le_rfl oQ oQ
    have oXX := pow_mul_isBigO (k := 2) le_rfl oX oX
    have oXY := pow_mul_isBigO (k := 2) le_rfl oX oY
    have oYY := pow_mul_isBigO (k := 2) le_rfl oY oY
    have h32 := hle (show 2 ≤ 3 by norm_num)
    have e4 : (fun p => Q p - A p) =O[𝓝 0] fun p => ‖p‖ ^ 2 := by
      refine ((((((((e3.trans h32).sub oK).sub (oQQ.const_smul_left (1 / 2 : ℝ))).sub
        (oQK.trans h32)).sub ((oKK.trans h32).const_smul_left (1 / 2 : ℝ))).add
        (oXX.const_smul_left (1 / 2 : ℝ))).add oXY).add
        (oYY.const_smul_left (1 / 2 : ℝ))).congr_left fun p => ?_
      simp only [Pi.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      abel
    obtain ⟨C, hC⟩ : ∃ C : ℝ × ℝ → 𝔸, C = fun p => (1 / 2 * (p.1 * p.2)) • (X * Y - Y * X) :=
      ⟨_, rfl⟩
    have e5 : (fun p => Q p + K p - A p - C p) =O[𝓝 0] fun p => ‖p‖ ^ 3 := by
      refine ((((e3.sub ((pow_mul_isBigO (k := 3) le_rfl oQ e4).const_smul_left (1 / 2 : ℝ))).sub
        ((pow_mul_isBigO (k := 3) le_rfl e4 oA).const_smul_left (1 / 2 : ℝ))).sub oQK).sub
        (oKK.const_smul_left (1 / 2 : ℝ))).congr_left fun p => ?_
      simp only [Pi.smul_apply, hC]
      have h1 : (1 / 2 : ℝ) • ((p.1 • X) * (p.1 • X)) + (p.1 • X) * (p.2 • Y) +
          (1 / 2 : ℝ) • ((p.2 • Y) * (p.2 • Y)) =
          (1 / 2 * (p.1 * p.2)) • (X * Y - Y * X) + (1 / 2 : ℝ) • (A p * A p) := by
        simp only [hA, mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
        module
      rw [show A p + (1 / 2 : ℝ) • ((p.1 • X) * (p.1 • X)) + (p.1 • X) * (p.2 • Y) +
          (1 / 2 : ℝ) • ((p.2 • Y) * (p.2 • Y)) = A p + ((1 / 2 * (p.1 * p.2)) • (X * Y - Y * X) +
          (1 / 2 : ℝ) • (A p * A p)) by rw [← h1]; abel]
      simp only [mul_sub, sub_mul]
      module
    -- the even part
    have e6 : (fun p => Q (-p) + K (-p) - A (-p) - C (-p)) =O[𝓝 0] fun p => ‖p‖ ^ 3 := by
      have ht : Tendsto (fun p : ℝ × ℝ => -p) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_neg (G := ℝ × ℝ)).tendsto 0
      refine (e5.comp_tendsto ht).congr_right fun p => ?_
      rw [Function.comp_apply, norm_neg]
    have e7 : (fun p => K p - C p) =O[𝓝 0] fun p => ‖p‖ ^ 3 := by
      refine ((e5.add e6).const_smul_left (1 / 2 : ℝ)).congr' ?_ EventuallyEq.rfl
      filter_upwards [Qodd, Keven] with p h1 h2
      simp only [Pi.smul_apply, h1, h2, hA, hC, Prod.fst_neg, Prod.snd_neg, neg_smul, mul_neg,
        neg_mul, neg_neg]
      module
    have Can : AnalyticAt ℝ C 0 := by
      rw [hC]
      exact (analyticAt_const.mul (analyticAt_fst.mul analyticAt_snd)).smul analyticAt_const
    have h8 := even_order (Kan.sub Can) (by
      filter_upwards [Keven] with p h
      rw [Pi.sub_apply, Pi.sub_apply, h, hC]
      simp only [Prod.fst_neg, Prod.snd_neg, neg_mul_neg]) (by decide : Odd 3) e7
    rw [hC] at h8
    exact h8

end cartan

end AlbertPairChannels
