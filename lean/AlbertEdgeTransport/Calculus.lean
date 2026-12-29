/-
Expansions near the identity, used in Sections 4 and 6 of "Exactly Three Channels Generate
F₄-Equivariant Pair Transport".

Mathlib has no Baker-Campbell-Hausdorff formula. What the paper takes from it is the quadratic part,
`log (e^X e^Y) = X + Y + (X Y - Y X) / 2 + O(3)`; this file proves it in a complete normed real
algebra. The logarithm near the identity, `logOne`, is the local inverse of `exp` at `0`; it is
analytic at `1`, and `logOne (1 + h) = h - h² / 2 + O(h³)`.

A function of two real variables that is constant on both axes is `c + s t w + O(3)` with `w` its
mixed derivative (`jet_of_axes`); products, exponentials and logarithms of such functions have the
expected mixed terms.

`Exp2 f a` says `f ε = 1 + ε² a + O(ε⁴)`. For families that tend to the identity it is the same as
`log f_ε = ε² a + O(ε⁴)` (`exp2_iff_logOne`).
-/
import AlbertPairChannels.SmallLoop

namespace AlbertEdgeTransport

open Asymptotics Filter Topology
open NormedSpace (exp)
open AlbertPairChannels (mix mix_eq mix_eq_of_isBigO mix_mul taylor_eq_zero exp_expansion
  exp_mul_exp_expansion pow_mul_isBigO)

/-! ### Orders of vanishing -/

section orders

variable {P : Type*} [NormedAddCommGroup P]

lemma pow_mono_isBigO {m n : ℕ} (h : m ≤ n) :
    (fun p : P => ‖p‖ ^ n) =O[𝓝 0] fun p => ‖p‖ ^ m := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : P) one_pos] with z hz
  rw [one_mul, norm_pow, norm_pow, norm_norm]
  exact pow_le_pow_of_le_one (norm_nonneg _) (mem_ball_zero_iff.1 hz).le h

lemma tendsto_of_order {W : Type*} [NormedAddCommGroup W] {f : P → W} {n : ℕ} (hn : n ≠ 0)
    (h : f =O[𝓝 0] fun p => ‖p‖ ^ n) : Tendsto f (𝓝 0) (𝓝 0) := by
  refine h.trans_tendsto ?_
  have : Continuous fun p : P => ‖p‖ ^ n := by fun_prop
  simpa [hn] using this.tendsto 0

end orders

/-! ### Functions of two variables that are constant on the axes -/

section jets

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `f (s, t) = c + s t w + O(3)` near the origin. -/
def Jet11 (f : ℝ × ℝ → W) (c w : W) : Prop :=
  (fun p => f p - c - (p.1 * p.2) • w) =O[𝓝 0] fun p => ‖p‖ ^ 3

lemma st_isBigO (w : W) : (fun p : ℝ × ℝ => (p.1 * p.2) • w) =O[𝓝 0] fun p => ‖p‖ ^ 2 := by
  refine IsBigO.of_bound ‖w‖ (Eventually.of_forall fun p => ?_)
  rw [norm_smul, norm_mul, norm_pow, norm_norm, mul_comm, pow_two]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (norm_fst_le p) (norm_snd_le p) (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

lemma Jet11.sub_isBigO {f : ℝ × ℝ → W} {c w : W} (h : Jet11 f c w) :
    (fun p => f p - c) =O[𝓝 0] fun p => ‖p‖ ^ 2 :=
  ((h.trans (pow_mono_isBigO (by norm_num))).add (st_isBigO w)).congr_left fun p => by abel

variable [CompleteSpace W]

/-- The mixed derivative is the coefficient of `s t`. -/
lemma Jet11.mix_eq {f : ℝ × ℝ → W} {c w : W} (hf : AnalyticAt ℝ f 0) (h : Jet11 f c w) :
    mix f = w := by
  have hg : AnalyticAt ℝ (fun p : ℝ × ℝ => c + (p.1 * p.2) • w) 0 := by fun_prop
  have h1 := mix_eq_of_isBigO hf hg (h.congr_left fun p => by abel)
  rw [h1, AlbertPairChannels.mix]
  simp only [deriv_const_add]
  exact mix_mul w

omit [CompleteSpace W] in
lemma diag_taylor_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → W}
    {q : FormalMultilinearSeries ℝ E W} (hq : HasFPowerSeriesAt f q 0) (u : ℝ →L[ℝ] E)
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), f (u s) = 0) (k : ℕ) (s : ℝ) : (q k fun _ => u s) = 0 := by
  have h0 : HasFPowerSeriesAt f q (u 0) := by rw [map_zero]; exact hq
  have h1 := h0.compContinuousLinearMap
  have h2 : (f ∘ u) =O[𝓝 0] fun y : ℝ => ‖y‖ ^ (k + 1) :=
    (isBigO_zero _ _).congr' (h.mono fun s hs => by simp [hs]) EventuallyEq.rfl
  exact taylor_eq_zero h1 h2 (Nat.lt_succ_self k) s

/-- An analytic function of `(s, t)` with the constant value `c` on both axes is
`c + s t w + O(3)`, where `w` is its mixed derivative. -/
theorem jet_of_axes {f : ℝ × ℝ → W} (hf : AnalyticAt ℝ f 0) {c : W}
    (h1 : ∀ᶠ s in 𝓝 (0 : ℝ), f (s, 0) = c) (h2 : ∀ᶠ t in 𝓝 (0 : ℝ), f (0, t) = c) :
    Jet11 f c (mix f) := by
  have hf' : AnalyticAt ℝ (fun p => f p - c) 0 := hf.sub analyticAt_const
  obtain ⟨q, hq⟩ := hf'
  have a1 := diag_taylor_eq_zero hq (ContinuousLinearMap.inl ℝ ℝ ℝ)
    (h1.mono fun s hs => by simp [hs])
  have a2 := diag_taylor_eq_zero hq (ContinuousLinearMap.inr ℝ ℝ ℝ)
    (h2.mono fun s hs => by simp [hs])
  simp only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply] at a1 a2
  set w : W := q 2 ![(1, 0), (0, 1)] + q 2 ![(0, 1), (1, 0)] with hw
  have key : Jet11 f c w := by
    refine (hq.isBigO_sub_partialSum_pow 3).congr_left fun p => ?_
    rw [zero_add, FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have e : p = (p.1, 0) + (0, p.2) := by simp
    have b0 : (q 0 fun _ => p) = 0 := by
      rw [show (fun _ : Fin 0 => p) = fun _ => ((0 : ℝ), (0 : ℝ)) from funext fun i => i.elim0]
      exact a1 0 0
    have b1 : (q 1 fun _ => p) = 0 := by
      have h3 := (q 1).map_update_add (fun _ => p) 0 (p.1, 0) (0, p.2)
      rw [← e] at h3
      have h4 : ∀ v : ℝ × ℝ, Function.update (fun _ : Fin 1 => p) 0 v = fun _ => v := fun v => by
        funext i; rw [Subsingleton.elim i 0, Function.update_self]
      rw [h4, h4, h4, a1, a2, add_zero] at h3
      exact h3
    have b2 : (q 2 fun _ => p) = (p.1 * p.2) • w := by
      have u0 : ∀ x y z : ℝ × ℝ, Function.update ![x, z] 0 y = ![y, z] := fun x y z => by
        funext i; fin_cases i <;> rfl
      have u1 : ∀ x y z : ℝ × ℝ, Function.update ![z, x] 1 y = ![z, y] := fun x y z => by
        funext i; fin_cases i <;> rfl
      have h3 : ∀ x y z : ℝ × ℝ, q 2 ![x + y, z] = q 2 ![x, z] + q 2 ![y, z] := fun x y z => by
        have h := (q 2).map_update_add ![x, z] 0 x y
        rwa [u0, u0, u0] at h
      have h4 : ∀ x y z : ℝ × ℝ, q 2 ![z, x + y] = q 2 ![z, x] + q 2 ![z, y] := fun x y z => by
        have h := (q 2).map_update_add ![z, x] 1 x y
        rwa [u1, u1, u1] at h
      have h5 : ∀ (r : ℝ) (x z : ℝ × ℝ), q 2 ![r • x, z] = r • q 2 ![x, z] := fun r x z => by
        have h := (q 2).map_update_smul ![x, z] 0 r x
        rwa [u0, u0] at h
      have h6 : ∀ (r : ℝ) (x z : ℝ × ℝ), q 2 ![z, r • x] = r • q 2 ![z, x] := fun r x z => by
        have h := (q 2).map_update_smul ![z, x] 1 r x
        rwa [u1, u1] at h
      have h7 : ∀ v : ℝ × ℝ, (fun _ : Fin 2 => v) = ![v, v] := fun v => by
        funext i; fin_cases i <;> rfl
      have e1 : ((p.1, 0) : ℝ × ℝ) = p.1 • (1, 0) := by simp
      have e2 : ((0, p.2) : ℝ × ℝ) = p.2 • (0, 1) := by simp
      have c1 : q 2 ![(p.1, 0), (p.1, 0)] = 0 := by rw [← h7]; exact a1 2 p.1
      have c2 : q 2 ![(0, p.2), (0, p.2)] = 0 := by rw [← h7]; exact a2 2 p.2
      rw [h7, e, h3, h4, h4, c1, c2, e1, e2, h5, h6, h5, h6, zero_add, add_zero, smul_smul,
        smul_smul, mul_comm p.2, ← smul_add]
      simp [hw]
    rw [b0, b1, b2, zero_add, zero_add]
  rwa [key.mix_eq hf]

/-! ### Products, exponentials and logarithms of such functions -/

omit [CompleteSpace W] in
lemma Jet11.add {f g : ℝ × ℝ → W} {c d w z : W} (hf : Jet11 f c w) (hg : Jet11 g d z) :
    Jet11 (fun p => f p + g p) (c + d) (w + z) :=
  (IsBigO.add hf hg).congr_left fun p => by simp only [smul_add]; abel

omit [CompleteSpace W] in
lemma Jet11.clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → W} {c w : W}
    (hf : Jet11 f c w) (T : W →L[ℝ] F) : Jet11 (fun p => T (f p)) (T c) (T w) :=
  ((T.isBigO_comp _ _).trans hf).congr_left fun p => by rw [map_sub, map_sub, map_smul]

omit [CompleteSpace W] in
lemma Jet11.congr {f g : ℝ × ℝ → W} {c w : W} (hf : Jet11 f c w)
    (h : ∀ᶠ p in 𝓝 0, f p = g p) : Jet11 g c w :=
  IsBigO.congr' hf (h.mono fun p hp => by simp only [hp]) EventuallyEq.rfl

omit [CompleteSpace W] in
lemma Jet11.swap {f : ℝ × ℝ → W} {c w : W} (hf : Jet11 f c w) :
    Jet11 (fun p => f (p.2, p.1)) c w := by
  have t : Tendsto (fun p : ℝ × ℝ => (p.2, p.1)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun p : ℝ × ℝ => (p.2, p.1) := by fun_prop
    exact this.tendsto 0
  refine ((IsBigO.comp_tendsto hf t).congr_left fun p => ?_).congr_right fun p => ?_
  · simp only [Function.comp_apply, mul_comm p.2]
  · simp only [Function.comp_apply, Prod.norm_def, max_comm]

omit [CompleteSpace W] in
lemma Jet11.tendsto {f : ℝ × ℝ → W} {c w : W} (hf : Jet11 f c w) : Tendsto f (𝓝 0) (𝓝 c) := by
  simpa using (tendsto_of_order two_ne_zero hf.sub_isBigO).add_const c

omit [CompleteSpace W] in
lemma eq_zero_of_pow_smul {w : W} {n : ℕ}
    (h : (fun s : ℝ => (s ^ n) • w) =O[𝓝 0] fun s : ℝ => s ^ (n + 1)) : w = 0 := by
  have h3 : (fun s : ℝ => (s ^ n) • w) =o[𝓝 0] fun s : ℝ => s ^ n :=
    h.trans_isLittleO (isLittleO_pow_pow (Nat.lt_succ_self n))
  by_contra hne
  have h8 := norm_pos_iff.2 hne
  have h4 := h3.def (c := ‖w‖ / 2) (by positivity)
  obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff.1 h4
  have h6 := h5 (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  rw [norm_smul, mul_comm] at h6
  have h7 : 0 < ‖(δ / 2) ^ n‖ := by rw [norm_pos_iff]; positivity
  nlinarith

omit [NormedSpace ℝ W] [CompleteSpace W] in
/-- An expansion restricted to a line through the origin. -/
lemma IsBigO.on_line {f : ℝ × ℝ → W} {n : ℕ} (h : f =O[𝓝 0] fun p => ‖p‖ ^ n) (a b : ℝ) :
    (fun s : ℝ => f (s * a, s * b)) =O[𝓝 0] fun s : ℝ => s ^ n := by
  have t : Tendsto (fun s : ℝ => (s * a, s * b)) (𝓝 0) (𝓝 (0 : ℝ × ℝ)) := by
    have h1 : Continuous fun s : ℝ => (s * a, s * b) := by fun_prop
    have h2 := h1.tendsto 0
    simp only [zero_mul] at h2
    exact h2
  refine (h.comp_tendsto t).trans (IsBigO.of_bound (max |a| |b| ^ n)
    (Eventually.of_forall fun s => ?_))
  simp only [Function.comp_apply, Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_pow]
  rw [← mul_max_of_nonneg _ _ (abs_nonneg s), abs_mul, abs_abs, mul_pow, mul_comm,
    abs_of_nonneg (le_max_of_le_left (abs_nonneg a))]

omit [CompleteSpace W] in
/-- The coefficients of the expansion are determined by the function. -/
lemma Jet11.unique {f : ℝ × ℝ → W} {c d w z : W} (hf : Jet11 f c w) (hg : Jet11 f d z) :
    c = d ∧ w = z := by
  have hc : c = d := tendsto_nhds_unique hf.tendsto hg.tendsto
  subst hc
  refine ⟨rfl, ?_⟩
  have h1 : (fun p : ℝ × ℝ => (p.1 * p.2) • (z - w)) =O[𝓝 0] fun p => ‖p‖ ^ 3 :=
    (IsBigO.sub hf hg).congr_left fun p => by rw [smul_sub]; abel
  have h2 : (fun s : ℝ => (s ^ 2) • (z - w)) =O[𝓝 0] fun s : ℝ => s ^ (2 + 1) :=
    (IsBigO.on_line h1 1 1).congr_left fun s => by simp only [mul_one, pow_two]
  exact (sub_eq_zero.1 (eq_zero_of_pow_smul h2)).symm

omit [CompleteSpace W] in
/-- The mixed term of a bounded bilinear expression. -/
lemma Jet11.bilin {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : ℝ × ℝ → W} {g : ℝ × ℝ → F} {c w : W} {d z : F} (hf : Jet11 f c w)
    (hg : Jet11 g d z) (T : W →L[ℝ] F →L[ℝ] G) :
    Jet11 (fun p => T (f p) (g p)) (T c d) (T c z + T w d) := by
  have h1 : (fun p : ℝ × ℝ => T (f p - c) (g p - d)) =O[𝓝 0] fun p => ‖p‖ ^ 3 := by
    refine IsBigO.trans (IsBigO.of_bound ‖T‖ (Eventually.of_forall fun p => ?_))
      (((hf.sub_isBigO.norm_left.mul hg.sub_isBigO.norm_left).congr_right fun p =>
        (pow_add _ 2 2).symm).trans (pow_mono_isBigO (by norm_num : 3 ≤ 2 + 2)))
    rw [norm_mul, norm_norm, norm_norm, ← mul_assoc]
    exact T.le_opNorm₂ _ _
  have h2 : (fun p : ℝ × ℝ => T (f p - c - (p.1 * p.2) • w) d) =O[𝓝 0] fun p => ‖p‖ ^ 3 :=
    (((ContinuousLinearMap.apply ℝ G d).comp T).isBigO_comp _ _).trans hf
  have h3 : (fun p : ℝ × ℝ => T c (g p - d - (p.1 * p.2) • z)) =O[𝓝 0] fun p => ‖p‖ ^ 3 :=
    ((T c).isBigO_comp _ _).trans hg
  refine ((h2.add h3).add h1).congr_left fun p => ?_
  simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_add]
  abel

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

lemma Jet11.mul {f g : ℝ × ℝ → 𝔸} {c d w z : 𝔸} (hf : Jet11 f c w) (hg : Jet11 g d z) :
    Jet11 (fun p => f p * g p) (c * d) (c * z + w * d) :=
  hf.bilin hg (ContinuousLinearMap.mul ℝ 𝔸)

lemma Jet11.exp [CompleteSpace 𝔸] {f : ℝ × ℝ → 𝔸} {w : 𝔸} (hf : Jet11 f 0 w) :
    Jet11 (fun p => NormedSpace.exp (f p)) 1 w := by
  have h0 : f =O[𝓝 0] fun p => ‖p‖ ^ 2 := by simpa using hf.sub_isBigO
  have h1 := (exp_expansion (𝔸 := 𝔸)).comp_tendsto (tendsto_of_order two_ne_zero h0)
  have h2 : (fun p => ‖f p‖ ^ 3) =O[𝓝 0] fun p : ℝ × ℝ => ‖p‖ ^ 3 :=
    ((h0.norm_left.pow 3).congr_right fun p => by rw [← pow_mul]).trans
      (pow_mono_isBigO (by norm_num : 3 ≤ 2 * 3))
  have h3 := (pow_mul_isBigO (k := 3) (by norm_num) h0 h0).const_smul_left (1 / 2 : ℝ)
  refine (((h1.trans h2).add h3).add hf).congr_left fun p => ?_
  simp only [Function.comp_apply, Pi.smul_apply]
  abel

end jets

/-! ### The logarithm near the identity -/

section log

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

lemma hasStrictFDerivAt_exp_equiv : HasStrictFDerivAt (exp : 𝔸 → 𝔸)
    ((ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 ≃L[ℝ] 𝔸) : 𝔸 →L[ℝ] 𝔸) 0 := by
  have h := hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := 𝔸)
  have e : ((ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 ≃L[ℝ] 𝔸) : 𝔸 →L[ℝ] 𝔸) = 1 := by ext x; rfl
  rw [e]; exact h

/-- The logarithm near the identity: the local inverse of `exp` at `0`. -/
noncomputable def logOne : 𝔸 → 𝔸 :=
  (hasStrictFDerivAt_exp_equiv (𝔸 := 𝔸)).localInverse exp _ 0

lemma exp_logOne : ∀ᶠ h in 𝓝 (1 : 𝔸), exp (logOne h) = h := by
  have h := (hasStrictFDerivAt_exp_equiv (𝔸 := 𝔸)).eventually_right_inverse
  rwa [NormedSpace.exp_zero] at h

lemma logOne_exp : ∀ᶠ m in 𝓝 (0 : 𝔸), logOne (exp m) = m :=
  (hasStrictFDerivAt_exp_equiv (𝔸 := 𝔸)).eventually_left_inverse

lemma logOne_one : logOne (1 : 𝔸) = 0 := by
  have h := (hasStrictFDerivAt_exp_equiv (𝔸 := 𝔸)).localInverse_apply_image
  rwa [NormedSpace.exp_zero] at h

lemma logOne_analytic : AnalyticAt ℝ (logOne : 𝔸 → 𝔸) 1 := by
  have h := ((hasStrictFDerivAt_exp_equiv (𝔸 := 𝔸)).toOpenPartialHomeomorph exp).analyticAt_symm'
    (i := ContinuousLinearEquiv.refl ℝ 𝔸)
    (hasStrictFDerivAt_exp_equiv (𝔸 := 𝔸)).mem_toOpenPartialHomeomorph_source
    (NormedSpace.exp_analytic (𝕂 := ℝ) 0) hasStrictFDerivAt_exp_equiv.hasFDerivAt.fderiv
  rw [HasStrictFDerivAt.toOpenPartialHomeomorph_coe, NormedSpace.exp_zero] at h
  exact h

lemma tendsto_logOne : Tendsto (logOne : 𝔸 → 𝔸) (𝓝 1) (𝓝 0) := by
  have h := (logOne_analytic (𝔸 := 𝔸)).continuousAt.tendsto
  rwa [logOne_one] at h

lemma logOne_isBigO : (fun h : 𝔸 => logOne h) =O[𝓝 1] fun h => h - 1 := by
  have h := (logOne_analytic (𝔸 := 𝔸)).differentiableAt.isBigO_sub
  simpa only [logOne_one, sub_zero] using h

/-- `logOne (1 + h) = h - h² / 2 + O(h³)`, for a family `f` with `f - 1` of order `n`. -/
lemma logOne_expansion {P : Type*} [NormedAddCommGroup P] {f : P → 𝔸} {n : ℕ} (hn : n ≠ 0)
    (hf : (fun p => f p - 1) =O[𝓝 0] fun p => ‖p‖ ^ n) :
    (fun p => logOne (f p) - ((f p - 1) - (1 / 2 : ℝ) • ((f p - 1) * (f p - 1)))) =O[𝓝 0]
      fun p => ‖p‖ ^ (3 * n) := by
  have t1 : Tendsto f (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_of_order hn hf).add_const 1
  set m : P → 𝔸 := fun p => logOne (f p) with hm
  have m1 : m =O[𝓝 0] fun p => ‖p‖ ^ n := (logOne_isBigO.comp_tendsto t1).trans hf
  have m0 : Tendsto m (𝓝 0) (𝓝 0) := tendsto_of_order hn m1
  have pw : ∀ {a b : P → 𝔸} {i j : ℕ}, a =O[𝓝 0] (fun p => ‖p‖ ^ (i * n)) →
      b =O[𝓝 0] (fun p => ‖p‖ ^ (j * n)) →
      (fun p => a p * b p) =O[𝓝 0] fun p => ‖p‖ ^ ((i + j) * n) := fun ha hb =>
    (ha.mul hb).congr_right fun p => by rw [← pow_add, add_mul]
  have m1' : m =O[𝓝 0] fun p => ‖p‖ ^ (1 * n) := by simpa using m1
  have hf' : (fun p => f p - 1) =O[𝓝 0] fun p => ‖p‖ ^ (1 * n) := by simpa using hf
  have e1 : (fun p => f p - (1 + m p + (1 / 2 : ℝ) • (m p * m p))) =O[𝓝 0]
      fun p => ‖p‖ ^ (3 * n) := by
    refine ((exp_expansion.comp_tendsto m0).trans ?_).congr' ?_ EventuallyEq.rfl
    · exact (m1.norm_left.pow 3).congr_right fun p => by rw [← pow_mul, mul_comm]
    · filter_upwards [t1.eventually exp_logOne] with p hp
      simp only [Function.comp_apply, hm, hp]
  have sq : (fun p => m p * m p) =O[𝓝 0] fun p => ‖p‖ ^ (2 * n) := pw m1' m1'
  have e2 : (fun p => (f p - 1) - m p) =O[𝓝 0] fun p => ‖p‖ ^ (2 * n) := by
    refine ((e1.trans (pow_mono_isBigO (Nat.mul_le_mul_right n (by norm_num)))).add
      (sq.const_smul_left (1 / 2 : ℝ))).congr_left fun p => ?_
    simp only [Pi.smul_apply]; abel
  have e3 : (fun p => (f p - 1) * (f p - 1) - m p * m p) =O[𝓝 0] fun p => ‖p‖ ^ (3 * n) := by
    refine ((pw (i := 1) (j := 2) hf' e2).add (pw (i := 2) (j := 1) e2 m1')).congr_left
      fun p => ?_
    noncomm_ring
  refine ((e3.const_smul_left (1 / 2 : ℝ)).sub e1).congr_left fun p => ?_
  simp only [Pi.smul_apply, hm]
  module

/-- The quadratic part of the Baker-Campbell-Hausdorff formula: for `a, b` of order `n ≥ 1`,
`log (e^a e^b) = a + b + (a b - b a) / 2 + O(3 n)`. -/
theorem log_exp_mul_exp {P : Type*} [NormedAddCommGroup P] {a b : P → 𝔸} {n : ℕ} (hn : n ≠ 0)
    (ha : a =O[𝓝 0] fun p => ‖p‖ ^ n) (hb : b =O[𝓝 0] fun p => ‖p‖ ^ n) :
    (fun p => logOne (exp (a p) * exp (b p)) -
      (a p + b p + (1 / 2 : ℝ) • (a p * b p - b p * a p))) =O[𝓝 0] fun p => ‖p‖ ^ (3 * n) := by
  have pw : ∀ {a b : P → 𝔸} {i j : ℕ}, a =O[𝓝 0] (fun p => ‖p‖ ^ (i * n)) →
      b =O[𝓝 0] (fun p => ‖p‖ ^ (j * n)) →
      (fun p => a p * b p) =O[𝓝 0] fun p => ‖p‖ ^ ((i + j) * n) := fun ha hb =>
    (ha.mul hb).congr_right fun p => by rw [← pow_add, add_mul]
  have mono : ∀ {i j : ℕ}, i ≤ j → (fun p : P => ‖p‖ ^ (j * n)) =O[𝓝 0] fun p => ‖p‖ ^ (i * n) :=
    fun h => pow_mono_isBigO (Nat.mul_le_mul_right n h)
  have ha' : a =O[𝓝 0] fun p => ‖p‖ ^ (1 * n) := by simpa using ha
  have hb' : b =O[𝓝 0] fun p => ‖p‖ ^ (1 * n) := by simpa using hb
  have ex : ∀ {a : P → 𝔸}, a =O[𝓝 0] (fun p => ‖p‖ ^ n) →
      (fun p => exp (a p) - (1 + a p + (1 / 2 : ℝ) • (a p * a p))) =O[𝓝 0]
        fun p => ‖p‖ ^ (3 * n) := fun h =>
    (exp_expansion.comp_tendsto (tendsto_of_order hn h)).trans
      ((h.norm_left.pow 3).congr_right fun p => by rw [← pow_mul, mul_comm])
  set r := fun p => exp (a p) - (1 + a p + (1 / 2 : ℝ) • (a p * a p)) with hr
  set r' := fun p => exp (b p) - (1 + b p + (1 / 2 : ℝ) • (b p * b p)) with hr'
  have r3 : r =O[𝓝 0] fun p => ‖p‖ ^ (3 * n) := ex ha
  have r3' : r' =O[𝓝 0] fun p => ‖p‖ ^ (3 * n) := ex hb
  have aa := (pw ha' ha').const_smul_left (1 / 2 : ℝ)
  have bb := (pw hb' hb').const_smul_left (1 / 2 : ℝ)
  -- the product of the two exponentials to second order
  have pr : (fun p => exp (a p) * exp (b p) - (1 + (a p + b p) + ((1 / 2 : ℝ) • (a p * a p) +
      a p * b p + (1 / 2 : ℝ) • (b p * b p)))) =O[𝓝 0] fun p => ‖p‖ ^ (3 * n) := by
    have u1 : (fun p => (a p + (1 / 2 : ℝ) • (a p * a p) + r p)) =O[𝓝 0]
        fun p => ‖p‖ ^ (1 * n) :=
      (ha'.add (aa.trans (mono (by norm_num)))).add (r3.trans (mono (by norm_num)))
    have u2 : (fun p => (b p + (1 / 2 : ℝ) • (b p * b p) + r' p)) =O[𝓝 0]
        fun p => ‖p‖ ^ (1 * n) :=
      (hb'.add (bb.trans (mono (by norm_num)))).add (r3'.trans (mono (by norm_num)))
    have v1 : (fun p => (1 / 2 : ℝ) • (a p * a p) + r p) =O[𝓝 0] fun p => ‖p‖ ^ (2 * n) :=
      aa.add (r3.trans (mono (by norm_num)))
    have v2 : (fun p => (1 / 2 : ℝ) • (b p * b p) + r' p) =O[𝓝 0] fun p => ‖p‖ ^ (2 * n) :=
      bb.add (r3'.trans (mono (by norm_num)))
    refine (((r3.add r3').add (pw (i := 1) (j := 2) ha' v2)).add
      (pw (i := 2) (j := 1) v1 u2)).congr_left fun p => ?_
    have h1 : exp (a p) = 1 + a p + (1 / 2 : ℝ) • (a p * a p) + r p := by simp only [hr]; abel
    have h2 : exp (b p) = 1 + b p + (1 / 2 : ℝ) • (b p * b p) + r' p := by simp only [hr']; abel
    rw [h1, h2]
    generalize (1 / 2 : ℝ) • (a p * a p) = A
    generalize (1 / 2 : ℝ) • (b p * b p) = B
    noncomm_ring
  have ab1 : (fun p => a p + b p) =O[𝓝 0] fun p => ‖p‖ ^ (1 * n) := ha'.add hb'
  have q2 : (fun p => (1 / 2 : ℝ) • (a p * a p) + a p * b p + (1 / 2 : ℝ) • (b p * b p)) =O[𝓝 0]
      fun p => ‖p‖ ^ (2 * n) := (aa.add (pw ha' hb')).add bb
  set f := fun p => exp (a p) * exp (b p) with hf
  have f2 : (fun p => f p - 1 - (a p + b p)) =O[𝓝 0] fun p => ‖p‖ ^ (2 * n) :=
    ((pr.trans (mono (by norm_num))).add q2).congr_left fun p => by simp only [hf]; abel
  have f1' : (fun p => f p - 1) =O[𝓝 0] fun p => ‖p‖ ^ (1 * n) :=
    ((f2.trans (mono (by norm_num))).add ab1).congr_left fun p => by abel
  have f1 : (fun p => f p - 1) =O[𝓝 0] fun p => ‖p‖ ^ n := by simpa using f1'
  have sq : (fun p => (f p - 1) * (f p - 1) - (a p + b p) * (a p + b p)) =O[𝓝 0]
      fun p => ‖p‖ ^ (3 * n) := by
    refine ((pw (i := 1) (j := 2) f1' f2).add (pw (i := 2) (j := 1) f2 ab1)).congr_left
      fun p => ?_
    noncomm_ring
  refine (((logOne_expansion hn f1).add pr).sub (sq.const_smul_left (1 / 2 : ℝ))).congr_left
    fun p => ?_
  simp only [Pi.smul_apply, hf, add_mul, mul_add]
  module

lemma Jet11.logOne {f : ℝ × ℝ → 𝔸} {w : 𝔸} (hf : Jet11 f 1 w) :
    Jet11 (fun p => logOne (f p)) 0 w := by
  have h1 := logOne_expansion two_ne_zero hf.sub_isBigO
  have h2 := (pow_mul_isBigO (k := 3) (by norm_num) hf.sub_isBigO hf.sub_isBigO).const_smul_left
    (1 / 2 : ℝ)
  refine (((h1.trans (pow_mono_isBigO (by norm_num))).sub h2).add hf).congr_left fun p => ?_
  simp only [Pi.smul_apply]
  abel

end log

/-! ### Families of the form `1 + ε² a + O(ε⁴)` -/

section exp2

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- `f ε = 1 + ε² a + O(ε⁴)` as `ε → 0`. -/
def Exp2 (f : ℝ → 𝔸) (a : 𝔸) : Prop :=
  (fun ε : ℝ => f ε - 1 - (ε ^ 2) • a) =O[𝓝 0] fun ε => ε ^ 4

lemma eps_smul_isBigO (n : ℕ) (c : 𝔸) :
    (fun ε : ℝ => (ε ^ n) • c) =O[𝓝 0] fun ε => ε ^ n := by
  refine IsBigO.of_bound ‖c‖ (Eventually.of_forall fun ε => ?_)
  rw [norm_smul, mul_comm]

lemma eps_mono {m n : ℕ} (h : m ≤ n) : (fun ε : ℝ => ε ^ n) =O[𝓝 0] fun ε => ε ^ m := by
  have h1 := pow_mono_isBigO (P := ℝ) h
  simp only [← norm_pow] at h1
  exact isBigO_norm_norm.1 h1

lemma eps_iff {W : Type*} [NormedAddCommGroup W] {f : ℝ → W} {n : ℕ} :
    (f =O[𝓝 0] fun ε : ℝ => ε ^ n) ↔ f =O[𝓝 0] fun ε : ℝ => ‖ε‖ ^ n := by
  simp only [← norm_pow]
  exact isBigO_norm_right.symm

lemma Exp2.sub_one {f : ℝ → 𝔸} {a : 𝔸} (hf : Exp2 f a) :
    (fun ε => f ε - 1) =O[𝓝 0] fun ε : ℝ => ε ^ 2 :=
  ((IsBigO.trans hf (eps_mono (by norm_num))).add (eps_smul_isBigO 2 a)).congr_left fun ε => by
    abel

lemma Exp2.tendsto {f : ℝ → 𝔸} {a : 𝔸} (hf : Exp2 f a) : Tendsto f (𝓝 0) (𝓝 1) := by
  simpa using (tendsto_of_order two_ne_zero (eps_iff.1 hf.sub_one)).add_const 1

/-- `(1 + ε² a + O(ε⁴)) (1 + ε² b + O(ε⁴)) = 1 + ε² (a + b) + O(ε⁴)`. -/
lemma Exp2.mul {f g : ℝ → 𝔸} {a b : 𝔸} (hf : Exp2 f a) (hg : Exp2 g b) :
    Exp2 (fun ε => f ε * g ε) (a + b) := by
  have h1 : (fun ε => (f ε - 1) * (g ε - 1)) =O[𝓝 0] fun ε : ℝ => ε ^ 4 :=
    (hf.sub_one.mul hg.sub_one).congr_right fun ε => by ring
  refine ((IsBigO.add hf hg).add h1).congr_left fun ε => ?_
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_add]
  abel

/-- `(1 + ε² a + O(ε⁴))⁻¹ = 1 - ε² a + O(ε⁴)`, with `Ring.inverse`. -/
lemma Exp2.inverse [CompleteSpace 𝔸] {f : ℝ → 𝔸} {a : 𝔸} (hf : Exp2 f a) :
    Exp2 (fun ε => Ring.inverse (f ε)) (-a) := by
  have ht : Tendsto (fun ε => f ε - 1) (𝓝 0) (𝓝 0) := by simpa using hf.tendsto.sub_const 1
  have h2 := (NormedRing.inverse_add_norm_diff_second_order (1 : 𝔸ˣ)).comp_tendsto ht
  simp only [Function.comp_def, Units.val_one, inv_one, one_mul, mul_one, add_sub_cancel] at h2
  have h3 : (fun ε : ℝ => ‖f ε - 1‖ ^ 2) =O[𝓝 0] fun ε : ℝ => ε ^ 4 :=
    (hf.sub_one.norm_left.pow 2).congr_right fun ε => by ring
  refine ((h2.trans h3).sub hf).congr_left fun ε => ?_
  rw [smul_neg]
  abel

/-- For a family that tends to the identity, `log f_ε = ε² a + O(ε⁴)` and `f_ε = 1 + ε² a + O(ε⁴)`
are equivalent. -/
theorem exp2_iff_logOne [CompleteSpace 𝔸] {f : ℝ → 𝔸} (hf : Tendsto f (𝓝 0) (𝓝 1)) (a : 𝔸) :
    (fun ε : ℝ => logOne (f ε) - (ε ^ 2) • a) =O[𝓝 0] (fun ε => ε ^ 4) ↔ Exp2 f a := by
  have hexp : ∀ᶠ ε in 𝓝 0, exp (logOne (f ε)) = f ε := hf.eventually exp_logOne
  have hlog0 : Tendsto (fun ε => logOne (f ε)) (𝓝 0) (𝓝 0) := tendsto_logOne.comp hf
  have hquad : (fun ε : ℝ => logOne (f ε)) =O[𝓝 0] (fun ε : ℝ => ε ^ 2) →
      (fun ε => f ε - 1 - logOne (f ε)) =O[𝓝 0] fun ε : ℝ => ε ^ 4 := by
    intro hu
    have h1 := exp_expansion.comp_tendsto hlog0
    have h2 : (fun ε : ℝ => ‖logOne (f ε)‖ ^ 3) =O[𝓝 0] fun ε : ℝ => ε ^ 4 :=
      ((hu.norm_left.pow 3).congr_right fun ε => by ring_nf).trans
        (eps_mono (by norm_num : 4 ≤ 6))
    have h3 : (fun ε : ℝ => (1 / 2 : ℝ) • (logOne (f ε) * logOne (f ε))) =O[𝓝 0]
        fun ε : ℝ => ε ^ 4 :=
      ((hu.mul hu).congr_right fun ε => by ring).const_smul_left (1 / 2 : ℝ)
    refine ((h1.trans h2).add h3).congr' ?_ EventuallyEq.rfl
    filter_upwards [hexp] with ε h
    simp only [Function.comp_apply, h]
    abel
  constructor
  · intro h
    have hu : (fun ε : ℝ => logOne (f ε)) =O[𝓝 0] fun ε : ℝ => ε ^ 2 :=
      ((h.trans (eps_mono (by norm_num))).add (eps_smul_isBigO 2 a)).congr_left fun ε => by abel
    exact ((hquad hu).add h).congr_left fun ε => by abel
  · intro h
    have hu : (fun ε : ℝ => logOne (f ε)) =O[𝓝 0] fun ε : ℝ => ε ^ 2 :=
      (logOne_isBigO.comp_tendsto hf).trans h.sub_one
    exact (IsBigO.sub h (hquad hu)).congr_left fun ε => by abel

/-- The leading term of the role-complete loop, as in the note on gauges that the paper cites: if
`T_ε(x, y) = 1 + ε² b(x, y) + O(ε⁴)` with `b` bilinear, then
`T_ε(x_i, y_j) T_ε(x_j, y_j)⁻¹ T_ε(x_j, y_k) T_ε(x_i, y_k)⁻¹ = 1 + ε² b(x_i - x_j, y_j - y_k) +
O(ε⁴)`. -/
theorem role_leading [CompleteSpace 𝔸] {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (b : X →ₗ[ℝ] Y →ₗ[ℝ] 𝔸) (T : X → Y → ℝ → 𝔸)
    (hT : ∀ x y, Exp2 (T x y) (b x y)) (xi xj : X) (yj yk : Y) :
    Exp2 (fun ε => T xi yj ε * Ring.inverse (T xj yj ε) * T xj yk ε *
        Ring.inverse (T xi yk ε)) (b (xi - xj) (yj - yk)) := by
  have h := (((hT xi yj).mul (hT xj yj).inverse).mul (hT xj yk)).mul (hT xi yk).inverse
  have e : b xi yj + -b xj yj + b xj yk + -b xi yk = b (xi - xj) (yj - yk) := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  rwa [e] at h

end exp2

end AlbertEdgeTransport
