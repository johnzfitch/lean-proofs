/-
Section 4.3 of "Exactly Three Channels Generate F₄-Equivariant Pair Transport": Proposition 4.11,
the leading compact curvature of the role-complete triangle loop on the Albert algebra.

The edge maps are `T_ε(x, y) = 𝒰(exp_J ε x, exp_J ε y)`. The small-loop expansion of
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra" gives
`log T_ε(x, y) = ε²/2 [L_x, L_y] + O(ε⁴)`; the loop is a product of four such factors, and the four
terms add up to `ε²/2 [L_(x_i - x_j), L_(y_j - y_k)]`.

The logarithm of `F₄` is the one of a log chart `B`. Near the identity it agrees with the local
inverse of the exponential series (`logF_eventually`).
-/
import AlbertEdgeTransport.Residue
import AlbertPairChannels.LogDomain
import AlbertPairChannels.Channels

namespace AlbertEdgeTransport

open AlbertPairChannels
open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset AlbertPairChannels.J TensorProduct
open Asymptotics Filter Topology
open NormedSpace (exp)
open LinearMap (adjoint)
open scoped RealInnerProductSpace

/-! ### The logarithm of a log chart near the identity -/

section chart

variable {B : Set (J →L[ℝ] J)}

lemma toCLM_one : F4.toCLM 1 = 1 := rfl

lemma toCLM_mul (g h : F4) : F4.toCLM (g * h) = F4.toCLM g * F4.toCLM h := rfl

lemma inverse_toCLM (g : F4) : Ring.inverse (F4.toCLM g) = F4.toCLM g⁻¹ :=
  Ring.inverse_unit (F4.toU g)

/-- Near the identity the logarithm of a log chart is the local inverse of `exp`. -/
theorem logF_eventually (hB : IsLogChart B) {P : Type*} {l : Filter P} {f : P → F4}
    (hf : Tendsto (fun p => F4.toCLM (f p)) l (𝓝 1)) :
    ∀ᶠ p in l, (∃ Z ∈ B, exp Z = F4.toCLM (f p)) ∧ logF B (f p) = logOne (F4.toCLM (f p)) := by
  obtain ⟨N, hN, hN'⟩ := hB.image
  obtain ⟨k, hk⟩ := hB.inverse
  have h1 : (1 : J →L[ℝ] J) ∈ N := by
    rw [← toCLM_one, hN']
    exact ⟨0, hB.zero_mem, by rw [NormedSpace.exp_zero, toCLM_one]⟩
  have hk0 := hk 0 hB.zero_mem
  rw [NormedSpace.exp_zero] at hk0
  have hkt : Tendsto k (𝓝 1) (𝓝 0) := by
    have h := hk0.2.continuousAt.tendsto
    rwa [hk0.1] at h
  filter_upwards [hf.eventually (hN.mem_nhds h1), (hkt.comp hf).eventually logOne_exp]
    with p h2 h3
  obtain ⟨Z, hZ, hZe⟩ := (hN' (f p)).1 h2
  refine ⟨⟨Z, hZ, hZe⟩, ?_⟩
  rw [logF_eq hB hZ hZe.symm]
  have h4 : k (F4.toCLM (f p)) = Z := by rw [← hZe]; exact (hk Z hZ).1
  simp only [Function.comp_apply, h4] at h3
  rw [← hZe, h3]

lemma Uc_one_one : Uc 1 1 = 1 := by
  refine F4.ext fun y => ?_
  rw [Uc_apply one_mem_Om one_mem_Om]
  rw [starJ, Ps_one one_mem_Om, Pn_Ps one_mem_Om, Ps_one_left]; rfl

end chart

/-! ### Proposition 4.11 -/

/-- The square of the Frobenius norm of an operator on `J`: `tr (A* A)`. -/
noncomputable def frobSq (A : Module.End ℝ J) : ℝ := LinearMap.trace ℝ J (adjoint A * A)

/-- The role-complete loop `T(x_i, y_j) T(x_j, y_j)⁻¹ T(x_j, y_k) T(x_i, y_k)⁻¹` of the edge maps
`T_ε(x, y) = 𝒰(exp_J ε x, exp_J ε y)`. -/
noncomputable def roleLoop (xi xj yj yk : V) (ε : ℝ) : F4 :=
  let T : V → V → F4 := fun x y => Uc (expJ (ε • (x : J))) (expJ (ε • (y : J)))
  T xi yj * (T xj yj)⁻¹ * T xj yk * (T xi yk)⁻¹

/-- `𝒰(exp_J ε x, exp_J ε y) = 1 + ε²/2 [L_x, L_y] + O(ε⁴)`. -/
lemma exp2_Uc (x y : V) : Exp2 (fun ε => F4.toCLM (Uc (expJ (ε • (x : J))) (expJ (ε • (y : J)))))
    ((1 / 2 : ℝ) • toC (br (x : J) y)) := by
  obtain ⟨r, hr, hB⟩ := exists_logChart
  have hB := hB r hr le_rfl
  have hc : ∀ x : V, AnalyticAt ℝ (fun ε : ℝ => expJ (ε • (x : J))) 0 := fun x =>
    an_expJ (by fun_prop)
  have h1 : Tendsto (fun ε : ℝ => F4.toCLM (Uc (expJ (ε • (x : J))) (expJ (ε • (y : J)))))
      (𝓝 0) (𝓝 1) := by
    have h := (an_Uc (hc x) (hc y) (expJ_mem _) (expJ_mem _)).continuousAt.tendsto
    rwa [zero_smul, zero_smul, expJ_zero, Uc_one_one, toCLM_one] at h
  refine (exp2_iff_logOne h1 _).1 ?_
  refine (small_loop hB x y).2.1.congr' ?_ EventuallyEq.rfl
  filter_upwards [logF_eventually hB h1] with ε h
  rw [h.2, smul_smul, mul_comm (ε ^ 2)]

lemma exp2_roleLoop (xi xj yj yk : V) : Exp2 (fun ε => F4.toCLM (roleLoop xi xj yj yk ε))
    ((1 / 2 : ℝ) • toC (br ((xi - xj : V) : J) ((yj - yk : V) : J))) := by
  let b : V →ₗ[ℝ] V →ₗ[ℝ] (J →L[ℝ] J) :=
    (1 / 2 : ℝ) • (br.compl₁₂ V.subtype V.subtype).compr₂ toC.toLinearMap
  have h := role_leading b (fun x y ε => F4.toCLM (Uc (expJ (ε • (x : J))) (expJ (ε • (y : J)))))
    exp2_Uc xi xj yj yk
  simp only [inverse_toCLM] at h
  exact h

section frob

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

lemma trace_adjoint_mul {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ H)
    (A C : Module.End ℝ H) : LinearMap.trace ℝ H (adjoint A * C) = ∑ i, ⟪A (b i), C (b i)⟫ := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Module.End.mul_apply, LinearMap.adjoint_inner_right]

omit [FiniteDimensional ℝ H] in
lemma apply_isBigO {f : ℝ → H →L[ℝ] H} {m : ℕ} (hf : f =O[𝓝 0] fun ε : ℝ => ε ^ m) {e : H}
    (he : ‖e‖ = 1) : (fun ε => ‖f ε e‖) =O[𝓝 0] fun ε : ℝ => ε ^ m := by
  refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun ε => ?_)) hf
  rw [norm_norm, one_mul]
  refine ((f ε).le_opNorm _).trans ?_
  rw [he, mul_one]

/-- The order of the Frobenius inner product of two families of operators. -/
lemma frob_isBigO {f g : ℝ → H →L[ℝ] H} {m n : ℕ} (hf : f =O[𝓝 0] fun ε : ℝ => ε ^ m)
    (hg : g =O[𝓝 0] fun ε : ℝ => ε ^ n) :
    (fun ε => LinearMap.trace ℝ H (adjoint (f ε).toLinearMap * (g ε).toLinearMap)) =O[𝓝 0]
      fun ε : ℝ => ε ^ (m + n) := by
  have b := stdOrthonormalBasis ℝ H
  simp only [trace_adjoint_mul b]
  apply IsBigO.fun_sum
  intro i _
  refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun ε => ?_))
    (((apply_isBigO hf (b.norm_eq_one i)).mul (apply_isBigO hg (b.norm_eq_one i))).congr_right
      fun ε => (pow_add ε m n).symm)
  rw [one_mul]
  exact (norm_inner_le_norm _ _).trans (le_abs_self _)

end frob

/-- The quartic law of the class score: if `H_ε = 1 + ε² Z + O(ε⁴)`, then
`‖1 - H_ε‖_F² = ε⁴ ‖Z‖_F² + O(ε⁶)`. -/
theorem quartic_score {H : ℝ → J →L[ℝ] J} {Z : J →L[ℝ] J} (hH : Exp2 H Z) :
    (fun ε : ℝ => frobSq (1 - H ε).toLinearMap - ε ^ 4 * frobSq Z.toLinearMap) =O[𝓝 0]
      fun ε => ε ^ 6 := by
  have h1 := eps_smul_isBigO 2 Z
  have h2 := frob_isBigO (hH.trans (eps_mono (by norm_num : 4 ≤ 4))) (hH.sub_one)
  have h3 := frob_isBigO h1 (hH.trans (eps_mono (by norm_num : 4 ≤ 4)))
  refine (h2.add h3).congr_left fun ε => ?_
  have e1 : (1 - H ε).toLinearMap = -(H ε - 1).toLinearMap := by ext x; simp
  have e2 : (H ε - 1).toLinearMap =
      (H ε - 1 - ε ^ 2 • Z).toLinearMap + (ε ^ 2) • Z.toLinearMap := by ext x; simp
  have e3 : ((ε ^ 2) • Z).toLinearMap = (ε ^ 2) • Z.toLinearMap := rfl
  rw [frobSq, frobSq, e1, map_neg, neg_mul_neg, e3]
  generalize (H ε - 1 - ε ^ 2 • Z).toLinearMap = R at *
  rw [e2]
  simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_eq_mul]
  ring

/-- **Proposition 4.11.** The leading compact curvature on the Albert carrier. For
`x_i, x_j, y_j, y_k ∈ V` let `H_ε` be the role-complete loop of the edge maps
`T_ε(x, y) = 𝒰(exp_J ε x, exp_J ε y)`, let `W = (x_i - x_j) ∧ (y_j - y_k)`, as the antisymmetric
tensor `½ (a ⊗ b - b ⊗ a)`, and let `β (a ∧ b) = [L_a, L_b]`. Then `log H_ε = ε²/2 β(W) + O(ε⁴)`
for the logarithm of every log chart; `β` sees the `52` component of `W` only, and among the
antisymmetric tensors its kernel is the summand `273`; and
`½ ‖1 - H_ε‖_F² = ε⁴/8 ‖β(W)‖_F² + O(ε⁶)`. -/
theorem albert_role_leading {B : Set (J →L[ℝ] J)} (hB : IsLogChart B) (xi xj yj yk : V)
    {W : V ⊗[ℝ] V} (hW : W = (1 / 2 : ℝ) • ((xi - xj) ⊗ₜ (yj - yk) - (yj - yk) ⊗ₜ (xi - xj))) :
    ((brT W : Module.End ℝ J) = br ((xi - xj : V) : J) ((yj - yk : V) : J)) ∧
    (∀ᶠ ε in 𝓝 (0 : ℝ), ∃ Z ∈ B, exp Z = F4.toCLM (roleLoop xi xj yj yk ε)) ∧
    ((fun ε : ℝ => logF B (roleLoop xi xj yj yk ε) - (1 / 2 * ε ^ 2) • toC (brT W).1) =O[𝓝 0]
      fun ε => ε ^ 4) ∧
    (W = Pr 2 W + Pr 3 W ∧ brT W = brT (Pr 2 W) ∧ brT (Pr 3 W) = 0 ∧
      (R 3).toSubmodule = Alt2V ⊓ LinearMap.ker brT) ∧
    (fun ε : ℝ => 1 / 2 * frobSq (1 - (roleLoop xi xj yj yk ε).1.toLinearMap) -
      1 / 8 * ε ^ 4 * frobSq (brT W).1) =O[𝓝 0] fun ε => ε ^ 6 := by
  have h1 : (brT W : Module.End ℝ J) = br ((xi - xj : V) : J) ((yj - yk : V) : J) := by
    rw [hW, map_smul, map_sub, Submodule.coe_smul, Submodule.coe_sub, coe_brT_tmul, coe_brT_tmul,
      br_swap ((xi - xj : V) : J)]
    module
  have h2 := exp2_roleLoop xi xj yj yk
  have h3 := logF_eventually hB h2.tendsto
  have hA : W ∈ Alt2V := by
    rw [mem_Alt2V, hW, map_smul, map_sub, swapT_tmul, swapT_tmul]; module
  have h4 : W = Pr 2 W + Pr 3 W := by
    change W = Pi52 W + ((1 / 2 : ℝ) • (W - swapT W) - Pi52 W)
    rw [mem_Alt2V.1 hA]; module
  have h5 : brT (Pr 3 W) = 0 := by
    have h := (ker_brT.1.le (Pr_mem_R 3 W)).2
    exact h
  refine ⟨h1, h3.mono fun ε h => h.1, ?_, ⟨h4, ?_, h5, ker_brT.1⟩, ?_⟩
  · refine ((exp2_iff_logOne h2.tendsto _).2 h2).congr' ?_ EventuallyEq.rfl
    filter_upwards [h3] with ε h
    rw [h.2, h1, smul_smul, mul_comm (ε ^ 2)]
  · conv_lhs => rw [h4, map_add, h5, add_zero]
  · refine ((quartic_score h2).const_mul_left (1 / 2)).congr_left fun ε => ?_
    have e1 : (1 - F4.toCLM (roleLoop xi xj yj yk ε)).toLinearMap =
        1 - (roleLoop xi xj yj yk ε).1.toLinearMap := rfl
    have e2 : frobSq ((1 / 2 : ℝ) • toC (br ((xi - xj : V) : J) ((yj - yk : V) : J))).toLinearMap =
        1 / 4 * frobSq (brT W).1 := by
      rw [h1]
      have : ((1 / 2 : ℝ) • toC (br ((xi - xj : V) : J) ((yj - yk : V) : J))).toLinearMap =
        (1 / 2 : ℝ) • br ((xi - xj : V) : J) ((yj - yk : V) : J) := rfl
      rw [this, frobSq, frobSq, map_smulₛₗ, smul_mul_assoc, mul_smul_comm, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, conj_trivial]
      ring
    rw [e1, e2]
    ring

end AlbertEdgeTransport
