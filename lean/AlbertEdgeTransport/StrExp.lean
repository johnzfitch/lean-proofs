/-
Section 6.10 of "Exactly Three Channels Generate F₄-Equivariant Pair Transport": the exponential of
an element of `str(J) = L(J) ⊕ Der(J)` belongs to `Str₊(J)`. This is used for the jet edge operator
of Construction 6.24.

For `Z` in `str(J)` one has `Z P(x) + P(x) Z* = P(Z x, x)`, the linearized form of
`P(g x) = g P(x) g*`. It holds for `Z = L_a` and for derivations, since there the exponentials are
known, and it is linear in `Z`. Hence `exp(-t Z) P(exp(t Z) x) exp(-t Z*)` has derivative zero in
`t`. The path `exp(t Z) x` cannot leave the cone, since `N` does not vanish on it.
-/
import AlbertEdgeTransport.PairTransport
import AlbertEdgeTransport.OffStructure
import AlbertEdgeTransport.Peirce
import Mathlib.Analysis.Calculus.MeanValue

namespace AlbertEdgeTransport

open AlbertPairChannels
open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X tr
open Finset AlbertPairChannels.J TensorProduct
open Asymptotics Filter Topology
open NormedSpace (exp)
open LinearMap (adjoint)
open scoped RealInnerProductSpace

/-- `Z P(x) + P(x) Z* = 2 (L_x L_(Zx) + L_(Zx) L_x) - 2 L_(x ∘ Zx)` for `Z` in `str(J)`. -/
lemma str_identity {A : Module.End ℝ J} (hA : A ∈ strJ) (x : J) :
    (2 : ℝ) • (Lam x * Lam (A x) + Lam (A x) * Lam x) - (2 : ℝ) • Lam (x * A x) =
      toC A * toC (P x) + toC (P x) * star (toC A) := by
  obtain ⟨a, D, hD, rfl⟩ := mem_strJ.1 hA
  have h1 := mixed_identity (jet_exp (toC (L a))) (Eventually.of_forall fun p => by
    have h : (p.1 * p.2) • toC (L a) = (2 : ℝ) • toC (L ((1 / 2 * (p.1 * p.2)) • a)) := by
      rw [map_smul, map_smul, smul_smul]; congr 1; ring
    rw [h, ← P_expJ]
    exact inStrP_P (expJ_mem _)) x
  have h2 := mixed_identity (jet_exp (toC D)) (Eventually.of_forall fun p =>
    inStrP_exp (derC.smul_mem _ (toC_mem_derC.2 hD))) x
  have e : (L a + D) x = toC (L a) x + toC D x := rfl
  rw [e, map_add toC, star_add, mul_add, map_add, map_add, add_mul, mul_add, mul_add, add_mul,
    add_add_add_comm (toC (L a) * _), ← h1, ← h2]
  module

section flow

variable {A : Module.End ℝ J} (hA : A ∈ strJ) (x : J)

lemma exp_neg_mul (Z : J →L[ℝ] J) (t : ℝ) : exp ((-t) • Z) * exp (t • Z) = 1 := by
  rw [neg_smul]; exact (expU (t • Z)).4

include hA in
/-- `P(exp(t Z) x) = exp(t Z) P(x) exp(t Z)*`. -/
theorem P_exp_str (t : ℝ) : toC (P (exp (t • toC A) x)) =
    exp (t • toC A) * toC (P x) * star (exp (t • toC A)) := by
  set Z := toC A with hZ
  set w : ℝ → J := fun t => exp (t • Z) x with hw
  have hw' : ∀ t, HasDerivAt w (Z (w t)) t := fun t => by
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) Z t).clm_apply (hasDerivAt_const t x)
    rw [map_zero, add_zero] at h
    exact h
  have hP : ∀ t, HasDerivAt (fun t => toC (P (w t)))
      (Z * toC (P (w t)) + toC (P (w t)) * star Z) t := fun t => by
    have h1 : HasDerivAt (fun t => Lam (w t)) (Lam (Z (w t))) t :=
      Lam.hasFDerivAt.comp_hasDerivAt t (hw' t)
    have h2 : HasDerivAt (fun t => w t * w t) (Z (w t) * w t + w t * Z (w t)) t := by
      have := (mulC.hasFDerivAt.comp_hasDerivAt t (hw' t)).clm_apply (hw' t)
      exact this
    have h3 := ((h1.mul h1).const_smul (2 : ℝ)).sub (Lam.hasFDerivAt.comp_hasDerivAt t h2)
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => toC_P _)
    rw [mul_comm (Z (w t)) (w t), ← two_smul ℝ (w t * Z (w t)), map_smul,
      add_comm (Lam (Z (w t)) * _)]
    exact str_identity hA (w t)
  have hF : ∀ t, HasDerivAt (fun t : ℝ => exp ((-t) • Z) * toC (P (w t)) * exp ((-t) • star Z))
      0 t := fun t => by
    have e : ∀ Y : J →L[ℝ] J, HasDerivAt (fun t : ℝ => exp ((-t) • Y)) (-(exp ((-t) • Y) * Y)) t :=
      fun Y => by
        have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (-t)).scomp t (hasDerivAt_neg t)
        rw [neg_one_smul] at h
        exact h
    have e' : ∀ Y : J →L[ℝ] J, HasDerivAt (fun t : ℝ => exp ((-t) • Y)) (-(Y * exp ((-t) • Y))) t :=
      fun Y => by
        have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) Y (-t)).scomp t (hasDerivAt_neg t)
        rw [neg_one_smul] at h
        exact h
    refine (((e Z).mul (hP t)).mul (e' (star Z))).congr_deriv ?_
    change (-(exp ((-t) • Z) * Z) * toC (P (w t)) +
      exp ((-t) • Z) * (Z * toC (P (w t)) + toC (P (w t)) * star Z)) * exp ((-t) • star Z) +
        exp ((-t) • Z) * toC (P (w t)) * -(star Z * exp ((-t) • star Z)) = 0
    generalize exp ((-t) • Z) = E1
    generalize exp ((-t) • star Z) = E2
    noncomm_ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt)
    (fun t => (hF t).deriv) t 0
  simp only [neg_zero, zero_smul, NormedSpace.exp_zero, one_mul, mul_one] at hc
  have h0 : w 0 = x := by rw [hw]; simp only [zero_smul, NormedSpace.exp_zero]; rfl
  rw [h0] at hc
  have e3 : star (exp (t • Z)) = exp (t • star Z) := by
    rw [star_exp_clm, star_smul, star_trivial t]
  rw [← hc, e3]
  have i1 : exp (t • Z) * exp ((-t) • Z) = 1 := by rw [neg_smul]; exact (expU (t • Z)).3
  have i2 := exp_neg_mul (star Z) t
  calc toC (P (w t)) = 1 * toC (P (w t)) * 1 := by rw [one_mul, mul_one]
    _ = (exp (t • Z) * exp ((-t) • Z)) * toC (P (w t)) *
        (exp ((-t) • star Z) * exp (t • star Z)) := by rw [i1, i2]
    _ = _ := by simp only [mul_assoc]

include hA in
lemma nrm_exp_str (t : ℝ) (hx : nrm x ≠ 0) : nrm (exp (t • toC A) x) ≠ 0 := by
  intro h
  have h1 := congrArg (fun B : J →L[ℝ] J => LinearMap.det B.toLinearMap) (P_exp_str hA x t)
  have e : ∀ B C : J →L[ℝ] J, LinearMap.det (B * C).toLinearMap =
    LinearMap.det B.toLinearMap * LinearMap.det C.toLinearMap := fun B C => map_mul _ _ _
  have e2 : ∀ B C : J →L[ℝ] J, B * C = 1 → LinearMap.det C.toLinearMap ≠ 0 := fun B C hBC h0 => by
    have h3 := congrArg (fun B : J →L[ℝ] J => LinearMap.det B.toLinearMap) hBC
    simp only [e, h0, mul_zero] at h3
    have h4 : LinearMap.det (1 : J →L[ℝ] J).toLinearMap = 1 := map_one _
    rw [h4] at h3
    exact zero_ne_one h3
  have h5 : LinearMap.det (exp (t • toC A)).toLinearMap ≠ 0 :=
    e2 _ _ (exp_neg_mul (toC A) t)
  have h6 : LinearMap.det (star (exp (t • toC A))).toLinearMap ≠ 0 := by
    rw [star_exp_clm, star_smul, star_trivial t]
    exact e2 _ _ (exp_neg_mul (star (toC A)) t)
  have h7 : LinearMap.det (P x) ≠ 0 := by rw [det_P]; exact pow_ne_zero _ hx
  simp only [e] at h1
  have h8 : LinearMap.det (toC (P (exp (t • toC A) x))).toLinearMap = 0 := by
    change LinearMap.det (P _) = 0
    rw [det_P, h, zero_pow (by norm_num)]
  rw [h8] at h1
  exact mul_ne_zero (mul_ne_zero h5 h7) h6 h1.symm

include hA in
lemma exp_str_mem_Om (hx : x ∈ Om) (t : ℝ) : exp (t • toC A) x ∈ Om := by
  have hc : Continuous fun t : ℝ => exp (t • toC A) x := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact ((hasDerivAt_exp_smul_const (𝕂 := ℝ) (toC A) t).clm_apply
      (hasDerivAt_const t x)).continuousAt
  have h0 : (fun t : ℝ => exp (t • toC A) x) 0 ∈ Om := by
    simp only [zero_smul, NormedSpace.exp_zero]; exact hx
  have hcl : IsClosed {t : ℝ | exp (t • toC A) x ∈ Om} := by
    have h1 : {t : ℝ | exp (t • toC A) x ∈ Om} = {t : ℝ | exp (t • toC A) x ∈ closure Om} := by
      ext t
      refine ⟨fun h => subset_closure h, fun h => ?_⟩
      rw [Set.mem_ofPred_eq, ← posSemi_iff] at h
      have h2 := nrm_exp_str hA x t (nrm_pos hx).ne'
      obtain ⟨g, d, hd⟩ := exists_diag (exp (t • toC A) x)
      refine (mem_Om_of hd).2 fun i => ?_
      have h3 : 0 ≤ d i := by
        have h4 := h (g⁻¹ (E i))
        rw [← F4.inner_map g, F4.map_mul, F4.apply_inv, hd, inner_coord] at h4
        simp only [dg_diag_mul, en_diag_mul, en_E, dg_E, smul_zero, inn_zero_right, sum_const_zero,
          mul_zero, add_zero] at h4
        simpa using h4
      refine lt_of_le_of_ne h3 fun h4 => h2 ?_
      rw [← F4.nrm_map g, hd, nrm_diag]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h4.symm
    rw [h1]
    exact isClosed_closure.preimage hc
  have h2 : IsClopen {t : ℝ | exp (t • toC A) x ∈ Om} := ⟨hcl, isOpen_Om.preimage hc⟩
  have h3 := h2.eq_univ ⟨0, h0⟩
  exact h3.ge (Set.mem_univ t)

end flow

/-- The exponential of an element of `str(J)` belongs to `Str₊(J)`. -/
theorem inStrP_exp_str {A : Module.End ℝ J} (hA : A ∈ strJ) : InStrP (exp (toC A)) := by
  have h1 : exp (toC A) = exp ((1 : ℝ) • toC A) := by rw [one_smul]
  have i1 : exp (toC A) * exp (-toC A) = 1 := (expU (toC A)).3
  have i2 : exp (-toC A) * exp (toC A) = 1 := (expU (toC A)).4
  let e : J ≃ₗ[ℝ] J := LinearEquiv.ofLinearMap (exp (toC A)).toLinearMap (exp (-toC A)).toLinearMap
    (LinearMap.ext fun x => DFunLike.congr_fun i1 x)
    (LinearMap.ext fun x => DFunLike.congr_fun i2 x)
  have he : toC e.toLinearMap = exp (toC A) := rfl
  refine ⟨e, ⟨fun x => ?_, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩, he⟩
  · refine toC_injective ?_
    have h2 := P_exp_str hA x 1
    rw [← h1] at h2
    rw [map_mul, map_mul, ← star_toC, he]
    exact h2
  · have h2 := exp_str_mem_Om hA _ h (-1)
    rw [neg_one_smul] at h2
    have h3 : exp (-toC A) (e x) = x := DFunLike.congr_fun i2 x
    rwa [h3] at h2
  · have h2 := exp_str_mem_Om hA _ h 1
    rw [one_smul] at h2
    exact h2

end AlbertEdgeTransport
