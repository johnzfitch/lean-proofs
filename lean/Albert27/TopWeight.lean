/-
"Albert 27", Section 9.3: the conformal weight of the affine **26**, equation for `Δ₂₆(k)`, and the
arithmetic of Theorem 9.6.

The paper quotes `C₂(26) = 12` for the invariant form of `𝔣₄` whose long roots have squared length
2, which is `1/(2h^∨) = 1/18` of the Killing form. Here the Casimir operator of `Der(J)` on `V` is
computed: `Σ X_a Y_a = 12` for bases `X`, `Y` that are dual for `1/18` of the Killing form. The
Killing form of `Der(J)` is `3 Tr_V(AA')`. It follows from the Killing form of `Der(J) ⊕ V`, and the
Casimir operator from `Tr(D_{x,y}A) = ((n+10)/12) q(Ax,y)` and `Σ D_{y,e_i}e_i = ((n-2)/4) y`.

The module `L_9(𝔣₄; ω₄)` and the statements about `L_9(𝔣₄)` in Theorems 9.4 and 9.6 and Corollary
9.5 are not formalized. Proved is the number `h_M = 12/(2(9+9)) = 1/3` and that it is
neither an integer nor half an integer, so `e^{2πi/3}` is neither 1 nor -1.
-/
import Albert27.AffineE6
import Albert27.DerTrace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)
open LinearMap (trace)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V} (hE : IsCarrier E)

include hE

/-- The Killing form of `Der(J)` on `V`, for every carrier: `((5n-22)/(n+10)) Tr_V(AA')`. For
`n = 26`, where `Der(J) = 𝔣₄`, the factor is 3. -/
theorem IsCarrier.killing_kerDefect (A A' : E.kerDefect) :
    killingForm ℝ E.kerDefect A A' = (5 * (finrank ℝ V : ℝ) - 22) / ((finrank ℝ V : ℝ) + 10) *
      trace ℝ V ((A : Module.End ℝ V) * A') := by
  have := hE.finite
  have hpos : (finrank ℝ V : ℝ) + 10 ≠ 0 := by positivity
  have h := Env.killing_der hE A A'
  have e : killingForm ℝ (Env hE) (Env.mk A 0) (Env.mk A' 0) =
      trace ℝ (E.kerDefect × V) (LinearMap.prodMap
        (LieAlgebra.ad ℝ E.kerDefect A ∘ₗ LieAlgebra.ad ℝ E.kerDefect A')
        ((A : Module.End ℝ V) * A')) := by
    rw [killingForm_apply_apply]
    change trace ℝ (E.kerDefect × V) _ = _
    congr 1
    refine LinearMap.ext fun p => ?_
    change ⁅(Env.mk A 0 : Env hE), ⁅(Env.mk A' 0 : Env hE), Env.mk p.1 p.2⁆⁆ = _
    rw [Env.lie_def, Env.lie_def]
    have h0 : ∀ y : V, (⟨E.delta 0 y, delta_mem_kerDefect hE.nondeg 0 y⟩ : E.kerDefect) = 0 :=
      fun y => Subtype.ext (LinearMap.ext fun z => by simp [delta_apply])
    rw [h0, h0, add_zero, add_zero, map_zero, map_zero, sub_zero, sub_zero]
    rfl
  rw [e, LinearMap.trace_prodMap'] at h
  rw [killingForm_apply_apply, eq_sub_of_add_eq h]
  field_simp
  ring

/-- `Σ Y_a X_a = 3t(n-2)/(n+10)` on `V` for bases of `Der(J)` with `Tr_V(X_a Y_b) = t δ_{ab}`. -/
theorem IsCarrier.casimir_trace {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X Y : Basis κ ℝ E.kerDefect) {t : ℝ} (ht : t ≠ 0)
    (h : ∀ a b, trace ℝ V ((X a : Module.End ℝ V) * (Y b : Module.End ℝ V)) =
      if a = b then t else 0)
    (z : V) : ∑ a, (Y a : Module.End ℝ V) ((X a : Module.End ℝ V) z) =
      (3 * t * ((finrank ℝ V : ℝ) - 2) / ((finrank ℝ V : ℝ) + 10)) • z := by
  have := hE.finite
  have hpos : (finrank ℝ V : ℝ) + 10 ≠ 0 := by positivity
  obtain ⟨b, hb⟩ := hE.exists_onb
  set c := ((finrank ℝ V : ℝ) + 10) / 12 with hc
  have hc0 : c ≠ 0 := by rw [hc]; positivity
  have h1 : ∀ x y, E.delta x y = ∑ a, (c / t * E.B ((X a : Module.End ℝ V) x) y) •
      (Y a : Module.End ℝ V) := fun x y => by
    have h2 := Y.sum_repr ⟨E.delta x y, delta_mem_kerDefect hE.nondeg x y⟩
    have h3 := congrArg Subtype.val h2
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h3
    have h4 : ∀ a, Y.repr ⟨E.delta x y, delta_mem_kerDefect hE.nondeg x y⟩ a =
        c / t * E.B ((X a : Module.End ℝ V) x) y := fun a => by
      have h5 := hE.trace_delta_der x y (X a).2
      rw [LinearMap.trace_mul_comm, ← h3, Finset.mul_sum, map_sum] at h5
      simp only [mul_smul_comm, map_smul, h, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true] at h5
      rw [← hc] at h5
      field_simp
      linear_combination h5
    rw [← h3]
    exact Finset.sum_congr rfl fun a _ => by rw [h4]
  have h2 := contr_der_one hE hb z
  simp only [h1, LinearMap.sum_apply, LinearMap.smul_apply] at h2
  rw [Finset.sum_comm] at h2
  have h3 : ∀ a, ∑ i, (c / t * E.B ((X a : Module.End ℝ V) z) (b i)) •
      (Y a : Module.End ℝ V) (b i) = (c / t) • (Y a : Module.End ℝ V)
        ((X a : Module.End ℝ V) z) := fun a => by
    have h4 := congrArg (Y a : Module.End ℝ V) (hb.sum_form ((X a : Module.End ℝ V) z))
    rw [← h4, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_smul]
  rw [Finset.sum_congr rfl fun a _ => h3 a, ← Finset.smul_sum] at h2
  have h4 : ∑ a, (Y a : Module.End ℝ V) ((X a : Module.End ℝ V) z) =
      (t / c) • ((((finrank ℝ V : ℝ) - 2) / 4) • z) := by
    rw [← h2, smul_smul, show t / c * (c / t) = 1 by field_simp, one_smul]
  rw [h4, smul_smul]
  congr 1
  rw [hc]
  field_simp
  ring

/-- `C₂(26) = 12`: for `n = 26` the Casimir operator of `𝔣₄ = Der(J)` for the invariant form
`1/18` of the Killing form (`h^∨ = 9`) is 12 on `V`. -/
theorem IsCarrier.casimir_26 (hn : finrank ℝ V = 26) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X Y : Basis κ ℝ E.kerDefect)
    (h : ∀ a b, 1 / 18 * killingForm ℝ E.kerDefect (X a) (Y b) = if a = b then 1 else 0) (z : V) :
    ∑ a, (Y a : Module.End ℝ V) ((X a : Module.End ℝ V) z) = (12 : ℝ) • z := by
  rw [hE.casimir_trace X Y (t := 6) (by norm_num) (fun a b => ?_) z, hn]
  · norm_num
  · have h1 := h a b
    rw [hE.killing_kerDefect, hn] at h1
    norm_num at h1
    split_ifs at h1 ⊢ <;> linarith

omit hE [AddCommGroup V] [Module ℝ V] in
/-- The lowest conformal weight `Δ₂₆(k) = C₂(26)/(2(k+h^∨)) = 6/(k+9)` of the affine **26** of `𝔣₄`
at level `k`. -/
noncomputable def topWeight (k : ℝ) : ℝ := 12 / (2 * (k + 9))

omit hE [AddCommGroup V] [Module ℝ V] in
/-- `Δ₂₆(k) = 6/(k+9)`; `Δ₂₆(6r-9) = 1/r`; the values at the levels -3, 3, 9 are 1, 1/2, 1/3. The
value at level 9 is neither an integer nor half an integer, and `e^{2πi Δ}` is neither 1 nor -1
there. This is the arithmetic part of Theorem 9.6; the statement about vertex operator algebras is
not formalized. -/
theorem top_weight : (∀ k, topWeight k = 6 / (k + 9)) ∧ (∀ r, topWeight (6 * r - 9) = 1 / r) ∧
    topWeight (-3) = 1 ∧ topWeight 3 = 1 / 2 ∧ topWeight 9 = 1 / 3 ∧
    (∀ m : ℤ, topWeight 9 ≠ m / 2) ∧
    Complex.exp (2 * Real.pi * Complex.I * (topWeight 9 : ℝ)) ≠ 1 ∧
    Complex.exp (2 * Real.pi * Complex.I * (topWeight 9 : ℝ)) ≠ -1 := by
  have h9 : topWeight 9 = 1 / 3 := by rw [topWeight]; norm_num
  have hz : ∀ m : ℤ, topWeight 9 ≠ m / 2 := fun m h => by
    rw [h9] at h
    have h1 : (2 : ℝ) = 3 * m := by linarith
    have h2 : (2 : ℤ) = 3 * m := by exact_mod_cast h1
    omega
  have hs : Complex.exp (2 * Real.pi * Complex.I * (topWeight 9 : ℝ)) ^ 2 ≠ 1 := fun h => by
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have h1 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : ((topWeight 9 : ℝ) : ℂ) = m / 2 := by
      have := mul_left_cancel₀ h1 (show (2 * Real.pi * Complex.I : ℂ) * (2 * (topWeight 9 : ℝ)) =
        2 * Real.pi * Complex.I * m by linear_combination hm)
      linear_combination this / 2
    exact hz m (by exact_mod_cast h2)
  refine ⟨fun k => ?_, fun r => ?_, by rw [topWeight]; norm_num, by rw [topWeight]; norm_num, h9,
    hz, fun h => hs (by rw [h, one_pow]), fun h => hs (by rw [h]; norm_num)⟩
  · rw [topWeight, show (12 : ℝ) = 2 * 6 by norm_num, mul_div_mul_left _ _ two_ne_zero]
  · rw [topWeight, show 2 * (6 * r - 9 + 9) = 12 * r by ring]
    by_cases h : r = 0
    · simp [h]
    · field_simp

end Albert27
