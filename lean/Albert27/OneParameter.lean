/-
"Albert 27", Proposition 2.2: the Lie algebras of the groups of Section 2.

`exp(T)` is defined for an endomorphism `T` of a real vector space of finite dimension by the
exponential of its matrix; `expEnd_hasSum` says that it is the sum of the series `Σ Tⁿ/n!`, so it
does not depend on the basis. For a subgroup `H` of `GL(M)` the Lie algebra `lieOf H` is the set of
the `T` with `exp(sT)` in `H` for all real `s`. The file proves that the Lie algebras which
Proposition 2.2 (`groups`) gives by equations are the Lie algebras of the groups in this sense:
`Der(J)` for `Aut(J)`, `str₀(J)` for the group of norm isometries and for its identity component
`Str₀(J)`, and the infinitesimal similarities for the group of norm similarities and `Str(J)°`.
-/
import Albert27.Similarity
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)
open NormedSpace (exp)
open scoped Matrix.Norms.Operator

noncomputable section

attribute [local instance] glTop
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The exponential of an endomorphism -/

section Exp

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]

/-- The matrix of an endomorphism in a fixed basis. -/
private def mat (M : Type*) [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M] :
    Module.End ℝ M ≃ₐ[ℝ] Matrix (Fin (finrank ℝ M)) (Fin (finrank ℝ M)) ℝ :=
  LinearMap.toMatrixAlgEquiv (Module.finBasis ℝ M)

/-- The exponential of an endomorphism. -/
def expEnd (T : Module.End ℝ M) : Module.End ℝ M := (mat M).symm (exp (mat M T))

/-- A coordinate of `exp(T)z` as a continuous linear function of the matrix of `exp(T)`. -/
private def ev (φ : M →ₗ[ℝ] ℝ) (z : M) :
    Matrix (Fin (finrank ℝ M)) (Fin (finrank ℝ M)) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (φ ∘ₗ LinearMap.applyₗ z ∘ₗ (mat M).symm.toLinearEquiv.toLinearMap)

private lemma ev_apply (φ : M →ₗ[ℝ] ℝ) (z : M) (T : Module.End ℝ M) :
    ev φ z (mat M T) = φ (T z) := by
  change φ ((mat M).symm (mat M T) z) = _
  rw [AlgEquiv.symm_apply_apply]

private lemma ev_exp (φ : M →ₗ[ℝ] ℝ) (z : M) (T : Module.End ℝ M) :
    ev φ z (exp (mat M T)) = φ (expEnd T z) := rfl

/-- `exp(T) = Σ Tⁿ/n!`. -/
theorem expEnd_hasSum (T : Module.End ℝ M) (φ : M →ₗ[ℝ] ℝ) (z : M) :
    HasSum (fun n : ℕ => φ (((n.factorial : ℝ)⁻¹ • T ^ n) z)) (φ (expEnd T z)) := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (mat M T)).mapL (ev φ z)
  have e : (fun n : ℕ => φ (((n.factorial : ℝ)⁻¹ • T ^ n) z)) =
      fun n : ℕ => ev φ z ((n.factorial : ℝ)⁻¹ • mat M T ^ n) := funext fun n => by
    rw [← map_pow, ← map_smul, ev_apply]
  rw [e]
  exact h

lemma expEnd_zero : expEnd (0 : Module.End ℝ M) = 1 := by
  rw [expEnd, map_zero, NormedSpace.exp_zero, map_one]

lemma expEnd_add (T : Module.End ℝ M) (s t : ℝ) :
    expEnd ((s + t) • T) = expEnd (s • T) * expEnd (t • T) := by
  rw [expEnd, add_smul, map_add, Matrix.exp_add_of_commute _ _ (by
    rw [map_smul, map_smul]; exact ((Commute.refl _).smul_left _).smul_right _), map_mul]
  rfl

/-- `s ↦ exp(sT)z` has the velocity `T exp(tT)z` at `s = t`. -/
lemma expEnd_wderiv (T : Module.End ℝ M) (z : M) (t : ℝ) :
    WDeriv (fun s : ℝ => expEnd (s • T) z) (T (expEnd (t • T) z)) t := fun φ => by
  have h := (ev φ z).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (mat M T) t)
  have e : ev φ z (mat M T * exp (t • mat M T)) = φ (T (expEnd (t • T) z)) := by
    have h1 : exp (t • mat M T) = mat M (expEnd (t • T)) := by
      rw [expEnd, map_smul]; exact ((mat M).apply_symm_apply _).symm
    rw [h1, ← map_mul, ev_apply]; rfl
  have h2 : (fun s : ℝ => φ (expEnd (s • T) z)) = fun s => ev φ z (exp (s • mat M T)) :=
    funext fun s => by rw [← map_smul, ev_exp]
  rw [h2, ← e]
  exact h

lemma expEnd_neg (T : Module.End ℝ M) : expEnd (-T) * expEnd T = 1 ∧
    expEnd T * expEnd (-T) = 1 := by
  have h1 := expEnd_add T (-1) 1
  have h2 := expEnd_add T 1 (-1)
  rw [neg_smul, one_smul, neg_add_cancel, zero_smul, expEnd_zero] at h1
  rw [neg_smul, one_smul, add_neg_cancel, zero_smul, expEnd_zero] at h2
  exact ⟨h1.symm, h2.symm⟩

/-- `exp(T)` as an element of `GL(M)`. -/
def expGL (T : Module.End ℝ M) : M ≃ₗ[ℝ] M :=
  LinearEquiv.ofLinearMap (expEnd T) (expEnd (-T)) (expEnd_neg T).2 (expEnd_neg T).1

lemma expGL_apply (T : Module.End ℝ M) (z : M) : expGL T z = expEnd T z := rfl

/-- The Lie algebra of a subgroup of `GL(M)`: the `T` with `exp(sT)` in the subgroup for all `s`. -/
def lieOf (H : Subgroup (M ≃ₗ[ℝ] M)) : Set (Module.End ℝ M) := {T | ∀ s : ℝ, expGL (s • T) ∈ H}

/-- A subgroup and its identity component have the same Lie algebra. -/
theorem lieOf_idComp (H : Subgroup (M ≃ₗ[ℝ] M)) : lieOf (idComp H) = lieOf H := by
  refine Set.Subset.antisymm (fun T h s => idComp_le H (h s)) fun T h => ?_
  refine curve_mem_idComp (γ := fun s => expGL (s • T)) (continuous_gl.2 fun φ z => ?_) ?_ h
  · exact continuous_iff_continuousAt.2 fun t => (expEnd_wderiv T z t φ).continuousAt
  · refine LinearEquiv.ext fun z => ?_
    rw [expGL_apply, zero_smul, expEnd_zero]; rfl

omit [FiniteDimensional ℝ M] in
private lemma const_of_deriv {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0

end Exp

/-! ### The Lie algebras of the groups -/

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}

/-- The derivative of `N` along a curve in `J`. -/
lemma hasDerivAt_norm [FiniteDimensional ℝ V] {γ : ℝ → E.J} {v : E.J} {t : ℝ}
    (h : WDeriv γ v t) :
    HasDerivAt (fun s => E.norm (γ s)) (E.traceForm (E.sharp (γ t)) v) t := by
  have d1 : HasDerivAt (fun s => J.reL E (γ s)) (J.reL E v) t := h _
  have d2 : WDeriv (fun s => J.imL E (γ s)) (J.imL E v) t := h.map _
  have d3 := d2.form d2 E.B
  have d4 := (d2.bilin d2 E.mul).form d2 E.B
  have d5 := ((d1.pow 3).sub ((d1.div_const 2).mul d3)).add (d4.const_mul 3⁻¹)
  refine (d5.congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => norm_formula _)
  have e0 : ∀ z : E.J, J.imL E z = z.im := fun _ => rfl
  simp only [traceForm_apply, sharp, J.reL_apply, e0, map_sub, map_smul, map_add,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
  have e1 := E.symm v.im (γ t).im
  have e2 : E.B (E.mul v.im (γ t).im) (γ t).im = E.B (E.mul (γ t).im (γ t).im) v.im := by
    rw [E.assoc_form, E.symm]
  have e3 : E.B (E.mul (γ t).im v.im) (γ t).im = E.B (E.mul (γ t).im (γ t).im) v.im := by
    rw [E.comm, e2]
  rw [e1, e2, e3]
  ring

/-- **Proposition 2.2**, the Lie algebras: `Der(J)` acting on `V` is the Lie algebra of `Aut(J)`
acting on `V`; `str₀(J) = {X : (dN)_z(Xz) = 0}` is the Lie algebra of the group of norm isometries
and of `Str₀(J)`; `{X : (dN)_z(Xz) = cN(z)}` is the Lie algebra of the group of norm similarities
and of `Str(J)°`. The dimensions are in `groups`. -/
theorem lie_groups [FiniteDimensional ℝ V] (hB : E.B.Nondegenerate) :
    lieOf (Aut E) = E.kerDefect ∧
    lieOf (normGroup E) = strz E ∧ lieOf (str0 E) = strz E ∧
    lieOf (simGroup E) = simLie E ∧ lieOf (strComp E) = simLie E := by
  have h1 : lieOf (Aut E) = E.kerDefect := by
    ext T
    constructor
    · intro h
      refine ⟨mem_so.2 fun x y => ?_, ?_⟩
      · have d := (expEnd_wderiv T x 0).form (expEnd_wderiv T y 0) E.B
        have e : (fun s : ℝ => E.B (expEnd (s • T) x) (expEnd (s • T) y)) = fun _ => E.B x y :=
          funext fun s => Aut.form (h s) x y
        rw [e] at d
        have := d.unique (hasDerivAt_const _ _)
        simp only [zero_smul, expEnd_zero, Module.End.one_apply] at this
        linarith
      · ext x y z
        have d := ((expEnd_wderiv T x 0).bilin (expEnd_wderiv T y 0) E.mul).form
          (expEnd_wderiv T z 0) E.B
        have e : (fun s : ℝ => E.B (E.mul (expEnd (s • T) x) (expEnd (s • T) y))
            (expEnd (s • T) z)) = fun _ => E.B (E.mul x y) z :=
          funext fun s => Aut.tensor (h s) x y z
        rw [e] at d
        have := d.unique (hasDerivAt_const _ _)
        simp only [zero_smul, expEnd_zero, Module.End.one_apply, map_add,
          LinearMap.add_apply] at this
        rw [Dc_apply]
        exact this
    · intro h s
      obtain ⟨h1, h2⟩ : T ∈ E.so ∧ E.Dc T = 0 := h
      have a1 : ∀ x y, E.B (expEnd (s • T) x) (expEnd (s • T) y) = E.B x y := fun x y => by
        have := const_of_deriv (f := fun s : ℝ => E.B (expEnd (s • T) x) (expEnd (s • T) y))
          (fun t => ((expEnd_wderiv T x t).form (expEnd_wderiv T y t) E.B).congr_deriv (by
            rw [mem_so.1 h1]; ring)) s
        simpa only [zero_smul, expEnd_zero, Module.End.one_apply] using this
      have a2 : ∀ x y z, E.c (expEnd (s • T) x) (expEnd (s • T) y) (expEnd (s • T) z) =
          E.c x y z := fun x y z => by
        have := const_of_deriv (f := fun s : ℝ => E.B (E.mul (expEnd (s • T) x)
          (expEnd (s • T) y)) (expEnd (s • T) z)) (fun t =>
            (((expEnd_wderiv T x t).bilin (expEnd_wderiv T y t) E.mul).form
              (expEnd_wderiv T z t) E.B).congr_deriv (by
                have h3 := LinearMap.congr_fun (LinearMap.congr_fun₂ h2 (expEnd (t • T) x)
                  (expEnd (t • T) y)) (expEnd (t • T) z)
                rw [Dc_apply] at h3
                rw [map_add, LinearMap.add_apply]
                exact h3)) s
        simp only [zero_smul, expEnd_zero, Module.End.one_apply] at this
        exact this
      refine mem_Aut.2 ⟨a1, fun x y => ?_⟩
      refine E.eq_of_form hB fun z => ?_
      obtain ⟨z, rfl⟩ := (expGL (s • T)).surjective z
      exact ((a1 _ _).trans (a2 x y z).symm)
  have key : ∀ (T : Module.End ℝ E.J) (c : ℝ),
      (∀ z, E.traceForm (E.sharp z) (T z) = c * E.norm z) → ∀ (s : ℝ) z,
        E.norm (expEnd (s • T) z) = Real.exp (c * s) * E.norm z := fun T c hc s z => by
    have := const_of_deriv (f := fun s : ℝ => Real.exp (-(c * s)) * E.norm (expEnd (s • T) z))
      (fun t => ((((hasDerivAt_id t).const_mul c).neg.exp).mul
        (hasDerivAt_norm (expEnd_wderiv T z t))).congr_deriv (by
          rw [hc]; simp only [id_eq]; ring)) s
    simp only [zero_smul, expEnd_zero, Module.End.one_apply, mul_zero, neg_zero, Real.exp_zero,
      one_mul] at this
    rw [← this, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have h2 : lieOf (normGroup E) = strz E := by
    ext T
    constructor
    · intro h
      refine mem_strz.2 fun z => ?_
      have d := hasDerivAt_norm (expEnd_wderiv T z 0)
      have e : (fun s : ℝ => E.norm (expEnd (s • T) z)) = fun _ => E.norm z :=
        funext fun s => h s z
      rw [e] at d
      simpa only [zero_smul, expEnd_zero, Module.End.one_apply] using
        d.unique (hasDerivAt_const _ _)
    · intro h s z
      have := key T 0 (fun z => by rw [zero_mul]; exact mem_strz.1 h z) s z
      rwa [zero_mul, Real.exp_zero, one_mul] at this
  have h3 : lieOf (simGroup E) = simLie E := by
    ext T
    constructor
    · intro h
      have hm : ∀ s z, E.norm (expEnd (s • T) z) = E.norm (expEnd (s • T) 1) * E.norm z :=
        fun s z => multiplier_eq (h s) z
      refine ⟨E.traceForm (E.sharp 1) (T 1), fun z => ?_⟩
      have d := hasDerivAt_norm (expEnd_wderiv T z 0)
      have d' := (hasDerivAt_norm (expEnd_wderiv T 1 0)).mul_const (E.norm z)
      rw [← funext fun s => hm s z] at d'
      simpa only [zero_smul, expEnd_zero, Module.End.one_apply] using d.unique d'
    · rintro ⟨c, hc⟩ s
      exact ⟨Real.exp (c * s), fun z => key T c hc s z⟩
  exact ⟨h1, h2, (lieOf_idComp _).trans h2, h3, (lieOf_idComp _).trans h3⟩

end

end Albert27
