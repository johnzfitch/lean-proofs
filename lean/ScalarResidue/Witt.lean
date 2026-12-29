/-
"The Scalar Residue Completion Theorem", Section 4: the Witt algebra `Witt = ⨁_{n ∈ ℤ} ℂ L_n` with
`[L_m, L_n] = (m - n) L_{m+n}`, and the 2-cocycle `ω(L_m, L_n) = (m³ - m)/12 δ_{m+n,0}`.

Mathlib does not have the Witt algebra. It is defined here on the vector space with the basis `L_n`
by its bracket on the basis. Jacobi's identity and the cocycle identity are identities of
multilinear maps, so they are checked on the basis. Cochains and cocycles are those of Mathlib
(`LieModule.Cohomology`), with values in the trivial module `ℂ`.
-/
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.Cochain
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

namespace ScalarResidue

open Module LieModule.Cohomology

/-! ### The Witt algebra -/

/-- **Proposition 4.1**: the vector space `Witt = ⨁_{n ∈ ℤ} ℂ L_n`. -/
def Witt : Type := ℤ →₀ ℂ

noncomputable instance : AddCommGroup Witt := inferInstanceAs (AddCommGroup (ℤ →₀ ℂ))
noncomputable instance : Module ℂ Witt := inferInstanceAs (Module ℂ (ℤ →₀ ℂ))

/-- The basis `L_n`, `n ∈ ℤ`, of `Witt`. -/
noncomputable def wittBasis : Basis ℤ ℂ Witt := (Finsupp.basisSingleOne : Basis ℤ ℂ (ℤ →₀ ℂ))

/-- The generator `L_n`. -/
noncomputable def L (n : ℤ) : Witt := wittBasis n

lemma constr_L {M : Type*} [AddCommGroup M] [Module ℂ M] (f : ℤ → M) (n : ℤ) :
    wittBasis.constr ℂ f (L n) = f n := wittBasis.constr_basis ℂ f n

/-- A property of the elements of `Witt` that is linear holds if it holds for all `L_n`. -/
@[elab_as_elim]
lemma witt_induction {p : Witt → Prop} (x : Witt) (hL : ∀ n, p (L n)) (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y)) (hsmul : ∀ (r : ℂ) x, p x → p (r • x)) : p x := by
  have h : x ∈ Submodule.span ℂ (Set.range wittBasis) := by
    rw [wittBasis.span_eq]; exact Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ => p x) ?_ h0 (fun x y _ _ => hadd x y)
    (fun r x _ => hsmul r x) h
  rintro _ ⟨n, rfl⟩
  exact hL n

/-- Linear maps on `Witt` that agree on all `L_n` are equal. -/
lemma witt_ext {M : Type*} [AddCommGroup M] [Module ℂ M] {f g : Witt →ₗ[ℂ] M}
    (h : ∀ n, f (L n) = g (L n)) : f = g := wittBasis.ext h

/-- Bilinear maps on `Witt` that agree on all pairs `L_m`, `L_n` are equal. -/
lemma witt_ext₂ {M : Type*} [AddCommGroup M] [Module ℂ M] {f g : Witt →ₗ[ℂ] Witt →ₗ[ℂ] M}
    (h : ∀ m n, f (L m) (L n) = g (L m) (L n)) : f = g :=
  witt_ext fun m => witt_ext fun n => h m n

/-- The bilinear map with the values `(m - n) L_{m+n}` at `(L_m, L_n)`. -/
noncomputable def wbr : Witt →ₗ[ℂ] Witt →ₗ[ℂ] Witt :=
  wittBasis.constr ℂ fun m => wittBasis.constr ℂ fun n => ((m : ℂ) - n) • L (m + n)

lemma wbr_L (m n : ℤ) : wbr (L m) (L n) = ((m : ℂ) - n) • L (m + n) := by
  rw [wbr, constr_L, constr_L]

lemma wbr_skew (x y : Witt) : wbr x y = -wbr y x := by
  have h : wbr = -wbr.flip := witt_ext₂ fun m n => by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.flip_apply, wbr_L, wbr_L, add_comm n m]
    module
  exact congrArg (fun f : Witt →ₗ[ℂ] Witt →ₗ[ℂ] Witt => f x y) h

lemma wbr_jacobi (x y z : Witt) : wbr x (wbr y z) = wbr (wbr x y) z + wbr y (wbr x z) := by
  refine witt_induction x (fun k => ?_) (by simp) (fun a b ha hb => ?_) (fun r a ha => ?_)
  · refine witt_induction y (fun m => ?_) (by simp) (fun a b ha hb => ?_) (fun r a ha => ?_)
    · refine witt_induction z (fun n => ?_) (by simp) (fun a b ha hb => ?_) (fun r a ha => ?_)
      · simp only [wbr_L, map_smul, LinearMap.smul_apply, smul_smul]
        rw [show k + (m + n) = k + m + n by ring, show m + (k + n) = k + m + n by ring, ← add_smul]
        congr 1
        push_cast; ring
      · simp only [map_add, ha, hb]; abel
      · simp only [map_smul, ha, smul_add]
    · simp only [map_add, LinearMap.add_apply, ha, hb]; abel
    · simp only [map_smul, LinearMap.smul_apply, ha, smul_add]
  · simp only [map_add, LinearMap.add_apply, ha, hb]; abel
  · simp only [map_smul, LinearMap.smul_apply, ha, smul_add]

/-- The Witt algebra is a Lie algebra with the bracket `[L_m, L_n] = (m - n) L_{m+n}`. -/
noncomputable instance : LieRing Witt where
  bracket x y := wbr x y
  add_lie x y z := by change wbr _ _ = wbr _ _ + wbr _ _; rw [map_add, LinearMap.add_apply]
  lie_add x y z := by change wbr _ _ = wbr _ _ + wbr _ _; rw [map_add]
  lie_self x := by
    change wbr x x = 0
    have h : (2 : ℂ) • wbr x x = 0 := by
      rw [two_smul]; nth_rw 1 [wbr_skew]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h).resolve_left two_ne_zero
  leibniz_lie x y z := wbr_jacobi x y z

noncomputable instance : LieAlgebra ℂ Witt where
  lie_smul r x y := by change wbr _ _ = r • wbr _ _; rw [map_smul]

lemma wbr_eq (x y : Witt) : wbr x y = ⁅x, y⁆ := rfl

/-- **Proposition 4.1**, the strict bracket: `[L_m, L_n] = (m - n) L_{m+n}`. -/
theorem witt_bracket (m n : ℤ) : ⁅L m, L n⁆ = ((m : ℂ) - n) • L (m + n) := wbr_L m n

lemma L_ne_zero (n : ℤ) : L n ≠ 0 := wittBasis.ne_zero n

/-! ### The cocycle -/

/-- The bilinear form with the values `ω(L_m, L_n) = (m³ - m)/12 δ_{m+n,0}`. -/
noncomputable def om : Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ :=
  wittBasis.constr ℂ fun m => wittBasis.constr ℂ fun n =>
    if m + n = 0 then ((m : ℂ) ^ 3 - m) / 12 else 0

/-- `ω(L_m, L_n) = (1/12)(m³ - m) δ_{m+n,0}`. -/
theorem om_L (m n : ℤ) : om (L m) (L n) = if m + n = 0 then ((m : ℂ) ^ 3 - m) / 12 else 0 := by
  rw [om, constr_L, constr_L]

lemma om_skew (x y : Witt) : om x y = -om y x := by
  have h : om = -om.flip := witt_ext₂ fun m n => by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.flip_apply, om_L, om_L, add_comm n m]
    split_ifs with h
    · rw [show n = -m by omega]; push_cast; ring
    · rw [neg_zero]
  exact congrArg (fun f : Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ => f x y) h

lemma om_self (x : Witt) : om x x = 0 := by
  have h := om_skew x x
  linear_combination h / 2

/-- The cocycle identity of `ω`. -/
theorem om_cocycle (x y z : Witt) : om x ⁅y, z⁆ = om ⁅x, y⁆ z + om y ⁅x, z⁆ := by
  simp only [← wbr_eq]
  refine witt_induction x (fun k => ?_) (by simp) (fun a b ha hb => ?_) (fun r a ha => ?_)
  · refine witt_induction y (fun m => ?_) (by simp) (fun a b ha hb => ?_) (fun r a ha => ?_)
    · refine witt_induction z (fun n => ?_) (by simp) (fun a b ha hb => ?_) (fun r a ha => ?_)
      · simp only [wbr_L, map_smul, LinearMap.smul_apply, om_L, smul_eq_mul]
        by_cases h : k + m + n = 0
        · rw [ite_eq_left (show k + (m + n) = 0 by omega), ite_eq_left h,
            ite_eq_left (show m + (k + n) = 0 by omega), show n = -k - m by omega]
          push_cast; ring
        · rw [ite_eq_right (show ¬ k + (m + n) = 0 by omega), ite_eq_right h,
            ite_eq_right (show ¬ m + (k + n) = 0 by omega)]
          ring
      · simp only [map_add, ha, hb]; abel
      · simp only [map_smul, ha, smul_add]
    · simp only [map_add, LinearMap.add_apply, ha, hb]; abel
    · simp only [map_smul, LinearMap.smul_apply, ha, smul_add]
  · simp only [map_add, LinearMap.add_apply, ha, hb]; abel
  · simp only [map_smul, LinearMap.smul_apply, ha, smul_add]

/-- The trivial module `ℂ` of the Witt algebra. -/
abbrev Triv : Type := TrivialLieModule ℂ Witt ℂ

/-- The bilinear form `β` as a 2-cocycle of the Witt algebra with values in the trivial module. -/
noncomputable def cocycleOf (β : Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ) (h : ∀ x, β x x = 0)
    (h' : ∀ x y z, β x ⁅y, z⁆ = β ⁅x, y⁆ z + β y ⁅x, z⁆) : twoCocycle ℂ Witt Triv :=
  ⟨⟨β.compr₂ (TrivialLieModule.equiv ℂ Witt ℂ).symm.toLinearMap, h⟩,
    (mem_twoCocycle_iff_of_trivial ..).2 h'⟩

lemma cocycleOf_apply (β : Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ) (h h') (x y : Witt) :
    TrivialLieModule.equiv ℂ Witt ℂ ((cocycleOf β h h').1 x y) = β x y := rfl

/-- `ω` as an element of Mathlib's space of 2-cocycles of `Witt` with values in the trivial module
`ℂ`. -/
noncomputable def omC : twoCocycle ℂ Witt Triv := cocycleOf om om_self om_cocycle

end ScalarResidue
