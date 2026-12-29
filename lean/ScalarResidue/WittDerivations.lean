/-
"The Scalar Residue Completion Theorem", Section 4: a check of the definition of the Witt algebra.

The paper defines `Witt` by the basis `L_n` and the bracket `[L_m, L_n] = (m - n) L_{m+n}`, and
`Witt.lean` does the same. Here it is shown that this is the usual Witt algebra: the Lie algebra of
all derivations of the ring `ℂ[T, T⁻¹]` of Laurent polynomials, with `L_n = -T^{n+1} d/dT`.
-/
import ScalarResidue.Witt
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Derivation.Lie

namespace ScalarResidue

open Module LaurentPolynomial

/-- The ring `ℂ[T, T⁻¹]`. -/
abbrev Lau : Type := ℂ[T;T⁻¹]

/-- The linear isomorphism `Witt → ℂ[T, T⁻¹]`, `L_n ↦ T^n`. -/
noncomputable def toLau : Witt ≃ₗ[ℂ] Lau :=
  (AddMonoidAlgebra.coeffLinearEquiv (M := ℤ) (S := ℂ) ℂ).symm

lemma toLau_L (n : ℤ) : toLau (L n) = T n := by
  change (AddMonoidAlgebra.coeffLinearEquiv (M := ℤ) (S := ℂ) ℂ).symm
    ((Finsupp.basisSingleOne : Basis ℤ ℂ (ℤ →₀ ℂ)) n) = T n
  rw [Finsupp.coe_basisSingleOne]; rfl

/-- The powers `T^n` as a basis of `ℂ[T, T⁻¹]`. -/
noncomputable def lauBasis : Basis ℤ ℂ Lau := wittBasis.map toLau

lemma lauBasis_apply (n : ℤ) : lauBasis n = T n := toLau_L n

/-- The linear map `T d/dT` with `T^n ↦ n T^n`. -/
noncomputable def eulerL : Lau →ₗ[ℂ] Lau := lauBasis.constr ℂ fun n => (n : ℂ) • T n

lemma eulerL_T (n : ℤ) : eulerL (T n) = (n : ℂ) • T n := by
  rw [← lauBasis_apply, eulerL, Basis.constr_basis, lauBasis_apply]

/-- The derivation `T d/dT` of `ℂ[T, T⁻¹]`. -/
noncomputable def euler : Derivation ℂ Lau Lau := Derivation.mk' eulerL fun a b => by
  have h : LinearMap.compr₂ (LinearMap.mul ℂ Lau) eulerL =
      (LinearMap.mul ℂ Lau).compl₂ eulerL + ((LinearMap.mul ℂ Lau).compl₂ eulerL).flip := by
    refine lauBasis.ext fun m => lauBasis.ext fun n => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.compl₂_apply,
      LinearMap.flip_apply, LinearMap.mul_apply', lauBasis_apply, ← T_add, eulerL_T,
      mul_smul_comm]
    rw [add_comm n m, ← add_smul]
    congr 1
    push_cast; ring
  exact congrArg (fun f : Lau →ₗ[ℂ] Lau →ₗ[ℂ] Lau => f a b) h

lemma euler_T (n : ℤ) : euler (T n) = (n : ℂ) • T n := eulerL_T n

/-- The vector field `-f(T) T d/dT` of `f ∈ ℂ[T, T⁻¹]`, for `f` in the copy of `Witt`. -/
noncomputable def vf : Witt →ₗ[ℂ] Derivation ℂ Lau Lau where
  toFun x := -(toLau x • euler)
  map_add' x y := by rw [map_add, add_smul, neg_add]
  map_smul' r x := by rw [map_smul, smul_assoc, smul_neg, RingHom.id_apply]

lemma vf_apply (x : Witt) (f : Lau) : vf x f = -(toLau x * euler f) := by
  change (-(toLau x • euler)) f = _
  rw [Derivation.neg_apply, Derivation.smul_apply, smul_eq_mul]

/-- `[f, g] = f' g - f g'` with `' = T d/dT`, for the bracket of `Witt` on `ℂ[T, T⁻¹]`. -/
lemma toLau_lie (x y : Witt) :
    toLau ⁅x, y⁆ = euler (toLau x) * toLau y - toLau x * euler (toLau y) := by
  refine witt_induction x (fun m => ?_) (by simp) (fun a b ha hb => ?_) (fun r a ha => ?_)
  · refine witt_induction y (fun n => ?_) (by simp) (fun a b ha hb => ?_) (fun r a ha => ?_)
    · rw [witt_bracket, map_smul, toLau_L, toLau_L, toLau_L, euler_T, euler_T, smul_mul_assoc,
        mul_smul_comm, ← T_add, sub_smul]
    · rw [lie_add, map_add, map_add, map_add, ha, hb]; ring
    · rw [lie_smul, map_smul, map_smul, Derivation.map_smul, ha, mul_smul_comm, mul_smul_comm,
        smul_sub]
  · rw [add_lie, map_add, map_add, map_add, ha, hb]; ring
  · rw [smul_lie, map_smul, map_smul, Derivation.map_smul, ha, smul_mul_assoc, smul_mul_assoc,
      smul_sub]

/-- A derivation of `ℂ[T, T⁻¹]` is determined by its value at `T`. -/
lemma derivation_eq (D : Derivation ℂ Lau Lau) : D = (D (T 1) * T (-1)) • euler := by
  let e : ℤ →+ Lau := AddMonoidHom.mk' (fun n => D (T n) * T (-n)) fun m n => by
    have h1 : (T m : Lau) * T (-m) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
    have h2 : (T n : Lau) * T (-n) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
    rw [T_add, Derivation.leibniz, neg_add, T_add, smul_eq_mul, smul_eq_mul]
    linear_combination (D (T n) * T (-n)) * h1 + (D (T m) * T (-m)) * h2
  have he : ∀ n, D (T n) = ((n : ℂ) • (D (T 1) * T (-1))) * T n := fun n => by
    have h1 : e n = n • e 1 := by
      conv_lhs => rw [show n = n • (1 : ℤ) by rw [smul_eq_mul, mul_one], map_zsmul]
    have h2 : (T (-n) : Lau) * T n = 1 := by rw [← T_add, neg_add_cancel, T_zero]
    have h3 : D (T n) * T (-n) = (n : ℂ) • (D (T 1) * T (-1)) := by
      rw [Int.cast_smul_eq_zsmul]; exact h1
    rw [← h3, mul_assoc, h2, mul_one]
  refine Derivation.ext fun f => ?_
  have h : (D : Lau →ₗ[ℂ] Lau) =
      (((D (T 1) * T (-1)) • euler : Derivation ℂ Lau Lau) : Lau →ₗ[ℂ] Lau) :=
    lauBasis.ext fun n => by
      rw [lauBasis_apply]
      change D (T n) = ((D (T 1) * T (-1)) • euler) (T n)
      rw [he, Derivation.smul_apply, euler_T, smul_eq_mul, mul_smul_comm, smul_mul_assoc]
  exact LinearMap.congr_fun h f

/-- The Lie algebra `Witt` of the paper is the Lie algebra of all derivations of `ℂ[T, T⁻¹]`, with
`L_n = -T^{n+1} d/dT`, that is, `L_n(T^k) = -k T^{n+k}`. -/
theorem witt_derivations : ∃ φ : Witt ≃ₗ⁅ℂ⁆ Derivation ℂ Lau Lau,
    ∀ n k : ℤ, φ (L n) (T k) = -(k : ℂ) • T (n + k) := by
  have hl : ∀ x y, vf ⁅x, y⁆ = ⁅vf x, vf y⁆ := fun x y => Derivation.ext fun f => by
    rw [Derivation.commutator_apply, vf_apply, vf_apply, vf_apply, vf_apply, vf_apply, toLau_lie,
      map_neg, map_neg, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    ring
  have hi : Function.Injective vf := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 := vf_apply x (T 1)
    rw [hx, Derivation.zero_apply, euler_T, Int.cast_one, one_smul] at h1
    have h2 : toLau x * T 1 = 0 := neg_eq_zero.1 h1.symm
    have h3 : toLau x = 0 := by
      have h4 := congrArg (· * (T (-1) : Lau)) h2
      simpa only [mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one, zero_mul] using h4
    exact toLau.map_eq_zero_iff.1 h3
  have hs : Function.Surjective vf := fun D => by
    refine ⟨toLau.symm (-(D (T 1) * T (-1))), ?_⟩
    change -(toLau (toLau.symm _) • euler) = D
    rw [LinearEquiv.apply_symm_apply, neg_smul, neg_neg, ← derivation_eq]
  refine ⟨{ LinearEquiv.ofBijective vf ⟨hi, hs⟩ with map_lie' := fun {x y} => hl x y },
    fun n k => ?_⟩
  change vf (L n) (T k) = _
  rw [vf_apply, toLau_L, euler_T, mul_smul_comm, ← T_add, neg_smul]

end ScalarResidue
