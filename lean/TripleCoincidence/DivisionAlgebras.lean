/-
"The Triple Coincidence at c = 26", Remark 8.4: the other division algebras.

The traceless part of `J₃(𝕂)` for `𝕂 = ℝ, ℂ, ℍ, 𝕆` is the hermitian model `hermModel S` of the
library `EiconalAlgebra` for the symmetric composition `S(x, y) = conj (x y)` on `𝕂`. Its form is
positive definite, so it has orthonormal bases (`exists_orthon`), and `Eiconal.lean` gives the
statements of the remark, with `ν = dim 𝕂` (`other_algebras`, `four_algebras`). The diagonal
matrices are the case `𝕂 = 0`, where the extra field vanishes (`diagonal_case`). The automorphisms
of the traceless product are those of the Jordan algebra `J₃(𝕂)` (`autMat_eq_jordan`).
-/
import TripleCoincidence.Eiconal
import TripleCoincidence.BaseChange
import TripleCoincidence.Conformal
import EiconalAlgebra.AlbertModel

namespace TripleCoincidence

open MvPolynomial Matrix EiconalAlgebra EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)
open scoped Quaternion

/-- A positive definite form has an orthonormal basis. -/
theorem exists_orthon {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (E : EiconalAlgebra ℝ V) (h : ∀ x ≠ 0, 0 < E.B x x) :
    ∃ b : Basis (Fin (finrank ℝ V)) ℝ V, Orthon E b := by
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := E.B) ⟨fun x y => E.symm x y⟩
  have hp : ∀ i, 0 < E.B (v i) (v i) := fun i => h _ (v.ne_zero i)
  let w : Fin (finrank ℝ V) → ℝˣ := fun i =>
    Units.mk0 (√(E.B (v i) (v i)))⁻¹ (inv_ne_zero (Real.sqrt_pos.2 (hp i)).ne')
  refine ⟨v.unitsSMul w, fun i j => ?_⟩
  rw [Basis.unitsSMul_apply, Basis.unitsSMul_apply, Units.smul_def, Units.smul_def, map_smul,
    map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  split_ifs with hij
  · subst hij
    change (√(E.B (v i) (v i)))⁻¹ * ((√(E.B (v i) (v i)))⁻¹ * _) = 1
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hp i).le, inv_mul_cancel₀ (hp i).ne']
  · rw [show E.B (v i) (v j) = 0 from hv hij, mul_zero, mul_zero]

variable {C : Type*} [AddCommGroup C] [Module ℝ C] [FiniteDimensional ℝ C]
  {S : SymComp ℝ C} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ C] in
lemma hermModel_pos (hS : ∀ x ≠ 0, 0 < S.n x x) : ∀ x ≠ 0, 0 < (hermModel S).B x x := by
  rintro ⟨a, b, x, y, z⟩ h
  change 0 < hermForm S _ _
  rw [hermForm_apply]
  have h0 : ∀ x, 0 ≤ S.n x x := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hS x hx).le
  have h1 := h0 x
  have h2 := h0 y
  have h3 := h0 z
  simp only
  by_contra hn
  have e1 : a = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg (a + b)]
  have e2 : b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg (a + b)]
  have e3 : ∀ u, S.n u u ≤ 0 → u = 0 := fun u hu => by
    by_contra hu'; exact absurd (hS u hu') (not_lt.2 hu)
  subst e1 e2
  refine h ?_
  rw [e3 x (by nlinarith), e3 y (by nlinarith), e3 z (by nlinarith)]
  rfl

/-! ### The automorphisms of the Jordan algebra -/

section Jordan

open LinearMap (trace mulLeft)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {E : EiconalAlgebra ℝ V}

/-- The trace of the multiplication by `z = a 1 + x` in the Jordan algebra `ℝ 1 ⊕ V`. -/
lemma trace_mulLeft (z : E.J) : trace ℝ E.J (mulLeft ℝ z) =
    z.re * (finrank ℝ V + 1) + trace ℝ V (E.L z.im) := by
  let p : E.J →ₗ[ℝ] V := LinearMap.snd ℝ ℝ V ∘ₗ (J.linProd E).toLinearMap
  let q : E.J →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ V ∘ₗ (J.linProd E).toLinearMap
  let i : ℝ →ₗ[ℝ] E.J := LinearMap.toSpanSingleton ℝ E.J 1
  have h1 : mulLeft ℝ z = (mulLeft ℝ z ∘ₗ i) ∘ₗ q + (mulLeft ℝ z ∘ₗ J.ofV E) ∘ₗ p :=
    LinearMap.ext fun w => by
      change z * w = z * (w.re • 1) + z * J.ofV E w.im
      rw [← mul_add, ← J.eq_add]
  have h2 : p ∘ₗ mulLeft ℝ z ∘ₗ J.ofV E = z.re • LinearMap.id + E.L z.im :=
    LinearMap.ext fun x => by
      change (z * J.ofV E x).im = z.re • x + E.mul z.im x
      simp
  have h3 : q ∘ₗ mulLeft ℝ z ∘ₗ i = z.re • LinearMap.id := LinearMap.ext_ring (by
    change (z * ((1 : ℝ) • 1)).re = z.re * 1
    simp)
  conv_lhs => rw [h1, map_add, LinearMap.trace_comp_comm' q (mulLeft ℝ z ∘ₗ i),
    LinearMap.trace_comp_comm' p (mulLeft ℝ z ∘ₗ J.ofV E), h2, h3, map_smul, map_add, map_smul,
    LinearMap.trace_id, LinearMap.trace_id, Module.finrank_self]
  simp only [smul_eq_mul, Nat.cast_one]
  ring

/-- If the trace vector is zero, an automorphism of the Jordan algebra `ℝ 1 ⊕ V` maps `V` to
itself. -/
lemma aut_traceless (hB : E.B.Nondegenerate) (hρ : E.rho hB = 0) {ψ : E.J ≃ₗ[ℝ] E.J}
    (hψ : ∀ z w, ψ (z * w) = ψ z * ψ w) (x : V) :
    ψ (J.ofV E x) = J.ofV E (ψ (J.ofV E x)).im := by
  have h1 : mulLeft ℝ (ψ (J.ofV E x)) = ψ.conj (mulLeft ℝ (J.ofV E x)) :=
    LinearMap.ext fun w => by
      change ψ (J.ofV E x) * w = ψ (J.ofV E x * ψ.symm w)
      rw [hψ, ψ.apply_symm_apply]
  have h2 := trace_mulLeft (ψ (J.ofV E x))
  rw [h1, LinearMap.trace_conj', trace_mulLeft, (E.rho_eq_zero_iff hB).1 hρ,
    (E.rho_eq_zero_iff hB).1 hρ, J.ofV_re, zero_mul, add_zero, add_zero] at h2
  have h3 : (finrank ℝ V + 1 : ℝ) ≠ 0 := by positivity
  exact J.ext ((mul_eq_zero.1 h2.symm).resolve_right h3) rfl

/-- **Remark 8.4**: the group of automorphisms is `Aut(J₃(𝕂))`. The matrices of the automorphisms
of the traceless product are those of the automorphisms of the Jordan algebra `ℝ 1 ⊕ V`, restricted
to `V`. -/
theorem autMat_eq_jordan {b : Basis ι ℝ V} (hB : E.B.Nondegenerate) (hρ : E.rho hB = 0) :
    autMat E b = {g | ∃ ψ : E.J ≃ₗ[ℝ] E.J, (∀ z w, ψ (z * w) = ψ z * ψ w) ∧
      ∀ i j, g i j = b.repr (ψ (J.ofV E (b j))).im i} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨φ, hφ, rfl⟩
    refine ⟨(J.linProd E).trans (((LinearEquiv.refl ℝ ℝ).prodCongr φ).trans (J.linProd E).symm),
      fun z w => J.ext ?_ ?_, fun i j => LinearMap.toMatrix_apply _ _ _ _ _⟩
    · change z.re * w.re + 3⁻¹ * E.B z.im w.im = z.re * w.re + 3⁻¹ * E.B (φ z.im) (φ w.im)
      rw [aut_form hφ]
    · change φ (z.re • w.im + w.re • z.im + E.mul z.im w.im) =
        z.re • φ w.im + w.re • φ z.im + E.mul (φ z.im) (φ w.im)
      rw [map_add, map_add, map_smul, map_smul, hφ]
  · rintro g ⟨ψ, hψ, hg⟩
    have hs : ∀ z w, ψ.symm (z * w) = ψ.symm z * ψ.symm w := fun z w =>
      ψ.injective (by rw [hψ]; simp)
    have h1 : ψ 1 = 1 := by
      have h := hψ 1 (ψ.symm 1)
      rw [one_mul, ψ.apply_symm_apply, mul_one] at h
      exact h.symm
    let p : E.J →ₗ[ℝ] V := LinearMap.snd ℝ ℝ V ∘ₗ (J.linProd E).toLinearMap
    let φ : V ≃ₗ[ℝ] V := LinearEquiv.ofLinearMap (p ∘ₗ ψ.toLinearMap ∘ₗ J.ofV E)
      (p ∘ₗ ψ.symm.toLinearMap ∘ₗ J.ofV E)
      (LinearMap.ext fun x => by
        change (ψ (J.ofV E (ψ.symm (J.ofV E x)).im)).im = x
        rw [← aut_traceless hB hρ hs, ψ.apply_symm_apply, J.ofV_im])
      (LinearMap.ext fun x => by
        change (ψ.symm (J.ofV E (ψ (J.ofV E x)).im)).im = x
        rw [← aut_traceless hB hρ hψ, ψ.symm_apply_apply, J.ofV_im])
    refine ⟨φ, fun x y => ?_, Matrix.ext fun i j => ?_⟩
    · change (ψ (J.ofV E (E.mul x y))).im = E.mul (ψ (J.ofV E x)).im (ψ (J.ofV E y)).im
      have h := congrArg J.im (hψ (J.ofV E x) (J.ofV E y))
      rw [J.ofV_mul, map_add, map_smul, h1, aut_traceless hB hρ hψ x, aut_traceless hB hρ hψ y,
        J.ofV_mul] at h
      simpa using h
    · rw [hg, LinearMap.toMatrix_apply]; rfl

end Jordan

/-- **Remark 8.4** for a positive definite symmetric composition `S` on a space of dimension
`ν > 0`, in an orthonormal basis of the hermitian model: the rank is `3 ν + 2`, `T` has the central
charge `3 ν + 2`, `W_(3) W = (ν + 4/3) T`, `W_(1) W - (2/3) T_(-1) T = (ν/2) x₁ · x₃`, and `W_d`
generates the fixed algebra of the group of automorphisms, which is `Aut(J₃(𝕂))` by
`autMat_eq_jordan`. -/
theorem other_algebras [Nontrivial C] {b : Basis ι ℝ (ℝ × ℝ × C × C × C)}
    (hb : Orthon (hermModel S) b) (hn : S.n.Nondegenerate) :
    let W : Fock ι ℂ := cx (cubicState (dE (hermModel S) b))
    let ν : ℂ := (finrank ℝ C : ℂ)
    Fintype.card ι = 3 * finrank ℝ C + 2 ∧
      nprod 3 (stateT ι ℂ) (stateT ι ℂ) = ((3 * ν + 2) / 2) • 1 ∧
      nprod 3 W W = (ν + 4 / 3) • stateT ι ℂ ∧
      nprod 1 W W - (2 / 3 : ℂ) • nprod (-1) (stateT ι ℂ) (stateT ι ℂ) = (ν / 2) • dot ι ℂ 2 0 ∧
      generated {W} = fixedBy (cxMat (autMat (hermModel S) b)) := by
  intro W ν
  have hc : Fintype.card ι = 3 * finrank ℝ C + 2 := by
    rw [← Module.finrank_eq_card_basis b, finrank_hermModel]
  have hρ : (hermModel S).rho hb.nondegenerate = 0 := hermModel_rho S hn
  have hC : 0 < finrank ℝ C := Module.finrank_pos
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · rw [T_conformal.1, hc]; push_cast; rfl
  · have h := congrArg (map (algebraMap ℝ ℂ)) (nprod_three_eiconal hb hρ)
    rw [← nprod_map, map_smul_poly, map_stateT, hc] at h
    refine h.trans ?_
    congr 1
    rw [Complex.coe_algebraMap]; push_cast; simp only [ν]; ring
  · have h := congrArg (map (algebraMap ℝ ℂ)) (nprod_difference_eiconal hb hρ)
    rw [_root_.map_sub, map_smul_poly, map_smul_poly, ← nprod_map, ← nprod_map, map_stateT,
      map_dot, hc] at h
    rw [show (2 / 3 : ℂ) = algebraMap ℝ ℂ (2 / 3) by simp]
    refine h.trans ?_
    congr 1
    rw [Complex.coe_algebraMap]; push_cast; simp only [ν]; ring
  · refine complex_generated (fun g hg => ?_)
      (generated_eq_fixed_eiconal hb hρ (by omega))
    rw [autMat_eq_stab hb] at hg; exact hg.1

/-- **Remark 8.4**: the four division algebras. The norms are positive definite, of dimension
`ν = 1, 2, 4, 8`, so `other_algebras` applies and gives the central charges 5, 8, 14, 26. -/
theorem four_algebras :
    ((∀ x ≠ 0, 0 < (compOne ℝ).n x x) ∧ finrank ℝ ℝ = 1) ∧
    ((∀ x ≠ 0, 0 < (compTwo ℝ).n x x) ∧ finrank ℝ (ℝ × ℝ) = 2) ∧
    ((∀ x ≠ 0, 0 < (compFour ℝ).n x x) ∧ finrank ℝ ℍ[ℝ] = 4) ∧
    ((∀ x ≠ 0, 0 < (compEight ℝ).n x x) ∧ finrank ℝ (Oct ℝ) = 8) := by
  have hq : ∀ x : ℍ[ℝ], x ≠ 0 → 0 < quatForm ℝ x x := fun x hx => by
    have h : quatForm ℝ x x = Quaternion.normSq x := by
      rw [quatForm_apply, Quaternion.normSq_def']; ring
    rw [h]
    exact lt_of_le_of_ne Quaternion.normSq_nonneg fun h0 => hx (Quaternion.normSq_eq_zero.1 h0.symm)
  have hq0 : ∀ x : ℍ[ℝ], 0 ≤ quatForm ℝ x x := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hq x hx).le
  refine ⟨⟨fun x hx => mul_self_pos.2 hx, Module.finrank_self ℝ⟩, ⟨fun x hx => ?_, by simp⟩,
    ⟨hq, Quaternion.finrank_eq_four⟩, fun x hx => ?_, Oct.finrank_eq ℝ⟩
  · change 0 < x.1 * x.1 + x.2 * x.2
    by_cases h1 : x.1 = 0
    · have h2 : x.2 ≠ 0 := fun h2 => hx (Prod.ext h1 h2)
      have := mul_self_pos.2 h2
      rw [h1]; linarith
    · have := mul_self_pos.2 h1
      linarith [mul_self_nonneg x.2]
  · change 0 < Oct.form ℝ x x
    rw [Oct.form_apply]
    by_cases h1 : x.1 = 0
    · have h2 : x.2 ≠ 0 := fun h2 => hx (Prod.ext h1 h2)
      linarith [hq _ h2, hq0 x.1]
    · linarith [hq _ h1, hq0 x.2]

/-- The composition on the zero space. The hermitian matrices are then the diagonal ones. -/
noncomputable def compZero : SymComp ℝ PUnit where
  n := 0
  P := 0
  symm _ _ := rfl
  cyc _ _ _ := rfl
  left _ _ := rfl
  right _ _ := rfl

/-- **Remark 8.4**, the last sentence: for the traceless diagonal matrices, where `ν = 0` and the
rank is 2, `W_(1) W - (2/3) T_(-1) T = 0`. -/
theorem diagonal_case {b : Basis ι ℝ (ℝ × ℝ × PUnit × PUnit × PUnit)}
    (hb : Orthon (hermModel compZero) b) : Fintype.card ι = 2 ∧
      nprod 1 (cubicState (dE (hermModel compZero) b)) (cubicState (dE (hermModel compZero) b)) =
        (2 / 3 : ℝ) • nprod (-1) (stateT ι ℝ) (stateT ι ℝ) := by
  have h2 : finrank ℝ (ℝ × ℝ × PUnit × PUnit × PUnit) = 2 := by
    rw [finrank_hermModel, Module.finrank_zero_of_subsingleton]
  have hc : Fintype.card ι = 2 := by rw [← Module.finrank_eq_card_basis b, h2]
  refine ⟨hc, sub_eq_zero.1 ?_⟩
  rw [nprod_difference_eiconal hb (rho_eq_zero_of_two hb.nondegenerate h2), hc]
  simp

end TripleCoincidence
