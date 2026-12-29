/-
"Albert 27", Theorem 9.3 for `𝔣₄`: no invariant weight-three vacuum primary.

`VacuumThree.lean` proves the theorem for every vacuum module of the affine algebra of a real Lie
algebra `g` with a positive definite invariant form, under conditions on the invariants of `g` of
degree 1, 2 and 3. `DerSimple.lean` proves these conditions for the compact form `Der(J)` of `𝔣₄`.
This file combines the two. By `SimpleVacuum.lean` the theorem holds for `V^k(𝔣₄)` and for its
simple quotient at every level, in particular for `L_9(𝔣₄)`. The descendant `∂T` is not 0 by the
value 18 of the Casimir operator on the adjoint module; for `V^k` with `k = 0, -9` this follows from
the case `k = 1` by `loop_shift`.
-/
import Albert27.DerSimple
import Albert27.SimpleVacuum
import Albert27.TopWeight

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open LinearMap (trace)
open Module (Basis finrank)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-! ### The theorem for `𝔣₄` -/

section F4

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V} (hE : IsCarrier E)

variable (E) in
/-- The invariant form `1/18` of the Killing form on `Der(J)`. For `n = 26` the dual Coxeter number
of `𝔣₄` is 9, so this is the form for which the long roots have squared length 2. It is negative
definite on the compact form. -/
def normForm : LinearMap.BilinForm ℝ E.kerDefect := (1 / 18 : ℝ) • killingForm ℝ E.kerDefect

lemma normForm_symm (A B : E.kerDefect) : normForm E A B = normForm E B A := by
  change (1 / 18 : ℝ) * killingForm ℝ E.kerDefect A B = 1 / 18 * killingForm ℝ E.kerDefect B A
  rw [LieModule.traceForm_comm]

lemma normForm_inv (A B C : E.kerDefect) : normForm E ⁅A, B⁆ C = normForm E A ⁅B, C⁆ := by
  change (1 / 18 : ℝ) * killingForm ℝ E.kerDefect ⁅A, B⁆ C =
    1 / 18 * killingForm ℝ E.kerDefect A ⁅B, C⁆
  rw [LieModule.traceForm_apply_lie_apply]

include hE

lemma normForm_eq (hn : finrank ℝ V = 26) (A B : E.kerDefect) :
    normForm E A B = -(1 / 6 * derForm E A B) := by
  change (1 / 18 : ℝ) * killingForm ℝ E.kerDefect A B = _
  rw [hE.killing_kerDefect, hn, derForm_apply]
  norm_num
  ring

/-- There is a basis of `Der(J)` that is orthonormal for minus the form `normForm`. -/
lemma exists_onb_der (hn : finrank ℝ V = 26) :
    ∃ b : Basis (Fin (finrank ℝ E.kerDefect)) ℝ E.kerDefect,
      ∀ i j, -normForm E (b i) (b j) = if i = j then 1 else 0 := by
  have := hE.finite
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := normForm E)
    ⟨fun x y => normForm_symm x y⟩
  have h : ∀ i, 0 < -normForm E (v i) (v i) := fun i => by
    have := derForm_pos hE (v.ne_zero i)
    rw [normForm_eq hE hn]; linarith
  refine ⟨v.isUnitSMul (w := fun i => (√(-normForm E (v i) (v i)))⁻¹) fun i =>
    (inv_ne_zero (Real.sqrt_ne_zero'.2 (h i))).isUnit, fun i j => ?_⟩
  simp only [Basis.isUnitSMul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ← mul_neg, ← mul_neg, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (h i).le,
      inv_mul_cancel₀ (h i).ne']
  · rw [ite_eq_right hij, show normForm E (v i) (v j) = 0 from hv hij, mul_zero, mul_zero, neg_zero]

/-- **Theorem 9.3** for `𝔣₄`: no invariant weight-three vacuum primary. Let `n = 26`, so that
`Der(J)` is the compact form of `𝔣₄`, and let `S` be a vacuum module of the affine algebra of `𝔣₄`
at any level `k`, for example `V^k(𝔣₄)` or its simple quotient. Let `v` be a vector of conformal
weight three (`L_0 v = 3v`) that is invariant under `𝔣₄` (`J_0(A)v = 0`). Then `v` is a multiple of
`L_{-1}T`, where `T = Σ_a J_{-1}(e_a)J_{-1}(e_a)|0⟩` for an orthonormal basis is a multiple of the
Sugawara vector; and if `L_1 v = 0`, in particular if `v` is a Virasoro primary, then `v = 0`. -/
theorem IsCarrier.no_weight_three_primary (hn : finrank ℝ V = 26) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {b : Basis ι ℝ E.kerDefect}
    (hb : ∀ i j, -normForm E (b i) (b j) = if i = j then 1 else 0) {K M : Type*} [Field K]
    [Algebra ℝ K] [AddCommGroup M] [Module K M] [Module ℝ M] [IsScalarTower ℝ K M] {k : K}
    (S : CurrentModule E.kerDefect (normForm E) K M k) {v : M} (hv : S.L 0 v = (3 : K) • v)
    (hv0 : ∀ A, S.J 0 A v = 0) :
    (∃ c : K, v = c • S.L (-1) (∑ i, S.J (-1) (b i) (S.J (-1) (b i) S.vac))) ∧
      (S.L 1 v = 0 → v = 0) := by
  refine S.weight_three (β := -normForm E) (b := b) (fun A B => ?_) (fun X A B => ?_) hb
    (hE.der_linear_zero hn) (fun F hF => ?_) (fun F hF => (hE.der_cubic_zero hn F hF).1) hv hv0
  · rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply,
      normForm_symm]
  · rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply,
      normForm_eq hE hn, normForm_eq hE hn, derForm_lie]
    ring
  · obtain ⟨r, hr⟩ := hE.der_form_unique hn F hF
    refine ⟨-(6 * r), fun A B => ?_⟩
    rw [hr, LinearMap.neg_apply, LinearMap.neg_apply, normForm_eq hE hn, derForm_apply]
    ring

/-- The Casimir operator of the adjoint module: `Σ_a [[A,e_a],e_a] = -18A`, twice the dual Coxeter
number 9 of `𝔣₄`. -/
lemma sum_lie_lie (hn : finrank ℝ V = 26) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Basis ι ℝ E.kerDefect} (hb : ∀ i j, -normForm E (b i) (b j) = if i = j then 1 else 0)
    (A : E.kerDefect) : ∑ i, ⁅⁅A, b i⁆, b i⁆ = (-18 : ℝ) • A := by
  have hexp : ∀ x i, b.repr x i = -normForm E x (b i) := fun x i => by
    conv_rhs => rw [← b.sum_repr x]
    rw [map_sum, LinearMap.sum_apply, ← Finset.sum_neg_distrib, Finset.sum_eq_single i]
    · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_neg, hb, ite_eq_left rfl, mul_one]
    · intro l _ hl
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_neg, hb, ite_eq_right hl, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have key : ∀ B, normForm E (∑ i, ⁅⁅A, b i⁆, b i⁆) B = -18 * normForm E A B := fun B => by
    have h1 : killingForm ℝ E.kerDefect A B = ∑ i, normForm E ⁅A, b i⁆ ⁅B, b i⁆ := by
      rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hexp]
      change -normForm E ⁅A, ⁅B, b i⁆⁆ (b i) = _
      rw [← lie_skew, map_neg, LinearMap.neg_apply, neg_neg, normForm_inv, normForm_symm]
    have h2 : normForm E A B = 1 / 18 * killingForm ℝ E.kerDefect A B := rfl
    rw [h2, h1, map_sum, LinearMap.sum_apply, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [normForm_inv, show ⁅b i, B⁆ = -⁅B, b i⁆ from (lie_skew _ _).symm, map_neg]
    ring
  by_contra h0
  have h1 := derForm_pos hE (sub_ne_zero.2 h0)
  have h2 := normForm_eq hE hn (∑ i, ⁅⁅A, b i⁆, b i⁆ - (-18 : ℝ) • A)
    (∑ i, ⁅⁅A, b i⁆, b i⁆ - (-18 : ℝ) • A)
  rw [map_sub (normForm E), LinearMap.sub_apply, key, map_smul, LinearMap.smul_apply, smul_eq_mul,
    sub_self] at h2
  linarith

/-- `T = Σ_a J_{-1}(e_a)J_{-1}(e_a)|0⟩` is not 0 if `k ≠ 0, -9` and the module is not 0, since
`J_1(A)T = -2(k+9)J_{-1}(A)|0⟩`. -/
lemma suga_ne_zero (hn : finrank ℝ V = 26) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {b : Basis ι ℝ E.kerDefect}
    (hb : ∀ i j, -normForm E (b i) (b j) = if i = j then 1 else 0) {K M : Type*} [Field K]
    [Algebra ℝ K] [AddCommGroup M] [Module K M] [Module ℝ M] [IsScalarTower ℝ K M] {k : K}
    (S : CurrentModule E.kerDefect (normForm E) K M k) (hk : k ≠ 0) (hk9 : k ≠ -9)
    (hvac : S.vac ≠ 0) : S.suga b ≠ 0 := by
  have hc0 : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  have hexp : ∀ x, x = ∑ i, (-normForm E x (b i)) • b i := fun x =>
    CurrentModule.onb_expand (β := -normForm E) hb x
  have h1 : ∀ A, S.J 1 A (S.suga b) = (-(2 * (k + 9))) • S.J (-1) A S.vac := fun A => by
    have e : ∀ B, S.J 1 A (S.J (-1) B (S.J (-1) B S.vac)) =
        S.J (-1) ⁅⁅A, B⁆, B⁆ S.vac + (2 * k) • S.J (-1) (normForm E A B • B) S.vac := fun B => by
      have e1 : S.J 1 A (S.J (-1) B S.vac) = k • normForm E A B • S.vac := by
        rw [S.comm, S.J_vac 1 (by norm_num), map_zero, zero_add, show (1 + -1 : ℤ) = 0 by norm_num,
          S.J_vac 0 le_rfl, zero_add, ite_eq_left rfl, Int.cast_one, one_mul]
      rw [S.comm, e1, show (1 + -1 : ℤ) = 0 by norm_num, ite_eq_left rfl, Int.cast_one, one_mul,
        S.J_one _ _ _ (by norm_num), map_smul, LinearMap.map_smul_of_tower, map_smul (S.J (-1)),
        LinearMap.smul_apply]
      module
    have e2 : ∑ i, normForm E A (b i) • b i = -A := by
      conv_rhs => rw [hexp A]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [neg_smul, neg_neg]
    rw [CurrentModule.suga, map_sum, Finset.sum_congr rfl fun i _ => e (b i),
      Finset.sum_add_distrib, ← Finset.smul_sum]
    have e3 : ∀ f : ι → E.kerDefect, ∑ i, S.J (-1) (f i) S.vac = S.J (-1) (∑ i, f i) S.vac :=
      fun f => by rw [map_sum, LinearMap.sum_apply]
    rw [e3, e3, e2, sum_lie_lie hE hn hb, map_smul, map_neg, LinearMap.smul_apply,
      LinearMap.neg_apply, ← algebraMap_smul K (-18 : ℝ), map_neg, map_ofNat]
    module
  intro h
  have hpos : 0 < finrank ℝ E.kerDefect := by rw [hE.finrank_der.2.2.2 hn]; norm_num
  have := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨A, hA⟩ := exists_ne (0 : E.kerDefect)
  have e := h1 A
  rw [h, map_zero, eq_comm, smul_eq_zero, neg_eq_zero, mul_eq_zero] at e
  have e0 : S.J (-1) A S.vac = 0 := by
    refine e.resolve_left ?_
    rintro (h | h)
    · exact two_ne_zero h
    · exact hk9 (eq_neg_of_add_eq_zero_left h)
  have e1 : S.J 1 A (S.J (-1) A S.vac) = k • normForm E A A • S.vac := by
    rw [S.comm, S.J_vac 1 (by norm_num), map_zero, zero_add, show (1 + -1 : ℤ) = 0 by norm_num,
      S.J_vac 0 le_rfl, zero_add, ite_eq_left rfl, Int.cast_one, one_mul]
  rw [e0, map_zero, eq_comm, smul_eq_zero, ← algebraMap_smul K (normForm E A A),
    smul_eq_zero] at e1
  have h2 := derForm_pos hE hA
  have h3 := normForm_eq hE hn A A
  obtain h | h | h := e1
  · exact hk h
  · have h4 := (algebraMap ℝ K).injective (h.trans (map_zero _).symm)
    linarith
  · exact hvac h

omit hE in
/-- `∂T = L_{-1}T` has conformal weight three and is invariant, and it is not 0 if `T` is not 0. -/
lemma descendant {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E.kerDefect}
    (hb : ∀ i j, -normForm E (b i) (b j) = if i = j then 1 else 0) {K M : Type*} [Field K]
    [Algebra ℝ K] [AddCommGroup M] [Module K M] [Module ℝ M] [IsScalarTower ℝ K M] {k : K}
    (S : CurrentModule E.kerDefect (normForm E) K M k) :
    S.L 0 (S.L (-1) (S.suga b)) = (3 : K) • S.L (-1) (S.suga b) ∧
      (∀ A, S.J 0 A (S.L (-1) (S.suga b)) = 0) ∧
        (S.suga b ≠ 0 → S.L (-1) (S.suga b) ≠ 0) := by
  have hc0 : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  have hL0 := S.L_comm 0 (by norm_num) (by norm_num)
  have hv0 := S.L_vac 0 (by norm_num) (by norm_num)
  have hexp : ∀ x, x = ∑ i, (-normForm E x (b i)) • b i := fun x =>
    CurrentModule.onb_expand (β := -normForm E) hb x
  refine ⟨?_, fun X => ?_, fun hT h => ?_⟩
  · have h0 : S.L 0 (S.suga b) = (2 : K) • S.suga b := by
      rw [CurrentModule.suga, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hL0, hL0, hv0, map_zero, add_zero, zero_sub, map_neg, map_smul]
      push_cast; module
    rw [S.L_zero_comm le_rfl (by norm_num), h0, map_smul]
    push_cast; module
  · have h0 : S.J 0 X (S.suga b) = 0 := by
      let t : E.kerDefect →ₗ[ℝ] E.kerDefect →ₗ[ℝ] M :=
        (S.ev (-1)).compl₂ ((S.ev (-1)).flip S.vac)
      have ht : ∀ A B, t A B = S.J (-1) A (S.J (-1) B S.vac) := fun _ _ => rfl
      have e : ∀ B, S.J 0 X (S.J (-1) B (S.J (-1) B S.vac)) = t B ⁅X, B⁆ + t ⁅X, B⁆ B := fun B => by
        rw [S.comm, S.J_one _ _ _ (by norm_num), ite_eq_right (by norm_num), add_zero, zero_add, ht,
          ht]
      rw [CurrentModule.suga, map_sum, Finset.sum_congr rfl fun i _ => e (b i),
        Finset.sum_add_distrib]
      have e1 : ∀ i, t (b i) ⁅X, b i⁆ =
          ∑ j, (-normForm E ⁅X, b i⁆ (b j)) • t (b i) (b j) := fun i => by
        conv_lhs => rw [hexp ⁅X, b i⁆]
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
      have e2 : ∀ i, t ⁅X, b i⁆ (b i) =
          ∑ j, (-normForm E ⁅X, b i⁆ (b j)) • t (b j) (b i) := fun i => by
        conv_lhs => rw [hexp ⁅X, b i⁆]
        rw [map_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul, LinearMap.smul_apply]
      rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_congr rfl fun i _ => e2 i,
        Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      have e3 : normForm E ⁅X, b j⁆ (b i) = -normForm E ⁅X, b i⁆ (b j) := by
        rw [← lie_skew, map_neg, LinearMap.neg_apply, normForm_inv, normForm_symm]
      rw [e3]
      module
    have h2 := S.L_comm (-1) le_rfl (by norm_num) 0 X (S.suga b)
    rw [h0, map_zero, Int.cast_zero, zero_smul, sub_zero] at h2
    exact h2.symm
  · have h2 := congrArg (S.L 1) h
    rw [S.L_suga, map_smul, S.L_one_s2, map_zero, smul_smul] at h2
    exact (smul_ne_zero (by norm_num) hT) h2

/-- **Theorem 9.3** for `𝔣₄`, the isomorphism `(V₃)^𝔤 ≅ (Sym³ 𝔤)^𝔤 ⊕ ℂ∂T` with `(Sym³ 𝔤)^𝔤 = 0`: in
`V^k(𝔣₄)`, at every level `k`, the invariant vectors of conformal weight three are exactly the
multiples of `∂T = L_{-1}T`, and `∂T` is not 0. -/
theorem IsCarrier.invariants_weight_three_univ (hn : finrank ℝ V = 26) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {b : Basis ι ℝ E.kerDefect}
    (hb : ∀ i j, -normForm E (b i) (b j) = if i = j then 1 else 0) {K : Type*} [Field K]
    [Algebra ℝ K] (k : K) :
    let S := currentUniv K k (normForm_symm (E := E)) normForm_inv
    S.L (-1) (S.suga b) ≠ 0 ∧ ∀ v, (S.L 0 v = (3 : K) • v ∧ ∀ A, S.J 0 A v = 0) ↔
      ∃ c : K, v = c • S.L (-1) (S.suga b) := by
  intro S
  have hc0 : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  have hT : S.suga b ≠ 0 := by
    refine suga_ne_zero_of K k normForm_symm normForm_inv 1 b ?_
    refine suga_ne_zero hE hn hb _ one_ne_zero (fun h => ?_) (currentUniv_vac K 1 _ _).1
    have h1 : (10 : K) = 0 := by linear_combination h
    norm_num at h1
  obtain ⟨d1, d2, d3⟩ := descendant hb S
  refine ⟨d3 hT, fun v => ⟨fun hv => (hE.no_weight_three_primary hn hb S hv.1 hv.2).1, ?_⟩⟩
  rintro ⟨c, rfl⟩
  exact ⟨by rw [map_smul, d1, smul_comm], fun A => by rw [map_smul, d2, smul_zero]⟩

/-- The same for the simple quotient `L_k(𝔣₄)` with `k ≠ 0, -9`, in particular for `L_9(𝔣₄)`. -/
theorem IsCarrier.invariants_weight_three_simple (hn : finrank ℝ V = 26) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {b : Basis ι ℝ E.kerDefect}
    (hb : ∀ i j, -normForm E (b i) (b j) = if i = j then 1 else 0) {K : Type*} [Field K]
    [Algebra ℝ K] {k : K} (hk : k ≠ 0) (hk9 : k ≠ -9) :
    let S := (currentUniv K k (normForm_symm (E := E)) normForm_inv).simple
    S.L (-1) (S.suga b) ≠ 0 ∧ ∀ v, (S.L 0 v = (3 : K) • v ∧ ∀ A, S.J 0 A v = 0) ↔
      ∃ c : K, v = c • S.L (-1) (S.suga b) := by
  intro S
  obtain ⟨d1, d2, d3⟩ := descendant hb S
  refine ⟨d3 (suga_ne_zero hE hn hb S hk hk9 (currentUniv_vac K k _ _).2),
    fun v => ⟨fun hv => (hE.no_weight_three_primary hn hb S hv.1 hv.2).1, ?_⟩⟩
  rintro ⟨c, rfl⟩
  exact ⟨by rw [map_smul, d1, smul_comm], fun A => by rw [map_smul, d2, smul_zero]⟩

/-- **Theorem 9.3** for the universal vacuum module `V^k(𝔣₄)` and for its simple quotient
`L_k(𝔣₄)`, at every level `k`, in particular for `L_9(𝔣₄)`: an invariant vector of conformal weight
three that is killed by `L_1` is 0. Both modules are nonzero (`currentUniv_vac`). -/
theorem IsCarrier.no_weight_three_primary_univ (hn : finrank ℝ V = 26) {K : Type*} [Field K]
    [Algebra ℝ K] (k : K) :
    let S := currentUniv K k (normForm_symm (E := E)) normForm_inv
    (∀ v, S.L 0 v = (3 : K) • v → (∀ A, S.J 0 A v = 0) → S.L 1 v = 0 → v = 0) ∧
      ∀ v, S.simple.L 0 v = (3 : K) • v → (∀ A, S.simple.J 0 A v = 0) → S.simple.L 1 v = 0 →
        v = 0 := by
  intro S
  obtain ⟨b, hb⟩ := exists_onb_der hE hn
  exact ⟨fun v h0 h1 h2 => (hE.no_weight_three_primary hn hb S h0 h1).2 h2,
    fun v h0 h1 h2 => (hE.no_weight_three_primary hn hb S.simple h0 h1).2 h2⟩

end F4

end

end Albert27
