/-
"Eiconal Algebras in Dimension Twenty-Six", Proposition 9.1: the invariant symmetric bilinear and
trilinear forms on `V`. If `ρ = 0` and `n ≥ 3` they are the multiples of `B` and of `c`; if `ρ ≠ 0`
the invariant symmetric bilinear forms have dimension two, spanned by `B` and `B(ρ,·)²`.

Symmetric multilinear forms stand for the elements of `Sym² V*` and `Sym³ V*`, which is the same in
characteristic zero. The case `ρ = 0` is a corollary of `schur` and `product_unique` in
`Invariants.lean`; for `ρ ≠ 0` one sums the invariance under `a ∧ e_i` over dual bases.
-/
import EiconalAlgebra.Invariants

namespace EiconalAlgebra

open LinearMap (trace)
open Module (Basis finrank)
open MetricAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [CharZero k]
  {E : EiconalAlgebra k V}

omit [CharZero k] in
variable (E) in
/-- `(Sym² V*)^{Der(J)}`: the symmetric bilinear forms on `V` invariant under `ker D_c`, which is
`Der(J)` restricted to `V` by Theorem 7.1. See `mem_invSym2_iff`. -/
def invSym2 : Submodule k (LinearMap.BilinForm k V) where
  carrier := {Q | (∀ x y, Q x y = Q y x) ∧
    ∀ A ∈ E.kerDefect, ∀ x y, Q (A x) y + Q x (A y) = 0}
  add_mem' {Q R} hQ hR := ⟨fun x y => by
      rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
        hQ.1, hR.1],
    fun A hA x y => by
      have h1 := hQ.2 A hA x y
      have h2 := hR.2 A hA x y
      simp only [LinearMap.add_apply]
      linear_combination h1 + h2⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ => add_zero 0⟩
  smul_mem' a Q hQ := ⟨fun x y => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        hQ.1],
    fun A hA x y => by
      have h1 := hQ.2 A hA x y
      simp only [LinearMap.smul_apply, smul_eq_mul]
      linear_combination a * h1⟩

omit [CharZero k] in
variable (E) in
/-- `(Sym³ V*)^{Der(J)}`: the symmetric trilinear forms on `V` invariant under `ker D_c`, which is
`Der(J)` restricted to `V` by Theorem 7.1. -/
def invSym3 : Submodule k E.Tri where
  carrier := {F | (∀ x y z, F x y z = F y x z) ∧ (∀ x y z, F x y z = F x z y) ∧
    ∀ A ∈ E.kerDefect, ∀ x y z, F (A x) y z + F x (A y) z + F x y (A z) = 0}
  add_mem' {Q R} hQ hR := ⟨fun x y z => by
      simp only [LinearMap.add_apply]; rw [hQ.1, hR.1],
    fun x y z => by simp only [LinearMap.add_apply]; rw [hQ.2.1, hR.2.1],
    fun A hA x y z => by
      have h1 := hQ.2.2 A hA x y z
      have h2 := hR.2.2 A hA x y z
      simp only [LinearMap.add_apply]
      linear_combination h1 + h2⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => by simp⟩
  smul_mem' a Q hQ := ⟨fun x y z => by simp only [LinearMap.smul_apply]; rw [hQ.1],
    fun x y z => by simp only [LinearMap.smul_apply]; rw [hQ.2.1],
    fun A hA x y z => by
      have h1 := hQ.2.2 A hA x y z
      simp only [LinearMap.smul_apply, smul_eq_mul]
      linear_combination a * h1⟩

variable [FiniteDimensional k V] (hB : E.B.Nondegenerate)

include hB in
/-- The invariance in `invSym2` is invariance under the derivations of `J`, which map `V` to
itself. -/
theorem mem_invSym2_iff (h2 : 2 ≤ finrank k V) (Q : LinearMap.BilinForm k V) :
    Q ∈ invSym2 E ↔ (∀ x y, Q x y = Q y x) ∧ ∀ D ∈ Der k E.J, ∀ x y,
      Q (D (J.ofV E x)).im y + Q x (D (J.ofV E y)).im = 0 := by
  refine and_congr_right fun _ => ⟨fun h D hD x y => ?_, fun h A hA x y => ?_⟩
  · have := h _ (derEquiv hB h2 ⟨D, hD⟩).2 x y
    exact this
  · have h1 := h _ (extend_mem_Der hB hA) x y
    simpa using h1

omit [CharZero k] [FiniteDimensional k V] in
/-- `B` is an invariant symmetric bilinear form. -/
lemma B_mem_invSym2 (E : EiconalAlgebra k V) : E.B ∈ invSym2 E :=
  ⟨E.symm, fun A hA x y => by rw [mem_so.1 hA.1]; ring⟩

omit [CharZero k] [FiniteDimensional k V] in
/-- `c` is an invariant symmetric trilinear form. -/
lemma cTri_mem_invSym3 : E.cTri ∈ invSym3 E :=
  ⟨E.c_swap, E.c_swap', fun A hA x y z => by
    have h := congrArg (fun F : E.Tri => F x y z) hA.2
    exact h⟩

section Zero

variable (h0 : E.rho hB = 0) (hn : 3 ≤ finrank k V)

include h0 hn

/-- Proposition 9.1, first form: for `ρ = 0` and `n ≥ 3`, every invariant symmetric bilinear form
on `V` is a multiple of `B`. -/
theorem invSym2_eq {Q : LinearMap.BilinForm k V} (hQ : Q ∈ invSym2 E) : ∃ t : k, Q = t • E.B := by
  let T : Module.End k V := (E.B.toDual hB).symm ∘ₗ Q
  have hT : ∀ x y, E.B (T x) y = Q x y := fun x y =>
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) _ y
  obtain ⟨t, ht⟩ := schur hB h0 hn T fun x y z => E.eq_of_form hB fun u => by
    have h1 := hQ.2 _ (delta_mem_kerDefect hB x y) z u
    rw [hT, mem_so.1 (E.delta_mem x y), hT]
    linear_combination h1
  refine ⟨t, ?_⟩
  ext x y
  rw [← hT, ht, map_smul]
  rfl

/-- Proposition 9.1: `dim (Sym² V*)^{Der(J)} = 1` if `ρ = 0` and `n ≥ 3`. -/
theorem finrank_invSym2_rho_zero : finrank k (invSym2 E) = 1 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨x, y, hxy⟩ := exists_form_one hB
  refine (finrank_eq_one_iff_of_nonzero' (⟨E.B, B_mem_invSym2 E⟩ : invSym2 E) ?_).2 fun Q => ?_
  · intro h
    have h1 := congrArg (fun Q : invSym2 E => (Q : LinearMap.BilinForm k V) x y) h
    change E.B x y = 0 at h1
    rw [hxy] at h1
    exact one_ne_zero h1
  · obtain ⟨t, ht⟩ := invSym2_eq hB h0 hn Q.2
    exact ⟨t, Subtype.ext ht.symm⟩

/-- Proposition 9.1, second form: for `ρ = 0` and `n ≥ 3`, every invariant symmetric trilinear
form on `V` is a multiple of `c`. -/
theorem invSym3_eq {F : E.Tri} (hF : F ∈ invSym3 E) : ∃ t : k, F = t • E.cTri := by
  let m : V →ₗ[k] V →ₗ[k] V := F.compr₂ (E.B.toDual hB).symm.toLinearMap
  have hm : ∀ x y z, E.B (m x y) z = F x y z := fun x y z =>
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) _ z
  obtain ⟨t, ht⟩ := product_unique hB h0 hn m
    (fun x y => E.eq_of_form hB fun z => by rw [hm, hm, hF.1])
    (fun x y z => by
      rw [E.symm x, hm, hm, hF.1 x y z, hF.2.1 y x z])
    (fun a b x y => E.eq_of_form hB fun z => by
      have h1 := hF.2.2 _ (delta_mem_kerDefect hB a b) x y z
      rw [map_add, LinearMap.add_apply, mem_so.1 (E.delta_mem a b), hm, hm, hm]
      linear_combination -h1)
  refine ⟨t, ?_⟩
  ext x y z
  rw [← hm, ht, map_smul]
  rfl

/-- Proposition 9.1: `dim (Sym³ V*)^{Der(J)} = 1` if `ρ = 0` and `n ≥ 3`. -/
theorem finrank_invSym3_rho_zero : finrank k (invSym3 E) = 1 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  refine (finrank_eq_one_iff_of_nonzero' (⟨E.cTri, cTri_mem_invSym3⟩ : invSym3 E) ?_).2 fun F => ?_
  · intro h
    have h1 : ∀ x y, E.mul x y = 0 := fun x y => E.eq_zero hB fun z =>
      congrArg (fun F : invSym3 E => (F : E.Tri) x y z) h
    obtain ⟨x, y, hxy⟩ := exists_form_one hB
    have h2 : ∀ x, E.B x x = 0 := by
      intro x
      have h3 := E.eiconal x
      rw [h1, eq_comm] at h3
      rcases smul_eq_zero.1 h3 with h4 | h4
      · exact (mul_eq_zero.1 h4).resolve_left (by norm_num)
      · rw [h4, map_zero]
    have h3 := h2 (x + y)
    simp only [map_add, LinearMap.add_apply, h2, E.symm y x, hxy] at h3
    norm_num at h3
  · obtain ⟨t, ht⟩ := invSym3_eq hB h0 hn F.2
    exact ⟨t, Subtype.ext ht.symm⟩

end Zero

section Nonzero

variable (hn : 3 ≤ finrank k V) (hr : E.rho hB ≠ 0)

variable (E) in
/-- The bilinear form `(x, y) ↦ B(ρ,x) B(ρ,y)`. -/
noncomputable def rhoForm : LinearMap.BilinForm k V :=
  (E.B (E.rho hB)).smulRight (E.B (E.rho hB))

omit [CharZero k] in
lemma rhoForm_apply (x y : V) : rhoForm E hB x y = E.B (E.rho hB) x * E.B (E.rho hB) y := rfl

lemma rhoForm_mem : rhoForm E hB ∈ invSym2 E := by
  refine ⟨fun x y => by rw [rhoForm_apply, rhoForm_apply, mul_comm], fun A hA x y => ?_⟩
  have h : ∀ z, E.B (E.rho hB) (A z) = 0 := fun z => by
    have := mem_so.1 hA.1 (E.rho hB) z
    rw [kerDefect_rho _ hB hA, map_zero, LinearMap.zero_apply] at this
    exact neg_eq_zero.1 this.symm
  rw [rhoForm_apply, rhoForm_apply, h, h, zero_mul, mul_zero, add_zero]

include hn hr

/-- For `ρ ≠ 0`, every invariant symmetric bilinear form is a combination of `B` and
`B(ρ,·) B(ρ,·)`. -/
theorem invSym2_eq_of_rho_ne {Q : LinearMap.BilinForm k V} (hQ : Q ∈ invSym2 E) :
    ∃ s t : k, Q = s • E.B + t • rhoForm E hB := by
  classical
  let r := E.B (E.rho hB) (E.rho hB)
  have hr0 : r ≠ 0 := form_rho_rho_ne hB hn hr
  let T : Module.End k V := (E.B.toDual hB).symm ∘ₗ Q
  have hT : ∀ x y, E.B (T x) y = Q x y := fun x y =>
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) _ y
  have hTs : ∀ x y, E.B (T x) y = E.B x (T y) := fun x y => by
    rw [hT, hQ.1, ← hT, E.symm]
  have hTc : ∀ A ∈ E.kerDefect, ∀ x, T (A x) = A (T x) := fun A hA x => by
    refine E.eq_of_form hB fun u => ?_
    have h1 := hQ.2 _ hA x u
    rw [hT, mem_so.1 hA.1, hT]
    linear_combination h1
  -- the projection onto `ρ^⊥`
  let P : Module.End k V := 1 - (r⁻¹ • E.B (E.rho hB)).smulRight (E.rho hB)
  have hP : ∀ x, P x = x - (r⁻¹ * E.B (E.rho hB) x) • E.rho hB := fun x => rfl
  have hPρ : ∀ x, E.B (E.rho hB) (P x) = 0 := fun x => by
    rw [hP, map_sub, map_smul, smul_eq_mul]
    change _ - r⁻¹ * _ * r = 0
    field_simp
    ring
  have hPs : ∀ x y, E.B (P x) y = E.B x (P y) := fun x y => by
    rw [hP, hP, map_sub, map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      E.symm x (E.rho hB), smul_eq_mul, smul_eq_mul]
    ring
  have hwedge : ∀ {a b}, E.B (E.rho hB) a = 0 → E.B (E.rho hB) b = 0 →
      E.wedge a b ∈ E.kerDefect := fun {a b} ha hb =>
    (mem_kerDefect_iff hB hn hr _).2 ⟨E.wedge_mem a b, by
      rw [wedge_apply, E.symm b, E.symm a, ha, hb, zero_smul, zero_smul, sub_zero]⟩
  -- contraction of the invariance under `a ∧ P e_i`
  let b := Module.finBasis k V
  let τ : k := ∑ i, E.B (P (b i)) (T (E.B.dualBasis hB b i))
  have hcon : ∀ a, E.B (E.rho hB) a = 0 →
      ((finrank k V : k) - 1) • T a - T (P a) = τ • a - P (T a) := by
    intro a ha
    have h1 : ∀ i, E.B (P (b i)) (E.B.dualBasis hB b i) • T a -
        E.B a (E.B.dualBasis hB b i) • T (P (b i)) =
          E.B (P (b i)) (T (E.B.dualBasis hB b i)) • a -
            E.B a (T (E.B.dualBasis hB b i)) • P (b i) := by
      intro i
      have h2 := hTc _ (hwedge ha (hPρ (b i))) (E.B.dualBasis hB b i)
      rw [wedge_apply, wedge_apply, map_sub, map_smul, map_smul] at h2
      exact h2
    have h2 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => h1 i
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul,
      ← Finset.sum_smul] at h2
    have h3 : ∑ i, E.B a (T (E.B.dualBasis hB b i)) • P (b i) = P (T a) := by
      rw [← sum_right' hB b P (T a)]
      exact Finset.sum_congr rfl fun i _ => by rw [hTs]
    have h5 : ∑ i, E.B a (E.B.dualBasis hB b i) • T (P (b i)) = T (P a) :=
      sum_right' hB b (T ∘ₗ P) a
    have h4 : ∑ i, E.B (P (b i)) (E.B.dualBasis hB b i) = (finrank k V : k) - 1 := by
      rw [← sum_form_self hB b]
      have h5 : ∀ i, E.B (P (b i)) (E.B.dualBasis hB b i) = E.B (b i) (E.B.dualBasis hB b i) -
          r⁻¹ * (E.B (E.rho hB) (b i) * E.B (E.rho hB) (E.B.dualBasis hB b i)) := fun i => by
        rw [hP, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          mul_assoc]
      rw [Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_form hB b]
      change _ - r⁻¹ * r = _
      rw [inv_mul_cancel₀ hr0]
    rw [h3, h4, h5] at h2
    exact h2
  have h2n := cast_sub_two_ne hn (k := k)
  have h1n : (finrank k V : k) - 1 ≠ 0 := by
    have : ((finrank k V - 1 : ℕ) : k) ≠ 0 := by rw [Nat.cast_ne_zero]; omega
    rw [Nat.cast_sub (by omega)] at this
    simpa using this
  have hPa : ∀ a, E.B (E.rho hB) a = 0 → P a = a := fun a ha => by
    rw [hP, ha, mul_zero, zero_smul, sub_zero]
  have hTa : ∀ a, E.B (E.rho hB) a = 0 → E.B (E.rho hB) (T a) = 0 := by
    intro a ha
    have h3 := congrArg (E.B (E.rho hB)) (hcon a ha)
    rw [hPa a ha, map_sub, map_sub, map_smul, map_smul, ha, hPρ, smul_zero, sub_zero,
      smul_eq_mul] at h3
    exact (mul_eq_zero.1 (show ((finrank k V : k) - 2) * E.B (E.rho hB) (T a) = 0 by
      linear_combination h3)).resolve_left h2n
  let s := τ / ((finrank k V : k) - 1)
  have hTs' : ∀ a, E.B (E.rho hB) a = 0 → T a = s • a := by
    intro a ha
    have h3 := hcon a ha
    rw [hPa a ha, hPa _ (hTa a ha), sub_left_inj] at h3
    refine smul_right_injective V h1n ?_
    change ((finrank k V : k) - 1) • T a = ((finrank k V : k) - 1) • s • a
    rw [h3, smul_smul, mul_div_cancel₀ _ h1n]
  refine ⟨s, (Q (E.rho hB) (E.rho hB) - s * r) / r ^ 2, ?_⟩
  ext x y
  obtain ⟨p, u, hu, rfl⟩ := exists_rho_add hB hr0 x
  obtain ⟨q, v, hv, rfl⟩ := exists_rho_add hB hr0 y
  have e1 : Q u v = s * E.B u v := by rw [← hT, hTs' u hu, map_smul]; rfl
  have e2 : Q u (E.rho hB) = 0 := by rw [← hT, E.symm, hTa u hu]
  have e3 : Q (E.rho hB) v = 0 := by rw [hQ.1, ← hT, E.symm, hTa v hv]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, e1, e2,
    e3, rhoForm_apply, hu, hv, E.symm u (E.rho hB)]
  change _ = q * (p * (s * r + (Q (E.rho hB) (E.rho hB) - s * r) / r ^ 2 * (r * r)) + _) + _
  field_simp
  ring

/-- Proposition 9.1 on the spin branch: `dim (Sym² V*)^{Der(J)} = 2` if `ρ ≠ 0` and `n ≥ 3`. -/
theorem finrank_invSym2_rho_ne : finrank k (invSym2 E) = 2 := by
  have hr0 : E.B (E.rho hB) (E.rho hB) ≠ 0 := form_rho_rho_ne hB hn hr
  let v : Fin 2 → invSym2 E := ![⟨E.B, B_mem_invSym2 E⟩, ⟨rhoForm E hB, rhoForm_mem hB⟩]
  have hli : LinearIndependent k v := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 : ∀ x y, s * E.B x y + t * (E.B (E.rho hB) x * E.B (E.rho hB) y) = 0 :=
      fun x y => congrArg (fun Q : invSym2 E => (Q : LinearMap.BilinForm k V) x y) hst
    -- a nonzero vector orthogonal to `ρ`
    have h2 : 0 < finrank k (rhoPerp hB) := by rw [finrank_rhoPerp hB hr]; omega
    obtain ⟨⟨a, ha⟩, ha0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).1 h2
    have hs : s = 0 := by
      by_contra hs
      refine ha0 (Subtype.ext (E.eq_zero hB fun y => ?_))
      have h3 := h1 a y
      rw [(mem_rhoPerp hB).1 ha, zero_mul, mul_zero, add_zero] at h3
      exact (mul_eq_zero.1 h3).resolve_left hs
    refine ⟨hs, ?_⟩
    have h3 := h1 (E.rho hB) (E.rho hB)
    rw [hs, zero_mul, zero_add] at h3
    exact (mul_eq_zero.1 h3).resolve_right (mul_ne_zero hr0 hr0)
  have hsp : ⊤ ≤ Submodule.span k (Set.range v) := by
    rintro Q -
    obtain ⟨s, t, h⟩ := invSym2_eq_of_rho_ne hB hn hr Q.2
    have : Q = s • v 0 + t • v 1 := Subtype.ext h
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  rw [Module.finrank_eq_card_basis (Basis.mk hli hsp), Fintype.card_fin]

end Nonzero

end EiconalAlgebra
