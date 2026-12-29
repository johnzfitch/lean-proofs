/-
"The Triple Coincidence at c = 26", Section 2.4: the quotient `Str(J₃(𝕆)) / Aut(J₃(𝕆))` is the space
of the positive definite elements of cubic norm 1 (`one_orbit`, `cosetEquiv`), and the group of the
linear maps that preserve the cubic norm up to a factor has dimension 79 (`finrank_fullStr`, for its
Lie algebra).

`Om` is the cone of the positive definite elements in the library `AlbertPairChannels`: `x` is in
`Om` when `⟨x ∘ y, y⟩ > 0` for all `y ≠ 0`. A positive definite element `x` of norm 1 is `P(√x) 1`.
For the other direction let `g` preserve the norm and let `d` be the diagonal form of `g 1`. The
polynomials `N(1 + t z)` have only real roots, and with `g z` in a cell this gives `d_m ≥ 0`.
-/
import AlbertPairChannels.Cone
import TripleCoincidence.StructureGroup

namespace TripleCoincidence

open AlbertPairChannels AlbertPairChannels.J
open RotationSeparation (Oct)
open Module (finrank)
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A linear map that preserves the cubic norm maps the unit to a positive definite element. -/
theorem Str_one_mem {g : J ≃ₗ[ℝ] J} (hg : g ∈ Str) : g 1 ∈ Om := by
  obtain ⟨h, d, hd⟩ := exists_diag (g 1)
  rw [mem_Om_of hd]
  intro m
  have h1 : nrm (diag d) = 1 := by rw [← hd, F4.nrm_map, hg, nrm_one]
  have hm : d m ≠ 0 := fun h0 => by
    rw [nrm_diag, Finset.prod_eq_zero (Finset.mem_univ m) h0] at h1
    exact zero_ne_one h1
  have : Nontrivial Oct := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_Oct]; norm_num)
  obtain ⟨a, ha⟩ := exists_ne (0 : Oct)
  have ha0 : 0 < Oct.normSq a := by
    refine lt_of_le_of_ne ?_ fun h0 => ha ?_
    · exact normSq_nonneg' a
    · exact normSq_eq_zero' h0.symm
  obtain ⟨z, hz⟩ : ∃ z, h (g z) = cell m a :=
    ⟨g.symm (h⁻¹ (cell m a)), by rw [LinearEquiv.apply_symm_apply, F4.apply_inv]⟩
  have e1 : ⟪sharp (diag d), cell m a⟫ = 0 := by
    rw [inner_eq_sum]; simp [sharp_diag, inn_zero_left]
  have e2 : ⟪diag d, sharp (cell m a)⟫ = -(d m * Oct.normSq a) := by
    rw [inner_eq_sum]
    simp only [dg_diag, en_diag, inn_zero_left, Finset.sum_const_zero, mul_zero, add_zero, dg_sharp,
      dg_cell, zero_sub]
    rw [Finset.sum_eq_single m]
    · rw [en_cell_self]; ring
    · intro k _ hk
      rw [en_cell, ite_eq_right hk]; simp [Oct.normSq]
    · intro h0; exact (h0 (Finset.mem_univ m)).elim
  have key : ∀ t : ℝ, 1 + t * tr z + t ^ 2 * sig z + t ^ 3 * nrm z =
      1 - t ^ 2 * (d m * Oct.normSq a) + t ^ 3 * nrm (cell m a) := fun t => by
    have h2 : h (g (1 + t • z)) = diag d + t • cell m a := by
      rw [map_add, map_smul, F4.map_add, F4.map_smul, hd, hz]
    rw [← nrm_one_add, ← hg, ← F4.nrm_map h, h2, nrm_add, h1, sharp_smul, nrm_smul,
      inner_smul_right, inner_smul_right, e1, e2]
    ring
  have k1 := key 1
  have k2 := key (-1)
  have k3 := key 2
  have h3 : tr z = 0 := by linarith
  have h4 : sig z = -(d m * Oct.normSq a) := by linarith
  have h5 : sig z ≤ 0 := by
    have h6 := real_inner_self_nonneg (x := z)
    rw [inner_eq] at h6
    rw [sig, h3]
    linarith
  have h7 : 0 ≤ d m := by
    by_contra h8
    have := mul_neg_of_neg_of_pos (not_le.1 h8) ha0
    linarith
  exact lt_of_le_of_ne h7 hm.symm

/-- **Section 2.4**: the orbit of the unit under the group of the linear maps that preserve the
cubic norm is the set of the positive definite elements of norm 1. -/
theorem one_orbit (x : J) : (∃ g ∈ Str, g 1 = x) ↔ x ∈ Om ∧ nrm x = 1 := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨Str_one_mem hg, by rw [hg, nrm_one]⟩
  · rintro ⟨hx, h1⟩
    have h2 : nrm (sqrtJ x) ^ 2 = 1 := by
      have h3 := nrm_P (sqrtJ x) 1
      rwa [P_sqrtJ_one hx, h1, nrm_one, mul_one, eq_comm] at h3
    have h4 : nrm (sqrtJ x) ≠ 0 := fun h => by rw [h] at h2; norm_num at h2
    let g : J ≃ₗ[ℝ] J := LinearEquiv.ofLinearMap (P (sqrtJ x)) (P (invJ (sqrtJ x)))
      (P_mul_invJ h4) (P_invJ_mul h4)
    refine ⟨g, fun y => ?_, P_sqrtJ_one hx⟩
    change nrm (P (sqrtJ x) y) = nrm y
    rw [nrm_P, h2, one_mul]

/-- **Section 2.4**: the quotient `Str(J₃(𝕆)) / Aut(J₃(𝕆))` is the space of the positive definite
elements with cubic norm 1. The coset of `g` corresponds to `g 1` (`cosetEquiv_mk`). -/
noncomputable def cosetEquiv : Str ⧸ F4.subgroupOf Str ≃ {x : J // x ∈ Om ∧ nrm x = 1} :=
  Equiv.ofBijective
    (Quotient.lift (fun g : Str => ⟨g.1 1, (one_orbit _).1 ⟨g.1, g.2, rfl⟩⟩) fun a b h =>
      Subtype.ext (by
        have h0 : a⁻¹ * b ∈ F4.subgroupOf Str := QuotientGroup.leftRel_apply.1 h
        have h2 : a.1⁻¹ (b.1 1) = 1 := (stab_one.2 h0).2
        calc a.1 1 = a.1 (a.1⁻¹ (b.1 1)) := by rw [h2]
          _ = b.1 1 := a.1.apply_symm_apply _))
    ⟨by
      rintro ⟨a⟩ ⟨b⟩ h
      have h1 : a.1 1 = b.1 1 := congrArg Subtype.val h
      refine Quotient.sound (QuotientGroup.leftRel_apply.2 ?_)
      refine stab_one.1 ⟨(a⁻¹ * b).2, ?_⟩
      change a.1.symm (b.1 1) = 1
      rw [← h1, LinearEquiv.symm_apply_apply], fun x => by
      obtain ⟨g, hg, hx⟩ := (one_orbit x.1).2 x.2
      exact ⟨QuotientGroup.mk ⟨g, hg⟩, Subtype.ext hx⟩⟩

lemma cosetEquiv_mk (g : Str) : (cosetEquiv (QuotientGroup.mk g) : J) = g.1 1 := rfl

/-- The Lie algebra of the group of the linear maps that preserve the cubic norm up to a factor: the
operators `A` such that the derivative of `N` at `x` in the direction `A x` is `c N(x)`. -/
noncomputable def fullStr : Submodule ℝ (Module.End ℝ J) where
  carrier := {A | ∃ c : ℝ, ∀ x, ⟪sharp x, A x⟫ = c * nrm x}
  zero_mem' := ⟨0, fun x => by rw [LinearMap.zero_apply, inner_zero_right, zero_mul]⟩
  add_mem' := by
    rintro A B ⟨c, hc⟩ ⟨c', hc'⟩
    exact ⟨c + c', fun x => by rw [LinearMap.add_apply, inner_add_right, hc, hc', add_mul]⟩
  smul_mem' := by
    rintro r A ⟨c, hc⟩
    exact ⟨r * c, fun x => by rw [LinearMap.smul_apply, inner_smul_right, hc, mul_assoc]⟩

/-- **Section 2.4**: the full structure group, which preserves `N` up to a factor, has dimension 79.
Here this is the dimension of its Lie algebra. -/
theorem finrank_fullStr : finrank ℝ fullStr = 79 := by
  have h1 : fullStr = redStr.toSubmodule ⊔ Submodule.span ℝ {1} := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro A ⟨c, hc⟩
      have h2 : A - (c / 3) • 1 ∈ redStr := norm_algebra.1 fun x => by
        rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, inner_sub_right, hc,
          inner_smul_right, inner_sharp_self]
        ring
      rw [← sub_add_cancel A ((c / 3) • 1)]
      exact Submodule.add_mem_sup h2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1))
    · exact fun A hA => ⟨0, fun x => by rw [norm_algebra.2 hA x, zero_mul]⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨3, inner_sharp_self⟩
  have h2 : redStr.toSubmodule ⊓ Submodule.span ℝ {1} = ⊥ := by
    rw [eq_bot_iff]
    rintro A ⟨hA, hA'⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hA'
    have h3 := norm_algebra.2 hA 1
    rw [LinearMap.smul_apply, Module.End.one_apply, inner_smul_right, inner_sharp_self,
      nrm_one] at h3
    have h4 : r = 0 := by linarith
    rw [Submodule.mem_bot, h4, zero_smul]
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq redStr.toSubmodule
    (Submodule.span ℝ {(1 : Module.End ℝ J)})
  have h4 : (1 : Module.End ℝ J) ≠ 0 := fun h => by
    have h5 := congrArg tr (LinearMap.congr_fun h (1 : J))
    rw [Module.End.one_apply, tr_one, LinearMap.zero_apply, map_zero] at h5
    norm_num at h5
  have h5 : finrank ℝ redStr.toSubmodule = 78 := finrank_redStr
  rw [h2, finrank_bot, finrank_span_singleton h4, h5] at h3
  rw [h1]
  exact h3

end TripleCoincidence
