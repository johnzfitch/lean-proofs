/-
"The Scalar Residue Completion Theorem", proof of Proposition 4.1: the class of the cocycle
`ω(L_m, L_n) = (m³ - m)/12 δ_{m+n,0}` is not zero in `H²(Witt, ℂ)`, and it spans this space.

The paper cites this fact as the standard construction. The proof here is the elementary one of
Gelfand and Fuks. Subtracting a coboundary makes a cocycle `β` vanish at the pairs `(L_0, L_n)` and
`(L_1, L_{-1})`. The cocycle identity for `(L_0, L_m, L_n)` then gives `β(L_m, L_n) = 0` for
`m + n ≠ 0`, and the one for `(L_1, L_m, L_{-m-1})` gives a recursion for `β(L_m, L_{-m})` that has
the solutions `c (m³ - m)/12`.
-/
import ScalarResidue.Witt
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Isomorphisms

namespace ScalarResidue

open Module LieModule.Cohomology

/-! ### Cocycles as bilinear forms -/

section Form

variable {β : Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ}

/-- The cocycle identity at `(L_k, L_m, L_n)`. -/
lemma coc_L (h : ∀ x y z, β x ⁅y, z⁆ = β ⁅x, y⁆ z + β y ⁅x, z⁆) (k m n : ℤ) :
    ((m : ℂ) - n) * β (L k) (L (m + n)) =
      ((k : ℂ) - m) * β (L (k + m)) (L n) + ((k : ℂ) - n) * β (L m) (L (k + n)) := by
  have := h (L k) (L m) (L n)
  simpa only [witt_bracket, map_smul, LinearMap.smul_apply, smul_eq_mul] using this

/-- The recursion for `a(m) = β(L_m, L_{-m})`. -/
lemma coc_rec (h : ∀ x y z, β x ⁅y, z⁆ = β ⁅x, y⁆ z + β y ⁅x, z⁆) (m : ℤ) :
    ((m : ℂ) - 1) * β (L (m + 1)) (L (-(m + 1))) =
      ((m : ℂ) + 2) * β (L m) (L (-m)) - (2 * (m : ℂ) + 1) * β (L 1) (L (-1)) := by
  have := coc_L h 1 m (-(m + 1))
  rw [show m + -(m + 1) = -1 by ring, show (1 : ℤ) + m = m + 1 by ring,
    show (1 : ℤ) + -(m + 1) = -m by ring] at this
  push_cast at this
  linear_combination this

/-- The number `2 β(L_2, L_{-2}) - 4 β(L_1, L_{-1})`, the coefficient of `ω` in the class of `β`. -/
noncomputable def charge (β : Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ) : ℂ :=
  2 * β (L 2) (L (-2)) - 4 * β (L 1) (L (-1))

lemma coc_nat (h : ∀ x y z, β x ⁅y, z⁆ = β ⁅x, y⁆ z + β y ⁅x, z⁆) (m : ℕ) (hm : 1 ≤ m) :
    β (L m) (L (-m)) = charge β * (((m : ℂ) ^ 3 - m) / 12) + m * β (L 1) (L (-1)) := by
  rcases Nat.lt_or_ge m 2 with h1 | h2
  · obtain rfl : m = 1 := by omega
    norm_num
  · induction m, h2 using Nat.le_induction with
    | base => rw [charge]; push_cast; ring
    | succ m h2 ih =>
      have h3 := coc_rec h m
      rw [ih (by omega)] at h3
      have h4 : ((m : ℂ) - 1) ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast (by omega : m ≠ 1)
      push_cast at h3 ⊢
      apply mul_left_cancel₀ h4
      rw [h3]; ring

lemma coc_int (h0 : ∀ x, β x x = 0) (h : ∀ x y z, β x ⁅y, z⁆ = β ⁅x, y⁆ z + β y ⁅x, z⁆) (m : ℤ) :
    β (L m) (L (-m)) = charge β * (((m : ℂ) ^ 3 - m) / 12) + m * β (L 1) (L (-1)) := by
  have hs : ∀ x y, β x y = -β y x := fun x y => by
    have := h0 (x + y)
    simp only [map_add, LinearMap.add_apply, h0, zero_add, add_zero] at this
    linear_combination this
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [h0]
    · exact coc_nat h n hn
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [h0]
    · rw [hs, neg_neg, coc_nat h n hn]; push_cast; ring

/-- **The proof of Proposition 4.1**, "unique up to coboundary": every alternating bilinear form `β`
on `Witt` with the cocycle identity is `β(x, y) = c ω(x, y) + f([x, y])` for exactly one number `c`
and one linear form `f`. -/
theorem cocycle_form (h0 : ∀ x, β x x = 0)
    (h : ∀ x y z, β x ⁅y, z⁆ = β ⁅x, y⁆ z + β y ⁅x, z⁆) :
    ∃! q : ℂ × (Witt →ₗ[ℂ] ℂ), ∀ x y, β x y = q.1 * om x y + q.2 ⁅x, y⁆ := by
  refine ⟨(charge β, wittBasis.constr ℂ fun k : ℤ =>
    if k = 0 then β (L 1) (L (-1)) / 2 else -β (L 0) (L k) / k), fun x y => ?_, ?_⟩
  · dsimp only
    set f : Witt →ₗ[ℂ] ℂ := wittBasis.constr ℂ fun k : ℤ =>
      if k = 0 then β (L 1) (L (-1)) / 2 else -β (L 0) (L k) / k with hf
    have hfL : ∀ k, f (L k) = if k = 0 then β (L 1) (L (-1)) / 2 else -β (L 0) (L k) / k :=
      fun k => by rw [hf, constr_L]
    have h1 : β = charge β • om + wbr.compr₂ f := witt_ext₂ fun m n => by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.compr₂_apply, wbr_L, om_L,
        map_smul, smul_eq_mul, hfL]
      by_cases hmn : m + n = 0
      · obtain rfl : n = -m := by omega
        rw [ite_eq_left hmn, ite_eq_left hmn, coc_int h0 h]
        push_cast; ring
      · have h2 := coc_L h 0 m n
        rw [zero_add, zero_add] at h2
        have h3 : ((m : ℂ) + n) ≠ 0 := by exact_mod_cast hmn
        rw [ite_eq_right hmn, ite_eq_right hmn]
        push_cast at h2 ⊢
        field_simp
        linear_combination h2
    exact congrArg (fun g : Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ => g x y) h1
  · rintro ⟨c, f⟩ hq
    have hL : ∀ m n : ℤ, β (L m) (L n) =
        c * (if m + n = 0 then ((m : ℂ) ^ 3 - m) / 12 else 0) + ((m : ℂ) - n) * f (L (m + n)) :=
      fun m n => by rw [hq, om_L, witt_bracket, map_smul, smul_eq_mul]
    have e1 := hL 1 (-1)
    have e2 := hL 2 (-2)
    norm_num at e1 e2
    refine Prod.ext ?_ (witt_ext fun k => ?_)
    · change c = charge β
      rw [charge, e1, e2]; ring
    · change f (L k) = _
      rw [constr_L]
      by_cases hk : k = 0
      · rw [ite_eq_left hk, hk, e1]; ring
      · have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
        have h1 := hL 0 k
        rw [ite_eq_right (by omega), zero_add] at h1
        rw [ite_eq_right hk, h1]
        push_cast
        field_simp
        ring

lemma charge_om : charge om = 1 := by
  rw [charge, om_L, om_L]; norm_num

lemma charge_bracket (f : Witt →ₗ[ℂ] ℂ) : charge (wbr.compr₂ f) = 0 := by
  rw [charge]
  simp only [LinearMap.compr₂_apply, wbr_L, map_smul, smul_eq_mul]
  norm_num; ring

end Form

/-! ### The cohomology space -/

/-- The bilinear form of a cocycle. -/
noncomputable def formOf : twoCocycle ℂ Witt Triv →ₗ[ℂ] Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ where
  toFun a := a.1.1.compr₂ (TrivialLieModule.equiv ℂ Witt ℂ).toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma formOf_injective : Function.Injective formOf := fun a b h => by
  refine Subtype.ext (Subtype.ext (LinearMap.ext₂ fun x y => ?_))
  exact congrArg (fun g : Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ => g x y) h

lemma formOf_self (a : twoCocycle ℂ Witt Triv) (x : Witt) : formOf a x x = 0 := a.1.2 x

lemma formOf_cocycle (a : twoCocycle ℂ Witt Triv) (x y z : Witt) :
    formOf a x ⁅y, z⁆ = formOf a ⁅x, y⁆ z + formOf a y ⁅x, z⁆ :=
  (mem_twoCocycle_iff_of_trivial ..).1 a.2 x y z

lemma formOf_omC : formOf omC = om := rfl

/-- The 2-coboundaries `d f`, as a subspace of the 2-cocycles. -/
noncomputable def coboundaries : Submodule ℂ (twoCocycle ℂ Witt Triv) :=
  (LinearMap.range (d₁₂ ℂ Witt Triv)).submoduleOf (twoCocycle ℂ Witt Triv)

lemma mem_coboundaries {a : twoCocycle ℂ Witt Triv} :
    a ∈ coboundaries ↔ ∃ f : Witt →ₗ[ℂ] ℂ, ∀ x y, formOf a x y = f ⁅x, y⁆ := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨-f, fun x y => ?_⟩
    change a.1 x y = -f ⁅x, y⁆
    rw [← d₁₂_apply_apply_ofTrivial, hf]; rfl
  · rintro ⟨f, hf⟩
    refine ⟨-f, Subtype.ext (LinearMap.ext₂ fun x y => ?_)⟩
    have h1 : d₁₂ ℂ Witt Triv (-f) x y = -(-f) ⁅x, y⁆ :=
      d₁₂_apply_apply_ofTrivial ..
    exact h1.trans ((neg_neg _).trans (hf x y).symm)

/-- `H²(Witt, ℂ)`: the 2-cocycles modulo the 2-coboundaries, for the trivial module `ℂ`. -/
abbrev H2Witt : Type := twoCocycle ℂ Witt Triv ⧸ coboundaries

/-- The coefficient of `ω` as a linear form on the cocycles. -/
noncomputable def chargeL : twoCocycle ℂ Witt Triv →ₗ[ℂ] ℂ where
  toFun a := charge (formOf a)
  map_add' a b := by simp only [charge, map_add, LinearMap.add_apply]; ring
  map_smul' r a := by
    simp only [charge, map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma chargeL_omC : chargeL omC = 1 := charge_om

lemma ker_chargeL : LinearMap.ker chargeL = coboundaries := by
  ext a
  rw [LinearMap.mem_ker, mem_coboundaries]
  constructor
  · intro ha
    obtain ⟨⟨c, f⟩, hq, -⟩ := cocycle_form (formOf_self a) (formOf_cocycle a)
    have h1 : formOf a = c • om + wbr.compr₂ f := LinearMap.ext₂ fun x y => hq x y
    have h2 : c = 0 := by
      have h3 : charge (c • om + wbr.compr₂ f) = c * charge om + charge (wbr.compr₂ f) := by
        simp only [charge, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
      rw [← h1, charge_om, charge_bracket] at h3
      have h4 : charge (formOf a) = 0 := ha
      rw [h4] at h3
      linear_combination -h3
    exact ⟨f, fun x y => by rw [hq, h2, zero_mul, zero_add]⟩
  · rintro ⟨f, hf⟩
    have h1 : formOf a = wbr.compr₂ f := LinearMap.ext₂ fun x y => hf x y
    change charge (formOf a) = 0
    rw [h1, charge_bracket]

/-- `H²(Witt, ℂ) ≅ ℂ`, by the coefficient of `ω`. -/
noncomputable def h2Equiv : H2Witt ≃ₗ[ℂ] ℂ :=
  (Submodule.quotEquivOfEq _ _ ker_chargeL.symm).trans
    (chargeL.quotKerEquivOfSurjective fun r => ⟨r • omC, by
      rw [map_smul, chargeL_omC, smul_eq_mul, mul_one]⟩)

lemma h2Equiv_mk (a : twoCocycle ℂ Witt Triv) :
    h2Equiv (Submodule.Quotient.mk a) = chargeL a := rfl

/-- **The proof of Proposition 4.1**: `ω` is not a coboundary, its class in `H²(Witt, ℂ)` is not
zero. -/
theorem omC_class_ne_zero : (Submodule.Quotient.mk omC : H2Witt) ≠ 0 := fun h => by
  have h1 := h2Equiv_mk omC
  rw [h, h2Equiv.map_zero, chargeL_omC] at h1
  exact zero_ne_one h1

/-- **The proof of Proposition 4.1**: `H²(Witt, ℂ)` has dimension `1`, and it is spanned by the
class of `ω`. So `ω` is unique up to a coboundary and a scalar factor, and `2ω` is another class that
is not zero. -/
theorem finrank_H2 : finrank ℂ H2Witt = 1 ∧
    ∀ a : H2Witt, ∃! c : ℂ, a = c • (Submodule.Quotient.mk omC : H2Witt) := by
  refine ⟨by rw [h2Equiv.finrank_eq, finrank_self], fun a => ⟨h2Equiv a, ?_, fun c hc => ?_⟩⟩
  · apply h2Equiv.injective
    rw [h2Equiv.map_smul, h2Equiv_mk, chargeL_omC, smul_eq_mul, mul_one]
  · rw [hc, h2Equiv.map_smul, h2Equiv_mk, chargeL_omC, smul_eq_mul, mul_one]

/-- The classes of `ω` and of `2ω` are different and not zero, so there is more than one class that
is not zero. -/
theorem two_classes : (Submodule.Quotient.mk ((2 : ℂ) • omC) : H2Witt) ≠ 0 ∧
    (Submodule.Quotient.mk ((2 : ℂ) • omC) : H2Witt) ≠ Submodule.Quotient.mk omC := by
  have h1 : h2Equiv (Submodule.Quotient.mk ((2 : ℂ) • omC)) = 2 := by
    rw [h2Equiv_mk, map_smul, chargeL_omC, smul_eq_mul, mul_one]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, h2Equiv.map_zero] at h1; exact two_ne_zero h1.symm
  · rw [h, h2Equiv_mk, chargeL_omC] at h1; norm_num at h1

end ScalarResidue
