/-
"The Scalar Residue Completion Theorem", the last sentence of Proposition 4.1: "The closure defect
of a projective Witt action is therefore scalar-valued, with values in the one-dimensional center
ℂC."

The paper does not define a projective action. Here it is a linear map `ρ : Witt → End M` with
`[ρ x, ρ y] - ρ [x, y]` a multiple of the identity for all `x, y`. That the defect is a scalar is
then the definition. The theorem of this file says what "therefore" can mean, and it is the reason
why `Vir` is the completion of `Witt`: after adding to each `ρ x` a multiple `f(x)` of the identity,
`ρ` is the restriction of a representation of `Vir c` in which `C` acts by `1`, for exactly one
number `c` and one linear form `f`. So all defects are scalars times the one cocycle `ω`, up to the
choice of `f`. This rests on the uniqueness of the class of `ω`, proved in `WittCohomology.lean`.
An example with `c = 1` is in `Oscillator.lean`.
-/
import ScalarResidue.Virasoro

namespace ScalarResidue

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- A projective action of the Witt algebra: a linear map that respects the bracket up to multiples
of the identity. -/
def IsProjectiveAction (ρ : Witt →ₗ[ℂ] Module.End ℂ M) : Prop :=
  ∀ x y, ∃ a : ℂ, ⁅ρ x, ρ y⁆ - ρ ⁅x, y⁆ = a • (1 : Module.End ℂ M)

lemma smul_one_lie (a : ℂ) (T : Module.End ℂ M) : ⁅a • (1 : Module.End ℂ M), T⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    sub_self]

lemma lie_smul_one (a : ℂ) (T : Module.End ℂ M) : ⁅T, a • (1 : Module.End ℂ M)⁆ = 0 := by
  rw [← lie_skew, smul_one_lie, neg_zero]

/-- When `x ↦ ρ x + f(x)` extends to a representation of `Vir c` in which `C` acts by the scalar
`d`: exactly if the defect of `ρ` is `c d ω(x, y) + f([x, y])`. -/
lemma extends_iff (ρ : Witt →ₗ[ℂ] Module.End ℂ M) (f : Witt →ₗ[ℂ] ℂ) (c d : ℂ) :
    (∃ π : Vir c →ₗ⁅ℂ⁆ Module.End ℂ M, (∀ x, π (iota c x) = ρ x + f x • 1) ∧ π (C c) = d • 1) ↔
      ∀ x y, ⁅ρ x, ρ y⁆ - ρ ⁅x, y⁆ = (c * d * om x y + f ⁅x, y⁆) • (1 : Module.End ℂ M) := by
  have h0 : ∀ x y, ⁅ρ x + f x • (1 : Module.End ℂ M), ρ y + f y • (1 : Module.End ℂ M)⁆ =
      ⁅ρ x, ρ y⁆ := fun x y => by
    rw [add_lie, lie_add, lie_smul_one, smul_one_lie, add_zero, add_zero]
  constructor
  · rintro ⟨π, h1, h2⟩ x y
    have h3 := π.map_lie (iota c x) (iota c y)
    rw [h1, h1, h0, iota_lie, map_add, map_smul, h1, h2, smul_smul] at h3
    rw [← h3]; module
  · intro h
    refine ⟨{ (ρ + f.smulRight (1 : Module.End ℂ M)) ∘ₗ projL c +
      (cc c).smulRight (d • (1 : Module.End ℂ M)) with map_lie' := fun {x y} => ?_ },
      fun x => ?_, ?_⟩
    · change ρ (projL c ⁅x, y⁆) + f (projL c ⁅x, y⁆) • (1 : Module.End ℂ M) +
          cc c ⁅x, y⁆ • d • (1 : Module.End ℂ M) =
        ⁅ρ (projL c x) + f (projL c x) • (1 : Module.End ℂ M) + cc c x • d • (1 : Module.End ℂ M),
          ρ (projL c y) + f (projL c y) • (1 : Module.End ℂ M) +
            cc c y • d • (1 : Module.End ℂ M)⁆
      rw [smul_smul (cc c x), smul_smul (cc c y), add_lie, smul_one_lie, add_zero, lie_add,
        lie_smul_one, add_zero, h0, projL_lie, cc_lie]
      linear_combination (norm := module) -h (projL c x) (projL c y)
    · change ρ (projL c (iota c x)) + f (projL c (iota c x)) • (1 : Module.End ℂ M) +
        cc c (iota c x) • d • (1 : Module.End ℂ M) = _
      rw [projL_iota, cc_iota, zero_smul, add_zero]
    · change ρ (projL c (C c)) + f (projL c (C c)) • (1 : Module.End ℂ M) +
        cc c (C c) • d • (1 : Module.End ℂ M) = _
      rw [projL_C, cc_C, map_zero, map_zero, zero_smul, one_smul, zero_add, zero_add]

variable [Nontrivial M]

/-- The defect of a projective action on a space `M ≠ 0` is `c ω(x, y) + f([x, y])` for exactly one
number `c` and one linear form `f`. -/
theorem projective_defect {ρ : Witt →ₗ[ℂ] Module.End ℂ M} (hρ : IsProjectiveAction ρ) :
    ∃! q : ℂ × (Witt →ₗ[ℂ] ℂ), ∀ x y,
      ⁅ρ x, ρ y⁆ - ρ ⁅x, y⁆ = (q.1 * om x y + q.2 ⁅x, y⁆) • (1 : Module.End ℂ M) := by
  have inj : ∀ {a b : ℂ}, a • (1 : Module.End ℂ M) = b • (1 : Module.End ℂ M) → a = b :=
    fun h => smul_left_injective ℂ (one_ne_zero (α := Module.End ℂ M)) h
  choose b hb using hρ
  let β : Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ b
    (fun x y z => inj (by
      rw [add_smul, ← hb, ← hb, ← hb, map_add, add_lie, add_lie, map_add]; abel))
    (fun r x y => inj (by
      rw [smul_eq_mul, mul_smul, ← hb, ← hb, map_smul, smul_lie, smul_lie, map_smul, smul_sub]))
    (fun x y z => inj (by
      rw [add_smul, ← hb, ← hb, ← hb, map_add, lie_add, lie_add, map_add]; abel))
    (fun r x y => inj (by
      rw [smul_eq_mul, mul_smul, ← hb, ← hb, map_smul, lie_smul, lie_smul, map_smul, smul_sub]))
  have hβ : ∀ x y, ⁅ρ x, ρ y⁆ - ρ ⁅x, y⁆ = β x y • (1 : Module.End ℂ M) := hb
  have h0 : ∀ x, β x x = 0 := fun x => inj (by rw [← hβ, lie_self, lie_self, map_zero, zero_smul,
    sub_zero])
  have e : ∀ x y, ρ ⁅x, y⁆ = ⁅ρ x, ρ y⁆ - β x y • (1 : Module.End ℂ M) := fun x y => by
    rw [← hβ, sub_sub_cancel]
  have h1 : ∀ x y z, β x ⁅y, z⁆ = β ⁅x, y⁆ z + β y ⁅x, z⁆ := fun x y z => inj (by
    rw [add_smul, ← hβ, ← hβ, ← hβ, e y z, e x y, e x z, lie_sub, sub_lie, lie_sub, lie_smul_one,
      lie_smul_one, smul_one_lie, sub_zero, sub_zero, sub_zero, leibniz_lie x y z, map_add,
      leibniz_lie (ρ x) (ρ y) (ρ z)]
    abel)
  obtain ⟨q, hq, hu⟩ := cocycle_form h0 h1
  refine ⟨q, fun x y => by rw [hβ, hq], fun q' hq' => hu q' fun x y => inj ?_⟩
  rw [← hβ, hq']

/-- **Proposition 4.1**, last sentence, made precise: for a projective action `ρ` of the Witt
algebra on `M ≠ 0` there are exactly one number `c` and one linear form `f` on `Witt` such that
`L_n ↦ ρ(L_n) + f(L_n)`, `C ↦ 1` is a representation of the Virasoro algebra `Vir c` with the
bracket of the paper. The defect of this action is `(c/12)(m³ - m) δ_{m+n,0}` times the image of
`C`. -/
theorem projective_action {ρ : Witt →ₗ[ℂ] Module.End ℂ M} (hρ : IsProjectiveAction ρ) :
    ∃! q : ℂ × (Witt →ₗ[ℂ] ℂ), ∃ π : Vir q.1 →ₗ⁅ℂ⁆ Module.End ℂ M,
      (∀ x, π (iota q.1 x) = ρ x + q.2 x • (1 : Module.End ℂ M)) ∧ π (C q.1) = 1 := by
  refine (existsUnique_congr fun q => ?_).1 (projective_defect hρ)
  have h := extends_iff ρ q.2 q.1 1
  rw [one_smul, mul_one] at h
  exact h.symm

/-- The same with the usual normalization of the Virasoro algebra, `c = 1` in the printed bracket:
the number `c` is then the scalar by which `C` acts. -/
theorem projective_action_one {ρ : Witt →ₗ[ℂ] Module.End ℂ M} (hρ : IsProjectiveAction ρ) :
    ∃! q : ℂ × (Witt →ₗ[ℂ] ℂ), ∃ π : Vir 1 →ₗ⁅ℂ⁆ Module.End ℂ M,
      (∀ x, π (iota 1 x) = ρ x + q.2 x • (1 : Module.End ℂ M)) ∧
        π (C 1) = q.1 • (1 : Module.End ℂ M) := by
  refine (existsUnique_congr fun q => ?_).1 (projective_defect hρ)
  have h := extends_iff ρ q.2 1 q.1
  rw [one_mul] at h
  exact h.symm

/-- Conversely every representation of `Vir c` in which `C` acts by a scalar gives a projective
action of the Witt algebra. -/
theorem projective_of_vir {M : Type*} [AddCommGroup M] [Module ℂ M] {c d : ℂ}
    (π : Vir c →ₗ⁅ℂ⁆ Module.End ℂ M) (hC : π (C c) = d • (1 : Module.End ℂ M)) :
    IsProjectiveAction ((π : Vir c →ₗ[ℂ] Module.End ℂ M) ∘ₗ iota c) := by
  intro x y
  refine ⟨c * om x y * d, ?_⟩
  change ⁅π (iota c x), π (iota c y)⁆ - π (iota c ⁅x, y⁆) = _
  rw [← LieHom.map_lie, iota_lie, map_add, add_sub_cancel_left, map_smul, hC, smul_smul]

end ScalarResidue
