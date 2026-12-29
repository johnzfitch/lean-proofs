/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 6.21, the part that is group theory: an element of a group `G` fixes a point of `G/H`
exactly if it is conjugate to an element of `H`. So if every element of `G` is conjugate to an
element of a subgroup `T`, and `H` contains a conjugate of `T`, then every element of `G` fixes a
point of `G/H`.

For a compact connected Lie group `G` with a maximal torus `T` and a closed subgroup `H` of maximal
rank the two hypotheses are the two parts of the maximal torus theorem, which is not proved here.
For `G = F₄` the first hypothesis is `exists_torF`, and the statement is `exists_fixed_coset`.
-/
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Group

namespace AlbertPairChannels

variable {G : Type*} [Group G]

/-- **Proposition 6.21**, the last step of the proof: an element `g` of a group `G` fixes a point
of `G/H` exactly if it is conjugate to an element of `H`. -/
theorem exists_fixed_coset_iff (H : Subgroup G) (g : G) :
    (∃ x : G ⧸ H, g • x = x) ↔ ∃ c : G, c⁻¹ * g * c ∈ H := by
  have key : ∀ c : G, g • (c : G ⧸ H) = (c : G ⧸ H) ↔ c⁻¹ * g * c ∈ H := fun c => by
    change ((g * c : G) : G ⧸ H) = (c : G ⧸ H) ↔ _
    rw [QuotientGroup.eq, ← H.inv_mem_iff]
    have e : ((g * c)⁻¹ * c)⁻¹ = c⁻¹ * g * c := by group
    rw [e]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨c, (key c).1 hx⟩
  · rintro ⟨c, hc⟩
    exact ⟨(c : G ⧸ H), (key c).2 hc⟩

/-- **Proposition 6.21**, reduced to the maximal torus theorem: let every element of `G` be
conjugate to an element of the subgroup `T`, and let the subgroup `H` contain a conjugate of `T`.
Then every element of `G` fixes a point of `G/H`. -/
theorem exists_fixed_coset_of_conj (T H : Subgroup G) (hT : ∀ g : G, ∃ c : G, c⁻¹ * g * c ∈ T)
    (hH : ∃ a : G, ∀ t ∈ T, a * t * a⁻¹ ∈ H) (g : G) : ∃ x : G ⧸ H, g • x = x := by
  obtain ⟨c, hc⟩ := hT g
  obtain ⟨a, ha⟩ := hH
  refine (exists_fixed_coset_iff H g).2 ⟨c * a⁻¹, ?_⟩
  have e : (c * a⁻¹)⁻¹ * g * (c * a⁻¹) = a * (c⁻¹ * g * c) * a⁻¹ := by group
  rw [e]
  exact ha _ hc

end AlbertPairChannels
