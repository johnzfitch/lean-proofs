/-
"Scoped Spectral Memory", Sections 3.1 and 6.1: the combined form of two projects of levels `N_A`
and `N_B` is modular of level `lcm(N_A, N_B)`. The paper cites this from "Mock Modular Forms and the
Geometry of Forgetting", Section 8.

The reason is that `Γ₀(N_A) ∩ Γ₀(N_B) = Γ₀(lcm(N_A, N_B))` (`Gamma0_lcm`). The statement about the
sum is given twice: for any family of additive maps `S γ` in the place of the slash action
(`combined_invariant`), which covers completed forms of half-integral weight with a common
multiplier, and for the modular forms of integral weight of Mathlib (`combinedForm`).

"Guaranteed only of level `lcm`" is made precise by `lcm_dvd_of_guaranteed`: for the bare
invariance no other group `Γ₀(N)` can be promised than those with `lcm(N_A, N_B) ∣ N`. The file
`LevelExact.lean` proves this for modular forms of weight `12`. That the actual level can be lower
is seen from the sum of `f` and `-f` (`combinedForm_neg`).
-/
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

namespace ScopedMemory

open CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups ModularForm

/-! ### The groups -/

/-- `Γ₀(M)` is contained in `Γ₀(N)` exactly if `N` divides `M`. -/
theorem Gamma0_le_iff {M N : ℕ} : Gamma0 M ≤ Gamma0 N ↔ N ∣ M := by
  constructor
  · intro h
    let γ : SL(2, ℤ) := ⟨!![1, 0; (M : ℤ), 1], by simp [Matrix.det_fin_two]⟩
    have h1 : γ ∈ Gamma0 M := Gamma0_mem.2 (by
      change (((M : ℤ) : ℤ) : ZMod M) = 0
      simp)
    have h2 : (((M : ℤ) : ℤ) : ZMod N) = 0 := Gamma0_mem.1 (h h1)
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    exact_mod_cast h2
  · intro h γ hγ
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
    exact (Int.natCast_dvd_natCast.2 h).trans hγ

/-- **`Γ₀(A) ∩ Γ₀(B) = Γ₀(lcm(A, B))`.** -/
theorem Gamma0_lcm (A B : ℕ) : Gamma0 (Nat.lcm A B) = Gamma0 A ⊓ Gamma0 B := by
  refine le_antisymm (le_inf (Gamma0_le_iff.2 (Nat.dvd_lcm_left A B))
    (Gamma0_le_iff.2 (Nat.dvd_lcm_right A B))) fun γ hγ => ?_
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hγ
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2 ⊢
  exact_mod_cast Int.natCast_dvd.2 (Nat.lcm_dvd (Int.natCast_dvd.1 h1) (Int.natCast_dvd.1 h2))

/-! ### Any slash action -/

/-- **The combined form has level `lcm(A, B)`**, for any action. `S γ` is the operator
`F ↦ F|γ` with the weight and the multiplier that the two forms share; only its additivity is used.
For a multiplier that is defined on `Γ₀(4)`, as in half-integral weight, `S γ` may be anything for
the other `γ`. If `f` is invariant under `Γ₀(A)` and `g` under `Γ₀(B)`, then `f + g` is invariant
under `Γ₀(lcm(A, B))`. -/
theorem combined_invariant {V : Type*} [AddCommGroup V] (S : SL(2, ℤ) → V →+ V) {A B : ℕ} {f g : V}
    (hf : ∀ γ ∈ Gamma0 A, S γ f = f) (hg : ∀ γ ∈ Gamma0 B, S γ g = g) :
    ∀ γ ∈ Gamma0 (Nat.lcm A B), S γ (f + g) = f + g := by
  intro γ hγ
  rw [Gamma0_lcm] at hγ
  rw [map_add, hf γ (Subgroup.mem_inf.1 hγ).1, hg γ (Subgroup.mem_inf.1 hγ).2]

/-- **No smaller level is guaranteed by the invariance alone.** If for every action from the right
on the functions on `SL(2, ℤ)`, and every two functions that are invariant under `Γ₀(A)` and under
`Γ₀(B)`, the sum is invariant under `Γ₀(N)`, then `lcm(A, B)` divides `N`. The example in the proof
consists of functions on the group, not of modular forms; for those see `exists_exact_level`. -/
theorem lcm_dvd_of_guaranteed {A B N : ℕ}
    (h : ∀ (S : SL(2, ℤ) → (SL(2, ℤ) → ℤ) →+ (SL(2, ℤ) → ℤ)), (∀ f, S 1 f = f) →
      (∀ γ γ' f, S (γ * γ') f = S γ' (S γ f)) → ∀ f g : SL(2, ℤ) → ℤ,
      (∀ γ ∈ Gamma0 A, S γ f = f) → (∀ γ ∈ Gamma0 B, S γ g = g) →
      ∀ γ ∈ Gamma0 N, S γ (f + g) = f + g) : Nat.lcm A B ∣ N := by
  classical
  let S : SL(2, ℤ) → (SL(2, ℤ) → ℤ) →+ (SL(2, ℤ) → ℤ) := fun γ =>
    { toFun := fun f x => f (γ * x), map_zero' := rfl, map_add' := fun _ _ => rfl }
  rw [← Gamma0_le_iff, Gamma0_lcm]
  intro γ hγ
  have key : ∀ (C : ℕ), ∀ γ ∈ Gamma0 C, S γ (fun x => if x ∈ Gamma0 C then 1 else 0) =
      fun x => if x ∈ Gamma0 C then 1 else 0 := fun C γ hγ => by
    funext x
    change (if γ * x ∈ Gamma0 C then (1 : ℤ) else 0) = _
    simp only [Subgroup.mul_mem_cancel_left _ hγ]
  have h1 := congrFun (h S (fun f => by funext x; exact congrArg f (one_mul x))
    (fun γ γ' f => by funext x; exact congrArg f (mul_assoc _ _ _)) _ _ (key A) (key B) γ hγ) 1
  change (if γ * 1 ∈ Gamma0 A then (1 : ℤ) else 0) + (if γ * 1 ∈ Gamma0 B then (1 : ℤ) else 0) =
    (if (1 : SL(2, ℤ)) ∈ Gamma0 A then (1 : ℤ) else 0) +
      (if (1 : SL(2, ℤ)) ∈ Gamma0 B then (1 : ℤ) else 0) at h1
  rw [mul_one, ite_eq_left (one_mem _), ite_eq_left (one_mem _)] at h1
  rw [Subgroup.mem_inf]
  by_cases hA : γ ∈ Gamma0 A <;> by_cases hB : γ ∈ Gamma0 B <;> simp_all

/-! ### Modular forms of integral weight -/

lemma mapGL_Gamma0_le {M N : ℕ} (h : N ∣ M) :
    (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) :=
  Subgroup.map_mono (Gamma0_le_iff.2 h)

/-- A modular form of level `N` is a modular form of every level `M` that `N` divides. -/
def raiseLevel {M N : ℕ} (h : N ∣ M) {k : ℤ} (f : ModularForm (Gamma0 N) k) :
    ModularForm (Gamma0 M) k where
  toFun := f
  slash_action_eq' γ hγ := f.slash_action_eq' γ (mapGL_Gamma0_le h hγ)
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' (hc.mono (mapGL_Gamma0_le h))

/-- **The combined form of two modular forms** of weight `k ∈ ℤ` and levels `A` and `B` is a
modular form of weight `k` and level `lcm(A, B)` (Sections 3.1 and 6.1). -/
def combinedForm {A B : ℕ} {k : ℤ} (f : ModularForm (Gamma0 A) k) (g : ModularForm (Gamma0 B) k) :
    ModularForm (Gamma0 (Nat.lcm A B)) k :=
  raiseLevel (Nat.dvd_lcm_left A B) f + raiseLevel (Nat.dvd_lcm_right A B) g

/-- The combined form is the sum of the two functions. -/
theorem combinedForm_apply {A B : ℕ} {k : ℤ} (f : ModularForm (Gamma0 A) k)
    (g : ModularForm (Gamma0 B) k) (τ : ℍ) : combinedForm f g τ = f τ + g τ := rfl

/-- **The actual level can be lower.** The combined form of `f` and `-f` is zero, so it is invariant
under all of `SL(2, ℤ)`, whatever the level of `f` is. -/
theorem combinedForm_neg {A : ℕ} {k : ℤ} (f : ModularForm (Gamma0 A) k) :
    combinedForm f (-f) = 0 := by
  ext τ
  rw [combinedForm_apply]
  simp

end ScopedMemory
