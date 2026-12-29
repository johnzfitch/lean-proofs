/-
"The Weight-Four Datum", Section 2.1: the cubic norm `N` restricts on `V` to the unique
`F₄`-invariant cubic up to scale.

An automorphism makes an element diagonal, so an invariant cubic form is determined by its values
on the combinations of `1 - 3 E₀` and `1 - 3 E₁`. There the permutations of the three places, which
are automorphisms, leave one free number.
-/
import WeightFourDatum.Stabilizer

namespace WeightFourDatum

noncomputable section

open Albert

/-- The exchange of the places `0` and `1`. -/
def swp : F4 :=
  ⟨{ toFun := fun x => mk ![x.d 1, x.d 0, x.d 2] ![star (x.o 1), star (x.o 0), star (x.o 2)]
     map_add' := fun x y => by ext1 j <;> fin_cases j <;> simp
     map_smul' := fun r x => by ext1 j <;> fin_cases j <;> simp
     invFun := fun x => mk ![x.d 1, x.d 0, x.d 2] ![star (x.o 1), star (x.o 0), star (x.o 2)]
     left_inv := fun x => by ext1 j <;> fin_cases j <;> simp
     right_inv := fun x => by ext1 j <;> fin_cases j <;> simp }, fun x y => by
    change mk _ _ = mk _ _ * mk _ _
    ext1 j
    · fin_cases j <;> simp [mul_d, Oct.inner_star_star] <;> ring
    · fin_cases j <;> simp [mul_o, add_comm]⟩

/-- The cubic norm is invariant. -/
lemma norm3_onV (g : F4) (a : V) : norm3 (F4.onV g a : V) = norm3 (a : Albert) := by
  have h1 : ∀ x : Albert, tr (g.1 x) = tr x := fun x => F4.tr_map g x
  have h2 : ∀ x y : Albert, (inner ℝ (g.1 x) (g.1 y) : ℝ) = inner ℝ x y := fun x y => by
    rw [inner_eq_tr, inner_eq_tr, ← F4.map_mul, h1]
  rw [F4.coe_onV]
  simp only [norm3, ← F4.map_mul, h1, h2]

/-- Section 2.1: an `F₄`-invariant cubic form on `V`, given by a trilinear form `C`, is a multiple
of the cubic norm. -/
theorem cubic_unique (C : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h : ∀ (g : F4) a, C (F4.onV g a) (F4.onV g a) (F4.onV g a) = C a a a) :
    ∃ r : ℝ, ∀ a, C a a a = r * norm3 (a : Albert) := by
  -- the element `1 - 3 Eᵢ`
  let p : Fin 3 → V := fun i => ⟨1 - (3 : ℝ) • E i, by
    rw [LinearMap.mem_ker, map_sub, map_smul, tr_one, tr_apply, Fin.sum_univ_three]
    fin_cases i <;> simp⟩
  have hp : ∀ i, (p i : Albert) = 1 - (3 : ℝ) • E i := fun _ => rfl
  have g1 : ∀ g : F4, g.1 1 = 1 := fun g => by
    have h4 : ∀ x, g.1 1 * g.1 x = g.1 x := fun x => by rw [← F4.map_mul, one_mul]
    have h5 := h4 (g⁻¹.1 1)
    rwa [F4.apply_inv, mul_one] at h5
  have hr : ∀ i, F4.onV rot (p (i + 1)) = p i := fun i => Subtype.ext (by
    rw [F4.coe_onV, hp, hp, map_sub, map_smul, g1, rot_E])
  have hs : F4.onV swp (p 0) = p 1 ∧ F4.onV swp (p 1) = p 0 := by
    have e : swp.1 (E 0) = E 1 ∧ swp.1 (E 1) = E 0 := by
      constructor <;> change mk _ _ = _ <;> ext1 k <;> fin_cases k <;> simp
    constructor <;> refine Subtype.ext ?_
    · rw [F4.coe_onV, hp, hp, map_sub, map_smul, g1, e.1]
    · rw [F4.coe_onV, hp, hp, map_sub, map_smul, g1, e.2]
  have h01 : p 2 = -p 0 - p 1 := Subtype.ext (by
    change (p 2 : Albert) = -(p 0 : Albert) - p 1
    rw [hp, hp, hp, ← sum_E, Fin.sum_univ_three]; module)
  -- the values on the plane of `p 0`, `p 1`
  have c1 : C (p 0) (p 0) (p 0) = C (p 1) (p 1) (p 1) := by
    have := h rot (p (0 + 1)); rwa [hr] at this
  have c2 : C (p 1) (p 1) (p 1) = C (p 2) (p 2) (p 2) := by
    have := h rot (p (1 + 1)); rwa [hr] at this
  have c3 := h swp (p 0 + (2 : ℝ) • p 1)
  rw [map_add, map_smul, hs.1, hs.2] at c3
  rw [h01] at c2
  simp only [map_add, map_sub, map_neg, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul] at c2 c3
  refine ⟨-(2⁻¹ * C (p 0) (p 0) (p 0)), fun a => ?_⟩
  obtain ⟨g, hg, d, hd⟩ := exists_diag (a : Albert)
  let g' : F4 := ⟨LinearEquiv.ofBijective (g : Albert →ₗ[ℝ] Albert) ⟨hg.injective, hg.surjective⟩,
    hg.map_mul⟩
  have hd' : (F4.onV g' a : Albert) = diag d := hd
  rw [← h g', ← norm3_onV g', hd']
  have ht : d 0 + d 1 + d 2 = 0 := by
    have := (F4.onV g' a).2
    rwa [LinearMap.mem_ker, hd', tr_apply, Fin.sum_univ_three] at this
  have hb' : F4.onV g' a = (-(3⁻¹ * (2 * d 0 + d 1))) • p 0 + (-(3⁻¹ * (d 0 + 2 * d 1))) • p 1 :=
    Subtype.ext (by
      change (F4.onV g' a : Albert) = (-(3⁻¹ * (2 * d 0 + d 1))) • (p 0 : Albert) +
        (-(3⁻¹ * (d 0 + 2 * d 1))) • (p 1 : Albert)
      rw [hd', hp, hp]
      ext1 i <;> fin_cases i <;> simp <;> linarith)
  rw [hb', norm3_eq]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have hS1 : C (p 0) (p 0) (p 1) + C (p 0) (p 1) (p 0) + C (p 1) (p 0) (p 0) =
      -(3 / 2) * C (p 0) (p 0) (p 0) := by linarith
  have hS2 : C (p 0) (p 1) (p 1) + C (p 1) (p 0) (p 1) + C (p 1) (p 1) (p 0) =
      -(3 / 2) * C (p 0) (p 0) (p 0) := by linarith
  have h2 : d 2 = -d 0 - d 1 := by linarith
  simp only [diag_o, diag_d, inner_zero_right, mul_zero, Finset.sum_const_zero, sub_zero, add_zero,
    h2]
  linear_combination ((-(3⁻¹ * (2 * d 0 + d 1))) ^ 2 * (-(3⁻¹ * (d 0 + 2 * d 1)))) * hS1 +
    ((-(3⁻¹ * (2 * d 0 + d 1))) * (-(3⁻¹ * (d 0 + 2 * d 1))) ^ 2) * hS2 -
    (-(3⁻¹ * (d 0 + 2 * d 1))) ^ 3 * c1

end

end WeightFourDatum
