/-
"Albert 27", formula (7) and Proposition 5.6: computations in coordinates.

The cubic form `N` of the unitization is the determinant
`abc - a|x₁|² - b|x₂|² - c|x₃|² + 2 Re(x₁x₂x₃)` of hermitian `3 × 3` matrices. This is proved for a
model over any symmetric composition, in which `Re(x₁x₂x₃)` is `n(P(x₁,x₂), x₃)` with
`P(x,y) = conj(xy)`, and then for the matrices `Herm3` over the octonions.

For `u = (x)₁₂ + (y)₁₃` the square is `|x|²(e₁+e₂) + |y|²(e₁+e₃) + (x̄y)₂₃`, which gives the Hopf
quadratic `H_p(u) = (|x|² - |y|², 2x̄y)`. It maps the unit sphere of `𝔸²` onto the unit sphere of
`ℝ ⊕ 𝔸`, and the fibre over a point other than `(-1, 0)` is carried by `(x,y) ↦ x` one to one onto
a sphere of `𝔸`.
-/
import Albert27.PeirceAt

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)

section Model

variable {k C : Type*} [Field k] [CharZero k] [AddCommGroup C] [Module k C] (S : SymComp k C)

/-- The hermitian matrix with diagonal `a, b, c` and rows `(a, x₃, x̄₂)`, `(x̄₃, b, x₁)`,
`(x₂, x̄₁, c)`, in the unitization of the model. -/
def matJ (a b c : k) (x₁ x₂ x₃ : C) : (hermModel S).J :=
  ⟨3⁻¹ * (a + b + c), (a - 3⁻¹ * (a + b + c), b - 3⁻¹ * (a + b + c), x₁, x₂, x₃)⟩

/-- Every element of `J` is a hermitian matrix. -/
lemma exists_matJ (z : (hermModel S).J) : ∃ a b c x₁ x₂ x₃, z = matJ S a b c x₁ x₂ x₃ := by
  obtain ⟨r, a, b, x₁, x₂, x₃⟩ := z
  refine ⟨r + a, r + b, r - a - b, x₁, x₂, x₃, ?_⟩
  rw [matJ]
  have h : (3 : k)⁻¹ * (r + a + (r + b) + (r - a - b)) = r := by ring
  rw [h]
  congr 2
  · ring
  · congr 1; ring

/-- Formula (7) for the trace. -/
theorem tr_matJ (a b c : k) (x₁ x₂ x₃ : C) :
    (hermModel S).tr (matJ S a b c x₁ x₂ x₃) = a + b + c := by
  rw [tr_apply, matJ]; field_simp

/-- Formula (7) for the norm: `N` is the determinant. -/
theorem norm_matJ (a b c : k) (x₁ x₂ x₃ : C) :
    (hermModel S).norm (matJ S a b c x₁ x₂ x₃) =
      a * b * c - a * S.n x₁ x₁ - b * S.n x₂ x₂ - c * S.n x₃ x₃ + 2 * S.n (S.P x₁ x₂) x₃ := by
  have h1 : S.n (S.P x₂ x₃) x₁ = S.n (S.P x₁ x₂) x₃ := by rw [S.symm, ← S.cyc]
  have h2 : S.n (S.P x₃ x₁) x₂ = S.n (S.P x₁ x₂) x₃ := by rw [S.cyc, S.symm]
  have hB : ∀ x y, (hermModel S).B x y = hermForm S x y := fun _ _ => rfl
  have hm : ∀ x y, (hermModel S).mul x y = hermMul S x y := fun _ _ => rfl
  simp only [EiconalAlgebra.norm, matJ, MetricAlgebra.C, MetricAlgebra.c, hB, hm, hermMul_apply,
    hermForm_apply, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, h1, h2]
  field_simp
  ring

end Model

/-! ### The octonions -/

section Oct

/-- The real part of an octonion. -/
noncomputable def octRe (x : Oct ℝ) : ℝ := Oct.form ℝ x 1

lemma oct_form_star (x y : Oct ℝ) : Oct.form ℝ (star x) (star y) = Oct.form ℝ x y := by
  have h := Oct.form_cyc x 1 (star y)
  rwa [Oct.mul_one', Oct.one_mul', Oct.star_star'] at h

lemma octRe_mul (x y : Oct ℝ) : octRe (x * y) = Oct.form ℝ (star x) y := by
  have h := Oct.form_cyc x y 1
  rw [Oct.mul_one', ← oct_form_star x, Oct.star_star'] at h
  rw [← h, octRe, ← oct_form_star (x * y) 1, Oct.star_one']

/-- `Re((x₁x₂)x₃) = Re(x₁(x₂x₃))`. -/
lemma octRe_assoc (x y z : Oct ℝ) : octRe (x * y * z) = octRe (x * (y * z)) := by
  rw [octRe_mul, octRe_mul, Oct.form_cyc, ← oct_form_star x, Oct.star_star']

/-- Formula (7) for `H₃(𝕆)`: under the isomorphism of `carrierO.J` with the hermitian matrices over
the octonions, `tr` is the trace and the cubic form `N` is
`abc - a|x₁|² - b|x₂|² - c|x₃|² + 2 Re(x₁x₂x₃)`. -/
theorem norm_herm3 (a b c : ℝ) (x₁ x₂ x₃ : Oct ℝ) (z : carrierO.J)
    (hz : (albertModelEquiv ℝ).toLinearEquiv z = Herm3.of a b c x₁ x₂ x₃) :
    carrierO.tr z = a + b + c ∧
    carrierO.norm z = a * b * c - a * Oct.form ℝ x₁ x₁ - b * Oct.form ℝ x₂ x₂ -
      c * Oct.form ℝ x₃ x₃ + 2 * octRe (x₁ * x₂ * x₃) := by
  have h : z = matJ (compEight ℝ) a b c x₁ x₂ x₃ := by
    refine (albertModelEquiv ℝ).toLinearEquiv.injective (hz.trans ?_)
    change _ = Herm3.of _ _ _ _ _ _
    simp only [matJ]
    congr 1 <;> ring
  rw [h, octRe_mul]
  exact ⟨tr_matJ _ _ _ _ _ _ _, norm_matJ _ _ _ _ _ _ _⟩

end Oct

/-! ### Proposition 5.6 -/

section Hopf

variable {C : Type*} [AddCommGroup C] [Module ℝ C] (S : SymComp ℝ C)

/-- The Hopf quadratic in the coordinates of a symmetric composition. The second argument is the
entry of the matrix at the place `(3,1)`, the conjugate of the paper's `y`. -/
noncomputable def hopf (x y : C) : ℝ × C := (S.n x x - S.n y y, (2 : ℝ) • S.P y x)

lemma comp_norm (x y : C) : S.n (S.P x y) (S.P x y) = S.n x x * S.n y y := by
  rw [S.cyc, S.right, map_smul, smul_eq_mul, mul_comm]

/-- `(|x|² - |y|²)² + |2x̄y|² = (|x|² + |y|²)²`. -/
theorem hopf_norm (x y : C) :
    (hopf S x y).1 ^ 2 + S.n (hopf S x y).2 (hopf S x y).2 = (S.n x x + S.n y y) ^ 2 := by
  simp only [hopf, map_smul, LinearMap.smul_apply, smul_eq_mul, comp_norm]
  ring

/-- The Hopf quadratic maps the unit sphere onto the unit sphere. The fibre over a point `(r, z)`
with `r ≠ -1` is in bijection, by `(x, y) ↦ x`, with the sphere of radius `√((1+r)/2)`; the fibre
over `(-1, 0)` consists of the points `(0, y)` with `|y| = 1`. -/
theorem hopf_sphere (hp : ∀ x, x ≠ 0 → 0 < S.n x x) [Nontrivial C] (r : ℝ) (z : C)
    (h : r ^ 2 + S.n z z = 1) :
    (∃ x y, S.n x x + S.n y y = 1 ∧ hopf S x y = (r, z)) ∧
    (r ≠ -1 → Set.BijOn Prod.fst
      {t : C × C | S.n t.1 t.1 + S.n t.2 t.2 = 1 ∧ hopf S t.1 t.2 = (r, z)}
      {x | S.n x x = (1 + r) / 2}) ∧
    (r = -1 → {t : C × C | S.n t.1 t.1 + S.n t.2 t.2 = 1 ∧ hopf S t.1 t.2 = (r, z)} =
      {t | t.1 = 0 ∧ S.n t.2 t.2 = 1}) := by
  have h0 : ∀ x, 0 ≤ S.n x x := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hp x hx).le
  have hz0 : ∀ x, S.n x x = 0 → x = 0 := fun x hx => by
    by_contra h1; exact (hp x h1).ne' hx
  have hr : r ^ 2 ≤ 1 := by linarith [h0 z]
  have hr1 : -1 ≤ r := by nlinarith
  obtain ⟨e, he⟩ := exists_ne (0 : C)
  -- a vector of given length
  have hv : ∀ s : ℝ, 0 ≤ s → ∃ x, S.n x x = s := fun s hs => by
    refine ⟨√(s / S.n e e) • e, ?_⟩
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, Real.mul_self_sqrt (div_nonneg hs (hp e he).le),
      div_mul_cancel₀ _ (hp e he).ne']
  have key : r ≠ -1 → Set.BijOn Prod.fst
      {t : C × C | S.n t.1 t.1 + S.n t.2 t.2 = 1 ∧ hopf S t.1 t.2 = (r, z)}
      {x | S.n x x = (1 + r) / 2} := by
    intro hr2
    have hr3 : 0 < 1 + r := by
      rcases lt_or_eq_of_le hr1 with h1 | h1
      · linarith
      · exact absurd h1.symm hr2
    refine ⟨fun t ht => ?_, fun t ht t' ht' htt => ?_, fun x hx => ?_⟩
    · have h1 := congrArg Prod.fst ht.2
      change S.n t.1 t.1 - S.n t.2 t.2 = r at h1
      change S.n t.1 t.1 = (1 + r) / 2
      linarith [ht.1]
    · refine Prod.ext htt ?_
      have h1 := congrArg Prod.fst ht.2
      change S.n t.1 t.1 - S.n t.2 t.2 = r at h1
      have h3 : S.n t.1 t.1 ≠ 0 := by linarith [ht.1]
      have h2 : (2 : ℝ) • S.P t.2 t.1 = (2 : ℝ) • S.P t'.2 t'.1 :=
        (congrArg Prod.snd ht.2).trans (congrArg Prod.snd ht'.2).symm
      have h4 := smul_right_injective C (two_ne_zero : (2 : ℝ) ≠ 0) h2
      have h5 := congrArg (S.P t.1) h4
      have htt : t.1 = t'.1 := htt
      rw [← htt, S.right, S.right] at h5
      exact smul_right_injective C h3 h5
    · have hx : S.n x x = (1 + r) / 2 := hx
      have hx1 : S.n x x ≠ 0 := by rw [hx]; positivity
      have h1 : S.n ((1 + r)⁻¹ • S.P x z) ((1 + r)⁻¹ • S.P x z) = (1 - r) / 2 := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, comp_norm, hx]
        have : S.n z z = (1 - r) * (1 + r) := by linear_combination h
        rw [this]; field_simp
      refine ⟨(x, (1 + r)⁻¹ • S.P x z), ⟨?_, Prod.ext ?_ ?_⟩, rfl⟩
      · change S.n x x + S.n _ _ = 1
        rw [h1, hx]; ring
      · change S.n x x - S.n _ _ = r
        rw [h1, hx]; ring
      · change (2 : ℝ) • S.P ((1 + r)⁻¹ • S.P x z) x = z
        rw [map_smul, LinearMap.smul_apply, S.left, hx, smul_smul, smul_smul]
        have : 2 * (1 + r)⁻¹ * ((1 + r) / 2) = 1 := by field_simp
        rw [this, one_smul]
  have key2 : r = -1 →
      {t : C × C | S.n t.1 t.1 + S.n t.2 t.2 = 1 ∧ hopf S t.1 t.2 = (r, z)} =
        {t | t.1 = 0 ∧ S.n t.2 t.2 = 1} := by
    rintro rfl
    have hz : z = 0 := hz0 z (by linarith)
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := congrArg Prod.fst h2
      change S.n t.1 t.1 - S.n t.2 t.2 = -1 at h3
      exact ⟨hz0 _ (by linarith), by linarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [h1, h2]; simp, Prod.ext ?_ ?_⟩
      · change S.n t.1 t.1 - S.n t.2 t.2 = -1
        rw [h1, h2]; simp
      · change (2 : ℝ) • S.P t.2 t.1 = z
        rw [h1, hz]; simp
  refine ⟨?_, key, key2⟩
  by_cases hr2 : r = -1
  · obtain ⟨y, hy⟩ := hv 1 zero_le_one
    have h1 : ((0, y) : C × C) ∈ {t : C × C | t.1 = 0 ∧ S.n t.2 t.2 = 1} := ⟨rfl, hy⟩
    rw [← key2 hr2] at h1
    exact ⟨0, y, h1.1, h1.2⟩
  · obtain ⟨x, hx⟩ := hv ((1 + r) / 2) (by linarith)
    obtain ⟨t, ht, -⟩ := (key hr2).surjOn hx
    exact ⟨t.1, t.2, ht.1, ht.2⟩

/-- The square of `u = (x)₁₂ + (y)₁₃` in the model, resolved as in Proposition 5.2: its
`V₀(e₁) ∩ V`-component is `½(|x|² - |y|²)(e₂ - e₃) + (P(y,x))₂₃`, so that twice its coordinates are
the Hopf quadratic. -/
theorem hopf_component (x y : C) :
    IsIdem (hermModel S) (2, -1, 0, 0, 0) ∧
    matJ S 1 0 0 0 0 0 = idemOf (hermModel S) (2, -1, 0, 0, 0) ∧
    matJ S 0 0 0 0 y x * matJ S 0 0 0 0 y x =
      matJ S (S.n x x + S.n y y) (S.n x x) (S.n y y) (S.P y x) 0 0 ∧
    negProj (hermModel S) (2, -1, 0, 0, 0) (matJ S 0 0 0 0 y x * matJ S 0 0 0 0 y x).im =
      (matJ S 0 (2⁻¹ * (hopf S x y).1) (-(2⁻¹ * (hopf S x y).1))
        ((2⁻¹ : ℝ) • (hopf S x y).2) 0 0).im := by
  have hw : IsIdem (hermModel S) (2, -1, 0, 0, 0) := by
    refine ⟨fun h => two_ne_zero (congrArg Prod.fst h), ?_⟩
    change hermMul S _ _ = _
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · simp [hermMul_apply, hermForm_apply]; norm_num
    · simp [hermMul_apply, hermForm_apply]; norm_num
    all_goals simp [hermMul_apply]
  have h3 : matJ S 0 0 0 0 y x * matJ S 0 0 0 0 y x =
      matJ S (S.n x x + S.n y y) (S.n x x) (S.n y y) (S.P y x) 0 0 := by
    have hm : ∀ u, (hermModel S).mul u u = hermMul S u u := fun _ => rfl
    have hB : ∀ u, (hermModel S).B u u = hermForm S u u := fun _ => rfl
    refine J.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;>
      simp only [matJ, J.mul_re, J.mul_im, hm, hB, hermMul_apply, hermForm_apply, Prod.fst_add,
        Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_zero, LinearMap.zero_apply, smul_eq_mul]
    · ring
    · ring
    · ring
    all_goals simp
    module
  refine ⟨hw, ?_, h3, ?_⟩
  · refine J.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;>
      norm_num [matJ, idemOf]
  · rw [h3]
    have hm : ∀ u v, (hermModel S).L u v = hermMul S u v := fun _ _ => rfl
    have hB : ∀ u v, (hermModel S).B u v = hermForm S u v := fun _ _ => rfl
    simp only [negProj, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.smulRight_apply, Module.End.one_apply, hm, hB]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
      simp only [matJ, hopf, hermMul_apply, hermForm_apply, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, map_zero, LinearMap.zero_apply,
        smul_eq_mul, smul_zero, sub_zero, add_zero, zero_add]
    · ring
    · ring
    all_goals module

end Hopf

/-- Proposition 5.6 (the Hopf quadratic) for the octonions, in terms of hermitian matrices. Let
`u = (x)₁₂ + (y)₁₃`. Then `u∘u = |x|²(e₁+e₂) + |y|²(e₁+e₃) + (x̄y)₂₃`; this is the sum of the
multiple `½(|x|²+|y|²)` of `1 + e₁` and of
`½(|x|²-|y|²)(e₂-e₃) + (x̄y)₂₃`, whose coordinates are half of `H(u) = (|x|²-|y|², 2x̄y)`; and
`(|x|²-|y|²)² + |2x̄y|² = (|x|²+|y|²)²`. -/
theorem hopf_quadratic (x y : Oct ℝ) :
    Herm3.of 0 0 0 0 (star y) x * Herm3.of 0 0 0 0 (star y) x =
      Herm3.of (Oct.form ℝ x x + Oct.form ℝ y y) (Oct.form ℝ x x) (Oct.form ℝ y y)
        (star x * y) 0 0 ∧
    Herm3.of (Oct.form ℝ x x + Oct.form ℝ y y) (Oct.form ℝ x x) (Oct.form ℝ y y)
        (star x * y) 0 0 =
      (2⁻¹ * (Oct.form ℝ x x + Oct.form ℝ y y)) • Herm3.of 2 1 1 0 0 0 +
      Herm3.of 0 (2⁻¹ * (Oct.form ℝ x x - Oct.form ℝ y y))
        (-(2⁻¹ * (Oct.form ℝ x x - Oct.form ℝ y y))) (star x * y) 0 0 ∧
    (Oct.form ℝ x x - Oct.form ℝ y y) ^ 2 +
        Oct.form ℝ ((2 : ℝ) • (star x * y)) ((2 : ℝ) • (star x * y)) =
      (Oct.form ℝ x x + Oct.form ℝ y y) ^ 2 := by
  have hs : star (star y * x) = star x * y := by rw [Oct.star_mul', Oct.star_star']
  refine ⟨?_, ?_, ?_⟩
  · rw [Herm3.of_mul_of]
    simp only [map_zero, mul_zero, zero_mul, zero_add, add_zero, smul_zero, star_zero,
      zero_smul, oct_form_star, hs]
    congr 1
    · ring
    · module
  · rw [Herm3.smul_of, Herm3.of_add]
    congr 1
    · ring
    · ring
    · ring
    · simp
    · simp
    · simp
  · have h := hopf_norm (compEight ℝ) x (star y)
    simp only [hopf, compEight_P, hs] at h
    rw [show (compEight ℝ).n = Oct.form ℝ from rfl, oct_form_star] at h
    exact h

/-- Proposition 5.6, second part, for the octonions: `H(x,y) = (|x|²-|y|², 2x̄y)` maps the unit
sphere `S¹⁵` of `𝕆²` onto the unit sphere `S⁸` of `ℝ ⊕ 𝕆`. The same holds over `ℝ`, `ℂ`, `ℍ` by
`hopf_sphere`. -/
theorem hopf_surjective (r : ℝ) (z : Oct ℝ) (h : r ^ 2 + Oct.form ℝ z z = 1) :
    ∃ x y : Oct ℝ, Oct.form ℝ x x + Oct.form ℝ y y = 1 ∧
      (Oct.form ℝ x x - Oct.form ℝ y y, (2 : ℝ) • (star x * y)) = (r, z) := by
  obtain ⟨x, y, h1, h2⟩ := (hopf_sphere (compEight ℝ) octForm_pos r z h).1
  refine ⟨x, star y, ?_, ?_⟩
  · rw [oct_form_star]; exact h1
  · rw [← h2, oct_form_star, hopf, compEight_P, Oct.star_mul']; rfl

end Albert27
