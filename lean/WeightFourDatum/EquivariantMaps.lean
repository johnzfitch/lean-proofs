/-
"The Weight-Four Datum", tools for Lemma 4.1: equivariant maps from `V`, `𝔣₄`, `Sym²V` and `Λ²V`.

Let `F₄` act on a normed space `R` such that the Casimir operator `C₂` is a scalar `l` on `R`
(`HasCasimir`). An equivariant map commutes with `C₂`, so it is zero if `l` is not a value of `C₂`
on the source. The values are `0` on the trivial module, `12` on `V`, `18` on `𝔣₄`, `0`, `12`, `26`
on `Sym²V` (`HasCasimir.hom_sym`) and `18`, `24` on `Λ²V` (`HasCasimir.hom_alt`). For the last two
no decomposition of `V ⊗ V` is used. For a symmetric bilinear `β` on `V` whose two contractions
`∑ β(vᵢ, vᵢ)` and `∑ β(vᵢ, vᵢ * c)` are zero one computes `∑_C β(T_C a, T_C b) = -β(a, b)`
(`sum_sym`), from the formula for `D_{a,b}` and the polarization of `x * (x * x) = ⅙ ‖x‖² x`. For an
alternating `β` with `∑ β(vᵢ, Z vᵢ) = 0` for all `Z` in `𝔣₄` the sum is zero (`sum_antisymm`).
-/
import WeightFourDatum.Irreducible
import WeightFourDatum.GroupHom
import WeightFourDatum.Symmetric
import WeightFourDatum.Identities

namespace WeightFourDatum

noncomputable section

open Albert NormedSpace
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Sums over an orthonormal basis -/

section Basis

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup M] [Module ℝ M]
  {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)

/-- `∑ B(vᵢ, F vᵢ) = ∑ B(G vᵢ, vᵢ)` if `G` is the adjoint of `F`. -/
lemma sum_adj (B : E →ₗ[ℝ] E →ₗ[ℝ] M) {F G : E →ₗ[ℝ] E}
    (h : ∀ x y, (inner ℝ (F x) y : ℝ) = inner ℝ x (G y)) :
    ∑ i, B (v i) (F (v i)) = ∑ i, B (G (v i)) (v i) := by
  have h1 : ∀ i, B (v i) (F (v i)) = ∑ j, (inner ℝ (v j) (F (v i)) : ℝ) • B (v i) (v j) :=
    fun i => by
      conv_lhs => rw [← v.sum_repr' (F (v i)), map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have h2 : ∀ j, B (G (v j)) (v j) = ∑ i, (inner ℝ (v j) (F (v i)) : ℝ) • B (v i) (v j) :=
    fun j => by
      conv_lhs => rw [← v.sum_repr' (G (v j)), map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_smul, LinearMap.smul_apply, ← h, real_inner_comm]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_comm]

/-- `∑ (B(Z vᵢ, vᵢ) + B(vᵢ, Z vᵢ)) = 0` for a skew `Z`. -/
lemma sum_skew_bil (B : E →ₗ[ℝ] E →ₗ[ℝ] M) {Z : E →ₗ[ℝ] E}
    (h : ∀ x y, (inner ℝ (Z x) y : ℝ) = -inner ℝ x (Z y)) :
    ∑ i, B (Z (v i)) (v i) + ∑ i, B (v i) (Z (v i)) = 0 := by
  rw [sum_adj v B (G := -Z) fun x y => by rw [h, LinearMap.neg_apply, inner_neg_right]]
  simp

/-- `∑ B(vᵢ, vᵢ)` does not depend on the orthonormal basis. -/
lemma sum_basis {κ : Type*} [Fintype κ] (v' : OrthonormalBasis κ ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] M) :
    ∑ i, B (v i) (v i) = ∑ j, B (v' j) (v' j) := by
  have h1 : ∀ i, B (v i) (v i) = ∑ j, (inner ℝ (v' j) (v i) : ℝ) • B (v i) (v' j) := fun i => by
    have h := congrArg (B (v i)) (v'.sum_repr' (v i))
    rw [map_sum] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have h2 : ∀ j, B (v' j) (v' j) = ∑ i, (inner ℝ (v' j) (v i) : ℝ) • B (v i) (v' j) := fun j => by
    have h := congrArg (fun x => B x (v' j)) (v.sum_repr' (v' j))
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_comm]

end Basis

/-! ### The product `a * b = (a ∘ b)°` on `V` -/

/-- The product `a * b = (a ∘ b)°` as a bilinear map on `V`. -/
def starV : V →ₗ[ℝ] V →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (fun a b => traceless ((a : Albert) * b))
    (fun a b c => by rw [Submodule.coe_add, add_mul, map_add])
    (fun r a b => by rw [Submodule.coe_smul, smul_mul_assoc, map_smul])
    (fun a b c => by rw [Submodule.coe_add, mul_add, map_add])
    (fun r a b => by rw [Submodule.coe_smul, mul_smul_comm, map_smul])

lemma coe_starV (a b : V) : (starV a b : Albert) = star0 a b := rfl

lemma starV_comm (a b : V) : starV a b = starV b a :=
  Subtype.ext (by rw [coe_starV, coe_starV, star0, star0, mul_comm (a : Albert)])

lemma inner_starV (a b c : V) :
    (inner ℝ (starV a b) c : ℝ) = inner ℝ ((a : Albert) * b) (c : Albert) := by
  change (inner ℝ (star0 a b) (c : Albert) : ℝ) = _
  rw [star0, inner_sub_left, real_inner_smul_left, inner_one, c.2, mul_zero, sub_zero]

/-- Multiplication by `a` is self-adjoint. -/
lemma starV_symm (a b c : V) : (inner ℝ (starV a b) c : ℝ) = inner ℝ b (starV a c) := by
  rw [inner_starV, real_inner_comm (starV a c) b, inner_starV, inner_mul, real_inner_comm]

lemma dd_starV (a b c : V) : dd (a : Albert) (starV b c) = dd (a : Albert) ((b : Albert) * c) :=
  dd_traceless_right _ _

lemma act_starV (Z : f4) (a b : V) :
    act Z (starV a b : Albert) = starV (act Z a) b + starV a (act Z b) := by
  have h1 : ∀ x : Albert, act Z (traceless x : Albert) = act Z x := fun x =>
    Subtype.ext (ev_traceless Z x)
  change act Z (traceless ((a : Albert) * b) : Albert) =
    traceless ((act Z a : Albert) * b) + traceless ((a : Albert) * (act Z b : Albert))
  rw [h1, ← map_add, coe_act, coe_act, ← ev_mul]
  refine Subtype.ext ?_
  rw [coe_traceless, tr_ev, mul_zero, zero_smul, sub_zero, coe_act]

lemma onV_starV (g : F4) (a b : V) : F4.onV g (starV a b) = starV (F4.onV g a) (F4.onV g b) := by
  have h1 : g.1 1 = 1 := by
    have h4 : ∀ x, g.1 1 * g.1 x = g.1 x := fun x => by rw [← F4.map_mul, one_mul]
    have h5 := h4 (g⁻¹.1 1)
    rwa [F4.apply_inv, mul_one] at h5
  refine Subtype.ext ?_
  rw [F4.coe_onV, coe_starV, coe_starV, F4.coe_onV, F4.coe_onV, star0, star0, map_sub, map_smul,
    h1, ← F4.map_mul, F4.tr_map]

lemma starV_polar (a b c : V) : starV a (starV b c) + starV b (starV c a) + starV c (starV a b) =
    (6⁻¹ : ℝ) • ((inner ℝ a b : ℝ) • c + (inner ℝ b c : ℝ) • a + (inner ℝ c a : ℝ) • b) :=
  Subtype.ext (star0_polar a b c)

/-- `D_{a,x} b = a * (x * b) - x * (a * b) + ⅓ (⟨x, b⟩ a - ⟨a, b⟩ x)`. -/
lemma act_dd_starV (a x b : V) : act (dd (a : Albert) x) b = starV a (starV x b) -
    starV x (starV a b) + (3⁻¹ : ℝ) • ((inner ℝ x b : ℝ) • a - (inner ℝ a b : ℝ) • x) := by
  refine ext_inner_right ℝ fun d => ?_
  have h := curvature_form a x b d
  change (inner ℝ (ev (dd (a : Albert) x) b) (d : Albert) : ℝ) = _
  rw [h, inner_add_left, inner_sub_left, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, starV_symm a (starV x b) d,
    starV_symm x (starV a b) d, real_inner_comm (starV a d) (starV x b),
    real_inner_comm (starV x d) (starV a b)]
  rfl

section V

variable {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ V)

/-- `∑ vᵢ * vᵢ = 0`. -/
lemma sum_starV : ∑ i, starV (v i) (v i) = 0 := by
  refine ext_inner_right ℝ fun y => ?_
  rw [sum_inner, inner_zero_left, ← cubic_trace v y]
  exact Finset.sum_congr rfl fun i _ => inner_starV _ _ _

/-- `∑ vᵢ * (vᵢ * c) = 7/3 c`. -/
lemma sum_starV_starV (c : V) : ∑ i, starV (v i) (starV (v i) c) = (7 / 3 : ℝ) • c := by
  have h1 : ∀ i, (2 : ℝ) • starV (v i) (starV (v i) c) + starV c (starV (v i) (v i)) =
      (6⁻¹ : ℝ) • (c + (2 : ℝ) • ((inner ℝ (v i) c : ℝ) • v i)) := fun i => by
    have h := starV_polar (v i) (v i) c
    rw [starV_comm c (v i), real_inner_self_eq_norm_sq, v.norm_eq_one, real_inner_comm (v i) c] at h
    linear_combination (norm := module) h
  have h2 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => h1 i
  have h3 : Fintype.card ι = 26 := by
    rw [← finrank_V, Module.finrank_eq_card_basis v.toBasis]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, Finset.sum_add_distrib,
    ← Finset.smul_sum, v.sum_repr' c, Finset.sum_const, Finset.card_univ, h3, ← map_sum, sum_starV,
    map_zero, add_zero, ← Nat.cast_smul_eq_nsmul ℝ] at h2
  linear_combination (norm := (push_cast; module)) (2⁻¹ : ℝ) • h2

variable {κ : Type*} [Fintype κ] (t : OrthonormalBasis κ ℝ f4)

lemma sum_inner_smul_act (x a b : V) :
    ∑ c, (inner ℝ x (act (t c) a) : ℝ) • act (t c) b = (-2 : ℝ) • act (dd (a : Albert) x) b := by
  refine ext_inner_left ℝ fun z => ?_
  have h := sum_inner_ev_mul t (x : Albert) a z b
  have h2 : (inner ℝ (dd (x : Albert) a) (dd (z : Albert) b) : ℝ) =
      -(2⁻¹ * inner ℝ z (act (dd (a : Albert) x) b)) := by
    rw [real_inner_comm, inner_dd, dd_swap (x : Albert) a, map_neg, LinearMap.neg_apply,
      inner_neg_right, mul_neg, neg_neg]
    rfl
  rw [h2] at h
  rw [inner_sum, real_inner_smul_right]
  refine (Finset.sum_congr rfl fun c _ => real_inner_smul_right _ _ _).trans (h.trans ?_)
  ring

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- `∑_C β(T_C a, T_C b) = -2 ∑ᵢ β(vᵢ, D_{a,vᵢ} b)` for a bilinear `β`. -/
lemma sum_bil (β : V →ₗ[ℝ] V →ₗ[ℝ] M) (a b : V) : ∑ c, β (act (t c) a) (act (t c) b) =
    (-2 : ℝ) • ∑ i, β (v i) (act (dd (a : Albert) (v i)) b) := by
  have h1 : ∀ c, β (act (t c) a) (act (t c) b) =
      ∑ i, β (v i) ((inner ℝ (v i) (act (t c) a) : ℝ) • act (t c) b) := fun c => by
    conv_lhs => rw [← v.sum_repr' (act (t c) a), map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, LinearMap.smul_apply]
  rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_comm, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← map_sum, sum_inner_smul_act, map_smul]

/-- `∑_C β(T_C a, T_C b) = -β(a, b)` for a symmetric bilinear `β` whose contractions are zero. -/
lemma sum_sym (β : V →ₗ[ℝ] V →ₗ[ℝ] M) (hβ : ∀ a b, β a b = β b a) (h0 : ∑ i, β (v i) (v i) = 0)
    (h1 : ∀ c, ∑ i, β (v i) (starV (v i) c) = 0) (a b : V) :
    ∑ c, β (act (t c) a) (act (t c) b) = -β a b := by
  have hx : ∀ y, ∑ i, (inner ℝ (v i) y : ℝ) • v i = y := v.sum_repr'
  -- the sum `γ(a, b) = ∑ β(vᵢ, a * (vᵢ * b))` is symmetric
  have h2 : ∀ a b, ∑ i, β (v i) (starV a (starV (v i) b)) =
      ∑ i, β (v i) (starV b (starV (v i) a)) := fun a b => by
    have h := sum_adj v β (F := starV a ∘ₗ starV b) (G := starV b ∘ₗ starV a) fun x y => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, starV_symm, starV_symm]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      (h.trans (Finset.sum_congr rfl fun i _ => ?_))
    · rw [LinearMap.comp_apply, starV_comm b]
    · rw [LinearMap.comp_apply, hβ, starV_comm a]
  have h3 : ∀ a b : V, ∑ i, (inner ℝ (v i) b : ℝ) • β (v i) a = β a b := fun a b => by
    rw [hβ a b]
    conv_rhs => rw [← hx b, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearMap.smul_apply]
  have h4 : (2 : ℝ) • ∑ i, β (v i) (starV a (starV (v i) b)) = (3⁻¹ : ℝ) • β a b := by
    have h5 : ∀ i, β (v i) (starV a (starV (v i) b)) + β (v i) (starV b (starV (v i) a)) +
        β (v i) (starV (v i) (starV a b)) = (6⁻¹ : ℝ) • ((inner ℝ (v i) a : ℝ) • β (v i) b +
          (inner ℝ (v i) b : ℝ) • β (v i) a + (inner ℝ a b : ℝ) • β (v i) (v i)) := fun i => by
      have h := congrArg (β (v i)) (starV_polar a (v i) b)
      rw [starV_comm b a, real_inner_comm a b, real_inner_comm (v i) a] at h
      simp only [map_add, map_smul] at h
      rw [starV_comm a (v i)] at h
      linear_combination (norm := module) h
    have h6 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => h5 i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, ← h2 a b, ← Finset.smul_sum,
      Finset.sum_add_distrib, Finset.sum_add_distrib, h3, h3, ← Finset.smul_sum, h0, hβ b a] at h6
    linear_combination (norm := module) h6
  rw [sum_bil v t]
  have h5 : ∀ i, β (v i) (act (dd (a : Albert) (v i)) b) =
      β (v i) (starV a (starV (v i) b)) - β (v i) (starV (v i) (starV a b)) +
        (3⁻¹ : ℝ) • ((inner ℝ (v i) b : ℝ) • β (v i) a - (inner ℝ a b : ℝ) • β (v i) (v i)) :=
    fun i => by simp only [act_dd_starV, map_add, map_sub, map_smul]
  rw [Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1,
    ← Finset.smul_sum, Finset.sum_sub_distrib, h3, ← Finset.smul_sum, h0]
  linear_combination (norm := module) -h4

/-- Summation of `f = g - p + r (q - q')`. -/
lemma sum_aux {ι : Type*} [Fintype ι] {f g p q q' : ι → M} {r : ℝ} {x y : M}
    (h : ∀ i, f i = g i - p i + r • (q i - q' i)) (hp : ∑ i, p i = 0) (hq : ∑ i, q i = x)
    (hq' : ∑ i, q' i = y) : ∑ i, f i = ∑ i, g i + r • (x - y) := by
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp,
    sub_zero, ← Finset.smul_sum, Finset.sum_sub_distrib, hq, hq']

/-- For an alternating `β` with `∑ β(vᵢ, Z vᵢ) = 0` for all `Z` in `𝔣₄`,
`∑ β(vᵢ, a * (b * vᵢ)) = ⅓ β(a, b)`. -/
lemma sum_antisymm_mul (β : V →ₗ[ℝ] V →ₗ[ℝ] M) (hβ : ∀ a b, β a b = -β b a)
    (h0 : ∀ Z : f4, ∑ i, β (v i) (act Z (v i)) = 0)
    (h3 : ∀ a b : V, ∑ i, (inner ℝ (v i) b : ℝ) • β (v i) a = β b a) (a b : V) :
    ∑ i, β (v i) (starV a (starV b (v i))) = (3⁻¹ : ℝ) • β a b := by
  have h : ∑ i, β (v i) (starV a (starV b (v i))) = ∑ i, β (starV b (starV a (v i))) (v i) := by
    have h := sum_adj v β (F := starV a ∘ₗ starV b) (G := starV b ∘ₗ starV a) fun x y => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, starV_symm, starV_symm]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      (h.trans (Finset.sum_congr rfl fun i _ => ?_)) <;> rw [LinearMap.comp_apply]
  have h5 : ∑ i, β (starV b (starV a (v i))) (v i) =
      -∑ i, β (v i) (starV b (starV a (v i))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hβ _ _
  have h6 : ∀ i, β (v i) (starV b (starV a (v i))) = β (v i) (starV a (starV b (v i))) -
      β (v i) (act (dd (a : Albert) b) (v i)) + (3⁻¹ : ℝ) • ((inner ℝ (v i) b : ℝ) • β (v i) a -
        (inner ℝ (v i) a : ℝ) • β (v i) b) := fun i => by
    rw [act_dd_starV, real_inner_comm (v i) b, real_inner_comm (v i) a]
    simp only [map_add, map_sub, map_smul]
    module
  have h7 : ∑ i, β (v i) (starV b (starV a (v i))) =
      ∑ i, β (v i) (starV a (starV b (v i))) + (3⁻¹ : ℝ) • (β b a - β a b) :=
    sum_aux h6 (h0 (dd (a : Albert) b)) (h3 a b) (h3 b a)
  have h8 := h.trans (h5.trans (congrArg Neg.neg h7))
  rw [hβ b a] at h8
  generalize ∑ i, β (v i) (starV a (starV b (v i))) = S at h8 ⊢
  linear_combination (norm := module) (2⁻¹ : ℝ) • h8

/-- The part **273** of `Λ²V`. For an alternating `β` with `∑ β(vᵢ, Z vᵢ) = 0` for all `Z` in `𝔣₄`,
`∑_C β(T_C a, T_C b) = 0`. -/
lemma sum_antisymm (β : V →ₗ[ℝ] V →ₗ[ℝ] M) (hβ : ∀ a b, β a b = -β b a)
    (h0 : ∀ Z : f4, ∑ i, β (v i) (act Z (v i)) = 0) (a b : V) :
    ∑ c, β (act (t c) a) (act (t c) b) = 0 := by
  have h1 : ∀ x, β x x = 0 := fun x => by
    have h : (2 : ℝ) • β x x = 0 := by linear_combination (norm := module) hβ x x
    exact (smul_eq_zero.1 h).resolve_left two_ne_zero
  have h2 : ∀ c, ∑ i, β (v i) (starV (v i) c) = 0 := fun c => by
    have h := sum_adj v β (F := starV c) (G := starV c) fun x y => starV_symm _ _ _
    have h3 : ∑ i, β (starV c (v i)) (v i) = -∑ i, β (v i) (starV c (v i)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => hβ _ _
    rw [h3] at h
    simp only [starV_comm _ c]
    have h4 : (2 : ℝ) • ∑ i, β (v i) (starV c (v i)) = 0 := by linear_combination (norm := module) h
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  have h3 : ∀ a b : V, ∑ i, (inner ℝ (v i) b : ℝ) • β (v i) a = β b a := fun a b => by
    have h := congrArg (fun x => β x a) (v.sum_repr' b)
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply] at h
    exact h
  have h4 := sum_antisymm_mul v β hβ h0 h3 a b
  rw [sum_bil v t]
  have h5 : ∀ i, β (v i) (act (dd (a : Albert) (v i)) b) =
      β (v i) (starV a (starV b (v i))) - β (v i) (starV (v i) (starV a b)) +
        (3⁻¹ : ℝ) • ((inner ℝ (v i) b : ℝ) • β (v i) a) := fun i => by
    simp only [act_dd_starV, map_add, map_sub, map_smul, h1, smul_zero, sub_zero,
      starV_comm (v i) b]
  rw [Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_add_distrib, Finset.sum_sub_distrib, h2,
    ← Finset.smul_sum, h3, h4, hβ b a]
  module

/-! ### Maps that commute with the Lie algebra -/

/-- `∑_C T_C T_C = -12` on `V`. -/
lemma sum_act_act' (d : V) : ∑ c, act (t c) (act (t c) d : V) = (-12 : ℝ) • d := Subtype.ext (by
  have h := sum_ev_ev_apply t (d : Albert)
  rw [d.2, mul_zero, zero_smul, add_zero] at h
  rw [AddSubmonoidClass.coe_finsetSum]
  exact h)

variable {τ : f4 → Module.End ℝ M} {l : ℝ}

lemma hom_one {r : M} (h : ∀ Z, τ Z r = 0) (hr : ∑ c, τ (t c) (τ (t c) r) = -l • r) (hl : l ≠ 0) :
    r = 0 := by
  simp only [h, map_zero, Finset.sum_const_zero] at hr
  exact (smul_eq_zero.1 hr.symm).resolve_left (neg_ne_zero.2 hl)

lemma hom_V {L : V →ₗ[ℝ] M} (h : ∀ Z c, τ Z (L c) = L (act Z c))
    (hr : ∀ a, ∑ c, τ (t c) (τ (t c) (L a)) = -l • L a) (hl : l ≠ 12) : L = 0 := by
  refine LinearMap.ext fun a => ?_
  have h1 := hr a
  simp only [h, ← map_sum, sum_act_act', map_smul] at h1
  have h2 : (l - 12) • L a = 0 := by linear_combination (norm := module) h1
  exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hl)

lemma hom_f4 {L : f4 →ₗ[ℝ] M} (h : ∀ Z X, τ Z (L X) = L ⁅Z, X⁆)
    (hr : ∀ X, ∑ c, τ (t c) (τ (t c) (L X)) = -l • L X) (hl : l ≠ 18) : L = 0 := by
  refine LinearMap.ext fun X => ?_
  have h1 := hr X
  simp only [h, ← map_sum, sum_lie_lie, map_neg, map_smul] at h1
  have h2 : (l - 18) • L X = 0 := by linear_combination (norm := module) h1
  exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hl)

lemma hom_sym {β : V →ₗ[ℝ] V →ₗ[ℝ] M} (hβ : ∀ a b, β a b = β b a)
    (h : ∀ Z a b, τ Z (β a b) = β (act Z a) b + β a (act Z b))
    (hr : ∀ a b, ∑ c, τ (t c) (τ (t c) (β a b)) = -l • β a b) (h0 : l ≠ 0) (h12 : l ≠ 12)
    (h26 : l ≠ 26) : β = 0 := by
  let v := stdOrthonormalBasis ℝ V
  have hC : ∀ {J : Type} (s : Finset J) (x : J → M), (∀ j, ∑ c, τ (t c) (τ (t c) (x j)) =
      -l • x j) → ∑ c, τ (t c) (τ (t c) (∑ j ∈ s, x j)) = -l • ∑ j ∈ s, x j := fun s x hx => by
    simp only [map_sum]
    rw [Finset.sum_comm, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => hx j
  have hskew : ∀ (Z : f4) (x y : V), (inner ℝ (actV Z x) y : ℝ) = -inner ℝ x (actV Z y) :=
    fun Z x y => ev_skew Z x y
  have h1 : ∑ i, β (v i) (v i) = 0 := by
    refine hom_one t (fun Z => ?_) (hC _ _ fun i => hr _ _) h0
    rw [map_sum, Finset.sum_congr rfl fun i _ => h Z _ _, Finset.sum_add_distrib]
    exact sum_skew_bil v β (hskew Z)
  have h2 : ∑ i, β (v i) ∘ₗ starV (v i) = 0 := by
    refine hom_V (τ := τ) t (fun Z c => ?_) (fun c => ?_) h12
    · have h3 := sum_skew_bil v (β.compl₂ (starV.flip c)) (hskew Z)
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum, h, act_starV, map_add,
        Finset.sum_add_distrib, LinearMap.compl₂_apply, LinearMap.flip_apply, actV_apply] at h3 ⊢
      rw [← add_assoc, h3, zero_add]
    · rw [LinearMap.sum_apply]
      exact hC _ _ fun i => hr _ _
  refine LinearMap.ext₂ fun a b => ?_
  have h3 := sum_sym v t β hβ h1 (fun c => by
    have := LinearMap.congr_fun h2 c
    rwa [LinearMap.sum_apply] at this) a b
  have h4 := hr a b
  have h5 : ∀ c, τ (t c) (τ (t c) (β a b)) = β (act (t c) (act (t c) a : V)) b +
      (2 : ℝ) • β (act (t c) a) (act (t c) b) + β a (act (t c) (act (t c) b : V)) := fun c => by
    rw [h, map_add, h, h]; module
  rw [Finset.sum_congr rfl fun c _ => h5 c, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum, h3, ← LinearMap.sum_apply, ← map_sum, ← map_sum, sum_act_act', sum_act_act',
    map_smul, map_smul, LinearMap.smul_apply] at h4
  have h6 : (l - 26) • β a b = 0 := by linear_combination (norm := module) h4
  exact (smul_eq_zero.1 h6).resolve_left (sub_ne_zero.2 h26)

lemma hom_alt {β : V →ₗ[ℝ] V →ₗ[ℝ] M} (hβ : ∀ a b, β a b = -β b a)
    (h : ∀ Z a b, τ Z (β a b) = β (act Z a) b + β a (act Z b))
    (hr : ∀ a b, ∑ c, τ (t c) (τ (t c) (β a b)) = -l • β a b) (h18 : l ≠ 18) (h24 : l ≠ 24) :
    β = 0 := by
  let v := stdOrthonormalBasis ℝ V
  have h1 : ∑ i, β (v i) ∘ₗ actV.flip (v i) = 0 := by
    refine hom_f4 (τ := τ) t (fun Z X => ?_) (fun X => ?_) h18
    · have h2 := sum_skew_bil v (β.compl₂ (actV X)) (Z := actV Z) fun x y => ev_skew Z x y
      have h3 : ∀ u : V, act ⁅Z, X⁆ (u : Albert) = act Z (act X u : V) - act X (act Z u : V) :=
        fun u => Subtype.ext (ev_lie_apply Z X u)
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply, actV_apply,
        LinearMap.compl₂_apply, map_sum, h, h3, map_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib] at h2 ⊢
      linear_combination (norm := module) h2
    · simp only [LinearMap.sum_apply, map_sum]
      rw [Finset.sum_comm, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => hr _ _
  refine LinearMap.ext₂ fun a b => ?_
  have h3 := sum_antisymm v t β hβ (fun Z => by
    have := LinearMap.congr_fun h1 Z
    rwa [LinearMap.sum_apply] at this) a b
  have h4 := hr a b
  have h5 : ∀ c, τ (t c) (τ (t c) (β a b)) = β (act (t c) (act (t c) a : V)) b +
      (2 : ℝ) • β (act (t c) a) (act (t c) b) + β a (act (t c) (act (t c) b : V)) := fun c => by
    rw [h, map_add, h, h]; module
  rw [Finset.sum_congr rfl fun c _ => h5 c, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum, h3, ← LinearMap.sum_apply, ← map_sum, ← map_sum, sum_act_act', sum_act_act',
    map_smul, map_smul, LinearMap.smul_apply] at h4
  have h6 : (l - 24) • β a b = 0 := by linear_combination (norm := module) h4
  exact (smul_eq_zero.1 h6).resolve_left (sub_ne_zero.2 h24)

end V

/-! ### Maps that commute with the group -/

section Group

variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- The Casimir operator `C₂ = -∑_C τ(T_C) τ(T_C)` is the scalar `l` on the representation `σ` of
`F₄`, where `τ` is the derivative of `σ` along the automorphisms `exp(s Z)`. -/
def HasCasimir (σ : Representation ℝ F4 R) (l : ℝ) : Prop :=
  ∃ τ : f4 → Module.End ℝ R, (∀ Z r, HasDerivAt (fun s => σ (flow Z s) r) (τ Z r) 0) ∧
    ∀ r, ∑ c, τ (stdOrthonormalBasis ℝ f4 c) (τ (stdOrthonormalBasis ℝ f4 c) r) = -l • r

/-- The derivative of a linear map along a curve. -/
lemma hasDerivAt_lin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →ₗ[ℝ] R) {u : ℝ → E} {u' : E} {s : ℝ} (hu : HasDerivAt u u' s) :
    HasDerivAt (fun s => L (u s)) (L u') s :=
  (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt s hu

variable {σ : Representation ℝ F4 R} {l : ℝ}

/-- An invariant vector is zero if `l ≠ 0`. -/
lemma HasCasimir.hom_one (hσ : HasCasimir σ l) {r : R} (h : ∀ g, σ g r = r) (hl : l ≠ 0) :
    r = 0 := by
  obtain ⟨τ, h1, h2⟩ := hσ
  refine WeightFourDatum.hom_one _ (fun Z => ?_) (h2 r) hl
  have h3 := h1 Z r
  simp only [h] at h3
  exact h3.unique (hasDerivAt_const 0 r)

/-- An equivariant map `V → R` is zero if `l ≠ 12`. -/
lemma HasCasimir.hom_V (hσ : HasCasimir σ l) {L : V →ₗ[ℝ] R}
    (h : ∀ g c, σ g (L c) = L (F4.onV g c)) (hl : l ≠ 12) : L = 0 := by
  obtain ⟨τ, h1, h2⟩ := hσ
  refine WeightFourDatum.hom_V _ (fun Z c => ?_) (fun c => h2 _) hl
  have h3 := h1 Z (L c)
  simp only [h] at h3
  exact h3.unique (hasDerivAt_lin L (hasDerivAt_onV Z c))

/-- An equivariant map `𝔣₄ → R` is zero if `l ≠ 18`. -/
lemma HasCasimir.hom_f4 (hσ : HasCasimir σ l) {L : f4 →ₗ[ℝ] R}
    (h : ∀ g X, σ g (L X) = L (F4.onF g X)) (hl : l ≠ 18) : L = 0 := by
  obtain ⟨τ, h1, h2⟩ := hσ
  refine WeightFourDatum.hom_f4 _ (fun Z X => ?_) (fun X => h2 _) hl
  have h3 := h1 Z (L X)
  simp only [h] at h3
  exact h3.unique (hasDerivAt_lin L (hasDerivAt_onF Z X))

/-- A symmetric equivariant bilinear map `V × V → R` is zero if `l` is not `0`, `12` or `26`. -/
theorem HasCasimir.hom_sym (hσ : HasCasimir σ l) {β : V →ₗ[ℝ] V →ₗ[ℝ] R}
    (hβ : ∀ a b, β a b = β b a) (h : ∀ g a b, σ g (β a b) = β (F4.onV g a) (F4.onV g b))
    (h0 : l ≠ 0) (h12 : l ≠ 12) (h26 : l ≠ 26) : β = 0 := by
  obtain ⟨τ, h1, h2⟩ := hσ
  refine WeightFourDatum.hom_sym _ hβ (fun Z a b => ?_) (fun a b => h2 _) h0 h12 h26
  have h3 := h1 Z (β a b)
  have h4 := hasDerivAt_bilin β (hasDerivAt_onV Z a) (hasDerivAt_onV Z b)
  simp only [flow_zero, map_one, Module.End.one_apply, ← h] at h4
  exact h3.unique h4

/-- An alternating equivariant bilinear map `V × V → R` is zero if `l` is not `18` or `24`. -/
theorem HasCasimir.hom_alt (hσ : HasCasimir σ l) {β : V →ₗ[ℝ] V →ₗ[ℝ] R}
    (hβ : ∀ a b, β a b = -β b a) (h : ∀ g a b, σ g (β a b) = β (F4.onV g a) (F4.onV g b))
    (h18 : l ≠ 18) (h24 : l ≠ 24) : β = 0 := by
  obtain ⟨τ, h1, h2⟩ := hσ
  refine WeightFourDatum.hom_alt _ hβ (fun Z a b => ?_) (fun a b => h2 _) h18 h24
  have h3 := h1 Z (β a b)
  have h4 := hasDerivAt_bilin β (hasDerivAt_onV Z a) (hasDerivAt_onV Z b)
  simp only [flow_zero, map_one, Module.End.one_apply, ← h] at h4
  exact h3.unique h4

end Group

/-- The Casimir operator is `30 + 2 r` on the eigenspace of `Δ` for `r` in `𝔣₄ ⊗ V`. So it is `24`
on the **273** and `32` on the **1053**. -/
theorem hasCasimir_repT (r : ℝ) : HasCasimir (repT r).toRepresentation (30 + 2 * r) := by
  have hm : ∀ Z, ∀ u ∈ (repT r).toSubmodule, lieT Z u ∈ (repT r).toSubmodule := fun Z u hu => by
    change u ∈ Module.End.eigenspace cross r at hu
    change _ ∈ Module.End.eigenspace cross r
    rw [Module.End.mem_eigenspace_iff] at hu ⊢
    rw [← lieT_cross, hu, map_smul]
  refine ⟨fun Z => (lieT Z).restrict (hm Z), fun Z u => ?_, fun u => Subtype.ext ?_⟩
  · let P := (repT r).toSubmodule.orthogonalProjectionOnto
    have h := P.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_onT Z u)
    have h1 : ∀ w : (repT r).toSubmodule, P (w : T) = w := fun w =>
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w
    have h2 : P (lieT Z u) = (lieT Z).restrict (hm Z) u := h1 ((lieT Z).restrict (hm Z) u)
    rw [h2] at h
    exact h.congr_of_eventuallyEq
      (.of_forall fun s => (h1 ((repT r).toRepresentation (flow Z s) u)).symm)
  · have h1 := LinearMap.congr_fun (cross_eq_casimir (stdOrthonormalBasis ℝ f4)) (u : T)
    have h2 : cross (u : T) = r • (u : T) := Module.End.mem_eigenspace_iff.1 u.2
    rw [h2, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, Module.End.one_apply] at h1
    rw [AddSubmonoidClass.coe_finsetSum]
    change ∑ c, (lieT (stdOrthonormalBasis ℝ f4 c) * lieT (stdOrthonormalBasis ℝ f4 c)) (u : T) =
      -(30 + 2 * r) • (u : T)
    linear_combination (norm := module) (2 : ℝ) • h1

end

end WeightFourDatum
