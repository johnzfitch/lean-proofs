/-
"The Weight-Four Datum", Section 2.3: second step for the commutant (4).

Let `G(a, b; X, Y)` be a form on `V × V × 𝔣₄ × 𝔣₄` that is invariant under `𝔣₄` and alternating in
`(a, b)`. Then it is alternating in `(X, Y)` and has the form `N([X, Y], D_{a,b})`
(`alternating_form`). The proof compares the Casimir operators on both sides. On `Λ²V` and on
`Λ²𝔣₄` the sum `∑_C T_C ⊗ T_C` is expressed by `D_{a,b}` and by `[X, Y]`, from the symmetries of
`⟨D_{a,b}, D_{c,d}⟩` and from the Jacobi identity. On `Sym² 𝔣₄` its values are `18`, `5`, `-2`
(`symSq_eq_zero`), and these do not occur here.
-/
import WeightFourDatum.Symmetric
import WeightFourDatum.Stabilizer
import WeightFourDatum.SymSquare

namespace WeightFourDatum

noncomputable section

open Albert
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Sums over orthonormal bases -/

section Sums

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {ι : Type*} [Fintype ι]

lemma expand (e : OrthonormalBasis ι ℝ W) (b : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (x y : W) :
    b x y = ∑ i, ∑ j, (inner ℝ (e i) x * inner ℝ (e j) y : ℝ) * b (e i) (e j) := by
  conv_lhs => rw [← e.sum_repr x, ← e.sum_repr y]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, e.repr_apply_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- For a skew operator `A`: `∑ᵢ b(A eᵢ, eᵢ) = -∑ᵢ b(eᵢ, A eᵢ)`. -/
lemma sum_skew (e : OrthonormalBasis ι ℝ W) (b : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) {A : Module.End ℝ W}
    (hA : ∀ x y, (inner ℝ (A x) y : ℝ) = -inner ℝ x (A y)) :
    ∑ i, b (A (e i)) (e i) = -∑ i, b (e i) (A (e i)) := by
  have h1 : ∀ i, b (A (e i)) (e i) = ∑ j, (inner ℝ (e j) (A (e i)) : ℝ) * b (e j) (e i) :=
    fun i => by
      conv_lhs => rw [← e.sum_repr (A (e i))]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, e.repr_apply_apply,
        smul_eq_mul]
  have h2 : ∀ i, b (e i) (A (e i)) = ∑ j, (inner ℝ (e j) (A (e i)) : ℝ) * b (e i) (e j) :=
    fun i => by
      conv_lhs => rw [← e.sum_repr (A (e i))]
      simp only [map_sum, map_smul, e.repr_apply_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_comm,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm, hA]; ring

/-- If `b` is alternating, a sum `∑ᵢⱼ Pᵢⱼ b(eᵢ, eⱼ)` depends only on `Pᵢⱼ - Pⱼᵢ`. -/
lemma sum_alt (e : OrthonormalBasis ι ℝ W) (b : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hb : ∀ x y, b x y = -b y x)
    {P : ι → ι → ℝ} {A : Module.End ℝ W} (h : ∀ i j, P i j - P j i = 2 * inner ℝ (e j) (A (e i))) :
    ∑ i, ∑ j, P i j * b (e i) (e j) = -∑ i, b (A (e i)) (e i) := by
  have h1 : ∑ i, ∑ j, P i j * b (e i) (e j) = ∑ i, ∑ j, P j i * b (e j) (e i) := Finset.sum_comm
  have h2 : ∀ i, b (e i) (A (e i)) = ∑ j, (inner ℝ (e j) (A (e i)) : ℝ) * b (e i) (e j) :=
    fun i => by
      conv_lhs => rw [← e.sum_repr (A (e i))]
      simp only [map_sum, map_smul, e.repr_apply_apply, smul_eq_mul]
  have h3 : 2 * ∑ i, ∑ j, P i j * b (e i) (e j) = 2 * ∑ i, b (e i) (A (e i)) := by
    rw [two_mul]
    nth_rewrite 2 [h1]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hb (e j) (e i)]
    linear_combination b (e i) (e j) * h i j
  rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl fun i _ => (neg_eq_iff_eq_neg.2 (hb (A (e i))
    (e i)))]
  linarith

end Sums

/-- The Casimir argument: let the operators `r_c` on `U` and `s_c` on `W` have `∑ r_c² = -l`,
`∑ s_c² = -m`, and let `N(u; x, y)` be invariant. Then `∑ N(u; s_c x, s_c y) = (m - l/2) N`. -/
lemma tri_cas {U W κ : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [Fintype κ] {r : κ → Module.End ℝ U} {s : κ → Module.End ℝ W} {l m : ℝ}
    (hr : ∀ u, ∑ c, r c (r c u) = -(l • u)) (hs : ∀ x, ∑ c, s c (s c x) = -(m • x))
    (N : U →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hN : ∀ c u x y, N (r c u) x y + N u (s c x) y + N u x (s c y) = 0) (u : U) (x y : W) :
    ∑ c, N u (s c x) (s c y) = (m - l / 2) * N u x y := by
  have h : ∀ c, 2 * N u (s c x) (s c y) =
      N (r c (r c u)) x y - N u (s c (s c x)) y - N u x (s c (s c y)) := fun c => by
    linear_combination (hN c u (s c x) y) + (hN c u x (s c y)) - (hN c (r c u) x y)
  have h1 : 2 * ∑ c, N u (s c x) (s c y) = (2 * m - l) * N u x y := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun c _ => h c, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← LinearMap.sum_apply, ← LinearMap.sum_apply, ← map_sum, hr,
      ← LinearMap.sum_apply, ← map_sum, hs, ← map_sum, hs]
    simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  linarith

section Alt

variable {κ ι : Type*} [Fintype κ] [Fintype ι] (t : OrthonormalBasis κ ℝ f4)
  (v : OrthonormalBasis ι ℝ V)

lemma sum_act_act (d : V) : ∑ c, act (t c) (act (t c) d : V) = -((12 : ℝ) • d) := Subtype.ext (by
  have h := sum_ev_ev_apply t (d : Albert)
  rw [d.2, mul_zero, zero_smul, add_zero, neg_smul] at h
  rw [AddSubmonoidClass.coe_finsetSum]; exact h)

lemma act_skew (Z : f4) (a b : V) :
    (inner ℝ (act Z (a : Albert)) b : ℝ) = -inner ℝ a (act Z (b : Albert)) := ev_skew Z a b

/-- `∑_C ω(T_C a, T_C b) = ∑ⱼ ω(D_{a,b} vⱼ, vⱼ)` for an alternating form `ω` on `V`. -/
lemma sum_alt_V (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (h : ∀ a b, ω a b = -ω b a) (a b : V) :
    ∑ c, ω (act (t c) (a : Albert)) (act (t c) (b : Albert)) =
      ∑ j, ω (act (dd (a : Albert) b) (v j : Albert)) (v j) := by
  have h1 : ∑ c, ω (act (t c) (a : Albert)) (act (t c) (b : Albert)) =
      ∑ i, ∑ j, (4 * inner ℝ (dd (v i : Albert) a) (dd (v j : Albert) b)) * ω (v i) (v j) := by
    rw [Finset.sum_congr rfl fun c _ => expand v ω _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← sum_inner_ev_mul t]
    rfl
  rw [h1, sum_alt v ω h (A := -actV (dd (a : Albert) b)) fun i j => ?_]
  · simp only [LinearMap.neg_apply, map_neg, Finset.sum_neg_distrib, neg_neg, actV_apply]
  · have h2 : (inner ℝ (v j) ((-actV (dd (a : Albert) b)) (v i)) : ℝ) =
        -inner ℝ (v j : Albert) (ev (dd (a : Albert) b) (v i)) := by
      rw [LinearMap.neg_apply, inner_neg_right]; rfl
    rw [h2, inner_ev, inner_dd_dd, inner_dd_dd, inner_dd_dd, mul_comm (v j : Albert) (v i),
      mul_comm (a : Albert) (v i), mul_comm (a : Albert) (v j),
      real_inner_comm ((v j : Albert) * a)]
    ring

/-- `∑_C η([T_C, X], [T_C, Y]) = ½ ∑ᵢ η([tᵢ, [X, Y]], tᵢ)` for an alternating form `η` on `𝔣₄`. -/
lemma sum_alt_f4 (η : f4 →ₗ[ℝ] f4 →ₗ[ℝ] ℝ) (h : ∀ X Y, η X Y = -η Y X) (X Y : f4) :
    ∑ c, η ⁅t c, X⁆ ⁅t c, Y⁆ = 2⁻¹ * ∑ i, η ⁅t i, ⁅X, Y⁆⁆ (t i) := by
  have h0 : ∀ i c Z, (inner ℝ (t i) ⁅t c, Z⁆ : ℝ) = inner ℝ ⁅Z, t i⁆ (t c) := fun i c Z => by
    rw [real_inner_comm, inner_lie, real_inner_comm]
  have h1 : ∑ c, η ⁅t c, X⁆ ⁅t c, Y⁆ =
      ∑ i, ∑ j, (inner ℝ ⁅X, t i⁆ ⁅Y, t j⁆) * η (t i) (t j) := by
    rw [Finset.sum_congr rfl fun c _ => expand t η _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← sum_inner_mul_inner' t]
    simp only [h0]
  rw [h1, sum_alt t η h (A := (2⁻¹ : ℝ) • LieAlgebra.ad ℝ f4 ⁅X, Y⁆) fun i j => ?_]
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, LieAlgebra.ad_apply, ← lie_skew, smul_neg, map_neg, map_smul,
      LinearMap.neg_apply, neg_neg, LinearMap.smul_apply, smul_eq_mul]
  · rw [LinearMap.smul_apply, LieAlgebra.ad_apply, inner_smul_right, real_inner_comm _ (t j),
      inner_lie, inner_lie, inner_lie, inner_lie, ← inner_sub_right]
    have h2 : ⁅t i, ⁅Y, t j⁆⁆ - ⁅t j, ⁅Y, t i⁆⁆ = ⁅Y, ⁅t i, t j⁆⁆ := by
      rw [leibniz_lie Y (t i) (t j), ← lie_skew (t j) ⁅Y, t i⁆]; abel
    rw [h2]; ring

/-- A symmetric bilinear form `b` on `𝔣₄` with `∑_C b([T_C, X], [T_C, Y]) = ν b(X, Y)` is zero
unless `ν` is `18`, `5` or `-2`. -/
lemma sym_form_eq_zero {b : f4 →ₗ[ℝ] f4 →ₗ[ℝ] ℝ} (hb : ∀ X Y, b X Y = b Y X) {ν : ℝ}
    (h : ∀ X Y, ∑ c, b ⁅t c, X⁆ ⁅t c, Y⁆ = ν * b X Y) (h18 : ν ≠ 18) (h5 : ν ≠ 5) (h2 : ν ≠ -2) :
    b = 0 := by
  obtain ⟨S, hS⟩ := exists_op b
  have hs : S = 0 := by
    refine symSq_eq_zero t (S := S) (fun X Y => ?_) (fun X => ?_) h18 h5 h2
    · rw [hS, hb, ← hS, real_inner_comm]
    · refine ext_inner_right ℝ fun Y => ?_
      rw [sum_inner, inner_neg_left, real_inner_smul_left, hS, ← h, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← lie_skew, inner_neg_left, inner_lie, hS]
  exact LinearMap.ext₂ fun X Y => by rw [← hS, hs]; simp

/-! ### Alternating forms -/

variable {G : V →ₗ[ℝ] V →ₗ[ℝ] f4 →ₗ[ℝ] f4 →ₗ[ℝ] ℝ}
  (hG : ∀ (Z : f4) (a b : V) (X Y : f4), G (act Z (a : Albert)) b X Y +
    G a (act Z (b : Albert)) X Y + G a b ⁅Z, X⁆ Y + G a b X ⁅Z, Y⁆ = 0)
  (hA : ∀ a b, G a b = -G b a)

variable (G) in
/-- The contraction `(Z; X, Y) ↦ ∑ⱼ G(Z vⱼ, vⱼ; X, Y)`. -/
def conV : f4 →ₗ[ℝ] f4 →ₗ[ℝ] f4 →ₗ[ℝ] ℝ := ∑ j, G.flip (v j) ∘ₗ act.flip (v j : Albert)

lemma conV_apply (Z X Y : f4) : conV v G Z X Y = ∑ j, G (act Z (v j : Albert)) (v j) X Y := by
  simp [conV, LinearMap.sum_apply]

include hG

lemma conV_inv (W Z X Y : f4) :
    conV v G ⁅W, Z⁆ X Y + conV v G Z ⁅W, X⁆ Y + conV v G Z X ⁅W, Y⁆ = 0 := by
  have h := sum_skew v (((G.compr₂ (LinearMap.applyₗ X)).compr₂ (LinearMap.applyₗ Y)) ∘ₗ actV Z)
    (A := actV W) (act_skew W)
  have h' : ∑ j, G (act Z (act W (v j : Albert) : Albert)) (v j) X Y =
      -∑ j, G (act Z (v j : Albert)) (act W (v j : Albert)) X Y := h
  have h1 : ∀ j, G (act ⁅W, Z⁆ (v j : Albert)) (v j) X Y =
      G (act W (act Z (v j : Albert) : Albert)) (v j) X Y -
        G (act Z (act W (v j : Albert) : Albert)) (v j) X Y := fun j => by
    have h2 : act ⁅W, Z⁆ (v j : Albert) =
        act W (act Z (v j : Albert) : Albert) - act Z (act W (v j : Albert) : Albert) := rfl
    rw [h2, map_sub]; rfl
  simp only [conV_apply, h1, Finset.sum_sub_distrib, h']
  rw [sub_neg_eq_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => hG W _ _ X Y

omit [Fintype ι] in
/-- The comparison of the Casimir operators on `Λ²V` and on `𝔣₄ ⊗ 𝔣₄`. -/
lemma cas_compare (a b : V) (X Y : f4) : ∑ c, G a b ⁅t c, X⁆ ⁅t c, Y⁆ =
    ∑ c, G (act (t c) (a : Albert)) (act (t c) (b : Albert)) X Y + 6 * G a b X Y := by
  have h : ∀ c, 2 * G a b ⁅t c, X⁆ ⁅t c, Y⁆ =
      2 * G (act (t c) (a : Albert)) (act (t c) (b : Albert)) X Y +
      (G (act (t c) (act (t c) (a : Albert) : Albert)) b X Y +
        G a (act (t c) (act (t c) (b : Albert) : Albert)) X Y) -
      (G a b ⁅t c, ⁅t c, X⁆⁆ Y + G a b X ⁅t c, ⁅t c, Y⁆⁆) := fun c => by
    linear_combination -(hG (t c) (act (t c) (a : Albert)) b X Y) -
      (hG (t c) a (act (t c) (b : Albert)) X Y) + (hG (t c) a b ⁅t c, X⁆ Y) +
      (hG (t c) a b X ⁅t c, Y⁆)
  have h1 : 2 * ∑ c, G a b ⁅t c, X⁆ ⁅t c, Y⁆ =
      2 * ∑ c, G (act (t c) (a : Albert)) (act (t c) (b : Albert)) X Y + 12 * G a b X Y := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun c _ => h c, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have e1 : ∑ c, G (act (t c) (act (t c) (a : Albert) : Albert)) b X Y = -(12 * G a b X Y) := by
      have := congrArg (fun u => G u b X Y) (sum_act_act t a)
      simpa [LinearMap.sum_apply] using this
    have e2 : ∑ c, G a (act (t c) (act (t c) (b : Albert) : Albert)) X Y = -(12 * G a b X Y) := by
      have := congrArg (fun u => G a u X Y) (sum_act_act t b)
      simpa [LinearMap.sum_apply] using this
    have e3 : ∑ c, G a b ⁅t c, ⁅t c, X⁆⁆ Y = -(18 * G a b X Y) := by
      have := congrArg (fun u => G a b u Y) (sum_lie_lie t X)
      simpa [LinearMap.sum_apply] using this
    have e4 : ∑ c, G a b X ⁅t c, ⁅t c, Y⁆⁆ = -(18 * G a b X Y) := by
      have := congrArg (fun u => G a b X u) (sum_lie_lie t Y)
      simpa using this
    rw [e1, e2, e3, e4]; ring
  linarith

omit hG
include hA

/-- `∑_C G(T_C a, T_C b; X, Y)` is the contraction at `D_{a,b}`. -/
lemma sum_eq_conV (a b : V) (X Y : f4) :
    ∑ c, G (act (t c) (a : Albert)) (act (t c) (b : Albert)) X Y =
      conV v G (dd (a : Albert) b) X Y := by
  rw [conV_apply]
  exact sum_alt_V t v ((G.compr₂ (LinearMap.applyₗ X)).compr₂ (LinearMap.applyₗ Y))
    (fun a b => by change G a b X Y = -G b a X Y; rw [hA]; rfl) a b

include hG

/-- An invariant form that is alternating on `V` and symmetric on `𝔣₄` is zero. -/
lemma sym_part_eq_zero (hS : ∀ a b X Y, G a b X Y = G a b Y X) : G = 0 := by
  let t := stdOrthonormalBasis ℝ f4
  let v := stdOrthonormalBasis ℝ V
  have h1 : ∀ Z, conV v G Z = 0 := fun Z => by
    refine sym_form_eq_zero t (ν := 9) (fun X Y => ?_) (fun X Y => ?_) (by norm_num) (by norm_num)
      (by norm_num)
    · simp only [conV_apply, hS _ _ X Y]
    · have h := tri_cas (r := fun c => LieAlgebra.ad ℝ f4 (t c)) (s := fun c =>
        LieAlgebra.ad ℝ f4 (t c)) (sum_lie_lie t) (sum_lie_lie t) (conV v G)
        (fun c u x y => conV_inv v hG (t c) u x y) Z X Y
      norm_num at h
      exact h
  refine LinearMap.ext₂ fun a b => ?_
  refine sym_form_eq_zero t (ν := 6) (hS a b) (fun X Y => ?_) (by norm_num) (by norm_num)
    (by norm_num)
  rw [cas_compare t hG, sum_eq_conV t v hA, h1]; simp

/-- An invariant form that is alternating on `V` is alternating on `𝔣₄`. -/
lemma alt_f4 (a b : V) (X Y : f4) : G a b X Y = -G a b Y X := by
  obtain ⟨G', hG'⟩ : ∃ G' : V →ₗ[ℝ] V →ₗ[ℝ] f4 →ₗ[ℝ] f4 →ₗ[ℝ] ℝ,
      ∀ a b X Y, G' a b X Y = G a b X Y + G a b Y X :=
    ⟨LinearMap.mk₂ ℝ (fun a b => G a b + (G a b).flip)
      (fun a a' b => LinearMap.ext₂ fun X Y => by
        simp only [map_add, LinearMap.add_apply, LinearMap.flip_apply]; ring)
      (fun r a b => LinearMap.ext₂ fun X Y => by
        simp only [map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.flip_apply,
          smul_add])
      (fun a b b' => LinearMap.ext₂ fun X Y => by
        simp only [map_add, LinearMap.add_apply, LinearMap.flip_apply]; ring)
      (fun r a b => LinearMap.ext₂ fun X Y => by
        simp only [map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.flip_apply,
          smul_add]), fun _ _ _ _ => rfl⟩
  have h := sym_part_eq_zero (G := G') (fun Z a b X Y => by
      simp only [hG']
      linear_combination hG Z a b X Y + hG Z a b Y X)
    (fun a b => LinearMap.ext₂ fun X Y => by
      rw [LinearMap.neg_apply, LinearMap.neg_apply, hG', hG', hA]
      simp only [LinearMap.neg_apply]; ring)
    (fun a b X Y => by rw [hG', hG', add_comm])
  have h1 := hG' a b X Y
  rw [h] at h1
  simp only [LinearMap.zero_apply] at h1
  linarith

/-- An invariant form on `V × V × 𝔣₄ × 𝔣₄` that is alternating on `V` depends only on `[X, Y]` and
`D_{a,b}`. -/
theorem alternating_form : ∃ N : f4 →ₗ[ℝ] f4 →ₗ[ℝ] ℝ, ∀ a b X Y,
    G a b X Y = N ⁅X, Y⁆ (dd (a : Albert) b) := by
  let t := stdOrthonormalBasis ℝ f4
  let v := stdOrthonormalBasis ℝ V
  have hA' := alt_f4 hG hA
  -- the contraction over `𝔣₄`
  let F : f4 → V →ₗ[ℝ] V →ₗ[ℝ] ℝ := fun W =>
    ∑ i, (G.compr₂ (LinearMap.applyₗ ⁅t i, W⁆)).compr₂ (LinearMap.applyₗ (t i))
  have hF : ∀ W a b, F W a b = ∑ i, G a b ⁅t i, W⁆ (t i) := fun W a b => by
    simp [F, LinearMap.sum_apply]
  let K : f4 →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    { toFun := F
      map_add' := fun W W' => LinearMap.ext₂ fun a b => by
        simp only [hF, LinearMap.add_apply, lie_add, map_add, Finset.sum_add_distrib]
      map_smul' := fun r W => LinearMap.ext₂ fun a b => by
        simp only [hF, LinearMap.smul_apply, lie_smul, map_smul, RingHom.id_apply,
          Finset.smul_sum] }
  have hK : ∀ W a b, K W a b = ∑ i, G a b ⁅t i, W⁆ (t i) := hF
  have hK1 : ∀ a b X Y, ∑ c, G a b ⁅t c, X⁆ ⁅t c, Y⁆ = 2⁻¹ * K ⁅X, Y⁆ a b := fun a b X Y => by
    rw [hK]; exact sum_alt_f4 t (G a b) (hA' a b) X Y
  have hK2 : ∀ Z W a b, K ⁅Z, W⁆ a b + K W (act Z (a : Albert)) b +
      K W a (act Z (b : Albert)) = 0 := fun Z W a b => by
      have h := sum_skew t ((G a b).compl₁₂ (LieAlgebra.ad ℝ f4 W) LinearMap.id)
        (A := LieAlgebra.ad ℝ f4 Z) (fun x y => by
          rw [LieAlgebra.ad_apply, LieAlgebra.ad_apply, ← lie_skew, inner_neg_left, inner_lie])
      have h' : ∑ i, G a b ⁅W, ⁅Z, t i⁆⁆ (t i) = -∑ i, G a b ⁅W, t i⁆ ⁅Z, t i⁆ := h
      have h1 : ∀ i, G a b ⁅t i, ⁅Z, W⁆⁆ (t i) =
          G a b ⁅Z, ⁅t i, W⁆⁆ (t i) + G a b ⁅W, ⁅Z, t i⁆⁆ (t i) := fun i => by
        rw [leibniz_lie (t i) Z W, map_add, LinearMap.add_apply, ← lie_skew ⁅t i, Z⁆ W,
          ← lie_skew (t i) Z, lie_neg, neg_neg, add_comm]
      have h2 : ∀ i, G a b ⁅W, t i⁆ ⁅Z, t i⁆ = -G a b ⁅t i, W⁆ ⁅Z, t i⁆ := fun i => by
        rw [← lie_skew, map_neg, LinearMap.neg_apply]
      simp only [hK, h1, Finset.sum_add_distrib, h', h2]
      rw [Finset.sum_neg_distrib, neg_neg, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by linear_combination hG Z a b ⁅t i, W⁆ (t i)
  have hKA : ∀ W a b, K W a b = -K W b a := fun W a b => by
    rw [hK, hK, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hA]; rfl
  -- the values of the sums `∑ T_C ⊗ T_C`
  have e1 : ∀ W a b, 3 * K W a b = ∑ j, K W (act (dd (a : Albert) b) (v j : Albert)) (v j) :=
    fun W a b => by
      have h := tri_cas (r := fun c => LieAlgebra.ad ℝ f4 (t c)) (s := fun c => actV (t c))
        (sum_lie_lie t) (sum_act_act t) K (fun c u x y => hK2 (t c) u x y) W a b
      rw [← sum_alt_V t v (K W) (hKA W)]
      norm_num at h
      exact h.symm
  have e2 : ∀ Z X Y, 9 * conV v G Z X Y = 2⁻¹ * ∑ i, conV v G Z ⁅t i, ⁅X, Y⁆⁆ (t i) :=
    fun Z X Y => by
      have h := tri_cas (r := fun c => LieAlgebra.ad ℝ f4 (t c)) (s := fun c =>
        LieAlgebra.ad ℝ f4 (t c)) (sum_lie_lie t) (sum_lie_lie t) (conV v G)
        (fun c u x y => conV_inv v hG (t c) u x y) Z X Y
      rw [← sum_alt_f4 t (conV v G Z) (fun X Y => by
        rw [conV_apply, conV_apply, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => hA' _ _ _ _)]
      norm_num at h
      exact h.symm
  refine ⟨LinearMap.mk₂ ℝ (fun W D => 36⁻¹ * ∑ j, K W (act D (v j : Albert)) (v j) -
    108⁻¹ * ∑ i, conV v G D ⁅t i, W⁆ (t i)) (fun W W' D => ?_) (fun r W D => ?_)
    (fun W D D' => ?_) fun r W D => ?_, fun a b X Y => ?_⟩
  · simp only [map_add, LinearMap.add_apply, lie_add, Finset.sum_add_distrib]; ring
  · simp only [map_smul, LinearMap.smul_apply, lie_smul, smul_eq_mul, ← Finset.mul_sum]; ring
  · simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib]; ring
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
  · rw [LinearMap.mk₂_apply, ← e1]
    have h := cas_compare t hG a b X Y
    rw [sum_eq_conV t v hA, hK1] at h
    have h1 := e2 (dd (a : Albert) b) X Y
    linarith

end Alt

end

end WeightFourDatum
