/-
"The Weight-Four Datum", Lemma 4.1 and Appendix I: the products of weight four, mode by mode.

The generators are the conformal vector `w` and the fields `X_a` of weight two and `A_D`, `B_u` of
weight three. A product `u_(n) v` of vectors of the weights `p` and `q` has the weight
`p + q - n - 1` (`weight_prod`). So the products of two generators of weight four are the
composites `u_(-1) v` of two fields of weight two, the mixed products `u_(0) v` of a field of weight
two and one of weight three, and the diagonal products `u_(1) v` of two fields of weight three.

Skew-symmetry with all its terms (`skew_five`) exchanges the two factors:
`X_a(-1) w = w(-1) X_a` (`comp_w_comm`), `u_(0) w = 2 L_{-1} u` for `u = A_D` or `B_u`
(`prod_zero_w`, `w_two_A_B`), `X_c(0) u = -u_(0) X_c + L_{-1} (u_(1) X_c) - ½ L_{-1}² (u_(2) X_c)`
(`prod_zero_swap`), and the antisymmetric part of a diagonal product is the image under `L_{-1}`
of an antisymmetric vector of weight three (`diag_antisymm`). So, up to vectors of the span `M`
and the image of `L_{-1}`, the products of weight four that are left are the mixed products
`A_D(0) X_c`, `B_u(0) X_c` and the symmetric parts of the diagonal products. The mixed products
are double products of the `X` (`datum_eq`), and their cyclic sum is
`⅔ L_{-1} ∑ (A_{D_{a,b}} + B_{π(a ∧ b)})(1) X_c` (`cyclic_descendant`).
-/
import WeightFourDatum.ExactSpan

namespace WeightFourDatum

noncomputable section

open Albert VertexAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [VertexAlgebra U]

/-! ### Weights and skew-symmetry -/

/-- The commutator formula for the mode `a_(1)`:
`a_(1) (b_(n) c) = b_(n) (a_(1) c) + (a_(0) b)_(n+1) c + (a_(1) b)_(n) c`. -/
lemma commutator_one (n : ℤ) (a b c : U) : prod 1 a (prod n b c) =
    prod n b (prod 1 a c) + prod (n + 1) (prod 0 a b) c + prod n (prod 1 a b) c := by
  obtain ⟨N₀, hN₀⟩ := truncation a b
  have hN : ∀ k : ℤ, ((max N₀ 2).toNat : ℤ) ≤ k → prod k a b = 0 := fun k hk =>
    hN₀ k (by omega)
  have h2 : Finset.range 2 ⊆ Finset.range (max N₀ 2).toNat := Finset.range_subset_range.2 (by omega)
  rw [commutator 1 n a b c hN, ← Finset.sum_subset h2 fun j _ hj2 => ?_]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Ring.choose_zero_right,
      Ring.choose_one_right, Nat.cast_zero, Nat.cast_one, Int.cast_one, one_smul, zero_add,
      sub_zero, add_comm 1 n, add_sub_cancel_right, add_assoc]
  · have hj : 1 < j := by simpa using hj2
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, Ring.choose_natCast, Nat.choose_eq_zero_of_lt hj,
      Nat.cast_zero, Int.cast_zero, zero_smul]

/-- The weight of a product. If `w_(0) = L_{-1}` and `u`, `v` have the weights `p`, `q` for
`w_(1)`, then `u_(n) v` has the weight `p + q - n - 1`. -/
theorem weight_prod {w : U} (hw0 : ∀ u, prod 0 w u = transl u) {u v : U} {p q : ℝ}
    (hu : prod 1 w u = p • u) (hv : prod 1 w v = q • v) (n : ℤ) :
    prod 1 w (prod n u v) = (p + q - n - 1) • prod n u v := by
  rw [commutator_one, hw0, transl_prod, hu, hv, map_smul, map_smul, LinearMap.smul_apply,
    add_sub_cancel_right, ← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  module

/-- Skew-symmetry with its first five terms: if `a_(k) b = 0` for `k ≥ n + 5`, then
`b_(n) a = -(-1)^n (a_(n) b - L (a_(n+1) b) + ½ L² (a_(n+2) b) - ⅙ L³ (a_(n+3) b) +
1/24 L⁴ (a_(n+4) b))` with `L = L_{-1}`. -/
lemma skew_five (n : ℤ) (a b : U) (hN : ∀ k : ℤ, n + 5 ≤ k → prod k a b = 0) :
    prod n b a = -((n.negOnePow : ℤ) • (prod n a b - transl (prod (n + 1) a b) +
      (2⁻¹ : ℝ) • transl (transl (prod (n + 2) a b)) -
      (6⁻¹ : ℝ) • transl (transl (transl (prod (n + 3) a b))) +
      (24⁻¹ : ℝ) • transl (transl (transl (transl (prod (n + 4) a b)))))) := by
  rw [skew n a b (N := 5) fun k hk => hN k (by simpa using hk)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, add_zero, zero_add, pow_succ, pow_zero, Module.End.mul_apply,
    Module.End.one_apply, Nat.factorial]
  congr 2
  push_cast
  module

lemma negOnePow_neg_one : ((-1 : ℤ).negOnePow : ℤ) = -1 := by
  rw [Int.negOnePow_odd (-1) (by decide)]; rfl

/-- `u_(-1) w = w_(-1) u` for a vector `u` of weight two with `w_(2) u = 0`, if `w_(3) u` is a
multiple of the vacuum. In the paper: `X_a(-1) ω = ω(-1) X_a`. -/
theorem comp_w_comm {w : U} (hw0 : ∀ u, prod 0 w u = transl u) {u : U}
    (h1 : prod 1 w u = (2 : ℝ) • u) (h2 : prod 2 w u = 0) {s : ℝ} (h3 : prod 3 w u = s • vac)
    (h4 : ∀ k : ℤ, 4 ≤ k → prod k w u = 0) : prod (-1) u w = prod (-1) w u := by
  rw [skew_five (-1) w u fun k hk => h4 k (by omega), negOnePow_neg_one]
  simp only [show (-1 + 1 : ℤ) = 0 from rfl, show (-1 + 2 : ℤ) = 1 from rfl,
    show (-1 + 3 : ℤ) = 2 from rfl, show (-1 + 4 : ℤ) = 3 from rfl, hw0, h1, h2, h3, map_smul,
    map_zero, transl_vac, smul_zero]
  module

/-- `u_(0) w = 2 L_{-1} u` for a vector `u` of weight three with `w_(2) u = 0` and `w_(3) u = 0`,
if `w_(4) u` is a multiple of the vacuum. In the paper: `A_D(0) ω = 2 L_{-1} A_D`, and the same for
`B_u`; the hypothesis `w_(2) u = 0` is `w_two_A_B`. -/
theorem prod_zero_w {w : U} (hw0 : ∀ u, prod 0 w u = transl u) {u : U}
    (h1 : prod 1 w u = (3 : ℝ) • u) (h2 : prod 2 w u = 0) (h3 : prod 3 w u = 0) {s : ℝ}
    (h4 : prod 4 w u = s • vac) (h5 : ∀ k : ℤ, 5 ≤ k → prod k w u = 0) :
    prod 0 u w = (2 : ℝ) • transl u := by
  rw [skew_five 0 w u fun k hk => h5 k (by omega), Int.negOnePow_zero]
  simp only [zero_add, hw0, h1, h2, h3, h4, map_smul, map_zero, transl_vac, smul_zero,
    Units.val_one, one_smul]
  module

/-- The exchange of the factors in a product `v_(0) u` of weight four:
`v_(0) u = -u_(0) v + L_{-1} (u_(1) v) - ½ L_{-1}² (u_(2) v)`, if `u_(3) v = 0` and `u_(4) v` is a
multiple of the vacuum. In the paper `u = A_D` or `B_u` and `v = X_c`. -/
theorem prod_zero_swap {u v : U} (h3 : prod 3 u v = 0) {s : ℝ} (h4 : prod 4 u v = s • vac)
    (h5 : ∀ k : ℤ, 5 ≤ k → prod k u v = 0) : prod 0 v u =
    -prod 0 u v + transl (prod 1 u v) - (2⁻¹ : ℝ) • transl (transl (prod 2 u v)) := by
  rw [skew_five 0 u v fun k hk => h5 k (by omega), Int.negOnePow_zero]
  simp only [zero_add, h3, h4, map_smul, map_zero, transl_vac, smul_zero, Units.val_one, one_smul]
  module

/-- The exchange of the factors in the products `v_(n) u`, `n = 1, 2, 3`, of two vectors of weight
three: if `u_(4) v = 0`, `u_(5) v` is a multiple of the vacuum and `u_(k) v = 0` for `k ≥ 6`, then
`v_(1) u = u_(1) v - L (u_(2) v) + ½ L² (u_(3) v)`, `v_(2) u = -u_(2) v + L (u_(3) v)` and
`v_(3) u = u_(3) v`, with `L = L_{-1}`. -/
lemma diag_swap {u v : U} (h4 : prod 4 u v = 0) {s : ℝ} (h5 : prod 5 u v = s • vac)
    (h6 : ∀ k : ℤ, 6 ≤ k → prod k u v = 0) :
    prod 1 v u = prod 1 u v - transl (prod 2 u v) + (2⁻¹ : ℝ) • transl (transl (prod 3 u v)) ∧
      prod 2 v u = -prod 2 u v + transl (prod 3 u v) ∧ prod 3 v u = prod 3 u v := by
  have e6 := h6 6 le_rfl
  have e7 := h6 7 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [skew_five 1 u v fun k hk => h6 k (by omega), Int.negOnePow_one]
    simp only [show (1 + 1 : ℤ) = 2 from rfl, show (1 + 2 : ℤ) = 3 from rfl,
      show (1 + 3 : ℤ) = 4 from rfl, show (1 + 4 : ℤ) = 5 from rfl, h4, h5, map_smul, map_zero,
      transl_vac, smul_zero, Units.val_neg, Units.val_one]
    module
  · rw [skew_five 2 u v fun k hk => h6 k (by omega), Int.negOnePow_even 2 (by decide)]
    simp only [show (2 + 1 : ℤ) = 3 from rfl, show (2 + 2 : ℤ) = 4 from rfl,
      show (2 + 3 : ℤ) = 5 from rfl, show (2 + 4 : ℤ) = 6 from rfl, h4, h5, e6, map_smul,
      map_zero, transl_vac, smul_zero, Units.val_one, one_smul]
    module
  · rw [skew_five 3 u v fun k hk => h6 k (by omega), Int.negOnePow_odd 3 (by decide)]
    simp only [show (3 + 1 : ℤ) = 4 from rfl, show (3 + 2 : ℤ) = 5 from rfl,
      show (3 + 3 : ℤ) = 6 from rfl, show (3 + 4 : ℤ) = 7 from rfl, h4, h5, e6, e7, map_smul,
      map_zero, transl_vac, smul_zero, Units.val_neg, Units.val_one]
    module

/-- **Lemma 4.1**, the diagonal products. For two vectors `u`, `v` of weight three, as `A_D` and
`A_E`, put `N(v, u) = v_(2) u - ½ L_{-1} (v_(3) u)`. Then `N(v, u) = -N(u, v)`, and the
antisymmetric part of the product of weight four is a descendant:
`v_(1) u - u_(1) v = L_{-1} N(v, u)`. -/
theorem diag_antisymm {u v : U} (h4 : prod 4 u v = 0) {s : ℝ} (h5 : prod 5 u v = s • vac)
    (h6 : ∀ k : ℤ, 6 ≤ k → prod k u v = 0) :
    prod 2 v u - (2⁻¹ : ℝ) • transl (prod 3 v u) =
        -(prod 2 u v - (2⁻¹ : ℝ) • transl (prod 3 u v)) ∧
      prod 1 v u - prod 1 u v = transl (prod 2 v u - (2⁻¹ : ℝ) • transl (prod 3 v u)) := by
  obtain ⟨e1, e2, e3⟩ := diag_swap h4 h5 h6
  refine ⟨?_, ?_⟩
  · rw [e2, e3]; module
  · rw [e1, e2, e3]
    simp only [map_sub, map_add, map_neg, map_smul]
    module

/-! ### The fields of weight three -/

variable {X : V →ₗ[ℝ] U} {A : f4 →ₗ[ℝ] U} {B : W273 →ₗ[ℝ] U} {w : U} {r m : ℝ}

/-- `w_(2)` annihilates the antisymmetric part `A_{D_{a,b}} + B_{π(a ∧ b)}` of `X_a(0) X_b`, if the
`X_a` have weight two and `w_(2) X_a = 0`, `w_(2) w = 0`. -/
lemma w_two_antisymm (h : XProducts X A B w r m) (hw0 : ∀ u, prod 0 w u = transl u)
    (hww1 : prod 1 w w = (2 : ℝ) • w) (hww2 : prod 2 w w = 0)
    (hw1 : ∀ a, prod 1 w (X a) = (2 : ℝ) • X a) (hw2 : ∀ a, prod 2 w (X a) = 0)
    (hw4 : ∀ (k : ℤ) (a : V), 4 ≤ k → prod k w (X a) = 0) (a b : V) :
    prod 2 w (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) = 0 := by
  have e0 : A (dd (a : Albert) b) + B (pi273 (wedge2 a b)) = prod 0 (X a) (X b) -
      (2⁻¹ : ℝ) • transl (prod 1 (X a) (X b)) := by
    rw [h.prod_zero, h.prod_one]; abel
  have c2 : Ring.choose (2 : ℤ) 2 = 1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Ring.choose_natCast]; rfl
  have c3 : Ring.choose (2 : ℤ) 3 = 0 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Ring.choose_natCast]; rfl
  have e1 : prod 2 w (prod 0 (X a) (X b)) = (2 : ℝ) • prod 1 (X a) (X b) := by
    rw [commutator 2 0 w (X a) (X b) (N := 4) fun k hk => hw4 k a (by simpa using hk)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, c2, c3, Ring.choose_zero_right, Ring.choose_one_right, hw0,
      hw1, hw2, transl_prod, map_zero, map_smul, LinearMap.zero_apply, LinearMap.smul_apply,
      smul_zero, add_zero, show (2 - 1 : ℤ) = 1 from rfl, ← Int.cast_smul_eq_zsmul ℝ]
    push_cast
    module
  have e2 : prod 2 w (transl (prod 1 (X a) (X b))) = (4 : ℝ) • prod 1 (X a) (X b) := by
    have e3 := transl_prod_right 2 w (prod 1 (X a) (X b))
    have e4 : prod 2 w (prod 1 (X a) (X b)) = 0 := by
      rw [h.prod_one, map_add, map_smul, hw2, hww2, smul_zero, add_zero]
    have e5 : prod 1 w (prod 1 (X a) (X b)) = (2 : ℝ) • prod 1 (X a) (X b) := by
      rw [h.prod_one, map_add, map_smul, hw1, hww1]; module
    rw [e4, map_zero, transl_prod, show (2 - 1 : ℤ) = 1 from rfl, e5,
      ← Int.cast_smul_eq_zsmul ℝ] at e3
    push_cast at e3
    linear_combination (norm := module) -e3
  rw [e0, map_sub, map_smul, e1, e2]
  module

/-- **Lemma 4.1**, Appendix I: the fields `A_D` and `B_u` are annihilated by `w_(2)`. -/
theorem w_two_A_B (h : XProducts X A B w r m) (hw0 : ∀ u, prod 0 w u = transl u)
    (hww1 : prod 1 w w = (2 : ℝ) • w) (hww2 : prod 2 w w = 0)
    (hw1 : ∀ a, prod 1 w (X a) = (2 : ℝ) • X a) (hw2 : ∀ a, prod 2 w (X a) = 0)
    (hw4 : ∀ (k : ℤ) (a : V), 4 ≤ k → prod k w (X a) = 0) :
    (∀ D, prod 2 w (A D) = 0) ∧ ∀ u, prod 2 w (B u) = 0 := by
  have h1 : ∀ x : ⋀[ℝ]^2 V, prod 2 w (A (D2 x) + B (pi273 x)) = 0 := fun x => by
    have hx : x ∈ Submodule.span ℝ {x | ∃ a b : V, x = wedge2 a b} := by
      rw [span_wedge2]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, b, rfl⟩ := hx
      rw [D2_wedge2]
      exact w_two_antisymm h hw0 hww1 hww2 hw1 hw2 hw4 a b
    | zero => simp
    | add x y _ _ hx hy =>
      have e : A (D2 (x + y)) + B (pi273 (x + y)) =
          (A (D2 x) + B (pi273 x)) + (A (D2 y) + B (pi273 y)) := by
        simp only [map_add]; abel
      rw [e, map_add, hx, hy, add_zero]
    | smul c x _ hx =>
      have e : A (D2 (c • x)) + B (pi273 (c • x)) = c • (A (D2 x) + B (pi273 x)) := by
        simp only [map_smul, smul_add]
      rw [e, map_smul, hx, smul_zero]
  have hB : ∀ u, prod 2 w (B u) = 0 := fun u => by
    have h2 := h1 u
    have h3 : pi273 (u : ⋀[ℝ]^2 V) = u := Subtype.ext (by
      rw [coe_pi273, LinearMap.mem_ker.1 u.2, map_zero, smul_zero, sub_zero])
    rwa [LinearMap.mem_ker.1 u.2, map_zero, zero_add, h3] at h2
  refine ⟨fun D => ?_, hB⟩
  obtain ⟨x, rfl⟩ := D2_surjective D
  have h2 := h1 x
  rwa [map_add, hB, add_zero] at h2

/-! ### The mixed product through the fields `X` -/

/-- **Proposition I.2**, first formula. The datum through the `X`:
`(A_{D_{a,b}} + B_{π(a ∧ b)})_(0) X_c = X_a(0) X_b(0) X_c - X_b(0) X_a(0) X_c`. -/
theorem datum_eq (h : XProducts X A B w r m) (a b c : V) :
    prod 0 (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) (X c) =
      prod 0 (X a) (prod 0 (X b) (X c)) - prod 0 (X b) (prod 0 (X a) (X c)) := by
  have e : prod 0 (prod 0 (X a) (X b)) (X c) =
      prod 0 (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) (X c) := by
    rw [h.prod_zero a b, add_assoc, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      transl_prod_zero, smul_zero, zero_add]
  rw [VertexAlgebra.prod_zero 0 (X a) (X b) (X c), e, add_sub_cancel_right]

/-- **Proposition I.2**, second formula. The cyclic sum of the datum is an explicit descendant.
Let `F_{a,b} = A_{D_{a,b}} + B_{π(a ∧ b)}`. If `F_{a,b}(2) X_c = X_{D_{a,b} c}`,
`F_{a,b}(3) X_c = 0` and `F_{a,b}(4) X_c` is a multiple of the vacuum, then
`F_{a,b}(0) X_c + F_{b,c}(0) X_a + F_{c,a}(0) X_b =
⅔ L_{-1} (F_{a,b}(1) X_c + F_{b,c}(1) X_a + F_{c,a}(1) X_b)`. -/
theorem cyclic_descendant (h : XProducts X A B w r m)
    (hF2 : ∀ a b c : V, prod 2 (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) (X c) =
      X (act (dd (a : Albert) b) c))
    (hF3 : ∀ a b c : V, prod 3 (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) (X c) = 0)
    (hF4 : ∀ a b c : V, ∃ s : ℝ,
      prod 4 (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) (X c) = s • vac)
    (hF5 : ∀ (k : ℤ) (a b c : V), 5 ≤ k →
      prod k (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) (X c) = 0) (a b c : V) :
    prod 0 (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) (X c) +
      prod 0 (A (dd (b : Albert) c) + B (pi273 (wedge2 b c))) (X a) +
      prod 0 (A (dd (c : Albert) a) + B (pi273 (wedge2 c a))) (X b) =
    (2 / 3 : ℝ) • transl (prod 1 (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) (X c) +
      prod 1 (A (dd (b : Albert) c) + B (pi273 (wedge2 b c))) (X a) +
      prod 1 (A (dd (c : Albert) a) + B (pi273 (wedge2 c a))) (X b)) := by
  -- the exchange of the inner factors
  have p2 : ∀ a b c : V, prod 0 (X a) (prod 0 (X b) (X c)) + prod 0 (X a) (prod 0 (X c) (X b)) =
      transl (prod 0 (X a) (prod 1 (X b) (X c))) := fun a b c => by
    have e : prod 0 (X b) (X c) + prod 0 (X c) (X b) = transl (prod 1 (X b) (X c)) := by
      rw [h.prod_zero b c, h.prod_zero c b, h.prod_one, dd_swap (b : Albert) c,
        wedge2_swap b c, starV_comm c b, real_inner_comm c b]
      simp only [map_neg]
      module
    rw [← map_add, e, prod_zero_transl]
  -- the exchange of the outer factors
  have p3 : ∀ a b c : V, prod 0 (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) (X c) =
      -prod 0 (X c) (prod 0 (X a) (X b)) +
      (2⁻¹ : ℝ) • transl (prod 0 (X c) (prod 1 (X a) (X b))) +
      transl (prod 1 (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) (X c)) -
      (2⁻¹ : ℝ) • transl (transl (X (act (dd (a : Albert) b) c))) := fun a b c => by
    obtain ⟨s, hs⟩ := hF4 a b c
    have e := prod_zero_swap (hF3 a b c) hs fun k hk => hF5 k a b c hk
    have e' : prod 0 (X c) (prod 0 (X a) (X b)) =
        (2⁻¹ : ℝ) • transl (prod 0 (X c) (prod 1 (X a) (X b))) +
        prod 0 (X c) (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) := by
      rw [h.prod_zero a b, ← h.prod_one, add_assoc, map_add, map_smul, prod_zero_transl]
    rw [hF2] at e
    linear_combination (norm := module) e + e'
  -- the cyclic sum of `X_{D_{a,b} c}` is zero
  have hc : X (act (dd (a : Albert) b) c) + X (act (dd (b : Albert) c) a) +
      X (act (dd (c : Albert) a) b) = 0 := by
    rw [← map_add, ← map_add]
    convert map_zero X
    refine Subtype.ext ?_
    rw [Submodule.coe_add, Submodule.coe_add, coe_act, coe_act, coe_act, ev_dd_apply, ev_dd_apply,
      ev_dd_apply]
    exact D_cyclic (a : Albert) b c
  have hc' := congrArg (fun u => transl (transl u)) hc
  simp only [map_add, map_zero] at hc'
  rw [(transl : U →ₗ[ℝ] U).map_add, (transl : U →ₗ[ℝ] U).map_add]
  linear_combination (norm := module) (3⁻¹ : ℝ) • (datum_eq h a b c + datum_eq h b c a +
    datum_eq h c a b) - (3⁻¹ : ℝ) • (p2 a b c + p2 b c a + p2 c a b) +
    (2 / 3 : ℝ) • (p3 a b c + p3 b c a + p3 c a b) - (3⁻¹ : ℝ) • hc'

end

end WeightFourDatum
