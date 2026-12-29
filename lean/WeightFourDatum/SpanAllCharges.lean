/-
"The Weight-Four Datum", Lemma 4.1 for every central charge, in particular for `c = -6`.

`span_exact` shows that all five modules `1`, **26**, **52**, **273**, **324** occur in the span `M`
if `2 r + 4 m ≠ 1/6`, that is `c ≠ -6` for `r = c/24` and `m = 1/6`. Here we prove what holds for
every `c`. The modules `1`, **26**, **52**, **273** always occur (`span_occur`). The composites
`∑ X_c(-1) X_d` with `∑ c ⊗ d` in the summand `S324` of `Sym²V` are annihilated by `w_(2)` and
`w_(3)` (`comp_S324_primary`), and at `2 r + 4 m = 1/6` also by all `X_a(3)`
(`prod_three_S324_critical`). This is why the proof of `span_exact` does not reach `c = -6`. The
vectors of `S324` whose composite is zero form an invariant subspace (`ker_compX_invariant`). Since
`S324` is irreducible, the composites from `S324` are all zero or the **324** occurs
(`span_324_dichotomy`). Which of the two holds at `c = -6` is not decided by the products of the
fields `X`.
-/
import WeightFourDatum.ExactSpan

namespace WeightFourDatum

noncomputable section

open Albert VertexAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [VertexAlgebra U]
variable {X : V →ₗ[ℝ] U} {A : f4 →ₗ[ℝ] U} {B : W273 →ₗ[ℝ] U} {w : U} {r m : ℝ}
variable {ρ : Representation ℝ F4 U}

/-- **Lemma 4.1** for every central charge (Proposition I.3). Let `w` be a vector with
`w_(0) = L_{-1}` and `w_(1) w = 2 w`, and let `X`, `A`, `B` be injective of the weights 2, 3, 3.
Then the modules `1`, **26**, **52** and **273** occur in the span `M`: `L_{-1}² w ≠ 0`, and the
maps `a ↦ L_{-1}² X_a`, `D ↦ L_{-1} A_D`, `u ↦ L_{-1} B_u` are injective. No condition on the
constants `r` and `m` of `XProducts` is used, so this holds for the carriers of Theorem 5.3 of
"The Albert-Griess Carrier" with every central charge `c ≠ 0`, also for `c = -6`. -/
theorem span_occur (hX : Function.Injective X) (hA : Function.Injective A)
    (hB : Function.Injective B) (hw0 : ∀ u, prod 0 w u = transl u)
    (hww : prod 1 w w = (2 : ℝ) • w) (hwX : ∀ a, prod 1 w (X a) = (2 : ℝ) • X a)
    (hwA : ∀ D, prod 1 w (A D) = (3 : ℝ) • A D) (hwB : ∀ u, prod 1 w (B u) = (3 : ℝ) • B u) :
    transl (transl w) ≠ 0 ∧
    Function.Injective ((transl : U →ₗ[ℝ] U) ∘ₗ (transl : U →ₗ[ℝ] U) ∘ₗ X) ∧
    Function.Injective ((transl : U →ₗ[ℝ] U) ∘ₗ A) ∧
    Function.Injective ((transl : U →ₗ[ℝ] U) ∘ₗ B) := by
  refine ⟨fun h0 => ?_, ?_, transl_comp_injective hA three_ne_zero hwA,
    transl_comp_injective hB three_ne_zero hwB⟩
  · have h1 : w = 0 := eq_zero_of_transl_eq_zero two_ne_zero hww
      (eq_zero_of_transl_eq_zero (w := w) (r := 2 + 1) (by norm_num) (weight_transl hw0 hww) h0)
    obtain ⟨a, ha⟩ : ∃ a : V, a ≠ 0 := by
      have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_V]; norm_num)
      exact exists_ne 0
    have h2 := hwX a
    rw [h1, map_zero, LinearMap.zero_apply, eq_comm, smul_eq_zero, or_iff_right two_ne_zero] at h2
    exact ha (hX (h2.trans (map_zero X).symm))
  · exact transl_comp_injective (l := 2 + 1) (transl_comp_injective hX two_ne_zero hwX)
      (by norm_num) fun a => weight_transl hw0 (hwX a)

/-! ### The composites from `S324` -/

/-- The products `X_a(n) X_b`, as a linear map on `V ⊗ V`. For `n = -1` this is `compX`. -/
def prodXX (n : ℤ) (X : V →ₗ[ℝ] U) : V ⊗[ℝ] V →ₗ[ℝ] U :=
  TensorProduct.lift ((prod n ∘ₗ X).compl₂ X)

@[simp] lemma prodXX_tmul (n : ℤ) (a b : V) :
    prodXX n X (a ⊗ₜ[ℝ] b) = prod n (X a) (X b) := rfl

/-- The modes `w_(2)` and `w_(3)` on a composite of two primary fields of weight two:
`w_(2) X_c(-1) X_d = 3 X_c(0) X_d` and `w_(3) X_c(-1) X_d = 4 X_c(1) X_d`. -/
lemma w_modes_comp (hw0 : ∀ u, prod 0 w u = transl u) (hw1 : ∀ a, prod 1 w (X a) = (2 : ℝ) • X a)
    (hw2 : ∀ a, prod 2 w (X a) = 0) (hw3 : ∀ a, prod 3 w (X a) = 0)
    (hw4 : ∀ (k : ℤ) (a : V), 4 ≤ k → prod k w (X a) = 0) (c d : V) :
    prod 2 w (prod (-1) (X c) (X d)) = (3 : ℝ) • prod 0 (X c) (X d) ∧
      prod 3 w (prod (-1) (X c) (X d)) = (4 : ℝ) • prod 1 (X c) (X d) := by
  have c22 : Ring.choose (2 : ℤ) 2 = 1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Ring.choose_natCast]; rfl
  have c23 : Ring.choose (2 : ℤ) 3 = 0 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Ring.choose_natCast]; rfl
  have c32 : Ring.choose (3 : ℤ) 2 = 3 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, Ring.choose_natCast]; rfl
  have c33 : Ring.choose (3 : ℤ) 3 = 1 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, Ring.choose_natCast]; rfl
  refine ⟨?_, ?_⟩
  · rw [commutator 2 (-1) w (X c) (X d) (N := 4) fun k hk => hw4 k c (by simpa using hk)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, c22, c23, Ring.choose_zero_right, Ring.choose_one_right, hw0,
      hw1, hw2, transl_prod, map_zero, map_smul, LinearMap.zero_apply, LinearMap.smul_apply,
      smul_zero, add_zero, show (2 + -1 - 0 : ℤ) = 1 from rfl, show (2 + -1 - 1 : ℤ) = 0 from rfl,
      show (1 - 1 : ℤ) = 0 from rfl, ← Int.cast_smul_eq_zsmul ℝ]
    push_cast
    module
  · rw [commutator 3 (-1) w (X c) (X d) (N := 4) fun k hk => hw4 k c (by simpa using hk)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, c32, c33, Ring.choose_zero_right, Ring.choose_one_right, hw0,
      hw1, hw2, hw3, transl_prod, map_zero, map_smul, LinearMap.zero_apply, LinearMap.smul_apply,
      smul_zero, add_zero, show (3 + -1 - 0 : ℤ) = 2 from rfl, show (3 + -1 - 1 : ℤ) = 1 from rfl,
      show (2 - 1 : ℤ) = 1 from rfl, ← Int.cast_smul_eq_zsmul ℝ]
    push_cast
    module

/-- The products `∑ X_c(1) X_d` and `∑ X_c(0) X_d` are zero if `∑ c ⊗ d` lies in `S324`. -/
lemma prodXX_S324 (h : XProducts X A B w r m) {x : V ⊗[ℝ] V} (hx : x ∈ S324) :
    prodXX 1 X x = 0 ∧ prodXX 0 X x = 0 := by
  obtain ⟨h1, h2, h3⟩ := mem_S324.1 hx
  have e1 : prodXX 1 X = X ∘ₗ mulV + m • (LinearMap.toSpanSingleton ℝ U w ∘ₗ formV) :=
    TensorProduct.ext' fun a b => by
      simp only [prodXX_tmul, h.prod_one, LinearMap.add_apply, LinearMap.comp_apply, mulV_tmul,
        LinearMap.smul_apply, formV_tmul, LinearMap.toSpanSingleton_apply, mul_smul]
  have e2 : prodXX 0 X + prodXX 0 X ∘ₗ swapV = (transl : U →ₗ[ℝ] U) ∘ₗ prodXX 1 X :=
    TensorProduct.ext' fun a b => by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, swapV_tmul, prodXX_tmul]
      rw [h.prod_zero a b, h.prod_zero b a, h.prod_one, dd_swap (a : Albert) b, wedge2_swap a b,
        starV_comm b a, real_inner_comm b a]
      simp only [map_neg]
      module
  have e3 : prodXX 1 X x = 0 := by
    rw [e1, LinearMap.add_apply, LinearMap.comp_apply, h3, map_zero, LinearMap.smul_apply,
      LinearMap.comp_apply, h2, map_zero, smul_zero, add_zero]
  refine ⟨e3, ?_⟩
  have e4 := LinearMap.congr_fun e2 x
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, h1, e3, map_zero] at e4
  have e5 : (2 : ℝ) • prodXX 0 X x = 0 := by rw [two_smul]; exact e4
  exact (smul_eq_zero.1 e5).resolve_left two_ne_zero

/-- The composites from `S324` are primary vectors: `w_(2)` and `w_(3)` annihilate
`∑ X_c(-1) X_d` if `∑ c ⊗ d` lies in `S324` and the `X_a` are primary of weight two. -/
theorem comp_S324_primary (h : XProducts X A B w r m) (hw0 : ∀ u, prod 0 w u = transl u)
    (hw1 : ∀ a, prod 1 w (X a) = (2 : ℝ) • X a) (hw2 : ∀ a, prod 2 w (X a) = 0)
    (hw3 : ∀ a, prod 3 w (X a) = 0) (hw4 : ∀ (k : ℤ) (a : V), 4 ≤ k → prod k w (X a) = 0)
    {x : V ⊗[ℝ] V} (hx : x ∈ S324) :
    prod 2 w (compX X x) = 0 ∧ prod 3 w (compX X x) = 0 := by
  have e2 : prod 2 w ∘ₗ compX X = (3 : ℝ) • prodXX 0 X := TensorProduct.ext' fun c d => by
    rw [LinearMap.comp_apply, compX_tmul, (w_modes_comp hw0 hw1 hw2 hw3 hw4 c d).1,
      LinearMap.smul_apply, prodXX_tmul]
  have e3 : prod 3 w ∘ₗ compX X = (4 : ℝ) • prodXX 1 X := TensorProduct.ext' fun c d => by
    rw [LinearMap.comp_apply, compX_tmul, (w_modes_comp hw0 hw1 hw2 hw3 hw4 c d).2,
      LinearMap.smul_apply, prodXX_tmul]
  obtain ⟨g1, g0⟩ := prodXX_S324 h hx
  have f2 := LinearMap.congr_fun e2 x
  have f3 := LinearMap.congr_fun e3 x
  rw [LinearMap.comp_apply, LinearMap.smul_apply] at f2 f3
  rw [f2, f3, g0, g1, smul_zero, smul_zero]
  exact ⟨rfl, rfl⟩

/-- **Proposition I.3** at `c = -6`. At `2 r + 4 m = 1/6`, that is at the central charge
`c = -6`, every `X_a(3)` annihilates the composites from `S324`. For the other charges `X_a(3)`
detects them (`prod_three_S324`), and this is the step of `span_exact` that needs `c ≠ -6`. -/
theorem prod_three_S324_critical (h : XProducts X A B w r m)
    (hw : ∀ a, prod 1 w (X a) = (2 : ℝ) • X a)
    (hA : ∀ (D : f4) (a : V), prod 2 (A D) (X a) = X (act D a))
    (hB : ∀ u a, prod 2 (B u) (X a) = 0) (hr : 2 * r + 4 * m = 6⁻¹) (a : V) {x : V ⊗[ℝ] V}
    (hx : x ∈ S324) : prod 3 (X a) (compX X x) = 0 := by
  rw [prod_three_S324 h hw hA hB a hx, hr, sub_self, zero_smul]

/-- The vectors of `V ⊗ V` whose composite is zero form an invariant subspace. -/
theorem ker_compX_invariant (hρ : Acts ρ X A w) (g : F4) {x : V ⊗[ℝ] V} (hx : compX X x = 0) :
    compX X (onVV g x) = 0 := by
  rw [← hρ.compX, hx, map_zero]

/-- **Proposition I.3**, the **324** for every central charge. If every invariant subspace of
`S324` is zero or all of `S324` (this is the irreducibility of `S324`, `irreducible_S324` in the
library `AlbertModules`), then the composites from `S324` are all zero, or the map
`∑ c ⊗ d ↦ ∑ X_c(-1) X_d` is injective on `S324`. In the second case the content of `M` is exactly
`{1, 26, 52, 273, 324}`, in the first it is exactly `{1, 26, 52, 273}`, by `span_occur`. -/
theorem span_324_dichotomy (hρ : Acts ρ X A w)
    (hirr : ∀ S : Submodule ℝ (V ⊗[ℝ] V), S ≤ S324 → (∀ g, ∀ x ∈ S, onVV g x ∈ S) →
      S = ⊥ ∨ S = S324) :
    (∀ x ∈ S324, compX X x = 0) ∨ ∀ x ∈ S324, compX X x = 0 → x = 0 := by
  rcases hirr (S324 ⊓ LinearMap.ker (compX X)) inf_le_left fun g x hx =>
    ⟨onVV_S324 g hx.1, LinearMap.mem_ker.2 (ker_compX_invariant hρ g (LinearMap.mem_ker.1 hx.2))⟩
    with h0 | h1
  · refine .inr fun x hx hx0 => ?_
    have h2 : x ∈ S324 ⊓ LinearMap.ker (compX X) := ⟨hx, LinearMap.mem_ker.2 hx0⟩
    rwa [h0, Submodule.mem_bot] at h2
  · refine .inl fun x hx => ?_
    rw [← h1] at hx
    exact LinearMap.mem_ker.1 hx.2

end

end WeightFourDatum
