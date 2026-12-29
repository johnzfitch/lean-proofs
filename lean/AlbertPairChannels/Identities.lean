/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra", the cubic
identities of Proposition 2.3 (those that do not need a diagonal form) and Proposition 2.7.

`x# ∘ x = N(x) e` is checked entry by entry with the alternative laws of the octonions. The
formulas for `x#`, `N(x)`, `⟨x#, x⟩` and `x × y` follow, and with them the symmetric trilinear
form `d_N`.
-/
import AlbertPairChannels.Norm

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J

/-! ### Indices modulo three -/

lemma i11 (k : Fin 3) : k + 1 + 1 = k + 2 := by revert k; decide
lemma i12 (k : Fin 3) : k + 1 + 2 = k := by revert k; decide
lemma i21 (k : Fin 3) : k + 2 + 1 = k := by revert k; decide
lemma i22 (k : Fin 3) : k + 2 + 2 = k + 1 := by revert k; decide

lemma sum_cyc {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) (k : Fin 3) :
    ∑ i, f i = f k + f (k + 1) + f (k + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases k
  · rfl
  · change _ = f 1 + f 2 + f 0; abel
  · change _ = f 2 + f 0 + f 1; abel

lemma tr_cyc (x : J) (k : Fin 3) : tr x = x.dg k + x.dg (k + 1) + x.dg (k + 2) := by
  rw [← sum_cyc x.dg k, Fin.sum_univ_three]; rfl

lemma nrm_cyc (x : J) (k : Fin 3) : nrm x = x.dg k * x.dg (k + 1) * x.dg (k + 2) -
    x.dg k * Oct.normSq (x.en k) - x.dg (k + 1) * Oct.normSq (x.en (k + 1)) -
    x.dg (k + 2) * Oct.normSq (x.en (k + 2)) +
    2 * ((x.en k * x.en (k + 1)) * x.en (k + 2)).re := by
  rw [nrm]
  fin_cases k
  · rfl
  · change _ = x.dg 1 * x.dg 2 * x.dg 0 - x.dg 1 * Oct.normSq (x.en 1) -
      x.dg 2 * Oct.normSq (x.en 2) - x.dg 0 * Oct.normSq (x.en 0) +
      2 * ((x.en 1 * x.en 2) * x.en 0).re
    rw [re_cyc (x.en 0)]; ring
  · change _ = x.dg 2 * x.dg 0 * x.dg 1 - x.dg 2 * Oct.normSq (x.en 2) -
      x.dg 0 * Oct.normSq (x.en 0) - x.dg 1 * Oct.normSq (x.en 1) +
      2 * ((x.en 2 * x.en 0) * x.en 1).re
    rw [re_cyc (x.en 2)]; ring

/-! ### The adjoint -/

/-- `x# ∘ x = N(x) e`. -/
theorem sharp_mul_self (x : J) : sharp x * x = nrm x • (1 : J) := by
  refine J.ext (fun k => ?_) fun k => ?_
  · rw [dg_mul, dg_smul, dg_one, nrm_cyc x k]
    simp only [dg_sharp, en_sharp, i11, i12, i21, i22, sub_eq_add_neg, inn_add_left, ← neg_smul,
      inn_smul_left, inn_self]
    rw [inn_comm _ (x.en (k + 1)), inn_comm _ (x.en (k + 2)), inn_star_mul, inn_star_mul,
      ← re_cyc (x.en k), ← re_cyc (x.en (k + 2)), re_cyc (x.en (k + 2))]
    ring
  · rw [en_mul, en_smul, en_one, smul_zero]
    simp only [dg_sharp, en_sharp, i11, i12, i21, i22, sub_mul, mul_sub, star_sub, smul_mul_oct,
      mul_smul_oct, star_star_mul_mul, star_mul_star_mul, oct_star_smul]
    module

/-- `x# = x ∘ x - p₁ x + σ₂(x) e`. -/
theorem sharp_eq (x : J) : sharp x = x * x - tr x • x + sig x • (1 : J) := by
  have hs : ∀ k : Fin 3, sig x = x.dg k * x.dg (k + 1) + x.dg (k + 1) * x.dg (k + 2) +
      x.dg (k + 2) * x.dg k - Oct.normSq (x.en k) - Oct.normSq (x.en (k + 1)) -
      Oct.normSq (x.en (k + 2)) := fun k => by
    rw [sig, tr_mul_self, sum_cyc _ k, sum_cyc _ k, tr_cyc x k]; ring
  refine J.ext (fun k => ?_) fun k => ?_
  · rw [dg_add, dg_sub, dg_smul, dg_smul, dg_mul, dg_sharp, dg_one, inn_self, inn_self, hs k,
      tr_cyc x k]
    ring
  · rw [en_add, en_sub, en_smul, en_smul, en_mul, en_sharp, en_one, tr_cyc x k]
    module

/-- `tr x# = σ₂(x)`. -/
theorem tr_sharp (x : J) : tr (sharp x) = sig x := by
  rw [sharp_eq, map_add, map_sub, map_smul, map_smul, tr_one, sig, smul_eq_mul, smul_eq_mul]; ring

/-- `⟨x#, x⟩ = 3 N(x)`. -/
theorem inner_sharp_self (x : J) : inner ℝ (sharp x) x = 3 * nrm x := by
  rw [inner_eq, sharp_mul_self, map_smul, tr_one, smul_eq_mul, mul_comm]

/-- Newton's formula for the determinant, `6 N = p₁³ - 3 p₁ p₂ + 2 p₃`. -/
theorem newton (x : J) :
    nrm x = (tr x ^ 3 - 3 * tr x * tr (x * x) + 2 * tr (x * (x * x))) / 6 := by
  have h := congrArg tr (sharp_mul_self x)
  rw [sharp_eq, add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, map_add, map_sub,
    map_smul, map_smul, map_smul, tr_one, sig, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_comm (x * x) x] at h
  linarith

/-- The Cayley-Hamilton relation `x³ - p₁ x² + σ₂(x) x - N(x) e = 0`. -/
theorem cayley_hamilton (x : J) :
    x * (x * x) - tr x • (x * x) + sig x • x - nrm x • (1 : J) = 0 := by
  rw [← sharp_mul_self, sharp_eq, add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul,
    mul_comm (x * x) x, sub_self]

/-! ### The cross product and the trilinear form -/

/-- `x × y = 2 x ∘ y - tr(x) y - tr(y) x + (tr x tr y - ⟨x, y⟩) e`. -/
theorem cross_eq (x y : J) : cross x y = (2 : ℝ) • (x * y) - tr x • y - tr y • x +
    (tr x * tr y - inner ℝ x y) • (1 : J) := by
  rw [cross, sharp_eq, sharp_eq, sharp_eq, sig, sig, sig, inner_eq]
  simp only [mul_add, add_mul, map_add, mul_comm y x]
  module

/-- **Proposition 2.7.** `tr (x × y) = tr x tr y - ⟨x, y⟩`. -/
theorem tr_cross (x y : J) : tr (cross x y) = tr x * tr y - inner ℝ x y := by
  rw [cross_eq, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul, tr_one,
    inner_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- **Proposition 2.7**, second form: on `V` the trace of the cross product is `-⟨u, v⟩`. -/
theorem tr_cross_of_tr_zero {u v : J} (hu : tr u = 0) :
    tr (cross u v) = -inner ℝ u v := by rw [tr_cross, hu]; ring

lemma cross_self (x : J) : cross x x = (2 : ℝ) • sharp x := by
  rw [cross_eq, sharp_eq, sig, inner_eq]; module

lemma cross_comm (x y : J) : cross x y = cross y x := by
  rw [cross_eq, cross_eq, mul_comm x y, real_inner_comm]; module

lemma sharp_add (x y : J) : sharp (x + y) = sharp x + cross x y + sharp y := by rw [cross]; abel

/-- The cross product as a bilinear map. -/
noncomputable def crossL : J →ₗ[ℝ] J →ₗ[ℝ] J := LinearMap.mk₂ ℝ cross
  (fun x y z => by simp only [cross_eq, add_mul, map_add, inner_add_left]; module)
  (fun r x y => by
    simp only [cross_eq, smul_mul_assoc, map_smul, real_inner_smul_left, smul_eq_mul]; module)
  (fun x y z => by simp only [cross_eq, mul_add, map_add, inner_add_right]; module)
  (fun r x y => by
    simp only [cross_eq, mul_smul_comm, map_smul, real_inner_smul_right, smul_eq_mul]; module)

@[simp] lemma crossL_apply (x y : J) : crossL x y = cross x y := rfl

lemma inner_cross (x y z : J) : inner ℝ (cross x y) z =
    2 * tr ((x * y) * z) - tr x * inner ℝ y z - tr y * inner ℝ x z - tr z * inner ℝ x y +
      tr x * tr y * tr z := by
  rw [cross_eq, inner_add_left, inner_sub_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, inner_one_left,
    inner_eq (x * y)]
  ring

/-- `⟨x × y, z⟩` is symmetric in the three arguments. -/
lemma inner_cross_right (x y z : J) : inner ℝ (cross x y) z = inner ℝ x (cross y z) := by
  rw [real_inner_comm (cross y z) x, inner_cross, inner_cross, mul_comm (y * z) x, ← tr_assoc,
    real_inner_comm x z, real_inner_comm x y]
  ring

/-- The symmetric trilinear form `d_N`, normalized by `⟨x × y, z⟩ = 6 d_N(x, y, z)`. -/
noncomputable def dN (x y z : J) : ℝ := inner ℝ (cross x y) z / 6

lemma inner_cross_dN (x y z : J) : inner ℝ (cross x y) z = 6 * dN x y z := by rw [dN]; ring

/-- `d_N(x, x, x) = N(x)`. -/
theorem dN_self (x : J) : dN x x x = nrm x := by
  rw [dN, cross_self, real_inner_smul_left, inner_sharp_self]; ring

lemma dN_comm (x y z : J) : dN x y z = dN y x z := by rw [dN, cross_comm, dN]

lemma dN_rotate (x y z : J) : dN x y z = dN y z x := by
  rw [dN, inner_cross_right, real_inner_comm, dN]

/-- `⟨x, x × v⟩ = 2 ⟨x#, v⟩`. -/
theorem inner_cross_self (x v : J) : inner ℝ x (cross x v) = 2 * inner ℝ (sharp x) v := by
  rw [← inner_cross_right, cross_self, real_inner_smul_left]

/-- The expansion of the determinant. -/
lemma nrm_add (x y : J) :
    nrm (x + y) = nrm x + inner ℝ (sharp x) y + inner ℝ x (sharp y) + nrm y := by
  have h : ∀ z, 3 * nrm z = inner ℝ (sharp z) z := fun z => (inner_sharp_self z).symm
  have h1 : inner ℝ (cross x y) x = 2 * inner ℝ (sharp x) y := by
    rw [real_inner_comm, inner_cross_self]
  have h2 : inner ℝ (cross x y) y = 2 * inner ℝ x (sharp y) := by
    rw [real_inner_comm, cross_comm, inner_cross_self, real_inner_comm]
  have := h (x + y)
  rw [sharp_add, inner_add_left, inner_add_left, inner_add_right, inner_add_right, inner_add_right,
    h1, h2, ← h, ← h, real_inner_comm x (sharp y)] at this
  linarith

lemma sharp_smul (r : ℝ) (x : J) : sharp (r • x) = r ^ 2 • sharp x := by
  simp only [sharp_eq, sig, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]; module

lemma nrm_smul (r : ℝ) (x : J) : nrm (r • x) = r ^ 3 * nrm x := by
  have h1 := inner_sharp_self (r • x)
  rw [sharp_smul, real_inner_smul_left, real_inner_smul_right, inner_sharp_self] at h1
  linarith

@[simp] lemma nrm_one : nrm (1 : J) = 1 := by
  have := newton 1
  rw [mul_one, mul_one, tr_one] at this
  rw [this]; norm_num

/-- The linearization of `x# ∘ x = N(x) e`. -/
lemma cross_mul_add (x y : J) :
    cross x y * x + sharp x * y = inner ℝ (sharp x) y • (1 : J) := by
  have hA : ∀ y : J, (cross x y * x + sharp x * y - inner ℝ (sharp x) y • (1 : J)) +
      (cross x y * y + sharp y * x - inner ℝ x (sharp y) • (1 : J)) = 0 := fun y => by
    have h := sharp_mul_self (x + y)
    rw [nrm_add, sharp_add, add_smul, add_smul, add_smul, ← sharp_mul_self, ← sharp_mul_self,
      add_mul, add_mul, mul_add, mul_add, mul_add, ← sub_eq_zero] at h
    rw [← h]; abel
  have h1 := hA y
  have h2 := hA (-y)
  have e1 : cross x (-y) = -cross x y := (crossL x).map_neg y
  have e2 : sharp (-y) = sharp y := by
    have := sharp_smul (-1) y
    rw [neg_one_smul] at this; rw [this]; norm_num
  rw [e1, e2, neg_mul, mul_neg, inner_neg_right, neg_mul_neg] at h2
  have h3 := congrArg₂ (· - ·) h1 h2
  rw [sub_self, neg_smul] at h3
  have h4 : (2 : ℝ) • (cross x y * x + sharp x * y - inner ℝ (sharp x) y • (1 : J)) = 0 := by
    rw [← h3]; module
  exact sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_left two_ne_zero)

/-- `P(x) y = ⟨x, y⟩ x - x# × y`. -/
lemma P_eq (x y : J) : P x y = inner ℝ x y • x - cross (sharp x) y := by
  have h := cross_mul_add x y
  rw [P_apply]
  rw [cross_eq x y, sharp_eq x] at h
  rw [cross_eq, tr_sharp, sharp_eq x]
  simp only [add_mul, sub_mul, smul_mul_assoc, one_mul] at h ⊢
  rw [mul_comm (x * y) x, mul_comm y x] at h
  rw [← sub_eq_zero] at h ⊢
  rw [← h]; module

end AlbertPairChannels
