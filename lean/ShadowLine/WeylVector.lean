/-
"The Shadow Line", Section 4.3 and Appendix A.1, the Weyl vector of `F₄`, and Section 5,
Proposition 5.1.

The positive roots are the three families of Appendix A.1, as vectors with rational coordinates in
the basis `e₁, …, e₄`. All statements are finite computations. That these 24 vectors deserve the
name is part of the file: with their negatives they are closed under reflections and the pairings
are integers (`root_system`), every one of them is a combination of the four simple roots with
nonnegative integer coefficients (`positive_system`), and the Cartan matrix of the simple roots is
the matrix `F₄` of Mathlib (`cartan_matrix`). The same is shown for the roots of `Spin(9)`.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

namespace ShadowLine

open Finset Matrix
open scoped Quaternion

/-! ### The roots -/

/-- The first family, `e_i ± e_j` with `i < j`: the positive long roots. -/
def longRoots : Finset (Fin 4 → ℚ) :=
  (univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2).biUnion fun p =>
    {Pi.single p.1 1 + Pi.single p.2 1, Pi.single p.1 1 - Pi.single p.2 1}

/-- The second family, the four vectors `e_i`. -/
def unitRoots : Finset (Fin 4 → ℚ) := univ.image fun i => Pi.single i 1

/-- The third family, the vectors `½(e₁ ± e₂ ± e₃ ± e₄)`. -/
def spinorRoots : Finset (Fin 4 → ℚ) :=
  (({1, -1} : Finset ℚ) ×ˢ ({1, -1} : Finset ℚ) ×ˢ ({1, -1} : Finset ℚ)).image fun s =>
    (1 / 2 : ℚ) • ![1, s.1, s.2.1, s.2.2]

/-- The positive roots of `F₄`, Appendix A.1. -/
def posRootsF4 : Finset (Fin 4 → ℚ) := longRoots ∪ unitRoots ∪ spinorRoots

/-- The positive roots of `Spin(9)`: the long roots and the roots `e_i`. -/
def posRootsB4 : Finset (Fin 4 → ℚ) := longRoots ∪ unitRoots

/-- The roots that belong to a set of positive roots: the vectors and their negatives. -/
def allRoots (P : Finset (Fin 4 → ℚ)) : Finset (Fin 4 → ℚ) := P ∪ P.image fun a => -a

/-- The pairing `⟨x, a^∨⟩ = 2⟨x, a⟩/⟨a, a⟩` of a vector with the coroot of `a`. -/
def coroot (x a : Fin 4 → ℚ) : ℚ := 2 * (x ⬝ᵥ a) / (a ⬝ᵥ a)

/-- The simple roots `e₂ - e₃, e₃ - e₄, e₄, ½(e₁ - e₂ - e₃ - e₄)` of `F₄`. -/
def simpleF4 : Fin 4 → Fin 4 → ℚ :=
  ![![0, 1, -1, 0], ![0, 0, 1, -1], ![0, 0, 0, 1], ![1 / 2, -1 / 2, -1 / 2, -1 / 2]]

/-- The simple roots `e₁ - e₂, e₂ - e₃, e₃ - e₄, e₄` of `Spin(9)`. -/
def simpleB4 : Fin 4 → Fin 4 → ℚ :=
  ![![1, -1, 0, 0], ![0, 1, -1, 0], ![0, 0, 1, -1], ![0, 0, 0, 1]]

/-- **Appendix A.1**: the three families have 12, 4 and 8 elements, there are 24 positive roots, and
`F₄` has 48 roots. -/
theorem card_posRoots : longRoots.card = 12 ∧ unitRoots.card = 4 ∧ spinorRoots.card = 8 ∧
    posRootsF4.card = 24 ∧ (allRoots posRootsF4).card = 48 := by decide +kernel

/-- `R` is a reduced crystallographic root system that spans `ℚ⁴`: its vectors are not zero, the
reflection in each of them maps `R` to itself, all pairings `⟨b, a^∨⟩` are integers, and two
proportional vectors of `R` are equal or opposite. -/
def IsRootSet (R : Finset (Fin 4 → ℚ)) : Prop :=
  (∀ a ∈ R, a ≠ 0 ∧ ∀ b ∈ R, b - coroot b a • a ∈ R ∧ (∃ m : ℤ, coroot b a = m) ∧
    ((∃ c : ℚ, b = c • a) → b = a ∨ b = -a)) ∧
  Submodule.span ℚ (R : Set (Fin 4 → ℚ)) = ⊤

/-! For the finite checks the roots are multiplied by 2 and written as quadruples of integers. -/

/-- A quadruple of integers. -/
private abbrev Q4 := ℤ × ℤ × ℤ × ℤ

/-- The inner product of two quadruples. -/
private def dot4 (v w : Q4) : ℤ :=
  v.1 * w.1 + v.2.1 * w.2.1 + v.2.2.1 * w.2.2.1 + v.2.2.2 * w.2.2.2

/-- The vector `w - m v`. -/
private def sub4 (m : ℤ) (v w : Q4) : Q4 :=
  (w.1 - m * v.1, w.2.1 - m * v.2.1, w.2.2.1 - m * v.2.2.1, w.2.2.2 - m * v.2.2.2)

/-- The vector with half the coordinates. -/
private def half (v : Q4) : Fin 4 → ℚ := ![v.1 / 2, v.2.1 / 2, v.2.2.1 / 2, v.2.2.2 / 2]

/-- The roots of `F₄`, multiplied by 2, are the vectors `v` with entries of equal parity and with
`v · v = 4` or `v · v = 8`. For the roots of `Spin(9)` the entries are even. With `p = 2` the
function tests the first property, and with `p = 1` the second. -/
private def isRoot (p : ℤ) (v : Q4) : Bool :=
  (dot4 v v == 4 || dot4 v v == 8) && (p * v.1) % 2 == 0 && (v.1 + v.2.1) % 2 == 0 &&
    (v.1 + v.2.2.1) % 2 == 0 && (v.1 + v.2.2.2) % 2 == 0

/-- The roots, multiplied by 2. -/
private def roots4 (p : ℤ) : List Q4 :=
  (([-2, -1, 0, 1, 2] : List ℤ).flatMap fun a => ([-2, -1, 0, 1, 2] : List ℤ).flatMap fun b =>
    ([-2, -1, 0, 1, 2] : List ℤ).flatMap fun c => ([-2, -1, 0, 1, 2] : List ℤ).map fun d =>
      (a, b, c, d)).filter (isRoot p)

/-- The properties of a root system for the integer vectors. -/
private def check (p : ℤ) : Bool := (roots4 p).all fun v => dot4 v v != 0 && (roots4 p).all fun w =>
  2 * dot4 w v / dot4 v v * dot4 v v == 2 * dot4 w v &&
    isRoot p (sub4 (2 * dot4 w v / dot4 v v) v w) &&
    (dot4 w v * dot4 w v != dot4 v v * dot4 w w || w == v || w == sub4 2 v v)

private lemma check_F4 : check 2 = true := by decide +kernel

private lemma check_B4 : check 1 = true := by decide +kernel

private lemma allRoots_F4 : allRoots posRootsF4 = ((roots4 2).map half).toFinset := by
  decide +kernel

private lemma allRoots_B4 : allRoots posRootsB4 = ((roots4 1).map half).toFinset := by
  decide +kernel

private lemma mem_roots4 {p : ℤ} {v : Q4} (h : isRoot p v = true) : v ∈ roots4 p := by
  have h1 : ∀ {x : ℤ}, x * x ≤ 8 → x ∈ ([-2, -1, 0, 1, 2] : List ℤ) := fun {x} hx => by
    have h2 : x ≤ 2 := by nlinarith
    have h3 : -2 ≤ x := by nlinarith
    interval_cases x <;> decide
  have h2 : dot4 v v ≤ 8 := by
    simp only [isRoot, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    omega
  obtain ⟨a, b, c, d⟩ := v
  simp only [dot4] at h2
  refine List.mem_filter.2 ⟨?_, h⟩
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  exact ⟨a, h1 (by nlinarith [mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]),
    b, h1 (by nlinarith [mul_self_nonneg a, mul_self_nonneg c, mul_self_nonneg d]),
    c, h1 (by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg d]),
    d, h1 (by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]), rfl, rfl, rfl,
    rfl⟩

private lemma half_dot (v w : Q4) : half v ⬝ᵥ half w = (dot4 v w : ℚ) / 4 := by
  simp only [half, dot4, dotProduct, Fin.sum_univ_four]
  norm_num; ring

private lemma half_sub (m : ℤ) (v w : Q4) : half (sub4 m v w) = half w - (m : ℚ) • half v := by
  funext i
  fin_cases i <;> simp [half, sub4] <;> ring

private lemma isRootSet_of_check {p : ℤ} {R : Finset (Fin 4 → ℚ)}
    (hR : R = ((roots4 p).map half).toFinset) (hc : check p = true)
    (hs : ∀ i, (Pi.single i 1 : Fin 4 → ℚ) ∈ R) : IsRootSet R := by
  have hm : ∀ {a}, a ∈ R ↔ ∃ v ∈ roots4 p, half v = a := fun {a} => by
    rw [hR, List.mem_toFinset, List.mem_map]
  constructor
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := hm.1 ha
    have h := List.all_eq_true.1 hc v hv
    rw [Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at h
    have hq : (dot4 v v : ℚ) ≠ 0 := by exact_mod_cast h.1
    refine ⟨fun h0 => ?_, fun b hb => ?_⟩
    · have h1 := half_dot v v
      rw [h0, zero_dotProduct] at h1
      exact hq (by linarith)
    obtain ⟨w, hw, rfl⟩ := hm.1 hb
    have h1 := h.2 w hw
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h1
    obtain ⟨⟨h2, h3⟩, h4⟩ := h1
    have h5 : coroot (half w) (half v) = ((2 * dot4 w v / dot4 v v : ℤ) : ℚ) := by
      have h6 : ((2 * dot4 w v / dot4 v v : ℤ) : ℚ) * dot4 v v = 2 * dot4 w v := by
        exact_mod_cast h2
      rw [coroot, half_dot, half_dot, div_eq_iff (div_ne_zero hq four_ne_zero)]
      linarith
    refine ⟨hm.2 ⟨_, mem_roots4 h3, by rw [half_sub, h5]⟩, ⟨_, h5⟩, ?_⟩
    rintro ⟨c, hc⟩
    have h7 : dot4 w v * dot4 w v = dot4 v v * dot4 w w := by
      have e1 := half_dot w v
      have e2 := half_dot w w
      have e3 := half_dot v v
      rw [hc, smul_dotProduct, smul_eq_mul, e3] at e1
      rw [hc, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, e3] at e2
      have e4 : (dot4 w v : ℚ) = c * dot4 v v := by linarith
      have e5 : (dot4 w w : ℚ) = c * (c * dot4 v v) := by linarith
      have e6 : (dot4 w v : ℚ) * dot4 w v = dot4 v v * dot4 w w := by rw [e4, e5]; ring
      exact_mod_cast e6
    rcases h4 with (h4 | h4) | h4
    · exact absurd h7 h4
    · exact Or.inl (by rw [h4])
    · right
      rw [h4, half_sub]; push_cast; module
  · rw [eq_top_iff, ← (Pi.basisFun ℚ (Fin 4)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ?_
    rw [Pi.basisFun_apply]
    exact hs i

/-- The 48 vectors form a root system. -/
theorem root_system : IsRootSet (allRoots posRootsF4) :=
  isRootSet_of_check allRoots_F4 check_F4 (by decide +kernel)

/-- The coordinates of a vector in the simple roots of `F₄`. -/
def coeffF4 (a : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![a 0 + a 1, 2 * a 0 + a 1 + a 2, 3 * a 0 + a 1 + a 2 + a 3, 2 * a 0]

/-- Every positive root of `F₄` is a combination of the simple roots with nonnegative integer
coefficients, and the simple roots are positive roots. -/
theorem positive_system : (∀ i, simpleF4 i ∈ posRootsF4) ∧
    ∀ a ∈ posRootsF4, ∃ n : Fin 4 → ℕ, a = ∑ i, n i • simpleF4 i := by
  refine ⟨by decide +kernel, fun a ha => ⟨fun i => (coeffF4 a i).num.toNat, ?_⟩⟩
  revert a; decide +kernel

/-- The Cartan matrix of the simple roots `e₂ - e₃, e₃ - e₄, e₄, ½(e₁ - e₂ - e₃ - e₄)` is the matrix
of type `F₄`. -/
theorem cartan_matrix : ∀ i j, coroot (simpleF4 i) (simpleF4 j) = CartanMatrix.F₄ i j := by
  decide +kernel

/-! ### The Weyl vector -/

/-- Half the sum of a set of positive roots. -/
def halfSum (P : Finset (Fin 4 → ℚ)) : Fin 4 → ℚ := (1 / 2 : ℚ) • ∑ a ∈ P, a

/-- **Equation (7)** and Appendix A.1: the Weyl vector of `F₄` is `(11/2, 5/2, 3/2, 1/2)`. -/
theorem rhoF4 : halfSum posRootsF4 = ![11 / 2, 5 / 2, 3 / 2, 1 / 2] := by decide +kernel

/-- Appendix A.1, the defining property: `⟨ρ, α^∨⟩ = 1` for the four simple roots, and `ρ` is the
only vector with this property. -/
theorem rho_coroot (x : Fin 4 → ℚ) :
    (∀ i, coroot x (simpleF4 i) = 1) ↔ x = halfSum posRootsF4 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp only [coroot, simpleF4, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    rw [rhoF4]
    funext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    rw [rhoF4]
    decide +kernel

/-- **Equation (8)**: the gaps `1, 1, 3`. -/
theorem gaps : halfSum posRootsF4 2 - halfSum posRootsF4 3 = 1 ∧
    halfSum posRootsF4 1 - halfSum posRootsF4 2 = 1 ∧
    halfSum posRootsF4 0 - halfSum posRootsF4 1 = 3 := by
  rw [rhoF4]; decide +kernel

/-- Section 4.4: the two unit gaps are the values `⟨ρ, α⟩` for the long simple roots `e₃ - e₄` and
`e₂ - e₃`. The pairing of `ρ` with the short simple root `½(e₁ - e₂ - e₃ - e₄)` is `1/2`, which is
`ρ₁ = ρ₂ + ρ₃ + ρ₄ + 1`. -/
theorem gaps_from_roots : halfSum posRootsF4 ⬝ᵥ simpleF4 1 = 1 ∧
    halfSum posRootsF4 ⬝ᵥ simpleF4 0 = 1 ∧ halfSum posRootsF4 ⬝ᵥ simpleF4 3 = 1 / 2 ∧
    halfSum posRootsF4 0 =
      halfSum posRootsF4 1 + halfSum posRootsF4 2 + halfSum posRootsF4 3 + 1 := by
  rw [rhoF4]; decide +kernel

/-! ### The part of `Spin(9)` -/

/-- The long roots and the roots `e_i`, with their negatives, form a root system with the Cartan
matrix of type `B₄`, the type of `Spin(9)`; it has 32 roots, and `32 + 4 = 36`. -/
theorem root_system_B4 : IsRootSet (allRoots posRootsB4) ∧ (allRoots posRootsB4).card = 32 ∧
    (∀ i, simpleB4 i ∈ posRootsB4) ∧
    (∀ a ∈ posRootsB4, ∃ n : Fin 4 → ℕ, a = ∑ i, n i • simpleB4 i) ∧
    ∀ i j, coroot (simpleB4 i) (simpleB4 j) = CartanMatrix.B 4 i j := by
  refine ⟨isRootSet_of_check allRoots_B4 check_B4 (by decide +kernel), by decide +kernel,
    by decide +kernel, fun a ha => ⟨fun i =>
      (![a 0, a 0 + a 1, a 0 + a 1 + a 2, a 0 + a 1 + a 2 + a 3] i).num.toNat, ?_⟩,
    by decide +kernel⟩
  revert a; decide +kernel

/-- Section 4.4: `ρ_{F₄} = ρ_{Spin(9)} + (2,0,0,0)`, where `ρ_{Spin(9)} = (7/2, 5/2, 3/2, 1/2)` and
`(2,0,0,0)` is the half-sum of the eight positive roots `½(e₁ ± e₂ ± e₃ ± e₄)`. -/
theorem rho_spin9 : halfSum posRootsB4 = ![7 / 2, 5 / 2, 3 / 2, 1 / 2] ∧
    posRootsF4 \ posRootsB4 = spinorRoots ∧ halfSum spinorRoots = ![2, 0, 0, 0] ∧
    halfSum posRootsF4 = halfSum posRootsB4 + ![2, 0, 0, 0] := by decide +kernel

/-- The eight remaining roots and their negatives are the sixteen vectors
`½(±e₁ ± e₂ ± e₃ ± e₄)`. -/
theorem spinor_weights (a : Fin 4 → ℚ) :
    a ∈ allRoots spinorRoots ↔ ∀ i, a i = 1 / 2 ∨ a i = -1 / 2 := by
  constructor
  · revert a; decide +kernel
  · intro h
    have h1 : ∀ i, a i ∈ ({1 / 2, -1 / 2} : Finset ℚ) := fun i => by simpa using h i
    have h2 : a ∈ Fintype.piFinset fun _ : Fin 4 => ({1 / 2, -1 / 2} : Finset ℚ) :=
      Fintype.mem_piFinset.2 h1
    have h3 : (Fintype.piFinset fun _ : Fin 4 => ({1 / 2, -1 / 2} : Finset ℚ)) ⊆
        allRoots spinorRoots := by decide +kernel
    exact h3 h2

/-! ### Table 2 and Proposition 5.1 -/

/-- The half-sum of the positive roots of the hyperbolic space `ℝH^n`, `ρ = (n-1)/2`. -/
def rhoHyp (n : ℕ) : ℚ := (n - 1) / 2

/-- Path A: the components of the Weyl vector of `F₄` in increasing order. -/
def pathA (j : Fin 4) : ℚ := halfSum posRootsF4 j.rev

/-- The dimensions of the four division algebras. -/
def hurwitzDim : Fin 4 → ℕ := ![1, 2, 4, 8]

/-- Path B: `ρ = (n-1)/2` for the space `ℝH^n` with `n = 2 dim 𝕂`. -/
def pathB (j : Fin 4) : ℚ := rhoHyp (2 * hurwitzDim j)

/-- The table "The four Weyl-vector channels": the values of `ρ`, which are the weights `k`, the
values `α = (k-1)/2` and `2 - k`, and the spaces `ℝH²`, `ℝH⁴`, `ℝH⁶`, `ℝH¹²`. -/
theorem channels : (∀ j, pathA j = ![1 / 2, 3 / 2, 5 / 2, 11 / 2] j) ∧
    (∀ j, (pathA j - 1) / 2 = ![-1 / 4, 1 / 4, 3 / 4, 9 / 4] j) ∧
    (∀ j, 2 - pathA j = ![3 / 2, 1 / 2, -1 / 2, -7 / 2] j) ∧
    ∀ j, pathA j = rhoHyp (![2, 4, 6, 12] j) := by
  simp only [pathA, rhoF4]; decide +kernel

/-- The dimensions `1, 2, 4` of `ℝ`, `ℂ`, `ℍ`. -/
theorem hurwitzDim_eq : hurwitzDim 0 = Module.finrank ℝ ℝ ∧ hurwitzDim 1 = Module.finrank ℝ ℂ ∧
    hurwitzDim 2 = Module.finrank ℝ ℍ[ℝ] := by
  refine ⟨by simp [hurwitzDim], by simp [hurwitzDim, Complex.finrank_real_complex], ?_⟩
  rw [Quaternion.finrank_eq_four]; rfl

/-- **Proposition 5.1** (shared base, distinct continuations): the path `1/2, 3/2, 5/2, 11/2` read
from the Weyl vector of `F₄` and the path `1/2, 3/2, 7/2, 15/2` of the division algebras agree in
the first two values and differ in the third, `5/2` against `7/2` (and in the fourth). -/
theorem two_paths : (∀ j, pathA j = ![1 / 2, 3 / 2, 5 / 2, 11 / 2] j) ∧
    (∀ j, pathB j = ![1 / 2, 3 / 2, 7 / 2, 15 / 2] j) ∧
    pathA 0 = pathB 0 ∧ pathA 1 = pathB 1 ∧ pathA 2 ≠ pathB 2 ∧ pathA 3 ≠ pathB 3 := by
  simp only [pathA, rhoF4]; decide +kernel

end ShadowLine
