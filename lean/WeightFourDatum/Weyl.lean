/-
"The Weight-Four Datum", Lemma 3.2, Remark 3.2 and the numbers in Lemmas 2.1 and 2.2: the root data
of `F₄` and the Casimir values read off from the Weyl vector.

Weights are given by their coordinates in the fundamental weights `ω₁, …, ω₄` (Bourbaki), and roots
and weights in the orthonormal coordinates `e₁, …, e₄`, multiplied by 2 so that the entries are
integers. All statements about single modules are finite computations.

That the numbers `weylDim` and `cas` are the dimension and the Casimir value of the irreducible
module with the given highest weight is the Weyl dimension formula and Freudenthal's formula. These
are not proved here, and Mathlib does not have them. The operators `Δ` and `Ω` themselves are
treated in `Target.lean`, `Channels.lean` and `Domain.lean`, without any use of weights.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.List.Prime
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith

namespace WeightFourDatum

/-! ### The root data -/

/-- The positive roots of `F₄`, multiplied by 2: the short roots `eᵢ` and `½(e₁ ± e₂ ± e₃ ± e₄)` and
the long roots `eᵢ ± eⱼ` with `i < j`. -/
def Weyl.posRoots : List (Fin 4 → ℤ) :=
  [![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2],
    ![1, 1, 1, 1], ![1, 1, 1, -1], ![1, 1, -1, 1], ![1, 1, -1, -1],
    ![1, -1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1], ![1, -1, -1, -1],
    ![2, 2, 0, 0], ![2, -2, 0, 0], ![2, 0, 2, 0], ![2, 0, -2, 0], ![2, 0, 0, 2], ![2, 0, 0, -2],
    ![0, 2, 2, 0], ![0, 2, -2, 0], ![0, 2, 0, 2], ![0, 2, 0, -2], ![0, 0, 2, 2], ![0, 0, 2, -2]]

/-- The simple roots `e₂ - e₃, e₃ - e₄, e₄, ½(e₁ - e₂ - e₃ - e₄)`, multiplied by 2. -/
def Weyl.simple : Fin 4 → Fin 4 → ℤ :=
  ![![0, 2, -2, 0], ![0, 0, 2, -2], ![0, 0, 0, 2], ![1, -1, -1, -1]]

/-- The fundamental weights `e₁ + e₂, 2e₁ + e₂ + e₃, ½(3e₁ + e₂ + e₃ + e₄), e₁`, multiplied
by 2. -/
def Weyl.om : Fin 4 → Fin 4 → ℤ := ![![2, 2, 0, 0], ![4, 2, 2, 0], ![3, 1, 1, 1], ![2, 0, 0, 0]]

/-- The sum `∑ xᵢ yᵢ`; for doubled coordinates it is four times the inner product. -/
def Weyl.dot (x y : Fin 4 → ℤ) : ℤ := ∑ i, x i * y i

/-- The weight `n₁ ω₁ + … + n₄ ω₄`, multiplied by 2. -/
def Weyl.wt (n : Fin 4 → ℤ) : Fin 4 → ℤ := fun j => ∑ i, n i * om i j

/-- The inner product of two weights in doubled coordinates; long roots have length `√2`. -/
def Weyl.ip (x y : Fin 4 → ℤ) : ℚ := (dot x y : ℚ) / 4

/-- The number `(ωᵢ, α^∨)`. -/
def Weyl.cr (a : Fin 4 → ℤ) (i : Fin 4) : ℤ := 2 * dot (om i) a / dot a a

/-- `(λ, α^∨)` for `λ = n₁ ω₁ + … + n₄ ω₄`. -/
def Weyl.pair (n a : Fin 4 → ℤ) : ℤ := ∑ i, n i * cr a i

/-- The weight `ω₁ + ω₂ + ω₃ + ω₄`. -/
def Weyl.rho : Fin 4 → ℤ := ![1, 1, 1, 1]

/-- The value `|λ + ρ|² - |ρ|²`. -/
def Weyl.cas (n : Fin 4 → ℤ) : ℚ := ip (wt (n + rho)) (wt (n + rho)) - ip (wt rho) (wt rho)

/-- The Weyl dimension formula `∏_{α > 0} (λ + ρ, α^∨)/(ρ, α^∨)`. -/
def Weyl.weylDim (n : Fin 4 → ℤ) : ℚ :=
  (posRoots.map fun a => (pair (n + rho) a : ℚ) / pair rho a).prod

/-- The coefficient of the simple root `αᵢ` in a root. -/
def Weyl.co (a : Fin 4 → ℤ) (i : Fin 4) : ℤ := 2 * dot (om i) a / dot (simple i) (simple i)

/-- The reflection in the simple root `αᵢ`. -/
def Weyl.refl (i : Fin 4) (a : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun j => a j - 2 * dot a (simple i) / dot (simple i) (simple i) * simple i j

/-- The list is the set of positive roots of the root system with the Cartan matrix `F₄`: it has 24
different elements and contains the simple roots, the simple roots have the Cartan matrix `F₄`,
every element is a combination of them with nonnegative integer coefficients, and the list is
closed under the simple reflections up to sign. -/
theorem Weyl.root_data : posRoots.length = 24 ∧ posRoots.Nodup ∧ (∀ i, simple i ∈ posRoots) ∧
    (∀ i j, 2 * dot (simple i) (simple j) = CartanMatrix.F₄ i j * dot (simple j) (simple j)) ∧
    (∀ a ∈ posRoots, ∀ j, a j = ∑ i, co a i * simple i j) ∧ (∀ a ∈ posRoots, ∀ i, 0 ≤ co a i) ∧
    ∀ a ∈ posRoots, ∀ i, refl i a ∈ posRoots ∨ -refl i a ∈ posRoots := by
  decide +kernel

/-- The `ωᵢ` are the fundamental weights: `(ωᵢ, αⱼ^∨) = 1` for `i = j` and `0` otherwise. The
numbers `(ωᵢ, α^∨)` are integers for all positive roots, so the integer division in `cr` is
exact. -/
theorem Weyl.fundamental : (∀ i j, 2 * dot (om i) (simple j) =
      (if i = j then 1 else 0) * dot (simple j) (simple j)) ∧
    ∀ a ∈ posRoots, ∀ i, cr a i * dot a a = 2 * dot (om i) a := by
  decide +kernel

/-- `(λ, α^∨) = 2 (λ, α)/(α, α)`. -/
lemma Weyl.pair_eq (n : Fin 4 → ℤ) {a : Fin 4 → ℤ} (ha : a ∈ posRoots) :
    pair n a * dot a a = 2 * dot (wt n) a := by
  have h := fundamental.2 a ha
  rw [pair, Finset.sum_mul, Finset.sum_congr rfl fun i _ => by rw [mul_assoc, h i]]
  simp only [dot, wt, Fin.sum_univ_four]
  ring

/-! ### Lemma 3.2 -/

/-- Lemma 3.2: `ρ = (11/2, 5/2, 3/2, 1/2)` is half the sum of the positive roots and the sum of the
fundamental weights, and `(ρ, ρ) = 39 = 3 · 13 = 9 · 52/12`. -/
theorem Weyl.weyl_vector : posRoots.sum = 2 • ![11, 5, 3, 1] ∧ wt rho = ![11, 5, 3, 1] ∧
    ip (wt rho) (wt rho) = 39 ∧ (39 : ℚ) = 3 * 13 ∧ (39 : ℚ) = 9 * 52 / 12 := by
  decide +kernel

/-- Lemma 3.2: `λ + ρ`, `|λ + ρ|²` and `C₂ = |λ + ρ|² - |ρ|²` for the highest weights
`ω₄, ω₁, ω₃, ω₁ + ω₄, ω₂` of **26**, **52**, **273**, **1053**, **1274**. The coordinates of `λ + ρ`
are multiplied by 2. -/
theorem Weyl.casimir_table :
    (wt (![0, 0, 0, 1] + rho) = ![13, 5, 3, 1] ∧
      ip (wt (![0, 0, 0, 1] + rho)) (wt (![0, 0, 0, 1] + rho)) = 51 ∧ cas ![0, 0, 0, 1] = 12) ∧
    (wt (![1, 0, 0, 0] + rho) = ![13, 7, 3, 1] ∧
      ip (wt (![1, 0, 0, 0] + rho)) (wt (![1, 0, 0, 0] + rho)) = 57 ∧ cas ![1, 0, 0, 0] = 18) ∧
    (wt (![0, 0, 1, 0] + rho) = ![14, 6, 4, 2] ∧
      ip (wt (![0, 0, 1, 0] + rho)) (wt (![0, 0, 1, 0] + rho)) = 63 ∧ cas ![0, 0, 1, 0] = 24) ∧
    (wt (![1, 0, 0, 1] + rho) = ![15, 7, 3, 1] ∧
      ip (wt (![1, 0, 0, 1] + rho)) (wt (![1, 0, 0, 1] + rho)) = 71 ∧ cas ![1, 0, 0, 1] = 32) ∧
    (wt (![0, 1, 0, 0] + rho) = ![15, 7, 5, 1] ∧
      ip (wt (![0, 1, 0, 0] + rho)) (wt (![0, 1, 0, 0] + rho)) = 75 ∧ cas ![0, 1, 0, 0] = 36) := by
  decide +kernel

/-- Lemma 3.2: the values `½ (C₂ - 30)` are `-9, -3, 1` for **26**, **273**, **1053**, and
`½ (C₂ - 36)` are `-6, -2, 0` for **273**, **1053**, **1274**. -/
theorem Weyl.cross_values : (cas ![0, 0, 0, 1] - (cas ![1, 0, 0, 0] + cas ![0, 0, 0, 1])) / 2 = -9 ∧
    (cas ![0, 0, 1, 0] - (cas ![1, 0, 0, 0] + cas ![0, 0, 0, 1])) / 2 = -3 ∧
    (cas ![1, 0, 0, 1] - (cas ![1, 0, 0, 0] + cas ![0, 0, 0, 1])) / 2 = 1 ∧
    (cas ![0, 0, 1, 0] - 3 * cas ![0, 0, 0, 1]) / 2 = -6 ∧
    (cas ![1, 0, 0, 1] - 3 * cas ![0, 0, 0, 1]) / 2 = -2 ∧
    (cas ![0, 1, 0, 0] - 3 * cas ![0, 0, 0, 1]) / 2 = 0 := by
  decide +kernel

/-- The Weyl dimension formula for the weights `0, ω₄, ω₁, ω₃, 2ω₄, ω₁ + ω₄, 2ω₁, ω₂`. -/
theorem Weyl.dimensions : weylDim 0 = 1 ∧ weylDim ![0, 0, 0, 1] = 26 ∧ weylDim ![1, 0, 0, 0] = 52 ∧
    weylDim ![0, 0, 1, 0] = 273 ∧ weylDim ![0, 0, 0, 2] = 324 ∧ weylDim ![1, 0, 0, 1] = 1053 ∧
    weylDim ![2, 0, 0, 0] = 1053 ∧ weylDim ![0, 1, 0, 0] = 1274 := by
  decide +kernel

/-! ### The numbers in Lemmas 2.1 and 2.2 -/

/-- The label of the **1053** in Lemma 2.1. The trace of `C₂` on `𝔣₄ ⊗ V` forces the value `32` on
the **1053**, and so does the trace `52 · C(24, 2) · 6 = 86112` on `Λ³V`. This is the value for
`ω₁ + ω₄`, and the value for `2 ω₁` is `40`. The decompositions into irreducible modules are taken
from the paper; `Branching.lean` has the operator version. -/
theorem Weyl.label_1053 : (∀ x : ℚ, 26 * 12 + 273 * 24 + 1053 * x = 1352 * 30 ↔ x = 32) ∧
    (∀ x : ℚ, 273 * 24 + 1053 * x + 1274 * 36 = 86112 ↔ x = 32) ∧
    52 * Nat.choose 24 2 * 6 = 86112 ∧ cas ![1, 0, 0, 1] = 32 ∧
    wt (![2, 0, 0, 0] + rho) = ![15, 9, 3, 1] ∧ cas ![2, 0, 0, 0] = 79 - 39 ∧
    52 * 26 = 26 + 273 + 1053 ∧ Nat.choose 26 3 = 273 + 1053 + 1274 := by
  refine ⟨fun x => ⟨fun h => by linarith, fun h => by rw [h]; norm_num⟩,
    fun x => ⟨fun h => by linarith, fun h => by rw [h]; norm_num⟩, by decide +kernel⟩

/-- The Casimir values `0, 26, 40` for the weights `0, 2ω₄, 2ω₁` of the summands of `Sym² 𝔣₄` in
Lemma 2.2, and `52 · 53/2 = 1 + 324 + 1053`. -/
theorem Weyl.symSq_values : cas 0 = 0 ∧ cas ![0, 0, 0, 2] = 26 ∧ cas ![2, 0, 0, 0] = 40 ∧
    52 * 53 / 2 = 1 + 324 + 1053 := by
  decide +kernel

/-! ### Remark 3.2 -/

/-- Remark 3.2, the general part: the numbers `(ρ, α^∨)` take exactly the values `1, …, 11`, and the
Coxeter number is `48/4 = 12` with `52 = 4 · 13`. -/
theorem Weyl.rho_values : (∀ k : ℤ, k ∈ posRoots.map (pair rho) ↔ k ∈ Finset.Icc 1 11) ∧
    2 * posRoots.length = 4 * 12 ∧ 4 + 2 * posRoots.length = 4 * (12 + 1) := by
  have h : (posRoots.map (pair rho)).toFinset = Finset.Icc 1 11 := by decide +kernel
  exact ⟨fun k => by rw [← h, List.mem_toFinset], by decide, by decide⟩

/-- Remark 3.2: if the Weyl formula gives the integer `N` for `λ`, then `13` divides `N` if and only
if it divides `(λ + ρ, α^∨)` for some positive root `α`. -/
theorem Weyl.thirteen_dvd (n : Fin 4 → ℤ) (N : ℤ) (hN : weylDim n = N) :
    13 ∣ N ↔ ∃ a ∈ posRoots, 13 ∣ pair (n + rho) a := by
  have hp : Prime (13 : ℤ) := by norm_num
  have h0 : ∀ a ∈ posRoots, pair rho a ≠ 0 := by decide +kernel
  have h1 : ¬13 ∣ (posRoots.map (pair rho)).prod := by decide +kernel
  have h2 : ∀ l : List (Fin 4 → ℤ), (∀ a ∈ l, pair rho a ≠ 0) →
      (l.map fun a => (pair (n + rho) a : ℚ) / pair rho a).prod *
        ((l.map (pair rho)).prod : ℤ) = ((l.map (pair (n + rho))).prod : ℤ) := fun l hl => by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha : (pair rho a : ℚ) ≠ 0 := Int.cast_ne_zero.2 (hl a List.mem_cons_self)
      have h := ih fun b hb => hl b (List.mem_cons_of_mem a hb)
      rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
        List.prod_cons, Int.cast_mul, Int.cast_mul, ← h]
      field_simp
  have h3 := h2 posRoots h0
  change weylDim n * _ = _ at h3
  rw [hN] at h3
  have h4 : N * (posRoots.map (pair rho)).prod = (posRoots.map (pair (n + rho))).prod := by
    exact_mod_cast h3
  constructor
  · intro h
    have h5 : 13 ∣ (posRoots.map (pair (n + rho))).prod := by rw [← h4]; exact h.mul_right _
    obtain ⟨k, hk, h6⟩ := (Prime.dvd_prod_iff hp).1 h5
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hk
    exact ⟨a, ha, h6⟩
  · rintro ⟨a, ha, h⟩
    have h5 : 13 ∣ N * (posRoots.map (pair rho)).prod := by
      rw [h4]; exact (Prime.dvd_prod_iff hp).2 ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩, h⟩
    exact (hp.dvd_or_dvd h5).resolve_right h1

/-- Remark 3.2: for the highest weights of **26**, **52**, **273**, **1053**, **1274** exactly one
positive root has `(λ + ρ, α^∨) = 13`, and all these numbers are at most `15`. For **1** and **324**
no positive root has `(λ + ρ, α^∨) = 13` or a multiple of it. -/
theorem Weyl.thirteen : (∀ n ∈ [![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 1],
      ![0, 1, 0, 0]], (posRoots.filter fun a => pair (n + rho) a = 13).length = 1 ∧
        ∀ a ∈ posRoots, 1 ≤ pair (n + rho) a ∧ pair (n + rho) a ≤ 15) ∧
    ∀ n ∈ [0, ![0, 0, 0, 2]], ∀ a ∈ posRoots, ¬13 ∣ pair (n + rho) a := by
  decide +kernel

/-- Remark 3.2: `273 = 39 · 7`, `1053 = 39 · 27`. -/
theorem Weyl.thirty_nine : 273 = 39 * 7 ∧ 1053 = 39 * 27 := by decide

end WeightFourDatum
