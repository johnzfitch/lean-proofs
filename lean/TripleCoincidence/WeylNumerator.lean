/-
"The Triple Coincidence at c = 26": Theorem 8.2, the weights of the space of weight 3 and the
Weyl numerator.

The paper proves the decomposition of Theorem 8.2 with the formula
`[V₃ : V_λ] = ∑_{w ∈ W} sgn(w) · m(λ + ρ - wρ)`, where `m` is the multiplicity of a weight in
`V₃ = Sym³ 𝔣₄ ⊕ 𝔣₄ ⊗ 𝔣₄ ⊕ 𝔣₄` and `W` is the Weyl group of `F₄`. This file defines the terms of
the formula: the weights of `𝔣₄`, of a symmetric power and of a tensor product, the orbit of `ρ`
with the signs, and the sum `weylMult`. Weights are written as twice their coordinates in the
basis `e₁, …, e₄` of the appendix, so that all coordinates are integers. The sum is computed in
`WeightThreeCharacter`, and the list of the orbit is checked in `WeylOrbit`.
-/
import TripleCoincidence.Numbers

namespace TripleCoincidence

/-- A weight of `F₄`, written as twice its coordinates in the basis `e₁, …, e₄` of the appendix. -/
abbrev Wt : Type := ℤ × ℤ × ℤ × ℤ

/-- Four times the inner product of two weights. -/
def wdot (v w : Wt) : ℤ := v.1 * w.1 + v.2.1 * w.2.1 + v.2.2.1 * w.2.2.1 + v.2.2.2 * w.2.2.2

/-- The 24 positive roots of `F₄`: `eᵢ`, `eᵢ ± eⱼ` with `i < j`, and `(e₁ ± e₂ ± e₃ ± e₄) / 2`. -/
def posRoots : List Wt :=
  [(2, 0, 0, 0), (0, 2, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2), (2, 2, 0, 0), (2, -2, 0, 0),
    (2, 0, 2, 0), (2, 0, -2, 0), (2, 0, 0, 2), (2, 0, 0, -2), (0, 2, 2, 0), (0, 2, -2, 0),
    (0, 2, 0, 2), (0, 2, 0, -2), (0, 0, 2, 2), (0, 0, 2, -2), (1, 1, 1, 1), (1, 1, 1, -1),
    (1, 1, -1, 1), (1, 1, -1, -1), (1, -1, 1, 1), (1, -1, 1, -1), (1, -1, -1, 1),
    (1, -1, -1, -1)]

/-- The positive roots are the vectors `posVec` of `Numbers`, which are the combinations
`posRoot` of the simple roots. -/
theorem posRoots_eq : posRoots = posVec.map fun v => (v 0, v 1, v 2, v 3) := by decide +kernel

/-- The simple roots `α₁ = e₂ - e₃`, `α₂ = e₃ - e₄`, `α₃ = e₄`, `α₄ = (e₁ - e₂ - e₃ - e₄) / 2` of
the appendix. -/
def simple : Fin 4 → Wt := ![(0, 2, -2, 0), (0, 0, 2, -2), (0, 0, 0, 2), (1, -1, -1, -1)]

theorem simple_eq (i : Fin 4) :
    simple i = (simpleRoot i 0, simpleRoot i 1, simpleRoot i 2, simpleRoot i 3) := by
  revert i; decide +kernel

/-- The reflection in the simple root `αᵢ`: `v ↦ v - (2 (v, αᵢ) / (αᵢ, αᵢ)) αᵢ`. The quotient is
an integer for every weight `v`. -/
def refl (i : Fin 4) (v : Wt) : Wt :=
  v - (2 * wdot v (simple i) / wdot (simple i) (simple i)) • simple i

/-- The dominant weight with the Dynkin label `l`, that is `l₁ ω₁ + l₂ ω₂ + l₃ ω₃ + l₄ ω₄` with
the fundamental weights `ω₁ = e₁ + e₂`, `ω₂ = 2 e₁ + e₂ + e₃`, `ω₃ = (3 e₁ + e₂ + e₃ + e₄) / 2`,
`ω₄ = e₁`. -/
def highestWt (l : Fin 4 → ℕ) : Wt :=
  (2 * l 0 + 4 * l 1 + 3 * l 2 + 2 * l 3, 2 * l 0 + 2 * l 1 + l 2, 2 * l 1 + l 2, l 2)

/-- The weight `highestWt l` has the Dynkin label `l`: `2 (λ, αⱼ) / (αⱼ, αⱼ) = lⱼ`. -/
theorem highestWt_pairing (l : Fin 4 → ℕ) (j : Fin 4) :
    2 * wdot (highestWt l) (simple j) = l j * wdot (simple j) (simple j) := by
  fin_cases j <;> simp [highestWt, wdot, simple] <;> ring

/-- The weight lattice of `F₄` is the root lattice: every dominant weight is a combination of
the simple roots with integer coefficients. This is the lattice fact behind the uniqueness of the
compact group in Theorem 2.1: by the theory of compact Lie groups, which is not formalized here, it
says that the simply connected group of type `F₄` has trivial centre. -/
theorem highestWt_mem_rootLattice (l : Fin 4 → ℕ) : ∃ c : Fin 4 → ℤ,
    highestWt l = c 0 • simple 0 + c 1 • simple 1 + c 2 • simple 2 + c 3 • simple 3 := by
  refine ⟨![2 * l 0 + 3 * l 1 + 2 * l 2 + l 3, 3 * l 0 + 6 * l 1 + 4 * l 2 + 2 * l 3,
    4 * l 0 + 8 * l 1 + 6 * l 2 + 3 * l 3, 2 * l 0 + 4 * l 1 + 3 * l 2 + 2 * l 3], ?_⟩
  simp only [highestWt, simple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The half sum `ρ` of the positive roots. -/
def rho : Wt := (11, 5, 3, 1)

theorem rho_eq : rho = highestWt fun _ => 1 := by decide

theorem two_rho_eq : rho + rho = posRoots.sum := by decide +kernel

/-- The weights of `𝔣₄` with their multiplicities: the 48 roots, and the weight `0` four
times. -/
def adWeights : List Wt := posRoots ++ posRoots.map (fun a => -a) ++ List.replicate 4 0

/-- One step in the definition of `symWeights`: a monomial of degree `k + 1` in the first basis
vector, of weight `a`, and the others is the first basis vector times a monomial of degree `k`,
or a monomial of degree `k + 1` in the others. -/
def symStep (a : Wt) (f : ℕ → List Wt) : ℕ → List Wt
  | 0 => f 0
  | k + 1 => (symStep a f k).map (fun b => a + b) ++ f (k + 1)

/-- The weights of the `k`-th symmetric power of a module with the weights `l`, with their
multiplicities: one weight for every monomial of degree `k` in a basis of weight vectors. -/
def symWeights : List Wt → ℕ → List Wt
  | [] => fun k => if k = 0 then [0] else []
  | a :: l => symStep a (symWeights l)

/-- The weights of the tensor product of two modules with the weights `l` and `m`. -/
def tensorWeights (l m : List Wt) : List Wt := l.flatMap fun a => m.map fun b => a + b

/-- The weights of `Sym³ 𝔣₄ ⊕ 𝔣₄ ⊗ 𝔣₄ ⊕ 𝔣₄` with their multiplicities. By the theorem of
Poincaré, Birkhoff and Witt, which is not proved here, this module is the space of weight 3 of the
universal affine vertex algebra: the three summands are spanned by the vectors `J₋₁ J₋₁ J₋₁ 𝟙`,
`J₋₂ J₋₁ 𝟙` and `J₋₃ 𝟙`. -/
def weightThree : List Wt :=
  symWeights adWeights 3 ++ tensorWeights adWeights adWeights ++ adWeights

/-- The 16 changes of sign of the coordinates, each with the product of its signs. -/
def signs : List (Wt × ℤ) :=
  [((1, 1, 1, 1), 1), ((1, 1, 1, -1), -1), ((1, 1, -1, 1), -1), ((1, 1, -1, -1), 1),
    ((1, -1, 1, 1), -1), ((1, -1, 1, -1), 1), ((1, -1, -1, 1), 1), ((1, -1, -1, -1), -1),
    ((-1, 1, 1, 1), -1), ((-1, 1, 1, -1), 1), ((-1, 1, -1, 1), 1), ((-1, 1, -1, -1), -1),
    ((-1, -1, 1, 1), 1), ((-1, -1, 1, -1), -1), ((-1, -1, -1, 1), -1), ((-1, -1, -1, -1), 1)]

/-- The 24 permutations of the coordinates of a vector, each with its sign. -/
def perms : Wt → List (Wt × ℤ)
  | (a, b, c, d) =>
    [((a, b, c, d), 1), ((a, b, d, c), -1), ((a, c, b, d), -1), ((a, c, d, b), 1),
      ((a, d, b, c), 1), ((a, d, c, b), -1), ((b, a, c, d), -1), ((b, a, d, c), 1),
      ((b, c, a, d), 1), ((b, c, d, a), -1), ((b, d, a, c), -1), ((b, d, c, a), 1),
      ((c, a, b, d), 1), ((c, a, d, b), -1), ((c, b, a, d), -1), ((c, b, d, a), 1),
      ((c, d, a, b), 1), ((c, d, b, a), -1), ((d, a, b, c), -1), ((d, a, c, b), 1),
      ((d, b, a, c), 1), ((d, b, c, a), -1), ((d, c, a, b), -1), ((d, c, b, a), 1)]

/-- The orbit of `ρ` under the Weyl group `W` of `F₄`: the 1152 vectors `wρ`, each with the sign
of `w`. The signed permutations of the coordinates are a subgroup of index 3 of `W`, and the
three cosets give the signed permutations of `(11, 5, 3, 1)`, `(9, 7, 5, 1)` and `(10, 6, 4, 2)`,
all divided by 2. The theorems of `WeylOrbit` check that this list is the orbit. -/
def weylOrbit : List (Wt × ℤ) :=
  [((11, 5, 3, 1), 1), ((9, 7, 5, 1), 1), ((10, 6, 4, 2), -1)].flatMap fun b =>
    (perms b.1).flatMap fun p => signs.map fun s =>
      ((s.1.1 * p.1.1, s.1.2.1 * p.1.2.1, s.1.2.2.1 * p.1.2.2.1, s.1.2.2.2 * p.1.2.2.2),
        b.2 * p.2 * s.2)

/-- The vectors `wρ` with `w` of sign `1`. -/
def evenOrbit : List Wt := (weylOrbit.filter fun p => p.2 = 1).map Prod.fst

/-- The vectors `wρ` with `w` of sign `-1`. -/
def oddOrbit : List Wt := (weylOrbit.filter fun p => p.2 = -1).map Prod.fst

/-- The sum `∑_{w ∈ W} sgn(w) · m(λ + ρ - wρ)` of the proof of Theorem 8.2, where `λ` has the
Dynkin label `l` and `m` is the multiplicity of a weight in the space of weight 3. By Weyl's
character formula, which is not proved here, it is the multiplicity of the irreducible module
`V_λ` in that space. -/
def weylMult (l : Fin 4 → ℕ) : ℤ :=
  (weylOrbit.map fun p => p.2 * (weightThree.count (highestWt l + rho - p.1) : ℤ)).sum

/-- The multiplicities in Theorem 8.2: `1` for the labels `(0,0,0,0)`, `(0,0,1,0)`, `(0,0,0,2)`,
`(2,0,0,0)`, `(1,0,0,2)`, `(3,0,0,0)`, `2` for `(0,1,0,0)`, `3` for `(1,0,0,0)`, and `0` for all
other labels. -/
def tableMult (l : Fin 4 → ℕ) : ℤ :=
  match l 0, l 1, l 2, l 3 with
  | 0, 0, 0, 0 => 1
  | 0, 0, 1, 0 => 1
  | 0, 1, 0, 0 => 2
  | 1, 0, 0, 0 => 3
  | 0, 0, 0, 2 => 1
  | 2, 0, 0, 0 => 1
  | 1, 0, 0, 2 => 1
  | 3, 0, 0, 0 => 1
  | _, _, _, _ => 0

end TripleCoincidence
