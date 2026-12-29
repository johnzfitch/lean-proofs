/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra", the
finite computation behind Theorem 3.2 and Proposition 3.9.

An `F₄`-invariant form in four arguments on `J` is determined by its `6⁴` values on the matrices
`E₁, E₂, E₃, X₁(1), X₂(1), X₃(1)` (`inv4_ext`). The values are related as follows. A value is zero
if the numbers of `X₁`, `X₂`, `X₃` among the arguments do not all have the same parity.
Permutations of the frame do not change a value. The derivative at `0` of the rotations in the
coordinates 1, 2 gives a linear relation for every quadruple. For a form that vanishes when one
argument is `e` there are the relations `T(E₁) + T(E₂) + T(E₃) = 0` in every argument.

The list `progV` gives the order in which these relations are used: after the values at the five
quadruples of `freeV` are set to zero, each relation in the list has only one orbit of quadruples
whose value is not yet known to be zero. So a form that vanishes at the five quadruples is zero.
`progJ` does the same for `J` without the relations for `e`, from the sixteen quadruples of
`freeJ`. The lists are checked by the kernel. The set of the quadruples known to be zero is stored
as the bits of a number.
-/
import AlbertPairChannels.Restriction

namespace AlbertPairChannels

open Finset

/-! ### Quadruples and relations -/

/-- A quadruple of indices of the six matrices. -/
abbrev Idx : Type := Fin 6 × Fin 6 × Fin 6 × Fin 6

/-- The number of a quadruple. -/
def code (I : Idx) : ℕ := ((I.1.1 * 6 + I.2.1.1) * 6 + I.2.2.1.1) * 6 + I.2.2.2.1

lemma code_injective : Function.Injective code := by
  rintro ⟨i, j, k, l⟩ ⟨i', j', k', l'⟩ h
  simp only [code] at h
  simp only [Prod.mk.injEq, Fin.ext_iff]
  omega

/-- The cyclic shift of the frame on the six indices. -/
def cycI : Fin 6 → Fin 6 := ![2, 0, 1, 5, 3, 4]
/-- The exchange of the coordinates 1 and 2 on the six indices. -/
def swpI : Fin 6 → Fin 6 := ![0, 2, 1, 3, 5, 4]

/-- A map of indices on the quadruples. -/
def mapI (f : Fin 6 → Fin 6) (I : Idx) : Idx := (f I.1, f I.2.1, f I.2.2.1, f I.2.2.2)

/-- The orbit of a quadruple under the permutations of the frame. -/
def orb (I : Idx) : List Idx :=
  [I, mapI cycI I, mapI cycI (mapI cycI I), mapI swpI I, mapI swpI (mapI cycI I),
    mapI swpI (mapI cycI (mapI cycI I))]

/-- A quadruple whose value is zero for reasons of sign. -/
def dead (I : Idx) : Bool :=
  let n : Fin 6 → ℕ := fun m => [I.1, I.2.1, I.2.2.1, I.2.2.2].count m
  !(n 3 % 2 == n 4 % 2 && n 4 % 2 == n 5 % 2)

/-- The derivative at `0` of the rotation in the coordinates 1, 2 on the six matrices:
`E₁ ↦ X₃`, `E₂ ↦ -X₃`, `E₃ ↦ 0`, `X₁ ↦ -X₂`, `X₂ ↦ X₁`, `X₃ ↦ 2 E₂ - 2 E₁`. -/
def dA : Fin 6 → List (ℤ × Fin 6) :=
  ![[(1, 5)], [(-1, 5)], [], [(-1, 4)], [(1, 3)], [(2, 1), (-2, 0)]]

/-- The relations: number `0` is the relation of the rotation at the quadruple `I`, and the numbers
`1, …, 4` are the relations for `e` in one of the arguments. -/
def row : Fin 5 × Idx → List (ℤ × Idx)
  | (0, i, j, k, l) => (dA i).map (fun p => (p.1, (p.2, j, k, l))) ++
      ((dA j).map (fun p => (p.1, (i, p.2, k, l))) ++
        ((dA k).map (fun p => (p.1, (i, j, p.2, l))) ++
          (dA l).map (fun p => (p.1, (i, j, k, p.2)))))
  | (1, _, j, k, l) => [(1, (0, j, k, l)), (1, (1, j, k, l)), (1, (2, j, k, l))]
  | (2, i, _, k, l) => [(1, (i, 0, k, l)), (1, (i, 1, k, l)), (1, (i, 2, k, l))]
  | (3, i, j, _, l) => [(1, (i, j, 0, l)), (1, (i, j, 1, l)), (1, (i, j, 2, l))]
  | (4, i, j, k, _) => [(1, (i, j, k, 0)), (1, (i, j, k, 1)), (1, (i, j, k, 2))]

/-- The value of a linear combination of values. -/
def ev (t : Idx → ℝ) (r : List (ℤ × Idx)) : ℝ := (r.map fun p => (p.1 : ℝ) * t p.2).sum

/-! ### Propagation of zeros -/

/-- The set `K` with the orbit of `J` added. -/
def addOrb (K : ℕ) (J : Idx) : ℕ := (orb J).foldl (fun K I => K ||| 1 <<< code I) K

/-- In the relation `r` all quadruples outside the orbit of `J` belong to `K`, and the sum of the
coefficients on the orbit is not zero. -/
def okStep (K : ℕ) (r : List (ℤ × Idx)) (J : Idx) : Bool :=
  (r.all fun p => decide (p.2 ∈ orb J) || K.testBit (code p.2)) &&
    decide ((r.map fun p => if p.2 ∈ orb J then p.1 else 0).sum ≠ 0)

/-- The steps of a list, from the set `K`. -/
def runProg : ℕ → List (Fin 5 × Idx × Idx) → Option ℕ
  | K, [] => some K
  | K, (e, I, J) :: p => if okStep K (row (e, I)) J then runProg (addOrb K J) p else none

/-- The quadruples that are zero for reasons of sign, and the orbits of a list. -/
def startSet (F : List Idx) : ℕ :=
  F.foldl addOrb ((List.finRange 6).foldl (fun K i => (List.finRange 6).foldl (fun K j =>
    (List.finRange 6).foldl (fun K k => (List.finRange 6).foldl (fun K l =>
      if dead (i, j, k, l) then K ||| 1 <<< code (i, j, k, l) else K) K) K) K) 0)

variable {t : Idx → ℝ}

/-- All quadruples of `K` have the value zero. -/
def Good (t : Idx → ℝ) (K : ℕ) : Prop := ∀ I, K.testBit (code I) = true → t I = 0

lemma good_or {K : ℕ} (h : Good t K) {J : Idx} (hJ : t J = 0) : Good t (K ||| 1 <<< code J) := by
  intro I hI
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true] at hI
  rcases hI with hI | hI
  · exact h I hI
  · rw [← code_injective (of_decide_eq_true hI)]; exact hJ

lemma good_foldl (l : List Idx) {K : ℕ} (h : Good t K) (hl : ∀ I ∈ l, t I = 0) :
    Good t (l.foldl (fun K I => K ||| 1 <<< code I) K) := by
  induction l generalizing K with
  | nil => exact h
  | cons a l ih =>
    exact ih (good_or h (hl a List.mem_cons_self)) fun I hI => hl I (List.mem_cons_of_mem _ hI)

lemma orb_eq (hc : ∀ I, t (mapI cycI I) = t I) (hs : ∀ I, t (mapI swpI I) = t I) {I J : Idx}
    (h : I ∈ orb J) : t I = t J := by
  simp only [orb, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hc, hs]

lemma good_addOrb (hc : ∀ I, t (mapI cycI I) = t I) (hs : ∀ I, t (mapI swpI I) = t I) {K : ℕ}
    (h : Good t K) {J : Idx} (hJ : t J = 0) : Good t (addOrb K J) :=
  good_foldl _ h fun _ hI => (orb_eq hc hs hI).trans hJ

lemma okStep_sound (hc : ∀ I, t (mapI cycI I) = t I) (hs : ∀ I, t (mapI swpI I) = t I) {K : ℕ}
    (h : Good t K) {r : List (ℤ × Idx)} (hr : ev t r = 0) {J : Idx} (hk : okStep K r J = true) :
    t J = 0 := by
  rw [okStep, Bool.and_eq_true] at hk
  obtain ⟨h1, h2⟩ := hk
  have h2 := of_decide_eq_true h2
  have key : ∀ r : List (ℤ × Idx), (r.all fun p => decide (p.2 ∈ orb J) || K.testBit (code p.2)) →
      ev t r = (((r.map fun p => if p.2 ∈ orb J then p.1 else 0).sum : ℤ) : ℝ) * t J := by
    intro r
    induction r with
    | nil => intro _; simp [ev]
    | cons a r ih =>
      intro ha
      rw [List.all_cons, Bool.and_eq_true] at ha
      have := ih ha.2
      rw [ev] at this ⊢
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, this]
      by_cases hm : a.2 ∈ orb J
      · rw [ite_eq_left hm, orb_eq hc hs hm]; push_cast; ring
      · have ha1 := ha.1
        rw [Bool.or_eq_true] at ha1
        rw [ite_eq_right hm, h _ (ha1.resolve_left fun h => hm (of_decide_eq_true h))]
        push_cast; ring
  rw [key r h1] at hr
  exact (mul_eq_zero.1 hr).resolve_left (by exact_mod_cast h2)

lemma runProg_sound (hc : ∀ I, t (mapI cycI I) = t I) (hs : ∀ I, t (mapI swpI I) = t I)
    (p : List (Fin 5 × Idx × Idx)) (hp : ∀ e ∈ p, ev t (row (e.1, e.2.1)) = 0) {K K' : ℕ}
    (h : Good t K) (hr : runProg K p = some K') : Good t K' := by
  induction p generalizing K with
  | nil => rw [runProg, Option.some.injEq] at hr; exact hr ▸ h
  | cons a p ih =>
    obtain ⟨e, I, J⟩ := a
    rw [runProg] at hr
    split_ifs at hr with hk
    exact ih (fun e he => hp e (List.mem_cons_of_mem _ he))
      (good_addOrb hc hs h (okStep_sound hc hs h (hp _ List.mem_cons_self) hk)) hr

lemma good_startSet (hc : ∀ I, t (mapI cycI I) = t I) (hs : ∀ I, t (mapI swpI I) = t I)
    (hd : ∀ I, dead I = true → t I = 0) (F : List Idx) (hF : ∀ I ∈ F, t I = 0) :
    Good t (startSet F) := by
  have h1 : ∀ (F : List Idx) (K : ℕ), Good t K → (∀ I ∈ F, t I = 0) →
      Good t (F.foldl addOrb K) := by
    intro F
    induction F with
    | nil => exact fun K h _ => h
    | cons a F ih =>
      exact fun K h hF => ih _ (good_addOrb hc hs h (hF a List.mem_cons_self))
        fun I hI => hF I (List.mem_cons_of_mem _ hI)
  have h2 : ∀ (l : List (Fin 6)) (g : ℕ → Fin 6 → ℕ), (∀ K i, Good t K → Good t (g K i)) →
      ∀ K, Good t K → Good t (l.foldl g K) := by
    intro l g hg
    induction l with
    | nil => exact fun K h => h
    | cons a l ih => exact fun K h => ih _ (hg K a h)
  refine h1 F _ (h2 _ _ (fun K i h => h2 _ _ (fun K j h => h2 _ _ (fun K k h => h2 _ _
    (fun K l h => ?_) _ h) _ h) _ h) _ fun I hI => ?_) hF
  · split_ifs with hdead
    · exact good_or h (hd _ hdead)
    · exact h
  · rw [Nat.zero_testBit] at hI; exact absurd hI (by decide)

/-! ### The two lists -/

/-- Five quadruples that determine an invariant form in four arguments on `V`. -/
def freeV : List Idx := [(0, 0, 0, 1), (0, 1, 1, 2), (0, 0, 1, 2), (3, 4, 5, 1), (3, 4, 4, 3)]

/-- Sixteen quadruples that determine an invariant form in four arguments on `J`. -/
def freeJ : List Idx :=
  [(3, 1, 3, 0), (3, 1, 3, 2), (3, 4, 5, 1), (3, 4, 5, 2), (0, 4, 3, 5), (0, 4, 5, 3),
   (0, 1, 5, 5), (0, 4, 4, 1), (0, 1, 1, 2), (0, 1, 1, 1), (0, 3, 0, 3), (0, 4, 1, 4),
   (3, 0, 1, 3), (3, 1, 1, 3), (0, 0, 1, 0), (3, 3, 1, 1)]

/-- The relations used for `V`, each with the quadruple whose value it determines. -/
def progV : List (Fin 5 × Idx × Idx) :=
  [(1, (0, 0, 0, 1), (0, 1, 1, 0)), (2, (0, 0, 1, 2), (0, 1, 2, 1)),
   (3, (0, 0, 0, 1), (0, 0, 1, 1)), (4, (0, 0, 0, 0), (0, 0, 0, 0)),
   (4, (0, 0, 1, 0), (0, 0, 1, 0)), (4, (0, 1, 1, 0), (0, 1, 1, 1)),
   (0, (0, 2, 2, 5), (3, 0, 0, 3)), (0, (2, 2, 0, 5), (0, 0, 3, 3)),
   (1, (0, 0, 1, 0), (0, 1, 0, 1)), (1, (0, 0, 3, 3), (0, 1, 4, 4)),
   (2, (0, 0, 0, 0), (0, 1, 0, 0)), (2, (0, 0, 0, 1), (0, 1, 0, 2)),
   (2, (0, 0, 1, 0), (0, 1, 2, 0)), (2, (0, 0, 1, 1), (0, 1, 2, 2)),
   (2, (0, 0, 3, 3), (0, 1, 3, 3)), (2, (3, 0, 0, 3), (3, 1, 0, 3)),
   (3, (3, 0, 0, 3), (3, 0, 1, 3)), (0, (0, 0, 2, 5), (0, 4, 1, 4)),
   (0, (0, 2, 5, 0), (3, 0, 3, 1)), (0, (0, 2, 5, 2), (3, 0, 3, 0)),
   (0, (0, 5, 2, 0), (3, 3, 0, 1)), (0, (0, 5, 2, 2), (3, 3, 0, 0)),
   (0, (2, 0, 0, 5), (0, 3, 1, 3)), (0, (2, 0, 2, 5), (0, 3, 0, 3)),
   (0, (2, 0, 5, 0), (0, 3, 3, 1)), (0, (2, 0, 5, 2), (0, 3, 3, 0)),
   (0, (3, 0, 4, 2), (3, 1, 3, 2)), (1, (0, 3, 3, 0), (0, 4, 4, 1)),
   (2, (3, 0, 3, 0), (3, 1, 3, 0)), (2, (3, 0, 3, 1), (3, 1, 3, 1)),
   (3, (3, 3, 0, 0), (3, 3, 1, 0)), (0, (0, 4, 3, 1), (0, 4, 3, 5)),
   (0, (1, 0, 4, 3), (3, 1, 5, 4)), (0, (1, 4, 4, 5), (0, 3, 4, 5)),
   (0, (2, 0, 3, 4), (0, 1, 5, 5)), (0, (2, 3, 0, 4), (0, 4, 2, 4)),
   (0, (3, 0, 5, 3), (3, 0, 4, 5)), (0, (3, 1, 0, 4), (3, 4, 0, 5)),
   (0, (3, 1, 5, 3), (3, 1, 1, 3)), (0, (3, 5, 0, 3), (3, 4, 2, 5)),
   (0, (4, 1, 3, 0), (3, 4, 5, 2)), (0, (4, 1, 3, 1), (3, 4, 5, 0)),
   (0, (4, 3, 0, 1), (3, 4, 1, 5)), (0, (4, 3, 0, 2), (3, 3, 1, 2)),
   (0, (4, 3, 1, 1), (3, 3, 1, 1)), (0, (4, 4, 0, 5), (3, 3, 4, 4)),
   (0, (4, 5, 2, 4), (3, 1, 2, 3)), (0, (4, 5, 4, 0), (3, 4, 3, 4)),
   (0, (5, 0, 3, 3), (3, 1, 4, 5)), (0, (5, 0, 4, 4), (0, 0, 4, 4)),
   (0, (5, 0, 5, 5), (3, 3, 3, 3)), (0, (5, 3, 1, 3), (0, 4, 0, 4)),
   (0, (5, 3, 3, 1), (0, 4, 4, 0)), (0, (5, 3, 3, 2), (0, 4, 4, 2)),
   (0, (5, 3, 5, 4), (0, 4, 5, 3))]

/-- The relations used for `J`, each with the quadruple whose value it determines. -/
def progJ : List (Fin 5 × Idx × Idx) :=
  [(0, (0, 1, 5, 2), (0, 1, 0, 2)), (0, (0, 4, 3, 1), (0, 3, 3, 1)),
   (0, (1, 4, 3, 0), (0, 3, 4, 5)), (0, (2, 0, 2, 5), (0, 1, 0, 1)),
   (0, (2, 0, 3, 4), (0, 1, 4, 4)), (0, (2, 3, 0, 4), (0, 4, 2, 4)),
   (0, (2, 3, 3, 5), (0, 4, 4, 2)), (0, (3, 0, 4, 2), (3, 0, 3, 1)),
   (0, (3, 2, 3, 5), (3, 1, 5, 4)), (0, (4, 1, 3, 0), (3, 0, 4, 5)),
   (0, (5, 2, 0, 1), (0, 1, 2, 0)), (0, (5, 2, 3, 3), (0, 1, 3, 3)),
   (0, (5, 3, 3, 2), (3, 4, 5, 0)), (0, (0, 1, 1, 5), (0, 1, 1, 0)),
   (0, (0, 1, 4, 3), (3, 1, 4, 5)), (0, (0, 1, 5, 1), (3, 1, 3, 1)),
   (0, (0, 2, 0, 5), (0, 1, 0, 0)), (0, (0, 2, 1, 5), (0, 1, 2, 2)),
   (0, (0, 2, 2, 5), (3, 0, 0, 3)), (0, (0, 5, 1, 1), (0, 0, 1, 1)),
   (0, (0, 5, 2, 0), (3, 3, 0, 1)), (0, (0, 5, 2, 2), (3, 3, 0, 0)),
   (0, (1, 0, 5, 1), (0, 4, 4, 0)), (0, (1, 3, 3, 5), (3, 4, 4, 3)),
   (0, (1, 3, 4, 1), (0, 3, 3, 0)), (0, (1, 5, 0, 1), (3, 3, 1, 2)),
   (0, (2, 0, 0, 5), (0, 3, 1, 3)), (0, (2, 0, 1, 5), (0, 1, 2, 1)),
   (0, (3, 0, 0, 4), (3, 4, 0, 5)), (0, (3, 0, 4, 0), (3, 0, 3, 0)),
   (0, (3, 1, 0, 4), (3, 1, 0, 3)), (0, (3, 1, 1, 4), (3, 4, 2, 5)),
   (0, (3, 1, 3, 5), (3, 4, 3, 4)), (0, (3, 2, 0, 4), (3, 1, 2, 3)),
   (0, (3, 3, 2, 5), (3, 3, 1, 0)), (0, (3, 3, 5, 0), (3, 3, 4, 4)),
   (0, (3, 4, 1, 0), (3, 4, 1, 5)), (0, (3, 4, 3, 3), (3, 3, 3, 3)),
   (0, (5, 0, 0, 0), (0, 0, 0, 0)), (0, (5, 0, 0, 1), (0, 0, 0, 1)),
   (0, (5, 0, 1, 2), (0, 0, 1, 2)), (0, (5, 0, 3, 3), (0, 0, 3, 3)),
   (0, (5, 0, 4, 4), (0, 0, 4, 4)), (0, (5, 3, 1, 3), (0, 4, 0, 4))]

/-- The set of all quadruples is reached for `V`. -/
theorem runProg_V : runProg (startSet freeV) progV = some (2 ^ 1296 - 1) := by decide +kernel

/-- The set of all quadruples is reached for `J`, without the relations for `e`. -/
theorem runProg_J : runProg (startSet freeJ) progJ = some (2 ^ 1296 - 1) ∧
    ∀ e ∈ progJ, e.1 = 0 := by decide +kernel

lemma good_all (h : Good t (2 ^ 1296 - 1)) (I : Idx) : t I = 0 := by
  refine h I ?_
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩ := I
  simp only [code]
  omega

end AlbertPairChannels
