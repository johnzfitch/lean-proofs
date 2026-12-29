/-
"The Astroid Tower", Proposition 7.2: the Lamé curve of index `m = p/q` in lowest terms has order
`pq` if `m > 0` and `2pq` if `m < 0`. The order is that of the branch `x^m + y^m = 1` in the open
first quadrant: the least degree of a polynomial in `x` and `y` that vanishes on it, which is the
degree of the algebraic curve that contains the branch. The two halves of the proof are in
`LameEquation.lean` and `LameDegree.lean`.

The paper quotes the proposition from Loria, without proof.
-/
import AstroidTower.LameDegree
import AstroidTower.LameEquation
import AstroidTower.ParallelOrder
import AstroidTower.Species

namespace AstroidTower

open Complex Set

/-- The branch `x^r + y^r = 1` of the Lamé curve in the open first quadrant. -/
def lameBranch (r : ℝ) : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ z.re ^ r + z.im ^ r = 1}

/-- The branch is the part of the curve `|x|^r + |y|^r = 1` in the open first quadrant. -/
lemma lameBranch_eq (r : ℝ) : lameBranch r = lameCurve r ∩ {z | 0 < z.re ∧ 0 < z.im} := by
  ext z
  constructor
  · rintro ⟨h1, h2, h⟩
    refine ⟨?_, h1, h2⟩
    change |z.re| ^ r + |z.im| ^ r = 1
    rwa [abs_of_pos h1, abs_of_pos h2]
  · rintro ⟨h, h1, h2⟩
    have h : |z.re| ^ r + |z.im| ^ r = 1 := h
    rw [abs_of_pos h1, abs_of_pos h2] at h
    exact ⟨h1, h2, h⟩

/-- The sign `s = ±1` of the index, with `m = s p/q`. -/
lemma index_sign {m : ℚ} (hm : m ≠ 0) : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (s = 1 ↔ 0 < m) ∧
    (m : ℝ) = s * (m.num.natAbs / m.den) := by
  have e : (m : ℝ) = m.num / m.den := by
    conv_lhs => rw [← Rat.num_div_den m]
    push_cast; rfl
  rcases lt_or_gt_of_ne hm with h | h
  · refine ⟨-1, Or.inr rfl, ⟨fun h => absurd h (by norm_num), fun h' => absurd h' h.not_gt⟩, ?_⟩
    have h1 : ((m.num.natAbs : ℤ) : ℝ) = ((-m.num : ℤ) : ℝ) := by
      rw [Int.natCast_natAbs, abs_of_neg (Rat.num_neg.2 h)]
    rw [Int.cast_natCast] at h1
    rw [e, h1]; push_cast; ring
  · refine ⟨1, Or.inl rfl, ⟨fun _ => h, fun _ => rfl⟩, ?_⟩
    have h1 : ((m.num.natAbs : ℤ) : ℝ) = ((m.num : ℤ) : ℝ) := by
      rw [Int.natCast_natAbs, abs_of_pos (Rat.num_pos.2 h)]
    rw [Int.cast_natCast] at h1
    rw [e, h1]; push_cast; ring

/-- **Proposition 7.2**, the order: for the index `m = p/q ≠ 0` in lowest terms the Lamé curve has
order `pq` if `m > 0` and `2pq` if `m < 0`, the number `lameOrder m`. -/
theorem lame_order {m : ℚ} (hm : m ≠ 0) : HasOrder (lameBranch m) (lameOrder m) := by
  obtain ⟨s, hs, hsm, hms⟩ := index_sign hm
  set p := m.num.natAbs with hpdef
  set q := m.den with hqdef
  have hp : 0 < p := Int.natAbs_pos.2 (Rat.num_ne_zero.2 hm)
  have hq : 0 < q := m.den_pos
  have hpq : Nat.Coprime p q := m.reduced
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hss : (s : ℝ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hord : lameOrder m = if s = 1 then p * q else 2 * (p * q) := by
    rw [lameOrder]
    by_cases h : 0 < m
    · rw [ite_eq_left h, ite_eq_left (hsm.2 h)]
    · rw [ite_eq_right h, ite_eq_right (mt hsm.1 h)]
  have hpow : ∀ V : ℝ, 0 < V → (V ^ s) ^ q = V ^ (s * q : ℝ) := fun V hV => by
    rw [Real.rpow_mul hV.le, Real.rpow_intCast, Real.rpow_natCast]
  have hlow : ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 →
      (∀ z ∈ lameBranch m, MvPolynomial.eval ![z.re, z.im] P = 0) →
        lameOrder m ≤ P.totalDegree := by
    intro P hP h
    set R : MvPolynomial (Fin 2) ℂ := MvPolynomial.map (algebraMap ℝ ℂ) P with hR
    have hR0 : R ≠ 0 := fun h0 => hP
      (MvPolynomial.map_injective _ (algebraMap ℝ ℂ).injective (by rw [← hR, h0, map_zero]))
    have hRe : ∀ x y : ℝ, MvPolynomial.eval ![(x : ℂ), (y : ℂ)] R =
        ((MvPolynomial.eval ![x, y] P : ℝ) : ℂ) := by
      intro x y
      have h1 := MvPolynomial.eval₂_comp_left (algebraMap ℝ ℂ) (RingHom.id ℝ) ![x, y] P
      rw [RingHom.comp_id] at h1
      change _ = algebraMap ℝ ℂ (MvPolynomial.eval₂ (RingHom.id ℝ) ![x, y] P)
      rw [hR, MvPolynomial.eval_map, h1]
      congr 1
      funext i
      fin_cases i <;> rfl
    rw [hord]
    refine (le_degree hp hq hpq hs hR0 fun V hV => ?_).trans
      (Finset.sup_mono (MvPolynomial.support_map_subset _ _))
    obtain ⟨hU, h1, -⟩ := coV_mem hp hV
    have e : ∀ V : ℝ, 0 < V → ((V ^ s) ^ q) ^ (m : ℝ) = V ^ p := fun V hV => by
      rw [hpow V hV, ← Real.rpow_mul hV.le, hms, ← Real.rpow_natCast]
      congr 1
      field_simp
      linear_combination hss
    have h2 := h ⟨(V ^ s) ^ q, (coV p V ^ s) ^ q⟩ ⟨pow_pos (zpow_pos hV.1 s) q,
      pow_pos (zpow_pos hU.1 s) q, by simp only; rw [e V hV.1, e _ hU.1, h1]⟩
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hRe, h2, Complex.ofReal_zero]
  have hv : ∀ z ∈ lameBranch m, MvPolynomial.eval ![z.re, z.im] (lamePoly p q s) = 0 := by
    rintro z ⟨h1, h2, h3⟩
    have e : ∀ x : ℝ, 0 < x → x ^ p = ((x ^ (m : ℝ)) ^ s) ^ q := fun x hx => by
      rw [hpow _ (Real.rpow_pos_of_pos hx _), ← Real.rpow_mul hx.le, hms, ← Real.rpow_natCast]
      congr 1
      field_simp
      linear_combination -hss
    exact lamePoly_vanishes p hq hs (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _) h3
      (e _ h1) (e _ h2)
  have hne := lamePoly_ne_zero (q := q) hp s
  refine ⟨⟨_, hne, le_antisymm ?_ (hlow _ hne hv), hv⟩, ?_⟩
  · rw [hord]; exact totalDegree_lamePoly p q s
  · rintro k ⟨P, hP, rfl, h⟩; exact hlow P hP h

/-- The set `species n` of Proposition 7.2 consists of the indices whose Lamé curve has the
order `n`. -/
theorem mem_species_iff {m : ℚ} {n : ℕ} : m ∈ species n ↔ m ≠ 0 ∧ HasOrder (lameBranch m) n :=
  and_congr_right fun hm => ⟨fun h => h ▸ lame_order hm, fun h => (lame_order hm).unique h⟩

/-- **Proposition 7.2**, the number `S(n)` of Lamé curves of order `n ≥ 1`, with `k` the number of
distinct prime factors of `n`. A curve is counted by its index `m`. -/
theorem species_number {n : ℕ} (hn : n ≠ 0) :
    (n % 2 = 1 → {m : ℚ | m ≠ 0 ∧ HasOrder (lameBranch m) n}.ncard = 2 ^ n.primeFactors.card) ∧
    (n % 4 = 2 →
      {m : ℚ | m ≠ 0 ∧ HasOrder (lameBranch m) n}.ncard = 3 * 2 ^ (n.primeFactors.card - 1)) ∧
    (n % 4 = 0 →
      {m : ℚ | m ≠ 0 ∧ HasOrder (lameBranch m) n}.ncard = 2 ^ (n.primeFactors.card + 1)) := by
  rw [show {m : ℚ | m ≠ 0 ∧ HasOrder (lameBranch m) n} = species n from
    Set.ext fun _ => mem_species_iff.symm]
  exact species_card hn

/-- **Proposition 7.2**, the correspondence between the indices `m` and `-m`: the quadratic
transformation `(x, y) ↦ (1/x, 1/y)`, in homogeneous coordinates `(x : y : z) ↦ (yz : xz : xy)`,
maps the curve of index `r` onto the curve of index `-r`. -/
theorem lame_reciprocal (r : ℝ) :
    (fun z : ℂ => (⟨z.re⁻¹, z.im⁻¹⟩ : ℂ)) '' lameBranch r = lameBranch (-r) := by
  have key : ∀ r : ℝ, ∀ z ∈ lameBranch r, (⟨z.re⁻¹, z.im⁻¹⟩ : ℂ) ∈ lameBranch (-r) := by
    rintro r z ⟨h1, h2, h⟩
    refine ⟨inv_pos.2 h1, inv_pos.2 h2, ?_⟩
    simp only
    rw [Real.inv_rpow h1.le, Real.inv_rpow h2.le, ← Real.rpow_neg h1.le, ← Real.rpow_neg h2.le,
      neg_neg, h]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩; exact key r w hw
  · intro hz
    refine ⟨⟨z.re⁻¹, z.im⁻¹⟩, ?_, ?_⟩
    · have := key (-r) z hz
      rwa [neg_neg] at this
    · simp only [inv_inv]

end AstroidTower
