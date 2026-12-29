/-
"Eiconal Algebras in Dimension Twenty-Six" and "The Weight-Four Datum": the operators `H₁, …, H₄`
and `δ(vₚ, v_q)` of an eiconal algebra with a split basis.

The operators `Hⱼ` are multiples of `δ(v₂, v₉), δ(v₃, v₆), δ(v₄, v₇), δ(v₅, v₈)`. They are
diagonal on the split basis, and the eigenvalues are half the numbers `wt i j`. The operator
`δ(vₚ, v_q)` has the weight `wt p + wt q`: it is a combination of the `Hⱼ` if this is zero, and it
is zero if this is neither zero nor a root. The sum of the commutators `[δ(vₚ, v_q), δ(vᵖ, v^q)]`
over the pairs with positive weight is `-3/2` times the element of the Cartan subalgebra that
belongs to `(11, 5, 3, 1)`, twice the Weyl vector. This is the constant in the formula for the
Casimir operator on a highest weight vector.
-/
import AlbertModules.WeightTable
import AlbertModules.SplitModel
import EiconalAlgebra.Defect

namespace AlbertModules

open EiconalAlgebra EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-! ### Bilinear expressions in combinations -/

section Comb

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- A sum over a combination with indices below `n`. -/
lemma eval_eq_sum (v : ℕ → W) (n : ℕ) {l : Comb} (h : ∀ x ∈ l, x.1 < n) :
    Comb.eval K v l = ∑ j : Fin n, (Comb.coef l j : K) • v j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (Comb.coef l j : K) • v j) n, Comb.eval_eq,
    Finsupp.sum_of_support_subset (s := Finset.range n) _ ?_ _ (by simp)]
  · exact Finset.sum_congr rfl fun j _ => by rw [Comb.toFinsupp_apply]
  · intro m hm
    rw [Finsupp.mem_support_iff, Comb.toFinsupp_apply] at hm
    by_contra h1
    rw [Finset.mem_range, not_lt] at h1
    exact hm (Comb.coef_eq_zero fun x hx => by have := h x hx; omega)

end Comb

/-! ### Derivations -/

section Derivation

variable {E : EiconalAlgebra K V}

lemma mul_of_mem (hB : E.B.Nondegenerate) {A : Module.End K V} (hA : A ∈ E.kerDefect) (x y : V) :
    A (E.mul x y) = E.mul (A x) y + E.mul x (A y) :=
  (Dc_eq_zero_iff E.toMetricAlgebra hB hA.1).1 hA.2 x y

lemma form_of_mem {A : Module.End K V} (hA : A ∈ E.kerDefect) (x y : V) :
    E.B (A x) y = -E.B x (A y) := mem_so.1 hA.1 x y

/-- `[A, δ(x, y)] = δ(A x, y) + δ(x, A y)` for a derivation `A`. -/
lemma mul_delta (hB : E.B.Nondegenerate) {A : Module.End K V} (hA : A ∈ E.kerDefect) (x y : V) :
    A * E.delta x y - E.delta x y * A = E.delta (A x) y + E.delta x (A y) := by
  ext z
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply, delta_apply, map_add,
    map_sub, map_smul, mul_of_mem hB hA, form_of_mem hA]
  module

end Derivation

/-! ### The operators `Hⱼ` and `δ(vₚ, v_q)` on a split basis -/

section Split

variable (E : EiconalAlgebra K V) (b : Basis (Fin 26) K V)

/-- The weight of `vᵢ`, multiplied by 2. -/
def wtV (i : ℕ) : Fin 4 → ℤ := fun j => wt i j

/-- A linear function that is positive on the positive roots. -/
def hgt (w : Fin 4 → ℤ) : ℤ := 262144 * w 0 + 4096 * w 1 + 64 * w 2 + w 3

lemma hgt_add (w w' : Fin 4 → ℤ) : hgt (w + w') = hgt w + hgt w' := by
  simp only [hgt, Pi.add_apply]; ring

lemma ht2_eq (p q : ℕ) : ht2 p q = hgt (wtV p + wtV q) := rfl

/-- The operator `Hⱼ`. -/
noncomputable def cartan (j : ℕ) : Module.End K V :=
  ((cartanData.getD j (0, 0, 0)).2.2 : K) •
    E.delta (ext b (cartanData.getD j (0, 0, 0)).1) (ext b (cartanData.getD j (0, 0, 0)).2.1)

variable {E b} [CharZero K] (h : IsSplitBasis E.toMetricAlgebra b)

include h

lemma delta_ext (p q k : ℕ) : E.delta (ext b p) (ext b q) (ext b k) =
    (36 : K)⁻¹ • Comb.eval K (ext b) (deltaC p q k) := by
  rw [delta_apply, h.mul', h.mul', map_smul, map_smul, h.mul_eval, h.mul_eval, h.form', h.form',
    deltaC, Comb.eval_append, Comb.eval_append, Comb.eval_scale, Comb.eval_cons, Comb.eval_cons,
    Comb.eval_nil]
  push_cast
  module

/-- `Hⱼ` is diagonal on the split basis. -/
lemma cartan_apply (j : Fin 4) (k : Fin 26) :
    cartan E b j (b k) = ((wtV k j : K) / 2) • b k := by
  have h1 := Comb.eval_eq_of_same (K := K) (ext b)
    (allB_iff.1 (allB_iff.1 cartan_check j j.2) k k.2)
  rw [Comb.eval_scale, Comb.eval_cons, Comb.eval_nil, add_zero, ext_coe] at h1
  have h2 := delta_ext h (cartanData.getD j (0, 0, 0)).1 (cartanData.getD j (0, 0, 0)).2.1 k
  rw [ext_coe] at h2
  rw [cartan, LinearMap.smul_apply, h2, smul_comm, h1, smul_smul, wtV]
  congr 1
  push_cast; ring

/-- If the weights of `vₚ` and `v_q` add up to zero, `δ(vₚ, v_q)` is `¼ B(vₚ, v_q)` times the
element of the Cartan subalgebra that belongs to the weight of `vₚ`. -/
lemma delta_opp (p q : Fin 26) (hpq : isOpp p q = true) : E.delta (b p) (b q) =
    ((gram p q : K) / 4) • ∑ j : Fin 4, (wtV p j : K) • cartan E b j := by
  have h0 := allB_iff.1 (allB_iff.1 opp_check p p.2) q q.2
  rw [hpq, Bool.cond_true] at h0
  refine b.ext fun k => ?_
  have h1 := Comb.eval_eq_of_same (K := K) (ext b) (allB_iff.1 h0 k k.2)
  rw [Comb.eval_scale, Comb.eval_cons, Comb.eval_nil, add_zero, ext_coe] at h1
  have h2 := delta_ext h p q k
  rw [ext_coe, ext_coe, ext_coe] at h2
  have h3 : E.delta (b p) (b q) (b k) = (72 : K)⁻¹ • ((2 : ℤ) : K) •
      Comb.eval K (ext b) (deltaC p q k) := by
    rw [h2, smul_smul]; congr 1; norm_num
  have h4 : (∑ j : Fin 4, (wtV p j : K) • cartan E b j) (b k) =
      (2⁻¹ * ((∑ j, wtV p j * wtV k j : ℤ) : K)) • b k := by
    rw [LinearMap.sum_apply, Int.cast_sum, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.smul_apply, cartan_apply h, smul_smul, Int.cast_mul]
    congr 1; ring
  have h5 : wt p 0 * wt k 0 + wt p 1 * wt k 1 + wt p 2 * wt k 2 + wt p 3 * wt k 3 =
      ∑ j, wtV p j * wtV k j := (Fin.sum_univ_four fun j => wtV p j * wtV k j).symm
  rw [h3, h1, LinearMap.smul_apply, h4, h5, smul_smul, smul_smul]
  congr 1
  push_cast; ring

/-- `δ(vₚ, v_q) = 0` if the sum of the weights is neither zero nor a root. -/
lemma delta_eq_zero (p q : Fin 26) (hpq : isRootOrZero (fun j => wt p j + wt q j) = false) :
    E.delta (b p) (b q) = 0 := by
  have key : ∀ p q : Fin 26, (p : ℕ) < q →
      isRootOrZero (fun j => wt p j + wt q j) = false → E.delta (b p) (b q) = 0 := by
    intro p q hlt hpq
    have h0 := allB_iff.1 (allB_iff.1 root_check p p.2) q q.2
    rw [hpq, Bool.not_false, Bool.and_true, (Nat.blt_eq (x := p) (y := q)).mpr hlt,
      Bool.cond_true] at h0
    refine b.ext fun k => ?_
    have h2 := delta_ext h p q k
    rw [ext_coe, ext_coe, ext_coe, Comb.eval_eq_zero _ (allB_iff.1 h0 k k.2),
      smul_zero] at h2
    rw [h2, LinearMap.zero_apply]
  rcases lt_trichotomy (p : ℕ) q with hlt | heq | hgt
  · exact key p q hlt hpq
  · have h1 := E.delta_swap (b p) (b p)
    rw [← Fin.ext heq]
    have h2 : (2 : K) • E.delta (b p) (b p) = 0 := by
      rw [two_smul]; nth_rw 1 [h1]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  · rw [E.delta_swap, key q p hgt, neg_zero]
    rw [← hpq]; congr 1; funext j; ring

lemma delta_opp' (p q : ℕ) (hpq : isOpp p q = true) : E.delta (ext b p) (ext b q) =
    ((gram p q : K) / 4) • ∑ j : Fin 4, (wtV p j : K) • cartan E b j := by
  by_cases hp : p < 26
  · by_cases hq : q < 26
    · have h1 := delta_opp h ⟨p, hp⟩ ⟨q, hq⟩ hpq
      rwa [← ext_coe, ← ext_coe] at h1
    · rw [ext_of_le b (not_lt.1 hq), gram_of_le (.inr (not_lt.1 hq))]
      ext z; simp [delta_apply]
  · rw [ext_of_le b (not_lt.1 hp), gram_of_le (.inl (not_lt.1 hp))]
    ext z; simp [delta_apply]

/-- `4 δ(l, l')` is the combination `cart l l'` of the `Hⱼ`. -/
lemma delta_eval (l l' : Comb) (hl : oppAll l l' = true) :
    E.delta (Comb.eval K (ext b) l) (Comb.eval K (ext b) l') =
      (4 : K)⁻¹ • Comb.eval K (cartan E b) (cart l l') := by
  have e0 : ∀ y, E.delta 0 y = 0 := fun y => by ext z; simp [delta_apply]
  have e0' : ∀ y, E.delta y 0 = 0 := fun y => by ext z; simp [delta_apply]
  have e1 : ∀ (a : K) x y z, E.delta (a • x + y) z = a • E.delta x z + E.delta y z :=
    fun a x y z => by
      ext w
      simp only [delta_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul]
      module
  have e2 : ∀ (a : K) x y z, E.delta z (a • x + y) = a • E.delta z x + E.delta z y :=
    fun a x y z => by
      ext w
      simp only [delta_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul]
      module
  rw [oppAll, List.all_eq_true] at hl
  induction l with
  | nil => simp [cart, e0]
  | cons x l ih =>
    have hx := hl x (by simp)
    rw [List.all_eq_true] at hx
    have key : ∀ l' : Comb, (∀ y ∈ l', (x.2 * y.2 == 0 || isOpp x.1 y.1) = true) →
        (x.2 : K) • E.delta (ext b x.1) (Comb.eval K (ext b) l') =
          (4 : K)⁻¹ • Comb.eval K (cartan E b) (l'.flatMap fun y => (List.range 4).map fun j =>
            (j, x.2 * y.2 * gram x.1 y.1 * wt x.1 j)) := by
      intro l' hl'
      induction l' with
      | nil => simp [e0']
      | cons y l' ih' =>
        have hy := hl' y (by simp)
        have h1 : Comb.eval K (cartan E b) ((List.range 4).map fun j =>
            (j, x.2 * y.2 * gram x.1 y.1 * wt x.1 j)) = ((x.2 * y.2 * gram x.1 y.1 : ℤ) : K) •
              ∑ j : Fin 4, (wtV x.1 j : K) • cartan E b j := by
          rw [Fin.sum_univ_four]
          simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append,
            List.map_cons, List.map_nil, Comb.eval_append, Comb.eval_cons, Comb.eval_nil, wtV]
          push_cast
          simp only [mul_smul, smul_add, add_zero, add_assoc]
          rfl
        have h2 : ((x.2 * y.2 : ℤ) : K) • E.delta (ext b x.1) (ext b y.1) =
            (4 : K)⁻¹ • ((x.2 * y.2 * gram x.1 y.1 : ℤ) : K) •
              ∑ j : Fin 4, (wtV x.1 j : K) • cartan E b j := by
          rw [Bool.or_eq_true] at hy
          rcases hy with hy | hy
          · rw [eq_of_beq hy]; simp
          · rw [delta_opp' h _ _ hy, smul_smul, smul_smul]
            congr 1; push_cast; ring
        rw [List.flatMap_cons, Comb.eval_append, h1, smul_add, ← h2,
          ← ih' fun z hz => hl' z (by simp [hz]), Comb.eval_cons, e2]
        push_cast; module
    rw [cart, List.flatMap_cons, Comb.eval_append, smul_add, ← key l' hx, Comb.eval_cons, e1,
      ih fun z hz => hl z (by simp [hz]), cart]

/-- The commutator `[δ(vₚ, v_q), δ(vᵖ, v^q)]` for a pair with positive weight. -/
lemma commutator_eq [FiniteDimensional K V] (hB : E.B.Nondegenerate) (p q : Fin 26)
    (hpq : 0 < ht2 p q) :
    E.delta (b p) (b q) * E.delta (E.B.dualBasis hB b p) (E.B.dualBasis hB b q) -
      E.delta (E.B.dualBasis hB b p) (E.B.dualBasis hB b q) * E.delta (b p) (b q) =
        (1296 : K)⁻¹ • Comb.eval K (cartan E b) (commC p q) := by
  have h0 := allB_iff.1 (allB_iff.1 comm_check p p.2) q q.2
  rw [decide_eq_true hpq, Bool.cond_true, Bool.and_eq_true] at h0
  have h1 : ∀ m : Fin 26, E.delta (b p) (b q) (E.B.dualBasis hB b m) =
      (108 : K)⁻¹ • Comb.eval K (ext b) (deltaD p q m) := fun m => by
    have h2 : ∀ k, E.delta (b p) (b q) (ext b k) = (36 : K)⁻¹ •
        Comb.eval K (ext b) (deltaC p q k) := fun k => by
      rw [← delta_ext h, ext_coe, ext_coe]
    rw [h.dualBasis_eq hB, map_smul, Comb.map_eval, deltaD, Comb.eval_bind]
    simp only [h2]
    rw [Comb.eval_smul, smul_smul]
    norm_num
  have e1 : ∀ (a a' : K) x y, E.delta (a • x) (a' • y) = (a * a') • E.delta x y :=
    fun a a' x y => by
      ext w
      simp only [delta_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      module
  rw [mul_delta hB (delta_mem_kerDefect hB _ _), h1, h1, h.dualBasis_eq hB, h.dualBasis_eq hB,
    e1, e1, delta_eval h _ _ h0.1, delta_eval h _ _ h0.2, commC, Comb.eval_append]
  module

/-- The sum of the commutators `[δ(vₚ, v_q), δ(vᵖ, v^q)]` over all pairs with positive weight. -/
theorem sum_commutator [FiniteDimensional K V] (hB : E.B.Nondegenerate) :
    ∑ p : Fin 26, ∑ q : Fin 26, (if 0 < ht2 p q then
      E.delta (b p) (b q) * E.delta (E.B.dualBasis hB b p) (E.B.dualBasis hB b q) -
        E.delta (E.B.dualBasis hB b p) (E.B.dualBasis hB b q) * E.delta (b p) (b q) else 0) =
      (-(3 / 2) : K) • ∑ j : Fin 4, (weylVec j : K) • cartan E b j := by
  have h1 : ∀ p q : Fin 26, (if 0 < ht2 p q then
      E.delta (b p) (b q) * E.delta (E.B.dualBasis hB b p) (E.B.dualBasis hB b q) -
        E.delta (E.B.dualBasis hB b p) (E.B.dualBasis hB b q) * E.delta (b p) (b q) else 0) =
      (1296 : K)⁻¹ • Comb.eval K (cartan E b)
        (bif decide (0 < ht2 p q) then commC p q else []) := fun p q => by
    by_cases hpq : 0 < ht2 p q
    · rw [ite_eq_left hpq, commutator_eq h hB p q hpq, decide_eq_true hpq, Bool.cond_true]
    · rw [ite_eq_right hpq, decide_eq_false hpq, Bool.cond_false, Comb.eval_nil, smul_zero]
  simp only [h1, ← Finset.smul_sum]
  have h2 : ∀ p : Fin 26, ∑ q : Fin 26, Comb.eval K (cartan E b)
      (bif decide (0 < ht2 p q) then commC p q else []) = Comb.eval K (cartan E b)
        (total 26 fun q => bif decide (0 < ht2 p q) then commC p q else []) :=
    fun p => (eval_total _ 26 fun q => bif decide (0 < ht2 p q) then commC p q else []).symm
  simp only [h2]
  rw [← eval_total (cartan E b) 26 (fun p => total 26 fun q =>
    bif decide (0 < ht2 p q) then commC p q else []), eval_eq_sum _ 4, Finset.smul_sum,
    Finset.smul_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [eq_of_beq (allB_iff.1 weyl_check j j.2), smul_smul, smul_smul]
    congr 1; push_cast; ring
  · intro x hx
    have hc : ∀ l l' : Comb, x ∈ cart l l' → x.1 < 4 := fun l l' hx => by
      simp only [cart, List.mem_flatMap, List.mem_map, List.mem_range] at hx
      obtain ⟨_, _, _, _, j, hj, rfl⟩ := hx
      exact hj
    simp only [total, List.mem_flatMap] at hx
    obtain ⟨p, _, q, _, hx⟩ := hx
    cases hd : decide (0 < ht2 p q) <;> rw [hd] at hx
    · exact absurd hx (by simp)
    · rw [Bool.cond_true, commC, List.mem_append] at hx
      exact hx.elim (hc _ _) (hc _ _)

end Split

end AlbertModules
