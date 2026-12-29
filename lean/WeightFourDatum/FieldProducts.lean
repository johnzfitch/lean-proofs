/-
"The Weight-Four Datum", tools for Definition 3.1: products of fields.

A field on a vector space `U` is a family `A_(n)`, `n ∈ ℤ`, of endomorphisms with `A_(n) c = 0`
for large `n`. The product `A_(r) B` of two fields is again a field. Two fields are local if a power
of `z - w` kills their commutator. Proved are the Borcherds identity for two local fields
(`borcherds`), and Dong's lemma: if `A`, `B`, `C` are local to each other, then `A_(r) B` is local
to `C` (`Local.fprod`).

Let `J(r, m, n) = ∑ⱼ (-1)^j C(r,j) (A_(m+r-j) B_(n+j) - (-1)^r B_(n+r-j) A_(m+j))`. Both proofs
use only `J(r, m+1, n) - J(r, m, n+1) = J(r+1, m, n)` (`J_pascal`). For the Borcherds identity both
sides satisfy this relation, they are zero for large `r`, and for `m = 0` they agree by definition.
For Dong's lemma the relation is used for a downward induction on `r`.
-/
import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

namespace WeightFourDatum

namespace Field

noncomputable section

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- The field condition: `A_(n) c = 0` for `n ≥ N(c)`. -/
def IsField (A : ℤ → Module.End ℝ U) : Prop := ∀ c, ∃ N : ℤ, ∀ n, N ≤ n → A n c = 0

/-- The sum `J(r, m, n)`, the right side of the Borcherds identity. -/
def J (A B : ℤ → Module.End ℝ U) (r m n : ℤ) (c : U) : U :=
  ∑ᶠ j : ℕ, ((-1) ^ j * Ring.choose r j) •
    (A (m + r - j) (B (n + j) c) - (r.negOnePow : ℤ) • B (n + r - j) (A (m + j) c))

variable {A B C : ℤ → Module.End ℝ U}

omit [Module ℝ U] in
lemma finsum_range {f : ℕ → U} {N : ℕ} (h : ∀ j, N ≤ j → f j = 0) :
    ∑ᶠ j, f j = ∑ j ∈ Finset.range N, f j :=
  finsum_eq_sum_of_support_subset _ fun j hj => by
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    exact hj (h j (by omega))

lemma J_eq {r m n : ℤ} {c : U} {N : ℕ} (hA : ∀ k : ℤ, m + N ≤ k → A k c = 0)
    (hB : ∀ k : ℤ, n + N ≤ k → B k c = 0) : J A B r m n c = ∑ j ∈ Finset.range N,
      ((-1) ^ j * Ring.choose r j) •
        (A (m + r - j) (B (n + j) c) - (r.negOnePow : ℤ) • B (n + r - j) (A (m + j) c)) :=
  finsum_range fun j hj => by
    rw [hA _ (by omega), hB _ (by omega), map_zero, map_zero, smul_zero, sub_zero, smul_zero]

/-- A common bound for the sums. -/
lemma exists_bound (hA : IsField A) (hB : IsField B) (m n : ℤ) (c : U) : ∃ N : ℕ,
    (∀ k : ℤ, m + N ≤ k → A k c = 0) ∧ ∀ k : ℤ, n + N ≤ k → B k c = 0 := by
  obtain ⟨a, ha⟩ := hA c
  obtain ⟨b, hb⟩ := hB c
  exact ⟨(a - m).toNat + (b - n).toNat, fun k hk => ha k (by omega), fun k hk => hb k (by omega)⟩

omit [Module ℝ U] in
lemma sum_pascal (m : ℤ) (f : ℕ → U) {N : ℕ} (hf : f (N + 1) = 0) :
    ∑ j ∈ Finset.range (N + 1), Ring.choose (m + 1) j • f j =
      ∑ j ∈ Finset.range (N + 1), Ring.choose m j • f j +
        ∑ j ∈ Finset.range (N + 1), Ring.choose m j • f (j + 1) := by
  rw [Finset.sum_range_succ (fun j => Ring.choose m j • f (j + 1)) N, hf, smul_zero, add_zero,
    Finset.sum_range_succ', Finset.sum_range_succ' (n := N)]
  simp only [Ring.choose_succ_succ, add_smul, Finset.sum_add_distrib, Ring.choose_zero_right]
  abel

omit [Module ℝ U] in
lemma sum_pascal' (r : ℤ) (f : ℕ → U) {N : ℕ} (hf : f (N + 1) = 0) :
    ∑ j ∈ Finset.range (N + 1), ((-1) ^ j * Ring.choose (r + 1) j) • f j =
      ∑ j ∈ Finset.range (N + 1), ((-1) ^ j * Ring.choose r j) • f j -
        ∑ j ∈ Finset.range (N + 1), ((-1) ^ j * Ring.choose r j) • f (j + 1) := by
  have h := sum_pascal r (fun j => ((-1 : ℤ) ^ j) • f j) (N := N) (by rw [hf, smul_zero])
  simp only [smul_smul, pow_succ, mul_neg, mul_one, neg_smul, smul_neg, Finset.sum_neg_distrib,
    ← sub_eq_add_neg] at h
  simp only [mul_comm ((-1 : ℤ) ^ _) (Ring.choose _ _)]
  exact h

/-- `J(r, m+1, n) - J(r, m, n+1) = J(r+1, m, n)`. -/
lemma J_pascal (hA : IsField A) (hB : IsField B) (r m n : ℤ) (c : U) :
    J A B r (m + 1) n c - J A B r m (n + 1) c = J A B (r + 1) m n c := by
  obtain ⟨N, h1, h2⟩ := exists_bound hA hB m n c
  rw [J_eq (N := N + 1) (fun k hk => h1 k (by push_cast at hk; omega))
      (fun k hk => h2 k (by push_cast at hk; omega)),
    J_eq (N := N + 1) (fun k hk => h1 k (by push_cast at hk; omega))
      (fun k hk => h2 k (by push_cast at hk; omega)),
    J_eq (N := N + 1) (fun k hk => h1 k (by push_cast at hk; omega))
      (fun k hk => h2 k (by push_cast at hk; omega))]
  have h3 := sum_pascal' r (fun j => A (m + r + 1 - j) (B (n + j) c)) (N := N) (by
    rw [h2 _ (by push_cast; omega), map_zero])
  have h4 := sum_pascal' r (fun j => (r.negOnePow : ℤ) • B (n + r + 1 - j) (A (m + j) c)) (N := N)
    (by rw [h1 _ (by push_cast; omega), map_zero, smul_zero])
  have h5 : ∑ j ∈ Finset.range (N + 1), ((-1) ^ j * Ring.choose (r + 1) j) •
      (A (m + (r + 1) - j) (B (n + j) c) -
        ((r + 1).negOnePow : ℤ) • B (n + (r + 1) - j) (A (m + j) c)) =
      ∑ j ∈ Finset.range (N + 1), ((-1) ^ j * Ring.choose (r + 1) j) •
        A (m + r + 1 - j) (B (n + j) c) +
      ∑ j ∈ Finset.range (N + 1), ((-1) ^ j * Ring.choose (r + 1) j) •
        (r.negOnePow : ℤ) • B (n + r + 1 - j) (A (m + j) c) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Int.negOnePow_succ, Units.val_neg, neg_smul, sub_neg_eq_add, smul_add, ← add_assoc,
        ← add_assoc]
  rw [h5, h3, h4]
  simp only [smul_sub, Finset.sum_sub_distrib]
  have e1 : ∀ j : ℕ, m + 1 + r - j = m + r + 1 - j := fun j => by ring
  have e2 : ∀ j : ℕ, n + 1 + r - j = n + r + 1 - j := fun j => by ring
  have e3 : ∀ j : ℕ, m + r + 1 - ((j + 1 : ℕ) : ℤ) = m + r - j := fun j => by push_cast; ring
  have e4 : ∀ j : ℕ, n + r + 1 - ((j + 1 : ℕ) : ℤ) = n + r - j := fun j => by push_cast; ring
  have e5 : ∀ (k : ℤ) (j : ℕ), k + ((j + 1 : ℕ) : ℤ) = k + 1 + j := fun k j => by push_cast; ring
  simp only [e1, e2, e3, e4, e5]
  abel

lemma J_zero (m n : ℤ) (c : U) :
    J A B 0 m n c = A m (B n c) - B n (A m c) := by
  rw [J, finsum_eq_single _ 0 fun j hj => by
    rw [Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj), mul_zero, zero_smul]]
  simp

/-- The differences of the commutator: the coefficients of `(z - w)^N [A(z), B(w)]`. -/
def dif (A B : ℤ → Module.End ℝ U) : ℕ → ℤ → ℤ → Module.End ℝ U
  | 0, m, n => A m * B n - B n * A m
  | N + 1, m, n => dif A B N (m + 1) n - dif A B N m (n + 1)

/-- `A` and `B` are local: `(z - w)^N [A(z), B(w)] = 0` for some `N`. -/
def Local (A B : ℤ → Module.End ℝ U) : Prop := ∃ N, ∀ m n, dif A B N m n = 0

lemma J_natCast (hA : IsField A) (hB : IsField B) (N : ℕ) (m n : ℤ) (c : U) :
    J A B N m n c = dif A B N m n c := by
  induction N generalizing m n with
  | zero => rw [Nat.cast_zero, J_zero]; rfl
  | succ N ih => rw [Nat.cast_succ, ← J_pascal hA hB, ih, ih]; rfl

lemma dif_mono {N M : ℕ} (hNM : N ≤ M) (h : ∀ m n, dif A B N m n = 0) (m n : ℤ) :
    dif A B M m n = 0 := by
  induction M, hNM using Nat.le_induction generalizing m n with
  | base => exact h m n
  | succ M _ ih => rw [dif, ih, ih, sub_zero]

lemma dif_symm (N : ℕ) (m n : ℤ) : dif B A N n m = (-1 : ℝ) ^ (N + 1) • dif A B N m n := by
  induction N generalizing m n with
  | zero => simp [dif]
  | succ N ih => rw [dif, dif, ih, ih, pow_succ _ (N + 1)]; module

lemma Local.symm (h : Local A B) : Local B A :=
  h.imp fun N hN m n => by rw [dif_symm, hN, smul_zero]

lemma dif_add (B' : ℤ → Module.End ℝ U) (N : ℕ) (m n : ℤ) :
    dif A (B + B') N m n = dif A B N m n + dif A B' N m n := by
  induction N generalizing m n with
  | zero => simp only [dif, Pi.add_apply, mul_add, add_mul]; abel
  | succ N ih => simp only [dif, ih]; abel

lemma dif_smul (r : ℝ) (N : ℕ) (m n : ℤ) : dif A (r • B) N m n = r • dif A B N m n := by
  induction N generalizing m n with
  | zero => simp only [dif, Pi.smul_apply, mul_smul_comm, smul_mul_assoc, smul_sub]
  | succ N ih => simp only [dif, ih, smul_sub]

lemma Local.add {B' : ℤ → Module.End ℝ U} (h : Local A B) (h' : Local A B') : Local A (B + B') := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨M, hM⟩ := h'
  exact ⟨max N M, fun m n => by
    rw [dif_add, dif_mono (le_max_left N M) hN, dif_mono (le_max_right N M) hM, add_zero]⟩

lemma Local.smul (r : ℝ) (h : Local A B) : Local A (r • B) :=
  h.imp fun N hN m n => by rw [dif_smul, hN, smul_zero]

/-- For local fields the sums `J(r, m, n)` are zero for large `r`. -/
lemma Local.J_eq_zero (hA : IsField A) (hB : IsField B) (h : Local A B) :
    ∃ R : ℤ, ∀ r, R ≤ r → ∀ m n c, J A B r m n c = 0 := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun r hr m n c => ?_⟩
  obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ r)
  rw [J_natCast hA hB, dif_mono (by omega) hN, LinearMap.zero_apply]

omit [Module ℝ U] in
/-- A downward induction for functions with the relation of `J_pascal`. -/
lemma eq_zero_of_pascal {D : ℤ → ℤ → ℤ → U} {R : ℤ} (hR : ∀ r, R ≤ r → ∀ m n, D r m n = 0)
    (h0 : ∀ r n, D r 0 n = 0) (h : ∀ r m n, D r (m + 1) n - D r m (n + 1) = D (r + 1) m n)
    (r m n : ℤ) : D r m n = 0 := by
  have key : ∀ k : ℕ, ∀ r, R - k ≤ r → ∀ m n, D r m n = 0 := fun k => by
    induction k with
    | zero => exact fun r hr => hR r (by omega)
    | succ k ih =>
      intro r hr m
      have h1 : ∀ m n, D r (m + 1) n = D r m (n + 1) := fun m n => by
        rw [← sub_eq_zero, h, ih _ (by push_cast at hr; omega)]
      induction m with
      | zero => exact h0 r
      | succ i hi => exact fun n => by rw [h1, hi]
      | pred i hi =>
        intro n
        have := h1 (-(i : ℤ) - 1) (n - 1)
        rw [sub_add_cancel, sub_add_cancel, hi] at this
        exact this.symm
  exact key (R - r).toNat r (by omega) m n

/-! ### The products -/

/-- The product `A_(r) B` of two fields:
`(A_(r) B)_(n) = ∑ⱼ (-1)^j C(r,j) (A_(r-j) B_(n+j) - (-1)^r B_(n+r-j) A_(j))`. -/
def fprod (hA : IsField A) (hB : IsField B) (r n : ℤ) : Module.End ℝ U where
  toFun := J A B r 0 n
  map_add' c c' := by
    obtain ⟨N, h1, h2⟩ := exists_bound hA hB 0 n c
    obtain ⟨M, h3, h4⟩ := exists_bound hA hB 0 n c'
    rw [J_eq (N := N + M) (fun k hk => h1 k (by push_cast at hk; omega))
        (fun k hk => h2 k (by push_cast at hk; omega)),
      J_eq (N := N + M) (fun k hk => h3 k (by push_cast at hk; omega))
        (fun k hk => h4 k (by push_cast at hk; omega)),
      J_eq (N := N + M)
        (fun k hk => by
          rw [map_add, h1 k (by push_cast at hk; omega), h3 k (by push_cast at hk; omega),
            add_zero])
        (fun k hk => by
          rw [map_add, h2 k (by push_cast at hk; omega), h4 k (by push_cast at hk; omega),
            add_zero]), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_add, map_add, map_add, map_add, ← smul_add]
      congr 1
      rw [smul_add]
      abel
  map_smul' s c := by
    obtain ⟨N, h1, h2⟩ := exists_bound hA hB 0 n c
    rw [J_eq h1 h2, J_eq (N := N) (fun k hk => by rw [map_smul, h1 k hk, smul_zero])
      (fun k hk => by rw [map_smul, h2 k hk, smul_zero]), RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul, map_smul, map_smul, map_smul, smul_comm (r.negOnePow : ℤ) s, ← smul_sub,
        smul_comm s]

lemma fprod_apply (hA : IsField A) (hB : IsField B) (r n : ℤ) (c : U) :
    fprod hA hB r n c = J A B r 0 n c := rfl

/-- `A_(r) B` is a field. -/
lemma isField_fprod (hA : IsField A) (hB : IsField B) (r : ℤ) : IsField (fprod hA hB r) := by
  intro c
  obtain ⟨N, h1, h2⟩ := exists_bound hA hB 0 0 c
  choose b hb using fun j : ℕ => hB (A j c)
  obtain ⟨M, hM⟩ := ((Finset.range N).image b).bddAbove
  refine ⟨max N (M - r + N), fun n hn => ?_⟩
  rw [fprod_apply, J_eq (N := N) h1 (fun k hk => h2 k (by omega))]
  refine Finset.sum_eq_zero fun j hj => ?_
  have h3 : b j ≤ M := hM (Finset.mem_coe.2 (Finset.mem_image_of_mem b hj))
  rw [Finset.mem_range] at hj
  rw [h2 _ (by omega), map_zero, zero_add, hb j _ (by omega), smul_zero, sub_zero, smul_zero]

/-- The Borcherds identity for two local fields. -/
theorem borcherds (hA : IsField A) (hB : IsField B) (h : Local A B) (m n r : ℤ) (c : U) :
    ∑ᶠ j : ℕ, Ring.choose m j • fprod hA hB (r + j) (m + n - j) c = J A B r m n c := by
  obtain ⟨R, hR⟩ := h.J_eq_zero hA hB
  have hL : ∀ (r m n : ℤ) (N : ℕ), R ≤ r + N →
      ∑ᶠ j : ℕ, Ring.choose m j • J A B (r + j) 0 (m + n - j) c =
        ∑ j ∈ Finset.range N, Ring.choose m j • J A B (r + j) 0 (m + n - j) c :=
    fun r m n N hN => finsum_range fun j hj => by rw [hR _ (by omega), smul_zero]
  rw [← sub_eq_zero]
  refine eq_zero_of_pascal (D := fun r m n =>
    ∑ᶠ j : ℕ, Ring.choose m j • J A B (r + j) 0 (m + n - j) c - J A B r m n c) (R := R)
    (fun r hr m n => ?_) (fun r n => ?_) (fun r m n => ?_) r m n
  · rw [hL r m n 0 (by push_cast; omega), hR r hr, Finset.sum_range_zero, sub_zero]
  · rw [finsum_eq_single _ 0 fun j hj => by
      rw [Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj), zero_smul]]
    simp
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, R ≤ r + N := ⟨(R - r).toNat, by omega⟩
    rw [hL r (m + 1) n (N + 1) (by push_cast; omega), hL r m (n + 1) (N + 1) (by push_cast; omega),
      hL (r + 1) m n (N + 1) (by push_cast; omega), ← J_pascal hA hB,
      sum_pascal m _ (by rw [hR _ (by push_cast; omega)])]
    have e1 : ∀ j : ℕ, m + 1 + n - j = m + (n + 1) - j := fun j => by ring
    have e2 : ∀ j : ℕ, m + 1 + n - ((j + 1 : ℕ) : ℤ) = m + n - j := fun j => by push_cast; ring
    have e3 : ∀ j : ℕ, r + ((j + 1 : ℕ) : ℤ) = r + 1 + j := fun j => by push_cast; ring
    simp only [e2, e3]
    simp only [e1]
    abel

/-! ### Dong's lemma -/

/-- The shift by `v` of a function on `ℤ³`. -/
def sh (v : ℤ × ℤ × ℤ) : Module.End ℝ (ℤ × ℤ × ℤ → U) := LinearMap.funLeft ℝ U (· + v)

lemma sh_apply (v : ℤ × ℤ × ℤ) (f : ℤ × ℤ × ℤ → U) (x) : sh v f x = f (x + v) := rfl

lemma sh_comm (v w : ℤ × ℤ × ℤ) : Commute (sh v) (sh w : Module.End ℝ (ℤ × ℤ × ℤ → U)) := by
  refine LinearMap.ext fun f => funext fun x => ?_
  change f (x + v + w) = f (x + w + v)
  rw [add_right_comm]

/-- `D` commutes with the shifts and with sums that are finite at every point. -/
structure Nice (D : Module.End ℝ (ℤ × ℤ × ℤ → U)) : Prop where
  comm : ∀ v, Commute D (sh v)
  sum : ∀ f : ℕ → ℤ × ℤ × ℤ → U, (∀ x, ∃ N, ∀ j, N ≤ j → f j x = 0) →
    (∀ x, ∃ N, ∀ j, N ≤ j → D (f j) x = 0) ∧
      D (fun x => ∑ᶠ j, f j x) = fun x => ∑ᶠ j, D (f j) x

lemma nice_one : Nice (1 : Module.End ℝ (ℤ × ℤ × ℤ → U)) :=
  ⟨fun _ => Commute.one_left _, fun _ hf => ⟨hf, rfl⟩⟩

lemma Nice.mul {D E : Module.End ℝ (ℤ × ℤ × ℤ → U)} (hD : Nice D) (hE : Nice E) : Nice (D * E) :=
  ⟨fun v => (hD.comm v).mul_left (hE.comm v), fun f hf => by
    obtain ⟨h1, h2⟩ := hE.sum f hf
    obtain ⟨h3, h4⟩ := hD.sum _ h1
    exact ⟨h3, by rw [Module.End.mul_apply, h2, h4]; rfl⟩⟩

lemma Nice.pow {D : Module.End ℝ (ℤ × ℤ × ℤ → U)} (hD : Nice D) (N : ℕ) : Nice (D ^ N) := by
  induction N with
  | zero => exact nice_one
  | succ N ih => rw [pow_succ]; exact ih.mul hD

lemma nice_sub (v w : ℤ × ℤ × ℤ) : Nice (sh v - sh w : Module.End ℝ (ℤ × ℤ × ℤ → U)) :=
  ⟨fun z => (sh_comm v z).sub_left (sh_comm w z), fun f hf => by
    have hs : ∀ x, (Function.support fun j => f j x).Finite := fun x => by
      obtain ⟨N, hN⟩ := hf x
      refine (Set.finite_lt_nat N).subset fun j hj => ?_
      by_contra hlt
      exact hj (hN j (not_lt.1 hlt))
    refine ⟨fun x => ?_, funext fun x => ?_⟩
    · obtain ⟨N, hN⟩ := hf (x + v)
      obtain ⟨M, hM⟩ := hf (x + w)
      refine ⟨max N M, fun j hj => ?_⟩
      change f j (x + v) - f j (x + w) = 0
      rw [hN j (le_trans (le_max_left N M) hj), hM j (le_trans (le_max_right N M) hj), sub_zero]
    · change ∑ᶠ j, f j (x + v) - ∑ᶠ j, f j (x + w) = ∑ᶠ j, (f j (x + v) - f j (x + w))
      exact (finsum_sub_distrib (hs _) (hs _)).symm⟩

/-- `e₁ - e₃`, `e₂ - e₃` and `e₁ - e₂` as difference operators. -/
def d13 : Module.End ℝ (ℤ × ℤ × ℤ → U) := sh (1, 0, 0) - sh (0, 0, 1)
def d23 : Module.End ℝ (ℤ × ℤ × ℤ → U) := sh (0, 1, 0) - sh (0, 0, 1)
def d12 : Module.End ℝ (ℤ × ℤ × ℤ → U) := sh (1, 0, 0) - sh (0, 1, 0)

lemma d13_pow (f : ℤ → Module.End ℝ U) (v : ℤ → U) (N : ℕ) :
    (d13 ^ N) (fun x => f x.2.1 (dif A C 0 x.1 x.2.2 (v x.2.1))) =
      fun x => f x.2.1 (dif A C N x.1 x.2.2 (v x.2.1)) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    funext ⟨m, n, p⟩
    simp only [d13, LinearMap.sub_apply, Pi.sub_apply, sh_apply, Prod.mk_add_mk, add_zero, dif,
      map_sub]

lemma d23_pow (f : ℤ → Module.End ℝ U) (v : ℤ → U) (N : ℕ) :
    (d23 ^ N) (fun x => f x.1 (dif B C 0 x.2.1 x.2.2 (v x.1))) =
      fun x => f x.1 (dif B C N x.2.1 x.2.2 (v x.1)) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    funext ⟨m, n, p⟩
    simp only [d23, LinearMap.sub_apply, Pi.sub_apply, sh_apply, Prod.mk_add_mk, add_zero, dif,
      map_sub]

lemma pow_add_apply {M : Type*} [AddCommGroup M] [Module ℝ M] {a c : Module.End ℝ M}
    (hac : Commute a c) {x : M} (hx : a x = 0) (N : ℕ) : ((a + c) ^ N) x = (c ^ N) x := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ', Module.End.mul_apply, ih, LinearMap.add_apply, ← Module.End.mul_apply a,
      (hac.pow_right N).eq, Module.End.mul_apply, hx, map_zero, zero_add, pow_succ',
      Module.End.mul_apply]

/-- Dong's lemma: if `A`, `B`, `C` are local to each other, then `A_(r) B` is local to `C`. -/
theorem Local.fprod (hA : IsField A) (hB : IsField B) (hAB : Local A B)
    (hAC : Local A C) (hBC : Local B C) (r : ℤ) : Local (fprod hA hB r) C := by
  obtain ⟨R, hR⟩ := hAB.J_eq_zero hA hB
  obtain ⟨N₁, h1⟩ := hAC
  obtain ⟨N₂, h2⟩ := hBC
  set N := max N₁ N₂
  replace h1 : ∀ m n, dif A C N m n = 0 := dif_mono (le_max_left N₁ N₂) h1
  replace h2 : ∀ m n, dif B C N m n = 0 := dif_mono (le_max_right N₁ N₂) h2
  -- the commutator of `J(r, m, n)` with `C_(p)`
  let K : U → ℤ → ℤ × ℤ × ℤ → U := fun u r x =>
    J A B r x.1 x.2.1 (C x.2.2 u) - C x.2.2 (J A B r x.1 x.2.1 u)
  have hc13 : ∀ a b, Commute (d13 ^ a) (d23 ^ b : Module.End ℝ (ℤ × ℤ × ℤ → U)) := fun a b =>
    (((sh_comm _ _).sub_left (sh_comm _ _)).sub_right
      ((sh_comm _ _).sub_left (sh_comm _ _))).pow_pow a b
  have hc12 : Commute d12 (d23 : Module.End ℝ (ℤ × ℤ × ℤ → U)) :=
    ((sh_comm _ _).sub_left (sh_comm _ _)).sub_right ((sh_comm _ _).sub_left (sh_comm _ _))
  have hP : ∀ u r, d12 (K u r) = K u (r + 1) := fun u r => funext fun ⟨m, n, p⟩ => by
    simp only [d12, LinearMap.sub_apply, Pi.sub_apply, sh_apply, Prod.mk_add_mk, add_zero, K,
      ← J_pascal hA hB, map_sub]
    abel
  -- `(z - x)^N (w - x)^N` kills the commutator
  have hE : ∀ u r, (d13 ^ N) ((d23 ^ N) (K u r)) = 0 := fun u r => by
    let F : ℤ × ℤ × ℤ → U := fun x =>
      A x.1 (B x.2.1 (C x.2.2 u)) - C x.2.2 (A x.1 (B x.2.1 u))
    let G : ℤ × ℤ × ℤ → U := fun x =>
      B x.2.1 (A x.1 (C x.2.2 u)) - C x.2.2 (B x.2.1 (A x.1 u))
    have hF : (d13 ^ N) ((d23 ^ N) F) = 0 := by
      have e : F = (fun x => A x.1 (dif B C 0 x.2.1 x.2.2 ((fun _ => u) x.1))) +
          fun x => (1 : Module.End ℝ U) (dif A C 0 x.1 x.2.2 (B x.2.1 u)) := funext fun x => by
        simp [F, dif]
      rw [e, map_add, map_add, d23_pow A (fun _ => u), ← Module.End.mul_apply (d13 ^ N) (d23 ^ N),
        (hc13 N N).eq, Module.End.mul_apply (d23 ^ N), d13_pow (fun _ => 1) (fun n => B n u)]
      simp only [h1, h2, LinearMap.zero_apply, map_zero]
      rw [show (fun _ : ℤ × ℤ × ℤ => (0 : U)) = 0 from rfl, map_zero, map_zero, add_zero]
    have hG : (d13 ^ N) ((d23 ^ N) G) = 0 := by
      have e : G = (fun x => B x.2.1 (dif A C 0 x.1 x.2.2 ((fun _ => u) x.2.1))) +
          fun x => (1 : Module.End ℝ U) (dif B C 0 x.2.1 x.2.2 (A x.1 u)) := funext fun x => by
        simp [G, dif]
      rw [e, map_add, map_add, d23_pow (fun _ => 1) (fun n => A n u),
        ← Module.End.mul_apply (d13 ^ N) (d23 ^ N),
        (hc13 N N).eq, Module.End.mul_apply (d23 ^ N), d13_pow B (fun _ => u)]
      simp only [h1, h2, LinearMap.zero_apply, map_zero]
      rw [show (fun _ : ℤ × ℤ × ℤ => (0 : U)) = 0 from rfl, map_zero, map_zero, add_zero]
    let f : ℕ → ℤ × ℤ × ℤ → U := fun j => ((-1) ^ j * Ring.choose r j) •
      (sh (r - j, (j : ℤ), 0) F - (r.negOnePow : ℤ) • sh ((j : ℤ), r - j, 0) G)
    have hf : ∀ x, ∃ N, ∀ j, N ≤ j → f j x = 0 := fun ⟨m, n, p⟩ => by
      obtain ⟨N, h3, h4⟩ := exists_bound hA hB m n u
      obtain ⟨M, h5, h6⟩ := exists_bound hA hB m n (C p u)
      refine ⟨N + M, fun j hj => ?_⟩
      simp only [f, F, G, Pi.smul_apply, Pi.sub_apply, sh_apply, Prod.mk_add_mk, add_zero]
      rw [h3 _ (by omega), h4 _ (by omega), h5 _ (by omega), h6 _ (by omega)]
      simp
    have hK : K u r = fun x => ∑ᶠ j, f j x := funext fun ⟨m, n, p⟩ => by
      obtain ⟨N, h3, h4⟩ := exists_bound hA hB m n u
      obtain ⟨M, h5, h6⟩ := exists_bound hA hB m n (C p u)
      change J A B r m n (C p u) - C p (J A B r m n u) = _
      rw [J_eq (N := N + M) (fun k hk => h3 k (by push_cast at hk; omega))
          (fun k hk => h4 k (by push_cast at hk; omega)),
        J_eq (N := N + M) (fun k hk => h5 k (by push_cast at hk; omega))
          (fun k hk => h6 k (by push_cast at hk; omega)), map_sum, ← Finset.sum_sub_distrib,
        finsum_range (N := N + M) fun j hj => ?_]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [f, F, G, Pi.smul_apply, Pi.sub_apply, sh_apply, Prod.mk_add_mk, add_zero,
          map_zsmul, map_sub, add_sub_assoc]
        module
      · simp only [f, F, G, Pi.smul_apply, Pi.sub_apply, sh_apply, Prod.mk_add_mk, add_zero]
        rw [h3 _ (by omega), h4 _ (by omega), h5 _ (by omega), h6 _ (by omega)]
        simp
    have hD : Nice (d13 ^ N * d23 ^ N : Module.End ℝ (ℤ × ℤ × ℤ → U)) :=
      ((nice_sub _ _).pow N).mul ((nice_sub _ _).pow N)
    rw [hK, ← Module.End.mul_apply, (hD.sum f hf).2]
    refine funext fun x => finsum_eq_zero_of_forall_eq_zero fun j => ?_
    have h3 : ∀ v (H : ℤ × ℤ × ℤ → U), (d13 ^ N) ((d23 ^ N) H) = 0 →
        (d13 ^ N * d23 ^ N : Module.End ℝ (ℤ × ℤ × ℤ → U)) (sh v H) = 0 := fun v H hH => by
      rw [← Module.End.mul_apply, (hD.comm v).eq, Module.End.mul_apply, Module.End.mul_apply, hH,
        map_zero]
    simp only [f, map_zsmul, map_sub, h3 _ F hF, h3 _ G hG, smul_zero, sub_zero, Pi.zero_apply]
  -- the downward induction
  have key : ∀ k : ℕ, ∀ r, R - k ≤ r → ∃ M : ℕ, ∀ u, (d23 ^ M) (K u r) = 0 := fun k => by
    induction k with
    | zero => exact fun r hr => ⟨0, fun u => funext fun x => by
        change J A B r _ _ _ - C _ (J A B r _ _ _) = 0
        rw [hR r (by omega), hR r (by omega), map_zero, sub_zero]⟩
    | succ k ih =>
      intro r hr
      obtain ⟨M, hM⟩ := ih (r + 1) (by push_cast at hr; omega)
      refine ⟨N + (N + M), fun u => ?_⟩
      have h3 : d12 ((d23 ^ (N + M)) (K u r)) = 0 := by
        rw [← Module.End.mul_apply, (hc12.pow_right _).eq, Module.End.mul_apply, hP, pow_add,
          Module.End.mul_apply, hM, map_zero]
      have h4 : (d13 : Module.End ℝ (ℤ × ℤ × ℤ → U)) = d12 + d23 := by
        simp only [d12, d13, d23]; abel
      rw [pow_add, Module.End.mul_apply, ← pow_add_apply hc12 h3 N, ← h4, add_comm N M, pow_add,
        Module.End.mul_apply (d23 ^ M), ← Module.End.mul_apply, (hc13 N M).eq,
        Module.End.mul_apply, hE, map_zero]
  obtain ⟨M, hM⟩ := key (R - r).toNat r (by omega)
  refine ⟨M, fun n p => LinearMap.ext fun u => ?_⟩
  have h3 : ∀ (H : ℤ × ℤ × ℤ → U), (∀ n p, H (0, n, p) = dif (Field.fprod hA hB r) C 0 n p u) →
      ∀ M n p, (d23 ^ M) H (0, n, p) = dif (Field.fprod hA hB r) C M n p u := fun H hH M => by
    induction M with
    | zero => exact hH
    | succ M ih =>
      intro n p
      rw [pow_succ', Module.End.mul_apply]
      simp only [d23, LinearMap.sub_apply, Pi.sub_apply, sh_apply, Prod.mk_add_mk, add_zero,
        dif] at ih ⊢
      rw [ih, ih]
  rw [← h3 (K u r) (fun n p => rfl) M n p, hM, LinearMap.zero_apply, Pi.zero_apply]

end

end Field

end WeightFourDatum
