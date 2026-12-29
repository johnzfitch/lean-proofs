/-
The error bounds of the program in `Program.lean`, one lemma for each of its functions.
-/
import KernelCertificates.Program
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace KernelCertificates

open Finset

/-! ### Products and quotients -/

/-- `b` approximates `x` with the scale `S`. -/
def Near (S : ℕ) (x : ℝ) (b : Ball) : Prop := |S * x - b.mid| ≤ b.rad

lemma abs_mul_sub_le {X Y m n r s : ℝ} (h1 : |X - m| ≤ r) (h2 : |Y - n| ≤ s) :
    |X * Y - m * n| ≤ |m| * s + |n| * r + r * s := by
  have e : X * Y - m * n = m * (Y - n) + n * (X - m) + (X - m) * (Y - n) := by ring
  have hr := (abs_nonneg _).trans h1
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  gcongr

/-- Division with rounding. -/
lemma near_div {D : ℕ} (hD : 0 < D) {z : ℝ} {m : ℤ} {r : ℕ} (h : |D * z - m| ≤ r) :
    |z - ((m / (D : ℤ) : ℤ) : ℝ)| ≤ ((r / D + 2 : ℕ) : ℝ) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 : (m : ℝ) = ((m % (D : ℤ) : ℤ) : ℝ) + D * ((m / (D : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv m D).symm
  have h2 : (0 : ℝ) ≤ ((m % (D : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg m (by omega)
  have h3 : ((m % (D : ℤ) : ℤ) : ℝ) < D := by
    exact_mod_cast Int.emod_lt_of_pos m (by omega)
  have h4 : (r : ℝ) < D * ((r / D : ℕ) : ℝ) + D := by
    exact_mod_cast Nat.lt_mul_div_succ r hD
  rw [abs_le] at h ⊢
  rw [h1] at h
  push_cast
  constructor
  · have : 0 < D * (z - ((m / (D : ℤ) : ℤ) : ℝ) + (((r / D : ℕ) : ℝ) + 2)) := by
      nlinarith [h.1]
    linarith [(mul_pos_iff_of_pos_left hD').1 this]
  · have : 0 < D * ((((r / D : ℕ) : ℝ) + 2) - (z - ((m / (D : ℤ) : ℤ) : ℝ))) := by
      nlinarith [h.2]
    linarith [(mul_pos_iff_of_pos_left hD').1 this]

lemma natAbs_real (a : ℤ) : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

lemma Near.mulR {S : ℕ} (hS : 0 < S) {x y : ℝ} {a b : Ball} (ha : Near S x a) (hb : Near S y b) :
    Near S (x * y) (a.mulR S b) := by
  refine near_div hS ?_
  have := abs_mul_sub_le ha hb
  push_cast [natAbs_real]
  rwa [show (S : ℝ) * (S * (x * y)) = S * x * (S * y) by ring]

/-! ### Lists of approximations -/

/-- The entries of the list approximate `f 0, f 1, …`. -/
def NearL (S : ℕ) : (ℕ → ℝ) → List Ball → Prop
  | _, [] => True
  | f, b :: l => Near S (f 0) b ∧ NearL S (fun i => f (i + 1)) l

/-- The entries of the list approximate `f 0, f 1, …` with the same bound `R` for the error. -/
def IntL (S : ℕ) (R : ℝ) : (ℕ → ℝ) → List ℤ → Prop
  | _, [] => True
  | f, b :: l => |S * f 0 - b| ≤ R ∧ IntL S R (fun i => f (i + 1)) l

lemma NearL.toInt {S R : ℕ} : ∀ {f : ℕ → ℝ} {l : List Ball}, NearL S f l → maxRad R l = true →
    IntL S R f (l.map Ball.mid)
  | _, [], _, _ => trivial
  | f, b :: l, h, hR => by
    rw [maxRad, Bool.and_eq_true] at hR
    refine ⟨h.1.trans ?_, h.2.toInt hR.2⟩
    exact_mod_cast Nat.le_of_ble_eq_true hR.1

/-! ### Finite sums -/

/-- `∑ q_i f i` for the entries `q_i` of a list. -/
noncomputable def rdot : List ℤ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | a :: as, f => a * f 0 + rdot as fun i => f (i + 1)

lemma rdot_eq_sum : ∀ (q : List ℤ) (f : ℕ → ℝ),
    rdot q f = ∑ i ∈ range q.length, ((q.getD i 0 : ℤ) : ℝ) * f i
  | [], _ => by simp [rdot]
  | a :: as, f => by
    rw [rdot, rdot_eq_sum as, List.length_cons, sum_range_succ']
    simp [add_comm]

lemma l1_real (a : ℤ) (as : List ℤ) : ((l1 (a :: as) : ℕ) : ℝ) = |(a : ℝ)| + (l1 as : ℕ) := by
  rw [l1]; push_cast [natAbs_real]; rfl

lemma dot_sound {S : ℕ} {R : ℝ} : ∀ (q : List ℤ) {f : ℕ → ℝ} {m : List ℤ}, IntL S R f m →
    q.length ≤ m.length → |S * rdot q f - dot q m| ≤ R * l1 q
  | [], _, _, _, _ => by simp [rdot, dot, l1]
  | a :: as, f, [], _, h => by simp at h
  | a :: as, f, b :: bs, h, hl => by
    have h1 := dot_sound as h.2 (by simpa using hl)
    rw [rdot, dot, l1_real]
    push_cast
    have e : S * (a * f 0 + rdot as fun i => f (i + 1)) - (a * b + dot as bs) =
        a * (S * f 0 - b) + (S * rdot as (fun i => f (i + 1)) - dot as bs) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h2 := mul_le_mul_of_nonneg_left h.1 (abs_nonneg (a : ℝ))
    linarith

lemma rows_sound {S : ℕ} {R : ℝ} (q : List ℤ) : ∀ (n : ℕ) {f : ℕ → ℝ} {m : List ℤ},
    IntL S R f m → q.length + n ≤ m.length + 1 →
    IntL S (R * l1 q) (fun l => rdot q fun a => f (l + a)) (rows q n m) ∧ (rows q n m).length = n
  | 0, _, _, _, _ => ⟨trivial, rfl⟩
  | n + 1, f, m, h, hl => by
    have h1 := dot_sound q h (by omega)
    have h2 : IntL S R (fun i => f (i + 1)) m.tail := by
      cases m with
      | nil => trivial
      | cons b bs => exact h.2
    have h3 := rows_sound q n h2 (by rw [List.length_tail]; omega)
    refine ⟨⟨?_, ?_⟩, by rw [rows, List.length_cons, h3.2]⟩
    · simpa using h1
    · convert h3.1 using 4 with l a
      rw [Nat.add_right_comm]

/-- The error of a finite sum `∑ c_l u_l v_l` with `c_l ≥ 0`. -/
lemma form_sound {S : ℕ} {R R' : ℝ} : ∀ (c : List ℤ) {u v : ℕ → ℝ} {bu bv : List ℤ},
    (∀ x ∈ c, 0 ≤ x) → IntL S R u bu → IntL S R' v bv → c.length ≤ bu.length →
    c.length ≤ bv.length → |S * S * rdot c (fun l => u l * v l) - dot (pmul c bu) bv| ≤
      R' * l1 (pmul c bu) + R * l1 (pmul c bv) + R * R' * l1 c
  | [], _, _, _, _, _, _, _, _, _ => by simp [rdot, dot, pmul, l1]
  | c :: cs, u, v, [], _, _, _, _, h, _ => by simp at h
  | c :: cs, u, v, _, [], _, _, _, _, h => by simp at h
  | c :: cs, u, v, a :: as, b :: bs, hc, hu, hv, h1, h2 => by
    have h3 := form_sound cs (fun x hx => hc x (List.mem_cons_of_mem _ hx)) hu.2 hv.2
      (by simpa using h1) (by simpa using h2)
    have h4 := abs_mul_sub_le hu.1 hv.1
    have hc0 : (0 : ℝ) ≤ c := by exact_mod_cast hc c List.mem_cons_self
    simp only [pmul, dot, rdot, l1_real]
    push_cast
    have e : S * S * (c * (u 0 * v 0) + rdot cs fun i => u (i + 1) * v (i + 1)) -
        (c * a * b + dot (pmul cs as) bs) = c * (S * u 0 * (S * v 0) - a * b) +
        (S * S * rdot cs (fun i => u (i + 1) * v (i + 1)) - dot (pmul cs as) bs) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc0]
    have h5 := mul_le_mul_of_nonneg_left h4 hc0
    linarith

/-! ### Sums and conditions with an index -/

lemma sumZ_eq (f : ℕ → ℤ) : ∀ n, sumZ f n = ∑ i ∈ range n, f i
  | 0 => by simp [sumZ]
  | n + 1 => by rw [sumZ, sumZ_eq f n, sum_range_succ]

lemma of_allB {f : ℕ → Bool} : ∀ {n : ℕ}, allB f n = true → ∀ i < n, f i = true
  | 0, _, i, hi => by omega
  | n + 1, h, i, hi => by
    rw [allB, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact of_allB h.2 i hi
    · exact h.1

/-! ### Matrices with a dominant diagonal -/

/-- If every diagonal entry is at least the sum of the absolute values of the other entries of its
row, the form of a symmetric matrix is at least `∑ x_i² t_i` with the differences `t_i`. -/
lemma form_ge_of_dominant {m : ℕ} {N : Fin m → Fin m → ℝ} (hs : ∀ i j, N i j = N j i)
    (x : Fin m → ℝ) : ∑ i, x i ^ 2 * ∑ j, (if i = j then N i j else -|N i j|) ≤
      ∑ i, ∑ j, x i * x j * N i j := by
  set t : Fin m → Fin m → ℝ := fun i j => if i = j then N i j else -|N i j| with ht
  have hts : ∀ i j, t i j = t j i := by
    intro i j
    simp only [ht, hs i j, eq_comm]
  have h1 : ∀ i j, (x i ^ 2 * t i j + x j ^ 2 * t j i) / 2 ≤ x i * x j * N i j := by
    intro i j
    rw [← hts i j]
    by_cases hij : i = j
    · subst hij
      simp only [ht, ite_true]
      apply le_of_eq; ring
    · simp only [ht, ite_eq_right hij]
      have h2 : |x i * x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      have h3 : -(|x i * x j| * |N i j|) ≤ x i * x j * N i j := by
        rw [← abs_mul]; exact neg_abs_le _
      nlinarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg (N i j))]
  calc ∑ i, x i ^ 2 * ∑ j, t i j
      = ∑ i, ∑ j, (x i ^ 2 * t i j + x j ^ 2 * t j i) / 2 := by
        simp only [add_div, sum_add_distrib]
        rw [sum_comm (f := fun i j => x j ^ 2 * t j i / 2), ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
    _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j

end KernelCertificates
