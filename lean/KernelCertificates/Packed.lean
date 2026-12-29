/-
The program in `PackedProgram.lean` computes the same matrices as the program in `Program.lean`:
`Cert.check_of_checkP`.

Let `X = 2^{w+1} + 2`, let `a = ∑_{i<n} q_{n-1-i} X^i` and `b = ∑_i m_i X^i`. The coefficient of
`X^{n-1+l}` in the product `a b` is `∑_a q_a m_{l+a}`, and the terms below `X^{n-1}` are together
smaller than `X^{n-1}/2` if `n (∑|q_a|) max|m_i| < X/2`. So a division with rounding gives
`∑_l (∑_a q_a m_{l+a}) X^l`, and the digits of this number are the sums.
-/
import KernelCertificates.PackedProgram
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace KernelCertificates

/-! ### Powers of `X` -/

lemma halfX_pos (w : ℕ) : 0 < halfX w := by rw [halfX]; positivity

lemma powX_one (w : ℕ) : powX w 1 = 2 * halfX w := by
  rw [powX, halfX, pow_one, pow_succ]; push_cast; ring

lemma powX_eq (w n : ℕ) : powX w n = powX w 1 ^ n := by
  rw [powX, powX, pow_one]; push_cast; rfl

lemma powX_pos (w n : ℕ) : 0 < powX w n := by rw [powX]; positivity

lemma one_le_powX (w : ℕ) : 1 ≤ powX w 1 := powX_pos w 1

/-! ### The product -/

/-- `∑_a q_a (∑_i m_{a+i} X^i)`. -/
def val (X : ℤ) : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | a :: q, m => a * pack X m + val X q m.tail

lemma val_nil (X : ℤ) : ∀ q, val X q [] = 0
  | [] => rfl
  | a :: q => by simp [val, pack, val_nil X q]

lemma dot_nil_right : ∀ q, dot q [] = 0
  | [] => rfl
  | _ :: _ => rfl

lemma val_eq (X : ℤ) : ∀ q m, val X q m = dot q m + X * val X q m.tail
  | [], m => by simp [val, dot]
  | a :: q, [] => by simp [val_nil, dot]
  | a :: q, b :: m => by
    have := val_eq X q m
    simp only [val, pack, dot, List.tail_cons]
    rw [this]; ring

lemma pack_append (X a : ℤ) : ∀ l, pack X (l ++ [a]) = pack X l + X ^ l.length * a
  | [] => by simp [pack]
  | b :: l => by
    rw [List.cons_append, pack, pack_append X a l, pack, List.length_cons, pow_succ]; ring

lemma abs_pack_reverse_le {X : ℤ} (hX : 1 ≤ X) : ∀ q,
    |pack X q.reverse| * X ≤ l1 q * X ^ q.length
  | [] => by simp [pack, l1]
  | a :: q => by
    have h := abs_pack_reverse_le hX q
    have h1 : (0 : ℤ) < X ^ q.length := pow_pos (by linarith) _
    rw [List.reverse_cons, pack_append, List.length_reverse, List.length_cons, l1, pow_succ]
    have h2 : |pack X q.reverse + X ^ q.length * a| ≤ |pack X q.reverse| + X ^ q.length * |a| := by
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_of_pos h1]
    have h3 : (l1 q : ℤ) * X ^ q.length ≤ l1 q * (X ^ q.length * X) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h1.le hX) (by positivity)
    push_cast
    calc |pack X q.reverse + X ^ q.length * a| * X
        ≤ (|pack X q.reverse| + X ^ q.length * |a|) * X :=
          mul_le_mul_of_nonneg_right h2 (by linarith)
      _ ≤ _ := by linarith

/-- The product is `X^{n-1} ∑_l (∑_a q_a m_{l+a}) X^l` and a small rest. -/
lemma abs_mul_sub_val_le {X Bd : ℤ} (hX : 1 ≤ X) (hB : 0 ≤ Bd) : ∀ (q m : List ℤ),
    (∀ a ∈ m, |a| ≤ Bd) →
    |X * (X * (pack X q.reverse * pack X m) - X ^ q.length * val X q m)| ≤
      q.length * (l1 q * Bd) * X ^ q.length
  | [], m, _ => by simp [pack, val]
  | a :: q, [], _ => by
    simp only [pack, val_nil, mul_zero, sub_zero, abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) hB))
      (pow_nonneg (by linarith) _)
  | a :: q, b :: m, h => by
    have h1 := abs_mul_sub_val_le hX hB q m fun c hc => h c (List.mem_cons_of_mem _ hc)
    have h2 := abs_pack_reverse_le hX q
    have h3 : |b| ≤ Bd := h b (List.mem_cons_self ..)
    have h4 : (0 : ℤ) < X ^ q.length := pow_pos (by linarith) _
    have hX0 : 0 ≤ X := by linarith
    rw [List.reverse_cons, pack_append, List.length_reverse, List.length_cons, l1, pack, val, pack,
      List.tail_cons]
    set P := pack X q.reverse
    set p := pack X m
    set v := val X q m
    set Y := X ^ q.length
    have e : X * (X * ((P + Y * a) * (b + X * p)) - X ^ (q.length + 1) * (a * (b + X * p) + v)) =
        X * b * (P * X) + X * (X * (X * (P * p) - Y * v)) := by
      rw [pow_succ]; ring
    rw [e]
    have h5 : |X * b * (P * X)| ≤ X * Bd * (l1 q * Y) := by
      rw [abs_mul, abs_mul, abs_mul P, abs_of_nonneg hX0]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h3 hX0) h2 (by positivity) (by positivity)
    have h6 : |X * (X * (X * (P * p) - Y * v))| ≤ X * (q.length * (l1 q * Bd) * Y) := by
      rw [abs_mul, abs_of_nonneg hX0]
      exact mul_le_mul_of_nonneg_left h1 hX0
    refine (abs_add_le _ _).trans ((add_le_add h5 h6).trans ?_)
    rw [pow_succ]
    push_cast
    have h7 : (0 : ℤ) ≤ (q.length + 1) * (|a| * Bd) * (Y * X) := by positivity
    rw [← sub_nonneg]
    refine h7.trans (le_of_eq ?_)
    ring

lemma abs_le_l1 : ∀ (l : List ℤ), ∀ a ∈ l, |a| ≤ l1 l
  | [], a, h => by simp at h
  | b :: l, a, h => by
    rw [l1]
    push_cast
    rcases List.mem_cons.1 h with rfl | h
    · linarith [(Int.natCast_nonneg (l1 l) : (0 : ℤ) ≤ l1 l)]
    · linarith [abs_le_l1 l a h, abs_nonneg b]

lemma abs_dot_le {Bd : ℤ} (hB : 0 ≤ Bd) : ∀ (q m : List ℤ), (∀ a ∈ m, |a| ≤ Bd) →
    |dot q m| ≤ l1 q * Bd
  | [], m, _ => by simp [dot, l1]
  | a :: q, [], _ => by
    rw [dot_nil_right, abs_zero]; positivity
  | a :: q, b :: m, h => by
    have h1 := abs_dot_le hB q m fun c hc => h c (List.mem_cons_of_mem _ hc)
    rw [dot, l1]
    push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h b (List.mem_cons_self ..)) (abs_nonneg a)) h1

lemma corr_eq {w : ℕ} {Bd : ℤ} (hB : 0 ≤ Bd) {q m : List ℤ} (h : ∀ a ∈ m, |a| ≤ Bd)
    (hs : q.length * (l1 q * Bd) < halfX w) :
    corr w q.length (pack (powX w 1) q.reverse) (pack (powX w 1) m) = val (powX w 1) q m := by
  have h1 := abs_mul_sub_val_le (one_le_powX w) hB q m h
  set X := powX w 1 with hX
  have hX0 : 0 < X := powX_pos w 1
  have h2 : 0 < X ^ q.length := pow_pos hX0 _
  have h3 := h1.trans_lt (mul_lt_mul_of_pos_right hs h2)
  obtain ⟨h4, h5⟩ := abs_lt.1 h3
  rw [corr, powX_eq w 2, powX_eq w q.length, powX_eq w (q.length + 1), ← hX]
  set P := pack X q.reverse * pack X m
  set v := val X q m
  have e : X ^ 2 * P + halfX w * X ^ q.length =
      (X * (X * P - X ^ q.length * v) + halfX w * X ^ q.length) + X ^ (q.length + 1) * v := by
    rw [pow_succ X q.length]; ring
  rw [e, Int.add_mul_ediv_left _ _ (pow_pos hX0 _).ne', Int.ediv_eq_zero_of_lt (by linarith),
    zero_add]
  have : X ^ (q.length + 1) = 2 * (halfX w * X ^ q.length) := by
    rw [pow_succ]; nth_rw 2 [hX]; rw [powX_one]; ring
  rw [this]
  linarith

/-! ### The digits -/

lemma digit_eq {w : ℕ} {d : ℤ} (h : |d| < halfX w) (N : ℤ) :
    digit w (d + powX w 1 * N) = d ∧ (d + powX w 1 * N + halfX w) / powX w 1 = N := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have h3 : 0 ≤ d + halfX w := by linarith
  have h4 : d + halfX w < powX w 1 := by rw [powX_one]; linarith
  rw [digit, show d + powX w 1 * N + halfX w = d + halfX w + powX w 1 * N by ring,
    Int.add_mul_emod_self_left, Int.emod_eq_of_lt h3 h4,
    Int.add_mul_ediv_left _ _ (powX_pos w 1).ne', Int.ediv_eq_zero_of_lt h3 h4]
  constructor <;> ring

lemma abs_dot_lt {w : ℕ} {Bd : ℤ} (hB : 0 ≤ Bd) {q m : List ℤ} (h : ∀ a ∈ m, |a| ≤ Bd)
    (hs : q.length * (l1 q * Bd) < halfX w) : |dot q m| < halfX w := by
  cases q with
  | nil => simp [dot, halfX_pos]
  | cons a q =>
    refine (abs_dot_le hB _ _ h).trans_lt (lt_of_le_of_lt ?_ hs)
    refine le_mul_of_one_le_left (by positivity) ?_
    rw [List.length_cons]; push_cast; linarith [(Int.natCast_nonneg q.length)]

lemma digit_val {w : ℕ} {Bd : ℤ} (hB : 0 ≤ Bd) {q m : List ℤ} (h : ∀ a ∈ m, |a| ≤ Bd)
    (hs : q.length * (l1 q * Bd) < halfX w) : digit w (val (powX w 1) q m) = dot q m := by
  rw [val_eq]
  exact (digit_eq (abs_dot_lt hB h hs) _).1

lemma unpack_val {w : ℕ} {Bd : ℤ} (hB : 0 ≤ Bd) {q : List ℤ}
    (hs : q.length * (l1 q * Bd) < halfX w) : ∀ (n : ℕ) (m : List ℤ), (∀ a ∈ m, |a| ≤ Bd) →
    unpack w n (val (powX w 1) q m) = rows q n m
  | 0, _, _ => rfl
  | n + 1, m, h => by
    rw [unpack, rows, digit_val hB h hs, val_eq, (digit_eq (abs_dot_lt hB h hs) _).2,
      unpack_val hB hs n m.tail fun a ha => h a (List.mem_of_mem_tail ha)]

lemma dot_take : ∀ (q m : List ℤ) (k : ℕ), q.length ≤ k → dot q (m.take k) = dot q m
  | [], _, _, _ => rfl
  | a :: q, m, 0, h => by simp at h
  | a :: q, [], k + 1, _ => by simp
  | a :: q, b :: m, k + 1, h => by
    rw [List.take_succ_cons, dot, dot, dot_take q m k (by simpa using h)]

lemma rows_take (q : List ℤ) : ∀ (n : ℕ) (m : List ℤ) (k : ℕ), n + q.length ≤ k →
    rows q n (m.take k) = rows q n m
  | 0, _, _, _ => rfl
  | n + 1, m, 0, h => by omega
  | n + 1, m, k + 1, h => by
    rw [rows, rows, dot_take q m (k + 1) (by omega)]
    have : (m.take (k + 1)).tail = m.tail.take k := by cases m <;> simp
    rw [this, rows_take q n m.tail k (by omega)]

/-! ### The matrices -/

lemma length_rows (q : List ℤ) : ∀ (n : ℕ) (m : List ℤ), (rows q n m).length = n
  | 0, _ => rfl
  | n + 1, m => by rw [rows, List.length_cons, length_rows q n]

lemma length_coeffs (P : Params) : ∀ n l c, (coeffs P n l c).length = n
  | 0, _, _ => rfl
  | n + 1, l, c => by rw [coeffs, List.length_cons, length_coeffs P n]

lemma length_pmul : ∀ (a b : List ℤ), a.length = b.length → (pmul a b).length = a.length
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    rw [pmul, List.length_cons, List.length_cons, length_pmul as bs (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

namespace Cert

variable {C : Cert} {w : ℕ}

lemma lt_half {n a b : ℕ} (h : Nat.blt (n * (a * b)) (2 ^ w) = true) :
    (n * (a * (b : ℤ)) : ℤ) < halfX w := by
  have : n * (a * b) < 2 ^ w := by simpa using h
  rw [halfX]
  exact_mod_cast this.trans (Nat.lt_succ_self _)

lemma BP_eq (h0 : ∀ q ∈ C.Q, q.length ≤ C.M) (hs : C.sizes w = true) : C.BP w = C.B := by
  simp only [sizes, Bool.and_eq_true, List.all_eq_true] at hs
  refine List.map_congr_left fun q hq => ?_
  have h1 := lt_half (hs.1.1 q hq)
  rw [corr_eq (by positivity) (abs_le_l1 _) h1, unpack_val (by positivity) h1 _ _ (abs_le_l1 _),
    midsT, rows_take _ _ _ _ (by have := h0 q hq; omega)]

lemma gramP_eq (h0 : ∀ q ∈ C.Q, q.length ≤ C.M) (hs : C.sizes w = true) :
    C.gramP w = C.gram := by
  have hB := BP_eq h0 hs
  simp only [sizes, Bool.and_eq_true, List.all_eq_true] at hs
  refine List.map_congr_left fun q hq => ?_
  rw [PB, List.map_map, hB]
  refine List.map_congr_left fun b hb => ?_
  have h1 := lt_half (hs.1.2 q hq b (hB ▸ hb))
  rw [Function.comp_apply, corr_eq (by positivity) (abs_le_l1 _) h1,
    digit_val (by positivity) (abs_le_l1 _) h1]

lemma VP_eq (h0 : ∀ q ∈ C.Q, q.length ≤ C.M) (hs : C.sizes w = true) : C.VP w = C.V := by
  rw [VP, BP_eq h0 hs, V]

lemma length_V {v : List ℤ} (hv : v ∈ C.V) : v.length = C.M := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hv
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hb
  rw [length_pmul _ _ (by rw [cs, length_coeffs, length_rows]), cs, length_coeffs]

lemma formP_eq (h0 : ∀ q ∈ C.Q, q.length ≤ C.M) (hs : C.sizes w = true) :
    C.formP w = C.form := by
  have hB := BP_eq h0 hs
  have hV := VP_eq h0 hs
  simp only [sizes, Bool.and_eq_true, List.all_eq_true] at hs
  rw [formP, PV, List.map_map, hV, form]
  refine List.map_congr_left fun v hv => ?_
  rw [Function.comp_apply, PB, List.map_map, hB]
  refine List.map_congr_left fun b hb => ?_
  have h1 := lt_half (hs.2 v (hV ▸ hv) b (hB ▸ hb))
  rw [← length_V hv] at h1 ⊢
  rw [Function.comp_apply, corr_eq (by positivity) (abs_le_l1 _) h1,
    digit_val (by positivity) (abs_le_l1 _) h1]

lemma checkAll'_eq : ∀ (l : List (ℕ × ℕ)) (n : ℕ),
    C.checkAll' C.gram C.form C.nV n l = C.checkAll n l
  | [], _ => rfl
  | b :: l, n => by rw [checkAll', checkAll, checkAll'_eq l]; rfl

/-- **The two programs agree**: a positive answer of the faster program is a positive answer of the
program in `Program.lean`. -/
theorem check_of_checkP {l : List (ℕ × ℕ)} (h : C.checkP w l = true) : C.check l = true := by
  simp only [checkP, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h0, hs⟩, hG⟩, hT⟩, hA⟩ := h
  have h1 : ∀ q ∈ C.Q, q.length ≤ C.M := by
    simp only [check0, Bool.and_eq_true, List.all_eq_true] at h0
    exact fun q hq => Nat.le_of_ble_eq_true (h0.2 q hq).2
  have hV : C.nVP w = C.nV := by rw [nVP, VP_eq h1 hs, nV]
  rw [gramP_eq h1 hs] at hG hA
  rw [formP_eq h1 hs, hV] at hT hA
  rw [checkAll'_eq] at hA
  simp only [check, Bool.and_eq_true]
  exact ⟨⟨⟨h0, hG⟩, hT⟩, hA⟩

end Cert

end KernelCertificates
