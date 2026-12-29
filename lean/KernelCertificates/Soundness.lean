/-
What a positive answer of the program in `Program.lean` means: `Cert.sound`. If `C.check l` is
`true`, and if the numbers in `C` are approximations of `tanh(L/4)` and of the boundary terms, then
the eigenvalue `σ_n` of `T_α` on `[-L/2, L/2]` satisfies
  `lo/K ≤ 2^k σ_n ≤ mu/K + ∫_{-L/2}^{L/2} e^{-αt} dt - tr/(Sc S g)`
for the `n`-th pair `(lo, mu)` of the list `l`. The proof combines `SeparableBound.lean` with the
error bounds of `Approx.lean` and `MomentBounds.lean`.
-/
import KernelCertificates.MomentBounds
import KernelCertificates.SeparableBound

namespace KernelCertificates

open Finset EichlerKernel MeasureTheory Function
open scoped InnerProductSpace

/-! ### Combinations of the functions `f_l` -/

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The vector `∑_a q_a F_a`. -/
noncomputable def vecOf : (ℕ → H) → List ℤ → H
  | _, [] => 0
  | F, a :: as => (a : ℝ) • F 0 + vecOf (fun i => F (i + 1)) as

lemma inner_vecOf (v : H) : ∀ (q : List ℤ) (F : ℕ → H),
    ⟪v, vecOf F q⟫_ℝ = rdot q fun a => ⟪v, F a⟫_ℝ
  | [], _ => by simp [vecOf, rdot]
  | a :: as, F => by
    rw [vecOf, rdot, inner_add_right, real_inner_smul_right, inner_vecOf v as]

lemma norm_sum_smul_sq {m : ℕ} (e : ℕ → H) (x : Fin m → ℝ) :
    ‖∑ i, x i • e i‖ ^ 2 = ∑ i, ∑ j : Fin m, x i * x j * ⟪e i, e j⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, _root_.sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [_root_.inner_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]

/-- The finite sum `∑_{l<M} d_l ⟨F_l, u⟩ ⟨F_l, v⟩`. -/
noncomputable def fin2 (M : ℕ) (d : ℕ → ℝ) (F : ℕ → H) (u v : H) : ℝ :=
  ∑ l ∈ range M, d l * (⟪F l, u⟫_ℝ * ⟪F l, v⟫_ℝ)

lemma fin2_self (M : ℕ) (d : ℕ → ℝ) (F : ℕ → H) (u : H) :
    ∑ l ∈ range M, d l * ⟪F l, u⟫_ℝ ^ 2 = fin2 M d F u u :=
  sum_congr rfl fun l _ => by rw [sq]

lemma fin2_comm (M : ℕ) (d : ℕ → ℝ) (F : ℕ → H) (u v : H) : fin2 M d F u v = fin2 M d F v u :=
  sum_congr rfl fun l _ => by rw [mul_comm ⟪F l, u⟫_ℝ]

lemma fin2_sum {m : ℕ} (M : ℕ) (d : ℕ → ℝ) (F : ℕ → H) (e : ℕ → H) (x : Fin m → ℝ) :
    fin2 M d F (∑ i, x i • e i) (∑ i, x i • e i) =
      ∑ i, ∑ j : Fin m, x i * x j * fin2 M d F (e i) (e j) := by
  have h : ∀ l, d l * (⟪F l, ∑ i, x i • e i⟫_ℝ * ⟪F l, ∑ i, x i • e i⟫_ℝ) =
      ∑ i, ∑ j : Fin m, x i * x j * (d l * (⟪F l, e i⟫_ℝ * ⟪F l, e j⟫_ℝ)) := by
    intro l
    rw [_root_.inner_sum, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right, real_inner_smul_right]; ring
  simp only [fin2, h]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [mul_sum]

end

/-! ### The two matrices -/

lemma entry_map {X Y : Type*} (f : X → Y → ℤ) (A : List X) (B : List Y) (x : X) (y : Y) {i j : ℕ}
    (hi : i < A.length) (hj : j < B.length) :
    Cert.entry (A.map fun a => B.map fun b => f a b) i j = f (A.getD i x) (B.getD j y) := by
  simp [Cert.entry, List.getD_eq_getElem?_getD, hi, hj]

lemma getD_map {X Y : Type*} (f : X → Y) (A : List X) (x : X) (y : Y) {i : ℕ}
    (hi : i < A.length) : (A.map f).getD i y = f (A.getD i x) := by
  simp [List.getD_eq_getElem?_getD, hi]

namespace Cert

variable {C : Cert}

/-- The `i`-th list of coefficients. -/
def row (C : Cert) (i : ℕ) : List ℤ := C.Q.getD i []

lemma row_mem {i : ℕ} (hi : i < C.m) : C.row i ∈ C.Q := by
  rw [row, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

/-- The first group of conditions, as propositions. -/
structure Good (C : Cert) : Prop where
  p : 0 < C.p
  q : 0 < C.q
  ad : 0 < C.ad
  S : 0 < C.S
  Sc : 0 < C.Sc
  K : 0 < C.K
  g : 0 < C.g
  R : maxRad C.R C.balls = true
  len : ∀ i < C.m, (C.row i).length + C.M ≤ C.steps + 2 ∧ (C.row i).length ≤ C.M

lemma good_of_check0 (h : C.check0 = true) : C.Good := by
  simp only [check0, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  have lt : ∀ {a b : ℕ}, Nat.blt a b = true → a < b := fun h => by simpa using h
  refine ⟨lt h1, lt h2, lt h3, lt h4, lt h5, lt h6, lt h7, h8, fun i hi => ?_⟩
  have := h9 _ (row_mem hi)
  exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2⟩

lemma B_getD {i : ℕ} (hi : i < C.m) : C.B.getD i [] = rows (C.row i) C.M C.mids :=
  getD_map _ _ _ _ hi

lemma V_getD {i : ℕ} (hi : i < C.m) : C.V.getD i [] = pmul C.cs (C.B.getD i []) :=
  getD_map _ _ _ _ (by rw [B, List.length_map]; exact hi)

lemma nQ_getD {i : ℕ} (hi : i < C.m) : C.nQ.getD i 0 = l1 (C.row i) := getD_map _ _ _ _ hi

lemma nV_getD {i : ℕ} (hi : i < C.m) : C.nV.getD i 0 = l1 (C.V.getD i []) :=
  getD_map _ _ _ _ (by rw [V, B, List.length_map, List.length_map]; exact hi)

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {F : ℕ → H} {mo : ℕ → ℝ}

/-- The test vector `e_i`. -/
noncomputable def ev (C : Cert) (F : ℕ → H) (i : ℕ) : H := vecOf F (C.row i)

/-- The coefficients `d_l` of the finite sum. -/
noncomputable def d (C : Cert) (l : ℕ) : ℝ := ((C.cs.getD l 0 : ℤ) : ℝ) / C.Sc

lemma B_sound (hC : C.Good) (hF : ∀ l m, ⟪F l, F m⟫_ℝ = mo (l + m)) (hm : IntL C.S C.R mo C.mids)
    (hl : C.mids.length = C.steps + 2) {i : ℕ} (hi : i < C.m) :
    IntL C.S (C.R * (C.nQ.getD i 0 : ℕ)) (fun l => ⟪F l, C.ev F i⟫_ℝ) (C.B.getD i []) ∧
      (C.B.getD i []).length = C.M := by
  have h1 := rows_sound (C.row i) C.M hm (by have := (hC.len i hi).1; omega)
  rw [B_getD hi, nQ_getD hi]
  simpa only [ev, inner_vecOf, hF] using h1

lemma gram_sound (hC : C.Good) (hF : ∀ l m, ⟪F l, F m⟫_ℝ = mo (l + m))
    (hm : IntL C.S C.R mo C.mids) (hl : C.mids.length = C.steps + 2) {i j : ℕ} (hi : i < C.m)
    (hj : j < C.m) : |C.S * ⟪C.ev F i, C.ev F j⟫_ℝ - entry C.gram i j| ≤ C.errG i j := by
  obtain ⟨h1, h2⟩ := B_sound hC hF hm hl hj
  have h3 := dot_sound (C.row i) h1 (by rw [h2]; exact (hC.len i hi).2)
  have e1 : entry C.gram i j = dot (C.row i) (C.B.getD j []) :=
    entry_map _ _ _ [] [] hi (by rw [B, List.length_map]; exact hj)
  have e2 : ⟪C.ev F i, C.ev F j⟫_ℝ = rdot (C.row i) fun l => ⟪F l, C.ev F j⟫_ℝ :=
    (real_inner_comm _ _).trans ((inner_vecOf (C.ev F j) (C.row i) F).trans
      (congrArg (rdot _) (funext fun l => real_inner_comm _ _)))
  rw [e1, e2, errG, nQ_getD hi]
  push_cast
  refine h3.trans (le_of_eq ?_)
  ring

lemma form_entry_sound (hC : C.Good) (hF : ∀ l m, ⟪F l, F m⟫_ℝ = mo (l + m))
    (hm : IntL C.S C.R mo C.mids) (hl : C.mids.length = C.steps + 2)
    (hc : C.cs.length = C.M) (hc0 : ∀ x ∈ C.cs, 0 ≤ x) {i j : ℕ} (hi : i < C.m) (hj : j < C.m) :
    |C.Sc * C.S * C.S * fin2 C.M C.d F (C.ev F i) (C.ev F j) - entry C.form i j| ≤
      C.errA i j := by
  obtain ⟨h1, h2⟩ := B_sound hC hF hm hl hi
  obtain ⟨h3, h4⟩ := B_sound hC hF hm hl hj
  have h5 := form_sound C.cs hc0 h1 h3 (by rw [h2, hc]) (by rw [h4, hc])
  have hSc : (C.Sc : ℝ) ≠ 0 := by exact_mod_cast hC.Sc.ne'
  have e1 : entry C.form i j = dot (C.V.getD i []) (C.B.getD j []) :=
    entry_map _ _ _ [] [] (by rw [V, B, List.length_map, List.length_map]; exact hi)
      (by rw [B, List.length_map]; exact hj)
  have e2 : C.Sc * C.S * C.S * fin2 C.M C.d F (C.ev F i) (C.ev F j) =
      C.S * C.S * rdot C.cs fun l => ⟪F l, C.ev F i⟫_ℝ * ⟪F l, C.ev F j⟫_ℝ := by
    rw [rdot_eq_sum, hc, fin2, mul_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [d]; field_simp
  rw [e1, e2, V_getD hi, errA, nV_getD hi, nV_getD hj, V_getD hi, V_getD hj]
  push_cast
  refine h5.trans (le_of_eq ?_)
  ring

/-- The error of `cell`. -/
lemma cell_sound (hC : C.Good) (hF : ∀ l m, ⟪F l, F m⟫_ℝ = mo (l + m))
    (hm : IntL C.S C.R mo C.mids) (hl : C.mids.length = C.steps + 2)
    (hc : C.cs.length = C.M) (hc0 : ∀ x ∈ C.cs, 0 ≤ x) (u : ℕ) {i j : ℕ} (hi : i < C.m)
    (hj : j < C.m) : |(C.K * C.Sc * C.S * C.S : ℝ) * (u / C.K * ⟪C.ev F i, C.ev F j⟫_ℝ -
      fin2 C.M C.d F (C.ev F i) (C.ev F j)) - C.cell u i j| ≤ C.errC u i j := by
  have h1 := gram_sound hC hF hm hl hi hj
  have h2 := form_entry_sound hC hF hm hl hc hc0 hi hj
  have hK : (C.K : ℝ) ≠ 0 := by exact_mod_cast hC.K.ne'
  rw [cell, errC]
  push_cast
  have e : (C.K * C.Sc * C.S * C.S : ℝ) * (u / C.K * ⟪C.ev F i, C.ev F j⟫_ℝ -
      fin2 C.M C.d F (C.ev F i) (C.ev F j)) -
      (C.Sc * C.S * u * entry C.gram i j - C.K * entry C.form i j) =
      C.Sc * C.S * u * (C.S * ⟪C.ev F i, C.ev F j⟫_ℝ - entry C.gram i j) +
        -(C.K * (C.Sc * C.S * C.S * fin2 C.M C.d F (C.ev F i) (C.ev F j) - entry C.form i j)) := by
    field_simp
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact add_le_add (abs_mul_le_of (by positivity) h1) (abs_mul_le_of (by positivity) h2)

/-! ### The three checks -/

lemma gram_le (hC : C.Good) (hF : ∀ l m, ⟪F l, F m⟫_ℝ = mo (l + m))
    (hm : IntL C.S C.R mo C.mids) (hl : C.mids.length = C.steps + 2) (h : C.checkG = true)
    (x : Fin C.m → ℝ) : ‖∑ i, x i • C.ev F i‖ ^ 2 ≤ C.g / C.S * ∑ i, x i ^ 2 := by
  have hS : (0 : ℝ) < C.S := by exact_mod_cast hC.S
  have h1 := form_ge_of_dominant (N := fun i j : Fin C.m => -⟪C.ev F i, C.ev F j⟫_ℝ)
    (fun i j => by simp only [real_inner_comm]) x
  have h2 : ∀ i : Fin C.m, -(C.g / C.S : ℝ) ≤ ∑ j : Fin C.m, (if i = j
      then -⟪C.ev F i, C.ev F j⟫_ℝ else -|-⟪C.ev F i, C.ev F j⟫_ℝ|) := by
    intro i
    have h3 := of_decide_eq_true (of_allB h i i.2)
    rw [sumZ_eq, sum_range] at h3
    have h4 : (∑ j : Fin C.m, (|((entry C.gram i j : ℤ) : ℝ)| + C.errG i j)) ≤ C.g := by
      have : ((∑ j : Fin C.m, (((entry C.gram i j).natAbs + C.errG i j : ℕ) : ℤ) : ℤ) : ℝ) ≤
        ((C.g : ℤ) : ℝ) := by exact_mod_cast h3
      push_cast [natAbs_real] at this
      exact this
    have h5 : ∑ j : Fin C.m, |⟪C.ev F i, C.ev F j⟫_ℝ| ≤ C.g / C.S := by
      rw [le_div_iff₀ hS, sum_mul]
      refine le_trans (sum_le_sum fun j _ => ?_) h4
      have h6 := gram_sound hC hF hm hl i.2 j.2
      calc |⟪C.ev F i, C.ev F j⟫_ℝ| * C.S = |C.S * ⟪C.ev F i, C.ev F j⟫_ℝ| := by
            rw [abs_mul, abs_of_pos hS, mul_comm]
        _ = |entry C.gram i j + (C.S * ⟪C.ev F i, C.ev F j⟫_ℝ - entry C.gram i j)| := by
            rw [add_sub_cancel]
        _ ≤ _ := (abs_add_le _ _).trans (by gcongr)
    calc -(C.g / C.S : ℝ) ≤ -∑ j : Fin C.m, |⟪C.ev F i, C.ev F j⟫_ℝ| := neg_le_neg h5
      _ ≤ _ := by
        rw [← sum_neg_distrib]
        refine sum_le_sum fun j _ => ?_
        rw [abs_neg]
        split_ifs
        · exact neg_le_neg (le_abs_self _)
        · exact le_rfl
  have h3 : -(C.g / C.S : ℝ) * ∑ i, x i ^ 2 ≤
      ∑ i, ∑ j : Fin C.m, x i * x j * -⟪C.ev F i, C.ev F j⟫_ℝ := by
    refine le_trans ?_ h1
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h2 i) (sq_nonneg _)
  rw [norm_sum_smul_sq]
  simp only [mul_neg, sum_neg_distrib] at h3
  linarith

lemma trace_ge (hC : C.Good) (hF : ∀ l m, ⟪F l, F m⟫_ℝ = mo (l + m))
    (hm : IntL C.S C.R mo C.mids) (hl : C.mids.length = C.steps + 2)
    (hc : C.cs.length = C.M) (hc0 : ∀ x ∈ C.cs, 0 ≤ x) (h : C.checkT = true) :
    (C.tr : ℝ) ≤ C.Sc * C.S * C.S * ∑ i : Fin C.m, fin2 C.M C.d F (C.ev F i) (C.ev F i) := by
  have h1 := of_decide_eq_true h
  rw [sumZ_eq, sum_range] at h1
  have h2 : (C.tr : ℝ) ≤
      ∑ i : Fin C.m, (((entry C.form i i : ℤ) : ℝ) - ((C.errA i i : ℕ) : ℝ)) := by
    exact_mod_cast h1
  refine h2.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have := (abs_le.1 (form_entry_sound hC hF hm hl hc hc0 i.2 i.2)).1
  linarith

lemma beq_fin {n : ℕ} (i j : Fin n) : (Nat.beq i j = true) ↔ i = j := by
  rw [Nat.beq_eq, Fin.ext_iff]

/-- The lower bound: the finite sum is larger than `(lo/K) ‖u‖²` on the span of `e_0, …, e_n`. -/
lemma lower_sound (hC : C.Good) (hF : ∀ l m, ⟪F l, F m⟫_ℝ = mo (l + m))
    (hm : IntL C.S C.R mo C.mids) (hl : C.mids.length = C.steps + 2)
    (hc : C.cs.length = C.M) (hc0 : ∀ x ∈ C.cs, 0 ≤ x) {n lo : ℕ} (h : C.checkLo n lo = true)
    (x : Fin (n + 1) → ℝ) (hx : x ≠ 0) : (lo / C.K : ℝ) * ‖∑ i, x i • C.ev F i‖ ^ 2 <
      ∑ l ∈ range C.M, C.d l * ⟪F l, ∑ i, x i • C.ev F i⟫_ℝ ^ 2 := by
  rw [checkLo, Bool.and_eq_true] at h
  obtain ⟨hn, h⟩ := h
  have hn' : n < C.m := by simpa using hn
  have hK : (0 : ℝ) < C.K := by exact_mod_cast hC.K
  have hS : (0 : ℝ) < C.S := by exact_mod_cast hC.S
  have hSc : (0 : ℝ) < C.Sc := by exact_mod_cast hC.Sc
  set Z : ℝ := C.K * C.Sc * C.S * C.S with hZ
  have hZ0 : 0 < Z := by positivity
  set N : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j => fin2 C.M C.d F (C.ev F i) (C.ev F j) -
    lo / C.K * ⟪C.ev F i, C.ev F j⟫_ℝ with hN
  have h1 := form_ge_of_dominant (N := N)
    (fun i j => by simp only [hN]; rw [real_inner_comm, fin2_comm]) x
  have h2 : ∀ i, 0 < ∑ j, (if i = j then N i j else -|N i j|) := by
    intro i
    have h3 := of_decide_eq_true (of_allB h i i.2)
    rw [sumZ_eq, sum_range] at h3
    have h4 : (0 : ℝ) < ((∑ j : Fin (n + 1), cond (Nat.beq i j)
        (-C.cell lo i j - (C.errC lo i j : ℤ))
        (-(((C.cell lo i j).natAbs + C.errC lo i j : ℕ) : ℤ)) : ℤ) : ℝ) := by exact_mod_cast h3
    refine (mul_pos_iff_of_pos_left hZ0).1 (h4.trans_le ?_)
    rw [Int.cast_sum, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have h5 := cell_sound hC hF hm hl hc hc0 lo (i := i) (j := j) (by omega) (by omega)
    have e : (C.K * C.Sc * C.S * C.S : ℝ) * (lo / C.K * ⟪C.ev F i, C.ev F j⟫_ℝ -
        fin2 C.M C.d F (C.ev F i) (C.ev F j)) = -(Z * N i j) := by rw [hZ, hN]; ring
    rw [e] at h5
    by_cases hij : i = j
    · rw [ite_eq_left hij, (beq_fin i j).2 hij, Bool.cond_true]
      push_cast
      linarith [(abs_le.1 h5).2]
    · rw [ite_eq_right hij, Bool.eq_false_iff.2 (mt (beq_fin i j).1 hij), Bool.cond_false]
      push_cast [natAbs_real]
      have h6 : Z * |N i j| = |-(Z * N i j)| := by rw [abs_neg, abs_mul, abs_of_pos hZ0]
      have h7 := abs_add_le ((C.cell lo i j : ℤ) : ℝ) (-(Z * N i j) - C.cell lo i j)
      rw [add_sub_cancel, ← h6] at h7
      linarith
  have h3 : 0 < ∑ i, x i ^ 2 * ∑ j, (if i = j then N i j else -|N i j|) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    refine sum_pos' (fun j _ => mul_nonneg (sq_nonneg _) (h2 j).le) ⟨i, mem_univ _, ?_⟩
    exact mul_pos (by simp only [Pi.zero_apply] at hi; positivity) (h2 i)
  have h4 := h3.trans_le h1
  simp only [hN, mul_sub, sum_sub_distrib] at h4
  rw [fin2_self, fin2_sum, norm_sum_smul_sq, mul_sum]
  simp only [mul_sum]
  refine lt_of_sub_pos (h4.trans_le (le_of_eq ?_))
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The upper bound: the finite sum is at most `(mu/K) ‖u‖²` on the part of the span of the test
vectors that is orthogonal to `e_0, …, e_{n-1}`. -/
lemma upper_sound (hC : C.Good) (hF : ∀ l m, ⟪F l, F m⟫_ℝ = mo (l + m))
    (hm : IntL C.S C.R mo C.mids) (hl : C.mids.length = C.steps + 2)
    (hc : C.cs.length = C.M) (hc0 : ∀ x ∈ C.cs, 0 ≤ x) {n mu : ℕ} (h : C.checkUp n mu = true)
    (x : Fin C.m → ℝ) (hx : ∀ j : Fin C.m, j < n → ⟪C.ev F j, ∑ i, x i • C.ev F i⟫_ℝ = 0) :
    ∑ l ∈ range C.M, C.d l * ⟪F l, ∑ i, x i • C.ev F i⟫_ℝ ^ 2 ≤
      (mu / C.K : ℝ) * ‖∑ i, x i • C.ev F i‖ ^ 2 := by
  rw [checkUp, Bool.and_eq_true] at h
  have h := h.2
  have hK : (0 : ℝ) < C.K := by exact_mod_cast hC.K
  have hS : (0 : ℝ) < C.S := by exact_mod_cast hC.S
  have hSc : (0 : ℝ) < C.Sc := by exact_mod_cast hC.Sc
  set Z : ℝ := C.K * C.Sc * C.S * C.S with hZ
  have hZ0 : 0 < Z := by positivity
  set G : Fin C.m → Fin C.m → ℝ := fun i j => ⟪C.ev F i, C.ev F j⟫_ℝ with hG
  set A : Fin C.m → Fin C.m → ℝ := fun i j => fin2 C.M C.d F (C.ev F i) (C.ev F j) with hA
  set ρ : Fin C.m → ℝ := fun i => if (i : ℕ) < n then (C.r : ℝ) / C.K else 0 with hρ
  set N : Fin C.m → Fin C.m → ℝ := fun i j => (mu / C.K + ρ i + ρ j) * G i j - A i j with hN
  have hGs : ∀ i j, G i j = G j i := fun i j => real_inner_comm _ _
  have hpen : ∀ i j : Fin C.m, ((C.pen n mu i j : ℕ) : ℝ) / C.K = mu / C.K + ρ i + ρ j := by
    intro i j
    have h1 : ∀ i : Fin C.m, ((cond (Nat.blt i n) C.r 0 : ℕ) : ℝ) / C.K = ρ i := by
      intro i
      by_cases hi : (i : ℕ) < n
      · have : Nat.blt i n = true := by simpa using hi
        simp only [hρ, this, Bool.cond_true, ite_eq_left hi]
      · have : Nat.blt i n = false := Bool.eq_false_iff.2 (by simpa using hi)
        simp only [hρ, this, Bool.cond_false, ite_eq_right hi, Nat.cast_zero, zero_div]
    rw [pen, Nat.cast_add, Nat.cast_add, add_div, add_div, h1, h1]
  have h1 := form_ge_of_dominant (N := N) (fun i j => by
    simp only [hN]
    rw [hGs i j, show A i j = A j i from fin2_comm _ _ _ _ _]; ring) x
  have h2 : ∀ i, 0 ≤ ∑ j, (if i = j then N i j else -|N i j|) := by
    intro i
    have h3 := of_decide_eq_true (of_allB h i i.2)
    rw [sumZ_eq, sum_range] at h3
    have h4 : (0 : ℝ) ≤ ((∑ j : Fin C.m, cond (Nat.beq i j)
        (C.cell (C.pen n mu i j) i j - (C.errC (C.pen n mu i j) i j : ℤ))
        (-(((C.cell (C.pen n mu i j) i j).natAbs + C.errC (C.pen n mu i j) i j : ℕ) : ℤ)) : ℤ) :
          ℝ) := by exact_mod_cast h3
    refine (mul_nonneg_iff_of_pos_left hZ0).1 (h4.trans ?_)
    rw [Int.cast_sum, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have h5 := cell_sound hC hF hm hl hc hc0 (C.pen n mu i j) i.2 j.2
    rw [hpen] at h5
    change |Z * N i j - _| ≤ _ at h5
    by_cases hij : i = j
    · rw [ite_eq_left hij, (beq_fin i j).2 hij, Bool.cond_true]
      push_cast
      linarith [(abs_le.1 h5).1]
    · rw [ite_eq_right hij, Bool.eq_false_iff.2 (mt (beq_fin i j).1 hij), Bool.cond_false]
      push_cast [natAbs_real]
      have h6 : Z * |N i j| = |Z * N i j| := by rw [abs_mul, abs_of_pos hZ0]
      have h7 := abs_add_le ((C.cell (C.pen n mu i j) i j : ℤ) : ℝ)
        (Z * N i j - C.cell (C.pen n mu i j) i j)
      rw [add_sub_cancel, ← h6] at h7
      linarith
  have h3 := (sum_nonneg fun i (_ : i ∈ univ) => mul_nonneg (sq_nonneg (x i)) (h2 i)).trans h1
  -- the conditions remove the terms with `ρ`
  have h4 : ∀ j, ρ j * ∑ i, x i * G i j = 0 := by
    intro j
    by_cases hj : (j : ℕ) < n
    · have h5 := hx j hj
      rw [_root_.inner_sum] at h5
      simp only [real_inner_smul_right] at h5
      rw [show ∑ i, x i * G i j = 0 by
        rw [← h5]; exact sum_congr rfl fun i _ => by rw [hGs i j], mul_zero]
    · simp only [hρ, ite_eq_right hj, zero_mul]
  have h5 : ∑ i, ∑ j, x i * x j * (ρ j * G i j) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← mul_zero (x j), ← h4 j, mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have h6 : ∑ i, ∑ j, x i * x j * (ρ i * G i j) = 0 := by
    rw [sum_comm, ← h5]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hGs i j]; ring
  have h7 : ∑ i, ∑ j, x i * x j * N i j = mu / C.K * ∑ i, ∑ j, x i * x j * G i j +
      ∑ i, ∑ j, x i * x j * (ρ i * G i j) + ∑ i, ∑ j, x i * x j * (ρ j * G i j) -
        ∑ i, ∑ j, x i * x j * A i j := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [hN]; ring
  rw [h7, h5, h6] at h3
  rw [fin2_self, fin2_sum, norm_sum_smul_sq]
  linarith

end

/-! ### The result -/

/-- The conclusion for all pairs of the list. -/
lemma of_checkAll : ∀ (l : List (ℕ × ℕ)) (n : ℕ), C.checkAll n l = true → ∀ i < l.length,
    C.checkLo (n + i) (l.getD i (0, 0)).1 = true ∧ C.checkUp (n + i) (l.getD i (0, 0)).2 = true
  | [], _, _, i, hi => by simp at hi
  | b :: l, n, h, i, hi => by
    simp only [checkAll, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      have := of_checkAll l (n + 1) h.2 i (by simpa using hi)
      rw [show n + 1 + i = n + (i + 1) by ring] at this
      simpa using this

/-- **The bounds for the eigenvalues.** If the check of the certificate succeeds and its first
numbers are approximations of the numbers for the length `L`, then for the `n`-th pair `(lo, mu)`
`lo/K ≤ 2^k σ_n ≤ mu/K + ∫_{-L/2}^{L/2} e^{-αt} dt - tr/(Sc S g)`,
where `σ_n` is the `n`-th eigenvalue of `T_α` on `[-L/2, L/2]`. -/
theorem sound {L : ℝ} {l : List (ℕ × ℕ)} (h : C.check l = true) (hL : C.toParams.Fits L) {n : ℕ}
    (hn : n < l.length) :
    ((l.getD n (0, 0)).1 / C.K : ℝ) ≤ 2 ^ C.k * sigma C.k C.α (-L / 2) (L / 2) n ∧
      2 ^ C.k * sigma C.k C.α (-L / 2) (L / 2) n ≤ (l.getD n (0, 0)).2 / C.K +
        (∫ t in (-L / 2)..(L / 2), Real.exp (-C.α * t)) - C.tr / (C.Sc * C.S * C.g) := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, hG⟩, hT⟩, hA⟩ := h
  have hC := good_of_check0 h0
  obtain ⟨h1, h2⟩ := of_checkAll l 0 hA n hn
  rw [zero_add] at h1 h2
  have hK : (0 : ℝ) < C.K := by exact_mod_cast hC.K
  have hS : (0 : ℝ) < C.S := by exact_mod_cast hC.S
  have hSc : (0 : ℝ) < C.Sc := by exact_mod_cast hC.Sc
  have hg : (0 : ℝ) < C.g := by exact_mod_cast hC.g
  have hLr : -L / 2 < L / 2 := by linarith [hL.pos]
  have hk := hL.k_pos
  -- the moments
  obtain ⟨m1, m2⟩ := moms_sound hL C.steps 0 (pw := ⟨C.S, 0⟩) (by simp [Near]) hL.he
    (by simpa using hL.ho)
  simp only [zero_add] at m1
  have hm : IntL C.S C.R (mom C.k C.α L) C.mids := m1.toInt hC.R
  have hl : C.mids.length = C.steps + 2 := by rw [mids, List.length_map]; exact m2
  -- the coefficients
  obtain ⟨c1, c2, c3⟩ := coeffs_sound (P := C.toParams) hL.q C.M 0 C.Sc (by simp [cf])
  simp only [zero_add] at c3
  have hd : ∀ l < C.M, C.d l ≤ cf C.k l := fun l hl => by
    rw [d, div_le_iff₀ hSc, mul_comm]; exact c3 l hl
  have hd0 : ∀ l < C.M, 0 ≤ C.d l := fun l hl => by
    refine div_nonneg ?_ hSc.le
    have h3 : l < C.cs.length := by rw [cs, c1]; exact hl
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3, Option.getD_some]
    exact_mod_cast c2 _ (List.getElem_mem h3)
  -- the operator
  have hμ := intervalMeasure_volume hLr
  have hF : ∀ l m, ⟪featL hLr C.k C.α l, featL hLr C.k C.α m⟫_ℝ = mom C.k C.α L (l + m) :=
    inner_featL hLr C.k C.α
  have he := eigenSeq_sigma hk hLr C.α
  have hc : ∀ l, 0 ≤ cf C.k l := fun l => (cf_pos hk l).le
  have hform : ∀ u, HasSum (fun l => cf C.k l * ⟪featL hLr C.k C.α l, u⟫_ℝ ^ 2)
      (2 ^ C.k * ⟪EichlerKernel.Top C.k C.α (-L / 2) (L / 2) u, u⟫_ℝ) :=
    hasSum_form hμ (continuous_aKer C.k C.α) hc (continuous_feat C.k C.α) (hasSum_aKer C.k C.α)
  have htr : HasSum (fun l => cf C.k l * ‖featL hLr C.k C.α l‖ ^ 2)
      (∫ t, 2 ^ C.k * aKer C.k C.α t t ∂(lebI (-L / 2) (L / 2))) :=
    hasSum_trace hμ (continuous_aKer C.k C.α) hc (continuous_feat C.k C.α) (hasSum_aKer C.k C.α)
  have hκ : (0 : ℝ) < 2 ^ C.k := Real.rpow_pos_of_pos two_pos _
  constructor
  · exact le_sigma_of_separable he hκ hform hc hd
      (fun i : Fin (n + 1) => C.ev (featL hLr C.k C.α) i)
      (lower_sound hC hF hm hl c1 c2 h1)
  · have hnm : n ≤ C.m := by
      rw [checkUp, Bool.and_eq_true] at h2
      exact Nat.le_of_ble_eq_true h2.1
    refine (sigma_le_of_separable he hκ hform htr hc hd0 hd hnm
      (fun i : Fin C.m => C.ev (featL hLr C.k C.α) i) (div_pos hg hS) (gram_le hC hF hm hl hG)
      (by positivity) (upper_sound hC hF hm hl c1 c2 h2)).trans ?_
    have h3 := trace_ge hC hF hm hl c1 c2 hT
    have h4 : (∫ t, 2 ^ C.k * aKer C.k C.α t t ∂(lebI (-L / 2) (L / 2))) =
        ∫ t in (-L / 2)..(L / 2), Real.exp (-C.α * t) := by
      rw [intervalIntegral.integral_of_le hLr.le]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      have h6 : Real.exp (-C.α * t) = Real.exp (-C.α * t / 2) * Real.exp (-C.α * t / 2) := by
        rw [← Real.exp_add, add_halves]
      simp only [aKer, ptKer, sub_self, zero_div, Real.cosh_zero, mul_one]
      rw [Real.rpow_neg two_pos.le, h6]
      field_simp
    rw [h4]
    simp only [fin2_self]
    have h5 : C.tr / (C.Sc * C.S * C.g : ℝ) ≤ (∑ i : Fin C.m, fin2 C.M C.d
        (featL hLr C.k C.α) (C.ev (featL hLr C.k C.α) i) (C.ev (featL hLr C.k C.α) i)) /
          (C.g / C.S) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (C.tr : ℝ) * (C.g / C.S) ≤ (C.Sc * C.S * C.S * ∑ i : Fin C.m, fin2 C.M C.d
            (featL hLr C.k C.α) (C.ev (featL hLr C.k C.α) i) (C.ev (featL hLr C.k C.α) i)) *
              (C.g / C.S) := by gcongr
        _ = _ := by field_simp
    linarith

end Cert

end KernelCertificates
