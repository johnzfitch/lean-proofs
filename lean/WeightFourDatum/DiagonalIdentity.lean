/-
"The Weight-Four Datum", Section 3: a finite identity behind the cubic equation of the cross
operator (Lemma 3.2). For derivations `X`, `Y` of the Albert algebra and each place `i`, with `j`,
`k` the two others,

  `∑_l T(X uᵢₗ, Y uᵢₗ) + 2 (T(X Eⱼ, Y Eⱼ) + T(X E_k, Y E_k) - T(X Eᵢ, Y Eᵢ)) = 4 ⟨X, Y⟩_rt`,

where `E` are the diagonal idempotents and `uᵢₗ` has the `l`-th unit octonion in the place `i`
(`table_identity`). Both sides are bilinear in `X`, `Y`, so it is enough to have it on a basis of
`𝔣₄`. The basis consists of 24 derivations `D(E, uᵢₗ)` and 28 derivations `D(u₀ₖ, u₀ₗ)`; they are
orthogonal for the root form, and `dim 𝔣₄ = 52`. On the basis the identity is the computation with
integers of `Table.lean`.

`diag_identity` is the consequence that is used later: for a diagonal traceless `d`,
`2 tr(X Y (L_d² - L_{d²})) + T(Y d, X d) = 3 ⟨X, Y⟩_rt T(d, d)`.
-/
import WeightFourDatum.Derivations
import WeightFourDatum.UnitOctonions

namespace WeightFourDatum

noncomputable section

open Albert

namespace Table

open Sum

/-- The matrix unit with a given index. -/
def unit : Idx → Albert := Sum.elim E fun p => off p.1 (Oct.u p.2)

/-- The element described by a list. -/
def val (l : Sparse) : Albert := (l.map fun p => (p.2 : ℝ) • unit p.1).sum

lemma val_nil : val [] = 0 := rfl
lemma val_cons (p : Idx × ℤ) (l : Sparse) : val (p :: l) = (p.2 : ℝ) • unit p.1 + val l := by
  simp [val]
lemma val_append (l l' : Sparse) : val (l ++ l') = val l + val l' := by simp [val]
lemma val_scale (r : ℤ) (l : Sparse) : val (l.map fun q => (q.1, r * q.2)) = (r : ℝ) • val l := by
  induction l with
  | nil => simp [val_nil]
  | cons p l h => rw [List.map_cons, val_cons, val_cons, h, smul_add, smul_smul]; push_cast; rfl
lemma val_neg (l : Sparse) : val (l.map fun q => (q.1, -q.2)) = -val l := by
  have h := val_scale (-1) l
  simpa using h

lemma ne_succ {i j : Fin 3} (h : i ≠ j) (h' : j ≠ i + 1) : i = j + 1 := by
  revert i j; decide

lemma prod2_val (a b : Idx) : val (prod2 a b) = (2 : ℝ) • (unit a * unit b) := by
  rcases a with i | ⟨i, k⟩ <;> rcases b with j | ⟨j, l⟩
  · simp only [prod2, unit, Sum.elim_inl, E_mul_E]
    split_ifs <;> simp [val, unit]
  · simp only [prod2, unit, Sum.elim_inl, Sum.elim_inr, E_mul_off]
    split_ifs <;> simp [val, unit, smul_smul]
  · simp only [prod2, unit, Sum.elim_inl, Sum.elim_inr, mul_comm (off i _), E_mul_off]
    split_ifs <;> simp [val, unit, smul_smul]
  · by_cases hij : i = j
    · subst hij
      simp only [prod2, unit, Sum.elim_inr, off_mul_off_self, Oct.inner_u_u, ite_true]
      split_ifs <;> simp [val, unit, smul_add]
    · by_cases h1 : j = i + 1
      · subst h1
        simp only [prod2, ite_eq_right hij, ite_true, unit, Sum.elim_inr, off_mul_off_succ,
          Oct.u_mul_u, StarModule.star_smul, star_trivial, Oct.star_u, map_smul, smul_smul, val]
        simp
      · obtain rfl := ne_succ hij h1
        simp only [prod2, ite_eq_right hij, ite_eq_right h1, unit, Sum.elim_inr,
          mul_comm (off (j + 1) _), off_mul_off_succ, Oct.u_mul_u,
          StarModule.star_smul, star_trivial, Oct.star_u, map_smul, smul_smul, val]
        simp

lemma mulL_val (a : Idx) (l : Sparse) : val (mulL a l) = (2 : ℝ) • (unit a * val l) := by
  induction l with
  | nil => simp [mulL, val_nil]
  | cons p l h =>
    rw [mulL, List.flatMap_cons, val_append, val_scale, prod2_val, val_cons, mul_add, smul_add,
      ← h, mul_smul_comm, smul_comm (2 : ℝ)]
    rfl

lemma col_val (p : Idx × Idx) (c : Idx) :
    val (col p c) = (4 : ℝ) • ev (dd (unit p.1) (unit p.2)) (unit c) := by
  rw [col, val_append, val_neg, mulL_val, mulL_val, prod2_val, prod2_val, ev_dd_apply,
    mul_smul_comm, mul_smul_comm]
  module

lemma inner_unit (a b : Idx) :
    (inner ℝ (unit a) (unit b) : ℝ) = if a = b then (nrm a : ℝ) else 0 := by
  rcases a with i | ⟨i, k⟩ <;> rcases b with j | ⟨j, l⟩
  · simp [unit, inner_E_E, nrm]
  · simp [unit, inner_E_off]
  · rw [real_inner_comm]; simp [unit, inner_E_off]
  · simp only [unit, Sum.elim_inr, inner_off_off, Oct.inner_u_u, nrm, Sum.inr.injEq,
      Prod.mk.injEq]
    by_cases h1 : i = j <;> by_cases h2 : k = l <;> simp [h1, h2]

lemma dot_val (l l' : Sparse) : (dot l l' : ℝ) = inner ℝ (val l) (val l') := by
  have h : ∀ (p : Idx × ℤ) (l' : Sparse) (s : ℤ),
      ((l'.foldr (fun q s => if p.1 = q.1 then p.2 * q.2 * nrm p.1 + s else s) s : ℤ) : ℝ) =
        p.2 * inner ℝ (unit p.1) (val l') + s := fun p l' s => by
    induction l' with
    | nil => simp [val_nil]
    | cons q l' h =>
      rw [List.foldr_cons, val_cons, inner_add_right, inner_smul_right, inner_unit]
      split_ifs
      · push_cast; rw [h]; ring
      · rw [h]; ring
  induction l with
  | nil => simp [dot, val_nil]
  | cons p l h' =>
    rw [dot, List.foldr_cons, h, val_cons, inner_add_left, inner_smul_left, ← h']
    rfl

/-- The basis element with a given pair of indices. -/
def der (p : Idx × Idx) : f4 := dd (unit p.1) (unit p.2)

lemma gram_val (p q : Idx × Idx) (c : Idx) :
    (gram p q c : ℝ) = 16 * inner ℝ (ev (der p) (unit c)) (ev (der q) (unit c)) := by
  rw [gram, dot_val, col_val, col_val, inner_smul_left, inner_smul_right, der, der,
    RCLike.conj_to_real]
  ring

/-! ### The 52 derivations form a basis -/

lemma pairs_spec {l : List (Idx × Idx)} (h : pairs l = true) :
    ∀ p ∈ l, ∀ q ∈ l, ok p q = true ∨ ok q p = true := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [pairs, Bool.and_eq_true, List.all_eq_true] at h
    intro p hp q hq
    rcases List.mem_cons.1 hp with rfl | hp'
    · exact Or.inl (h.1 q hq)
    · rcases List.mem_cons.1 hq with rfl | hq'
      · exact Or.inr (h.1 p hp)
      · exact ih h.2 p hp' q hq'

lemma ok_spec {p q : Idx × Idx} (h : ok p q = true) (i : Fin 3) : lhs p q i = rhs p q := by
  rw [ok, List.all_eq_true] at h
  have hi : i ∈ fin3 := by revert i; decide
  simpa using h i hi

/-- The left side of `table_identity`, as a bilinear form. -/
def form (i : Fin 3) (X Y : f4) : ℝ :=
  ∑ k, inner ℝ (ev X (off i (Oct.u k))) (ev Y (off i (Oct.u k))) +
    2 * (inner ℝ (ev X (E (i + 1))) (ev Y (E (i + 1))) +
      inner ℝ (ev X (E (i + 2))) (ev Y (E (i + 2))) - inner ℝ (ev X (E i)) (ev Y (E i)))

lemma lhs_val (p q : Idx × Idx) (i : Fin 3) : (lhs p q i : ℝ) = 16 * form i (der p) (der q) := by
  have h : (lhs p q i : ℝ) = ∑ k, (gram p q (Sum.inr (i, k)) : ℝ) +
      2 * (gram p q (Sum.inl (i + 1)) + gram p q (Sum.inl (i + 2)) - gram p q (Sum.inl i)) := by
    simp only [lhs, fin8, List.foldr_cons, List.foldr_nil, Fin.sum_univ_eight]
    push_cast
    ring
  rw [h, form]
  simp only [gram_val, unit, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
  ring

lemma form_comm (i : Fin 3) (X Y : f4) : form i X Y = form i Y X := by
  simp only [form, real_inner_comm]

/-- `∑ᵢ form i X Y = 12 ⟨X, Y⟩`. -/
lemma sum_form (X Y : f4) : ∑ i, form i X Y = 12 * inner ℝ X Y := by
  rw [inner_f4_eq_sum (unitBasis Oct.uBasis)]
  have h := sum_unitBasis Oct.uBasis ((innerₗ Albert).compl₁₂ (ev X) (ev Y))
  simp only [LinearMap.compl₁₂_apply, innerₗ_apply_apply, Oct.uBasis_apply, smul_eq_mul] at h
  rw [h]
  simp only [form, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [Fin.sum_univ_three, Fin.isValue, zero_add, show (1 + 1 : Fin 3) = 2 from rfl,
    show (1 + 2 : Fin 3) = 0 from rfl, show (2 + 1 : Fin 3) = 0 from rfl,
    show (2 + 2 : Fin 3) = 1 from rfl]
  ring

lemma rhs_comm (p q : Idx × Idx) : rhs p q = rhs q p := by
  by_cases h : p = q
  · rw [h]
  · rw [rhs, rhs, ite_eq_right h, ite_eq_right (Ne.symm h)]

lemma form_der {p q : Idx × Idx} (hp : p ∈ pivots) (hq : q ∈ pivots) (i : Fin 3) :
    16 * form i (der p) (der q) = rhs p q := by
  rcases pairs_spec check_pairs p hp q hq with h | h
  · rw [← lhs_val, ok_spec h]
  · rw [form_comm, ← lhs_val, ok_spec h, rhs_comm]

lemma inner_der {p q : Idx × Idx} (hp : p ∈ pivots) (hq : q ∈ pivots) :
    64 * inner ℝ (der p) (der q) = (rhs p q : ℝ) := by
  have h := sum_form (der p) (der q)
  rw [Fin.sum_univ_three] at h
  linarith [form_der hp hq 0, form_der hp hq 1, form_der hp hq 2]

lemma rhs_self_pos (p : Idx × Idx) : 0 < rhs p p := by
  rw [rhs, ite_eq_left rfl]; split <;> norm_num

/-- The basis of `𝔣₄`. -/
def pivot (n : Fin 52) : Idx × Idx := pivots[n.1]'(by rw [pivots_length]; exact n.2)

lemma pivot_mem (n : Fin 52) : pivot n ∈ pivots := List.getElem_mem _

lemma pivot_injective : Function.Injective pivot := fun _ _ h =>
  Fin.ext ((List.Nodup.getElem_inj_iff pivots_nodup).1 h)

lemma span_der : Submodule.span ℝ (Set.range fun n => der (pivot n)) = ⊤ := by
  refine LinearIndependent.span_eq_top_of_card_eq_finrank ?_ (by rw [finrank_f4, Fintype.card_fin])
  refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) (fun n h => ?_) fun m n hmn => ?_
  · have h1 := inner_der (pivot_mem n) (pivot_mem n)
    rw [h, inner_zero_left, mul_zero] at h1
    exact (rhs_self_pos (pivot n)).ne (by exact_mod_cast h1)
  · have h1 := inner_der (pivot_mem m) (pivot_mem n)
    rw [rhs, ite_eq_right fun h => hmn (pivot_injective h)] at h1
    simpa using h1

/-- The finite identity: for all derivations `X`, `Y` and each place `i`,
`∑_l T(X uᵢₗ, Y uᵢₗ) + 2 (T(X Eⱼ, Y Eⱼ) + T(X E_k, Y E_k) - T(X Eᵢ, Y Eᵢ)) = 4 ⟨X, Y⟩_rt`. -/
theorem table_identity (i : Fin 3) (X Y : f4) : form i X Y = 4 * inner ℝ X Y := by
  let B : f4 →ₗ[ℝ] f4 →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (form i)
    (fun _ _ _ => by simp only [form, map_add, LinearMap.add_apply, inner_add_left,
      Finset.sum_add_distrib]; ring)
    (fun _ _ _ => by simp only [form, map_smul, LinearMap.smul_apply, real_inner_smul_left,
      ← Finset.mul_sum, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [form, map_add, LinearMap.add_apply, inner_add_right,
      Finset.sum_add_distrib]; ring)
    (fun _ _ _ => by simp only [form, map_smul, LinearMap.smul_apply, real_inner_smul_right,
      ← Finset.mul_sum, smul_eq_mul]; ring)
  have h : B = (4 : ℝ) • innerₗ f4 := by
    refine LinearMap.ext_on_range span_der fun m =>
      LinearMap.ext_on_range span_der fun n => ?_
    have h1 := form_der (pivot_mem m) (pivot_mem n) i
    have h2 := inner_der (pivot_mem m) (pivot_mem n)
    change form i (der (pivot m)) (der (pivot n)) =
      4 * inner ℝ (der (pivot m)) (der (pivot n))
    linarith
  exact LinearMap.congr_fun₂ h X Y

end Table

/-! ### The identity for diagonal elements -/

open Table
open LinearMap (trace)

/-- For a diagonal traceless `x` and all derivations `X`, `Y`,
`2 tr(X Y (L_x² - L_{x²})) + T(Y x, X x) = 3 ⟨X, Y⟩_rt T(x, x)`. -/
theorem diag_identity (X Y : f4) (d : Fin 3 → ℝ) (hd : tr (diag d) = 0) :
    2 * trace ℝ Albert (ev X * ev Y * (L (diag d) * L (diag d) - L (diag d * diag d))) +
      inner ℝ (ev Y (diag d)) (ev X (diag d)) =
        3 * inner ℝ X Y * inner ℝ (diag d) (diag d) := by
  have hE : ∀ i, (L (diag d) * L (diag d) - L (diag d * diag d)) (E i) = 0 := fun i => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, L_apply, E, diag_mul_diag, ← mul_assoc,
      sub_self]
  have hoff : ∀ i v, (L (diag d) * L (diag d) - L (diag d * diag d)) (off i v) =
      (-(4⁻¹ * (d (i + 1) - d (i + 2)) ^ 2)) • off i v := fun i v => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, L_apply, diag_mul_diag, diag_mul_off,
      mul_smul_comm, Pi.mul_apply]
    module
  have ht : trace ℝ Albert (ev X * ev Y * (L (diag d) * L (diag d) - L (diag d * diag d))) =
      2⁻¹ * ∑ i, 4⁻¹ * (d (i + 1) - d (i + 2)) ^ 2 *
        ∑ k, inner ℝ (ev X (off i (Oct.u k))) (ev Y (off i (Oct.u k))) := by
    rw [trace_eq Oct.uBasis]
    simp only [Module.End.mul_apply _ (_ - _), hE, hoff, map_zero, inner_zero_right,
      Finset.sum_const_zero, zero_add, map_smul, inner_smul_right, Oct.uBasis_apply,
      Finset.mul_sum, Module.End.mul_apply (ev X)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [ev_skew]
    ring
  have hT : ∀ i, ∑ k, (inner ℝ (ev X (off i (Oct.u k))) (ev Y (off i (Oct.u k))) : ℝ) =
      4 * inner ℝ X Y - 2 * (inner ℝ (ev X (E (i + 1))) (ev Y (E (i + 1))) +
      inner ℝ (ev X (E (i + 2))) (ev Y (E (i + 2))) - inner ℝ (ev X (E i)) (ev Y (E i))) :=
    fun i => by have h := table_identity i X Y; rw [form] at h; linarith
  have hs : ∀ Z : f4, ev Z (E 2) = -ev Z (E 0) - ev Z (E 1) := fun Z => by
    have h := congrArg (ev Z) sum_E
    rw [ev_one, map_sum, Fin.sum_univ_three] at h
    rw [← sub_eq_zero, ← h]; abel
  have hd2 : d 2 = -d 0 - d 1 := by
    rw [tr_apply, Fin.sum_univ_three] at hd
    simp only [diag_d] at hd
    linarith
  have hev : ∀ Z : f4, ev Z (diag d) = (2 * d 0 + d 1) • ev Z (E 0) +
      (d 0 + 2 * d 1) • ev Z (E 1) := fun Z => by
    rw [diag_eq, map_sum, Fin.sum_univ_three, map_smul, map_smul, map_smul, hs, hd2]
    module
  have hdd : (inner ℝ (diag d) (diag d) : ℝ) = d 0 ^ 2 + d 1 ^ 2 + (d 0 + d 1) ^ 2 := by
    rw [inner_def, Fin.sum_univ_three]
    simp only [diag_d, diag_o, inner_zero_left, hd2]
    ring
  rw [ht, hev, hev, hdd]
  simp only [hT, Fin.sum_univ_three, Fin.isValue, zero_add, show (1 + 1 : Fin 3) = 2 from rfl,
    show (1 + 2 : Fin 3) = 0 from rfl, show (2 + 1 : Fin 3) = 0 from rfl,
    show (2 + 2 : Fin 3) = 1 from rfl, hs, hd2, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (ev X _) (ev Y _)]
  ring

end

end WeightFourDatum
