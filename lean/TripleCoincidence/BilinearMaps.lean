/-
"The Triple Coincidence at c = 26", Theorem 8.2, second part: every equivariant bilinear map `b : f₄
× f₄ → J₀` is zero (`bilinear_eq_zero`).

It is enough to show that the values of `b` have the diagonal zero, since every element of `J₀` is
conjugate to a diagonal one. A derivation is the sum of a derivation that is zero on the diagonal
matrices and of three derivations `[L(E_{i+1} - E_{i+2}), L(X_i(u))]`, where `X_i(u)` is the matrix
with the entry `u` opposite to `i` (`exists_split`).

* For derivations of the first kind the values of `b` have equal diagonal entries: these
  derivations are sums of brackets `[L(X₁(u)), L(X₁(v))]`, two such brackets involve four
  octonions, and there is an automorphism that exchanges `E₂` and `E₃` and changes the sign of
  these four (`exists_reflection`).
* Hence `b(D, D)` is zero for `D` in the Lie algebra of the torus, where it is diagonal, and so for
  every `D`, and `b` is alternating.
* The other values have the diagonal zero by sign changes of the entries and by `exists_reflection`.
-/
import TripleCoincidence.OddMaps

namespace TripleCoincidence

open AlbertPairChannels AlbertPairChannels.J
open RotationSeparation (Oct inn cpt)
open Quaternion RotationSeparation.Oct
open Module (finrank)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Automorphisms -/

lemma fin3_cases : ∀ i k : Fin 3, k = i ∨ k = i + 1 ∨ k = i + 2 := by decide

lemma fin3_ne : ∀ i : Fin 3, i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 2 ≠ i + 1 := by decide

/-- For four octonions `u` there is a unit octonion orthogonal to them. -/
lemma exists_unit_orth (u : Fin 4 → Oct) :
    ∃ m : Oct, Oct.normSq m = 1 ∧ ∀ i, inn m (u i) = 0 := by
  let W : Submodule ℝ RotationSeparation.OE :=
    Submodule.span ℝ (Set.range fun i => RotationSeparation.oE (u i))
  have h1 : finrank ℝ W ≤ 4 := (finrank_range_le_card _).trans (by simp)
  have h2 := W.finrank_add_finrank_orthogonal
  rw [RotationSeparation.finrank_OE] at h2
  obtain ⟨w, hw, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := Wᗮ) fun h => by
    rw [h, finrank_bot] at h2; omega
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 h0
  refine ⟨RotationSeparation.oE.symm (‖w‖⁻¹ • w), ?_, fun i => ?_⟩
  · rw [← RotationSeparation.norm_sq_oE, LinearEquiv.apply_symm_apply, norm_smul, norm_inv,
      norm_norm, inv_mul_cancel₀ hn, one_pow]
  · rw [← RotationSeparation.inner_oE, LinearEquiv.apply_symm_apply, real_inner_smul_left,
      real_inner_comm, (Submodule.mem_orthogonal W w).1 hw _ (Submodule.subset_span ⟨i, rfl⟩),
      mul_zero]

/-- For a unit octonion `m` there is an automorphism that fixes `E₁`, exchanges `E₂` and `E₃` and
acts on the entry opposite to 1 by `c ↦ 2 ⟨m, c⟩ m - c`. -/
lemma exists_reflection {m : Oct} (hm : Oct.normSq m = 1) :
    ∃ g : F4, (∀ x k, (g x).dg k = x.dg (-k)) ∧ (∀ i, g (E i) = E (-i)) ∧
    ∀ c, g (cell 0 c) = cell 0 ((2 * inn m c) • m - c) := by
  have hs : Oct.normSq (star m) = 1 := by
    rw [← hm]; simp [Oct.normSq]
  obtain ⟨f, A, hf, h0, -, -⟩ := AlbertPairChannels.exists_mult (star m) hs 0
  refine ⟨f * swap, fun x k => by rw [F4.mul_apply, hf.diag, dg_swap], fun i => ?_, fun c => ?_⟩
  · refine J.ext (fun k => ?_) fun k => ?_
    · rw [F4.mul_apply, hf.diag, dg_swap, dg_E, dg_E]
      simp only [neg_eq_iff_eq_neg]
    · rw [F4.mul_apply, hf.entry, en_swap, en_E, en_E, star_zero, map_zero]
  refine J.ext (fun k => by rw [F4.mul_apply, hf.diag, dg_swap, dg_cell, dg_cell]) fun k => ?_
  rw [F4.mul_apply, hf.entry, en_swap, en_cell, en_cell]
  by_cases hk : k = 0
  · subst hk
    rw [ite_eq_left (neg_zero), ite_eq_left rfl, h0, star_star, RotationSeparation.sandwich, hm,
      one_smul]
  · rw [ite_eq_right (neg_ne_zero.2 hk), ite_eq_right hk, star_zero, map_zero]

/-- The sign changes: an automorphism that fixes the diagonal and the entry opposite to `j` and
changes the sign of the two other entries. -/
lemma exists_sign (j : Fin 3) : ∃ g : F4, (∀ x k, (g x).dg k = x.dg k) ∧ (∀ i, g (E i) = E i) ∧
    ∀ k c, g (cell k c) = if k = j then cell k c else -cell k c := by
  have h1 : Oct.normSq (-1) = 1 := by simp [Oct.normSq]
  have hs : star (-1 : Oct) = -1 := by ext1 <;> simp
  have hl : ∀ z : Oct, -1 * z = -z := fun z => by ext1 <;> simp
  have hr : ∀ z : Oct, z * -1 = -z := fun z => by ext1 <;> simp
  obtain ⟨f, A, hf, h0, h1, h2⟩ := AlbertPairChannels.exists_mult (-1) h1 j
  have hA : ∀ k z, A k z = if k = j then z else -z := fun k z => by
    rcases fin3_cases j k with rfl | rfl | rfl
    · rw [h0, hs, hl, hr, neg_neg, ite_eq_left rfl]
    · rw [h1, hl, ite_eq_right (fin3_ne j).1]
    · rw [h2, hr, ite_eq_right (fin3_ne j).2.1]
  refine ⟨f, hf.diag, fun i => J.ext (fun k => hf.diag _ k) fun k => by
    rw [hf.entry, en_E, map_zero], fun k c => J.ext (fun i => ?_) fun i => ?_⟩
  · rw [hf.diag]; split_ifs <;> simp
  · rw [hf.entry, hA, en_cell]
    by_cases h3 : i = k <;> by_cases h4 : k = j
    · subst h3 h4; simp
    · subst h3; simp [h4]
    · subst h4; rw [ite_eq_right h3, ite_eq_left rfl, en_cell, ite_eq_right h3]; simp
    · simp [en_cell, h3, h4]

/-! ### The brackets -/

lemma coe_sum_der {ι : Type*} (s : Finset ι) (f : ι → DerJ) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- The derivation `[L_x, L_y]`. -/
noncomputable def brD : J →ₗ[ℝ] J →ₗ[ℝ] DerJ :=
  LinearMap.mk₂ ℝ (fun x y => ⟨br x y, br_mem_DerJ x y⟩)
    (fun x y z => Subtype.ext (by simp)) (fun r x y => Subtype.ext (by simp))
    (fun x y z => Subtype.ext (by simp)) (fun r x y => Subtype.ext (by simp))

lemma brD_apply (x y z : J) : (brD x y).1 z = x * (y * z) - y * (x * z) := rfl

lemma rhoD_brD (g : F4) (x y : J) : rhoD g (brD x y) = brD (g x) (g y) :=
  Subtype.ext (LinearMap.ext fun z => by
    rw [rhoD_apply, brD_apply, brD_apply, F4.map_sub, F4.map_mul, F4.map_mul, F4.map_mul,
      F4.map_mul, F4.apply_inv])

/-- The derivation `[L(E_{i+1} - E_{i+2}), L(X_i(u))]`. -/
noncomputable def edgeD (i : Fin 3) (u : Oct) : DerJ := brD (E (i + 1) - E (i + 2)) (cell i u)

lemma E_mul_cell (i k : Fin 3) (c : Oct) :
    E i * cell k c = if i = k then 0 else (1 / 2 : ℝ) • cell k c := by
  refine J.ext (fun j => ?_) fun j => ?_
  · rw [dg_E_mul, dg_cell]; split_ifs <;> simp
  · rw [en_E_mul, en_cell]
    by_cases h1 : j = i <;> by_cases h2 : i = k
    · simp [h1, h2]
    · have h3 : j ≠ k := h1 ▸ h2
      simp [h1, h2, en_cell]
    · have h3 : j ≠ k := h2 ▸ h1
      simp [h2, h3]
    · by_cases h3 : j = k
      · subst h3; simp [h1, h2]
      · simp [h1, h2, h3, en_cell]

lemma edgeD_E (i : Fin 3) (u : Oct) (k : Fin 3) : (edgeD i u).1 (E k) =
    if k = i + 1 then -((1 / 2 : ℝ) • cell i u) else if k = i + 2 then (1 / 2 : ℝ) • cell i u
      else 0 := by
  obtain ⟨n1, n2, n3⟩ := fin3_ne i
  rw [edgeD, brD_apply, mul_comm (cell i u) (E k), E_mul_cell, sub_mul (E (i + 1)) _ (E k)]
  rcases fin3_cases i k with rfl | rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_right n1.symm, ite_eq_right n2.symm, E_mul_E n1, E_mul_E n2,
      sub_zero, mul_zero, mul_zero, sub_zero]
  · rw [ite_eq_right n1, ite_eq_left rfl, E_mul_self, E_mul_E n3, sub_zero, mul_smul_comm, sub_mul,
      E_mul_cell, E_mul_cell, ite_eq_right n1, ite_eq_right n2, sub_self, smul_zero, zero_sub,
      mul_comm, E_mul_cell, ite_eq_right n1]
  · rw [ite_eq_right n2, ite_eq_right n3, ite_eq_left rfl, E_mul_self, E_mul_E n3.symm, zero_sub,
      mul_smul_comm, sub_mul, E_mul_cell, E_mul_cell, ite_eq_right n1, ite_eq_right n2, sub_self,
      smul_zero, zero_sub, mul_neg, neg_neg, mul_comm, E_mul_cell, ite_eq_right n2]

lemma edgeD_eq (i : Fin 3) (u : Oct) : edgeD i u = brD (E (i + 1) - E (i + 2)) (cellL i u) := rfl

lemma edgeD_smul_add (i : Fin 3) (r : ℝ) (u v : Oct) :
    edgeD i (r • u + v) = r • edgeD i u + edgeD i v := by
  simp only [edgeD_eq, _root_.map_add, _root_.map_smul]

lemma edgeD_neg (i : Fin 3) (u : Oct) : edgeD i (-u) = -edgeD i u := by
  simp only [edgeD_eq, _root_.map_neg]

lemma edgeD_zero (i : Fin 3) : edgeD i 0 = 0 := by simp only [edgeD_eq, _root_.map_zero]

/-- The derivations that are zero on the diagonal matrices. -/
noncomputable def diagKer : Submodule ℝ DerJ where
  carrier := {D | ∀ i, D.1 (E i) = 0}
  add_mem' {D F} hD hF i := by
    change D.1 (E i) + F.1 (E i) = 0
    rw [hD i, hF i, add_zero]
  zero_mem' _ := rfl
  smul_mem' r D hD i := by
    change r • D.1 (E i) = 0
    rw [hD i, smul_zero]

lemma mem_diagKer {D : DerJ} : D ∈ diagKer ↔ ∀ i, D.1 (E i) = 0 := Iff.rfl

/-- The values of a derivation on the diagonal idempotents. -/
lemma der_E (D : DerJ) (i : Fin 3) : (∀ k, (D.1 (E i)).dg k = 0) ∧ (D.1 (E i)).en i = 0 := by
  have h := D.2 (E i) (E i)
  rw [E_mul_self] at h
  constructor
  · intro k
    have h1 := congrArg (fun x : J => x.dg k) h
    simp only [J.dg_add] at h1
    rw [mul_comm (D.1 (E i)) (E i), dg_E_mul] at h1
    split_ifs at h1 <;> linarith
  · have h1 := congrArg (fun x : J => x.en i) h
    simp only [J.en_add] at h1
    rw [mul_comm (D.1 (E i)) (E i), en_E_mul, ite_eq_left rfl, add_zero] at h1
    exact h1

/-- Every derivation is the sum of a derivation that is zero on the diagonal matrices and of three
derivations `edgeD i u`. -/
lemma exists_split (D : DerJ) :
    ∃ D₀ ∈ diagKer, ∃ u : Fin 3 → Oct, D = D₀ + ∑ i, edgeD i (u i) := by
  let u : Fin 3 → Oct := fun i => (2 : ℝ) • (D.1 (E (i + 2))).en i
  refine ⟨D - ∑ i, edgeD i (u i), fun k => ?_, u, (sub_add_cancel _ _).symm⟩
  have h1 : ∀ i, (D.1 (E (i + 1))).en i + (D.1 (E (i + 2))).en i = 0 := fun i => by
    have h := congrArg (fun x : J => (D.1 x).en i) sum_E
    simp only [DerJ.map_one D.2, _root_.map_sum, J.en_zero] at h
    rw [en_sum, ← Equiv.sum_comp (Equiv.addLeft i), Fin.sum_univ_three] at h
    simpa [(der_E D i).2] using h
  have h2 : (D - ∑ i, edgeD i (u i)).1 (E k) = D.1 (E k) - ∑ i, (edgeD i (u i)).1 (E k) := by
    change (D.1 - (∑ i, edgeD i (u i)).1) (E k) = _
    rw [LinearMap.sub_apply, coe_sum_der, LinearMap.sum_apply]
  rw [h2, sub_eq_zero]
  refine J.ext (fun j => ?_) fun j => ?_
  · rw [(der_E D k).1, dg_sum]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [edgeD_E]; split_ifs <;> simp
  · rw [en_sum]
    have h3 : ∀ i, i ≠ j → ((edgeD i (u i)).1 (E k)).en j = 0 := fun i hi => by
      rw [edgeD_E]; split_ifs <;> simp [en_cell, hi.symm]
    rw [Finset.sum_eq_single j (fun i _ hi => h3 i hi) (by simp), edgeD_E]
    obtain ⟨n1, n2, n3⟩ := fin3_ne j
    rcases fin3_cases j k with rfl | rfl | rfl
    · rw [ite_eq_right n1.symm, ite_eq_right n2.symm, (der_E D _).2, J.en_zero]
    · rw [ite_eq_left rfl, J.en_neg, J.en_smul, en_cell_self, smul_smul,
        eq_neg_of_add_eq_zero_left (h1 j)]
      norm_num
    · rw [ite_eq_right n3, ite_eq_left rfl, J.en_smul, en_cell_self, smul_smul]
      norm_num

/-- A derivation that is zero on the diagonal matrices maps each entry to itself. -/
lemma diagKer_cell {D : DerJ} (hD : D ∈ diagKer) (k : Fin 3) (c : Oct) :
    D.1 (cell k c) = cell k ((D.1 (cell k c)).en k) := by
  set y := D.1 (cell k c) with hy
  have h : ∀ i, E i * y = if i = k then 0 else (1 / 2 : ℝ) • y := fun i => by
    have h1 := D.2 (E i) (cell k c)
    rw [E_mul_cell, hD i, zero_mul, zero_add, ← hy] at h1
    rw [← h1]; split_ifs
    · exact _root_.map_zero D.1
    · exact _root_.map_smul D.1 _ _
  refine J.ext (fun j => ?_) fun j => ?_
  · have h1 := congrArg (fun x : J => x.dg j) (h j)
    simp only [dg_E_mul, ite_true] at h1
    rw [dg_cell]
    split_ifs at h1
    · rw [h1, J.dg_zero]
    · rw [J.dg_smul] at h1; linarith
  · rw [en_cell]
    split_ifs with hj
    · rw [hj]
    · have h1 := congrArg (fun x : J => x.en j) (h k)
      simp only [en_E_mul, ite_eq_right hj, ite_true, J.en_zero] at h1
      exact (smul_eq_zero.1 h1).resolve_left (by norm_num)

/-- A derivation that is zero on the diagonal matrices and on the entry opposite to 3 is zero. -/
lemma eq_zero_of_cell {D : DerJ} (hD : D ∈ diagKer) (h2 : ∀ c, D.1 (cell 2 c) = 0) : D = 0 := by
  obtain ⟨s, hs, B, hB, h3, h4⟩ := exists_small D
  set Z := toC (s • D).1 with hZ
  obtain ⟨f, hf⟩ := exp_mem_F4 (toC_mem_derC.2 (s • D).2)
  have hfix : ∀ x, D.1 x = 0 → f x = x := fun x hx => by
    have h5 : Z x = (0 : ℝ) • x := by
      rw [zero_smul]; change s • D.1 x = 0; rw [hx, smul_zero]
    have h6 := exp_eigen h5
    rw [Real.exp_zero, one_smul] at h6
    exact (congrArg (fun F : J →L[ℝ] J => F x) hf).trans h6
  have hE : ∀ i, F4.toAut f (RotationSeparation.unitD .O i) = RotationSeparation.unitD .O i :=
    fun i => by rw [RotationSeparation.unitD_lO]; exact hfix (E i) (hD i)
  obtain ⟨A, hA⟩ := RotationSeparation.exists_IsDg hE
  have hA2 : ∀ a, A 2 a = a := fun a => by
    have h5 : (f (cell 2 a)).en 2 = A 2 ((cell 2 a).en 2) := hA.entry (cell 2 a) 2
    rw [hfix _ (h2 a), en_cell_self] at h5
    exact h5.symm
  have hff : f * f = 1 := by
    rcases RotationSeparation.eq_one_or_sign hA hA2 with h | h
    · have h5 : f = 1 := F4.ext fun x => LinearEquiv.congr_fun (congrArg Subtype.val h) x
      rw [h5, one_mul]
    · have h5 : f = tor RotationSeparation.tSign :=
        F4.ext fun x => LinearEquiv.congr_fun (congrArg Subtype.val h) x
      have h6 : ∀ x : J, (f x).en 0 = -x.en 0 ∧ (f x).en 1 = -x.en 1 ∧ (f x).en 2 = x.en 2 :=
        fun x => by rw [h5]; exact RotationSeparation.en_tSign x
      refine F4.ext fun x => J.ext (fun k => ?_) fun k => ?_
      · rw [F4.mul_apply, h5, dg_tor, dg_tor, F4.one_apply]
      · rw [F4.mul_apply, F4.one_apply]
        fin_cases k
        · exact (h6 _).1.trans (by rw [(h6 x).1, neg_neg]; rfl)
        · exact (h6 _).2.1.trans (by rw [(h6 x).2.1, neg_neg]; rfl)
        · exact (h6 _).2.2.trans (h6 x).2.2
  have h5 : NormedSpace.exp (-Z) = NormedSpace.exp Z := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h6 := exp_neg_apply Z (f x)
    have h7 : ∀ y, NormedSpace.exp Z y = f y := fun y =>
      congrArg (fun F : J →L[ℝ] J => F y) hf.symm
    rw [h7, ← F4.mul_apply, hff, F4.one_apply] at h6
    rw [h7]; exact h6
  have h6 : toC (-(s • D)).1 = -Z := map_neg toC _
  have h7 := hB.injOn (h6 ▸ h4) h3 h5
  have h8 : Z = 0 := by
    have h9 : (2 : ℝ) • Z = 0 := by rw [two_smul]; nth_rw 1 [← h7]; exact neg_add_cancel Z
    exact (smul_eq_zero.1 h9).resolve_left two_ne_zero
  have h9 : (s • D).1 = 0 := toC_injective (h8.trans (_root_.map_zero toC).symm)
  exact (smul_eq_zero.1 (Subtype.ext h9 : s • D = 0)).resolve_left hs

lemma inner_cell (k : Fin 3) (a c : Oct) : inner ℝ (cell k a) (cell k c) = 2 * inn a c := by
  rw [inner_coord]
  simp only [dg_cell, mul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single k (fun i _ hi => by rw [en_cell, ite_eq_right hi, inn_zero_left])
    (by simp), en_cell_self, en_cell_self]

lemma cell_mul_cell (k : Fin 3) (a c : Oct) :
    cell k a * cell k c = inn a c • (E (k + 1) + E (k + 2)) := by
  refine J.ext (fun j => ?_) fun j => ?_
  · rw [J.dg_mul, J.dg_smul, J.dg_add]
    fin_cases k <;> fin_cases j <;> simp [en_cell, inn_zero_left, dg_E]
  · rw [J.en_mul, J.en_smul, J.en_add]
    fin_cases k <;> fin_cases j <;> simp [en_cell]

lemma brD_cell (k : Fin 3) (a b c : Oct) : (brD (cell k a) (cell k b)).1 (cell k c) =
    cell k (inn b c • a - inn a c • b) := by
  obtain ⟨n1, n2, n3⟩ := fin3_ne k
  have h : ∀ x, cell k x * (E (k + 1) + E (k + 2)) = cell k x := fun x => by
    rw [mul_add, mul_comm, E_mul_cell, mul_comm _ (E (k + 2)), E_mul_cell, ite_eq_right n1,
      ite_eq_right n2]
    module
  rw [brD_apply, cell_mul_cell, cell_mul_cell, mul_smul_comm, mul_smul_comm, h, h, ← cellL_apply,
    ← cellL_apply, ← cellL_apply, _root_.map_sub, _root_.map_smul, _root_.map_smul]

lemma brD_cell_mem (k : Fin 3) (a b : Oct) : brD (cell k a) (cell k b) ∈ diagKer := fun i => by
  rw [brD_apply, mul_comm (cell k b) (E i), mul_comm (cell k a) (E i), E_mul_cell, E_mul_cell]
  split_ifs
  · rw [mul_zero, mul_zero, sub_zero]
  · rw [mul_smul_comm, mul_smul_comm, mul_comm (cell k b), sub_self]

/-- The derivations that are zero on the diagonal matrices are sums of brackets of two matrices
whose only entries are opposite to 3. -/
lemma diagKer_le_two : diagKer ≤
    Submodule.span ℝ (Set.range fun p : Oct × Oct => brD (cell 2 p.1) (cell 2 p.2)) := by
  intro D hD
  let M : Oct →ₗ[ℝ] Oct := enL 2 ∘ₗ D.1 ∘ₗ cellL 2
  have hM : ∀ c, D.1 (cell 2 c) = cell 2 (M c) := diagKer_cell hD 2
  let b := stdOrthonormalBasis ℝ RotationSeparation.OE
  let ε := fun j => RotationSeparation.oE.symm (b j)
  have hε : ∀ c, ∑ j, inn (ε j) c • ε j = c := fun c => by
    have h := congrArg RotationSeparation.oE.symm (b.sum_repr (RotationSeparation.oE c))
    rw [_root_.map_sum, LinearEquiv.symm_apply_apply] at h
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    rw [_root_.map_smul, b.repr_apply_apply, ← RotationSeparation.inner_oE,
      LinearEquiv.apply_symm_apply]
  have hskew : ∀ a c, inn (M a) c = -inn a (M c) := fun a c => by
    have h := DerJ.inner_left D.2 (cell 2 a) (cell 2 c)
    rw [hM, hM, inner_cell, inner_cell] at h
    linarith
  have h1 : D = (1 / 2 : ℝ) • ∑ j, brD (cell 2 (M (ε j))) (cell 2 (ε j)) := by
    refine sub_eq_zero.1 (eq_zero_of_cell (Submodule.sub_mem _ hD (Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun j _ => brD_cell_mem _ _ _))) fun c => ?_)
    change (D.1 - (1 / 2 : ℝ) • (∑ j, brD (cell 2 (M (ε j))) (cell 2 (ε j))).1) (cell 2 c) = 0
    rw [LinearMap.sub_apply, LinearMap.smul_apply, coe_sum_der, LinearMap.sum_apply, hM]
    simp only [brD_cell]
    simp only [← cellL_apply]
    rw [← _root_.map_sum, ← _root_.map_smul, ← _root_.map_sub,
      Finset.sum_sub_distrib]
    have h3 : ∑ j, inn (ε j) c • M (ε j) = M c := by
      conv_rhs => rw [← hε c, _root_.map_sum]
      exact Finset.sum_congr rfl fun j _ => (_root_.map_smul M _ _).symm
    have h4 : ∑ j, inn (M (ε j)) c • ε j = -M c := by
      conv_rhs => rw [← hε (M c), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hskew, neg_smul]
    rw [h3, h4, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
    exact _root_.map_zero (cellL 2)
  rw [h1]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨(_, _), rfl⟩)

lemma rhoD_diagKer (j : Fin 3) {D : DerJ} (hD : D ∈ diagKer) :
    rhoD (cyc j) D ∈ diagKer := fun i => by
  have h : (cyc j)⁻¹ (E i) = E (i + j) := by
    refine F4.injective (cyc j) ?_
    rw [F4.apply_inv]
    refine J.ext (fun k => ?_) fun k => by rw [en_cyc, en_E, en_E]
    rw [dg_cyc, dg_E, dg_E]
    simp only [add_left_inj]
  rw [rhoD_apply, h, hD, F4.map_zero]

lemma cyc_cell (j k : Fin 3) (c : Oct) : cyc j (cell k c) = cell (k - j) c :=
  J.ext (fun i => by rw [dg_cyc, dg_cell, dg_cell]) fun i => by
    rw [en_cyc, en_cell, en_cell]
    simp only [eq_sub_iff_add_eq]

lemma cyc_E (j k : Fin 3) : cyc j (E k) = E (k - j) :=
  J.ext (fun i => by rw [dg_cyc, dg_E, dg_E]; simp only [eq_sub_iff_add_eq]) fun i => by
    rw [en_cyc, en_E, en_E]

lemma diagKer_le : diagKer ≤
    Submodule.span ℝ (Set.range fun p : Oct × Oct => brD (cell 0 p.1) (cell 0 p.2)) := by
  intro D hD
  have h1 := diagKer_le_two (rhoD_diagKer 1 hD)
  have h2 : rhoD (cyc 2) (rhoD (cyc 1) D) = D := by
    rw [← Module.End.mul_apply, ← _root_.map_mul, show cyc 2 * cyc 1 = 1 from F4.ext fun x =>
      J.ext (fun k => by simp [add_assoc]) fun k => by simp [add_assoc], _root_.map_one,
      Module.End.one_apply]
  have h3 := Submodule.mem_map_of_mem (f := rhoD (cyc 2)) h1
  rw [h2, Submodule.map_span, ← Set.range_comp] at h3
  refine Submodule.span_mono ?_ h3
  rintro _ ⟨p, rfl⟩
  exact ⟨p, by
    rw [Function.comp_apply, rhoD_brD, cyc_cell, cyc_cell]; rfl⟩

/-! ### Equivariant bilinear maps -/

lemma eq_zero_of_dg {x : V} (h1 : (x : J).dg 1 = (x : J).dg 2) (h0 : (x : J).dg 0 = 0) :
    ∀ k, (x : J).dg k = 0 := by
  have h : (x : J).dg 0 + (x : J).dg 1 + (x : J).dg 2 = 0 := by
    have := tr_coe x
    rwa [tr_eq] at this
  intro k
  fin_cases k
  · exact h0
  · change (x : J).dg 1 = 0; linarith
  · change (x : J).dg 2 = 0; linarith

section bilinear

variable {b : DerJ →ₗ[ℝ] DerJ →ₗ[ℝ] V}

/-- The values of an equivariant bilinear map at derivations that are zero on the diagonal matrices
have the diagonal zero. -/
lemma dg_diagKer (hb : ∀ g D F, b (rhoD g D) (rhoD g F) = F4.onV g (b D F)) {D F : DerJ}
    (hD : D ∈ diagKer) (hF : F ∈ diagKer) (k : Fin 3) : (b D F : J).dg k = 0 := by
  have h1 : ∀ D ∈ diagKer, ∀ F ∈ diagKer, (b D F : J).dg 1 = (b D F : J).dg 2 := by
    intro D hD F hF
    refine Submodule.span_induction₂ (p := fun D F _ _ => (b D F : J).dg 1 = (b D F : J).dg 2)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (diagKer_le hD) (diagKer_le hF)
    · rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
      obtain ⟨m, hm, ho⟩ := exists_unit_orth ![p.1, p.2, q.1, q.2]
      obtain ⟨g, hg, -, hc⟩ := exists_reflection hm
      have h2 : ∀ c, inn m c = 0 → g (cell 0 c) = -cell 0 c := fun c h => by
        rw [hc, h, mul_zero, zero_smul, zero_sub, ← cellL_apply, _root_.map_neg]; rfl
      have h3 := hb g (brD (cell 0 p.1) (cell 0 p.2)) (brD (cell 0 q.1) (cell 0 q.2))
      rw [rhoD_brD, rhoD_brD, h2 p.1 (ho 0), h2 p.2 (ho 1), h2 q.1 (ho 2), h2 q.2 (ho 3)] at h3
      simp only [_root_.map_neg, LinearMap.neg_apply, neg_neg] at h3
      have h4 := congrArg (fun x : V => (x : J).dg 1) h3
      rw [h4]; exact hg _ 1
    · intro y _; simp
    · intro x _; simp
    · intro x y z _ _ _ hx hy
      simp only [_root_.map_add, LinearMap.add_apply, Submodule.coe_add, J.dg_add, hx, hy]
    · intro x y z _ _ _ hx hy
      simp only [_root_.map_add, Submodule.coe_add, J.dg_add, hx, hy]
    · intro r x y _ _ hx
      simp only [_root_.map_smul, LinearMap.smul_apply, Submodule.coe_smul, J.dg_smul, hx]
    · intro r x y _ _ hx
      simp only [_root_.map_smul, Submodule.coe_smul, J.dg_smul, hx]
  have h2 := h1 _ (rhoD_diagKer 1 hD) _ (rhoD_diagKer 1 hF)
  rw [hb] at h2
  have h3 : (b D F : J).dg 2 = (b D F : J).dg 0 := by
    have h4 : ∀ i, (cyc 1 (b D F : J)).dg i = (b D F : J).dg (i + 1) := fun i => dg_cyc 1 _ i
    exact (h4 1).symm.trans (h2.trans (h4 2))
  have h5 : (b D F : J).dg 0 + (b D F : J).dg 1 + (b D F : J).dg 2 = 0 := by
    have := tr_coe (b D F)
    rwa [tr_eq] at this
  have h6 := h1 D hD F hF
  exact eq_zero_of_dg h6 (by linarith) k

/-- An equivariant bilinear map is alternating. -/
lemma alternating (hb : ∀ g D F, b (rhoD g D) (rhoD g F) = F4.onV g (b D F)) (D : DerJ) :
    b D D = 0 := by
  obtain ⟨g, hT, -⟩ := exists_torus D
  set D' := rhoD g D with hD'
  have h1 : ∀ x : J, (∀ t, tor t x = x) → ∀ t, tor t (D'.1 x) = D'.1 x := fun x hx t => by
    have h := rhoD_apply (tor t) D' x
    have h2 : (tor t)⁻¹ x = x := by nth_rw 1 [← hx t]; exact F4.inv_apply _ _
    rw [hT, h2] at h
    exact h.symm
  have hE : ∀ i t, tor t (E i) = E i := fun i t => by
    refine J.ext (fun k => dg_tor _ _ _) fun k => cpt_ext fun s => ?_
    rw [cpt_tor, en_E]
    have : cpt s (0 : Oct) = 0 := RotationSeparation.cpt_zero s
    rw [this, mul_zero]
  have h2 : D' ∈ diagKer := fun i => by
    have h := eq_diag_of_tor (h1 (E i) (hE i))
    rw [h]
    refine J.ext (fun k => ?_) fun k => by simp [diag]
    rw [J.dg_zero, ← (der_E D' i).1 k]; simp [diag]
  have h3 : (b D' D' : J) = 0 := by
    have h4 : (b D' D' : J) = diag (b D' D' : J).dg := eq_diag_of_tor fun t => by
      have h := hb (tor t) D' D'
      rw [hT] at h
      exact congrArg Subtype.val h.symm
    rw [h4, show (b D' D' : J).dg = 0 from funext (dg_diagKer hb h2 h2)]
    exact J.ext (fun k => by simp [diag]) fun k => by simp [diag]
  have h5 : F4.onV g (b D D) = 0 := by rw [← hb]; exact Subtype.ext h3
  exact (F4.onV g).map_eq_zero_iff.1 h5

/-- The values at two derivations that belong to the first entry. -/
lemma dg_edge_zero (hb : ∀ g D F, b (rhoD g D) (rhoD g F) = F4.onV g (b D F)) (u v : Oct)
    (k : Fin 3) : (b (edgeD 0 u) (edgeD 0 v) : J).dg k = 0 := by
  -- the reflections act on these derivations
  have hr : ∀ {m : Oct} (g : F4), (∀ i, g (E i) = E (-i)) →
      (∀ c, g (cell 0 c) = cell 0 ((2 * inn m c) • m - c)) → ∀ c,
      rhoD g (edgeD 0 c) = -edgeD 0 ((2 * inn m c) • m - c) := fun {m} g hg hc c => by
    rw [edgeD, rhoD_brD, hc, F4.map_sub, hg, hg, edgeD, show -((0 : Fin 3) + 1) = 0 + 2 by decide,
      show -((0 : Fin 3) + 2) = 0 + 1 by decide, ← neg_sub (E (0 + 1)), _root_.map_neg,
      LinearMap.neg_apply]
  have h12 : (b (edgeD 0 u) (edgeD 0 v) : J).dg 1 = (b (edgeD 0 u) (edgeD 0 v) : J).dg 2 := by
    obtain ⟨m, hm, ho⟩ := exists_unit_orth ![u, v, 0, 0]
    obtain ⟨g, hg, hE, hc⟩ := exists_reflection hm
    have h3 := hb g (edgeD 0 u) (edgeD 0 v)
    rw [hr g hE hc, hr g hE hc, show inn m u = 0 from ho 0, show inn m v = 0 from ho 1] at h3
    simp only [mul_zero, zero_smul, zero_sub, edgeD_neg, neg_neg] at h3
    have h4 := congrArg (fun x : V => (x : J).dg 1) h3
    rw [h4]; exact hg _ 1
  have h0 : ∀ w, inn u w = 0 → (b (edgeD 0 u) (edgeD 0 w) : J).dg 0 = 0 := fun w hw => by
    by_cases hw0 : w = 0
    · rw [hw0, edgeD_zero, _root_.map_zero]; exact J.dg_zero 0
    · have hn : 0 < Oct.normSq w := by
        rw [← RotationSeparation.norm_sq_oE]
        exact pow_pos (norm_pos_iff.2 fun h => hw0
          ((LinearEquiv.map_eq_zero_iff RotationSeparation.oE).1 h)) 2
      have hs := Real.mul_self_sqrt hn.le
      have hs0 : √(Oct.normSq w) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
      have hm : Oct.normSq ((√(Oct.normSq w))⁻¹ • w) = 1 := by
        rw [← RotationSeparation.inn_self, RotationSeparation.inn_smul_left,
          RotationSeparation.inn_smul_right, RotationSeparation.inn_self]
        field_simp
        rw [sq, hs]
      obtain ⟨g, hg, hE, hc⟩ := exists_reflection hm
      have h3 := hb g (edgeD 0 u) (edgeD 0 w)
      have e1 : inn ((√(Oct.normSq w))⁻¹ • w) u = 0 := by
        rw [RotationSeparation.inn_smul_left, RotationSeparation.inn_comm, hw, mul_zero]
      have e2 : (2 * inn ((√(Oct.normSq w))⁻¹ • w) w) • ((√(Oct.normSq w))⁻¹ • w) - w = w := by
        rw [RotationSeparation.inn_smul_left, RotationSeparation.inn_self, smul_smul,
          show 2 * ((√(Oct.normSq w))⁻¹ * Oct.normSq w) * (√(Oct.normSq w))⁻¹ = 2 by
            field_simp; rw [sq, hs], two_smul, add_sub_cancel_right]
      rw [hr g hE hc, hr g hE hc, e1, e2] at h3
      simp only [mul_zero, zero_smul, zero_sub, edgeD_neg, neg_neg, _root_.map_neg] at h3
      have h4 := congrArg (fun x : V => (x : J).dg 0) h3
      have h5 : (F4.onV g (b (edgeD 0 u) (edgeD 0 w)) : J).dg 0 =
          (b (edgeD 0 u) (edgeD 0 w) : J).dg 0 := hg _ 0
      simp only [Submodule.coe_neg, J.dg_neg] at h4
      rw [h5] at h4
      linarith
  refine eq_zero_of_dg h12 ?_ k
  by_cases hu : Oct.normSq u = 0
  · have hu0 : u = 0 := by
      rw [← RotationSeparation.norm_sq_oE] at hu
      exact (LinearEquiv.map_eq_zero_iff RotationSeparation.oE).1
        (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hu))
    rw [hu0, edgeD_zero, _root_.map_zero]; exact J.dg_zero 0
  · have h1 : v = (inn u v / Oct.normSq u) • u + (v - (inn u v / Oct.normSq u) • u) := by abel
    have h2 : inn u (v - (inn u v / Oct.normSq u) • u) = 0 := by
      rw [RotationSeparation.inn_sub_right, RotationSeparation.inn_smul_right,
        RotationSeparation.inn_self, div_mul_cancel₀ _ hu, sub_self]
    rw [h1, edgeD_smul_add, _root_.map_add, _root_.map_smul, alternating hb, smul_zero, zero_add]
    exact h0 _ h2

/-- The sign changes of the entries commute with the derivations that are zero on the diagonal
matrices. -/
lemma rhoD_of_sign {j : Fin 3} {g : F4} (hE : ∀ i, g (E i) = E i)
    (hc : ∀ k c, g (cell k c) = if k = j then cell k c else -cell k c) {D : DerJ}
    (hD : D ∈ diagKer) : rhoD g D = D := by
  have h : ∀ y, g (D.1 y) = D.1 (g y) := fun y => by
    rw [eq_sum_cell y]
    simp only [_root_.map_add, _root_.map_sum, _root_.map_smul, hE, hD _, F4.map_zero]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [diagKer_cell hD, hc, hc]
    split_ifs
    · exact (diagKer_cell hD _ _).symm
    · rw [_root_.map_neg, ← diagKer_cell hD]
  refine Subtype.ext (LinearMap.ext fun x => ?_)
  rw [rhoD_apply, h, F4.apply_inv]

lemma edgeD_sign {j : Fin 3} {g : F4} (hE : ∀ i, g (E i) = E i)
    (hc : ∀ k c, g (cell k c) = if k = j then cell k c else -cell k c) (i : Fin 3) (u : Oct) :
    rhoD g (edgeD i u) = if i = j then edgeD i u else -edgeD i u := by
  rw [edgeD, rhoD_brD, F4.map_sub, hE, hE, hc]
  split_ifs
  · rfl
  · rw [_root_.map_neg]

/-- Every value has the diagonal zero. -/
lemma dg_bilinear (hb : ∀ g D F, b (rhoD g D) (rhoD g F) = F4.onV g (b D F)) (D F : DerJ)
    (k : Fin 3) : (b D F : J).dg k = 0 := by
  -- a value of which an automorphism changes the sign, but not the diagonal
  have key : ∀ {g : F4} {A B : DerJ}, (∀ x k, (g x).dg k = x.dg k) →
      b (rhoD g A) (rhoD g B) = -b A B → ∀ k, (b A B : J).dg k = 0 := fun {g A B} hg h k => by
    rw [hb] at h
    have h1 := congrArg (fun x : V => (x : J).dg k) h
    simp only [Submodule.coe_neg, J.dg_neg] at h1
    have h2 : (F4.onV g (b A B) : J).dg k = (b A B : J).dg k := hg _ k
    linarith
  have h01 : ∀ D ∈ diagKer, ∀ i u k, (b D (edgeD i u) : J).dg k = 0 := fun D hD i u => by
    obtain ⟨g, hg, hE, hc⟩ := exists_sign (i + 1)
    refine key hg ?_
    rw [rhoD_of_sign hE hc hD, edgeD_sign hE hc, ite_eq_right (fin3_ne i).1.symm, _root_.map_neg]
  have h10 : ∀ D ∈ diagKer, ∀ i u k, (b (edgeD i u) D : J).dg k = 0 := fun D hD i u => by
    obtain ⟨g, hg, hE, hc⟩ := exists_sign (i + 1)
    refine key hg ?_
    rw [rhoD_of_sign hE hc hD, edgeD_sign hE hc, ite_eq_right (fin3_ne i).1.symm, _root_.map_neg,
      LinearMap.neg_apply]
  have h11 : ∀ i j u v k, (b (edgeD i u) (edgeD j v) : J).dg k = 0 := fun i j u v k => by
    by_cases hij : i = j
    · subst hij
      have h1 : ∀ u, rhoD (cyc i) (edgeD i u) = edgeD 0 u := fun u => by
        rw [edgeD, rhoD_brD, F4.map_sub, cyc_E, cyc_E, cyc_cell, add_sub_cancel_left,
          add_sub_cancel_left, sub_self, edgeD, zero_add, zero_add]
      have h2 := dg_edge_zero hb u v (k - i)
      rw [← h1 u, ← h1 v, hb] at h2
      have h3 : (F4.onV (cyc i) (b (edgeD i u) (edgeD i v)) : J).dg (k - i) =
        (b (edgeD i u) (edgeD i v) : J).dg (k - i + i) := dg_cyc _ _ _
      rwa [h3, sub_add_cancel] at h2
    · obtain ⟨g, hg, hE, hc⟩ := exists_sign i
      refine key hg ?_ k
      rw [edgeD_sign hE hc, edgeD_sign hE hc, ite_eq_left rfl, ite_eq_right (Ne.symm hij),
        _root_.map_neg]
  obtain ⟨D₀, hD, u, rfl⟩ := exists_split D
  obtain ⟨F₀, hF, v, rfl⟩ := exists_split F
  have e : (b (D₀ + ∑ i, edgeD i (u i)) (F₀ + ∑ i, edgeD i (v i)) : J) = (b D₀ F₀ : J) +
      ∑ i, (b D₀ (edgeD i (v i)) : J) + (∑ i, (b (edgeD i (u i)) F₀ : J) +
        ∑ i, ∑ j, (b (edgeD i (u i)) (edgeD j (v j)) : J)) := by
    rw [_root_.map_add b, LinearMap.add_apply, _root_.map_add (b D₀),
      _root_.map_add (b (∑ i, edgeD i (u i))), _root_.map_sum b, LinearMap.sum_apply,
      _root_.map_sum (b D₀), LinearMap.sum_apply]
    simp only [_root_.map_sum, Submodule.coe_add, Submodule.coe_sum]
  rw [e]
  simp only [J.dg_add, dg_sum, dg_diagKer hb hD hF, h01 _ hD, h10 _ hF, h11,
    Finset.sum_const_zero, add_zero]

end bilinear

/-- **Theorem 8.2**, the tensor square: every equivariant bilinear map `f₄ × f₄ → J₀` is zero. So
the `26` does not occur in `f₄ ⊗ f₄`. -/
theorem bilinear_eq_zero {b : DerJ →ₗ[ℝ] DerJ →ₗ[ℝ] V}
    (hb : ∀ g D F, b (rhoD g D) (rhoD g F) = F4.onV g (b D F)) : b = 0 := by
  refine LinearMap.ext fun D => LinearMap.ext fun F => ?_
  obtain ⟨g, d, hd⟩ := exists_diag (b D F : J)
  have h1 : d = 0 := funext fun k => by
    have h := dg_bilinear hb (rhoD g D) (rhoD g F) k
    rw [hb] at h
    have h2 : (g (b D F : J)).dg k = d k := by rw [hd]; simp [diag]
    exact h2.symm.trans h
  have h2 : g (b D F : J) = 0 := by
    rw [hd, h1]; exact J.ext (fun k => by simp [diag]) fun k => by simp [diag]
  exact Subtype.ext (F4.injective g (h2.trans (F4.map_zero g).symm))

end TripleCoincidence
