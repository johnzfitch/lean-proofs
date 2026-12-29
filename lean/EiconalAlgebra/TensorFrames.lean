/-
"Eiconal Algebras in Dimension Twenty-Six", Section 9, equation (24): stable subspaces of `V ⊗ V`
under the operators `e_i ∧ e_j` for an orthogonal basis. `SpinModules.lean` uses this for (24).

Let `r` be a vector with `B(r, r) ≠ 0` and `e_i` an orthogonal basis of `r^⊥`. A polynomial in the
action of `Y_ij = e_i ∧ e_j` on `V ⊗ V` keeps the `e_p ⊗ e_q` for which exactly one of `p`, `q` lies
in `{i, j}`, and kills the others (`Frame.mask_apply`). If `dim r^⊥ ≥ 5`, a product of four of
these operators isolates one pair `{p, q}`. So a stable subspace contains with a tensor the part of
it that belongs to `e_p ⊗ e_q` and `e_q ⊗ e_p` (`Frame.Inv.pair_mem`). This holds over every field
of characteristic zero, for every nondegenerate `B`.
-/
import EiconalAlgebra.SecondTensors
import Mathlib.LinearAlgebra.QuadraticForm.Basic

namespace EiconalAlgebra.TwoTensor

open scoped TensorProduct
open TensorProduct (comm)
open Module (finrank Basis)
open MetricAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

/-! ### Orthogonal frames -/

/-- A basis of `V` made of a vector `r` and an orthogonal basis of `r^⊥`, all with
`B(x, x) ≠ 0`. -/
structure Frame (A : MetricAlgebra k V) (r : V) (ι : Type*) where
  /-- the basis -/
  b : Basis (Option ι) k V
  b_none : b none = r
  ortho : ∀ p q, p ≠ q → A.B (b p) (b q) = 0
  self_ne : ∀ p, A.B (b p) (b p) ≠ 0

namespace Frame

variable {A : MetricAlgebra k V} {r : V} {ι : Type*} (F : Frame A r ι)

/-- The operator `Y_ij = e_i ∧ e_j`. -/
noncomputable def Y (i j : ι) : Module.End k V := A.wedge (F.b (some i)) (F.b (some j))

omit [CharZero k] in
lemma Y_right {i j : ι} (h : i ≠ j) :
    F.Y i j (F.b (some j)) = A.B (F.b (some j)) (F.b (some j)) • F.b (some i) := by
  have h1 : A.B (F.b (some i)) (F.b (some j)) = 0 := F.ortho _ _ (by simpa using h)
  rw [Y, wedge_apply, h1, zero_smul, sub_zero]

omit [CharZero k] in
lemma Y_left {i j : ι} (h : i ≠ j) :
    F.Y i j (F.b (some i)) = (-A.B (F.b (some i)) (F.b (some i))) • F.b (some j) := by
  have h1 : A.B (F.b (some j)) (F.b (some i)) = 0 := F.ortho _ _ (by simpa using h.symm)
  rw [Y, wedge_apply, h1, zero_smul, zero_sub, neg_smul]

omit [CharZero k] in
lemma Y_other {i j : ι} {p : Option ι} (h1 : p ≠ some i) (h2 : p ≠ some j) :
    F.Y i j (F.b p) = 0 := by
  rw [Y, wedge_apply, F.ortho _ _ h1.symm, F.ortho _ _ h2.symm, zero_smul, zero_smul, sub_zero]

variable [DecidableEq ι]

/-- The polynomial `-(T⁴ + 4c T²)/(3c²)` in the action `T` of `Y_ij` on `V ⊗ V`, where
`c = B(e_i,e_i) B(e_j,e_j)`. -/
noncomputable def mask (i j : ι) : Module.End k (V ⊗[k] V) :=
  -(3 * (A.B (F.b (some i)) (F.b (some i)) * A.B (F.b (some j)) (F.b (some j))) ^ 2)⁻¹ •
    (act (F.Y i j) ^ 4 + (4 * (A.B (F.b (some i)) (F.b (some i)) *
      A.B (F.b (some j)) (F.b (some j)))) • act (F.Y i j) ^ 2)

omit [DecidableEq ι] in
/-- The polynomial of `mask` on tensors of two vectors, for an operator `Y` that maps `u` to `-α u'`
and `u'` to `β u`, and kills `v` and `w`. -/
private lemma mask_aux {Y : Module.End k V} {α β : k} (hα : α ≠ 0) (hβ : β ≠ 0) {u u' : V}
    (h1 : Y u = (-α) • u') (h2 : Y u' = β • u) {T : V ⊗[k] V → V ⊗[k] V}
    (hT : ∀ t, T t = -(3 * (α * β) ^ 2)⁻¹ • (act Y (act Y (act Y (act Y t))) +
      (4 * (α * β)) • act Y (act Y t))) :
    (T (u ⊗ₜ u) = 0 ∧ T (u ⊗ₜ u') = 0 ∧ T (u' ⊗ₜ u) = 0 ∧ T (u' ⊗ₜ u') = 0) ∧
    ∀ v, Y v = 0 → (T (u ⊗ₜ v) = u ⊗ₜ v ∧ T (u' ⊗ₜ v) = u' ⊗ₜ v ∧ T (v ⊗ₜ u) = v ⊗ₜ u ∧
      T (v ⊗ₜ u') = v ⊗ₜ u') ∧ ∀ w, Y w = 0 → T (v ⊗ₜ w) = 0 := by
  have h3 := three_ne (k := k)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun v hv => ⟨⟨?_, ?_, ?_, ?_⟩, fun w hw => ?_⟩⟩
  · rw [hT]
    simp only [act_tmul, map_add, map_smul, h1, h2, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul]
    match_scalars <;> ring
  · rw [hT]
    simp only [act_tmul, map_add, map_smul, h1, h2, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul]
    match_scalars <;> ring
  · rw [hT]
    simp only [act_tmul, map_add, map_smul, h1, h2, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul]
    match_scalars <;> ring
  · rw [hT]
    simp only [act_tmul, map_add, map_smul, h1, h2, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul]
    match_scalars <;> ring
  · rw [hT]
    simp only [act_tmul, map_smul, h1, h2, hv, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_zero, add_zero]
    match_scalars
    field_simp
    ring
  · rw [hT]
    simp only [act_tmul, map_smul, h1, h2, hv, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_zero, add_zero]
    match_scalars
    field_simp
    ring
  · rw [hT]
    simp only [act_tmul, map_smul, h1, h2, hv, TensorProduct.tmul_smul, TensorProduct.zero_tmul,
      zero_add]
    match_scalars
    field_simp
    ring
  · rw [hT]
    simp only [act_tmul, map_smul, h1, h2, hv, TensorProduct.tmul_smul, TensorProduct.zero_tmul,
      zero_add]
    match_scalars
    field_simp
    ring
  · rw [hT, act_tmul, hv, hw, TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]
    simp only [map_zero, smul_zero, add_zero]

private lemma cases_three {α : Type*} (a b p : α) : p = a ∨ p = b ∨ (p ≠ a ∧ p ≠ b) := by
  by_cases h1 : p = a
  · exact Or.inl h1
  · by_cases h2 : p = b
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- `mask i j` keeps `e_p ⊗ e_q` if exactly one of `p`, `q` lies in `{i, j}`, and kills it
otherwise. -/
lemma mask_apply {i j : ι} (h : i ≠ j) (p q : Option ι) : F.mask i j (F.b p ⊗ₜ F.b q) =
    if (p = some i ∨ p = some j) ↔ (q = some i ∨ q = some j) then 0 else F.b p ⊗ₜ F.b q := by
  obtain ⟨⟨m1, m2, m3, m4⟩, m5⟩ := mask_aux (F.self_ne (some i)) (F.self_ne (some j)) (F.Y_left h)
    (F.Y_right h) (T := F.mask i j) (fun t => rfl)
  rcases cases_three (some i) (some j) p with rfl | rfl | ⟨p1, p2⟩ <;>
    rcases cases_three (some i) (some j) q with rfl | rfl | ⟨q1, q2⟩
  · rw [m1, ite_eq_left (by simp)]
  · rw [m2, ite_eq_left (by simp)]
  · rw [((m5 _ (F.Y_other q1 q2)).1).1, ite_eq_right (by simp [q1, q2])]
  · rw [m3, ite_eq_left (by simp)]
  · rw [m4, ite_eq_left (by simp)]
  · rw [((m5 _ (F.Y_other q1 q2)).1).2.1, ite_eq_right (by simp [q1, q2])]
  · rw [((m5 _ (F.Y_other p1 p2)).1).2.2.1, ite_eq_right (by simp [p1, p2])]
  · rw [((m5 _ (F.Y_other p1 p2)).1).2.2.2, ite_eq_right (by simp [p1, p2])]
  · rw [(m5 _ (F.Y_other p1 p2)).2 _ (F.Y_other q1 q2), ite_eq_left (by simp [p1, p2, q1, q2])]

/-- A subspace of `V ⊗ V` that all `Y_ij` map into itself. -/
def Inv (U : Submodule k (V ⊗[k] V)) : Prop := ∀ i j, i ≠ j → ∀ t ∈ U, act (F.Y i j) t ∈ U

variable {F} in
omit [CharZero k] [DecidableEq ι] in
lemma Inv.mask_mem {U : Submodule k (V ⊗[k] V)} (hU : F.Inv U) {i j : ι} (h : i ≠ j)
    {t : V ⊗[k] V} (ht : t ∈ U) : F.mask i j t ∈ U := by
  have h1 := hU i j h
  exact U.smul_mem _ (U.add_mem (h1 _ (h1 _ (h1 _ (h1 _ ht)))) (U.smul_mem _ (h1 _ (h1 _ ht))))

/-- The coefficient of a tensor at `e_p ⊗ e_q`. -/
noncomputable def coef (p q : Option ι) : V ⊗[k] V →ₗ[k] k := (F.b.tensorProduct F.b).coord (p, q)

omit [CharZero k] in
lemma coef_tmul (p q p' q' : Option ι) : F.coef p q (F.b p' ⊗ₜ F.b q') =
    if p' = p ∧ q' = q then 1 else 0 := by
  rw [coef, Basis.coord_apply, Basis.tensorProduct_repr_tmul_apply, F.b.repr_self, F.b.repr_self,
    Finsupp.single_apply, Finsupp.single_apply]
  by_cases h1 : p' = p <;> by_cases h2 : q' = q <;> simp [h1, h2]

omit [CharZero k] [DecidableEq ι] in
lemma ext_tensor {M : Type*} [AddCommGroup M] [Module k M] {S T : V ⊗[k] V →ₗ[k] M}
    (h : ∀ p q, S (F.b p ⊗ₜ F.b q) = T (F.b p ⊗ₜ F.b q)) : S = T :=
  (F.b.tensorProduct F.b).ext fun ⟨p, q⟩ => by
    rw [Basis.tensorProduct_apply]; exact h p q

omit [CharZero k] [DecidableEq ι] in
/-- A tensor whose coefficients all vanish is zero. -/
lemma eq_zero_of_coef {t : V ⊗[k] V} (h : ∀ p q, F.coef p q t = 0) : t = 0 :=
  (F.b.tensorProduct F.b).ext_elem_iff.2 (fun ⟨p, q⟩ => by
    rw [map_zero, Finsupp.zero_apply]; exact h p q)

omit [CharZero k] [DecidableEq ι] in
/-- Four conditions "exactly one of `p`, `q` lies in the pair" determine `{p, q}`. -/
private lemma pair_logic {α : Type*} {a b c d e p q : α} (hab : a ≠ b) (hac : a ≠ c)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (h1 : ¬((p = a ∨ p = c) ↔ (q = a ∨ q = c))) (h2 : ¬((p = a ∨ p = d) ↔ (q = a ∨ q = d)))
    (h3 : ¬((p = a ∨ p = e) ↔ (q = a ∨ q = e))) (h4 : ¬((p = b ∨ p = c) ↔ (q = b ∨ q = c))) :
    (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
  have key : ∀ {q}, ¬((a = a ∨ a = c) ↔ (q = a ∨ q = c)) →
      ¬((a = b ∨ a = c) ↔ (q = b ∨ q = c)) → q = b := fun {q} h1 h4 => by
    have h5 : ¬(q = a ∨ q = c) := fun h => h1 ⟨fun _ => h, fun _ => Or.inl rfl⟩
    have h6 : q = b ∨ q = c := by
      by_contra h
      exact h4 ⟨fun h' => (h'.elim hab hac).elim, fun h' => (h h').elim⟩
    exact h6.resolve_right fun h => h5 (Or.inr h)
  have key2 : ∀ {q}, q ≠ a → ¬((c = a ∨ c = d) ↔ (q = a ∨ q = d)) →
      ¬((c = a ∨ c = e) ↔ (q = a ∨ q = e)) → False := fun {q} hq h2 h3 => by
    have h5 : q = d := by
      by_contra h
      exact h2 ⟨fun h' => (h'.elim hac.symm hcd).elim, fun h' => (h'.elim hq h).elim⟩
    have h6 : q = e := by
      by_contra h
      exact h3 ⟨fun h' => (h'.elim hac.symm hce).elim, fun h' => (h'.elim hq h).elim⟩
    exact hde (h5.symm.trans h6)
  by_cases hp : p = a
  · subst hp; exact Or.inl ⟨rfl, key h1 h4⟩
  · by_cases hq : q = a
    · subst hq
      exact Or.inr ⟨key (fun h => h1 h.symm) (fun h => h4 h.symm), rfl⟩
    · exfalso
      by_cases hpc : p = c
      · subst hpc; exact key2 hq h2 h3
      · have hqc : q = c := by
          by_contra h
          exact h1 ⟨fun h' => (h'.elim hp hpc).elim, fun h' => (h'.elim hq h).elim⟩
        subst hqc
        exact key2 hp (fun h => h2 h.symm) (fun h => h3 h.symm)

omit [DecidableEq ι] in
/-- The isolation of one pair. A stable subspace contains with `t` the part of `t` that belongs to
`e_a ⊗ e_b` and `e_b ⊗ e_a`. -/
lemma Inv.pair_mem [Fintype ι] (hι : 5 ≤ Fintype.card ι) {U : Submodule k (V ⊗[k] V)}
    (hU : F.Inv U) {a b : ι} (hab : a ≠ b) {t : V ⊗[k] V} (ht : t ∈ U) :
    F.coef (some a) (some b) t • (F.b (some a) ⊗ₜ[k] F.b (some b)) +
      F.coef (some b) (some a) t • (F.b (some b) ⊗ₜ[k] F.b (some a)) ∈ U := by
  classical
  obtain ⟨c, hc, d, hd, e, he, hcd, hce, hde⟩ : ∃ c ∈ ({a, b} : Finset ι)ᶜ,
      ∃ d ∈ ({a, b} : Finset ι)ᶜ, ∃ e ∈ ({a, b} : Finset ι)ᶜ, c ≠ d ∧ c ≠ e ∧ d ≠ e := by
    refine Finset.two_lt_card.1 ?_
    rw [Finset.card_compl, Finset.card_pair hab]; omega
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd he
  have sm : ∀ {i j : ι}, i ≠ j → (some i : Option ι) ≠ some j := fun h => by simpa using h
  -- each mask either keeps or kills
  have kill : ∀ {i j : ι}, i ≠ j → ∀ {p q : Option ι},
      ((p = some i ∨ p = some j) ↔ (q = some i ∨ q = some j)) →
      F.mask i j (F.b p ⊗ₜ F.b q) = 0 := fun hij _ _ h => by
    rw [F.mask_apply hij, ite_eq_left h]
  have keep : ∀ {i j : ι}, i ≠ j → ∀ {p q : Option ι},
      ¬((p = some i ∨ p = some j) ↔ (q = some i ∨ q = some j)) →
      F.mask i j (F.b p ⊗ₜ F.b q) = F.b p ⊗ₜ F.b q := fun hij _ _ h => by
    rw [F.mask_apply hij, ite_eq_right h]
  have key : F.mask b c ∘ₗ F.mask a e ∘ₗ F.mask a d ∘ₗ F.mask a c =
      (F.coef (some a) (some b)).smulRight (F.b (some a) ⊗ₜ[k] F.b (some b)) +
      (F.coef (some b) (some a)).smulRight (F.b (some b) ⊗ₜ[k] F.b (some a)) := by
    refine F.ext_tensor fun p q => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smulRight_apply, coef_tmul]
    have hac := Ne.symm hc.1
    have had := Ne.symm hd.1
    have hae := Ne.symm he.1
    have hbc := Ne.symm hc.2
    have hbd := Ne.symm hd.2
    have hbe := Ne.symm he.2
    by_cases h0 : (p = some a ∧ q = some b) ∨ (p = some b ∧ q = some a)
    · rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [keep hac (by simp [hab.symm, hbc]), keep had (by simp [hab.symm, hbd]),
          keep hae (by simp [hab.symm, hbe]), keep hbc (by simp [hab, hac])]
        simp [hab]
      · rw [keep hac (by simp [hab.symm, hbc]), keep had (by simp [hab.symm, hbd]),
          keep hae (by simp [hab.symm, hbe]), keep hbc (by simp [hab, hac])]
        simp [hab.symm]
    · have h1 : ¬(p = some a ∧ q = some b) := fun h => h0 (Or.inl h)
      have h2 : ¬(p = some b ∧ q = some a) := fun h => h0 (Or.inr h)
      rw [ite_eq_right h1, ite_eq_right h2, zero_smul, zero_smul, add_zero]
      by_cases k1 : (p = some a ∨ p = some c) ↔ (q = some a ∨ q = some c)
      · rw [kill hac k1, map_zero, map_zero, map_zero]
      rw [keep hac k1]
      by_cases k2 : (p = some a ∨ p = some d) ↔ (q = some a ∨ q = some d)
      · rw [kill had k2, map_zero, map_zero]
      rw [keep had k2]
      by_cases k3 : (p = some a ∨ p = some e) ↔ (q = some a ∨ q = some e)
      · rw [kill hae k3, map_zero]
      rw [keep hae k3]
      refine kill hbc (by_contra fun k4 => h0 ?_)
      exact pair_logic (sm hab) (sm hac) (sm hcd) (sm hce) (sm hde) k1 k2 k3 k4
  have h := LinearMap.congr_fun key t
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smulRight_apply] at h
  rw [← h]
  exact hU.mask_mem (Ne.symm hc.2) (hU.mask_mem (Ne.symm he.1) (hU.mask_mem (Ne.symm hd.1)
    (hU.mask_mem (Ne.symm hc.1) ht)))

omit [CharZero k] [DecidableEq ι] in
lemma coef_tmul' (p q : Option ι) (x y : V) :
    F.coef p q (x ⊗ₜ y) = F.b.coord p x * F.b.coord q y := by
  rw [coef, Basis.coord_apply, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]; rfl

omit [CharZero k] [DecidableEq ι] in
lemma coef_comm (p q : Option ι) (t : V ⊗[k] V) : F.coef p q (comm k V V t) = F.coef q p t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => rw [TensorProduct.comm_tmul, coef_tmul', coef_tmul', mul_comm]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add]

omit [CharZero k] [DecidableEq ι] in
/-- A tensor whose coefficients at `r` vanish is the sum of its other terms. -/
lemma eq_sum [Fintype ι] {t : V ⊗[k] V} (h1 : ∀ q, F.coef none q t = 0)
    (h2 : ∀ p, F.coef p none t = 0) :
    t = ∑ a : ι, ∑ b : ι, F.coef (some a) (some b) t • (F.b (some a) ⊗ₜ[k] F.b (some b)) := by
  classical
  conv_lhs => rw [← (F.b.tensorProduct F.b).sum_repr t, Fintype.sum_prod_type]
  rw [Fintype.sum_option]
  have e : ∀ p q, (F.b.tensorProduct F.b).repr t (p, q) = F.coef p q t := fun _ _ => rfl
  simp only [Fintype.sum_option, e, h1, h2, zero_smul, Finset.sum_const_zero, zero_add,
    Basis.tensorProduct_apply]

variable {F} in
omit [CharZero k] [DecidableEq ι] in
/-- If a stable subspace contains `e_a ⊗ e_b + ε e_b ⊗ e_a` for one pair `a ≠ b`, then it contains
all these tensors. -/
lemma Inv.off_mem {U : Submodule k (V ⊗[k] V)} (hU : F.Inv U) {ε : k} (hε : ε * ε = 1) {a b : ι}
    (hab : a ≠ b) (h : F.b (some a) ⊗ₜ F.b (some b) + ε • (F.b (some b) ⊗ₜ[k] F.b (some a)) ∈ U)
    {c d : ι} (hcd : c ≠ d) :
    F.b (some c) ⊗ₜ F.b (some d) + ε • (F.b (some d) ⊗ₜ[k] F.b (some c)) ∈ U := by
  have flip : ∀ {a b : ι}, F.b (some a) ⊗ₜ F.b (some b) +
      ε • (F.b (some b) ⊗ₜ[k] F.b (some a)) ∈ U → F.b (some b) ⊗ₜ F.b (some a) +
      ε • (F.b (some a) ⊗ₜ[k] F.b (some b)) ∈ U := fun {a b} h => by
    have h1 := U.smul_mem ε h
    rw [smul_add, smul_smul, hε, one_smul, add_comm] at h1
    exact h1
  have step : ∀ {a b c : ι}, a ≠ b → c ≠ a → F.b (some a) ⊗ₜ F.b (some b) +
      ε • (F.b (some b) ⊗ₜ[k] F.b (some a)) ∈ U → F.b (some a) ⊗ₜ F.b (some c) +
      ε • (F.b (some c) ⊗ₜ[k] F.b (some a)) ∈ U := fun {a b c} hab hca h => by
    by_cases hcb : c = b
    · rw [hcb]; exact h
    · have h1 := hU c b hcb _ h
      have h2 : F.Y c b (F.b (some a)) = 0 :=
        F.Y_other (by simpa using hca.symm) (by simpa using hab)
      rw [map_add, map_smul, act_tmul, act_tmul, h2, F.Y_right hcb, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, zero_add, add_zero, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', smul_comm ε, ← smul_add] at h1
      exact (U.smul_mem_iff (F.self_ne (some b))).1 h1
  by_cases hda : d = a
  · subst hda
    exact flip (step hab hcd h)
  · exact flip (step hda hcd (flip (step hab hda h)))

omit [CharZero k] [DecidableEq ι] in
/-- The coefficient of `Y_ij · t` at `e_i ⊗ e_j`. -/
lemma coef_act {i j : ι} (h : i ≠ j) (t : V ⊗[k] V) : F.coef (some i) (some j) (act (F.Y i j) t) =
    A.B (F.b (some j)) (F.b (some j)) * F.coef (some j) (some j) t -
      A.B (F.b (some i)) (F.b (some i)) * F.coef (some i) (some i) t := by
  classical
  have hij : (some i : Option ι) ≠ some j := by simpa using h
  have key : F.coef (some i) (some j) ∘ₗ act (F.Y i j) =
      A.B (F.b (some j)) (F.b (some j)) • F.coef (some j) (some j) -
        A.B (F.b (some i)) (F.b (some i)) • F.coef (some i) (some i) := by
    refine F.ext_tensor fun p q => ?_
    have cases3 : ∀ p : Option ι, p = some i ∨ p = some j ∨ (p ≠ some i ∧ p ≠ some j) :=
      fun p => by tauto
    rcases cases3 p with rfl | rfl | ⟨p1, p2⟩ <;> rcases cases3 q with rfl | rfl | ⟨q1, q2⟩
    · simp only [LinearMap.comp_apply, act_tmul, F.Y_left h, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, map_add, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        coef_tmul]
      simp [h, h.symm]
    · simp only [LinearMap.comp_apply, act_tmul, F.Y_left h, F.Y_right h,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_add, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, coef_tmul]
      simp [h, h.symm]
    · simp only [LinearMap.comp_apply, act_tmul, F.Y_left h, F.Y_other q1 q2,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_zero, map_add, map_smul, map_zero,
        LinearMap.sub_apply, LinearMap.smul_apply, coef_tmul]
      simp [h, h.symm, q1]
    · simp only [LinearMap.comp_apply, act_tmul, F.Y_left h, F.Y_right h,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_add, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, coef_tmul]
      simp [h, h.symm]
    · simp only [LinearMap.comp_apply, act_tmul, F.Y_right h, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, map_add, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        coef_tmul]
      simp [h, h.symm]
    · simp only [LinearMap.comp_apply, act_tmul, F.Y_right h, F.Y_other q1 q2,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_zero, map_add, map_smul, map_zero,
        LinearMap.sub_apply, LinearMap.smul_apply, coef_tmul]
      simp [h.symm, q2]
    · simp only [LinearMap.comp_apply, act_tmul, F.Y_left h, F.Y_other p1 p2,
        TensorProduct.tmul_smul, TensorProduct.zero_tmul, map_add, map_smul, map_zero,
        LinearMap.sub_apply, LinearMap.smul_apply, coef_tmul]
      simp [h, p1]
    · simp only [LinearMap.comp_apply, act_tmul, F.Y_right h, F.Y_other p1 p2,
        TensorProduct.tmul_smul, TensorProduct.zero_tmul, map_add, map_smul, map_zero,
        LinearMap.sub_apply, LinearMap.smul_apply, coef_tmul]
      simp [h, p1, p2]
    · simp only [LinearMap.comp_apply, act_tmul, F.Y_other p1 p2, F.Y_other q1 q2,
        TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero, add_zero,
        LinearMap.sub_apply, LinearMap.smul_apply, coef_tmul]
      simp [p1, p2]
  exact LinearMap.congr_fun key t

/-- The contraction `x ⊗ y ↦ B(x, y)`. -/
noncomputable def _root_.EiconalAlgebra.TwoTensor.con (A : MetricAlgebra k V) : V ⊗[k] V →ₗ[k] k :=
  TensorProduct.lift A.B

omit [CharZero k] [DecidableEq ι] in
/-- The contraction in terms of the coefficients. -/
lemma con_eq_sum [Fintype ι] (t : V ⊗[k] V) :
    con A t = ∑ p, A.B (F.b p) (F.b p) * F.coef p p t := by
  classical
  have key : con A = ∑ p, A.B (F.b p) (F.b p) • F.coef p p := by
    refine F.ext_tensor fun p q => ?_
    rw [con, TensorProduct.lift.tmul]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, coef_tmul, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    by_cases h : p = q
    · subst h; simp
    · rw [F.ortho _ _ h]
      refine (Finset.sum_eq_zero fun s _ => ite_eq_right ?_).symm
      rintro ⟨h1, h2⟩
      exact h (h1.trans h2.symm)
  rw [key]; simp

end Frame

/-- Orthogonal frames exist: a vector `r` with `B(r, r) ≠ 0` and an orthogonal basis of `r^⊥`. -/
theorem exists_frame [FiniteDimensional k V] {A : MetricAlgebra k V} (hB : A.B.Nondegenerate)
    {r : V} (hr : A.B r r ≠ 0) : Nonempty (Frame A r (Fin (finrank k V - 1))) := by
  have : Invertible (2 : k) := invertibleOfNonzero two_ne
  let W := A.B.orthogonal (Submodule.span k {r})
  have hW : ∀ w ∈ W, A.B r w = 0 := fun w hw =>
    LinearMap.BilinForm.mem_orthogonal_iff.1 hw r (Submodule.mem_span_singleton_self r)
  have hr0 : r ≠ 0 := fun h => hr (by rw [h]; simp)
  have hd : finrank k W = finrank k V - 1 := by
    rw [LinearMap.BilinForm.finrank_orthogonal hB, finrank_span_singleton hr0]
  have hpos : 0 < finrank k V := Module.finrank_pos_iff_exists_ne_zero.2 ⟨r, hr0⟩
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := A.B.restrict W)
    ⟨fun x y => A.symm x y⟩
  rw [← hd]
  let f : Option (Fin (finrank k W)) → V := fun p => p.elim r fun i => (v i : V)
  have hf : LinearIndependent k f := by
    refine linearIndependent_option.2
      ⟨v.linearIndependent.map' W.subtype W.ker_subtype, fun h => ?_⟩
    refine hr (hW r (Submodule.span_le.2 ?_ h))
    rintro _ ⟨i, rfl⟩
    exact (v i).2
  have hc : Fintype.card (Option (Fin (finrank k W))) = finrank k V := by
    rw [Fintype.card_option, Fintype.card_fin]; omega
  let b := basisOfLinearIndependentOfCardEqFinrank hf hc
  have hb : ⇑b = f := coe_basisOfLinearIndependentOfCardEqFinrank hf hc
  have ho : ∀ p q, p ≠ q → A.B (b p) (b q) = 0 := by
    rw [hb]
    rintro (_ | i) (_ | j) h
    · exact absurd rfl h
    · exact hW _ (v j).2
    · rw [A.symm]; exact hW _ (v i).2
    · exact hv (show i ≠ j from fun h' => h (by rw [h']))
  exact ⟨⟨b, by rw [hb]; rfl, ho, fun p =>
    LinearMap.IsOrthoᵢ.not_isOrtho_basis_self_of_separatingLeft (v := b)
      (fun p q h => ho p q h) hB.1 p⟩⟩

end EiconalAlgebra.TwoTensor
