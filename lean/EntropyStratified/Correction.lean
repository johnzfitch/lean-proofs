/-
"Entropy-Stratified Filesystem Reconstruction", Section 4.3: the correction procedure, as a small
model.

The state of the system is the kernel `K` (the paper writes `Σ`) and the list of the answers given
so far; everything else is derived from them. The placement distributions are obtained by applying
the update of Definition 4.3 for one answer after the other to the initial distributions, and the
weights may depend on the kernel in any way. A correction
  1. removes an answer (retraction),
  2. replaces `K` by `K - η u uᵀ` with `0 < η < 1 / (uᵀ K⁻¹ u)` (kernel update),
  3. derives the distributions again from the remaining answers with the new kernel
    (re-propagation),
  4. compares the new placements with the oracle (conflict check).

The file proves that the kernel stays positive definite through any sequence of corrections and that
the procedure ends (each correction removes an answer); how the bound on `η` changes; that a
retraction cannot be done in general by undoing one update, so that the later answers have to be
applied again; and what the conflict check finds.

In the paper the weights are `exp(-λ d)`, where `d` is the metric of the kernel. Here nothing is
assumed about them except that they lie between `0` and `1`.
-/
import EntropyStratified.Oracle
import EntropyStratified.Stability
import EntropyStratified.StepSize
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace EntropyStratified

open Finset Matrix

/-! ### The kernel update -/

section kernel
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The new kernel `K - η u uᵀ`. -/
def kernelUpdate (K : Matrix n n ℝ) (u : n → ℝ) (η : ℝ) : Matrix n n ℝ := K - η • vecMulVec u u

omit [DecidableEq n] in
/-- `xᵀ K_new x = xᵀ K x - η (uᵀ x)²`. -/
theorem kernelUpdate_form (K : Matrix n n ℝ) (u x : n → ℝ) (η : ℝ) :
    x ⬝ᵥ kernelUpdate K u η *ᵥ x = x ⬝ᵥ K *ᵥ x - η * (u ⬝ᵥ x) ^ 2 := by
  rw [kernelUpdate, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sub, dotProduct_smul]
  simp only [op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm x u]
  ring

/-- The inverse of the new kernel (the formula of Sherman and Morrison):
`K_new⁻¹ y = K⁻¹ y + η / (1 - η s) (uᵀ K⁻¹ y) K⁻¹ u` with `s = uᵀ K⁻¹ u`. -/
theorem kernelUpdate_inv {K : Matrix n n ℝ} (hK : K.PosDef) {u : n → ℝ} {η : ℝ}
    (h : η * (u ⬝ᵥ K⁻¹ *ᵥ u) < 1) (y : n → ℝ) :
    (kernelUpdate K u η)⁻¹ *ᵥ y =
      K⁻¹ *ᵥ y + (η / (1 - η * (u ⬝ᵥ K⁻¹ *ᵥ u)) * (u ⬝ᵥ K⁻¹ *ᵥ y)) • K⁻¹ *ᵥ u := by
  have hpos : (kernelUpdate K u η).PosDef := by
    rcases eq_or_ne u 0 with rfl | hu
    · simpa [kernelUpdate] using hK
    · exact (posDef_update_iff hK hu η).2 ((lt_div_iff₀ (inv_form_pos hK hu)).2 h)
  have hd : 1 - η * (u ⬝ᵥ K⁻¹ *ᵥ u) ≠ 0 := by linarith
  set s := u ⬝ᵥ K⁻¹ *ᵥ u with hs
  set z := K⁻¹ *ᵥ y + (η / (1 - η * s) * (u ⬝ᵥ K⁻¹ *ᵥ y)) • K⁻¹ *ᵥ u with hz
  have hmul : kernelUpdate K u η *ᵥ z = y := by
    have h1 : ∀ x, kernelUpdate K u η *ᵥ x = K *ᵥ x - (η * (u ⬝ᵥ x)) • u := fun x => by
      rw [kernelUpdate, sub_mulVec, smul_mulVec, vecMulVec_mulVec]
      simp only [op_smul_eq_smul, smul_smul]
    rw [h1, hz, mulVec_add, mulVec_smul, mulVec_inv hK, mulVec_inv hK, dotProduct_add,
      dotProduct_smul, ← hs, smul_eq_mul, add_sub_assoc, ← sub_smul]
    have : η / (1 - η * s) * (u ⬝ᵥ K⁻¹ *ᵥ y) -
        η * (u ⬝ᵥ K⁻¹ *ᵥ y + η / (1 - η * s) * (u ⬝ᵥ K⁻¹ *ᵥ y) * s) = 0 := by
      field_simp
      ring
    rw [this, zero_smul, add_zero]
  rw [← hmul, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hpos.isUnit),
    one_mulVec]

/-- `det K_new = (1 - η uᵀ K⁻¹ u) det K`. -/
theorem kernelUpdate_det {K : Matrix n n ℝ} (hK : K.PosDef) (u : n → ℝ) (η : ℝ) :
    (kernelUpdate K u η).det = (1 - η * (u ⬝ᵥ K⁻¹ *ᵥ u)) * K.det := by
  have hdet : K * K⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det K).1 hK.isUnit)
  have e : kernelUpdate K u η =
      K * (1 + replicateCol Unit (-(η • K⁻¹ *ᵥ u)) * replicateRow Unit u) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← replicateCol_mulVec, mulVec_neg,
      mulVec_smul, mulVec_inv hK, kernelUpdate, sub_eq_add_neg]
    congr 1
    ext i j
    simp [Matrix.mul_apply, vecMulVec_apply, mul_assoc]
  rw [e, det_mul, det_one_add_replicateCol_mul_replicateRow, dotProduct_neg, dotProduct_smul,
    smul_eq_mul]
  ring

/-- Formula (8) of Proposition 4.5: `yᵀ K_new⁻¹ y = yᵀ K⁻¹ y + η / (1 - η s) (uᵀ K⁻¹ y)²`. The
update makes no vector shorter in the norm of the inverse kernel. -/
theorem kernelUpdate_inv_form {K : Matrix n n ℝ} (hK : K.PosDef) {u : n → ℝ} {η : ℝ}
    (h : η * (u ⬝ᵥ K⁻¹ *ᵥ u) < 1) (y : n → ℝ) :
    y ⬝ᵥ (kernelUpdate K u η)⁻¹ *ᵥ y =
      y ⬝ᵥ K⁻¹ *ᵥ y + η / (1 - η * (u ⬝ᵥ K⁻¹ *ᵥ u)) * (u ⬝ᵥ K⁻¹ *ᵥ y) ^ 2 := by
  have hsym : y ⬝ᵥ K⁻¹ *ᵥ u = u ⬝ᵥ K⁻¹ *ᵥ y := dotProduct_mulVec_comm hK.inv y u
  rw [kernelUpdate_inv hK h, dotProduct_add, dotProduct_smul, hsym, smul_eq_mul]
  ring

/-- **The bound on the step after a correction.** For the same direction `u` the quantity
`s = uᵀ K⁻¹ u` grows to `s / (1 - η s)`, so the bound `1 / s` on the step falls to `1 / s - η`. The
bound has to be taken with the current kernel, as in the paper. -/
theorem step_bound_update {K : Matrix n n ℝ} (hK : K.PosDef) {u : n → ℝ} (hu : u ≠ 0) {η : ℝ}
    (h : η < 1 / (u ⬝ᵥ K⁻¹ *ᵥ u)) :
    u ⬝ᵥ (kernelUpdate K u η)⁻¹ *ᵥ u =
        (u ⬝ᵥ K⁻¹ *ᵥ u) / (1 - η * (u ⬝ᵥ K⁻¹ *ᵥ u)) ∧
      1 / (u ⬝ᵥ (kernelUpdate K u η)⁻¹ *ᵥ u) = 1 / (u ⬝ᵥ K⁻¹ *ᵥ u) - η := by
  have hs := inv_form_pos hK hu
  have h' := (lt_div_iff₀ hs).1 h
  have hd : 1 - η * (u ⬝ᵥ K⁻¹ *ᵥ u) ≠ 0 := by linarith
  have e : u ⬝ᵥ (kernelUpdate K u η)⁻¹ *ᵥ u =
      (u ⬝ᵥ K⁻¹ *ᵥ u) / (1 - η * (u ⬝ᵥ K⁻¹ *ᵥ u)) := by
    rw [kernelUpdate_inv_form hK h', eq_div_iff hd, add_mul, mul_right_comm, div_mul_cancel₀ _ hd]
    ring
  refine ⟨e, ?_⟩
  rw [e]
  field_simp

/-- **A step that is not adapted fails in the end.** Making the same correction `k` times with one
fixed step `η` leaves the kernel positive definite exactly when `k η < 1 / (uᵀ K⁻¹ u)`. -/
theorem repeated_update_posDef_iff {K : Matrix n n ℝ} (hK : K.PosDef) {u : n → ℝ} (hu : u ≠ 0)
    (η : ℝ) (k : ℕ) :
    ((fun M => kernelUpdate M u η)^[k] K).PosDef ↔ k * η < 1 / (u ⬝ᵥ K⁻¹ *ᵥ u) := by
  have e : ∀ k : ℕ, (fun M => kernelUpdate M u η)^[k] K = K - ((k : ℝ) * η) • vecMulVec u u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, kernelUpdate, sub_sub, ← add_smul]
      push_cast
      ring_nf
  rw [e]
  exact posDef_update_iff hK hu _

end kernel

/-! ### Re-propagation -/

section propagation
variable {J Path : Type*} [DecidableEq J] [Fintype Path] [DecidableEq Path]

/-- The effect of one answer `a = (k, p)`, "component `k` has the path `p`": component `k` is
placed at `p`, and every other component is updated as in Definition 4.3. `W j k` is the weight and
`cons j k p` the set of the paths of `j` that are consistent with the answer. -/
noncomputable def answerStep (W : J → J → ℝ) (cons : J → J → Path → Finset Path)
    (q : J → Path → ℝ) (a : J × Path) : J → Path → ℝ := fun j =>
  if j = a.1 then Pi.single a.2 1 else update (W j a.1) (q j) (cons j a.1 a.2)

/-- The distributions derived from a list of answers, starting from the distributions `q₀`. -/
noncomputable def propagate (W : J → J → ℝ) (cons : J → J → Path → Finset Path)
    (q₀ : J → Path → ℝ) (l : List (J × Path)) : J → Path → ℝ := l.foldl (answerStep W cons) q₀

omit [DecidableEq J] in
lemma single_isDist (p : Path) : IsDist (Pi.single p 1 : Path → ℝ) := by
  refine ⟨fun x => ?_, by simp⟩
  by_cases h : x = p
  · subst h; simp
  · simp [h]

/-- Re-propagation gives distributions for every list of answers. -/
theorem propagate_isDist {W : J → J → ℝ} (hW : ∀ j k, 0 ≤ W j k ∧ W j k ≤ 1)
    (cons : J → J → Path → Finset Path) {q₀ : J → Path → ℝ} (h₀ : ∀ j, IsDist (q₀ j))
    (l : List (J × Path)) (j : J) : IsDist (propagate W cons q₀ l j) := by
  induction l generalizing q₀ with
  | nil => exact h₀ j
  | cons a l ih =>
    refine ih fun i => ?_
    rw [answerStep]
    split_ifs
    · exact single_isDist _
    · exact update_isDist (hW _ _).1 (hW _ _).2 (h₀ i) _

omit [Fintype Path] in
/-- An answered component is at the path that the last answer about it gives. -/
theorem propagate_answered (W : J → J → ℝ) (cons : J → J → Path → Finset Path)
    (q₀ : J → Path → ℝ) (l : List (J × Path)) (a : J × Path) :
    propagate W cons q₀ (l ++ [a]) a.1 = Pi.single a.2 1 := by
  simp [propagate, answerStep]

omit [Fintype Path] in
/-- If the weights do not change, only the answers after the retracted one have to be applied
again, to the distributions before it. -/
theorem propagate_append (W : J → J → ℝ) (cons : J → J → Path → Finset Path)
    (q₀ : J → Path → ℝ) (l₁ l₂ : List (J × Path)) :
    propagate W cons q₀ (l₁ ++ l₂) = propagate W cons (propagate W cons q₀ l₁) l₂ := by
  simp [propagate]

omit [DecidableEq J] in
/-- One update can be undone if its weight is less than `1` and the answer had positive
probability. -/
theorem update_injective {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) {q q' : Path → ℝ} (hq : IsDist q)
    (hq' : IsDist q') {A : Finset Path} (hA : 0 < ∑ p ∈ A, q p) (hA' : 0 < ∑ p ∈ A, q' p)
    (h : update w q A = update w q' A) : q = q' := by
  have hp := fun p => congrFun h p
  simp only [update, condOn, ite_eq_right hA.ne', ite_eq_right hA'.ne'] at hp
  have off : ∀ p, p ∉ A → q p = q' p := fun p hpA => by
    have := hp p
    simp only [ite_eq_right hpA, mul_zero, add_zero] at this
    exact mul_left_cancel₀ (by linarith) this
  have hsum : ∑ p ∈ A, q p = ∑ p ∈ A, q' p := by
    have e1 := sum_add_sum_compl A q
    have e2 := sum_add_sum_compl A q'
    rw [hq.sum_one] at e1
    rw [hq'.sum_one] at e2
    have e3 : ∑ p ∈ Aᶜ, q p = ∑ p ∈ Aᶜ, q' p :=
      sum_congr rfl fun p hpA => off p (mem_compl.1 hpA)
    linarith
  funext p
  by_cases hpA : p ∈ A
  · have := hp p
    simp only [ite_eq_left hpA, hsum] at this
    set s := ∑ p ∈ A, q' p with hs
    have hc : 0 < 1 - w + w / s := by
      have : 0 ≤ w / s := div_nonneg h0 hA'.le
      linarith
    refine mul_left_cancel₀ hc.ne' ?_
    linear_combination this
  · exact off p hpA

/-- With weight `1` an update cannot be undone: two different distributions become equal. -/
theorem update_one_not_injective : ∃ (q q' : Fin 2 → ℝ) (A : Finset (Fin 2)), IsDist q ∧
    IsDist q' ∧ q ≠ q' ∧ update 1 q A = update 1 q' A := by
  refine ⟨![1 / 2, 1 / 2], ![1 / 3, 2 / 3], {0}, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p; fin_cases p <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · intro p; fin_cases p <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · intro h
    have := congrFun h 0
    norm_num at this
  · funext p
    fin_cases p <;> norm_num [update, condOn]

/-- **The order of the answers matters**, also for a component that is not itself asked about. With
three paths, the uniform distribution and the weight `1/2`, the answers that leave the paths `{0,
1}` and `{1, 2}` give the first path the probability `5/24` in one order and `19/84` in the other.
So after a retraction the remaining answers have to be applied in the order in which they were
given. -/
theorem update_order : ∃ (q : Fin 3 → ℝ) (A B : Finset (Fin 3)), IsDist q ∧
    update (1 / 2) (update (1 / 2) q A) B 0 = 5 / 24 ∧
      update (1 / 2) (update (1 / 2) q B) A 0 = 19 / 84 := by
  refine ⟨![1 / 3, 1 / 3, 1 / 3], {0, 1}, {1, 2}, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p; fin_cases p <;> norm_num
  · norm_num [Fin.sum_univ_three]
  · norm_num [update, condOn]
  · norm_num [update, condOn]

end propagation

/-! ### The procedure -/

section procedure
variable {n J Path : Type*} [Fintype n] [DecidableEq n] [DecidableEq J] [Fintype Path]
  [DecidableEq Path]

/-- What the system stores: the kernel and the answers, in the order in which they were given. -/
structure Session (n J Path : Type*) where
  /-- the kernel `K` -/
  kernel : Matrix n n ℝ
  /-- the answers `(k, p)`, "component `k` has the path `p`" -/
  answers : List (J × Path)

/-- The distributions derived from the stored data. The weights are a function `W` of the kernel. -/
noncomputable def Session.dist (W : Matrix n n ℝ → J → J → ℝ) (cons : J → J → Path → Finset Path)
    (q₀ : J → Path → ℝ) (S : Session n J Path) : J → Path → ℝ :=
  propagate (W S.kernel) cons q₀ S.answers

/-- **Section 4.3, one correction**: the answer `a` is retracted and the kernel is updated with the
feature difference `u` and the step `η`. The distributions of the result are derived again from the
remaining answers with the new kernel, by the definition of `Session.dist`. -/
def Session.correct (S : Session n J Path) (a : J × Path) (u : n → ℝ) (η : ℝ) :
    Session n J Path := ⟨kernelUpdate S.kernel u η, S.answers.filter (· ≠ a)⟩

/-- `S'` comes from `S` by a correction that follows the paper's rule: the retracted answer had been
given, the feature difference is not zero, and `0 < η < 1 / (uᵀ K⁻¹ u)` for the current kernel. -/
def Session.IsCorrection (S S' : Session n J Path) : Prop :=
  ∃ a ∈ S.answers, ∃ u ≠ 0, ∃ η, 0 < η ∧ η < 1 / (u ⬝ᵥ S.kernel⁻¹ *ᵥ u) ∧ S' = S.correct a u η

omit [Fintype Path] in
/-- One correction keeps the kernel positive definite, removes an answer and adds none. -/
theorem Session.IsCorrection.step {S S' : Session n J Path} (h : S.IsCorrection S')
    (hK : S.kernel.PosDef) :
    S'.kernel.PosDef ∧ S'.answers.length < S.answers.length ∧ S'.answers.Sublist S.answers := by
  obtain ⟨a, ha, u, hu, η, -, hη, rfl⟩ := h
  refine ⟨(posDef_update_iff hK hu η).2 hη, ?_, List.filter_sublist⟩
  refine List.length_filter_lt_length_iff_exists.2 ⟨a, ha, by simp⟩

omit [Fintype Path] in
/-- **Section 4.3, any sequence of corrections.** If the first kernel is positive definite, all
later ones are. A session with `N` answers allows at most `N` corrections before a new answer is
given, and the answers that remain were all given before, in the same order. -/
theorem corrections_posDef {S : ℕ → Session n J Path} {T : ℕ} (h0 : (S 0).kernel.PosDef)
    (h : ∀ t < T, (S t).IsCorrection (S (t + 1))) :
    (S T).kernel.PosDef ∧ (S T).answers.length + T ≤ (S 0).answers.length ∧
      (S T).answers.Sublist (S 0).answers := by
  induction T with
  | zero => exact ⟨h0, le_rfl, List.Sublist.refl _⟩
  | succ T ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun t ht => h t (ht.trans (Nat.lt_succ_self T))
    obtain ⟨h4, h5, h6⟩ := (h T (Nat.lt_succ_self T)).step h1
    exact ⟨h4, by omega, h6.trans h3⟩

omit [Fintype n] [DecidableEq n] in
/-- After any correction the derived data are distributions again. -/
theorem correct_isDist {W : Matrix n n ℝ → J → J → ℝ} (hW : ∀ K j k, 0 ≤ W K j k ∧ W K j k ≤ 1)
    (cons : J → J → Path → Finset Path) {q₀ : J → Path → ℝ} (h₀ : ∀ j, IsDist (q₀ j))
    (S : Session n J Path) (a : J × Path) (u : n → ℝ) (η : ℝ) (j : J) :
    IsDist ((S.correct a u η).dist W cons q₀ j) :=
  propagate_isDist (hW _) cons h₀ _ j

omit [Fintype n] [DecidableEq n] [Fintype Path] in
/-- **Retraction.** The distributions after a correction are those of a session in which the
retracted answer was never given and the new kernel was used from the start: nothing that was
derived from the answer remains. -/
theorem correct_dist (W : Matrix n n ℝ → J → J → ℝ) (cons : J → J → Path → Finset Path)
    (q₀ : J → Path → ℝ) (K : Matrix n n ℝ) (l₁ l₂ : List (J × Path)) (a : J × Path)
    (h₁ : a ∉ l₁) (h₂ : a ∉ l₂) (u : n → ℝ) (η : ℝ) :
    (Session.correct ⟨K, l₁ ++ a :: l₂⟩ a u η).dist W cons q₀ =
      propagate (W (kernelUpdate K u η)) cons q₀ (l₁ ++ l₂) := by
  have e1 : l₁.filter (· ≠ a) = l₁ :=
    List.filter_eq_self.2 fun x hx => by simpa using fun h : x = a => h₁ (h ▸ hx)
  have e2 : l₂.filter (· ≠ a) = l₂ :=
    List.filter_eq_self.2 fun x hx => by simpa using fun h : x = a => h₂ (h ▸ hx)
  rw [Session.dist, Session.correct]
  simp only [List.filter_append, List.filter_cons, e1, e2]
  simp

end procedure

/-! ### The conflict check -/

section conflict
variable {F P : Type*}

/-- **The conflict check.** Let the oracle be correct, `π` the placements before a correction and
`π'` those after it. The new conflicts are the files that the oracle covers and that only the new
placements misplace. -/
theorem new_conflicts {truth π π' : F → P} {L : Oracle F P} (h : L.Correct truth) :
    conflicts π' L \ conflicts π L = {f | f ∈ L.dom ∧ π f = truth f ∧ π' f ≠ truth f} := by
  ext f
  rw [Set.mem_sdiff, mem_conflicts_iff h, mem_conflicts_iff h, Set.mem_ofPred_eq]
  tauto

/-- The check after a correction finds nothing exactly when the consistency score is `1`, and for a
correct oracle this means that the new placements put every covered file in its place. -/
theorem no_conflict_iff [Finite F] {truth π' : F → P} {L : Oracle F P} (h : L.Correct truth) :
    (conflicts π' L = ∅ ↔ consistencyScore π' L = 1) ∧
      (conflicts π' L = ∅ ↔ ∀ f ∈ L.dom, π' f = truth f) := by
  refine ⟨(consistencyScore_eq_one_iff π' L).symm, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  simp only [mem_conflicts_iff h, not_and, not_not]

end conflict

end EntropyStratified
