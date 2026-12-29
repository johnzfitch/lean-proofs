/-
"The Scalar Residue Completion Theorem", Section 2: the Albert algebra `J = H₃(𝕆)` with
`τ = tr / 3`. Its visible sector is the space `J°` of the traceless elements, `27 = 26 + 1`, and the
scalar residue of `X, Y ∈ J°` is `tr(X ∘ Y) / 3`.

`J` is the type `AlbertPairChannels.J` of the hermitian `3 × 3` matrices of octonions with the
product `X * Y = (XY + YX) / 2`; `albert_model` states this for the matrices. The results are the
statements of Section 1 for this algebra.
-/
import ScalarResidue.Completion
import TripleCoincidence.FixedLine
import TripleCoincidence.Frame

namespace ScalarResidue

open AlbertPairChannels AlbertPairChannels.J Submodule
open RotationSeparation (Oct ofR)
open Module (finrank)

/-! ### The algebra -/

/-- **Definition 2.1**, the algebra: the elements of `J` are the hermitian `3 × 3` matrices of
octonions, with the sum and the real multiples of matrices; `X * Y` is the matrix `(XY + YX) / 2`,
`1` is the unit matrix, and `tr` is the trace of the matrix. That `J` is exceptional is proved in
`Exceptional.lean`. -/
theorem albert_model :
    (∀ X : J, X.mat.conjTranspose = X.mat) ∧ Function.Injective J.mat ∧
      (∀ M : Matrix (Fin 3) (Fin 3) Oct, M.conjTranspose = M → ∃ X : J, X.mat = M) ∧
      (∀ X Y : J, (X + Y).mat = X.mat + Y.mat) ∧
      (∀ (r : ℝ) (X : J), (r • X).mat = r • X.mat) ∧
      (∀ X Y : J, (X * Y).mat = (1 / 2 : ℝ) • (X.mat * Y.mat + Y.mat * X.mat)) ∧
      (1 : J).mat = 1 ∧ ∀ X : J, X.mat.trace = ofR (tr X) := by
  refine ⟨fun X => X.2.1, Subtype.val_injective, fun M hM => ⟨⟨M, hM, fun _ _ => ?_⟩, rfl⟩,
    fun _ _ => rfl, fun _ _ => rfl, mat_mul, ?_, tr_mat⟩
  · exact Submodule.mem_top
  · have h1 : ofR 1 = 1 := by ext1 <;> simp
    change (J.mk (fun _ => 1) 0).mat = 1
    rw [mat_mk, h1]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp

/-- "A unital non-associative Jordan algebra" (text after Proposition 4.1): the product of `J` is
commutative, satisfies Jordan's identity `(X ∘ Y) ∘ X² = X ∘ (Y ∘ X²)`, has the unit `1`, and is not
associative. -/
theorem albert_jordan : (∀ X Y : J, X * Y = Y * X) ∧
    (∀ X Y : J, (X * Y) * (X * X) = X * (Y * (X * X))) ∧
    (∀ X : J, 1 * X = X) ∧ ∃ X Y Z : J, (X * Y) * Z ≠ X * (Y * Z) := by
  refine ⟨mul_comm, jordan_identity, one_mul, E 0, E 0, J.mk 0 fun k => if k = 2 then 1 else 0,
    fun h => ?_⟩
  have h1 := congrArg (fun X : J => (X.en 2).re) h
  have h2 : ∀ X : J, (E 0 * X).en 2 = (1 / 2 : ℝ) • X.en 2 := fun X => by
    rw [en_mul]; simp [dg_E]
  simp only [E_mul_self, h2, en_mk] at h1
  norm_num at h1

/-- **Definition 2.1**: the trace functional `τ(X) = tr(X) / 3`. -/
noncomputable def tau : J →ₗ[ℝ] ℝ := (1 / 3 : ℝ) • tr

lemma tau_apply (X : J) : tau X = 1 / 3 * tr X := rfl

/-- The normalization `τ(1) = 1`. -/
theorem tau_one : tau 1 = 1 := by rw [tau_apply, tr_one]; norm_num

/-- **Definition 2.1**: `J° = ker τ = {X : tr X = 0}`. -/
theorem visible_tau : visible tau = V ∧ ∀ X : J, X ∈ visible tau ↔ tr X = 0 := by
  have h : ∀ X : J, X ∈ visible tau ↔ tr X = 0 := fun X => by
    rw [mem_visible, tau_apply, mul_eq_zero]
    exact or_iff_right (by norm_num)
  exact ⟨Submodule.ext fun X => (h X).trans mem_V.symm, h⟩

lemma mem_J0 {X : J} : X ∈ visible tau ↔ tr X = 0 := visible_tau.2 X

/-! ### The results of Section 2 -/

/-- **Lemma 2.1** (Albert dimension split): `H₃(𝕆) = J° ⊕ ℝ1`, `dim J = 27` and `dim J° = 26`. -/
theorem albert_split : IsCompl (visible tau) (ℝ ∙ (1 : J)) ∧ finrank ℝ J = 27 ∧
    finrank ℝ (visible tau) = 26 ∧ finrank ℝ (ℝ ∙ (1 : J)) = 1 :=
  ⟨(linear_splitting tau_one).1, finrank_J,
    by rw [visible_tau.1]; exact TripleCoincidence.finrank_V,
    finrank_span_singleton TripleCoincidence.one_ne_zero'⟩

/-- **Lemma 2.2** (Albert scalar residue formula): for `X, Y ∈ J°`,
`X ∘ Y = (X ∘ Y)° + (1/3) tr(X ∘ Y) 1` with `(X ∘ Y)° = X ∘ Y - (1/3) tr(X ∘ Y) 1 ∈ J°`. -/
theorem albert_residue {X Y : J} (hX : X ∈ visible tau) (hY : Y ∈ visible tau) :
    X * Y - (1 / 3 * tr (X * Y)) • (1 : J) ∈ visible tau ∧
      X * Y = (X * Y - (1 / 3 * tr (X * Y)) • (1 : J)) + (1 / 3 * tr (X * Y)) • (1 : J) :=
  residue_projection_one tau_one hX hY

/-- **Lemma 2.3** (Non-closure of the traceless Albert sector), with the matrix of the paper:
`X = diag(1, -1, 0)` lies in `J°`, `X ∘ X = diag(1, 1, 0)` has the trace `2`, so `X ∘ X ∉ J°`. -/
theorem albert_witness : ∃ X : J, X.mat = !![1, 0, 0; 0, -1, 0; 0, 0, 0] ∧ X ∈ visible tau ∧
    (X * X).mat = !![1, 0, 0; 0, 1, 0; 0, 0, 0] ∧ tr (X * X) = 2 ∧ X * X ∉ visible tau := by
  have hm : ∀ d : Fin 3 → ℝ, (diag d).mat = !![ofR (d 0), 0, 0; 0, ofR (d 1), 0; 0, 0, ofR (d 2)] :=
    fun d => by rw [diag, mat_mk]; simp
  have h1 : ofR 1 = 1 := by ext1 <;> simp
  have h2 : ofR (-1) = -1 := by ext1 <;> simp
  have h0 : ofR 0 = 0 := by ext1 <;> simp
  have hs : diag ![1, -1, 0] * diag ![1, -1, 0] = diag ![1, 1, 0] := by
    rw [diag_mul_diag]; congr 1
    funext k; fin_cases k <;> simp
  have ht : tr (diag ![1, 1, 0]) = 2 := by
    rw [tr_diag, Fin.sum_univ_three]; norm_num [Matrix.cons_val_two]
  refine ⟨diag ![1, -1, 0], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm]; simp [h1, h2, h0]
  · rw [mem_J0, tr_diag, Fin.sum_univ_three]; norm_num [Matrix.cons_val_two]
  · rw [hs, hm]; simp [h1, h0]
  · rw [hs, ht]
  · rw [mem_J0, hs, ht]; norm_num

/-- **Lemma 2.3**: `J° ∘ J° ⊈ J°`. -/
theorem albert_not_closed : ¬ ∀ X ∈ visible tau, ∀ Y ∈ visible tau, X * Y ∈ visible tau := by
  obtain ⟨X, -, hX, -, -, h⟩ := albert_witness
  exact fun h1 => h (h1 X hX X hX)

lemma albert_residue_ne :
    ∃ X ∈ visible tau, ∃ Y ∈ visible tau, residue (LinearMap.mul ℝ J) tau X Y ≠ 0 := by
  obtain ⟨X, -, hX, -, -, h⟩ := albert_witness
  exact ⟨X, hX, X, hX, h⟩

/-- **Proposition 2.4** (Albert closure-residue): `J° ∘ J° ⊆ J° ⊕ ℝ1`, and the line is necessary in
the sense of Proposition 1.4: no subspace `W` with `J° ⊆ W ⊊ J° ⊕ ℝ1` contains all products, and
`J° ⊕ ℝ1` is the least subspace that contains `J°` and all products. -/
theorem albert_closure :
    (∀ X ∈ visible tau, ∀ Y ∈ visible tau, X * Y ∈ visible tau ⊔ ℝ ∙ (1 : J)) ∧
      (∀ W : Submodule ℝ J, visible tau ≤ W → W < visible tau ⊔ ℝ ∙ (1 : J) →
        ¬ ∀ X ∈ visible tau, ∀ Y ∈ visible tau, X * Y ∈ W) ∧
      IsLeast {W : Submodule ℝ J | visible tau ≤ W ∧
        ∀ X ∈ visible tau, ∀ Y ∈ visible tau, X * Y ∈ W} (visible tau ⊔ ℝ ∙ (1 : J)) := by
  obtain ⟨-, h1, -, h2⟩ := minimal_completion_one tau_one albert_residue_ne
  exact ⟨h1, h2, least_completion_one tau_one albert_residue_ne⟩

lemma one_line_E (i : Fin 3) : ¬ ∃ r : ℝ, r • (1 : J) = E i := by
  rintro ⟨r, hr⟩
  have h : ∀ k, r = if k = i then 1 else 0 := fun k => by
    rw [← dg_E, ← hr, J.dg_smul, J.dg_one, mul_one]
  have h1 := h i
  have h2 := h (i + 1)
  rw [ite_eq_left rfl] at h1
  rw [ite_eq_right ((by decide : ∀ i : Fin 3, i + 1 ≠ i) i)] at h2
  exact one_ne_zero (h1.symm.trans h2)

/-- **Proposition 2.4**, `26 ∘ 26 → 26 + 1`: the products of the elements of `J°` span the whole
space `J = J° ⊕ ℝ1`, of dimension `26 + 1`. -/
theorem albert_products_span :
    span ℝ {Z : J | ∃ X ∈ visible tau, ∃ Y ∈ visible tau, Z = X * Y} = ⊤ := by
  set W := span ℝ {Z : J | ∃ X ∈ visible tau, ∃ Y ∈ visible tau, Z = X * Y} with hW
  have h1 : TripleCoincidence.Invariant W := fun g x hx => by
    refine span_induction (p := fun x _ => g x ∈ W) ?_ ?_ (fun x y _ _ hx hy => ?_)
      (fun r x _ hx => ?_) hx
    · rintro _ ⟨X, hX, Y, hY, rfl⟩
      refine subset_span ⟨g X, ?_, g Y, ?_, F4.map_mul g X Y⟩
      · rw [mem_J0, F4.tr_map, mem_J0.1 hX]
      · rw [mem_J0, F4.tr_map, mem_J0.1 hY]
    · rw [F4.map_zero]; exact W.zero_mem
    · rw [F4.map_add]; exact W.add_mem hx hy
    · rw [F4.map_smul]; exact W.smul_mem r hx
  have h2 : ∀ i j, E i - E j ∈ visible tau := fun i j => by
    rw [mem_J0, map_sub, tr_E, tr_E, sub_self]
  have h3 : E 1 ∈ W := by
    have h4 : (E 1 - E 0) * (E 1 - E 2) = E 1 := by
      rw [sub_mul, mul_sub, mul_sub, E_mul_self, E_mul_E (by decide), E_mul_E (by decide),
        E_mul_E (by decide), sub_zero, sub_zero, sub_zero]
    exact subset_span ⟨_, h2 1 0, _, h2 1 2, h4.symm⟩
  rcases TripleCoincidence.invariant_iff.1 h1 with h | h | h | h
  · rw [h, mem_bot] at h3
    exact absurd h3 (E_ne_zero 1)
  · rw [h, mem_span_singleton] at h3
    exact absurd h3 (one_line_E 1)
  · rw [h, mem_V, tr_E] at h3
    exact absurd h3 one_ne_zero
  · exact h

/-- The line `ℝ1` in Proposition 2.4 is not the only one: `J° ⊕ ℝE₁₁` contains all products too.
But `ℝ1` is the only complement of `J°` that the automorphisms of `J` map to itself. -/
theorem albert_line :
    (∀ X ∈ visible tau, ∀ Y ∈ visible tau, X * Y ∈ visible tau ⊔ ℝ ∙ E 0) ∧
      (ℝ ∙ E 0) ≠ ℝ ∙ (1 : J) ∧
      ∀ W : Submodule ℝ J, (IsCompl (visible tau) W ∧ ∀ (g : F4), ∀ x ∈ W, g x ∈ W) ↔
        W = ℝ ∙ (1 : J) := by
  refine ⟨(line_iff (μ := LinearMap.mul ℝ J) tau_one albert_residue_ne (E 0)).2 ?_, fun h => ?_,
    fun W => ⟨fun ⟨hW, hg⟩ => ?_, ?_⟩⟩
  · rw [tau_apply, tr_E]; norm_num
  · have h1 : E 0 ∈ ℝ ∙ (1 : J) := by rw [← h]; exact mem_span_singleton_self _
    exact one_line_E 0 (mem_span_singleton.1 h1)
  · refine TripleCoincidence.unique_invariant_line.unique ⟨?_, hg⟩
      ⟨finrank_span_singleton TripleCoincidence.one_ne_zero', TripleCoincidence.span_one_invariant⟩
    have h1 := finrank_add_eq_of_isCompl hW
    rw [albert_split.2.1, albert_split.2.2.1] at h1
    omega
  · rintro rfl
    exact ⟨albert_split.1, TripleCoincidence.span_one_invariant⟩

end ScalarResidue
