/-
Section 7 of "Exactly Three Channels Generate F₄-Equivariant Pair Transport": holonomy typing (Lemma
7.3), the boundary spectrum (Proposition 7.4) and the common spinor module of the two losses
(Proposition 7.6).

Lemma 7.3 is the statement that the stabilizer of the unit in the cone-preserving structure group
is the automorphism group. Proposition 7.4 is read off in the coordinates of the frame: the operator
`P(q^{1/2})` multiplies the diagonal entry `i` by `λ_i` and the edge entry `{i, j}` by
`√(λ_i λ_j)`. The condition number is `‖A‖ ‖A⁻¹‖` for the operator norm of the trace form.
Proposition 7.6 combines the dimension counts with the map `z ↦ [L_p, L_z]`, which carries the
action of the stabilizer of `p` on `J_{1/2}(p)` to its action on the complement in the derivations.
-/
import AlbertEdgeTransport.Peirce
import AlbertPairChannels.Polar
import AlbertPairChannels.Spectra
import AlbertPairChannels.FaceLadder
import AlbertPairChannels.FaceGroup

namespace AlbertEdgeTransport

open AlbertPairChannels
open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset AlbertPairChannels.J
open scoped RealInnerProductSpace

/-! ### Lemma 7.3 -/

/-- The loop `H_ijk = T_ij T_jk T_ik⁻¹` of invertible edge maps on one fiber. -/
noncomputable def loop {ι : Type*} (T : ι → ι → J ≃ₗ[ℝ] J) (i j k : ι) : J ≃ₗ[ℝ] J :=
  T i j * T j k * (T i k)⁻¹

/-- **Lemma 7.3.** If every edge map lies in `Str₊(J)`, so does every loop `H_ijk`, and `H_ijk`
lies in `F₄` if and only if it fixes the unit. -/
theorem holonomy_typing {ι : Type*} (T : ι → ι → J ≃ₗ[ℝ] J) (hT : ∀ i j, T i j ∈ StrP)
    (i j k : ι) : loop T i j k ∈ StrP ∧ (loop T i j k ∈ F4 ↔ loop T i j k 1 = 1) := by
  have h : loop T i j k ∈ StrP := mul_mem (mul_mem (hT i j) (hT j k)) (inv_mem (hT i k))
  exact ⟨h, fun h1 => F4.map_one ⟨_, h1⟩, fun h1 => Str.fix_one h.1 h1⟩

/-! ### Proposition 7.4 -/

section spectrum

variable {e : Fin 3 → J} (he : IsFrame e)

include he in
lemma comb_mem_Om {l : Fin 3 → ℝ} (hl : ∀ i, 0 < l i) : ∑ i, l i • e i ∈ Om := by
  obtain ⟨g, hg⟩ := he.exists_map_diag
  exact (mem_Om_of (hg l)).mpr hl

include he in
lemma sqrtJ_comb {l : Fin 3 → ℝ} (hl : ∀ i, 0 < l i) :
    sqrtJ (∑ i, l i • e i) = ∑ i, √(l i) • e i := by
  obtain ⟨g, hg⟩ := he.exists_map_diag
  refine sqrtJ_unique (comb_mem_Om he fun i => Real.sqrt_pos.mpr (hl i)) (F4.injective g ?_)
  rw [F4.map_mul, hg, hg, diag_mul_diag]
  congr 1
  funext i
  exact Real.mul_self_sqrt (hl i).le

lemma nrm_comb {g : F4} {l : Fin 3 → ℝ} (hg : g (∑ i, l i • e i) = diag l) :
    nrm (∑ i, l i • e i) = ∏ i, l i := by
  rw [← F4.nrm_map g, hg, nrm_diag]

/-- The condition number `‖A‖ ‖A⁻¹‖` of an invertible operator on `J`, in the operator norm of the
trace form. -/
noncomputable def condNum (A : J ≃ₗ[ℝ] J) : ℝ :=
  ‖toC A.toLinearMap‖ * ‖toC A⁻¹.toLinearMap‖

/-- An operator that multiplies the entries of `g x` by real numbers of absolute value at most `M`
has norm at most `M`. -/
lemma norm_le_of_scale {A : J →ₗ[ℝ] J} {g : F4} {a b : Fin 3 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ x k, (g (A x)).dg k = a k * (g x).dg k) (h2 : ∀ x k, (g (A x)).en k = b k • (g x).en k)
    (ha : ∀ k, |a k| ≤ M) (hb : ∀ k, |b k| ≤ M) : ‖toC A‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  rw [toC_apply, ← F4.norm_map g, ← F4.norm_map g x]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_coord, inner_coord,
    mul_add, mul_left_comm (M ^ 2)]
  have hsq : ∀ {t : ℝ}, |t| ≤ M → t ^ 2 ≤ M ^ 2 := fun h =>
    sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  refine add_le_add ((sum_le_sum fun k _ => ?_).trans (mul_sum _ _ _).ge)
    (mul_le_mul_of_nonneg_left ((sum_le_sum fun k _ => ?_).trans (mul_sum _ _ _).ge) two_pos.le)
  · rw [h1]
    nlinarith [hsq (ha k), mul_self_nonneg ((g x).dg k)]
  · rw [h2, inn_smul_left, inn_smul_right, ← mul_assoc, ← pow_two]
    exact mul_le_mul_of_nonneg_right (hsq (hb k)) (by rw [inn_self]; exact normSq_nonneg' _)

lemma le_norm_of_eigen {A : J →ₗ[ℝ] J} {x : J} (hx : x ≠ 0) {c : ℝ} (h : A x = c • x) :
    |c| ≤ ‖toC A‖ := by
  have h1 := (toC A).le_opNorm x
  rw [toC_apply, h, norm_smul, Real.norm_eq_abs] at h1
  exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hx)

/-- The operator `P(q^{1/2})` in the coordinates of the frame, for `q = Σ λ_i e_i`: it multiplies
the diagonal entry `k` by `λ_k` and the entry of the edge `{k + 1, k + 2}` by
`√(λ_{k+1} λ_{k+2})`. -/
lemma P_sqrt_coords {g : F4} {l : Fin 3 → ℝ} (hg : ∀ m : Fin 3 → ℝ, g (∑ i, m i • e i) = diag m)
    (hl : ∀ i, 0 < l i) (h : sqrtJ (∑ i, l i • e i) = ∑ i, √(l i) • e i) (x : J) (k : Fin 3) :
    (g (P (sqrtJ (∑ i, l i • e i)) x)).dg k = l k * (g x).dg k ∧
      (g (P (sqrtJ (∑ i, l i • e i)) x)).en k = √(l (k + 1) * l (k + 2)) • (g x).en k := by
  rw [h, ← F4.P_map, hg, dg_P_diag, en_P_diag, Real.sq_sqrt (hl k).le, Real.sqrt_mul (hl _).le]
  exact ⟨rfl, rfl⟩

lemma frame_coords {g : F4} (hg : ∀ m : Fin 3 → ℝ, g (∑ i, m i • e i) = diag m) (i : Fin 3) :
    g (e i) = E i := by
  have h := hg (Pi.single i 1)
  rwa [Fintype.sum_eq_single i (fun j hj => by rw [Pi.single_eq_of_ne hj, zero_smul]),
    Pi.single_eq_same, one_smul] at h

lemma comb_eq (l1 l2 ε : ℝ) : l1 • e 0 + l2 • e 1 + ε • e 2 = ∑ i, ![l1, l2, ε] i • e i := by
  simp [Fin.sum_univ_three]

open Polynomial in
include he in
/-- **Proposition 7.4**, the spectrum. Let `e` be a frame, `λ₁, λ₂, ε > 0` and
`q = λ₁ e₁ + λ₂ e₂ + ε e₃`. The characteristic polynomial of `P(q^{1/2})` on `J` has the roots
`λ₁`, `λ₂`, `√(λ₁λ₂)` eight times, `√(λ₁ε)` and `√(λ₂ε)` eight times each, and `ε`. The determinant
is `(λ₁ λ₂ ε)⁹ = N(q)⁹`. -/
theorem boundary_spectrum {l1 l2 ε : ℝ} (h1 : 0 < l1) (h2 : 0 < l2) (hε : 0 < ε) :
    let q := l1 • e 0 + l2 • e 1 + ε • e 2
    q ∈ Om ∧ (P (sqrtJ q)).charpoly =
        ((X - C l1) * (X - C l2) * (X - C √(l1 * l2)) ^ 8) *
          ((X - C √(l1 * ε)) ^ 8 * (X - C √(l2 * ε)) ^ 8) * (X - C ε) ∧
      LinearMap.det (P (sqrtJ q)) = (l1 * l2 * ε) ^ 9 ∧ nrm q = l1 * l2 * ε := by
  intro q
  have hl : ∀ i, 0 < ![l1, l2, ε] i := by intro i; fin_cases i <;> simpa
  have hq : q = ∑ i, ![l1, l2, ε] i • e i := comb_eq l1 l2 ε
  have hO : q ∈ Om := by rw [hq]; exact comb_mem_Om he hl
  obtain ⟨g, hg⟩ := he.exists_map_diag
  have hn : nrm q = l1 * l2 * ε := by
    rw [hq, nrm_comb (hg _)]; simp [Fin.prod_univ_three]
  refine ⟨hO, ?_, ?_, hn⟩
  · rw [hq, sqrtJ_comb he hl, charpoly_P he]
    simp only [Fin.prod_univ_three, Real.sq_sqrt (hl _).le, ← Real.sqrt_mul (hl _).le]
    simp only [Fin.isValue, zero_add, Fin.reduceAdd, Matrix.cons_val, mul_comm ε l1, mul_pow]
    generalize (X - C l1 : ℝ[X]) = a1
    generalize (X - C l2 : ℝ[X]) = a2
    generalize (X - C ε : ℝ[X]) = a3
    generalize (X - C √(l1 * l2) : ℝ[X]) ^ 8 = b1
    generalize (X - C √(l1 * ε) : ℝ[X]) ^ 8 = b2
    generalize (X - C √(l2 * ε) : ℝ[X]) ^ 8 = b3
    ring
  · rw [det_P, ← hn, show (18 : ℕ) = 2 * 9 by norm_num, pow_mul]
    congr 1
    have := nrm_P (sqrtJ q) 1
    rw [P_apply_one, sqrtJ_mul_self hO, nrm_one, mul_one] at this
    exact this.symm

/-- An element whose image under `g` has only the entry `k` lies in the edge `{k + 1, k + 2}`. -/
lemma mem_edge {g : F4} (hg : ∀ i, g (e i) = E i) {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) (x : J) : x ∈ Jh (e i) ⊓ Jh (e j) ↔
      (∀ l, (g x).dg l = 0) ∧ ∀ l, l ≠ k → (g x).en l = 0 := by
  rw [Submodule.mem_inf, mem_Jh_iff hg, mem_Jh_iff hg]
  constructor
  · rintro ⟨⟨h1, h2⟩, -, h3⟩
    refine ⟨h1, fun l hl => ?_⟩
    rcases third_index i j k l hij hki hkj hl with rfl | rfl
    · exact h2
    · exact h3
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2 i hki.symm⟩, h1, h2 j hkj.symm⟩

include he in
/-- **Proposition 7.4**, the blocks. With `q = λ₁ e₁ + λ₂ e₂ + ε e₃`, the operator `P(q^{1/2})` acts
on `e₁, e₂, e₃` by `λ₁, λ₂, ε` and on the edges `J₁₂, J₁₃, J₂₃` by `√(λ₁λ₂)`, `√(λ₁ε)`, `√(λ₂ε)`.
The eigenvalues that do not depend on `ε` fill `J₀(e₃) = ℝe₁ ⊕ ℝe₂ ⊕ J₁₂`, of dimension `10`; those
of order `ε^{1/2}` fill `J_{1/2}(e₃) = J₁₃ ⊕ J₂₃`, of dimension `16`; and `J₁(e₃) = ℝe₃`, of
dimension `1`, has the eigenvalue `ε`. -/
theorem boundary_blocks {l1 l2 ε : ℝ} (h1 : 0 < l1) (h2 : 0 < l2) (hε : 0 < ε) :
    let A := P (sqrtJ (l1 • e 0 + l2 • e 1 + ε • e 2))
    (A (e 0) = l1 • e 0 ∧ A (e 1) = l2 • e 1 ∧ A (e 2) = ε • e 2) ∧
    ((∀ x ∈ Jh (e 0) ⊓ Jh (e 1), A x = √(l1 * l2) • x) ∧
      (∀ x ∈ Jh (e 0) ⊓ Jh (e 2), A x = √(l1 * ε) • x) ∧
      ∀ x ∈ Jh (e 1) ⊓ Jh (e 2), A x = √(l2 * ε) • x) ∧
    (J0 (e 2) = Submodule.span ℝ {e 0} ⊔ Submodule.span ℝ {e 1} ⊔ Jh (e 0) ⊓ Jh (e 1) ∧
      Module.finrank ℝ (J0 (e 2)) = 10) ∧
    (Jh (e 2) = Jh (e 0) ⊓ Jh (e 2) ⊔ Jh (e 1) ⊓ Jh (e 2) ∧ Module.finrank ℝ (Jh (e 2)) = 16) ∧
    J1 (e 2) = Submodule.span ℝ {e 2} ∧ Module.finrank ℝ (J1 (e 2)) = 1 := by
  intro A
  have hl : ∀ i, 0 < ![l1, l2, ε] i := by intro i; fin_cases i <;> simpa
  obtain ⟨g, hg⟩ := he.exists_map_diag
  have hE := frame_coords hg
  have hA : ∀ x k, (g (A x)).dg k = ![l1, l2, ε] k * (g x).dg k ∧ (g (A x)).en k =
      √(![l1, l2, ε] (k + 1) * ![l1, l2, ε] (k + 2)) • (g x).en k := by
    intro x k
    have := P_sqrt_coords hg hl (sqrtJ_comb he hl) x k
    rwa [← comb_eq] at this
  have hdiag : ∀ i, A (e i) = ![l1, l2, ε] i • e i := fun i => by
    refine F4.injective g (J.ext (fun k => ?_) fun k => ?_)
    · rw [(hA _ k).1, F4.map_smul, J.dg_smul, hE, dg_E]
      split_ifs with h
      · rw [h]
      · rw [mul_zero, mul_zero]
    · rw [(hA _ k).2, F4.map_smul, J.en_smul, hE, en_E, smul_zero, smul_zero]
  have hedge : ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j → ∀ x ∈ Jh (e i) ⊓ Jh (e j),
      A x = √(![l1, l2, ε] (k + 1) * ![l1, l2, ε] (k + 2)) • x := fun i j k hij hki hkj x hx => by
    obtain ⟨h3, h4⟩ := (mem_edge hE hij hki hkj x).mp hx
    refine F4.injective g (J.ext (fun l => ?_) fun l => ?_)
    · rw [(hA _ l).1, F4.map_smul, J.dg_smul, h3, mul_zero, mul_zero]
    · rw [(hA _ l).2, F4.map_smul, J.en_smul]
      by_cases hlk : l = k
      · rw [hlk]
      · rw [h4 l hlk, smul_zero, smul_zero]
  have hmem0 : ∀ x, x ∈ J0 (e 2) ↔ (g x).dg 2 = 0 ∧ (g x).en 0 = 0 ∧ (g x).en 1 = 0 := fun x => by
    rw [← mem_J0_map g, hE, mem_J0_E]
  have hspan : ∀ i, ∀ x, x ∈ Submodule.span ℝ {e i} ↔ ∃ r : ℝ, r • e i = x :=
    fun i x => Submodule.mem_span_singleton
  have hp := finrank_peirce (he.prim 2)
  refine ⟨⟨hdiag 0, hdiag 1, hdiag 2⟩, ⟨?_, ?_, ?_⟩, ⟨?_, hp.1⟩, ⟨?_, hp.2.2⟩, ?_, ?_⟩
  · simpa using hedge 0 1 2 (by decide) (by decide) (by decide)
  · simpa [mul_comm] using hedge 0 2 1 (by decide) (by decide) (by decide)
  · simpa using hedge 1 2 0 (by decide) (by decide) (by decide)
  · refine le_antisymm (fun x hx => ?_) (sup_le (sup_le ?_ ?_) fun x hx => ?_)
    · obtain ⟨a1, a2, a3⟩ := (hmem0 x).mp hx
      have hx' : x = (g x).dg 0 • e 0 + (g x).dg 1 • e 1 + g⁻¹ (cell 2 ((g x).en 2)) := by
        refine F4.injective g (J.ext (fun k => ?_) fun k => ?_)
        · simp only [F4.map_add, F4.map_smul, hE, F4.apply_inv, J.dg_add, J.dg_smul, dg_E, dg_cell]
          fin_cases k <;> simp [a1]
        · simp only [F4.map_add, F4.map_smul, hE, F4.apply_inv, J.en_add, J.en_smul, en_E, en_cell]
          fin_cases k <;> simp [a2, a3]
      rw [hx']
      refine Submodule.add_mem_sup (Submodule.add_mem_sup ?_ ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · refine (mem_edge (k := 2) hE (by decide) (by decide) (by decide) _).mpr
          ⟨fun l => ?_, fun l hl => ?_⟩
        · rw [F4.apply_inv, dg_cell]
        · rw [F4.apply_inv, en_cell, ite_eq_right hl]
    · rw [Submodule.span_singleton_le_iff_mem, mem_J0]
      exact he.orth 2 0 (by decide)
    · rw [Submodule.span_singleton_le_iff_mem, mem_J0]
      exact he.orth 2 1 (by decide)
    · obtain ⟨h3, h4⟩ := (mem_edge (k := 2) hE (by decide) (by decide) (by decide) _).mp hx
      exact (hmem0 x).mpr ⟨h3 2, h4 0 (by decide), h4 1 (by decide)⟩
  · refine le_antisymm (fun x hx => ?_) (sup_le inf_le_right inf_le_right)
    obtain ⟨a1, a2⟩ := (mem_Jh_iff hE 2 x).mp hx
    have hx' : x = g⁻¹ (cell 1 ((g x).en 1)) + g⁻¹ (cell 0 ((g x).en 0)) := by
      refine F4.injective g (J.ext (fun k => ?_) fun k => ?_)
      · simp only [F4.map_add, F4.apply_inv, J.dg_add, dg_cell, a1, add_zero]
      · simp only [F4.map_add, F4.apply_inv, J.en_add, en_cell]
        fin_cases k <;> simp [a2]
    rw [hx']
    refine Submodule.add_mem_sup ?_ ?_
    · refine (mem_edge (k := 1) hE (by decide) (by decide) (by decide) _).mpr
        ⟨fun l => ?_, fun l hl => ?_⟩
      · rw [F4.apply_inv, dg_cell]
      · rw [F4.apply_inv, en_cell, ite_eq_right hl]
    · refine (mem_edge (k := 0) hE (by decide) (by decide) (by decide) _).mpr
        ⟨fun l => ?_, fun l hl => ?_⟩
      · rw [F4.apply_inv, dg_cell]
      · rw [F4.apply_inv, en_cell, ite_eq_right hl]
  · rw [J1_eq, J0_rankTwo (he.prim 2).compl, sub_sub_cancel]
  · rw [J1_eq, J0_rankTwo (he.prim 2).compl, sub_sub_cancel,
      finrank_span_singleton (he.prim 2).2.1]

include he in
/-- **Proposition 7.4**, the condition number: for `ε < min (λ₁, λ₂)` the condition number of
`P(q^{1/2})` is `max (λ₁, λ₂) / ε`. -/
theorem boundary_cond {l1 l2 ε : ℝ} (hε : 0 < ε) (h : ε < min l1 l2)
    (hq : l1 • e 0 + l2 • e 1 + ε • e 2 ∈ Om) :
    condNum (PsE _ hq) = max l1 l2 / ε := by
  obtain ⟨h1', h2'⟩ := lt_min_iff.mp h
  have h1 : 0 < l1 := hε.trans h1'
  have h2 : 0 < l2 := hε.trans h2'
  have hl : ∀ i, 0 < ![l1, l2, ε] i := by intro i; fin_cases i <;> simpa
  have hmax : 0 < max l1 l2 := lt_max_of_lt_left h1
  obtain ⟨g, hg⟩ := he.exists_map_diag
  have hE := frame_coords hg
  set q := l1 • e 0 + l2 • e 1 + ε • e 2 with hq'
  have hA : ∀ x k, (g (PsE q hq x)).dg k = ![l1, l2, ε] k * (g x).dg k ∧ (g (PsE q hq x)).en k =
      √(![l1, l2, ε] (k + 1) * ![l1, l2, ε] (k + 2)) • (g x).en k := by
    intro x k
    have := P_sqrt_coords hg hl (sqrtJ_comb he hl) x k
    rwa [← comb_eq, ← hq'] at this
  have hB : ∀ x k, (g ((PsE q hq)⁻¹ x)).dg k = (![l1, l2, ε] k)⁻¹ * (g x).dg k ∧
      (g ((PsE q hq)⁻¹ x)).en k =
        (√(![l1, l2, ε] (k + 1) * ![l1, l2, ε] (k + 2)))⁻¹ • (g x).en k := by
    intro x k
    have h3 := hA ((PsE q hq)⁻¹ x) k
    rw [show PsE q hq ((PsE q hq)⁻¹ x) = x from (PsE q hq).apply_symm_apply x] at h3
    rw [h3.1, h3.2, inv_mul_cancel_left₀ (hl k).ne', inv_smul_smul₀]
    · exact ⟨rfl, rfl⟩
    · exact (Real.sqrt_pos.mpr (mul_pos (hl _) (hl _))).ne'
  have hle : ∀ k, ![l1, l2, ε] k ≤ max l1 l2 := by
    intro k; fin_cases k
    · exact le_max_left _ _
    · exact le_max_right _ _
    · exact h1'.le.trans (le_max_left _ _)
  have hge : ∀ k, ε ≤ ![l1, l2, ε] k := by
    intro k; fin_cases k
    · exact h1'.le
    · exact h2'.le
    · exact le_rfl
  have hA1 : ‖toC (PsE q hq).toLinearMap‖ = max l1 l2 := by
    refine le_antisymm (norm_le_of_scale (g := g) hmax.le (fun x k => (hA x k).1)
      (fun x k => (hA x k).2) (fun k => ?_) fun k => ?_) ?_
    · rw [abs_of_pos (hl k)]; exact hle k
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_iff.mpr ⟨hmax.le, ?_⟩
      rw [pow_two]
      exact mul_le_mul (hle _) (hle _) (hl _).le hmax.le
    · have h3 := (boundary_blocks he h1 h2 hε).1
      refine max_le ?_ ?_
      · exact (le_abs_self _).trans (le_norm_of_eigen (he.prim 0).2.1 h3.1)
      · exact (le_abs_self _).trans (le_norm_of_eigen (he.prim 1).2.1 h3.2.1)
  have hB1 : ‖toC (PsE q hq)⁻¹.toLinearMap‖ = ε⁻¹ := by
    refine le_antisymm (norm_le_of_scale (g := g) (inv_pos.mpr hε).le (fun x k => (hB x k).1)
      (fun x k => (hB x k).2) (fun k => ?_) fun k => ?_) ?_
    · rw [abs_of_pos (inv_pos.mpr (hl k))]; exact inv_anti₀ hε (hge k)
    · rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      refine inv_anti₀ hε (Real.le_sqrt_of_sq_le ?_)
      rw [pow_two]
      exact mul_le_mul (hge _) (hge _) hε.le (hl _).le
    · refine (le_abs_self _).trans (le_norm_of_eigen (he.prim 2).2.1 ?_)
      have h3 := (boundary_blocks he h1 h2 hε).1.2.2
      change (PsE q hq).symm (e 2) = ε⁻¹ • e 2
      rw [LinearEquiv.symm_apply_eq, map_smul]
      change e 2 = ε⁻¹ • P (sqrtJ q) (e 2)
      rw [h3, inv_smul_smul₀ hε.ne']
  rw [condNum, hA1, hB1, div_eq_mul_inv]

end spectrum

/-- **Proposition 7.4**, the last statement: for the pair map `A(q, K) = P(q^{1/2}) P(K^{1/2})`,
`det A(q, K) = N(q)⁹ N(K)⁹ = e^{27 δ}` with `δ` the dilation of the pair. -/
theorem det_pair {q K : J} (hq : q ∈ Om) (hK : K ∈ Om) :
    LinearMap.det (P (sqrtJ q) * P (sqrtJ K)) = nrm q ^ 9 * nrm K ^ 9 ∧
      nrm q ^ 9 * nrm K ^ 9 = Real.exp (27 * dil q K) := by
  have h : ∀ {x : J}, x ∈ Om → LinearMap.det (P (sqrtJ x)) = nrm x ^ 9 := fun {x} hx => by
    have := nrm_P (sqrtJ x) 1
    rw [P_apply_one, sqrtJ_mul_self hx, nrm_one, mul_one] at this
    rw [det_P, this, ← pow_mul]
  refine ⟨by rw [Module.End.mul_eq_comp, LinearMap.det_comp, h hq, h hK], ?_⟩
  rw [dilation_split hq hK, show 27 * ((Real.log (nrm q) + Real.log (nrm K)) / 3) =
    ((9 : ℕ) : ℝ) * Real.log (nrm q) + ((9 : ℕ) : ℝ) * Real.log (nrm K) by push_cast; ring,
    Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (nrm_pos hq),
    Real.exp_log (nrm_pos hK)]

/-! ### Proposition 7.6 -/

/-- **Proposition 7.6.** Let `p` be a primitive idempotent, so that the complementary idempotent
`c = e - p` of rank two gives the face `J₁(c)`. The unital lift `B = J₁(c) ⊕ ℝp` has dimension
`11`, the derivations that vanish at `p` form a space of dimension `36` (it is `𝔰𝔬(9)`,
`AlbertPairChannels.face_so9`), and both complements have dimension `16 = 27 - 11 = 52 - 36`:
`J_{1/2}(p)` in `J` and `{[L_p, L_z] | z ∈ J_{1/2}(p)}` in the derivations. The map
`z ↦ [L_p, L_z]` is a linear isomorphism from the first to the second that carries the action of
the stabilizer of `p` in `F₄` and that of its Lie algebra on `J_{1/2}(p)` to their actions on the
derivations; and `J_{1/2}(p)` is irreducible (it is the spinor module,
`AlbertPairChannels.spinor_module`). -/
theorem common_spinor {p : J} (hp : IsPrimitive p) :
    (Module.finrank ℝ (liftB (1 - p)) = 11 ∧ Module.finrank ℝ J = 27 ∧
      IsCompl (liftB (1 - p)) (Jh p) ∧ Module.finrank ℝ (Jh p) = 27 - 11) ∧
    (Module.finrank ℝ (derStab p) = 36 ∧ Module.finrank ℝ DerJ = 52 ∧
      IsCompl (derStab p).toSubmodule (derHalf p) ∧ Module.finrank ℝ (derHalf p) = 52 - 36) ∧
    (∃ Φ : Jh p ≃ₗ[ℝ] derHalf p, (∀ z, (Φ z : DerJ) = brD p z) ∧
      (∀ g ∈ stF p, ∀ z : Jh p, ∃ h : g z ∈ Jh p, ∀ x,
        (Φ ⟨g z, h⟩ : DerJ).1 x = g ((Φ z : DerJ).1 (g⁻¹ x))) ∧
      ∀ D ∈ derStab p, ∀ z : Jh p, ∃ h : D.1 z ∈ Jh p, (Φ ⟨D.1 z, h⟩ : DerJ) = ⁅D, (Φ z : DerJ)⁆) ∧
    ∀ U ≤ Jh p, (∀ D ∈ derStab p, ∀ z ∈ U, D.1 z ∈ U) → U = ⊥ ∨ U = Jh p := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := der_split hp
  have hB : liftB (1 - p) = J0 p ⊔ Submodule.span ℝ {p} := by
    rw [liftB, J1_eq, sub_sub_cancel]
  have hcompl : IsCompl (liftB (1 - p)) (Jh p) := by
    rw [hB]
    constructor
    · rw [Submodule.disjoint_def]
      intro x h1 h2
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp h1
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have h3 : p * (y + r • p) = (1 / 2 : ℝ) • (y + r • p) := mem_Jh.mp h2
      rw [mul_add, mem_J0.mp hy, zero_add, mul_smul_comm, hp.1] at h3
      have h4 : (r / 2) • p = (1 / 2 : ℝ) • y := by
        have h5 := congrArg (fun x => x - (1 / 2 : ℝ) • (r • p)) h3
        rw [show (r / 2) • p = r • p - (1 / 2 : ℝ) • (r • p) by module, h5]
        module
      have h5 := congrArg (fun x => p * x) h4
      simp only [mul_smul_comm, mem_J0.mp hy, hp.1, smul_zero] at h5
      have hr : r = 0 := by
        have := (smul_eq_zero.mp h5).resolve_right hp.2.1
        linarith
      rw [hr, zero_div, zero_smul] at h4
      have hy0 := (smul_eq_zero.mp h4.symm).resolve_left (by norm_num)
      rw [hr, hy0, zero_smul, add_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      obtain ⟨h1, -, h3, h4⟩ := peirce_spectral hp.1 x
      rw [← h1, add_right_comm, add_comm (peirce1 p x)]
      refine Submodule.add_mem_sup (Submodule.add_mem_sup (mem_J0.mpr h4) ?_) (mem_Jh.mpr h3)
      rw [peirce1_eq hp]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  let φ : Jh p →ₗ[ℝ] derHalf p :=
    { toFun := fun z => ⟨brD p z, mem_derHalf.mpr ⟨z, z.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (Subtype.ext (map_add (br p) (x : J) y))
      map_smul' := fun r x => Subtype.ext (Subtype.ext (map_smul (br p) r (x : J))) }
  have hφ : Function.Bijective φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z hz
      exact Subtype.ext (s5 z z.2 (congrArg Subtype.val hz))
    · rintro ⟨D, hD⟩
      obtain ⟨z, hz, h⟩ := mem_derHalf.mp hD
      exact ⟨⟨z, hz⟩, Subtype.ext h⟩
  refine ⟨⟨(liftB_subalgebra hp.compl).1, finrank_J, hcompl, (finrank_peirce hp).2.2⟩,
    ⟨s2, s4, s1, s3⟩, ⟨LinearEquiv.ofBijective φ hφ, fun z => rfl, fun g hg z => ?_,
    fun D hD z => ?_⟩, (spinor_module hp).2.2⟩
  · refine ⟨(stF_mem hg).2.2 z z.2, fun x => ?_⟩
    have hp' : g p = p := hg
    change br p (g z) x = g (br p z (g⁻¹ x))
    rw [br_apply, br_apply, F4.map_sub, F4.map_mul, F4.map_mul, F4.map_mul, F4.map_mul,
      F4.apply_inv, hp']
  · obtain ⟨h1, h2⟩ := s6 D hD z z.2
    exact ⟨h1, h2.symm⟩

end AlbertEdgeTransport
