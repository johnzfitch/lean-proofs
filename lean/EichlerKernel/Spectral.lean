/-
The decreasing list of eigenvalues of a compact positive operator on a real Hilbert space.

The papers of the shadow series write `σ₀ ≥ σ₁ ≥ ⋯` for the eigenvalues of a kernel operator and
compare such lists by the min-max principle. This file provides the list (`EigenSeq`), its
existence for a compact positive operator of infinite rank (`exists_eigenSeq`), its limit `0`, its
uniqueness, and the two halves of the min-max principle in the form in which they are used later:
a family of `n + 1` test vectors bounds `σ n` from below, `n` linear conditions bound it from above.
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space

namespace EichlerKernel

open Filter Topology Finset
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `σ 0 ≥ σ 1 ≥ ⋯ > 0` is the list of positive eigenvalues of `T`, each repeated according to its
multiplicity, and `ψ n` are orthonormal eigenvectors. The last field says that nothing is left
out: on the orthogonal complement of `ψ 0, …, ψ (n-1)` the operator has norm at most `σ n`. -/
structure EigenSeq (T : H →L[ℝ] H) (σ : ℕ → ℝ) (ψ : ℕ → H) : Prop where
  orth : Orthonormal ℝ ψ
  eig : ∀ n, T (ψ n) = σ n • ψ n
  anti : Antitone σ
  pos : ∀ n, 0 < σ n
  norm_le : ∀ n u, (∀ i < n, ⟪ψ i, u⟫_ℝ = 0) → ‖T u‖ ≤ σ n * ‖u‖

/-! ### Existence -/

/-- The top eigenvalue of a compact positive operator that is not zero. -/
lemma exists_top_eigenvector [CompleteSpace H] {T : H →L[ℝ] H} (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hp : ∀ u, 0 ≤ ⟪T u, u⟫_ℝ) (h0 : T ≠ 0) :
    ∃ (l : ℝ) (w : H), 0 < l ∧ ‖w‖ = 1 ∧ T w = l • w ∧ ∀ u, ‖T u‖ ≤ l * ‖u‖ := by
  have hr := ContinuousLinearMap.spectralRadius_eq_nnnorm (T := T) hs.isSelfAdjoint
  have hn : (spectrum ℝ T).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [spectralRadius_eq_of_unital, h] at hr
    simp only [Set.mem_empty_iff_false, not_false_eq_true, iSup_neg, iSup_const, bot_eq_zero] at hr
    exact h0 (nnnorm_eq_zero.1 (by exact_mod_cast hr.symm))
  obtain ⟨m, hm, hm2⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty hn
  rw [hr] at hm2
  have hm3 : ‖m‖ = ‖T‖ := by
    have : ‖m‖₊ = ‖T‖₊ := by exact_mod_cast hm2
    simpa using congrArg NNReal.toReal this
  have hT : 0 < ‖T‖ := norm_pos_iff.2 h0
  have hm0 : m ≠ 0 := by rintro rfl; simp only [norm_zero] at hm3; exact hT.ne hm3
  obtain ⟨w, hw⟩ := ((hc.hasEigenvalue_iff_mem_spectrum hm0).2 hm).exists_hasEigenvector
  have hw1 : T w = m • w := hw.apply_eq_smul
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw.2
  have hm4 : 0 ≤ m := by
    have := hp w
    rw [hw1, real_inner_smul_left, real_inner_self_eq_norm_sq] at this
    exact nonneg_of_mul_nonneg_left this (by positivity)
  rw [Real.norm_of_nonneg hm4] at hm3
  refine ⟨m, ‖w‖⁻¹ • w, hm3 ▸ hT, ?_, ?_, fun u => hm3 ▸ T.le_opNorm u⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
  · rw [map_smul, hw1, smul_comm]

/-- One step of the construction: the top eigenvector on an orthogonal complement. -/
lemma exists_next [CompleteSpace H] {T : H →L[ℝ] H} (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hp : ∀ u, 0 ≤ ⟪T u, u⟫_ℝ) {n : ℕ} (v : Fin n → H)
    (hv : ∀ i, ∃ c : ℝ, T (v i) = c • v i) (hr : ∃ u, (∀ i, ⟪v i, u⟫_ℝ = 0) ∧ T u ≠ 0) :
    ∃ w : H, ‖w‖ = 1 ∧ (∀ i, ⟪v i, w⟫_ℝ = 0) ∧ ∃ l : ℝ, 0 < l ∧ T w = l • w ∧
      ∀ u, (∀ i, ⟪v i, u⟫_ℝ = 0) → ‖T u‖ ≤ l * ‖u‖ := by
  set V : Submodule ℝ H := (Submodule.span ℝ (Set.range v))ᗮ with hV
  have mem : ∀ u, u ∈ V ↔ ∀ i, ⟪v i, u⟫_ℝ = 0 := by
    intro u
    rw [hV, Submodule.mem_orthogonal]
    refine ⟨fun h i => h _ (Submodule.subset_span ⟨i, rfl⟩), fun h x hx => ?_⟩
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
    | zero => simp
    | add x y _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul a x _ h1 => rw [real_inner_smul_left, h1, mul_zero]
  have hinv : ∀ u ∈ V, T u ∈ V := by
    intro u hu
    rw [mem] at hu ⊢
    intro i
    obtain ⟨c, hc⟩ := hv i
    have := hs (v i) u
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [← this, hc, real_inner_smul_left, hu, mul_zero]
  set S : V →L[ℝ] V := T.restrict hinv with hS
  have hSv : ∀ u : V, ((S u : V) : H) = T u := fun u => rfl
  have hSc : IsCompactOperator S := hc.restrict' hinv
  have hSs : S.IsSymmetric := hs.restrict_invariant hinv
  have hSp : ∀ u, 0 ≤ ⟪S u, u⟫_ℝ := fun u => by
    rw [Submodule.coe_inner, hSv]; exact hp u
  have hS0 : S ≠ 0 := by
    obtain ⟨u, hu, hu2⟩ := hr
    intro h
    apply hu2
    have := hSv ⟨u, (mem u).2 hu⟩
    rw [h] at this
    simpa using this.symm
  obtain ⟨l, w, hl, hw, hw2, hle⟩ := exists_top_eigenvector hSc hSs hSp hS0
  refine ⟨w, by simpa using hw, (mem w).1 w.2, l, hl, ?_, fun u hu => ?_⟩
  · rw [← hSv, hw2]; rfl
  · exact hle ⟨u, (mem u).2 hu⟩

/-- A sequence defined from all its earlier values. -/
noncomputable def recSeq (F : (n : ℕ) → (Fin n → H) → H) : ℕ → H
  | n => F n fun i => recSeq F i
termination_by n => n
decreasing_by exact i.2

/-- **The list of eigenvalues.** A compact positive operator whose image is not finite-dimensional
(on every complement of finitely many vectors it is not zero) has a list `σ 0 ≥ σ 1 ≥ ⋯ > 0` of
eigenvalues with orthonormal eigenvectors that exhausts it. -/
theorem exists_eigenSeq [CompleteSpace H] {T : H →L[ℝ] H} (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hp : ∀ u, 0 ≤ ⟪T u, u⟫_ℝ)
    (hr : ∀ (n : ℕ) (v : Fin n → H), ∃ u, (∀ i, ⟪v i, u⟫_ℝ = 0) ∧ T u ≠ 0) :
    ∃ σ ψ, EigenSeq T σ ψ := by
  classical
  let P (n : ℕ) (v : Fin n → H) (w : H) : Prop := ‖w‖ = 1 ∧ (∀ i, ⟪v i, w⟫_ℝ = 0) ∧
    ∃ l : ℝ, 0 < l ∧ T w = l • w ∧ ∀ u, (∀ i, ⟪v i, u⟫_ℝ = 0) → ‖T u‖ ≤ l * ‖u‖
  let F : (n : ℕ) → (Fin n → H) → H := fun n v => if h : ∃ w, P n v w then h.choose else 0
  set ψ := recSeq F with hψ
  have key : ∀ n, P n (fun i => ψ i) (ψ n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h : ∃ w, P n (fun i => ψ i) w := exists_next hc hs hp _
        (fun i => let ⟨_, _, l, _, h, _⟩ := ih i i.2; ⟨l, h⟩) (hr n _)
      have e : ψ n = F n fun i => ψ i := by rw [hψ]; exact recSeq.eq_1 F n
      have e2 : F n (fun i => ψ i) = h.choose := dite_eq_left h
      rw [e, e2]
      exact h.choose_spec
  choose σ hσ using fun n => (key n).2.2
  refine ⟨σ, ψ, ⟨?_, ?_⟩, fun n => (hσ n).2.1, ?_, fun n => (hσ n).1,
    fun n u hu => (hσ n).2.2 u fun i => hu i i.2⟩
  · exact fun n => (key n).1
  · intro m n hmn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact (key n).2.1 ⟨m, h⟩
    · rw [real_inner_comm]; exact (key m).2.1 ⟨n, h⟩
  · refine antitone_nat_of_succ_le fun n => ?_
    have h1 := (hσ n).2.2 (ψ (n + 1)) fun i => (key (n + 1)).2.1 ⟨i, i.2.trans (Nat.lt_succ_self n)⟩
    rw [(hσ (n + 1)).2.1, norm_smul, (key (n + 1)).1, mul_one, mul_one,
      Real.norm_of_nonneg (hσ (n + 1)).1.le] at h1
    exact h1

namespace EigenSeq

variable {T : H →L[ℝ] H} {σ : ℕ → ℝ} {ψ : ℕ → H}

lemma inner_self (h : EigenSeq T σ ψ) (n : ℕ) : ⟪ψ n, ψ n⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, h.orth.1 n, one_pow]

lemma inner_ne (h : EigenSeq T σ ψ) {m n : ℕ} (hmn : m ≠ n) : ⟪ψ m, ψ n⟫_ℝ = 0 := h.orth.2 hmn

lemma inner_eq (h : EigenSeq T σ ψ) (m n : ℕ) : ⟪ψ m, ψ n⟫_ℝ = if m = n then 1 else 0 := by
  split_ifs with e
  · rw [e, h.inner_self]
  · exact h.inner_ne e

/-- The quadratic form on the complement of the first `n` eigenvectors. -/
lemma inner_le (h : EigenSeq T σ ψ) {n : ℕ} {u : H} (hu : ∀ i < n, ⟪ψ i, u⟫_ℝ = 0) :
    ⟪T u, u⟫_ℝ ≤ σ n * ‖u‖ ^ 2 := by
  refine (real_inner_le_norm _ _).trans ?_
  have := mul_le_mul_of_nonneg_right (h.norm_le n u hu) (norm_nonneg u)
  nlinarith

/-- The eigenvalues of a compact operator tend to `0`. -/
theorem tendsto (h : EigenSeq T σ ψ) (hc : IsCompactOperator T) : Tendsto σ atTop (𝓝 0) := by
  have hb : BddBelow (Set.range σ) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (h.pos n).le⟩
  have hl := tendsto_atTop_ciInf h.anti hb
  set c := ⨅ n, σ n
  have hc0 : 0 ≤ c := le_ciInf fun n => (h.pos n).le
  have hcn : ∀ n, c ≤ σ n := fun n => ciInf_le hb n
  rcases hc0.eq_or_lt with e | hcpos
  · rwa [← e] at hl
  exfalso
  obtain ⟨K, hK, hK2⟩ := hc.image_closedBall_subset_compact (r := 1)
  have hmem : ∀ n, T (ψ n) ∈ K := fun n =>
    hK2 ⟨ψ n, by rw [mem_closedBall_zero_iff, h.orth.1 n], rfl⟩
  obtain ⟨x, _, φ, hφ, hx⟩ := hK.tendsto_subseq hmem
  have hC := hx.cauchySeq
  rw [Metric.cauchySeq_iff'] at hC
  obtain ⟨N, hN⟩ := hC c hcpos
  have h1 := hN (N + 1) (Nat.le_succ N)
  have hne : φ (N + 1) ≠ φ N := (hφ (Nat.lt_succ_self N)).ne'
  simp only [Function.comp_apply] at h1
  rw [dist_eq_norm, h.eig, h.eig] at h1
  have h2 : ‖σ (φ (N + 1)) • ψ (φ (N + 1)) - σ (φ N) • ψ (φ N)‖ ^ 2 =
      σ (φ (N + 1)) ^ 2 + σ (φ N) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, h.inner_ne hne,
      norm_smul, norm_smul, h.orth.1, h.orth.1]
    simp
  have h3 := hcn (φ (N + 1))
  have h4 := hcn (φ N)
  have h5 := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
  rw [h2] at h5
  nlinarith

/-- If `T` is injective, only `0` is orthogonal to all eigenvectors. -/
lemma eq_zero (h : EigenSeq T σ ψ) (hc : IsCompactOperator T) (hi : ∀ u, T u = 0 → u = 0) {u : H}
    (hu : ∀ n, ⟪ψ n, u⟫_ℝ = 0) : u = 0 := by
  apply hi
  have h1 : Tendsto (fun n => σ n * ‖u‖) atTop (𝓝 (0 * ‖u‖)) := (h.tendsto hc).mul_const _
  have h2 : ‖T u‖ ≤ 0 * ‖u‖ := ge_of_tendsto h1 (Eventually.of_forall fun n =>
    h.norm_le n u fun i _ => hu i)
  rw [zero_mul] at h2
  exact norm_le_zero_iff.1 h2

/-- The eigenvectors of an injective compact operator form an orthonormal basis. -/
noncomputable def basis [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hi : ∀ u, T u = 0 → u = 0) : HilbertBasis ℕ ℝ H :=
  HilbertBasis.mkOfOrthogonalEqBot h.orth <| by
    rw [Submodule.eq_bot_iff]
    intro u hu
    refine h.eq_zero hc hi fun n => ?_
    exact (Submodule.mem_orthogonal _ _).1 hu _ (Submodule.subset_span ⟨n, rfl⟩)

@[simp] lemma basis_apply [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hi : ∀ u, T u = 0 → u = 0) (n : ℕ) : h.basis hc hi n = ψ n := by
  simp [basis]

/-! ### Finite combinations of eigenvectors -/

lemma inner_sum (_ : EigenSeq T σ ψ) {n : ℕ} (x : Fin n → ℝ) (u : H) :
    ⟪∑ i, x i • ψ i, u⟫_ℝ = ∑ i, x i * ⟪ψ i, u⟫_ℝ := by
  rw [_root_.sum_inner]; simp [real_inner_smul_left]

lemma norm_sum_sq (h : EigenSeq T σ ψ) {n : ℕ} (x : Fin n → ℝ) :
    ‖∑ i, x i • ψ i‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, h.inner_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_comm, h.inner_sum]
  simp only [h.inner_eq, Fin.val_inj, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  ring

lemma map_sum (h : EigenSeq T σ ψ) {n : ℕ} (x : Fin n → ℝ) :
    T (∑ i, x i • ψ i) = ∑ i : Fin n, (σ i * x i) • ψ i := by
  rw [_root_.map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, h.eig, smul_smul, mul_comm]

lemma inner_map_sum (h : EigenSeq T σ ψ) {n : ℕ} (x : Fin n → ℝ) :
    ⟪T (∑ i, x i • ψ i), ∑ i, x i • ψ i⟫_ℝ = ∑ i : Fin n, σ i * x i ^ 2 := by
  rw [h.map_sum, h.inner_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_comm, h.inner_sum]
  simp only [h.inner_eq, Fin.val_inj, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  ring

/-- On the span of `ψ 0, …, ψ n` the quadratic form is at least `σ n ‖u‖²`. -/
lemma le_inner_map_sum (h : EigenSeq T σ ψ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    σ n * ‖∑ i, x i • ψ i‖ ^ 2 ≤ ⟪T (∑ i, x i • ψ i), ∑ i, x i • ψ i⟫_ℝ := by
  rw [h.inner_map_sum, h.norm_sum_sq, mul_sum]
  exact sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (h.anti (Nat.lt_succ_iff.1 i.2)) (sq_nonneg _)

lemma sum_ne_zero (h : EigenSeq T σ ψ) {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∑ i, x i • ψ i ≠ 0 := by
  intro e
  apply hx
  have := h.norm_sum_sq x
  rw [e, norm_zero, zero_pow two_ne_zero, eq_comm,
    sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at this
  funext i
  exact pow_eq_zero_iff two_ne_zero |>.1 (this i (mem_univ i))

end EigenSeq

/-! ### The min-max principle -/

/-- `m` linear conditions on more than `m` numbers have a solution that is not zero. -/
lemma exists_ne_zero_of_linear {n m : ℕ} (hnm : m < n) (A : Fin m → Fin n → ℝ) :
    ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i, ∑ j, x j * A i j = 0 := by
  have h := LinearMap.ker_ne_bot_of_finrank_lt (K := ℝ) (f := Matrix.mulVecLin (Matrix.of A))
    (by simpa using hnm)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 h
  refine ⟨x, hx0, fun i => ?_⟩
  have := congrFun (LinearMap.mem_ker.1 hx) i
  simpa [Matrix.mulVec, dotProduct, mul_comm] using this

namespace EigenSeq

variable {T : H →L[ℝ] H} {σ : ℕ → ℝ} {ψ : ℕ → H}

/-- Among the combinations of `n + 1` vectors there is one, with coefficients not all zero, that
is orthogonal to `ψ 0, …, ψ (n-1)`. -/
lemma exists_combination (_ : EigenSeq T σ ψ) {n : ℕ} (w : Fin (n + 1) → H) :
    ∃ x : Fin (n + 1) → ℝ, x ≠ 0 ∧ ∀ i < n, ⟪ψ i, ∑ j, x j • w j⟫_ℝ = 0 := by
  obtain ⟨x, hx, h⟩ := exists_ne_zero_of_linear (Nat.lt_succ_self n)
    (fun (i : Fin n) j => ⟪ψ i, w j⟫_ℝ)
  refine ⟨x, hx, fun i hi => ?_⟩
  rw [_root_.inner_sum]
  simpa [real_inner_smul_right] using h ⟨i, hi⟩

/-- **Min-max, lower half.** If the quadratic form is at least `c ‖u‖²` on the combinations of
`n + 1` independent vectors, then `c ≤ σ n`. -/
theorem le_of_family (h : EigenSeq T σ ψ) {n : ℕ} {c : ℝ} (w : Fin (n + 1) → H)
    (hw : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → ∑ i, x i • w i ≠ 0 ∧
      c * ‖∑ i, x i • w i‖ ^ 2 ≤ ⟪T (∑ i, x i • w i), ∑ i, x i • w i⟫_ℝ) : c ≤ σ n := by
  obtain ⟨x, hx, hx2⟩ := h.exists_combination w
  obtain ⟨h1, h2⟩ := hw x hx
  exact le_of_mul_le_mul_right (h2.trans (h.inner_le hx2)) (by positivity)

/-- **Min-max, lower half, strict form.** -/
theorem lt_of_family (h : EigenSeq T σ ψ) {n : ℕ} {c : ℝ} (w : Fin (n + 1) → H)
    (hw : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 →
      c * ‖∑ i, x i • w i‖ ^ 2 < ⟪T (∑ i, x i • w i), ∑ i, x i • w i⟫_ℝ) : c < σ n := by
  obtain ⟨x, hx, hx2⟩ := h.exists_combination w
  exact lt_of_mul_lt_mul_right ((hw x hx).trans_le (h.inner_le hx2)) (by positivity)

/-- If `σ (n+1) < σ n`, the maximum of the quadratic form on the complement of the first `n`
eigenvectors is reached only at multiples of `ψ n`. -/
lemma eq_smul_of_inner_eq (h : EigenSeq T σ ψ) (hs : T.IsSymmetric) {n : ℕ}
    (hn : σ (n + 1) < σ n) {u : H} (hu : ∀ i < n, ⟪ψ i, u⟫_ℝ = 0)
    (h2 : σ n * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ) : u = ⟪ψ n, u⟫_ℝ • ψ n := by
  set c := ⟪ψ n, u⟫_ℝ with hc
  set r := u - c • ψ n with hr
  have hru : u = c • ψ n + r := by rw [hr]; abel
  have hrn : ⟪ψ n, r⟫_ℝ = 0 := by
    rw [hr, inner_sub_right, real_inner_smul_right, h.inner_self, mul_one, ← hc, sub_self]
  have hri : ∀ i < n + 1, ⟪ψ i, r⟫_ℝ = 0 := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [hr, inner_sub_right, hu i hi, real_inner_smul_right, h.inner_ne hi.ne]; simp
    · exact hrn
  have hTr : ⟪T r, ψ n⟫_ℝ = 0 := by
    have := hs r (ψ n)
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [this, h.eig, real_inner_smul_right, real_inner_comm, hrn, mul_zero]
  have e1 : ‖u‖ ^ 2 = c ^ 2 + ‖r‖ ^ 2 := by
    rw [hru, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      h.inner_self, hrn, real_inner_comm, hrn, real_inner_self_eq_norm_sq]
    ring
  have e2 : ⟪T u, u⟫_ℝ = σ n * c ^ 2 + ⟪T r, r⟫_ℝ := by
    rw [hru, map_add, map_smul, h.eig, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, hTr, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, h.inner_self, hrn]
    ring
  have e3 := h.inner_le hri
  rw [e1, e2] at h2
  have e4 : ‖r‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖r‖]
  have e5 : r = 0 := by
    have := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm e4 (sq_nonneg _))
    exact norm_eq_zero.1 this
  rw [hru, e5, add_zero]

/-- **Min-max, equality case.** If no combination of the family is a multiple of `ψ n`, the
inequality `c ≤ σ n` is strict. -/
theorem lt_of_family_of_ne (h : EigenSeq T σ ψ) (hs : T.IsSymmetric) {n : ℕ}
    (hn : σ (n + 1) < σ n) {c : ℝ} (w : Fin (n + 1) → H)
    (hw : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 →
      c * ‖∑ i, x i • w i‖ ^ 2 ≤ ⟪T (∑ i, x i • w i), ∑ i, x i • w i⟫_ℝ)
    (hne : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → ∀ r : ℝ, ∑ i, x i • w i ≠ r • ψ n) : c < σ n := by
  obtain ⟨x, hx, hx2⟩ := h.exists_combination w
  by_contra! hc
  exact hne x hx _ (h.eq_smul_of_inner_eq hs hn hx2
    ((mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (hw x hx)))

/-- **Min-max, upper half.** If the quadratic form is at most `c ‖u‖²` for all `u` that satisfy
`n` linear conditions, then `σ n ≤ c`. -/
theorem le_of_conditions (h : EigenSeq T σ ψ) {n : ℕ} {c : ℝ} (g : Fin n → H)
    (hg : ∀ u, (∀ i, ⟪g i, u⟫_ℝ = 0) → ⟪T u, u⟫_ℝ ≤ c * ‖u‖ ^ 2) : σ n ≤ c := by
  obtain ⟨x, hx, h1⟩ := exists_ne_zero_of_linear (Nat.lt_succ_self n)
    (fun (i : Fin n) (j : Fin (n + 1)) => ⟪g i, ψ j⟫_ℝ)
  have h2 := hg (∑ j, x j • ψ j) fun i => by
    rw [_root_.inner_sum]; simpa [real_inner_smul_right] using h1 i
  have h3 := norm_pos_iff.2 (h.sum_ne_zero hx)
  exact le_of_mul_le_mul_right ((h.le_inner_map_sum x).trans h2) (by positivity)

/-- The list of eigenvalues is determined by the operator. -/
theorem unique {σ' : ℕ → ℝ} {ψ' : ℕ → H} (h : EigenSeq T σ ψ) (h' : EigenSeq T σ' ψ') :
    σ = σ' := by
  have key : ∀ {σ σ' : ℕ → ℝ} {ψ ψ' : ℕ → H}, EigenSeq T σ ψ → EigenSeq T σ' ψ' →
      ∀ n, σ n ≤ σ' n := fun h h' n =>
    h'.le_of_family (fun i : Fin (n + 1) => _) fun x hx => ⟨h.sum_ne_zero hx, h.le_inner_map_sum x⟩
  exact funext fun n => le_antisymm (key h h' n) (key h' h n)

/-- Every eigenvalue that is not zero occurs in the list. -/
theorem exists_eq (h : EigenSeq T σ ψ) (hc : IsCompactOperator T) (hs : T.IsSymmetric) {l : ℝ}
    (hl : l ≠ 0) {u : H} (hu : u ≠ 0) (he : T u = l • u) : ∃ n, l = σ n := by
  by_contra! hne
  have h0 : ∀ n, ⟪ψ n, u⟫_ℝ = 0 := by
    intro n
    have h1 := hs (ψ n) u
    simp only [ContinuousLinearMap.coe_coe] at h1
    rw [h.eig, he, real_inner_smul_left, real_inner_smul_right] at h1
    have : (l - σ n) * ⟪ψ n, u⟫_ℝ = 0 := by rw [sub_mul, h1, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (hne n))
  have h1 : Tendsto (fun n => σ n * ‖u‖) atTop (𝓝 (0 * ‖u‖)) := (h.tendsto hc).mul_const _
  have h2 : ‖T u‖ ≤ 0 * ‖u‖ := ge_of_tendsto h1 (Eventually.of_forall fun n =>
    h.norm_le n u fun i _ => h0 i)
  rw [zero_mul, he, norm_smul] at h2
  have : 0 < ‖l‖ * ‖u‖ := mul_pos (norm_pos_iff.2 hl) (norm_pos_iff.2 hu)
  linarith

/-- If the list is strictly decreasing, every eigenspace is a line. -/
theorem eq_smul_of_eigen (h : EigenSeq T σ ψ) (hs : T.IsSymmetric) (ha : StrictAnti σ) {n : ℕ}
    {u : H} (he : T u = σ n • u) : u = ⟪ψ n, u⟫_ℝ • ψ n := by
  refine h.eq_smul_of_inner_eq hs (ha (Nat.lt_succ_self n)) (fun i hi => ?_) ?_
  · have h1 := hs (ψ i) u
    simp only [ContinuousLinearMap.coe_coe] at h1
    rw [h.eig, he, real_inner_smul_left, real_inner_smul_right] at h1
    have : (σ i - σ n) * ⟪ψ i, u⟫_ℝ = 0 := by rw [sub_mul, h1, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (ha hi).ne')
  · rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq]

end EigenSeq

end EichlerKernel
