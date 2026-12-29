/-
The Tikhonov (Wiener) filter `T (T + λ)⁻¹` of a kernel operator.

For a compact injective symmetric operator with the list of eigenvalues `σ_0 > σ_1 > ⋯ > 0`: the
filter multiplies the mode `ψ_n` by `F_n = σ_n / (σ_n + λ)`, its norm is `F_0`, a unit vector `φ`
is kept with the fidelity `F(φ) = ∑ F_n ⟨φ, ψ_n⟩²`, and `F(φ) ≤ F_0` with equality only for
`φ = ±ψ_0`. This is part (a) of the fidelity hierarchy theorem ("Every Context", Theorem 5.9),
Remark 4.2 of "Shadow Tokens: proofs" and Theorem 3.1(e) of "Scoped Spectral Memory". The file also
has Theorem 3.1(c) and the tail bound in Theorem 5.1(c) of "Shadow Tokens: proofs", in terms of the
reproducing kernel norm `‖g‖² = ∑ ⟨g, ψ_n⟩² / σ_n`.
-/
import EichlerKernel.Limits

namespace EichlerKernel

open MeasureTheory Filter Topology Function Finset
open scoped InnerProductSpace

/-- The filter `T (T + λ)⁻¹`. The inverse is a true inverse for a positive compact operator and
`λ > 0` (`EigenSeq.isUnit_add`). -/
noncomputable def filterOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (lam : ℝ) : H →L[ℝ] H :=
  T * Ring.inverse (T + lam • (1 : H →L[ℝ] H))

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H →L[ℝ] H} {σ : ℕ → ℝ}
  {ψ : ℕ → H} {lam : ℝ}

/-- `∑ ⟨ψ_n, u⟩ ⟨ψ_n, v⟩ = ⟨u, v⟩`. -/
lemma EigenSeq.hasSum_inner_mul [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hi : ∀ u, T u = 0 → u = 0) (u v : H) :
    HasSum (fun n => ⟪ψ n, u⟫_ℝ * ⟪ψ n, v⟫_ℝ) ⟪u, v⟫_ℝ := by
  have := (h.basis hc hi).hasSum_inner_mul_inner u v
  simp only [EigenSeq.basis_apply] at this
  simpa only [real_inner_comm] using this

lemma EigenSeq.hasSum_inner_sq [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hi : ∀ u, T u = 0 → u = 0) (u : H) : HasSum (fun n => ⟪ψ n, u⟫_ℝ ^ 2) (‖u‖ ^ 2) := by
  have := h.hasSum_inner_mul hc hi u u
  rw [real_inner_self_eq_norm_sq] at this
  simpa only [sq] using this

lemma EigenSeq.inner_apply (h : EigenSeq T σ ψ) (hs : T.IsSymmetric) (n : ℕ) (u : H) :
    ⟪ψ n, T u⟫_ℝ = σ n * ⟪ψ n, u⟫_ℝ := by
  have := hs (ψ n) u
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [← this, h.eig, real_inner_smul_left]

/-- `⟨T u, u⟩ = ∑ σ_n ⟨ψ_n, u⟩²`. -/
theorem EigenSeq.hasSum_form [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hi : ∀ u, T u = 0 → u = 0) (u : H) :
    HasSum (fun n => σ n * ⟪ψ n, u⟫_ℝ ^ 2) ⟪T u, u⟫_ℝ := by
  have := h.hasSum_inner_mul hc hi (T u) u
  simp only [h.inner_apply hs] at this
  refine this.congr_fun fun n => ?_
  ring

/-- `T + λ` is invertible for `λ > 0`. -/
theorem EigenSeq.isUnit_add [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hl : 0 < lam) : IsUnit (T + lam • (1 : H →L[ℝ] H)) := by
  have h1 : -lam ∉ spectrum ℝ T := by
    intro hm
    obtain ⟨w, hw⟩ := ((hc.hasEigenvalue_iff_mem_spectrum
      (neg_ne_zero.2 hl.ne')).2 hm).exists_hasEigenvector
    obtain ⟨n, hn⟩ := h.exists_eq hc hs (neg_ne_zero.2 hl.ne') hw.2 hw.apply_eq_smul
    have := h.pos n
    linarith
  rw [spectrum.notMem_iff] at h1
  have h2 := h1.neg
  rwa [neg_sub, map_neg, sub_neg_eq_add, Algebra.algebraMap_eq_smul_one] at h2

/-- The filter inverts `T + λ` and applies `T`. -/
lemma filterOp_add_apply (hu : IsUnit (T + lam • (1 : H →L[ℝ] H))) (v : H) :
    filterOp T lam (T v + lam • v) = T v := by
  have h1 : filterOp T lam * (T + lam • (1 : H →L[ℝ] H)) = T := by
    rw [filterOp, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
  have h2 := DFunLike.congr_fun h1 v
  simpa using h2

/-- **The filter multiplies the `n`-th mode by `F_n`.** -/
theorem EigenSeq.filterOp_apply [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hl : 0 < lam) (n : ℕ) :
    filterOp T lam (ψ n) = fid (σ n) lam • ψ n := by
  have h1 := filterOp_add_apply (h.isUnit_add hc hs hl) (ψ n)
  have h2 : 0 < σ n + lam := add_pos (h.pos n) hl
  rw [h.eig, ← add_smul, map_smul] at h1
  have h3 := congrArg (fun v => (σ n + lam)⁻¹ • v) h1
  simp only [smul_smul] at h3
  rw [inv_mul_cancel₀ h2.ne', one_smul] at h3
  rw [h3, fid]; congr 1; ring

/-- Every vector is `T v + λ v` for some `v`. -/
lemma exists_eq_add [CompleteSpace H] (hu : IsUnit (T + lam • (1 : H →L[ℝ] H))) (u : H) :
    ∃ v, u = T v + lam • v := by
  refine ⟨Ring.inverse (T + lam • (1 : H →L[ℝ] H)) u, ?_⟩
  have h1 := DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) u
  simpa using h1.symm

lemma EigenSeq.inner_filterOp [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hl : 0 < lam) (n : ℕ) (u : H) :
    ⟪ψ n, filterOp T lam u⟫_ℝ = fid (σ n) lam * ⟪ψ n, u⟫_ℝ := by
  have hu := h.isUnit_add hc hs hl
  obtain ⟨v, rfl⟩ := exists_eq_add hu u
  have h2 : σ n + lam ≠ 0 := (add_pos (h.pos n) hl).ne'
  rw [filterOp_add_apply hu, inner_add_right, real_inner_smul_right, h.inner_apply hs, fid]
  field_simp

/-- The fidelity `F(φ) = ∑ F_n ⟨ψ_n, φ⟩²` of a vector `φ`. -/
noncomputable def fidelity (σ : ℕ → ℝ) (ψ : ℕ → H) (lam : ℝ) (φ : H) : ℝ :=
  ∑' n, fid (σ n) lam * ⟪ψ n, φ⟫_ℝ ^ 2

lemma EigenSeq.hasSum_fidelity [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hi : ∀ u, T u = 0 → u = 0) (hl : 0 < lam) (φ : H) :
    HasSum (fun n => fid (σ n) lam * ⟪ψ n, φ⟫_ℝ ^ 2) ⟪filterOp T lam φ, φ⟫_ℝ := by
  have := h.hasSum_inner_mul hc hi (filterOp T lam φ) φ
  simp only [h.inner_filterOp hc hs hl] at this
  refine this.congr_fun fun n => ?_
  ring

/-- The fidelity is the quadratic form of the filter. -/
theorem EigenSeq.fidelity_eq [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hi : ∀ u, T u = 0 → u = 0) (hl : 0 < lam) (φ : H) :
    fidelity σ ψ lam φ = ⟪filterOp T lam φ, φ⟫_ℝ := (h.hasSum_fidelity hc hs hi hl φ).tsum_eq

/-- The fidelity of the `n`-th mode is `F_n`. -/
theorem EigenSeq.fidelity_mode (h : EigenSeq T σ ψ) (n : ℕ) :
    fidelity σ ψ lam (ψ n) = fid (σ n) lam := by
  rw [fidelity, tsum_eq_single n]
  · rw [h.inner_self]; ring
  · intro m hm
    rw [h.inner_ne hm]; ring

/-- **Identity is preserved best.** `F(φ) ≤ F_0` for every unit vector. -/
theorem EigenSeq.fidelity_le [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hi : ∀ u, T u = 0 → u = 0) (hl : 0 < lam) {φ : H} (hφ : ‖φ‖ = 1) :
    fidelity σ ψ lam φ ≤ fid (σ 0) lam := by
  have h1 := (h.hasSum_inner_sq hc hi φ).mul_left (fid (σ 0) lam)
  rw [hφ, one_pow, mul_one] at h1
  rw [h.fidelity_eq hc hs hi hl]
  exact hasSum_le (fun n => mul_le_mul_of_nonneg_right
    (fid_le_fid hl (h.pos n).le (h.anti (Nat.zero_le n))) (sq_nonneg _))
    (h.hasSum_fidelity hc hs hi hl φ) h1

/-- **The equality case**: `F(φ) = F_0` for a unit vector only if `φ = ψ_0` or `φ = -ψ_0`. -/
theorem EigenSeq.fidelity_eq_iff [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hi : ∀ u, T u = 0 → u = 0) (hl : 0 < lam) (h01 : σ 1 < σ 0) {φ : H}
    (hφ : ‖φ‖ = 1) : fidelity σ ψ lam φ = fid (σ 0) lam ↔ φ = ψ 0 ∨ φ = -ψ 0 := by
  constructor
  · intro he
    have h1 := (h.hasSum_inner_sq hc hi φ).mul_left (fid (σ 0) lam)
    rw [hφ, one_pow, mul_one] at h1
    have h2 := h.hasSum_fidelity hc hs hi hl φ
    rw [← h.fidelity_eq hc hs hi hl, he] at h2
    have h3 := h1.sub h2
    rw [sub_self] at h3
    have hnn : ∀ n, 0 ≤ fid (σ 0) lam * ⟪ψ n, φ⟫_ℝ ^ 2 - fid (σ n) lam * ⟪ψ n, φ⟫_ℝ ^ 2 := by
      intro n
      rw [← sub_mul]
      exact mul_nonneg (sub_nonneg.2 (fid_le_fid hl (h.pos n).le (h.anti (Nat.zero_le n))))
        (sq_nonneg _)
    have h4 := (hasSum_zero_iff_of_nonneg hnn).1 h3
    have h5 : ∀ n, n ≠ 0 → ⟪ψ n, φ⟫_ℝ = 0 := by
      intro n hn
      have h6 := congrFun h4 n
      simp only [Pi.zero_apply] at h6
      rw [← sub_mul] at h6
      have h7 : fid (σ n) lam < fid (σ 0) lam :=
        fid_lt_fid hl (h.pos n).le ((h.anti (Nat.one_le_iff_ne_zero.2 hn)).trans_lt h01)
      exact pow_eq_zero_iff two_ne_zero |>.1
        ((mul_eq_zero.1 h6).resolve_left (sub_pos.2 h7).ne')
    set c := ⟪ψ 0, φ⟫_ℝ with hcdef
    have h6 : φ - c • ψ 0 = 0 := by
      refine h.eq_zero hc hi fun n => ?_
      rw [inner_sub_right, real_inner_smul_right, h.inner_eq]
      split_ifs with hn
      · rw [hn, ← hcdef]; ring
      · rw [h5 n hn]; ring
    have h7 : φ = c • ψ 0 := sub_eq_zero.1 h6
    have h8 : |c| = 1 := by
      have := congrArg norm h7
      rw [hφ, norm_smul, h.orth.1 0, mul_one, Real.norm_eq_abs] at this
      exact this.symm
    rcases (abs_eq zero_le_one).1 h8 with h9 | h9
    · left; rw [h7, h9, one_smul]
    · right; rw [h7, h9, neg_smul, one_smul]
  · rintro (rfl | rfl)
    · exact h.fidelity_mode 0
    · rw [← h.fidelity_mode (lam := lam) 0, fidelity, fidelity]
      simp

/-- **The norm of the filter is `F_0`.** -/
theorem EigenSeq.norm_filterOp [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hi : ∀ u, T u = 0 → u = 0) (hl : 0 < lam) :
    ‖filterOp T lam‖ = fid (σ 0) lam := by
  have h0 := fid_pos (h.pos 0) hl
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ h0.le fun u => ?_) ?_
  · refine le_of_sq_le_sq ?_ (by positivity)
    have h1 := (h.hasSum_inner_sq hc hi u).mul_left (fid (σ 0) lam ^ 2)
    rw [mul_pow]
    refine hasSum_le (fun n => ?_) (h.hasSum_inner_sq hc hi (filterOp T lam u)) h1
    rw [h.inner_filterOp hc hs hl, mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (fid_pos (h.pos n) hl).le ?_ 2)
      (sq_nonneg _)
    exact fid_le_fid hl (h.pos n).le (h.anti (Nat.zero_le n))
  · have h1 := (filterOp T lam).le_opNorm (ψ 0)
    rwa [h.filterOp_apply hc hs hl, norm_smul, h.orth.1, mul_one, mul_one,
      Real.norm_of_nonneg h0.le] at h1

/-- **The tail of an element of the reproducing kernel space.** The squared norm in that space is
`∑ ⟨ψ_n, g⟩² / σ_n`; if it is finite, the coefficients from the index `r` on have the sum of
squares at most `σ_r` times it ("Shadow Tokens: proofs", Theorem 5.1(c)). -/
theorem EigenSeq.tail_le (h : EigenSeq T σ ψ) {g : H}
    (hg : Summable fun n => ⟪ψ n, g⟫_ℝ ^ 2 / σ n) (r : ℕ) :
    Summable (fun n => ⟪ψ (n + r), g⟫_ℝ ^ 2) ∧
      ∑' n, ⟪ψ (n + r), g⟫_ℝ ^ 2 ≤ σ r * ∑' n, ⟪ψ n, g⟫_ℝ ^ 2 / σ n := by
  have hnn : ∀ n, 0 ≤ ⟪ψ n, g⟫_ℝ ^ 2 / σ n := fun n => div_nonneg (sq_nonneg _) (h.pos n).le
  have h1 : Summable fun n => ⟪ψ (n + r), g⟫_ℝ ^ 2 / σ (n + r) := (summable_nat_add_iff r).2 hg
  have h2 : ∀ n, ⟪ψ (n + r), g⟫_ℝ ^ 2 ≤ σ r * (⟪ψ (n + r), g⟫_ℝ ^ 2 / σ (n + r)) := by
    intro n
    rw [mul_div_assoc', le_div_iff₀ (h.pos _), mul_comm (σ r)]
    exact mul_le_mul_of_nonneg_left (h.anti (Nat.le_add_left r n)) (sq_nonneg _)
  have h3 : Summable fun n => ⟪ψ (n + r), g⟫_ℝ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) h2 (h1.mul_left _)
  refine ⟨h3, ?_⟩
  calc ∑' n, ⟪ψ (n + r), g⟫_ℝ ^ 2 ≤ ∑' n, σ r * (⟪ψ (n + r), g⟫_ℝ ^ 2 / σ (n + r)) :=
        h3.tsum_le_tsum h2 (h1.mul_left _)
    _ = σ r * ∑' n, ⟪ψ (n + r), g⟫_ℝ ^ 2 / σ (n + r) := tsum_mul_left
    _ ≤ σ r * ∑' n, ⟪ψ n, g⟫_ℝ ^ 2 / σ n := by
        refine mul_le_mul_of_nonneg_left ?_ (h.pos r).le
        rw [← hg.sum_add_tsum_nat_add r]
        exact le_add_of_nonneg_left (sum_nonneg fun n _ => hnn n)

/-- **The reconstruction lies in the reproducing kernel space** ("Shadow Tokens: proofs",
Theorem 3.1(c)): for `g_λ = T (T + λ)⁻¹ g` the squared norm `∑ σ_n⁻¹ ⟨g_λ, ψ_n⟩²` is
`∑ σ_n/(σ_n + λ)² ⟨g, ψ_n⟩²`, and it is at most `‖g‖²/(4λ)`. -/
theorem EigenSeq.regular [CompleteSpace H] (h : EigenSeq T σ ψ) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) (hi : ∀ u, T u = 0 → u = 0) (hl : 0 < lam) (g : H) :
    (∀ n, ⟪ψ n, filterOp T lam g⟫_ℝ ^ 2 / σ n = σ n / (σ n + lam) ^ 2 * ⟪ψ n, g⟫_ℝ ^ 2) ∧
      Summable (fun n => ⟪ψ n, filterOp T lam g⟫_ℝ ^ 2 / σ n) ∧
      ∑' n, ⟪ψ n, filterOp T lam g⟫_ℝ ^ 2 / σ n ≤ ‖g‖ ^ 2 / (4 * lam) := by
  have h1 : ∀ n, ⟪ψ n, filterOp T lam g⟫_ℝ ^ 2 / σ n =
      σ n / (σ n + lam) ^ 2 * ⟪ψ n, g⟫_ℝ ^ 2 := by
    intro n
    have h2 := h.pos n
    rw [h.inner_filterOp hc hs hl, fid]
    field_simp
  have h2 : ∀ n, ⟪ψ n, filterOp T lam g⟫_ℝ ^ 2 / σ n ≤ 1 / (4 * lam) * ⟪ψ n, g⟫_ℝ ^ 2 := by
    intro n
    have h3 := h.pos n
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (σ n - lam)]
  have h3 := (h.hasSum_inner_sq hc hi g).mul_left (1 / (4 * lam))
  have h4 : Summable fun n => ⟪ψ n, filterOp T lam g⟫_ℝ ^ 2 / σ n :=
    Summable.of_nonneg_of_le (fun n => div_nonneg (sq_nonneg _) (h.pos n).le) h2 h3.summable
  refine ⟨h1, h4, (h4.tsum_le_tsum h2 h3.summable).trans (le_of_eq ?_)⟩
  rw [h3.tsum_eq]; ring
end

/-! ### The Eichler kernel -/

variable {k a b lam : ℝ}

/-- The eigenfunctions form an orthonormal basis of `L²([a,b], dt)`. -/
noncomputable def psiBasis (hk : 0 < k) (hab : a < b) (α : ℝ) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (lebI a b)) :=
  (eigenSeq_sigma hk hab α).basis (Top_isCompact k α a b) fun _ => Top_injective hk hab

lemma psiBasis_apply (hk : 0 < k) (hab : a < b) (α : ℝ) (n : ℕ) :
    psiBasis hk hab α n = psi k α a b n := EigenSeq.basis_apply _ _ _ n

/-- `⟨T_α u, u⟩ > 0` for `u ≠ 0`: the operator is positive definite. -/
theorem Top_inner_pos (hk : 0 < k) (hab : a < b) (α : ℝ) {u : Lp ℝ 2 (lebI a b)} (hu : u ≠ 0) :
    0 < ⟪Top k α a b u, u⟫_ℝ := by
  have he := eigenSeq_sigma hk hab α
  have hi : ∀ u, Top k α a b u = 0 → u = 0 := fun _ => Top_injective hk hab
  have h1 := he.hasSum_form (Top_isCompact k α a b) (Top_isSymmetric k α a b) hi u
  obtain ⟨n, hn⟩ : ∃ n, ⟪psi k α a b n, u⟫_ℝ ≠ 0 := by
    by_contra! hcon
    exact hu (he.eq_zero (Top_isCompact k α a b) hi hcon)
  rw [← h1.tsum_eq]
  exact h1.summable.tsum_pos (fun n => mul_nonneg (he.pos n).le (sq_nonneg _)) n
    (mul_pos (he.pos n) (by positivity))

/-- **Identity is preserved best** ("Every Context", Theorem 5.9(a); "Shadow Tokens: proofs",
Remark 4.2): every unit vector other than `±ψ_0` is kept with a fidelity below `F_0`. -/
theorem fidelity_lt_top (hk : 0 < k) (hab : a < b) (α : ℝ) (hl : 0 < lam)
    {φ : Lp ℝ 2 (lebI a b)} (hφ : ‖φ‖ = 1) (h1 : φ ≠ psi k α a b 0) (h2 : φ ≠ -psi k α a b 0) :
    fidelity (sigma k α a b) (psi k α a b) lam φ < fid (sigma k α a b 0) lam := by
  have he := eigenSeq_sigma hk hab α
  have hc := Top_isCompact k α a b
  have hs := Top_isSymmetric k α a b
  have hi : ∀ u, Top k α a b u = 0 → u = 0 := fun _ => Top_injective hk hab
  refine lt_of_le_of_ne (he.fidelity_le hc hs hi hl hφ) fun h => ?_
  rcases (he.fidelity_eq_iff hc hs hi hl (sigma_strictAnti hk hab α Nat.zero_lt_one) hφ).1 h
    with h3 | h3
  · exact h1 h3
  · exact h2 h3

/-- **The norm of the filter** `T(T+λ)⁻¹` is `F_0` ("Scoped Spectral Memory", Theorem 3.1(e)). -/
theorem norm_filterOp_Top (hk : 0 < k) (hab : a < b) (α : ℝ) (hl : 0 < lam) :
    ‖filterOp (Top k α a b) lam‖ = fid (sigma k α a b 0) lam :=
  (eigenSeq_sigma hk hab α).norm_filterOp (Top_isCompact k α a b) (Top_isSymmetric k α a b)
    (fun _ => Top_injective hk hab) hl

/-- `F_0 < σ̂(0) / (σ̂(0) + λ) < 1` for `T_PT`, whatever the length of the history. -/
theorem fid_zero_lt (hk : 0 < k) (hab : a < b) (hl : 0 < lam) (n : ℕ) :
    fid (sigma k 0 a b n) lam < fid (symb k 0) lam ∧ fid (symb k 0) lam < 1 :=
  ⟨fid_lt_fid hl (sigma_pos hk hab 0 n).le (sigma_lt_symb hk hab n),
    fid_lt_one (symb_pos hk 0) hl⟩

/-- **`F_0` is strictly decreasing in `k`** at a fixed interval, and in `λ` ("Scoped Spectral
Memory", Proposition 5.1(b)). -/
theorem fid_zero_strictAnti {k k' lam lam' : ℝ} (hk : 0 < k) (hkk : k ≤ k') (hab : a < b)
    (α : ℝ) (hl : 0 < lam) (hll : lam ≤ lam') (hne : k < k' ∨ lam < lam') :
    fid (sigma k' α a b 0) lam' < fid (sigma k α a b 0) lam := by
  have hk' : 0 < k' := hk.trans_le hkk
  have hl' : 0 < lam' := hl.trans_le hll
  rcases hkk.eq_or_lt with rfl | h1
  · exact fid_lt_fid_lam (sigma_pos hk hab α 0) hl (hne.resolve_left (lt_irrefl _))
  · refine (fid_lt_fid hl' (sigma_pos hk' hab α 0).le
      (sigma_zero_lt_of_weight hk h1 hab α)).trans_le ?_
    rcases hll.eq_or_lt with rfl | h2
    · exact le_rfl
    · exact (fid_lt_fid_lam (sigma_pos hk hab α 0) hl h2).le

end EichlerKernel
