/-
"Softmax Beyond the Simplex": operators that are scalar on each Peirce block of a frame. For a
symmetric array `m`, `F.mult m` multiplies `c_i` by `m i i` and the block `J_ij` by `m i j`. The
operators `L_x`, `P(x)` and the derivatives of the spectral functions at `x = ∑ λ_i c_i` have this
form.
-/
import GibbsChart.FramePeirce

namespace GibbsChart

open scoped InnerProductSpace
open Finset

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] [TraceForm J]
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

namespace Frame

variable (F : Frame J ι)

/-- The operator with the eigenvalue `m i i` on `c_i` and `m i j` on `J_ij`, `i < j`. -/
noncomputable def mult (m : ι → ι → ℝ) : J →ₗ[ℝ] J :=
  ∑ i, m i i • P (F.c i) + ∑ p : Pair ι, m p.1.1 p.1.2 • F.proj p.1.1 p.1.2

lemma mult_apply (m : ι → ι → ℝ) (v : J) :
    F.mult m v = ∑ i, m i i • ⟪v, F.c i⟫_ℝ • F.c i +
      ∑ p : Pair ι, m p.1.1 p.1.2 • F.proj p.1.1 p.1.2 v := by
  simp only [mult, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    (F.prim _).P_apply_eq]

lemma mult_c (m : ι → ι → ℝ) (k : ι) : F.mult m (F.c k) = m k k • F.c k := by
  rw [mult_apply, sum_eq_zero (s := univ (α := Pair ι)) fun p _ => by
    rw [F.proj_c p.ne, smul_zero], add_zero, sum_eq_single k]
  · rw [(F.prim k).inner_self, one_smul]
  · intro i _ hi; rw [F.inner_c hi.symm, zero_smul, smul_zero]
  · simp

lemma mult_blk_pair (m : ι → ι → ℝ) (p : Pair ι) {v : J} (hv : v ∈ F.blk p.1.1 p.1.2) :
    F.mult m v = m p.1.1 p.1.2 • v := by
  rw [mult_apply, sum_eq_zero (s := univ (α := ι)) fun i _ => by
    rw [real_inner_comm, F.inner_c_blk p.ne i hv, zero_smul, smul_zero], zero_add,
    sum_eq_single p]
  · rw [F.proj_of_mem hv]
  · intro q _ hq; rw [F.proj_blk hq hv, smul_zero]
  · simp

lemma mult_blk {m : ι → ι → ℝ} (hm : ∀ i j, m i j = m j i) {i j : ι} (hij : i ≠ j) {v : J}
    (hv : v ∈ F.blk i j) : F.mult m v = m i j • v := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact F.mult_blk_pair m ⟨(i, j), h⟩ hv
  · rw [hm i j]; exact F.mult_blk_pair m ⟨(j, i), h⟩ (F.blk_comm i j ▸ hv)

variable {F} in
omit [TraceForm J] in
/-- Two linear maps agree if they agree on the frame and on the blocks `J_ij`, `i < j`. -/
lemma linearMap_ext_pair {M : Type*} [AddCommGroup M] [Module ℝ M] {A B : J →ₗ[ℝ] M}
    (hc : ∀ i, A (F.c i) = B (F.c i))
    (h : ∀ p : Pair ι, ∀ v ∈ F.blk p.1.1 p.1.2, A v = B v) : A = B := by
  refine F.linearMap_ext hc fun i j hij v hv => ?_
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact h ⟨(i, j), h'⟩ v hv
  · exact h ⟨(j, i), h'⟩ v (F.blk_comm i j ▸ hv)

/-- An operator with the given eigenvalues on the frame and on the blocks is `F.mult m`. -/
lemma eq_mult {A : J →ₗ[ℝ] J} {m : ι → ι → ℝ} (hc : ∀ i, A (F.c i) = m i i • F.c i)
    (h : ∀ p : Pair ι, ∀ v ∈ F.blk p.1.1 p.1.2, A v = m p.1.1 p.1.2 • v) : A = F.mult m :=
  linearMap_ext_pair (fun i => by rw [hc, F.mult_c]) fun p v hv => by
    rw [h p v hv, F.mult_blk_pair m p hv]

lemma mult_comp (m m' : ι → ι → ℝ) :
    F.mult m ∘ₗ F.mult m' = F.mult fun i j => m i j * m' i j := by
  refine F.eq_mult (fun i => ?_) fun p v hv => ?_
  · rw [LinearMap.comp_apply, F.mult_c, map_smul, F.mult_c, smul_smul, mul_comm]
  · rw [LinearMap.comp_apply, F.mult_blk_pair _ p hv, map_smul, F.mult_blk_pair _ p hv, smul_smul,
      mul_comm]

lemma mult_one : F.mult (fun _ _ => 1) = LinearMap.id :=
  (F.eq_mult (fun i => by simp) fun p v _ => by simp).symm

lemma L_diag (a : ι → ℝ) : L (F.diag a) = F.mult fun i j => (a i + a j) / 2 := by
  refine F.eq_mult (fun i => ?_) fun p v hv => ?_
  · rw [F.diag_mul_c]; congr 1; ring
  · exact F.diag_mul_blk p.ne a hv

lemma P_diag (a : ι → ℝ) : P (F.diag a) = F.mult fun i j => a i * a j :=
  F.eq_mult (fun i => F.P_diag_c a i) fun p _ hv => F.P_diag_blk p.ne a hv

lemma inner_proj_proj (p : Pair ι) (v w : J) :
    ⟪F.proj p.1.1 p.1.2 v, w⟫_ℝ = ⟪F.proj p.1.1 p.1.2 v, F.proj p.1.1 p.1.2 w⟫_ℝ := by
  have h := F.proj_mem p.ne v
  conv_lhs => rw [F.decomp w]
  rw [inner_add_right, inner_sum, inner_sum, sum_eq_zero fun i _ => by
    rw [inner_smul_right, real_inner_comm (F.c i) (F.proj _ _ v), F.inner_c_blk p.ne i h,
      mul_zero], zero_add, sum_eq_single p]
  · intro q _ hq
    refine F.inner_blk_blk p.ne q.ne ?_ ?_ h (F.proj_mem q.ne w)
    · rintro ⟨h1, h2⟩; exact hq (Subtype.ext (Prod.ext h1.symm h2.symm))
    · rintro ⟨h1, h2⟩
      have h3 := p.2
      rw [h1, h2] at h3
      exact absurd h3 q.2.not_gt
  · simp

/-- The bilinear form of `F.mult m` in the Peirce components. -/
lemma inner_mult (m : ι → ι → ℝ) (v w : J) :
    ⟪v, F.mult m w⟫_ℝ = ∑ i, m i i * (⟪v, F.c i⟫_ℝ * ⟪w, F.c i⟫_ℝ) +
      ∑ p : Pair ι, m p.1.1 p.1.2 * ⟪F.proj p.1.1 p.1.2 v, F.proj p.1.1 p.1.2 w⟫_ℝ := by
  rw [mult_apply, inner_add_right, inner_sum, inner_sum]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, inner_smul_right]; ring
  · refine sum_congr rfl fun p _ => ?_
    rw [inner_smul_right, real_inner_comm, F.inner_proj_proj, real_inner_comm]

/-- The inner product in the Peirce components. -/
lemma inner_eq_sum (v w : J) :
    ⟪v, w⟫_ℝ = ∑ i, ⟪v, F.c i⟫_ℝ * ⟪w, F.c i⟫_ℝ +
      ∑ p : Pair ι, ⟪F.proj p.1.1 p.1.2 v, F.proj p.1.1 p.1.2 w⟫_ℝ := by
  have h := F.inner_mult (fun _ _ => 1) v w
  simpa [mult_one] using h

lemma norm_sq_eq_sum (v : J) :
    ‖v‖ ^ 2 = ∑ i, ⟪v, F.c i⟫_ℝ ^ 2 + ∑ p : Pair ι, ‖F.proj p.1.1 p.1.2 v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, F.inner_eq_sum v v]
  simp only [real_inner_self_eq_norm_sq, pow_two]

/-- A vector is zero if its frame coefficients and its block components are zero. -/
lemma eq_zero_of_components {v : J} (h : ∀ i, ⟪v, F.c i⟫_ℝ = 0)
    (h' : ∀ p : Pair ι, F.proj p.1.1 p.1.2 v = 0) : v = 0 := by
  rw [F.decomp v]; simp [h, h']

/-- `F.mult m` is invertible if no eigenvalue is zero. -/
noncomputable def multEquiv (m : ι → ι → ℝ) (h : ∀ i, m i i ≠ 0)
    (h' : ∀ p : Pair ι, m p.1.1 p.1.2 ≠ 0) : J ≃ₗ[ℝ] J :=
  LinearEquiv.ofLinearMap (F.mult m) (F.mult fun i j => (m i j)⁻¹)
    (by
      rw [mult_comp, ← F.mult_one]
      refine F.eq_mult (fun i => ?_) fun p v hv => ?_
      · rw [F.mult_c, mul_inv_cancel₀ (h i)]
      · rw [F.mult_blk_pair _ p hv, mul_inv_cancel₀ (h' p)])
    (by
      rw [mult_comp, ← F.mult_one]
      refine F.eq_mult (fun i => ?_) fun p v hv => ?_
      · rw [F.mult_c, inv_mul_cancel₀ (h i)]
      · rw [F.mult_blk_pair _ p hv, inv_mul_cancel₀ (h' p)])

@[simp] lemma multEquiv_apply (m : ι → ι → ℝ) (h : ∀ i, m i i ≠ 0)
    (h' : ∀ p : Pair ι, m p.1.1 p.1.2 ≠ 0) (v : J) : F.multEquiv m h h' v = F.mult m v := rfl

lemma multEquiv_symm_apply (m : ι → ι → ℝ) (h : ∀ i, m i i ≠ 0)
    (h' : ∀ p : Pair ι, m p.1.1 p.1.2 ≠ 0) (v : J) :
    (F.multEquiv m h h').symm v = F.mult (fun i j => (m i j)⁻¹) v := rfl

end Frame

end GibbsChart
