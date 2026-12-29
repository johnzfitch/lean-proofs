/-
The eigenfunctions `ψ_n` of `T_PT` in the coordinate `y`.

"Shadow Tokens: Mathematical Proofs" uses `T_PT` on `L²([a, b], dt)` with the kernel
`(2 cosh((t-s)/2))^{-k}` and on `L²([ε, Y], y^{k-2} dy)` with the kernel
`(y y')^{1/2} (y + y')^{-k}`. The library `EichlerKernel` has the eigenvalues `sigma k 0 a b n` and
the continuous eigenfunctions `psiFun k 0 a b n` in the coordinate `t`. The function `psiY k ε Y n`
is `ψ_n` in the coordinate `y`.
-/
import EichlerKernel.Balanced
import RecencyOperator.Domain

namespace ShadowTokens

open MeasureTheory Set Filter Topology EichlerKernel
open scoped InnerProductSpace

variable {k ε Y : ℝ}

/-- The two libraries use the same measure `y^{k-2} dy` on `(ε, Y]`. -/
lemma measK_eq_muP (k ε Y : ℝ) : measK k ε Y = RecencyOperator.muP k ε Y := rfl

lemma integral_measK (hY : ε < Y) (hε : 0 < ε) (f : ℝ → ℝ) :
    ∫ y, f y ∂(measK k ε Y) = ∫ y in ε..Y, f y * y ^ (k - 2) :=
  RecencyOperator.integral_muP hε hY f

/-- The eigenfunction `ψ_n` of `T_PT` in the coordinate `y`: `y^{-(k-1)/2} ψ_n(log y)`. -/
noncomputable def psiY (k ε Y : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  y ^ (-((k - 1) / 2)) * psiFun k 0 (Real.log ε) (Real.log Y) n (Real.log y)

lemma continuousOn_psiY (hε : 0 < ε) (hY : ε < Y) (n : ℕ) :
    ContinuousOn (psiY k ε Y n) (Icc ε Y) := by
  have h0 : ∀ y ∈ Icc ε Y, y ≠ 0 := fun y hy => (hε.trans_le hy.1).ne'
  exact (continuousOn_id.rpow_const fun y hy => .inl (h0 y hy)).mul
    ((continuous_psiFun (Real.log_lt_log hε hY) n).comp_continuousOn
      (continuousOn_id.log h0))

lemma psiY_exp (ε Y : ℝ) (n : ℕ) (t : ℝ) :
    Real.exp ((k - 1) * t / 2) * psiY k ε Y n (Real.exp t) =
      psiFun k 0 (Real.log ε) (Real.log Y) n t := by
  rw [psiY, Real.log_exp, ← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
  ring_nf
  simp

/-- **The functions `ψ_n` in the coordinate `y` are the complete list of eigenfunctions** of `T_PT`
on `L²([ε, Y], y^{k-2} dy)`, with the same eigenvalues `σ_n`. -/
theorem exists_eigenSeq_psiY (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ ψ : ℕ → Lp ℝ 2 (measK k ε Y),
      EigenSeq (opB k ε Y) (sigma k 0 (Real.log ε) (Real.log Y)) ψ ∧
        ∀ n, ψ n =ᵐ[measK k ε Y] psiY k ε Y n := by
  have hS := isSubst_measK k hε hY
  have hab := Real.log_lt_log hε hY
  refine ⟨_, (eigenSeq_sigma hk hab 0).transfer hS.equiv
    (hS.equiv_intOp (sqKer_kerB hk.le hε hY) (sqKer_aKer k 0 _ _) (aKer_zero_eq_kerB k)),
    fun n => ?_⟩
  refine hS.ae_iff.2 ?_
  have h1 := hS.equiv_ae (hS.equiv.symm (psi k 0 (Real.log ε) (Real.log Y) n))
  rw [LinearIsometryEquiv.apply_symm_apply] at h1
  filter_upwards [h1, psi_ae (α := 0) hk hab n] with t h2 h3
  have h4 := Real.exp_pos ((k - 1) * t / 2)
  rw [h3, ← psiY_exp ε Y n t] at h2
  exact (mul_left_cancel₀ h4.ne' h2).symm

/-- The functions `ψ_n` are orthonormal in `L²([ε, Y], y^{k-2} dy)`. -/
theorem psiY_orthonormal (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) (m n : ℕ) :
    ∫ y in ε..Y, psiY k ε Y m y * psiY k ε Y n y * y ^ (k - 2) = if m = n then 1 else 0 := by
  obtain ⟨ψ, h1, h2⟩ := exists_eigenSeq_psiY hk hε hY
  rw [← integral_measK hY hε, ← h1.inner_eq m n, inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [h2 m, h2 n] with y h3 h4
  rw [h3, h4]

/-- The eigenvalue equation at every point `y > 0`. -/
theorem psiY_eigen (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) (n : ℕ) {y : ℝ} (hy : 0 < y) :
    ∫ z in ε..Y, (y * z) ^ (1 / 2 : ℝ) * (y + z) ^ (-k) * psiY k ε Y n z * z ^ (k - 2) =
      sigma k 0 (Real.log ε) (Real.log Y) n * psiY k ε Y n y := by
  have hS := isSubst_measK k hε hY
  have h1 := psiFun_eq (α := 0) hk (Real.log_lt_log hε hY) n (Real.log y)
  rw [← integral_measK hY hε, hS.integral_eq]
  have h2 : ∀ s, aKer k 0 (Real.log y) s * psiFun k 0 (Real.log ε) (Real.log Y) n s =
      Real.exp ((k - 1) * Real.log y / 2) * (Real.exp ((k - 1) * s / 2) ^ 2 *
        ((y * Real.exp s) ^ (1 / 2 : ℝ) * (y + Real.exp s) ^ (-k) *
          psiY k ε Y n (Real.exp s))) := fun s => by
    rw [aKer_zero_eq_kerB, ← psiY_exp ε Y n s, Real.exp_log hy, kerB]; ring
  simp_rw [h2] at h1
  rw [integral_const_mul, ← psiY_exp ε Y n (Real.log y), Real.exp_log hy, mul_left_comm] at h1
  exact mul_left_cancel₀ (Real.exp_pos _).ne' h1

end ShadowTokens
