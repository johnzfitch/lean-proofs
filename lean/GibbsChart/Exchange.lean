/-
"Softmax Beyond the Simplex", Lemma 9.20: the one-parameter group of automorphisms that rotates two
members of a frame into each other. It is also used for the transitivity on frames
(`FrameTransitive.lean`).

The closed form of `exp(tD)` on the plane spanned by `c_i - c_j` and `z` is found by comparing it
with the solution of the linear equation `y' = D y`.
-/
import GibbsChart.ExpDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace GibbsChart

open scoped InnerProductSpace
open Finset

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J]

/-- The solution of `y' = A y` is `y(t) = exp(tA) y(0)`. -/
lemma eq_opExp_of_ode [FiniteDimensional ℝ J] {A : J →ₗ[ℝ] J} {y : ℝ → J}
    (h : ∀ t, HasDerivAt y (A (y t)) t) (t : ℝ) : y t = opExp (t • A) (y 0) := by
  have : CompleteSpace J := FiniteDimensional.complete ℝ J
  let f : ℝ → J := fun t => opExp (t • -A) (y t)
  have hf : ∀ t, HasDerivAt f 0 t := fun t => by
    have h1 := hasDerivAt_exp_smul_const (clm (-A)) t
    have h3 := h1.clm_apply (h t)
    refine h3.congr_deriv ?_
    change opExp (t • -A) ((-A) _) + opExp (t • -A) (A _) = 0
    rw [LinearMap.neg_apply, map_neg, neg_add_cancel]
  have h1 := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
    (fun t => (hf t).deriv) t 0
  simp only [f, zero_smul, opExp_zero, LinearMap.id_apply] at h1
  rw [← h1, smul_neg]
  exact (LinearMap.congr_fun (opExp_mul_neg (t • A)) (y t)).symm

variable [EuclideanJordan J] [FiniteDimensional ℝ J]

/-- The one-parameter group `exp(tD)` of a derivation. -/
noncomputable def expGroup {D : J →ₗ[ℝ] J} (hD : D ∈ Der J) (t : ℝ) : JAut J :=
  expDer ((Der J).smul_mem t hD)

@[simp] lemma expGroup_apply {D : J →ₗ[ℝ] J} (hD : D ∈ Der J) (t : ℝ) (x : J) :
    (expGroup hD t).1 x = opExp (t • D) x := rfl

variable {ι : Type*} [Fintype ι] [TraceForm J]

/-- Lemma 9.20, the infinitesimal part. Let `z ∈ J_ij` with `‖z‖² = 2` and `D = 4 [L_z, L_{c_i}]`.
Then `z∘z = c_i + c_j`, `D c_i = z`, `D c_j = -z`, `D z = 2 (c_j - c_i)`, and `D c_k = 0` for the
other members of the frame; so `D` annihilates `s = c_i + c_j` and maps `a = c_i - c_j` to `2 z`. -/
theorem exchange_derivation (F : Frame J ι) {i j : ι} (hij : i ≠ j) {z : J} (hz : z ∈ F.blk i j)
    (hn : ‖z‖ ^ 2 = 2) :
    z ∘ⱼ z = F.c i + F.c j ∧ frameDer z (F.c i) (F.c i) = z ∧ frameDer z (F.c i) (F.c j) = -z ∧
      frameDer z (F.c i) z = (2 : ℝ) • (F.c j - F.c i) ∧
      (∀ k, k ≠ i → k ≠ j → frameDer z (F.c i) (F.c k) = 0) ∧
      frameDer z (F.c i) (F.c i + F.c j) = 0 ∧
      frameDer z (F.c i) (F.c i - F.c j) = (2 : ℝ) • z := by
  classical
  have h1 : z ∘ⱼ z = F.c i + F.c j := by rw [F.blk_sq hij hz, hn]; norm_num
  have hi : frameDer z (F.c i) (F.c i) = z := by
    rw [F.frameDer_c hij hz]; simp [hij]
  have hj : frameDer z (F.c i) (F.c j) = -z := by
    rw [F.frameDer_c hij hz]; simp [hij.symm]
  refine ⟨h1, hi, hj, ?_, fun k hki hkj => ?_, by rw [map_add, hi, hj, add_neg_cancel], ?_⟩
  · rw [frameDer_apply, (Frame.mem_blk.1 hz).1, map_smul, h1, map_add, F.sq, F.orth i j hij]
    module
  · rw [F.frameDer_c hij hz]; simp [hki, hkj]
  · rw [map_sub, hi, hj]; module

/-- Lemma 9.20: the rotation `exp(tD)` on the two members `c_i` and `c_j` of the frame. -/
theorem exchange_rotation (F : Frame J ι) {i j : ι} (hij : i ≠ j) {z : J} (hz : z ∈ F.blk i j)
    (hn : ‖z‖ ^ 2 = 2) (t : ℝ) :
    (expGroup (frameDer_mem z (F.c i)) t).1 (F.c i) = (1 / 2 : ℝ) • (F.c i + F.c j) +
        (Real.cos (2 * t) / 2) • (F.c i - F.c j) + (Real.sin (2 * t) / 2) • z ∧
      (expGroup (frameDer_mem z (F.c i)) t).1 (F.c j) = (1 / 2 : ℝ) • (F.c i + F.c j) -
        (Real.cos (2 * t) / 2) • (F.c i - F.c j) - (Real.sin (2 * t) / 2) • z ∧
      ∀ k, k ≠ i → k ≠ j → (expGroup (frameDer_mem z (F.c i)) t).1 (F.c k) = F.c k := by
  classical
  obtain ⟨-, -, -, hDz, hDk, hDs, hDa⟩ := exchange_derivation F hij hz hn
  set D := frameDer z (F.c i) with hD
  have hlin : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 2 * t) 2 t := fun t => by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have key : ∀ ε : ℝ, ∀ t : ℝ, (1 / 2 : ℝ) • (F.c i + F.c j) +
      ε • ((Real.cos (2 * t) / 2) • (F.c i - F.c j) + (Real.sin (2 * t) / 2) • z) =
      opExp (t • D) ((1 / 2 : ℝ) • (F.c i + F.c j) + ε • ((1 / 2 : ℝ) • (F.c i - F.c j))) := by
    intro ε t
    have h := eq_opExp_of_ode (A := D) (y := fun t : ℝ => (1 / 2 : ℝ) • (F.c i + F.c j) +
      ε • ((Real.cos (2 * t) / 2) • (F.c i - F.c j) + (Real.sin (2 * t) / 2) • z)) (fun t => ?_) t
    · rw [h]; simp
    · have hc := (((Real.hasDerivAt_cos _).comp t (hlin t)).div_const 2).smul_const
        (F.c i - F.c j)
      have hs := (((Real.hasDerivAt_sin _).comp t (hlin t)).div_const 2).smul_const z
      have h1 := ((hc.add hs).const_smul ε).const_add ((1 / 2 : ℝ) • (F.c i + F.c j))
      refine h1.congr_deriv ?_
      simp only [map_add, map_smul, hDa, hDz]
      rw [← map_add, hDs]
      module
  refine ⟨?_, ?_, fun k hki hkj => ?_⟩
  · have h := key 1 t
    rw [expGroup_apply, show opExp (t • D) (F.c i) = opExp (t • D) ((1 / 2 : ℝ) • (F.c i + F.c j) +
      (1 : ℝ) • ((1 / 2 : ℝ) • (F.c i - F.c j))) by congr 1; module, ← h]
    module
  · have h := key (-1) t
    rw [expGroup_apply, show opExp (t • D) (F.c j) = opExp (t • D) ((1 / 2 : ℝ) • (F.c i + F.c j) +
      (-1 : ℝ) • ((1 / 2 : ℝ) • (F.c i - F.c j))) by congr 1; module, ← h]
    module
  · rw [expGroup_apply, opExp_eigen (t := 0) (by rw [LinearMap.smul_apply, hDk k hki hkj]; simp)]
    simp

/-- Lemma 9.20: at `t = π/2` the automorphism `exp(tD)` exchanges `c_i` and `c_j` and fixes the
other members of the frame. -/
theorem exchange_swap [DecidableEq ι] (F : Frame J ι) {i j : ι} (hij : i ≠ j) {z : J}
    (hz : z ∈ F.blk i j) (hn : ‖z‖ ^ 2 = 2) (k : ι) :
    (expGroup (frameDer_mem z (F.c i)) (Real.pi / 2)).1 (F.c k) = F.c (Equiv.swap i j k) := by
  obtain ⟨h1, h2, h3⟩ := exchange_rotation F hij hz hn (Real.pi / 2)
  have e1 : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [e1, Real.cos_pi, Real.sin_pi] at h1 h2
  rcases eq_or_ne k i with rfl | hki
  · rw [Equiv.swap_apply_left, h1]; module
  · rcases eq_or_ne k j with rfl | hkj
    · rw [Equiv.swap_apply_right, h2]; module
    · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, h3 k hki hkj]

/-- Lemma 9.20: the path `q(t) = exp(tD) p` starts at `p = ∑ μ_k c_k`, has constant spectrum, and at
`t = π/2` the coefficients of `c_i` and `c_j` are exchanged. -/
theorem exchange_path [DecidableEq ι] (F : Frame J ι) {i j : ι} (hij : i ≠ j) {z : J}
    (hz : z ∈ F.blk i j) (hn : ‖z‖ ^ 2 = 2) (μ : ι → ℝ) :
    (expGroup (frameDer_mem z (F.c i)) 0).1 (F.diag μ) = F.diag μ ∧
      (expGroup (frameDer_mem z (F.c i)) (Real.pi / 2)).1 (F.diag μ) =
        F.diag (μ ∘ Equiv.swap i j) ∧
      ∀ t, spec ((expGroup (frameDer_mem z (F.c i)) t).1 (F.diag μ)) = spec (F.diag μ) := by
  refine ⟨by simp, ?_, fun t => JAut.spec_map _ _⟩
  rw [F.diag_def, map_sum, F.diag_def]
  simp only [map_smul, exchange_swap F hij hz hn, Function.comp]
  rw [← Equiv.sum_comp (Equiv.swap i j)]
  simp

omit [TraceForm J] [FiniteDimensional ℝ J] in
/-- A nonzero block contains an element with `‖z‖² = 2`. -/
lemma Frame.exists_blk_norm (F : Frame J ι) {i j : ι} (h : F.blk i j ≠ ⊥) :
    ∃ z ∈ F.blk i j, ‖z‖ ^ 2 = 2 := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨(√2 / ‖w‖) • w, (F.blk i j).smul_mem _ hw, ?_⟩
  have : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ this,
    Real.sq_sqrt (by norm_num)]

end GibbsChart
