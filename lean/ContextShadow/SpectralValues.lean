/-
"Every Context Casts a Shadow", Remark 6.4, the sampling operator in the eigenbasis of `L_k`, and
Appendix C.3, the first three positive eigenvalues for `k = 3/2`, `ε = 0.01`, `Y = 1`.

The averages of a function over the session intervals are the images of its coefficients under the
matrix of the averages of the eigenfunctions, by Parseval's identity with the indicator function
of the interval. The numerical values use `log 100 = 6 log 2 - 2 log(1 - 1/5)`.
-/
import ContextShadow.ErrorSpectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

namespace ContextShadow

open MeasureTheory Set RecencyOperator Real

variable {k ε Y : ℝ}

/-- The average `μ_k(I)⁻¹ ∫_I f dμ_k` over `I = [a, b)`, for `dμ_k = y^{k-2} dy`. -/
noncomputable def intervalMean (k a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ y in a..b, y ^ (k - 2))⁻¹ * ∫ y in a..b, y ^ (k - 2) * f y

/-- **Remark 6.4, the sampling operator.** For `f ∈ L²([ε, Y], y^{k-2} dy)` with the coefficients
`c_n` in the eigenbasis `φ_n` of `L_k` and an interval `I = [a, b) ⊆ [ε, Y]`, the average of `f`
over `I` is `(A c)_I = Σ_n c_n μ_k(I)⁻¹ ∫_I φ_n dμ_k`. For functions with values in `ℝ^d` this
holds in each coordinate. -/
theorem sampling_operator (hε : 0 < ε) (hY : ε < Y) {f : ℝ → ℝ} (hf : MemLp f 2 (muP k ε Y))
    {a b : ℝ} (ha : ε ≤ a) (hab : a ≤ b) (hb : b ≤ Y) :
    HasSum (fun n => intervalMean k a b (phi k ε Y n) * coef k ε Y f n) (intervalMean k a b f) := by
  have hsub : Ioc a b ⊆ Ioc ε Y := Ioc_subset_Ioc ha hb
  have := isFiniteMeasure_muP (k := k) hε hY
  have hg : MemLp ((Ioc a b).indicator fun _ : ℝ => (1 : ℝ)) 2 (muP k ε Y) :=
    (memLp_const (1 : ℝ)).indicator measurableSet_Ioc.nullMeasurableSet
  -- the integral against the indicator function
  have h1 : ∀ u : ℝ → ℝ, ∫ y, (Ioc a b).indicator (fun _ : ℝ => (1 : ℝ)) y * u y ∂muP k ε Y =
      ∫ y in a..b, y ^ (k - 2) * u y := fun u => by
    rw [integral_muP hε hY, intervalIntegral.integral_of_le hY.le,
      intervalIntegral.integral_of_le hab]
    have h2 : ∀ y, (Ioc a b).indicator (fun _ : ℝ => (1 : ℝ)) y * u y * y ^ (k - 2) =
        (Ioc a b).indicator (fun y => y ^ (k - 2) * u y) y := fun y => by
      by_cases hy : y ∈ Ioc a b
      · rw [indicator_of_mem hy, indicator_of_mem hy]; ring
      · rw [indicator_of_notMem hy, indicator_of_notMem hy]; ring
    simp only [h2]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 hsub]
  have h3 := ((isL2Basis_phi (k := k) hε hY).hasSum_mul hg hf).mul_left
    (∫ y in a..b, y ^ (k - 2))⁻¹
  rw [h1] at h3
  refine h3.congr_fun fun n => ?_
  rw [h1, intervalMean, coef, integral_muP hε hY, mul_assoc]
  congr 2
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [smul_eq_mul]
  ring

/-- **Remark 6.4, the centroid.** If the session embeddings are the averages of `f` over the session
intervals `[y_j, y_{j+1})`, the centroid with the weights `w` is `wᵀ A c`. -/
theorem centroid_spectral (hε : 0 < ε) (hY : ε < Y) {f : ℝ → ℝ} (hf : MemLp f 2 (muP k ε Y))
    {N : ℕ} {y : ℕ → ℝ} (h0 : ε ≤ y 0) (hy : ∀ j < N, y j ≤ y (j + 1)) (hN : y N ≤ Y)
    (w : ℕ → ℝ) : HasSum
      (fun n => (∑ j ∈ Finset.range N, w j * intervalMean k (y j) (y (j + 1)) (phi k ε Y n)) *
        coef k ε Y f n)
      (∑ j ∈ Finset.range N, w j * intervalMean k (y j) (y (j + 1)) f) := by
  have h1 : ∀ i, i ≤ N → ε ≤ y i := fun i => by
    induction i with
    | zero => exact fun _ => h0
    | succ i ih => exact fun hi => (ih (by omega)).trans (hy i (by omega))
  have h2 : ∀ d i, i + d = N → y i ≤ Y := fun d => by
    induction d with
    | zero => intro i hi; rw [show i = N by omega]; exact hN
    | succ d ih => intro i hi; exact (hy i (by omega)).trans (ih (i + 1) (by omega))
  have h3 := hasSum_sum (s := Finset.range N) fun j hj => by
    have hj := Finset.mem_range.1 hj
    exact (sampling_operator hε hY hf (h1 j hj.le) (hy j hj) (h2 (N - (j + 1)) (j + 1)
      (by omega))).mul_left (w j)
  refine h3.congr_fun fun n => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `log 100 = 4.6051…`. -/
lemma log_hundred : 4.6051 < log 100 ∧ log 100 < 4.6052 := by
  have h1 := abs_log_sub_add_sum_range_le (x := 1 / 5) (by rw [abs_of_pos] <;> norm_num) 8
  rw [abs_le, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] at h1
  have h2 := log_two_gt_d9
  have h3 := log_two_lt_d9
  have h4 : log 100 = 6 * log 2 - 2 * log (1 - 1 / 5) := by
    have e1 : (100 : ℝ) = 2 ^ 6 * ((1 - 1 / 5) ^ 2)⁻¹ := by norm_num
    rw [e1, log_mul (by norm_num) (by norm_num), log_inv, log_pow, log_pow]
    push_cast; ring
  rw [h4]
  have h5 := h1.1
  have h6 := h1.2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h5 h6
  generalize log (1 - 1 / 5) = z at h5 h6 ⊢
  norm_num at h5 h6 ⊢
  constructor <;> linarith

/-- **Appendix C.3, the spectral gap.** For `k = 3/2`, `ε = 0.01` and `Y = 1` the first three
positive eigenvalues of `L_k` are `λ_1 = 0.528`, `λ_2 = 1.924` and `λ_3 = 4.251`, up to `0.0005`.
-/
theorem spectral_values : |lam (3 / 2) (log (1 / 0.01)) 1 - 0.528| < 0.0005 ∧
    |lam (3 / 2) (log (1 / 0.01)) 2 - 1.924| < 0.0005 ∧
    |lam (3 / 2) (log (1 / 0.01)) 3 - 4.251| < 0.0005 := by
  obtain ⟨h1, h2⟩ := log_hundred
  have e : log (1 / 0.01) = log 100 := by norm_num
  rw [e]
  set L := log 100
  have hL : 0 < L := by linarith
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  set x := π ^ 2 / L ^ 2 with hx
  have hx1 : 0.46536 < x := by
    rw [hx, lt_div_iff₀ (by positivity)]
    nlinarith
  have hx2 : x < 0.46540 := by
    rw [hx, div_lt_iff₀ (by positivity)]
    nlinarith
  have hl : ∀ n : ℕ, n ≠ 0 → lam (3 / 2) L n = 1 / 16 + n ^ 2 * x := fun n hn => by
    rw [lam_of_ne_zero _ _ hn, hx]; ring
  rw [hl 1 (by norm_num), hl 2 (by norm_num), hl 3 (by norm_num)]
  norm_num
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith

end ContextShadow
