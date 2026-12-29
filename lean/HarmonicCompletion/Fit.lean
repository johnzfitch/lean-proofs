/-
"Research Note: The Transformer as Harmonic Completion Solver", Section 5: the value of `κ` that the
note fits by least squares over all layers, and its rule "Falsification" at this value.

`Δ_disc^κ x` is an affine function of `κ`, so the sum of its squares is a quadratic polynomial, and
the least-squares value is `κ = 2P/S`. Here `S` is the sum of the squares of the central differences
`x_{j+1} - x_{j-1}`, and `P` is the sum of their inner products with the second differences.

The example of `harmonicity_not_sink` holds for every fixed `κ`, `|κ| < 2`. The note uses the fitted
value. In the example of this file the activations are vectors in the plane, a solution in the first
coordinate and `2^{-l} (-1)^j` in the second. The central differences of `(-1)^j` vanish, so the
second coordinate does not change the fit, and the fitted value is the `κ` of the solution.
-/
import HarmonicCompletion.Experiment
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace HarmonicCompletion

open Set Filter Topology
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The least-squares value -/

/-- The sum of the squares that is minimized in Section 5, step 3: `∑_l ‖Δ_disc^κ x^{(l)}‖²` over
the layers `l = 0, …, N`. -/
noncomputable def fitLoss (κ : ℝ) (n N : ℕ) (x : ℕ → ℤ → E) : ℝ :=
  ∑ l ∈ Finset.range (N + 1), discNorm κ n (x l) ^ 2

/-- `S`, the sum of `|x_{j+1} - x_{j-1}|²` over the layers and the interior positions. -/
noncomputable def fitS (n N : ℕ) (x : ℕ → ℤ → E) : ℝ :=
  ∑ l ∈ Finset.range (N + 1), ∑ j ∈ Finset.Ioo (0 : ℤ) n, ‖x l (j + 1) - x l (j - 1)‖ ^ 2

/-- `P`, the sum of `⟨x_{j+1} - 2x_j + x_{j-1}, x_{j+1} - x_{j-1}⟩` over the layers and the interior
positions. -/
noncomputable def fitP (n N : ℕ) (x : ℕ → ℤ → E) : ℝ :=
  ∑ l ∈ Finset.range (N + 1), ∑ j ∈ Finset.Ioo (0 : ℤ) n,
    ⟪x l (j + 1) - (2 : ℝ) • x l j + x l (j - 1), x l (j + 1) - x l (j - 1)⟫_ℝ

omit [InnerProductSpace ℝ E] in
lemma fitS_pos {n N : ℕ} {x : ℕ → ℤ → E}
    (h : ∃ l ≤ N, ∃ j : ℤ, 0 < j ∧ j < n ∧ x l (j + 1) ≠ x l (j - 1)) : 0 < fitS n N x := by
  obtain ⟨l, hl, j, h0, hj, hne⟩ := h
  refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ⟨l, Finset.mem_range.2 (by omega), Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j, Finset.mem_Ioo.2 ⟨h0, hj⟩, ?_⟩⟩
  have := norm_pos_iff.2 (sub_ne_zero.2 hne)
  positivity

lemma norm_discOp_sq (κ : ℝ) (x : ℤ → E) (j : ℤ) : ‖discOp κ x j‖ ^ 2 =
    ‖discOp 0 x j‖ ^ 2 - κ * ⟪x (j + 1) - (2 : ℝ) • x j + x (j - 1), x (j + 1) - x (j - 1)⟫_ℝ +
      κ ^ 2 / 4 * ‖x (j + 1) - x (j - 1)‖ ^ 2 := by
  have h : discOp 0 x j = -(x (j + 1) - (2 : ℝ) • x j + x (j - 1)) := by simp [discOp]
  rw [h, discOp, norm_add_sq_real, inner_neg_left, inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  ring

/-- The sum of the squares is a quadratic polynomial in `κ`. -/
lemma fitLoss_eq (κ : ℝ) (n N : ℕ) (x : ℕ → ℤ → E) :
    fitLoss κ n N x = fitLoss 0 n N x - κ * fitP n N x + κ ^ 2 / 4 * fitS n N x := by
  have h : ∀ (κ : ℝ) (l : ℕ), discNorm κ n (x l) ^ 2 =
      ∑ j ∈ Finset.Ioo (0 : ℤ) n, ‖discOp κ (x l) j‖ ^ 2 := fun κ l => by
    rw [discNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [fitLoss, fitP, fitS, h, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => norm_discOp_sq κ (x l) j

/-- **Section 5, step 3: the fit of `κ`.** If `x_{j+1} ≠ x_{j-1}` for some layer and some interior
position, then the sum of the squares over all layers has exactly one minimum, at `κ = 2P/S`. -/
theorem least_squares {n N : ℕ} {x : ℕ → ℤ → E}
    (h : ∃ l ≤ N, ∃ j : ℤ, 0 < j ∧ j < n ∧ x l (j + 1) ≠ x l (j - 1)) (κ : ℝ) :
    (∀ κ', fitLoss κ n N x ≤ fitLoss κ' n N x) ↔ κ = 2 * fitP n N x / fitS n N x := by
  have hS := fitS_pos h
  set m := 2 * fitP n N x / fitS n N x with hm
  have hP : fitP n N x = m * fitS n N x / 2 := by rw [hm]; field_simp
  -- complete the square
  have key : ∀ κ, fitLoss κ n N x = fitLoss m n N x + (κ - m) ^ 2 / 4 * fitS n N x := fun κ => by
    rw [fitLoss_eq κ, fitLoss_eq m, hP]; ring
  constructor
  · intro h1
    have h2 := h1 m
    rw [key κ] at h2
    have h3 : (κ - m) ^ 2 * fitS n N x ≤ 0 := by linarith
    have h4 : (κ - m) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left h3 hS
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _)))
  · rintro rfl κ'
    rw [key κ']
    have : 0 ≤ (κ' - m) ^ 2 / 4 * fitS n N x := by positivity
    linarith

/-! ### Falsification at the fitted value -/

open Classical in
/-- **Section 5, "Falsification", at the fitted `κ`.** Let `|κ| < 2` and let the context have the
positions `0, …, n`, `n ≥ 2`. There are activations `x l j` in the plane such that, for every number
of layers, `κ` is the one value that the least-squares fit to these activations gives, the norm of
`Δ_disc^κ x` strictly decreases to `0` with the layer, and the activations converge to a solution of
`Δ_disc^κ x = 0`. But at every layer the norm at position `0` is the smallest of all. So a small
norm at position `0` does not refute Hypothesis 3.1 at the fitted `κ` either. -/
theorem harmonicity_not_sink_fitted {κ : ℝ} (h : |κ| < 2) {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : ℕ → ℤ → EuclideanSpace ℝ (Fin 2),
      (∀ N κ', (∀ κ'', fitLoss κ' n N x ≤ fitLoss κ'' n N x) ↔ κ' = κ) ∧
      Tendsto (fun l => discNorm κ n (x l)) atTop (𝓝 0) ∧
      (∃ x' : ℤ → EuclideanSpace ℝ (Fin 2), (∀ j, discOp κ x' j = 0) ∧
        ∀ j, Tendsto (fun l => x l j) atTop (𝓝 (x' j))) ∧
      (∀ l, ∀ j : ℤ, 0 < j → ‖x l 0‖ < ‖x l j‖) ∧
      ∀ N, LayerwiseHarmonicity κ n N x ∧ ¬ AttentionSink n N x := by
  have hg := geo_strictMono (ratio_pos h)
  -- the solution, and the part that decays
  set u : ℤ → ℝ := fun j => 1 + geo (ratio κ) j with hu
  have hu0 : ∀ j, discOp κ u j = 0 := fun j => by
    rw [hu, discOp_add, discOp_const, discOp_geo h, add_zero]
  set x' : ℤ → EuclideanSpace ℝ (Fin 2) := fun j => !₂[u j, 0] with hx'
  set z : ℤ → EuclideanSpace ℝ (Fin 2) := fun j => !₂[0, (-1 : ℝ) ^ j] with hz
  set x : ℕ → ℤ → EuclideanSpace ℝ (Fin 2) := fun l j => x' j + ((1 / 2 : ℝ) ^ l) • z j with hx
  have e1 : ∀ j : ℤ, (-1 : ℝ) ^ (j + 1) = -(-1 : ℝ) ^ j := fun j => by
    rw [zpow_add_one₀ (by norm_num)]; ring
  have e2 : ∀ j : ℤ, (-1 : ℝ) ^ (j - 1) = -(-1 : ℝ) ^ j := fun j => by
    rw [zpow_sub_one₀ (by norm_num)]; norm_num
  have h0 : ∀ j, discOp κ x' j = 0 := fun j => by
    have h1 := hu0 j
    simp only [discOp, smul_eq_mul] at h1
    ext i
    fin_cases i
    · simpa [discOp, hx'] using h1
    · simp [discOp, hx']
  have hz1 : ∀ j, discOp κ z j = (4 : ℝ) • z j := fun j => by
    ext i
    fin_cases i
    · simp [discOp, hz]
    · simp [discOp, hz, e1, e2]; ring
  have hD : ∀ l, discNorm κ n (x l) = (1 / 2 : ℝ) ^ l * discNorm κ n z := fun l => by
    rw [discNorm_of_smul (c := (1 / 2 : ℝ) ^ l) (z := z) fun j => ?_,
      abs_of_nonneg (by positivity)]
    rw [hx, discOp_add, discOp_smul, h0, zero_add]
  have hpos : 0 < discNorm κ n z := discNorm_pos hn (by
    rw [hz1]
    intro h1
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
    simp [hz] at this)
  have hlim : Tendsto (fun l : ℕ => (1 / 2 : ℝ) ^ l) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  -- the central differences
  have hc : ∀ l j, x l (j + 1) - x l (j - 1) = !₂[u (j + 1) - u (j - 1), 0] := fun l j => by
    ext i
    fin_cases i <;> simp [hx, hx', hz, e1, e2]
  have hs : ∀ l j, x l (j + 1) - (2 : ℝ) • x l j + x l (j - 1) =
      !₂[u (j + 1) - 2 * u j + u (j - 1), -4 * ((1 / 2 : ℝ) ^ l * (-1) ^ j)] := fun l j => by
    ext i
    fin_cases i
    · simp [hx, hx', hz]
    · simp [hx, hx', hz, e1, e2]; ring
  -- `2P = κ S`
  have hPS : ∀ N, 2 * fitP n N x = κ * fitS n N x := fun N => by
    rw [fitP, fitS, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := hu0 j
    simp only [discOp, smul_eq_mul] at h1
    rw [hc, hs, EuclideanSpace.norm_sq_eq]
    simp [PiLp.inner_apply]
    linear_combination (-2 * (u (j + 1) - u (j - 1))) * h1
  have hne : ∀ N, ∃ l ≤ N, ∃ j : ℤ, 0 < j ∧ j < n ∧ x l (j + 1) ≠ x l (j - 1) := fun N => by
    refine ⟨0, Nat.zero_le N, 1, one_pos, by omega, fun h1 => ?_⟩
    have h2 := hc 0 1
    rw [h1, sub_self] at h2
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h2
    have h4 := hg (show (1 : ℤ) - 1 < 1 + 1 by norm_num)
    simp [hu] at h3 h4
    linarith
  have hnorm : ∀ l j, ‖x l j‖ ^ 2 = u j ^ 2 + ((1 / 2 : ℝ) ^ l) ^ 2 := fun l j => by
    rw [EuclideanSpace.norm_sq_eq]
    have : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    simp [hx, hx', hz, mul_pow, this]
  have hlt : ∀ l, ∀ j : ℤ, 0 < j → ‖x l 0‖ < ‖x l j‖ := fun l j hj => by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [hnorm, hnorm]
    have h1 := hg hj
    rw [geo_zero] at h1
    have h2 : u 0 = 1 := by simp [hu, geo_zero]
    have h3 : 1 < u j := by simp only [hu]; linarith
    rw [h2]
    nlinarith
  refine ⟨x, fun N κ' => ?_, ?_, ⟨x', h0, fun j => ?_⟩, hlt, fun N => ⟨fun a _ b _ hab => ?_, ?_⟩⟩
  · rw [least_squares (hne N), hPS N, mul_div_cancel_right₀ _ (fitS_pos (hne N)).ne']
  · simp only [hD]
    simpa using hlim.mul_const (discNorm κ n z)
  · simpa [hx] using (hlim.smul_const (z j)).const_add (x' j)
  · simp only [hD]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hab) hpos
  · rw [AttentionSink, Finset.filter_eq_empty_iff.2 fun l _ hl => ?_]
    · simp
    · exact lt_asymm (hl 1 one_pos (by omega)) (hlt l 1 one_pos)

end HarmonicCompletion
