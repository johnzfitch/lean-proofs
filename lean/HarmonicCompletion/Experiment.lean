/-
"Research Note: The Transformer as Harmonic Completion Solver", Hypotheses 3.1 and 3.2 and
Section 5: what the discrete operator of the experiment can and cannot refute.

The two hypotheses are statements about trained models, and they are not proved. They are written
here as conditions on a table `x l j` of activations, `l` the layer and `j` the position. The file
proves that neither implies the other. In particular a model can satisfy Hypothesis 3.1 at every
layer and converge to a solution of `Δ_disc^κ x = 0` while the norm at position `0` is the smallest
at every layer, so a small norm at position `0` does not refute harmonicity. Section 5 of the note
says this, with the same solution. For `|κ| ≤ 2` a norm that is larger at an interior position than
at both ends does refute `Δ_disc^κ x = 0`, and the excess bounds the norm of `Δ_disc^κ x` from below.

The last part compares the step of the discretization with the exact solutions, for positions
counted from the newest unit. On `A + B e^{(k-1)αj}`, the solution of `L_k u = 0` in positions, the
discrete operator vanishes for `κ = 2tanh((k-1)α/2)`, and for `κ = (k-1)α` it leaves a small
residual. The note counts from the oldest unit; for this `α` is replaced by `-α`.
-/
import HarmonicCompletion.Positions

namespace HarmonicCompletion

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The two hypotheses as conditions on activations -/

/-- The norm `‖Δ_disc^κ x‖` of Section 5, step 4: the Euclidean norm over the interior positions
`0 < j < n` of a context with the positions `0, …, n`. -/
noncomputable def discNorm (κ : ℝ) (n : ℕ) (x : ℤ → E) : ℝ :=
  √(∑ j ∈ Finset.Ioo (0 : ℤ) n, ‖discOp κ x j‖ ^ 2)

/-- **Hypothesis 3.1**, the first sentence, as a condition on the activations `x l j` at the layers
`l = 0, …, N` and the positions `j = 0, …, n`, in the form that the experiment of Section 5 checks:
the norm of `Δ_disc^κ x` decreases from layer to layer. That a trained model satisfies this is an
empirical statement. -/
def LayerwiseHarmonicity (κ : ℝ) (n N : ℕ) (x : ℕ → ℤ → E) : Prop :=
  StrictAntiOn (fun l => discNorm κ n (x l)) (Iic N)

open Classical in
/-- **Hypothesis 3.2**, as a condition on the activations at the layers `l = 0, …, N`: for more than
half of the layers `|x_0| > max_{j>0} |x_j|`. That a trained model satisfies this is an empirical
statement. -/
def AttentionSink (n N : ℕ) (x : ℕ → ℤ → E) : Prop :=
  N + 1 < 2 * ((Finset.range (N + 1)).filter
    fun l => ∀ j : ℤ, 0 < j → j ≤ n → ‖x l j‖ < ‖x l 0‖).card

lemma discNorm_nonneg (κ : ℝ) (n : ℕ) (x : ℤ → E) : 0 ≤ discNorm κ n x := Real.sqrt_nonneg _

/-- The norm vanishes exactly for the solutions of the discrete equation. -/
theorem discNorm_eq_zero_iff (κ : ℝ) (n : ℕ) (x : ℤ → E) :
    discNorm κ n x = 0 ↔ ∀ j : ℤ, 0 < j → j < n → discOp κ x j = 0 := by
  rw [discNorm, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  simp

lemma discNorm_of_smul {κ c : ℝ} {n : ℕ} {x z : ℤ → E}
    (h : ∀ j, discOp κ x j = c • discOp κ z j) : discNorm κ n x = |c| * discNorm κ n z := by
  have h1 : ∑ j ∈ Finset.Ioo (0 : ℤ) n, ‖discOp κ x j‖ ^ 2 =
      c ^ 2 * ∑ j ∈ Finset.Ioo (0 : ℤ) n, ‖discOp κ z j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [discNorm, h1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, discNorm]

lemma discNorm_pos {κ : ℝ} {n : ℕ} (hn : 2 ≤ n) {x : ℤ → E} (h : discOp κ x 1 ≠ 0) :
    0 < discNorm κ n x :=
  (discNorm_nonneg κ n x).lt_of_ne fun h0 =>
    h ((discNorm_eq_zero_iff κ n x).1 h0.symm 1 one_pos (by omega))

/-! ### Falsification -/

/-- An increasing sequence with `Δ_disc^κ` a nonzero constant: `j` for `κ ≠ 0` and `j²` for
`κ = 0`. -/
noncomputable def ramp (κ : ℝ) (j : ℤ) : ℝ := if κ = 0 then (j : ℝ) ^ 2 else j

lemma discOp_ramp (κ : ℝ) (j : ℤ) : discOp κ (ramp κ) j = if κ = 0 then -2 else κ := by
  unfold ramp discOp
  split_ifs with h
  · simp only [h, smul_eq_mul]; push_cast; ring
  · simp only [smul_eq_mul]; push_cast; ring

lemma ramp_nonneg (κ : ℝ) {j : ℤ} (hj : 0 ≤ j) : 0 ≤ ramp κ j := by
  have : (0 : ℝ) ≤ j := by exact_mod_cast hj
  unfold ramp; split_ifs <;> positivity

open Classical in
/-- **Section 5, "Falsification": a small norm at position `0` does not refute harmonicity.** Let
`|κ| < 2` and let the context have the positions `0, …, n`, `n ≥ 2`. There are activations `x l j`
for which the norm of `Δ_disc^κ x` strictly decreases to `0` with the layer, and which converge to a
solution of `Δ_disc^κ x = 0`, so that Hypothesis 3.1 holds for every number of layers. But at every
layer the norm at position `0` is the smallest of all, so Hypothesis 3.2 fails. -/
theorem harmonicity_not_sink {κ : ℝ} (h : |κ| < 2) {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : ℕ → ℤ → ℝ, Tendsto (fun l => discNorm κ n (x l)) atTop (𝓝 0) ∧
      (∃ x' : ℤ → ℝ, (∀ j, discOp κ x' j = 0) ∧
        ∀ j, Tendsto (fun l => x l j) atTop (𝓝 (x' j))) ∧
      (∀ l, ∀ j : ℤ, 0 < j → |x l 0| < |x l j|) ∧
      ∀ N, LayerwiseHarmonicity κ n N x ∧ ¬ AttentionSink n N x := by
  have hg := geo_strictMono (ratio_pos h)
  set x' : ℤ → ℝ := fun j => 1 + geo (ratio κ) j with hx'
  set x : ℕ → ℤ → ℝ := fun l j => x' j + ((1 / 2 : ℝ) ^ l) • ramp κ j with hx
  have h0 : ∀ j, discOp κ x' j = 0 := fun j => by
    rw [hx', discOp_add, discOp_const, discOp_geo h, add_zero]
  have hD : ∀ l, discNorm κ n (x l) = (1 / 2 : ℝ) ^ l * discNorm κ n (ramp κ) := fun l => by
    rw [discNorm_of_smul (c := (1 / 2 : ℝ) ^ l) (z := ramp κ) fun j => ?_,
      abs_of_nonneg (by positivity)]
    rw [hx, discOp_add, discOp_smul, h0, zero_add]
  have hpos : 0 < discNorm κ n (ramp κ) := discNorm_pos hn (by
    rw [discOp_ramp]; split_ifs with h1
    · norm_num
    · exact h1)
  have hlim : Tendsto (fun l : ℕ => (1 / 2 : ℝ) ^ l) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hx0 : ∀ l, x l 0 = 1 := fun l => by simp [hx, hx', geo_zero, ramp]
  have hlt : ∀ l, ∀ j : ℤ, 0 < j → |x l 0| < |x l j| := fun l j hj => by
    have h1 := hg hj
    rw [geo_zero] at h1
    have h2 : 0 ≤ (1 / 2 : ℝ) ^ l * ramp κ j := mul_nonneg (by positivity) (ramp_nonneg κ hj.le)
    have h3 : 1 < x l j := by simp only [hx, hx', smul_eq_mul]; linarith
    rw [hx0, abs_one, abs_of_pos (by linarith)]
    exact h3
  refine ⟨x, ?_, ⟨x', h0, fun j => ?_⟩, hlt, fun N => ⟨fun a _ b _ hab => ?_, ?_⟩⟩
  · simp only [hD]
    simpa using hlim.mul_const (discNorm κ n (ramp κ))
  · simpa [hx] using (hlim.mul_const (ramp κ j)).const_add (x' j)
  · simp only [hD]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hab) hpos
  · rw [AttentionSink, Finset.filter_eq_empty_iff.2 fun l _ hl => ?_]
    · simp
    · have h1 := hl 1 one_pos (by omega)
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
      exact lt_asymm h1 (hlt l 1 one_pos)

open Classical in
/-- **The converse fails too**: Hypothesis 3.2 can hold at every layer while the norm of
`Δ_disc^κ x` strictly increases with the layer. -/
theorem sink_not_harmonicity {κ : ℝ} (h : |κ| < 2) {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : ℕ → ℤ → ℝ, StrictMono (fun l => discNorm κ n (x l)) ∧
      ∀ N, AttentionSink n N x ∧ (1 ≤ N → ¬ LayerwiseHarmonicity κ n N x) := by
  set δ : ℤ → ℝ := fun j => if j = 0 then 1 else 0 with hδ
  have hpos : 0 < discNorm κ n δ := discNorm_pos hn (by
    have h1 := (abs_lt.1 h).1
    have h2 : discOp κ δ 1 = -(1 + κ / 2) := by simp [discOp, hδ]; ring
    rw [h2]
    intro h3; linarith)
  set x : ℕ → ℤ → ℝ := fun l j => ((l : ℝ) + 1) • δ j with hx
  have hD : ∀ l, discNorm κ n (x l) = ((l : ℝ) + 1) * discNorm κ n δ := fun l => by
    rw [discNorm_of_smul (c := (l : ℝ) + 1) (z := δ) fun j => discOp_smul _ _ _ _,
      abs_of_pos (by positivity)]
  have hmono : StrictMono (fun l => discNorm κ n (x l)) := fun a b hab => by
    simp only [hD]
    have : (a : ℝ) < b := by exact_mod_cast hab
    exact mul_lt_mul_of_pos_right (by linarith) hpos
  refine ⟨x, hmono, fun N => ⟨?_, fun hN h1 => ?_⟩⟩
  · have h1 : ∀ l : ℕ, ∀ j : ℤ, 0 < j → ‖x l j‖ < ‖x l 0‖ := fun l j hj => by
      have h1 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
      simp [hx, hδ, hj.ne', h1.ne']
    rw [AttentionSink, Finset.filter_true_of_mem fun l _ j hj _ => h1 l j hj, Finset.card_range]
    omega
  · exact lt_asymm (hmono one_pos) (h1 (mem_Iic.2 (Nat.zero_le N)) (mem_Iic.2 hN) one_pos)

/-- **Section 5, "Falsification", the first sentence**: if the norm of `Δ_disc^κ x` does not
decrease somewhere between two layers, then Hypothesis 3.1 fails. -/
theorem increase_refutes {κ : ℝ} {n N : ℕ} {x : ℕ → ℤ → E} {l l' : ℕ} (hl : l < l') (hl' : l' ≤ N)
    (h : discNorm κ n (x l) ≤ discNorm κ n (x l')) : ¬ LayerwiseHarmonicity κ n N x := fun h1 =>
  not_lt.2 h (h1 (mem_Iic.2 (hl.le.trans hl')) (mem_Iic.2 hl') hl)

/-- **Section 5, "Falsification", what the norms by position do refute.** If the norm at an interior
position is larger than the norms at both ends, then `Δ_disc^κ x ≠ 0` for every `κ` with
`|κ| ≤ 2`. -/
theorem interior_max_refutes {κ : ℝ} (h : |κ| ≤ 2) {n : ℕ} {x : ℤ → E} {j : ℤ} (h0 : 0 < j)
    (hj : j < n) (hmax : max ‖x 0‖ ‖x n‖ < ‖x j‖) : 0 < discNorm κ n x :=
  (discNorm_nonneg κ n x).lt_of_ne fun h1 =>
    not_le.2 hmax (disc_max_principle h ((discNorm_eq_zero_iff κ n x).1 h1.symm) h0.le hj.le)

lemma norm_discOp_le_discNorm (κ : ℝ) (n : ℕ) (x : ℤ → E) {j : ℤ} (h0 : 0 < j) (hj : j < n) :
    ‖discOp κ x j‖ ≤ discNorm κ n x :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖discOp κ x j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_Ioo.2 ⟨h0, hj⟩))

/-- **Section 5, "Falsification", with a bound.** For `|κ| ≤ 2` an interior norm exceeds the larger
of the two norms at the ends by at most `(n²/2) ‖Δ_disc^κ x‖`. So the norms by position give a lower
bound for the norm of `Δ_disc^κ x`. -/
theorem interior_max_bound {κ : ℝ} (h : |κ| ≤ 2) {n : ℕ} {x : ℤ → E} {j : ℤ} (h0 : 0 ≤ j)
    (hj : j ≤ n) : ‖x j‖ ≤ max ‖x 0‖ ‖x n‖ + (n : ℝ) ^ 2 / 2 * discNorm κ n x :=
  disc_max_principle_error h (discNorm_nonneg κ n x)
    (fun _ h1 h2 => norm_discOp_le_discNorm κ n x h1 h2) h0 hj

/-- **What refutes the second sentence of Hypothesis 3.1.** Let `|κ| ≤ 2`. If at infinitely many
layers some interior norm is larger by at least `δ > 0` than the norms at both ends, then the norm
of `Δ_disc^κ x` does not tend to zero with the layer. -/
theorem interior_max_refutes_convergence {κ : ℝ} (h : |κ| ≤ 2) {n : ℕ} {x : ℕ → ℤ → E} {δ : ℝ}
    (hδ : 0 < δ) (hmax : ∃ᶠ l in atTop, ∃ j : ℤ, 0 ≤ j ∧ j ≤ n ∧
      max ‖x l 0‖ ‖x l n‖ + δ ≤ ‖x l j‖) :
    ¬ Tendsto (fun l => discNorm κ n (x l)) atTop (𝓝 0) := fun hlim => by
  have h1 := hlim.const_mul ((n : ℝ) ^ 2 / 2)
  rw [mul_zero] at h1
  obtain ⟨l, ⟨j, h0, hj, h2⟩, h3⟩ := (hmax.and_eventually (h1.eventually (gt_mem_nhds hδ))).exists
  have h4 := interior_max_bound h (x := x l) h0 hj
  linarith

/-! ### The step of the discretization -/

/-- The discrete operator on an exponential function. -/
lemma discOp_exp (κ μ : ℝ) (j : ℤ) : discOp κ (fun j : ℤ => Real.exp (μ * j)) j =
    (κ * Real.sinh μ - 2 * (Real.cosh μ - 1)) * Real.exp (μ * j) := by
  have e1 : Real.exp (μ * ((j + 1 : ℤ) : ℝ)) = Real.exp μ * Real.exp (μ * j) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have e2 : Real.exp (μ * ((j - 1 : ℤ) : ℝ)) = Real.exp (-μ) * Real.exp (μ * j) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [discOp, e1, e2, Real.sinh_eq, Real.cosh_eq, smul_eq_mul, smul_eq_mul]
  ring

/-- `sinh t < t cosh t` for `t > 0`. -/
lemma sinh_lt_mul_cosh {t : ℝ} (ht : 0 < t) : Real.sinh t < t * Real.cosh t := by
  have hd : ∀ t, HasDerivAt (fun t => t * Real.cosh t - Real.sinh t) (t * Real.sinh t) t :=
    fun t => (((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub
      (Real.hasDerivAt_sinh t)).congr_deriv (by simp)
  have h : StrictMonoOn (fun t => t * Real.cosh t - Real.sinh t) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    exact mul_pos ht (Real.sinh_pos_iff.2 ht)
  have h1 := h self_mem_Ici ht.le ht
  simp only [zero_mul, Real.sinh_zero, sub_self] at h1
  linarith

lemma residual_pos {μ : ℝ} (hμ : μ ≠ 0) : 0 < μ * Real.sinh μ - 2 * (Real.cosh μ - 1) := by
  have key : ∀ t : ℝ, 0 < t → 0 < t * Real.sinh t - 2 * (Real.cosh t - 1) := by
    intro t ht
    have h1 := sinh_lt_mul_cosh (half_pos ht)
    have h2 := Real.sinh_pos_iff.2 (half_pos ht)
    have h3 : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
      rw [← Real.sinh_two_mul]; congr 1; ring
    have h4 : Real.cosh t = Real.cosh (t / 2) ^ 2 + Real.sinh (t / 2) ^ 2 := by
      rw [← Real.cosh_two_mul]; congr 1; ring
    have h5 := Real.cosh_sq (t / 2)
    have h6 : t * Real.sinh t - 2 * (Real.cosh t - 1) =
        4 * (Real.sinh (t / 2) * (t / 2 * Real.cosh (t / 2) - Real.sinh (t / 2))) := by
      rw [h3, h4]; linear_combination -2 * h5
    rw [h6]
    exact mul_pos four_pos (mul_pos h2 (by linarith))
  rcases lt_or_gt_of_ne hμ with h | h
  · have := key (-μ) (by linarith)
    rwa [Real.sinh_neg, Real.cosh_neg, neg_mul_neg] at this
  · exact key μ h

/-- **The step of the discretization.** Let `μ = (k-1)α ≠ 0`. In positions, `y = e^{-αj}`, the
solution `A + B y^{1-k}` of `L_k u = 0` is `x_j = A + B e^{μj}`. The discrete operator with
`κ = 2tanh(μ/2)` vanishes on it. With the value `κ = μ` of the differential operator it is
`B (μ sinh μ - 2(cosh μ - 1)) e^{μj}`, which is not zero unless `B = 0`. The note counts the
positions from the oldest unit, `y = e^{-α(n-j)}`. This is the case of `-α`, with another `B`. -/
theorem stencil_step {k α : ℝ} (hμ : (k - 1) * α ≠ 0) (A B : ℝ) :
    (∀ j : ℤ, A + B * Real.exp (-α * j) ^ (1 - k) = A + B * Real.exp ((k - 1) * α * j)) ∧
    (∀ j : ℤ, discOp (2 * Real.tanh ((k - 1) * α / 2))
      (fun j : ℤ => A + B * Real.exp ((k - 1) * α * j)) j = 0) ∧
    (∀ j : ℤ, discOp ((k - 1) * α) (fun j : ℤ => A + B * Real.exp ((k - 1) * α * j)) j =
      B * ((k - 1) * α * Real.sinh ((k - 1) * α) - 2 * (Real.cosh ((k - 1) * α) - 1)) *
        Real.exp ((k - 1) * α * j)) ∧
    0 < (k - 1) * α * Real.sinh ((k - 1) * α) - 2 * (Real.cosh ((k - 1) * α) - 1) := by
  set μ := (k - 1) * α with hμ'
  have key : ∀ (κ : ℝ) (j : ℤ), discOp κ (fun j : ℤ => A + B * Real.exp (μ * j)) j =
      B * ((κ * Real.sinh μ - 2 * (Real.cosh μ - 1)) * Real.exp (μ * j)) := fun κ j => by
    have h := discOp_add κ (fun _ => A) (fun j : ℤ => B • Real.exp (μ * j)) j
    rw [discOp_const, zero_add, discOp_smul, discOp_exp, smul_eq_mul] at h
    simpa only [smul_eq_mul] using h
  refine ⟨fun j => ?_, fun j => ?_, fun j => by rw [key]; ring, residual_pos hμ⟩
  · rw [← Real.exp_mul]; congr 3; rw [hμ']; ring
  · have h1 : Real.sinh μ = 2 * Real.sinh (μ / 2) * Real.cosh (μ / 2) := by
      rw [← Real.sinh_two_mul]; congr 1; ring
    have h2 : Real.cosh μ = Real.cosh (μ / 2) ^ 2 + Real.sinh (μ / 2) ^ 2 := by
      rw [← Real.cosh_two_mul]; congr 1; ring
    have h3 := Real.cosh_sq (μ / 2)
    have h4 : 2 * Real.tanh (μ / 2) * Real.sinh μ - 2 * (Real.cosh μ - 1) = 0 := by
      have h5 : Real.tanh (μ / 2) * Real.cosh (μ / 2) = Real.sinh (μ / 2) := by
        rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos _).ne']
      rw [h1, h2]
      linear_combination 4 * Real.sinh (μ / 2) * h5 - 2 * h3
    rw [key, h4]; ring

end HarmonicCompletion
