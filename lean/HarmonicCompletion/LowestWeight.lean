/-
"Research Note: The Transformer as Harmonic Completion Solver", Section 2.3: the symbol
`σ̂(ξ) = |Γ(k/2+iξ)|²/Γ(k)` is the dilation spectral density of the lowest-weight vector of the
weight-`k` discrete series of `SL(2,ℝ)`.

The model is the space `A²_k(ℍ)`, `k > 1`, on which a real matrix `(a, b; c, d)` with the
determinant `1` acts by the isometry `(cτ+d)^{-k} F((aτ+b)/(cτ+d))` (`slashR` in
`ClassicalFoundations`). The file computes the derived action of the Lie algebra on holomorphic
functions, and shows that
`v = (τ+i)^{-k}` is a lowest-weight vector: the rotation by `θ` multiplies it by `e^{-ikθ}`, the
operator that lowers the weight by `2` annihilates it, and it is the only holomorphic function with
the last property, up to a factor.

For the dilations `(π_u F)(τ) = e^{ku/2} F(e^u τ)` the library `ClassicalFoundations` has
`⟨v, π_u v⟩ = C (2cosh(u/2))^{-k}` and the Fourier transform of this function. Together they say
that `C σ̂(ξ) dξ/2π` is the spectral measure of the dilations in the vector `v`. It is the only
finite measure whose Fourier transform is the matrix coefficient.
-/
import ClassicalFoundations.CompletionTheorem
import ClassicalFoundations.SlashAction
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

namespace HarmonicCompletion

open Complex Set Filter Topology ComplexConjugate MeasureTheory ContextShadow ClassicalFoundations
open EichlerKernel (symb)
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {k : ℝ} {F : ℂ → ℂ} {τ : ℂ}

/-! ### The derived action -/

/-- The action of a complex `2 × 2` matrix `X` on holomorphic functions, in weight `k`:
`(X₀₁ + (X₀₀ - X₁₁)τ - X₁₀ τ²) F'(τ) - k (X₁₀ τ + X₁₁) F(τ)`. For real `X` with trace zero it is the
derivative of the action of the group, by `hasDerivAt_slashR`. -/
noncomputable def derAct (k : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  (X 0 1 + (X 0 0 - X 1 1) * τ - X 1 0 * τ ^ 2) * deriv F τ - k * (X 1 0 * τ + X 1 1) * F τ

/-- **The derived action.** Let `(a, b; c, d)` be a curve of real matrices through the identity at
`t = 0`, with the derivative `X` there. Then the derivative at `t = 0` of
`(cτ+d)^{-k} F((aτ+b)/(cτ+d))` is `derAct k X F τ`, for `F` holomorphic at `τ`. -/
theorem hasDerivAt_slashR (k : ℝ) (hF : DifferentiableAt ℂ F τ) {a b c d : ℝ → ℝ}
    {a' b' c' d' : ℝ} (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0) (hc : HasDerivAt c c' 0)
    (hd : HasDerivAt d d' 0) (a0 : a 0 = 1) (b0 : b 0 = 0) (c0 : c 0 = 0) (d0 : d 0 = 1) :
    HasDerivAt (fun t => slashR k (a t) (b t) (c t) (d t) F τ)
      (derAct k !![(a' : ℂ), b'; c', d'] F τ) 0 := by
  have h1 : HasDerivAt (fun t => moebDen (c t) (d t) τ) (c' * τ + d') 0 :=
    (hc.ofReal_comp.mul_const τ).add hd.ofReal_comp
  have h2 : HasDerivAt (fun t => (a t : ℂ) * τ + b t) (a' * τ + b') 0 :=
    (ha.ofReal_comp.mul_const τ).add hb.ofReal_comp
  have e1 : moebDen (c 0) (d 0) τ = 1 := by simp [moebDen, c0, d0]
  have h3 : HasDerivAt (fun t => moeb (a t) (b t) (c t) (d t) τ)
      (a' * τ + b' - τ * (c' * τ + d')) 0 := by
    have h := h2.div h1 (by rw [e1]; exact one_ne_zero)
    refine h.congr_deriv ?_
    rw [e1, a0, b0]; push_cast; ring
  have e2 : moeb (a 0) (b 0) (c 0) (d 0) τ = τ := by simp [moeb, moebDen, a0, b0, c0, d0]
  have h4 : HasDerivAt (fun t => F (moeb (a t) (b t) (c t) (d t) τ))
      (deriv F τ * (a' * τ + b' - τ * (c' * τ + d'))) 0 := by
    refine HasDerivAt.comp (0 : ℝ) (h₂ := F) ?_ h3
    rw [e2]; exact hF.hasDerivAt
  have h5 : HasDerivAt (fun t => moebDen (c t) (d t) τ ^ (-(k : ℂ)))
      (-(k : ℂ) * (c' * τ + d')) 0 := by
    have h : HasDerivAt (fun z : ℂ => z ^ (-(k : ℂ))) (-(k : ℂ)) (moebDen (c 0) (d 0) τ) := by
      rw [e1]
      simpa using (hasDerivAt_id (1 : ℂ)).cpow_const (c := -(k : ℂ)) (.inl (by simp))
    exact HasDerivAt.comp (0 : ℝ) (h₂ := fun z : ℂ => z ^ (-(k : ℂ))) h h1
  refine (h5.mul h4).congr_deriv ?_
  rw [e1, e2, derAct]
  simp
  ring

/-- The matrix `i (0, -1; 1, 0)`. In the derived action it is `i` times the derivative of the
rotations `(cos θ, -sin θ; sin θ, cos θ)`. A function with the eigenvalue `m` has weight `m`. -/
def rotGen : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]

/-- The matrix `½ (1, i; i, -1)`, which lowers the weight by `2`. -/
noncomputable def lowerGen : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, I / 2; I / 2, -1 / 2]

/-- The matrix `½ (1, -i; -i, -1)`, which raises the weight by `2`. -/
noncomputable def raiseGen : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, -I / 2; -I / 2, -1 / 2]

/-- The derived action of a commutator. The action of the group is a right action, so the order is
reversed: `X(YF) - Y(XF) = (YX - XY)F`. -/
theorem derAct_comm (k : ℝ) (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hτ : 0 < τ.im) :
    derAct k X (derAct k Y F) τ - derAct k Y (derAct k X F) τ = derAct k (Y * X - X * Y) F τ := by
  have hU := isOpen_upperHalfPlaneSet.mem_nhds hτ
  have h1 : HasDerivAt F (deriv F τ) τ := (hF.differentiableAt hU).hasDerivAt
  have h2 : HasDerivAt (deriv F) (deriv (deriv F) τ) τ :=
    ((hF.deriv isOpen_upperHalfPlaneSet).differentiableAt hU).hasDerivAt
  have key : ∀ Z : Matrix (Fin 2) (Fin 2) ℂ, deriv (derAct k Z F) τ =
      ((Z 0 0 - Z 1 1) - 2 * Z 1 0 * τ) * deriv F τ +
        (Z 0 1 + (Z 0 0 - Z 1 1) * τ - Z 1 0 * τ ^ 2) * deriv (deriv F) τ -
        (k * Z 1 0 * F τ + k * (Z 1 0 * τ + Z 1 1) * deriv F τ) := by
    intro Z
    have p1 : HasDerivAt (fun τ => Z 0 1 + (Z 0 0 - Z 1 1) * τ - Z 1 0 * τ ^ 2)
        ((Z 0 0 - Z 1 1) - 2 * Z 1 0 * τ) τ := by
      have := (((hasDerivAt_id τ).const_mul (Z 0 0 - Z 1 1)).const_add (Z 0 1)).sub
        ((hasDerivAt_pow 2 τ).const_mul (Z 1 0))
      refine this.congr_deriv ?_
      simp; ring
    have p2 : HasDerivAt (fun τ => (k : ℂ) * (Z 1 0 * τ + Z 1 1)) (k * Z 1 0) τ := by
      have := (((hasDerivAt_id τ).const_mul (Z 1 0)).add_const (Z 1 1)).const_mul (k : ℂ)
      refine this.congr_deriv ?_
      simp
    exact ((p1.mul h2).sub (p2.mul h1)).deriv
  simp only [derAct] at key ⊢
  rw [key X, key Y]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- **`lowerGen` lowers the weight by `2` and `raiseGen` raises it by `2`.** If a holomorphic `F`
has the weight `m`, then its images have the weights `m - 2` and `m + 2`. -/
theorem weight_shift {m : ℂ} (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (h : ∀ τ : ℂ, 0 < τ.im → derAct k rotGen F τ = m * F τ) (hτ : 0 < τ.im) :
    derAct k rotGen (derAct k lowerGen F) τ = (m - 2) * derAct k lowerGen F τ ∧
      derAct k rotGen (derAct k raiseGen F) τ = (m + 2) * derAct k raiseGen F τ := by
  have hU := isOpen_upperHalfPlaneSet.mem_nhds hτ
  -- an element of the Lie algebra acts on `rotGen F = m F`
  have key : ∀ X, derAct k X (derAct k rotGen F) τ = m * derAct k X F τ := fun X => by
    have h1 : derAct k rotGen F =ᶠ[𝓝 τ] fun τ => m * F τ := (eventually_im_pos hτ).mono h
    rw [derAct, h1.deriv_eq, h1.self_of_nhds, deriv_const_mul _ (hF.differentiableAt hU), derAct]
    ring
  have e1 : lowerGen * rotGen - rotGen * lowerGen = (-2 : ℂ) • lowerGen := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lowerGen, rotGen] <;>
      ring_nf <;> simp
  have e2 : raiseGen * rotGen - rotGen * raiseGen = (2 : ℂ) • raiseGen := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [raiseGen, rotGen] <;>
      ring_nf <;> simp
  have hs : ∀ (c : ℂ) X, derAct k (c • X) F τ = c * derAct k X F τ := fun c X => by
    simp only [derAct, Matrix.smul_apply, smul_eq_mul]; ring
  constructor
  · have h1 := derAct_comm k rotGen lowerGen hF hτ
    rw [e1, hs, key] at h1
    linear_combination h1
  · have h1 := derAct_comm k rotGen raiseGen hF hτ
    rw [e2, hs, key] at h1
    linear_combination h1

/-! ### The lowest-weight vector -/

lemma add_I_im_pos (hτ : 0 < τ.im) : 0 < (τ + (1 : ℝ) * I).im := by simp; linarith

lemma hasDerivAt_kerF_one (k : ℝ) (hτ : 0 < τ.im) :
    HasDerivAt (kerF k 1) (-k * (τ + (1 : ℝ) * I) ^ (-(k : ℂ) - 1)) τ := by
  have h := ((hasDerivAt_id τ).add_const (((1 : ℝ) : ℂ) * I)).cpow_const (c := -(k : ℂ))
    (.inr (add_I_im_pos hτ).ne')
  exact h.congr_deriv (by simp)

lemma kerF_one_ne_zero (k : ℝ) (hτ : 0 < τ.im) : kerF k 1 τ ≠ 0 := by
  have h0 : τ + (1 : ℝ) * I ≠ 0 := fun h => by
    have := add_I_im_pos hτ
    rw [h] at this; simp at this
  rw [kerF, Ne, cpow_eq_zero_iff]
  exact fun h => h0 h.1

/-- `(τ + i) v' = -k v` for `v = (τ+i)^{-k}`. -/
lemma add_I_mul_deriv (k : ℝ) (hτ : 0 < τ.im) :
    (τ + I) * deriv (kerF k 1) τ = -k * kerF k 1 τ := by
  have h0 : τ + (1 : ℝ) * I ≠ 0 := fun h => by
    have := add_I_im_pos hτ
    rw [h] at this; simp at this
  rw [(hasDerivAt_kerF_one k hτ).deriv, kerF, cpow_sub _ _ h0, cpow_one]
  have h1 : τ + ((1 : ℝ) : ℂ) * I = τ + I := by simp
  rw [h1] at h0 ⊢
  field_simp

/-- **`v = (τ+i)^{-k}` is a lowest-weight vector of weight `k`.** It has the weight `k`, the
operator that lowers the weight by `2` annihilates it, and every holomorphic function on the upper
half-plane that this operator annihilates is a multiple of `v`. -/
theorem lowest_weight (k : ℝ) :
    (∀ τ : ℂ, 0 < τ.im → derAct k rotGen (kerF k 1) τ = k * kerF k 1 τ) ∧
    (∀ τ : ℂ, 0 < τ.im → derAct k lowerGen (kerF k 1) τ = 0) ∧
    ∀ F : ℂ → ℂ, DifferentiableOn ℂ F upperHalfPlaneSet →
      (∀ τ : ℂ, 0 < τ.im → derAct k lowerGen F τ = 0) →
      ∃ c : ℂ, ∀ τ : ℂ, 0 < τ.im → F τ = c * kerF k 1 τ := by
  have hne : ∀ τ : ℂ, 0 < τ.im → τ + I ≠ 0 := fun τ hτ h => by
    have := congrArg im h
    simp at this; linarith
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, fun F hF h => ?_⟩
  · have h1 := add_I_mul_deriv k hτ
    simp only [derAct, rotGen, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (-I * τ - 1) * h1 + τ * deriv (kerF k 1) τ * I_sq
  · have h1 := add_I_mul_deriv k hτ
    simp only [derAct, lowerGen, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (-I / 2 * (τ + I)) * h1 +
      ((τ + I / 2) * deriv (kerF k 1) τ + k / 2 * kerF k 1 τ) * I_sq
  -- `F / v` has the derivative zero
  · have h1 : ∀ τ : ℂ, 0 < τ.im → (τ + I) * deriv F τ = -k * F τ := fun τ hτ => by
      have h2 := h τ hτ
      simp only [derAct, lowerGen, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2
      have h3 : (τ + I) * ((τ + I) * deriv F τ + k * F τ) = 0 := by
        linear_combination (2 * I) * h2 + (τ ^ 2 * deriv F τ + k * τ * F τ) * I_sq
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 (hne τ hτ)
      · linear_combination h4
    have hv := differentiableOn_kerF k one_pos
    have h2 : ∀ τ ∈ upperHalfPlaneSet, HasDerivAt (fun τ => F τ / kerF k 1 τ) 0 τ := by
      intro τ hτ
      have hτ : 0 < τ.im := hτ
      have hU := isOpen_upperHalfPlaneSet.mem_nhds hτ
      refine ((hF.differentiableAt hU).hasDerivAt.div (hv.differentiableAt hU).hasDerivAt
        (kerF_one_ne_zero k hτ)).congr_deriv ?_
      have h3 : deriv F τ * kerF k 1 τ - F τ * deriv (kerF k 1) τ = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_left (hne τ hτ)
        linear_combination kerF k 1 τ * h1 τ hτ - F τ * add_I_mul_deriv k hτ
      rw [h3, zero_div]
    have h3 : Convex ℝ upperHalfPlaneSet := convex_halfSpace_im_gt 0
    have hI : I ∈ upperHalfPlaneSet := by rw [mem_uhp]; simp
    refine ⟨F I / kerF k 1 I, fun τ hτ => ?_⟩
    have h4 : F τ / kerF k 1 τ = F I / kerF k 1 I :=
      h3.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (f := fun τ => F τ / kerF k 1 τ)
        (fun z hz => (h2 z hz).differentiableAt.differentiableWithinAt) (fun z hz => by
          rw [(h2 z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin
            (isOpen_upperHalfPlaneSet.uniqueDiffWithinAt hz)]
          ext; simp) hτ hI
    rw [← h4, div_mul_cancel₀ _ (kerF_one_ne_zero k hτ)]

/-- **The rotations.** For `-π < θ < π` the matrix `(cos θ, -sin θ; sin θ, cos θ)` multiplies
`v = (τ+i)^{-k}` by `e^{-ikθ}`. For real `k` the principal branch of `(cτ+d)^{-k}` gives this on the
open interval; at `θ = ±π` there is a sign convention for the matrix `-1`. -/
theorem lowest_rotation (k : ℝ) {θ : ℝ} (h1 : -Real.pi < θ) (h2 : θ < Real.pi) (hτ : 0 < τ.im) :
    slashR k (Real.cos θ) (-Real.sin θ) (Real.sin θ) (Real.cos θ) (kerF k 1) τ =
      exp (-(k * θ) * I) * kerF k 1 τ := by
  have hdet : Real.cos θ * Real.cos θ - -Real.sin θ * Real.sin θ = 1 := by
    linear_combination Real.cos_sq_add_sin_sq θ
  set D := moebDen (Real.sin θ) (Real.cos θ) τ with hD
  set w := moeb (Real.cos θ) (-Real.sin θ) (Real.sin θ) (Real.cos θ) τ with hw
  have hD0 : D ≠ 0 := moebDen_ne_zero hdet hτ
  have hwim : 0 < w.im := by
    rw [hw, moeb_im hdet]
    exact div_pos hτ (by positivity)
  have hw1 := add_I_im_pos hwim
  have hτ1 := add_I_im_pos hτ
  have hw0 : w + (1 : ℝ) * I ≠ 0 := fun h => by rw [h] at hw1; simp at hw1
  have hτ0 : τ + (1 : ℝ) * I ≠ 0 := fun h => by rw [h] at hτ1; simp at hτ1
  -- `(sin θ τ + cos θ)(w + i) = e^{iθ} (τ + i)`
  have hmul : D * (w + (1 : ℝ) * I) = exp (θ * I) * (τ + (1 : ℝ) * I) := by
    rw [mul_add, hw, moeb, ← hD, mul_div_cancel₀ _ hD0, hD, moebDen, exp_mul_I]
    push_cast
    linear_combination (-(sin θ : ℂ)) * I_sq
  have hlog : log D + log (w + (1 : ℝ) * I) = θ * I + log (τ + (1 : ℝ) * I) := by
    have a1 := log_im_pos_of_im_pos hw1
    have a2 := log_im_pos_of_im_pos hτ1
    have hDim : D.im = Real.sin θ * τ.im := by
      rw [hD, moebDen, add_im, im_ofReal_mul, ofReal_im, add_zero]
    have e1 : (θ * I + log (τ + (1 : ℝ) * I)).im = θ + (log (τ + (1 : ℝ) * I)).im := by simp
    have hexp : exp (log D + log (w + (1 : ℝ) * I)) =
        exp (θ * I + log (τ + (1 : ℝ) * I)) := by
      rw [exp_add, exp_add, exp_log hD0, exp_log hw0, exp_log hτ0, hmul]
    rcases lt_trichotomy θ 0 with hθ | hθ | hθ
    · have a3 := log_im_neg_of_im_neg (z := D) (by
        rw [hDim]; exact mul_neg_of_neg_of_pos (Real.sin_neg_of_neg_of_neg_pi_lt hθ h1) hτ)
      refine eq_of_exp_eq hexp ?_ ?_ <;> rw [e1, add_im] <;> linarith [a1.1, a1.2, a2.1, a2.2]
    · have hD1 : D = 1 := by simp [hD, moebDen, hθ]
      have hw2 : w = τ := by simp [hw, moeb, moebDen, hθ]
      rw [hD1, hw2, hθ]; simp
    · have a3 := log_im_pos_of_im_pos (z := D) (by
        rw [hDim]; exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hθ h2) hτ)
      refine eq_of_exp_eq hexp ?_ ?_ <;> rw [e1, add_im] <;> linarith [a1.1, a1.2, a2.1, a2.2]
  rw [slashR, ← hD, ← hw, kerF, kerF, cpow_def_of_ne_zero hD0, cpow_def_of_ne_zero hw0,
    cpow_def_of_ne_zero hτ0, ← exp_add, ← exp_add]
  congr 1
  linear_combination (-(k : ℂ)) * hlog

/-! ### The dilations -/

/-- The dilations are the action of the diagonal matrices `(e^{u/2}, 0; 0, e^{-u/2})`. -/
theorem bergDil_eq_slashR (k u : ℝ) (F : ℂ → ℂ) (τ : ℂ) :
    bergDil k u F τ = slashR k (Real.exp (u / 2)) 0 0 (Real.exp (-(u / 2))) F τ := by
  have h1 : moebDen 0 (Real.exp (-(u / 2))) τ = (Real.exp (-(u / 2)) : ℝ) := by simp [moebDen]
  have h2 : moeb (Real.exp (u / 2)) 0 0 (Real.exp (-(u / 2))) τ = Real.exp u • τ := by
    have h3 : Real.exp u = Real.exp (u / 2) / Real.exp (-(u / 2)) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [moeb, h1, real_smul, h3]; push_cast; ring
  rw [bergDil, slashR, h1, h2, ← ofReal_neg, ← ofReal_cpow (Real.exp_pos _).le, ← Real.exp_mul]
  congr 3; ring

/-- The dilations form a one-parameter group. -/
theorem bergDil_add (k u u' : ℝ) (F : ℂ → ℂ) :
    bergDil k (u + u') F = bergDil k u (bergDil k u' F) := by
  funext τ
  rw [bergDil, bergDil, bergDil, smul_smul, ← Real.exp_add, ← mul_assoc, ← ofReal_mul,
    ← Real.exp_add, add_comm u' u]
  congr 3; ring

/-- The matrix coefficient `⟨v, π_u v⟩ = ∫ conj(v) (π_u v) (Im τ)^{k-2} dx dy` of the dilations in
the lowest-weight vector `v = (τ+i)^{-k}`. -/
noncomputable def lowestCoeff (k u : ℝ) : ℂ :=
  ∫ τ, conj (kerF k 1 τ) * bergDil k u (kerF k 1) τ ∂bergMeasure k

/-- The measure `C σ̂(ξ) dξ/2π`, with `σ̂(ξ) = |Γ(k/2+iξ)|²/Γ(k)` and `C = 4π 2^{-k}/(k-1)`. -/
noncomputable def spectralMeasure (k : ℝ) : Measure ℝ :=
  volume.withDensity fun ξ => ENNReal.ofReal (bergC k * symb k ξ / (2 * Real.pi))

lemma aemeasurable_symb (hk : 0 < k) : AEMeasurable (symb k) volume :=
  (integrable_symb hk).aestronglyMeasurable.aemeasurable

lemma isFiniteMeasure_spectralMeasure (hk : 1 < k) : IsFiniteMeasure (spectralMeasure k) := by
  refine isFiniteMeasure_withDensity_ofReal ?_
  exact (((integrable_symb (one_pos.trans hk)).const_mul (bergC k)).div_const _).2

/-- **Section 2.3, the clause in parentheses.** For `k > 1` the symbol of the balanced Eichler
kernel is the dilation spectral density of the lowest-weight vector `v = (τ+i)^{-k}` of `A²_k(ℍ)`,
up to the constant `C/2π`: a finite measure `μ` on `ℝ` satisfies `⟨v, π_u v⟩ = ∫ e^{iuξ} dμ(ξ)` for
all `u` if and only if `μ = C σ̂(ξ) dξ/2π`. Here `C σ̂` is strictly positive. For the unit vector
`v/‖v‖` the density is `2^k σ̂(ξ)/2π`, since `‖v‖² = C 2^{-k}`. -/
theorem lowest_weight_spectral_density (hk : 1 < k) :
    (∀ μ : Measure ℝ, IsFiniteMeasure μ →
      ((∀ u : ℝ, lowestCoeff k u = ∫ ξ : ℝ, exp (u * ξ * I) ∂μ) ↔ μ = spectralMeasure k)) ∧
    bergNormSq k (kerF k 1) = bergC k * 2 ^ (-k) ∧
    ∀ ξ, symb k ξ = ‖Gamma (k / 2 + ξ * I)‖ ^ 2 / Real.Gamma k ∧ 0 < symb k ξ := by
  have hk0 : 0 < k := one_pos.trans hk
  have hC := bergC_pos hk
  obtain ⟨-, hpos, hint, hinv⟩ := symbol_of_matrix_coefficient hk0
  have := isFiniteMeasure_spectralMeasure hk
  -- the matrix coefficient is the Fourier transform of the density
  have key : ∀ u : ℝ, lowestCoeff k u = ∫ ξ : ℝ, exp (u * ξ * I) ∂spectralMeasure k := by
    intro u
    rw [lowestCoeff, matrix_coefficient_bergman hk u, ofReal_mul, hinv u, spectralMeasure,
      integral_withDensity_eq_integral_toReal_smul₀
        (((aemeasurable_symb hk0).const_mul _).div_const _).ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    have h1 : 0 ≤ bergC k * symb k ξ / (2 * Real.pi) := by
      have := hpos ξ; have := Real.pi_pos; positivity
    simp only
    rw [ENNReal.toReal_ofReal h1, real_smul]
    push_cast; ring
  refine ⟨fun μ hμ => ⟨fun h => ?_, fun h u => by rw [h]; exact key u⟩, ?_, fun ξ =>
    ⟨rfl, hpos ξ⟩⟩
  · refine Measure.ext_of_charFun (funext fun u => ?_)
    rw [charFun_apply_real, charFun_apply_real, ← h u, key u]
  · have h1 := matrix_coefficient_bergman hk 0
    have h2 : ∀ τ, bergDil k 0 (kerF k 1) τ = kerF k 1 τ := fun τ => by simp [bergDil]
    simp only [h2] at h1
    rw [← ofReal_bergNormSq] at h1
    have h3 := ofReal_injective h1
    rw [h3]; simp

end HarmonicCompletion
