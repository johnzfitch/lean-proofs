/-
"Three Models, One Forcing", Sections 5 and 6, on functions: the recency operator `L_k`
(Definition 5.1), its relation to the hyperbolic Laplacian (Proposition 5.2), the Liouville map and
the Schrödinger form (Definition 5.3, Proposition 5.4), the generalized eigenfunctions, the spectral
multiplier (Definition 5.5, Theorem 5.6), the operator `P = -i(D+α_k)` (Proposition 6.2) and the
beta kernel (Theorem 6.3).

The statements here are pointwise. The unitary maps on `L²` are in `MellinModel.lean`. In the
variable `t = log y` the kernel operator is the convolution with `(2cosh(t/2))^{-k}`, whose Fourier
transform `|Γ(k/2+iξ)|²/Γ(k)` is `EichlerKernel.integral_ptFun_exp`.
-/
import EichlerKernel.Symbol
import ThreeModels.Poisson
import Mathlib.Analysis.Fourier.Inversion

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology ComplexConjugate EichlerKernel
open scoped FourierTransform

/-! ### The recency operator -/

/-- **Definition 5.1.** The Petersson recency operator `L_k = -y² ∂_y² - k y ∂_y`. -/
noncomputable def recL (k : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  -(y : ℂ) ^ 2 * deriv (deriv f) y - k * y * deriv f y

/-- `V_0(k) = k(2-k)/4`. -/
noncomputable def V0 (k : ℝ) : ℝ := k * (2 - k) / 4

/-- `V_0^{Roelcke}(k) = (k-1)²/4`. -/
noncomputable def V0R (k : ℝ) : ℝ := (k - 1) ^ 2 / 4

/-- `V_0(k) + V_0^{Roelcke}(k) = 1/4`. -/
theorem V0_add_V0R (k : ℝ) : V0 k + V0R k = 1 / 4 := by rw [V0, V0R]; ring

/-- `f` is twice differentiable on `(0,∞)`. -/
def TwiceDiff (f : ℝ → ℂ) : Prop :=
  (∀ y, 0 < y → DifferentiableAt ℝ f y) ∧ ∀ y, 0 < y → DifferentiableAt ℝ (deriv f) y

lemma hasDerivAt_rpowC (a : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => ((t ^ a : ℝ) : ℂ)) ((a * y ^ (a - 1) : ℝ) : ℂ) y :=
  (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).ofReal_comp

/-- **Definition 5.1**, the divergence form `L_k f = -y^{2-k} ∂_y (y^k ∂_y f)`. -/
theorem recL_divergence (k : ℝ) {f : ℝ → ℂ} (hf : TwiceDiff f) {y : ℝ} (hy : 0 < y) :
    recL k f y =
      -((y ^ (2 - k) : ℝ) : ℂ) * deriv (fun t : ℝ => ((t ^ k : ℝ) : ℂ) * deriv f t) y := by
  have h := (hasDerivAt_rpowC k hy).fun_mul (hf.2 y hy).hasDerivAt
  have e1 : ((y ^ (2 - k) : ℝ) : ℂ) * ((y ^ k : ℝ) : ℂ) = (y : ℂ) ^ 2 := by
    rw [← ofReal_mul, ← Real.rpow_add hy, sub_add_cancel, Real.rpow_two, ofReal_pow]
  have e2 : ((y ^ (2 - k) : ℝ) : ℂ) * ((y ^ (k - 1) : ℝ) : ℂ) = y := by
    rw [← ofReal_mul, ← Real.rpow_add hy]; norm_num
  rw [h.deriv, recL]
  push_cast at e1 e2 ⊢
  linear_combination deriv (deriv f) y * e1 + k * deriv f y * e2

/-- **Proposition 5.2, first statement**: on functions of `y` alone the weight-`k` hyperbolic
Laplacian is `-y² ∂_y²`. -/
theorem laplacian_of_im (k : ℝ) (F : ℝ → ℂ) (z : ℂ) :
    laplacian k (fun z => F z.im) z = -(z.im : ℂ) ^ 2 * deriv (deriv F) z.im := by
  have hx : ∀ G : ℝ → ℂ, dx (fun z => G z.im) = fun _ => 0 := by
    intro G; funext w; simp [dx]
  have hy : ∀ G : ℝ → ℂ, dy (fun z => G z.im) = fun w => deriv G w.im := by
    intro G; funext w
    have e : (fun t : ℝ => G (w + t * I).im) = fun t => G (w.im + t) := by funext t; simp
    rw [dy, e]
    simpa using deriv_comp_const_add (f := G) w.im 0
  rw [laplacian, hx, hy, hy]
  simp [dx]

lemma TwiceDiff.eventually {f : ℝ → ℂ} (hf : TwiceDiff f) {y : ℝ} (hy : 0 < y) :
    ∀ᶠ t in 𝓝 y, 0 < t ∧ HasDerivAt f (deriv f t) t := by
  filter_upwards [lt_mem_nhds hy] with t ht using ⟨ht, (hf.1 t ht).hasDerivAt⟩

/-- **Proposition 5.2, second statement**: `L_k + V_0(k) = y^{-k/2} (-y² ∂_y²) y^{k/2}`. -/
theorem recL_conj (k : ℝ) {f : ℝ → ℂ} (hf : TwiceDiff f) {y : ℝ} (hy : 0 < y) :
    recL k f y + V0 k * f y = ((y ^ (-(k / 2)) : ℝ) : ℂ) *
      (-(y : ℂ) ^ 2 * deriv (deriv fun t : ℝ => ((t ^ (k / 2) : ℝ) : ℂ) * f t) y) := by
  have h1 : deriv (fun t : ℝ => ((t ^ (k / 2) : ℝ) : ℂ) * f t) =ᶠ[𝓝 y] fun t =>
      ((k / 2 * t ^ (k / 2 - 1) : ℝ) : ℂ) * f t + ((t ^ (k / 2) : ℝ) : ℂ) * deriv f t := by
    filter_upwards [hf.eventually hy] with t ht
    exact ((hasDerivAt_rpowC _ ht.1).fun_mul ht.2).deriv
  have h2 : HasDerivAt (fun t : ℝ => ((k / 2 * t ^ (k / 2 - 1) : ℝ) : ℂ))
      ((k / 2 * ((k / 2 - 1) * y ^ (k / 2 - 1 - 1)) : ℝ) : ℂ) y :=
    ((Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_mul (k / 2)).ofReal_comp
  have h3 := (h2.fun_mul (hf.1 y hy).hasDerivAt).fun_add
    ((hasDerivAt_rpowC (k / 2) hy).fun_mul (hf.2 y hy).hasDerivAt)
  rw [h1.deriv_eq, h3.deriv, recL, V0]
  have e : ∀ a : ℝ, ((y ^ (-(k / 2)) : ℝ) : ℂ) * ((y ^ (k / 2 - a) : ℝ) : ℂ) =
      ((y ^ (-a) : ℝ) : ℂ) := fun a => by rw [← ofReal_mul, ← Real.rpow_add hy]; congr 2; ring
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 : ((y ^ (-1 : ℝ) : ℝ) : ℂ) = (y : ℂ)⁻¹ := by rw [Real.rpow_neg_one, ofReal_inv]
  have e4 : ((y ^ (-2 : ℝ) : ℝ) : ℂ) = ((y : ℂ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hy.le, Real.rpow_two, ofReal_inv, ofReal_pow]
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  rw [sub_zero, neg_zero, Real.rpow_zero, ofReal_one] at e0
  rw [show k / 2 - 1 - 1 = k / 2 - 2 by ring]
  rw [e3] at e1
  rw [e4] at e2
  have f1 : (y : ℂ) ^ 2 * (y : ℂ)⁻¹ = y := by field_simp
  have f2 : (y : ℂ) ^ 2 * ((y : ℂ) ^ 2)⁻¹ = 1 := by field_simp
  push_cast at e0 e1 e2 ⊢
  linear_combination (y : ℂ) ^ 2 * deriv (deriv f) y * e0 + k * (y : ℂ) ^ 2 * deriv f y * e1 +
    (k / 2) * (k / 2 - 1) * (y : ℂ) ^ 2 * f y * e2 + k * deriv f y * f1 +
    (k / 2) * (k / 2 - 1) * f y * f2

/-! ### The Liouville map -/

/-- **Definition 5.3.** `(V_k f)(t) = e^{(k-1)t/2} f(e^t)`. -/
noncomputable def vk (k : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((Real.exp ((k - 1) / 2 * t) : ℝ) : ℂ) * f (Real.exp t)

/-- The inverse map `(V_k^{-1} g)(y) = y^{-(k-1)/2} g(log y)`. -/
noncomputable def vkInv (k : ℝ) (g : ℝ → ℂ) (y : ℝ) : ℂ :=
  ((y ^ (-((k - 1) / 2)) : ℝ) : ℂ) * g (Real.log y)

lemma vk_vkInv (k : ℝ) (g : ℝ → ℂ) : vk k (vkInv k g) = g := by
  funext t
  rw [vk, vkInv, ← mul_assoc, ← ofReal_mul, Real.log_exp, ← Real.exp_mul, ← Real.exp_add]
  rw [show (k - 1) / 2 * t + t * -((k - 1) / 2) = 0 by ring, Real.exp_zero, ofReal_one, one_mul]

lemma vkInv_vk (k : ℝ) (f : ℝ → ℂ) {y : ℝ} (hy : 0 < y) : vkInv k (vk k f) y = f y := by
  rw [vkInv, vk, ← mul_assoc, ← ofReal_mul, Real.exp_log hy, Real.rpow_def_of_pos hy,
    ← Real.exp_add]
  rw [show Real.log y * -((k - 1) / 2) + (k - 1) / 2 * Real.log y = 0 by ring, Real.exp_zero,
    ofReal_one, one_mul]

lemma hasDerivAt_vk (k : ℝ) {f : ℝ → ℂ} {t : ℝ} {f' : ℂ} (hf : HasDerivAt f f' (Real.exp t)) :
    HasDerivAt (vk k f) (((Real.exp ((k - 1) / 2 * t) : ℝ) : ℂ) *
      (Real.exp t * f' + (k - 1) / 2 * f (Real.exp t))) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((Real.exp ((k - 1) / 2 * t) : ℝ) : ℂ))
      ((Real.exp ((k - 1) / 2 * t) * ((k - 1) / 2 * 1) : ℝ) : ℂ) t :=
    ((hasDerivAt_id' t).const_mul ((k - 1) / 2)).exp.ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => f (Real.exp t)) (Real.exp t • f') t :=
    hf.scomp t (Real.hasDerivAt_exp t)
  refine (h1.fun_mul h2).congr_deriv ?_
  rw [real_smul]
  push_cast
  ring

lemma deriv_vk (k : ℝ) {f : ℝ → ℂ} (hf : ∀ y, 0 < y → DifferentiableAt ℝ f y) :
    deriv (vk k f) = vk k fun y => y * deriv f y + (k - 1) / 2 * f y := by
  funext t
  rw [(hasDerivAt_vk k (hf _ (Real.exp_pos t)).hasDerivAt).deriv, vk]

/-! ### The operators `P` and `C` -/

/-- `P_{A,k} = -i(D + α_k)`, `D = y ∂_y`, `α_k = (k-1)/2`. -/
noncomputable def pA (k : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  -I * (y * deriv f y + (k - 1) / 2 * f y)

lemma pA_twice (k : ℝ) {f : ℝ → ℂ} (hf : TwiceDiff f) {y : ℝ} (hy : 0 < y) :
    pA k (pA k f) y = recL k f y - V0R k * f y := by
  have h1 : HasDerivAt (pA k f) (-I * ((1 * deriv f y + y * deriv (deriv f) y) +
      (k - 1) / 2 * deriv f y)) y := by
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := (hasDerivAt_id' y).ofReal_comp
    exact (((h2.fun_mul (hf.2 y hy).hasDerivAt).fun_add
      ((hf.1 y hy).hasDerivAt.const_mul _)).const_mul _)
  rw [pA, h1.deriv, pA, recL, V0R]
  push_cast
  linear_combination ((y : ℂ) * (deriv f y + y * deriv (deriv f) y + (k - 1) / 2 * deriv f y) +
    (k - 1) / 2 * (y * deriv f y + (k - 1) / 2 * f y)) * I_sq

/-- **Proposition 6.2, the Casimir operator**: `P² + 1/4 = L_k + V_0(k)`. -/
theorem casimir_eq (k : ℝ) {f : ℝ → ℂ} (hf : TwiceDiff f) {y : ℝ} (hy : 0 < y) :
    pA k (pA k f) y + 1 / 4 * f y = recL k f y + V0 k * f y := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (V0_add_V0R k)
  push_cast at h
  rw [pA_twice k hf hy]
  linear_combination -f y * h

/-- **Proposition 6.2, in the variable `t = log y`**: `V_k P V_k^{-1} = -i ∂_t`. -/
theorem vk_pA (k : ℝ) {f : ℝ → ℂ} (hf : ∀ y, 0 < y → DifferentiableAt ℝ f y) :
    vk k (pA k f) = fun t => -I * deriv (vk k f) t := by
  funext t
  rw [deriv_vk k hf, vk, vk, pA]
  ring

/-- **Proposition 5.4**: `V_k L_k V_k^{-1} = -∂_t² + (k-1)²/4`. -/
theorem vk_recL (k : ℝ) {f : ℝ → ℂ} (hf : TwiceDiff f) (t : ℝ) :
    vk k (recL k f) t = -deriv (deriv (vk k f)) t + ((k - 1) ^ 2 / 4 : ℝ) * vk k f t := by
  have hd : ∀ y, 0 < y → DifferentiableAt ℝ (pA k f) y := fun y hy => by
    have h2 : DifferentiableAt ℝ (fun t : ℝ => (t : ℂ)) y :=
      (hasDerivAt_id' y).ofReal_comp.differentiableAt
    exact ((h2.fun_mul (hf.2 y hy)).fun_add ((hf.1 y hy).const_mul _)).const_mul _
  have h1 : vk k (pA k (pA k f)) t = -deriv (deriv (vk k f)) t := by
    rw [vk_pA k hd, vk_pA k hf.1]
    simp only [deriv_const_mul_field]
    linear_combination deriv (deriv (vk k f)) t * I_sq
  have h2 : vk k (pA k (pA k f)) t = vk k (recL k f) t - V0R k * vk k f t := by
    rw [vk, pA_twice k hf (Real.exp_pos t), vk, vk]; ring
  rw [← h1, h2, V0R]
  ring

/-! ### The generalized eigenfunctions -/

/-- The generalized eigenfunction `φ_ξ(y) = y^{-(k-1)/2 + iξ}`. -/
noncomputable def phi (k ξ y : ℝ) : ℂ := (y : ℂ) ^ (-((k : ℂ) - 1) / 2 + ξ * I)

lemma hasDerivAt_cpowR (a : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ a) (a * (y : ℂ) ^ (a - 1)) y := by
  have h := (hasDerivAt_id' (y : ℂ)).cpow_const (c := a) (Or.inl (by simpa using hy))
  simpa using h.comp_ofReal

lemma deriv_cpowR (a : ℂ) {y : ℝ} (hy : 0 < y) :
    deriv (fun t : ℝ => (t : ℂ) ^ a) y = a * (y : ℂ) ^ (a - 1) := (hasDerivAt_cpowR a hy).deriv

lemma deriv2_cpowR (a : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (deriv fun t : ℝ => (t : ℂ) ^ a) (a * ((a - 1) * (y : ℂ) ^ (a - 1 - 1))) y := by
  refine ((hasDerivAt_cpowR (a - 1) hy).const_mul a).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hy] with t ht using deriv_cpowR a ht

lemma twiceDiff_cpowR (a : ℂ) : TwiceDiff fun t : ℝ => (t : ℂ) ^ a :=
  ⟨fun _ hy => (hasDerivAt_cpowR a hy).differentiableAt,
    fun _ hy => (deriv2_cpowR a hy).differentiableAt⟩

/-- **Proposition 6.2, on eigenfunctions**: `P φ_ξ = ξ φ_ξ`. -/
theorem pA_phi (k ξ : ℝ) {y : ℝ} (hy : 0 < y) : pA k (phi k ξ) y = ξ * phi k ξ y := by
  have h0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  rw [pA, show deriv (phi k ξ) y = _ from deriv_cpowR _ hy, phi, cpow_sub _ _ h0, cpow_one]
  generalize (y : ℂ) ^ (-((k : ℂ) - 1) / 2 + ξ * I) = E
  field_simp
  linear_combination -(2 * ξ * E : ℂ) * I_sq

/-- The eigenvalue of `L_k` on `φ_ξ` is `ξ² + (k-1)²/4 = s(1-s) - V_0(k)`, `s = 1/2+iξ`. -/
theorem recL_phi (k ξ : ℝ) {y : ℝ} (hy : 0 < y) :
    recL k (phi k ξ) y = ((ξ ^ 2 + (k - 1) ^ 2 / 4 : ℝ) : ℂ) * phi k ξ y ∧
    ((ξ ^ 2 + (k - 1) ^ 2 / 4 : ℝ) : ℂ) =
      (1 / 2 + ξ * I) * (1 - (1 / 2 + ξ * I)) - V0 k := by
  have h0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  constructor
  · rw [recL, show deriv (deriv (phi k ξ)) y = _ from (deriv2_cpowR _ hy).deriv,
      show deriv (phi k ξ) y = _ from deriv_cpowR _ hy, phi, cpow_sub _ _ h0, cpow_sub _ _ h0,
      cpow_one]
    generalize (y : ℂ) ^ (-((k : ℂ) - 1) / 2 + ξ * I) = E
    field_simp
    push_cast
    linear_combination -(4 * (ξ : ℂ) ^ 2 * E) * I_sq
  · rw [V0]; push_cast; linear_combination (ξ : ℂ) ^ 2 * I_sq

/-- **Proposition 6.2, the Casimir operator on eigenfunctions**: `P² + 1/4 = L_k + V_0(k)` has the
eigenvalue `ξ² + 1/4 = s(1-s)` on `φ_ξ`. -/
theorem casimir_phi (k ξ : ℝ) {y : ℝ} (hy : 0 < y) :
    recL k (phi k ξ) y + V0 k * phi k ξ y = ((ξ ^ 2 + 1 / 4 : ℝ) : ℂ) * phi k ξ y ∧
    ((ξ ^ 2 + 1 / 4 : ℝ) : ℂ) = (1 / 2 + ξ * I) * (1 - (1 / 2 + ξ * I)) := by
  constructor
  · rw [(recL_phi k ξ hy).1, V0]; push_cast; ring
  · push_cast; linear_combination (ξ : ℂ) ^ 2 * I_sq

/-- In the variable `t = log y` the eigenfunction is `e^{iξt}`. -/
lemma vk_phi (k ξ t : ℝ) : vk k (phi k ξ) t = exp (ξ * t * I) := by
  have h0 : ((Real.exp t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos t).ne'
  rw [vk, phi, cpow_def_of_ne_zero h0, ← ofReal_log (Real.exp_pos t).le, Real.log_exp, ofReal_exp,
    ← exp_add]
  congr 1
  push_cast
  ring

/-! ### The beta kernel -/

/-- **Theorem 6.3, the operator**: the half-density-normalized Petersson kernel operator
`(T̃_k f)(y) = ∫_0^∞ (yy')^{1/2} (y+y')^{-k} f(y') y'^{k-2} dy'`. -/
noncomputable def tKer (k : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ y' in Ioi (0 : ℝ),
    (((y * y') ^ (1 / 2 : ℝ) * (y + y') ^ (-k) : ℝ) : ℂ) * f y' * ((y' ^ (k - 2) : ℝ) : ℂ)

/-- The substitution `y = e^s`. -/
lemma integral_Ioi_exp (G : ℝ → ℂ) :
    ∫ y in Ioi (0 : ℝ), G y = ∫ s : ℝ, ((Real.exp s : ℝ) : ℂ) * G (Real.exp s) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn G
  rw [image_univ, Real.range_exp, setIntegral_univ] at h
  rw [h]
  exact integral_congr_ae (.of_forall fun s => by simp [abs_of_pos (Real.exp_pos s)])

/-- The kernel of `T̃_k` in the variables `t = log y`, `s = log y'`. -/
lemma kernel_exp (k t s : ℝ) :
    (Real.exp t * Real.exp s) ^ (1 / 2 : ℝ) * (Real.exp t + Real.exp s) ^ (-k) =
      Real.exp ((1 - k) / 2 * (t + s)) * ptFun k (t - s) := by
  have h1 : Real.exp t + Real.exp s = Real.exp ((t + s) / 2) * (2 * Real.cosh ((t - s) / 2)) := by
    rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero, mul_add, ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> ring
  rw [h1, Real.mul_rpow (Real.exp_pos _).le (two_cosh_pos _).le, ptFun, ← Real.exp_add,
    ← Real.exp_mul, ← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **Theorem 6.3 in the variable `t = log y`**: `V_k T̃_k V_k^{-1}` is the convolution with
`(2cosh(t/2))^{-k}`. The identity holds at every point and for every function `f`. -/
theorem vk_tKer (k : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    vk k (tKer k f) t = ∫ s, (ptFun k (t - s) : ℂ) * vk k f s := by
  rw [vk, tKer, integral_Ioi_exp, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [vk]
  rw [kernel_exp, ← Real.exp_mul]
  have h1 : Real.exp ((k - 1) / 2 * t) * Real.exp s * Real.exp ((1 - k) / 2 * (t + s)) *
      Real.exp (s * (k - 2)) = Real.exp ((k - 1) / 2 * s) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [← h1]
  push_cast
  ring

lemma integral_ptFun_shift {k : ℝ} (hk : 0 < k) (ξ t : ℝ) :
    ∫ s, (ptFun k (t - s) : ℂ) * exp (ξ * s * I) = symb k ξ * exp (ξ * t * I) := by
  rw [← integral_ptFun_exp hk, ← integral_mul_const, ← integral_sub_left_eq_self _ volume t]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only
  rw [sub_sub_cancel, mul_assoc (ptFun k s : ℂ), ← exp_add]
  congr 2
  push_cast
  ring

/-- **Theorem 6.3 on the generalized eigenfunctions**, with the symbol of Theorem 5.6: for `k > 0`
`T̃_k φ_ξ = a_k(ξ) φ_ξ`, `a_k(ξ) = Γ(k/2+iξ) Γ(k/2-iξ) / Γ(k) = |Γ(k/2+iξ)|² / Γ(k)`. -/
theorem tKer_phi {k : ℝ} (hk : 0 < k) (ξ : ℝ) {y : ℝ} (hy : 0 < y) :
    tKer k (phi k ξ) y = symb k ξ * phi k ξ y ∧
    (symb k ξ : ℂ) = Gamma (k / 2 + ξ * I) * Gamma (k / 2 - ξ * I) / Gamma k := by
  constructor
  · have h : vk k (tKer k (phi k ξ)) (Real.log y) = symb k ξ * vk k (phi k ξ) (Real.log y) := by
      rw [vk_tKer, vk_phi, ← integral_ptFun_shift hk]
      exact integral_congr_ae (.of_forall fun s => by simp only [vk_phi])
    rw [vk, vk, Real.exp_log hy] at h
    refine mul_left_cancel₀ (ofReal_ne_zero.2 (Real.exp_pos ((k - 1) / 2 * Real.log y)).ne') ?_
    linear_combination h
  · have hc : Gamma (k / 2 - ξ * I) = conj (Gamma (k / 2 + ξ * I)) := by
      rw [← Gamma_conj, show (k / 2 + ξ * I : ℂ) = ((k / 2 : ℝ) : ℂ) + ξ * I by push_cast; ring,
        map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]
      congr 1; push_cast; ring
    rw [hc, mul_conj, normSq_eq_norm_sq, symb, Gamma_ofReal]
    push_cast
    ring

/-! ### Fourier inversion for the symbol -/

lemma fourier_ptFun {k : ℝ} (hk : 0 < k) :
    𝓕 (fun u => (ptFun k u : ℂ)) = fun ξ => (symb k (2 * Real.pi * ξ) : ℂ) := by
  funext ξ
  rw [Real.fourier_eq', ← integral_ptFun_exp hk]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  simp
  ring

lemma integrable_ptFunC {k : ℝ} (hk : 0 < k) : Integrable fun u => (ptFun k u : ℂ) :=
  (integrable_ptFun hk).ofReal

lemma continuous_symb {k : ℝ} (hk : 0 < k) : Continuous (symb k) := by
  have h : Continuous fun ξ => (symb k (2 * Real.pi * ξ) : ℂ) := by
    rw [← fourier_ptFun hk]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) (integrable_ptFunC hk)
  have h2 := continuous_re.comp (h.comp (continuous_const_mul ((2 * Real.pi)⁻¹)))
  have e : symb k = fun ξ : ℝ => ((symb k (2 * Real.pi * ((2 * Real.pi)⁻¹ * ξ)) : ℝ) : ℂ).re := by
    funext ξ
    rw [ofReal_re, mul_inv_cancel_left₀ (by positivity)]
  rw [e]
  exact h2

lemma integrable_exp_abs {c : ℝ} (hc : 0 < c) : Integrable fun x : ℝ => Real.exp (-c * |x|) := by
  refine ((integrable_ptFun (k := 2 * c) (by positivity)).const_mul (2 ^ (2 * c))).mono'
    (by fun_prop) (.of_forall fun x => ?_)
  have h1 : 2 * Real.cosh (x / 2) ≤ 2 * Real.exp (|x| / 2) := by
    rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero, two_mul]
    refine add_le_add (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 ?_)
    · linarith [le_abs_self x]
    · linarith [neg_abs_le x]
  have h2 := Real.rpow_le_rpow_of_nonpos (two_cosh_pos (x / 2)) h1
    (show -(2 * c) ≤ 0 by linarith)
  rw [Real.mul_rpow zero_le_two (Real.exp_pos _).le, ← Real.exp_mul] at h2
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ptFun]
  calc Real.exp (-c * |x|) = 2 ^ (2 * c) * (2 ^ (-(2 * c)) * Real.exp (|x| / 2 * -(2 * c))) := by
        rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

lemma integrable_symb {k : ℝ} (hk : 0 < k) : Integrable (symb k) := by
  have h1 : Integrable fun ξ : ℝ => Real.exp (-(Real.log 2) * |ξ|) :=
    integrable_exp_abs (Real.log_pos one_lt_two)
  refine (h1.const_mul (2 ^ (k / 2) * symb k 0)).mono' (continuous_symb hk).aestronglyMeasurable
    (.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (symb_pos hk ξ).le]
  refine (symb_le_two_rpow hk ξ).trans (le_of_eq ?_)
  rw [Real.rpow_sub two_pos, Real.rpow_def_of_pos two_pos (|ξ|), neg_mul, Real.exp_neg]
  ring

/-- **Fourier inversion for the symbol**: `(2cosh(u/2))^{-k} = (1/2π) ∫ a_k(ξ) e^{iξu} dξ`. This is
the second equality of Theorem 5.9 without the factor `2^k`. -/
theorem ptFun_eq_integral {k : ℝ} (hk : 0 < k) (u : ℝ) :
    (ptFun k u : ℂ) = 1 / (2 * Real.pi) * ∫ ξ : ℝ, (symb k ξ : ℂ) * exp (ξ * u * I) := by
  have hc : Continuous fun u => (ptFun k u : ℂ) := continuous_ofReal.comp (continuous_ptFun k)
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hi : Integrable (𝓕 fun u => (ptFun k u : ℂ)) := by
    rw [fourier_ptFun hk]
    exact ((integrable_symb hk).comp_mul_left' hp.ne').ofReal
  have h := congrFun (hc.fourierInv_fourier_eq (integrable_ptFunC hk) hi) u
  rw [← h, fourier_ptFun hk, Real.fourierInv_eq']
  have h2 := Measure.integral_comp_mul_left
    (fun ξ : ℝ => (symb k ξ : ℂ) * exp (ξ * u * I)) (2 * Real.pi)
  rw [abs_of_pos (by positivity), real_smul] at h2
  rw [one_div, show ((2 * Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; ring, ← h2]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  simp
  ring

/-- **Definition 5.5.** The kernel `K_h(y,y') = ∫ h(ξ) φ_ξ(y) conj(φ_ξ(y')) ρ(ξ) dξ` of a spectral
multiplier, for the density `ρ(ξ) = 1/2π` of Theorem 5.6. -/
noncomputable def specKernel (k : ℝ) (h : ℝ → ℂ) (y y' : ℝ) : ℂ :=
  ∫ ξ : ℝ, h ξ * phi k ξ y * conj (phi k ξ y') * (1 / (2 * Real.pi) : ℝ)

/-- **Theorem 5.6, the multiplier**: for `k > 0` the kernel `(yy')^{1/2} (y+y')^{-k}` is the kernel
`K_h` of Definition 5.5 for `h = a_k`, `a_k(ξ) = |Γ(k/2+iξ)|²/Γ(k)`. -/
theorem specKernel_symb {k : ℝ} (hk : 0 < k) {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    specKernel k (fun ξ => symb k ξ) y y' =
      (((y * y') ^ (1 / 2 : ℝ) * (y + y') ^ (-k) : ℝ) : ℂ) := by
  have hv : ∀ (ξ : ℝ) {y : ℝ}, 0 < y → phi k ξ y =
      ((Real.exp ((1 - k) / 2 * Real.log y) : ℝ) : ℂ) * exp (ξ * Real.log y * I) := by
    intro ξ y hy
    have h := vk_phi k ξ (Real.log y)
    rw [vk, Real.exp_log hy] at h
    rw [← h, ← mul_assoc, ← ofReal_mul, ← Real.exp_add]
    rw [show (1 - k) / 2 * Real.log y + (k - 1) / 2 * Real.log y = 0 by ring, Real.exp_zero,
      ofReal_one, one_mul]
  have h1 := kernel_exp k (Real.log y) (Real.log y')
  rw [Real.exp_log hy, Real.exp_log hy'] at h1
  rw [h1, ofReal_mul, ptFun_eq_integral hk, specKernel, ← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only
  rw [hv ξ hy, hv ξ hy', map_mul, conj_ofReal, ← exp_conj, map_mul, map_mul, conj_ofReal,
    conj_ofReal, conj_I, mul_add ((1 - k) / 2), Real.exp_add]
  have e : exp (ξ * ((Real.log y - Real.log y' : ℝ) : ℂ) * I) =
      exp (ξ * Real.log y * I) * exp (ξ * Real.log y' * -I) := by
    rw [← exp_add]; congr 1; push_cast; ring
  rw [e]
  push_cast
  ring

end ThreeModels
