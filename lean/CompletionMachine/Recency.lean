/-
"Ramanujan's Completion Machine", Section 16: the recency operator (Definition 16.1), the Liouville
unitary and the normal form (Lemma 16.3, Theorem 16.4), the Roelcke-Bridge identity (Theorem 16.5)
and the diagonalization of the normalized kernel (Theorem 16.8).

The recency operator, its normal form and the operator with the kernel `(2cosh((t-s)/2))^{-k}` on
the whole line come from the library `MeasureDeformation`. Here they are put together for the
operator with the kernel `(yy')^{1/2} (y+y')^{-k}` on `L²((0,∞), y^{k-2} dy)`. Mathlib has no
functional calculus for unbounded operators. The identity `T̃_k = h(L_k)` is stated in the way it is
proved in the paper: the unitary map `f ↦ (U f)^` takes `L_k`, with its domain, to the
multiplication by `λ(ξ) = V_0 + (2πξ)²`, and `T̃_k` to the multiplication by `h(λ(ξ))`.
-/
import EichlerKernel.Balanced
import MeasureDeformation.WholeLine

namespace CompletionMachine

open MeasureTheory Set MeasureDeformation FourierTransform
open EichlerKernel (ptFun symb)
open scoped InnerProductSpace

/-! ### Definition 16.1 and Lemma 16.3 -/

/-- **Definition 16.1** (Petersson measure, recency operator). `petersson k` is the measure
`y^{k-2} dy` on `(0,∞)`, and `recency k` is the Friedrichs extension of `L_k f = -y^{2-k} (y^k f')'`
from `C_c^∞((0,∞))`. It is self-adjoint and positive, and on `C_c^∞((0,∞))` it is given by the
formula. This holds for every real `k`. -/
theorem recency_spec (k : ℝ) :
    IsSelfAdjoint (recency k) ∧
      (∀ u : (recency k).domain, 0 ≤ (⟪(u : Lp ℂ 2 (petersson k)), recency k u⟫_ℂ).re) ∧
      ∀ f : TestFun (Ioi 0), ∃ h : MemLp (fun y => -((y : ℝ) ^ (2 - k) •
          deriv (fun z : ℝ => z ^ k • deriv (f : ℝ → ℂ) z) y)) 2 (petersson k),
        (toPet k f, h.toLp _) ∈ (recency k).graph :=
  ⟨recency_isSelfAdjoint k, fun u => (recency_nonneg k u).2, recency_test k⟩

/-- **Definition 16.2 and Lemma 16.3** (`U` is unitary): `(U f)(t) = e^{(k-1)t/2} f(e^t)` defines a
linear isometry of `L²((0,∞), y^{k-2} dy)` onto `L²(ℝ, dt)`. -/
theorem liouville_unitary (k : ℝ) :
    ∃ U : Lp ℂ 2 (petersson k) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      ∀ f, U f =ᵐ[volume] fun t => Real.exp ((k - 1) * t / 2) • f (Real.exp t) :=
  ⟨lioU ℂ k, lioU_apply k⟩

/-! ### Theorem 16.4 -/

/-- **Theorem 16.4** (Liouville normal form): `U L_k U⁻¹ = -∂_t² + V_0(k)` with
`V_0(k) = (k-1)²/4`, for every real `k`. The first part is an equality of unbounded operators with
their domains: `(u, w)` is in the graph of `L_k` exactly when `(U u, U w)` is in the graph of
`-∂_t² + V_0(k)`, which acts in the sense of distributions on its largest domain. The second part is
the computation of the proof, at every point `t` and for twice differentiable `g = U f`. -/
theorem liouville (k : ℝ) :
    (∀ u w : Lp ℂ 2 (petersson k), (u, w) ∈ (recency k).graph ↔
      (lioU ℂ k u, lioU ℂ k w) ∈ (schroedinger ((k - 1) ^ 2 / 4)).graph) ∧
    ∀ g g' g'' : ℝ → ℂ, (∀ t, HasDerivAt g (g' t) t) → (∀ t, HasDerivAt g' (g'' t) t) → ∀ t,
      lio k (recExpr k (lioInv k g)) t = -g'' t + ((k - 1) ^ 2 / 4) • g t :=
  ⟨liouville_normal_form k, fun _ _ _ h1 h2 t => liouville_identity k h1 h2 t⟩

/-! ### Theorem 16.5 -/

/-- The Laplacian of weight `k`, `Δ_k = -y² (∂_x² + ∂_y²) + i k y ∂_x`, on functions of `(x, y)`.
-/
noncomputable def maassLaplacian (k : ℝ) (F : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  -(y : ℂ) ^ 2 * (deriv (deriv fun r => F r y) x + deriv (deriv fun r => F x r) y) +
    Complex.I * k * y * deriv (fun r => F r y) x

/-- `λ_0^Roelcke(k) = (k/2)(1-k/2)`. -/
noncomputable def roelckeEigenvalue (k : ℝ) : ℝ := k / 2 * (1 - k / 2)

/-- **Theorem 16.5** (Roelcke-Bridge identity), the eigenvalue: for `f` holomorphic on the upper
half-plane, `y^{k/2} f(z)` is an eigenfunction of `Δ_k` with the eigenvalue `(k/2)(1-k/2)`. -/
theorem maassLaplacian_holomorphic (k : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | 0 < z.im}) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    maassLaplacian k (fun x y => (y ^ (k / 2) : ℝ) * f (x + y * Complex.I)) x y =
      roelckeEigenvalue k * ((y ^ (k / 2) : ℝ) * f (x + y * Complex.I)) := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have him : ∀ (r : ℝ) {s : ℝ}, 0 < s → (r + s * Complex.I : ℂ) ∈ {z : ℂ | 0 < z.im} :=
    fun r s hs => by simpa using hs
  have h1 : ∀ z ∈ {z : ℂ | 0 < z.im}, HasDerivAt f (deriv f z) z :=
    fun z hz => (hf.differentiableAt (ho.mem_nhds hz)).hasDerivAt
  have h2 : ∀ z ∈ {z : ℂ | 0 < z.im}, HasDerivAt (deriv f) (deriv (deriv f) z) z :=
    fun z hz => ((hf.deriv ho).differentiableAt (ho.mem_nhds hz)).hasDerivAt
  -- the two directions
  have hx : ∀ r : ℝ, HasDerivAt (fun r : ℝ => (r + y * Complex.I : ℂ)) 1 r := fun r =>
    (Complex.ofRealCLM.hasDerivAt (x := r)).add_const _
  have hv : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (x + s * Complex.I : ℂ)) Complex.I s := fun s => by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I).const_add (x : ℂ)
  have hp : ∀ a : ℝ, ∀ {s : ℝ}, 0 < s →
      HasDerivAt (fun s : ℝ => ((s ^ a : ℝ) : ℂ)) ((a * s ^ (a - 1) : ℝ) : ℂ) s := fun a s hs =>
    (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).ofReal_comp
  -- derivatives in `x`
  have e1 : (deriv fun r : ℝ => ((y ^ (k / 2) : ℝ) : ℂ) * f (r + y * Complex.I)) =
      fun r : ℝ => ((y ^ (k / 2) : ℝ) : ℂ) * deriv f (r + y * Complex.I) := funext fun r => by
    have := ((h1 _ (him r hy)).comp r (hx r)).const_mul ((y ^ (k / 2) : ℝ) : ℂ)
    rw [mul_one] at this
    exact this.deriv
  have e2 : deriv (fun r : ℝ => ((y ^ (k / 2) : ℝ) : ℂ) * deriv f (r + y * Complex.I)) x =
      ((y ^ (k / 2) : ℝ) : ℂ) * deriv (deriv f) (x + y * Complex.I) := by
    have := ((h2 _ (him x hy)).comp x (hx x)).const_mul ((y ^ (k / 2) : ℝ) : ℂ)
    rw [mul_one] at this
    exact this.deriv
  -- derivatives in `y`
  have e3 : (deriv fun s : ℝ => ((s ^ (k / 2) : ℝ) : ℂ) * f (x + s * Complex.I)) =ᶠ[nhds y]
      fun s : ℝ => ((k / 2 * s ^ (k / 2 - 1) : ℝ) : ℂ) * f (x + s * Complex.I) +
        ((s ^ (k / 2) : ℝ) : ℂ) * (deriv f (x + s * Complex.I) * Complex.I) := by
    filter_upwards [lt_mem_nhds hy] with s hs
    exact ((hp (k / 2) hs).mul ((h1 _ (him x hs)).comp s (hv s))).deriv
  have e4 : HasDerivAt (fun s : ℝ => ((k / 2 * s ^ (k / 2 - 1) : ℝ) : ℂ) * f (x + s * Complex.I) +
      ((s ^ (k / 2) : ℝ) : ℂ) * (deriv f (x + s * Complex.I) * Complex.I))
      (((k / 2 * ((k / 2 - 1) * y ^ (k / 2 - 1 - 1)) : ℝ) : ℂ) * f (x + y * Complex.I) +
        ((k / 2 * y ^ (k / 2 - 1) : ℝ) : ℂ) * (deriv f (x + y * Complex.I) * Complex.I) +
        (((k / 2 * y ^ (k / 2 - 1) : ℝ) : ℂ) * (deriv f (x + y * Complex.I) * Complex.I) +
          ((y ^ (k / 2) : ℝ) : ℂ) *
            (deriv (deriv f) (x + y * Complex.I) * Complex.I * Complex.I))) y := by
    have a1 : HasDerivAt (fun s : ℝ => ((k / 2 * s ^ (k / 2 - 1) : ℝ) : ℂ))
        ((k / 2 * ((k / 2 - 1) * y ^ (k / 2 - 1 - 1)) : ℝ) : ℂ) y :=
      ((Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_mul (k / 2)).ofReal_comp
    have a2 : HasDerivAt (fun s : ℝ => deriv f (x + s * Complex.I))
        (deriv (deriv f) (x + y * Complex.I) * Complex.I) y := by
      have a3 := (h2 (x + y * Complex.I) (him x hy)).comp y (hv y)
      exact a3
    exact (a1.mul ((h1 _ (him x hy)).comp y (hv y))).add
      ((hp (k / 2) hy).mul (a2.mul_const Complex.I))
  rw [maassLaplacian, e1, e2, e3.deriv_eq, e4.deriv, roelckeEigenvalue]
  have p1 : y ^ (k / 2 - 1) = y * y ^ (k / 2 - 1 - 1) := by
    rw [Real.rpow_sub_one hy.ne' (k / 2 - 1)]; field_simp
  have p2 : y ^ (k / 2) = y ^ 2 * y ^ (k / 2 - 1 - 1) := by
    rw [Real.rpow_sub_one hy.ne' (k / 2 - 1), Real.rpow_sub_one hy.ne']; field_simp
  rw [p1, p2]
  push_cast
  linear_combination (-(y : ℂ) ^ 4 * ((y ^ (k / 2 - 1 - 1) : ℝ) : ℂ) *
    deriv (deriv f) (x + y * Complex.I)) * Complex.I_sq

/-- **Theorem 16.5** (Roelcke-Bridge identity): `V_0(k) + λ_0^Roelcke(k) = 1/4` for every real
`k`. At `k = 3/2` the two numbers are `1/16` and `3/16`. -/
theorem roelcke_bridge_identity : (∀ k : ℝ, (k - 1) ^ 2 / 4 + roelckeEigenvalue k = 1 / 4) ∧
    ((3 / 2 : ℝ) - 1) ^ 2 / 4 = 1 / 16 ∧ roelckeEigenvalue (3 / 2) = 3 / 16 := by
  refine ⟨fun k => ?_, by norm_num, by rw [roelckeEigenvalue]; norm_num⟩
  rw [roelckeEigenvalue]; ring

/-! ### Theorem 16.8 -/

section Normalized

variable {k : ℝ}

/-- The normalized Eichler kernel `K̃_k(y, y') = (y y')^{1/2} (y + y')^{-k}` of Definition 16.7. -/
noncomputable def normKer (k y y' : ℝ) : ℝ := (y * y') ^ (1 / 2 : ℝ) * (y + y') ^ (-k)

/-- The normalized operator `T̃_k` as a bounded operator on `L²((0,∞), y^{k-2} dy)`. It is defined
as `U⁻¹ C U`, where `C` is the convolution with `(2cosh(t/2))^{-k}`, and `normOp_ae` says that it
is the integral operator with the kernel `K̃_k`. -/
noncomputable def normOp (hk : 0 < k) : Lp ℂ 2 (petersson k) →L[ℂ] Lp ℂ 2 (petersson k) :=
  ((lioU ℂ k).symm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (petersson k)) ∘L lineOp hk ∘L
    (lioU ℂ k : Lp ℂ 2 (petersson k) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))

lemma lioU_normOp (hk : 0 < k) (f : Lp ℂ 2 (petersson k)) :
    lioU ℂ k (normOp hk f) = lineOp hk (lioU ℂ k f) := (lioU ℂ k).apply_symm_apply _

/-- In the variable `t = log y` the kernel `K̃_k` is `(2cosh((t-s)/2))^{-k}`. -/
lemma normKer_exp (k t s : ℝ) : Real.exp ((k - 1) * t / 2) * normKer k (Real.exp t) (Real.exp s) *
    Real.exp ((k - 1) * s / 2) = ptFun k (t - s) := by
  rw [normKer, ← EichlerKernel.kerB, ← EichlerKernel.aKer_zero_eq_kerB, EichlerKernel.aKer_zero]
  rfl

/-- The operator `T̃_k` is the integral operator with the kernel `K̃_k` of Definition 16.7:
`(T̃_k f)(y) = ∫_0^∞ (y y')^{1/2} (y + y')^{-k} f(y') y'^{k-2} dy'`. -/
theorem normOp_ae (hk : 0 < k) (f : Lp ℂ 2 (petersson k)) :
    normOp hk f =ᵐ[petersson k] fun y => ∫ y', (normKer k y y' : ℂ) * f y' ∂petersson k := by
  rw [Filter.EventuallyEq, ae_petersson]
  filter_upwards [(ae_petersson k).1 (lioU_symm_apply (𝕜 := ℂ) k (lineOp hk (lioU ℂ k f))),
    line_spec hk (lioU ℂ k f)] with t h1 h2
  have h3 : normOp hk f (Real.exp t) = _ := h1
  rw [h3, Real.log_exp, h2, convPT, integral_petersson, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [lioU_apply (𝕜 := ℂ) k f] with s h4
  rw [h4, ← normKer_exp]
  simp only [Complex.real_smul]
  have e1 : (Real.exp (-((k - 1) * t / 2)) : ℂ) * (Real.exp ((k - 1) * t / 2) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  have e2 : (Real.exp ((k - 1) * s) : ℂ) =
      (Real.exp ((k - 1) * s / 2) : ℂ) * (Real.exp ((k - 1) * s / 2) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_halves]
  rw [e2, Complex.ofReal_mul, Complex.ofReal_mul]
  linear_combination ((normKer k (Real.exp t) (Real.exp s) : ℂ) *
    (Real.exp ((k - 1) * s / 2) : ℂ) * (Real.exp ((k - 1) * s / 2) : ℂ) * f (Real.exp s)) * e1

/-- The function `h(λ) = |Γ(k/2 + i √(λ - (k-1)²/4))|² / Γ(k)`. -/
noncomputable def specFun (k l : ℝ) : ℝ :=
  ‖Complex.Gamma (k / 2 + √(l - (k - 1) ^ 2 / 4) * Complex.I)‖ ^ 2 / Real.Gamma k

/-- `h((k-1)²/4 + ξ²) = |Γ(k/2 + iξ)|² / Γ(k)`. -/
theorem specFun_add_sq (k ξ : ℝ) : specFun k ((k - 1) ^ 2 / 4 + ξ ^ 2) =
    ‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k := by
  have h : specFun k ((k - 1) ^ 2 / 4 + ξ ^ 2) = symb k |ξ| := by
    rw [specFun, add_sub_cancel_left, Real.sqrt_sq_eq_abs]; rfl
  rw [h]
  rcases abs_choice ξ with h | h <;> rw [h]
  · rfl
  · rw [EichlerKernel.symb_neg]; rfl

/-- **Theorem 16.8**, monotonicity: `h` is strictly decreasing on `[(k-1)²/4, ∞)`. -/
theorem specFun_strictAntiOn (hk : 0 < k) : StrictAntiOn (specFun k) (Ici ((k - 1) ^ 2 / 4)) := by
  intro l hl m hm hlm
  have h1 : √(l - (k - 1) ^ 2 / 4) < √(m - (k - 1) ^ 2 / 4) :=
    Real.sqrt_lt_sqrt (sub_nonneg.2 hl) (by linarith)
  exact EichlerKernel.symb_lt_symb hk (by
    rwa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)])

/-- **Theorem 16.8** (Diagonalization of the normalized kernel), first part. The integral operator
`T̃_k` with the kernel `(yy')^{1/2} (y+y')^{-k}` is bounded on `L²((0,∞), y^{k-2} dy)`. The
Liouville unitary carries it to the convolution with `(2cosh(t/2))^{-k}` on `L²(ℝ)`, whose Fourier
symbol is `|Γ(k/2+iξ)|² / Γ(k)`. The paper has `k > 1`; the proof needs `k > 0`. -/
theorem normalized_convolution (hk : 0 < k) :
    (∀ f, normOp hk f =ᵐ[petersson k]
      fun y => ∫ y', (((y * y') ^ (1 / 2 : ℝ) * (y + y') ^ (-k) : ℝ) : ℂ) * f y' ∂petersson k) ∧
    (∀ g, lioU ℂ k (normOp hk ((lioU ℂ k).symm g)) =ᵐ[volume]
      fun t => ∫ s, (((2 * Real.cosh ((t - s) / 2)) ^ (-k) : ℝ) : ℂ) * g s) ∧
    ∀ ξ : ℝ, ∫ t : ℝ, (((2 * Real.cosh (t / 2)) ^ (-k) : ℝ) : ℂ) *
        Complex.exp (-(ξ * t) * Complex.I) =
      (‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k : ℝ) := by
  refine ⟨normOp_ae hk, fun g => ?_, EichlerKernel.integral_ptFun_exp hk⟩
  rw [lioU_normOp, LinearIsometryEquiv.apply_symm_apply]
  exact line_spec hk g

/-- **Theorem 16.8** (Diagonalization of the normalized kernel), second part: `T̃_k = h(L_k)`. The
unitary map `f ↦ (U f)^` takes `L_k` to the multiplication by `λ(ξ) = (k-1)²/4 + (2πξ)²`, with the
largest possible domain, and `T̃_k` to the multiplication by `h(λ(ξ))`. The kernel of Mathlib's
Fourier transform is `e^{-2πitξ}`, so the frequency of the paper is `2πξ`. In particular `T̃_k`
commutes with `L_k`: it maps the domain of `L_k` into itself, and `L_k T̃_k u = T̃_k L_k u` there.
-/
theorem normalized_diagonalization (hk : 0 < k) :
    (∀ u w, (u, w) ∈ (recency k).graph ↔ ft (lioU ℂ k w) =ᵐ[volume]
      fun ξ => (((k - 1) ^ 2 / 4 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) * ft (lioU ℂ k u) ξ) ∧
    (∀ u, ft (lioU ℂ k (normOp hk u)) =ᵐ[volume]
      fun ξ => (specFun k ((k - 1) ^ 2 / 4 + (2 * Real.pi * ξ) ^ 2) : ℂ) * ft (lioU ℂ k u) ξ) ∧
    ∀ u w, (u, w) ∈ (recency k).graph → (normOp hk u, normOp hk w) ∈ (recency k).graph := by
  refine ⟨(line_recency hk).1, fun u => ?_, fun u w h => line_commute_recency hk h⟩
  rw [lioU_normOp]
  filter_upwards [ft_lineOp hk (lioU ℂ k u)] with ξ h
  rw [h, specFun_add_sq]
  rfl

/-- The proof of Theorem 16.8 states the norm: `‖T̃_k‖ = h((k-1)²/4) = Γ(k/2)² / Γ(k)`. -/
theorem norm_normOp (hk : 0 < k) : ‖normOp hk‖ = Real.Gamma (k / 2) ^ 2 / Real.Gamma k := by
  have h0 : symb k 0 = Real.Gamma (k / 2) ^ 2 / Real.Gamma k := by
    rw [symb, Complex.ofReal_zero, zero_mul, add_zero, show (k : ℂ) / 2 = ((k / 2 : ℝ) : ℂ) by
      push_cast; rfl, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← h0]
  have hs : 0 < symb k 0 := EichlerKernel.symb_pos hk 0
  have hnorm : ∀ u, ‖normOp hk u‖ = ‖ft (lioU ℂ k (normOp hk u))‖ := fun u => by
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hs.le fun u => ?_)
    (le_of_forall_lt fun c hc => ?_)
  · rw [hnorm, ← (lioU ℂ k).norm_map u, ← ft.norm_map (lioU ℂ k u)]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [ft_lineOp hk (lioU ℂ k u)] with ξ h
    rw [lioU_normOp, h, norm_mul]
    exact mul_le_mul_of_nonneg_right (lineMul_bound hk ξ) (norm_nonneg _)
  · -- on a small interval around `0` the multiplier is larger than `c`
    have hcont : Continuous fun ξ : ℝ => ‖lineMul k ξ‖ := (continuous_lineMul hk).norm
    have h1 : c < ‖lineMul k 0‖ := by
      rw [lineMul, mul_zero, Complex.norm_real, Real.norm_of_nonneg hs.le]; exact hc
    obtain ⟨c', hc1, hc2⟩ := exists_between h1
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1
      ((hcont.tendsto 0).eventually (lt_mem_nhds hc2))
    set s := Metric.ball (0 : ℝ) δ
    set v : Lp ℂ 2 (volume : Measure ℝ) :=
      indicatorConstLp 2 Metric.isOpen_ball.measurableSet (measure_ball_lt_top (x := (0 : ℝ))).ne 1
    have hv : v ≠ 0 := by
      rw [Ne, ← norm_eq_zero, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
      have : 0 < volume.real s := by
        rw [Measure.real, Real.volume_ball, ENNReal.toReal_ofReal (by linarith)]; linarith
      simp only [norm_one, one_mul]
      positivity
    set u := (lioU ℂ k).symm (ft.symm v)
    have hu : ft (lioU ℂ k u) = v := by simp [u]
    have hun : ‖u‖ = ‖v‖ := by simp [u]
    have h3 : c' * ‖u‖ ≤ ‖normOp hk u‖ := by
      by_cases hc0 : c' ≤ 0
      · exact (mul_nonpos_of_nonpos_of_nonneg hc0 (norm_nonneg _)).trans (norm_nonneg _)
      · rw [hnorm, hun, ← abs_of_pos (not_le.1 hc0), ← Real.norm_eq_abs, ← norm_smul]
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [ft_lineOp hk (lioU ℂ k u), Lp.coeFn_smul c' v,
          indicatorConstLp_coeFn (p := 2) (hs := Metric.isOpen_ball.measurableSet)
            (hμs := (measure_ball_lt_top (x := (0 : ℝ)) (r := δ) (μ := volume)).ne) (c := (1 : ℂ))]
          with ξ h4 h5 h6
        rw [lioU_normOp, h4, hu, h5, Pi.smul_apply, norm_mul, norm_smul]
        by_cases hξ : ξ ∈ s
        · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [Real.norm_of_nonneg (not_le.1 hc0).le]
          exact (h2 hξ).le
        · have : v ξ = 0 := by rw [h6, indicator_of_notMem hξ]
          rw [this, norm_zero, mul_zero, mul_zero]
    have h4 : 0 < ‖u‖ := by rw [hun]; exact norm_pos_iff.2 hv
    exact hc1.trans_le (le_of_mul_le_mul_right (h3.trans ((normOp hk).le_opNorm u)) h4)

end Normalized

end CompletionMachine
