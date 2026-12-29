/-
The Neumann cosines `cos(jπt/L)` on `[0, L]` and convolution with the kernel on the line.

The cosines are orthogonal and complete in `L²([0,L], dt)`, and convolution with
`(2cosh(u/2))^{-k}` over the whole line multiplies `cos(ξ t)` by the symbol `σ̂(ξ)`. These are the
tools for the counting law of the eigenvalues in `Counting.lean`.
-/
import EichlerKernel.Thresholds

namespace EichlerKernel

open MeasureTheory Filter Topology Function Finset
open scoped InnerProductSpace

variable {k L : ℝ}

/-! ### The cosines -/

/-- The Neumann cosine `cos(jπt/L)`. -/
noncomputable def cosL (L : ℝ) (j : ℕ) (t : ℝ) : ℝ := Real.cos (j * Real.pi / L * t)

@[fun_prop] lemma continuous_cosL (L : ℝ) (j : ℕ) : Continuous (cosL L j) := by
  unfold cosL; fun_prop

lemma cosL_neg (L : ℝ) (j : ℕ) (t : ℝ) : cosL L j (-t) = cosL L j t := by
  rw [cosL, cosL, mul_neg, Real.cos_neg]

lemma cosL_add_period (hL : 0 < L) (j : ℕ) (t : ℝ) : cosL L j (t + 2 * L) = cosL L j t := by
  rw [cosL, cosL, mul_add, show (j : ℝ) * Real.pi / L * (2 * L) = j * (2 * Real.pi) by field_simp,
    Real.cos_add_nat_mul_two_pi]

/-- The square of the norm of `cos(jπt/L)` on `[0, L]`. -/
noncomputable def cosW (L : ℝ) (j : ℕ) : ℝ := if j = 0 then L else L / 2

lemma cosW_pos (hL : 0 < L) (j : ℕ) : 0 < cosW L j := by
  rw [cosW]; split_ifs <;> linarith

lemma integral_cos_int (hL : 0 < L) {m : ℤ} (hm : m ≠ 0) :
    ∫ t in (0 : ℝ)..L, Real.cos (m * Real.pi / L * t) = 0 := by
  have hc : (m : ℝ) * Real.pi / L ≠ 0 :=
    div_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 hm) Real.pi_pos.ne') hL.ne'
  rw [intervalIntegral.integral_comp_mul_left _ hc, integral_cos, mul_zero, Real.sin_zero, sub_zero,
    div_mul_cancel₀ _ hL.ne', Real.sin_int_mul_pi, smul_zero]

/-- The cosines are orthogonal. -/
lemma integral_cosL_mul (hL : 0 < L) (i j : ℕ) :
    ∫ t, cosL L i t * cosL L j t ∂(lebI 0 L) = if i = j then cosW L j else 0 := by
  rw [integral_lebI hL.le]
  have h1 : ∀ t, cosL L i t * cosL L j t = 2⁻¹ * (Real.cos (((i : ℤ) - j : ℤ) * Real.pi / L * t) +
      Real.cos (((i : ℤ) + j : ℤ) * Real.pi / L * t)) := by
    intro t
    have h2 := Real.two_mul_cos_mul_cos (i * Real.pi / L * t) (j * Real.pi / L * t)
    rw [cosL, cosL]
    push_cast
    rw [show ((i : ℝ) - j) * Real.pi / L * t = i * Real.pi / L * t - j * Real.pi / L * t by ring,
      show ((i : ℝ) + j) * Real.pi / L * t = i * Real.pi / L * t + j * Real.pi / L * t by ring]
    linarith
  have hi : ∀ m : ℤ, IntervalIntegrable (fun t => Real.cos (m * Real.pi / L * t)) volume 0 L :=
    fun m => Continuous.intervalIntegrable (by fun_prop) _ _
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi _) (hi _)]
  have h0 : ∫ t in (0 : ℝ)..L, Real.cos ((0 : ℤ) * Real.pi / L * t) = L := by simp
  split_ifs with hij
  · subst hij
    rw [sub_self, h0, cosW]
    split_ifs with h
    · subst h; simp; ring
    · rw [integral_cos_int hL (by omega)]; ring
  · rw [integral_cos_int hL (by omega), integral_cos_int hL (by omega)]; ring

/-- **The cosines are complete**: a function in `L²([0,L])` orthogonal to all of them is zero. -/
theorem eq_zero_of_cosL (hL : 0 < L) {u : Lp ℝ 2 (lebI 0 L)}
    (h : ∀ j, ∫ t, cosL L j t * u t ∂(lebI 0 L) = 0) : u = 0 := by
  have hμ := intervalMeasure_volume hL
  have hint : ∀ f : ℝ → ℝ, Continuous f → Integrable (fun s => f s * u s) (lebI 0 L) :=
    fun f hf => integrable_mul_of_sq (hμ.memLp hf) (Lp.memLp u)
  have key : ∀ m j : ℕ, ∫ t, cosL L 1 t ^ m * (cosL L j t * u t) ∂(lebI 0 L) = 0 := by
    intro m
    induction m with
    | zero => intro j; simpa using h j
    | succ m ih =>
      intro j
      -- `2 cos x cos(jx) = cos((j+1)x) + cos((j-1)x)`
      have h1 : ∀ t, cosL L 1 t * cosL L j t =
          2⁻¹ * (cosL L (j + 1) t + cosL L (if j = 0 then 1 else j - 1) t) := by
        intro t
        have h2 := Real.two_mul_cos_mul_cos (j * Real.pi / L * t) (1 * Real.pi / L * t)
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp [cosL]; ring
        · rw [ite_eq_right hj.ne']
          simp only [cosL]
          rw [Nat.cast_sub (by omega)]
          push_cast
          have e1 : ((j : ℝ) + 1) * Real.pi / L * t =
            j * Real.pi / L * t + 1 * Real.pi / L * t := by ring
          have e2 : ((j : ℝ) - 1) * Real.pi / L * t =
            j * Real.pi / L * t - 1 * Real.pi / L * t := by ring
          rw [e1, e2]
          linarith
      have h2 : ∀ t, cosL L 1 t ^ (m + 1) * (cosL L j t * u t) =
          2⁻¹ * (cosL L 1 t ^ m * (cosL L (j + 1) t * u t) +
            cosL L 1 t ^ m * (cosL L (if j = 0 then 1 else j - 1) t * u t)) := by
        intro t
        linear_combination (cosL L 1 t ^ m * u t) * h1 t
      simp_rw [h2]
      have hi : ∀ i : ℕ, Integrable (fun t => cosL L 1 t ^ m * (cosL L i t * u t)) (lebI 0 L) := by
        intro i
        simp_rw [← mul_assoc]
        exact hint _ (by fun_prop)
      rw [integral_const_mul, integral_add (hi _) (hi _), ih, ih]
      simp
  refine eq_zero_of_moments hμ (x := cosL L 1) (W := fun _ => 1) (by fun_prop) ?_ continuous_const
    (fun _ => one_pos) fun m => ?_
  · intro s hs t ht hst
    have hc : 0 < Real.pi / L := by positivity
    have h1 : ∀ x ∈ Set.Icc 0 L, ((1 : ℕ) : ℝ) * Real.pi / L * x ∈ Set.Icc 0 Real.pi := by
      intro x hx
      rw [Nat.cast_one, one_mul]
      refine ⟨mul_nonneg hc.le hx.1, ?_⟩
      calc Real.pi / L * x ≤ Real.pi / L * L := mul_le_mul_of_nonneg_left hx.2 hc.le
        _ = Real.pi := by field_simp
    have h2 := Real.injOn_cos (h1 s hs) (h1 t ht) hst
    rw [Nat.cast_one, one_mul] at h2
    exact mul_left_cancel₀ hc.ne' h2
  · have h1 := key m 0
    simpa [cosL] using h1

/-! ### The orthonormal basis -/

/-- The normalized cosine `w_j^{-1/2} cos(jπt/L)`. -/
noncomputable def cosN (L : ℝ) (j : ℕ) (t : ℝ) : ℝ := (Real.sqrt (cosW L j))⁻¹ * cosL L j t

@[fun_prop] lemma continuous_cosN (L : ℝ) (j : ℕ) : Continuous (cosN L j) := by
  unfold cosN; fun_prop

lemma memLp_cosN (hL : 0 < L) (j : ℕ) : MemLp (cosN L j) 2 (lebI 0 L) :=
  (intervalMeasure_volume hL).memLp (continuous_cosN L j)

/-- The normalized cosines as elements of `L²([0,L])`. -/
noncomputable def cosE (hL : 0 < L) (j : ℕ) : Lp ℝ 2 (lebI 0 L) := (memLp_cosN hL j).toLp _

lemma orthonormal_cosE (hL : 0 < L) : Orthonormal ℝ (cosE hL) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [cosE, cosE, inner_toLp]
  have h1 : ∀ t, cosN L i t * cosN L j t = (Real.sqrt (cosW L i))⁻¹ * (Real.sqrt (cosW L j))⁻¹ *
      (cosL L i t * cosL L j t) := fun t => by rw [cosN, cosN]; ring
  simp_rw [h1]
  rw [integral_const_mul, integral_cosL_mul hL]
  split_ifs with hij
  · subst hij
    have h2 := cosW_pos hL i
    rw [← mul_inv, Real.mul_self_sqrt h2.le, inv_mul_cancel₀ h2.ne']
  · rw [mul_zero]

/-- The Hilbert basis of the cosines. -/
noncomputable def cosBasis (hL : 0 < L) : HilbertBasis ℕ ℝ (Lp ℝ 2 (lebI 0 L)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_cosE hL) (by
    rw [Submodule.eq_bot_iff]
    intro u hu
    refine eq_zero_of_cosL hL fun j => ?_
    have h1 := (Submodule.mem_orthogonal _ u).1 hu (cosE hL j) (Submodule.subset_span ⟨j, rfl⟩)
    rw [cosE, inner_eq_integral] at h1
    have h2 : ∫ t, cosN L j t * u t ∂(lebI 0 L) = 0 := by
      refine Eq.trans (integral_congr_ae ?_) h1
      filter_upwards [(memLp_cosN hL j).coeFn_toLp] with t ht
      rw [ht]
    simp only [cosN, mul_assoc] at h2
    rw [integral_const_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (inv_ne_zero (Real.sqrt_ne_zero'.2 (cosW_pos hL j))))

lemma cosBasis_apply (hL : 0 < L) (j : ℕ) : cosBasis hL j = cosE hL j := by
  rw [cosBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-! ### Convolution on the line -/

lemma integrable_ptFun_cos (hk : 0 < k) (ξ : ℝ) :
    Integrable (fun u => ptFun k u * Real.cos (ξ * u)) :=
  (integrable_ptFun hk).mul_bdd (c := 1) (by fun_prop) (.of_forall fun u => by
    rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

lemma integrable_ptFun_sin (hk : 0 < k) (ξ : ℝ) :
    Integrable (fun u => ptFun k u * Real.sin (ξ * u)) :=
  (integrable_ptFun hk).mul_bdd (c := 1) (by fun_prop) (.of_forall fun u => by
    rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)

/-- The symbol as a cosine transform. -/
theorem integral_ptFun_cos (hk : 0 < k) (ξ : ℝ) :
    ∫ u, ptFun k u * Real.cos (ξ * u) = symb k ξ := by
  have h1 := congrArg Complex.re (integral_ptFun_exp hk ξ)
  rw [Complex.ofReal_re] at h1
  rw [← h1]
  have hi : Integrable fun u : ℝ => (ptFun k u : ℂ) * Complex.exp (-(ξ * u) * Complex.I) :=
    (integrable_ptFun hk).ofReal.mul_bdd (c := 1) (by fun_prop) (.of_forall fun u => by
      rw [show (-(ξ * u) * Complex.I : ℂ) = ((-(ξ * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  have h2 := integral_re hi
  simp only [RCLike.re_eq_complex_re] at h2
  rw [← h2]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only
  rw [Complex.re_ofReal_mul,
    show (-(ξ * u) * Complex.I : ℂ) = ((-(ξ * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

lemma integral_ptFun_sin (ξ : ℝ) : ∫ u, ptFun k u * Real.sin (ξ * u) = 0 := by
  have h1 := integral_neg_eq_self (fun u => ptFun k u * Real.sin (ξ * u)) volume
  simp only [ptFun_neg, mul_neg, Real.sin_neg] at h1
  rw [integral_neg] at h1
  linarith

/-- Convolution with the kernel multiplies `cos(ξ t)` by `σ̂(ξ)`. -/
theorem conv_cos (hk : 0 < k) (ξ t : ℝ) :
    ∫ s, ptKer k t s * Real.cos (ξ * s) = symb k ξ * Real.cos (ξ * t) := by
  have h1 := integral_sub_left_eq_self (fun u => ptFun k u * Real.cos (ξ * (t - u))) volume t
  have h2 : ∀ s, ptFun k (t - s) * Real.cos (ξ * (t - (t - s))) =
      ptKer k t s * Real.cos (ξ * s) := fun s => by
    rw [ptKer_eq_ptFun]; congr 3; ring
  simp_rw [h2] at h1
  rw [h1]
  have h3 : ∀ u, ptFun k u * Real.cos (ξ * (t - u)) =
      Real.cos (ξ * t) * (ptFun k u * Real.cos (ξ * u)) +
        Real.sin (ξ * t) * (ptFun k u * Real.sin (ξ * u)) := fun u => by
    rw [mul_sub, Real.cos_sub]; ring
  simp_rw [h3]
  rw [integral_add ((integrable_ptFun_cos hk ξ).const_mul _)
    ((integrable_ptFun_sin hk ξ).const_mul _), integral_const_mul, integral_const_mul,
    integral_ptFun_cos hk, integral_ptFun_sin]
  ring

/-! ### Cosine polynomials -/

/-- The finite combination `∑_{j<M} x_j cos(jπt/L)` of cosines, normalized in `L²([0,L])`. -/
noncomputable def cpoly (L : ℝ) (x : ℕ → ℝ) (M : ℕ) (t : ℝ) : ℝ := ∑ j ∈ range M, x j * cosN L j t

@[fun_prop] lemma continuous_cpoly (L : ℝ) (x : ℕ → ℝ) (M : ℕ) : Continuous (cpoly L x M) := by
  unfold cpoly; fun_prop

lemma cpoly_neg (L : ℝ) (x : ℕ → ℝ) (M : ℕ) (t : ℝ) : cpoly L x M (-t) = cpoly L x M t := by
  simp only [cpoly, cosN, cosL_neg]

lemma cpoly_add_period (hL : 0 < L) (x : ℕ → ℝ) (M : ℕ) (t : ℝ) :
    cpoly L x M (t + 2 * L) = cpoly L x M t := by
  simp only [cpoly, cosN, cosL_add_period hL]

lemma integral_cosN_mul (hL : 0 < L) (i j : ℕ) :
    ∫ t, cosN L i t * cosN L j t ∂(lebI 0 L) = if i = j then 1 else 0 := by
  rw [← inner_toLp (memLp_cosN hL i) (memLp_cosN hL j)]
  exact (orthonormal_iff_ite.1 (orthonormal_cosE hL)) i j

/-- A sum of the form `∑ i j, x i y j ⟨c_i, c_j⟩`. -/
lemma integral_cpoly_mul (hL : 0 < L) (x y : ℕ → ℝ) (M : ℕ) :
    ∫ t, cpoly L x M t * cpoly L y M t ∂(lebI 0 L) = ∑ j ∈ range M, x j * y j := by
  have hμ := intervalMeasure_volume hL
  have h1 : ∀ t, cpoly L x M t * cpoly L y M t =
      ∑ i ∈ range M, ∑ j ∈ range M, x i * y j * (cosN L i t * cosN L j t) := by
    intro t
    rw [cpoly, cpoly, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  have hi : ∀ i j : ℕ, Integrable (fun t => x i * y j * (cosN L i t * cosN L j t)) (lebI 0 L) :=
    fun i j => hμ.integrable (by fun_prop)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine sum_congr rfl fun i hi' => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  simp_rw [integral_const_mul, integral_cosN_mul hL]
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq, ite_eq_left hi']

/-- Convolution over the whole line acts on cosine polynomials through the symbol. -/
lemma conv_cpoly (hk : 0 < k) (x : ℕ → ℝ) (M : ℕ) (t : ℝ) :
    ∫ s, ptKer k t s * cpoly L x M s =
      cpoly L (fun j => symb k (j * Real.pi / L) * x j) M t := by
  have h1 : ∀ s, ptKer k t s * cpoly L x M s = ∑ j ∈ range M,
      x j * (Real.sqrt (cosW L j))⁻¹ * (ptKer k t s * Real.cos (j * Real.pi / L * s)) := by
    intro s
    rw [cpoly, mul_sum]
    exact sum_congr rfl fun j _ => by rw [cosN, cosL]; ring
  simp_rw [h1]
  have hi : ∀ ξ : ℝ, Integrable fun s => ptKer k t s * Real.cos (ξ * s) := fun ξ =>
    ((integrable_ptFun hk).comp_sub_left t).mul_bdd (c := 1) (by fun_prop) (.of_forall fun u => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [integral_finsetSum _ fun j _ => (hi _).const_mul _, cpoly]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, conv_cos hk, cosN, cosL]
  ring

end EichlerKernel
