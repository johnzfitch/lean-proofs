/-
No differential operator of order at most two commutes with `T_PT` for `k ≠ 1`.

"Every Context Casts a Shadow", Section 8.8, item (iv), expected an operator that commutes with the
truncated operator with the kernel `(2cosh((t-s)/2))^{-k}` for `k = 3/2`, and "Ramanujan's
Completion Machine", Remark 16.23, left the question open for `k > 1`. For operators of order at
most two the answer is no, for every `k > 0` other than `1`. This is known: it follows from the
classification of Y. Grabovsky and N. Hovsepyan, "On the commutation properties of finite
convolution and differential operators I", Results Math. 76 (2021), 112, arXiv:2107.03016,
Theorem 1; earlier work is by Morrison (1962), Widom (1964) and Grünbaum (1983).

The proof here is direct and local. If `L = p D² + q D + r` commutes with `T` on the test functions,
then `L_x K(x, y) = L*_y K(x, y)`. Divided by the kernel this is an equation between `p`, `q`, `r`
and polynomials in `u = tanh((x-y)/2)`. Exchanging `x` and `y` and taking three derivatives gives
`(k - 1) p' = 0`. So `p`, `q`, `r` are constant for `k ≠ 1`, and then the ends of the interval force
`p = q = 0`. The file `NoCommutingOrder.lean` has the same result for operators of any finite order.
-/
import EichlerKernel.EndConditions
import EichlerKernel.SmoothCoefficients

namespace EichlerKernel

open MeasureTheory Filter Topology Set Finset
open scoped ContDiff Polynomial

variable {k a b : ℝ}

/-! ### The equation for the coefficients -/

/-- If a function vanishes on an open interval, so does its derivative. -/
lemma deriv_zero_of_zero {F : ℝ → ℝ} {x F' : ℝ} (h : ∀ t ∈ Set.Ioo a b, F t = 0)
    (hx : x ∈ Set.Ioo a b) (hF : HasDerivAt F F' x) : F' = 0 := by
  have h1 : F =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using h t ht
  exact hF.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h1)

lemma hasDerivAt_tanh_sub (x y : ℝ) :
    HasDerivAt (fun x => Real.tanh ((x - y) / 2)) ((1 - Real.tanh ((x - y) / 2) ^ 2) / 2) x :=
  (hasDerivAt_tanh_half (x - y)).comp_sub_const x y

lemma tanh_swap (x y : ℝ) : Real.tanh ((y - x) / 2) = -Real.tanh ((x - y) / 2) := by
  rw [← Real.tanh_neg]; congr 1; ring

lemma tanh_sub_ne {x y : ℝ} (h : x ≠ y) : Real.tanh ((x - y) / 2) ≠ 0 := by
  intro h0
  rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
  have h1 := h0.resolve_right (Real.cosh_pos _).ne'
  rw [Real.sinh_eq_zero] at h1
  exact h (by linarith)

/-- **The computation for order two.** With `u = tanh((x-y)/2)` the kernel identity for
`p D² + q D + r`, divided by the kernel, is the hypothesis `h`. For `k ≠ 1` it makes `p`, `q` and
`r` constant. -/
theorem const_of_equation (hk : 0 < k) (hk1 : k ≠ 1) (hab : a < b) {p p1 p2 p3 q q1 r r1 : ℝ → ℝ}
    (hp : ∀ x ∈ Set.Ioo a b, HasDerivAt p (p1 x) x)
    (hp1 : ∀ x ∈ Set.Ioo a b, HasDerivAt p1 (p2 x) x)
    (hp2 : ∀ x ∈ Set.Ioo a b, HasDerivAt p2 (p3 x) x)
    (hr : ∀ x ∈ Set.Ioo a b, HasDerivAt r (r1 x) x)
    (h : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b,
      r x - k / 2 * Real.tanh ((x - y) / 2) * q x +
        (k * (k + 1) * Real.tanh ((x - y) / 2) ^ 2 - k) / 4 * p x =
      r y - k / 2 * Real.tanh ((x - y) / 2) * q y - q1 y +
        (k * (k + 1) * Real.tanh ((x - y) / 2) ^ 2 - k) / 4 * p y +
        k * Real.tanh ((x - y) / 2) * p1 y + p2 y) :
    ∃ P Q R : ℝ, ∀ x ∈ Set.Ioo a b, p x = P ∧ q x = Q ∧ r x = R := by
  -- the diagonal
  have e0 : ∀ y ∈ Set.Ioo a b, q1 y = p2 y := fun y hy => by
    have := h y hy y hy
    simp only [sub_self, zero_div, Real.tanh_zero] at this
    linarith
  -- the equation and the one with `x` and `y` exchanged
  have e1 : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b,
      r x - r y + (k * (k + 1) * Real.tanh ((x - y) / 2) ^ 2 - k) / 4 * (p x - p y) -
        k / 2 * Real.tanh ((x - y) / 2) * (p1 x + p1 y) = 0 := fun x hx y hy => by
    have h1 := h x hx y hy
    have h2 := h y hy x hx
    rw [tanh_swap x y] at h2
    rw [e0 y hy] at h1
    rw [e0 x hx] at h2
    linear_combination (h1 - h2) / 2
  have e2 : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, q x - q y = p1 x - p1 y := fun x hx y hy => by
    rcases eq_or_ne x y with rfl | hne
    · simp
    have h1 := h x hx y hy
    have h2 := h y hy x hx
    rw [tanh_swap x y] at h2
    rw [e0 y hy] at h1
    rw [e0 x hx] at h2
    refine mul_left_cancel₀ (mul_ne_zero hk.ne' (tanh_sub_ne hne)) ?_
    linear_combination -(h1 + h2)
  -- one derivative eliminates `r`
  have e3 : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b,
      r1 x + (k * (k + 1) * Real.tanh ((x - y) / 2) ^ 2 - k) / 4 * p1 x +
        k * (k + 1) / 4 * Real.tanh ((x - y) / 2) * (1 - Real.tanh ((x - y) / 2) ^ 2) *
          (p x - p y) - k / 2 * Real.tanh ((x - y) / 2) * p2 x -
        k / 4 * (1 - Real.tanh ((x - y) / 2) ^ 2) * (p1 x + p1 y) = 0 := fun x hx y hy => by
    refine deriv_zero_of_zero (fun t ht => e1 t ht y hy) hx ?_
    have hu := hasDerivAt_tanh_sub x y
    refine ((((hr x hx).sub_const (r y)).add ((((hu.pow 2).const_mul (k * (k + 1))).sub_const k
      |>.div_const 4).mul ((hp x hx).sub_const (p y)))).sub
        ((hu.const_mul (k / 2)).mul ((hp1 x hx).add_const (p1 y)))).congr_deriv ?_
    simp only [Pi.pow_apply]
    ring
  have e4 : ∀ x ∈ Set.Ioo a b, r1 x = 3 * k / 4 * p1 x := fun x hx => by
    have := e3 x hx x hx
    simp only [sub_self, zero_div, Real.tanh_zero] at this
    linear_combination this
  have e5 : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b,
      2 * (p2 x - p2 y) - (k + 3) * Real.tanh ((x - y) / 2) * (p1 x + p1 y) -
        2 * (k + 1) * (1 - Real.tanh ((x - y) / 2) ^ 2) * (p x - p y) = 0 := fun x hx y hy => by
    rcases eq_or_ne x y with rfl | hne
    · simp
    have h1 := e3 x hx y hy
    have h2 := e3 y hy x hx
    rw [tanh_swap x y] at h2
    rw [e4 x hx] at h1
    rw [e4 y hy] at h2
    refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero hk.ne' (tanh_sub_ne hne))
    linear_combination -4 * (h1 + h2)
  -- a second derivative
  have e6 : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b,
      2 * p3 x - (k + 3) * ((1 - Real.tanh ((x - y) / 2) ^ 2) / 2 * (p1 x + p1 y) +
        Real.tanh ((x - y) / 2) * p2 x) - 2 * (k + 1) * ((1 - Real.tanh ((x - y) / 2) ^ 2) * p1 x -
        Real.tanh ((x - y) / 2) * (1 - Real.tanh ((x - y) / 2) ^ 2) * (p x - p y)) = 0 :=
    fun x hx y hy => by
      refine deriv_zero_of_zero (fun t ht => e5 t ht y hy) hx ?_
      have hu := hasDerivAt_tanh_sub x y
      refine ((((hp2 x hx).sub_const (p2 y)).const_mul 2).sub ((hu.const_mul (k + 3)).mul
        ((hp1 x hx).add_const (p1 y)))).sub ((((hu.pow 2).const_sub 1).const_mul
          (2 * (k + 1))).mul ((hp x hx).sub_const (p y))) |>.congr_deriv ?_
      simp only [Pi.pow_apply]
      ring
  have e7 : ∀ x ∈ Set.Ioo a b, 2 * p3 x = (3 * k + 5) * p1 x := fun x hx => by
    have := e6 x hx x hx
    simp only [sub_self, zero_div, Real.tanh_zero] at this
    linear_combination this
  -- the factor `k - 1`
  have e8 : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b,
      (1 + Real.tanh ((x - y) / 2) ^ 2) * p1 x - (1 - Real.tanh ((x - y) / 2) ^ 2) * p1 y -
        2 * Real.tanh ((x - y) / 2) * p2 x = 0 := fun x hx y hy => by
    have h1 := e3 x hx y hy
    have h2 := e6 x hx y hy
    rw [e4 x hx] at h1
    rw [e7 x hx] at h2
    refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero hk.ne' (sub_ne_zero.2 hk1))
    linear_combination 2 * k * h2 - 16 * h1
  have e9 : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, Real.tanh ((x - y) / 2) * (p1 x + p1 y) +
      2 * (1 - Real.tanh ((x - y) / 2) ^ 2) * (p x - p y) = 0 := fun x hx y hy => by
    rcases eq_or_ne x y with rfl | hne
    · simp
    have h1 := e8 x hx y hy
    have h2 := e8 y hy x hx
    rw [tanh_swap x y] at h2
    have h3 : p2 x - p2 y = Real.tanh ((x - y) / 2) * (p1 x + p1 y) := by
      refine mul_left_cancel₀ (mul_ne_zero two_ne_zero (tanh_sub_ne hne)) ?_
      linear_combination -(h1 + h2)
    have h4 := e5 x hx y hy
    have h5 : k + 1 ≠ 0 := by positivity
    refine (mul_eq_zero.1 ?_).resolve_left h5
    linear_combination -h4 + 2 * h3
  have e10 : ∀ x ∈ Set.Ioo a b, p1 x = 0 := fun x hx => by
    have hu := hasDerivAt_tanh_sub x x
    have h1 := deriv_zero_of_zero (fun t ht => e9 t ht x hx) hx
      ((hu.mul ((hp1 x hx).add_const (p1 x))).add ((((hu.pow 2).const_sub 1).const_mul 2).mul
        ((hp x hx).sub_const (p x))))
    simp only [sub_self, zero_div, Real.tanh_zero] at h1
    norm_num at h1
    linarith
  obtain ⟨m, hm⟩ := exists_between hab
  refine ⟨p m, q m, r m, fun x hx => ?_⟩
  have h1 := e9 x hx m hm
  have h2 := e1 x hx m hm
  have h3 := e2 x hx m hm
  rw [e10 x hx, e10 m hm] at h1 h2 h3
  have h4 : p x - p m = 0 := by
    have h5 : 1 - Real.tanh ((x - m) / 2) ^ 2 ≠ 0 := by
      have h6 := Real.cosh_pos ((x - m) / 2)
      have h7 : 1 - Real.tanh ((x - m) / 2) ^ 2 = 1 / Real.cosh ((x - m) / 2) ^ 2 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        field_simp
        exact Real.cosh_sq_sub_sinh_sq _
      rw [h7]
      positivity
    refine (mul_eq_zero.1 ?_).resolve_left h5
    linear_combination h1 / 2
  rw [h4] at h2
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### Operators of order at most two -/

/-- The coefficients of `p D² + q D + r`. -/
def coef2 (p q r : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => r
  | 1 => q
  | _ => p

/-- `L f = p f'' + q f' + r f`. -/
noncomputable def diffOp2 (p q r f : ℝ → ℝ) (x : ℝ) : ℝ :=
  p x * deriv (deriv f) x + q x * deriv f x + r x * f x

lemma diffOp_coef2 (p q r f : ℝ → ℝ) : diffOp 2 (coef2 p q r) f = diffOp2 p q r f := by
  funext x
  simp only [diffOp, sum_range_succ, Finset.range_zero, sum_empty, zero_add, coef2,
    iteratedDeriv_zero, iteratedDeriv_succ, diffOp2]
  ring

/-- The kernel identity for `p D² + q D + r`, divided by the kernel. -/
lemma KerId.equation {p q r : ℝ → ℝ} (h : KerId 2 k a b (coef2 p q r))
    (hc : ∀ j : ℕ, j ≤ 2 → ContDiffOn ℝ j (coef2 p q r j) (Set.Ioo a b)) {x y : ℝ}
    (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    r x - k / 2 * Real.tanh ((x - y) / 2) * q x +
        (k * (k + 1) * Real.tanh ((x - y) / 2) ^ 2 - k) / 4 * p x =
      r y - k / 2 * Real.tanh ((x - y) / 2) * q y - deriv q y +
        (k * (k + 1) * Real.tanh ((x - y) / 2) ^ 2 - k) / 4 * p y +
        k * Real.tanh ((x - y) / 2) * deriv p y + deriv (deriv p) y := by
  have h1 := h.expand hc hx hy
  have h0 : tPoly k 0 = 1 := rfl
  simp only [sum_range_succ, Finset.range_zero, sum_empty, zero_add, coef2, iteratedDeriv_ptFun,
    tPoly, iteratedDeriv_succ, iteratedDeriv_zero] at h1
  simp [h0] at h1
  have h2 := (ptFun_pos k (x - y)).ne'
  refine mul_left_cancel₀ h2 ?_
  linear_combination h1

/-- **An operator of order at most two that commutes with `T` has constant coefficients if
`k ≠ 1`.** `T` is the truncated operator with the kernel `(2cosh((x-s)/2))^{-k}` on `[a, b]`, the
operator is `L f = p f'' + q f' + r f`, and `L T f = T L f` is asked for smooth functions `f` with
compact support in `(a, b)` only. The coefficients are real, defined on `(a, b)`, and as smooth as
the formal adjoint needs; nothing is assumed at the ends. ("Every Context Casts a Shadow",
Section 8.8, item (iv). Known from the classification of Grabovsky and Hovsepyan,
arXiv:2107.03016.) -/
theorem const_of_commute_two (hk : 0 < k) (hk1 : k ≠ 1) (hab : a < b) {p q r : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioo a b)) (hq : ContDiffOn ℝ 1 q (Set.Ioo a b))
    (hr : ContinuousOn r (Set.Ioo a b))
    (h : ∀ f, IsTest a b f → ∀ x ∈ Set.Ioo a b,
      diffOp2 p q r (Tint k a b f) x = Tint k a b (diffOp2 p q r f) x) :
    ∃ P Q R : ℝ, ∀ x ∈ Set.Ioo a b, p x = P ∧ q x = Q ∧ r x = R := by
  have hc : ∀ j : ℕ, j ≤ 2 → ContDiffOn ℝ j (coef2 p q r j) (Set.Ioo a b) := fun j hj => by
    interval_cases j
    · exact contDiffOn_zero.2 hr
    · exact_mod_cast hq
    · exact_mod_cast hp
  have hker : KerId 2 k a b (coef2 p q r) := kerId_of_commute hc fun f hf x hx => by
    rw [diffOp_coef2, diffOp_coef2]; exact h f hf x hx
  have hs := hker.smooth hk hab hc
  have hps : ContDiffOn ℝ ∞ p (Set.Ioo a b) := hs 2 le_rfl
  have hrs : ContDiffOn ℝ ∞ r (Set.Ioo a b) := hs 0 (by norm_num)
  have hd : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Set.Ioo a b) →
      ContDiffOn ℝ ∞ (deriv f) (Set.Ioo a b) ∧
        ∀ x ∈ Set.Ioo a b, HasDerivAt f (deriv f x) x := fun {f} hf =>
    ⟨((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 hf).2, fun x hx =>
      ((hf.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt⟩
  exact const_of_equation hk hk1 hab (hd hps).2 (hd (hd hps).1).2 (hd (hd (hd hps).1).1).2
    (hd hrs).2 fun x hx y hy => hker.equation hc hx hy

/-- **There is no commuting differential operator of order one or two for `k ≠ 1`, whatever the
domain.** Let `D` be any set of functions that contains the test functions of `(a, b)` and is mapped
into itself by `T`, for instance the smooth functions, or a domain given by boundary conditions. If
`L = p D² + q D + r` satisfies `L T f = T L f` on `(a, b)` for all `f` in `D`, then `p = q = 0` and
`r` is constant. "Every Context Casts a Shadow", Section 8.8, item (iv), expected a commuting
operator for `k = 3/2`, and "Ramanujan's Completion Machine", Remark 16.23, left the question
open for `k > 1`.
The classification behind this is known: Grabovsky and Hovsepyan, arXiv:2107.03016. -/
theorem no_commuting_order_two (hk : 0 < k) (hk1 : k ≠ 1) (hab : a < b) {p q r : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioo a b)) (hq : ContDiffOn ℝ 1 q (Set.Ioo a b))
    (hr : ContinuousOn r (Set.Ioo a b)) {D : Set (ℝ → ℝ)} (hD : ∀ f, IsTest a b f → f ∈ D)
    (hT : ∀ f ∈ D, Tint k a b f ∈ D)
    (h : ∀ f ∈ D, ∀ x ∈ Set.Ioo a b,
      diffOp2 p q r (Tint k a b f) x = Tint k a b (diffOp2 p q r f) x) :
    ∃ R : ℝ, ∀ x ∈ Set.Ioo a b, p x = 0 ∧ q x = 0 ∧ r x = R := by
  obtain ⟨P, Q, R, h1⟩ := const_of_commute_two hk hk1 hab hp hq hr fun f hf => h f (hD f hf)
  have h2 := scalar_of_const hk hab (N := 2) (c := coef2 p q r)
    (C := fun j => coef2 (fun _ => P) (fun _ => Q) (fun _ => R) j 0) (fun j hj x hx => by
      obtain ⟨e1, e2, e3⟩ := h1 x hx
      interval_cases j <;> simp [coef2, e1, e2, e3]) hD hT fun f hf x hx => by
        rw [diffOp_coef2, diffOp_coef2]; exact h f hf x hx
  have hP : P = 0 := h2 2 (by norm_num) le_rfl
  have hQ : Q = 0 := h2 1 le_rfl (by norm_num)
  subst hP hQ
  exact ⟨R, h1⟩

/-- The case of all smooth functions: for `k ≠ 1` only the constants commute with `T`. -/
theorem no_commuting_order_two_smooth (hk : 0 < k) (hk1 : k ≠ 1) (hab : a < b) {p q r : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioo a b)) (hq : ContDiffOn ℝ 1 q (Set.Ioo a b))
    (hr : ContinuousOn r (Set.Ioo a b))
    (h : ∀ f, ContDiff ℝ ∞ f → ∀ x ∈ Set.Ioo a b,
      diffOp2 p q r (Tint k a b f) x = Tint k a b (diffOp2 p q r f) x) :
    ∃ R : ℝ, ∀ x ∈ Set.Ioo a b, p x = 0 ∧ q x = 0 ∧ r x = R :=
  no_commuting_order_two hk hk1 hab hp hq hr (D := {f | ContDiff ℝ ∞ f}) (fun _ hf => hf.smooth)
    (fun f hf => contDiff_Tint
      ((show ContDiff ℝ ∞ f from hf).continuous.intervalIntegrable a b)) h

end EichlerKernel
