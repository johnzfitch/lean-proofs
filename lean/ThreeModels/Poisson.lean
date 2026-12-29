/-
"Three Models, One Forcing", Section 3.1: the `k`-twisted Poisson kernel, the Poisson transform
(Definition 3.1) and Proposition 3.2 (its image consists of eigenfunctions of the weight-`k`
Laplacian).

The twist `((z̄-u)/(z-u))^{k/2}` is taken with the continuous branch `0 < arg(z-u) < π`, as in the
proof of Proposition 3.2, so it is `e^{-ik arg(z-u)}`. The kernel is
`y^s (z-u)^{-(s+k/2)} (z̄-u)^{-(s-k/2)}`. Functions `y^p w^{-a} w̄^{-b}` form a family that is
closed under `∂_x` and `∂_y`, and so do their integrals against `F`. The eigenvalue equation is the
same computation for both.
-/
import ThreeModels.CFunction
import Mathlib.Topology.Compactification.OnePoint.Basic

namespace ThreeModels

open Complex MeasureTheory Set Filter Topology ComplexConjugate

/-! ### Definitions -/

/-- `∂f/∂x`, where `z = x + iy`. -/
noncomputable def dx (f : ℂ → ℂ) (z : ℂ) : ℂ := deriv (fun t : ℝ => f (z + t)) 0

/-- `∂f/∂y`, where `z = x + iy`. -/
noncomputable def dy (f : ℂ → ℂ) (z : ℂ) : ℂ := deriv (fun t : ℝ => f (z + t * I)) 0

/-- The weight-`k` hyperbolic Laplacian `Δ_k = -y² (∂_x² + ∂_y²) + iky ∂_x`. -/
noncomputable def laplacian (k : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(z.im : ℂ) ^ 2 * (dx (dx f) z + dy (dy f) z) + I * k * z.im * dx f z

/-- The twist factor `j_k(z,u) = ((z̄-u)/(z-u))^{k/2} = e^{-ik arg(z-u)}`, with the continuous
branch on the upper half-plane. -/
noncomputable def twist (k : ℝ) (z : ℂ) (u : ℝ) : ℂ := exp (-(k * arg (z - u)) * I)

/-- The `k`-twisted Poisson kernel, equation (2). -/
noncomputable def poissonKernel (s : ℂ) (k : ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  ((z.im / ‖z - u‖ ^ 2 : ℝ) : ℂ) ^ s * twist k z u

/-- **Definition 3.1**, the Poisson transform `(P_{s,k} F)(z) = ∫ P_s^{(k)}(z,u) F(u) du`. -/
noncomputable def poisson (s : ℂ) (k : ℝ) (F : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, poissonKernel s k z u * F u

/-! ### The family `y^p w^{-a} w̄^{-b}` -/

/-- `y^p w^{-a} w̄^{-b}` with `w = x + iy`. -/
noncomputable def tf (p a b w : ℂ) : ℂ := (w.im : ℂ) ^ p * w ^ (-a) * conj w ^ (-b)

lemma uhp_slit {w : ℂ} (hw : 0 < w.im) : w ∈ slitPlane := Or.inr hw.ne'

lemma uhp_slit' {w : ℂ} (hw : 0 < w.im) : conj w ∈ slitPlane := Or.inr (by simpa using hw.ne')

lemma uhp_ne {w : ℂ} (hw : 0 < w.im) : w ≠ 0 := slitPlane_ne_zero (uhp_slit hw)

lemma uhp_ne' {w : ℂ} (hw : 0 < w.im) : conj w ≠ 0 := slitPlane_ne_zero (uhp_slit' hw)

lemma im_cpow_ne {w : ℂ} (hw : 0 < w.im) : (w.im : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'

lemma cpow_neg_succ {w : ℂ} (hw : w ≠ 0) (a : ℂ) : w ^ (-(a + 1)) = w ^ (-a) / w := by
  rw [show -(a + 1) = -a - 1 by ring, cpow_sub _ _ hw, cpow_one]

lemma tf_sub_one {w : ℂ} (hw : 0 < w.im) (p a b : ℂ) :
    w.im * tf (p - 1) a b w = tf p a b w := by
  have := im_cpow_ne hw
  rw [tf, tf, cpow_sub _ _ this, cpow_one]
  field_simp

/-- `w̄ - w = -2iy`. -/
lemma tf_sub {w : ℂ} (hw : 0 < w.im) (p a b : ℂ) :
    tf p (a + 1) b w - tf p a (b + 1) w = -2 * I * w.im * tf p (a + 1) (b + 1) w := by
  have h1 := uhp_ne hw
  have h2 := uhp_ne' hw
  have h3 : w - conj w = 2 * w.im * I := by rw [sub_conj]; push_cast; ring
  rw [tf, tf, tf, cpow_neg_succ h1, cpow_neg_succ h2]
  field_simp
  linear_combination -((w.im : ℂ) ^ p * w ^ (-a) * conj w ^ (-b)) * h3

lemma hasDerivAt_tf_x {w : ℂ} (hw : 0 < w.im) (p a b : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => tf p a b (w + t))
      (-a * tf p (a + 1) b (w + t) - b * tf p a (b + 1) (w + t)) t := by
  have hw' : 0 < (w + t).im := by simpa
  have d1 : HasDerivAt (fun t : ℝ => (w + t : ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp.const_add w
  have d2 : HasDerivAt (fun t : ℝ => (conj (w + t) : ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp.const_add (conj w)
  have p1 := ((hasDerivAt_id (w + t : ℂ)).cpow_const (c := -a) (uhp_slit hw')).comp t d1
  have p2 := ((hasDerivAt_id (conj (w + t) : ℂ)).cpow_const (c := -b) (uhp_slit' hw')).comp t d2
  have p3 := (p1.mul p2).const_mul ((w.im : ℂ) ^ p)
  refine (p3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · simp only [tf, Function.comp_apply, id, show (w + t).im = w.im by simp]
    rw [show -(a + 1) = -a - 1 by ring, show -(b + 1) = -b - 1 by ring]
    ring
  · simp only [tf, Pi.mul_apply, Function.comp_apply, id, show (w + x).im = w.im by simp]
    ring

lemma hasDerivAt_tf_y {w : ℂ} (p a b : ℂ) {t : ℝ} (hw : 0 < (w + t * I).im) :
    HasDerivAt (fun t : ℝ => tf p a b (w + t * I))
      (p * tf (p - 1) a b (w + t * I) - I * a * tf p (a + 1) b (w + t * I) +
        I * b * tf p a (b + 1) (w + t * I)) t := by
  have d1 : HasDerivAt (fun t : ℝ => (w + t * I : ℂ)) I t := by
    simpa using ((hasDerivAt_id' t).ofReal_comp.mul_const I).const_add w
  have d2 : HasDerivAt (fun t : ℝ => (conj (w + t * I) : ℂ)) (-I) t := by
    simpa using ((hasDerivAt_id' t).ofReal_comp.mul_const (-I)).const_add (conj w)
  have d3 : HasDerivAt (fun t : ℝ => (((w + t * I).im : ℝ) : ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp.const_add (w.im : ℂ)
  have p1 := ((hasDerivAt_id (w + t * I : ℂ)).cpow_const (c := -a) (uhp_slit hw)).comp t d1
  have p2 := ((hasDerivAt_id (conj (w + t * I) : ℂ)).cpow_const (c := -b)
    (uhp_slit' hw)).comp t d2
  have p4 := ((hasDerivAt_id (((w + t * I).im : ℝ) : ℂ)).cpow_const (c := p)
    (Or.inl (by simpa using hw))).comp t d3
  refine ((p4.mul p1).mul p2).congr_deriv ?_
  simp only [tf, Function.comp_apply, id, Pi.mul_apply]
  rw [show -(a + 1) = -a - 1 by ring, show -(b + 1) = -b - 1 by ring]
  ring

/-! ### The eigenvalue equation for a closed family -/

lemma dx_congr {f g : ℂ → ℂ} (h : ∀ z : ℂ, 0 < z.im → f z = g z) {z : ℂ} (hz : 0 < z.im) :
    dx f z = dx g z :=
  Filter.EventuallyEq.deriv_eq (Eventually.of_forall fun t => h _ (by simpa))

lemma dy_congr {f g : ℂ → ℂ} (h : ∀ z : ℂ, 0 < z.im → f z = g z) {z : ℂ} (hz : 0 < z.im) :
    dy f z = dy g z := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [lt_mem_nhds (neg_lt_zero.2 hz)] with t ht
  exact h _ (by simp; linarith)

/-- A family `T p a b` of functions on the upper half-plane with the derivatives and the relations
of `y^p w^{-a} w̄^{-b}`, for `Re (a+b) > c`. -/
structure ClosedFamily (c : ℝ) (T : ℂ → ℂ → ℂ → ℂ → ℂ) : Prop where
  deriv_x : ∀ p a b z : ℂ, c < (a + b).re → 0 < z.im → HasDerivAt (fun t : ℝ => T p a b (z + t))
    (-a * T p (a + 1) b z - b * T p a (b + 1) z) 0
  deriv_y : ∀ p a b z : ℂ, c < (a + b).re → 0 < z.im →
    HasDerivAt (fun t : ℝ => T p a b (z + t * I))
      (p * T (p - 1) a b z - I * a * T p (a + 1) b z + I * b * T p a (b + 1) z) 0
  im_mul : ∀ p a b z : ℂ, 0 < z.im → z.im * T (p - 1) a b z = T p a b z
  rel : ∀ p a b z : ℂ, c < (a + b).re → 0 < z.im →
    T p (a + 1) b z - T p a (b + 1) z = -2 * I * z.im * T p (a + 1) (b + 1) z

/-- The eigenvalue equation: `Δ_k T = s(1-s) T` for `T = T(s, s+k/2, s-k/2)`. -/
lemma ClosedFamily.eigen {c : ℝ} {T : ℂ → ℂ → ℂ → ℂ → ℂ} (h : ClosedFamily c T) {s : ℂ} (k : ℝ)
    (hs : c < 2 * s.re) {z : ℂ} (hz : 0 < z.im) :
    laplacian k (T s (s + k / 2) (s - k / 2)) z =
      s * (1 - s) * T s (s + k / 2) (s - k / 2) z := by
  set a := s + k / 2 with ha
  set b := s - k / 2 with hb
  have hab : c < (a + b).re := by
    rw [show a + b = 2 * s by rw [ha, hb]; ring]; simpa using hs
  have hab1 : c < (a + 1 + b).re := by simp only [add_re, one_re] at *; linarith
  have hab2 : c < (a + (b + 1)).re := by simp only [add_re, one_re] at *; linarith
  have hx : ∀ w : ℂ, 0 < w.im → dx (T s a b) w = -a * T s (a + 1) b w - b * T s a (b + 1) w :=
    fun w hw => (h.deriv_x s a b w hab hw).deriv
  have hy : ∀ w : ℂ, 0 < w.im → dy (T s a b) w = s * T (s - 1) a b w - I * a * T s (a + 1) b w +
      I * b * T s a (b + 1) w := fun w hw => (h.deriv_y s a b w hab hw).deriv
  have hxx : dx (dx (T s a b)) z = -a * (-(a + 1) * T s (a + 1 + 1) b z -
      b * T s (a + 1) (b + 1) z) - b * (-a * T s (a + 1) (b + 1) z -
      (b + 1) * T s a (b + 1 + 1) z) := by
    rw [dx_congr hx hz]
    exact (((h.deriv_x s (a + 1) b z hab1 hz).const_mul (-a)).fun_sub
      ((h.deriv_x s a (b + 1) z hab2 hz).const_mul b)).deriv
  have hyy : dy (dy (T s a b)) z = s * ((s - 1) * T (s - 1 - 1) a b z -
      I * a * T (s - 1) (a + 1) b z + I * b * T (s - 1) a (b + 1) z) -
      I * a * (s * T (s - 1) (a + 1) b z - I * (a + 1) * T s (a + 1 + 1) b z +
        I * b * T s (a + 1) (b + 1) z) +
      I * b * (s * T (s - 1) a (b + 1) z - I * a * T s (a + 1) (b + 1) z +
        I * (b + 1) * T s a (b + 1 + 1) z) := by
    rw [dy_congr hy hz]
    exact ((((h.deriv_y (s - 1) a b z hab hz).const_mul s).fun_sub
      ((h.deriv_y s (a + 1) b z hab1 hz).const_mul (I * a))).fun_add
      ((h.deriv_y s a (b + 1) z hab2 hz).const_mul (I * b))).deriv
  have m1 := h.im_mul s a b z hz
  have m2 := h.im_mul (s - 1) a b z hz
  have m3 := h.im_mul s (a + 1) b z hz
  have m4 := h.im_mul s a (b + 1) z hz
  have r1 := h.rel s a b z hab hz
  have hi : I ^ 2 = -1 := I_sq
  have hs2 : 2 * s = a + b := by rw [ha, hb]; ring
  have hk2 : (k : ℂ) = a - b := by rw [ha, hb]; ring
  rw [laplacian, hxx, hyy, hx z hz]
  set y : ℂ := (z.im : ℂ)
  linear_combination (-(s * (s - 1) * y)) * m2 - s * (s - 1) * m1 +
    2 * I * a * s * y * m3 - 2 * I * b * s * y * m4 + 2 * I * a * b * y * r1 -
    y ^ 2 * (a * (a + 1) * T s (a + 1 + 1) b z + 2 * a * b * T s (a + 1) (b + 1) z +
      b * (b + 1) * T s a (b + 1 + 1) z) * hi +
    (I * y * a * T s (a + 1) b z - I * y * b * T s a (b + 1) z) * hs2 -
    (I * y * a * T s (a + 1) b z + I * y * b * T s a (b + 1) z) * hk2

/-! ### The kernel -/

lemma arg_uhp {w : ℂ} (hw : 0 < w.im) : 0 < arg w ∧ arg w < Real.pi :=
  ⟨(arg_nonneg_iff.2 hw.le).lt_of_ne fun h => hw.ne' (arg_eq_zero_iff.1 h.symm).2,
    arg_lt_pi_iff.2 (Or.inr hw.ne')⟩

/-- `y^s w^{-(s+k/2)} w̄^{-(s-k/2)} = (y/|w|²)^s e^{-ik arg w}` for `Im w > 0`. -/
lemma tf_polar {w : ℂ} (hw : 0 < w.im) (s : ℂ) (k : ℝ) :
    tf s (s + k / 2) (s - k / 2) w =
      ((w.im / ‖w‖ ^ 2 : ℝ) : ℂ) ^ s * exp (-(k * arg w) * I) := by
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 (uhp_ne hw)
  have hc : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
  obtain ⟨a1, a2⟩ := arg_uhp hw
  have e1 : w = (‖w‖ : ℂ) * exp ((arg w : ℝ) * I) := (norm_mul_exp_arg_mul_I w).symm
  have e2 : conj w = (‖w‖ : ℂ) * exp (((-arg w : ℝ) : ℂ) * I) := by
    conv_lhs => rw [e1]
    rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I]
    congr 2; push_cast; ring
  have p1 : ∀ c : ℂ, w ^ c = (‖w‖ : ℂ) ^ c * exp (c * (arg w : ℝ) * I) := fun c => by
    conv_lhs => rw [e1]
    exact cpow_polar h0 (by linarith) a2.le c
  have p2 : ∀ c : ℂ, conj w ^ c = (‖w‖ : ℂ) ^ c * exp (c * ((-arg w : ℝ) : ℂ) * I) := fun c => by
    rw [e2]
    exact cpow_polar h0 (by linarith) (by linarith) c
  have p3 : ((w.im / ‖w‖ ^ 2 : ℝ) : ℂ) ^ s = (w.im : ℂ) ^ s * (‖w‖ : ℂ) ^ (-(2 * s)) := by
    have h1 : 0 ≤ (‖w‖ ^ 2)⁻¹ := by positivity
    rw [div_eq_mul_inv, ofReal_mul, mul_cpow_ofReal_nonneg hw.le h1,
      cpow_def_of_ne_zero (ofReal_ne_zero.2 (by positivity : (‖w‖ ^ 2)⁻¹ ≠ 0)),
      cpow_def_of_ne_zero hc, ← ofReal_log h1, ← ofReal_log h0.le, Real.log_inv, Real.log_pow]
    congr 2; push_cast; ring
  rw [tf, p1, p2, p3, show -(2 * s) = -(s + k / 2) + -(s - k / 2) by ring, cpow_add _ _ hc,
    show (-(k * arg w) * I : ℂ) = -(s + k / 2) * (arg w : ℝ) * I +
      -(s - k / 2) * ((-arg w : ℝ) : ℂ) * I by push_cast; ring, exp_add]
  ring

lemma sub_im' (z : ℂ) (u : ℝ) : (z - u).im = z.im := by simp

theorem poissonKernel_eq {z : ℂ} (hz : 0 < z.im) (s : ℂ) (k u : ℝ) :
    poissonKernel s k z u = tf s (s + k / 2) (s - k / 2) (z - u) := by
  rw [tf_polar (by rwa [sub_im']), sub_im', poissonKernel, twist]

/-- The square of the twist for `k = 1` is the quotient `(z̄-u)/(z-u)` of equation (2): the twist
`j_k` is the power `k/2` of this quotient. -/
theorem twist_sq {z : ℂ} (hz : 0 < z.im) (u : ℝ) : twist 2 z u = (conj z - u) / (z - u) := by
  have hw : 0 < (z - u).im := by rwa [sub_im']
  have h := norm_mul_exp_arg_mul_I (z - u)
  have h0 : (‖z - u‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 (uhp_ne hw))
  have e2 : conj z - u = (‖z - u‖ : ℂ) * exp (-(arg (z - u) : ℂ) * I) := by
    have := congrArg conj h
    rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I, map_sub, conj_ofReal]
      at this
    rw [← this]; congr 2; ring
  rw [e2]
  nth_rw 3 [← h]
  rw [mul_div_mul_left _ _ h0, ← exp_sub, twist]
  congr 1; push_cast; ring

lemma closedFamily_kernel (c u : ℝ) : ClosedFamily c fun p a b z => tf p a b (z - u) where
  deriv_x p a b z _ hz := by
    have h := hasDerivAt_tf_x (w := z - u) (by rwa [sub_im']) p a b 0
    simp only [ofReal_zero, add_zero] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp only; congr 1; ring)
  deriv_y p a b z _ hz := by
    have h := hasDerivAt_tf_y (w := z - u) p a b (t := 0) (by simpa)
    simp only [ofReal_zero, zero_mul, add_zero] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp only; congr 1; ring)
  im_mul p a b z hz := by
    have h := tf_sub_one (w := z - u) (by rwa [sub_im']) p a b
    rwa [sub_im'] at h
  rel p a b z _ hz := by
    have h := tf_sub (w := z - u) (by rwa [sub_im']) p a b
    rwa [sub_im'] at h

lemma laplacian_congr {f g : ℂ → ℂ} (k : ℝ) (h : ∀ z : ℂ, 0 < z.im → f z = g z) {z : ℂ}
    (hz : 0 < z.im) : laplacian k f z = laplacian k g z := by
  rw [laplacian, laplacian, dx_congr h hz, dx_congr (fun w hw => dx_congr h hw) hz,
    dy_congr (fun w hw => dy_congr h hw) hz]

/-- **Proposition 3.2 for the kernel**: `Δ_k P_s^{(k)}(·,u) = s(1-s) P_s^{(k)}(·,u)` on the upper
half-plane, for every complex `s` and real `k` and `u`. -/
theorem laplacian_poissonKernel (s : ℂ) (k u : ℝ) {z : ℂ} (hz : 0 < z.im) :
    laplacian k (fun z => poissonKernel s k z u) z = s * (1 - s) * poissonKernel s k z u := by
  rw [laplacian_congr k (fun w hw => poissonKernel_eq hw s k u) hz, poissonKernel_eq hz]
  exact (closedFamily_kernel (2 * s.re - 1) u).eigen k (by linarith) hz

/-! ### The transform -/

/-- A bound of the kernels, uniform for `z` near `z₀`. -/
lemma tf_bound {z₀ : ℂ} (hz : 0 < z₀.im) (p a b : ℂ) (hab : 0 < (a + b).re) :
    ∃ C, 0 < C ∧ ∀ z : ℂ, ‖z - z₀‖ < z₀.im / 2 → ∀ u : ℝ,
      ‖tf p a b (z - u)‖ ≤ C * (1 + u ^ 2) ^ (-(a + b).re / 2) := by
  set y := z₀.im with hy
  set R := ‖z₀‖ + y / 2 with hR
  have hR0 : 0 < R := by positivity
  set m := 2 + (1 + 2 * R ^ 2) * (4 / y ^ 2) with hm
  have hm0 : 0 < m := by positivity
  refine ⟨((y / 2) ^ p.re + (3 * y / 2) ^ p.re) * m ^ ((a + b).re / 2) *
    (Real.exp (Real.pi * |a.im|) * Real.exp (Real.pi * |b.im|)), by positivity, fun z hzz u => ?_⟩
  have i1 : |z.im - y| < y / 2 := by
    have := abs_im_le_norm (z - z₀)
    rw [sub_im] at this
    linarith
  obtain ⟨i2, i3⟩ := abs_lt.1 i1
  have hw : 0 < (z - u).im := by rw [sub_im']; linarith
  have hn : 0 < ‖z - u‖ := norm_pos_iff.2 (uhp_ne hw)
  have n1 : y / 2 ≤ ‖z - u‖ := by
    have := abs_im_le_norm (z - u)
    rw [sub_im', abs_of_pos (by linarith)] at this
    linarith
  have n2 : 1 + u ^ 2 ≤ m * ‖z - u‖ ^ 2 := by
    have k1 : |u| ≤ ‖z - u‖ + R := by
      have h1 : ‖(u : ℂ)‖ ≤ ‖z - u‖ + ‖z‖ := by
        have h := norm_sub_le z (z - u)
        rw [sub_sub_cancel] at h
        linarith
      have h2 : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
        have h := norm_add_le (z - z₀) z₀
        rwa [sub_add_cancel] at h
      rw [norm_real, Real.norm_eq_abs] at h1
      linarith
    have k2 : u ^ 2 ≤ 2 * ‖z - u‖ ^ 2 + 2 * R ^ 2 := by
      have : u ^ 2 ≤ (‖z - u‖ + R) ^ 2 := by
        rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) k1 2
      nlinarith [sq_nonneg (‖z - u‖ - R)]
    have k3 : 1 ≤ 4 / y ^ 2 * ‖z - u‖ ^ 2 := by
      rw [div_mul_eq_mul_div, one_le_div (by positivity)]
      nlinarith
    have k4 : 0 < 1 + 2 * R ^ 2 := by positivity
    calc 1 + u ^ 2 ≤ 2 * ‖z - u‖ ^ 2 + (1 + 2 * R ^ 2) * 1 := by linarith
      _ ≤ 2 * ‖z - u‖ ^ 2 + (1 + 2 * R ^ 2) * (4 / y ^ 2 * ‖z - u‖ ^ 2) := by gcongr
      _ = _ := by rw [hm]; ring
  have n3 : ‖z - u‖ ^ (-(a + b).re) ≤ m ^ ((a + b).re / 2) * (1 + u ^ 2) ^ (-(a + b).re / 2) := by
    have h1 : 0 < 1 + u ^ 2 := by positivity
    have h2 : (1 + u ^ 2) / m ≤ ‖z - u‖ ^ 2 := by
      rw [div_le_iff₀ hm0]; linarith
    have h3 := Real.rpow_le_rpow_of_nonpos (by positivity) h2
      (by linarith : -(a + b).re / 2 ≤ 0)
    have h4 : (‖z - u‖ ^ 2) ^ (-(a + b).re / 2) = ‖z - u‖ ^ (-(a + b).re) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 1; push_cast; ring
    rw [h4, Real.div_rpow h1.le hm0.le, neg_div, Real.rpow_neg hm0.le, div_inv_eq_mul] at h3
    rw [neg_div]; linarith
  have e1 : ∀ (w c : ℂ), w ≠ 0 → ‖w ^ (-c)‖ ≤ ‖w‖ ^ (-c.re) * Real.exp (Real.pi * |c.im|) := by
    intro w c hw0
    rw [norm_cpow_of_ne_zero hw0, neg_re, neg_im, div_eq_mul_inv, ← Real.exp_neg]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    calc -(arg w * -c.im) ≤ |arg w * c.im| := by rw [mul_neg, neg_neg]; exact le_abs_self _
      _ = |arg w| * |c.im| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (abs_arg_le_pi w) (abs_nonneg _)
  have e2 : ‖(((z - u).im : ℝ) : ℂ) ^ p‖ ≤ (y / 2) ^ p.re + (3 * y / 2) ^ p.re := by
    rw [norm_cpow_eq_rpow_re_of_pos hw, sub_im']
    have q1 : (0 : ℝ) ≤ (y / 2) ^ p.re := by positivity
    have q2 : (0 : ℝ) ≤ (3 * y / 2) ^ p.re := by positivity
    rcases le_total 0 p.re with h | h
    · have := Real.rpow_le_rpow (by linarith) (by linarith : z.im ≤ 3 * y / 2) h
      linarith
    · have := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith : y / 2 ≤ z.im) h
      linarith
  have e3 := e1 _ a (uhp_ne hw)
  have e4 := e1 _ b (uhp_ne' hw)
  rw [norm_conj] at e4
  rw [tf, norm_mul, norm_mul]
  calc _ ≤ ((y / 2) ^ p.re + (3 * y / 2) ^ p.re) *
        (‖z - u‖ ^ (-a.re) * Real.exp (Real.pi * |a.im|)) *
        (‖z - u‖ ^ (-b.re) * Real.exp (Real.pi * |b.im|)) := by gcongr
    _ = ((y / 2) ^ p.re + (3 * y / 2) ^ p.re) * ‖z - u‖ ^ (-(a + b).re) *
        (Real.exp (Real.pi * |a.im|) * Real.exp (Real.pi * |b.im|)) := by
        rw [add_re, neg_add, Real.rpow_add hn]; ring
    _ ≤ ((y / 2) ^ p.re + (3 * y / 2) ^ p.re) *
        (m ^ ((a + b).re / 2) * (1 + u ^ 2) ^ (-(a + b).re / 2)) *
        (Real.exp (Real.pi * |a.im|) * Real.exp (Real.pi * |b.im|)) := by gcongr
    _ = _ := by ring

lemma continuous_tf {z : ℂ} (hz : 0 < z.im) (p a b : ℂ) :
    Continuous fun u : ℝ => tf p a b (z - u) := by
  have h : ∀ u : ℝ, 0 < (z - u).im := fun u => by rwa [sub_im']
  simp only [tf, sub_im']
  exact (continuous_const.mul (Continuous.cpow (by fun_prop) continuous_const
    fun u => uhp_slit (h u))).mul (Continuous.cpow (by fun_prop) continuous_const
      fun u => uhp_slit' (h u))

/-- The integrals `∫ y^p (z-u)^{-a} (z̄-u)^{-b} F(u) du`. -/
noncomputable def tInt (F : ℝ → ℂ) (p a b z : ℂ) : ℂ := ∫ u : ℝ, tf p a b (z - u) * F u

lemma integrable_tInt {F : ℝ → ℂ} (hF : AEStronglyMeasurable F volume) {M : ℝ}
    (hM : ∀ u, ‖F u‖ ≤ M) (p : ℂ) {a b z : ℂ} (hab : 1 < (a + b).re) (hz : 0 < z.im) :
    Integrable fun u : ℝ => tf p a b (z - u) * F u := by
  obtain ⟨C, -, h⟩ := tf_bound hz p a b (by linarith)
  refine Integrable.mul_bdd (c := M) ?_ hF (Eventually.of_forall hM)
  exact ((integrable_bracket hab).const_mul C).mono'
    (continuous_tf hz p a b).aestronglyMeasurable
    (Eventually.of_forall (h z (by simpa using half_pos hz)))

lemma closedFamily_tInt {F : ℝ → ℂ} (hF : AEStronglyMeasurable F volume) {M : ℝ}
    (hM : ∀ u, ‖F u‖ ≤ M) : ClosedFamily 1 (tInt F) where
  deriv_x p a b z hab hz := by
    have h1 : 1 < (a + 1 + b).re := by simp only [add_re, one_re] at *; linarith
    have h2 : 1 < (a + (b + 1)).re := by simp only [add_re, one_re] at *; linarith
    have i1 := integrable_tInt hF hM p h1 hz
    have i2 := integrable_tInt hF hM p h2 hz
    obtain ⟨C, hC, b1⟩ := tf_bound hz p (a + 1) b (by linarith)
    obtain ⟨D, hD, b2⟩ := tf_bound hz p a (b + 1) (by linarith)
    have e : -a * tInt F p (a + 1) b z - b * tInt F p a (b + 1) z = ∫ u : ℝ,
        (-a * tf p (a + 1) b (z + (0 : ℝ) - u) - b * tf p a (b + 1) (z + (0 : ℝ) - u)) * F u := by
      rw [tInt, tInt, ← integral_const_mul, ← integral_const_mul,
        ← integral_sub (i1.const_mul _) (i2.const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [ofReal_zero, add_zero]; ring
    rw [e]
    have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have near : ∀ t ∈ Metric.ball (0 : ℝ) (z.im / 2), ‖(z + t : ℂ) - z‖ < z.im / 2 := by
      intro t ht
      rw [add_sub_cancel_left, norm_real]
      simpa using ht
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (t : ℝ) u => tf p a b (z + t - u) * F u)
      (F' := fun (t : ℝ) u =>
        (-a * tf p (a + 1) b (z + t - u) - b * tf p a (b + 1) (z + t - u)) * F u)
      (bound := fun u => (‖a‖ * (C * (1 + u ^ 2) ^ (-(a + 1 + b).re / 2)) +
        ‖b‖ * (D * (1 + u ^ 2) ^ (-(a + (b + 1)).re / 2))) * M)
      (Metric.ball_mem_nhds _ (half_pos hz)) (Eventually.of_forall fun t => ?_) ?_ ?_ ?_ ?_ ?_).2
    · exact (continuous_tf (z := z + t) (by simpa) p a b).aestronglyMeasurable.mul hF
    · simpa using integrable_tInt hF hM p hab hz
    · simp only [ofReal_zero, add_zero]
      exact (((continuous_tf hz p (a + 1) b).const_mul (-a)).sub
        ((continuous_tf hz p a (b + 1)).const_mul b)).aestronglyMeasurable.mul hF
    · refine Eventually.of_forall fun u t ht => ?_
      have n := near t ht
      rw [norm_mul]
      refine mul_le_mul ((norm_sub_le _ _).trans ?_) (hM u) (norm_nonneg _) (by positivity)
      rw [norm_mul, norm_mul, norm_neg]
      exact add_le_add (mul_le_mul_of_nonneg_left (b1 _ n u) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (b2 _ n u) (norm_nonneg _))
    · exact ((((integrable_bracket h1).const_mul C).const_mul _).add
        (((integrable_bracket h2).const_mul D).const_mul _)).mul_const _
    · refine Eventually.of_forall fun u t _ => ?_
      have h := hasDerivAt_tf_x (w := z - u) (by rwa [sub_im']) p a b t
      rw [show z - u + t = z + t - u by ring] at h
      refine (h.mul_const (F u)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      simp only
      rw [show z - u + x = z + x - u by ring]
  deriv_y p a b z hab hz := by
    have h1 : 1 < (a + 1 + b).re := by simp only [add_re, one_re] at *; linarith
    have h2 : 1 < (a + (b + 1)).re := by simp only [add_re, one_re] at *; linarith
    have i0 := integrable_tInt hF hM (p - 1) hab hz
    have i1 := integrable_tInt hF hM p h1 hz
    have i2 := integrable_tInt hF hM p h2 hz
    obtain ⟨B, hB, b0⟩ := tf_bound hz (p - 1) a b (by linarith)
    obtain ⟨C, hC, b1⟩ := tf_bound hz p (a + 1) b (by linarith)
    obtain ⟨D, hD, b2⟩ := tf_bound hz p a (b + 1) (by linarith)
    have i3 : Integrable fun u : ℝ => p * (tf (p - 1) a b (z - u) * F u) -
        I * a * (tf p (a + 1) b (z - u) * F u) := (i0.const_mul _).sub (i1.const_mul _)
    have e : p * tInt F (p - 1) a b z - I * a * tInt F p (a + 1) b z +
        I * b * tInt F p a (b + 1) z = ∫ u : ℝ,
        (p * tf (p - 1) a b (z + (0 : ℝ) * I - u) - I * a * tf p (a + 1) b (z + (0 : ℝ) * I - u) +
          I * b * tf p a (b + 1) (z + (0 : ℝ) * I - u)) * F u := by
      rw [tInt, tInt, tInt, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_sub (i0.const_mul _) (i1.const_mul _),
        ← integral_add i3 (i2.const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [ofReal_zero, zero_mul, add_zero]; ring
    rw [e]
    have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have near : ∀ t ∈ Metric.ball (0 : ℝ) (z.im / 2), ‖(z + t * I : ℂ) - z‖ < z.im / 2 := by
      intro t ht
      rw [add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real]
      simpa using ht
    have up : ∀ t ∈ Metric.ball (0 : ℝ) (z.im / 2), 0 < (z + t * I : ℂ).im := by
      intro t ht
      have h := (abs_lt.1 (by simpa using ht : |t| < z.im / 2)).1
      simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      linarith
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (t : ℝ) u => tf p a b (z + t * I - u) * F u)
      (F' := fun (t : ℝ) u => (p * tf (p - 1) a b (z + t * I - u) -
        I * a * tf p (a + 1) b (z + t * I - u) + I * b * tf p a (b + 1) (z + t * I - u)) * F u)
      (bound := fun u => (‖p‖ * (B * (1 + u ^ 2) ^ (-(a + b).re / 2)) +
        ‖a‖ * (C * (1 + u ^ 2) ^ (-(a + 1 + b).re / 2)) +
        ‖b‖ * (D * (1 + u ^ 2) ^ (-(a + (b + 1)).re / 2))) * M)
      (Metric.ball_mem_nhds _ (half_pos hz)) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Metric.ball_mem_nhds _ (half_pos hz)] with t ht
      exact (continuous_tf (up t ht) p a b).aestronglyMeasurable.mul hF
    · simpa using integrable_tInt hF hM p hab hz
    · simp only [ofReal_zero, zero_mul, add_zero]
      exact ((((continuous_tf hz (p - 1) a b).const_mul p).sub
        ((continuous_tf hz p (a + 1) b).const_mul (I * a))).add
        ((continuous_tf hz p a (b + 1)).const_mul (I * b))).aestronglyMeasurable.mul hF
    · refine Eventually.of_forall fun u t ht => ?_
      have n := near t ht
      rw [norm_mul]
      refine mul_le_mul ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_))
        (hM u) (norm_nonneg _) (by positivity)
      · rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (b0 _ n u) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (b1 _ n u) (norm_nonneg _))
      · rw [norm_mul, norm_mul, norm_I, one_mul]
        exact mul_le_mul_of_nonneg_left (b2 _ n u) (norm_nonneg _)
    · exact ((((integrable_bracket hab).const_mul B).const_mul _).add
        (((integrable_bracket h1).const_mul C).const_mul _)).add
        (((integrable_bracket h2).const_mul D).const_mul _) |>.mul_const _
    · refine Eventually.of_forall fun u t ht => ?_
      have h := hasDerivAt_tf_y (w := z - u) p a b (t := t) (by
        rw [show z - u + t * I = z + t * I - u by ring, sub_im']; exact up t ht)
      rw [show z - u + t * I = z + t * I - u by ring] at h
      refine (h.mul_const (F u)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      simp only
      rw [show z - u + x * I = z + x * I - u by ring]
  im_mul p a b z hz := by
    rw [tInt, tInt, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have h := (closedFamily_kernel 0 u).im_mul p a b z hz
    simp only at h ⊢
    rw [← h]; ring
  rel p a b z hab hz := by
    have h1 : 1 < (a + 1 + b).re := by simp only [add_re, one_re] at *; linarith
    have h2 : 1 < (a + (b + 1)).re := by simp only [add_re, one_re] at *; linarith
    rw [tInt, tInt, tInt, ← integral_const_mul,
      ← integral_sub (integrable_tInt hF hM p h1 hz) (integrable_tInt hF hM p h2 hz)]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have h := (closedFamily_kernel 1 u).rel p a b z hab hz
    simp only at h ⊢
    linear_combination F u * h

theorem poisson_eq {z : ℂ} (hz : 0 < z.im) (s : ℂ) (k : ℝ) (F : ℝ → ℂ) :
    poisson s k F z = tInt F s (s + k / 2) (s - k / 2) z := by
  rw [poisson, tInt]
  simp_rw [poissonKernel_eq hz]

/-- **Proposition 3.2.** For `Re s > 1/2` and a bounded measurable function `F` on the line, in
particular for `F` continuous on `∂ℍ = ℝ ∪ {∞}`, the Poisson transform satisfies
`Δ_k P_{s,k} F = s(1-s) P_{s,k} F`. For `Re s > 1/2` the integral converges for all these `F`. -/
theorem laplacian_poisson {s : ℂ} (hs : 1 / 2 < s.re) (k : ℝ) {F : ℝ → ℂ}
    (hF : AEStronglyMeasurable F volume) {M : ℝ} (hM : ∀ u, ‖F u‖ ≤ M) {z : ℂ} (hz : 0 < z.im) :
    laplacian k (poisson s k F) z = s * (1 - s) * poisson s k F z := by
  rw [laplacian_congr k (fun w hw => poisson_eq hw s k F) hz, poisson_eq hz]
  exact (closedFamily_tInt hF hM).eigen k (by linarith) hz

/-- A continuous function on `∂ℍ = ℝ ∪ {∞}` is bounded and measurable on the line. -/
lemma boundary_bounded (F : C(OnePoint ℝ, ℂ)) :
    AEStronglyMeasurable (fun u : ℝ => F u) volume ∧ ∃ M, ∀ u : ℝ, ‖F u‖ ≤ M :=
  ⟨(F.continuous.comp OnePoint.continuous_coe).aestronglyMeasurable,
    ⟨‖F‖, fun u => F.norm_coe_le_norm u⟩⟩

/-- **Proposition 3.2** for `F ∈ C(∂ℍ)`, `∂ℍ = ℝ ∪ {∞}`. -/
theorem laplacian_poisson_boundary {s : ℂ} (hs : 1 / 2 < s.re) (k : ℝ) (F : C(OnePoint ℝ, ℂ))
    {z : ℂ} (hz : 0 < z.im) : laplacian k (poisson s k fun u => F u) z =
      s * (1 - s) * poisson s k (fun u => F u) z := by
  obtain ⟨h1, M, h2⟩ := boundary_bounded F
  exact laplacian_poisson hs k h1 h2 hz

end ThreeModels
