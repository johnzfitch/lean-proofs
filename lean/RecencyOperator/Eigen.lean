/-
Eigenvalues and eigenfunctions of the recency operator `L_k` on `[ε, Y]` with Neumann conditions,
in the variable `y`.

The eigenvalues are `0`, with the constants as eigenfunctions, and `(k-1)²/4 + n² π² / L²` for
`n ≥ 1`, with `L = log (Y / ε)`. The normalized eigenfunctions are an orthonormal basis of
`L²(y^{k-2} dy)`, and `L_k` multiplies the coefficient of mode `n` by `λ_n`.
-/
import RecencyOperator.Domain

namespace RecencyOperator

open Real Set MeasureTheory

/-- The eigenfunction number `n` of `L_k` on `[ε, Y]`, normalized by the value `1` at `ε`. -/
noncomputable def ymode (k ε Y : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  (y / ε) ^ (-shift k) * mode (shift k) (log (Y / ε)) n (log (y / ε))

/-- The eigenfunction number `n` of `L_k` on `[ε, Y]`, normalized in `L²(y^{k-2} dy)`. In the papers
these are the functions `φ_n` (paper 01) and `v_n` (papers 02 and 04). -/
noncomputable def phi (k ε Y : ℝ) (n : ℕ) : ℝ → ℝ :=
  linv k ε (nmode (shift k) (log (Y / ε)) n)

section

variable {k ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y)

/-- The ground state is the constant function. -/
lemma ymode_zero {y : ℝ} (hy : 0 < y) (hε : 0 < ε) : ymode k ε Y 0 y = 1 := by
  have h : 0 < y / ε := by positivity
  simp only [ymode, mode]
  rw [mul_comm (shift k), exp_mul, exp_log h, ← rpow_add h]; simp

/-- The normalized eigenfunctions are an orthonormal basis of `L²(y^{k-2} dy)` on `[ε, Y]`. -/
theorem isL2Basis_phi (hε : 0 < ε) (hY : ε < Y) : IsL2Basis (muP k ε Y) (phi k ε Y) := by
  have hb := isL2Basis_nmode (shift k) (span_pos hε hY)
  have hl : ∀ n, liou k ε (phi k ε Y n) = nmode (shift k) (log (Y / ε)) n :=
    fun n => liou_linv hε _
  rw [muP_eq hε hY]
  refine ⟨fun n => ?_, fun m n => ?_, fun f hf h => ?_⟩
  · rw [memLp_liou hε measurableSet_Ioc, hl]; exact hb.memLp n
  · rw [← integral_liou_mul_liou hε measurableSet_Ioc, hl, hl]; exact hb.ortho m n
  · rw [Filter.EventuallyEq, ae_muOn hε measurableSet_Ioc]
    have h1 := hb.complete _ ((memLp_liou hε measurableSet_Ioc).1 hf) fun n => by
      rw [← hl, integral_liou_mul_liou hε measurableSet_Ioc]; exact h n
    filter_upwards [h1] with t ht
    have := rpow_pos_of_pos (dil_pos hε t) (shift k)
    exact (mul_eq_zero.1 ht).resolve_left this.ne'

include hε hY in
/-- The coefficients in the variable `y` are the coefficients of `U f` in the variable `t`. -/
lemma pip_phi (f : ℝ → ℝ) (n : ℕ) :
    pip k ε Y f (phi k ε Y n) = rcoeff (shift k) (log (Y / ε)) (liou k ε f) n := by
  rw [pip_eq hε hY, muP_eq hε hY, ← integral_liou_mul_liou hε measurableSet_Ioc, phi,
    liou_linv hε]; rfl

include hε in
lemma continuousOn_phi (n : ℕ) : ContinuousOn (phi k ε Y n) (Icc ε Y) := by
  refine ContinuousOn.mul (continuousOn_id.rpow_const fun y hy => .inl
    (hε.trans_le hy.1).ne') ((continuous_nmode _ _ n).comp_continuousOn ?_)
  exact (continuousOn_id.div_const ε).log fun y hy => by
    have := hε.trans_le hy.1
    simp only [id]; positivity

/-- `φ_n` is the function `ymode n` divided by its norm. -/
lemma phi_eq (hε : 0 < ε) (hY : ε < Y) (n : ℕ) {y : ℝ} (hy : 0 < y) :
    phi k ε Y n y = ymode k ε Y n y / √(pip k ε Y (ymode k ε Y n) (ymode k ε Y n)) := by
  set L := log (Y / ε)
  set N := √(∫ s in 0..L, mode (shift k) L n s ^ 2) with hN
  have hN0 : 0 < N := sqrt_pos.2 (integral_mode_sq_pos _ (span_pos hε hY) n)
  have h1 : ∀ y, 0 < y → ymode k ε Y n y = (ε ^ shift k * N) * phi k ε Y n y := fun y hy => by
    rw [ymode, phi, linv, nmode, ← hN, div_rpow hy.le hε.le, rpow_neg hε.le (shift k)]
    have := rpow_pos_of_pos hε (shift k)
    field_simp
  have hC : 0 < ε ^ shift k * N := by positivity
  have h2 : pip k ε Y (ymode k ε Y n) (ymode k ε Y n) = (ε ^ shift k * N) ^ 2 := by
    rw [pip_eq hε hY, ← mul_one ((ε ^ shift k * N) ^ 2)]
    have h3 := (isL2Basis_phi (k := k) hε hY).ortho n n
    rw [ite_eq_left rfl] at h3
    rw [← h3, ← integral_const_mul]
    refine integral_congr_ae ((ae_muP_iff hε).2 ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [h1 y (hε.trans hy.1)]; ring
  rw [h2, sqrt_sq hC.le, h1 y hy, mul_div_cancel_left₀ _ hC.ne']

/-- The normalized ground state of `L_k` is the constant `μ_k([ε, Y])^{-1/2}`. -/
lemma phi_zero (hε : 0 < ε) (hY : ε < Y) {y : ℝ} (hy : 0 < y) :
    phi k ε Y 0 y = 1 / √(pip k ε Y (fun _ => 1) (fun _ => 1)) := by
  rw [phi_eq hε hY 0 hy, ymode_zero hy hε]
  congr 2
  rw [pip_eq hε hY, pip_eq hε hY]
  refine integral_congr_ae ((ae_muP_iff hε).2 ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [ymode_zero (hε.trans hy.1) hε]

/-- The projection on the ground state is the mean: `⟨f, φ_0⟩ φ_0 = mean f`. -/
theorem proj_const (hε : 0 < ε) (hY : ε < Y) (f : ℝ → ℝ) {y : ℝ} (hy : 0 < y) :
    pip k ε Y f (phi k ε Y 0) * phi k ε Y 0 y = mean k ε Y f := by
  have h0 := pip_one_pos (k := k) hε hY
  set M := pip k ε Y (fun _ => 1) (fun _ => 1) with hM
  have h1 : pip k ε Y f (phi k ε Y 0) = pip k ε Y f (fun _ => 1) * (1 / √M) := by
    rw [pip_eq hε hY, pip_eq hε hY, ← integral_mul_const]
    refine integral_congr_ae ((ae_muP_iff hε).2 ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [phi_zero hε hY (hε.trans hy.1)]; ring
  rw [h1, phi_zero hε hY hy, mean, ← hM, mul_assoc, ← mul_div_mul_comm, mul_self_sqrt h0.le]
  ring

/-! ### The operator in the eigenbasis -/

include hε hY in
lemma RecencyDom.memLp {u u' : ℝ → ℝ} (h : RecencyDom k ε Y u u') : MemLp u 2 (muP k ε Y) := by
  rw [muP_eq hε hY, memLp_liou hε measurableSet_Ioc]
  exact ((recencyDom_iff hε hY).1 h).memLp (span_pos hε hY).le

include hε hY in
lemma RecencyDom.liou_op {u u' : ℝ → ℝ} (h : RecencyDom k ε Y u u') :
    liou k ε (recencyOp k u') =ᵐ[lebI (log (Y / ε))]
      schrod (shift k) (liou k ε u) (dliou k ε u u') := liou_recencyOp hε hY h.hasDeriv h.ac

/-- `L_k` multiplies the coefficient of mode `n` by `λ_n`. -/
theorem RecencyDom.pip_op_phi (hε : 0 < ε) (hY : ε < Y)
    {u u' : ℝ → ℝ} (h : RecencyDom k ε Y u u') (n : ℕ) :
    pip k ε Y (recencyOp k u') (phi k ε Y n) =
      lam k (log (Y / ε)) n * pip k ε Y u (phi k ε Y n) := by
  rw [pip_phi hε hY, pip_phi hε hY, rcoeff_congr (h.liou_op hε hY),
    ((recencyDom_iff hε hY).1 h).rcoeff_schrod (span_pos hε hY)]; rfl

/-- `L_k` with Neumann conditions is symmetric. -/
theorem RecencyDom.symm (hε : 0 < ε) (hY : ε < Y) {u u' w w' : ℝ → ℝ} (h : RecencyDom k ε Y u u')
    (h2 : RecencyDom k ε Y w w') :
    pip k ε Y (recencyOp k u') w = pip k ε Y u (recencyOp k w') := by
  rw [pip_eq hε hY, pip_eq hε hY, muP_eq hε hY, ← integral_liou_mul_liou hε measurableSet_Ioc,
    ← integral_liou_mul_liou hε measurableSet_Ioc]
  have h3 := ((recencyDom_iff hε hY).1 h).symm (span_pos hε hY).le
    ((recencyDom_iff hε hY).1 h2) (shift k)
  refine Eq.trans (integral_congr_ae ?_) (h3.trans (integral_congr_ae ?_))
  · filter_upwards [h.liou_op hε hY] with t ht
    rw [ht]
  · filter_upwards [h2.liou_op hε hY] with t ht
    rw [ht]

include hε hY in
/-- Every function of the Robin domain is `U u` for a function `u` in the domain of `L_k`. -/
lemma exists_recencyDom {v v' : ℝ → ℝ} (h : RobinDom (shift k) (log (Y / ε)) v v') :
    ∃ u', RecencyDom k ε Y (linv k ε v) u' ∧ dliou k ε (linv k ε v) u' = v' := by
  refine ⟨fun y => y ^ (-shift k - 1) * (v' (log (y / ε)) - shift k * v (log (y / ε))), ?_⟩
  have e : dliou k ε (linv k ε v)
      (fun y => y ^ (-shift k - 1) * (v' (log (y / ε)) - shift k * v (log (y / ε)))) = v' := by
    funext t
    have h := dil_pos hε t
    rw [dliou, linv, log_dil hε, rpow_sub_one h.ne', rpow_neg h.le]
    have := rpow_pos_of_pos h (shift k)
    field_simp
    ring
  exact ⟨by rw [recencyDom_iff hε hY, e, liou_linv hε]; exact h, e⟩

/-- **The spectrum of the recency operator.** The eigenvalues of `L_k` on `[ε, Y]` with Neumann
conditions are exactly `λ_0 = 0` and `λ_n = (k-1)²/4 + n² π² / L²`, `n ≥ 1`. -/
theorem recency_eigen_iff (hε : 0 < ε) (hY : ε < Y) (l : ℝ) :
    (∃ u u', RecencyDom k ε Y u u' ∧ (∃ y ∈ Icc ε Y, u y ≠ 0) ∧
      ∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k u' y = l * u y) ↔
      ∃ n, l = lam k (log (Y / ε)) n := by
  have hL := span_pos hε hY
  rw [show (∃ n, l = lam k (log (Y / ε)) n) ↔ ∃ n, l = eig (shift k) (shift k) (log (Y / ε)) n
    from Iff.rfl, ← eigen_iff hL (shift k) (shift k) l]
  constructor
  · rintro ⟨u, u', h, ⟨y, hy, hne⟩, he⟩
    refine ⟨_, _, (recencyDom_iff hε hY).1 h, ⟨log (y / ε), log_mem hε hy, ?_⟩, ?_⟩
    · have := hε.trans_le hy.1
      rw [liou, dil_log hε this]
      exact mul_ne_zero (rpow_pos_of_pos this _).ne' hne
    · rw [← ae_muP_iff (k := k) hε, muP_eq hε hY, ae_muOn hε measurableSet_Ioc] at he
      filter_upwards [he, h.liou_op hε hY] with t h1 h2
      rw [← h2, liou, h1, liou]; ring
  · rintro ⟨v, v', h, ⟨t, ht, hne⟩, he⟩
    obtain ⟨u', hu, hv'⟩ := exists_recencyDom (k := k) hε hY h
    refine ⟨_, _, hu, ⟨dil ε t, dil_mem hε hY ht, ?_⟩, ?_⟩
    · rw [linv, log_dil hε]
      exact mul_ne_zero (rpow_pos_of_pos (dil_pos hε t) _).ne' hne
    · rw [← ae_muP_iff (k := k) hε, muP_eq hε hY, ae_muOn hε measurableSet_Ioc]
      filter_upwards [he, hu.liou_op hε hY] with t h1 h2
      rw [hv', liou_linv hε, h1, liou] at h2
      have h3 := rpow_pos_of_pos (dil_pos hε t) (shift k)
      refine mul_left_cancel₀ h3.ne' (h2.trans ?_)
      have h4 := congrFun (liou_linv (k := k) hε v) t
      rw [liou] at h4
      linear_combination (-l) * h4

/-- The eigenspaces are one-dimensional: an eigenfunction for `λ_n` is a multiple of `ymode n`. For
`n = 0` it is constant. -/
theorem recency_eigenspace (hε : 0 < ε) (hY : ε < Y)
    {u u' : ℝ → ℝ} (h : RecencyDom k ε Y u u') {n : ℕ}
    (he : ∀ᵐ y ∂volume.restrict (Ioc ε Y),
      recencyOp k u' y = lam k (log (Y / ε)) n * u y) :
    ∃ a : ℝ, ∀ y ∈ Icc ε Y, u y = a * ymode k ε Y n y := by
  have hL := span_pos hε hY
  obtain ⟨a, ha⟩ := eigenspace (α := shift k) (n := n) hL ((recencyDom_iff hε hY).1 h) (by
    rw [← ae_muP_iff (k := k) hε, muP_eq hε hY, ae_muOn hε measurableSet_Ioc] at he
    filter_upwards [he, h.liou_op hε hY] with t h1 h2
    rw [← h2, liou, h1, liou, lam]; ring)
  refine ⟨a * ε ^ (-shift k), fun y hy => ?_⟩
  have hy0 := hε.trans_le hy.1
  rw [← linv_liou (k := k) hε hy0 u, linv, ha _ (log_mem hε hy), ymode, div_rpow hy0.le hε.le]
  have := rpow_pos_of_pos hε (-shift k)
  field_simp

/-- The eigenfunctions lie in the domain and satisfy `L_k φ_n = λ_n φ_n`. -/
theorem recencyDom_phi (hε : 0 < ε) (hY : ε < Y) (n : ℕ) : ∃ u', RecencyDom k ε Y (phi k ε Y n) u' ∧
    ∀ᵐ y ∂volume.restrict (Ioc ε Y),
      recencyOp k u' y = lam k (log (Y / ε)) n * phi k ε Y n y := by
  obtain ⟨w', hw, hs⟩ := robinDom_nmode (shift k) (span_pos hε hY) n
  obtain ⟨u', hu, hv'⟩ := exists_recencyDom (k := k) hε hY hw
  refine ⟨u', hu, ?_⟩
  rw [← ae_muP_iff (k := k) hε, muP_eq hε hY, ae_muOn hε measurableSet_Ioc]
  filter_upwards [hs (shift k), hu.liou_op hε hY] with t h1 h2
  rw [hv', liou_linv hε, h1, liou] at h2
  have h3 := rpow_pos_of_pos (dil_pos hε t) (shift k)
  refine mul_left_cancel₀ h3.ne' (h2.trans ?_)
  have h4 := congrFun (liou_linv (k := k) hε (nmode (shift k) (log (Y / ε)) n)) t
  rw [liou] at h4
  rw [phi, lam]
  linear_combination (-eig (shift k) (shift k) (log (Y / ε)) n) * h4

end

end RecencyOperator
