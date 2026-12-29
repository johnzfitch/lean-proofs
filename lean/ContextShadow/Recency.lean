/-
"Every Context Casts a Shadow", Definition 5.1 and Remarks 5.2, 5.3 and 5.4: the recency operator
`L_k u = -y^{2-k} (y^k u')'` on `[ε, Y]` with the conditions `u'(ε) = u'(Y) = 0`.

The library `RecencyOperator` proves self-adjointness, the list of the eigenvalues, the eigenbasis
and the Liouville normal form. This file states them in the form of the paper and connects `L_k`
with the Laplacian `Δ_k` of equation (11).
-/
import ContextShadow.Maass
import RecencyOperator.Operator

namespace ContextShadow

open MeasureTheory Set Filter Topology Real RecencyOperator

variable {k ε Y : ℝ}

/-- **Definition 5.1.** The operator `L_k` on `[ε, Y]` with Neumann conditions. Its domain
`RecencyDom` consists of the functions `u` with derivative `u'` on `[ε, Y]` such that `y^k u'` is
absolutely continuous, `L_k u ∈ L²(y^{k-2} dy)` and `u'(ε) = u'(Y) = 0`. The operator is symmetric
and equal to its adjoint: a pair `w, g ∈ L²(y^{k-2} dy)` with `⟨L_k u, w⟩ = ⟨u, g⟩` for all `u` in
the domain belongs to the graph of `L_k`. The spectrum is discrete: the domain contains an
orthonormal basis `φ_n` with `L_k φ_n = λ_n φ_n` and `0 = λ_0 < λ_1 < λ_2 < ⋯ → ∞`. -/
theorem recency_operator (k : ℝ) (hε : 0 < ε) (hY : ε < Y) :
    (∀ u u' w w', RecencyDom k ε Y u u' → RecencyDom k ε Y w w' →
        pip k ε Y (recencyOp k u') w = pip k ε Y u (recencyOp k w')) ∧
      (∀ w g, MemLp w 2 (muP k ε Y) → MemLp g 2 (muP k ε Y) →
        (∀ u u', RecencyDom k ε Y u u' → pip k ε Y (recencyOp k u') w = pip k ε Y u g) →
        ∃ u u', RecencyDom k ε Y u u' ∧ w =ᵐ[volume.restrict (Ioc ε Y)] u ∧
          recencyOp k u' =ᵐ[volume.restrict (Ioc ε Y)] g) ∧
      IsL2Basis (muP k ε Y) (phi k ε Y) ∧
      (∀ n, ∃ u', RecencyDom k ε Y (phi k ε Y n) u' ∧ ∀ᵐ y ∂volume.restrict (Ioc ε Y),
        recencyOp k u' y = lam k (log (Y / ε)) n * phi k ε Y n y) ∧
      lam k (log (Y / ε)) 0 = 0 ∧ StrictMono (lam k (log (Y / ε))) ∧
      Tendsto (lam k (log (Y / ε))) atTop atTop := by
  have hL : 0 < log (Y / ε) := log_pos ((one_lt_div hε).2 hY)
  refine ⟨fun u u' w w' h h2 => h.symm hε hY h2, fun w g hw hg h =>
    recency_selfAdjoint hε hY hw hg h, isL2Basis_phi hε hY, recencyDom_phi hε hY, lam_zero _ _,
    lam_strictMono k hL, ?_⟩
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (π ^ 2 / log (Y / ε) ^ 2)) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).atTop_mul_const
      (by positivity)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [lam_of_ne_zero k _ hn, mul_div_assoc]
  have := sq_nonneg (k - 1)
  linarith

/-- **Remark 5.2.** `L_k` is the Laplacian `Δ_k` of equation (11) on functions of `y = Im τ` alone:
`Δ_k u = -y² u'' - k y u' = -y^{2-k} (y^k u')'`. -/
theorem laplacian_of_im (k : ℝ) {u u' : ℝ → ℝ} {u'' : ℝ} {τ : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ᶠ y in 𝓝 τ.im, HasDerivAt u (u' y) y) (hu' : HasDerivAt u' u'' τ.im) :
    laplacian k (fun z => (u z.im : ℂ)) τ = recencyOp k u' τ.im ∧
      recencyOp k u' τ.im = -τ.im ^ 2 * u'' - k * τ.im * u' τ.im := by
  have h0 : ∀ (f : ℝ → ℝ) (d : ℝ) (z : ℂ), HasDerivAt f d z.im →
      HasFDerivAt (fun z : ℂ => (f z.im : ℂ))
        ((Complex.ofRealCLM.comp (d • Complex.imCLM))) z := fun f d z hf => by
    have h1 : HasFDerivAt (fun z : ℂ => f z.im) (d • Complex.imCLM) z :=
      hf.comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
    exact Complex.ofRealCLM.hasFDerivAt.comp z h1
  have him : ∀ᶠ z : ℂ in 𝓝 τ, HasDerivAt u (u' z.im) z.im :=
    (Complex.continuous_im.tendsto τ).eventually hu
  have hx : dx (fun z => (u z.im : ℂ)) =ᶠ[𝓝 τ] fun _ => 0 := him.mono fun z hz => by
    rw [dx, (h0 u _ z hz).fderiv]; simp
  have hy : dy (fun z => (u z.im : ℂ)) =ᶠ[𝓝 τ] fun z => (u' z.im : ℂ) := him.mono fun z hz => by
    rw [dy, (h0 u _ z hz).fderiv]; simp
  have hxx : dx (dx fun z => (u z.im : ℂ)) τ = 0 := by
    rw [dx, hx.fderiv_eq]; simp
  have hyy : dy (dy fun z => (u z.im : ℂ)) τ = u'' := by
    rw [dy, hy.fderiv_eq, (h0 u' _ τ hu').fderiv]; simp
  have h2 : recencyOp k u' τ.im = -τ.im ^ 2 * u'' - k * τ.im * u' τ.im := by
    have h3 : deriv (fun z => z ^ k * u' z) τ.im =
        k * τ.im ^ (k - 1) * u' τ.im + τ.im ^ k * u'' :=
      ((hasDerivAt_rpow_const (.inl hτ.ne')).mul hu').deriv
    have e1 : τ.im ^ (2 - k) * τ.im ^ (k - 1) = τ.im := by
      rw [← rpow_add hτ]; norm_num
    have e2 : τ.im ^ (2 - k) * τ.im ^ k = τ.im ^ 2 := by
      rw [← rpow_add hτ, ← rpow_natCast]; norm_num
    rw [recencyOp, h3]
    linear_combination (-(k * u' τ.im)) * e1 - u'' * e2
  refine ⟨?_, h2⟩
  rw [laplacian, hxx, hyy, hx.self_of_nhds, hy.self_of_nhds, h2]
  push_cast
  ring

/-- **Remarks 5.3 and 5.4, the spectrum.** The eigenvalues of `L_k` are exactly `λ_0 = 0` and
`λ_n = (k-1)²/4 + (nπ/L)²` for `n ≥ 1`, with `L = log (Y/ε)`, and each eigenspace has dimension
one. In particular `λ_1 > (k-1)²/4`. -/
theorem recency_spectrum (k : ℝ) (hε : 0 < ε) (hY : ε < Y) :
    (∀ l, (∃ u u', RecencyDom k ε Y u u' ∧ (∃ y ∈ Icc ε Y, u y ≠ 0) ∧
        ∀ᵐ y ∂volume.restrict (Ioc ε Y), recencyOp k u' y = l * u y) ↔
        l = 0 ∨ ∃ n : ℕ, n ≠ 0 ∧ l = (k - 1) ^ 2 / 4 + (n * π / log (Y / ε)) ^ 2) ∧
      (∀ u u' n, RecencyDom k ε Y u u' → (∀ᵐ y ∂volume.restrict (Ioc ε Y),
        recencyOp k u' y = lam k (log (Y / ε)) n * u y) →
        ∃ a : ℝ, ∀ y ∈ Icc ε Y, u y = a * ymode k ε Y n y) ∧
      ∀ n ≠ 0, (k - 1) ^ 2 / 4 < lam k (log (Y / ε)) n := by
  have hL : 0 < log (Y / ε) := log_pos ((one_lt_div hε).2 hY)
  refine ⟨fun l => (recency_eigen_iff hε hY l).trans ⟨?_, ?_⟩,
    fun u u' n h he => recency_eigenspace hε hY h he, fun n hn => lt_lam k hL hn⟩
  · rintro ⟨n, rfl⟩
    rcases eq_or_ne n 0 with rfl | hn
    · exact Or.inl (lam_zero _ _)
    · exact Or.inr ⟨n, hn, by rw [lam_of_ne_zero k _ hn]; ring⟩
  · rintro (rfl | ⟨n, hn, rfl⟩)
    · exact ⟨0, (lam_zero _ _).symm⟩
    · exact ⟨n, by rw [lam_of_ne_zero k _ hn]; ring⟩

/-- **Remark 5.3, longer histories.** For `n ≥ 1` the eigenvalue `λ_n` decreases as the length `L`
grows, with limit `(k-1)²/4`. -/
theorem lam_antitone_length (k : ℝ) {n : ℕ} (hn : n ≠ 0) :
    StrictAntiOn (fun L => lam k L n) (Ioi 0) ∧
      Tendsto (fun L => lam k L n) atTop (𝓝 ((k - 1) ^ 2 / 4)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  constructor
  · intro L hL L' _ h
    have hL' : 0 < L := hL
    change lam k L' n < lam k L n
    rw [lam_of_ne_zero k _ hn, lam_of_ne_zero k _ hn]
    gcongr
  · simp only [lam_of_ne_zero k _ hn]
    have h1 : Tendsto (fun L : ℝ => (n : ℝ) ^ 2 * π ^ 2 / L ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    simpa using h1.const_add ((k - 1) ^ 2 / 4)

/-- **Remark 5.4, the Liouville normal form.** For `v(t) = y^{(k-1)/2} u(y)` with `y = e^t`,
`y^{(k-1)/2} L_k u = -v'' + ((k-1)²/4) v`, and `v' - ((k-1)/2) v = y^{(k-1)/2} · y u'(y)`. So the
condition `u' = 0` at a point is the condition `v' = ((k-1)/2) v` there. -/
theorem liouville_robin (k : ℝ) {u u' : ℝ → ℝ} {t : ℝ}
    (hu : ∀ᶠ y in 𝓝 (exp t), HasDerivAt u (u' y) y) (hu' : DifferentiableAt ℝ u' (exp t)) :
    let v : ℝ → ℝ := fun t => exp t ^ ((k - 1) / 2) * u (exp t)
    exp t ^ ((k - 1) / 2) * recencyOp k u' (exp t) =
        -deriv (deriv v) t + (k - 1) ^ 2 / 4 * v t ∧
      deriv v t - (k - 1) / 2 * v t = exp t ^ ((k - 1) / 2) * (exp t * u' (exp t)) ∧
      (u' (exp t) = 0 ↔ deriv v t = (k - 1) / 2 * v t) := by
  intro v
  have e : ∀ f, liou k 1 f = fun t => exp t ^ ((k - 1) / 2) * f (exp t) := fun f => by
    funext t; simp only [liou, dil, shift, one_mul]
  have ed : dil 1 t = exp t := by rw [dil, one_mul]
  have h1 := liouville_normal_form (k := k) one_pos (t := t) (f := u) (f' := u')
    (by rwa [ed]) (by rwa [ed])
  have h2 := deriv_liou_sub (k := k) one_pos (t := t) (f := u) (f' := u' (exp t))
    (by rw [ed]; exact hu.self_of_nhds)
  rw [e, e] at h1
  rw [e, ed, shift] at h2
  refine ⟨h1, h2, ?_⟩
  have hp : 0 < exp t ^ ((k - 1) / 2) * exp t := by positivity
  rw [← sub_eq_zero (a := deriv v t), h2, ← mul_assoc, mul_eq_zero, or_iff_right hp.ne']

/-- **Remark 5.4, the eigenfunctions.** With `t = log y` measured from `a = log ε`, the
eigenfunctions of `L_k` become `v_0 = e^{(k-1)(t-a)/2}` and
`v_n = cos(nπ(t-a)/L) + ((k-1)L/(2nπ)) sin(nπ(t-a)/L)` for `n ≥ 1`. In the variable `y` the first is
the constant `1`. -/
theorem robin_eigenfunctions (k : ℝ) (hε : 0 < ε) :
    (∀ y, 0 < y → ymode k ε Y 0 y = 1) ∧
      (∀ t, exp (t - log ε) ^ ((k - 1) / 2) * ymode k ε Y 0 (exp t) =
        exp ((k - 1) / 2 * (t - log ε))) ∧
      ∀ n ≠ 0, ∀ t, exp (t - log ε) ^ ((k - 1) / 2) * ymode k ε Y n (exp t) =
        cos (n * π * (t - log ε) / log (Y / ε)) + (k - 1) * log (Y / ε) / (2 * n * π) *
          sin (n * π * (t - log ε) / log (Y / ε)) := by
  have h1 : ∀ t, exp t / ε = exp (t - log ε) := fun t => by rw [exp_sub, exp_log hε]
  refine ⟨fun y hy => ymode_zero hy hε, fun t => ?_, fun n hn t => ?_⟩
  · rw [ymode_zero (exp_pos t) hε, mul_one, ← exp_mul, mul_comm]
  · have h2 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [ymode, h1, log_exp, mode_eq _ _ hn, ← mul_assoc, shift, ← rpow_add (exp_pos _),
      add_neg_cancel, rpow_zero, one_mul]
    congr 2
    have := pi_pos
    field_simp

end ContextShadow
