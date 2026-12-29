/-
"Ramanujan's Completion Machine", Lemma 11.2 (Eichler defect of the half-lattice projector), and
with it the formula for the defect of `P_χ` in Theorem 7.3(1) and Theorem 8.1(2).

As in the paper, `P_χ(γτ)` is written as an integral over the ray above `γτ` (Lemma 11.1) and the
substitution `z = γ⁻¹(γτ + is)` turns the ray into an arc from `τ` to the cusp `-d/c`. The arc is
parametrized by `s`: with `m = cτ + d` and `u(s) = m/(1 - icsm)` it is `z = (u(s) - d)/c`. For
`Re m > 0` all numbers whose square roots occur have positive real part, so no sign has to be
followed along the arc. The case `Re m < 0` is reduced to this one by passing from `γ` to `-γ`.
The arc is then moved to the two vertical rays with the lemma of `Contour`.
-/
import CompletionMachine.Contour
import CompletionMachine.ThetaFactor
import Mathlib.Basic.Real.Sign

namespace CompletionMachine

open Complex MeasureTheory Set Filter Topology CongruenceSubgroup MatrixGroups MulOpposite

/-- The constant `C = i^{-1/2}/√2`. -/
noncomputable def eichlerC : ℂ := I ^ (-(1 / 2) : ℂ) / (√2 : ℝ)

/-- **Section 11**, equation (17): `I_γ(τ) = ∫_{ℓ_γ} Θ_χ(z) [z - τ]^{-1/2} dz` over the vertical
ray `ℓ_γ` from the cusp `-d/c` to `i∞`, with the branch `cutRoot` of the square root. -/
noncomputable def periodInt {f : ℕ} (χ : DirichletCharacter ℂ f) (g : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), unaryTheta (fun n => χ n) (cuspPt g + t * I) *
    cutRoot (cuspPt g + t * I - τ) * I

/-! ### The arc -/

section Arc

/-- `u(s) = m/(1 - icsm)`, the value of `cz + d` along the arc. -/
noncomputable def arcU (c : ℝ) (m : ℂ) (s : ℝ) : ℂ := m / (1 - I * c * s * m)

variable {c : ℝ} {m : ℂ}

lemma arc_den_re (c : ℝ) (m : ℂ) (s : ℝ) : (1 - I * c * s * m).re = 1 + s * (c * m.im) := by
  simp; ring

lemma arc_den_ge (c : ℝ) (m : ℂ) (s : ℝ) :
    1 + s * (c * m.im) ≤ ‖1 - I * c * s * m‖ := by
  rw [← arc_den_re]; exact Complex.re_le_norm _

lemma arc_den_ne (hcm : 0 < c * m.im) {s : ℝ} (hs : 0 ≤ s) : 1 - I * c * s * m ≠ 0 := by
  rw [← norm_pos_iff]
  have : 0 ≤ s * (c * m.im) := by positivity
  linarith [arc_den_ge c m s]

lemma arcU_inv (hm : m ≠ 0) (hcm : 0 < c * m.im) {s : ℝ} (hs : 0 ≤ s) :
    (arcU c m s)⁻¹ = m⁻¹ - I * c * s := by
  have := arc_den_ne hcm hs
  rw [arcU, inv_div]; field_simp

lemma arcU_ne_zero (hm : m ≠ 0) (hcm : 0 < c * m.im) {s : ℝ} (hs : 0 ≤ s) : arcU c m s ≠ 0 :=
  div_ne_zero hm (arc_den_ne hcm hs)

lemma eq_inv_mul_normSq (u : ℂ) :
    u.re = u⁻¹.re * Complex.normSq u ∧ u.im = -u⁻¹.im * Complex.normSq u := by
  by_cases h : u = 0
  · simp [h]
  have : Complex.normSq u ≠ 0 := by simpa using h
  constructor <;> simp only [inv_re, inv_im] <;> field_simp

lemma normSq_arcU_pos (hm : m ≠ 0) (hcm : 0 < c * m.im) {s : ℝ} (hs : 0 ≤ s) :
    0 < Complex.normSq (arcU c m s) := Complex.normSq_pos.2 (arcU_ne_zero hm hcm hs)

/-- `Re u(s) = (Re m/|m|²) |u(s)|²`. -/
lemma arcU_re (hm : m ≠ 0) (hcm : 0 < c * m.im) {s : ℝ} (hs : 0 ≤ s) :
    (arcU c m s).re = m.re / Complex.normSq m * Complex.normSq (arcU c m s) := by
  rw [(eq_inv_mul_normSq (arcU c m s)).1, arcU_inv hm hcm hs]
  congr 1
  simp [inv_re]

/-- `Im u(s) = (Im m/|m|² + cs) |u(s)|²`. -/
lemma arcU_im (hm : m ≠ 0) (hcm : 0 < c * m.im) {s : ℝ} (hs : 0 ≤ s) :
    (arcU c m s).im = (m.im / Complex.normSq m + c * s) * Complex.normSq (arcU c m s) := by
  rw [(eq_inv_mul_normSq (arcU c m s)).2, arcU_inv hm hcm hs]
  congr 1
  simp [inv_im]; ring

lemma norm_arcU_le (hcm : 0 < c * m.im) {s : ℝ} (hs : 0 ≤ s) :
    ‖arcU c m s‖ ≤ ‖m‖ / (1 + s * (c * m.im)) := by
  rw [arcU, norm_div]
  have : 0 < 1 + s * (c * m.im) := by positivity
  gcongr
  exact arc_den_ge c m s

lemma normSq_arcU_lt (hm : m ≠ 0) (hcm : 0 < c * m.im) {s : ℝ} (hs : 0 < s) :
    Complex.normSq (arcU c m s) < Complex.normSq m := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have h1 := norm_arcU_le hcm hs.le
  have h0 : 0 < ‖m‖ := norm_pos_iff.2 hm
  have h2 : ‖m‖ / (1 + s * (c * m.im)) < ‖m‖ := by
    refine div_lt_self h0 ?_
    have : 0 < s * (c * m.im) := by positivity
    linarith
  exact pow_lt_pow_left₀ (h1.trans_lt h2) (norm_nonneg _) (by norm_num)

lemma arcU_zero (c : ℝ) (m : ℂ) : arcU c m 0 = m := by simp [arcU]

lemma tendsto_arcU (hcm : 0 < c * m.im) : Tendsto (arcU c m) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => ‖m‖ / (1 + s * (c * m.im))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const hcm))
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop 0] with s hs using norm_arcU_le hcm hs

lemma hasDerivAt_arcU (hcm : 0 < c * m.im) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (arcU c m) (I * c * arcU c m s ^ 2) s := by
  have h0 := arc_den_ne hcm hs
  have h1 : HasDerivAt (fun s : ℝ => 1 - I * c * s * m) (-(I * c * m)) s := by
    have := (((hasDerivAt_id s).ofReal_comp.const_mul (I * c)).mul_const m).const_sub 1
    simpa using this
  have h2 := (hasDerivAt_const s m).div h1 h0
  refine h2.congr_deriv ?_
  rw [arcU]; field_simp; ring

lemma cutRoot_ray {t : ℝ} (ht : 0 < t) : cutRoot (t * I) = (t * I) ^ (-(1 / 2) : ℂ) :=
  cutRoot_eq_cpow (mul_ne_zero (ofReal_ne_zero.2 ht.ne') I_ne_zero) (Or.inl (by simpa using ht.le))

/-- For `Re m > 0` the square roots split: `[ismu]^{-1/2} = (is)^{-1/2} u^{1/2}/(m^{1/2} u)`. -/
lemma cutRoot_arc {s : ℝ} (hs : 0 < s) {m u : ℂ} (hm : 0 < m.re) (hu : 0 < u.re) :
    cutRoot (I * s * m * u) * u = (s * I) ^ (-(1 / 2) : ℂ) *
      (u ^ (1 / 2 : ℂ) / m ^ (1 / 2 : ℂ)) := by
  have hm0 : m ≠ 0 := fun h => by simp [h] at hm
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have a1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hm))
  have a2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hu))
  have hlog : Complex.log (m * u) = Complex.log m + Complex.log u :=
    (Complex.log_mul_eq_add_log_iff hm0 hu0).2 ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩
  have hlogs : Complex.log (s * (m * u)) = (Real.log s : ℂ) + (Complex.log m + Complex.log u) := by
    rw [Complex.log_ofReal_mul hs (mul_ne_zero hm0 hu0), hlog]
  have hlogI : Complex.log (s * I) = (Real.log s : ℂ) + Real.pi / 2 * I := by
    rw [Complex.log_ofReal_mul hs I_ne_zero, Complex.log_I]
  have e : -I * (I * s * m * u) = s * (m * u) := by linear_combination -(s * m * u : ℂ) * I_mul_I
  have hu1 : u = cexp (Complex.log u) := (Complex.exp_log hu0).symm
  rw [cutRoot, e, cpow_def_of_ne_zero (mul_ne_zero hs0 (mul_ne_zero hm0 hu0)), hlogs,
    cpow_def_of_ne_zero (mul_ne_zero hs0 I_ne_zero), hlogI, cpow_def_of_ne_zero hu0,
    cpow_def_of_ne_zero hm0, ← Complex.exp_sub, ← Complex.exp_add, ← Complex.exp_add]
  nth_rewrite 2 [hu1]
  rw [← Complex.exp_add]
  congr 1; ring

/-- The arc `z(s) = (u(s) - d)/c`. -/
noncomputable def arcZ (c d : ℝ) (m : ℂ) (s : ℝ) : ℂ := (arcU c m s - d) / c

end Arc

/-- The point `z(s)` of the arc is `γ⁻¹(γτ + is)`. -/
lemma arc_point (g : SL(2, ℤ)) (hc : g.1 1 0 ≠ 0) (τ : UpperHalfPlane) {s : ℝ} (hs : 0 ≤ s) :
    ∃ z : UpperHalfPlane, (z : ℂ) = arcZ (g.1 1 0) (g.1 1 1) (cocyc g τ) s ∧
      cocyc g z = arcU (g.1 1 0) (cocyc g τ) s ∧
        ((g • z : UpperHalfPlane) : ℂ) = (g • τ : UpperHalfPlane) + s * I := by
  set m := cocyc g τ with hm
  have hc0 : (g.1 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
  have hc0' : (g.1 1 0 : ℂ) ≠ 0 := by exact_mod_cast hc
  have hm0 : m ≠ 0 := cocyc_ne_zero g τ.im_pos
  have him : m.im = (g.1 1 0 : ℝ) * (τ : ℂ).im := by simp [hm, cocyc]
  have hcm : 0 < (g.1 1 0 : ℝ) * m.im := by
    rw [him, ← mul_assoc]; exact mul_pos (mul_self_pos.2 hc0) τ.im_pos
  have hN := normSq_arcU_pos hm0 hcm hs
  have hNm : 0 < Complex.normSq m := Complex.normSq_pos.2 hm0
  have hz : 0 < (arcZ (g.1 1 0) (g.1 1 1) m s).im := by
    have : (arcZ (g.1 1 0) (g.1 1 1) m s).im =
        ((τ : ℂ).im / Complex.normSq m + s) * Complex.normSq (arcU (g.1 1 0) m s) := by
      rw [arcZ, Complex.div_ofReal_im, sub_im, ofReal_im, sub_zero, arcU_im hm0 hcm hs, him]
      field_simp
    rw [this]
    have := τ.im_pos
    have h2 : 0 < (τ : ℂ).im := this
    positivity
  have hu0 := arcU_ne_zero hm0 hcm hs
  have h1 : cocyc g (arcZ (g.1 1 0) (g.1 1 1) m s) = arcU (g.1 1 0) m s := by
    rw [cocyc, arcZ]; push_cast; field_simp; ring
  refine ⟨⟨_, hz⟩, rfl, h1, ?_⟩
  rw [coe_smul_eq, coe_smul_eq, ← hm]
  change _ / cocyc g (arcZ (g.1 1 0) (g.1 1 1) m s) = _
  rw [h1]
  change ((g.1 0 0 : ℂ) * arcZ (g.1 1 0) (g.1 1 1) m s + (g.1 0 1 : ℂ)) / _ = _
  have hdet := det_eq g
  have e1 : (g.1 0 0 : ℂ) * arcZ (g.1 1 0) (g.1 1 1) m s + (g.1 0 1 : ℂ) =
      ((g.1 0 0 : ℂ) * arcU (g.1 1 0) m s - 1) / (g.1 1 0 : ℂ) := by
    rw [arcZ]; push_cast; field_simp; linear_combination -hdet
  have e2 : (g.1 0 0 : ℂ) * τ + (g.1 0 1 : ℂ) = ((g.1 0 0 : ℂ) * m - 1) / (g.1 1 0 : ℂ) := by
    rw [hm, cocyc]; field_simp; linear_combination -hdet
  have e3 : (((g.1 0 0 : ℂ) * arcU (g.1 1 0) m s - 1) / (g.1 1 0 : ℂ)) / arcU (g.1 1 0) m s =
      ((g.1 0 0 : ℂ) - (arcU (g.1 1 0) m s)⁻¹) / (g.1 1 0 : ℂ) := by field_simp
  have e4 : (((g.1 0 0 : ℂ) * m - 1) / (g.1 1 0 : ℂ)) / m =
      ((g.1 0 0 : ℂ) - m⁻¹) / (g.1 1 0 : ℂ) := by field_simp
  rw [e1, e2, e3, e4, arcU_inv hm0 hcm hs]
  push_cast; field_simp; ring

section Main

variable {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)

/-- Equation (18) for `Re(cτ + d) > 0`. -/
theorem eichler_defect_aux (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0)
    (τ : UpperHalfPlane) (hre : 0 < (cocyc g.1 τ).re) :
    (jChi χ g τ : ℂ)⁻¹ * halfLattice (fun n => χ n) (g.1 • τ : UpperHalfPlane) =
      halfLattice (fun n => χ n) τ - eichlerC * periodInt χ g.1 τ := by
  set c : ℝ := (g.1.1 1 0 : ℝ) with hcdef
  set d : ℝ := (g.1.1 1 1 : ℝ) with hddef
  set m := cocyc g.1 τ with hm
  set A : ℝ → ℂ := arcZ c d m with hA
  set u : ℝ → ℂ := arcU c m with hu
  set F : ℂ → ℂ := unaryTheta fun n => χ n with hFdef
  have hc0 : c ≠ 0 := by rw [hcdef]; exact_mod_cast hc
  have hc0' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc0
  have hcast : (c : ℂ) = (g.1.1 1 0 : ℂ) := by rw [hcdef]; push_cast; rfl
  have hdcast : (d : ℂ) = (g.1.1 1 1 : ℂ) := by rw [hddef]; push_cast; rfl
  have hmτ : m = c * τ + d := by rw [hcast, hdcast, hm, cocyc]
  have hm0 : m ≠ 0 := cocyc_ne_zero g.1 τ.im_pos
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  have him : m.im = c * (τ : ℂ).im := by simp [hmτ]
  have hre' : m.re = c * (τ : ℂ).re + d := by simp [hmτ]
  have hcm : 0 < c * m.im := by
    rw [him, ← mul_assoc]; exact mul_pos (mul_self_pos.2 hc0) hτ
  have hNm : 0 < Complex.normSq m := Complex.normSq_pos.2 hm0
  have hure : ∀ s, 0 ≤ s → 0 < (u s).re := fun s hs => by
    rw [hu, arcU_re hm0 hcm hs]
    exact mul_pos (div_pos hre hNm) (normSq_arcU_pos hm0 hcm hs)
  -- the arc
  have hAu : ∀ s, 0 ≤ s → A s - τ = I * s * m * u s := fun s hs => by
    have h1 := arcU_inv hm0 hcm hs
    have h2 := arcU_ne_zero hm0 hcm hs
    have h3 : u s - m = m * u s * (m⁻¹ - (u s)⁻¹) := by
      change u s ≠ 0 at h2; field_simp
    have h4 : u s - m = m * u s * (I * c * s) := by
      rw [h3]; change (u s)⁻¹ = _ at h1; rw [h1]; ring
    rw [hA, arcZ, div_sub' hc0', div_eq_iff hc0']
    change u s - d - c * τ = _
    rw [show u s - d - c * τ = u s - m by rw [hmτ]; ring, h4]; ring
  have hA' : ∀ s, 0 < s → HasDerivAt A (I * u s ^ 2) s := fun s hs => by
    have := ((hasDerivAt_arcU hcm hs.le).sub_const (d : ℂ)).div_const (c : ℂ)
    refine this.congr_deriv ?_
    change I * c * u s ^ 2 / c = _
    field_simp
  -- the value of the integrand on the arc
  have hval : ∀ s, 0 < s → F (A s) * cutRoot (A s - τ) * (I * u s ^ 2) =
      (jChi χ g τ : ℂ)⁻¹ * (F ((g.1 • τ : UpperHalfPlane) + s * I) *
        (s * I) ^ (-(1 / 2) : ℂ) * I) := fun s hs => by
    obtain ⟨z, h1, h2, h3⟩ := arc_point g.1 hc τ hs.le
    have h4 := unaryTheta_jChi χ g z
    rw [h3, jChi_eq_nu, h2, h1] at h4
    change F _ = nuChi χ g * u s ^ (1 / 2 : ℂ) * u s * F (A s) at h4
    have hν : nuChi χ g ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_nuChi]; exact one_ne_zero
    have hm2 : m ^ (1 / 2 : ℂ) ≠ 0 := fun h => by
      have := cpow_half_sq m
      rw [h] at this; exact hm0 (by rw [← this]; simp)
    have h5 := cutRoot_arc hs hre (hure s hs.le)
    rw [h4, hAu s hs.le, jChi_eq_nu, ← hm]
    calc _ = F (A s) * (cutRoot (I * s * m * u s) * u s) * (I * u s) := by ring
      _ = _ := by rw [h5]; field_simp
  -- the hypotheses of the contour lemma
  have hx₀ : (cuspPt g.1 : ℂ) = -d / c := by rw [cuspPt]; push_cast; rfl
  have hAx : ∀ s, A s = cuspPt g.1 + u s / c := fun s => by
    rw [hx₀, hA, arcZ]; change (u s - d) / c = _; ring
  have hxre : cuspPt g.1 = -d / c := rfl
  have hAre : ∀ s, (A s).re = -d / c + (u s).re / c := fun s => by
    rw [hAx, add_re, ofReal_re, div_ofReal_re, hxre]
  have hAim : ∀ s, (A s).im = (u s).im / c := fun s => by
    rw [hAx, add_im, ofReal_im, div_ofReal_im, zero_add]
  have hAs : ∀ s, 0 < s → A s ∈ sideSet (-c) τ := fun s hs => by
    refine ⟨?_, Or.inl ?_⟩
    · obtain ⟨z, h1, -, -⟩ := arc_point g.1 hc τ hs.le
      change 0 < (arcZ (g.1.1 1 0) (g.1.1 1 1) (cocyc g.1 τ) s).im
      rw [← h1]; exact z.im_pos
    · have h1 : -c * ((A s).re - (τ : ℂ).re) = m.re - (u s).re := by
        rw [hAre, hre']; field_simp; ring
      rw [h1, sub_pos]
      change (arcU c m s).re < m.re
      rw [arcU_re hm0 hcm hs.le, div_mul_eq_mul_div, div_lt_iff₀ hNm]
      exact mul_lt_mul_of_pos_left (normSq_arcU_lt hm0 hcm hs) hre
  have hu0 : ContinuousAt u 0 := (hasDerivAt_arcU hcm le_rfl).continuousAt
  have huz : u 0 = m := arcU_zero c m
  have hA0 : Tendsto A (𝓝[>] 0) (𝓝 (τ : ℂ)) := by
    have h1 : ContinuousAt A 0 := by
      have : A = fun s => (u s - d) / c := rfl
      rw [this]
      exact (hu0.sub continuousAt_const).div_const _
    have h2 : A 0 = τ := by
      have := hAu 0 le_rfl
      simpa [sub_eq_zero] using this
    have h3 := h1.tendsto
    rw [h2] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  set κ : ℝ := |(m * m).im| with hκ
  have hmim : m.im ≠ 0 := fun h => by rw [h, mul_zero] at hcm; exact lt_irrefl _ hcm
  have hκ0 : 0 < κ := by
    rw [hκ, abs_pos, mul_im]
    have : m.re * m.im + m.im * m.re = 2 * (m.re * m.im) := by ring
    rw [this]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hre.ne' hmim)
  have hdir : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      κ / (2 * Complex.normSq m) * ‖A s - τ‖ ≤ |(A s).re - (τ : ℂ).re| := by
    have h1 : ContinuousAt (fun s => |(m * u s).im|) 0 :=
      (Complex.continuous_im.continuousAt.comp (continuousAt_const.mul hu0)).abs
    have h2 : κ / 2 < |(m * u 0).im| := by rw [huz]; linarith
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h1.eventually (Ioi_mem_nhds h2))]
      with s hs h3
    have hs0 : (0 : ℝ) < s := hs
    have h3' : κ / 2 < |(m * u s).im| := h3
    have e1 : (A s).re - (τ : ℂ).re = -(s * (m * u s).im) := by
      rw [← sub_re, hAu s hs0.le, show I * s * m * u s = (s : ℂ) * (I * (m * u s)) by ring,
        re_ofReal_mul, I_mul_re]; ring
    have e2 : ‖A s - τ‖ ≤ s * Complex.normSq m := by
      rw [hAu s hs0.le, norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real,
        Real.norm_of_nonneg hs0.le, Complex.normSq_eq_norm_sq, mul_assoc, sq]
      have h4 : ‖u s‖ ≤ ‖m‖ := by
        refine (norm_arcU_le hcm hs0.le).trans (div_le_self (norm_nonneg _) ?_)
        have : 0 ≤ s * (c * m.im) := mul_nonneg hs0.le hcm.le
        linarith
      gcongr
    rw [e1, abs_neg, abs_mul, abs_of_pos hs0]
    calc _ ≤ κ / (2 * Complex.normSq m) * (s * Complex.normSq m) := by gcongr
      _ = s * (κ / 2) := by field_simp
      _ ≤ _ := by gcongr
  have hAi : Tendsto A atTop (𝓝 (cuspPt g.1 : ℂ)) := by
    have h1 : Tendsto (fun s => (cuspPt g.1 : ℂ) + u s / c) atTop (𝓝 (cuspPt g.1 + 0 / c)) :=
      ((tendsto_arcU hcm).div_const _).const_add _
    rw [zero_div, add_zero] at h1
    exact h1.congr fun s => (hAx s).symm
  have hAM : ∀ᶠ s in atTop, A s ∈ sectorNear 1 (cuspPt g.1) := by
    filter_upwards [eventually_gt_atTop 0,
      eventually_ge_atTop (m.re / Complex.normSq m / |c|)] with s hs hs1
    refine ⟨(hAs s hs).1, ?_⟩
    have hN := normSq_arcU_pos hm0 hcm hs.le
    rw [hAre, ← hxre, add_sub_cancel_left, one_mul, hAim]
    change |(arcU c m s).re / c| ≤ (arcU c m s).im / c
    rw [arcU_im hm0 hcm hs.le, arcU_re hm0 hcm hs.le, abs_div, abs_mul, abs_of_pos hN,
      abs_of_pos (div_pos hre hNm), him]
    have e : (c * (τ : ℂ).im / Complex.normSq m + c * s) * Complex.normSq (arcU c m s) / c =
        ((τ : ℂ).im / Complex.normSq m + s) * Complex.normSq (arcU c m s) := by field_simp
    rw [e, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ hN.le
    have : 0 < (τ : ℂ).im / Complex.normSq m := div_pos hτ hNm
    linarith
  have hodd' := chi_int_odd χ hodd
  have hF := differentiableOn_unaryTheta (χ := fun n : ℤ => χ n) hodd' fun n => χ.norm_le_one _
  have hdecay := unaryTheta_decay (χ := fun n : ℤ => χ n) hodd' fun n => χ.norm_le_one _
  have hcusp := unaryTheta_cusp χ hodd g hc
  have hint : IntegrableOn (fun s => F (A s) * cutRoot (A s - τ) * (I * u s ^ 2)) (Ioi 0) := by
    have h1 := ((integrableOn_ray hF hdecay (g.1 • τ).im_pos).mul_const I).const_mul
      (jChi χ g τ : ℂ)⁻¹
    refine IntegrableOn.congr_fun h1 (fun s hs => ?_) measurableSet_Ioi
    rw [hval s hs, cutRoot_ray hs]
  have hσ : 0 < -c * (cuspPt g.1 - (τ : ℂ).re) := by
    have : -c * (cuspPt g.1 - (τ : ℂ).re) = m.re := by rw [hxre, hre']; field_simp; ring
    rw [this]; exact hre
  have key := contour hF hdecay hcusp hτ hσ hA' hAs hA0
    (show 0 < κ / (2 * Complex.normSq m) by positivity) hdir hAi hAM hint
  have e1 : ∫ s in Ioi (0 : ℝ), F (A s) * cutRoot (A s - τ) * (I * u s ^ 2) =
      (jChi χ g τ : ℂ)⁻¹ * ∫ s in Ioi (0 : ℝ), F ((g.1 • τ : UpperHalfPlane) + s * I) *
        (s * I) ^ (-(1 / 2) : ℂ) * I := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs => hval s hs
  have e2 : ∫ t in Ioi (0 : ℝ), F (τ + t * I) * cutRoot (t * I) * I =
      ∫ t in Ioi (0 : ℝ), F (τ + t * I) * (t * I) ^ (-(1 / 2) : ℂ) * I :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs => by simp only [cutRoot_ray hs]
  rw [e1, e2] at key
  rw [dirichlet_halfLattice_eq_eichler χ hodd hτ,
    dirichlet_halfLattice_eq_eichler χ hodd (g.1 • τ).im_pos]
  change _ = eichlerC * _ - eichlerC * _
  rw [← mul_sub, ← key, periodInt, add_sub_cancel_right, eichlerC]
  ring

omit [NeZero f] in
/-- `I_{-γ} = I_γ`. -/
theorem periodInt_negG (g : Gamma0 (4 * f ^ 2)) (τ : ℂ) :
    periodInt χ (negG g).1 τ = periodInt χ g.1 τ := by
  have : cuspPt (negG g).1 = cuspPt g.1 := by
    change cuspPt (-g.1) = _
    rw [cuspPt, cuspPt]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
    exact neg_div_neg_eq _ _
  rw [periodInt, periodInt, this]

/-- **Lemma 11.2**, equation (18): for `γ = (a b; c d) ∈ Γ₀(4f²)` with `c ≠ 0` and `τ` in the upper
half-plane with `Re(cτ + d) ≠ 0`, `(P_χ|γ)(τ) = ε (P_χ(τ) - C I_γ(τ))` with `ε = sgn Re(cτ + d)`.
The character `χ` modulo `f` is odd; it can be imprimitive. -/
theorem eichler_defect (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0)
    (τ : UpperHalfPlane) (hre : (cocyc g.1 τ).re ≠ 0) :
    (op g • halfProj χ) τ = (Real.sign (cocyc g.1 τ).re : ℂ) *
      (halfProj χ τ - eichlerC * periodInt χ g.1 τ) := by
  rcases lt_or_gt_of_ne hre with h | h
  · have hc' : (negG g).1.1 1 0 ≠ 0 := by
      change (-g.1 : SL(2, ℤ)).1 1 0 ≠ 0
      simpa [Matrix.SpecialLinearGroup.coe_neg] using hc
    have h1 := eichler_defect_aux χ hodd (negG g) hc' τ (by
      rw [cocyc_negG, neg_re]; linarith)
    rw [jChi_negG χ hodd, negG_smul, periodInt_negG, inv_neg, neg_mul] at h1
    rw [Real.sign_of_neg h, slash_apply]
    change _ * halfLattice (fun n => χ n) (g.1 • τ : UpperHalfPlane) = _ *
      (halfLattice (fun n => χ n) τ - _)
    rw [← h1]; push_cast; ring
  · rw [Real.sign_of_pos h, slash_apply, ofReal_one, one_mul]
    exact eichler_defect_aux χ hodd g hc τ h

/-- **Theorem 7.3**(1), the values of the cocycle in the half-lattice face: for `c ≠ 0` and
`Re(cτ + d) ≠ 0`, `D_γ(P_χ)(τ) = (ε - 1) P_χ(τ) - ε C I_γ(τ)`. -/
theorem defect_halfProj (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0)
    (τ : UpperHalfPlane) (hre : (cocyc g.1 τ).re ≠ 0) :
    defect (halfProj χ) g τ = ((Real.sign (cocyc g.1 τ).re : ℂ) - 1) * halfProj χ τ -
      Real.sign (cocyc g.1 τ).re * eichlerC * periodInt χ g.1 τ := by
  change (op g • halfProj χ) τ - halfProj χ τ = _
  rw [eichler_defect χ hodd g hc τ hre]; ring

/-- **Lemma 11.2**, equation (19): if `Re(cτ + d) > 0`, then `D_γ(P_χ)(τ) = -C I_γ(τ)`. -/
theorem defect_halfProj_pos (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0)
    (τ : UpperHalfPlane) (hre : 0 < (cocyc g.1 τ).re) :
    defect (halfProj χ) g τ = -eichlerC * periodInt χ g.1 τ := by
  rw [defect_halfProj χ hodd g hc τ hre.ne', Real.sign_of_pos hre]; push_cast; ring

/-- **Lemma 11.2**: if `Re(cτ + d) < 0`, then `D_γ(P_χ)(τ) = -2P_χ(τ) + C I_γ(τ)`. -/
theorem defect_halfProj_neg (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0)
    (τ : UpperHalfPlane) (hre : (cocyc g.1 τ).re < 0) :
    defect (halfProj χ) g τ = -2 * halfProj χ τ + eichlerC * periodInt χ g.1 τ := by
  rw [defect_halfProj χ hodd g hc τ hre.ne, Real.sign_of_neg hre]; push_cast; ring

/-- **Theorem 8.1**(2): the entry `φ(γ, τ) = (P_χ|γ)(τ) - P_χ(τ)` of the triangular matrix is
`(ε - 1) P_χ(τ) - ε C I_γ(τ)` for `c ≠ 0` and `Re(cτ + d) ≠ 0`. For `Re(cτ + d) > 0` it is
`-C I_γ(τ)`. -/
theorem triangular_two (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 ≠ 0)
    (τ : UpperHalfPlane) (hre : (cocyc g.1 τ).re ≠ 0) :
    offDiag (jChi_cocycle χ) (halfProj χ) g τ =
        ((Real.sign (cocyc g.1 τ).re : ℂ) - 1) * halfProj χ τ -
          Real.sign (cocyc g.1 τ).re * eichlerC * periodInt χ g.1 τ ∧
      (0 < (cocyc g.1 τ).re →
        offDiag (jChi_cocycle χ) (halfProj χ) g τ = -eichlerC * periodInt χ g.1 τ) :=
  ⟨defect_halfProj χ hodd g hc τ hre, defect_halfProj_pos χ hodd g hc τ⟩

/-- **Section 11**, first remark after Lemma 11.2: for `c < 0` and `Re τ < -d/c` the defect is
`-C ∫ Θ_χ(z) (z - τ)^{-1/2} dz` over the ray from `-d/c` to `i∞`, with the principal branch. -/
theorem defect_halfProj_principal (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 < 0)
    (τ : UpperHalfPlane) (hτ : (τ : ℂ).re < cuspPt g.1) :
    defect (halfProj χ) g τ = -eichlerC * ∫ t in Ioi (0 : ℝ),
      unaryTheta (fun n => χ n) (cuspPt g.1 + t * I) *
        ((cuspPt g.1 : ℂ) + t * I - τ) ^ (-(1 / 2) : ℂ) * I := by
  have hc' : (g.1.1 1 0 : ℝ) < 0 := by exact_mod_cast hc
  have hre : (cocyc g.1 τ).re = (g.1.1 1 0 : ℝ) * ((τ : ℂ).re - cuspPt g.1) := by
    rw [cocyc_eq_cusp hc.ne]; simp
  rw [defect_halfProj_pos χ hodd g hc.ne τ (by
    rw [hre]; exact mul_pos_of_neg_of_neg hc' (sub_neg.2 hτ)), periodInt]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have h1 : 0 < ((cuspPt g.1 : ℂ) + t * I - τ).re := by
    rw [sub_re, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    exact sub_pos.2 hτ
  have h2 : cutRoot (cuspPt g.1 + t * I - τ) =
      ((cuspPt g.1 : ℂ) + t * I - τ) ^ (-(1 / 2) : ℂ) :=
    cutRoot_eq_cpow (fun h => by rw [h] at h1; exact lt_irrefl _ h1) (Or.inr h1)
  simp only [h2]

omit [NeZero f] in
/-- For `c = 0` one has `a = d = ±1`. -/
lemma diag_of_lowerLeft {g : SL(2, ℤ)} (hc : g.1 1 0 = 0) :
    (g.1 0 0 = 1 ∧ g.1 1 1 = 1) ∨ (g.1 0 0 = -1 ∧ g.1 1 1 = -1) := by
  have := g.2
  rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at this
  exact Int.mul_eq_one_iff_eq_one_or_neg_one.1 this

omit [NeZero f] in
/-- **Lemma 11.2**, the case `c = 0`: `γ = ±(1 b; 0 1)`, and `P_χ|γ = P_χ` for the sign `+`. -/
theorem slash_halfProj_translation (g : Gamma0 (4 * f ^ 2)) (hc : g.1.1 1 0 = 0)
    (hd : g.1.1 1 1 = 1) : op g • halfProj χ = halfProj χ := by
  have ha : g.1.1 0 0 = 1 := by
    rcases diag_of_lowerLeft hc with h | h
    · exact h.1
    · rw [hd] at h; exact absurd h.2 (by norm_num)
  funext τ
  have h1 : ((g.1 • τ : UpperHalfPlane) : ℂ) = τ + (g.1.1 0 1 : ℤ) := by
    rw [coe_smul_eq, cocyc_of_lowerLeft hc, hd, ha]; simp
  have h2 : (jChi χ g τ : ℂ) = 1 := by
    have h3 : jacobiTheta (2 * (g.1 • τ : UpperHalfPlane)) = jacobiTheta (2 * τ) := by
      have h4 : Function.Periodic jacobiTheta 2 := fun x => by rw [add_comm, jacobiTheta_two_add]
      rw [h1, mul_add, mul_comm (2 : ℂ) ((g.1.1 0 1 : ℤ) : ℂ)]
      exact h4.int_mul (g.1.1 0 1) _
    rw [coe_jChi, hd, h3, div_self (theta_two_ne_zero τ)]; simp
  rw [slash_apply, h2, inv_one, one_mul]
  change halfLattice (fun n => χ n) (g.1 • τ : UpperHalfPlane) = halfLattice (fun n => χ n) τ
  rw [h1, halfLattice_add_int]

omit [NeZero f] in
/-- **Lemma 11.2**, the case `c = 0`: `P_χ|γ = -P_χ` for `γ = -(1 b; 0 1)`. -/
theorem slash_halfProj_neg_translation (hodd : χ.Odd) (g : Gamma0 (4 * f ^ 2))
    (hc : g.1.1 1 0 = 0) (hd : g.1.1 1 1 = -1) : op g • halfProj χ = -halfProj χ := by
  have h1 : (negG g).1.1 1 0 = 0 := by
    change (-g.1 : SL(2, ℤ)).1 1 0 = 0
    simpa [Matrix.SpecialLinearGroup.coe_neg] using hc
  have h2 : (negG g).1.1 1 1 = 1 := by
    change (-g.1 : SL(2, ℤ)).1 1 1 = 1
    rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, hd, neg_neg]
  have h3 := slash_halfProj_translation χ (negG g) h1 h2
  rw [slash_negG χ hodd] at h3
  rw [← h3, neg_neg, h3]

end Main

end CompletionMachine
