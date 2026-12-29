/-
Section 8: the scalar layer. What a complex reading of the state sees of the
connection, the blind spot for shear, and the two probes that remove it.
-/
import RotationDilationShear.Basis
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace RotationDilationShear

open Matrix NormedSpace Filter Topology Asymptotics
open scoped Matrix.Norms.Operator

/-- The identification of the plane with `ℂ` by `(x, y) ↦ x - i y`. -/
noncomputable def toC : (Fin 2 → ℝ) →ₗ[ℝ] ℂ where
  toFun v := (v 0 : ℂ) - v 1 * Complex.I
  map_add' u v := by simp; ring
  map_smul' c v := by simp; ring

lemma toC_apply (v : Fin 2 → ℝ) : toC v = (v 0 : ℂ) - v 1 * Complex.I := rfl

lemma toC_eq_zero {v : Fin 2 → ℝ} : toC v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp [toC_apply] at h0 h1
    ext i; fin_cases i <;> simp [h0, h1]
  · rintro rfl; simp

/-- With this identification `exp(tR)` acts as multiplication by `e^{it}`. -/
theorem toC_exp_R (t : ℝ) (v : Fin 2 → ℝ) :
    toC (exp (t • R) *ᵥ v) = Complex.exp (t * Complex.I) * toC v := by
  rw [exp_R, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;> simp [toC_apply, dotProduct, Fin.sum_univ_two]

/-- The complex reading of the state `M v`. -/
noncomputable def read (v : Fin 2 → ℝ) : Mat →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => toC (M *ᵥ v)
      map_add' := fun M N => by simp [Matrix.add_mulVec]
      map_smul' := fun c M => by simp [Matrix.smul_mulVec] }

lemma read_apply (v : Fin 2 → ℝ) (M : Mat) : read v M = toC (M *ᵥ v) := rfl

lemma read_sub_smul (v : Fin 2 → ℝ) (M N F : Mat) (c : ℝ) :
    read v (M - N - c • F) = read v M - read v N - (c : ℂ) * read v F := by
  rw [map_sub, map_sub, map_smul, Complex.real_smul]

lemma read_one (v : Fin 2 → ℝ) : read v 1 = toC v := by simp [read_apply]

/-- The rate of change of `log z` at the state `v` when the state moves with the
velocity `V`. -/
noncomputable def rate (V : Mat) (v : Fin 2 → ℝ) : ℂ := toC (V *ᵥ v) / toC v

/-- `rate` is what its name says: the derivative of `log (z t / z 0)` at `t = 0`. -/
theorem hasDerivAt_log_read (X : Mat) {v : Fin 2 → ℝ} (hv : toC v ≠ 0) :
    HasDerivAt (fun t : ℝ => Complex.log (toC (exp (t • X) *ᵥ v) / toC v)) (rate X v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
    exact h
  have h2 : HasDerivAt (fun t : ℝ => read v (exp (t • X))) (read v X) 0 :=
    (read v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 := h2.div_const (toC v)
  have h4 : read v (exp ((0 : ℝ) • X)) / toC v = 1 := by
    rw [zero_smul, NormedSpace.exp_zero, read_one, div_self hv]
  have h5 := h3.clog_real (by rw [h4]; exact Complex.one_mem_slitPlane)
  rw [h4, div_one] at h5
  exact h5

/-! ### The first axis: the shear blind spot -/

/-- The state `(1, 0)`. -/
def e₁ : Fin 2 → ℝ := ![1, 0]
/-- The state `(0, 1)`. -/
def e₂ : Fin 2 → ℝ := ![0, 1]

lemma toC_e₁ : toC e₁ = 1 := by simp [toC_apply, e₁]
lemma toC_e₂ : toC e₂ = -Complex.I := by simp [toC_apply, e₂]

/-- **Shear blind spot.** Reading along the first axis sends `ρ R + δ D + σ S` to
`δ + i ρ`; it is onto `ℂ`; its kernel on `𝔰𝔩₂` is the line of `S`; and a state on the
first axis is not moved by shear at all. -/
theorem shear_blind_spot :
    (∀ ρ δ σ : ℝ, toC (comb ρ δ σ *ᵥ e₁) = δ + ρ * Complex.I) ∧
    (∀ z : ℂ, ∃ V : Mat, V.trace = 0 ∧ toC (V *ᵥ e₁) = z) ∧
    (∀ V : Mat, V.trace = 0 → (toC (V *ᵥ e₁) = 0 ↔ ∃ σ : ℝ, V = σ • S)) ∧
    (∀ t c : ℝ, exp (t • S) *ᵥ (c • e₁) = c • e₁) := by
  have h1 : ∀ ρ δ σ : ℝ, toC (comb ρ δ σ *ᵥ e₁) = δ + ρ * Complex.I := by
    intro ρ δ σ
    simp [toC_apply, comb_eq, e₁]
  refine ⟨h1, fun z => ⟨comb z.im z.re 0, trace_comb _ _ _, ?_⟩, fun V hV => ⟨fun h => ?_, ?_⟩,
    fun t c => ?_⟩
  · rw [h1]; exact Complex.re_add_im z
  · rw [eq_comb hV, h1] at h
    have h2 : dil V = 0 := by simpa using congrArg Complex.re h
    have h3 : rot V = 0 := by simpa using congrArg Complex.im h
    refine ⟨shr V, ?_⟩
    conv_lhs => rw [eq_comb hV, h2, h3]
    simp [comb]
  · rintro ⟨σ, rfl⟩
    have := h1 0 0 σ
    simpa [comb] using this
  · rw [exp_S]
    ext i; fin_cases i <;> simp [e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### Other states -/

/-- At a state `z = r e^{iφ}` the first-order changes of `log z` under `R`, `D`, `S` are
`i`, `e^{-2iφ}` and `(i/2)(1 - e^{-2iφ})`. -/
theorem rates {r φ : ℝ} (hr : r ≠ 0) {v : Fin 2 → ℝ}
    (hv : toC v = r * Complex.exp (φ * Complex.I)) :
    rate R v = Complex.I ∧
    rate D v = Complex.exp (-2 * φ * Complex.I) ∧
    rate S v = Complex.I / 2 * (1 - Complex.exp (-2 * φ * Complex.I)) := by
  have hne : toC v ≠ 0 := by
    rw [hv]; exact mul_ne_zero (by exact_mod_cast hr) (Complex.exp_ne_zero _)
  -- the conjugate of `z`, as a multiple of `z`
  have hconj : (v 0 : ℂ) + v 1 * Complex.I = Complex.exp (-2 * φ * Complex.I) * toC v := by
    have h1 : (v 0 : ℂ) + v 1 * Complex.I = (starRingEnd ℂ) (toC v) := by
      simp [toC_apply]
    rw [h1, hv, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_left_comm, ← Complex.exp_add]
    congr 2; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [rate, div_eq_iff hne]
    simp only [toC_apply, R, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp
    linear_combination (v 1 : ℂ) * Complex.I_sq
  · rw [rate, div_eq_iff hne, ← hconj]
    simp [toC_apply, D, dotProduct, Fin.sum_univ_two]
  · rw [rate, div_eq_iff hne]
    have h2 : Complex.I / 2 * (1 - Complex.exp (-2 * φ * Complex.I)) * toC v =
        Complex.I / 2 * (toC v - Complex.exp (-2 * φ * Complex.I) * toC v) := by ring
    rw [h2, ← hconj]
    simp only [toC_apply, S, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp
    linear_combination (v 1 : ℂ) * Complex.I_sq

/-- The state of modulus `1` and argument `φ`. -/
noncomputable def unitState (φ : ℝ) : Fin 2 → ℝ := ![Real.cos φ, -Real.sin φ]

lemma toC_unitState (φ : ℝ) : toC (unitState φ) = Complex.exp (φ * Complex.I) := by
  rw [Complex.exp_mul_I]
  simp [toC_apply, unitState]

lemma rate_comb (ρ δ σ : ℝ) (v : Fin 2 → ℝ) :
    rate (comb ρ δ σ) v = ρ * rate R v + δ * rate D v + σ * rate S v := by
  simp only [rate, comb, Matrix.add_mulVec, Matrix.smul_mulVec, map_add, map_smul,
    Complex.real_smul]
  ring

/-- **Averages over isotropic states.** Averaged over the direction of the state the
dilation rate is lost, and shear is read as half a rotation: the average of the rate of
`ρ R + δ D + σ S` is `i (ρ + σ/2)`. The three averages `i`, `0`, `i/2` in the paper are
the cases of a single generator. -/
theorem average_rate (ρ δ σ : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), rate (comb ρ δ σ) (unitState φ) =
      (ρ + σ / 2) * Complex.I := by
  have h1 : ∀ φ : ℝ, rate (comb ρ δ σ) (unitState φ) =
      (ρ + σ / 2) * Complex.I + (δ - σ * Complex.I / 2) * Complex.exp (-2 * Complex.I * φ) := by
    intro φ
    obtain ⟨a, b, c⟩ := rates (r := 1) one_ne_zero (v := unitState φ) (φ := φ)
      (by rw [toC_unitState]; simp)
    rw [rate_comb, a, b, c]
    have : (-2 * φ * Complex.I : ℂ) = -2 * Complex.I * φ := by ring
    rw [this]; ring
  have hc : (-2 * Complex.I : ℂ) ≠ 0 := by simp
  have h2 : ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-2 * Complex.I * φ) = 0 := by
    rw [integral_exp_mul_complex hc]
    have h3 : Complex.exp (-2 * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I (-2)
      rw [← this]; congr 1; push_cast; ring
    rw [h3]; simp
  simp_rw [h1]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((by fun_prop : Continuous fun φ : ℝ => (δ - σ * Complex.I / 2 : ℂ) *
      Complex.exp (-2 * Complex.I * φ)).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, h2, mul_zero, add_zero,
    Complex.real_smul]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-! ### Reading the curvature by comparing two orders -/

namespace Transports

variable {Vn Vl : ℝ × ℝ → Mat} {p : ℝ × ℝ} {A B : ℝ → ℝ → Mat}

/-- **The order mismatch** (eq. `mismatch`), for a state `v` in any direction. The
logarithm of the ratio of the two readings is `ε η` times the rate of the curvature at
`v`, with an error that is small compared with `ε η`. -/
theorem order_mismatch (h : Transports Vn Vl p A B)
    (hn : ContDiffAt ℝ 1 Vn p) (hl : ContDiffAt ℝ 1 Vl p) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    (fun q : ℝ × ℝ => Complex.log (toC (viaN A B q *ᵥ v) / toC (viaL A B q *ᵥ v))
      - ((q.1 * q.2 : ℝ) : ℂ) * rate (curvature Vn Vl p) v) =o[𝓝 0]
      fun q : ℝ × ℝ => q.1 * q.2 := by
  have hz : toC v ≠ 0 := fun h0 => hv (toC_eq_zero.1 h0)
  set F := curvature Vn Vl p with hF
  set a : ℝ × ℝ → ℂ := fun q => read v (viaN A B q) with ha
  set b : ℝ × ℝ → ℂ := fun q => read v (viaL A B q) with hb
  set g : ℝ × ℝ → ℝ := fun q => q.1 * q.2 with hg
  change (fun q => Complex.log (a q / b q) - ((g q : ℝ) : ℂ) * (read v F / toC v)) =o[𝓝 0] g
  have e1 : (fun q => a q - b q - (g q : ℂ) * read v F) =o[𝓝 0] g := by
    have := ((read v).isBigO_comp (fun q => viaN A B q - viaL A B q - (q.1 * q.2) • F)
      (𝓝 0)).trans_isLittleO (h.holonomy_isLittleO hn hl)
    exact this.congr_left fun q => read_sub_smul v _ _ F _
  have ta : Tendsto a (𝓝 0) (𝓝 (toC v)) := by
    have := ((read v).continuous.tendsto 1).comp (h.tendsto_viaN hn hl)
    rwa [read_one] at this
  have tb : Tendsto b (𝓝 0) (𝓝 (toC v)) := by
    have := ((read v).continuous.tendsto 1).comp (h.tendsto_viaL hn hl)
    rwa [read_one] at this
  have tw : Tendsto (fun q => a q / b q) (𝓝 0) (𝓝 1) := by
    have := ta.div tb hz
    rwa [div_self hz] at this
  have hbne : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), b q ≠ 0 := tb.eventually_ne hz
  have gO : (fun q => ((g q : ℝ) : ℂ)) =O[𝓝 0] g :=
    IsBigO.of_bound 1 (Eventually.of_forall fun q => by simp)
  -- the ratio minus one
  have e2 : (fun q => a q / b q - 1 - (g q : ℂ) * (read v F / toC v)) =o[𝓝 0] g := by
    have f1 : (fun q => (a q - b q - (g q : ℂ) * read v F) * (b q)⁻¹) =o[𝓝 0] g := by
      have hbO : (fun q => (b q)⁻¹) =O[𝓝 0] fun _ => (1 : ℝ) := (tb.inv₀ hz).isBigO_one ℝ
      simpa using e1.mul_isBigO hbO
    have f2 : (fun q => ((g q : ℂ) * read v F) * ((b q)⁻¹ - (toC v)⁻¹)) =o[𝓝 0] g := by
      have hb0 : (fun q => (b q)⁻¹ - (toC v)⁻¹) =o[𝓝 0] fun _ => (1 : ℝ) := by
        rw [isLittleO_one_iff]
        simpa using (tb.inv₀ hz).sub_const (toC v)⁻¹
      have hgO : (fun q => (g q : ℂ) * read v F) =O[𝓝 0] g := by
        simpa using gO.mul (isBigO_const_const (read v F) (one_ne_zero (α := ℝ)) (𝓝 0))
      simpa using hgO.mul_isLittleO hb0
    refine (f1.add f2).congr' ?_ EventuallyEq.rfl
    filter_upwards [hbne] with q hq
    field_simp
    ring
  have e3 : (fun q => a q / b q - 1) =O[𝓝 0] g := by
    have hgO : (fun q => (g q : ℂ) * (read v F / toC v)) =O[𝓝 0] g := by
      simpa using gO.mul (isBigO_const_const (read v F / toC v) (one_ne_zero (α := ℝ)) (𝓝 0))
    simpa using e2.isBigO.add hgO
  -- the logarithm of a number near one
  have e4 : (fun q => Complex.log (a q / b q) - (a q / b q - 1)) =o[𝓝 0] g := by
    have hlog := (Complex.hasDerivAt_log Complex.one_mem_slitPlane).isLittleO
    have := (hlog.comp_tendsto tw).trans_isBigO e3
    refine this.congr_left fun q => ?_
    simp
  refine (e4.add e2).congr_left fun q => ?_
  ring

end Transports

/-- The first axis reads `δ_F + i ρ_F`. -/
theorem rate_e₁ (F : Mat) : rate F e₁ = dil F + rot F * Complex.I := by
  rw [rate, toC_e₁, div_one]
  simp [toC_apply, e₁, dil, rot, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The second axis reads `-δ_F + i (ρ_F + σ_F)`. -/
theorem rate_e₂ {F : Mat} (hF : F.trace = 0) :
    rate F e₂ = -dil F + (rot F + shr F) * Complex.I := by
  rw [Matrix.trace_fin_two] at hF
  have h11 : F 1 1 = -F 0 0 := by linarith
  rw [rate, toC_e₂, div_eq_iff (by simp)]
  simp [toC_apply, e₂, dil, rot, shr, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h11]
  linear_combination (F 0 1 : ℂ) * Complex.I_sq

/-- **Coupling but not curvature**, first statement: started on the first axis, the two
orders read `log (z_{nℓ} / z_{ℓn}) = ε η (δ_F + i ρ_F)` to leading order. The shear
component `σ_F` does not appear. -/
theorem order_mismatch_first_axis {Vn Vl : ℝ × ℝ → Mat} {p : ℝ × ℝ} {A B : ℝ → ℝ → Mat}
    (h : Transports Vn Vl p A B) (hn : ContDiffAt ℝ 1 Vn p) (hl : ContDiffAt ℝ 1 Vl p) :
    (fun q : ℝ × ℝ => Complex.log (toC (viaN A B q *ᵥ e₁) / toC (viaL A B q *ᵥ e₁))
      - ((q.1 * q.2 : ℝ) : ℂ) *
        (dil (curvature Vn Vl p) + rot (curvature Vn Vl p) * Complex.I)) =o[𝓝 0]
      fun q : ℝ × ℝ => q.1 * q.2 := by
  rw [← rate_e₁]
  exact h.order_mismatch hn hl (fun h0 => by simpa [e₁] using congrFun h0 0)

/-- **The second probe.** Started on the second axis, the two orders read
`ε η (-δ_F + i (ρ_F + σ_F))`. -/
theorem order_mismatch_second_axis {Vn Vl : ℝ × ℝ → Mat} {p : ℝ × ℝ} {A B : ℝ → ℝ → Mat}
    (h : Transports Vn Vl p A B) (hn : ContDiffAt ℝ 1 Vn p) (hl : ContDiffAt ℝ 1 Vl p)
    (tF : (curvature Vn Vl p).trace = 0) :
    (fun q : ℝ × ℝ => Complex.log (toC (viaN A B q *ᵥ e₂) / toC (viaL A B q *ᵥ e₂))
      - ((q.1 * q.2 : ℝ) : ℂ) *
        (-dil (curvature Vn Vl p)
          + (rot (curvature Vn Vl p) + shr (curvature Vn Vl p)) * Complex.I)) =o[𝓝 0]
      fun q : ℝ × ℝ => q.1 * q.2 := by
  rw [← rate_e₂ tF]
  exact h.order_mismatch hn hl (fun h0 => by simpa [e₂] using congrFun h0 1)

/-- The two readings determine the curvature, with one relation left over as a check:
their real parts are opposite. -/
theorem two_probes {F : Mat} (hF : F.trace = 0) :
    F = comb (rate F e₁).im (rate F e₁).re ((rate F e₂).im - (rate F e₁).im) ∧
      (rate F e₂).re = -(rate F e₁).re := by
  rw [rate_e₁, rate_e₂ hF]
  refine ⟨?_, by simp⟩
  conv_lhs => rw [eq_comb hF]
  congr 1 <;> simp

/-! ### The two examples -/

lemma isTransport_const (X : Mat) : IsTransport (fun _ => X) (fun s _ => exp (s • X)) :=
  ⟨Eventually.of_forall fun _ => by simp,
    Eventually.of_forall fun q => hasDerivAt_exp_smul_const (𝕂 := ℝ) X q.1⟩

/-- Constant velocities, as in a locally constant fit: the transports are exponentials. -/
theorem transports_const (X Y : Mat) (p : ℝ × ℝ) :
    Transports (fun _ => X) (fun _ => Y) p (fun ε _ => exp (ε • X)) (fun _ η => exp (η • Y)) :=
  ⟨isTransport_const X, isTransport_const Y⟩

section

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

lemma curvature_mixed (γ : ℝ) (x : 𝔸) (p : ℝ × ℝ) :
    curvature (fun q => (γ * q.2) • x) (fun q => (γ * q.1) • x) p = 0 := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => (γ * q.2) • x)
      ((γ • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight x) p :=
    (hasFDerivAt_snd.const_mul γ).smul_const x
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => (γ * q.1) • x)
      ((γ • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight x) p :=
    (hasFDerivAt_fst.const_mul γ).smul_const x
  rw [curvature, h1.fderiv, h2.fderiv, Ring.lie_def]
  simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_mul_assoc, mul_smul_comm, smul_smul, sub_self, zero_add]
  rw [mul_comm (γ * p.2), sub_self]

lemma hasDerivAt_exp_smul_comp [CompleteSpace 𝔸] (x : 𝔸) {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => exp (f s • x)) (exp (f t • x) * (f' • x)) t := by
  have h := HasDerivAt.scomp (g₁ := fun u : ℝ => exp (u • x)) t
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) x (f t)) hf
  rwa [← mul_smul_comm] at h

end

/-- **A mixed coefficient is not curvature.** For `Vₙ = γ ℓ D` and `Vₗ = γ n D` the
curvature is zero everywhere, the frame `U = exp(γ n ℓ D)` satisfies both laws, and its
reading on the first axis is `e^{γ n ℓ}`, with the mixed coefficient `γ`. -/
theorem mixed_coefficient (γ : ℝ) :
    let Vn : ℝ × ℝ → Mat := fun q => (γ * q.2) • D
    let Vl : ℝ × ℝ → Mat := fun q => (γ * q.1) • D
    let U : ℝ × ℝ → Mat := fun q => exp ((γ * q.1 * q.2) • D)
    (∀ p, curvature Vn Vl p = 0) ∧
    (∀ q : ℝ × ℝ, HasDerivAt (fun n => U (n, q.2)) (U q * Vn q) q.1) ∧
    (∀ q : ℝ × ℝ, HasDerivAt (fun l => U (q.1, l)) (U q * Vl q) q.2) ∧
    (∀ q : ℝ × ℝ, toC (U q *ᵥ e₁) = Complex.exp (γ * q.1 * q.2)) := by
  intro Vn Vl U
  refine ⟨fun p => ?_, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · exact curvature_mixed γ D p
  · have h1 := hasDerivAt_exp_smul_comp D (((hasDerivAt_id' q.1).const_mul γ).mul_const q.2)
    rwa [mul_one] at h1
  · have h1 := hasDerivAt_exp_smul_comp D ((hasDerivAt_id' q.2).const_mul (γ * q.1))
    rwa [mul_one] at h1
  · simp only [U]
    rw [exp_D]
    simp [toC_apply, e₁]

/-- **Curvature can be missed even by comparing orders.** For `Vₙ = D` and `Vₗ = S` the
curvature is `2 S`, and yet the two orders agree exactly on the first axis. -/
theorem curvature_missed (p q : ℝ × ℝ) :
    curvature (fun _ => D) (fun _ => S) p = (2 : ℝ) • S ∧
    viaN (fun ε _ => exp (ε • D)) (fun _ η => exp (η • S)) q *ᵥ e₁ =
      viaL (fun ε _ => exp (ε • D)) (fun _ η => exp (η • S)) q *ᵥ e₁ := by
  refine ⟨by rw [curvature_const, lie_D_S], ?_⟩
  simp only [viaN, viaL, exp_D, exp_S]
  ext i; fin_cases i <;>
    simp [e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]

end RotationDilationShear
