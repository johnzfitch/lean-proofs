/-
Section 6: curvature and the commutation diagnostic, in any real normed algebra.
-/
import RotationDilationShear.Transport
import Mathlib.Algebra.Ring.Commute
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace RotationDilationShear

open Filter Topology Asymptotics

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The Maurer–Cartan curvature `F = ∂ₙ Vₗ - ∂ₗ Vₙ + [Vₙ, Vₗ]` at the point `p = (n, ℓ)`. -/
noncomputable def curvature (Vn Vl : ℝ × ℝ → 𝔸) (p : ℝ × ℝ) : 𝔸 :=
  fderiv ℝ Vl p (1, 0) - fderiv ℝ Vn p (0, 1) + ⁅Vn p, Vl p⁆

/-- The transports around the point `p = (n, ℓ)`.
* `A ε η` is the transport along `n`, from `(n, ℓ + η)` to `(n + ε, ℓ + η)`.
* `B ε η` is the transport along `ℓ`, from `(n + ε, ℓ)` to `(n + ε, ℓ + η)`. -/
structure Transports (Vn Vl : ℝ × ℝ → 𝔸) (p : ℝ × ℝ) (A B : ℝ → ℝ → 𝔸) : Prop where
  along_n : IsTransport (fun q => Vn (p + q)) A
  along_l : IsTransport (fun q => Vl (p + q.swap)) (fun η ε => B ε η)

/-- First along `n` and then along `ℓ`. The paper's frames are multiplied on the right. -/
def viaN (A B : ℝ → ℝ → 𝔸) (q : ℝ × ℝ) : 𝔸 := A q.1 0 * B q.1 q.2

/-- First along `ℓ` and then along `n`. -/
def viaL (A B : ℝ → ℝ → 𝔸) (q : ℝ × ℝ) : 𝔸 := B 0 q.2 * A q.1 q.2

/-- Transports exist around every point where the velocities are `C¹`. -/
theorem exists_transports [CompleteSpace 𝔸] {Vn Vl : ℝ × ℝ → 𝔸} {p : ℝ × ℝ}
    (hn : ContDiffAt ℝ 1 Vn p) (hl : ContDiffAt ℝ 1 Vl p) :
    ∃ A B, Transports Vn Vl p A B := by
  have h1 : ContDiffAt ℝ 1 (fun q => Vn (p + q)) 0 :=
    ContDiffAt.comp (g := Vn) (f := fun q => p + q) 0 (by simpa using hn)
      (contDiffAt_const.add contDiffAt_id)
  have h2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => Vl (p + q.swap)) 0 :=
    ContDiffAt.comp (g := Vl) (f := fun q : ℝ × ℝ => p + q.swap) 0 (by simpa using hl)
      (contDiffAt_const.add (contDiffAt_snd.prodMk contDiffAt_fst))
  obtain ⟨A, hA⟩ := exists_isTransport h1
  obtain ⟨B, hB⟩ := exists_isTransport h2
  exact ⟨A, fun ε η => B η ε, hA, hB⟩

namespace Transports

variable {Vn Vl : ℝ × ℝ → 𝔸} {p : ℝ × ℝ} {A B : ℝ → ℝ → 𝔸}

private lemma hasStrictFDerivAt_shift {V : ℝ × ℝ → 𝔸} (h : ContDiffAt ℝ 1 V p) :
    HasStrictFDerivAt (fun q => V (p + q)) (fderiv ℝ V p) 0 := by
  have h1 : HasStrictFDerivAt V (fderiv ℝ V p) (p + 0) := by
    simpa using h.hasStrictFDerivAt one_ne_zero
  have h2 : HasStrictFDerivAt (fun q : ℝ × ℝ => p + q) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 :=
    (hasStrictFDerivAt_id (𝕜 := ℝ) (0 : ℝ × ℝ)).const_add p
  simpa using h1.comp (0 : ℝ × ℝ) h2

private lemma hasStrictFDerivAt_shift_swap {V : ℝ × ℝ → 𝔸} (h : ContDiffAt ℝ 1 V p) :
    HasStrictFDerivAt (fun q : ℝ × ℝ => V (p + q.swap))
      ((fderiv ℝ V p).comp
        ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ)) 0 := by
  have h2 := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ).hasStrictFDerivAt
    (x := (0 : ℝ × ℝ))
  have h1 := hasStrictFDerivAt_shift h
  exact HasStrictFDerivAt.comp (g := fun q => V (p + q)) (0 : ℝ × ℝ) (by simpa using h1) h2

private lemma tendsto_swap : Tendsto (Prod.swap : ℝ × ℝ → ℝ × ℝ) (𝓝 0) (𝓝 0) := by
  simpa using (continuous_swap (X := ℝ) (Y := ℝ)).tendsto 0

private lemma tendsto_left : Tendsto (fun q : ℝ × ℝ => ((q.1, 0) : ℝ × ℝ)) (𝓝 0) (𝓝 0) := by
  have : Continuous fun q : ℝ × ℝ => ((q.1, 0) : ℝ × ℝ) := by fun_prop
  exact this.tendsto' _ _ rfl

private lemma tendsto_right : Tendsto (fun q : ℝ × ℝ => ((q.2, 0) : ℝ × ℝ)) (𝓝 0) (𝓝 0) := by
  have : Continuous fun q : ℝ × ℝ => ((q.2, 0) : ℝ × ℝ) := by fun_prop
  exact this.tendsto' _ _ rfl

/-- **The paper's expansion.** The two orders around a rectangle with sides `ε` and `η`
differ by `ε η F`, with an error that is small compared with `ε η`. -/
theorem holonomy_isLittleO (h : Transports Vn Vl p A B)
    (hn : ContDiffAt ℝ 1 Vn p) (hl : ContDiffAt ℝ 1 Vl p) :
    (fun q => viaN A B q - viaL A B q - (q.1 * q.2) • curvature Vn Vl p) =o[𝓝 0]
      fun q : ℝ × ℝ => q.1 * q.2 := by
  have hWn := hasStrictFDerivAt_shift hn
  have hWl := hasStrictFDerivAt_shift_swap hl
  -- one-step expansions, along each side
  have a1 := h.along_n.sub_one_isLittleO hWn.continuousAt
  have a0 := a1.comp_tendsto tendsto_left
  have b1 := (h.along_l.sub_one_isLittleO hWl.continuousAt).comp_tendsto tendsto_swap
  have b0 := (h.along_l.sub_one_isLittleO hWl.continuousAt).comp_tendsto tendsto_right
  -- variation of each step across the rectangle
  have da := h.along_n.sub_transverse_isLittleO hWn
  have db := (h.along_l.sub_transverse_isLittleO hWl).comp_tendsto tendsto_swap
  simp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk, add_zero,
    Prod.swap_zero, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.prodComm_apply] at a1 a0 b1 b0 da db
  have db' : (fun q : ℝ × ℝ => B q.1 q.2 - B 0 q.2 - (q.1 * q.2) • fderiv ℝ Vl p (1, 0))
      =o[𝓝 0] fun q : ℝ × ℝ => q.1 * q.2 := by
    simpa only [mul_comm] using db
  -- a product of two first steps is `ε η` times the product of the velocities
  have prod : ∀ {X Y : ℝ × ℝ → 𝔸} {x y : 𝔸} {f g : ℝ × ℝ → ℝ},
      (fun q => X q - 1 - f q • x) =o[𝓝 0] f → (fun q => Y q - 1 - g q • y) =o[𝓝 0] g →
      (fun q => (X q - 1) * (Y q - 1) - (f q * g q) • (x * y)) =o[𝓝 0] fun q => f q * g q := by
    intro X Y x y f g hX hY
    have sm : ∀ (φ : ℝ × ℝ → ℝ) (z : 𝔸), (fun q => φ q • z) =O[𝓝 0] φ := fun φ z =>
      IsBigO.of_bound ‖z‖ (Eventually.of_forall fun q => by rw [norm_smul, mul_comm])
    have hf := sm f x
    have hY1 : (fun q => Y q - 1) =O[𝓝 0] g :=
      (hY.isBigO.add (sm g y)).congr_left fun q => sub_add_cancel _ _
    have e1 := hX.mul_isBigO hY1
    have e2 := hf.mul_isLittleO hY
    refine (e1.add e2).congr_left fun q => ?_
    rw [mul_comm (f q) (g q)]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, mul_one, one_mul]
    abel
  have p1 := prod a0 b1
  have p2 := prod b0 a1
  have p2' : (fun q : ℝ × ℝ => (B 0 q.2 - 1) * (A q.1 q.2 - 1) - (q.1 * q.2) • (Vl p * Vn p))
      =o[𝓝 0] fun q : ℝ × ℝ => q.1 * q.2 := by
    simpa only [mul_comm (Prod.snd _) (Prod.fst _)] using p2
  refine (((db'.sub da).add p1).sub p2').congr_left fun q => ?_
  simp only [viaN, viaL, curvature, Ring.lie_def, smul_add, smul_sub, sub_mul, mul_sub, mul_one,
    one_mul]
  abel

/-- **Commutation diagnostic** (the theorem of Section 6). The curvature vanishes at
`(n, ℓ)` exactly when the two orders of transport agree to leading order `ε η`. -/
theorem commutation_diagnostic (h : Transports Vn Vl p A B)
    (hn : ContDiffAt ℝ 1 Vn p) (hl : ContDiffAt ℝ 1 Vl p) :
    curvature Vn Vl p = 0 ↔
      (fun q => viaN A B q - viaL A B q) =o[𝓝 0] fun q : ℝ × ℝ => q.1 * q.2 := by
  have key := h.holonomy_isLittleO hn hl
  constructor
  · intro hF
    simpa [hF] using key
  · intro ho
    have h1 : (fun q : ℝ × ℝ => (q.1 * q.2) • curvature Vn Vl p) =o[𝓝 0]
        fun q : ℝ × ℝ => q.1 * q.2 := (ho.sub key).congr_left fun q => by abel
    -- look along the diagonal
    by_contra hF
    have h2 := h1.def (c := ‖curvature Vn Vl p‖ / 2) (by positivity)
    obtain ⟨r, hr, H⟩ := exists_box h2
    have h3 := H r r (abs_of_pos hr).le (abs_of_pos hr).le
    simp only [norm_smul] at h3
    have h4 : 0 < ‖r * r‖ := norm_pos_iff.2 (by positivity)
    have h5 : 0 < ‖curvature Vn Vl p‖ := by positivity
    nlinarith [mul_pos h4 h5]

/-- The transports in both orders tend to the identity. -/
lemma tendsto_viaN (h : Transports Vn Vl p A B)
    (hn : ContDiffAt ℝ 1 Vn p) (hl : ContDiffAt ℝ 1 Vl p) :
    Tendsto (viaN A B) (𝓝 0) (𝓝 1) := by
  have h1 := (h.along_n.tendsto_one (hasStrictFDerivAt_shift hn).continuousAt).comp tendsto_left
  have h2 :=
    (h.along_l.tendsto_one (hasStrictFDerivAt_shift_swap hl).continuousAt).comp tendsto_swap
  have h3 := h1.mul h2
  rwa [mul_one] at h3

lemma tendsto_viaL (h : Transports Vn Vl p A B)
    (hn : ContDiffAt ℝ 1 Vn p) (hl : ContDiffAt ℝ 1 Vl p) :
    Tendsto (viaL A B) (𝓝 0) (𝓝 1) := by
  have h1 := h.along_n.tendsto_one (hasStrictFDerivAt_shift hn).continuousAt
  have h2 := (h.along_l.tendsto_one (hasStrictFDerivAt_shift_swap hl).continuousAt).comp
    tendsto_right
  have h3 := h2.mul h1
  rwa [mul_one] at h3

end Transports

/-- For locally constant velocities the curvature is the bracket (eq. `curv-const`). -/
theorem curvature_const (X Y : 𝔸) (p : ℝ × ℝ) :
    curvature (fun _ => X) (fun _ => Y) p = ⁅X, Y⁆ := by
  simp [curvature]

/-- The curvature when both velocities are combinations of three fixed elements, with rates
that depend on the position. -/
lemma curvature_lincomb (x y z : 𝔸) {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (ha₁ : DifferentiableAt ℝ a₁ p) (hb₁ : DifferentiableAt ℝ b₁ p)
    (hc₁ : DifferentiableAt ℝ c₁ p) (ha₂ : DifferentiableAt ℝ a₂ p)
    (hb₂ : DifferentiableAt ℝ b₂ p) (hc₂ : DifferentiableAt ℝ c₂ p) :
    curvature (fun q => a₁ q • x + b₁ q • y + c₁ q • z)
        (fun q => a₂ q • x + b₂ q • y + c₂ q • z) p =
      (fderiv ℝ a₂ p (1, 0) - fderiv ℝ a₁ p (0, 1)) • x
        + (fderiv ℝ b₂ p (1, 0) - fderiv ℝ b₁ p (0, 1)) • y
        + (fderiv ℝ c₂ p (1, 0) - fderiv ℝ c₁ p (0, 1)) • z
        + ⁅a₁ p • x + b₁ p • y + c₁ p • z, a₂ p • x + b₂ p • y + c₂ p • z⁆ := by
  have key : ∀ {a b c : ℝ × ℝ → ℝ}, DifferentiableAt ℝ a p → DifferentiableAt ℝ b p →
      DifferentiableAt ℝ c p → HasFDerivAt (fun q => a q • x + b q • y + c q • z)
        ((fderiv ℝ a p).smulRight x + (fderiv ℝ b p).smulRight y + (fderiv ℝ c p).smulRight z) p :=
    fun ha hb hc => ((ha.hasFDerivAt.smul_const x).add (hb.hasFDerivAt.smul_const y)).add
      (hc.hasFDerivAt.smul_const z)
  rw [curvature, (key ha₁ hb₁ hc₁).fderiv, (key ha₂ hb₂ hc₂).fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply, sub_smul]
  abel

/-- A continuous linear form `τ` with `τ(xy) = τ(yx)` that vanishes on both velocities
vanishes on the curvature. -/
lemma apply_curvature_eq_zero (τ : 𝔸 →L[ℝ] ℝ) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {Vn Vl : ℝ × ℝ → 𝔸} {p : ℝ × ℝ} (hn : DifferentiableAt ℝ Vn p)
    (hl : DifferentiableAt ℝ Vl p) (tn : ∀ q, τ (Vn q) = 0) (tl : ∀ q, τ (Vl q) = 0) :
    τ (curvature Vn Vl p) = 0 := by
  have key : ∀ {V : ℝ × ℝ → 𝔸}, DifferentiableAt ℝ V p → (∀ q, τ (V q) = 0) →
      ∀ v, τ (fderiv ℝ V p v) = 0 := by
    intro V hV tV v
    have h1 : HasFDerivAt (fun q => τ (V q)) (τ.comp (fderiv ℝ V p)) p :=
      τ.hasFDerivAt.comp p hV.hasFDerivAt
    rw [funext tV] at h1
    have h3 := h1.unique (hasFDerivAt_const (0 : ℝ) p)
    simpa using DFunLike.congr_fun h3 v
  rw [curvature, Ring.lie_def, map_add, map_sub, map_sub, key hn tn, key hl tl, hτ]
  simp

end RotationDilationShear
