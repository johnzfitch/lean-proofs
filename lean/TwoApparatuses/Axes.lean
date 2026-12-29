/-
"Two Apparatuses", Section 2: the Bridge Theorem 2.5 and the operator identity of Remark 2.6.

Theorem 2.5(i) is a computation. For part (ii) the paper uses Stokes' theorem on `Γ\ℍ`. Here the
part is reduced to a theorem of the library `ContextShadow` (its `extension_trivial_iff`, which
has the same argument in the form of Green's formula on a fundamental domain): the cocycle of a cusp
form `g` is a coboundary in `𝒫` only if `g = 0`. It is applied to `g₁ - g₂`.

For Remark 2.6 the file proves the factorization `D_κ = (κ/2)(1-κ/2) + ℓ*ℓ`, that `ℓ*` is the formal
adjoint of `ℓ` for `dx dy/y²`, the resulting lower bound for `D_κ` on functions with compact support
in `ℍ`, and that `ℓu = 0` exactly for `u = y^{κ/2} g` with `g` holomorphic.
-/
import ContextShadow.CocycleModule
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

namespace TwoApparatuses

open Complex MeasureTheory Set Filter Topology ComplexConjugate MatrixGroups ContextShadow
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-! ### Theorem 2.5(i) -/

/-- **Theorem 2.5(i)** (Bridge Theorem). On functions of `y = Im τ` alone the weight-`k` Laplacian
`Δ_k = -y²(∂_x² + ∂_y²) + iky(∂_x + i∂_y)` is the recency operator `L_k = -y² ∂_y² - ky ∂_y`. -/
theorem bridge_laplacian (k : ℝ) {u u' : ℝ → ℂ} {u'' : ℂ} {τ : ℂ}
    (hu : ∀ᶠ y in 𝓝 τ.im, HasDerivAt u (u' y) y) (hu' : HasDerivAt u' u'' τ.im) :
    laplacian k (fun z => u z.im) τ = -(τ.im : ℂ) ^ 2 * u'' - k * τ.im * u' τ.im := by
  have h0 : ∀ (f : ℝ → ℂ) (d : ℂ) (z : ℂ), HasDerivAt f d z.im →
      dx (fun z => f z.im) z = 0 ∧ dy (fun z => f z.im) z = d := fun f d z hf => by
    have h1 := hf.hasFDerivAt.comp z imCLM.hasFDerivAt
    have h2 : fderiv ℝ (fun z : ℂ => f z.im) z = _ := h1.fderiv
    rw [dx, dy, h2]
    simp
  have him : ∀ᶠ z : ℂ in 𝓝 τ, HasDerivAt u (u' z.im) z.im :=
    (continuous_im.tendsto τ).eventually hu
  have hx : dx (fun z => u z.im) =ᶠ[𝓝 τ] fun _ => 0 := him.mono fun z hz => (h0 u _ z hz).1
  have hy : dy (fun z => u z.im) =ᶠ[𝓝 τ] fun z => u' z.im := him.mono fun z hz => (h0 u _ z hz).2
  have hxx : dx (dx fun z => u z.im) τ = 0 := by rw [dx, hx.fderiv_eq]; simp
  have hyy : dy (dy fun z => u z.im) τ = u'' := by
    have h1 : dy (dy fun z => u z.im) τ = dy (fun z => u' z.im) τ := by
      rw [dy, hy.fderiv_eq, dy]
    rw [h1, (h0 u' _ τ hu').2]
  rw [laplacian, hxx, hyy, hx.self_of_nhds, hy.self_of_nhds]
  ring

/-! ### Theorem 2.5(ii) -/

variable {k : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)}

/-- **Theorem 2.5(ii)** (Bridge Theorem). Let `Γ` have finite index in `SL(2,ℤ)`, let `ν` be a
unitary multiplier and `k` real, and let `g₁`, `g₂` be cusp forms of weight `2-k` with the conjugate
multiplier. Let `F₁`, `F₂` be holomorphic on `ℍ` with completions `F_j + g_j^*` modular of weight
`k`; in `IsMock k ν Γ F_j g_j` the function `g_j^* = eichler k g_j` is normalized by
`ξ_k g_j^* = -g_j`. If the cocycles `γ ↦ F_j|γ - F_j` have the same class in `H¹(Γ, 𝒫)`, that is,
if they differ by `γ ↦ A|γ - A` with a holomorphic function `A` of moderate growth, then
`g₁ = g₂` on `ℍ`. -/
theorem bridge_shadow [Γ.FiniteIndex] {F₁ F₂ g₁ g₂ : ℂ → ℂ} (h₁ : IsMock k ν Γ F₁ g₁)
    (h₂ : IsMock k ν Γ F₂ g₂) (hc₁ : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g₁)
    (hc₂ : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g₂)
    (h : ∃ A : ℂ → ℂ, DifferentiableOn ℂ A upperHalfPlaneSet ∧ PolyGrowth A ∧
      ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → (slash k ν F₁ γ τ - F₁ τ) - (slash k ν F₂ γ τ - F₂ τ) =
        slash k ν A γ τ - A τ) :
    ∀ τ : ℂ, 0 < τ.im → g₁ τ = g₂ τ := by
  obtain ⟨A, hA, hAg, h⟩ := h
  have c₁ := ((isMock_iff (.inl hc₁)).1 h₁).2.2
  have c₂ := ((isMock_iff (.inl hc₂)).1 h₂).2.2
  have key : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im →
      cocycle k (fun τ => g₁ τ - g₂ τ) γ τ = cocycle k g₁ γ τ - cocycle k g₂ γ τ := by
    intro γ hγ τ hτ
    by_cases hc : γ 1 0 = 0
    · simp [cocycle, hc]
    have hi : ∀ {g : ℂ → ℂ}, IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g →
        IntegrableOn (fun s : ℝ => form k g τ ((γ 1 1 / γ 1 0 : ℝ) + s * I)) (Ioi 0) := by
      intro g hg
      have hd := hg.toIsModular.shadowDecay (k := k) (.inl hg)
      obtain ⟨a1, a2⟩ := hg.toIsModular.shadowLaw hγ
      exact integrableOn_form_cusp hd hd a1 a2 hc hτ
    simp only [cocycle, ite_eq_right hc]
    rw [← mul_sub, rayInt, rayInt, rayInt,
      ← integral_sub ((hi hc₁).mul_const I) ((hi hc₂).mul_const I)]
    congr 1
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [form, map_sub]
    ring
  intro τ hτ
  refine sub_eq_zero.1 ((extension_trivial_iff (ν := ν) (hc₁.sub hc₂)).1
    ⟨A, hA, hAg, fun γ hγ τ hτ => ?_⟩ τ hτ)
  rw [key γ hγ τ hτ, ← c₁ γ hγ τ hτ, ← c₂ γ hγ τ hτ, h γ hγ τ hτ]

/-- The normalization in Theorem 2.5(ii): `ξ_k g^* = 2iy^k conj(∂g^*/∂τ̄) = -g` for a cusp form `g`
of weight `2-k`. -/
theorem bridge_normalization [Γ.FiniteIndex] {g : ℂ → ℂ}
    (hc : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ g) {τ : ℂ} (hτ : 0 < τ.im) :
    2 * I * ((τ.im ^ k : ℝ) : ℂ) * conj (dbar (eichler k g) τ) = -g τ :=
  xi_eichler (hc.toIsModular.shadowDecay (.inl hc)) hτ

/-! ### Remark 2.6: the operators -/

/-- The function `y^a` on the upper half-plane. -/
noncomputable def yPow (a : ℝ) (w : ℂ) : ℂ := ((w.im ^ a : ℝ) : ℂ)

/-- The Laplacian `D_κ = -y²(∂_x² + ∂_y²) + iκy ∂_x` of the unitary normalization. -/
noncomputable def unitaryLap (κ : ℝ) (u : ℂ → ℂ) (τ : ℂ) : ℂ :=
  -(τ.im : ℂ) ^ 2 * (dx (dx u) τ + dy (dy u) τ) + I * κ * τ.im * dx u τ

/-- The operator `ℓu = -2iy^{κ/2+1} ∂_τ̄(y^{-κ/2} u)`. -/
noncomputable def ell (κ : ℝ) (u : ℂ → ℂ) (τ : ℂ) : ℂ :=
  -2 * I * yPow (κ / 2 + 1) τ * dbar (fun w => yPow (-(κ / 2)) w * u w) τ

/-- The formal adjoint `ℓ*v = -2iy^{2-κ/2} ∂_τ(y^{κ/2-1} v)`, see `integral_ell`. The paper does not
write it out. -/
noncomputable def ellStar (κ : ℝ) (v : ℂ → ℂ) (τ : ℂ) : ℂ :=
  -2 * I * yPow (2 - κ / 2) τ * dtau (fun w => yPow (κ / 2 - 1) w * v w) τ

lemma yPow_add {a b : ℝ} {τ : ℂ} (hτ : 0 < τ.im) : yPow a τ * yPow b τ = yPow (a + b) τ := by
  rw [yPow, yPow, yPow, ← ofReal_mul, Real.rpow_add hτ]

lemma yPow_zero (τ : ℂ) : yPow 0 τ = 1 := by simp [yPow]

lemma yPow_one (τ : ℂ) : yPow 1 τ = τ.im := by simp [yPow]

lemma differentiableAt_yPow (a : ℝ) {τ : ℂ} (hτ : 0 < τ.im) : DifferentiableAt ℝ (yPow a) τ :=
  (hasFDerivAt_im_rpow a hτ).differentiableAt

lemma dbar_yPow (a : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    dbar (yPow a) τ = I / 2 * a * yPow (a - 1) τ := by
  have h := dbar_im_rpow a hτ
  unfold yPow
  rw [h]; push_cast; ring

lemma dtau_yPow (a : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    dtau (yPow a) τ = -(I / 2) * a * yPow (a - 1) τ := by
  have h1 : dx (yPow a) τ = 0 := by
    have h3 : fderiv ℝ (yPow a) τ = _ := (hasFDerivAt_im_rpow a hτ).fderiv
    rw [dx, h3]; simp [imC]
  have h2 := dbar_yPow a hτ
  rw [dbar, h1] at h2
  rw [dtau, h1]
  linear_combination -h2

lemma dtau_mul {F G : ℂ → ℂ} {τ : ℂ} (hF : DifferentiableAt ℝ F τ) (hG : DifferentiableAt ℝ G τ) :
    dtau (fun w => F w * G w) τ = dtau F τ * G τ + F τ * dtau G τ := by
  simp only [dtau, dx, dy, fderiv_fun_mul hF hG, add_apply, smul_apply, smul_eq_mul]
  ring

lemma dtau_add {F G : ℂ → ℂ} {τ : ℂ} (hF : DifferentiableAt ℝ F τ) (hG : DifferentiableAt ℝ G τ) :
    dtau (fun w => F w + G w) τ = dtau F τ + dtau G τ := by
  simp only [dtau, dx, dy, fderiv_fun_add hF hG, add_apply]
  ring

lemma dtau_const_mul (c : ℂ) {F : ℂ → ℂ} {τ : ℂ} (hF : DifferentiableAt ℝ F τ) :
    dtau (fun w => c * F w) τ = c * dtau F τ := by
  simp only [dtau, dx, dy, fderiv_const_mul hF, smul_apply, smul_eq_mul]
  ring

/-- `ℓu = -(κ/2) u - 2iy ∂u/∂τ̄`. -/
lemma ell_eq (κ : ℝ) {u : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im) (hu : DifferentiableAt ℝ u τ) :
    ell κ u τ = -(κ / 2) * u τ + -2 * I * (yPow 1 τ * dbar u τ) := by
  have h1 : yPow (κ / 2 + 1) τ * yPow (-(κ / 2) - 1) τ = 1 := by
    rw [yPow_add hτ, show κ / 2 + 1 + (-(κ / 2) - 1) = 0 by ring, yPow_zero]
  have h2 : yPow (κ / 2 + 1) τ * yPow (-(κ / 2)) τ = yPow 1 τ := by
    rw [yPow_add hτ]; congr 1; ring
  rw [ell, dbar_mul (differentiableAt_yPow _ hτ) hu, dbar_yPow _ hτ]
  push_cast
  linear_combination (I ^ 2 * (κ / 2) * u τ : ℂ) * h1 - 2 * I * dbar u τ * h2 +
    (κ / 2 * u τ : ℂ) * I_sq

/-- `ℓ*v = (1-κ/2) v - 2iy ∂v/∂τ`. -/
lemma ellStar_eq (κ : ℝ) {v : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im) (hv : DifferentiableAt ℝ v τ) :
    ellStar κ v τ = (1 - κ / 2) * v τ + -2 * I * (yPow 1 τ * dtau v τ) := by
  have h1 : yPow (2 - κ / 2) τ * yPow (κ / 2 - 1 - 1) τ = 1 := by
    rw [yPow_add hτ, show 2 - κ / 2 + (κ / 2 - 1 - 1) = 0 by ring, yPow_zero]
  have h2 : yPow (2 - κ / 2) τ * yPow (κ / 2 - 1) τ = yPow 1 τ := by
    rw [yPow_add hτ]; congr 1; ring
  rw [ellStar, dtau_mul (differentiableAt_yPow _ hτ) hv, dtau_yPow _ hτ]
  push_cast
  linear_combination (I ^ 2 * (κ / 2 - 1) * v τ : ℂ) * h1 - 2 * I * dtau v τ * h2 +
    ((κ / 2 - 1) * v τ : ℂ) * I_sq

/-- **Remark 2.6, the factorization** `D_κ = (κ/2)(1-κ/2) + ℓ*ℓ`, for functions of class `C²`. -/
theorem unitaryLap_eq (κ : ℝ) {u : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im) (hu : ContDiffAt ℝ 2 u τ) :
    unitaryLap κ u τ = κ / 2 * (1 - κ / 2) * u τ + ellStar κ (ell κ u) τ := by
  have hd : DifferentiableAt ℝ u τ := hu.differentiableAt (by norm_num)
  have hb : DifferentiableAt ℝ (dbar u) τ := (hasFDerivAt_dbar hu).differentiableAt
  have hy : DifferentiableAt ℝ (yPow 1) τ := differentiableAt_yPow 1 hτ
  have hyb : DifferentiableAt ℝ (fun w => yPow 1 w * dbar u w) τ := hy.mul hb
  have hev : ell κ u =ᶠ[𝓝 τ] fun w => -(κ / 2) * u w + -2 * I * (yPow 1 w * dbar u w) := by
    have h1 : ∀ᶠ w in 𝓝 τ, ContDiffAt ℝ 2 u w := hu.eventually (by simp)
    filter_upwards [eventually_im_pos hτ, h1] with w hw hw'
    exact ell_eq κ hw (hw'.differentiableAt (by norm_num))
  have h2 : DifferentiableAt ℝ (ell κ u) τ :=
    ((hd.const_mul _).add (hyb.const_mul _)).congr_of_eventuallyEq hev
  have h3 : dtau (ell κ u) τ = -(κ / 2) * dtau u τ +
      -2 * I * (-(I / 2) * dbar u τ + yPow 1 τ * dtau (dbar u) τ) := by
    rw [dtau_congr hev, dtau_add (hd.const_mul _) (hyb.const_mul _),
      dtau_const_mul _ hd, dtau_const_mul _ hyb, dtau_mul hy hb, dtau_yPow 1 hτ]
    norm_num [yPow_zero]
  have h4 := laplacian_eq_complex κ hu
  have h5 : unitaryLap κ u τ = laplacian κ u τ + κ * τ.im * dy u τ := by
    rw [unitaryLap, laplacian]; ring
  rw [ellStar_eq κ hτ h2, h3, ell_eq κ hτ hd, h5, h4, yPow_one]
  have e1 : dbar u τ = (dx u τ + I * dy u τ) / 2 := rfl
  have e2 : dtau u τ = (dx u τ - I * dy u τ) / 2 := rfl
  rw [e1, e2]
  linear_combination ((τ.im : ℂ) * κ * dy u τ + (τ.im : ℂ) * (dx u τ + I * dy u τ) * I -
    4 * (τ.im : ℂ) ^ 2 * dtau (dbar u) τ) * I_sq

/-- **Remark 2.6, the kernel of `ℓ`.** For a real-differentiable `u` on `ℍ`, `ℓu = 0` if and only if
`u = y^{κ/2} g` with a holomorphic function `g`. -/
theorem ell_eq_zero_iff (κ : ℝ) {u : ℂ → ℂ} (hu : DifferentiableOn ℝ u upperHalfPlaneSet) :
    (∀ τ : ℂ, 0 < τ.im → ell κ u τ = 0) ↔ ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g upperHalfPlaneSet ∧ ∀ τ : ℂ, 0 < τ.im → u τ = yPow (κ / 2) τ * g τ := by
  constructor
  · intro h
    refine ⟨fun w => yPow (-(κ / 2)) w * u w, fun τ hτ => ?_, fun τ hτ => ?_⟩
    · have hτ' : 0 < τ.im := hτ
      have h1 : DifferentiableAt ℝ (fun w => yPow (-(κ / 2)) w * u w) τ :=
        (differentiableAt_yPow _ hτ').mul
          (hu.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hτ))
      have h2 : dbar (fun w => yPow (-(κ / 2)) w * u w) τ = 0 := by
        have h3 := h τ hτ'
        have h4 : yPow (κ / 2 + 1) τ ≠ 0 := by
          rw [yPow]; exact_mod_cast (Real.rpow_pos_of_pos hτ' _).ne'
        rw [ell] at h3
        exact (mul_eq_zero.1 h3).resolve_left
          (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) h4)
      have h3 := hasFDerivAt_wirtinger h1
      rw [h2, zero_smul, zero_add] at h3
      have h4 : HasDerivAt (fun w => yPow (-(κ / 2)) w * u w)
          (dtau (fun w => yPow (-(κ / 2)) w * u w) τ) τ := by
        rw [hasDerivAt_iff_hasFDerivAt]
        refine hasFDerivAt_of_restrictScalars ℝ h3 ?_
        ext v
        simp [mul_comm]
      exact h4.differentiableAt.differentiableWithinAt
    · have hτ' : 0 < τ.im := hτ
      simp only
      rw [← mul_assoc, yPow_add hτ', add_neg_cancel, yPow_zero, one_mul]
  · rintro ⟨g, hg, h⟩ τ hτ
    have h1 : (fun w => yPow (-(κ / 2)) w * u w) =ᶠ[𝓝 τ] g := by
      filter_upwards [eventually_im_pos hτ] with w hw
      rw [h w hw, ← mul_assoc, yPow_add hw, neg_add_cancel, yPow_zero, one_mul]
    rw [ell, dbar_congr h1, dbar_of_differentiableAt
      (hg.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)), mul_zero]

/-- **Remark 2.6, the lowest eigenvalue.** For `g` holomorphic on `ℍ` the function `y^{κ/2} g` is an
eigenfunction of `D_κ` with the eigenvalue `(κ/2)(1-κ/2)`. -/
theorem unitaryLap_holomorphic (κ : ℝ) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g upperHalfPlaneSet)
    {τ : ℂ} (hτ : 0 < τ.im) : unitaryLap κ (fun w => yPow (κ / 2) w * g w) τ =
      κ / 2 * (1 - κ / 2) * (yPow (κ / 2) τ * g τ) := by
  have hy : ContDiffOn ℝ 2 (yPow (κ / 2)) upperHalfPlaneSet := by
    refine ofRealCLM.contDiff.comp_contDiffOn ?_
    exact ContDiffOn.rpow_const_of_ne imCLM.contDiff.contDiffOn fun w (hw : 0 < w.im) => hw.ne'
  have hu : ContDiffOn ℝ 2 (fun w => yPow (κ / 2) w * g w) upperHalfPlaneSet :=
    hy.mul (contDiffOn_of_holo hg 2)
  have h1 := (ell_eq_zero_iff κ (hu.differentiableOn (by norm_num))).2 ⟨g, hg, fun _ _ => rfl⟩
  have h2 : (fun w => yPow (κ / 2 - 1) w * ell κ (fun w => yPow (κ / 2) w * g w) w) =ᶠ[𝓝 τ]
      fun _ => 0 := by
    filter_upwards [eventually_im_pos hτ] with w hw
    rw [h1 w hw, mul_zero]
  rw [unitaryLap_eq κ hτ (hu.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)), ellStar,
    dtau_congr h2]
  simp [dtau, dx, dy]

/-- The value of the lowest eigenvalue: at `κ = 2-k` it is `k(2-k)/4`, and `3/16` at `k = 3/2`. -/
theorem lowest_eigenvalue (k : ℝ) : (2 - k) / 2 * (1 - (2 - k) / 2) = k * (2 - k) / 4 ∧
    (3 / 2 : ℝ) * (2 - 3 / 2) / 4 = 3 / 16 := by
  constructor
  · ring
  · norm_num

/-- For `κ = 1/2` the integral `∫^∞ y^{κ-2} dy` converges; more generally for `κ < 1`. -/
theorem integrable_cusp {κ : ℝ} (hκ : κ < 1) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ => y ^ (κ - 2)) (Ioi a) :=
  integrableOn_Ioi_rpow_of_lt (by linarith) ha

/-! ### Remark 2.6: the formal adjoint -/

lemma integral_dbar_eq_zero {G : ℂ → ℂ} (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G) :
    ∫ τ : ℂ, dbar G τ = 0 := by
  have h1 : ∀ v : ℂ, Integrable (fun τ => fderiv ℝ G τ v) ∧ ∫ τ : ℂ, fderiv ℝ G τ v = 0 := by
    intro v
    have h2 : Integrable (fun τ => fderiv ℝ G τ v) :=
      ((hG.continuous_fderiv (by norm_num)).clm_apply
        continuous_const).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
    refine ⟨h2, ?_⟩
    have h3 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ))
      (f := fun _ : ℂ => (1 : ℂ)) (g := G) (v := v) (by simp) (by simpa using h2)
      (by simpa using hG.continuous.integrable_of_hasCompactSupport hc)
      (fun _ _ => differentiableAt_const _)
      (fun x _ => hG.differentiable (by norm_num) x)
    simpa using h3
  have h4 : ∀ τ, dbar G τ = 2⁻¹ * (fderiv ℝ G τ 1 + I * fderiv ℝ G τ I) := fun τ => by
    rw [dbar, dx, dy]; ring
  simp only [h4]
  rw [integral_const_mul, integral_add (h1 1).1 ((h1 I).1.const_mul I), integral_const_mul,
    (h1 1).2, (h1 I).2]
  simp

lemma continuousOn_dbar {u : ℂ → ℂ} (hu : ContDiffOn ℝ 1 u upperHalfPlaneSet) :
    ContinuousOn (dbar u) upperHalfPlaneSet ∧ ContinuousOn (dtau u) upperHalfPlaneSet := by
  have h1 : ContinuousOn (fderiv ℝ u) upperHalfPlaneSet :=
    hu.continuousOn_fderiv_of_isOpen isOpen_upperHalfPlaneSet le_rfl
  have h2 : ∀ v : ℂ, ContinuousOn (fun τ => fderiv ℝ u τ v) upperHalfPlaneSet := fun v =>
    h1.clm_apply continuousOn_const
  refine ⟨((h2 1).add (continuousOn_const.mul (h2 I))).div_const 2,
    ((h2 1).sub (continuousOn_const.mul (h2 I))).div_const 2⟩

lemma contDiffOn_yPow (a : ℝ) (n : ℕ) : ContDiffOn ℝ n (yPow a) upperHalfPlaneSet :=
  ofRealCLM.contDiff.comp_contDiffOn
    (ContDiffOn.rpow_const_of_ne imCLM.contDiff.contDiffOn fun w (hw : 0 < w.im) => hw.ne')

/-- A function that is continuous on `ℍ` and vanishes outside a compact subset of `ℍ` is
integrable. -/
lemma integrable_of_support {X : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hKH : K ⊆ upperHalfPlaneSet) (hX : ContinuousOn X upperHalfPlaneSet)
    (h0 : ∀ τ, τ ∉ K → X τ = 0) : Integrable X := by
  have h1 : IntegrableOn X K := (hX.mono hKH).integrableOn_compact hK
  refine (integrableOn_iff_integrable_of_support_subset fun τ hτ => ?_).1 h1
  by_contra h
  exact hτ (h0 τ h)

/-- **Remark 2.6, the formal adjoint.** `∫ (ℓu) v̄ dxdy/y² = ∫ u conj(ℓ*v) dxdy/y²` over `ℍ`, for
functions of class `C¹` on `ℍ` of which `u` has compact support in `ℍ`. The integrals are written
over `ℂ`: the integrands vanish outside the support of `u`. -/
theorem integral_ell (κ : ℝ) {u v : ℂ → ℂ} (hu : ContDiffOn ℝ 1 u upperHalfPlaneSet)
    (hv : ContDiffOn ℝ 1 v upperHalfPlaneSet) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ upperHalfPlaneSet) :
    ∫ τ : ℂ, ell κ u τ * conj (v τ) * yPow (-2) τ =
      ∫ τ : ℂ, u τ * conj (ellStar κ v τ) * yPow (-2) τ := by
  have hud : ∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℝ u τ := fun τ hτ =>
    (hu.differentiableOn one_ne_zero).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)
  have hvd : ∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℝ v τ := fun τ hτ =>
    (hv.differentiableOn one_ne_zero).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)
  have h0 : ∀ τ, τ ∉ tsupport u → u =ᶠ[𝓝 τ] 0 := fun τ hτ => notMem_tsupport_iff_eventuallyEq.1 hτ
  have hell0 : ∀ τ, τ ∉ tsupport u → ell κ u τ = 0 := fun τ hτ => by
    have h1 : (fun w => yPow (-(κ / 2)) w * u w) =ᶠ[𝓝 τ] fun _ => 0 :=
      (h0 τ hτ).mono fun w hw => by simp only [hw, Pi.zero_apply, mul_zero]
    rw [ell, dbar_congr h1]
    simp [dbar, dx, dy]
  -- the function whose divergence is integrated
  set G : ℂ → ℂ := fun w => yPow (-1) w * (u w * conj (v w)) with hG
  have hGc : HasCompactSupport G := by
    refine hc.mono fun w hw => ?_
    rw [Function.mem_support] at hw ⊢
    exact fun h => hw (by simp [hG, h])
  have hG1 : ContDiff ℝ 1 G := by
    rw [contDiff_iff_contDiffAt]
    intro τ
    by_cases hτ : τ ∈ tsupport u
    · have h1 : ContDiffOn ℝ 1 G upperHalfPlaneSet :=
        (contDiffOn_yPow (-1) 1).mul (hu.mul (conjCLE.contDiff.comp_contDiffOn hv))
      exact h1.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds (hs hτ))
    · have h1 : G =ᶠ[𝓝 τ] fun _ => 0 :=
        (h0 τ hτ).mono fun w hw => by simp only [hG, hw, Pi.zero_apply, zero_mul, mul_zero]
      exact contDiffAt_const.congr_of_eventuallyEq h1
  have key : ∀ τ : ℂ, ell κ u τ * conj (v τ) * yPow (-2) τ -
      u τ * conj (ellStar κ v τ) * yPow (-2) τ = -2 * I * dbar G τ := by
    intro τ
    by_cases hτ : τ ∈ tsupport u
    · have hτ' : 0 < τ.im := hs hτ
      have hvc : DifferentiableAt ℝ (fun w => conj (v w)) τ :=
        conjCLE.differentiableAt.comp τ (hvd τ hτ')
      have h1 : dbar G τ = I / 2 * (-1 : ℝ) * yPow (-1 - 1) τ * (u τ * conj (v τ)) +
          yPow (-1) τ * (dbar u τ * conj (v τ) + u τ * conj (dtau v τ)) := by
        have hm : DifferentiableAt ℝ (fun w => u w * conj (v w)) τ := (hud τ hτ').mul hvc
        rw [hG, dbar_mul (differentiableAt_yPow _ hτ') hm, dbar_yPow _ hτ',
          dbar_mul (hud τ hτ') hvc, dbar_conj (hvd τ hτ')]
      have h2 : yPow 1 τ * yPow (-2) τ = yPow (-1) τ := by rw [yPow_add hτ']; norm_num
      have h3 : conj (yPow 1 τ) = yPow 1 τ := conj_ofReal _
      have h4 : ((-1 : ℝ) - 1) = -2 := by norm_num
      rw [h1, ell_eq κ hτ' (hud τ hτ'), ellStar_eq κ hτ' (hvd τ hτ'), h4, ← h2]
      simp only [map_add, map_mul, map_sub, map_neg, map_one, map_div₀, conj_ofReal, conj_I,
        map_ofNat, h3]
      push_cast
      linear_combination (-(yPow (-2) τ * u τ * conj (v τ)) : ℂ) * I_sq
    · have h1 : dbar G τ = 0 := by
        have h2 : G =ᶠ[𝓝 τ] fun _ => 0 :=
          (h0 τ hτ).mono fun w hw => by simp only [hG, hw, Pi.zero_apply, zero_mul, mul_zero]
        rw [dbar_congr h2]; simp [dbar, dx, dy]
      rw [h1, hell0 τ hτ, (h0 τ hτ).self_of_nhds]
      simp
  -- both integrands are integrable
  have cy : ∀ a, ContinuousOn (yPow a) upperHalfPlaneSet := fun a =>
    (contDiffOn_yPow a 1).continuousOn
  have cv : ContinuousOn (fun w => conj (v w)) upperHalfPlaneSet :=
    continuous_conj.comp_continuousOn hv.continuousOn
  have c1 : ContinuousOn (ell κ u) upperHalfPlaneSet := by
    refine ContinuousOn.congr (f := fun w => -(κ / 2) * u w + -2 * I * (yPow 1 w * dbar u w)) ?_
      fun τ hτ => ell_eq κ hτ (hud τ hτ)
    exact (continuousOn_const.mul hu.continuousOn).add
      (continuousOn_const.mul ((cy 1).mul (continuousOn_dbar hu).1))
  have c2 : ContinuousOn (ellStar κ v) upperHalfPlaneSet := by
    refine ContinuousOn.congr
      (f := fun w => (1 - κ / 2) * v w + -2 * I * (yPow 1 w * dtau v w)) ?_
      fun τ hτ => ellStar_eq κ hτ (hvd τ hτ)
    exact (continuousOn_const.mul hv.continuousOn).add
      (continuousOn_const.mul ((cy 1).mul (continuousOn_dbar hv).2))
  have i1 : Integrable fun τ => ell κ u τ * conj (v τ) * yPow (-2) τ :=
    integrable_of_support hc hs ((c1.mul cv).mul (cy _)) fun τ hτ => by rw [hell0 τ hτ]; ring
  have i2 : Integrable fun τ => u τ * conj (ellStar κ v τ) * yPow (-2) τ :=
    integrable_of_support hc hs
      ((hu.continuousOn.mul (continuous_conj.comp_continuousOn c2)).mul (cy _))
      fun τ hτ => by rw [(h0 τ hτ).self_of_nhds]; simp
  rw [← sub_eq_zero, ← integral_sub i1 i2]
  simp only [key]
  rw [integral_const_mul, integral_dbar_eq_zero hG1 hGc, mul_zero]

/-- **Remark 2.6, the lower bound.** For a function `u` of class `C²` with compact support in `ℍ`,
`∫ (D_κ u) ū dxdy/y² = (κ/2)(1-κ/2) ∫ |u|² dxdy/y² + ∫ |ℓu|² dxdy/y²`, and the last integral is not
negative. This is the reason given in the remark for the spectrum of `D_κ` to start at
`(κ/2)(1-κ/2)` or above it. The remark speaks of `L²_κ(Γ\ℍ)`, this statement of functions on `ℍ`. -/
theorem integral_unitaryLap (κ : ℝ) {u : ℂ → ℂ} (hu : ContDiffOn ℝ 2 u upperHalfPlaneSet)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ upperHalfPlaneSet) :
    ∫ τ : ℂ, unitaryLap κ u τ * conj (u τ) * yPow (-2) τ =
      κ / 2 * (1 - κ / 2) * (∫ τ : ℂ, ((‖u τ‖ ^ 2 : ℝ) : ℂ) * yPow (-2) τ) +
        ∫ τ : ℂ, ((‖ell κ u τ‖ ^ 2 : ℝ) : ℂ) * yPow (-2) τ := by
  have hu1 : ContDiffOn ℝ 1 u upperHalfPlaneSet := hu.of_le (by norm_num)
  have hud : ∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℝ u τ := fun τ hτ =>
    (hu.differentiableOn two_ne_zero).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ u) upperHalfPlaneSet :=
    hu.fderiv_of_isOpen isOpen_upperHalfPlaneSet (by norm_num)
  have hb1 : ContDiffOn ℝ 1 (dbar u) upperHalfPlaneSet := by
    have h2 : ∀ v : ℂ, ContDiffOn ℝ 1 (fun τ => fderiv ℝ u τ v) upperHalfPlaneSet := fun v =>
      hf1.clm_apply contDiffOn_const
    exact ((h2 1).add (contDiffOn_const.mul (h2 I))).div_const 2
  have he : ContDiffOn ℝ 1 (ell κ u) upperHalfPlaneSet := by
    refine ContDiffOn.congr (f := fun w => -(κ / 2) * u w + -2 * I * (yPow 1 w * dbar u w)) ?_
      fun τ hτ => ell_eq κ hτ (hud τ hτ)
    exact (contDiffOn_const.mul hu1).add
      (contDiffOn_const.mul ((contDiffOn_yPow 1 1).mul hb1))
  have h1 := integral_ell κ hu1 he hc hs
  have h2 : ∀ z : ℂ, z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [mul_conj, normSq_eq_norm_sq]
  simp only [h2] at h1
  have h0 : ∀ τ, τ ∉ tsupport u → u τ = 0 := fun τ hτ => image_eq_zero_of_notMem_tsupport hτ
  -- the integral of `conj` is the conjugate of the integral
  have h3 : ∫ τ : ℂ, ellStar κ (ell κ u) τ * conj (u τ) * yPow (-2) τ =
      ∫ τ : ℂ, ((‖ell κ u τ‖ ^ 2 : ℝ) : ℂ) * yPow (-2) τ := by
    have h4 := congrArg conj h1
    rw [← integral_conj, ← integral_conj] at h4
    have hy : ∀ a τ, conj (yPow a τ) = yPow a τ := fun a τ => conj_ofReal _
    simp only [map_mul, conj_ofReal, conj_conj, hy] at h4
    rw [h4]
    exact integral_congr_ae (.of_forall fun τ => by simp only; ring)
  have cy : ∀ a, ContinuousOn (yPow a) upperHalfPlaneSet := fun a =>
    (contDiffOn_yPow a 1).continuousOn
  have hed : ∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℝ (ell κ u) τ := fun τ hτ =>
    (he.differentiableOn one_ne_zero).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)
  have cstar : ContinuousOn (ellStar κ (ell κ u)) upperHalfPlaneSet := by
    refine ContinuousOn.congr
      (f := fun w => (1 - κ / 2) * ell κ u w + -2 * I * (yPow 1 w * dtau (ell κ u) w)) ?_
      fun τ hτ => ellStar_eq κ hτ (hed τ hτ)
    exact (continuousOn_const.mul he.continuousOn).add
      (continuousOn_const.mul ((cy 1).mul (continuousOn_dbar he).2))
  have cu : ContinuousOn (fun w => conj (u w)) upperHalfPlaneSet :=
    continuous_conj.comp_continuousOn hu.continuousOn
  have i1 : Integrable fun τ => ((‖u τ‖ ^ 2 : ℝ) : ℂ) * yPow (-2) τ := by
    refine integrable_of_support hc hs ?_ fun τ hτ => by rw [h0 τ hτ]; simp
    exact (continuous_ofReal.comp_continuousOn (hu.continuousOn.norm.pow 2)).mul (cy _)
  have i2 : Integrable fun τ => ellStar κ (ell κ u) τ * conj (u τ) * yPow (-2) τ :=
    integrable_of_support hc hs ((cstar.mul cu).mul (cy _)) fun τ hτ => by rw [h0 τ hτ]; simp
  rw [← h3, ← integral_const_mul, ← integral_add (i1.const_mul _) i2]
  refine integral_congr_ae (.of_forall fun τ => ?_)
  simp only
  by_cases hτ : τ ∈ tsupport u
  · have hτ' : 0 < τ.im := hs hτ
    rw [unitaryLap_eq κ hτ' (hu.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hτ')), ← h2]
    ring
  · rw [h0 τ hτ]; simp

end TwoApparatuses
