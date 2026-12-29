/-
"The Substrate" (paper 06 of the shadow series), Section 3.2: the action of `𝔰𝔩(2, ℝ)` on
functions of weight `k`, and the formula `𝒞 = -2 Δ_k + k(k-2)/2`.

* For `X` in `𝔰𝔩(2, ℝ)` the derivative of `f|_k g(t)` at `t = 0`, along a curve `g(t)` through the
  identity with velocity `X`, is a first-order differential operator `lieDer k X`.
* On the smooth functions on the upper half-plane the operators `-lieDer k X` are a representation
  of the Lie algebra. It is the derivative of the left action `f ↦ f|_k g⁻¹`, and it extends to the
  enveloping algebra.
* In this representation the Casimir element is `-2 Δ_k + k(k-2)/2`. The sign does not matter,
  since `𝒞` is of degree two. So `Δ_k` commutes with the action of the Lie algebra because `𝒞` is
  central, as in the paper's proof of Proposition 3.1.
* The operators `lieDer k X` themselves do not commute with the group (`lieDer_not_equivariant`).
-/
import Substrate.Casimir
import Substrate.Laplacian

namespace Substrate

open Complex Set Filter Topology ComplexConjugate MatrixGroups ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The derivative of the action -/

/-- The vector field of `X = (a, b; c, -a)` on the half-plane, `b + 2aτ - cτ²`. -/
noncomputable def field (X : Sl2) (τ : ℂ) : ℂ := X.1 0 1 + 2 * X.1 0 0 * τ - X.1 1 0 * τ ^ 2

/-- The derivative of `cτ + d` in the direction of `X = (a, b; c, -a)`, `cτ - a`. -/
noncomputable def weight (X : Sl2) (τ : ℂ) : ℂ := X.1 1 0 * τ - X.1 0 0

/-- The derivative of the weight-`k` action in the direction of `X`: a derivative along the vector
field of `X` and a term with `k`. -/
noncomputable def lieDer (k : ℝ) (X : Sl2) (f : ℂ → ℂ) (τ : ℂ) : ℂ :=
  fderiv ℝ f τ (field X τ) - k * weight X τ * f τ

/-- **Section 3.2.** Let `g(t)` be a curve in `SL(2, ℝ)` with `g(0) = 1` and `g'(0) = X`, for
example `g(t) = exp(tX)`; see `hasDerivAt_slash_exp`. Then `d/dt (f|_k g(t))(τ) = lieDer k X f τ` at
`t = 0`. -/
theorem hasDerivAt_slash (k : ℝ) (X : Sl2) {g : ℝ → SL(2, ℝ)} (h0 : g 0 = 1)
    (hg : ∀ i j, HasDerivAt (fun t => g t i j) (X.1 i j) 0) {f : ℂ → ℂ} {τ : ℂ}
    (hf : DifferentiableAt ℝ f τ) :
    HasDerivAt (fun t => slash k (g t) f τ) (lieDer k X f τ) 0 := by
  have hX : X.1 1 1 = -X.1 0 0 := by conv_lhs => rw [Sl2.eq_mk X]; simp [Sl2.mk]
  have h1 : HasDerivAt (fun t => cocycle (g t) τ) (weight X τ) 0 := by
    refine (((hg 1 0).ofReal_comp.mul_const τ).add (hg 1 1).ofReal_comp).congr_deriv ?_
    rw [hX, weight]; push_cast; ring
  have h2 : HasDerivAt (fun t => (g t 0 0 * τ + g t 0 1 : ℂ)) (X.1 0 0 * τ + X.1 0 1) 0 :=
    ((hg 0 0).ofReal_comp.mul_const τ).add (hg 0 1).ofReal_comp
  have c0 : cocycle (g 0) τ = 1 := by simp [cocycle, h0]
  have m0 : moebius (g 0) τ = τ := by
    rw [moebius, c0, h0]; simp
  have h3 : HasDerivAt (fun t => moebius (g t) τ) (field X τ) 0 := by
    refine (h2.div h1 (by rw [c0]; exact one_ne_zero)).congr_deriv ?_
    rw [c0, h0, field, weight]
    simp; ring
  have h4 : HasDerivAt (fun t => cocycle (g t) τ ^ (-(k : ℂ))) (-k * weight X τ) 0 := by
    have h5 : HasDerivAt (fun z : ℂ => z ^ (-(k : ℂ))) (-k : ℂ) (cocycle (g 0) τ) := by
      rw [c0]
      simpa using (hasDerivAt_id (1 : ℂ)).cpow_const (c := -(k : ℂ)) (by simp)
    exact h5.comp 0 h1
  have h5 : HasDerivAt (fun t => f (moebius (g t) τ)) (fderiv ℝ f τ (field X τ)) 0 := by
    have h6 : HasFDerivAt f (fderiv ℝ f τ) (moebius (g 0) τ) := by rw [m0]; exact hf.hasFDerivAt
    exact h6.comp_hasDerivAt 0 h3
  refine (h4.mul h5).congr_deriv ?_
  rw [lieDer, c0, m0, one_cpow]
  ring

/-- `lieDer k X f = w ∂f + w̄ ∂̄f - k (cτ - a) f`, where `w` is the vector field of `X`. -/
lemma lieDer_eq (k : ℝ) (X : Sl2) {f : ℂ → ℂ} {τ : ℂ} (hf : DifferentiableAt ℝ f τ) :
    lieDer k X f τ = wd f τ * field X τ + wdb f τ * conj (field X τ) - k * weight X τ * f τ := by
  rw [lieDer, HasFDerivAt.fderiv (HasW.of_differentiableAt hf), W_apply]

lemma hasDerivAt_field (X : Sl2) (τ : ℂ) :
    HasDerivAt (field X) (2 * X.1 0 0 - 2 * X.1 1 0 * τ) τ := by
  refine ((((hasDerivAt_id τ).const_mul (2 * X.1 0 0 : ℂ)).const_add (X.1 0 1 : ℂ)).sub
    (((hasDerivAt_id τ).pow 2).const_mul (X.1 1 0 : ℂ))).congr_deriv ?_
  simp; ring

lemma hasDerivAt_weight (X : Sl2) (τ : ℂ) : HasDerivAt (weight X) (X.1 1 0) τ :=
  (((hasDerivAt_id τ).const_mul (X.1 1 0 : ℂ)).sub_const _).congr_deriv (mul_one _)

/-- Two derivatives, one after the other. -/
lemma lieDer_lieDer (k : ℝ) (X Y : Sl2) {f : ℂ → ℂ} {τ : ℂ} (hf : ContDiffAt ℝ 2 f τ) :
    lieDer k X (lieDer k Y f) τ =
      (wd (wd f) τ * field Y τ + wd f τ * (2 * Y.1 0 0 - 2 * Y.1 1 0 * τ) +
        wd (wdb f) τ * conj (field Y τ) - k * (Y.1 1 0 * f τ + weight Y τ * wd f τ)) *
          field X τ +
      (wd (wdb f) τ * field Y τ + wdb (wdb f) τ * conj (field Y τ) +
        wdb f τ * conj (2 * Y.1 0 0 - 2 * Y.1 1 0 * τ) - k * (weight Y τ * wdb f τ)) *
          conj (field X τ) -
      k * weight X τ * (wd f τ * field Y τ + wdb f τ * conj (field Y τ) -
        k * weight Y τ * f τ) := by
  have h1 : lieDer k Y f =ᶠ[𝓝 τ] fun z => (wd f z * field Y z + wdb f z * conj (field Y z)) +
      (-k * weight Y z) * f z :=
    (hf.eventually (by simp)).mono fun z hz => by
      rw [lieDer_eq k Y (hz.differentiableAt (by norm_num))]; ring
  have h2 := (((hasW_wd hf).mul (HasW.of_hasDerivAt (hasDerivAt_field Y τ))).add
    ((hasW_wdb hf).mul (HasW.conj_of_hasDerivAt (hasDerivAt_field Y τ)))).add
    ((HasW.of_hasDerivAt ((hasDerivAt_weight Y τ).const_mul (-k : ℂ))).mul (hasW_self hf))
  have h3 := h2.congr h1
  rw [lieDer, HasFDerivAt.fderiv h3, W_apply, h1.self_of_nhds, ← wd_wdb_comm hf]
  ring

/-- `[lieDer X, lieDer Y] = -lieDer [X, Y]`. -/
lemma lieDer_lie (k : ℝ) (X Y : Sl2) {f : ℂ → ℂ} {τ : ℂ} (hf : ContDiffAt ℝ 2 f τ) :
    lieDer k X (lieDer k Y f) τ - lieDer k Y (lieDer k X f) τ = -lieDer k ⁅X, Y⁆ f τ := by
  rw [lieDer_lieDer k X Y hf, lieDer_lieDer k Y X hf,
    lieDer_eq k _ (hf.differentiableAt (by norm_num))]
  have hX : X.1 1 1 = -X.1 0 0 := by conv_lhs => rw [Sl2.eq_mk X]; simp [Sl2.mk]
  have hY : Y.1 1 1 = -Y.1 0 0 := by conv_lhs => rw [Sl2.eq_mk Y]; simp [Sl2.mk]
  simp only [field, weight, LieAlgebra.SpecialLinear.sl_bracket, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_two, hX, hY, map_add, map_sub, map_mul, map_pow, map_ofNat,
    conj_ofReal, ofReal_sub, ofReal_add, ofReal_mul, ofReal_neg, map_neg]
  ring

/-- **`𝒞 = -2 Δ_k + k(k-2)/2`**, for functions with two continuous derivatives: the operators of
`H`, `E` and `F` satisfy `½ H² + E F + F E = -2 Δ_k + k(k-2)/2` at every point of the
half-plane. -/
theorem casimir_descent (k : ℝ) {f : ℂ → ℂ} {τ : ℂ} (hf : ContDiffAt ℝ 2 f τ) :
    1 / 2 * lieDer k Sl2.H (lieDer k Sl2.H f) τ + lieDer k Sl2.E (lieDer k Sl2.F f) τ +
      lieDer k Sl2.F (lieDer k Sl2.E f) τ = -2 * lap k f τ + k * (k - 2) / 2 * f τ := by
  rw [lieDer_lieDer k _ _ hf, lieDer_lieDer k _ _ hf, lieDer_lieDer k _ _ hf, lap_eq k hf]
  have h1 : (τ.im : ℂ) = -I * (τ - conj τ) / 2 := by
    rw [sub_conj]; push_cast; linear_combination (τ.im : ℂ) * I_sq
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  simp only [field, weight, Sl2.H, Sl2.E, Sl2.F, Sl2.mk, h1, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_one, ofReal_zero, map_add, map_sub, map_mul,
    map_pow, map_one, map_zero, h2]
  ring_nf
  simp only [I_sq]
  ring

/-- (F1) in Section 2.4 says that any operator on functions over the half-plane that arises from the
centre of the enveloping algebra commutes with the action of `SL(2, ℝ)`. The centre is needed: the
operator of `E`, which is `∂/∂x`, comes from the translations `τ ↦ τ + b`, and it does not commute
with the dilation `τ ↦ 4τ`. The paper uses (F1) for `Δ_k` only. -/
theorem lieDer_not_equivariant (k : ℝ) : (∀ f τ, lieDer k Sl2.E f τ = dx f τ) ∧
    ∃ (g : SL(2, ℝ)) (f : ℂ → ℂ), ContDiff ℝ ∞ f ∧ ∀ τ ∈ halfPlane,
      lieDer k Sl2.E (slash k g f) τ ≠ slash k g (lieDer k Sl2.E f) τ := by
  have h0 : ∀ f τ, lieDer k Sl2.E f τ = dx f τ := fun f τ => by
    simp [lieDer, field, weight, Sl2.E, Sl2.mk, dx]
  refine ⟨h0, ⟨!![2, 0; 0, 2⁻¹], by simp⟩, fun τ => τ, contDiff_id, fun τ _ => ?_⟩
  set g : SL(2, ℝ) := ⟨!![2, 0; 0, 2⁻¹], by simp⟩ with hg
  have h1 : ∀ z, cocycle g z = 2⁻¹ := fun z => by simp [cocycle, hg]
  have h2 : ∀ z, moebius g z = 4 * z := fun z => by
    rw [moebius, h1]; simp [hg]; ring
  set c : ℂ := (2⁻¹ : ℂ) ^ (-(k : ℂ)) with hc
  have hc0 : c ≠ 0 := by rw [hc, Ne, cpow_eq_zero_iff]; simp
  have h3 : slash k g (fun τ => τ) = fun z => c * (4 * z) := by
    funext z; rw [slash, h1, h2]
  have h4 : ∀ a z : ℂ, dx (fun z => a * z) z = a := fun a z => by
    have h5 : HasDerivAt (fun z : ℂ => a * z) a z := by
      simpa using (hasDerivAt_id z).const_mul a
    rw [dx, h5.complexToReal_fderiv.fderiv]
    simp
  have h5 : dx (fun τ : ℂ => τ) (moebius g τ) = 1 := by
    simpa using h4 1 (moebius g τ)
  rw [h0, h3, slash, h1, ← hc, h0, h5]
  have h6 : (fun z : ℂ => c * (4 * z)) = fun z => (c * 4) * z := by funext z; ring
  rw [h6, h4]
  intro h7
  have h8 := mul_left_cancel₀ hc0 h7
  norm_num at h8

/-! ### The curve `exp(tX)` -/

section exp

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

lemma hasDerivAt_exp_entry (X : Sl2) (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X.1) i j)
      ((X.1 * NormedSpace.exp (t • X.1)) i j) t :=
  ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' X.1 t)

/-- `det exp(tX) = 1` for `X` of trace zero. -/
lemma det_exp_eq_one (X : Sl2) (t : ℝ) : (NormedSpace.exp (t • X.1)).det = 1 := by
  have hX : X.1 1 1 = -X.1 0 0 := by conv_lhs => rw [Sl2.eq_mk X]; simp [Sl2.mk]
  have h1 : ∀ s, HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • X.1)).det) 0 s := fun s => by
    simp only [Matrix.det_fin_two]
    refine (((hasDerivAt_exp_entry X s 0 0).mul (hasDerivAt_exp_entry X s 1 1)).sub
      ((hasDerivAt_exp_entry X s 0 1).mul (hasDerivAt_exp_entry X s 1 0))).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hX]
    ring
  have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
    (fun s => (h1 s).deriv) t 0
  rw [h2, zero_smul, NormedSpace.exp_zero, Matrix.det_one]

/-- The one-parameter group `exp(tX)` in `SL(2, ℝ)`. -/
noncomputable def expCurve (X : Sl2) (t : ℝ) : SL(2, ℝ) :=
  ⟨NormedSpace.exp (t • X.1), det_exp_eq_one X t⟩

end exp

/-- The derivative of `f|_k exp(tX)` at `t = 0` is `lieDer k X f`. -/
theorem hasDerivAt_slash_exp (k : ℝ) (X : Sl2) {f : ℂ → ℂ} {τ : ℂ}
    (hf : DifferentiableAt ℝ f τ) :
    HasDerivAt (fun t => slash k (expCurve X t) f τ) (lieDer k X f τ) 0 := by
  refine hasDerivAt_slash k X (Subtype.ext ?_) (fun i j => ?_) hf
  · simp [expCurve]
  · exact (hasDerivAt_exp_entry X 0 i j).congr_deriv (by simp)

/-! ### The representation on smooth functions -/

/-- The smooth functions on the upper half-plane, written as functions on `ℂ` that are zero outside
the half-plane. -/
def Smooth : Submodule ℝ (ℂ → ℂ) where
  carrier := {f | ContDiffOn ℝ ∞ f halfPlane ∧ ∀ τ, τ ∉ halfPlane → f τ = 0}
  add_mem' hf hg := ⟨hf.1.add hg.1, fun τ h => by rw [Pi.add_apply, hf.2 τ h, hg.2 τ h, add_zero]⟩
  zero_mem' := ⟨contDiffOn_const, fun _ _ => rfl⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, fun τ h => by rw [Pi.smul_apply, hf.2 τ h, smul_zero]⟩

lemma Smooth.contDiffAt (f : Smooth) {τ : ℂ} (hτ : τ ∈ halfPlane) : ContDiffAt ℝ ∞ f.1 τ :=
  f.2.1.contDiffAt (isOpen_halfPlane.mem_nhds hτ)

lemma Smooth.contDiffAt_two (f : Smooth) {τ : ℂ} (hτ : τ ∈ halfPlane) : ContDiffAt ℝ 2 f.1 τ :=
  contDiffAt_infty.1 (Smooth.contDiffAt f hτ) 2

lemma Smooth.ext_on {f g : Smooth} (h : ∀ τ ∈ halfPlane, f.1 τ = g.1 τ) : f = g := by
  refine Subtype.ext (funext fun τ => ?_)
  by_cases hτ : τ ∈ halfPlane
  · exact h τ hτ
  · rw [f.2.2 τ hτ, g.2.2 τ hτ]

lemma contDiffOn_lieDer (k : ℝ) (X : Sl2) {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f halfPlane) :
    ContDiffOn ℝ ∞ (lieDer k X f) halfPlane := by
  have h1 : ContDiffOn ℝ ∞ (field X) halfPlane := ContDiff.contDiffOn (by unfold field; fun_prop)
  have h2 : ContDiffOn ℝ ∞ (weight X) halfPlane := ContDiff.contDiffOn (by unfold weight; fun_prop)
  exact ((hf.fderiv_of_isOpen isOpen_halfPlane (by simp)).clm_apply h1).sub
    ((contDiffOn_const.mul h2).mul hf)

lemma lieDer_add (k : ℝ) (X : Sl2) {f g : ℂ → ℂ} {τ : ℂ} (hf : DifferentiableAt ℝ f τ)
    (hg : DifferentiableAt ℝ g τ) : lieDer k X (f + g) τ = lieDer k X f τ + lieDer k X g τ := by
  rw [lieDer, fderiv_add hf hg, lieDer, lieDer, Pi.add_apply, add_apply]; ring

lemma lieDer_smul (k : ℝ) (X : Sl2) (c : ℝ) {f : ℂ → ℂ} {τ : ℂ} (hf : DifferentiableAt ℝ f τ) :
    lieDer k X (c • f) τ = c • lieDer k X f τ := by
  rw [lieDer, fderiv_const_smul hf, lieDer, Pi.smul_apply, smul_apply, real_smul, real_smul,
    real_smul]
  ring

lemma lieDer_neg (k : ℝ) (X : Sl2) (f : ℂ → ℂ) (τ : ℂ) :
    lieDer k X (-f) τ = -lieDer k X f τ := by
  rw [lieDer, fderiv_neg, lieDer, Pi.neg_apply, neg_apply]; ring

lemma lieDer_congr (k : ℝ) (X : Sl2) {f g : ℂ → ℂ} {τ : ℂ} (h : f =ᶠ[𝓝 τ] g) :
    lieDer k X f τ = lieDer k X g τ := by
  rw [lieDer, h.fderiv_eq, h.self_of_nhds, lieDer]

lemma Smooth.differentiableAt (f : Smooth) {τ : ℂ} (hτ : τ ∈ halfPlane) :
    DifferentiableAt ℝ f.1 τ := (Smooth.contDiffAt_two f hτ).differentiableAt (by norm_num)

/-- `-lieDer k X f` on the half-plane and `0` outside. -/
noncomputable def actFun (k : ℝ) (X : Sl2) (f : ℂ → ℂ) : ℂ → ℂ :=
  halfPlane.indicator fun τ => -lieDer k X f τ

lemma actFun_apply (k : ℝ) (X : Sl2) (f : ℂ → ℂ) {τ : ℂ} (hτ : τ ∈ halfPlane) :
    actFun k X f τ = -lieDer k X f τ := indicator_of_mem hτ _

/-- `ρ(X) f = -lieDer k X f` on the smooth functions. -/
noncomputable def actS (k : ℝ) (X : Sl2) : Module.End ℝ Smooth where
  toFun f := ⟨actFun k X f.1,
    ((contDiffOn_lieDer k X f.2.1).neg).congr fun _ h => actFun_apply k X _ h,
    fun _ h => indicator_of_notMem h _⟩
  map_add' f g := Smooth.ext_on fun τ hτ => by
    change actFun k X (f.1 + g.1) τ = actFun k X f.1 τ + actFun k X g.1 τ
    rw [actFun_apply k X _ hτ, actFun_apply k X _ hτ, actFun_apply k X _ hτ, ← neg_add,
      lieDer_add k X (Smooth.differentiableAt f hτ) (Smooth.differentiableAt g hτ)]
  map_smul' c f := Smooth.ext_on fun τ hτ => by
    change actFun k X (c • f.1) τ = c • actFun k X f.1 τ
    rw [actFun_apply k X _ hτ, actFun_apply k X _ hτ, smul_neg,
      lieDer_smul k X c (Smooth.differentiableAt f hτ)]

lemma actS_apply (k : ℝ) (X : Sl2) (f : Smooth) {τ : ℂ} (hτ : τ ∈ halfPlane) :
    (actS k X f).1 τ = -lieDer k X f.1 τ := actFun_apply k X _ hτ

lemma actS_eventuallyEq (k : ℝ) (X : Sl2) (f : Smooth) {τ : ℂ} (hτ : τ ∈ halfPlane) :
    (actS k X f).1 =ᶠ[𝓝 τ] -lieDer k X f.1 :=
  eventually_of_mem (isOpen_halfPlane.mem_nhds hτ) fun _ hz => actS_apply k X f hz

lemma actS_actS (k : ℝ) (X Y : Sl2) (f : Smooth) {τ : ℂ} (hτ : τ ∈ halfPlane) :
    (actS k X (actS k Y f)).1 τ = lieDer k X (lieDer k Y f.1) τ := by
  rw [actS_apply k X _ hτ, lieDer_congr k X (actS_eventuallyEq k Y f hτ), lieDer_neg, neg_neg]

/-- **Section 3.2.** The representation of `𝔰𝔩(2, ℝ)` on the smooth functions of weight `k` on the
upper half-plane. -/
noncomputable def rho (k : ℝ) : Sl2 →ₗ⁅ℝ⁆ Module.End ℝ Smooth where
  toFun := actS k
  map_add' X Y := LinearMap.ext fun f => Smooth.ext_on fun τ hτ => by
    change _ = (actS k X f).1 τ + (actS k Y f).1 τ
    have h1 : field (X + Y) τ = field X τ + field Y τ := by simp [field]; ring
    have h2 : weight (X + Y) τ = weight X τ + weight Y τ := by simp [weight]; ring
    rw [actS_apply k _ f hτ, actS_apply k _ f hτ, actS_apply k _ f hτ, lieDer, lieDer, lieDer, h1,
      h2, map_add]
    ring
  map_smul' c X := LinearMap.ext fun f => Smooth.ext_on fun τ hτ => by
    change _ = c • (actS k X f).1 τ
    have h1 : field (c • X) τ = c • field X τ := by simp [field]; ring
    have h2 : weight (c • X) τ = c • weight X τ := by simp [weight]; ring
    rw [actS_apply k _ f hτ, actS_apply k _ f hτ, lieDer, lieDer, h1, h2, map_smul, real_smul,
      real_smul, real_smul]
    ring
  map_lie' {X Y} := LinearMap.ext fun f => Smooth.ext_on fun τ hτ => by
    change _ = (actS k X (actS k Y f)).1 τ - (actS k Y (actS k X f)).1 τ
    rw [actS_apply k _ f hτ, actS_actS k X Y f hτ, actS_actS k Y X f hτ,
      lieDer_lie k X Y (Smooth.contDiffAt_two f hτ)]

/-- The representation of the enveloping algebra. -/
noncomputable def rhoU (k : ℝ) : Usl2 →ₐ[ℝ] Module.End ℝ Smooth :=
  UniversalEnvelopingAlgebra.lift ℝ (rho k)

lemma rhoU_inc (k : ℝ) (X : Sl2) : rhoU k (inc X) = actS k X :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℝ (rho k) X

/-- **Section 3.2.** On the smooth functions of weight `k` the Casimir element (6) acts as
`-2 Δ_k + k(k-2)/2`. -/
theorem rhoU_casimir (k : ℝ) (f : Smooth) {τ : ℂ} (hτ : τ ∈ halfPlane) :
    (rhoU k casimir f).1 τ = -2 * lap k f.1 τ + k * (k - 2) / 2 * f.1 τ := by
  rw [← casimir_descent k (Smooth.contDiffAt_two f hτ), casimir, sq, map_add, map_add, map_smul,
    map_mul, map_mul, map_mul, rhoU_inc, rhoU_inc, rhoU_inc]
  change (1 / 2 : ℝ) • (actS k Sl2.H (actS k Sl2.H f)).1 τ +
    (actS k Sl2.E (actS k Sl2.F f)).1 τ + (actS k Sl2.F (actS k Sl2.E f)).1 τ = _
  rw [actS_actS k _ _ f hτ, actS_actS k _ _ f hτ, actS_actS k _ _ f hτ, real_smul]
  push_cast
  ring

lemma lap_congr (k : ℝ) {f g : ℂ → ℂ} {τ : ℂ} (h : f =ᶠ[𝓝 τ] g) : lap k f τ = lap k g τ := by
  have h1 : dx f =ᶠ[𝓝 τ] dx g := h.fderiv.mono fun z hz => by rw [dx, dx, hz]
  have h2 : dy f =ᶠ[𝓝 τ] dy g := h.fderiv.mono fun z hz => by rw [dy, dy, hz]
  rw [lap, lap, dx, h1.fderiv_eq, ← dx, dy, h2.fderiv_eq, ← dy, h1.self_of_nhds, h2.self_of_nhds]

lemma lap_neg (k : ℝ) (f : ℂ → ℂ) (τ : ℂ) : lap k (-f) τ = -lap k f τ := by
  have h1 : ∀ g : ℂ → ℂ, dx (-g) = -dx g := fun g => funext fun z => by
    rw [dx, fderiv_neg]; rfl
  have h2 : ∀ g : ℂ → ℂ, dy (-g) = -dy g := fun g => funext fun z => by
    rw [dy, fderiv_neg]; rfl
  rw [lap, lap, h1, h2, h1, h2]
  simp only [Pi.neg_apply]
  ring

/-- The argument of the paper's proof of Proposition 3.1 for the Lie algebra: since `𝒞` is central,
its image commutes with the image of every `X`, and so does `Δ_k`. -/
theorem lap_comm_lieDer (k : ℝ) (X : Sl2) (f : Smooth) {τ : ℂ} (hτ : τ ∈ halfPlane) :
    lap k (lieDer k X f.1) τ = lieDer k X (lap k f.1) τ := by
  -- `Δ_k` as a map of smooth functions
  let D : Module.End ℝ Smooth := (-1 / 2 : ℝ) • rhoU k casimir + (k * (k - 2) / 4 : ℝ) • 1
  have hD : ∀ (g : Smooth) {z : ℂ}, z ∈ halfPlane → (D g).1 z = lap k g.1 z := fun g z hz => by
    change (-1 / 2 : ℝ) • (rhoU k casimir g).1 z + (k * (k - 2) / 4 : ℝ) • g.1 z = _
    rw [rhoU_casimir k g hz, real_smul, real_smul]
    push_cast
    ring
  have hc : D * actS k X = actS k X * D := by
    have h1 := congrArg (rhoU k) (casimir_central.1 X)
    rw [map_mul, map_mul, rhoU_inc] at h1
    simp only [D, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, one_mul, mul_one]
  have h2 : (D (actS k X f)).1 τ = (actS k X (D f)).1 τ :=
    congrArg (fun T : Module.End ℝ Smooth => (T f).1 τ) hc
  rw [hD _ hτ, actS_apply k X _ hτ, lap_congr k (actS_eventuallyEq k X f hτ), lap_neg,
    lieDer_congr k X (eventually_of_mem (isOpen_halfPlane.mem_nhds hτ) fun z hz => hD f hz)] at h2
  exact neg_injective h2

end Substrate
