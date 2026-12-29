/-
Section 6.8 of "Exactly Three Channels Generate F₄-Equivariant Pair Transport": Lemma 6.16 (the
mixed bilinear 2-jet of an equivariant, unit-normalized map) and Lemma 6.18 (finite orderings first
separate at bidegree (2, 2)).

Both statements are local. Lemma 6.16 is stated in charts: a neighbourhood of the point `o` of the
manifold is an open part of a normed space `E`, and a neighbourhood of the unit of the group is an
open part of a normed space `F` with the unit at `c`. The independence of the charts is part of the
statement: the curves are arbitrary, which covers every chart of the manifold, and composing with
any map `ψ` that is differentiable at `c` changes the jet by the linear map `ψ'(c)`.

Lemma 6.18 is stated for the exponential series of a complete normed real algebra, which covers
every linear Lie group, in particular `Str₊(J)` and `SL(V)`. The logarithm is the local inverse of
`exp` at `0`.
-/
import AlbertEdgeTransport.Calculus

namespace AlbertEdgeTransport

open Asymptotics Filter Topology
open NormedSpace (exp)
open AlbertPairChannels (mix pow_mul_isBigO)

/-! ### Lemma 6.16 -/

section jet

variable {E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- The mixed bilinear jet `(w₁, w₂) ↦ D²Φ(o, o)((w₁, 0), (0, w₂))`. -/
noncomputable def jet11 (Φ : E × E → F) (o : E) : E →L[ℝ] E →L[ℝ] F :=
  (fderiv ℝ (fderiv ℝ Φ) (o, o)).bilinearComp (ContinuousLinearMap.inl ℝ E E)
    (ContinuousLinearMap.inr ℝ E E)

lemma jet11_apply (Φ : E × E → F) (o w₁ w₂ : E) :
    jet11 Φ o w₁ w₂ = fderiv ℝ (fderiv ℝ Φ) (o, o) (w₁, 0) (0, w₂) := rfl

variable {Φ : E × E → F} {o : E} {c : F}

lemma hasDerivAt_inner (hΦ : ContDiffAt ℝ 2 Φ (o, o)) {γ₁ γ₂ : ℝ → E} {w₁ w₂ : E} (h1 : γ₁ 0 = o)
    (h2 : γ₂ 0 = o) (d1 : HasDerivAt γ₁ w₁ 0) (d2 : HasDerivAt γ₂ w₂ 0) :
    (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun t => Φ (γ₁ s, γ₂ t)) (fderiv ℝ Φ (γ₁ s, o) (0, w₂)) 0) ∧
    HasDerivAt (fun s => fderiv ℝ Φ (γ₁ s, o) (0, w₂)) (jet11 Φ o w₁ w₂) 0 := by
  have t1 : Tendsto (fun s : ℝ => (γ₁ s, o)) (𝓝 0) (𝓝 (o, o)) := by
    have := (d1.continuousAt.tendsto).prodMk_nhds (tendsto_const_nhds (x := o) (f := 𝓝 (0 : ℝ)))
    rwa [h1] at this
  constructor
  · have h3 : ∀ᶠ p in 𝓝 (o, o), DifferentiableAt ℝ Φ p :=
      (hΦ.eventually (by norm_num)).mono fun p hp => hp.differentiableAt (by norm_num)
    filter_upwards [t1.eventually h3] with s hs
    have h4 : HasDerivAt (fun t : ℝ => (γ₁ s, γ₂ t)) ((0 : E), w₂) 0 :=
      (hasDerivAt_const _ _).prodMk d2
    have h5 : HasFDerivAt Φ (fderiv ℝ Φ (γ₁ s, o)) (γ₁ s, γ₂ 0) := by
      rw [h2]; exact hs.hasFDerivAt
    exact h5.comp_hasDerivAt (0 : ℝ) h4
  · have h3 : DifferentiableAt ℝ (fderiv ℝ Φ) (o, o) :=
      (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h4 : HasDerivAt (fun s : ℝ => (γ₁ s, o)) (w₁, (0 : E)) 0 :=
      d1.prodMk (hasDerivAt_const _ _)
    have h5 : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (o, o)) (γ₁ 0, o) := by
      rw [h1]; exact h3.hasFDerivAt
    have h6 := (h5.comp_hasDerivAt (0 : ℝ) h4).clm_apply (hasDerivAt_const (0 : ℝ) ((0 : E), w₂))
    refine h6.congr_deriv ?_
    rw [map_zero, add_zero, jet11_apply]

/-- The mixed derivative along two curves depends only on their velocities, and in another chart
`ψ` of the target it is the image under `ψ'(c)`. The unit normalization `Φ(x, o) = c` is what makes
this correct for a chart that is not linear. -/
theorem jet11_curves (hΦ : ContDiffAt ℝ 2 Φ (o, o)) (hu : ∀ᶠ x in 𝓝 o, Φ (x, o) = c)
    {γ₁ γ₂ : ℝ → E} {w₁ w₂ : E} (h1 : γ₁ 0 = o) (h2 : γ₂ 0 = o) (d1 : HasDerivAt γ₁ w₁ 0)
    (d2 : HasDerivAt γ₂ w₂ 0) {ψ : F → F'} {ψ' : F →L[ℝ] F'} (hψ : HasFDerivAt ψ ψ' c) :
    mix (fun p => ψ (Φ (γ₁ p.1, γ₂ p.2))) = ψ' (jet11 Φ o w₁ w₂) := by
  obtain ⟨h3, h4⟩ := hasDerivAt_inner hΦ h1 h2 d1 d2
  have t1 : Tendsto γ₁ (𝓝 0) (𝓝 o) := by have := d1.continuousAt.tendsto; rwa [h1] at this
  have h5 : ∀ᶠ s in 𝓝 (0 : ℝ), deriv (fun t => ψ (Φ (γ₁ s, γ₂ t))) 0 =
      ψ' (fderiv ℝ Φ (γ₁ s, o) (0, w₂)) := by
    filter_upwards [h3, t1.eventually hu] with s hs hs'
    have h6 : HasFDerivAt ψ ψ' (Φ (γ₁ s, γ₂ 0)) := by rw [h2, hs']; exact hψ
    exact (h6.comp_hasDerivAt (0 : ℝ) hs).deriv
  rw [mix, EventuallyEq.deriv_eq h5]
  exact (ψ'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4).deriv

/-- **Lemma 6.16**, in charts. Let `Φ` be twice continuously differentiable near `(o, o)`,
for example analytic, with `Φ(o, y) = Φ(x, o) = c`, and let every `g` in `K` act on `E` near `o` by
`a g`, which fixes `o`, and on `F` near `c` by `α g`, so that `Φ(g x, g y) = α_g Φ(x, y)`. Then

* the first derivative of `Φ` at `(o, o)` vanishes, because `Φ` is constant on the two slices (the
  hypotheses `hl` and `hr`);
* the mixed derivative along two curves through `o` is a bilinear function of the two velocities,
  it does not depend on anything else of the curves, and it changes by `ψ'(c)` in another chart `ψ`
  of the target;
* it is equivariant: `j(g_* w₁, g_* w₂) = (α_g)_* j(w₁, w₂)`.

The compactness of `K`, which the paper assumes, is not needed. -/
theorem mixed_two_jet {K : Type*} (hΦ : ContDiffAt ℝ 2 Φ (o, o))
    (hl : ∀ᶠ y in 𝓝 o, Φ (o, y) = c) (hr : ∀ᶠ x in 𝓝 o, Φ (x, o) = c)
    {a : K → E → E} {a' : K → E →L[ℝ] E} (ha : ∀ g, a g o = o)
    (ha' : ∀ g, HasFDerivAt (a g) (a' g) o) {α : K → F → F} {α' : K → F →L[ℝ] F}
    (hα : ∀ g, HasFDerivAt (α g) (α' g) c)
    (he : ∀ g, ∀ᶠ p in 𝓝 (o, o), Φ (a g p.1, a g p.2) = α g (Φ p)) :
    fderiv ℝ Φ (o, o) = 0 ∧
    (∀ (γ₁ γ₂ : ℝ → E) (w₁ w₂ : E), γ₁ 0 = o → γ₂ 0 = o → HasDerivAt γ₁ w₁ 0 →
      HasDerivAt γ₂ w₂ 0 → mix (fun p => Φ (γ₁ p.1, γ₂ p.2)) = jet11 Φ o w₁ w₂ ∧
      ∀ (ψ : F → F) (ψ' : F →L[ℝ] F), HasFDerivAt ψ ψ' c →
        mix (fun p => ψ (Φ (γ₁ p.1, γ₂ p.2))) = ψ' (jet11 Φ o w₁ w₂)) ∧
    ∀ g w₁ w₂, jet11 Φ o (a' g w₁) (a' g w₂) = α' g (jet11 Φ o w₁ w₂) := by
  refine ⟨?_, fun γ₁ γ₂ w₁ w₂ h1 h2 d1 d2 => ⟨?_, fun ψ ψ' hψ => ?_⟩, fun g w₁ w₂ => ?_⟩
  · have hd := (hΦ.differentiableAt (by norm_num)).hasFDerivAt
    ext w
    · have h3 : HasFDerivAt (fun x : E => (x, o)) (ContinuousLinearMap.inl ℝ E E) o :=
        (hasFDerivAt_id o).prodMk (hasFDerivAt_const o o)
      have h4 := (HasFDerivAt.comp (f := fun x : E => (x, o)) o hd h3).unique
        ((hasFDerivAt_const c o).congr_of_eventuallyEq (hr.mono fun x hx => hx))
      exact DFunLike.congr_fun h4 w
    · have h3 : HasFDerivAt (fun x : E => (o, x)) (ContinuousLinearMap.inr ℝ E E) o :=
        (hasFDerivAt_const o o).prodMk (hasFDerivAt_id o)
      have h4 := (HasFDerivAt.comp (f := fun x : E => (o, x)) o hd h3).unique
        ((hasFDerivAt_const c o).congr_of_eventuallyEq (hl.mono fun x hx => hx))
      exact DFunLike.congr_fun h4 w
  · exact jet11_curves hΦ hr h1 h2 d1 d2 (hasFDerivAt_id c)
  · exact jet11_curves hΦ hr h1 h2 d1 d2 hψ
  · have l0 : ∀ w : E, (fun s : ℝ => o + s • w) 0 = o := fun w => by simp
    have ld : ∀ w : E, HasDerivAt (fun s : ℝ => o + s • w) w 0 := fun w => by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add o
    have k0 : ∀ w : E, (fun s : ℝ => a g (o + s • w)) 0 = o := fun w => by simp [ha]
    have kd : ∀ w : E, HasDerivAt (fun s : ℝ => a g (o + s • w)) (a' g w) 0 := fun w => by
      have h : HasFDerivAt (a g) (a' g) (o + (0 : ℝ) • w) := by
        rw [zero_smul, add_zero]; exact ha' g
      exact h.comp_hasDerivAt (0 : ℝ) (ld w)
    have h1 := jet11_curves hΦ hr (k0 w₁) (k0 w₂) (kd w₁) (kd w₂) (hasFDerivAt_id c)
    have h2 := jet11_curves hΦ hr (l0 w₁) (l0 w₂) (ld w₁) (ld w₂) (hα g)
    rw [← h2]
    refine h1.symm.trans (AlbertPairChannels.mix_congr ?_)
    have t : Tendsto (fun p : ℝ × ℝ => (o + p.1 • w₁, o + p.2 • w₂)) (𝓝 0) (𝓝 (o, o)) := by
      have : Continuous fun p : ℝ × ℝ => (o + p.1 • w₁, o + p.2 • w₂) := by fun_prop
      simpa using this.tendsto 0
    exact (t.eventually (he g)).mono fun p hp => hp

end jet

/-! ### Lemma 6.18 -/

section ordering

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- **Lemma 6.18.** Let `X(s, t)`, `Y(s, t)` be analytic near the origin and zero on both axes, with
mixed derivatives `X₁₁`, `Y₁₁`. Then near the origin `log (e^X e^Y)` and `log (e^Y e^X)` are
defined, `log (e^X e^Y) - log (e^Y e^X) = s² t² [X₁₁, Y₁₁] + O(5)`, and both logarithms have the
expansion `s t (X₁₁ + Y₁₁) + O(3)` and agree up to `O(4)`. -/
theorem ordering {X Y : ℝ × ℝ → 𝔸} (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0)
    (hX1 : ∀ᶠ s in 𝓝 (0 : ℝ), X (s, 0) = 0) (hX2 : ∀ᶠ t in 𝓝 (0 : ℝ), X (0, t) = 0)
    (hY1 : ∀ᶠ s in 𝓝 (0 : ℝ), Y (s, 0) = 0) (hY2 : ∀ᶠ t in 𝓝 (0 : ℝ), Y (0, t) = 0) :
    (∀ᶠ p in 𝓝 0, exp (logOne (exp (X p) * exp (Y p))) = exp (X p) * exp (Y p) ∧
      exp (logOne (exp (Y p) * exp (X p))) = exp (Y p) * exp (X p)) ∧
    ((fun p : ℝ × ℝ => logOne (exp (X p) * exp (Y p)) - logOne (exp (Y p) * exp (X p)) -
      (p.1 ^ 2 * p.2 ^ 2) • (mix X * mix Y - mix Y * mix X)) =O[𝓝 0] fun p => ‖p‖ ^ 5) ∧
    ((fun p : ℝ × ℝ => logOne (exp (X p) * exp (Y p)) - logOne (exp (Y p) * exp (X p))) =O[𝓝 0]
      fun p => ‖p‖ ^ 4) ∧
    Jet11 (fun p => logOne (exp (X p) * exp (Y p))) 0 (mix X + mix Y) ∧
    Jet11 (fun p => logOne (exp (Y p) * exp (X p))) 0 (mix X + mix Y) ∧
    mix (fun p => logOne (exp (X p) * exp (Y p))) = mix X + mix Y ∧
    mix (fun p => logOne (exp (Y p) * exp (X p))) = mix X + mix Y := by
  have jX := jet_of_axes hX hX1 hX2
  have jY := jet_of_axes hY hY1 hY2
  have oX : X =O[𝓝 0] fun p => ‖p‖ ^ 2 := by simpa using jX.sub_isBigO
  have oY : Y =O[𝓝 0] fun p => ‖p‖ ^ 2 := by simpa using jY.sub_isBigO
  have eX : Jet11 (fun p => exp (X p)) 1 (mix X) := jX.exp
  have eY : Jet11 (fun p => exp (Y p)) 1 (mix Y) := jY.exp
  have j1 : Jet11 (fun p => exp (X p) * exp (Y p)) 1 (mix X + mix Y) := by
    have h := eX.mul eY
    rwa [one_mul, one_mul, mul_one, add_comm] at h
  have j2 : Jet11 (fun p => exp (Y p) * exp (X p)) 1 (mix X + mix Y) := by
    have h := eY.mul eX
    rwa [one_mul, one_mul, mul_one] at h
  have l1 := j1.logOne
  have l2 := j2.logOne
  have tt : ∀ {f : ℝ × ℝ → 𝔸} {w : 𝔸}, Jet11 f 1 w → Tendsto f (𝓝 0) (𝓝 1) := fun h => by
    simpa using (tendsto_of_order two_ne_zero h.sub_isBigO).add_const 1
  have X0 : X 0 = 0 := hX1.self_of_nhds
  have Y0 : Y 0 = 0 := hY1.self_of_nhds
  have an : ∀ {X Y : ℝ × ℝ → 𝔸}, AnalyticAt ℝ X 0 → AnalyticAt ℝ Y 0 → X 0 = 0 → Y 0 = 0 →
      AnalyticAt ℝ (fun p => logOne (exp (X p) * exp (Y p))) 0 := by
    intro X Y hX hY X0 Y0
    have h1 : AnalyticAt ℝ (fun p => exp (X p) * exp (Y p)) 0 :=
      ((NormedSpace.exp_analytic (𝕂 := ℝ) _).comp hX).mul
        ((NormedSpace.exp_analytic (𝕂 := ℝ) _).comp hY)
    refine AnalyticAt.comp ?_ h1
    rw [X0, Y0, NormedSpace.exp_zero, one_mul]
    exact logOne_analytic
  -- the commutator of the two arguments
  have cm : (fun p : ℝ × ℝ => (X p * Y p - Y p * X p) -
      (p.1 ^ 2 * p.2 ^ 2) • (mix X * mix Y - mix Y * mix X)) =O[𝓝 0] fun p => ‖p‖ ^ 5 := by
    have key : ∀ {X Y : ℝ × ℝ → 𝔸} {w z : 𝔸}, Jet11 X 0 w → Jet11 Y 0 z →
        (fun p : ℝ × ℝ => X p * Y p - (p.1 ^ 2 * p.2 ^ 2) • (w * z)) =O[𝓝 0]
          fun p => ‖p‖ ^ 5 := by
      intro X Y w z hX hY
      have oY : Y =O[𝓝 0] fun p => ‖p‖ ^ 2 := by simpa using hY.sub_isBigO
      refine ((pow_mul_isBigO (k := 5) (by norm_num) hX oY).add
        (pow_mul_isBigO (k := 5) (by norm_num) (st_isBigO w) hY)).congr_left fun p => ?_
      simp only [sub_zero, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [show p.1 ^ 2 * p.2 ^ 2 = p.1 * p.2 * (p.1 * p.2) by ring]
      abel
    refine ((key jX jY).sub (key jY jX)).congr_left fun p => ?_
    rw [smul_sub]
    abel
  have main : (fun p : ℝ × ℝ => logOne (exp (X p) * exp (Y p)) - logOne (exp (Y p) * exp (X p)) -
      (p.1 ^ 2 * p.2 ^ 2) • (mix X * mix Y - mix Y * mix X)) =O[𝓝 0] fun p => ‖p‖ ^ 5 := by
    have b1 := (log_exp_mul_exp two_ne_zero oX oY).trans (pow_mono_isBigO (by norm_num : 5 ≤ 3 * 2))
    have b2 := (log_exp_mul_exp two_ne_zero oY oX).trans (pow_mono_isBigO (by norm_num : 5 ≤ 3 * 2))
    refine ((b1.sub b2).add cm).congr_left fun p => ?_
    module
  refine ⟨?_, main, ?_, l1, l2, l1.mix_eq (an hX hY X0 Y0), l2.mix_eq (an hY hX Y0 X0)⟩
  · filter_upwards [(tt j1).eventually exp_logOne, (tt j2).eventually exp_logOne] with p h1 h2
    exact ⟨h1, h2⟩
  · have h4 : (fun p : ℝ × ℝ => (p.1 ^ 2 * p.2 ^ 2) • (mix X * mix Y - mix Y * mix X)) =O[𝓝 0]
        fun p => ‖p‖ ^ 4 := by
      refine (pow_mul_isBigO (k := 4) (by norm_num) (st_isBigO (1 : 𝔸))
        (st_isBigO (mix X * mix Y - mix Y * mix X))).congr_left fun p => ?_
      simp only [smul_mul_assoc, one_mul, smul_smul]
      congr 1; ring
    refine ((main.trans (pow_mono_isBigO (by norm_num : 4 ≤ 5))).add h4).congr_left fun p => ?_
    abel

end ordering

end AlbertEdgeTransport
