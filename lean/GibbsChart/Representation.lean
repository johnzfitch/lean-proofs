/-
"Softmax Beyond the Simplex": representation-valued routing (Proposition 9.12) and orbit kernels
(Proposition 9.17).

`Aut(J)` is a closed subgroup of the invertible operators on `J`. A representation
`ρ : Aut(J) → GL(W)` is called smooth here if near every `g` it is the restriction of a `C^∞` map
defined on a neighbourhood of `g` in the space of all operators; for a closed subgroup this is the
smoothness of `ρ` as a map of Lie groups. The differential `dρ(X)`, `X ∈ Der(J)`, is the derivative
of `t ↦ ρ(exp(tX))` at `0`.
-/
import GibbsChart.Orbit
import GibbsChart.PolarDerivative

namespace GibbsChart

open scoped InnerProductSpace Topology ContDiff
open Finset Filter

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A representation of `Aut(J)` on `W` is smooth if near every element it is the restriction of a
smooth map between operator spaces. -/
def IsSmoothRep (ρ : JAut J →* (W →L[ℝ] W)) : Prop :=
  ∀ g : JAut J, ∃ f : (J →L[ℝ] J) → (W →L[ℝ] W), ContDiffAt ℝ ∞ f g.clm ∧
    ∀ᶠ A in 𝓝 g.clm, ∀ h : JAut J, h.clm = A → ρ h = f A

/-- The differential `dρ(X) = d/dt ρ(exp(tX))` at `t = 0`. -/
noncomputable def dRep (ρ : JAut J →* (W →L[ℝ] W)) (X : Der J) : W →L[ℝ] W :=
  deriv (fun t : ℝ => ρ (expGroup X.2 t)) 0

/-- The infinitesimal stabilizer `{X ∈ Der(J) | dρ(X) v = 0}`. -/
def stabDer (ρ : JAut J →* (W →L[ℝ] W)) (v : W) : Set (Der J) := {X | dRep ρ X v = 0}

lemma JAut.clm_one : (1 : JAut J).clm = 1 := rfl

lemma expGroup_clm {D : J →ₗ[ℝ] J} (hD : D ∈ Der J) (t : ℝ) :
    (expGroup hD t).clm = NormedSpace.exp (t • clm D) := by
  ext x
  rw [JAut.clm_apply, expGroup_apply, opExp_apply]
  congr 2

lemma hasDerivAt_expGroup {D : J →ₗ[ℝ] J} (hD : D ∈ Der J) :
    HasDerivAt (fun t => (expGroup hD t).clm) (clm D) 0 := by
  have : CompleteSpace J := FiniteDimensional.complete ℝ J
  have h := hasDerivAt_exp_smul_const (clm D) (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => expGroup_clm hD t)

/-- Derivations are skew for the trace inner product. -/
lemma inner_der [TraceForm J] {D : J →ₗ[ℝ] J} (hD : D ∈ Der J) (x y : J) :
    ⟪D x, y⟫_ℝ = -⟪x, D y⟫_ℝ := by
  have h1 := (hasDerivAt_expGroup hD).clm_apply (hasDerivAt_const (0 : ℝ) x)
  have h2 := (hasDerivAt_expGroup hD).clm_apply (hasDerivAt_const (0 : ℝ) y)
  have h3 := h1.inner ℝ h2
  have h4 : (fun t => ⟪(expGroup hD t).clm x, (expGroup hD t).clm y⟫_ℝ) = fun _ => ⟪x, y⟫_ℝ :=
    funext fun t => (expGroup hD t).inner_map_map x y
  have h5 := (h4 ▸ h3).unique (hasDerivAt_const (0 : ℝ) ⟪x, y⟫_ℝ)
  have h0 : (expGroup hD 0).clm = (1 : J →L[ℝ] J) := by rw [expGroup_clm]; simp
  simp only [h0, map_zero, add_zero] at h5
  have h6 : ⟪x, D y⟫_ℝ + ⟪D x, y⟫_ℝ = 0 := h5
  linarith

/-- A smooth representation near `1`: a smooth map `f` of operators that extends it, and `dρ(X)` is
the derivative of `f` at `1` in the direction `X`. -/
lemma IsSmoothRep.extension {ρ : JAut J →* (W →L[ℝ] W)} (hρ : IsSmoothRep ρ) :
    ∃ f : (J →L[ℝ] J) → (W →L[ℝ] W), ContDiffAt ℝ ∞ f 1 ∧
      (∀ᶠ A in 𝓝 (1 : J →L[ℝ] J), ∀ h : JAut J, h.clm = A → ρ h = f A) ∧
      ∀ X : Der J, dRep ρ X = fderiv ℝ f 1 (clm X.1) := by
  obtain ⟨f, hf, hext⟩ := hρ 1
  rw [JAut.clm_one] at hf hext
  refine ⟨f, hf, hext, fun X => ?_⟩
  have h1 := hasDerivAt_expGroup X.2
  have h0 : (expGroup X.2 0).clm = (1 : J →L[ℝ] J) := by rw [expGroup_clm]; simp
  have h2 : HasFDerivAt f (fderiv ℝ f 1) (expGroup X.2 0).clm := by
    rw [h0]; exact (hf.differentiableAt (by simp)).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  refine (h3.congr_of_eventuallyEq ?_).deriv
  have h4 : ∀ᶠ A in 𝓝 (expGroup X.2 0).clm, ∀ h : JAut J, h.clm = A → ρ h = f A := by
    rw [h0]; exact hext
  filter_upwards [h1.continuousAt.eventually h4] with t ht
  exact ht _ rfl

variable [TraceForm J]

/-- The routed value `O_{ρ,v}(q) = ρ(U(q, K)) v` for `q ∈ Ω`, and `0` outside the open cone. -/
noncomputable def routed (ρ : JAut J →* (W →L[ℝ] W)) (K : ocone J) (v : W) (q : J) : W :=
  open Classical in if h : q ∈ ocone J then ρ (Ut ⟨q, h⟩ K) v else 0

lemma routed_apply (ρ : JAut J →* (W →L[ℝ] W)) (K : ocone J) (v : W) (q : ocone J) :
    routed ρ K v q.1 = ρ (Ut q K) v := dite_eq_left q.2

lemma Ut_clm (q K : ocone J) : (Ut q K).clm = UL q.1 K.1 :=
  ContinuousLinearMap.ext fun x => Ut_apply q K x

/-- `U(e, K) = 1` in `Aut(J)`. -/
lemma Ut_e (K : ocone J) : Ut ⟨e, e_mem_ocone⟩ K = 1 :=
  Subtype.ext (LinearEquiv.ext fun x => LinearMap.congr_fun (transporter_e K.2) x)

lemma routed_eventually {ρ : JAut J →* (W →L[ℝ] W)} {f : (J →L[ℝ] J) → (W →L[ℝ] W)}
    (hext : ∀ᶠ A in 𝓝 (1 : J →L[ℝ] J), ∀ h : JAut J, h.clm = A → ρ h = f A) (K : ocone J) (v : W) :
    ∀ᶠ q in 𝓝 (e : J), routed ρ K v q = f (UL q K.1) v := by
  have h1 : ∀ᶠ A in 𝓝 (UL (e : J) K.1), ∀ h : JAut J, h.clm = A → ρ h = f A := by
    rw [UL_e K.2]; exact hext
  filter_upwards [isOpen_ocone.mem_nhds e_mem_ocone,
    (analyticAt_UL_left e_mem_ocone K.2).continuousAt.eventually h1] with q hq h2
  rw [routed_apply ρ K v ⟨q, hq⟩, h2 (Ut ⟨q, hq⟩ K) (Ut_clm _ _)]

/-- Proposition 9.12 (representation-valued routing): for a smooth representation `ρ` of `Aut(J)`, a
key `K ∈ Ω` and a probe `v`, the map `O(q) = ρ(U(q, K)) v` is differentiable at `q = e` with
`DO(e)[h] = dρ(A_K(h)) v`, and `ker DO(e)` consists of the `h` with `A_K(h)` in the infinitesimal
stabilizer of `v`. -/
theorem rep_routing {ρ : JAut J →* (W →L[ℝ] W)} (hρ : IsSmoothRep ρ) (K : ocone J) (v : W) :
    DifferentiableAt ℝ (routed ρ K v) e ∧
      (∀ h, fderiv ℝ (routed ρ K v) e h = dRep ρ ⟨_, Ac_mem_Der K.2 h⟩ v) ∧
      ∀ h, fderiv ℝ (routed ρ K v) e h = 0 ↔
        (⟨_, Ac_mem_Der K.2 h⟩ : Der J) ∈ stabDer ρ v := by
  obtain ⟨f, hf, hext, hd⟩ := hρ.extension
  have h1 : HasFDerivAt f (fderiv ℝ f 1) (UL (e : J) K.1) := by
    rw [UL_e K.2]; exact (hf.differentiableAt (by simp)).hasFDerivAt
  have h2 := (h1.comp e (hasFDerivAt_UL K.2)).clm_apply (hasFDerivAt_const v (e : J))
  have h3 := h2.congr_of_eventuallyEq (routed_eventually hext K v)
  have h4 : ∀ h, fderiv ℝ (routed ρ K v) e h = dRep ρ ⟨_, Ac_mem_Der K.2 h⟩ v := fun h => by
    rw [h3.fderiv, hd]
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      _root_.zero_apply, map_zero, zero_add]
    rfl
  exact ⟨h3.differentiableAt, h4, fun h => by rw [h4]; rfl⟩

/-- Along `q(t) = exp_J(t h)` the operators `ρ(U(q(t), K))` form a curve that is smooth at `0`, with
derivative `dρ(A_K(h))`. -/
lemma rep_curve {ρ : JAut J →* (W →L[ℝ] W)} (hρ : IsSmoothRep ρ) (K : ocone J) (h : J) :
    ContDiffAt ℝ 2 (fun t : ℝ => ρ (Ut ⟨jexp (t • h), jexp_mem_ocone _⟩ K)) 0 ∧
      deriv (fun t : ℝ => ρ (Ut ⟨jexp (t • h), jexp_mem_ocone _⟩ K)) 0 =
        dRep ρ ⟨_, Ac_mem_Der K.2 h⟩ := by
  obtain ⟨f, hf, hext, hd⟩ := hρ.extension
  have h0 : UL (jexp ((0 : ℝ) • h)) K.1 = 1 := by rw [zero_smul, jexp_zero, UL_e K.2]
  have h1 := hasDerivAt_UL_jexp K.2 h
  have h2 : ContDiffAt ℝ 2 (fun t : ℝ => UL (jexp (t • h)) K.1) 0 := by
    have e1 : ContDiffAt ℝ 2 (fun t : ℝ => jexp (t • h)) 0 :=
      ((analyticAt_jexp ((0 : ℝ) • h)).contDiffAt).comp (0 : ℝ)
        (contDiffAt_id.smul contDiffAt_const)
    have e2 : ContDiffAt ℝ 2 (fun q : J => UL q K.1) (jexp ((0 : ℝ) • h)) :=
      (analyticAt_UL_left (jexp_mem_ocone _) K.2).contDiffAt
    exact ContDiffAt.comp (g := fun q : J => UL q K.1) (f := fun t : ℝ => jexp (t • h)) (0 : ℝ)
      e2 e1
  have h3 : (fun t : ℝ => ρ (Ut ⟨jexp (t • h), jexp_mem_ocone _⟩ K)) =ᶠ[𝓝 0]
      fun t => f (UL (jexp (t • h)) K.1) := by
    have h4 : ∀ᶠ A in 𝓝 (UL (jexp ((0 : ℝ) • h)) K.1), ∀ g : JAut J, g.clm = A → ρ g = f A := by
      rw [h0]; exact hext
    filter_upwards [h1.continuousAt.eventually h4] with t ht
    exact ht _ (Ut_clm _ _)
  have h5 : ContDiffAt ℝ 2 f (UL (jexp ((0 : ℝ) • h)) K.1) := by
    rw [h0]; exact hf.of_le (WithTop.coe_le_coe.2 le_top)
  refine ⟨(h5.comp (0 : ℝ) h2).congr_of_eventuallyEq h3, ?_⟩
  have h6 : HasFDerivAt f (fderiv ℝ f 1) (UL (jexp ((0 : ℝ) • h)) K.1) := by
    rw [h0]; exact (hf.differentiableAt (by simp)).hasFDerivAt
  rw [h3.deriv_eq, hd]
  exact (h6.comp_hasDerivAt (0 : ℝ) h1).deriv

/-! ### Proposition 9.17 -/

section Orbit
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The orbit kernel `k_v(q, q') = ⟨ρ(U(q, K)) v, ρ(U(q', K)) v⟩`. -/
noncomputable def orbitKernel (ρ : JAut J →* (H →L[ℝ] H)) (K : ocone J) (v : H)
    (q q' : ocone J) : ℝ := ⟪ρ (Ut q K) v, ρ (Ut q' K) v⟫_ℝ

/-- Proposition 9.17 (orbit kernels), positivity: `k_v` is a positive semidefinite kernel on `Ω`,
with `k_v(q, q) = ‖v‖²` if `ρ` is orthogonal. -/
theorem orbitKernel_posSemidef (ρ : JAut J →* (H →L[ℝ] H)) (K : ocone J) (v : H) :
    (∀ {κ : Type*} [Fintype κ] (q : κ → ocone J) (a : κ → ℝ),
      ∑ k, ∑ l, a k * a l * orbitKernel ρ K v (q k) (q l) =
        ‖∑ k, a k • ρ (Ut (q k) K) v‖ ^ 2) ∧
      ((∀ g x, ‖ρ g x‖ = ‖x‖) → ∀ q, orbitKernel ρ K v q q = ‖v‖ ^ 2) := by
  constructor
  · intro κ _ q a
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun k _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [inner_smul_left, inner_smul_right, orbitKernel, RCLike.conj_to_real, mul_assoc]
  · intro ho q
    rw [orbitKernel, real_inner_self_eq_norm_sq, ho]

/-- Proposition 9.17, the second variation: for a smooth orthogonal representation and
`q(t) = exp_J(t h)`, `k_v(e, q(t)) = ‖v‖² - t²/2 ‖dρ(A_K(h)) v‖² + O(t³)`; the first derivative at
`0` is zero, the second is `-‖dρ(A_K(h)) v‖²`, and it is zero exactly if `A_K(h)` lies in the
infinitesimal stabilizer of `v`. -/
theorem orbitKernel_variation {ρ : JAut J →* (H →L[ℝ] H)} (hρ : IsSmoothRep ρ)
    (ho : ∀ g x, ‖ρ g x‖ = ‖x‖) (K : ocone J) (v : H) (h : J) :
    let k := fun t : ℝ =>
      orbitKernel ρ K v ⟨e, e_mem_ocone⟩ ⟨jexp (t • h), jexp_mem_ocone _⟩
    let X : Der J := ⟨_, Ac_mem_Der K.2 h⟩
    deriv k 0 = 0 ∧ deriv (deriv k) 0 = -‖dRep ρ X v‖ ^ 2 ∧
      (deriv (deriv k) 0 = 0 ↔ X ∈ stabDer ρ v) ∧
      (fun t => k t - (‖v‖ ^ 2 - t ^ 2 / 2 * ‖dRep ρ X v‖ ^ 2)) =O[𝓝 0] fun t => t ^ 3 := by
  intro k X
  obtain ⟨h1, h2⟩ := rep_curve hρ K h
  have h0 : ρ (Ut ⟨jexp ((0 : ℝ) • h), jexp_mem_ocone _⟩ K) = 1 := by
    have : (⟨jexp ((0 : ℝ) • h), jexp_mem_ocone _⟩ : ocone J) = ⟨e, e_mem_ocone⟩ :=
      Subtype.ext (by simp)
    rw [this, Ut_e, map_one]
  have h3 := orbit_curvature h1 h0 (fun t => ho _) v
  have h4 : k = fun t : ℝ => ⟪v, ρ (Ut ⟨jexp (t • h), jexp_mem_ocone _⟩ K) v⟫_ℝ := by
    funext t
    simp only [k, orbitKernel, Ut_e, map_one]
    rfl
  rw [h2, ← h4] at h3
  exact ⟨h3.1, h3.2.1, h3.2.2.2.1, h3.2.2.2.2.congr_left fun t => by rw [congrFun h4 t]⟩

end Orbit

/-! ### Two smooth representations -/

section Examples
omit [TraceForm J]

/-- The natural representation of `Aut(J)` on `J`. -/
noncomputable def natRep : JAut J →* (J →L[ℝ] J) where
  toFun g := g.clm
  map_one' := rfl
  map_mul' _ _ := rfl

lemma natRep_smooth : IsSmoothRep (natRep (J := J)) := fun _ =>
  ⟨id, contDiffAt_id, Eventually.of_forall fun _ _ h => h⟩

lemma dRep_natRep (X : Der J) : dRep natRep X = clm X.1 := (hasDerivAt_expGroup X.2).deriv

/-- The conjugation representation `A ↦ g A g⁻¹` of `Aut(J)` on `End(J)`. -/
noncomputable def conjRep : JAut J →* ((J →L[ℝ] J) →L[ℝ] (J →L[ℝ] J)) where
  toFun g := (ContinuousLinearMap.compL ℝ J J J g.clm).comp
    ((ContinuousLinearMap.compL ℝ J J J).flip (g⁻¹).clm)
  map_one' := ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => rfl
  map_mul' g h := ContinuousLinearMap.ext fun A => ContinuousLinearMap.ext fun x => by
    rw [mul_inv_rev]; rfl

lemma conjRep_apply (g : JAut J) (A : J →L[ℝ] J) (x : J) :
    conjRep g A x = g.1 (A (g⁻¹.1 x)) := rfl

lemma conjRep_eq (g : JAut J) (A : J →L[ℝ] J) : conjRep g A = g.clm * A * (g⁻¹).clm :=
  ContinuousLinearMap.ext fun _ => rfl

lemma JAut.clm_mul_inv (g : JAut J) : g.clm * (g⁻¹).clm = 1 :=
  ContinuousLinearMap.ext fun x => g.coe_apply_inv x

lemma JAut.clm_inv_mul (g : JAut J) : (g⁻¹).clm * g.clm = 1 :=
  ContinuousLinearMap.ext fun x => g.coe_inv_apply x

lemma JAut.clm_inv (g : JAut J) : (g⁻¹).clm = Ring.inverse g.clm :=
  (Ring.inverse_unit (⟨g.clm, (g⁻¹).clm, g.clm_mul_inv, g.clm_inv_mul⟩ : (J →L[ℝ] J)ˣ)).symm

/-- The map `T ↦ (A ↦ T A T⁻¹)` on all operators. -/
noncomputable def conjExt (T : J →L[ℝ] J) : (J →L[ℝ] J) →L[ℝ] (J →L[ℝ] J) :=
  (ContinuousLinearMap.compL ℝ J J J T).comp
    ((ContinuousLinearMap.compL ℝ J J J).flip (Ring.inverse T))

lemma conjRep_eq_conjExt (g : JAut J) : conjRep g = conjExt g.clm := by
  rw [conjExt, ← g.clm_inv]; rfl

lemma contDiffAt_conjExt (g : JAut J) : ContDiffAt ℝ ∞ (conjExt (J := J)) g.clm := by
  have : CompleteSpace J := FiniteDimensional.complete ℝ J
  have h3 : ContDiffAt ℝ ∞ (Ring.inverse : (J →L[ℝ] J) → (J →L[ℝ] J)) g.clm :=
    contDiffAt_ringInverse ℝ (⟨g.clm, (g⁻¹).clm, g.clm_mul_inv, g.clm_inv_mul⟩ : (J →L[ℝ] J)ˣ)
  exact ((ContinuousLinearMap.compL ℝ J J J).contDiff.contDiffAt).clm_comp
    (((ContinuousLinearMap.compL ℝ J J J).flip.contDiff.contDiffAt).comp _ h3)

lemma conjRep_smooth : IsSmoothRep (conjRep (J := J)) := fun g =>
  ⟨conjExt, contDiffAt_conjExt g, Eventually.of_forall fun _ h hA => hA ▸ conjRep_eq_conjExt h⟩

lemma expGroup_clm_zero {D : J →ₗ[ℝ] J} (hD : D ∈ Der J) :
    (expGroup hD 0).clm = (1 : J →L[ℝ] J) := by rw [expGroup_clm]; simp

lemma hasDerivAt_expGroup_inv {D : J →ₗ[ℝ] J} (hD : D ∈ Der J) :
    HasDerivAt (fun t : ℝ => ((expGroup hD t)⁻¹).clm) (-clm D) 0 := by
  have : CompleteSpace J := FiniteDimensional.complete ℝ J
  have e3 := hasDerivAt_exp_smul_const (-clm D) (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at e3
  refine e3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  ext x
  change opExp (-(t • D)) x = _
  rw [opExp_apply]
  congr 2
  ext y
  simp

/-- For the conjugation representation, `dρ(X) A = [X, A]`. -/
lemma dRep_conjRep (X : Der J) (A : J →L[ℝ] J) :
    dRep conjRep X A = clm X.1 * A - A * clm X.1 := by
  have h1 : HasDerivAt (fun t : ℝ => conjRep (expGroup X.2 t) A) (clm X.1 * A - A * clm X.1) 0 := by
    have e5 := ((hasDerivAt_expGroup X.2).mul_const A).fun_mul (hasDerivAt_expGroup_inv X.2)
    have h0' : ((expGroup X.2 0)⁻¹).clm = 1 := by
      rw [JAut.clm_inv, expGroup_clm_zero, Ring.inverse_one]
    rw [expGroup_clm_zero, h0', mul_one, one_mul, mul_neg, ← sub_eq_add_neg] at e5
    simpa only [conjRep_eq] using e5
  have h2 : DifferentiableAt ℝ (fun t : ℝ => conjRep (expGroup X.2 t)) 0 := by
    simp only [conjRep_eq_conjExt]
    exact ((contDiffAt_conjExt (expGroup X.2 0)).differentiableAt (by simp)).comp (0 : ℝ)
      (hasDerivAt_expGroup X.2).differentiableAt
  have h6 := h2.hasDerivAt.clm_apply (hasDerivAt_const (0 : ℝ) A)
  rw [map_zero, add_zero] at h6
  exact h6.unique h1

end Examples

end GibbsChart
