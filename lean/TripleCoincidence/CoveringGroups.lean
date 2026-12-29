/-
"The Triple Coincidence at c = 26", Proposition 5.2 (ii): every connected group that covers a
linear group.

Proposition 5.2 (ii) states that every continuous homomorphism from a connected real form of `F₄`,
compact or not, to `O(25,1)` is trivial. A connected Lie group need not be a group of matrices, but
it covers one, its image under the adjoint representation. So this file treats a connected
topological group `H` with a homomorphism `p : H → G` that is a covering map onto a closed group `G`
of matrices. With `p = 1` this contains the closed connected groups of matrices.

The exponential map of the Lie algebra `𝔤` of `G` lifts to a continuous map `E : 𝔤 → H`, because
`𝔤` is simply connected (`exists_lift_exp`). By the uniqueness of lifts, `t ↦ E(tX)` is a
one-parameter group and `h E(X) h⁻¹ = E(p(h) X p(h)⁻¹)`. The image of `E` generates `H`. A
continuous homomorphism `π` from `H` to a Banach algebra satisfies `π(E(X)) = e^{d(X)}`, and `d` is
a homomorphism of Lie algebras (`exists_differential_covering`). For the sum, `d` is continuous,
because `d(X)` can be written with the integral of the one-parameter group, and near `t = 0` one has
`E(tX) E(tY) = E(Z(t))` with `Z(t) = t(X + Y) + o(t)`. For a real form of `𝔣₄` and the Minkowski
form `d = 0` by `no_minkowski`, so `π` is trivial (`no_minkowski_covering`).
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Homotopy.Lifting
import TripleCoincidence.ClosedLinearGroups
import TripleCoincidence.RealFormGroups

namespace TripleCoincidence

open F4Rigidity (IsTypeF4)
open NormedSpace (exp)
open Filter Topology TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]
variable {C : Type*} [NormedRing C] [NormedAlgebra ℝ C] [CompleteSpace C]
variable {hA : ‖(1 : A)‖ ≤ 1} {G : Subgroup Aˣ} {hG : IsClosed (G : Set Aˣ)}
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-! ### The logarithm near `1` -/

/-- There is a logarithm on a neighbourhood of `1` in a closed group `G`: a map to the Lie algebra
of `G` that is inverse to the exponential near `1`, continuous at `1`, with the derivative `1`. -/
lemma exists_log (hA : ‖(1 : A)‖ ≤ 1) (hG : IsClosed (G : Set Aˣ)) :
    ∃ lg : Aˣ → lieAlg hA G hG, Tendsto lg (𝓝 1) (𝓝 0) ∧
      (∀ᶠ g in 𝓝 (1 : Aˣ), g ∈ G → expUnit (lg g : A) = g) ∧
      ∀ c : ℝ → Aˣ, (∀ t, c t ∈ G) → c 0 = 1 → ∀ Z : A,
        HasDerivAt (fun t => (c t : A)) Z 0 → HasDerivAt (fun t => (lg (c t) : A)) Z 0 := by
  have hs : HasStrictFDerivAt (exp : A → A) ((ContinuousLinearEquiv.refl ℝ A : A ≃L[ℝ] A) :
    A →L[ℝ] A) 0 := hasStrictFDerivAt_exp_zero
  let ψ : A → A := hs.localInverse exp _ 0
  have h1 : ∀ᶠ g in 𝓝 (1 : Aˣ), g ∈ G → ψ g ∈ lieAlg hA G hG ∧ exp (ψ g) = g := by
    filter_upwards [eventually_exists_exp hA hG hs.eventually_left_inverse] with g hg hgG
    obtain ⟨X, hX, h2, rfl⟩ := hg hgG
    rw [val_expUnit, show ψ (exp X) = X from h2]
    exact ⟨hX, rfl⟩
  have h2 : Tendsto (fun g : Aˣ => ψ g) (𝓝 1) (𝓝 0) := by
    have h := hs.localInverse_tendsto
    rw [NormedSpace.exp_zero] at h
    exact h.comp (Units.continuous_val.tendsto 1)
  classical
  let lg : Aˣ → lieAlg hA G hG := fun g => if h : ψ g ∈ lieAlg hA G hG then ⟨ψ g, h⟩ else 0
  have h3 : ∀ g : Aˣ, ψ g ∈ lieAlg hA G hG → (lg g : A) = ψ g := fun g hg => by simp [lg, hg]
  refine ⟨lg, ?_, ?_, fun c hc hc0 Z hZ => ?_⟩
  · rw [tendsto_subtype_rng]
    refine squeeze_zero_norm (fun g => ?_) (by simpa using h2.norm)
    by_cases hg : ψ g ∈ lieAlg hA G hG
    · rw [h3 g hg]
    · simp [lg, hg]
  · filter_upwards [h1] with g hg hgG
    refine Units.ext ?_
    rw [val_expUnit, h3 g (hg hgG).1]
    exact (hg hgG).2
  · have hc1 : Tendsto c (𝓝 0) (𝓝 1) := by
      rw [Units.isOpenEmbedding_val.isInducing.tendsto_nhds_iff, ← hc0]
      exact hZ.continuousAt
    have h4 : HasFDerivAt ψ ((ContinuousLinearEquiv.refl ℝ A).symm : A →L[ℝ] A)
        ((c 0 : Aˣ) : A) := by
      rw [hc0, Units.val_one, ← NormedSpace.exp_zero (𝔸 := A)]
      exact hs.to_localInverse.hasFDerivAt
    refine (h4.comp_hasDerivAt (0 : ℝ) hZ).congr_of_eventuallyEq ?_
    filter_upwards [hc1.eventually h1] with t ht
    exact h3 _ (ht (hc t)).1

/-! ### The lift of the exponential -/

/-- The exponential map from the Lie algebra to the group. -/
noncomputable def expG (hA : ‖(1 : A)‖ ≤ 1) (hG : IsClosed (G : Set Aˣ)) (X : lieAlg hA G hG) : G :=
  ⟨expUnit (X : A), expUnit_mem X.2⟩

lemma continuous_expG : Continuous (expG hA hG) :=
  (continuous_expUnit.comp continuous_subtype_val).subtype_mk _

omit [IsTopologicalGroup H] in
/-- The exponential map lifts to a group that covers `G`. -/
lemma exists_lift_exp {p : H →* G} (hp : IsCoveringMap p) :
    ∃ E : lieAlg hA G hG → H, Continuous E ∧ E 0 = 1 ∧ ∀ X, p (E X) = expG hA hG X := by
  obtain ⟨E, ⟨h1, h2⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨expG hA hG, continuous_expG⟩ 0 1 (by
      rw [map_one]
      exact Subtype.ext expUnit_zero.symm)
  exact ⟨E, E.continuous, h1, fun X => congrFun h2 X⟩

omit [IsTopologicalGroup H] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A] in
/-- Two elements near `1` with the same image are equal. -/
lemma eventually_lift_eq {p : H →* G} (hp : IsCoveringMap p) {ι : Type*} {l : Filter ι}
    {a b : ι → H} (ha : Tendsto a l (𝓝 1))
    (hb : Tendsto b l (𝓝 1)) (h : ∀ᶠ i in l, p (a i) = p (b i)) : ∀ᶠ i in l, a i = b i := by
  obtain ⟨e, he, hep⟩ := hp.isLocalHomeomorph 1
  have h1 := e.open_source.mem_nhds he
  filter_upwards [h, ha h1, hb h1] with i h2 h3 h4
  refine e.injOn h3 h4 ?_
  rw [← hep]; exact h2

section Lift

variable {p : H →* G} (hp : IsCoveringMap p) {E : lieAlg hA G hG → H} (hE : Continuous E)
  (hE0 : E 0 = 1) (hpE : ∀ X, p (E X) = expG hA hG X)

include hp hE hE0 hpE

/-- The lift of a one-parameter group is a one-parameter group. -/
lemma lift_add (X : lieAlg hA G hG) (s t : ℝ) : E ((s + t) • X) = E (s • X) * E (t • X) := by
  have h := hp.eq_of_comp_eq (g₁ := fun t : ℝ => E ((s + t) • X))
    (g₂ := fun t : ℝ => E (s • X) * E (t • X)) (by fun_prop) (by fun_prop) (funext fun t => by
      rw [Function.comp_apply, Function.comp_apply, map_mul, hpE, hpE, hpE]
      let _ := NormedAlgebra.restrictScalars ℚ ℝ A
      refine Subtype.ext (Units.ext ?_)
      change exp ((s + t) • (X : A)) = exp (s • (X : A)) * exp (t • (X : A))
      rw [add_smul]
      exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)) 0
    (by simp [hE0])
  exact congrFun h t

/-- The conjugate of a lifted exponential. -/
lemma lift_conj (h : H) (X X' : lieAlg hA G hG)
    (hX : (X' : A) = ((p h : G) : Aˣ) * (X : A) * ↑((p h : G) : Aˣ)⁻¹) :
    E X' = h * E X * h⁻¹ := by
  have h1 := hp.eq_of_comp_eq (g₁ := fun t : ℝ => E (t • X'))
    (g₂ := fun t : ℝ => h * E (t • X) * h⁻¹) (by fun_prop) (by fun_prop) (funext fun t => by
      rw [Function.comp_apply, Function.comp_apply, map_mul, map_mul, hpE, hpE, map_inv]
      refine Subtype.ext ?_
      change expUnit (t • (X' : A)) = (p h : G) * expUnit (t • (X : A)) * ((p h : G) : Aˣ)⁻¹
      rw [← expUnit_conj, hX, mul_smul_comm, smul_mul_assoc]) 0
    (by simp [hE0])
  simpa using congrFun h1 1

/-- The image of the lift generates a connected group. -/
lemma closure_range_lift [ConnectedSpace H] : Subgroup.closure (Set.range E) = ⊤ := by
  obtain ⟨lg, h1, h2, -⟩ := exists_log hA hG
  have h3 : Tendsto (fun h : H => ((p h : G) : Aˣ)) (𝓝 1) (𝓝 1) := by
    have h := (continuous_subtype_val.comp hp.continuous).tendsto (1 : H)
    rwa [Function.comp_apply, map_one] at h
  have h4 : ∀ᶠ h in 𝓝 (1 : H), h = E (lg (p h : G)) := by
    refine eventually_lift_eq hp tendsto_id ?_ ?_
    · have h := hE.tendsto 0
      rw [hE0] at h
      exact h.comp (h1.comp h3)
    · filter_upwards [h3.eventually h2] with h hh
      rw [hpE]
      exact Subtype.ext (hh (p h).2).symm
  have hopen : IsOpen ((Subgroup.closure (Set.range E) : Subgroup H) : Set H) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    filter_upwards [h4] with h hh
    rw [hh]
    exact Subgroup.subset_closure ⟨_, rfl⟩
  exact SetLike.coe_injective
    (IsClopen.eq_univ ⟨Subgroup.isClosed_of_isOpen _ hopen, hopen⟩ ⟨1, Subgroup.one_mem _⟩)

end Lift

/-! ### The differential -/

omit [FiniteDimensional ℝ A] in
/-- If the one-parameter groups `t ↦ e^{t d(x)}` depend continuously on `x`, then `d` is
continuous. -/
lemma continuous_generator {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {d : X → C} (h : Continuous fun z : X × ℝ => exp (z.2 • d z.1)) : Continuous d := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let I : ℝ → X → C := fun r x => ∫ s in (0 : ℝ)..r, exp (s • d x)
  have hI : ∀ r, Continuous (I r) := fun r =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume) (f := fun x s => exp (s • d x)) h 0 r
  have hc : ∀ x, Continuous fun s : ℝ => exp (s • d x) := fun x =>
    (differentiable_exp_smul_const (𝕂 := ℝ) (d x)).continuous
  have h1 : ∀ r x, I r x * d x = exp (r • d x) - 1 := fun r x => by
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r)
      (fun s _ => hasDerivAt_exp_smul_const (𝕂 := ℝ) (d x) s)
      (((hc x).mul continuous_const).intervalIntegrable _ _)
    rw [zero_smul, NormedSpace.exp_zero] at h2
    rw [← h2]
    exact (((ContinuousLinearMap.mul ℝ C).flip (d x)).intervalIntegral_comp_comm
      ((hc x).intervalIntegrable _ _)).symm
  obtain ⟨r, u, hu⟩ : ∃ r, IsUnit (I r x₀) := by
    have h2 : HasDerivAt (fun r => I r x₀) (exp ((0 : ℝ) • d x₀)) 0 :=
      intervalIntegral.integral_hasDerivAt_right ((hc x₀).intervalIntegrable _ _)
        (hc x₀).stronglyMeasurable.stronglyMeasurableAtFilter (hc x₀).continuousAt
    have h3 := hasDerivAt_iff_tendsto_slope_zero.1 h2
    rw [zero_smul, NormedSpace.exp_zero] at h3
    have h4 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), IsUnit (t⁻¹ • (I (0 + t) x₀ - I 0 x₀)) :=
      h3.eventually (Units.isOpen.mem_nhds isUnit_one)
    obtain ⟨t, ht, ht0⟩ := (h4.and self_mem_nhdsWithin).exists
    have h5 : I 0 x₀ = 0 := intervalIntegral.integral_same
    rw [zero_add, h5, sub_zero] at ht
    refine ⟨t, ?_⟩
    exact (isUnit_smul_iff (Units.mk0 t⁻¹ (inv_ne_zero ht0)) (I t x₀)).1 ht
  have h2 : d =ᶠ[𝓝 x₀] fun x => Ring.inverse (I r x) * (exp (r • d x) - 1) := by
    have h3 := (hI r).continuousAt.eventually (Units.isOpen.mem_nhds ⟨u, hu⟩)
    filter_upwards [h3] with x hx
    rw [← h1, ← mul_assoc, Ring.inverse_mul_cancel _ hx, one_mul]
  refine ContinuousAt.congr ?_ h2.symm
  refine ContinuousAt.mul ?_ ?_
  · refine ContinuousAt.comp (g := Ring.inverse) ?_ (hI r).continuousAt
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  · exact ((h.comp (continuous_id.prodMk continuous_const)).sub continuous_const).continuousAt

/-- If `W(t)` tends to `W₀` for `t → 0`, then `(e^{t W(t)} - 1) / t` tends to `W₀`. -/
lemma tendsto_exp_slope {W : ℝ → C} {W₀ : C} (h : Tendsto W (𝓝[≠] 0) (𝓝 W₀)) :
    Tendsto (fun t : ℝ => t⁻¹ • (exp (t • W t) - 1)) (𝓝[≠] 0) (𝓝 W₀) := by
  have h1 := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := C)).hasFDerivWithinAt (s := Set.univ)
  have h2 := h1.lim (l := 𝓝[≠] (0 : ℝ)) (c := fun t => t⁻¹) (d := fun t => t • W t) (v := W₀)
    (by simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).smul h)
    (Eventually.of_forall fun t => Set.mem_univ _)
    (h.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [smul_smul, inv_mul_cancel₀ ht, one_smul]))
  simpa [NormedSpace.exp_zero] using h2

/-- Let `H` be a topological group that covers a closed group `G` of invertible elements of a
Banach algebra of finite dimension, and let `𝔤` be the Lie algebra of `G`. The exponential map of
`𝔤` has a lift `E : 𝔤 → H`, whose image generates `H` if `H` is connected. A continuous
homomorphism `π` from `H` to a Banach algebra has a differential, a homomorphism of Lie algebras
`δ` with `π(E(X)) = e^{δ(X)}`. -/
theorem exists_differential_covering (hA : ‖(1 : A)‖ ≤ 1) (hG : IsClosed (G : Set Aˣ))
    [ConnectedSpace H] {p : H →* G} (hp : IsCoveringMap p) (π : H →* C) (hπ : Continuous π) :
    ∃ (E : lieAlg hA G hG → H) (δ : lieAlg hA G hG →ₗ⁅ℝ⁆ C),
      (∀ X, ((p (E X) : Aˣ) : A) = exp (X : A)) ∧ Subgroup.closure (Set.range E) = ⊤ ∧
        ∀ X, π (E X) = exp (δ X) := by
  obtain ⟨E, hE, hE0, hpE⟩ := exists_lift_exp (hA := hA) (hG := hG) hp
  have h1 : ∀ X, ∃ Y : C, ∀ t : ℝ, π (E (t • X)) = exp (t • Y) := fun X =>
    exists_eq_exp (f := fun t : ℝ => π (E (t • X))) (by fun_prop)
      (by rw [zero_smul, hE0, map_one])
      fun s t => by rw [lift_add hp hE hE0 hpE, map_mul]
  choose d hd using h1
  have hsmul : ∀ (r : ℝ) X, d (r • X) = r • d X := fun r X => eq_of_exp_smul_eq fun t => by
    rw [← hd, smul_smul, hd, mul_smul]
  have hcont : Continuous d := continuous_generator (by
    simp only [← hd]
    fun_prop)
  have hadd : ∀ X Y, d (X + Y) = d X + d Y := fun X Y => by
    obtain ⟨lg, hl1, hl2, hl3⟩ := exists_log hA hG
    let c : ℝ → H := fun t => E (t • X) * E (t • Y)
    have hc : Tendsto c (𝓝 0) (𝓝 1) := by
      have h : Continuous c := by fun_prop
      have h2 := h.tendsto 0
      simpa [c, hE0] using h2
    let g : ℝ → Aˣ := fun t => ((p (c t) : G) : Aˣ)
    have hg0 : g 0 = 1 := by simp [g, c, hE0]
    have hg : Tendsto g (𝓝 0) (𝓝 1) := by
      have h := ((continuous_subtype_val.comp hp.continuous).tendsto (1 : H)).comp hc
      rwa [Function.comp_apply, map_one] at h
    have hZ : HasDerivAt (fun t => (lg (g t) : A)) ((X : A) + Y) 0 := by
      refine hl3 g (fun t => (p (c t)).2) hg0 _ ?_
      have h : ∀ t, (g t : A) = exp (t • (X : A)) * exp (t • (Y : A)) := fun t => by
        simp only [g, c, map_mul, hpE]; rfl
      simp only [h]
      refine ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) (X : A) 0).mul
        (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Y : A) 0)).congr_deriv ?_
      simp only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul]
    have hlg0 : lg 1 = 0 := eq_of_tendsto_nhds hl1
    have hslope : Tendsto (fun t : ℝ => t⁻¹ • lg (g t)) (𝓝[≠] 0) (𝓝 (X + Y)) := by
      rw [tendsto_subtype_rng]
      refine (hasDerivAt_iff_tendsto_slope_zero.1 hZ).congr fun t => ?_
      rw [zero_add, hg0, hlg0]
      simp
    have hW := (hcont.tendsto _).comp hslope
    have hcE : ∀ᶠ t in 𝓝 (0 : ℝ), c t = E (lg (g t)) := by
      refine eventually_lift_eq hp hc ?_ ?_
      · have h := hE.tendsto 0
        rw [hE0] at h
        exact h.comp (hl1.comp hg)
      · filter_upwards [hg.eventually hl2] with t ht
        rw [hpE]
        exact Subtype.ext (ht (p (c t)).2).symm
    have h2 := tendsto_exp_slope hW
    have h3 : HasDerivAt (fun t : ℝ => exp (t • d X) * exp (t • d Y)) (d X + d Y) 0 := by
      refine ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) (d X) 0).mul
        (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (d Y) 0)).congr_deriv ?_
      simp only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul]
    refine tendsto_nhds_unique h2 ((hasDerivAt_iff_tendsto_slope_zero.1 h3).congr' ?_)
    filter_upwards [hcE.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    have h4 : exp (t • d X) * exp (t • d Y) = exp (t • d (t⁻¹ • lg (g t))) := by
      rw [← hd, ← hd, ← map_mul, ← hd, smul_smul, mul_inv_cancel₀ ht0, one_smul, ← ht]
    simp only [zero_add, zero_smul, NormedSpace.exp_zero, mul_one, Function.comp_apply, h4]
  let l : lieAlg hA G hG →ₗ[ℝ] C := { toFun := d, map_add' := hadd, map_smul' := hsmul }
  refine ⟨E, { l with map_lie' := fun {X Y} => ?_ }, fun X => by rw [hpE]; rfl,
    closure_range_lift hp hE hE0 hpE, fun X => ?_⟩
  swap
  · have h := hd X 1
    rwa [one_smul, one_smul] at h
  refine lie_of_conj l (X := X) (Y := Y) fun t => ?_
  have h2 : ∀ s : ℝ, s • (exp (t • (X : A)) * (Y : A) * exp (t • -(X : A))) =
      (expUnit (t • (X : A)) : A) * (s • (Y : A)) * ↑(expUnit (t • (X : A)))⁻¹ := fun s => by
    rw [mul_smul_comm, smul_mul_assoc, smul_neg]; rfl
  have h3 : exp (t • (X : A)) * (Y : A) * exp (t • -(X : A)) ∈ lieAlg hA G hG := fun s => by
    rw [h2, expUnit_conj]
    exact G.mul_mem (G.mul_mem (X.2 t) (Y.2 s)) (G.inv_mem (X.2 t))
  refine ⟨⟨_, h3⟩, rfl, eq_of_exp_smul_eq fun s => ?_⟩
  have h4 : E (s • ⟨_, h3⟩) = E (t • X) * E (s • Y) * (E (t • X))⁻¹ :=
    lift_conj hp hE hE0 hpE _ _ _ (by
      change s • (exp (t • (X : A)) * (Y : A) * exp (t • -(X : A))) = _
      rw [h2, hpE]; rfl)
  change exp (s • d _) = _
  let u : Cˣ := ⟨π (E (t • X)), π (E (t • X))⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
    by rw [← map_mul, inv_mul_cancel, map_one]⟩
  have h5 : (E (t • X))⁻¹ = E (t • -X) := inv_eq_of_mul_eq_one_right (by
    rw [smul_neg, ← neg_smul, ← lift_add hp hE hE0 hpE, add_neg_cancel, zero_smul, hE0])
  have h6 : s • (exp (t • d X) * d Y * exp (t • -d X)) = u * (s • d Y) * ↑u⁻¹ := by
    change _ = π (E (t • X)) * (s • d Y) * π (E (t • X))⁻¹
    rw [h5, hd, hd, mul_smul_comm, smul_mul_assoc, ← neg_one_smul ℝ X, hsmul, neg_one_smul]
  let _ := NormedAlgebra.restrictScalars ℚ ℝ C
  change _ = exp (s • (exp (t • d X) * d Y * exp (t • -d X)))
  rw [← hd, h4, map_mul, map_mul, h6, NormedSpace.exp_units_conj, ← hd]
  rfl

/-- **Proposition 5.2** (ii). Let `G` be a closed group of invertible operators on a real vector
space `V` of finite dimension whose Lie algebra is a real form of `𝔣₄`, compact or not: its
complexification is of type `F₄`. Let `H` be a connected topological group with a homomorphism
`p : H → G` that is a covering map. Then every continuous homomorphism from `H` to the group of the
linear maps that keep the Minkowski form is trivial.

Every connected Lie group whose Lie algebra is a real form of `𝔣₄` is such an `H`: it covers its
image under the adjoint representation. This last fact is not proved here. -/
theorem no_minkowski_covering {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V] {G : Subgroup (V →L[ℝ] V)ˣ}
    (hG : IsClosed (G : Set (V →L[ℝ] V)ˣ))
    (hL : IsTypeF4 ℂ (ℂ ⊗[ℝ] lieAlg ContinuousLinearMap.norm_id_le G hG))
    [ConnectedSpace H] {p : H →* G} (hp : IsCoveringMap p)
    (π : H →* (((Fin 25 → ℝ) × ℝ) →L[ℝ] ((Fin 25 → ℝ) × ℝ))) (hπ : Continuous π)
    (h : ∀ g x y, minkowski (π g x) (π g y) = minkowski x y) : π = 1 := by
  obtain ⟨E, δ, -, h1, h2⟩ := exists_differential_covering (C := ((Fin 25 → ℝ) × ℝ) →L[ℝ] _)
    ContinuousLinearMap.norm_id_le hG hp π hπ
  have h3 : δ = 0 := differential_eq_zero hL δ fun X x y => by rw [← h2]; exact h _ x y
  have h4 : Subgroup.closure (Set.range E) ≤ π.ker := by
    rw [Subgroup.closure_le]
    rintro _ ⟨X, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, h2, h3, zero_apply, NormedSpace.exp_zero]
  refine MonoidHom.ext fun g => ?_
  exact h4 (h1 ▸ Subgroup.mem_top g)

/-- **Proposition 5.2** (ii) for the closed connected groups of operators whose Lie algebra is a
real form of `𝔣₄`. -/
theorem no_minkowski_closed_group {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V] {G : Subgroup (V →L[ℝ] V)ˣ}
    (hG : IsClosed (G : Set (V →L[ℝ] V)ˣ)) (hc : IsConnected (G : Set (V →L[ℝ] V)ˣ))
    (hL : IsTypeF4 ℂ (ℂ ⊗[ℝ] lieAlg ContinuousLinearMap.norm_id_le G hG))
    (π : G →* (((Fin 25 → ℝ) × ℝ) →L[ℝ] ((Fin 25 → ℝ) × ℝ))) (hπ : Continuous π)
    (h : ∀ g x y, minkowski (π g x) (π g y) = minkowski x y) : π = 1 :=
  have : ConnectedSpace G := Subtype.connectedSpace hc
  have hk : IsDiscrete ((MonoidHom.id G).ker : Set G) := by
    rw [MonoidHom.ker_id, Subgroup.coe_bot]
    exact Set.subsingleton_singleton.isDiscrete
  no_minkowski_covering hG hL (p := MonoidHom.id G)
    (IsQuotientCoveringMap.isCoveringMap _ _
      (IsQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom (f := MonoidHom.id G)
        .id hk)) π hπ h

end TripleCoincidence
