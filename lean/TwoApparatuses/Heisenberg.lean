/-
"Two Apparatuses", Theorem 3.2(i): the Heisenberg group `H₃(ℝ)`, the Schrödinger
representation `ρ_h` on `L²(ℝ)`, Schur's lemma for it and its irreducibility.

The number `a = 2πh` is used in place of `h`. Schur's lemma is proved with the Gaussians
`γ(w) = e^{-at²/2+wt}`. The orbit of `γ(0)` under `H₃(ℝ)` consists of multiples of the `γ(w)`. If
`T` commutes with `ρ`, then `⟨γ(0), T γ(w)⟩ e^{-w²/(4a)}` is an entire function of `w` whose
complex conjugate is entire too, hence it is constant, and this determines `T` up to a scalar.
-/
import TwoApparatuses.Gaussians
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Extend

namespace TwoApparatuses

open Complex MeasureTheory Filter Topology ComplexConjugate
open scoped Real InnerProductSpace UpperHalfPlane

/-! ### The Heisenberg group -/

/-- The Heisenberg group `H₃(ℝ)`: `⟨x, y, z⟩` stands for `exp(xP + yQ + zZ)`, where `[P,Q] = Z` and
`Z` is central. -/
@[ext]
structure Heis where
  /-- The coefficient of `P`. -/
  x : ℝ
  /-- The coefficient of `Q`. -/
  y : ℝ
  /-- The coefficient of `Z`. -/
  z : ℝ

namespace Heis

instance : One Heis := ⟨⟨0, 0, 0⟩⟩

/-- The product, by `exp(A) exp(B) = exp(A + B + [A,B]/2)`. -/
noncomputable instance : Mul Heis :=
  ⟨fun u v => ⟨u.x + v.x, u.y + v.y, u.z + v.z + (u.x * v.y - u.y * v.x) / 2⟩⟩

noncomputable instance : Inv Heis := ⟨fun u => ⟨-u.x, -u.y, -u.z⟩⟩

@[simp] lemma one_x : (1 : Heis).x = 0 := rfl
@[simp] lemma one_y : (1 : Heis).y = 0 := rfl
@[simp] lemma one_z : (1 : Heis).z = 0 := rfl
@[simp] lemma mul_x (u v : Heis) : (u * v).x = u.x + v.x := rfl
@[simp] lemma mul_y (u v : Heis) : (u * v).y = u.y + v.y := rfl
@[simp] lemma mul_z (u v : Heis) :
    (u * v).z = u.z + v.z + (u.x * v.y - u.y * v.x) / 2 := rfl
@[simp] lemma inv_x (u : Heis) : (u⁻¹).x = -u.x := rfl
@[simp] lemma inv_y (u : Heis) : (u⁻¹).y = -u.y := rfl
@[simp] lemma inv_z (u : Heis) : (u⁻¹).z = -u.z := rfl

noncomputable instance : Group Heis := Group.ofLeftAxioms
  (fun u v w => by ext <;> simp <;> ring) (fun u => by ext <;> simp)
  (fun u => by ext <;> simp; ring)

/-- The topology of `ℝ³`. -/
instance : TopologicalSpace Heis :=
  TopologicalSpace.induced (fun u => (u.x, u.y, u.z)) inferInstance

lemma continuous_coord : Continuous fun u : Heis => (u.x, u.y, u.z) := continuous_induced_dom

lemma continuous_x : Continuous Heis.x := continuous_fst.comp continuous_coord
lemma continuous_y : Continuous Heis.y := (continuous_fst.comp continuous_snd).comp continuous_coord
lemma continuous_z : Continuous Heis.z := (continuous_snd.comp continuous_snd).comp continuous_coord

lemma continuous_mk {X : Type*} [TopologicalSpace X] {f g h : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous fun t => (⟨f t, g t, h t⟩ : Heis) :=
  continuous_induced_rng.2 (hf.prodMk (hg.prodMk hh))

end Heis

/-- The product of the Heisenberg group in the coordinates `(x, y, z)`, `exp(xP + yQ + zZ)`. -/
theorem heis_mul (u v : Heis) : u * v =
    ⟨u.x + v.x, u.y + v.y, u.z + v.z + (u.x * v.y - u.y * v.x) / 2⟩ := rfl

/-- The commutator relation `exp(xP) exp(yQ) exp(xP)⁻¹ exp(yQ)⁻¹ = exp(xy Z)`, the group form of
`[P,Q] = Z`. -/
theorem heis_commutator (x y : ℝ) :
    (⟨x, 0, 0⟩ : Heis) * ⟨0, y, 0⟩ * (⟨x, 0, 0⟩ : Heis)⁻¹ * (⟨0, y, 0⟩ : Heis)⁻¹ =
      ⟨0, 0, x * y⟩ := by
  ext <;> simp; ring

/-- The elements `exp(zZ)` are central. -/
theorem heis_center (z : ℝ) (u : Heis) : (⟨0, 0, z⟩ : Heis) * u = u * ⟨0, 0, z⟩ := by
  ext <;> simp [add_comm]

/-! ### Representations by isometries -/

section Abstract

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A homomorphism from a group to the linear isometries of a Hilbert space has values in the
unitary group. -/
noncomputable def unitaryOfHom (φ : G →* (H →ₗᵢ[ℂ] H)) : G →* (H ≃ₗᵢ[ℂ] H) where
  toFun g := LinearIsometryEquiv.ofSurjective (φ g) fun v => ⟨φ g⁻¹ v, by
    have h := congrArg (fun T : H →ₗᵢ[ℂ] H => T v) (φ.map_mul g g⁻¹)
    simpa using h.symm⟩
  map_one' := by ext v; simp
  map_mul' g h := by
    ext v
    change φ (g * h) v = φ g (φ h v)
    rw [map_mul]; rfl

@[simp] lemma unitaryOfHom_apply (φ : G →* (H →ₗᵢ[ℂ] H)) (g : G) (v : H) :
    unitaryOfHom φ g v = φ g v := rfl

/-- A family of isometries converges strongly if it converges weakly on a set with dense span. -/
lemma tendsto_isometry {ι : Type*} {l : Filter ι} {U : ι → H →ₗᵢ[ℂ] H} {U₀ : H →ₗᵢ[ℂ] H}
    {s : Set H} (hs : Dense (Submodule.span ℂ s : Set H))
    (h : ∀ v ∈ s, Tendsto (fun i => ⟪U₀ v, U i v⟫_ℂ) l (𝓝 ⟪v, v⟫_ℂ)) (f : H) :
    Tendsto (fun i => U i f) l (𝓝 (U₀ f)) := by
  have h1 : ∀ v ∈ Submodule.span ℂ s, Tendsto (fun i => U i v) l (𝓝 (U₀ v)) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h2 : Tendsto (fun i => 2 * ‖v‖ ^ 2 - 2 * (⟪U₀ v, U i v⟫_ℂ).re) l (𝓝 0) := by
        have h3 := ((continuous_re.tendsto _).comp (h v hv)).const_mul 2 |>.const_sub (2 * ‖v‖ ^ 2)
        have h4 : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
        rw [h4, sub_self] at h3
        exact h3
      have h5 : ∀ i, ‖U i v - U₀ v‖ = √(2 * ‖v‖ ^ 2 - 2 * (⟪U₀ v, U i v⟫_ℂ).re) := fun i => by
        have h6 : ‖U i v - U₀ v‖ ^ 2 = 2 * ‖v‖ ^ 2 - 2 * (⟪U₀ v, U i v⟫_ℂ).re := by
          have h7 : RCLike.re ⟪U i v, U₀ v⟫_ℂ = (⟪U₀ v, U i v⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
          rw [@norm_sub_sq ℂ, h7, LinearIsometry.norm_map, LinearIsometry.norm_map]
          ring
        rw [← h6, Real.sqrt_sq (norm_nonneg _)]
      simp only [h5]
      simpa using h2.sqrt
    | zero => simp [tendsto_const_nhds]
    | add v w _ _ hv hw => simpa using hv.add hw
    | smul c v _ hv => simpa using hv.const_smul c
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v, hv1, hv2⟩ := Metric.dense_iff.1 hs f (ε / 3) (by positivity)
  rw [Metric.mem_ball, dist_eq_norm] at hv1
  filter_upwards [Metric.tendsto_nhds.1 (h1 v hv2) (ε / 3) (by positivity)] with i hi
  rw [dist_eq_norm] at hi ⊢
  have e : U i f - U₀ f = (U i v - U₀ v) - U i (v - f) + U₀ (v - f) := by
    rw [map_sub, map_sub]; abel
  rw [e]
  calc _ ≤ ‖U i v - U₀ v‖ + ‖U i (v - f)‖ + ‖U₀ (v - f)‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [LinearIsometry.norm_map, LinearIsometry.norm_map]; gcongr
    _ = ε := by ring

/-- A unitary representation is irreducible if the space is not zero and the only closed invariant
subspaces are `0` and the whole space. -/
def IsIrred (R : G →* (H ≃ₗᵢ[ℂ] H)) : Prop :=
  Nontrivial H ∧ ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ g, ∀ f ∈ K, R g f ∈ K) →
    K = ⊥ ∨ K = ⊤

/-- If only the scalars commute with a unitary representation, then it is irreducible. -/
lemma isIrred_of_commutant [CompleteSpace H] [Nontrivial H] {R : G →* (H ≃ₗᵢ[ℂ] H)}
    (h : ∀ T : H →L[ℂ] H, (∀ g f, T (R g f) = R g (T f)) → ∃ c : ℂ, ∀ f, T f = c • f) :
    IsIrred R := by
  refine ⟨inferInstance, fun K hK hinv => ?_⟩
  have : CompleteSpace K := hK.completeSpace_coe
  have h1 : ∀ g, ∀ f ∈ Kᗮ, R g f ∈ Kᗮ := by
    intro g f hf
    rw [Submodule.mem_orthogonal] at hf ⊢
    intro u hu
    have h2 : u = R g (R g⁻¹ u) := by simp
    rw [h2, LinearIsometryEquiv.inner_map_map]
    exact hf _ (hinv _ _ hu)
  obtain ⟨c, hc⟩ := h K.starProjection fun g f => by
    have h3 : R g f = R g (K.starProjection f) + R g (f - K.starProjection f) := by
      rw [← map_add]; congr 1; abel
    rw [h3, map_add, Submodule.starProjection_eq_self_iff.2
      (hinv g _ (Submodule.starProjection_apply_mem _ _)),
      (Submodule.starProjection_apply_eq_zero_iff K).2
        (h1 g _ (Submodule.sub_starProjection_mem_orthogonal f)), add_zero]
  by_cases hc0 : c = 0
  · left
    rw [Submodule.eq_bot_iff]
    intro f hf
    have h4 := hc f
    rwa [Submodule.starProjection_eq_self_iff.2 hf, hc0, zero_smul] at h4
  · right
    rw [Submodule.eq_top_iff']
    intro f
    have h4 : f = c⁻¹ • K.starProjection f := by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [h4]
    exact K.smul_mem _ (Submodule.starProjection_apply_mem _ _)

end Abstract

/-! ### The Schrödinger representation -/

/-- The factor `e^{ia(z + yt + xy/2)}`. -/
noncomputable def weylPhase (a : ℝ) (u : Heis) (t : ℝ) : ℂ :=
  exp ((a * (u.z + u.y * t + u.x * u.y / 2) : ℝ) * I)

lemma norm_weylPhase (a : ℝ) (u : Heis) (t : ℝ) : ‖weylPhase a u t‖ = 1 := norm_exp_ofReal_mul_I _

lemma continuous_weylPhase (a : ℝ) (u : Heis) : Continuous (weylPhase a u) := by
  unfold weylPhase; fun_prop

lemma ae_shift {p : ℝ → Prop} (h : ∀ᵐ t, p t) (x : ℝ) : ∀ᵐ t, p (t + x) :=
  (measurePreserving_add_right volume x).quasiMeasurePreserving.ae h

lemma memLp_schr (a : ℝ) (u : Heis) (f : L2R) :
    MemLp (fun t => weylPhase a u t * f (t + u.x)) 2 := by
  have h1 : MemLp (fun t => f (t + u.x)) 2 :=
    (Lp.memLp f).comp_measurePreserving (measurePreserving_add_right volume u.x)
  refine h1.of_le ((continuous_weylPhase a u).aestronglyMeasurable.mul h1.aestronglyMeasurable)
    (.of_forall fun t => ?_)
  rw [norm_mul, norm_weylPhase, one_mul]

lemma norm_schr (a : ℝ) (u : Heis) (f : L2R) : ‖(memLp_schr a u f).toLp _‖ = ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  congr 1
  rw [← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f)
    (measurePreserving_add_right volume u.x)]
  refine eLpNorm_congr_norm_ae (memLp_schr a u f).aestronglyMeasurable
    ((Lp.memLp f).comp_measurePreserving
      (measurePreserving_add_right volume u.x)).aestronglyMeasurable (.of_forall fun t => ?_)
  rw [norm_mul, norm_weylPhase, one_mul, Function.comp_apply]

/-- The Schrödinger representation as a homomorphism to the linear isometries. -/
noncomputable def schrHom (a : ℝ) : Heis →* (L2R →ₗᵢ[ℂ] L2R) where
  toFun u :=
    { toFun := fun f => (memLp_schr a u f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_shift (Lp.coeFn_add f g) u.x] with t ht
        rw [ht]; simp only [Pi.add_apply]; ring
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_shift (Lp.coeFn_smul c f) u.x] with t ht
        rw [ht]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      norm_map' := norm_schr a u }
  map_one' := by
    ext f
    refine (MemLp.coeFn_toLp (memLp_schr a 1 f)).trans (.of_forall fun t => ?_)
    simp [weylPhase]
  map_mul' u v := by
    ext f
    refine (MemLp.coeFn_toLp (memLp_schr a (u * v) f)).trans (EventuallyEq.symm ?_)
    refine (MemLp.coeFn_toLp (memLp_schr a u ((memLp_schr a v f).toLp _))).trans ?_
    filter_upwards [ae_shift (MemLp.coeFn_toLp (memLp_schr a v f)) u.x] with t ht
    rw [ht, ← mul_assoc, weylPhase, weylPhase, weylPhase, ← exp_add]
    simp only [Heis.mul_x, Heis.mul_y, Heis.mul_z]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; ring

/-- **Theorem 3.2(i), the Schrödinger representation** `ρ_h` on `L²(ℝ)`, `a = 2πh`:
`(ρ_h(exp(xP + yQ + zZ)) f)(t) = e^{ia(z + yt + xy/2)} f(t + x)`. -/
noncomputable def schr (a : ℝ) : Heis →* (L2R ≃ₗᵢ[ℂ] L2R) := unitaryOfHom (schrHom a)

theorem schr_ae (a : ℝ) (u : Heis) (f : L2R) :
    schr a u f =ᵐ[volume] fun t => weylPhase a u t * f (t + u.x) :=
  (memLp_schr a u f).coeFn_toLp

/-- `(ρ_h(exp(xP)) f)(t) = f(t+x)`. -/
theorem schr_P (a x : ℝ) (f : L2R) : schr a ⟨x, 0, 0⟩ f =ᵐ[volume] fun t => f (t + x) :=
  (schr_ae a _ f).trans (.of_forall fun t => by simp [weylPhase])

/-- `(ρ_h(exp(yQ)) f)(t) = e^{2πihyt} f(t)`. -/
theorem schr_Q (h y : ℝ) (f : L2R) : schr (2 * π * h) ⟨0, y, 0⟩ f =ᵐ[volume]
    fun t => exp (2 * π * I * h * y * t) * f t :=
  (schr_ae _ _ f).trans (.of_forall fun t => by
    simp only [weylPhase, add_zero, zero_add, zero_mul, zero_div]
    congr 2; push_cast; ring)

/-- The central character of `ρ_h` is `χ_h(exp(zZ)) = e^{2πihz}`. -/
theorem schr_Z (h z : ℝ) (f : L2R) :
    schr (2 * π * h) ⟨0, 0, z⟩ f = exp (2 * π * I * h * z) • f := by
  ext1
  refine (schr_ae _ _ f).trans (EventuallyEq.symm ((Lp.coeFn_smul _ _).trans
    (.of_forall fun t => ?_)))
  simp only [weylPhase, Pi.smul_apply, smul_eq_mul, add_zero, zero_mul, zero_div]
  congr 2; push_cast; ring

lemma schr_center (a z : ℝ) (f : L2R) : schr a ⟨0, 0, z⟩ f = exp (a * z * I) • f := by
  ext1
  refine (schr_ae _ _ f).trans (EventuallyEq.symm ((Lp.coeFn_smul _ _).trans
    (.of_forall fun t => ?_)))
  simp only [weylPhase, Pi.smul_apply, smul_eq_mul, add_zero, zero_mul, zero_div]
  congr 2; push_cast; ring

variable {a : ℝ}

/-- The Schrödinger representation on Gaussians. -/
theorem schr_gvec (ha : 0 < a) (u : Heis) (τ : ℍ) (w : ℂ) : schr a u (gvec ha τ w) =
    exp (I * a * (u.z + u.x * u.y / 2) - I * a / 2 * conj (τ : ℂ) * u.x ^ 2 + w * u.x) •
      gvec ha τ (w + I * a * u.y - I * a * conj (τ : ℂ) * u.x) := by
  ext1
  refine (schr_ae a u _).trans (EventuallyEq.symm ((Lp.coeFn_smul _ _).trans ?_))
  filter_upwards [ae_shift (memLp_gauss ha τ w).coeFn_toLp u.x,
    (memLp_gauss ha τ (w + I * a * u.y - I * a * conj (τ : ℂ) * u.x)).coeFn_toLp] with t h1 h2
  rw [Pi.smul_apply, gvec, gvec, h1, h2, gauss, gauss, weylPhase, smul_eq_mul, ← exp_add,
    ← exp_add]
  congr 1
  push_cast; ring

/-! ### Density of the Gaussians -/

lemma dense_gvec_I (ha : 0 < a) :
    Dense (Submodule.span ℂ (Set.range (gvec ha UpperHalfPlane.I)) : Set L2R) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro f hf
  exact eq_zero_of_inner_gvec ha fun w =>
    Submodule.mem_orthogonal _ _ |>.1 hf _ (Submodule.subset_span ⟨w, rfl⟩)

/-- Bounded operators that agree on the Gaussians `γ(w) = e^{-at²/2+wt}` are equal. -/
lemma ext_gvec (ha : 0 < a) {T S : L2R →L[ℂ] L2R}
    (h : ∀ w, T (gvec ha UpperHalfPlane.I w) = S (gvec ha UpperHalfPlane.I w)) : T = S :=
  ContinuousLinearMap.ext_on (dense_gvec_I ha) (by rintro _ ⟨w, rfl⟩; exact h w)

lemma inner_gvec_I (ha : 0 < a) (w w' : ℂ) :
    ⟪gvec ha UpperHalfPlane.I w, gvec ha UpperHalfPlane.I w'⟫_ℂ =
      (π / a) ^ (1 / 2 : ℂ) * exp ((conj w + w') ^ 2 / (4 * a)) := by
  rw [inner_gvec, qb_I]

/-- The Schrödinger representation is strongly continuous. -/
theorem continuous_schr (ha : 0 < a) (f : L2R) : Continuous fun u => schr a u f := by
  rw [continuous_iff_continuousAt]
  intro u₀
  refine tendsto_isometry (U := fun u => schrHom a u) (U₀ := schrHom a u₀) (dense_gvec_I ha) ?_ f
  rintro _ ⟨w, rfl⟩
  have h1 : ∀ u, ⟪schrHom a u₀ (gvec ha UpperHalfPlane.I w),
      schrHom a u (gvec ha UpperHalfPlane.I w)⟫_ℂ = _ := fun u => by
    change ⟪schr a u₀ (gvec ha UpperHalfPlane.I w), schr a u (gvec ha UpperHalfPlane.I w)⟫_ℂ = _
    rw [schr_gvec, schr_gvec, inner_smul_left, inner_smul_right, inner_gvec_I]
  have h2 : ⟪gvec ha UpperHalfPlane.I w, gvec ha UpperHalfPlane.I w⟫_ℂ =
      ⟪schrHom a u₀ (gvec ha UpperHalfPlane.I w), schrHom a u₀ (gvec ha UpperHalfPlane.I w)⟫_ℂ :=
    (LinearIsometry.inner_map_map _ _ _).symm
  rw [h2]
  simp only [h1]
  have hx := Heis.continuous_x
  have hy := Heis.continuous_y
  have hz := Heis.continuous_z
  refine Continuous.tendsto ?_ u₀
  fun_prop

/-! ### Schur's lemma -/

/-- For `f` in `L²(ℝ)` the function `w ↦ ⟨f, γ(w)⟩` is entire. -/
lemma differentiable_inner_gvec (ha : 0 < a) (f : L2R) :
    Differentiable ℂ fun w => ⟪f, gvec ha UpperHalfPlane.I w⟫_ℂ := by
  have h0 : ∀ w, ⟪f, gvec ha UpperHalfPlane.I w⟫_ℂ =
      ∫ t, conj (f t) * gauss a UpperHalfPlane.I w t := fun w => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_gauss ha UpperHalfPlane.I w).coeFn_toLp] with t ht
    rw [gvec, ht, RCLike.inner_apply, mul_comm]
  have hf : MemLp (fun t => conj (f t)) 2 := (Lp.memLp f).star
  intro w₀
  simp only [h0]
  set M : ℝ := ‖w₀‖ + 2 with hM
  have hb : ∀ s : ℝ, Integrable fun t => ‖conj (f t) * gauss a UpperHalfPlane.I s t‖ := fun s =>
    (hf.integrable_mul (memLp_gauss ha UpperHalfPlane.I s)).norm
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ one_pos)
    (F := fun w t => conj (f t) * gauss a UpperHalfPlane.I w t)
    (F' := fun w t => conj (f t) * (t * gauss a UpperHalfPlane.I w t))
    (bound := fun t => ‖conj (f t) * gauss a UpperHalfPlane.I M t‖ +
      ‖conj (f t) * gauss a UpperHalfPlane.I (-M : ℝ) t‖)
    (.of_forall fun w => hf.aestronglyMeasurable.mul
      (memLp_gauss ha UpperHalfPlane.I w).aestronglyMeasurable)
    (hf.integrable_mul (memLp_gauss ha UpperHalfPlane.I w₀))
    (hf.aestronglyMeasurable.mul
      (continuous_ofReal.mul (continuous_gauss _ _)).aestronglyMeasurable)
    (.of_forall fun t w hw => ?_) ((hb M).add (hb (-M)))
    (.of_forall fun t w _ => ?_)).2.differentiableAt
  · rw [norm_mul, norm_mul, norm_mul, norm_mul (conj (f t)), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 : ∀ s : ℂ, ‖gauss a UpperHalfPlane.I s t‖ = Real.exp (-(a / 2) * t ^ 2 + s.re * t) := by
      intro s
      have : (-(a / 2) * t ^ 2 + s * t : ℂ) = ((-(a / 2) * t ^ 2 : ℝ) : ℂ) + (t : ℝ) * s := by
        push_cast; ring
      rw [gauss_I, norm_exp, this, add_re, ofReal_re, re_ofReal_mul]
      congr 1; ring
    rw [h1, h1, h1, norm_real, Real.norm_eq_abs, ofReal_re, ofReal_re]
    have hw1 : |w.re| ≤ ‖w₀‖ + 1 := by
      refine (abs_re_le_norm w).trans ?_
      have h2 := norm_sub_norm_le w w₀
      rw [Metric.mem_ball, dist_eq_norm] at hw
      linarith
    have h3 : |t| ≤ Real.exp |t| := (Real.add_one_le_exp |t|).trans' (by linarith)
    have h4 : w.re * t ≤ (‖w₀‖ + 1) * |t| :=
      (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    calc |t| * Real.exp (-(a / 2) * t ^ 2 + w.re * t) ≤
          Real.exp |t| * Real.exp (-(a / 2) * t ^ 2 + (‖w₀‖ + 1) * |t|) := by gcongr
      _ = Real.exp (-(a / 2) * t ^ 2 + M * |t|) := by
          rw [← Real.exp_add]; congr 1; rw [hM]; ring
      _ ≤ _ := by
          rcases le_total 0 t with ht | ht
          · rw [abs_of_nonneg ht]
            exact le_add_of_nonneg_right (Real.exp_pos _).le
          · rw [abs_of_nonpos ht, mul_neg, ← neg_mul]
            exact le_add_of_nonneg_left (Real.exp_pos _).le
  · simp only [gauss_I]
    have h1 : HasDerivAt (fun w : ℂ => -(a / 2) * (t : ℂ) ^ 2 + w * t) (t : ℂ) w := by
      simpa using ((hasDerivAt_id w).mul_const (t : ℂ)).const_add (-(a / 2) * (t : ℂ) ^ 2)
    exact (h1.cexp.congr_deriv (by ring)).const_mul _

/-- An entire function whose complex conjugate is entire is constant. -/
lemma const_of_differentiable_conj {G : ℂ → ℂ} (h1 : Differentiable ℂ G)
    (h2 : Differentiable ℂ fun w => conj (G w)) (w : ℂ) : G w = G 0 := by
  refine is_const_of_deriv_eq_zero h1 (fun w => ?_) w 0
  have e1 := (h1 w).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have e2 := (h2 w).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have e3 := (conjCLE.toContinuousLinearMap.hasFDerivAt (x := G w)).comp w e1
  have e4 := e3.unique e2
  have e5 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) e4
  have e6 := congrArg (fun L : ℂ →L[ℝ] ℂ => L I) e4
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] at e5 e6
  change conj (deriv G w) = _ at e5
  change conj (I * deriv G w) = _ at e6
  rw [map_mul, conj_I, e5] at e6
  have e7 : deriv (fun w => conj (G w)) w = 0 := by
    have : 2 * I * deriv (fun w => conj (G w)) w = 0 := by linear_combination -e6
    simpa using this
  rw [e7] at e5
  simpa only [map_eq_zero] using e5

lemma schr_inner (a : ℝ) (u : Heis) (f g : L2R) : ⟪schr a u f, g⟫_ℂ = ⟪f, schr a u⁻¹ g⟫_ℂ := by
  rw [← LinearIsometryEquiv.inner_map_map (schr a u) f]
  simp

/-- The point of the Heisenberg group that moves `γ(0)` to a multiple of `γ(w)`: `w = -ax + iay`. -/
noncomputable def heisOf (a : ℝ) (w : ℂ) : Heis := ⟨-(w.re / a), w.im / a, 0⟩

lemma schr_heisOf (ha : 0 < a) (w : ℂ) : schr a (heisOf a w) (gvec ha UpperHalfPlane.I 0) =
    exp (-(w.re * w.im / (2 * a)) * I - w.re ^ 2 / (2 * a)) • gvec ha UpperHalfPlane.I w := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [schr_gvec, UpperHalfPlane.coe_I, conj_I]
  congr 2
  · simp only [heisOf]
    push_cast
    field_simp
    linear_combination ((w.re : ℂ) ^ 2) * I_sq
  · simp only [heisOf]
    push_cast
    have h : (w.re : ℂ) + w.im * I = w := re_add_im w
    field_simp
    linear_combination h - (w.re : ℂ) * I_sq

/-- **Schur's lemma for the Schrödinger representation**, `h > 0`: a bounded operator that commutes
with `ρ_h` is a scalar. -/
theorem schr_schur (ha : 0 < a) {T : L2R →L[ℂ] L2R}
    (hT : ∀ u f, T (schr a u f) = schr a u (T f)) : ∃ c : ℂ, ∀ f, T f = c • f := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set g : ℂ → L2R := gvec ha UpperHalfPlane.I with hg
  set C₀ : ℂ := (π / a) ^ (1 / 2 : ℂ) with hC₀
  have hC₀' : C₀ ≠ 0 := by
    rw [hC₀, Ne, cpow_eq_zero_iff]
    have : (π : ℂ) / a ≠ 0 := div_ne_zero (by exact_mod_cast Real.pi_ne_zero) ha'
    simp [this]
  -- the entire function `G`
  set G : ℂ → ℂ := fun w => ⟪g 0, T (g w)⟫_ℂ * exp (-w ^ 2 / (4 * a)) with hG
  have d1 : Differentiable ℂ G := by
    have h1 : ∀ w, ⟪g 0, T (g w)⟫_ℂ = ⟪(ContinuousLinearMap.adjoint T) (g 0), g w⟫_ℂ := fun w =>
      (ContinuousLinearMap.adjoint_inner_left T (g w) (g 0)).symm
    simp only [hG, h1]
    exact (differentiable_inner_gvec ha _).mul (by fun_prop)
  have h2 : ∀ w, conj (G w) = ⟪T (g 0), g (-w)⟫_ℂ * exp (-w ^ 2 / (4 * a)) := by
    intro w
    have e1 := schr_heisOf ha w
    have e2 := schr_heisOf ha (-w)
    have e3 : heisOf a (-w) = (heisOf a w)⁻¹ := by
      ext <;> simp [heisOf] <;> ring
    set E : ℂ := exp (-(w.re * w.im / (2 * a)) * I - w.re ^ 2 / (2 * a)) with hE
    have e4 : exp (-(((-w).re : ℂ) * (-w).im / (2 * a)) * I - ((-w).re : ℂ) ^ 2 / (2 * a)) = E := by
      rw [hE]; congr 1; simp only [neg_re, neg_im]; push_cast; ring
    rw [e4, e3] at e2
    -- `E ⟨γ(0), T γ(w)⟩ = conj E ⟨γ(-w), T γ(0)⟩`
    have e5 : E * ⟪g 0, T (g w)⟫_ℂ = conj E * ⟪g (-w), T (g 0)⟫_ℂ := by
      rw [← inner_smul_right, ← map_smul, ← e1, hT, ← inner_smul_left, ← e2, schr_inner, inv_inv]
    have e6 : conj E * ⟪T (g w), g 0⟫_ℂ = E * ⟪T (g 0), g (-w)⟫_ℂ := by
      have := congrArg conj e5
      rwa [map_mul, map_mul, conj_conj, inner_conj_symm, inner_conj_symm] at this
    have hE0 : conj E ≠ 0 := by rw [hE, ← exp_conj]; exact exp_ne_zero _
    have e7 : E * exp (-conj w ^ 2 / (4 * a)) = conj E * exp (-w ^ 2 / (4 * a)) := by
      have h : w ^ 2 = ((w.re : ℂ) + w.im * I) ^ 2 := by rw [re_add_im w]
      have h' : conj w = (w.re : ℂ) - w.im * I := by apply Complex.ext <;> simp
      rw [hE, ← exp_conj, ← exp_add, ← exp_add]
      congr 1
      simp only [map_sub, map_mul, map_neg, map_div₀, conj_ofReal, conj_I, map_pow, map_ofNat]
      rw [h', h]
      field_simp
      ring
    have e8 : conj (G w) = ⟪T (g w), g 0⟫_ℂ * exp (-conj w ^ 2 / (4 * a)) := by
      simp only [hG]
      rw [map_mul, ← exp_conj, inner_conj_symm]
      simp only [map_neg, map_div₀, map_mul, map_pow, conj_ofReal, map_ofNat]
    refine mul_left_cancel₀ hE0 ?_
    rw [e8]
    linear_combination exp (-conj w ^ 2 / (4 * a)) * e6 + ⟪T (g 0), g (-w)⟫_ℂ * e7
  have d2 : Differentiable ℂ fun w => conj (G w) := by
    simp only [h2]
    exact ((differentiable_inner_gvec ha _).comp differentiable_neg).mul (by fun_prop)
  -- `G` is constant, so `⟨γ(0), T γ(w)⟩ = c ⟨γ(0), γ(w)⟩`
  set c : ℂ := G 0 / C₀ with hc
  have h3 : ∀ w, ⟪g 0, T (g w)⟫_ℂ = c * ⟪g 0, g w⟫_ℂ := by
    intro w
    have h4 := const_of_differentiable_conj d1 d2 w
    have h5 : ⟪g 0, T (g w)⟫_ℂ = G w * exp (w ^ 2 / (4 * a)) := by
      simp only [hG]
      rw [mul_assoc, ← exp_add]
      have : -w ^ 2 / (4 * (a : ℂ)) + w ^ 2 / (4 * a) = 0 := by ring
      rw [this, exp_zero, mul_one]
    rw [h5, h4, hg, inner_gvec_I, map_zero, zero_add, hc, ← hC₀]
    field_simp
  -- the same with any Gaussian in the first place
  have h6 : ∀ w' w, ⟪g w', T (g w)⟫_ℂ = c * ⟪g w', g w⟫_ℂ := by
    intro w' w
    have e1 := schr_heisOf ha w'
    set E : ℂ := exp (-(w'.re * w'.im / (2 * a)) * I - w'.re ^ 2 / (2 * a)) with hE
    have hE0 : conj E ≠ 0 := by rw [hE, ← exp_conj]; exact exp_ne_zero _
    refine mul_left_cancel₀ hE0 ?_
    rw [mul_left_comm, ← inner_smul_left, ← inner_smul_left, ← e1, schr_inner, schr_inner, ← hT,
      schr_gvec ha _ UpperHalfPlane.I w, map_smul, inner_smul_right, inner_smul_right]
    rw [mul_left_comm c]
    congr 1
    exact h3 _
  refine ⟨c, fun f => ?_⟩
  have h7 : T = c • ContinuousLinearMap.id ℂ L2R := by
    refine ext_gvec ha fun w => ?_
    rw [← sub_eq_zero]
    refine eq_zero_of_inner_gvec ha fun w' => ?_
    rw [inner_sub_right]
    simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
    rw [sub_eq_zero]
    exact h6 w' w
  rw [h7]; rfl

end TwoApparatuses
