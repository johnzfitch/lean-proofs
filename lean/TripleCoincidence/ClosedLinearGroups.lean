/-
"The Triple Coincidence at c = 26", Proposition 5.2 (ii): closed linear groups and their Lie
algebras.

Let `A` be a Banach algebra of finite dimension over `ℝ`, for example the operators on a real
vector space, and let `G` be a closed subgroup of the group of the invertible elements of `A`. Its
Lie algebra `lieAlg` is the set of the `X` in `A` with `e^{tX}` in `G` for all `t`. This file proves
the theorem of von Neumann and Cartan in the form that Proposition 5.2 (ii) needs. The set `lieAlg`
is a Lie subalgebra of `A`. The exponentials of `lieAlg` fill a neighbourhood of `1` in `G`
(`eventually_exists_exp`), and they generate `G` if `G` is connected (`closure_exp_eq`).

For the neighbourhood, choose a complement `W` of `lieAlg` in `A`. Near `1` every element of `G` is
`e^X e^Y` with small `X` in `lieAlg` and small `Y` in `W`, by the inverse function theorem. If
`Y ≠ 0` for elements arbitrarily near to `1`, a limit `Z` of the directions `Y / ‖Y‖` lies in `W`
and in `lieAlg`, which is impossible for a vector of length `1`.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.OpenSubgroup
import TripleCoincidence.OneParameter

namespace TripleCoincidence

open NormedSpace (exp)
open Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-! ### The exponential as an invertible element -/

lemma exp_mul_exp_neg (X : A) : exp X * exp (-X) = 1 := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ A
  rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl X)), add_neg_cancel,
    NormedSpace.exp_zero]

/-- The exponential of `X`, as an invertible element. -/
noncomputable def expUnit (X : A) : Aˣ where
  val := exp X
  inv := exp (-X)
  val_inv := exp_mul_exp_neg X
  inv_val := by simpa using exp_mul_exp_neg (-X)

@[simp] lemma val_expUnit (X : A) : (expUnit X : A) = exp X := rfl

lemma expUnit_zero : expUnit (0 : A) = 1 := Units.ext NormedSpace.exp_zero

lemma expUnit_neg (X : A) : expUnit (-X) = (expUnit X)⁻¹ := Units.ext rfl

lemma expUnit_nsmul (n : ℕ) (X : A) : expUnit (n • X) = expUnit X ^ n := Units.ext (by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ A
  rw [Units.val_pow_eq_pow_val, val_expUnit, val_expUnit, NormedSpace.exp_nsmul])

lemma expUnit_zsmul (n : ℤ) (X : A) : expUnit (n • X) = expUnit X ^ n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [natCast_zsmul, zpow_natCast, expUnit_nsmul]
  · rw [neg_smul, natCast_zsmul, zpow_neg, zpow_natCast, expUnit_neg, expUnit_nsmul]

lemma expUnit_conj (g : Aˣ) (X : A) : expUnit (g * X * ↑g⁻¹) = g * expUnit X * g⁻¹ := Units.ext (by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ A
  exact NormedSpace.exp_units_conj g X)

lemma continuous_expUnit : Continuous (expUnit : A → Aˣ) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ A
  rw [Units.isOpenEmbedding_val.isInducing.continuous_iff]
  exact NormedSpace.exp_continuous

/-! ### The Lie algebra -/

/-- If small elements `Y` have `e^Y` in a closed group `G` and their directions converge to `Z`,
the one-parameter group `e^{tZ}` lies in `G`. -/
lemma expUnit_smul_mem_of_tendsto {G : Subgroup Aˣ} (hG : IsClosed (G : Set Aˣ)) {ι : Type*}
    {l : Filter ι} [l.NeBot] {Y : ι → A} {Z : A} (hY : Tendsto Y l (𝓝 0))
    (h0 : ∀ᶠ i in l, Y i ≠ 0) (hYG : ∀ᶠ i in l, expUnit (Y i) ∈ G)
    (hZ : Tendsto (fun i => ‖Y i‖⁻¹ • Y i) l (𝓝 Z)) (t : ℝ) : expUnit (t • Z) ∈ G := by
  have h1 : Tendsto (fun i => (⌊t / ‖Y i‖⌋ : ℝ) * ‖Y i‖) l (𝓝 t) := by
    have h2 : Tendsto (fun i => t - ‖Y i‖) l (𝓝 t) := by simpa using hY.norm.const_sub t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_ ?_
    · filter_upwards [h0] with i hi
      have hi' : 0 < ‖Y i‖ := norm_pos_iff.2 hi
      have h3 := (Int.lt_floor_add_one (t / ‖Y i‖)).le
      rw [div_le_iff₀ hi'] at h3
      linarith
    · filter_upwards [h0] with i hi
      have hi' : 0 < ‖Y i‖ := norm_pos_iff.2 hi
      have h3 := Int.floor_le (t / ‖Y i‖)
      rwa [le_div_iff₀ hi'] at h3
  have h2 : Tendsto (fun i => ⌊t / ‖Y i‖⌋ • Y i) l (𝓝 (t • Z)) := by
    refine (h1.smul hZ).congr' ?_
    filter_upwards [h0] with i hi
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hi), mul_one,
      Int.cast_smul_eq_zsmul]
  refine hG.mem_of_tendsto ((continuous_expUnit.tendsto _).comp h2) ?_
  filter_upwards [hYG] with i hi
  rw [Function.comp_apply, expUnit_zsmul]
  exact G.zpow_mem hi _

/-- If a curve in a closed group `G` has the value `1` and the velocity `Z` at `0`, then `e^Z` lies
in `G`. -/
lemma expUnit_mem_of_hasDerivAt (hA : ‖(1 : A)‖ ≤ 1) {G : Subgroup Aˣ} (hG : IsClosed (G : Set Aˣ))
    {c : ℝ → Aˣ} (hc : ∀ t, c t ∈ G) (h0 : c 0 = 1) {Z : A}
    (hd : HasDerivAt (fun t => (c t : A)) Z 0) : expUnit Z ∈ G := by
  have h1 := tendsto_pow_exp hA (c := fun t => (c t : A)) (by simp [h0]) hd
  have h2 : Tendsto (fun n : ℕ => c ((n : ℝ) + 1)⁻¹ ^ (n + 1)) atTop (𝓝 (expUnit Z)) := by
    rw [Units.isOpenEmbedding_val.isInducing.tendsto_nhds_iff]
    exact h1.congr fun n => by simp
  exact hG.mem_of_tendsto h2 (Eventually.of_forall fun n => G.pow_mem (hc _) _)

variable [FiniteDimensional ℝ A]

/-- The Lie algebra of a closed subgroup `G` of the group of the invertible elements of a Banach
algebra: the set of the `X` with `e^{tX}` in `G` for all real `t`. It is a Lie subalgebra. -/
def lieAlg (hA : ‖(1 : A)‖ ≤ 1) (G : Subgroup Aˣ) (hG : IsClosed (G : Set Aˣ)) :
    LieSubalgebra ℝ A :=
  let P : Submodule ℝ A :=
    { carrier := {X | ∀ t : ℝ, expUnit (t • X) ∈ G}
      zero_mem' := fun t => by rw [smul_zero, expUnit_zero]; exact G.one_mem
      smul_mem' := fun r X hX t => by rw [smul_smul]; exact hX _
      add_mem' := fun {X Y} hX hY t => by
        refine expUnit_mem_of_hasDerivAt hA hG
          (c := fun s => expUnit (s • t • X) * expUnit (s • t • Y))
          (fun s => ?_) (by simp [expUnit_zero]) ?_
        · rw [smul_smul, smul_smul]; exact G.mul_mem (hX _) (hY _)
        · refine ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) (t • X) 0).mul
            (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (t • Y) 0)).congr_deriv ?_
          simp only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul, smul_add] }
  { P with
    lie_mem' := fun {X Y} hX hY => by
      have h1 : ∀ t : ℝ, exp (t • X) * Y * exp (t • -X) ∈ P := fun t s => by
        have h2 : s • (exp (t • X) * Y * exp (t • -X)) =
            (expUnit (t • X) : A) * (s • Y) * ↑(expUnit (t • X))⁻¹ := by
          rw [mul_smul_comm, smul_mul_assoc, smul_neg]; rfl
        rw [h2, expUnit_conj]
        exact G.mul_mem (G.mul_mem (hX t) (hY s)) (G.inv_mem (hX t))
      have h3 := hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_conj X Y)
      refine P.closed_of_finiteDimensional.mem_of_tendsto h3 (Eventually.of_forall fun t => ?_)
      exact P.smul_mem _ (P.sub_mem (h1 _) (h1 _)) }

variable {G : Subgroup Aˣ}

lemma mem_lieAlg {hA : ‖(1 : A)‖ ≤ 1} {hG : IsClosed (G : Set Aˣ)} {X : A} :
    X ∈ lieAlg hA G hG ↔ ∀ t : ℝ, expUnit (t • X) ∈ G := Iff.rfl

lemma expUnit_mem {hA : ‖(1 : A)‖ ≤ 1} {hG : IsClosed (G : Set Aˣ)} {X : A}
    (hX : X ∈ lieAlg hA G hG) : expUnit X ∈ G := by simpa using hX 1

/-- The Lie algebra in the form of `exists_differential_linear`. -/
lemma mem_lieAlg_iff {hA : ‖(1 : A)‖ ≤ 1} {hG : IsClosed (G : Set Aˣ)} (X : A) :
    X ∈ lieAlg hA G hG ↔ ∀ t : ℝ, ∃ g ∈ G, (g : A) = exp (t • X) :=
  forall_congr' fun t => ⟨fun h => ⟨_, h, rfl⟩, fun ⟨g, hg, h⟩ => by
    rwa [show expUnit (t • X) = g from Units.ext h.symm]⟩

/-! ### The exponentials fill a neighbourhood of `1` -/

/-- The elements of a closed group `G` near `1` are the exponentials of the small elements of the
Lie algebra of `G`. -/
theorem eventually_exists_exp (hA : ‖(1 : A)‖ ≤ 1) (hG : IsClosed (G : Set Aˣ)) {U : Set A}
    (hU : U ∈ 𝓝 (0 : A)) :
    ∀ᶠ g : Aˣ in 𝓝 1, g ∈ G → ∃ X ∈ lieAlg hA G hG, X ∈ U ∧ expUnit X = g := by
  let P : Submodule ℝ A := (lieAlg hA G hG).toSubmodule
  obtain ⟨W, hW⟩ := P.exists_isCompl
  let e : (P × W) ≃L[ℝ] A := (Submodule.prodEquivOfIsCompl P W hW).toContinuousLinearEquiv
  let φ : P × W → A := fun z => exp (z.1 : A) * exp (z.2 : A)
  have hφ : HasStrictFDerivAt φ (e : (P × W) →L[ℝ] A) 0 := by
    have h1 : HasStrictFDerivAt (fun z : P × W => exp (z.1 : A))
        (P.subtypeL.comp (ContinuousLinearMap.fst ℝ P W)) 0 := by
      have h : HasStrictFDerivAt (exp : A → A) (1 : A →L[ℝ] A)
          ((P.subtypeL.comp (ContinuousLinearMap.fst ℝ P W)) 0) := by
        rw [map_zero]; exact hasStrictFDerivAt_exp_zero
      exact h.comp 0 (P.subtypeL.comp (ContinuousLinearMap.fst ℝ P W)).hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (fun z : P × W => exp (z.2 : A))
        (W.subtypeL.comp (ContinuousLinearMap.snd ℝ P W)) 0 := by
      have h : HasStrictFDerivAt (exp : A → A) (1 : A →L[ℝ] A)
          ((W.subtypeL.comp (ContinuousLinearMap.snd ℝ P W)) 0) := by
        rw [map_zero]; exact hasStrictFDerivAt_exp_zero
      exact h.comp 0 (W.subtypeL.comp (ContinuousLinearMap.snd ℝ P W)).hasStrictFDerivAt
    refine (h1.mul' h2).congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    simp [e, NormedSpace.exp_zero, add_comm]
  have hφ0 : φ 0 = 1 := by simp [φ, NormedSpace.exp_zero]
  let ψ : A → P × W := hφ.localInverse φ e 0
  have hψ : Tendsto (fun g : Aˣ => ψ (g : A)) (𝓝 1) (𝓝 0) := by
    have h1 := hφ.localInverse_tendsto
    rw [hφ0] at h1
    exact h1.comp (Units.continuous_val.tendsto 1)
  have hr : ∀ᶠ g : Aˣ in 𝓝 1, φ (ψ (g : A)) = g := by
    have h1 := hφ.eventually_right_inverse
    rw [hφ0] at h1
    exact (Units.continuous_val.tendsto (1 : Aˣ)).eventually h1
  have hX : Tendsto (fun g : Aˣ => ((ψ (g : A)).1 : A)) (𝓝 1) (𝓝 0) :=
    ((continuous_subtype_val.comp continuous_fst).tendsto (0 : P × W)).comp hψ
  have hY : Tendsto (fun g : Aˣ => ((ψ (g : A)).2 : A)) (𝓝 1) (𝓝 0) :=
    ((continuous_subtype_val.comp continuous_snd).tendsto (0 : P × W)).comp hψ
  -- near `1` the component in the complement vanishes
  suffices h : ∀ᶠ g : Aˣ in 𝓝 1, g ∈ G → ((ψ (g : A)).2 : A) = 0 by
    filter_upwards [h, hr, hX.eventually hU] with g h1 h2 h3 hg
    refine ⟨_, (ψ (g : A)).1.2, h3, Units.ext (Eq.trans ?_ h2)⟩
    change _ = exp ((ψ (g : A)).1 : A) * exp ((ψ (g : A)).2 : A)
    rw [h1 hg, NormedSpace.exp_zero, mul_one, val_expUnit]
  by_contra hcon
  rw [not_eventually] at hcon
  have hne : (𝓝 (1 : Aˣ) ⊓ 𝓟 {g | ¬(g ∈ G → ((ψ (g : A)).2 : A) = 0)}).NeBot :=
    frequently_mem_iff_neBot.1 hcon
  let l : Ultrafilter Aˣ := Ultrafilter.of (𝓝 (1 : Aˣ) ⊓
    𝓟 {g | ¬(g ∈ G → ((ψ (g : A)).2 : A) = 0)})
  have hl : (l : Filter Aˣ) ≤ 𝓝 1 := (Ultrafilter.of_le _).trans inf_le_left
  have hl' : ∀ᶠ g in (l : Filter Aˣ), g ∈ G ∧ ((ψ (g : A)).2 : A) ≠ 0 := by
    have h1 : {g | ¬(g ∈ G → ((ψ (g : A)).2 : A) = 0)} ∈ (l : Filter Aˣ) :=
      (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self _)
    filter_upwards [h1] with g hg
    exact Classical.not_imp.1 hg
  have hsph : IsCompact (Metric.sphere (0 : A) 1) :=
    haveI := FiniteDimensional.proper_real A
    isCompact_sphere 0 1
  obtain ⟨Z, hZ1, hZ⟩ := hsph.ultrafilter_le_nhds'
    (l.map fun g : Aˣ => ‖((ψ (g : A)).2 : A)‖⁻¹ • ((ψ (g : A)).2 : A)) (by
      rw [Ultrafilter.mem_map]
      filter_upwards [hl'] with g hg
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hg.2)])
  have hZ' : Tendsto (fun g : Aˣ => ‖((ψ (g : A)).2 : A)‖⁻¹ • ((ψ (g : A)).2 : A)) l (𝓝 Z) := hZ
  have hZP : Z ∈ P := fun t => by
    refine expUnit_smul_mem_of_tendsto hG (hY.mono_left hl) (hl'.mono fun g hg => hg.2) ?_ hZ' t
    filter_upwards [hl', hl hr] with g hg h2
    have h3 : expUnit ((ψ (g : A)).2 : A) = (expUnit ((ψ (g : A)).1 : A))⁻¹ * g := by
      rw [eq_inv_mul_iff_mul_eq]
      exact Units.ext h2
    rw [h3]
    exact G.mul_mem (G.inv_mem (expUnit_mem (ψ (g : A)).1.2)) hg.1
  have hZW : Z ∈ W := W.closed_of_finiteDimensional.mem_of_tendsto hZ'
    (Eventually.of_forall fun g => W.smul_mem _ (ψ (g : A)).2.2)
  have h0 : Z = 0 := Submodule.disjoint_def.1 hW.disjoint Z hZP hZW
  simp [h0] at hZ1

/-- A connected closed group is generated by the exponentials of its Lie algebra. -/
theorem closure_exp_eq (hA : ‖(1 : A)‖ ≤ 1) (hG : IsClosed (G : Set Aˣ))
    (hc : IsConnected (G : Set Aˣ)) :
    Subgroup.closure {g : Aˣ | ∃ X : lieAlg hA G hG, (g : A) = exp (X : A)} = G := by
  have hle : Subgroup.closure {g : Aˣ | ∃ X : lieAlg hA G hG, (g : A) = exp (X : A)} ≤ G := by
    rw [Subgroup.closure_le]
    rintro g ⟨X, hX⟩
    rw [show g = expUnit (X : A) from Units.ext hX]
    exact expUnit_mem X.2
  refine le_antisymm hle ?_
  set H := Subgroup.closure {g : Aˣ | ∃ X : lieAlg hA G hG, (g : A) = exp (X : A)} with hH
  have : ConnectedSpace G := Subtype.connectedSpace hc
  have hopen : IsOpen ((H.subgroupOf G : Subgroup G) : Set G) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    have h1 := (continuous_subtype_val.tendsto (1 : G)).eventually
      (eventually_exists_exp hA hG (U := Set.univ) univ_mem)
    filter_upwards [h1] with g hg
    obtain ⟨X, hX, -, h2⟩ := hg g.2
    change (g : Aˣ) ∈ H
    rw [← h2]
    exact Subgroup.subset_closure ⟨⟨X, hX⟩, rfl⟩
  have huniv := IsClopen.eq_univ ⟨Subgroup.isClosed_of_isOpen _ hopen, hopen⟩ ⟨1, H.one_mem⟩
  intro g hg
  have h1 : (⟨g, hg⟩ : G) ∈ ((H.subgroupOf G : Subgroup G) : Set G) := by
    rw [huniv]; trivial
  exact h1

end TripleCoincidence
