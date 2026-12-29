/-
"The Triple Coincidence at c = 26", Theorem 2.1 and Propositions 2.2 and 5.2: `F₄ = Aut(J₃(𝕆))` as a
compact connected group, and the differential of its homomorphisms.

`F₄` has the topology of operators on `J₃(𝕆)`; it is compact. The exponential `𝔣₄ → F₄` is
surjective (`expF_surjective`), because every automorphism is conjugate to an element of the torus,
which is proved in the library `RotationSeparation`. So `F₄` is connected. A continuous
homomorphism from `F₄` to the invertible elements of a Banach algebra has a differential
(`exists_differential`): additivity follows from the product formula of Lie, and the compatibility
with the brackets from the derivative of `Ad(e^{tD}) E`.
-/
import TripleCoincidence.OddMaps
import TripleCoincidence.OneParameter
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Connected.PathConnected

namespace TripleCoincidence

open AlbertPairChannels AlbertPairChannels.J
open RotationSeparation (torAut ang circ cpt isRot_O planes coordEquiv co dg_torM torM
  co_torM ang_smul continuous_circ H3)
open RotationSeparation.Oct
open Filter Topology
open NormedSpace (exp)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The topology of `F₄` -/

/-- The topology of `F₄`, as a group of operators on `J`. -/
noncomputable instance topF4 : TopologicalSpace F4 := .induced F4.toCLM inferInstance

lemma isInducing_toCLM : IsInducing F4.toCLM := ⟨rfl⟩

lemma toCLM_injective : Function.Injective F4.toCLM := fun _ _ h =>
  F4.ext fun x => congrArg (fun A : J →L[ℝ] J => A x) h

lemma continuous_F4_iff {X : Type*} [TopologicalSpace X] {f : X → F4} :
    Continuous f ↔ ∀ x, Continuous fun t => f t x := by
  rw [isInducing_toCLM.continuous_iff, continuous_clm_apply]
  rfl

instance : IsTopologicalGroup F4 where
  continuous_mul := by
    rw [isInducing_toCLM.continuous_iff]
    exact (isInducing_toCLM.continuous.comp continuous_fst).mul
      (isInducing_toCLM.continuous.comp continuous_snd)
  continuous_inv := by
    rw [isInducing_toCLM.continuous_iff, continuous_iff_continuousAt]
    intro g
    have h1 : F4.toCLM ∘ (fun g : F4 => g⁻¹) = Ring.inverse ∘ F4.toCLM := funext fun g =>
      (Ring.inverse_unit (F4.toU g)).symm
    rw [h1]
    exact ContinuousAt.comp (NormedRing.inverse_continuousAt (F4.toU g))
      isInducing_toCLM.continuous.continuousAt

/-- `F₄` is compact. -/
instance : CompactSpace F4 := by
  rw [← isCompact_univ_iff, isInducing_toCLM.isCompact_iff, Set.image_univ]
  exact isCompact_range_toCLM

/-! ### The exponential of `F₄` -/

/-- The exponential `𝔣₄ → F₄`. -/
noncomputable def expF (D : DerJ) : F4 := (exp_mem_F4 (toC_mem_derC.2 D.2)).choose

lemma toCLM_expF (D : DerJ) : F4.toCLM (expF D) = exp (toC D.1) :=
  (exp_mem_F4 (toC_mem_derC.2 D.2)).choose_spec

lemma toCLM_expF_smul (t : ℝ) (D : DerJ) : F4.toCLM (expF (t • D)) = exp (t • toC D.1) := by
  rw [toCLM_expF]
  exact congrArg exp (map_smul toC t D.1)

lemma expF_zero : expF 0 = 1 := toCLM_injective (by
  rw [toCLM_expF]
  change exp (toC 0) = 1
  rw [map_zero, NormedSpace.exp_zero])

lemma expF_add_smul (s t : ℝ) (D : DerJ) : expF ((s + t) • D) = expF (s • D) * expF (t • D) :=
  toCLM_injective (by
    let _ := NormedAlgebra.restrictScalars ℚ ℝ (J →L[ℝ] J)
    rw [toCLM_mul, toCLM_expF_smul, toCLM_expF_smul, toCLM_expF_smul, add_smul]
    exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t))

lemma continuous_expF_smul (D : DerJ) : Continuous fun t : ℝ => expF (t • D) := by
  rw [isInducing_toCLM.continuous_iff]
  have h : F4.toCLM ∘ (fun t : ℝ => expF (t • D)) = fun t => exp (t • toC D.1) :=
    funext fun t => toCLM_expF_smul t D
  rw [h]
  exact (differentiable_exp_smul_const (𝕂 := ℝ) (toC D.1)).continuous

lemma expF_rhoD (g : F4) (D : DerJ) : expF (rhoD g D) = g * expF D * g⁻¹ := toCLM_injective (by
  rw [toCLM_expF, toC_rhoD, exp_conj, ← toCLM_expF]; rfl)

/-- An operator whose one-parameter group consists of automorphisms is a derivation. -/
lemma mem_DerJ_of_exp {Y : J →L[ℝ] J} (h : ∀ t : ℝ, ∃ g : F4, F4.toCLM g = exp (t • Y)) :
    Y ∈ derC := by
  obtain ⟨r, hr, h1⟩ := exists_defect_eq_zero mulC
  have hp : 0 < ‖Y‖ + 1 := by positivity
  have hs : 0 < r / (‖Y‖ + 1) := by positivity
  have h2 : ‖(r / (‖Y‖ + 1)) • Y‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, div_mul_eq_mul_div, div_lt_iff₀ hp]
    nlinarith
  have h3 : (r / (‖Y‖ + 1)) • Y ∈ derC := mem_derC_iff.2 (h1 _ h2 fun x y => by
    obtain ⟨g, hg⟩ := h (r / (‖Y‖ + 1))
    rw [← hg]
    exact F4.map_mul g x y)
  have h4 := derC.smul_mem (r / (‖Y‖ + 1))⁻¹ h3
  rwa [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at h4

private lemma torAut_eq (t : Fin 4 → ℝ) (s : ℝ) (x : H3 .O) : torAut .O (s • t) x =
    (coordEquiv .O).symm
      (RotationSeparation.dg x.1, fun w => circ (s * ang w.1 t) * co w.1 x.1) := by
  rw [LinearEquiv.eq_symm_apply]
  refine Prod.ext (dg_torM _ x) (funext fun w => ?_)
  change co w.1 (torM _ x.1) = _
  rw [co_torM, ang_smul]

lemma tor_smul_continuous (t : Fin 4 → ℝ) : Continuous fun s : ℝ => tor (s • t) := by
  rw [continuous_F4_iff]
  intro x
  let f : (Fin 3 → ℝ) × (planes .O → ℂ) →ₗ[ℝ] J := (coordEquiv .O).symm.toLinearMap
  have h : ∀ s : ℝ, tor (s • t) x =
      f (RotationSeparation.dg x.1, fun w => circ (s * ang w.1 t) * co w.1 x.1) :=
    fun s => torAut_eq t s x
  simp only [h]
  refine f.continuous_of_finiteDimensional.comp (continuous_const.prodMk
    (continuous_pi fun w => ?_))
  exact (continuous_circ.comp (continuous_id.mul continuous_const)).mul continuous_const

/-- The exponential of `F₄` is surjective, since every automorphism is conjugate to an element of
the torus. -/
theorem expF_surjective : Function.Surjective expF := by
  intro g
  obtain ⟨h, t, -, ht⟩ := isRot_O (F4.toAut g)
  have ht' : g = F4.ofAut h * tor t * (F4.ofAut h)⁻¹ :=
    F4.ext fun x => LinearEquiv.congr_fun (congrArg Subtype.val ht) x
  obtain ⟨Y, hY⟩ := exists_eq_exp (f := fun s : ℝ => F4.toCLM (tor (s • t)))
    (isInducing_toCLM.continuous.comp (tor_smul_continuous t))
    (by rw [zero_smul, tor_zero]; rfl) (fun r s => by rw [add_smul, tor_add]; rfl)
  have h1 : Y ∈ derC := mem_DerJ_of_exp fun s => ⟨_, hY s⟩
  let D : DerJ := ⟨Y.toLinearMap, h1⟩
  have h2 : toC D.1 = Y := ContinuousLinearMap.ext fun _ => rfl
  have h3 : expF D = tor t := toCLM_injective (by
    have h4 := hY 1
    rw [one_smul, one_smul] at h4
    rw [toCLM_expF, h2, ← h4])
  exact ⟨rhoD (F4.ofAut h) D, by rw [expF_rhoD, h3, ht']⟩

/-- `F₄` is connected. -/
instance : PathConnectedSpace F4 where
  nonempty := ⟨1⟩
  joined := by
    have h : ∀ g : F4, Joined 1 g := fun g => by
      obtain ⟨D, rfl⟩ := expF_surjective g
      exact ⟨⟨⟨fun t => expF ((t : ℝ) • D),
        (continuous_expF_smul D).comp continuous_subtype_val⟩, by simp [expF_zero], by simp⟩⟩
    exact fun f g => (h f).symm.trans (h g)

/-! ### The differential of a homomorphism -/

section Differential

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- A continuous homomorphism from `F₄` to the units of a Banach algebra has a differential, a
homomorphism of Lie algebras `δ` with `π(e^D) = e^{δ(D)}`. -/
theorem exists_differential (hB : ‖(1 : B)‖ ≤ 1) (π : F4 →* B) (hπ : Continuous π) :
    ∃ δ : DerJ →ₗ⁅ℝ⁆ B, ∀ D, π (expF D) = exp (δ D) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ B
  let _ := NormedAlgebra.restrictScalars ℚ ℝ (J →L[ℝ] J)
  have h1 : ∀ D : DerJ, ∃ Y : B, ∀ t : ℝ, π (expF (t • D)) = exp (t • Y) := fun D =>
    exists_eq_exp (hπ.comp (continuous_expF_smul D))
      (by rw [zero_smul, expF_zero, map_one])
      fun s t => by
        rw [expF_add_smul, map_mul]
  choose d hd using h1
  have hsmul : ∀ (r : ℝ) D, d (r • D) = r • d D := fun r D => eq_of_exp_smul_eq fun t => by
    rw [← hd, smul_smul, hd, smul_smul]
  have hadd : ∀ D E, d (D + E) = d D + d E := fun D E => eq_of_exp_smul_eq fun t => by
    have h2 : Tendsto (fun n : ℕ => (expF (((n : ℝ) + 1)⁻¹ • (t • D)) *
        expF (((n : ℝ) + 1)⁻¹ • (t • E))) ^ (n + 1)) atTop (𝓝 (expF (t • (D + E)))) := by
      rw [isInducing_toCLM.tendsto_nhds_iff]
      have h3 := tendsto_mul_pow (B := J →L[ℝ] J) ContinuousLinearMap.norm_id_le
        (toC (t • D).1) (toC (t • E).1)
      have h4 : toC (t • D).1 + toC (t • E).1 = toC (t • (D + E)).1 := by
        rw [← map_add]; congr 1; exact (smul_add t D.1 E.1).symm
      rw [h4, ← toCLM_expF] at h3
      refine h3.congr fun n => ?_
      have h5 : ∀ (g : F4) (m : ℕ), F4.toCLM (g ^ m) = F4.toCLM g ^ m := fun g m => by
        induction m with
        | zero => rw [pow_zero, pow_zero]; rfl
        | succ m ih => rw [pow_succ, pow_succ, toCLM_mul, ih]
      rw [Function.comp_apply, h5, toCLM_mul, toCLM_expF_smul, toCLM_expF_smul]
    have h3 := (hπ.tendsto _).comp h2
    have h4 := tendsto_mul_pow hB (d (t • D)) (d (t • E))
    have h5 : exp (d (t • D) + d (t • E)) = π (expF (t • (D + E))) :=
      tendsto_nhds_unique (h4.congr fun n => by
        rw [Function.comp_apply, map_pow, map_mul, hd, hd]) h3
    rw [← hd, ← h5, hsmul, hsmul, smul_add]
  let l : DerJ →ₗ[ℝ] B := { toFun := d, map_add' := hadd, map_smul' := hsmul }
  have hconj : ∀ (g : F4) (D : DerJ), d (rhoD g D) = π g * d D * π g⁻¹ := fun g D =>
    eq_of_exp_smul_eq fun t => by
      let u : Bˣ := ⟨π g, π g⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
        by rw [← map_mul, inv_mul_cancel, map_one]⟩
      have h2 : t • (π g * d D * π g⁻¹) = u * (t • d D) * ↑u⁻¹ := by
        rw [mul_smul_comm, smul_mul_assoc]; rfl
      rw [← hd, ← map_smul, expF_rhoD, map_mul, map_mul, hd, h2, NormedSpace.exp_units_conj]
      rfl
  refine ⟨{ l with map_lie' := fun {D E} => ?_ }, fun D => ?_⟩
  swap
  · have h := hd D 1
    rwa [one_smul, one_smul] at h
  -- the derivative of `Ad(e^{tD}) E` at `t = 0`
  obtain ⟨L, hL⟩ : ∃ L : (J →L[ℝ] J) →ₗ[ℝ] B, ∀ D : DerJ, L (toC D.1) = d D := by
    let i : DerJ →ₗ[ℝ] (J →L[ℝ] J) := toC.toLinearMap ∘ₗ DerJ.toSubmodule.subtype
    have hi : LinearMap.ker i = ⊥ := LinearMap.ker_eq_bot.2
      (toC_injective.comp Subtype.val_injective)
    obtain ⟨p, hp⟩ := i.exists_leftInverse_of_injective hi
    exact ⟨l ∘ₗ p, fun D => congrArg l (LinearMap.congr_fun hp D)⟩
  have h3 := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_conj (toC D.1) (toC E.1))
  have h4 := hasDerivAt_conj (d D) (d E)
  have h5 : ∀ t : ℝ, L (exp (t • toC D.1) * toC E.1 * exp (t • -toC D.1)) =
      exp (t • d D) * d E * exp (t • -d D) := fun t => by
    have h6 : (expF (t • D))⁻¹ = expF ((-t) • D) := inv_eq_of_mul_eq_one_right (by
      rw [← expF_add_smul, add_neg_cancel, zero_smul, expF_zero])
    have h7 := hL (rhoD (expF (t • D)) E)
    rw [toC_rhoD, hconj, h6, toCLM_expF_smul, toCLM_expF_smul, hd, hd] at h7
    rw [smul_neg, ← neg_smul, smul_neg, ← neg_smul]
    exact h7
  have h8 : HasDerivAt (fun t : ℝ => exp (t • d D) * d E * exp (t • -d D))
      (L (toC D.1 * toC E.1 - toC E.1 * toC D.1)) 0 :=
    h3.congr_of_eventuallyEq (Eventually.of_forall fun t => (h5 t).symm)
  have h9 := h8.unique h4
  have h10 := hL ⁅D, E⁆
  have h11 : toC (⁅D, E⁆ : DerJ).1 = toC D.1 * toC E.1 - toC E.1 * toC D.1 := by
    rw [← map_mul, ← map_mul, ← map_sub]; rfl
  rw [h11, h9] at h10
  exact h10.symm

end Differential

end TripleCoincidence
