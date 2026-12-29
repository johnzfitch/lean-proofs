/-
"Every Context Casts a Shadow", Proposition 7.4, first step: Green's formula for a function `S` on
the upper half-plane that transforms like a modular form of weight `2` under `τ ↦ τ+1` and `τ ↦
-1/τ` but need not be holomorphic.

The fundamental domain above the unit arc is parametrized by `τ = x + i(√(1-x²) + s)`,
`|x| ≤ 1/2`, `s ≥ 0`. In these coordinates `2 ∂S/∂τ̄` is a divergence, so the integral over a
rectangle is a sum of integrals over the four sides. The vertical sides cancel by the first
transformation, and the integral over the arc is zero by the second, because the integrand is odd.
-/
import ContextShadow.Maass
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace ContextShadow

open Complex MeasureTheory Set Filter Topology ComplexConjugate
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-- The parametrization of the region above the unit arc. -/
noncomputable def arcMap (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + ((√(1 - p.1 ^ 2) + p.2 : ℝ) : ℂ) * I

/-- The factor `i - r'(x)`, `r(x) = √(1-x²)`. -/
noncomputable def arcFactor (x : ℝ) : ℂ := I + ((x / √(1 - x ^ 2) : ℝ) : ℂ)

lemma arc_pos {x : ℝ} (hx : x ∈ Icc (-(1 / 2)) (1 / 2 : ℝ)) : 0 < 1 - x ^ 2 := by
  nlinarith [hx.1, hx.2]

lemma arcMap_im (p : ℝ × ℝ) : (arcMap p).im = √(1 - p.1 ^ 2) + p.2 := by simp [arcMap]

lemma arcMap_im_pos {p : ℝ × ℝ} (h1 : p.1 ∈ Icc (-(1 / 2)) (1 / 2 : ℝ)) (h2 : 0 ≤ p.2) :
    0 < (arcMap p).im := by
  rw [arcMap_im]
  have := Real.sqrt_pos.2 (arc_pos h1)
  linarith

lemma hasDerivAt_arc {x : ℝ} (hx : 0 < 1 - x ^ 2) :
    HasDerivAt (fun x : ℝ => √(1 - x ^ 2)) (-(x / √(1 - x ^ 2))) x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * x)) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_sub 1
  refine (h1.sqrt hx.ne').congr_deriv ?_
  have := (Real.sqrt_pos.2 hx).ne'
  field_simp

/-- The derivative of the parametrization. -/
lemma hasFDerivAt_arcMap {p : ℝ × ℝ} (hx : 0 < 1 - p.1 ^ 2) : ∃ L : ℝ × ℝ →L[ℝ] ℂ,
    HasFDerivAt arcMap L p ∧ L (1, 0) = 1 - ((p.1 / √(1 - p.1 ^ 2) : ℝ) : ℂ) * I ∧
      L (0, 1) = I := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have h3 := (hasDerivAt_arc hx).hasFDerivAt.comp p h1
  have h4 := (ofRealCLM.hasFDerivAt.comp p h1).add
    ((ofRealCLM.hasFDerivAt.comp p (h3.add h2)).mul_const I)
  refine ⟨_, h4, ?_, ?_⟩
  · simp; ring
  · simp

/-- The integrand on the unit arc is odd. -/
lemma arc_odd {S : ℂ → ℂ} (hI : ∀ τ : ℂ, 0 < τ.im → S (-1 / τ) = τ ^ 2 * S τ) {x : ℝ}
    (hx : x ∈ Icc (-(1 / 2)) (1 / 2 : ℝ)) :
    arcFactor (-x) * S (arcMap (-x, 0)) = -(arcFactor x * S (arcMap (x, 0))) := by
  have hr := Real.sqrt_pos.2 (arc_pos hx)
  have hr2 := Real.sq_sqrt (arc_pos hx).le
  set r := √(1 - x ^ 2) with hrdef
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hr2' : (r : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by exact_mod_cast hr2
  have e1 : arcMap (x, 0) = x + r * I := by simp [arcMap, hrdef]
  have e2 : arcMap (-x, 0) = -x + r * I := by simp [arcMap, hrdef]
  have e3 : arcFactor x = I + x / r := by simp [arcFactor, hrdef]
  have e4 : arcFactor (-x) = I - x / r := by simp [arcFactor, hrdef]; ring
  have him : 0 < ((x : ℂ) + r * I).im := by simpa using hr
  have h0 : (x : ℂ) + r * I ≠ 0 := fun h => by rw [h] at him; simp at him
  have hu : ((x : ℂ) + r * I) * (-x + r * I) = -1 := by
    linear_combination (r : ℂ) ^ 2 * I_sq - hr2'
  have h1 : (-x + r * I : ℂ) = -1 / (x + r * I) := by
    rw [eq_div_iff h0]; linear_combination hu
  have h2 := hI _ him
  rw [e2, h1, h2, e1, e3, e4]
  have h3 : (I - x / r : ℂ) * (x + r * I) ^ 2 = -(I + x / r) := by
    field_simp
    have h4 : (r * I - x : ℂ) * (x + r * I) = -1 := by linear_combination hu
    linear_combination ((x : ℂ) + r * I) * h4
  linear_combination S (x + r * I) * h3

/-- **Green's formula above the unit arc.** Let `S` be continuously differentiable on the upper
half-plane with `S(τ+1) = S(τ)` and `S(-1/τ) = τ² S(τ)`. The integral of `2 ∂S/∂τ̄` over the region
`|x| ≤ 1/2`, `√(1-x²) ≤ y ≤ √(1-x²) + R` is the integral over its upper side. -/
theorem green_weight_two {S : ℂ → ℂ} (hS : ContDiffOn ℝ 1 S upperHalfPlaneSet)
    (hT : ∀ τ : ℂ, 0 < τ.im → S (τ + 1) = S τ) (hI : ∀ τ : ℂ, 0 < τ.im → S (-1 / τ) = τ ^ 2 * S τ)
    {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ∫ s in (0 : ℝ)..R, 2 * dbar S (arcMap (x, s)) =
      ∫ x in (-(1 / 2) : ℝ)..(1 / 2), arcFactor x * S (arcMap (x, R)) := by
  have hab : (-(1 / 2) : ℝ) ≤ 1 / 2 := by norm_num
  have hd : ∀ {τ : ℂ}, 0 < τ.im → HasFDerivAt S (fderiv ℝ S τ) τ := fun {τ} hτ =>
    ((hS.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hτ)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hdc : ContinuousOn (fderiv ℝ S) upperHalfPlaneSet :=
    hS.continuousOn_fderiv_of_isOpen isOpen_upperHalfPlaneSet le_rfl
  have hac : Continuous arcMap := by unfold arcMap; fun_prop
  have hmaps : MapsTo arcMap (uIcc (-(1 / 2) : ℝ) (1 / 2) ×ˢ uIcc (0 : ℝ) R) upperHalfPlaneSet := by
    intro p hp
    rw [uIcc_of_le hab, uIcc_of_le hR] at hp
    exact arcMap_im_pos hp.1 hp.2.1
  have hSc : ContinuousOn (fun p => S (arcMap p)) (uIcc (-(1 / 2) : ℝ) (1 / 2) ×ˢ uIcc (0 : ℝ) R) :=
    hS.continuousOn.comp hac.continuousOn hmaps
  have hwd : ∀ {x : ℝ}, 0 < 1 - x ^ 2 → DifferentiableAt ℝ arcFactor x := by
    intro x hx
    unfold arcFactor
    refine (differentiableAt_const _).add (ofRealCLM.differentiableAt.comp x ?_)
    exact differentiableAt_id.div (hasDerivAt_arc hx).differentiableAt (Real.sqrt_pos.2 hx).ne'
  have hwc : ContinuousOn (fun p : ℝ × ℝ => arcFactor p.1)
      (uIcc (-(1 / 2) : ℝ) (1 / 2) ×ˢ uIcc (0 : ℝ) R) := by
    refine ContinuousOn.comp (t := Icc (-(1 / 2)) (1 / 2 : ℝ)) (g := arcFactor)
      (fun x hx => (hwd (arc_pos hx)).continuousAt.continuousWithinAt)
      continuous_fst.continuousOn ?_
    intro p hp
    rw [uIcc_of_le hab] at hp
    exact hp.1
  -- the derivative of the parametrization
  choose! L hL using fun p : ℝ × ℝ => hasFDerivAt_arcMap (p := p)
  set f' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ := fun p => (fderiv ℝ S (arcMap p)).comp (L p) with hf'
  set g' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ := fun p => arcFactor p.1 • f' p +
    S (arcMap p) • ((fderiv ℝ arcFactor p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) with hg'
  have hsum : ∀ p : ℝ × ℝ, 0 < 1 - p.1 ^ 2 →
      f' p (1, 0) + g' p (0, 1) = 2 * dbar S (arcMap p) := by
    intro p hp
    obtain ⟨-, h1, h2⟩ := hL p hp
    have h3 : (1 : ℂ) - ((p.1 / √(1 - p.1 ^ 2) : ℝ) : ℂ) * I =
        1 + (-(p.1 / √(1 - p.1 ^ 2)) : ℝ) • I := by
      rw [real_smul]; push_cast; ring
    have e1 : f' p (1, 0) = fderiv ℝ S (arcMap p) 1 +
        ((-(p.1 / √(1 - p.1 ^ 2)) : ℝ) : ℂ) * fderiv ℝ S (arcMap p) I := by
      rw [hf', ContinuousLinearMap.comp_apply, h1, h3, map_add, map_smul, real_smul]
    have e2 : g' p (0, 1) = arcFactor p.1 * fderiv ℝ S (arcMap p) I := by
      have e3 : (ContinuousLinearMap.fst ℝ ℝ ℝ) ((0 : ℝ), (1 : ℝ)) = 0 := rfl
      simp only [hg', hf', add_apply, smul_apply, ContinuousLinearMap.comp_apply, h2, e3, map_zero,
        mul_zero, add_zero, smul_eq_mul]
    rw [e1, e2, dbar, dx, dy, arcFactor]
    push_cast
    ring
  have hpos : ∀ p ∈ Ioo (min (-(1 / 2) : ℝ) (1 / 2)) (max (-(1 / 2) : ℝ) (1 / 2)) ×ˢ
      Ioo (min 0 R) (max 0 R), 0 < 1 - p.1 ^ 2 ∧ 0 < (arcMap p).im := by
    intro p hp
    rw [min_eq_left hab, max_eq_right hab, min_eq_left hR, max_eq_right hR] at hp
    have h1 := Ioo_subset_Icc_self hp.1
    exact ⟨arc_pos h1, arcMap_im_pos h1 hp.2.1.le⟩
  have hdf : ∀ p ∈ Ioo (min (-(1 / 2) : ℝ) (1 / 2)) (max (-(1 / 2) : ℝ) (1 / 2)) ×ˢ
      Ioo (min 0 R) (max 0 R), HasFDerivAt (fun p => S (arcMap p)) (f' p) p := fun p hp =>
    (hd (hpos p hp).2).comp p (hL p (hpos p hp).1).1
  have key := integral2_divergence_prod_of_hasFDerivAt (fun p => S (arcMap p))
    (fun p => arcFactor p.1 * S (arcMap p)) f' g' (-(1 / 2)) 0 (1 / 2) R hSc (hwc.mul hSc) hdf
    (fun p hp => (((hwd (hpos p hp).1).hasFDerivAt.comp p hasFDerivAt_fst).mul (hdf p hp)))
    ?_
  · -- the four sides
    have h1 : ∫ x in (-(1 / 2) : ℝ)..(1 / 2), arcFactor x * S (arcMap (x, 0)) = 0 := by
      have h2 := intervalIntegral.integral_comp_neg (a := -(1 / 2)) (b := 1 / 2)
        (fun x : ℝ => arcFactor x * S (arcMap (x, 0)))
      rw [neg_neg] at h2
      have h3 : ∫ x in (-(1 / 2) : ℝ)..(1 / 2), arcFactor (-x) * S (arcMap (-x, 0)) =
          ∫ x in (-(1 / 2) : ℝ)..(1 / 2), -(arcFactor x * S (arcMap (x, 0))) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le hab] at hx
        exact arc_odd hI hx
      rw [h3, intervalIntegral.integral_neg] at h2
      linear_combination (-1 / 2 : ℂ) * h2
    have h2 : ∫ y in (0 : ℝ)..R, S (arcMap (1 / 2, y)) =
        ∫ y in (0 : ℝ)..R, S (arcMap (-(1 / 2), y)) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hR] at hy
      have h3 := hT (arcMap (-(1 / 2), y))
        (arcMap_im_pos (p := (-(1 / 2), y)) ⟨le_rfl, hab⟩ hy.1)
      have h4 : arcMap (-(1 / 2), y) + 1 = arcMap (1 / 2, y) := by
        simp only [arcMap, neg_sq]
        push_cast; ring
      rw [← h3, h4]
    rw [h1, h2] at key
    simp only [sub_zero, add_sub_cancel_right] at key
    rw [← key]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    exact intervalIntegral.integral_congr fun y _ => (hsum (x, y) (arc_pos hx)).symm
  · have h1 : ContinuousOn (fun p => 2 * dbar S (arcMap p))
        (uIcc (-(1 / 2) : ℝ) (1 / 2) ×ˢ uIcc (0 : ℝ) R) := by
      have h2 := hdc.comp hac.continuousOn hmaps
      unfold dbar dx dy
      exact continuousOn_const.mul (((h2.clm_apply continuousOn_const).add
        (continuousOn_const.mul (h2.clm_apply continuousOn_const))).div_const 2)
    refine ((h1.congr fun p hp => hsum p ?_).integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc))
    rw [uIcc_of_le hab] at hp
    exact arc_pos hp.1

end ContextShadow
