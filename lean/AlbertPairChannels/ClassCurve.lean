/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Section 6: the derivative of the two class coordinates along a curve, for Corollary 6.32.

For a pair `(φ(a²), φ(b²))` in the copy of `H₃(ℂ)` the compact factor is given by the unitary matrix
`W` in the polar decomposition `a b = s W`, and the class coordinates are `2 Re tr W` and `|tr W|²`.
When `b` moves along a line, `s` is the square root of a quadratic function of the parameter. So its
derivative is the solution of the equation `s E + E s = a (D b + b D) a`, and the derivative of
`tr W` follows from `W = s⁻¹ a b`.
-/
import AlbertPairChannels.ClassRank
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J Filter Topology
open Matrix
open scoped RealInnerProductSpace ComplexConjugate ComplexOrder Matrix.Norms.Operator

/-- The derivative of the square root along a curve. -/
lemma sqrtJ_curve {X : ℝ → J} {X' y y' : J} (hy : y ∈ Om) (h0 : X 0 = y * y) (hO : X 0 ∈ Om)
    (hX : HasDerivAt X X' 0) (h : (2 : ℝ) • (y * y') = X') :
    HasDerivAt (fun t => sqrtJ (X t)) y' 0 := by
  obtain rfl : sqrtJ (X 0) = y := sqrtJ_unique hy h0.symm
  have h1 : HasDerivAt (fun t => sqrtJ (X t)) (fderiv ℝ sqrtJ (X 0) X') 0 :=
    (sqrtJ_analyticAt hO).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hX
  have h3 : HasDerivAt (fun t => sqrtJ (X t) * sqrtJ (X t))
      (twoL hy (fderiv ℝ sqrtJ (X 0) X')) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t => sqrtJ (X t)) (0 : ℝ)
      (sq_hasStrictFDerivAt hy).hasFDerivAt h1
  have h4 : X =ᶠ[𝓝 0] fun t => sqrtJ (X t) * sqrtJ (X t) := by
    filter_upwards [hX.continuousAt.eventually_mem (isOpen_Om.mem_nhds hO)] with t ht
    exact (sqrtJ_mul_self ht).symm
  have h5 := (h3.congr_of_eventuallyEq h4).unique hX
  have h6 : fderiv ℝ sqrtJ (X 0) X' = y' := (twoL hy).injective (h5.trans h.symm)
  rwa [h6] at h1

/-- Let `a b = s W` with positive definite `a, b, s` and a unitary `W`, and let `b` move in the
direction of a hermitian matrix `D`. If the hermitian matrix `E` solves the equation
`s E + E s = a (D b + b D) a`, then the trace of the unitary factor has the derivative
`tr(s⁻¹ (a D - E W))`; and the numbers `s` and `r` of the pair `(φ(a²), φ(b²))` are `2 Re x` and
`|x|²` for this trace `x`. -/
lemma trace_curve {a b s W D E : M3} (ha : a.PosDef) (hb : b.PosDef) (hs : s.PosDef)
    (h : a * b = s * W) (hD : D.IsHermitian) (hE : E.IsHermitian)
    (hW : W ∈ unitaryGroup (Fin 3) ℂ)
    (hL : s * E + E * s = a * (D * b + b * D) * a) :
    ∃ x : ℝ → ℂ, x 0 = W.trace ∧ HasDerivAt x (s⁻¹ * (a * D - E * W)).trace 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), (phi ((b + t • D) * (b + t • D)) ∈ Om ∧
        sPair (phi (a * a)) (phi ((b + t • D) * (b + t • D))) = 2 * (x t).re ∧
        rPair (phi (a * a)) (phi ((b + t • D) * (b + t • D))) = Complex.normSq (x t)) := by
  have hsd : IsUnit s.det := (isUnit_iff_isUnit_det s).1 hs.isUnit
  have hss := (polar_factor ha hb hs hW h).1
  have hbt : ∀ t : ℝ, (b + t • D).IsHermitian := fun t => hb.1.add (herm_rsmul t hD)
  -- the matrix `s² = a b² a` along the curve
  obtain ⟨X, hX⟩ : ∃ X : ℝ → J, X = fun t => phi (a * ((b + t • D) * (b + t • D)) * a) := ⟨_, rfl⟩
  have eX : X = fun t => phi (s * s) + t • phi (a * (D * b + b * D) * a) +
      (t * t) • phi (a * (D * D) * a) := by
    rw [hX]; funext t
    rw [← map_smul, ← map_smul, ← map_add, ← map_add, hss]
    congr 1
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
    abel
  have dX : HasDerivAt X (phi (a * (D * b + b * D) * a)) 0 := by
    rw [eX]
    have h1 : HasDerivAt (fun t : ℝ => t • phi (a * (D * b + b * D) * a))
        ((1 : ℝ) • phi (a * (D * b + b * D) * a)) 0 := (hasDerivAt_id (0 : ℝ)).smul_const _
    have h2 : HasDerivAt (fun t : ℝ => (t * t) • phi (a * (D * D) * a))
        ((1 * 0 + 0 * 1 : ℝ) • phi (a * (D * D) * a)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).smul_const _
    have h3 := (h1.const_add (phi (s * s))).add h2
    convert h3 using 1
    module
  have hs1 : ∀ r : M3, (1 / 2 : ℝ) • (r * r + r * r) = r * r := fun r => by module
  have hsO := (phi_mem_Om hs.1).2 hs
  have X0 : X 0 = phi s * phi s := by
    rw [phi_mul hs.1 hs.1, hs1, eX]; simp
  have hXO : X 0 ∈ Om := by
    rw [X0, phi_mul hs.1 hs.1, hs1]; exact (phi_mem_Om (posDef_sq hs).1).2 (posDef_sq hs)
  have dS : HasDerivAt (fun t => sqrtJ (X t)) (phi E) 0 := by
    refine sqrtJ_curve hsO X0 hXO dX ?_
    rw [phi_mul hs.1 hE, ← hL, ← map_smul]; congr 1; module
  have dY : HasDerivAt (fun t => yp (sqrtJ (X t))) E 0 := by
    have h1 := (LinearMap.toContinuousLinearMap yp).hasFDerivAt.comp_hasDerivAt (0 : ℝ) dS
    exact h1.congr_deriv (yp_phi hE)
  have Y0 : yp (sqrtJ (X 0)) = s := by
    rw [sqrtJ_unique hsO X0.symm, yp_phi hs.1]
  have db : HasDerivAt (fun t : ℝ => a * (b + t • D)) (a * D) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => b + t • D) ((1 : ℝ) • D) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const D).const_add b
    rw [one_smul] at h1
    exact h1.const_mul a
  have dI : HasDerivAt (fun t => Ring.inverse (yp (sqrtJ (X t)))) (-(s⁻¹ * E * s⁻¹)) 0 := by
    obtain ⟨u, hu⟩ := hs.isUnit
    have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rw [hu, ← Y0] at h1
    have h2 := h1.comp_hasDerivAt (0 : ℝ) dY
    have h3 : ((u⁻¹ : M3ˣ) : M3) = s⁻¹ := by rw [← hu]; exact coe_units_inv u
    exact h2.congr_deriv (by rw [← h3]; rfl)
  refine ⟨fun t => (Ring.inverse (yp (sqrtJ (X t))) * (a * (b + t • D))).trace, ?_, ?_, ?_⟩
  · simp only [Y0, zero_smul, add_zero]
    rw [h, ← mul_assoc, ← nonsing_inv_eq_ringInverse, nonsing_inv_mul _ hsd, one_mul]
  · have h1 := dI.mul db
    have h2 := (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 3) ℝ ℂ)).hasFDerivAt
      |>.comp_hasDerivAt (0 : ℝ) h1
    refine h2.congr_deriv ?_
    change Matrix.trace (_ : M3) = Matrix.trace (_ : M3)
    congr 1
    simp only [Y0, zero_smul, add_zero]
    rw [h, ← nonsing_inv_eq_ringInverse, mul_sub]
    simp only [neg_mul, mul_assoc]
    rw [← mul_assoc s⁻¹ s, nonsing_inv_mul _ hsd, one_mul]
    abel
  · have hc : ContinuousAt (fun t : ℝ => phi b + t • phi D) 0 := by fun_prop
    have hp : phi b + (0 : ℝ) • phi D ∈ Om := by
      rw [zero_smul, add_zero]; exact (phi_mem_Om hb.1).2 hb
    filter_upwards [hc.eventually_mem (isOpen_Om.mem_nhds hp)] with t ht
    have hb' : (b + t • D).PosDef := by
      rw [← phi_mem_Om (hbt t), map_add, map_smul]; exact ht
    refine ⟨(phi_mem_Om (posDef_sq hb').1).2 (posDef_sq hb'), ?_⟩
    obtain ⟨s', W', hs', hW', h'⟩ := exists_polar_factor ha hb'
    obtain ⟨h2, h3⟩ := polar_factor ha hb' hs' hW' h'
    obtain ⟨w, -, hw⟩ := exists_isEig (⟨W', h3⟩ : SU3)
    have hE' : PolarEig (phi (a * a)) (phi ((b + t • D) * (b + t • D))) w :=
      ⟨1, a, b + t • D, s', ⟨W', h3⟩, ha, hb', hs', h', rfl, rfl, hw⟩
    have h4 : yp (sqrtJ (X t)) = s' := by
      rw [hX]
      simp only
      rw [← h2, sqrtJ_phi hs', yp_phi hs'.1]
    have h5 : (Ring.inverse (yp (sqrtJ (X t))) * (a * (b + t • D))).trace = sw w := by
      rw [h4, h', ← mul_assoc, ← nonsing_inv_eq_ringInverse,
        nonsing_inv_mul _ ((isUnit_iff_isUnit_det s').1 hs'.isUnit), one_mul]
      exact hw.trace
    rw [h5, ← hE'.sPair_eq, ← hE'.rPair_eq]
    exact ⟨rfl, rfl⟩

end AlbertPairChannels
