/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Section 6: the class features `tr 𝒰` and `tr 𝒰²` have independent derivatives at the pair of
Theorem 6.30.

The paper uses the small-loop expansion near the point `(e, e)`. Here the derivatives are computed
at the explicit pair `(φ(a²), φ(b²))` with rational entries, for two directions `D` of `b`. For each
of them the derivative `E` of the positive factor `s` and the derivative `s⁻¹ (a D - E W)` of the
unitary factor are written down as matrices over `ℚ(i)`, and the equations of `trace_curve` are
checked entry by entry.
-/
import AlbertPairChannels.ClassCurve

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J Filter Topology
open Matrix
open scoped RealInnerProductSpace ComplexConjugate ComplexOrder

/-! ### Two directions at the witness -/

/-- The first direction. -/
noncomputable def dirA : M3 := !![0, 215, 0; 215, 0, 0; 0, 0, 0]

/-- The second direction. -/
noncomputable def dirB : M3 := !![0, 215 * Complex.I, 0; -215 * Complex.I, 0, 0; 0, 0, 0]

/-- The derivative of the positive factor in the first direction. -/
noncomputable def posA : M3 := !![6693, 3104 + 6458 * Complex.I, -4385 + 2971 * Complex.I;
  3104 - 6458 * Complex.I, 9435, 433 + 5817 * Complex.I;
  -4385 - 2971 * Complex.I, 433 - 5817 * Complex.I, 4684]

/-- The derivative of the positive factor in the second direction. -/
noncomputable def posB : M3 := !![-17101, -18398 + 1044 * Complex.I, 9670 - 2632 * Complex.I;
  -18398 - 1044 * Complex.I, -6575, 13974 - 1154 * Complex.I;
  9670 + 2632 * Complex.I, 13974 + 1154 * Complex.I, -4188]

/-- The derivative of the unitary factor in the first direction. -/
noncomputable def uniA : M3 := !![802 / 95, 3693 / 475 - 19153 / 1425 * Complex.I,
    7883 / 475 - 10757 / 1425 * Complex.I;
  347 / 57 - 1357 / 95 * Complex.I, 78 / 475 + 104 / 475 * Complex.I,
    -24463 / 1425 - 1841 / 1425 * Complex.I;
  -831 / 95 - 4559 / 285 * Complex.I, -1841 / 1425 - 24463 / 1425 * Complex.I,
    3104 / 475 + 2328 / 475 * Complex.I]

/-- The derivative of the unitary factor in the second direction. -/
noncomputable def uniB : M3 := !![3938 / 285, 5794 / 475 + 1092 / 475 * Complex.I,
    -2818 / 1425 - 542 / 475 * Complex.I;
  -174 / 19 - 796 / 95 * Complex.I, 1574 / 475 + 6296 / 1425 * Complex.I,
    -4364 / 1425 + 17902 / 1425 * Complex.I;
  34 / 15 + 26 / 95 * Complex.I, 17902 / 1425 - 4364 / 1425 * Complex.I,
    3152 / 475 + 2364 / 475 * Complex.I]

lemma dirA_herm : dirA.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dirA]

lemma dirB_herm : dirB.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dirB]

lemma posA_herm : posA.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [posA] <;> ring

lemma posB_herm : posB.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [posB] <;> ring

lemma sylvesterA : witS * posA + posA * witS =
    witA * (dirA * witB + witB * dirA) * witA := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [witA, witB, witS, dirA, posA, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

lemma sylvesterB : witS * posB + posB * witS =
    witA * (dirB * witB + witB * dirB) * witA := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [witA, witB, witS, dirB, posB, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

lemma unitaryA : witA * dirA - posA * diagonal witW = witS * uniA := by
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [witA, witS, witW, dirA, posA, uniA, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

lemma unitaryB : witA * dirB - posB * diagonal witW = witS * uniB := by
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [witA, witS, witW, dirB, posB, uniB, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

lemma trace_uniA : uniA.trace = ⟨7192 / 475, 128 / 25⟩ := by
  rw [Matrix.trace_fin_three]
  apply Complex.ext <;> simp [uniA] <;> norm_num

lemma trace_uniB : uniB.trace = ⟨33868 / 1425, 13388 / 1425⟩ := by
  rw [Matrix.trace_fin_three]
  apply Complex.ext <;> simp [uniB] <;> norm_num

lemma trace_witW : (diagonal witW : M3).trace = ⟨7 / 5, -2 / 5⟩ := by
  rw [Matrix.trace_fin_three]
  apply Complex.ext <;> simp [witW] <;> norm_num

/-! ### The two class features -/

/-- The class feature `tr 𝒰^m` as a function of the pair. -/
noncomputable def trU (m : ℕ) (p : J × J) : ℝ :=
  LinearMap.trace ℝ J (F4.toEnd (Uc p.1 p.2) ^ m)

lemma trU_one (p : J × J) : trU 1 p = rPair p.1 p.2 + 3 * sPair p.1 p.2 := by
  rw [trU, pow_one, rPair]; ring

lemma trU_two {p : J × J} (hp : p ∈ Om ×ˢ Om) : trU 2 p =
    trU 1 p ^ 2 - 2 * trU 1 p - 2 * sPair p.1 p.2 ^ 2 * (sPair p.1 p.2 + 3) := by
  obtain ⟨w, hw⟩ := exists_polarEig hp.1 hp.2
  have h := (trace_Uc hw).2
  rw [hw.sPair_eq] at h
  rw [trU, h, trU, pow_one]

lemma trU_analytic (m : ℕ) : AnalyticOnNhd ℝ (trU m) (Om ×ˢ Om) := fun p hp => by
  let T : (J →L[ℝ] J) →ₗ[ℝ] ℝ := LinearMap.trace ℝ J ∘ₗ ContinuousLinearMap.coeLM ℝ
  have h1 : AnalyticAt ℝ (fun p : J × J => T (F4.toCLM (Uc p.1 p.2) ^ m)) p :=
    (T.toContinuousLinearMap.analyticAt _).comp ((Uc_analytic p hp).pow m)
  refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
  change LinearMap.trace ℝ J _ = LinearMap.trace ℝ J _
  congr 1
  clear h1
  refine LinearMap.ext fun x => ?_
  change (F4.toCLM (Uc p.1 p.2) ^ m) x = (F4.toEnd (Uc p.1 p.2) ^ m) x
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [pow_succ, pow_succ]; exact ih _

/-- The derivatives of `tr 𝒰` and `tr 𝒰²` along a curve on which the class coordinates are
`2 Re x` and `|x|²`. -/
lemma trU_curve {c : ℝ → J × J} {v : J × J} (hc : HasDerivAt c v 0) (h0 : c 0 ∈ Om ×ˢ Om)
    {x : ℝ → ℂ} {x' : ℂ} (hx : HasDerivAt x x' 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ Om ×ˢ Om ∧ sPair (c t).1 (c t).2 = 2 * (x t).re ∧
      rPair (c t).1 (c t).2 = Complex.normSq (x t)) :
    fderiv ℝ (trU 1) (c 0) v = 2 * ((x 0).re * x'.re + (x 0).im * x'.im) + 6 * x'.re ∧
    fderiv ℝ (trU 2) (c 0) v =
      (2 * (Complex.normSq (x 0) + 6 * (x 0).re) - 2) *
        (2 * ((x 0).re * x'.re + (x 0).im * x'.im) + 6 * x'.re) -
      (6 * (2 * (x 0).re) ^ 2 + 12 * (2 * (x 0).re)) * (2 * x'.re) := by
  have hR : HasDerivAt (fun t => (x t).re) x'.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hx
  have hI : HasDerivAt (fun t => (x t).im) x'.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hx
  have e1 : (fun t => trU 1 (c t)) =ᶠ[𝓝 0] fun t =>
      (x t).re * (x t).re + (x t).im * (x t).im + 6 * (x t).re := by
    filter_upwards [h] with t ht
    rw [trU_one, ht.2.1, ht.2.2, Complex.normSq_apply]; ring
  have d1 : HasDerivAt (fun t => (x t).re * (x t).re + (x t).im * (x t).im + 6 * (x t).re)
      (2 * ((x 0).re * x'.re + (x 0).im * x'.im) + 6 * x'.re) 0 := by
    convert ((hR.mul hR).add (hI.mul hI)).add (hR.const_mul 6) using 1
    ring
  have d2 : HasDerivAt (fun t => ((x t).re * (x t).re + (x t).im * (x t).im + 6 * (x t).re) ^ 2 -
      2 * ((x t).re * (x t).re + (x t).im * (x t).im + 6 * (x t).re) -
        2 * (2 * (x t).re) ^ 2 * (2 * (x t).re + 3))
      ((2 * (Complex.normSq (x 0) + 6 * (x 0).re) - 2) *
        (2 * ((x 0).re * x'.re + (x 0).im * x'.im) + 6 * x'.re) -
      (6 * (2 * (x 0).re) ^ 2 + 12 * (2 * (x 0).re)) * (2 * x'.re)) 0 := by
    have h2 := (hR.const_mul 2)
    convert ((d1.pow 2).sub (d1.const_mul 2)).sub (((h2.pow 2).const_mul 2).mul (h2.add_const 3))
      using 1
    simp only [Pi.pow_apply]
    rw [Complex.normSq_apply]; push_cast; ring
  have e2 : (fun t => trU 2 (c t)) =ᶠ[𝓝 0] fun t =>
      ((x t).re * (x t).re + (x t).im * (x t).im + 6 * (x t).re) ^ 2 -
      2 * ((x t).re * (x t).re + (x t).im * (x t).im + 6 * (x t).re) -
        2 * (2 * (x t).re) ^ 2 * (2 * (x t).re + 3) := by
    filter_upwards [h, e1] with t ht h1
    rw [trU_two ht.1, h1, ht.2.1]
  have key : ∀ m, HasDerivAt (fun t => trU m (c t)) (fderiv ℝ (trU m) (c 0) v) 0 := fun m =>
    (trU_analytic m _ h0).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  exact ⟨(key 1).unique (d1.congr_of_eventuallyEq e1), (key 2).unique (d2.congr_of_eventuallyEq e2)⟩

/-- The pair of Theorem 6.30. -/
noncomputable def witP : J × J := (phi (witA * witA), phi (witB * witB))

/-- The class features have independent derivatives in two directions at the witness. -/
lemma exists_minor : ∃ v₁ v₂ : J × J, fderiv ℝ (trU 1) witP v₁ * fderiv ℝ (trU 2) witP v₂ -
    fderiv ℝ (trU 1) witP v₂ * fderiv ℝ (trU 2) witP v₁ ≠ 0 := by
  have hW : diagonal witW ∈ unitaryGroup (Fin 3) ℂ := (dS witW witW_isTor).2.1
  have hsd : IsUnit witS.det := (isUnit_iff_isUnit_det witS).1 witS_posDef.isUnit
  have hq := wit_polarEig.1
  have key : ∀ D E F : M3, D.IsHermitian → E.IsHermitian →
      witS * E + E * witS = witA * (D * witB + witB * D) * witA →
      witA * D - E * diagonal witW = witS * F → ∃ v : J × J,
      fderiv ℝ (trU 1) witP v = 2 * (7 / 5 * F.trace.re - 2 / 5 * F.trace.im) + 6 * F.trace.re ∧
      fderiv ℝ (trU 2) witP v = (2 * (53 / 25 + 42 / 5) - 2) *
        (2 * (7 / 5 * F.trace.re - 2 / 5 * F.trace.im) + 6 * F.trace.re) -
          (6 * (14 / 5) ^ 2 + 12 * (14 / 5)) * (2 * F.trace.re) := by
    intro D E F hD hE h1 h2
    obtain ⟨x, hx0, hx, h⟩ := trace_curve witA_posDef witB_posDef witS_posDef witA_mul_witB hD hE
      hW h1
    rw [h2, ← mul_assoc, nonsing_inv_mul _ hsd, one_mul] at hx
    have dc : HasDerivAt (fun t : ℝ => (phi (witA * witA), phi ((witB + t • D) * (witB + t • D))))
        ((0 : J), phi (D * witB + witB * D)) 0 := by
      refine (hasDerivAt_const _ _).prodMk ?_
      have e : (fun t : ℝ => phi ((witB + t • D) * (witB + t • D))) = fun t => phi (witB * witB) +
          t • phi (D * witB + witB * D) + (t * t) • phi (D * D) := by
        funext t
        rw [← map_smul, ← map_smul, ← map_add, ← map_add]
        congr 1
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
        abel
      rw [e]
      have h1 : HasDerivAt (fun t : ℝ => t • phi (D * witB + witB * D))
          ((1 : ℝ) • phi (D * witB + witB * D)) 0 := (hasDerivAt_id (0 : ℝ)).smul_const _
      have h2 : HasDerivAt (fun t : ℝ => (t * t) • phi (D * D))
          ((1 * 0 + 0 * 1 : ℝ) • phi (D * D)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).smul_const _
      have h3 := (h1.const_add (phi (witB * witB))).add h2
      convert h3 using 1
      module
    have h3 := trU_curve dc (by rw [zero_smul, add_zero]; exact ⟨hq, wit_polarEig.2.1⟩) hx
      (h.mono fun t ht => ⟨⟨hq, ht.1⟩, ht.2⟩)
    rw [zero_smul, add_zero, hx0, trace_witW, Complex.normSq_apply] at h3
    refine ⟨_, h3.1.trans ?_, h3.2.trans ?_⟩
    · ring
    · norm_num
      ring
  obtain ⟨v₁, h1, h2⟩ := key dirA posA uniA dirA_herm posA_herm sylvesterA unitaryA
  obtain ⟨v₂, h3, h4⟩ := key dirB posB uniB dirB_herm posB_herm sylvesterB unitaryB
  refine ⟨v₁, v₂, ?_⟩
  rw [h1, h2, h3, h4, trace_uniA, trace_uniB]
  norm_num

end AlbertPairChannels
