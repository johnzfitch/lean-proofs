/-
"Beyond the Communication Map", Proposition 4.4, the Beta law for a general Jordan algebra.

`J` is a finite-dimensional real Jordan algebra with a positive definite associative trace form, a
Jordan frame `c_1, …, c_r` with `r ≥ 2`, and Peirce constant `a`: the spaces `J_ij` next to `c_i`
have the dimension `a`. A compact group acts by automorphisms that preserve the trace, and it
contains the one-parameter groups of the inner derivations `[L_x, L_y]`, as `Aut(J)°` does. Then
`⟨c_i, k c'⟩` has the law `Beta(a/2, a(r-1)/2)` for a primitive idempotent `c'` and Haar `k`.

The paper takes the density from polar coordinates on a rank-one symmetric space. The proof here
uses the invariance of the measure under the one-parameter group of `[L_c, L_u]`, `u ∈ J_1j`, on the
function `t^m ⟨u, x⟩`, with `x = k c'` and `t = ⟨c, x⟩`. The derivative at the identity gives
`∫ (m t^(m-1) ⟨u, x⟩² + t^m ⟨c_j - c, x⟩) = 0`, and the sum over an orthonormal basis of the Peirce
spaces is the recursion `(2m + a) ∫ t^m = (2m + ar) ∫ t^(m+1)` of the moments of the Beta law.
-/
import CommunicationTransport.BetaLaw
import CommunicationTransport.PeirceFrame
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace CommunicationTransport

open Finset MeasureTheory ProbabilityTheory Jordan

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J] [IsScalarTower ℝ J J] [SMulCommClass ℝ J J]
  [IsCommJordan J] [FiniteDimensional ℝ J] {tr : J →ₗ[ℝ] ℝ}

omit [IsCommJordan J] in
/-- An orthonormal basis of a subspace for the trace form, and its Parseval identity. -/
lemma exists_orthonormal (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (W : Submodule ℝ J) {a : ℕ}
    (ha : Module.finrank ℝ W = a) : ∃ u : Fin a → J, (∀ α, u α ∈ W) ∧ (∀ α, tr (u α * u α) = 1) ∧
      ∀ x ∈ W, ∑ α, tr (u α * x) ^ 2 = tr (x * x) := by
  subst ha
  let B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => tr (x.1 * y.1))
    (fun x x' y => by simp [add_mul]) (fun c x y => by simp [smul_mul_assoc])
    (fun x y y' => by simp [mul_add]) (fun c x y => by simp [mul_smul_comm])
  let core := coreOfForm B (fun x y => by simp [B, mul_comm])
    (fun x hx => hpos x.1 fun h => hx (Subtype.ext h))
  let : NormedAddCommGroup W := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ W := InnerProductSpace.ofCore core.toCore
  let b := stdOrthonormalBasis ℝ W
  have hin : ∀ x y : W, inner ℝ x y = tr (x.1 * y.1) := fun x y => rfl
  refine ⟨fun α => (b α).1, fun α => (b α).2, fun α => ?_, fun x hx => ?_⟩
  · rw [← hin, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]
  · have h1 := b.sum_inner_mul_inner ⟨x, hx⟩ ⟨x, hx⟩
    rw [hin] at h1
    rw [← h1]
    refine sum_congr rfl fun α _ => ?_
    rw [hin, hin, sq, mul_comm x]

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [ContinuousMul G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {ρ : G →* Module.End ℝ J}

/-- The image of `ρ` contains the one-parameter groups of the inner derivations `[L_x, L_y]`:
for all `x`, `y` there is a curve `γ` in `G` with `(ρ(γ(s)))' = [L_x, L_y] ρ(γ(s))`. -/
def ContainsInner (tr : J →ₗ[ℝ] ℝ) (ρ : G →* Module.End ℝ J) : Prop :=
  ∀ x y, ∃ γ : ℝ → G, ∀ z w s,
    HasDerivAt (fun s => tr (z * ρ (γ s) w)) (tr (z * δ x y (ρ (γ s) w))) s

omit [IsCommJordan J] [FiniteDimensional ℝ J] in
/-- `[L_x, L_y]` is skew for the trace form. -/
lemma tr_δ (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z))) (x y z v : J) :
    tr (z * δ x y v) = -tr (δ x y z * v) := by
  have h : ∀ x y, tr (z * (x * (y * v))) = tr (y * (x * z) * v) := by
    intro x y
    rw [← htr z x, tr_left_comm htr (z * x) y, ← htr y, mul_comm z x]
  rw [δ_apply, δ_apply, mul_sub, sub_mul, map_sub, map_sub, h x y, h y x]
  ring

omit [IsCommJordan J] [FiniteDimensional ℝ J] in
/-- The integral of the derivative of `t^m ⟨z', kw⟩`, `t = ⟨z, kw⟩`, along an inner derivation
vanishes. -/
lemma integral_deriv_eq_zero (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hcont : ∀ x y, Continuous fun g => tr (x * ρ g y))
    (hin : ContainsInner tr ρ) (x y z z' w : J) (m : ℕ) :
    ∫ g, (m * tr (z * ρ g w) ^ (m - 1) * tr (z * δ x y (ρ g w)) * tr (z' * ρ g w) +
      tr (z * ρ g w) ^ m * tr (z' * δ x y (ρ g w))) ∂μ = 0 := by
  obtain ⟨γ, hγ⟩ := hin x y
  set φ : G → ℝ := fun g => tr (z * ρ g w) ^ m * tr (z' * ρ g w) with hφ
  set Ψ : G → ℝ := fun g => m * tr (z * ρ g w) ^ (m - 1) * tr (z * δ x y (ρ g w)) *
    tr (z' * ρ g w) + tr (z * ρ g w) ^ m * tr (z' * δ x y (ρ g w)) with hΨ
  have hδ : ∀ z, Continuous fun g => tr (z * δ x y (ρ g w)) := by
    intro z; simp_rw [tr_δ htr]; exact (hcont _ _).neg
  have hφc : Continuous φ := ((hcont _ _).pow _).mul (hcont _ _)
  have hΨc : Continuous Ψ :=
    (((continuous_const.mul ((hcont _ _).pow _)).mul (hδ _)).mul (hcont _ _)).add
      (((hcont _ _).pow _).mul (hδ _))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hΨc.continuousOn
  have hderiv : ∀ g s, HasDerivAt (fun s => φ (γ s * g)) (Ψ (γ s * g)) s := by
    intro g s
    have e : ∀ s, ρ (γ s * g) w = ρ (γ s) (ρ g w) := fun s => by
      rw [map_mul, Module.End.mul_apply]
    have h := ((hγ z (ρ g w) s).pow m).mul (hγ z' (ρ g w) s)
    simp_rw [← e] at h
    exact h
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
    (s := Set.univ) (F := fun s g => φ (γ s * g)) (F' := fun s g => Ψ (γ s * g))
    (bound := fun _ => C) Filter.univ_mem
    (Filter.Eventually.of_forall fun s =>
      (hφc.comp (continuous_const_mul _)).aestronglyMeasurable)
    (integrable_of_continuous (hφc.comp (continuous_const_mul _)))
    (hΨc.comp (continuous_const_mul _)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g s _ => hC _ (Set.mem_univ _)) (integrable_const C)
    (Filter.Eventually.of_forall fun g s _ => hderiv g s)).2
  simp_rw [integral_mul_left_eq_self] at h1
  exact h1.unique (hasDerivAt_const _ _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ι → J} {c' : J}

omit [DecidableEq ι] in
/-- The recursion of the moments of `t = ⟨c_i, k c'⟩`:
`(2m + ar) ∫ t^(m+1) = (2m + a) ∫ t^m`. -/
theorem moment_recursion (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hF : JordanFrame tr c) {a : ℕ} {i : ι}
    (ha : ∀ j, j ≠ i → Module.finrank ℝ (peirceSpace (c i) (c j)) = a) (hc' : c' * c' = c')
    (htc' : tr c' = 1) (haut : ∀ g, IsAut (ρ g)) (hρ : ∀ g x, tr (ρ g x) = tr x)
    (hcont : ∀ x y, Continuous fun g => tr (x * ρ g y)) (hin : ContainsInner tr ρ) (m : ℕ) :
    (2 * (m : ℝ) + a * Fintype.card ι) * ∫ g, tr (c i * ρ g c') ^ (m + 1) ∂μ =
      (2 * m + a) * ∫ g, tr (c i * ρ g c') ^ m ∂μ := by
  classical
  set X : G → J := fun g => ρ g c' with hX
  set t : G → ℝ := fun g => tr (c i * X g) with ht
  have hXX : ∀ g, X g * X g = X g := fun g => by
    change ρ g c' * ρ g c' = ρ g c'
    rw [← (haut g).2, hc']
  have htX : ∀ g, tr (X g) = 1 := fun g => (hρ g c').trans htc'
  have hint : ∀ (z : J) (k : ℕ), Integrable (fun g => t g ^ k * tr (z * X g)) μ := fun z k =>
    integrable_of_continuous (((hcont _ _).pow _).mul (hcont _ _))
  -- one basis vector
  have h1 : ∀ j, j ≠ i → ∀ u ∈ peirceSpace (c i) (c j), tr (u * u) = 1 →
      ∫ g, (m * t g ^ (m - 1) * tr (u * X g) ^ 2 +
        t g ^ m * (tr (c j * X g) - t g)) ∂μ = 0 := by
    intro j hj u hu hu1
    have h := integral_deriv_eq_zero (μ := μ) htr hcont hin (c i) u (c i) u c' m
    have e1 : δ (c i) u (c i) = (-(1 / 4) : ℝ) • u := by
      rw [δ_apply, hF.idem, mul_comm u, hu.1, mul_smul_comm, hu.1]; module
    have e2 : δ (c i) u u = (1 / 4 : ℝ) • (c i - c j) := by
      have h3 := sq_peirceSpace htr (hF.idem i) (hF.idem j) (hF.orth i j hj.symm) (hF.prim i)
        (hF.prim j) (hF.trace i) (hF.trace j) hu
      rw [hu1] at h3
      rw [δ_apply, hu.1, mul_smul_comm, h3, mul_smul_comm, mul_add, hF.idem, hF.orth i j hj.symm]
      module
    have e3 : ∀ g, m * t g ^ (m - 1) * tr (u * X g) ^ 2 + t g ^ m * (tr (c j * X g) - t g) =
        4 * (m * tr (c i * ρ g c') ^ (m - 1) * tr (c i * δ (c i) u (ρ g c')) * tr (u * ρ g c') +
          tr (c i * ρ g c') ^ m * tr (u * δ (c i) u (ρ g c'))) := by
      intro g
      rw [tr_δ htr, tr_δ htr, e1, e2, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, sub_mul,
        map_sub, smul_eq_mul, smul_eq_mul]
      change _ = 4 * (m * t g ^ (m - 1) * -(-(1 / 4) * tr (u * X g)) * tr (u * X g) +
        t g ^ m * -(1 / 4 * (t g - tr (c j * X g))))
      ring
    simp_rw [e3]
    rw [integral_const_mul, h, mul_zero]
  have hbasis : ∀ j, j ≠ i → ∃ u : Fin a → J, (∀ α, u α ∈ peirceSpace (c i) (c j)) ∧
      (∀ α, tr (u α * u α) = 1) ∧ ∀ g, ∑ α, tr (u α * X g) ^ 2 =
        tr (X g * (4 : ℝ) • (c i * (c j * X g))) := by
    intro j hj
    obtain ⟨u, hu, hu1, hpars⟩ := exists_orthonormal hpos _ (ha j hj)
    refine ⟨u, hu, hu1, fun g => ?_⟩
    have hmem := projection_mem (hF.idem i) (hF.idem j) (hF.orth i j hj.symm) (X g)
    have h3 := hpars _ hmem
    rw [tr_projection htr hmem, mul_comm ((4 : ℝ) • (c i * (c j * X g)))] at h3
    rw [← h3]
    exact sum_congr rfl fun α _ => by rw [tr_projection htr (hu α)]
  -- the sum over an orthonormal basis of one Peirce space
  have h2 : ∀ j, j ≠ i →
      ∫ g, (m * t g ^ (m - 1) * tr (X g * (4 : ℝ) • (c i * (c j * X g))) +
        a * (t g ^ m * (tr (c j * X g) - t g))) ∂μ = 0 := by
    intro j hj
    obtain ⟨u, hu, hu1, hsum⟩ := hbasis j hj
    have h3 : ∀ g, m * t g ^ (m - 1) * tr (X g * (4 : ℝ) • (c i * (c j * X g))) +
        a * (t g ^ m * (tr (c j * X g) - t g)) =
        ∑ α, (m * t g ^ (m - 1) * tr (u α * X g) ^ 2 +
          t g ^ m * (tr (c j * X g) - t g)) := by
      intro g
      rw [sum_add_distrib, ← mul_sum, hsum]
      simp
    simp_rw [h3]
    have h4 : ∀ α ∈ (univ : Finset (Fin a)), Integrable (fun g =>
        m * t g ^ (m - 1) * tr (u α * X g) ^ 2 + t g ^ m * (tr (c j * X g) - t g)) μ :=
      fun α _ => integrable_of_continuous
        (((continuous_const.mul ((hcont _ _).pow _)).mul ((hcont _ _).pow _)).add
          (((hcont _ _).pow _).mul ((hcont _ _).sub (hcont _ _))))
    rw [integral_finsetSum _ h4]
    exact sum_eq_zero fun α _ => h1 j hj (u α) (hu α) (hu1 α)
  -- the sum over the Peirce spaces
  have h3 : ∫ g, (m * t g ^ (m - 1) * (2 * t g * (1 - t g)) +
      a * (t g ^ m * (1 - Fintype.card ι * t g))) ∂μ = 0 := by
    have e1 : ∀ g, m * t g ^ (m - 1) * (2 * t g * (1 - t g)) +
        a * (t g ^ m * (1 - Fintype.card ι * t g)) =
        ∑ j ∈ univ.erase i, (m * t g ^ (m - 1) * tr (X g * (4 : ℝ) • (c i * (c j * X g))) +
          a * (t g ^ m * (tr (c j * X g) - t g))) := by
      intro g
      have e2 : ∑ j ∈ univ.erase i, tr (c j * X g) = 1 - t g := by
        have e3 : ∑ j, tr (c j * X g) = 1 := by
          rw [← map_sum, ← sum_mul, hF.sum, one_mul, htX]
        rw [← e3, ← add_sum_erase _ _ (mem_univ i)]
        change _ = t g + _ - t g
        ring
      rw [sum_add_distrib, ← mul_sum, sum_projection htr hF (hXX g) i, ← mul_sum, ← mul_sum,
        sum_sub_distrib, e2, sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
        Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i⟩), Nat.cast_one]
      change _ = m * t g ^ (m - 1) * (2 * t g * (1 - t g)) + _
      ring
    simp_rw [e1]
    have h4 : ∀ j ∈ univ.erase i, Integrable (fun g =>
        m * t g ^ (m - 1) * tr (X g * (4 : ℝ) • (c i * (c j * X g))) +
          a * (t g ^ m * (tr (c j * X g) - t g))) μ := by
      intro j hj
      refine integrable_of_continuous (((continuous_const.mul ((hcont _ _).pow _)).mul ?_).add
        (continuous_const.mul (((hcont _ _).pow _).mul ((hcont _ _).sub (hcont _ _)))))
      obtain ⟨u, -, -, hsum⟩ := hbasis j (ne_of_mem_erase hj)
      simp_rw [← hsum]
      exact continuous_finsetSum _ fun α _ => (hcont _ _).pow _
    rw [integral_finsetSum _ h4]
    exact sum_eq_zero fun j hj => h2 j (ne_of_mem_erase hj)
  have h4 : ∀ g, m * t g ^ (m - 1) * (2 * t g * (1 - t g)) +
      a * (t g ^ m * (1 - Fintype.card ι * t g)) =
      (2 * m + a) * t g ^ m - (2 * m + a * Fintype.card ι) * t g ^ (m + 1) := by
    intro g
    rcases m with _ | m
    · simp only [Nat.cast_zero, pow_zero]; ring
    · rw [Nat.add_sub_cancel]; ring
  simp_rw [h4] at h3
  have hpow : ∀ k, Integrable (fun g => t g ^ k) μ := fun k =>
    integrable_of_continuous ((hcont _ _).pow _)
  rw [integral_sub ((hpow _).const_mul _) ((hpow _).const_mul _), integral_const_mul,
    integral_const_mul] at h3
  linarith

omit [DecidableEq ι] in
/-- Proposition 4.4, the Beta law, for a general Jordan algebra. `J` has a positive definite
associative trace form, `c_1, …, c_r` is a Jordan frame with `r ≥ 2`, and the Peirce spaces `J_ij`,
`j ≠ i`, have the common dimension `a > 0` (the Peirce constant; in a simple `J` all `J_ij` have the
same dimension). `G` is a compact group with invariant probability measure that acts by
automorphisms preserving the trace and contains the one-parameter groups of the inner derivations.
For an idempotent `c'` of trace one the law of `⟨c_i, k c'⟩` is `Beta(a/2, a(r-1)/2)`. -/
theorem beta_law_jordan (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hF : JordanFrame tr c) {a : ℕ} (ha0 : 0 < a)
    (hr : 2 ≤ Fintype.card ι) {i : ι}
    (ha : ∀ j, j ≠ i → Module.finrank ℝ (peirceSpace (c i) (c j)) = a) (hc' : c' * c' = c')
    (htc' : tr c' = 1) (haut : ∀ g, IsAut (ρ g)) (hρ : ∀ g x, tr (ρ g x) = tr x)
    (hcont : ∀ x y, Continuous fun g => tr (x * ρ g y)) (hin : ContainsInner tr ρ) :
    μ.map (fun g => tr (c i * ρ g c')) =
      betaMeasure ((a : ℝ) / 2) (a * ((Fintype.card ι : ℝ) - 1) / 2) := by
  classical
  have ha1 : (0 : ℝ) < a := Nat.cast_pos.2 ha0
  have hr1 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hr
  have hα : (0 : ℝ) < a / 2 := by positivity
  have hβ : 0 < (a : ℝ) * ((Fintype.card ι : ℝ) - 1) / 2 := by
    have : 0 < (Fintype.card ι : ℝ) - 1 := by linarith
    positivity
  have := isProbabilityMeasureBeta hα hβ
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) (hcont (c i) c').aemeasurable).2
    inferInstance
  refine ext_of_moments ?_ betaMeasure_compl fun m => ?_
  · rw [Measure.map_apply (hcont _ _).measurable measurableSet_Icc.compl]
    convert measure_empty (μ := μ)
    refine Set.eq_empty_of_forall_notMem fun g hg => hg ?_
    have h0 : ∀ x, 0 ≤ tr (x * x) := fun x => by
      by_cases hx : x = 0
      · simp [hx]
      · exact (hpos x hx).le
    set x := ρ g c' with hx
    have hxx : x * x = x := by rw [hx, ← (haut g).2, hc']
    have htx : tr x = 1 := (hρ g c').trans htc'
    have hsq : ∀ e : J, tr ((e - x) * (e - x)) = tr (e * e) - 2 * tr (e * x) + tr (x * x) := by
      intro e
      rw [sub_mul, mul_sub, mul_sub, mul_comm x e, map_sub, map_sub, map_sub]; ring
    have h1 := h0 (c i - x)
    rw [hsq, hF.idem, hF.trace, hxx, htx] at h1
    have h2 : 0 ≤ 2 * tr (c i * x) * (1 - tr (c i * x)) := by
      rw [← sum_projection htr hF hxx i]
      refine sum_nonneg fun j hj => ?_
      have hmem := projection_mem (hF.idem i) (hF.idem j)
        (hF.orth i j (ne_of_mem_erase hj).symm) x
      rw [mul_comm x, ← tr_projection htr hmem]
      exact h0 _
    refine ⟨?_, by linarith⟩
    by_contra h3
    push Not at h3
    nlinarith
  · rw [integral_map (hcont _ _).aemeasurable (continuous_pow m).aestronglyMeasurable]
    induction m with
    | zero => simp only [pow_zero, integral_const, probReal_univ]
    | succ m ih =>
      have h2 := moment_recursion (μ := μ) htr hpos hF ha hc' htc' haut hρ hcont hin m
      have h3 := moment_betaMeasure_succ hα hβ m
      have h4 : (0 : ℝ) < 2 * m + a * Fintype.card ι := by positivity
      refine mul_left_cancel₀ h4.ne' (h2.trans ?_)
      rw [ih]
      linear_combination -2 * h3

end CommunicationTransport
