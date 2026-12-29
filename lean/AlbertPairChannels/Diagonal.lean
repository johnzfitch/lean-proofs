/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra": every
element of the Albert algebra is moved to a diagonal matrix by an automorphism
(`exists_diagonal`).

The group `F₄` is compact, so the sum of the squares of the diagonal entries of `g x` has a
largest value. If an entry of `g x` were not zero, an automorphism that fixes the diagonal would
make it real, and a rotation in the two coordinates would remove it and make the sum larger. This
is Jacobi's argument for symmetric matrices.
-/
import AlbertPairChannels.Automorphisms
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J

/-! ### Compactness of the group -/

/-- The product of `J` as a continuous bilinear map. -/
noncomputable def mulC : J →L[ℝ] J →L[ℝ] J := L.toContinuousBilinearMap

@[simp] lemma mulC_apply (x y : J) : mulC x y = x * y := rfl

instance : ContinuousMul J := ⟨mulC.continuous₂⟩

/-- An automorphism as a continuous linear map. -/
noncomputable def F4.toCLM (g : F4) : J →L[ℝ] J := (toLI g : J ≃L[ℝ] J)

@[simp] lemma F4.toCLM_apply (g : F4) (x : J) : F4.toCLM g x = g x := rfl

lemma F4.norm_toCLM_le (g : F4) : ‖F4.toCLM g‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul, F4.toCLM_apply, F4.norm_map]

lemma isClosed_all {X ι : Type*} [TopologicalSpace X] {p : ι → X → Prop}
    (h : ∀ i, IsClosed {x | p i x}) : IsClosed {x | ∀ i, p i x} := by
  rw [Set.ofPred_forall]; exact isClosed_iInter h

/-- The automorphisms form a compact set of linear maps. -/
theorem isCompact_range_toCLM : IsCompact (Set.range F4.toCLM) := by
  have hS : Set.range F4.toCLM =
      {f : J →L[ℝ] J | (∀ x y, f (x * y) = f x * f y) ∧ ∀ x, ‖f x‖ = ‖x‖} := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨fun x y => F4.map_mul g x y, fun x => F4.norm_map g x⟩
    · rintro ⟨h1, h2⟩
      have hi : Function.Injective f.toLinearMap := by
        refine (injective_iff_map_eq_zero f.toLinearMap).2 fun x hx => ?_
        rw [← norm_eq_zero, ← h2 x, norm_eq_zero]; exact hx
      exact ⟨⟨LinearEquiv.ofInjectiveEndo f.toLinearMap hi, h1⟩,
        ContinuousLinearMap.ext fun _ => rfl⟩
  rw [hS]
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hc : ∀ x : J, Continuous fun f : J →L[ℝ] J => f x := fun x =>
      (ContinuousLinearMap.apply ℝ J x).continuous
    refine IsClosed.and (isClosed_all fun x => isClosed_all fun y => ?_)
      (isClosed_all fun x => ?_)
    · exact isClosed_eq (hc _) ((hc x).mul (hc y))
    · exact isClosed_eq (hc x).norm continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : J →L[ℝ] J)) (r := 1)).subset ?_
    rintro f ⟨_, h2⟩
    rw [mem_closedBall_zero_iff]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul, h2]

/-! ### Frame automorphisms on `J` -/

/-- `f` keeps the diagonal and acts on the entry opposite to `k` by `A k`. -/
structure IsFr (f : F4) (A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)) : Prop where
  diag : ∀ x k, (f x).dg k = x.dg k
  entry : ∀ x k, (f x).en k = A k (x.en k)

/-- The triple of multiplications by a unit octonion `u`: `z ↦ (ū z) ū` on the entry opposite to
`j`, `z ↦ u z` on the next entry and `z ↦ z u` on the last. -/
lemma exists_mult (u : Oct) (hu : Oct.normSq u = 1) (j : Fin 3) :
    ∃ (f : F4) (A : Fin 3 → (Oct ≃ₗ[ℝ] Oct)), IsFr f A ∧
      (∀ z, A j z = (star u * z) * star u) ∧ (∀ z, A (j + 1) z = u * z) ∧
      ∀ z, A (j + 2) z = z * u := by
  obtain ⟨f, A, hf, h⟩ := RotationSeparation.exists_mult u hu j
  exact ⟨F4.ofAut f, A, ⟨fun x k => congrFun (hf.diag x) k, hf.entry⟩, h⟩

/-! ### The diagonal form -/

/-- The sum of the squares of the diagonal entries. -/
noncomputable def dsq (x : J) : ℝ := ∑ i, x.dg i ^ 2

lemma dsq_cyc (j : Fin 3) (x : J) : dsq (cyc j x) = dsq x := by
  simp only [dsq, dg_cyc]
  exact Equiv.sum_comp (Equiv.addRight j) fun i => x.dg i ^ 2

/-- An angle for which `p cos θ = q sin θ`. -/
lemma exists_angle (p q : ℝ) : ∃ θ : ℝ, p * Real.cos θ = q * Real.sin θ := by
  by_cases h : (⟨q, p⟩ : ℂ) = 0
  · have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im] at h1 h2
    exact ⟨0, by rw [h1, h2]; ring⟩
  · refine ⟨(⟨q, p⟩ : ℂ).arg, ?_⟩
    rw [Complex.cos_arg h, Complex.sin_arg]; ring

/-- A nonzero entry can be moved to the diagonal. -/
lemma exists_dsq_lt {x : J} {k : Fin 3} (hk : x.en k ≠ 0) : ∃ g : F4, dsq x < dsq (g x) := by
  set y := cyc (k + 1) x with hy
  have hy2 : y.en 2 ≠ 0 := by
    rw [hy, en_cyc, add_comm, add_assoc]
    have : (1 : Fin 3) + 2 = 0 := rfl
    rwa [this, add_zero]
  obtain ⟨u, hu, ⟨r, hr⟩, _⟩ := exists_unit_real (y.en 2)
  obtain ⟨f, A, hf, -, h1, -⟩ := exists_mult u hu 1
  have hz : (f y).en 2 = ofR r := (hf.entry y 2).trans ((h1 _).trans hr)
  have hr0 : r ≠ 0 := by
    rintro rfl
    have := congrArg Oct.normSq hr
    rw [Oct.normSq_mul, hu, one_mul] at this
    exact hy2 (normSq_eq_zero' (this.trans (by simp [Oct.normSq])))
  obtain ⟨θ, hθ⟩ := exists_angle (2 * r) (y.dg 1 - y.dg 0)
  refine ⟨rot (θ / 2) * f * cyc (k + 1), ?_⟩
  rw [← dsq_cyc (k + 1) x, ← hy, F4.mul_apply, F4.mul_apply, ← hy]
  have e0 := dg_rot_zero (θ / 2) (f y)
  have e1 := dg_rot_one (θ / 2) (f y)
  have e2 := dg_rot_two (θ / 2) (f y)
  rw [hz, re_ofR, hf.diag, hf.diag] at e0 e1
  rw [hf.diag] at e2
  have hc : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    rw [← Real.cos_two_mul', mul_div_cancel₀ _ two_ne_zero]
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
  rw [hc, hs] at hθ
  have h1 := Real.sin_sq_add_cos_sq (θ / 2)
  set c := Real.cos (θ / 2)
  set s := Real.sin (θ / 2)
  have key : ((rot (θ / 2) (f y)).dg 0) ^ 2 + ((rot (θ / 2) (f y)).dg 1) ^ 2 =
      y.dg 0 ^ 2 + y.dg 1 ^ 2 + 2 * r ^ 2 := by
    have hm : c * s * (y.dg 0 - y.dg 1) + (c ^ 2 - s ^ 2) * r = 0 := by linear_combination hθ / 2
    have : ((rot (θ / 2) (f y)).dg 0) ^ 2 + ((rot (θ / 2) (f y)).dg 1) ^ 2 +
        2 * (c * s * (y.dg 0 - y.dg 1) + (c ^ 2 - s ^ 2) * r) ^ 2 =
        (s ^ 2 + c ^ 2) ^ 2 * (y.dg 0 ^ 2 + y.dg 1 ^ 2 + 2 * r ^ 2) := by
      rw [e0, e1]; ring
    rw [hm, h1] at this
    linarith
  rw [dsq, dsq, Fin.sum_univ_three, Fin.sum_univ_three, key, e2]
  have := sq_pos_of_ne_zero hr0
  linarith

/-- Every element of the Albert algebra is moved to a diagonal matrix by an automorphism. -/
theorem exists_diagonal (x : J) : ∃ (g : F4) (d : Fin 3 → ℝ), g x = J.mk d 0 := by
  have hc : Continuous fun f : J →L[ℝ] J => dsq (f x) := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact (((dgL i).continuous_of_finiteDimensional).comp
      (ContinuousLinearMap.apply ℝ J x).continuous).pow 2
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ :=
    isCompact_range_toCLM.exists_isMaxOn ⟨F4.toCLM 1, 1, rfl⟩ hc.continuousOn
  refine ⟨g, (g x).dg, J.ext (fun k => by rw [dg_mk]) fun k => ?_⟩
  rw [en_mk]
  by_contra hk
  obtain ⟨h, hh⟩ := exists_dsq_lt hk
  exact absurd (hg ⟨h * g, rfl⟩) (not_le.2 hh)

end AlbertPairChannels
