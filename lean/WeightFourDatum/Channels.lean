/-
"The Weight-Four Datum", Proposition 3.3 and Remark 3.3, the rest of Lemma 3.2 on `𝔣₄ ⊗ V`, and the
dimension count (1): the channel projectors are the Lagrange polynomials in the cross operator.

The channels are defined as the eigenspaces `Ch26`, `Ch273`, `Ch1053` of `Δ` for the eigenvalues
`-9`, `-3`, `1`. Their dimensions 26, 273, 1053 are computed from `tr Δ = 0` and the quadratic
equation `(Δ + 3)(Δ - 1) = 5 q* q`. That they are irreducible under `F₄` is
proved in `Irreducible.lean`.
-/
import WeightFourDatum.Target

namespace WeightFourDatum

noncomputable section

open Albert LinearMap Module.End
open Module (finrank)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The channel **26**: the eigenspace of `Δ` for `-9`. -/
def Ch26 : Submodule ℝ T := eigenspace cross (-9)

/-- The channel **273**: the eigenspace of `Δ` for `-3`. -/
def Ch273 : Submodule ℝ T := eigenspace cross (-3)

/-- The channel **1053**: the eigenspace of `Δ` for `1`. -/
def Ch1053 : Submodule ℝ T := eigenspace cross 1

lemma mem_Ch26 {t : T} : t ∈ Ch26 ↔ cross t = (-9 : ℝ) • t := mem_eigenspace_iff
lemma mem_Ch273 {t : T} : t ∈ Ch273 ↔ cross t = (-3 : ℝ) • t := mem_eigenspace_iff
lemma mem_Ch1053 {t : T} : t ∈ Ch1053 ↔ cross t = t := by
  rw [Ch1053, mem_eigenspace_iff, one_smul]

/-- `Π₂₆ = (Δ + 3)(Δ - 1)/60`. -/
def Pi26 : Module.End ℝ T := (60 : ℝ)⁻¹ • ((cross + (3 : ℝ) • 1) * (cross - 1))

/-- `Π₂₇₃ = (Δ + 9)(Δ - 1)/(-24)`. -/
def Pi273 : Module.End ℝ T := (-24 : ℝ)⁻¹ • ((cross + (9 : ℝ) • 1) * (cross - 1))

/-- `Π₁₀₅₃ = (Δ + 9)(Δ + 3)/40`. -/
def Pi1053 : Module.End ℝ T := (40 : ℝ)⁻¹ • ((cross + (9 : ℝ) • 1) * (cross + (3 : ℝ) • 1))

lemma Pi26_apply (t : T) :
    Pi26 t = (60 : ℝ)⁻¹ • (cross (cross t) + (2 : ℝ) • cross t - (3 : ℝ) • t) := by
  simp only [Pi26, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, Module.End.one_apply, map_sub]
  module

lemma Pi273_apply (t : T) :
    Pi273 t = (-24 : ℝ)⁻¹ • (cross (cross t) + (8 : ℝ) • cross t - (9 : ℝ) • t) := by
  simp only [Pi273, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, Module.End.one_apply, map_sub]
  module

lemma Pi1053_apply (t : T) :
    Pi1053 t = (40 : ℝ)⁻¹ • (cross (cross t) + (12 : ℝ) • cross t + (27 : ℝ) • t) := by
  simp only [Pi1053, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.add_apply,
    Module.End.one_apply, map_add, map_smul]
  module

lemma cross_cubed (t : T) : cross (cross (cross t)) =
    (-11 : ℝ) • cross (cross t) - (15 : ℝ) • cross t + (27 : ℝ) • t := by
  have h := LinearMap.congr_fun cross_cubic t
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, map_sub, map_add, map_smul, LinearMap.zero_apply] at h
  linear_combination (norm := module) h

/-- `Π₂₆` is the projection onto the channel **26**. -/
theorem isProj_Pi26 : LinearMap.IsProj Ch26 Pi26 where
  map_mem t := by
    rw [mem_Ch26, Pi26_apply]
    simp only [map_smul, map_sub, map_add, cross_cubed]; module
  map_id t h := by rw [mem_Ch26] at h; rw [Pi26_apply, h, map_smul, h]; module

/-- `Π₂₇₃` is the projection onto the channel **273**. -/
theorem isProj_Pi273 : LinearMap.IsProj Ch273 Pi273 where
  map_mem t := by
    rw [mem_Ch273, Pi273_apply]
    simp only [map_smul, map_sub, map_add, cross_cubed]; module
  map_id t h := by rw [mem_Ch273] at h; rw [Pi273_apply, h, map_smul, h]; module

/-- `Π₁₀₅₃` is the projection onto the channel **1053**. -/
theorem isProj_Pi1053 : LinearMap.IsProj Ch1053 Pi1053 where
  map_mem t := by
    rw [mem_Ch1053, Pi1053_apply]
    simp only [map_smul, map_add, cross_cubed]; module
  map_id t h := by rw [mem_Ch1053] at h; rw [Pi1053_apply, h, h]; module

lemma Pi_sum (t : T) : Pi26 t + Pi273 t + Pi1053 t = t := by
  rw [Pi26_apply, Pi273_apply, Pi1053_apply]; module

/-- Proposition 3.3: the three Lagrange polynomials in `Δ` are idempotents, annihilate each other
and sum to the identity. -/
theorem projectors : IsIdempotentElem Pi26 ∧ IsIdempotentElem Pi273 ∧ IsIdempotentElem Pi1053 ∧
    Pi26 + Pi273 + Pi1053 = 1 ∧ Pi26 * Pi273 = 0 ∧ Pi273 * Pi26 = 0 ∧ Pi26 * Pi1053 = 0 ∧
    Pi1053 * Pi26 = 0 ∧ Pi273 * Pi1053 = 0 ∧ Pi1053 * Pi273 = 0 := by
  have a : ∀ t ∈ Ch26, Pi273 t = 0 ∧ Pi1053 t = 0 := fun t h => by
    rw [mem_Ch26] at h; rw [Pi273_apply, Pi1053_apply, h, map_smul, h]; constructor <;> module
  have b : ∀ t ∈ Ch273, Pi26 t = 0 ∧ Pi1053 t = 0 := fun t h => by
    rw [mem_Ch273] at h; rw [Pi26_apply, Pi1053_apply, h, map_smul, h]; constructor <;> module
  have c : ∀ t ∈ Ch1053, Pi26 t = 0 ∧ Pi273 t = 0 := fun t h => by
    rw [mem_Ch1053] at h; rw [Pi26_apply, Pi273_apply, h, h]; constructor <;> module
  exact ⟨isProj_Pi26.isIdempotentElem, isProj_Pi273.isIdempotentElem,
    isProj_Pi1053.isIdempotentElem, LinearMap.ext Pi_sum,
    LinearMap.ext fun t => (b _ (isProj_Pi273.map_mem t)).1,
    LinearMap.ext fun t => (a _ (isProj_Pi26.map_mem t)).1,
    LinearMap.ext fun t => (c _ (isProj_Pi1053.map_mem t)).1,
    LinearMap.ext fun t => (a _ (isProj_Pi26.map_mem t)).2,
    LinearMap.ext fun t => (c _ (isProj_Pi1053.map_mem t)).2,
    LinearMap.ext fun t => (b _ (isProj_Pi273.map_mem t)).2⟩

/-- The projectors are self-adjoint, so the channels are orthogonal. -/
theorem projectors_symm : Pi26.IsSymmetric ∧ Pi273.IsSymmetric ∧ Pi1053.IsSymmetric := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · rw [Pi26_apply, Pi26_apply]
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_add_left, inner_sub_right,
      inner_add_right, cross_symm _ y, cross_symm x, RCLike.conj_to_real]
  · rw [Pi273_apply, Pi273_apply]
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_add_left, inner_sub_right,
      inner_add_right, cross_symm _ y, cross_symm x, RCLike.conj_to_real]
  · rw [Pi1053_apply, Pi1053_apply]
    simp only [inner_smul_left, inner_smul_right, inner_add_left,
      inner_add_right, cross_symm _ y, cross_symm x, RCLike.conj_to_real]

/-- The second half of (3): `Π₂₆ = q* q/12`. -/
theorem Pi26_eq : Pi26 = (12 : ℝ)⁻¹ • qq := by
  rw [Pi26, cross_quadratic, smul_smul]; norm_num

/-! ### The kernel of `q` -/

lemma qq_apply_eq_zero {t : T} (h : q t = 0) : qq t = 0 := by
  rw [qq, LinearMap.comp_apply, h, map_zero]

lemma cross_sq_of_ker {t : T} (h : q t = 0) :
    cross (cross t) = (3 : ℝ) • t - (2 : ℝ) • cross t := by
  have h1 := LinearMap.congr_fun cross_quadratic t
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, map_sub, qq_apply_eq_zero h, smul_zero] at h1
  linear_combination (norm := module) h1

/-- Remark 3.3: on `ker q` the projectors are `Π₂₆ = 0`, `Π₂₇₃ = (1 - Δ)/4`,
`Π₁₀₅₃ = (Δ + 3)/4`. -/
theorem projectors_ker {t : T} (h : q t = 0) : Pi26 t = 0 ∧
    Pi273 t = (4 : ℝ)⁻¹ • (t - cross t) ∧ Pi1053 t = (4 : ℝ)⁻¹ • (cross t + (3 : ℝ) • t) := by
  rw [Pi26_apply, Pi273_apply, Pi1053_apply, cross_sq_of_ker h]
  refine ⟨?_, ?_, ?_⟩ <;> module

/-- `q` vanishes on the channels **273** and **1053**, and `ker q` is their sum. -/
theorem ker_q : LinearMap.ker q = Ch273 ⊔ Ch1053 := by
  have hq : ∀ (r : ℝ) (t : T), r ≠ -9 → cross t = r • t → q t = 0 := fun r t hr h => by
    have h1 := LinearMap.congr_fun q_cross t
    rw [LinearMap.comp_apply, h, map_smul, LinearMap.smul_apply, ← sub_eq_zero, ← sub_smul] at h1
    exact (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hr)
  refine le_antisymm (fun t h => ?_) (sup_le (fun t h => ?_) (fun t h => ?_))
  · rw [LinearMap.mem_ker] at h
    have h1 := Pi_sum t
    rw [(projectors_ker h).1, zero_add] at h1
    rw [← h1]
    exact Submodule.add_mem_sup (isProj_Pi273.map_mem t) (isProj_Pi1053.map_mem t)
  · exact hq (-3) t (by norm_num) (mem_Ch273.1 h)
  · exact hq 1 t (by norm_num) (by rw [one_smul]; exact mem_Ch1053.1 h)

/-! ### Dimensions -/

theorem finrank_V : finrank ℝ V = 26 := by
  have h := LinearMap.finrank_range_add_finrank_ker tr
  have h1 : LinearMap.range tr = ⊤ := LinearMap.range_eq_top.2 fun r =>
    ⟨(r * 3⁻¹) • (1 : Albert), by rw [map_smul, tr_one, smul_eq_mul]; ring⟩
  rw [h1, finrank_top, Module.finrank_self, Albert.finrank_eq] at h
  change finrank ℝ (LinearMap.ker tr) = 26
  omega

/-- `dim (𝔣₄ ⊗ V) = 1352`. -/
theorem finrank_T : finrank ℝ T = 1352 := by
  rw [Module.finrank_tensorProduct, finrank_f4, finrank_V]

/-- The dimension count in (1): `ker q` has dimension 1326. -/
theorem finrank_ker_q : finrank ℝ (LinearMap.ker q) = 1326 := by
  have h := LinearMap.finrank_range_add_finrank_ker q
  rw [LinearMap.range_eq_top.2 q_surjective, finrank_top, finrank_V, finrank_T] at h
  omega

lemma trace_cross : trace ℝ T cross = 0 := by
  have h : ∀ X : f4, trace ℝ V (actV X) = 0 := fun X => by
    rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ V)]
    exact Finset.sum_eq_zero fun i _ => ev_skew_self X _
  rw [cross, map_neg, map_sum, Finset.sum_eq_zero fun c _ => ?_, neg_zero]
  rw [LinearMap.trace_tensorProduct', h, mul_zero]

lemma trace_qq : trace ℝ T qq = 312 := by
  rw [qq, LinearMap.trace_comp_comm', q_adjoint_q, map_smul, LinearMap.trace_id, finrank_V]
  norm_num

lemma trace_cross_sq : trace ℝ T (cross * cross) = 5616 := by
  have h : cross * cross = (5 : ℝ) • qq - (2 : ℝ) • cross + (3 : ℝ) • LinearMap.id := by
    rw [← cross_quadratic]
    simp only [mul_sub, add_mul, mul_one, smul_mul_assoc, one_mul]
    rw [Module.End.one_eq_id]
    module
  rw [h, map_add, map_sub, map_smul, map_smul, map_smul, trace_qq, trace_cross, LinearMap.trace_id,
    finrank_T]
  norm_num

/-- The eigenspaces of the cross operator have the dimensions 26, 273 and 1053. -/
theorem finrank_channels : finrank ℝ Ch26 = 26 ∧ finrank ℝ Ch273 = 273 ∧
    finrank ℝ Ch1053 = 1053 := by
  have h26 := isProj_Pi26.trace
  have h273 := isProj_Pi273.trace
  have h1053 := isProj_Pi1053.trace
  have e273 : Pi273 = (-24 : ℝ)⁻¹ • (cross * cross + (8 : ℝ) • cross - (9 : ℝ) • LinearMap.id) :=
    LinearMap.ext Pi273_apply
  have e1053 : Pi1053 =
      (40 : ℝ)⁻¹ • (cross * cross + (12 : ℝ) • cross + (27 : ℝ) • LinearMap.id) :=
    LinearMap.ext Pi1053_apply
  rw [Pi26_eq, map_smul, trace_qq] at h26
  rw [e273, map_smul, map_sub, map_add, map_smul, map_smul, trace_cross_sq, trace_cross,
    LinearMap.trace_id, finrank_T] at h273
  rw [e1053, map_smul, map_add, map_add, map_smul, map_smul, trace_cross_sq, trace_cross,
    LinearMap.trace_id, finrank_T] at h1053
  norm_num at h26 h273 h1053
  exact ⟨by exact_mod_cast h26.symm, by exact_mod_cast h273.symm, by exact_mod_cast h1053.symm⟩

end

end WeightFourDatum
