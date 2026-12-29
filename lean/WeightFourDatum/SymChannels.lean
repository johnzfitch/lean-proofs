/-
"The Weight-Four Datum", Section 2.2, Lemma 2.2: the summand of dimension 1053 in `Sym² 𝔣₄`.

On the symmetric operators of trace zero `(A + 2)(A - 5) = 0` by `SymOperators.lean`, so the
dimensions of the eigenspaces follow from the traces of `1` and `A`. The result is
`dim = 1, 324, 1053` with `C₂ = 0, 26, 40` (`diag1053`). In `𝔣₄ ⊗ V` and `Λ³V` the **1053** has
`C₂ = 32`.
-/
import WeightFourDatum.SymOperators

namespace WeightFourDatum

noncomputable section

open Albert
open LinearMap (trace)
open Module (finrank)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The dimensions -/

lemma opA_one : opA 1 = (18 : ℝ) • 1 := LinearMap.ext fun X => by
  rw [opA_apply]
  simp only [Module.End.one_apply, sum_lie_lie, neg_neg, LinearMap.smul_apply]

lemma trace_one : trace ℝ f4 (1 : Module.End ℝ f4) = 52 := by
  rw [LinearMap.trace_one, finrank_f4]; norm_num

/-- The rank one map `S ↦ tr(S) 1`. -/
def trOne : Module.End ℝ (Module.End ℝ f4) :=
  LinearMap.toSpanSingleton ℝ (Module.End ℝ f4) 1 ∘ₗ trace ℝ f4

lemma trOne_apply (S : Module.End ℝ f4) : trOne S = trace ℝ f4 S • (1 : Module.End ℝ f4) := rfl

lemma trace_trOne : trace ℝ (Module.End ℝ f4) trOne = 52 := by
  rw [trOne, LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ (.singleton Unit ℝ)]
  simp [trace_one, -LinearMap.trace_one]

/-- The projection to the symmetric operators with trace zero. -/
def pr0 : Module.End ℝ (Module.End ℝ f4) := (2⁻¹ : ℝ) • (1 + tp) - (52⁻¹ : ℝ) • trOne

lemma pr0_apply (S : Module.End ℝ f4) :
    pr0 S = (2⁻¹ : ℝ) • (S + tp S) - (52⁻¹ : ℝ) • (trace ℝ f4 S • (1 : Module.End ℝ f4)) := rfl

lemma tp_eq {S : Module.End ℝ f4} (hS : S ∈ Sy) : tp S = S :=
  LinearMap.ext fun X => ext_inner_right ℝ fun Y => by
    rw [tp_apply, LinearMap.adjoint_inner_left, hS]

lemma trace_tp_apply (S : Module.End ℝ f4) : trace ℝ f4 (tp S) = trace ℝ f4 S := by
  let t := stdOrthonormalBasis ℝ f4
  rw [LinearMap.trace_eq_sum_inner _ t, LinearMap.trace_eq_sum_inner _ t]
  exact Finset.sum_congr rfl fun c _ => by
    rw [tp_apply, LinearMap.adjoint_inner_right, real_inner_comm]

lemma one_mem : (1 : Module.End ℝ f4) ∈ Sy := fun _ _ => rfl

lemma isProj_pr0 : LinearMap.IsProj Sy0 pr0 where
  map_mem S := by
    refine ⟨sub_mem (Sy.smul_mem _ fun X Y => ?_) (Sy.smul_mem _ (Sy.smul_mem _ one_mem)),
      LinearMap.mem_ker.2 ?_⟩
    · change (inner ℝ (S X + tp S X) Y : ℝ) = inner ℝ X (S Y + tp S Y)
      rw [inner_add_left, inner_add_right, tp_apply, LinearMap.adjoint_inner_left,
        LinearMap.adjoint_inner_right]
      ring
    · rw [pr0_apply, map_sub, map_smul, map_smul, map_smul, map_add, trace_tp_apply, trace_one]
      simp only [smul_eq_mul]; ring
  map_id S hS := by
    rw [pr0_apply, tp_eq hS.1, LinearMap.mem_ker.1 hS.2]; module

lemma trace_pr0 : trace ℝ (Module.End ℝ f4) pr0 = 1377 := by
  rw [pr0, map_sub, map_smul, map_smul, map_add, trace_tp, trace_trOne, LinearMap.trace_one,
    Module.finrank_linearMap, finrank_f4]
  norm_num

lemma trace_opA_pr0 : trace ℝ (Module.End ℝ f4) (opA * pr0) = -486 := by
  have h : opA * trOne = (18 : ℝ) • trOne := LinearMap.ext fun S => by
    rw [Module.End.mul_apply, trOne_apply, map_smul, opA_one, LinearMap.smul_apply, trOne_apply,
      smul_comm]
  rw [pr0, mul_sub, mul_smul_comm, mul_smul_comm, mul_add, mul_one, h, map_sub, map_smul, map_smul,
    map_smul, map_add, trace_opA, trace_opA_tp, trace_trOne]
  norm_num

/-- The summand **1** of `Sym² 𝔣₄`: the multiples of the identity. -/
def Sy1 : Submodule ℝ (Module.End ℝ f4) := Submodule.span ℝ {1}

/-- The summand **324** of `Sym² 𝔣₄`. -/
def Sy324 : Submodule ℝ (Module.End ℝ f4) := Sy0 ⊓ Module.End.eigenspace opA 5

/-- The summand **1053** of `Sym² 𝔣₄`. -/
def Sy1053 : Submodule ℝ (Module.End ℝ f4) := Sy0 ⊓ Module.End.eigenspace opA (-2)

lemma isProj_324 : LinearMap.IsProj Sy324 ((7⁻¹ : ℝ) • ((opA + (2 : ℝ) • 1) * pr0)) where
  map_mem S := by
    have h := isProj_pr0.map_mem S
    have h1 := opA_quadratic h
    have h2 : ((7⁻¹ : ℝ) • ((opA + (2 : ℝ) • 1) * pr0)) S =
      (7⁻¹ : ℝ) • (opA (pr0 S) + (2 : ℝ) • pr0 S) := rfl
    rw [h2]
    refine ⟨Sy0.smul_mem _ (add_mem (opA_mem0 h) (Sy0.smul_mem _ h)),
      Module.End.mem_eigenspace_iff.2 ?_⟩
    rw [map_smul, map_add, map_smul, h1]; module
  map_id S hS := by
    have h2 : ((7⁻¹ : ℝ) • ((opA + (2 : ℝ) • 1) * pr0)) S =
      (7⁻¹ : ℝ) • (opA (pr0 S) + (2 : ℝ) • pr0 S) := rfl
    rw [h2, isProj_pr0.map_id S hS.1, Module.End.mem_eigenspace_iff.1 hS.2]; module

lemma isProj_1053 : LinearMap.IsProj Sy1053 ((7⁻¹ : ℝ) • (((5 : ℝ) • 1 - opA) * pr0)) where
  map_mem S := by
    have h := isProj_pr0.map_mem S
    have h1 := opA_quadratic h
    have h2 : ((7⁻¹ : ℝ) • (((5 : ℝ) • 1 - opA) * pr0)) S =
      (7⁻¹ : ℝ) • ((5 : ℝ) • pr0 S - opA (pr0 S)) := rfl
    rw [h2]
    refine ⟨Sy0.smul_mem _ (sub_mem (Sy0.smul_mem _ h) (opA_mem0 h)),
      Module.End.mem_eigenspace_iff.2 ?_⟩
    rw [map_smul, map_sub, map_smul, h1]; module
  map_id S hS := by
    have h2 : ((7⁻¹ : ℝ) • (((5 : ℝ) • 1 - opA) * pr0)) S =
      (7⁻¹ : ℝ) • ((5 : ℝ) • pr0 S - opA (pr0 S)) := rfl
    rw [h2, isProj_pr0.map_id S hS.1, Module.End.mem_eigenspace_iff.1 hS.2]; module

/-- The three summands of `Sym² 𝔣₄` have the dimensions 1, 324 and 1053. -/
theorem finrank_Sy : finrank ℝ Sy1 = 1 ∧ finrank ℝ Sy324 = 324 ∧ finrank ℝ Sy1053 = 1053 := by
  refine ⟨finrank_span_singleton fun h => ?_, ?_, ?_⟩
  · have h1 := trace_one
    rw [h, map_zero] at h1; norm_num at h1
  · have h := isProj_324.trace
    rw [map_smul, add_mul, map_add, smul_mul_assoc, one_mul, map_smul, trace_opA_pr0,
      trace_pr0] at h
    have h1 : (finrank ℝ Sy324 : ℝ) = 324 := by rw [← h]; norm_num
    exact_mod_cast h1
  · have h := isProj_1053.trace
    rw [map_smul, sub_mul, map_sub, smul_mul_assoc, one_mul, map_smul, trace_opA_pr0,
      trace_pr0] at h
    have h1 : (finrank ℝ Sy1053 : ℝ) = 1053 := by rw [← h]; norm_num
    exact_mod_cast h1

/-! ### Lemma 2.2 -/

/-- The action of `𝔣₄` commutes with `A`. -/
lemma lieE_opA (Z : f4) (S : Module.End ℝ f4) : lieE Z (opA S) = opA (lieE Z S) := by
  let t := stdOrthonormalBasis ℝ f4
  refine LinearMap.ext fun X => ?_
  let B : f4 →ₗ[ℝ] f4 →ₗ[ℝ] f4 := LinearMap.mk₂ ℝ (fun u v => ⁅u, S ⁅v, X⁆⁆)
    (fun _ _ _ => by rw [add_lie]) (fun _ _ _ => by rw [smul_lie])
    (fun _ _ _ => by rw [add_lie, map_add, lie_add])
    (fun _ _ _ => by rw [smul_lie, map_smul, lie_smul])
  have h : ∑ c, ⁅⁅Z, t c⁆, S ⁅t c, X⁆⁆ = -∑ c, ⁅t c, S ⁅⁅Z, t c⁆, X⁆⁆ := sum_transpose_lie t B Z
  have h1 : ∀ c, ⁅Z, ⁅t c, S ⁅t c, X⁆⁆⁆ - ⁅t c, S ⁅t c, ⁅Z, X⁆⁆⁆ =
      ⁅t c, lieE Z S ⁅t c, X⁆⁆ + (⁅⁅Z, t c⁆, S ⁅t c, X⁆⁆ + ⁅t c, S ⁅⁅Z, t c⁆, X⁆⁆) := fun c => by
    have h2 := leibniz_lie Z (t c) (S ⁅t c, X⁆)
    have h3 := leibniz_lie Z (t c) X
    have h4 : ⁅t c, ⁅Z, X⁆⁆ = ⁅Z, ⁅t c, X⁆⁆ - ⁅⁅Z, t c⁆, X⁆ := by rw [h3]; abel
    rw [h2, h4, lieE_apply, map_sub, lie_sub, lie_sub]; abel
  rw [lieE_apply, opA_apply, opA_apply, opA_apply, lie_neg, lie_sum, neg_sub_neg, ← neg_sub,
    ← Finset.sum_sub_distrib]
  refine congrArg _ ((Finset.sum_congr rfl fun c _ => h1 c).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h, neg_add_cancel, add_zero]

/-- The three summands span `Sym² 𝔣₄`. -/
theorem sup_Sy : Sy1 ⊔ Sy324 ⊔ Sy1053 = Sy := by
  refine le_antisymm (sup_le (sup_le ?_ fun S hS => hS.1.1) fun S hS => hS.1.1) fun S hS => ?_
  · rw [Sy1, Submodule.span_singleton_le_iff_mem]; exact one_mem
  have h : S = (52⁻¹ * trace ℝ f4 S) • (1 : Module.End ℝ f4) +
      ((7⁻¹ : ℝ) • ((opA + (2 : ℝ) • 1) * pr0)) S +
        ((7⁻¹ : ℝ) • (((5 : ℝ) • 1 - opA) * pr0)) S := by
    have h1 : ((7⁻¹ : ℝ) • ((opA + (2 : ℝ) • 1) * pr0)) S =
      (7⁻¹ : ℝ) • (opA (pr0 S) + (2 : ℝ) • pr0 S) := rfl
    have h2 : ((7⁻¹ : ℝ) • (((5 : ℝ) • 1 - opA) * pr0)) S =
      (7⁻¹ : ℝ) • ((5 : ℝ) • pr0 S - opA (pr0 S)) := rfl
    have h3 : S = (52⁻¹ * trace ℝ f4 S) • (1 : Module.End ℝ f4) + pr0 S := by
      rw [pr0_apply, tp_eq hS]; module
    rw [h1, h2]
    linear_combination (norm := module) h3
  rw [h]
  exact Submodule.add_mem_sup (Submodule.add_mem_sup
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) (isProj_324.map_mem S))
    (isProj_1053.map_mem S)

/-- The Casimir operator `C₂` of `Sym² 𝔣₄` is `0`, `26`, `40` on the three summands. -/
theorem casimir_Sy : (∀ S ∈ Sy1, (-∑ c, lieE (stdOrthonormalBasis ℝ f4 c) *
      lieE (stdOrthonormalBasis ℝ f4 c)) S = 0) ∧
    (∀ S ∈ Sy324, (-∑ c, lieE (stdOrthonormalBasis ℝ f4 c) *
      lieE (stdOrthonormalBasis ℝ f4 c)) S = (26 : ℝ) • S) ∧
    ∀ S ∈ Sy1053, (-∑ c, lieE (stdOrthonormalBasis ℝ f4 c) *
      lieE (stdOrthonormalBasis ℝ f4 c)) S = (40 : ℝ) • S := by
  refine ⟨fun S hS => ?_, fun S hS => ?_, fun S hS => ?_⟩ <;> rw [casimir_opA]
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hS
    rw [map_smul, opA_one]; module
  · rw [Module.End.mem_eigenspace_iff.1 hS.2]; module
  · rw [Module.End.mem_eigenspace_iff.1 hS.2]; module

/-- Lemma 2.2: `Sym² 𝔣₄` has an invariant subspace of dimension 1053 on which `C₂ = 40`. An
`𝔣₄`-linear map from it to `𝔣₄ ⊗ V` or to `Λ³V` is zero, so it is not isomorphic to the channel
**1053** of these spaces, where `C₂ = 32`. That it is the irreducible module of highest weight
`2 ω₁` is `highestWeight_Sy1053` in the library `AlbertModules`. -/
theorem diag1053 : finrank ℝ Sy1053 = 1053 ∧ (∀ Z, ∀ S ∈ Sy1053, lieE Z S ∈ Sy1053) ∧
    (∀ f : Sy1053 →ₗ[ℝ] T, (∀ (Z : f4) (S S' : Sy1053), (S' : Module.End ℝ f4) = lieE Z S →
      f S' = lieT Z (f S)) → f = 0) ∧
    ∀ f : Sy1053 →ₗ[ℝ] ⋀[ℝ]^3 V, (∀ (Z : f4) (S S' : Sy1053), (S' : Module.End ℝ f4) = lieE Z S →
      f S' = lieL Z (f S)) → f = 0 := by
  let t := stdOrthonormalBasis ℝ f4
  have hinv : ∀ Z, ∀ S ∈ Sy1053, lieE Z S ∈ Sy1053 := fun Z S hS => by
    refine ⟨⟨lieE_mem Z hS.1.1, LinearMap.mem_ker.2 ?_⟩, Module.End.mem_eigenspace_iff.2 ?_⟩
    · change trace ℝ f4 (LieAlgebra.ad ℝ f4 Z * S - S * LieAlgebra.ad ℝ f4 Z) = 0
      rw [map_sub, LinearMap.trace_mul_comm, sub_self]
    · rw [← lieE_opA, Module.End.mem_eigenspace_iff.1 hS.2, map_smul]
  -- a map that commutes with the action commutes with the Casimir operator
  have hcas : ∀ {W : Type} [AddCommGroup W] [Module ℝ W] (ρ : f4 → Module.End ℝ W)
      (f : Sy1053 →ₗ[ℝ] W), (∀ (Z : f4) (S S' : Sy1053), (S' : Module.End ℝ f4) = lieE Z S →
        f S' = ρ Z (f S)) → ∀ S, (-∑ c, ρ (t c) * ρ (t c)) (f S) = (40 : ℝ) • f S := by
    intro W _ _ ρ f hf S
    let r : f4 → Sy1053 → Sy1053 := fun Z S => ⟨lieE Z S, hinv Z S S.2⟩
    have h1 : ∀ Z S, f (r Z S) = ρ Z (f S) := fun Z S => hf Z S _ rfl
    have h2 : -∑ c, r (t c) (r (t c) S) = (40 : ℝ) • S := Subtype.ext (by
      rw [NegMemClass.coe_neg, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
        ← casimir_Sy.2.2 S S.2, LinearMap.neg_apply, LinearMap.sum_apply]
      rfl)
    rw [← map_smul, ← h2, map_neg, map_sum, LinearMap.neg_apply, LinearMap.sum_apply]
    exact congrArg _ (Finset.sum_congr rfl fun c _ => by rw [h1, h1]; rfl)
  refine ⟨finrank_Sy.2.2, hinv, fun f hf => LinearMap.ext fun S => ?_,
    fun f hf => LinearMap.ext fun S => ?_⟩
  · have h1 := hcas lieT f hf S
    have h2 := LinearMap.congr_fun (cross_eq_casimir t) (f S)
    rw [LinearMap.smul_apply, LinearMap.sub_apply, h1] at h2
    have h3 : cross (f S) = (5 : ℝ) • f S := by
      rw [h2, LinearMap.smul_apply, Module.End.one_apply]; module
    have h4 := LinearMap.congr_fun cross_cubic (f S)
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, h3, map_sub, map_smul, map_add, LinearMap.zero_apply] at h4
    have h5 : (448 : ℝ) • f S = 0 := by rw [← h4]; module
    exact (smul_eq_zero.1 h5).resolve_left (by norm_num)
  · have h1 := hcas lieL f hf S
    have h2 := LinearMap.congr_fun Om_eq (f S)
    change Om (f S) = (2⁻¹ : ℝ) • ((-∑ c, lieL (t c) * lieL (t c)) (f S) - (36 : ℝ) • f S) at h2
    rw [h1] at h2
    have h3 : Om (f S) = (2 : ℝ) • f S := by rw [h2]; module
    have h4 := LinearMap.congr_fun Om_cubic (f S)
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.one_apply, h3, map_smul, map_add, LinearMap.zero_apply] at h4
    have h5 : (64 : ℝ) • f S = 0 := by rw [← h4]; module
    exact (smul_eq_zero.1 h5).resolve_left (by norm_num)

end

end WeightFourDatum
