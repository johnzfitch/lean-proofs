/-
The complexification of a real Lie algebra of operators, for Remark 11.1 of "Eiconal Algebras in
Dimension Twenty-Six".

Every element of `ℂ ⊗ V` is `1 ⊗ x + i ⊗ y` for unique `x`, `y` in `V`, the real part and the
imaginary part. For a real Lie algebra `𝔥` of operators on `V`, `complexify 𝔥` is the complex Lie
algebra of the operators `X + iY` with `X`, `Y` in `𝔥`, on `ℂ ⊗ V`; it is `𝔥 ⊗ ℂ`, and its complex
dimension is the real dimension of `𝔥`. A subspace of `ℂ ⊗ V` that contains the real and the
imaginary parts of its elements comes from a subspace of `V`.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

namespace F4Rigidity

open Module TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-! ### Real and imaginary parts -/

/-- The real part of an element of `ℂ ⊗ V`. -/
noncomputable def cRe : ℂ ⊗[ℝ] V →ₗ[ℝ] V :=
  (TensorProduct.lid ℝ V).toLinearMap ∘ₗ LinearMap.rTensor V Complex.reLm

/-- The imaginary part of an element of `ℂ ⊗ V`. -/
noncomputable def cIm : ℂ ⊗[ℝ] V →ₗ[ℝ] V :=
  (TensorProduct.lid ℝ V).toLinearMap ∘ₗ LinearMap.rTensor V Complex.imLm

@[simp] lemma cRe_tmul (a : ℂ) (x : V) : cRe (a ⊗ₜ[ℝ] x) = a.re • x := by simp [cRe]

@[simp] lemma cIm_tmul (a : ℂ) (x : V) : cIm (a ⊗ₜ[ℝ] x) = a.im • x := by simp [cIm]

/-- `z = 1 ⊗ Re z + i ⊗ Im z`. -/
lemma re_add_im (z : ℂ ⊗[ℝ] V) : (1 : ℂ) ⊗ₜ[ℝ] cRe z + Complex.I ⊗ₜ[ℝ] cIm z = z := by
  induction z with
  | tmul a x =>
    rw [cRe_tmul, cIm_tmul, tmul_smul, tmul_smul, smul_tmul', smul_tmul', ← add_tmul]
    congr 1
    apply Complex.ext <;> simp
  | add z w hz hw =>
    rw [map_add, map_add, tmul_add, tmul_add]
    nth_rw 3 [← hz]
    nth_rw 3 [← hw]
    abel

lemma ext_re_im {z w : ℂ ⊗[ℝ] V} (h1 : cRe z = cRe w) (h2 : cIm z = cIm w) : z = w := by
  rw [← re_add_im z, ← re_add_im w, h1, h2]

lemma cRe_I_smul (z : ℂ ⊗[ℝ] V) : cRe (Complex.I • z) = -cIm z := by
  conv_lhs => rw [← re_add_im z]
  simp [smul_tmul']

lemma cIm_I_smul (z : ℂ ⊗[ℝ] V) : cIm (Complex.I • z) = cRe z := by
  conv_lhs => rw [← re_add_im z]
  simp [smul_tmul']

lemma cRe_baseChange (X : Module.End ℝ V) (z : ℂ ⊗[ℝ] V) :
    cRe (X.baseChange ℂ z) = X (cRe z) := by
  conv_lhs => rw [← re_add_im z]
  simp

lemma cIm_baseChange (X : Module.End ℝ V) (z : ℂ ⊗[ℝ] V) :
    cIm (X.baseChange ℂ z) = X (cIm z) := by
  conv_lhs => rw [← re_add_im z]
  simp

/-- The conjugation of `ℂ ⊗ V`. -/
noncomputable def cConj : (ℂ ⊗[ℝ] V) ≃ₗ[ℝ] ℂ ⊗[ℝ] V :=
  TensorProduct.congr Complex.conjAe.toLinearEquiv (LinearEquiv.refl ℝ V)

@[simp] lemma cConj_tmul (a : ℂ) (x : V) :
    cConj (a ⊗ₜ[ℝ] x) = (starRingEnd ℂ a) ⊗ₜ[ℝ] x := by simp [cConj]

lemma cRe_conj (z : ℂ ⊗[ℝ] V) : cRe (cConj z) = cRe z := by
  conv_lhs => rw [← re_add_im z]
  simp

lemma cIm_conj (z : ℂ ⊗[ℝ] V) : cIm (cConj z) = -cIm z := by
  conv_lhs => rw [← re_add_im z]
  simp

lemma cConj_conj (z : ℂ ⊗[ℝ] V) : cConj (cConj z) = z :=
  ext_re_im (by rw [cRe_conj, cRe_conj]) (by rw [cIm_conj, cIm_conj, neg_neg])

lemma cConj_smul (a : ℂ) (z : ℂ ⊗[ℝ] V) : cConj (a • z) = (starRingEnd ℂ a) • cConj z := by
  induction z with
  | tmul b x => simp [smul_tmul']
  | add z w hz hw => rw [smul_add, map_add, hz, hw, map_add, smul_add]

lemma cConj_baseChange (X : Module.End ℝ V) (z : ℂ ⊗[ℝ] V) :
    cConj (X.baseChange ℂ z) = X.baseChange ℂ (cConj z) :=
  ext_re_im (by rw [cRe_conj, cRe_baseChange, cRe_baseChange, cRe_conj])
    (by rw [cIm_conj, cIm_baseChange, cIm_baseChange, cIm_conj, map_neg])

/-- The conjugate of a complex subspace. -/
noncomputable def conjSub (U : Submodule ℂ (ℂ ⊗[ℝ] V)) : Submodule ℂ (ℂ ⊗[ℝ] V) where
  carrier := {z | cConj z ∈ U}
  add_mem' {z w} hz hw := by
    change cConj (z + w) ∈ U
    rw [map_add]; exact U.add_mem hz hw
  zero_mem' := by change cConj 0 ∈ U; rw [map_zero]; exact U.zero_mem
  smul_mem' a z hz := by
    change cConj (a • z) ∈ U
    rw [cConj_smul]; exact U.smul_mem _ hz

lemma mem_conjSub {U : Submodule ℂ (ℂ ⊗[ℝ] V)} {z : ℂ ⊗[ℝ] V} :
    z ∈ conjSub U ↔ cConj z ∈ U := Iff.rfl

/-- A subspace and its conjugate have the same dimension. -/
lemma finrank_conjSub (U : Submodule ℂ (ℂ ⊗[ℝ] V)) :
    finrank ℂ (conjSub U) = finrank ℂ U := by
  have h1 : finrank ℝ (conjSub U) = finrank ℝ U :=
    LinearEquiv.finrank_eq
      { toFun := fun z => ⟨cConj z.1, z.2⟩
        map_add' := fun z w => Subtype.ext (map_add cConj z.1 w.1)
        map_smul' := fun a z => Subtype.ext (map_smul cConj a z.1)
        invFun := fun z => ⟨cConj z.1, by rw [mem_conjSub, cConj_conj]; exact z.2⟩
        left_inv := fun z => Subtype.ext (cConj_conj z.1)
        right_inv := fun z => Subtype.ext (cConj_conj z.1) }
  rw [← finrank_mul_finrank ℝ ℂ, ← finrank_mul_finrank ℝ ℂ U, Complex.finrank_real_complex] at h1
  omega

/-- The real points of a complex subspace. -/
def realPoints (U : Submodule ℂ (ℂ ⊗[ℝ] V)) : Submodule ℝ V where
  carrier := {x | (1 : ℂ) ⊗ₜ[ℝ] x ∈ U}
  add_mem' {x y} hx hy := by
    change (1 : ℂ) ⊗ₜ[ℝ] (x + y) ∈ U
    rw [tmul_add]; exact U.add_mem hx hy
  zero_mem' := by change (1 : ℂ) ⊗ₜ[ℝ] (0 : V) ∈ U; rw [tmul_zero]; exact U.zero_mem
  smul_mem' a x hx := by
    change (1 : ℂ) ⊗ₜ[ℝ] (a • x) ∈ U
    have h : (1 : ℂ) ⊗ₜ[ℝ] (a • x) = (a : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] x) := by
      rw [tmul_smul, smul_tmul', smul_tmul']
      congr 1
    rw [h]; exact U.smul_mem _ hx

lemma mem_realPoints {U : Submodule ℂ (ℂ ⊗[ℝ] V)} {x : V} :
    x ∈ realPoints U ↔ (1 : ℂ) ⊗ₜ[ℝ] x ∈ U := Iff.rfl

/-- The real and imaginary parts of the elements of a subspace that is stable under conjugation are
real points. -/
lemma parts_mem {U : Submodule ℂ (ℂ ⊗[ℝ] V)} (hU : ∀ z ∈ U, cConj z ∈ U) {z : ℂ ⊗[ℝ] V}
    (hz : z ∈ U) : cRe z ∈ realPoints U ∧ cIm z ∈ realPoints U := by
  have key : ∀ z ∈ U, cRe z ∈ realPoints U := fun z hz => by
    rw [mem_realPoints]
    have h : (1 : ℂ) ⊗ₜ[ℝ] cRe z = (2⁻¹ : ℂ) • (z + cConj z) := by
      refine ext_re_im ?_ ?_
      · have h1 : (2⁻¹ : ℂ) • (z + cConj z) = (2⁻¹ : ℝ) • (z + cConj z) := by
          rw [← algebraMap_smul ℂ (2⁻¹ : ℝ)]; congr 1; simp
        rw [h1, map_smul, map_add, cRe_conj, cRe_tmul, Complex.one_re]
        module
      · have h1 : (2⁻¹ : ℂ) • (z + cConj z) = (2⁻¹ : ℝ) • (z + cConj z) := by
          rw [← algebraMap_smul ℂ (2⁻¹ : ℝ)]; congr 1; simp
        rw [h1, map_smul, map_add, cIm_conj, cIm_tmul, Complex.one_im]
        module
    rw [h]
    exact U.smul_mem _ (U.add_mem hz (hU z hz))
  refine ⟨key z hz, ?_⟩
  have h1 := key (Complex.I • z) (U.smul_mem _ hz)
  rw [cRe_I_smul] at h1
  exact (Submodule.neg_mem_iff _).1 h1

/-! ### The Lie algebra -/

lemma baseChange_smul' (a : ℝ) (X : Module.End ℝ V) :
    (a • X).baseChange ℂ = (a : ℂ) • X.baseChange ℂ := by
  rw [LinearMap.baseChange_smul, ← algebraMap_smul ℂ a]
  rfl

/-- `𝔥 ⊗ ℂ` as a Lie algebra of operators on `ℂ ⊗ V`: the operators `X + iY` with `X` and `Y` in
`𝔥`. -/
def complexify (h : LieSubalgebra ℝ (Module.End ℝ V)) :
    LieSubalgebra ℂ (Module.End ℂ (ℂ ⊗[ℝ] V)) where
  carrier := {Z | ∃ X ∈ h, ∃ Y ∈ h, Z = X.baseChange ℂ + Complex.I • Y.baseChange ℂ}
  add_mem' := by
    rintro _ _ ⟨X, hX, Y, hY, rfl⟩ ⟨X', hX', Y', hY', rfl⟩
    refine ⟨X + X', h.add_mem hX hX', Y + Y', h.add_mem hY hY', ?_⟩
    rw [LinearMap.baseChange_add, LinearMap.baseChange_add]
    module
  zero_mem' := ⟨0, h.zero_mem, 0, h.zero_mem, by simp⟩
  smul_mem' := by
    rintro a _ ⟨X, hX, Y, hY, rfl⟩
    refine ⟨a.re • X - a.im • Y, h.sub_mem (h.smul_mem _ hX) (h.smul_mem _ hY),
      a.re • Y + a.im • X, h.add_mem (h.smul_mem _ hY) (h.smul_mem _ hX), ?_⟩
    rw [LinearMap.baseChange_add, LinearMap.baseChange_sub, baseChange_smul', baseChange_smul',
      baseChange_smul', baseChange_smul']
    have h1 : a = a.re + a.im * Complex.I := (Complex.re_add_im a).symm
    nth_rw 1 [h1]
    have h2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (norm := module) (a.im : ℂ) • congrArg (· • Y.baseChange ℂ) h2
  lie_mem' := by
    rintro _ _ ⟨X, hX, Y, hY, rfl⟩ ⟨X', hX', Y', hY', rfl⟩
    refine ⟨⁅X, X'⁆ - ⁅Y, Y'⁆, h.sub_mem (h.lie_mem hX hX') (h.lie_mem hY hY'),
      ⁅X, Y'⁆ + ⁅Y, X'⁆, h.add_mem (h.lie_mem hX hY') (h.lie_mem hY hX'), ?_⟩
    simp only [LieRing.of_associative_ring_bracket, LinearMap.baseChange_add,
      LinearMap.baseChange_sub, LinearMap.baseChange_mul, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm]
    have h2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (norm := module) congrArg
      (· • (Y.baseChange ℂ * Y'.baseChange ℂ - Y'.baseChange ℂ * Y.baseChange ℂ)) h2

lemma mem_complexify {h : LieSubalgebra ℝ (Module.End ℝ V)}
    {Z : Module.End ℂ (ℂ ⊗[ℝ] V)} : Z ∈ complexify h ↔
      ∃ X ∈ h, ∃ Y ∈ h, Z = X.baseChange ℂ + Complex.I • Y.baseChange ℂ := Iff.rfl

lemma baseChange_mem {h : LieSubalgebra ℝ (Module.End ℝ V)} {X : Module.End ℝ V} (hX : X ∈ h) :
    X.baseChange ℂ ∈ complexify h := ⟨X, hX, 0, h.zero_mem, by simp⟩

/-- `𝔥 ⊗ ℂ` is the complex span of the operators in `𝔥`. -/
theorem complexify_eq_span (h : LieSubalgebra ℝ (Module.End ℝ V)) :
    (complexify h).toSubmodule = Submodule.span ℂ
      ((fun X : Module.End ℝ V => X.baseChange ℂ) '' (h : Set (Module.End ℝ V))) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨X, hX, Y, hY, rfl⟩
    exact Submodule.add_mem _ (Submodule.subset_span ⟨X, hX, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Y, hY, rfl⟩))
  · rintro _ ⟨X, hX, rfl⟩
    exact baseChange_mem hX

/-- `X + iY = 0` only for `X = Y = 0`. -/
lemma eq_zero_of_add_eq_zero {X Y : Module.End ℝ V}
    (h : X.baseChange ℂ + Complex.I • Y.baseChange ℂ = 0) : X = 0 ∧ Y = 0 := by
  have h1 : ∀ x : V, X x = 0 ∧ Y x = 0 := fun x => by
    have h2 := LinearMap.congr_fun h ((1 : ℂ) ⊗ₜ[ℝ] x)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      LinearMap.baseChange_tmul] at h2
    constructor
    · simpa [smul_tmul'] using congrArg cRe h2
    · simpa [smul_tmul'] using congrArg cIm h2
  exact ⟨LinearMap.ext fun x => (h1 x).1, LinearMap.ext fun x => (h1 x).2⟩

/-- `dim_ℂ (𝔥 ⊗ ℂ) = dim_ℝ 𝔥`. -/
theorem finrank_complexify [FiniteDimensional ℝ V] (h : LieSubalgebra ℝ (Module.End ℝ V)) :
    finrank ℂ (complexify h) = finrank ℝ h := by
  let f : (h × h) →ₗ[ℝ] complexify h :=
    { toFun := fun p => ⟨(p.1 : Module.End ℝ V).baseChange ℂ +
        Complex.I • (p.2 : Module.End ℝ V).baseChange ℂ, _, p.1.2, _, p.2.2, rfl⟩
      map_add' := fun p q => Subtype.ext (by
        change (p.1 + q.1 : Module.End ℝ V).baseChange ℂ +
          Complex.I • (p.2 + q.2 : Module.End ℝ V).baseChange ℂ = _ + _
        rw [LinearMap.baseChange_add, LinearMap.baseChange_add]
        module)
      map_smul' := fun a p => Subtype.ext (by
        change (a • (p.1 : Module.End ℝ V)).baseChange ℂ +
          Complex.I • (a • (p.2 : Module.End ℝ V)).baseChange ℂ = a • (_ + _)
        rw [LinearMap.baseChange_smul, LinearMap.baseChange_smul, smul_add, smul_comm a]) }
  have hf : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro p hp
      obtain ⟨h1, h2⟩ := eq_zero_of_add_eq_zero (congrArg Subtype.val hp)
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · rintro ⟨_, X, hX, Y, hY, rfl⟩
      exact ⟨(⟨X, hX⟩, ⟨Y, hY⟩), rfl⟩
  have h1 := (LinearEquiv.ofBijective f hf).finrank_eq
  rw [finrank_prod, ← finrank_mul_finrank ℝ ℂ (complexify h), Complex.finrank_real_complex] at h1
  omega

end F4Rigidity
