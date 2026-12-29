/-
"Rotation Maps and Copying", Proposition 3.3, first sentence: a one-parameter group `t ↦ exp(t X)`
on a finite-dimensional real space is bounded exactly when its generator `X` is semisimple with
imaginary spectrum.

The file also sets up the complex weight vectors of `X` that Theorem 3.4 speaks about, as vectors
of the complexification `ℂ ⊗ V`, and proves that they span when the group is bounded. The proof
looks at vectors `u` with `X u = z u` and `X v = z v + u`: the group multiplies `u` by `e^{tz}` and
sends `v` to `e^{tz}(v + t u)`, so it is bounded only if `z` is imaginary and `u = 0`.
-/
import RotationsNotOrientation.Relative
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.RingTheory.Flat.Basic

namespace RotationsNotOrientation

open NormedSpace TensorProduct

/-! ### Two facts about bounded functions of `t` -/

/-- A line `t ↦ a + t b` is bounded only if `b = 0`. -/
lemma eq_zero_of_bounded_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E}
    {C : ℝ} (h : ∀ t : ℝ, ‖a + t • b‖ ≤ C) : b = 0 := by
  by_contra hb
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hC : 0 ≤ C := (norm_nonneg _).trans (h 0)
  have h1 := h ((C + ‖a‖ + 1) / ‖b‖)
  have h2 : ‖((C + ‖a‖ + 1) / ‖b‖) • b‖ = C + ‖a‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have h3 := norm_sub_le (a + ((C + ‖a‖ + 1) / ‖b‖) • b) a
  rw [add_sub_cancel_left, h2] at h3
  linarith

/-- `t ↦ e^{t r}` is bounded only if `r = 0`. -/
lemma eq_zero_of_bounded_exp {r C : ℝ} (h : ∀ t : ℝ, Real.exp (t * r) ≤ C) : r = 0 := by
  by_contra hr
  have h1 := h (C / r)
  rw [div_mul_cancel₀ _ hr] at h1
  linarith [Real.add_one_le_exp C]

/-! ### The complexification -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The complexification `ℂ ⊗ V`. -/
abbrev Cx (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := ℂ ⊗[ℝ] V

/-- A real linear map, acting on the complexification. -/
noncomputable def cxMap (M : V →L[ℝ] V) : Cx V →ₗ[ℂ] Cx V := (M : V →ₗ[ℝ] V).baseChange ℂ

@[simp] lemma cxMap_tmul (M : V →L[ℝ] V) (a : ℂ) (v : V) :
    cxMap M (a ⊗ₜ v) = a ⊗ₜ (M v) := rfl

lemma cxMap_one : cxMap (1 : V →L[ℝ] V) = 1 := LinearMap.baseChange_one ..

lemma cxMap_mul (M N : V →L[ℝ] V) : cxMap (M * N) = cxMap M * cxMap N :=
  LinearMap.baseChange_mul ..

lemma cxMap_add (M N : V →L[ℝ] V) : cxMap (M + N) = cxMap M + cxMap N :=
  LinearMap.baseChange_add ..

lemma cxMap_smul (r : ℝ) (M : V →L[ℝ] V) : cxMap (r • M) = r • cxMap M :=
  LinearMap.baseChange_smul ..

/-- The entry `M ↦ ℓ(M u)` of a linear map, for `u` and `ℓ` over `ℂ`. -/
noncomputable def cxEntry (l : Module.Dual ℂ (Cx V)) (u : Cx V) : (V →L[ℝ] V) →ₗ[ℝ] ℂ where
  toFun M := l (cxMap M u)
  map_add' M N := by simp [cxMap_add]
  map_smul' r M := by simp [cxMap_smul]

@[simp] lemma cxEntry_apply (l : Module.Dual ℂ (Cx V)) (u : Cx V) (M : V →L[ℝ] V) :
    cxEntry l u M = l (cxMap M u) := rfl

variable [FiniteDimensional ℝ V]

/-- `ℓ(e^{tX} u)` has derivative `ℓ(e^{tX} X u)`. -/
lemma hasDerivAt_cxEntry (X : V →L[ℝ] V) (l : Module.Dual ℂ (Cx V)) (u : Cx V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => l (cxMap (exp (s • X)) u))
      (l (cxMap (exp (t • X)) (cxMap X u))) t := by
  have := FiniteDimensional.complete ℝ V
  have h := (LinearMap.toContinuousLinearMap (cxEntry l u)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) X t)
  simpa [cxMap_mul, Function.comp_def] using h

/-- `e^{tX} u = e^{tz} u` if `X u = z u`. -/
lemma cxMap_exp_of_eigen {X : V →L[ℝ] V} {u : Cx V} {z : ℂ} (h : cxMap X u = z • u) (t : ℝ) :
    cxMap (exp (t • X)) u = Complex.exp (t * z) • u := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  have h1 : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ => Complex.exp (-(s * z)) * l (cxMap (exp (s • X)) u)) 0 t := fun t => by
    have h2 := hasDerivAt_cxEntry X l u t
    have h3 : HasDerivAt (fun s : ℝ => Complex.exp (-(s * z)))
        (Complex.exp (-(t * z)) * -(1 * z)) t :=
      ((((hasDerivAt_id (t : ℂ)).mul_const z).neg.cexp).comp_ofReal)
    convert h3.mul h2 using 1
    rw [h, map_smul, map_smul, smul_eq_mul]
    ring
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    (fun t => (h1 t).deriv) t 0
  simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, zero_smul,
    exp_zero, cxMap_one, Module.End.one_apply] at h2
  rw [map_sub, map_smul, smul_eq_mul, ← h2, ← mul_assoc, ← Complex.exp_add]
  simp

/-- `e^{tX} v = e^{tz}(v + t u)` if `X u = z u` and `X v = z v + u`. -/
lemma cxMap_exp_of_chain {X : V →L[ℝ] V} {u v : Cx V} {z : ℂ} (h : cxMap X u = z • u)
    (h' : cxMap X v = z • v + u) (t : ℝ) (l : Module.Dual ℂ (Cx V)) :
    Complex.exp (-(t * z)) * l (cxMap (exp (t • X)) v) = l v + t • l u := by
  have h1 : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ => Complex.exp (-(s * z)) * l (cxMap (exp (s • X)) v) - s • l u) 0 t := fun t => by
    have h2 := hasDerivAt_cxEntry X l v t
    have h3 : HasDerivAt (fun s : ℝ => Complex.exp (-(s * z)))
        (Complex.exp (-(t * z)) * -(1 * z)) t :=
      ((((hasDerivAt_id (t : ℂ)).mul_const z).neg.cexp).comp_ofReal)
    have h4 : HasDerivAt (fun s : ℝ => s • l u) ((1 : ℝ) • l u) t :=
      (hasDerivAt_id t).smul_const (l u)
    convert (h3.mul h2).sub h4 using 1
    rw [h', map_add, map_add, map_smul, map_smul, cxMap_exp_of_eigen h, map_smul, smul_eq_mul,
      smul_eq_mul, mul_add, ← mul_assoc _ (Complex.exp (t * z)), ← Complex.exp_add]
    simp
    ring
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    (fun t => (h1 t).deriv) t 0
  simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, zero_smul,
    exp_zero, cxMap_one, Module.End.one_apply, sub_zero] at h2
  rw [← h2]; ring

/-- A family of linear maps `F_t`, `t ∈ ℝ`, is bounded. -/
def BoundedMap (F : ℝ → V →L[ℝ] V) : Prop := ∃ M, ∀ t, ‖F t‖ ≤ M

lemma BoundedMap.cxEntry {F : ℝ → V →L[ℝ] V} (h : BoundedMap F) (l : Module.Dual ℂ (Cx V))
    (u : Cx V) : ∃ C, ∀ t, ‖l (cxMap (F t) u)‖ ≤ C := by
  obtain ⟨M, hM⟩ := h
  set L := LinearMap.toContinuousLinearMap (RotationsNotOrientation.cxEntry l u)
  exact ⟨‖L‖ * M, fun t => (L.le_opNorm (F t)).trans
    (mul_le_mul_of_nonneg_left (hM t) (norm_nonneg _))⟩

/-- The eigenvalues of the generator of a bounded group are imaginary. -/
lemma re_eq_zero_of_bounded {X : V →L[ℝ] V} (hb : BoundedMap fun t => exp (t • X)) {u : Cx V}
    (hu : u ≠ 0) {z : ℂ} (h : cxMap X u = z • u) : z.re = 0 := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℂ hu
  obtain ⟨C, hC⟩ := hb.cxEntry l u
  have hl' : 0 < ‖l u‖ := norm_pos_iff.2 hl
  refine eq_zero_of_bounded_exp (C := C / ‖l u‖) fun t => ?_
  have := hC t
  rw [cxMap_exp_of_eigen h, map_smul, norm_smul, Complex.norm_exp] at this
  rw [le_div_iff₀ hl']
  simpa using this

/-- The generator of a bounded group has no Jordan blocks. -/
lemma eq_zero_of_chain {X : V →L[ℝ] V} (hb : BoundedMap fun t => exp (t • X)) {u v : Cx V}
    {z : ℂ} (h : cxMap X u = z • u) (h' : cxMap X v = z • v + u) : u = 0 := by
  by_contra hu
  have hz := re_eq_zero_of_bounded hb hu h
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℂ hu
  obtain ⟨C, hC⟩ := hb.cxEntry l v
  refine hl (eq_zero_of_bounded_line (a := l v) (C := C) fun t => ?_)
  rw [← cxMap_exp_of_chain h h' t l, norm_mul, Complex.norm_exp]
  simpa [hz] using hC t

/-- For the generator of a bounded group, the complexification is the sum of the eigenspaces. -/
lemma iSup_eigenspace_of_bounded {X : V →L[ℝ] V} (hb : BoundedMap fun t => exp (t • X)) :
    ⨆ z : ℂ, Module.End.eigenspace (cxMap X) z = ⊤ := by
  rw [← Module.End.iSup_maxGenEigenspace_eq_top (cxMap X)]
  refine iSup_congr fun z => le_antisymm (Module.End.eigenspace_le_maxGenEigenspace ..) ?_
  intro v hv
  obtain ⟨k, hk⟩ := Module.End.mem_maxGenEigenspace _ _ _ |>.1 hv
  induction k generalizing v with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hk
    rw [hk]; exact zero_mem _
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply] at hk
    set w := (cxMap X - z • 1) v with hw
    have h1 : w ∈ Module.End.eigenspace (cxMap X) z :=
      ih ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨k, hk⟩) hk
    rw [Module.End.mem_eigenspace_iff] at h1
    have h2 : cxMap X v = z • v + w := by
      rw [hw, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]; abel
    rw [eq_zero_of_chain hb h1 h2, add_zero] at h2
    exact Module.End.mem_eigenspace_iff.2 h2

/-! ### Weight vectors -/

/-- `u ∈ ℂ ⊗ V` is a weight vector of `X` with weight `λ ∈ ℝ`: `X u = i λ u`. -/
def IsWeightVec (X : V →L[ℝ] V) (lam : ℝ) (u : Cx V) : Prop :=
  cxMap X u = (Complex.I * lam) • u

omit [FiniteDimensional ℝ V] in
lemma IsWeightVec.zero {X : V →L[ℝ] V} (lam : ℝ) : IsWeightVec X lam (0 : Cx V) := by
  simp [IsWeightVec]

/-- `e^{tX}` multiplies a weight vector of weight `λ` by the phase `e^{iλt}`. -/
lemma IsWeightVec.exp {X : V →L[ℝ] V} {lam : ℝ} {u : Cx V} (h : IsWeightVec X lam u) (t : ℝ) :
    cxMap (exp (t • X)) u = Complex.exp (Complex.I * (lam * t)) • u := by
  rw [cxMap_exp_of_eigen h]
  congr 2; ring

/-- If the group `e^{tX}` is bounded, the weight vectors of `X` span `ℂ ⊗ V`. -/
theorem span_weightVec {X : V →L[ℝ] V} (hb : BoundedMap fun t => exp (t • X)) :
    Submodule.span ℂ {u : Cx V | ∃ lam : ℝ, IsWeightVec X lam u} = ⊤ := by
  rw [eq_top_iff, ← iSup_eigenspace_of_bounded hb]
  refine iSup_le fun z u hu => ?_
  by_cases h0 : u = 0
  · rw [h0]; exact zero_mem _
  rw [Module.End.mem_eigenspace_iff] at hu
  have hz := re_eq_zero_of_bounded hb h0 hu
  refine Submodule.subset_span ⟨z.im, ?_⟩
  rw [IsWeightVec, hu]
  congr 1
  apply Complex.ext <;> simp [hz]

/-! ### Semisimplicity -/

omit [FiniteDimensional ℝ V] in
lemma cxMap_injective {M : V →ₗ[ℝ] V} (h : M.baseChange ℂ = 0) : M = 0 := by
  apply LinearMap.baseChangeHom_injective ℝ V ℂ
  simpa using h

/-- **Proposition 3.3**, first sentence: the one-parameter group `t ↦ exp(t X)` is bounded if and
only if `X` is semisimple with imaginary spectrum. The spectrum is the set of complex roots of the
characteristic polynomial. -/
theorem bounded_iff (X : V →L[ℝ] V) :
    BoundedMap (fun t => exp (t • X)) ↔ Module.End.IsSemisimple (X : V →ₗ[ℝ] V) ∧
      ∀ z ∈ (X : V →ₗ[ℝ] V).charpoly.aroots ℂ, z.re = 0 := by
  have := FiniteDimensional.complete ℝ V
  have hroot : ∀ z : ℂ, z ∈ (X : V →ₗ[ℝ] V).charpoly.aroots ℂ ↔
      Module.End.HasEigenvalue (cxMap X) z := by
    intro z
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, cxMap, LinearMap.charpoly_baseChange,
      Polynomial.mem_aroots, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    exact and_iff_right (LinearMap.charpoly_monic _).ne_zero
  constructor
  · intro hb
    constructor
    · obtain ⟨N, hN, S, -, hNn, hS, hX⟩ :=
        Module.End.exists_isNilpotent_isSemisimple (f := (X : V →ₗ[ℝ] V))
      suffices N = 0 by rw [hX, this, zero_add]; exact hS
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hN
      obtain ⟨p, rfl⟩ := hN
      obtain ⟨k, hk⟩ := hNn
      apply cxMap_injective
      set N' : Module.End ℂ (Cx V) :=
        (Polynomial.aeval (X : Module.End ℝ V) p).baseChange ℂ with hN'
      have e1 : N' = Polynomial.aeval (cxMap X) (p.map (algebraMap ℝ ℂ)) := by
        rw [Polynomial.aeval_map_algebraMap]
        exact (Polynomial.aeval_algHom_apply (Module.End.baseChangeHom ℝ ℂ V)
          (X : Module.End ℝ V) p).symm
      have e2 : N' ^ k = 0 := by
        have := congrArg (Module.End.baseChangeHom ℝ ℂ V) hk
        rw [map_pow, map_zero] at this
        exact this
      have e3 : ∀ z : ℂ, Module.End.eigenspace (cxMap X) z ≤ LinearMap.ker N' := by
        intro z u hu
        rw [LinearMap.mem_ker]
        by_cases h0 : u = 0
        · rw [h0, map_zero]
        have hu' : Module.End.HasEigenvector (cxMap X) z u := ⟨hu, h0⟩
        have e4 : N' u = (p.map (algebraMap ℝ ℂ)).eval z • u := by
          rw [e1, Module.End.aeval_apply_of_hasEigenvector hu']
        have e5 : ∀ j : ℕ, (N' ^ j) u = ((p.map (algebraMap ℝ ℂ)).eval z) ^ j • u := by
          intro j
          induction j with
          | zero => simp
          | succ j ih => rw [pow_succ, Module.End.mul_apply, e4, map_smul, ih, smul_smul, pow_succ']
        have e6 := e5 k
        rw [e2, LinearMap.zero_apply, eq_comm, smul_eq_zero, or_iff_left h0] at e6
        rw [e4, eq_zero_of_pow_eq_zero e6, zero_smul]
      have e4 := iSup_le e3
      rw [iSup_eigenspace_of_bounded hb, top_le_iff, LinearMap.ker_eq_top] at e4
      exact e4
    · intro z hz
      obtain ⟨u, hu⟩ := ((hroot z).1 hz).exists_hasEigenvector
      exact re_eq_zero_of_bounded hb hu.2 hu.apply_eq_smul
  · rintro ⟨hs, hz⟩
    have hsC : Module.End.IsSemisimple (cxMap X) := by
      have h1 : (minpoly ℝ (X : Module.End ℝ V)).Separable :=
        PerfectField.separable_iff_squarefree.2 hs.minpoly_squarefree
      refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
        (h1.map (f := algebraMap ℝ ℂ)).squarefree ?_
      rw [Polynomial.aeval_map_algebraMap]
      have h2 := Polynomial.aeval_algHom_apply (Module.End.baseChangeHom ℝ ℂ V)
        (X : Module.End ℝ V) (minpoly ℝ (X : Module.End ℝ V))
      rw [minpoly.aeval, map_zero] at h2
      exact h2
    have htop : ⨆ z : ℂ, Module.End.eigenspace (cxMap X) z = ⊤ := by
      rw [← Module.End.iSup_maxGenEigenspace_eq_top (cxMap X)]
      exact iSup_congr fun z => (hsC.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace z).symm
    have hC : ∀ (l : Module.Dual ℂ (Cx V)) (u : Cx V),
        ∃ C, ∀ t : ℝ, ‖l (cxMap (exp (t • X)) u)‖ ≤ C := by
      intro l u
      have hu : u ∈ ⨆ z : ℂ, Module.End.eigenspace (cxMap X) z := by rw [htop]; trivial
      induction hu using Submodule.iSup_induction' with
      | mem z u hu =>
        by_cases h0 : u = 0
        · exact ⟨0, fun t => by simp [h0]⟩
        have h1 := hz z ((hroot z).2 (Module.End.hasEigenvalue_of_hasEigenvector ⟨hu, h0⟩))
        refine ⟨‖l u‖, fun t => ?_⟩
        rw [cxMap_exp_of_eigen (Module.End.mem_eigenspace_iff.1 hu), map_smul, norm_smul,
          Complex.norm_exp]
        simp [h1]
      | zero => exact ⟨0, fun t => by simp⟩
      | add u v _ _ hu hv =>
        obtain ⟨C, hC⟩ := hu
        obtain ⟨D, hD⟩ := hv
        refine ⟨C + D, fun t => ?_⟩
        rw [map_add, map_add]
        exact (norm_add_le _ _).trans (add_le_add (hC t) (hD t))
    refine banach_steinhaus fun v => ?_
    set b := Module.finBasis ℝ V
    have h1 : ∀ i, ∃ C, ∀ t : ℝ, ‖b.equivFunL (exp (t • X) v) i‖ ≤ C := by
      intro i
      obtain ⟨C, hC⟩ := hC ((Complex.ofRealCLM.toLinearMap ∘ₗ b.coord i).liftBaseChange ℂ)
        ((1 : ℂ) ⊗ₜ v)
      refine ⟨C, fun t => ?_⟩
      have := hC t
      rw [cxMap_tmul, LinearMap.liftBaseChange_tmul] at this
      simpa using this
    choose C hC' using h1
    let L : (Fin (Module.finrank ℝ V) → ℝ) →L[ℝ] V :=
      (b.equivFunL.symm : (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] V)
    refine ⟨‖L‖ * ∑ i, |C i|, fun t => ?_⟩
    have h2 := L.le_opNorm (b.equivFunL (exp (t • X) v))
    rw [show L (b.equivFunL (exp (t • X) v)) = exp (t • X) v from
      b.equivFunL.symm_apply_apply _] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun i => ?_
    exact ((hC' i t).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

end RotationsNotOrientation
