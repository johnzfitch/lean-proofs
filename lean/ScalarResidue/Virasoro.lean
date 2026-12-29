/-
"The Scalar Residue Completion Theorem", Proposition 4.1: the Virasoro algebra
`Vir = Witt ⊕ ℂC` with `[L_m, L_n] = (m - n) L_{m+n} + (c/12)(m³ - m) δ_{m+n,0} C`, `[L_m, C] = 0`.

The number `c` in the bracket is a parameter, the central charge:
`Vir c` is the extension of the Witt algebra by the cocycle `c ω`, built with Mathlib's
`LieAlgebra.ofTwoCocycle`. For `c = 0` it is the direct product `Witt × ℂ`, the extension splits and
the span of the `L_n` is closed under the bracket; for `c ≠ 0` all the `Vir c` are isomorphic.
-/
import ScalarResidue.WittCohomology
import Mathlib.Algebra.Lie.Extension
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace ScalarResidue

open Module Submodule LieModule.Cohomology

/-! ### The Virasoro algebra -/

/-- **Proposition 4.1**: the Lie algebra `Vir = Witt ⊕ ℂC` with the bracket
`[(x, a), (y, b)] = ([x, y], c ω(x, y))`, for the number `c` in the printed bracket. -/
abbrev Vir (c : ℂ) : Type := LieAlgebra.ofTwoCocycle (c • omC)

/-- The elements of `Vir` as pairs of an element of `Witt` and a coefficient of `C`. -/
noncomputable def virProd (c : ℂ) : (Witt × ℂ) ≃ₗ[ℂ] Vir c where
  toFun q := LieAlgebra.ofProd (c • omC) (q.1, (TrivialLieModule.equiv ℂ Witt ℂ).symm q.2)
  invFun x := (((LieAlgebra.ofProd (c • omC)).symm x).1,
    TrivialLieModule.equiv ℂ Witt ℂ ((LieAlgebra.ofProd (c • omC)).symm x).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The linear inclusion `Witt → Vir`, `L_n ↦ L_n`. It is a map of Lie algebras for `c = 0`
only. -/
noncomputable def iota (c : ℂ) : Witt →ₗ[ℂ] Vir c :=
  (virProd c).toLinearMap ∘ₗ LinearMap.inl ℂ Witt ℂ

/-- The central element `C`. -/
noncomputable def C (c : ℂ) : Vir c := virProd c (0, 1)

/-- The coordinate of `C`. -/
noncomputable def cc (c : ℂ) : Vir c →ₗ[ℂ] ℂ :=
  LinearMap.snd ℂ Witt ℂ ∘ₗ (virProd c).symm.toLinearMap

/-- The component in `Witt`, as a linear map. -/
noncomputable def projL (c : ℂ) : Vir c →ₗ[ℂ] Witt :=
  LinearMap.fst ℂ Witt ℂ ∘ₗ (virProd c).symm.toLinearMap

variable {c : ℂ}

@[simp] lemma projL_iota (x : Witt) : projL c (iota c x) = x := rfl
@[simp] lemma projL_C : projL c (C c) = 0 := rfl
@[simp] lemma cc_iota (x : Witt) : cc c (iota c x) = 0 := rfl
@[simp] lemma cc_C : cc c (C c) = 1 := rfl

lemma vir_ext {x y : Vir c} (h1 : projL c x = projL c y) (h2 : cc c x = cc c y) : x = y :=
  (virProd c).symm.injective (Prod.ext h1 h2)

lemma vir_eta (x : Vir c) : x = iota c (projL c x) + cc c x • C c :=
  vir_ext (by simp) (by simp)

/-- The bracket of `Vir`: `[x + a C, y + b C] = [x, y] + c ω(x, y) C` for `x, y ∈ Witt`. -/
theorem vir_lie (x y : Vir c) :
    ⁅x, y⁆ = iota c ⁅projL c x, projL c y⁆ + (c * om (projL c x) (projL c y)) • C c := by
  refine vir_ext ?_ ?_
  · rw [map_add, map_smul, projL_iota, projL_C, smul_zero, add_zero]; rfl
  · rw [map_add, map_smul, cc_iota, cc_C, zero_add, smul_eq_mul, mul_one]
    change c * om (projL c x) (projL c y) + 0 - 0 = _
    rw [add_zero, sub_zero]

lemma projL_lie (x y : Vir c) : projL c ⁅x, y⁆ = ⁅projL c x, projL c y⁆ := rfl

lemma cc_lie (x y : Vir c) : cc c ⁅x, y⁆ = c * om (projL c x) (projL c y) := by
  rw [vir_lie]; simp

/-- The projection `Vir → Witt`, a map of Lie algebras. -/
noncomputable def proj (c : ℂ) : Vir c →ₗ⁅ℂ⁆ Witt :=
  { projL c with map_lie' := fun {x y} => projL_lie x y }

lemma proj_apply (x : Vir c) : proj c x = projL c x := rfl

lemma iota_lie (x y : Witt) : ⁅iota c x, iota c y⁆ = iota c ⁅x, y⁆ + (c * om x y) • C c := by
  rw [vir_lie, projL_iota, projL_iota]

lemma lie_C (x : Vir c) : ⁅x, C c⁆ = 0 := by
  rw [vir_lie, projL_C, lie_zero, map_zero, map_zero, mul_zero, zero_smul, add_zero]

/-- **Proposition 4.1**, the bracket of the Virasoro algebra:
`[L_m, L_n] = (m - n) L_{m+n} + (c/12)(m³ - m) δ_{m+n,0} C` and `[L_m, C] = 0`. -/
theorem vir_bracket (c : ℂ) (m n : ℤ) :
    ⁅iota c (L m), iota c (L n)⁆ = ((m : ℂ) - n) • iota c (L (m + n)) +
        (c / 12 * ((m : ℂ) ^ 3 - m) * if m + n = 0 then 1 else 0) • C c ∧
      ⁅iota c (L m), C c⁆ = 0 := by
  refine ⟨?_, lie_C _⟩
  rw [iota_lie, witt_bracket, map_smul, om_L]
  congr 2
  split_ifs <;> ring

/-! ### The central extension

`ℂ` is an abelian Lie algebra by the commutator of its product. -/

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The inclusion `ℂ → Vir`, `a ↦ a C`, of the abelian Lie algebra `ℂ`. -/
noncomputable def inclC (c : ℂ) : ℂ →ₗ⁅ℂ⁆ Vir c :=
  { LinearMap.toSpanSingleton ℂ (Vir c) (C c) with
    map_lie' := fun {a b} => by
      change ⁅a, b⁆ • C c = ⁅a • C c, b • C c⁆
      rw [lie_smul, lie_C, smul_zero, LieRing.of_associative_ring_bracket, mul_comm a b, sub_self,
        zero_smul] }

lemma inclC_apply (a : ℂ) : inclC c a = a • C c := rfl

lemma projL_eq_zero {x : Vir c} : projL c x = 0 ↔ x ∈ ℂ ∙ C c := by
  rw [mem_span_singleton]
  constructor
  · intro h
    refine ⟨cc c x, ?_⟩
    conv_rhs => rw [vir_eta x, h, map_zero, zero_add]
  · rintro ⟨a, rfl⟩
    rw [map_smul, projL_C, smul_zero]

/-- `[L_0, x]` in coordinates: the coefficient of `L_k` is multiplied by `-k`. -/
lemma repr_L0 (k : ℤ) (y : Witt) :
    wittBasis.repr ⁅L 0, y⁆ k = -(k : ℂ) * wittBasis.repr y k := by
  refine witt_induction y (fun n => ?_) (by simp) (fun a b ha hb => ?_) (fun r a ha => ?_)
  · rw [witt_bracket, zero_add, map_smul, Finsupp.smul_apply, L, Basis.repr_self,
      Finsupp.single_apply]
    split_ifs with h
    · subst h; push_cast; rw [smul_eq_mul]; ring
    · simp
  · rw [lie_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb]; ring
  · rw [lie_smul, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, ha, smul_eq_mul,
      smul_eq_mul]; ring

/-- The eigenvectors of `[L_0, ·]` in the Witt algebra for the eigenvalue `-n` are the multiples of
`L_n`. -/
lemma witt_eigen {n : ℤ} {x : Witt} : ⁅L 0, x⁆ = (-(n : ℂ)) • x ↔ x ∈ ℂ ∙ L n := by
  rw [mem_span_singleton]
  constructor
  · intro h
    refine ⟨wittBasis.repr x n, wittBasis.repr.injective (Finsupp.ext fun k => ?_)⟩
    rw [map_smul, Finsupp.smul_apply, L, Basis.repr_self, Finsupp.single_apply]
    by_cases hk : n = k
    · subst hk; simp
    · have h3 := repr_L0 k x
      rw [h, map_smul, Finsupp.smul_apply, smul_eq_mul] at h3
      have h4 : ((n : ℂ) - k) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hk)
      rw [ite_eq_right hk, smul_zero]
      exact ((mul_eq_zero.1 (by linear_combination -h3 :
        ((n : ℂ) - k) * wittBasis.repr x k = 0)).resolve_left h4).symm
  · rintro ⟨a, rfl⟩
    rw [lie_smul, witt_bracket, zero_add, smul_smul, smul_smul]
    congr 1
    push_cast; ring

/-- An element of the Witt algebra that commutes with `L_0` and `L_1` is zero. -/
lemma witt_center {x : Witt} (h0 : ⁅L 0, x⁆ = 0) (h1 : ⁅L 1, x⁆ = 0) : x = 0 := by
  obtain ⟨a, rfl⟩ := mem_span_singleton.1 ((witt_eigen (n := 0)).1 (by
    rw [h0, Int.cast_zero, neg_zero, zero_smul]))
  rw [lie_smul, witt_bracket, smul_smul, smul_eq_zero] at h1
  have h4 := h1.resolve_right (L_ne_zero _)
  rw [show a = 0 by simpa using h4, zero_smul]

/-- The center of `Vir` is the line `ℂC`, for every `c`. -/
theorem vir_center (c : ℂ) : (LieAlgebra.center ℂ (Vir c)).toSubmodule = ℂ ∙ C c := by
  ext x
  rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule, ← projL_eq_zero]
  constructor
  · intro h
    have h1 : ∀ n, ⁅L n, projL c x⁆ = 0 := fun n => by
      have := congrArg (projL c) (h (iota c (L n)))
      rwa [projL_lie, projL_iota, map_zero] at this
    exact witt_center (h1 0) (h1 1)
  · intro h y
    rw [vir_lie, h, lie_zero, map_zero, map_zero, mul_zero, zero_smul, add_zero]

/-- **Proposition 4.1**: `Vir = Witt ⊕ ℂC` is a central extension of the Witt algebra. The sequence
`0 → ℂ → Vir → Witt → 0` is exact, with `1 ↦ C`; as a vector space `Vir` is the direct sum of the
span of the `L_n` and of the line `ℂC`; and this line is the center of `Vir`, of dimension `1`. -/
theorem vir_extension (c : ℂ) :
    LieAlgebra.IsExtension (inclC c) (proj c) ∧
      Function.Injective (iota c) ∧ (∀ x, proj c (iota c x) = x) ∧
      IsCompl (LinearMap.range (iota c)) (ℂ ∙ C c) ∧
      (∀ x : Vir c, ⁅x, C c⁆ = 0) ∧
      (LieAlgebra.center ℂ (Vir c)).toSubmodule = ℂ ∙ C c ∧ finrank ℂ (ℂ ∙ C c) = 1 := by
  have hC : C c ≠ 0 := fun h => by simpa using congrArg (cc c) h
  refine ⟨⟨?_, ?_, ?_⟩, fun x y h => ?_, projL_iota, ?_, lie_C, vir_center c,
    finrank_span_singleton hC⟩
  · rw [LieHom.ker_eq_bot]
    intro a b h
    simpa [inclC_apply] using congrArg (cc c) h
  · rw [LieHom.range_eq_top]
    exact fun x => ⟨iota c x, projL_iota x⟩
  · ext x
    rw [LieHom.mem_range]
    change (∃ a : ℂ, a • C c = x) ↔ projL c x = 0
    rw [projL_eq_zero, mem_span_singleton]
  · simpa using congrArg (projL c) h
  · refine ⟨disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
    · rintro _ ⟨x, rfl⟩ hx
      rw [← projL_eq_zero, projL_iota] at hx
      rw [hx, map_zero]
    · rw [vir_eta x]
      exact add_mem_sup ⟨_, rfl⟩ (smul_mem _ _ (mem_span_singleton_self _))

/-- The extension splits, as an extension of Lie algebras, if and only if `c = 0`. -/
theorem vir_splits_iff (c : ℂ) :
    (∃ s : Witt →ₗ⁅ℂ⁆ Vir c, ∀ x, proj c (s x) = x) ↔ c = 0 := by
  constructor
  · rintro ⟨s, hs⟩
    have h1 : ∀ x y, cc c (s ⁅x, y⁆) = c * om x y := fun x y => by
      rw [LieHom.map_lie, cc_lie]
      exact congrArg₂ (fun a b => c * om a b) (hs x) (hs y)
    have e1 := h1 (L 1) (L (-1))
    have e2 := h1 (L 2) (L (-2))
    rw [witt_bracket, om_L, map_smul, map_smul, smul_eq_mul] at e1 e2
    norm_num at e1 e2
    rw [e1] at e2
    linear_combination -2 * e2
  · rintro rfl
    refine ⟨{ iota 0 with map_lie' := fun {x y} => ?_ }, projL_iota⟩
    change iota 0 ⁅x, y⁆ = ⁅iota 0 x, iota 0 y⁆
    have h : (0 * om x y : ℂ) • C 0 = 0 := smul_eq_zero.2 (Or.inl (zero_mul _))
    rw [iota_lie, h, add_zero]

/-- For `c ≠ 0` the algebra `Vir c` is isomorphic to the Virasoro algebra `Vir 1` with the bracket
`(m - n) L_{m+n} + (1/12)(m³ - m) δ C`, by `L_n ↦ L_n`, `C ↦ C / c`. -/
theorem vir_rescale (hc : c ≠ 0) :
    ∃ φ : Vir c ≃ₗ⁅ℂ⁆ Vir 1, (∀ x, φ (iota c x) = iota 1 x) ∧ φ (C c) = c⁻¹ • C 1 := by
  refine ⟨{ ((virProd c).symm.trans ((LinearEquiv.refl ℂ Witt).prodCongr
    (LinearEquiv.smulOfNeZero ℂ ℂ c⁻¹ (inv_ne_zero hc)))).trans (virProd 1) with
      map_lie' := fun {x y} => ?_ }, fun x => ?_, ?_⟩
  · refine vir_ext rfl ?_
    refine Eq.trans ?_ (cc_lie _ _).symm
    change c⁻¹ • cc c ⁅x, y⁆ = 1 * om (projL c x) (projL c y)
    rw [cc_lie, smul_eq_mul, inv_mul_cancel_left₀ hc, one_mul]
  · exact vir_ext rfl (smul_zero c⁻¹ : c⁻¹ • (0 : ℂ) = 0)
  · exact vir_ext (smul_zero c⁻¹ : c⁻¹ • (0 : Witt) = 0).symm rfl

end ScalarResidue
