/-
"Ramanujan's Completion Machine", Theorem 7.8, last statement, and Theorem 18.1, last sentence: an
enlargement of the coefficient module can kill a nonzero class.

The example is the one of the paper. The group `ℤ` acts on the functions on `ℝ` by
`(f|n)(x) = f(x + n)`, and `F(x) = x`. The defects are the constants `n`. Relative to the constant
functions the class is not zero. Relative to the span of `1` and `⌊x⌋` it is zero, with the
completion `-⌊x⌋`, and `F` is not in that span.
-/
import CompletionMachine.Cohomology
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CompletionMachine

open MulOpposite

/-- The complex functions on `ℝ`, as a space with a right action of `ℤ`. -/
def LineFun : Type := ℝ → ℂ

noncomputable instance : AddCommGroup LineFun := inferInstanceAs (AddCommGroup (ℝ → ℂ))

noncomputable instance : Module ℂ LineFun := inferInstanceAs (Module ℂ (ℝ → ℂ))

/-- The right action `(f|n)(x) = f(x + n)` of `ℤ` on the functions on `ℝ`. -/
noncomputable instance : DistribMulAction (Multiplicative ℤ)ᵐᵒᵖ LineFun where
  smul n f := fun x => f (x + (Multiplicative.toAdd n.unop : ℤ))
  one_smul f := funext fun x => by
    change f (x + ((0 : ℤ) : ℝ)) = f x
    simp
  mul_smul m n f := funext fun x => by
    change f (x + ((n.unop.toAdd + m.unop.toAdd : ℤ) : ℝ)) =
      f (x + (m.unop.toAdd : ℤ) + (n.unop.toAdd : ℤ))
    congr 1; push_cast; ring
  smul_zero n := rfl
  smul_add n f g := rfl

instance : SMulCommClass (Multiplicative ℤ)ᵐᵒᵖ ℂ LineFun := ⟨fun _ _ _ => rfl⟩

lemma lineFun_apply (g : Multiplicative ℤ) (f : LineFun) (x : ℝ) :
    (op g • f) x = f (x + (g.toAdd : ℤ)) := rfl

lemma lineFun_defect (g : Multiplicative ℤ) (f : LineFun) (x : ℝ) :
    defect f g x = f (x + (g.toAdd : ℤ)) - f x := rfl

/-- The function `F(x) = x`. -/
noncomputable def lineId : LineFun := fun x => (x : ℂ)

/-- The constant function `1`. -/
noncomputable def lineOne : LineFun := fun _ => 1

/-- The function `x ↦ ⌊x⌋`. -/
noncomputable def lineFloor : LineFun := fun x => ((⌊x⌋ : ℤ) : ℂ)

/-- `𝔐 = ℂ`, the constant functions. -/
noncomputable def constMod : Submodule ℂ LineFun := Submodule.span ℂ {lineOne}

/-- `𝔑 = ℂ ⊕ ℂ ⌊x⌋`. -/
noncomputable def floorMod : Submodule ℂ LineFun := Submodule.span ℂ {lineOne, lineFloor}

lemma mem_floorMod {f : LineFun} :
    f ∈ floorMod ↔ ∃ s t : ℂ, s • lineOne + t • lineFloor = f := Submodule.mem_span_pair

lemma constMod_le : constMod ≤ floorMod := Submodule.span_mono (by simp)

lemma defect_lineOne (g : Multiplicative ℤ) : defect lineOne g = 0 :=
  funext fun x => by rw [lineFun_defect]; exact sub_self _

lemma defect_lineId (g : Multiplicative ℤ) : defect lineId g = ((g.toAdd : ℤ) : ℂ) • lineOne :=
  funext fun x => by
    rw [lineFun_defect]
    change ((x + ((g.toAdd : ℤ) : ℝ) : ℝ) : ℂ) - (x : ℂ) = ((g.toAdd : ℤ) : ℂ) * 1
    push_cast; ring

lemma defect_lineFloor (g : Multiplicative ℤ) :
    defect lineFloor g = ((g.toAdd : ℤ) : ℂ) • lineOne :=
  funext fun x => by
    rw [lineFun_defect]
    change ((⌊x + ((g.toAdd : ℤ) : ℝ)⌋ : ℤ) : ℂ) - ((⌊x⌋ : ℤ) : ℂ) = ((g.toAdd : ℤ) : ℂ) * 1
    rw [Int.floor_add_intCast]
    push_cast; ring

/-- The constant functions are a coefficient module of `F(x) = x`. -/
theorem constMod_isCoefficientModule :
    IsCoefficientModule (Multiplicative ℤ) constMod lineId where
  stable g a ha := by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
    rw [smul_comm, defect_eq_zero_iff.1 (defect_lineOne g)]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  defect_mem g := by
    rw [defect_lineId]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- `ℂ ⊕ ℂ ⌊x⌋` is a coefficient module of `F(x) = x`. -/
theorem floorMod_isCoefficientModule :
    IsCoefficientModule (Multiplicative ℤ) floorMod lineId := by
  refine constMod_isCoefficientModule.mono constMod_le fun g a ha => ?_
  obtain ⟨s, t, rfl⟩ := mem_floorMod.1 ha
  have h1 : op g • lineOne = lineOne := defect_eq_zero_iff.1 (defect_lineOne g)
  have h2 : op g • lineFloor = ((g.toAdd : ℤ) : ℂ) • lineOne + lineFloor := by
    rw [← defect_lineFloor, defect, sub_add_cancel]
  rw [smul_add, smul_comm (op g) s, smul_comm (op g) t, h1, h2]
  refine mem_floorMod.2 ⟨s + t * ((g.toAdd : ℤ) : ℂ), t, ?_⟩
  rw [add_smul, mul_smul, smul_add, add_assoc]

/-- **Theorem 7.8**, last statement: relative to the constants the class of `F(x) = x` is not
zero. -/
theorem constMod_class_ne_zero : defClass constMod_isCoefficientModule ≠ 0 := by
  intro h
  obtain ⟨b, hb, h1⟩ := (defClass_eq_zero_iff_mem _).1 h
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb
  have h2 := congrFun (congrFun h1 (Multiplicative.ofAdd 1)) 0
  rw [defect_smul, defect_lineOne, defect_lineId, smul_zero] at h2
  change ((1 : ℤ) : ℂ) * 1 = 0 at h2
  norm_num at h2

/-- **Theorem 7.8**, last statement: `A = -⌊x⌋` is a completion of `F(x) = x` in `ℂ ⊕ ℂ ⌊x⌋`, and
the completed object is the fractional part. -/
theorem neg_floor_mem_Comp :
    -lineFloor ∈ Comp (Multiplicative ℤ) floorMod lineId ∧
      ∀ x : ℝ, (lineId + -lineFloor) x = ((Int.fract x : ℝ) : ℂ) := by
  refine ⟨⟨neg_mem (Submodule.subset_span (by simp)), fun g => ?_⟩, fun x => ?_⟩
  · rw [defect_neg, defect_lineFloor, defect_lineId]
  · change (x : ℂ) + -((⌊x⌋ : ℤ) : ℂ) = _
    rw [Int.fract]; push_cast; ring

/-- **Theorem 7.8**, last statement: `F(x) = x` is not in `ℂ ⊕ ℂ ⌊x⌋`. -/
theorem lineId_notMem_floorMod : lineId ∉ floorMod := by
  intro h
  obtain ⟨s, t, h⟩ := mem_floorMod.1 h
  have h0 := congrFun h 0
  have h1 := congrFun h (1 / 2)
  change s * 1 + t * ((⌊(0 : ℝ)⌋ : ℤ) : ℂ) = ((0 : ℝ) : ℂ) at h0
  change s * 1 + t * ((⌊(1 / 2 : ℝ)⌋ : ℤ) : ℂ) = ((1 / 2 : ℝ) : ℂ) at h1
  rw [show ⌊(1 / 2 : ℝ)⌋ = 0 by rw [Int.floor_eq_zero_iff]; constructor <;> norm_num] at h1
  rw [Int.floor_zero] at h0
  rw [h0] at h1
  norm_num at h1

/-- **Theorem 7.8**, last statement. The converse of `defClass_eq_zero_mono` can fail: there are
`G`, `F` and coefficient modules `𝔐 ⊆ 𝔑` with `[D(F)]_𝔐 ≠ 0`, `[D(F)]_𝔑 = 0` and `F ∉ 𝔑`. -/
theorem enlargement_converse_fails :
    ∃ (h : constMod ≤ floorMod) (hF : IsCoefficientModule (Multiplicative ℤ) constMod lineId)
      (hF' : IsCoefficientModule (Multiplicative ℤ) floorMod lineId),
      defClass hF ≠ 0 ∧ defClass hF' = 0 ∧ lineId ∉ floorMod ∧
        H1map h (defClass hF) = 0 := by
  have h0 : defClass floorMod_isCoefficientModule = 0 :=
    (nonempty_Comp_iff _).1 ⟨_, neg_floor_mem_Comp.1⟩
  exact ⟨constMod_le, constMod_isCoefficientModule, floorMod_isCoefficientModule,
    constMod_class_ne_zero, h0, lineId_notMem_floorMod,
    (H1map_defClass _ _ floorMod_isCoefficientModule).trans h0⟩

/-- **Theorem 18.1**, last sentence: a map `H¹(G, 𝔐_i) → H¹(G, 𝔐_{i+1})` of a chain can send a
nonzero class to zero, and it does so for the class of a defect. -/
theorem enlargement_kills :
    ∃ c : H1 (Multiplicative ℤ) constMod, c ≠ 0 ∧ H1map constMod_le c = 0 :=
  ⟨_, constMod_class_ne_zero, enlargement_converse_fails.2.2.choose_spec.2.2.2⟩

/-- **Remark 7.7**: the three cases of the trichotomy occur. In the space of functions on `ℝ` with
the translations of `ℤ`, the defect of the constant `1` is zero; the defect of `F(x) = x` is not
zero, and its class is zero relative to `ℂ ⊕ ℂ ⌊x⌋` and not zero relative to `ℂ`. -/
theorem trichotomy_cases :
    (defect (G := Multiplicative ℤ) lineOne = 0) ∧ (defect (G := Multiplicative ℤ) lineId ≠ 0) ∧
      (∃ h : IsCoefficientModule (Multiplicative ℤ) floorMod lineId, defClass h = 0) ∧
      ∃ h : IsCoefficientModule (Multiplicative ℤ) constMod lineId, defClass h ≠ 0 := by
  refine ⟨funext defect_lineOne, fun h => ?_, ⟨floorMod_isCoefficientModule,
    (nonempty_Comp_iff _).1 ⟨_, neg_floor_mem_Comp.1⟩⟩,
    ⟨constMod_isCoefficientModule, constMod_class_ne_zero⟩⟩
  have h2 := congrFun (congrFun h (Multiplicative.ofAdd 1)) 0
  rw [defect_lineId] at h2
  change ((1 : ℤ) : ℂ) * 1 = 0 at h2
  norm_num at h2

end CompletionMachine
