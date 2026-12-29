/-
"The Scalar Residue Completion Theorem", Theorem 6.1 (D) and the text after Proposition 4.1: the
Virasoro algebra has "the same closure-residue grammar" as a unital algebra with a normalized trace,
"in the category of ℤ-graded Lie algebras".

This is made precise with `Completion.lean`. Its statements are proved for a bilinear product, a
marked vector `e` and a linear form `τ` with `τ e = 1`. Here the product is the bracket of `Vir c`,
`e = C`, and `τ` is the coordinate of `C`. Then `V = ker τ` is the span of the `L_n`, the projected
product is the bracket of the Witt algebra, and the residue is `c ω`. `V` is closed if and only if
`c = 0`, so the paper's "fails to close" needs `c ≠ 0`.

The grading of `Vir c` is by the eigenvalues of `[L_0, ·]`, with `C` in degree `0`.
-/
import ScalarResidue.Completion
import ScalarResidue.Virasoro
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.Lie.Graded
import Mathlib.LinearAlgebra.Eigenspace.Basic

namespace ScalarResidue

open Module Submodule

/-! ### The closure-residue statements -/

/-- The bracket of `Vir` as a bilinear map. -/
noncomputable def vbr (c : ℂ) : Vir c →ₗ[ℂ] Vir c →ₗ[ℂ] Vir c :=
  LinearMap.mk₂ ℂ (fun x y => ⁅x, y⁆) add_lie smul_lie lie_add fun r x y => lie_smul r x y

variable {c : ℂ}

lemma vbr_apply (x y : Vir c) : vbr c x y = ⁅x, y⁆ := rfl

/-- The kernel of the coordinate of `C` is the span of the `L_n`. -/
lemma visible_cc : visible (cc c) = LinearMap.range (iota c) := by
  ext x
  rw [mem_visible, LinearMap.mem_range]
  constructor
  · intro h
    refine ⟨projL c x, ?_⟩
    conv_rhs => rw [vir_eta x, h, zero_smul, add_zero]
  · rintro ⟨y, rfl⟩
    exact cc_iota y

/-- **Theorem 6.1 (D)** and the display after Proposition 4.1. For the bracket of `Vir`, the
central element `C` and its coordinate `τ`: `τ(C) = 1`; the visible sector `V = ker τ` is the copy
of `Witt` spanned by the `L_n`; `Vir = V ⊕ ℂC`; for `x, y ∈ V` the projected product is the bracket
of `Witt`, the residue is `c ω(x, y)`, and `[x, y] = [x, y]_Witt + c ω(x, y) C`; `V` is closed under
the bracket if and only if `c = 0`; and for `c ≠ 0` the least subspace that contains `V` and all
brackets of elements of `V` is `V ⊕ ℂC`. The paper has the condition `c ≠ 0` since December 2026. -/
theorem vir_grammar (c : ℂ) :
    cc c (C c) = 1 ∧ visible (cc c) = LinearMap.range (iota c) ∧
      IsCompl (visible (cc c)) (ℂ ∙ C c) ∧
      (∀ x y : Witt, vprod (vbr c) (cc c) (C c) (iota c x) (iota c y) = iota c ⁅x, y⁆ ∧
        residue (vbr c) (cc c) (iota c x) (iota c y) = c * om x y ∧
        ⁅iota c x, iota c y⁆ = iota c ⁅x, y⁆ + (c * om x y) • C c) ∧
      (ClosedUnder (vbr c) (visible (cc c)) ↔ c = 0) ∧
      (c ≠ 0 → IsLeast {W : Submodule ℂ (Vir c) | visible (cc c) ≤ W ∧
        ∀ x ∈ visible (cc c), ∀ y ∈ visible (cc c), ⁅x, y⁆ ∈ W} (visible (cc c) ⊔ ℂ ∙ C c)) := by
  have h1 : ∀ x y : Witt, residue (vbr c) (cc c) (iota c x) (iota c y) = c * om x y := fun x y =>
    cc_lie _ _
  have h2 : residue (vbr c) (cc c) (iota c (L 2)) (iota c (L (-2))) = c / 2 := by
    rw [h1, om_L]; norm_num; ring
  have hV : ∀ x, iota c x ∈ visible (cc c) := fun x => mem_visible.2 (cc_iota x)
  refine ⟨cc_C, visible_cc, (splitting cc_C).1, fun x y => ⟨?_, h1 x y, iota_lie x y⟩, ?_, ?_⟩
  · rw [vprod, h1, vbr_apply, iota_lie, add_sub_cancel_right]
  · rw [closed_iff]
    constructor
    · intro h
      have h3 := h _ (hV (L 2)) _ (hV (L (-2)))
      rw [h2] at h3
      linear_combination 2 * h3
    · intro hc x hx y hy
      rw [visible_cc] at hx hy
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      rw [h1, hc, zero_mul]
  · intro hc
    refine (least_completion (μ := vbr c) cc_C).1 ⟨_, hV (L 2), _, hV (L (-2)), ?_⟩
    rw [h2]
    exact div_ne_zero hc two_ne_zero

/-! ### The grading -/

/-- The part of degree `n` of `Vir`: the eigenspace of `[L_0, ·]` for the eigenvalue `-n`. By
`vir_deg` it is `ℂ L_n` for `n ≠ 0` and `ℂ L_0 ⊕ ℂ C` for `n = 0`. -/
noncomputable def deg (c : ℂ) (n : ℤ) : Submodule ℂ (Vir c) :=
  Module.End.eigenspace (vbr c (iota c (L 0))) (-(n : ℂ))

lemma mem_deg {n : ℤ} {x : Vir c} : x ∈ deg c n ↔ ⁅iota c (L 0), x⁆ = (-(n : ℂ)) • x :=
  Module.End.mem_eigenspace_iff

lemma om_L0 (x : Witt) : om (L 0) x = 0 := by
  refine witt_induction x (fun n => ?_) (map_zero _) (fun a b ha hb => ?_) (fun r a ha => ?_)
  · rw [om_L]; split_ifs <;> simp
  · rw [map_add, ha, hb, add_zero]
  · rw [map_smul, ha, smul_zero]

/-- An element is of degree `n` if its component in `Witt` is a multiple of `L_n` and, for `n ≠ 0`,
its component along `C` is zero. -/
lemma mem_deg_iff {n : ℤ} {x : Vir c} :
    x ∈ deg c n ↔ projL c x ∈ ℂ ∙ L n ∧ (n ≠ 0 → cc c x = 0) := by
  rw [mem_deg, ← witt_eigen]
  have h1 : projL c ⁅iota c (L 0), x⁆ = ⁅L 0, projL c x⁆ := projL_lie _ _
  have h2 : cc c ⁅iota c (L 0), x⁆ = 0 := by rw [cc_lie, projL_iota, om_L0, mul_zero]
  constructor
  · intro h
    refine ⟨by rw [← h1, h, map_smul], fun hn => ?_⟩
    rw [h, map_smul, smul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (neg_ne_zero.2 (by exact_mod_cast hn))
  · rintro ⟨h3, h4⟩
    refine vir_ext (by rw [h1, h3, map_smul]) ?_
    rw [h2, map_smul, smul_eq_mul]
    by_cases hn : n = 0
    · rw [hn, Int.cast_zero, neg_zero, zero_mul]
    · rw [h4 hn, mul_zero]

lemma iota_mem_deg (n : ℤ) : iota c (L n) ∈ deg c n :=
  mem_deg_iff.2 ⟨mem_span_singleton_self _, fun _ => cc_iota _⟩

lemma C_mem_deg : C c ∈ deg c 0 :=
  mem_deg_iff.2 ⟨by rw [projL_C]; exact zero_mem _, fun h => absurd rfl h⟩

/-- The homogeneous parts of `Vir`: `ℂ L_n` in degree `n ≠ 0`, and `ℂ L_0 ⊕ ℂ C` in degree `0`. -/
theorem vir_deg (c : ℂ) : (∀ n : ℤ, n ≠ 0 → deg c n = ℂ ∙ iota c (L n)) ∧
    deg c 0 = span ℂ {iota c (L 0), C c} := by
  refine ⟨fun n hn => ?_, ?_⟩
  · ext x
    rw [mem_deg_iff, mem_span_singleton, mem_span_singleton]
    constructor
    · rintro ⟨⟨a, ha⟩, h⟩
      exact ⟨a, by rw [vir_eta x, h hn, zero_smul, add_zero, ← ha, map_smul]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨⟨a, by rw [map_smul, projL_iota]⟩, fun _ => by rw [map_smul, cc_iota, smul_zero]⟩
  · ext x
    rw [mem_deg_iff, mem_span_singleton, mem_span_pair]
    constructor
    · rintro ⟨⟨a, ha⟩, -⟩
      exact ⟨a, cc c x, by conv_rhs => rw [vir_eta x, ← ha, map_smul]⟩
    · rintro ⟨a, b, rfl⟩
      exact ⟨⟨a, by simp⟩, fun h => absurd rfl h⟩

/-- **Theorem 6.1 (D)**, "in the category of ℤ-graded Lie algebras": `Vir` is the direct sum of its
parts of degree `n ∈ ℤ`, the bracket of elements of degree `m` and `n` has degree `m + n`, `L_n` has
degree `n`, and `C` has degree `0`. -/
theorem vir_graded (c : ℂ) :
    DirectSum.IsInternal (deg c) ∧ SetLike.GradedBracket (deg c) (deg c) ∧
      Nonempty (GradedLieAlgebra (deg c)) ∧
      (∀ n, iota c (L n) ∈ deg c n) ∧ C c ∈ deg c 0 := by
  have h1 : DirectSum.IsInternal (deg c) := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨(Module.End.eigenspaces_iSupIndep (vbr c (iota c (L 0)))).comp
      (f := fun n : ℤ => -(n : ℂ)) fun m n h => by simpa using h, eq_top_iff.2 fun x _ => ?_⟩
    have h2 : ∀ w, iota c w ∈ ⨆ n, deg c n := fun w =>
      witt_induction w (fun n => mem_iSup_of_mem n (iota_mem_deg n))
        (by rw [map_zero]; exact zero_mem _)
        (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
        fun r a ha => by rw [map_smul]; exact smul_mem _ _ ha
    rw [vir_eta x]
    exact add_mem (h2 _) (smul_mem _ _ (mem_iSup_of_mem 0 C_mem_deg))
  have h2 : SetLike.GradedBracket (deg c) (deg c) := ⟨fun i j x y hx hy => by
    rw [vadd_eq_add, mem_deg, leibniz_lie, mem_deg.1 hx, mem_deg.1 hy, smul_lie, lie_smul,
      ← add_smul]
    congr 1
    push_cast; ring⟩
  exact ⟨h1, h2, ⟨{ h2, h1.chooseDecomposition with }⟩, iota_mem_deg, C_mem_deg⟩

end ScalarResidue
