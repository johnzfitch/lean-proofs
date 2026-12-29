/-
"Eiconal Algebras in Dimension Twenty-Six", Theorem 8.1 (iii), the operator statements of
Theorem 10.7, Remark 10.3, Theorem 10.5, Corollary 10.6 and Remark 10.2.

The equality `im R_* = Der(J) = ker D_c` is proved from the defect identity (D), as in the proof of
Theorem 10.7: on `ker D_c` the identity says that `R_*` is the scalar `(n+10)/24` if `ρ = 0` and
`½` if `ρ ≠ 0`. The innerness of derivations of semisimple Jordan algebras, which the paper quotes
for Theorem 8.1 (iii), is a consequence and not an input.
-/
import EiconalAlgebra.TraceVector
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.IntervalCases

namespace EiconalAlgebra

open LinearMap (trace)
open Module (Basis finrank)
open MetricAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-! ### Orthogonal projections of `so(V, B)` -/

/-- `P` is the orthogonal projection of `so(V, B)` onto the subspace `S`, for the form
`⟨A, A'⟩ = -½ Tr(A A')`. -/
structure IsOrthProj (E : MetricAlgebra k V) (P : Module.End k E.so) (S : Submodule k E.so) :
    Prop where
  /-- the values of `P` lie in `S` -/
  mem : ∀ A, P A ∈ S
  /-- `P` is the identity on `S` -/
  fix : ∀ A ∈ S, P A = A
  /-- `A - P A` is orthogonal to `S` -/
  orth : ∀ A, ∀ X ∈ S, E.pair (A - P A) X = 0

section OrthProj

variable {E : MetricAlgebra k V} [CharZero k] [FiniteDimensional k V]

/-- There is at most one orthogonal projection onto a subspace. -/
theorem IsOrthProj.unique (hB : E.B.Nondegenerate) {P P' : Module.End k E.so}
    {S : Submodule k E.so} (h : IsOrthProj E P S) (h' : IsOrthProj E P' S) : P = P' := by
  refine LinearMap.ext fun A => ?_
  rw [← sub_eq_zero]
  have hD : P A - P' A ∈ S := S.sub_mem (h.mem A) (h'.mem A)
  have h0 : ∀ X ∈ S, E.pair (P A - P' A) X = 0 := fun X hX => by
    have e : P A - P' A = (A - P' A) - (A - P A) := by abel
    rw [e, map_sub, LinearMap.sub_apply, h.orth A X hX, h'.orth A X hX, sub_zero]
  refine (pair_nondegenerate hB).1 _ fun X => ?_
  have h1 := h.orth X _ hD
  rw [E.pair_symm, map_sub, sub_eq_zero, h0 _ (h.mem X)] at h1
  exact h1

omit [CharZero k] in
theorem IsOrthProj.finrank {P : Module.End k E.so} {S : Submodule k E.so}
    (h : IsOrthProj E P S) : (finrank k S : k) = trace k E.so P :=
  (LinearMap.IsProj.trace (⟨h.mem, h.fix⟩ : LinearMap.IsProj S P)).symm

omit [CharZero k] [FiniteDimensional k V] in
theorem IsOrthProj.range {P : Module.End k E.so} {S : Submodule k E.so}
    (h : IsOrthProj E P S) : LinearMap.range P = S :=
  LinearMap.IsProj.range (⟨h.mem, h.fix⟩ : LinearMap.IsProj S P)

/-- `1 - P` is the orthogonal projection onto the orthogonal complement. -/
theorem IsOrthProj.compl (hB : E.B.Nondegenerate) {P : Module.End k E.so}
    {S : Submodule k E.so} (h : IsOrthProj E P S) :
    IsOrthProj E (1 - P) (E.pair.orthogonal S) where
  mem A := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro X hX
    change E.pair X (A - P A) = 0
    rw [E.pair_symm]; exact h.orth A X hX
  fix A hA := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hA
    have h1 : P A = 0 := by
      refine (pair_nondegenerate hB).1 _ fun X => ?_
      have e1 : E.pair (P A) (X - P X) = 0 := by rw [E.pair_symm]; exact h.orth X _ (h.mem A)
      have e2 := h.orth A _ (h.mem X)
      have e3 : E.pair (P X) A = 0 := hA _ (h.mem X)
      rw [map_sub] at e1
      rw [map_sub, LinearMap.sub_apply, E.pair_symm A, e3] at e2
      linear_combination e1 - e2
    simp [h1]
  orth A X hX := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hX
    have e : A - (1 - P) A = P A := by simp
    rw [e]; exact hX _ (h.mem A)

open Classical in
/-- The orthogonal projection onto `S`, when there is one, and `0` otherwise. -/
noncomputable def orthProj (E : MetricAlgebra k V) (S : Submodule k E.so) : Module.End k E.so :=
  if h : ∃ P, IsOrthProj E P S then h.choose else 0

theorem IsOrthProj.eq_orthProj (hB : E.B.Nondegenerate) {P : Module.End k E.so}
    {S : Submodule k E.so} (h : IsOrthProj E P S) : P = orthProj E S := by
  have h' : ∃ P, IsOrthProj E P S := ⟨P, h⟩
  rw [orthProj, dite_eq_left h']
  exact h.unique hB h'.choose_spec

end OrthProj

/-! ### `R_*` on `ker D_c` -/

section Main

variable [CharZero k] [FiniteDimensional k V] {E : EiconalAlgebra k V} (hB : E.B.Nondegenerate)

/-- `Π_{Der J}`: the orthogonal projection of `so(V, B)` onto `ker D_c`, which is `Der(J)` by
Theorem 7.1. -/
noncomputable def projDer (E : EiconalAlgebra k V) : Module.End k E.so :=
  orthProj E.toMetricAlgebra E.kerSo

lemma Rstar_mem (A : E.so) : Rstar hB A ∈ E.kerSo := (E.mem_kerSo _).2 (Dc_Rstar hB A)

/-- If `R_*` is a scalar `κ ≠ 0` on `ker D_c`, then `κ⁻¹ R_*` is the orthogonal projection onto
`ker D_c`. -/
lemma isOrthProj_of_scalar {κ : k} (hκ : κ ≠ 0) (h : ∀ A ∈ E.kerSo, Rstar hB A = κ • A) :
    IsOrthProj E.toMetricAlgebra (κ⁻¹ • Rstar hB) E.kerSo where
  mem A := E.kerSo.smul_mem _ (Rstar_mem hB A)
  fix A hA := by rw [LinearMap.smul_apply, h A hA, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  orth A X hX := by
    rw [map_sub, LinearMap.sub_apply, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
      Rstar_selfAdjoint, h X hX, map_smul, smul_smul, inv_mul_cancel₀ hκ, one_smul, sub_self]

/-- Elements of `ker D_c` are in the kernel of `D_c* D_c`. -/
lemma DstarD_of_mem {A : E.so} (hA : A ∈ E.kerSo) : DstarD hB A = 0 := by
  have h : E.DcSo A = 0 := hA
  rw [DstarD, LinearMap.comp_apply, h, map_zero]

omit [FiniteDimensional k V] in
lemma cast_add_ten_ne : (finrank k V : k) + 10 ≠ 0 := by
  have : ((finrank k V + 10 : ℕ) : k) ≠ 0 := by rw [Nat.cast_ne_zero]; omega
  simpa using this

/-- For `ρ = 0` the defect identity reads `D_c* D_c = ((n+10)/2) I - 12 R_*`. -/
lemma defect_identity_rho_zero (h0 : E.rho hB = 0) : DstarD hB =
    (((finrank k V : k) + 10) / 2) • (1 : Module.End k E.so) - (12 : k) • Rstar hB := by
  rw [defect_identity]
  have : antiComm (E.L (E.rho hB)) (E.mul_adj (E.rho hB)) = 0 := by
    refine LinearMap.ext fun A => Subtype.ext ?_
    rw [antiComm_coe, h0]
    simp
  rw [this, smul_zero, sub_zero]

/-- If `ρ = 0`, then `R_*` is `(n+10)/24` on `ker D_c`. -/
theorem Rstar_of_mem_rho_zero (h0 : E.rho hB = 0) {A : E.so} (hA : A ∈ E.kerSo) :
    Rstar hB A = (((finrank k V : k) + 10) / 24) • A := by
  have h := DstarD_of_mem hB hA
  rw [defect_identity_rho_zero hB h0] at h
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at h
  have h12 : (12 : k) ≠ 0 := by norm_num
  refine smul_right_injective _ h12 ?_
  linear_combination (norm := module) -h

/-- If `ρ ≠ 0` and `n ≥ 3`, then `{L_ρ, ·}` is `(n-2)/3` on `ker D_c`. -/
lemma antiComm_of_mem (hn : 3 ≤ finrank k V) (hr : E.rho hB ≠ 0) {A : E.so} (hA : A ∈ E.kerSo) :
    antiComm (E.L (E.rho hB)) (E.mul_adj (E.rho hB)) A =
      (((finrank k V : k) - 2) / 3) • A := by
  have hA' := (E.mem_kerSo A).1 hA
  refine Subtype.ext (LinearMap.ext fun x => ?_)
  obtain ⟨a, u, hu, rfl⟩ := exists_rho_add hB (form_rho_rho_ne hB hn hr) x
  have hAr := kerDefect_rho _ hB hA'
  have h1 : E.B (E.rho hB) ((A : Module.End k V) u) = 0 := by
    have := mem_so.1 hA'.1 (E.rho hB) u
    rw [hAr, map_zero, LinearMap.zero_apply] at this
    exact neg_eq_zero.1 this.symm
  rw [antiComm_coe]
  change E.mul (E.rho hB) ((A : Module.End k V) (a • E.rho hB + u)) +
    (A : Module.End k V) (E.mul (E.rho hB) (a • E.rho hB + u)) =
      (((finrank k V : k) - 2) / 3) • (A : Module.End k V) (a • E.rho hB + u)
  simp only [map_add, map_smul, hAr, smul_zero, zero_add, rho_mul_rho hB hn hr,
    rho_mul_of_perp hB hn hr hu, rho_mul_of_perp hB hn hr h1]
  module

/-- If `ρ ≠ 0` and `n ≥ 3`, then `R_*` is `½` on `ker D_c`. -/
theorem Rstar_of_mem_rho_ne (hn : 3 ≤ finrank k V) (hr : E.rho hB ≠ 0) {A : E.so}
    (hA : A ∈ E.kerSo) : Rstar hB A = (1 / 2 : k) • A := by
  have h := DstarD_of_mem hB hA
  rw [defect_identity] at h
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    antiComm_of_mem hB hn hr hA] at h
  have h12 : (12 : k) ≠ 0 := by norm_num
  refine smul_right_injective _ h12 ?_
  linear_combination (norm := module) -h

/-! ### `n = 2` -/

/-- For `n = 2` the metric trace vector is zero (Remark 10.3). -/
theorem rho_eq_zero_of_two (h2 : finrank k V = 2) : E.rho hB = 0 := by
  classical
  by_contra hr
  have h2' : (finrank k V : k) = 2 := by rw [h2]; norm_num
  have h0 : E.B (E.rho hB) (E.rho hB) = 0 := by
    have h1 := rho_sq hB
    rw [h2', sub_self, zero_smul] at h1
    exact (smul_eq_zero.1 (neg_eq_zero.1 h1.symm)).resolve_right hr
  -- `so(V, B)` has dimension one and `R_*` has trace zero
  have hso : finrank k E.so = 1 := by
    have h1 := finrank_so hB
    rw [h2'] at h1
    have h3 : (finrank k E.so : k) = (1 : ℕ) := by rw [h1]; norm_num
    exact Nat.cast_injective h3
  have hR : Rstar hB = 0 := by
    obtain ⟨v, hv, hsp⟩ := finrank_eq_one_iff'.1 hso
    obtain ⟨c, hc⟩ := hsp (Rstar hB v)
    have e : Rstar hB = c • 1 := by
      refine LinearMap.ext fun w => ?_
      obtain ⟨d, rfl⟩ := hsp w
      rw [map_smul, ← hc]; simp only [LinearMap.smul_apply, Module.End.one_apply]
      rw [smul_comm]
    have ht := (trace_Rstar hB).2
    rw [e, h0, h2', map_smul, LinearMap.trace_one, hso] at ht
    have : c = 0 := by simpa using ht
    rw [e, this, zero_smul]
  have hd : ∀ x y, E.delta x y = 0 := fun x y => by
    have := Rstar_wedge hB x y
    rw [hR] at this
    exact congrArg Subtype.val this.symm
  -- hence `ρ⋆y = 0` for every `y`
  have h3 : ∀ x y, E.mul (E.mul x x) y = (3⁻¹ * E.B x y) • x - (6⁻¹ * E.B x x) • y := by
    intro x y
    have e1 := LinearMap.congr_fun (hd x y) x
    rw [delta_apply, LinearMap.zero_apply, E.comm y (E.mul x x), E.symm y x,
      E.comm y x] at e1
    have e2 := E.linE x y
    rw [E.comm y (E.mul x x)] at e2
    have e3 : (3 : k) • E.mul (E.mul x x) y =
        (3 : k) • ((3⁻¹ * E.B x y) • x - (6⁻¹ * E.B x x) • y) := by
      linear_combination (norm := module) e2 - (2 : k) • e1
    exact smul_right_injective V three_ne e3
  have h4 : ∀ x z y, E.mul (E.mul x z) y = (6⁻¹ * E.B x y) • z + (6⁻¹ * E.B z y) • x -
      (6⁻¹ * E.B x z) • y := by
    intro x z y
    have e1 := h3 (x + z) y
    simp only [map_add, LinearMap.add_apply, h3 x y, h3 z y, E.comm z x, E.symm z x] at e1
    refine smul_right_injective V (two_ne (k := k)) ?_
    linear_combination (norm := module) e1
  have h5 : ∀ y, E.mul (E.rho hB) y = 0 := by
    intro y
    let b := Module.finBasis k V
    have s1 := sum_left hB b LinearMap.id y
    have s2 := sum_right hB b LinearMap.id y
    simp only [LinearMap.id_apply] at s1 s2
    rw [rho_eq_sum hB b, map_sum, LinearMap.sum_apply]
    simp only [h4, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_smul,
      mul_smul, ← Finset.smul_sum, s1, s2, sum_form_self hB b, h2']
    module
  refine hr (eq_zero hB fun y => ?_)
  have h6 := rho_sq_mul hB y
  rw [h5, map_zero, LinearMap.zero_apply, h0, zero_div, zero_smul, sub_zero] at h6
  simpa [hr] using h6.symm

lemma three_le_of_rho_ne (h2 : 2 ≤ finrank k V) (hr : E.rho hB ≠ 0) : 3 ≤ finrank k V := by
  by_contra h
  exact hr (rho_eq_zero_of_two hB (by omega))

/-! ### Theorem 8.1 (iii) and the operator statements of Theorem 10.7 -/

/-- Theorem 10.7 (i): if `ρ = 0` then `R_* = ((n+10)/24) Π_{Der J}`. No condition on `n` is
needed for this. -/
theorem projDer_rho_zero (h0 : E.rho hB = 0) :
    IsOrthProj E.toMetricAlgebra (projDer E) E.kerSo ∧
      Rstar hB = (((finrank k V : k) + 10) / 24) • projDer E := by
  have h24 : ((finrank k V : k) + 10) / 24 ≠ 0 := div_ne_zero cast_add_ten_ne (by norm_num)
  have h := isOrthProj_of_scalar hB h24 fun A hA => Rstar_of_mem_rho_zero hB h0 hA
  have e := h.eq_orthProj hB
  refine ⟨by rw [projDer, ← e]; exact h, ?_⟩
  rw [projDer, ← e, smul_smul, mul_inv_cancel₀ h24, one_smul]

/-- Theorem 10.7 (ii): if `ρ ≠ 0` and `n ≥ 3` then `R_* = ½ Π_{Der J}`. -/
theorem projDer_rho_ne (hn : 3 ≤ finrank k V) (hr : E.rho hB ≠ 0) :
    IsOrthProj E.toMetricAlgebra (projDer E) E.kerSo ∧
      Rstar hB = (1 / 2 : k) • projDer E := by
  have h := isOrthProj_of_scalar hB (by norm_num) fun A hA => Rstar_of_mem_rho_ne hB hn hr hA
  have e := h.eq_orthProj hB
  refine ⟨by rw [projDer, ← e]; exact h, ?_⟩
  rw [projDer, ← e, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]

include hB in
/-- For `n ≥ 2` the projection `Π_{Der J}` exists. -/
theorem projDer_spec (h2 : 2 ≤ finrank k V) :
    IsOrthProj E.toMetricAlgebra (projDer E) E.kerSo := by
  by_cases h0 : E.rho hB = 0
  · exact (projDer_rho_zero hB h0).1
  · exact (projDer_rho_ne hB (three_le_of_rho_ne hB h2 h0) h0).1

/-- Theorem 8.1 (iii): `im R_* = ker D_c` for `n ≥ 2`, as subspaces of `so(V, B)`. -/
theorem range_Rstar (h2 : 2 ≤ finrank k V) : LinearMap.range (Rstar hB) = E.kerSo := by
  have key : ∀ κ : k, κ ≠ 0 → Rstar hB = κ • projDer E →
      LinearMap.range (Rstar hB) = E.kerSo := fun κ hκ h => by
    rw [h, LinearMap.range_smul _ _ hκ, (projDer_spec hB h2).range]
  by_cases h0 : E.rho hB = 0
  · exact key _ (div_ne_zero cast_add_ten_ne (by norm_num)) (projDer_rho_zero hB h0).2
  · exact key _ (by norm_num) (projDer_rho_ne hB (three_le_of_rho_ne hB h2 h0) h0).2

/-- Theorem 10.7, both cases: `D_c* D_c = ((n+10)/2) (I - Π_{Der J})`. It holds for `n ≥ 2`. -/
theorem DstarD_eq (h2 : 2 ≤ finrank k V) :
    DstarD hB = (((finrank k V : k) + 10) / 2) • (1 - projDer E) := by
  by_cases h0 : E.rho hB = 0
  · rw [defect_identity_rho_zero hB h0, (projDer_rho_zero hB h0).2]; module
  · have hn := three_le_of_rho_ne hB h2 h0
    obtain ⟨hP, hR⟩ := projDer_rho_ne hB hn h0
    have hrr := form_rho_rho_ne hB hn h0
    refine LinearMap.ext fun A => ?_
    -- `A = A₀ + ρ ∧ y` with `A₀ ∈ ker D_c` and `y ⊥ ρ`
    let y : V := -((E.B (E.rho hB) (E.rho hB))⁻¹ • (A : Module.End k V) (E.rho hB))
    have hy : E.B (E.rho hB) y = 0 := by
      simp only [y, map_neg, map_smul]
      rw [so_self, smul_zero, neg_zero]
    have hw : E.wedge (E.rho hB) y (E.rho hB) = (A : Module.End k V) (E.rho hB) := by
      rw [wedge_apply, E.symm y, hy, zero_smul, zero_sub]
      simp only [y, smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hrr, one_smul]
    have hA0 : A - E.wedgeSo (E.rho hB) y ∈ E.kerSo := by
      rw [mem_kerSo, mem_kerDefect_iff hB hn h0]
      refine ⟨(A - E.wedgeSo (E.rho hB) y).2, ?_⟩
      change (A : Module.End k V) (E.rho hB) - E.wedge (E.rho hB) y (E.rho hB) = 0
      rw [hw, sub_self]
    have hRw : Rstar hB (E.wedgeSo (E.rho hB) y) = 0 := by
      rw [Rstar_wedge]; exact Subtype.ext (delta_rho hB y)
    have hPw : projDer E (E.wedgeSo (E.rho hB) y) = 0 := by
      have := LinearMap.congr_fun hR (E.wedgeSo (E.rho hB) y)
      rw [hRw, LinearMap.smul_apply] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (by norm_num)
    have hLw : antiComm (E.L (E.rho hB)) (E.mul_adj (E.rho hB)) (E.wedgeSo (E.rho hB) y) = 0 := by
      refine Subtype.ext (LinearMap.ext fun x => ?_)
      obtain ⟨a, u, hu, rfl⟩ := exists_rho_add hB hrr x
      rw [antiComm_coe]
      change E.mul (E.rho hB) (E.wedge (E.rho hB) y (a • E.rho hB + u)) +
        E.wedge (E.rho hB) y (E.mul (E.rho hB) (a • E.rho hB + u)) = 0
      simp only [wedge_apply, map_add, map_smul, map_sub, rho_mul_rho hB hn h0,
        rho_mul_of_perp hB hn h0 hu, rho_mul_of_perp hB hn h0 hy, hu, E.symm y (E.rho hB), hy]
      module
    have h1 : DstarD hB (E.wedgeSo (E.rho hB) y) =
        (((finrank k V : k) + 10) / 2) • E.wedgeSo (E.rho hB) y := by
      rw [defect_identity]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hRw, hLw,
        smul_zero, sub_zero]
    have h2 := DstarD_of_mem hB hA0
    have h3 := hP.fix _ hA0
    rw [map_sub, h1, sub_eq_zero] at h2
    rw [map_sub, hPw, sub_zero] at h3
    rw [h2, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply, h3]
    congr 1; abel

/-- Theorem 10.7 (i): `dim Der(J) = 3n(n-2)/(n+10)` when `ρ = 0`, written without division. -/
theorem finrank_Der_rho_zero (h0 : E.rho hB = 0) (h2 : 2 ≤ finrank k V) :
    (finrank k V + 10) * finrank k (Der k E.J) = 3 * finrank k V * (finrank k V - 2) := by
  have h10 := cast_add_ten_ne (k := k) (V := V)
  obtain ⟨hP, hR⟩ := projDer_rho_zero hB h0
  have h1 := hP.finrank
  have h3 := (trace_Rstar hB).2
  rw [hR, map_smul, ← h1, h0, map_zero, mul_zero, add_zero, finrank_kerSo, ← finrank_Der hB h2,
    smul_eq_mul] at h3
  have h4 : (((finrank k V + 10) * finrank k (Der k E.J) : ℕ) : k) =
      ((3 * finrank k V * (finrank k V - 2) : ℕ) : k) := by
    push_cast [Nat.cast_sub h2]
    linear_combination 24 * h3
  exact Nat.cast_injective h4

/-- Theorem 10.7 (i): `dim Der(J) = 3n(n-2)/(n+10) = 3n - 36 + 360/(n+10)` when `ρ = 0`, in
`ℚ`. -/
theorem finrank_Der_rho_zero' (h0 : E.rho hB = 0) (h2 : 2 ≤ finrank k V) :
    (finrank k (Der k E.J) : ℚ) =
        3 * finrank k V * ((finrank k V : ℚ) - 2) / ((finrank k V : ℚ) + 10) ∧
      (finrank k (Der k E.J) : ℚ) =
        3 * finrank k V - 36 + 360 / ((finrank k V : ℚ) + 10) := by
  have h1 := congrArg (Nat.cast (R := ℚ)) (finrank_Der_rho_zero hB h0 h2)
  push_cast [Nat.cast_sub h2] at h1
  have h10 : (finrank k V : ℚ) + 10 ≠ 0 := by positivity
  constructor
  · rw [eq_div_iff h10]; linear_combination h1
  · field_simp; linear_combination h1

/-- Theorem 10.7 (ii): `dim Der(J) = (n-1)(n-2)/2` when `ρ ≠ 0`. -/
theorem finrank_Der_rho_ne (hn : 3 ≤ finrank k V) (hr : E.rho hB ≠ 0) :
    2 * finrank k (Der k E.J) = (finrank k V - 1) * (finrank k V - 2) := by
  obtain ⟨hP, hR⟩ := projDer_rho_ne hB hn hr
  have h1 := hP.finrank
  have h3 := (trace_Rstar hB).2
  rw [hR, map_smul, ← h1, form_rho_rho hB hn hr, finrank_kerSo, ← finrank_Der hB (by omega),
    smul_eq_mul] at h3
  have h4 : ((2 * finrank k (Der k E.J) : ℕ) : k) =
      (((finrank k V - 1) * (finrank k V - 2) : ℕ) : k) := by
    push_cast [Nat.cast_sub (show 2 ≤ finrank k V by omega),
      Nat.cast_sub (show 1 ≤ finrank k V by omega)]
    linear_combination 4 * h3
  exact Nat.cast_injective h4

/-- Remark 10.3: in the case `ρ = 0`, `n ≥ 3`, the number `360/(n+10)` is an integer, which leaves
fourteen values of `n`. `dimensions` in `Dimensions.lean` leaves only `5, 8, 14, 26`. -/
theorem dimensions_rho_zero (h0 : E.rho hB = 0) (hn : 3 ≤ finrank k V) :
    finrank k V ∈ ({5, 8, 10, 14, 20, 26, 30, 35, 50, 62, 80, 110, 170, 350} : Finset ℕ) := by
  have h1 := finrank_Der_rho_zero hB h0 (by omega)
  have hd : finrank k V + 10 ∣ 360 := by
    generalize finrank k V = n at h1 hn
    generalize finrank k (Der k E.J) = d at h1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h2 : ((m + 2 + 10 : ℕ) : ℤ) ∣ (360 : ℕ) := by
      refine ⟨d - 3 * m + 30, ?_⟩
      rw [Nat.add_sub_cancel] at h1
      have h3 := congrArg (Nat.cast (R := ℤ)) h1
      push_cast at h3 ⊢
      linear_combination -h3
    exact Int.natCast_dvd_natCast.1 h2
  have hle := Nat.le_of_dvd (by norm_num) hd
  have h13 : 13 ≤ finrank k V + 10 := by omega
  have key : ∀ m ∈ Finset.Icc 13 360, m ∣ 360 →
      m - 10 ∈ ({5, 8, 10, 14, 20, 26, 30, 35, 50, 62, 80, 110, 170, 350} : Finset ℕ) := by
    decide +kernel
  simpa using key _ (Finset.mem_Icc.2 ⟨h13, hle⟩) hd

/-- Remark 10.3, the four rows: for `ρ = 0` and `n = 5, 8, 14, 26` the dimension of `Der(J)` is
`3, 8, 21, 52`, and the defect coefficient, that is the scalar `λ = (n+10)/2` in
`D_c* D_c = λ (I - Π_{Der J})`, is `15/2, 9, 12, 18`. -/
theorem four_rows (h0 : E.rho hB = 0) :
    (finrank k V = 5 → finrank k (Der k E.J) = 3 ∧
      DstarD hB = (15 / 2 : k) • (1 - projDer E)) ∧
    (finrank k V = 8 → finrank k (Der k E.J) = 8 ∧ DstarD hB = (9 : k) • (1 - projDer E)) ∧
    (finrank k V = 14 → finrank k (Der k E.J) = 21 ∧ DstarD hB = (12 : k) • (1 - projDer E)) ∧
    (finrank k V = 26 → finrank k (Der k E.J) = 52 ∧ DstarD hB = (18 : k) • (1 - projDer E)) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  all_goals first
    | (have h1 := finrank_Der_rho_zero hB h0 (by omega)
       rw [h] at h1
       omega)
    | (rw [DstarD_eq hB (by omega), h]
       norm_num)

end Main

end EiconalAlgebra
