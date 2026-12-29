/-
"Ramanujan's Completion Machine", Section 5.1: the lowering operator with dressing factors on the
exterior algebra `⋀^• ℝ^m`.

The operator is `∂ e_I = ∑_r (-1)^{r-1} κ_{i_r,I} e_{I∖i_r}`, on the basis `e_I` of the wedges of
the standard basis vectors. If the factors satisfy `κ_{i,I} κ_{j,I∖i} = κ_{j,I} κ_{i,I∖j}`, then
`∂² = 0`: the two ways to remove `i` and `j` from `I` have opposite signs. If all factors are `1`,
then `∂` is the contraction with the covector `e_i ↦ 1`, and `x ↦ e_1 ∧ x` is a contracting
homotopy.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.LinearCombination

namespace CompletionMachine

open Module

/-! ### Contraction with a covector -/

section Contraction

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (d : Dual ℝ E)

/-- The contraction of an element of the exterior algebra with the covector `d`. -/
noncomputable def contract : ExteriorAlgebra ℝ E →ₗ[ℝ] ExteriorAlgebra ℝ E :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ E)) d

lemma contract_ι_mul (a : E) (x : ExteriorAlgebra ℝ E) :
    contract d (ExteriorAlgebra.ι ℝ a * x) = d a • x - ExteriorAlgebra.ι ℝ a * contract d x :=
  CliffordAlgebra.contractLeft_ι_mul d a x

lemma contract_one : contract d (1 : ExteriorAlgebra ℝ E) = 0 :=
  CliffordAlgebra.contractLeft_one (0 : QuadraticForm ℝ E) d

/-- The contraction with a covector has square zero. -/
lemma contract_contract (x : ExteriorAlgebra ℝ E) : contract d (contract d x) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft d x

/-- `d ⌋ (v_0 ∧ ⋯ ∧ v_n) = ∑_r (-1)^r d(v_r) v_0 ∧ ⋯ ∧ v̂_r ∧ ⋯ ∧ v_n`. -/
theorem contract_ιMulti {n : ℕ} (v : Fin (n + 1) → E) :
    contract d (ExteriorAlgebra.ιMulti ℝ (n + 1) v) =
      ∑ r : Fin (n + 1), ((-1 : ℝ) ^ (r : ℕ) * d (v r)) •
        ExteriorAlgebra.ιMulti ℝ n (v ∘ r.succAbove) := by
  induction n with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, contract_ι_mul]
    simp [contract_one]
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, contract_ι_mul, ih, Finset.mul_sum,
      Fin.sum_univ_succ (n := n + 1), sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp only [Fin.val_zero, pow_zero, one_mul]
      rfl
    · refine Finset.sum_congr rfl fun s _ => ?_
      have h1 : Matrix.vecTail (v ∘ s.succ.succAbove) = Matrix.vecTail v ∘ s.succAbove := by
        funext i
        simp [Matrix.vecTail, Fin.succ_succAbove_succ]
      have h2 : (v ∘ s.succ.succAbove) 0 = v 0 := by simp
      rw [ExteriorAlgebra.ιMulti_succ_apply (v ∘ s.succ.succAbove), h1, h2, mul_smul_comm,
        ← neg_smul, Fin.val_succ, pow_succ]
      congr 1
      simp only [Matrix.vecTail, Function.comp_apply]
      ring

/-- If `d(e) = 1`, then `x ↦ e ∧ x` is a contracting homotopy for the contraction with `d`:
`d ⌋ (e ∧ x) + e ∧ (d ⌋ x) = x`. -/
theorem contract_homotopy {e : E} (he : d e = 1) (x : ExteriorAlgebra ℝ E) :
    contract d (ExteriorAlgebra.ι ℝ e * x) + ExteriorAlgebra.ι ℝ e * contract d x = x := by
  rw [contract_ι_mul, he, one_smul, sub_add_cancel]

end Contraction

/-! ### The dressed boundary -/

section Boundary

variable {m : ℕ}

/-- The basis vector `e_I = e_{i_1} ∧ ⋯ ∧ e_{i_j}` of `⋀^•ℝ^m`, for `I = {i_1 < ⋯ < i_j}`. -/
noncomputable def basisWedge (I : Finset (Fin m)) : ExteriorAlgebra ℝ (Fin m → ℝ) :=
  (Pi.basisFun ℝ (Fin m)).ExteriorAlgebra I

lemma basisWedge_eq {I : Finset (Fin m)} {n : ℕ} {c : Fin n → Fin m} (hc : StrictMono c)
    (hI : ∀ r, c r ∈ I) (hn : I.card = n) :
    basisWedge I = ExteriorAlgebra.ιMulti ℝ n fun r => Pi.single (c r) 1 := by
  rw [basisWedge, ExteriorAlgebra.basis_apply_ofCard _ hn, ExteriorAlgebra.ιMulti_family]
  congr 1
  funext r
  rw [Function.comp_apply, Pi.basisFun_apply]
  congr 1
  exact (congrFun (Finset.orderEmbOfFin_unique hn hI hc) r).symm

lemma basisWedge_empty : basisWedge (∅ : Finset (Fin m)) = 1 := by
  rw [basisWedge_eq (n := 0) (c := Fin.elim0) (fun r => r.elim0) (fun r => r.elim0) rfl,
    ExteriorAlgebra.ιMulti_zero_apply]

lemma strictMono_cons {a : Fin m} {n : ℕ} {c : Fin n → Fin m} (hc : StrictMono c)
    (ha : ∀ r, a < c r) : StrictMono (Fin.cons a c : Fin (n + 1) → Fin m) := by
  intro i j hij
  induction j using Fin.cases with
  | zero => exact absurd hij (Fin.not_lt_zero i)
  | succ j =>
    induction i using Fin.cases with
    | zero => simpa using ha j
    | succ i => simpa using hc (Fin.succ_lt_succ_iff.1 hij)

/-- `e_{{a} ∪ I} = e_a ∧ e_I` if `a` is smaller than all elements of `I`. -/
lemma basisWedge_insert {a : Fin m} {I : Finset (Fin m)} (h : ∀ x ∈ I, a < x) :
    basisWedge (insert a I) = ExteriorAlgebra.ι ℝ (Pi.single a 1) * basisWedge I := by
  have ha : a ∉ I := fun h' => lt_irrefl _ (h a h')
  let c := I.orderEmbOfFin rfl
  have hc : ∀ r, c r ∈ I := fun r => I.orderEmbOfFin_mem rfl r
  have h1 : ∀ r : Fin (I.card + 1), (Fin.cons a c : Fin (I.card + 1) → Fin m) r ∈ insert a I := by
    intro r
    induction r using Fin.cases with
    | zero => exact Finset.mem_insert_self _ _
    | succ r => exact Finset.mem_insert_of_mem (hc r)
  rw [basisWedge_eq (strictMono_cons c.strictMono fun r => h _ (hc r)) h1
      (Finset.card_insert_of_notMem ha), basisWedge_eq c.strictMono hc rfl,
    ExteriorAlgebra.ιMulti_succ_apply]
  rfl

/-- `e_I` has degree `|I|`. -/
lemma basisWedge_mem {I : Finset (Fin m)} {n : ℕ} (h : I.card = n) :
    basisWedge I ∈ ⋀[ℝ]^n (Fin m → ℝ) := by
  have h1 : basisWedge I = ((Pi.basisFun ℝ (Fin m)).exteriorPower n (Set.powersetCard.ofCard h) :
      ExteriorAlgebra ℝ (Fin m → ℝ)) :=
    ExteriorAlgebra.basis_eq_coe_basis (Pi.basisFun ℝ (Fin m)) (Set.powersetCard.ofCard h)
  rw [h1]
  exact Subtype.prop _

/-- The number of elements of `I` before `i`: if `i = i_r` is the `r`-th element, then it is
`r - 1`. -/
def before (I : Finset (Fin m)) (i : Fin m) : ℕ := (I.filter (· < i)).card

/-- **Section 5.1**: the dressed exterior boundary
`∂ e_I = ∑_r (-1)^{r-1} κ_{i_r, I} e_{I ∖ i_r}`, with the factors `κ i I = κ_{i,I}`. -/
noncomputable def dressedBoundary (κ : Fin m → Finset (Fin m) → ℝ) :
    ExteriorAlgebra ℝ (Fin m → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin m → ℝ) :=
  (Pi.basisFun ℝ (Fin m)).ExteriorAlgebra.constr ℝ fun I =>
    ∑ i ∈ I, ((-1 : ℝ) ^ before I i * κ i I) • basisWedge (I.erase i)

lemma dressedBoundary_basisWedge (κ : Fin m → Finset (Fin m) → ℝ) (I : Finset (Fin m)) :
    dressedBoundary κ (basisWedge I) =
      ∑ i ∈ I, ((-1 : ℝ) ^ before I i * κ i I) • basisWedge (I.erase i) :=
  Basis.constr_basis _ _ _ _

/-- The square-zero coherence `κ_{i,I} κ_{j,I∖i} = κ_{j,I} κ_{i,I∖j}`, for `i ≠ j` in `I`. -/
def Coherent (κ : Fin m → Finset (Fin m) → ℝ) : Prop :=
  ∀ I, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → κ i I * κ j (I.erase i) = κ j I * κ i (I.erase j)

lemma before_erase_of_lt {I : Finset (Fin m)} {i j : Fin m} (hi : i ∈ I) (h : i < j) :
    before (I.erase i) j + 1 = before I j := by
  rw [before, before, Finset.filter_erase]
  exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hi, h⟩)

lemma before_erase_of_gt {I : Finset (Fin m)} {i j : Fin m} (h : j < i) :
    before (I.erase i) j = before I j := by
  rw [before, before, Finset.filter_erase, Finset.erase_eq_of_notMem]
  exact fun h' => absurd (Finset.mem_filter.1 h').2 h.not_gt

/-- Removing `i` and then `j` has the opposite sign of removing `j` and then `i`. -/
lemma sign_swap {I : Finset (Fin m)} {i j : Fin m} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) :
    (-1 : ℝ) ^ before I i * (-1) ^ before (I.erase i) j =
      -((-1) ^ before I j * (-1) ^ before (I.erase j) i) := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [before_erase_of_gt h, ← before_erase_of_lt hi h, pow_succ]; ring
  · rw [before_erase_of_gt h, ← before_erase_of_lt hj h, pow_succ]; ring

/-- **Section 5.1**: with the coherence condition the dressed boundary has square zero on the whole
exterior algebra `⋀^•ℝ^m`. -/
theorem dressedBoundary_sq {κ : Fin m → Finset (Fin m) → ℝ} (hκ : Coherent κ) :
    dressedBoundary κ ∘ₗ dressedBoundary κ = 0 := by
  refine (Pi.basisFun ℝ (Fin m)).ExteriorAlgebra.ext fun I => ?_
  change dressedBoundary κ (dressedBoundary κ (basisWedge I)) = 0
  -- the term for the ordered pair `(i, j)`
  let f : Fin m → Fin m → ExteriorAlgebra ℝ (Fin m → ℝ) := fun i j =>
    if i = j then 0 else (((-1 : ℝ) ^ before I i * κ i I) *
      ((-1) ^ before (I.erase i) j * κ j (I.erase i))) • basisWedge ((I.erase i).erase j)
  have h1 : dressedBoundary κ (dressedBoundary κ (basisWedge I)) = ∑ i ∈ I, ∑ j ∈ I, f i j := by
    rw [dressedBoundary_basisWedge, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul, dressedBoundary_basisWedge, Finset.smul_sum]
    rw [← Finset.add_sum_erase I (f i) hi]
    simp only [f, ite_true, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm, smul_smul]
  have h2 : ∀ i ∈ I, ∀ j ∈ I, f i j = -f j i := by
    intro i hi j hj
    by_cases hij : i = j
    · simp [f, hij]
    · simp only [f, ite_eq_right hij, ite_eq_right (Ne.symm hij)]
      rw [Finset.erase_right_comm, ← neg_smul]
      congr 1
      have h3 := hκ I i hi j hj hij
      have h4 := sign_swap hi hj hij
      linear_combination (κ i I * κ j (I.erase i)) * h4 -
        ((-1) ^ before I j * (-1) ^ before (I.erase j) i) * h3
  have h3 : ∑ i ∈ I, ∑ j ∈ I, f i j = -∑ i ∈ I, ∑ j ∈ I, f i j := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj => h2 j hj i hi
  have h4 : ∀ S : ExteriorAlgebra ℝ (Fin m → ℝ), S = -S → S = 0 := fun S hS => by
    have h5 : (2 : ℝ) • S = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 hS
    exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
  rw [h1]
  exact h4 _ h3

/-! ### All factors equal to one -/

/-- The covector `e_i ↦ 1` on `ℝ^m`. -/
noncomputable def sumForm (ι : Type*) [Fintype ι] : Dual ℝ (ι → ℝ) := ∑ i, LinearMap.proj i

lemma sumForm_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    sumForm ι (Pi.single i 1) = 1 := by
  simp [sumForm]

lemma before_insert {a i : Fin m} {I : Finset (Fin m)} (h : ∀ x ∈ I, a < x) (hi : i ∈ I) :
    before (insert a I) i = before I i + 1 := by
  rw [before, before, Finset.filter_insert, ite_eq_left (h i hi), Finset.card_insert_of_notMem]
  exact fun h' => lt_irrefl _ (h a (Finset.mem_filter.1 h').1)

/-- **Section 5.1**: if all factors are `1`, then the boundary is the contraction with the covector
`e_i ↦ 1`. -/
theorem dressedBoundary_one :
    dressedBoundary (fun (_ : Fin m) _ => 1) = contract (sumForm (Fin m)) := by
  refine (Pi.basisFun ℝ (Fin m)).ExteriorAlgebra.ext fun I => ?_
  change dressedBoundary _ (basisWedge I) = contract _ (basisWedge I)
  rw [dressedBoundary_basisWedge]
  induction I using Finset.induction_on_min with
  | empty => rw [Finset.sum_empty, basisWedge_empty, contract_one]
  | insert a I ha ih =>
    have haI : a ∉ I := fun h' => lt_irrefl _ (ha a h')
    rw [basisWedge_insert ha, contract_ι_mul, sumForm_single, one_smul, ← ih,
      Finset.sum_insert haI, Finset.erase_insert haI, sub_eq_add_neg, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    congr 1
    · have h1 : before (insert a I) a = 0 := by
        rw [before, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact lt_irrefl _
        · exact (ha x hx).not_gt
      rw [h1, pow_zero, one_mul, one_smul]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have h1 : (insert a I).erase i = insert a (I.erase i) :=
        Finset.erase_insert_of_ne (fun h => haI (h ▸ hi))
      rw [h1, basisWedge_insert fun x hx => ha x (Finset.mem_of_mem_erase hx), before_insert ha hi,
        mul_smul_comm, ← neg_smul, pow_succ]
      congr 1
      ring

/-- **Section 5.1**: if all factors are `1` and `m ≥ 1`, then `x ↦ e_1 ∧ x` is a contracting
homotopy. -/
theorem dressedBoundary_homotopy (x : ExteriorAlgebra ℝ (Fin (m + 1) → ℝ)) :
    dressedBoundary (fun _ _ => 1) (ExteriorAlgebra.ι ℝ (Pi.single 0 1) * x) +
      ExteriorAlgebra.ι ℝ (Pi.single 0 1) * dressedBoundary (fun _ _ => 1) x = x := by
  rw [dressedBoundary_one]
  exact contract_homotopy _ (sumForm_single 0) x

/-- `⋀^jℝ^m` is spanned by the `e_I` with `|I| = j`. -/
lemma exteriorPower_le_span (j : ℕ) : ⋀[ℝ]^j (Fin m → ℝ) ≤
    Submodule.span ℝ {y | ∃ I : Finset (Fin m), I.card = j ∧ basisWedge I = y} := by
  intro x hx
  let b := (Pi.basisFun ℝ (Fin m)).exteriorPower j
  have h1 := Submodule.mem_map_of_mem (f := (⋀[ℝ]^j (Fin m → ℝ)).subtype) (b.mem_span ⟨x, hx⟩)
  rw [Submodule.map_span] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
  exact ⟨s.val, Set.powersetCard.card_eq s,
    ExteriorAlgebra.basis_eq_coe_basis (Pi.basisFun ℝ (Fin m)) s⟩

/-- **Section 5.1**: the dressed boundary lowers the degree by one. -/
theorem dressedBoundary_mem (κ : Fin m → Finset (Fin m) → ℝ) {j : ℕ}
    {x : ExteriorAlgebra ℝ (Fin m → ℝ)} (hx : x ∈ ⋀[ℝ]^(j + 1) (Fin m → ℝ)) :
    dressedBoundary κ x ∈ ⋀[ℝ]^j (Fin m → ℝ) := by
  have h1 := Submodule.mem_map_of_mem (f := dressedBoundary κ) (exteriorPower_le_span _ hx)
  rw [Submodule.map_span] at h1
  refine Submodule.span_le.2 ?_ h1
  rintro _ ⟨_, ⟨I, hI, rfl⟩, rfl⟩
  rw [dressedBoundary_basisWedge]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (basisWedge_mem ?_)
  rw [Finset.card_erase_of_mem hi, hI, Nat.add_sub_cancel]

/-- **Section 5.1**: if all factors are `1`, then the complex is acyclic for `m ≥ 1`. Every `x` in
`⋀^jℝ^m` with `∂x = 0` is `∂y` for a `y` in `⋀^{j+1}ℝ^m`. -/
theorem dressedBoundary_acyclic {j : ℕ} {x : ExteriorAlgebra ℝ (Fin (m + 1) → ℝ)}
    (hx : x ∈ ⋀[ℝ]^j (Fin (m + 1) → ℝ)) (h : dressedBoundary (fun _ _ => 1) x = 0) :
    ∃ y ∈ ⋀[ℝ]^(j + 1) (Fin (m + 1) → ℝ), dressedBoundary (fun _ _ => 1) y = x := by
  refine ⟨ExteriorAlgebra.ι ℝ (Pi.single 0 1) * x, ?_, ?_⟩
  · have h1 := Submodule.mul_mem_mul
      (LinearMap.mem_range_self (ExteriorAlgebra.ι ℝ) (Pi.single 0 1 : Fin (m + 1) → ℝ)) hx
    rwa [← pow_succ'] at h1
  · have h1 := dressedBoundary_homotopy x
    rwa [h, mul_zero, add_zero] at h1

end Boundary

end CompletionMachine
