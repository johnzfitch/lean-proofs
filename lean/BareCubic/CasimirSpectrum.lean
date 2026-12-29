/-
Section 13 of "Eiconal Algebras in Dimension Twenty-Six": the eigenvalues of the Casimir operator.

`L` is a semisimple Lie algebra over an algebraically closed field of characteristic zero, `W` is
a faithful finite-dimensional module, and `Ω_M` is the Casimir operator of a finite-dimensional
module `M` for the trace form of `W`. The theorems are:

* the eigenvalues of `Ω_M` are rational numbers `≥ 0` (`casimir_eigenvalue`);
* if `Ω_M` is nilpotent, then `L` acts on `M` as zero (`lie_eq_zero_of_isNilpotent`);
* `Ω_M` is diagonalizable (`casimir_isSemisimple`).

For the first two let `x₀` be a rational element of a Cartan subalgebra at which no root is zero,
and let `χ` be a weight of `M` with the largest value at `x₀`. A weight vector of `χ` is an
eigenvector of `Ω_M` with the eigenvalue `(χ, χ) + ∑ (χ, α)`, where the sum is over the roots with
`α(x₀) > 0`. All the summands are rational and `≥ 0`.

The paper uses the decomposition of modules into irreducible ones, which Mathlib does not have. The
third theorem takes its place. The nilpotent part `n` of `Ω_M` commutes with `L`. The space `End M`
is the direct sum of the generalized eigenspace of its own Casimir operator for the eigenvalue `0`,
on which `L` acts as zero, and of a space spanned by commutators with elements of `L`. The operator
`n` is orthogonal to both for the form `Tr(XY)`, so `n = 0`.
-/
import BareCubic.TraceForm
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.JordanChevalley

namespace BareCubic

open Module LieModule LieAlgebra LieAlgebra.IsKilling

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k L W : Type*} [Field k] [IsAlgClosed k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L] [IsKilling k L] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  [LieRingModule L W] [LieModule k L W] [IsFaithful k L W]

/-! ### Dual families adapted to a Cartan subalgebra -/

section Adapted

variable {H : LieSubalgebra k L} [H.IsCartanSubalgebra]

variable (W) in
/-- The number `t(α^∨, α^∨)` is a positive rational number. -/
lemma traceForm_coroot_pos (α : H.root) : ∃ q : ℚ, 0 < q ∧
    traceForm k L W (coroot (α : Weight k H L)) (coroot (α : Weight k H L)) = q := by
  have h1 : IsRat (coroot (α : Weight k H L)) := fun f hf => hf α
  obtain ⟨q, h2, h3, h4⟩ := h1.traceForm_self W
  refine ⟨q, lt_of_le_of_ne h2 fun h => ?_, h3⟩
  have h5 := root_apply_coroot (H.isNonZero_coe_root α)
  rw [h4 h.symm, ← Weight.toLinear_apply, map_zero] at h5
  exact two_ne_zero h5.symm

variable (W H) in
/-- There are dual families that consist of bases of `H` and of root vectors `e_α`, `e'_α` for the
roots `α` and `-α` with `[e_α, e'_α] = q_α α^∨`, `q_α > 0` rational. -/
theorem exists_adapted : ∃ (a a' : Fin (finrank k H) → H) (e e' : H.root → L),
    IsDual (traceForm k L W) (Sum.elim (fun j => (a j : L)) e) (Sum.elim (fun j => (a' j : L)) e') ∧
    (∀ x : H, ∑ j, traceForm k L W (a j) x • a' j = x) ∧
    (∀ α : H.root, e α ∈ rootSpace H (α : Weight k H L)) ∧
    (∀ α : H.root, e' α ∈ rootSpace H (-(α : Weight k H L) : H → k)) ∧
    ∀ α : H.root, ∃ q : ℚ, 0 < q ∧ ⁅e α, e' α⁆ = (q : k) • (coroot (α : Weight k H L) : L) := by
  classical
  let t : LinearMap.BilinForm k H := traceForm k H W
  have ht : t.Nondegenerate :=
    ⟨fun x hx => eq_zero_of_cartan (W := W) hx, fun y hy => eq_zero_of_cartan (W := W) fun x => by
      rw [traceForm_comm]; exact hy x⟩
  obtain ⟨a, a', ha⟩ := exists_isDual t ht
  have hroot : ∀ α : H.root, ∃ e f : L, e ∈ rootSpace H (α : Weight k H L) ∧
      f ∈ rootSpace H (-(α : Weight k H L) : H → k) ∧ e ≠ 0 ∧ traceForm k L W e f = 1 ∧
      ∃ q : ℚ, 0 < q ∧ ⁅e, f⁆ = (q : k) • (coroot (α : Weight k H L) : L) := fun α => by
    have hα := H.isNonZero_coe_root α
    obtain ⟨h, e, f, h1, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero hα
    have h2 := h1.h_eq_coroot hα he hf
    obtain ⟨q, hq, hq'⟩ := traceForm_coroot_pos W α
    have h3 : traceForm k L W h h = 2 * traceForm k L W e f := by
      conv_lhs => rw [← h1.lie_e_f]
      rw [traceForm_apply_lie_apply, h1.lie_e_f, ← lie_skew, h1.lie_h_f_nsmul]
      simp [two_mul]
    rw [h2, hq'] at h3
    have hq0 : (q : k) ≠ 0 := by exact_mod_cast hq.ne'
    refine ⟨e, (2 * (q : k)⁻¹) • f, he, Submodule.smul_mem _ _ hf, h1.e_ne_zero, ?_,
      2 * q⁻¹, by positivity, ?_⟩
    · rw [map_smul, smul_eq_mul]
      field_simp
      exact h3.symm
    · rw [lie_smul, h1.lie_e_f, h2]
      push_cast
      rfl
  choose e e' he he' he0 hee' hq using hroot
  refine ⟨a, a', e, e', ?_, ha.right, he, he', hq⟩
  have hleft : ∀ x, ∑ i, traceForm k L W x ((Sum.elim (fun j => (a' j : L)) e' :
      Fin (finrank k H) ⊕ H.root → L) i) • (Sum.elim (fun j => (a j : L)) e) i = x := by
    intro x
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    refine induction_cartan (H := H) (p := fun x => ∑ j, traceForm k L W x (a' j) • (a j : L) +
      ∑ α, traceForm k L W x (e' α) • e α = x) (fun x => ?_) (fun α x hx => ?_)
      (fun x y hx hy => ?_) x
    · have h1 : ∀ α : H.root, traceForm k L W x (e' α) = 0 := fun α =>
        traceForm_eq_zero (lie_cartan x) (lie_eq_smul_of_mem_rootSpace (he' α))
          (by rw [zero_add]; exact neg_ne_zero.2 (H.isNonZero_coe_root α))
      simp only [h1, zero_smul, Finset.sum_const_zero, add_zero]
      have h2 := congrArg (Subtype.val : H → L) (ha.left x)
      rw [AddSubmonoidClass.coe_finsetSum] at h2
      exact h2
    · have h1 : ∀ j, traceForm k L W x (a' j) = 0 := fun j => by
        rw [traceForm_comm]
        exact traceForm_cartan_root _ (H.isNonZero_coe_root α) hx
      simp only [h1, zero_smul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single α]
      · have h2 : x ∈ (rootSpace H (α : Weight k H L)).toSubmodule := hx
        rw [toSubmodule_rootSpace_eq_span _ (H.isNonZero_coe_root α) _ (he0 α) (he α),
          Submodule.mem_span_singleton] at h2
        obtain ⟨c, rfl⟩ := h2
        rw [map_smul, LinearMap.smul_apply, hee', smul_eq_mul, mul_one]
      · intro β _ hβ
        rw [traceForm_eq_zero (lie_eq_smul_of_mem_rootSpace hx)
          (lie_eq_smul_of_mem_rootSpace (he' β)) ?_, zero_smul]
        intro h
        rw [← sub_eq_add_neg, sub_eq_zero] at h
        exact hβ (Subtype.ext (DFunLike.coe_injective h.symm))
      · simp
    · simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
      rw [add_add_add_comm, hx, hy]
  refine ⟨hleft, fun x => ?_⟩
  rw [← sub_eq_zero]
  refine (traceForm_nondegenerate k L W).2 _ fun y => ?_
  rw [map_sub, sub_eq_zero, map_sum]
  conv_rhs => rw [← hleft y, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

end Adapted

/-! ### The highest weights -/

section Highest

variable {H : LieSubalgebra k L} [H.IsCartanSubalgebra] (M : Type*) [AddCommGroup M] [Module k M]
  [LieRingModule L M] [LieModule k L M] [FiniteDimensional k M]
  {ι : Type*} [Fintype ι] {b c : ι → L}

/-- Let `x₀` be a rational element of `H` at which no root is zero. A nonzero module has an
eigenvector of the Casimir operator with a rational eigenvalue `q ≥ 0`. If `q = 0`, then no weight
of the module has a positive value at `x₀`. -/
theorem exists_eigenvector (h : IsDual (traceForm k L W) b c) [Nontrivial M] {x₀ : H}
    (hx : IsRat x₀) (hx' : ∀ α : H.root, (α : Weight k H L) x₀ ≠ 0) :
    ∃ v : M, v ≠ 0 ∧ ∃ q : ℚ, 0 ≤ q ∧ casimir k b c M v = (q : k) • v ∧
      (q = 0 → ∀ χ : Weight k H M, ∀ p : ℚ, χ x₀ = p → p ≤ 0) := by
  classical
  -- the weight with the largest value at `x₀`
  choose ht hht using fun χ : Weight k H M => hx.weight χ
  have hne : Nonempty (Weight k H M) := by
    by_contra! contra
    simpa only [iSup_of_empty, bot_ne_top] using iSup_genWeightSpace_eq_top' k H M
  obtain ⟨χ, hχ⟩ := Finite.exists_max ht
  have hmax : ∀ f : H → k, genWeightSpace M f ≠ ⊥ → ∀ p : ℚ, f x₀ = p → p ≤ ht χ := by
    intro f hf p hp
    have h1 := hht ⟨f, hf⟩
    have h2 : (p : k) = (ht ⟨f, hf⟩ : k) := by rw [← hp, ← h1]; rfl
    have h3 : p = ht ⟨f, hf⟩ := by exact_mod_cast h2
    rw [h3]
    exact hχ _
  obtain ⟨v, hv0, hv⟩ := exists_forall_lie_eq_smul k H M χ
  have hv' : ∀ x : H, ⁅(x : L), v⁆ = χ x • v := hv
  have hvm : v ∈ genWeightSpace M (χ : H → k) := by
    refine weightSpace_le_genWeightSpace M _ ?_
    rw [mem_weightSpace]
    exact hv
  choose rt hrt using fun α : H.root => hx.weight (α : Weight k H L)
  have hrt0 : ∀ α, rt α ≠ 0 := fun α h0 => hx' α (by rw [hrt, h0, Rat.cast_zero])
  -- vectors of a root with a positive value kill `v`
  have hkill : ∀ (f : H → k) (p : ℚ), f x₀ = p → 0 < p → ∀ x ∈ rootSpace H f, ⁅x, v⁆ = 0 := by
    intro f p hf hp x hxf
    by_contra h0
    have h1 : ⁅x, v⁆ ∈ genWeightSpace M (f + (χ : H → k)) :=
      lie_mem_genWeightSpace_of_mem_genWeightSpace hxf hvm
    have h2 : genWeightSpace M (f + (χ : H → k)) ≠ ⊥ := fun h3 => h0 (by
      rw [h3] at h1
      exact (LieSubmodule.mem_bot _).1 h1)
    have h3 := hmax _ h2 (p + ht χ) (by rw [Pi.add_apply, hf, hht]; push_cast; rfl)
    linarith
  -- the values of `χ` on the coroots of these roots are `≥ 0`
  have hdom : ∀ α : H.root, ∃ n : ℤ, χ (coroot (α : Weight k H L)) = n ∧ (0 < rt α → 0 ≤ n) := by
    intro α
    have hα := H.isNonZero_coe_root α
    obtain ⟨n, hn, -⟩ := F4Rigidity.weight_string χ hα
    refine ⟨n, hn, fun hpos => ?_⟩
    by_contra! hneg
    obtain ⟨n', hn', hs⟩ := F4Rigidity.weight_string χ hα.neg
    rw [coroot_neg, ← Weight.toLinear_apply, map_neg, Weight.toLinear_apply, hn] at hn'
    have h1 : n' = -n := by exact_mod_cast hn'.symm
    have h2 := hs 1 (by push_cast; omega)
    have h3 := hmax _ h2 (ht χ + rt α) (by
      rw [Pi.sub_apply, one_smul, Weight.coe_neg, Pi.neg_apply, hht, hrt]
      push_cast
      ring)
    linarith
  choose n hn hn0 using hdom
  -- the vector dual to `χ`
  obtain ⟨xχ, hxχ⟩ := exists_dual W (χ : H →ₗ[k] k)
  have hxr : IsRat xχ := isRat_of_traceForm W fun α => ⟨n α, by
    rw [hxχ, Weight.toLinear_apply, hn]
    push_cast
    rfl⟩
  obtain ⟨r, hr0, hr, hr'⟩ := hxr.traceForm_self W
  obtain ⟨a, a', e, e', hd, haa, he, he', hq⟩ := exists_adapted W H
  choose q hq0 hq using hq
  have h1 : ∑ j, ⁅(a j : L), ⁅(a' j : L), v⁆⁆ = (r : k) • v := by
    have h2 : (r : k) = ∑ j, χ (a j) * χ (a' j) := by
      rw [← hr, hxχ]
      conv_lhs => rw [← haa xχ]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, traceForm_comm, hxχ]
      rfl
    rw [h2, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [hv', lie_smul, hv', smul_smul, mul_comm]
  have h2 : ∀ α, ⁅e α, ⁅e' α, v⁆⁆ = ((if 0 < rt α then q α * n α else 0 : ℚ) : k) • v := by
    intro α
    split_ifs with hpos
    · rw [leibniz_lie, hkill _ (rt α) (hrt α) hpos _ (he α), lie_zero, add_zero, hq, smul_lie, hv',
        hn, smul_smul]
      push_cast
      rfl
    · have h3 : 0 < - rt α := by
        have := lt_of_le_of_ne (not_lt.1 hpos) (hrt0 α)
        linarith
      rw [hkill _ (- rt α) (by rw [Pi.neg_apply, hrt]; push_cast; rfl) h3 _ (he' α), lie_zero]
      simp
  have h3 : ∀ α ∈ (Finset.univ : Finset H.root), (0 : ℚ) ≤ if 0 < rt α then q α * n α else 0 := by
    intro α _
    split_ifs with hpos
    · exact mul_nonneg (hq0 α).le (by exact_mod_cast hn0 α hpos)
    · exact le_rfl
  refine ⟨v, hv0, r + ∑ α, (if 0 < rt α then q α * n α else 0),
    add_nonneg hr0 (Finset.sum_nonneg h3), ?_, fun h0 f p hp => ?_⟩
  · rw [casimir_eq_casimir h hd, casimir_apply, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [h1, Finset.sum_congr rfl fun α _ => h2 α, ← Finset.sum_smul, ← add_smul]
    push_cast
    rfl
  · have h4 : r = 0 := by
      have := Finset.sum_nonneg h3
      linarith
    have h5 := hxχ x₀
    rw [hr' h4] at h5
    have h6 : (ht χ : k) = 0 := by
      rw [← hht, ← Weight.toLinear_apply, ← h5]
      simp
    have h7 : ht χ = 0 := by exact_mod_cast h6
    exact h7 ▸ hmax f f.genWeightSpace_ne_bot p hp

end Highest

/-! ### The theorems -/

section Main

variable {M : Type*} [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]
  [FiniteDimensional k M] {ι : Type*} [Fintype ι] {b c : ι → L}

omit [IsAlgClosed k] [CharZero k] [FiniteDimensional k L] [IsKilling k L] [FiniteDimensional k W]
  [IsFaithful k L W] [FiniteDimensional k M] in
/-- Restriction of the Casimir operator to a submodule. -/
lemma casimir_coe (N : LieSubmodule k L M) (m : N) :
    ((casimir k b c N m : N) : M) = casimir k b c M m := map_casimir N.incl m

/-- The eigenvalues of the Casimir operator are rational numbers `≥ 0`. -/
theorem casimir_eigenvalue (h : IsDual (traceForm k L W) b c) {μ : k}
    (hμ : (casimir k b c M).HasEigenvalue μ) : ∃ q : ℚ, 0 ≤ q ∧ μ = q := by
  let N : LieSubmodule k L M :=
    { (casimir k b c M).eigenspace μ with
      lie_mem := fun {x m} hm => by
        have h1 : casimir k b c M m = μ • m := Module.End.mem_eigenspace_iff.1 hm
        refine Module.End.mem_eigenspace_iff.2 ?_
        rw [← lie_casimir h (traceForm_lieInvariant k L W), h1, lie_smul] }
  have hN : Nontrivial N := Submodule.nontrivial_iff_ne_bot.2 hμ
  obtain ⟨y, hy⟩ := exists_isCartanSubalgebra_engel k L
  obtain ⟨x₀, hx, hx'⟩ := exists_regular (LieSubalgebra.engel k y)
  obtain ⟨v, hv0, q, hq, hv, -⟩ := exists_eigenvector (W := W) N h hx hx'
  refine ⟨q, hq, ?_⟩
  have h1 := congrArg Subtype.val hv
  rw [casimir_coe] at h1
  have h2 : casimir k b c M v = μ • (v : M) := Module.End.mem_eigenspace_iff.1 v.2
  rw [h2] at h1
  exact smul_left_injective k (fun h0 => hv0 (Subtype.ext h0)) h1

/-- If the Casimir operator of a module is nilpotent, then `L` acts on the module as zero. -/
theorem lie_eq_zero_of_isNilpotent (h : IsDual (traceForm k L W) b c)
    (hM : IsNilpotent (casimir k b c M)) (x : L) (m : M) : ⁅x, m⁆ = 0 := by
  rcases subsingleton_or_nontrivial M with hs | hs
  · exact Subsingleton.elim _ _
  obtain ⟨y, hy⟩ := exists_isCartanSubalgebra_engel k L
  set H := LieSubalgebra.engel k y
  obtain ⟨x₀, hx, hx'⟩ := exists_regular H
  have key : ∀ x₀ : H, IsRat x₀ → (∀ α : H.root, (α : Weight k H L) x₀ ≠ 0) →
      ∀ χ : Weight k H M, ∀ p : ℚ, χ x₀ = p → p ≤ 0 := by
    intro x₀ hx hx'
    obtain ⟨v, hv0, q, -, hv, h0⟩ := exists_eigenvector (W := W) M h hx hx'
    refine h0 ?_
    obtain ⟨n, hn⟩ := hM
    have h1 : ∀ n : ℕ, (casimir k b c M ^ n) v = (q : k) ^ n • v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, pow_succ]
    have h2 := h1 n
    rw [hn, LinearMap.zero_apply] at h2
    have h3 := (smul_eq_zero.1 h2.symm).resolve_right hv0
    have h4 : (q : k) = 0 := eq_zero_of_pow_eq_zero h3
    exact_mod_cast h4
  -- all weights vanish at `x₀`
  have h0 : ∀ χ : Weight k H M, χ x₀ = 0 := fun χ => by
    obtain ⟨p, hp⟩ := hx.weight χ
    have h1 := key x₀ hx hx' χ p hp
    have h2 := key (-x₀) (fun f hf => by
        obtain ⟨q, hq⟩ := hx f hf
        exact ⟨-q, by rw [map_neg, hq]; push_cast; rfl⟩)
      (fun α h2 => hx' α (by
        rw [← Weight.toLinear_apply, map_neg, neg_eq_zero] at h2
        exact h2)) χ (-p) (by
        rw [← Weight.toLinear_apply, map_neg, Weight.toLinear_apply, hp]
        push_cast
        rfl)
    have h3 : p = 0 := by linarith
    rw [hp, h3, Rat.cast_zero]
  -- so the root spaces act as zero
  have hroot : ∀ α : H.root, ∀ x ∈ rootSpace H (α : Weight k H L), ∀ m : M, ⁅x, m⁆ = 0 := by
    intro α x hxα m
    have hm : m ∈ (⨆ χ : Weight k H M, genWeightSpace M χ : LieSubmodule k H M).toSubmodule := by
      rw [iSup_genWeightSpace_eq_top' k H M]
      trivial
    rw [LieSubmodule.iSup_toSubmodule] at hm
    refine Submodule.iSup_induction _ (motive := fun m => ⁅x, m⁆ = 0) hm (fun χ m hm => ?_)
      (lie_zero x) fun m m' h1 h2 => by rw [lie_add, h1, h2, add_zero]
    have h1 : ⁅x, m⁆ ∈ genWeightSpace M (α + χ : H → k) :=
      lie_mem_genWeightSpace_of_mem_genWeightSpace hxα hm
    by_contra h2
    have h3 : genWeightSpace M (α + χ : H → k) ≠ ⊥ := fun h3 => h2 (by
      rw [h3] at h1
      exact (LieSubmodule.mem_bot _).1 h1)
    have h4 := h0 ⟨_, h3⟩
    have h5 : (α : Weight k H L) x₀ + χ x₀ = 0 := h4
    rw [h0, add_zero] at h5
    exact hx' α h5
  -- and so do the coroots
  have hcoroot : ∀ z : H, ∀ m : M, ⁅(z : L), m⁆ = 0 := by
    intro z m
    have h1 : z ∈ Submodule.span k (Set.range (rootSystem H).coroot) := by
      rw [RootPairing.IsRootSystem.span_coroot_eq_top]
      trivial
    refine Submodule.span_induction (p := fun (z : H) _ => ⁅(z : L), m⁆ = 0) ?_ ?_ ?_ ?_ h1
    · rintro _ ⟨α, rfl⟩
      have hα := H.isNonZero_coe_root α
      obtain ⟨h, e, f, h1, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero hα
      have h2 := h1.h_eq_coroot hα he hf
      rw [rootSystem_coroot_apply, ← h2, ← h1.lie_e_f, lie_lie, hroot α e he, sub_eq_zero,
        hroot α e he, lie_zero]
    · exact zero_lie m
    · intro u w _ _ hu hw
      change ⁅(u : L) + (w : L), m⁆ = 0
      rw [add_lie, hu, hw, add_zero]
    · intro r u _ hu
      change ⁅r • (u : L), m⁆ = 0
      rw [smul_lie, hu, smul_zero]
  refine induction_cartan (H := H) (p := fun x => ⁅x, m⁆ = 0) (fun z => hcoroot z m)
    (fun α x hxα => hroot α x hxα m) (fun u w hu hw => ?_) x
  rw [add_lie, hu, hw, add_zero]

omit [IsAlgClosed k] [CharZero k] in
/-- An operator that is orthogonal to all operators for the form `Tr(XY)` is zero. -/
lemma eq_zero_of_trace {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {n : Module.End k V} (hn : ∀ Z, LinearMap.trace k V (n * Z) = 0) : n = 0 := by
  refine LinearMap.ext fun v => (Module.forall_dual_apply_eq_zero_iff k (n v)).1 fun f => ?_
  have h1 := hn (f.smulRight v)
  have h2 : n * f.smulRight v = f.smulRight (n v) := LinearMap.ext fun w => by
    simp only [Module.End.mul_apply, LinearMap.smulRight_apply, map_smul]
  rwa [h2, LinearMap.trace_smulRight] at h1

/-- The Casimir operator of a finite-dimensional module is diagonalizable. -/
theorem casimir_isSemisimple (h : IsDual (traceForm k L W) b c) :
    (casimir k b c M).IsSemisimple := by
  have hi := traceForm_lieInvariant k L W
  obtain ⟨n, hn, s, hs, hnil, hss, hΩ⟩ := (casimir k b c M).exists_isNilpotent_isSemisimple
  suffices h0 : n = 0 by rwa [hΩ, h0, zero_add]
  have hcomm : ∀ A : Module.End k M, (∀ x : L, ∀ m, A ⁅x, m⁆ = ⁅x, A m⁆) → Commute n A :=
    fun A hA => (Algebra.commute_of_mem_adjoin_singleton_of_commute hn
      (commute_casimir hA)).symm
  have hnL : ∀ x : L, Commute n (toEnd k L M x) := fun x =>
    (Algebra.commute_of_mem_adjoin_singleton_of_commute hn
      (LinearMap.ext fun m => lie_casimir h hi x m)).symm
  -- `n` is orthogonal to the commutators
  have hbr : ∀ (x : L) (B : Module.End k M), LinearMap.trace k M (n * ⁅x, B⁆) = 0 := by
    intro x B
    have h1 : (⁅x, B⁆ : Module.End k M) = toEnd k L M x * B - B * toEnd k L M x :=
      LinearMap.ext fun m => rfl
    rw [h1, mul_sub, map_sub, ← mul_assoc, (hnL x).eq, mul_assoc, LinearMap.trace_mul_comm,
      mul_assoc, sub_self]
  obtain ⟨N, hN, hN1⟩ := ((casimir k b c (Module.End k M)).eventually_isCompl_ker_pow_range_pow.and
    (Filter.eventually_ge_atTop 1)).exists
  have hpow : ∀ (N : ℕ) (x : L) (A : Module.End k M),
      ⁅x, (casimir k b c (Module.End k M) ^ N) A⁆ =
        (casimir k b c (Module.End k M) ^ N) ⁅x, A⁆ := by
    intro N x A
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, lie_casimir h hi, ih]
  let E₀ : LieSubmodule k L (Module.End k M) :=
    { LinearMap.ker (casimir k b c (Module.End k M) ^ N) with
      lie_mem := fun {x A} hA => by
        have h1 : (casimir k b c (Module.End k M) ^ N) A = 0 := hA
        change (casimir k b c (Module.End k M) ^ N) ⁅x, A⁆ = 0
        rw [← hpow, h1, lie_zero] }
  have hE₀ : ∀ (x : L) (A : E₀), ⁅x, A⁆ = 0 := lie_eq_zero_of_isNilpotent h ⟨N, by
    refine LinearMap.ext fun A => Subtype.ext ?_
    have h1 : ∀ m : ℕ, (((casimir k b c E₀ ^ m) A : E₀) : Module.End k M) =
        (casimir k b c (Module.End k M) ^ m) A := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
          casimir_coe, ih]
    rw [h1]
    exact A.2⟩
  refine eq_zero_of_trace fun Z => ?_
  have hZ : Z ∈ LinearMap.ker (casimir k b c (Module.End k M) ^ N) ⊔
      LinearMap.range (casimir k b c (Module.End k M) ^ N) := by
    rw [hN.sup_eq_top]
    trivial
  obtain ⟨A, hA, B, ⟨C, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hZ
  have h1 : LinearMap.trace k M (n * A) = 0 := by
    have h2 : ∀ x : L, ∀ m, A ⁅x, m⁆ = ⁅x, A m⁆ := fun x m => by
      have h3 := LinearMap.congr_fun (congrArg Subtype.val (hE₀ x ⟨A, hA⟩)) m
      have h4 : ⁅x, A m⁆ - A ⁅x, m⁆ = 0 := h3
      exact (sub_eq_zero.1 h4).symm
    exact (LinearMap.isNilpotent_trace_of_isNilpotent
      ((hcomm A h2).isNilpotent_mul_right hnil)).eq_zero
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  rw [mul_add, map_add, h1, zero_add, pow_succ', Module.End.mul_apply, casimir_apply,
    Finset.mul_sum, map_sum]
  exact Finset.sum_eq_zero fun i _ => hbr _ _

/-- The module is spanned by the eigenvectors of the Casimir operator, and the eigenvalues are
rational. -/
theorem iSup_eigenspace (h : IsDual (traceForm k L W) b c) :
    ⨆ q : ℚ, (casimir k b c M).eigenspace (q : k) = ⊤ := by
  rw [eq_top_iff, ← (casimir_isSemisimple h).iSup_eigenspace_eq_top]
  refine iSup_le fun μ => ?_
  by_cases hμ : (casimir k b c M).HasEigenvalue μ
  · obtain ⟨q, -, rfl⟩ := casimir_eigenvalue h hμ
    exact le_iSup (fun q : ℚ => (casimir k b c M).eigenspace (q : k)) q
  · have h1 : (casimir k b c M).eigenspace μ = ⊥ := by
      by_contra h2
      exact hμ h2
    rw [h1]
    exact bot_le

end Main

end BareCubic
