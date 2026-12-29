/-
Section 13 of "Eiconal Algebras in Dimension Twenty-Six": the trace form of a faithful module.

`L` is a semisimple Lie algebra over an algebraically closed field `k` of characteristic zero, `W` a
faithful finite-dimensional module and `t(x, y) = Tr_W(x y)`. The form `t` is nondegenerate. An
element `x` of a Cartan subalgebra `H` is called rational (`IsRat`) if every linear form on `H` with
rational values on the coroots has a rational value at `x`. For a rational `x` the number `t(x, x)`
is a rational number `≥ 0`, and it is `0` only for `x = 0`. If the numbers `t(x, α^∨)` are rational,
then `x` is rational. The field `k` has no order, so positivity is stated in `ℚ`.
-/
import BareCubic.Casimir
import F4Rigidity.ModuleWeights

namespace BareCubic

open Module LieModule LieAlgebra LieAlgebra.IsKilling

attribute [local instance 100] LieRing.ofAssociativeRing

section Nondegenerate

variable {k L W : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L] [IsKilling k L] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  [LieRingModule L W] [LieModule k L W] [IsFaithful k L W]

variable (k L W) in
/-- The trace form of a faithful module of a semisimple Lie algebra is nondegenerate. -/
theorem traceForm_nondegenerate : (traceForm k L W).Nondegenerate := by
  set R := InvariantForm.orthogonal (traceForm k L W) (traceForm_lieInvariant k L W) ⊤ with hR
  have hmem : ∀ x ∈ R, ∀ y, traceForm k L W y x = 0 := fun x hx y =>
    (InvariantForm.mem_orthogonal _ _ _ _).1 hx y trivial
  have h0 : traceForm k R W = 0 := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    exact hmem y hy x
  have h1 := isNilpotent_derivedSeries_of_traceForm_eq_zero (R := k) h0
  have h2 : LieRing.IsNilpotent (derivedSeries k R 1) := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := k)]
    intro x
    have h3 := (LieModule.isNilpotent_iff_forall' (R := k)).1 h1 x
    have h4 : _root_.IsNilpotent (toEnd k L W ((x : R) : L)) := h3
    have h5 : _root_.IsNilpotent (LieAlgebra.ad k L ((x : R) : L)) := by
      obtain ⟨n, hn⟩ := LieAlgebra.ad_nilpotent_of_nilpotent h4 (R := k)
      refine ⟨n, LinearMap.ext fun y => IsFaithful.injective_toEnd (R := k) (M := W) ?_⟩
      have h6 : ∀ m : ℕ, toEnd k L W ((LieAlgebra.ad k L ((x : R) : L) ^ m) y) =
          (LieAlgebra.ad k (Module.End k W) (toEnd k L W ((x : R) : L)) ^ m)
            (toEnd k L W y) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
          exact LieHom.map_lie _ _ _
      rw [h6, hn]
      simp
    have h7 := LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad (R : LieSubalgebra k L)
      (x := (x : R)) h5
    exact LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad
      (derivedSeries k R 1 : LieSubalgebra k R) (x := x) h7
  have h3 : IsSolvable R := by
    obtain ⟨m, hm⟩ := IsSolvable.solvable k (derivedSeries k R 1)
    rw [LieIdeal.derivedSeries_eq_bot_iff] at hm
    refine IsSolvable.mk (R := k) (k := m + 1) ?_
    rw [derivedSeries_def, derivedSeriesOfIdeal_add]
    exact hm
  have h4 : R = ⊥ := by
    have h5 := (LieIdeal.solvable_iff_le_radical k L R).1 h3
    rwa [HasTrivialRadical.radical_eq_bot, le_bot_iff] at h5
  have h5 : ∀ x, (∀ y, traceForm k L W x y = 0) → x = 0 := fun x hx => by
    have h6 : x ∈ R := (InvariantForm.mem_orthogonal _ _ _ _).2 fun y _ => by
      rw [traceForm_comm]
      exact hx y
    rwa [h4, LieSubmodule.mem_bot] at h6
  exact ⟨h5, fun y hy => h5 y fun x => by rw [traceForm_comm]; exact hy x⟩

end Nondegenerate

/-! ### The Cartan subalgebra -/

section Cartan

variable {k L W : Type*} [Field k] [IsAlgClosed k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L] [IsKilling k L] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  [LieRingModule L W] [LieModule k L W] {H : LieSubalgebra k L} [H.IsCartanSubalgebra]

omit [IsAlgClosed k] [CharZero k] [FiniteDimensional k L] [IsKilling k L] [FiniteDimensional k W]
  [H.IsCartanSubalgebra] in
/-- Eigenvectors of `H` in `L` with eigenvalues `α` and `β`, `α + β ≠ 0`, are orthogonal. -/
lemma traceForm_eq_zero {α β : H → k} {x y : L} (hx : ∀ h : H, ⁅(h : L), x⁆ = α h • x)
    (hy : ∀ h : H, ⁅(h : L), y⁆ = β h • y) (hab : α + β ≠ 0) : traceForm k L W x y = 0 := by
  obtain ⟨h, hh⟩ := Function.ne_iff.1 hab
  have h1 := traceForm_lieInvariant k L W h x y
  rw [hx, hy, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h1
  have h2 : (α + β) h * traceForm k L W x y = 0 := by
    rw [Pi.add_apply]
    linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left hh

omit [IsAlgClosed k] [CharZero k] in
lemma lie_cartan (x h : H) : ⁅(h : L), (x : L)⁆ = (0 : H → k) h • (x : L) := by
  have h1 : ⁅h, x⁆ = 0 := trivial_lie_zero H H h x
  rw [Pi.zero_apply, zero_smul]
  exact congrArg Subtype.val h1

omit [CharZero k] [IsKilling k L] in
/-- The algebra `L` is spanned by `H` and the root spaces. -/
lemma induction_cartan {p : L → Prop} (hH : ∀ x : H, p x)
    (hr : ∀ α : H.root, ∀ x ∈ rootSpace H (α : Weight k H L), p x)
    (ha : ∀ x y, p x → p y → p (x + y)) (x : L) : p x := by
  have h1 : x ∈ (H.toLieSubmodule ⊔ ⨆ α : Weight k H L, ⨆ (_ : α.IsNonZero), rootSpace H α :
      LieSubmodule k H L).toSubmodule := by
    rw [cartan_sup_iSup_rootSpace_eq_top]
    trivial
  rw [LieSubmodule.sup_toSubmodule] at h1
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 h1
  refine ha _ _ (hH ⟨y, hy⟩) ?_
  rw [LieSubmodule.iSup_toSubmodule] at hz
  refine Submodule.iSup_induction _ (motive := p) hz (fun α w hw => ?_) (by simpa using hH 0) ha
  by_cases hα : α.IsNonZero
  · rw [iSup_pos hα] at hw
    exact hr ⟨α, by simpa using hα⟩ w hw
  · rw [iSup_neg hα] at hw
    replace hw : w = 0 := hw
    rw [hw]
    simpa using hH 0

omit [FiniteDimensional k W] in
/-- The space `H` is orthogonal to the root spaces. -/
lemma traceForm_cartan_root (x : H) {α : Weight k H L} (hα : α.IsNonZero) {y : L}
    (hy : y ∈ rootSpace H α) : traceForm k L W x y = 0 :=
  traceForm_eq_zero (lie_cartan x) (lie_eq_smul_of_mem_rootSpace hy)
    (by rw [zero_add]; exact hα)

variable [IsFaithful k L W]

/-- The trace form of `W` is nondegenerate on the Cartan subalgebra. -/
lemma eq_zero_of_cartan {x : H} (hx : ∀ y : H, traceForm k L W x y = 0) : x = 0 := by
  refine Subtype.ext ((traceForm_nondegenerate k L W).1 _ fun y => ?_)
  refine induction_cartan (H := H) (p := fun y => traceForm k L W x y = 0) hx
    (fun α y hy => traceForm_cartan_root x (H.isNonZero_coe_root α) hy) (fun y z h1 h2 => ?_) y
  rw [map_add, h1, h2, add_zero]

/-- An element of `H` is rational if every linear form on `H` with rational values on the coroots
has a rational value at it. -/
def IsRat (x : H) : Prop :=
  ∀ f : H →ₗ[k] k, (∀ α : H.root, ∃ q : ℚ, f (coroot (α : Weight k H L)) = q) → ∃ q : ℚ, f x = q

omit [IsFaithful k L W] [FiniteDimensional k L] [IsKilling k L] in
/-- The trace form on `H` as a sum over the weights of `W`. -/
lemma traceForm_cartan (x y : H) : traceForm k L W x y =
    ∑ χ : Weight k H W, finrank k (genWeightSpace W χ) • (χ x * χ y) :=
  traceForm_eq_sum_finrank_nsmul_mul k H W x y

omit [IsAlgClosed k] [CharZero k] [IsKilling k L] [FiniteDimensional k L] [FiniteDimensional k W]
  [IsFaithful k L W] [H.IsCartanSubalgebra] in
lemma coe_smul_traceForm (c : k) (x : H) (y : L) :
    traceForm k L W ((c • x : H) : L) y = c * traceForm k L W x y := by
  change traceForm k L W (c • (x : L)) y = _
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

variable (W) in
/-- If the numbers `t(x, α^∨)` are rational, then `x` is rational. For a proof write `x` as a
combination of coroots with coefficients in `k`, and apply a `ℚ`-linear projection `k → ℚ` to the
coefficients. The result has the same products with the coroots, so it is `x`. -/
theorem isRat_of_traceForm {x : H} (hx : ∀ α : H.root, ∃ q : ℚ,
    traceForm k L W x (coroot (α : Weight k H L)) = q) : IsRat x := by
  classical
  have h1 : x ∈ Submodule.span k (Set.range (rootSystem H).coroot) := by
    rw [RootPairing.IsRootSystem.span_coroot_eq_top]
    trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 h1
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ k).injective)
  have hφ' : ∀ q : ℚ, φ (q : k) = q := fun q => LinearMap.congr_fun hφ q
  have hmul : ∀ (c : k) (q : ℚ), φ (c * q) = φ c * q := fun c q => by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hrat : ∀ α β : H.root, ∃ q : ℚ, traceForm k L W (coroot (α : Weight k H L))
      (coroot (β : Weight k H L)) = q := fun α β => by
    have h2 : ∀ (α : H.root) (χ : Weight k H W), ∃ n : ℤ, χ (coroot (α : Weight k H L)) = n :=
      fun α χ => (F4Rigidity.weight_string χ (H.isNonZero_coe_root α)).imp fun n hn => hn.1
    choose n hn using h2
    refine ⟨∑ χ : Weight k H W, (finrank k (genWeightSpace W χ) : ℚ) * ((n α χ : ℚ) * n β χ), ?_⟩
    rw [traceForm_cartan]
    push_cast
    exact Finset.sum_congr rfl fun χ _ => by rw [hn, hn, nsmul_eq_mul]
  choose g hg using hrat
  set x' : H := ∑ α, (φ (a α) : k) • (rootSystem H).coroot α with hx'
  have h3 : ∀ β : H.root, traceForm k L W x' (coroot (β : Weight k H L)) =
      traceForm k L W x (coroot (β : Weight k H L)) := fun β => by
    obtain ⟨q, hq⟩ := hx β
    have h4 : (q : k) = ∑ α, a α * g α β := by
      rw [← hq, ← ha]
      simp only [AddSubmonoidClass.coe_finsetSum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← hg, coe_smul_traceForm]
      rfl
    have h5 : q = ∑ α, φ (a α) * g α β := by
      rw [← hφ' q, h4, map_sum]
      exact Finset.sum_congr rfl fun α _ => hmul _ _
    rw [hq, h5, hx']
    simp only [AddSubmonoidClass.coe_finsetSum, map_sum, LinearMap.sum_apply]
    push_cast
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← hg]
    exact coe_smul_traceForm _ _ _
  have h4 : x' - x = 0 := by
    refine eq_zero_of_cartan (W := W) fun y => ?_
    have h5 : ((traceForm k L W ((x' - x : H) : L)).comp H.toSubmodule.subtype) = 0 := by
      refine LinearMap.ext_on
        (RootPairing.IsRootSystem.span_coroot_eq_top (P := rootSystem H)) ?_
      rintro _ ⟨β, rfl⟩
      have h6 := h3 β
      rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub] at h6
      exact h6
    exact LinearMap.congr_fun h5 y
  intro f hf
  choose q hq using hf
  refine ⟨∑ α, φ (a α) * q α, ?_⟩
  rw [← sub_eq_zero.1 h4, hx', map_sum]
  push_cast
  exact Finset.sum_congr rfl fun α _ => by rw [map_smul, smul_eq_mul, ← hq]; rfl

/-- The values of a weight on the coroots are integers. -/
lemma weight_coroot {M : Type*} [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]
    [FiniteDimensional k M] (χ : Weight k H M) (α : H.root) :
    ∃ q : ℚ, (χ : H →ₗ[k] k) (coroot (α : Weight k H L)) = q := by
  obtain ⟨n, hn, -⟩ := F4Rigidity.weight_string χ (H.isNonZero_coe_root α)
  exact ⟨n, by rw [Weight.toLinear_apply, hn]; push_cast; rfl⟩

/-- A weight has rational values at the rational elements. -/
lemma IsRat.weight {x : H} (hx : IsRat x) {M : Type*} [AddCommGroup M] [Module k M]
    [LieRingModule L M] [LieModule k L M] [FiniteDimensional k M] (χ : Weight k H M) :
    ∃ q : ℚ, χ x = q := hx (χ : H →ₗ[k] k) (weight_coroot χ)

variable (W) in
/-- For a rational `x` the number `t(x, x)` is rational and `≥ 0`, and it is `0` only for
`x = 0`. -/
theorem IsRat.traceForm_self {x : H} (hx : IsRat x) :
    ∃ q : ℚ, 0 ≤ q ∧ traceForm k L W x x = q ∧ (q = 0 → x = 0) := by
  have h1 := fun χ : Weight k H W => hx.weight χ
  choose q hq using h1
  have h2 : ∀ χ ∈ (Finset.univ : Finset (Weight k H W)),
      0 ≤ (finrank k (genWeightSpace W χ) : ℚ) * (q χ * q χ) :=
    fun χ _ => mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)
  refine ⟨∑ χ : Weight k H W, (finrank k (genWeightSpace W χ) : ℚ) * (q χ * q χ),
    Finset.sum_nonneg h2, ?_, fun h0 => ?_⟩
  · rw [traceForm_cartan]
    push_cast
    exact Finset.sum_congr rfl fun χ _ => by rw [hq, nsmul_eq_mul]
  · refine eq_zero_of_cartan (W := W) fun y => ?_
    rw [traceForm_cartan]
    refine Finset.sum_eq_zero fun χ hχ => ?_
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 h0 χ hχ
    rw [mul_eq_zero, mul_self_eq_zero] at h3
    have h4 : finrank k (genWeightSpace W χ) ≠ 0 :=
      (zero_lt_finrank_genWeightSpace χ.genWeightSpace_ne_bot).ne'
    rw [hq, h3.resolve_left (by exact_mod_cast h4)]
    simp

variable (W) in
/-- Every linear form on `H` is `t(x, ·)` for an `x` in `H`. -/
lemma exists_dual (f : H →ₗ[k] k) : ∃ x : H, ∀ y : H, traceForm k L W x y = f y := by
  let t : LinearMap.BilinForm k H := traceForm k H W
  have ht : t.Nondegenerate :=
    ⟨fun x hx => eq_zero_of_cartan (W := W) hx, fun y hy => eq_zero_of_cartan (W := W) fun x => by
      rw [traceForm_comm]; exact hy x⟩
  exact ⟨(t.toDual ht).symm f, fun y =>
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := ht) f y⟩

variable (H) in
/-- There is a rational element of `H` at which no root is zero. -/
theorem exists_regular : ∃ x : H, IsRat x ∧ ∀ α : H.root, (α : Weight k H L) x ≠ 0 := by
  classical
  have h1 : ∀ α β : H.root, ∃ q : ℚ, (β.1 : H →ₗ[k] k) (coroot (α : Weight k H L)) = q :=
    fun α β => weight_coroot (β : Weight k H L) α
  choose g hg using h1
  obtain ⟨a, ha⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun β : H.root => ∑ α, (g α β) • (LinearMap.proj α : (H.root → ℚ) →ₗ[ℚ] ℚ)) fun β => by
      refine ⟨Pi.single β 1, ?_⟩
      have h2 : (g β β : k) = 2 := by
        rw [← hg, Weight.toLinear_apply, root_apply_coroot (H.isNonZero_coe_root β)]
      have h3 : g β β = 2 := by exact_mod_cast h2
      simp [Finset.sum_apply, Pi.single_apply, h3]
  refine ⟨∑ α, (a α : k) • coroot (α : Weight k H L), fun f hf => ?_, fun β hβ => ha β ?_⟩
  · choose q hq using hf
    refine ⟨∑ α, a α * q α, ?_⟩
    rw [map_sum]
    push_cast
    exact Finset.sum_congr rfl fun α _ => by rw [map_smul, smul_eq_mul, ← hq]
  · have h2 : (β.1 : H →ₗ[k] k) (∑ α, (a α : k) • coroot (α : Weight k H L)) = 0 := hβ
    rw [map_sum] at h2
    have h3 : ((∑ α, a α * g α β : ℚ) : k) = 0 := by
      push_cast
      rw [← h2]
      exact Finset.sum_congr rfl fun α _ => by rw [map_smul, smul_eq_mul, ← hg]
    have h4 : (∑ α, a α * g α β : ℚ) = 0 := by exact_mod_cast h3
    simpa [LinearMap.sum_apply, mul_comm] using h4

end Cartan

end BareCubic
