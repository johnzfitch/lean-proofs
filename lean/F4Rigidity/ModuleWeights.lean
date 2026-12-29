/-
Modules of dimension at most 26 of a Lie algebra of type `F₄`, used in the proofs of Lemma 11.1,
Corollary 11.8 and Remark 11.1 of "Eiconal Algebras in Dimension Twenty-Six".

`L` is a semisimple Lie algebra over an algebraically closed field of characteristic zero with a
Cartan subalgebra `H`, and `M` is a finite-dimensional module. The first part has two facts: the
dimension of `L` is the rank plus the number of roots, and the weights of `M` are closed under root
strings. In the second part the root system has the coordinates of `F₄`. If `dim M ≤ 26` and the
action is not trivial, then the weights of `M` are the 24 short roots and possibly `0`. The weight
`e₁` is then the highest one, and two irreducible modules of this kind are isomorphic.
-/
import F4Rigidity.HighestWeight
import F4Rigidity.StringSets
import F4Rigidity.TypeF4
import Mathlib.Algebra.Lie.Weights.IsSimple

namespace F4Rigidity

open Module LieAlgebra LieModule Finset LieAlgebra.IsKilling

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k L : Type*} [Field k] [IsAlgClosed k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L]

/-! ### The Cartan decomposition -/

section General

variable (H : LieSubalgebra k L) [H.IsCartanSubalgebra] (M : Type*) [AddCommGroup M] [Module k M]
  [LieRingModule L M] [LieModule k L M] [FiniteDimensional k M]

omit [CharZero k] [FiniteDimensional k L] in
/-- The dimension of a module is the sum of the dimensions of the weight spaces. -/
lemma finrank_eq_sum : finrank k M = ∑ χ : Weight k H M, finrank k (genWeightSpace M χ) := by
  classical
  have h1 : iSupIndep fun χ : Weight k H M => (genWeightSpace M χ).toSubmodule :=
    LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace' k H M)
  have h2 : ⨆ χ : Weight k H M, (genWeightSpace M χ).toSubmodule = ⊤ := by
    rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top' k H M,
      LieSubmodule.top_toSubmodule]
  have h3 := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨h1, h2⟩
  have h4 := (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun χ : Weight k H M =>
    (genWeightSpace M χ).toSubmodule) h3).finrank_eq
  rw [← h4, finrank_directSum]
  rfl

/-- The dimension of a semisimple Lie algebra is the rank plus the number of roots. -/
theorem finrank_eq_rank_add_card [IsKilling k L] [Nontrivial L] :
    finrank k L = finrank k H + Nat.card H.root := by
  classical
  have hH : Nontrivial H := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨y, hy⟩ := exists_ne (0 : L)
    have h1 : y ∈ H.normalizer := (LieSubalgebra.mem_normalizer_iff H y).2 fun x hx => by
      have h2 : (⟨x, hx⟩ : H) = 0 := Subsingleton.elim _ _
      have h3 : x = 0 := congrArg Subtype.val h2
      rw [h3, lie_zero]
      exact H.zero_mem
    rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at h1
    exact hy (congrArg Subtype.val (Subsingleton.elim (⟨y, h1⟩ : H) 0))
  rw [finrank_eq_sum H L, ← sum_filter_add_sum_filter_not univ fun χ : Weight k H L => χ.IsZero]
  congr 1
  · have h1 : (univ.filter fun χ : Weight k H L => χ.IsZero) = {0} := by
      ext χ
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => DFunLike.coe_injective h, fun h => h ▸ rfl⟩
    rw [h1, sum_singleton]
    change finrank k (rootSpace H (0 : H → k)) = _
    rw [rootSpace_zero_eq]
    rfl
  · rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have h1 : H.root = univ.filter fun χ : Weight k H L => ¬ χ.IsZero := by
      ext χ; simp
    rw [← h1, sum_congr rfl fun χ hχ => finrank_rootSpace_eq_one χ (by simpa using hχ)]
    simp

variable {H M}

/-- Root strings: for a weight `χ` of `M` and a root `α` the number `n = χ(α^∨)` is an integer, and
`χ - i α` is a weight for `0 ≤ i ≤ n`. -/
theorem weight_string [IsKilling k L] (χ : Weight k H M) {α : Weight k H L} (hα : α.IsNonZero) :
    ∃ n : ℤ, χ (coroot α) = n ∧
      ∀ i : ℕ, (i : ℤ) ≤ n → genWeightSpace M ((χ : H → k) - i • (α : H → k)) ≠ ⊥ := by
  obtain ⟨m, hm0, hm⟩ := exists_forall_lie_eq_smul k H M χ
  obtain ⟨h, e, f, ht, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero hα
  have hh : h = coroot α := ht.h_eq_coroot hα he hf
  have hhm : ⁅h, m⁆ = χ (coroot α) • m := by rw [hh]; exact hm (coroot α)
  have hmem : m ∈ genWeightSpace M (χ : H → k) := by
    refine weightSpace_le_genWeightSpace M _ ?_
    rw [mem_weightSpace]
    exact hm
  have hmem' := fun j => toEnd_pow_apply_mem he hmem j
  have h0 : (α : H → k) ≠ 0 := hα
  obtain ⟨N, -, hN⟩ := exists_genWeightSpace_smul_add_eq_bot M (α : H → k) (χ : H → k) h0
  have hN' : (toEnd k L M e ^ N) m = 0 := by
    have := hmem' N
    rwa [hN, LieSubmodule.mem_bot] at this
  obtain ⟨j, hj, hj'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun j => (toEnd k L M e ^ j) m = 0) (by simpa using hm0) ⟨N, hN'⟩
  have P : ht.HasPrimitiveVectorWith ((toEnd k L M e ^ j) m) (χ (coroot α) + 2 * j) :=
    { ne_zero := hj
      lie_h := ht.lie_h_pow_toEnd_e hhm j
      lie_e := by rwa [IsSl2Triple.lie_e_pow_toEnd_e] }
  obtain ⟨p, hp⟩ := P.exists_nat
  refine ⟨p - 2 * j, by push_cast; rw [← hp]; ring, fun i hi hbot => ?_⟩
  have h1 := P.pow_toEnd_f_ne_zero_of_eq_nat hp (i := i + j) (by omega)
  have h2 := toEnd_pow_apply_mem hf (hmem' j) (i + j)
  have h3 : (i + j) • (-(α : H → k)) + (j • (α : H → k) + (χ : H → k)) =
      (χ : H → k) - i • (α : H → k) := by
    rw [smul_neg, add_smul]; abel
  rw [h3, hbot, LieSubmodule.mem_bot] at h2
  exact h1 h2

end General

/-! ### Coordinates of weights -/

section Coordinates

variable [IsKilling k L] {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
  {X : H.root → Fin 4 → ℤ} (hX : HasF4Coordinates (rootSystem H) X)
  {s : Fin 4 → H.root} (hs : ∀ i, X (s i) = fun j => if j = i then 2 else 0)

include hX hs

/-- A linear form on `H` is determined by its values on the coroots of `e₁, …, e₄`. -/
lemma eq_of_frame {f g : H →ₗ[k] k} (h : ∀ i, f (coroot (s i)) = g (coroot (s i))) : f = g := by
  refine LinearMap.ext_on (RootPairing.IsRootSystem.span_coroot_eq_top (P := rootSystem H)) ?_
  rintro _ ⟨a, rfl⟩
  have h1 := hX.four_coroot hs a
  have h2 : ∀ f : H →ₗ[k] k, (4 : ℤ) • f ((rootSystem H).coroot a) =
      ∑ i, dualVec (X a) i • f (coroot (s i)) := fun f => by
    rw [← map_zsmul, h1, map_sum]
    exact sum_congr rfl fun i _ => map_zsmul _ _ _
  have h3 : (4 : ℤ) • f ((rootSystem H).coroot a) = (4 : ℤ) • g ((rootSystem H).coroot a) := by
    rw [h2, h2]
    exact sum_congr rfl fun i _ => by rw [h i]
  rw [zsmul_eq_mul, zsmul_eq_mul] at h3
  exact mul_left_cancel₀ (by norm_num) h3

omit [IsAlgClosed k] [CharZero k] [IsKilling k L] in
omit hs in
omit hX in
lemma root_isNonZero (a : H.root) : (a : Weight k H L).IsNonZero := H.isNonZero_coe_root a

/-- The value of a root on the coroot of `e_i` is the coordinate `i`. -/
lemma root_frame (a : H.root) (i : Fin 4) :
    (a : Weight k H L) (coroot (s i : Weight k H L)) = (X a i : k) := by
  have h := hX.pairing_frame hs a i
  have h1 := (rootSystem H).algebraMap_pairingIn ℤ a (s i)
  rw [h, eq_intCast] at h1
  exact h1.symm

variable {M : Type*} [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]
  [FiniteDimensional k M]

omit hX hs in
lemma exists_coords (s : Fin 4 → H.root) (χ : Weight k H M) :
    ∃ v : Fin 4 → ℤ, ∀ i, χ (coroot (s i : Weight k H L)) = (v i : k) :=
  ⟨fun i => (weight_string χ (root_isNonZero (s i))).choose,
    fun i => (weight_string χ (root_isNonZero (s i))).choose_spec.1⟩

omit hX hs in
/-- The coordinates of a weight: its values on the coroots of `e₁, …, e₄`. -/
noncomputable def coords (s : Fin 4 → H.root) (χ : Weight k H M) : Fin 4 → ℤ :=
  (exists_coords s χ).choose

omit hX hs in
lemma coords_spec (s : Fin 4 → H.root) (χ : Weight k H M) (i : Fin 4) :
    χ (coroot (s i : Weight k H L)) = (coords s χ i : k) := (exists_coords s χ).choose_spec i

omit hX hs in
lemma coords_eq {χ : Weight k H M} {v : Fin 4 → ℤ}
    (h : ∀ i, χ (coroot (s i : Weight k H L)) = (v i : k)) : coords s χ = v :=
  funext fun i => Int.cast_injective (α := k) ((coords_spec s χ i).symm.trans (h i))

/-- Two weights, possibly of different modules, with the same coordinates are equal. -/
lemma eq_of_coords {M' : Type*} [AddCommGroup M'] [Module k M'] [LieRingModule L M']
    [LieModule k L M'] [FiniteDimensional k M'] {χ : Weight k H M} {χ' : Weight k H M'}
    (h : coords s χ = coords s χ') (x : H) : χ x = χ' x := by
  have h1 : χ.toLinear = χ'.toLinear := eq_of_frame hX hs fun i => by
    rw [Weight.toLinear_apply, Weight.toLinear_apply, coords_spec, coords_spec, h]
  exact LinearMap.congr_fun h1 x

lemma coords_injective : Function.Injective (coords s : Weight k H M → Fin 4 → ℤ) :=
  fun _ _ h => Weight.ext (eq_of_coords hX hs h)

/-- The coordinates of `α + χ` for a root `α`. -/
lemma coords_add (a : H.root) (χ : Weight k H M)
    (h : genWeightSpace M ((a : Weight k H L) + χ : H → k) ≠ ⊥) (i : Fin 4) :
    coords s (⟨_, h⟩ : Weight k H M) i = X a i + coords s χ i := by
  have h1 : coords s (⟨_, h⟩ : Weight k H M) = fun i => X a i + coords s χ i :=
    coords_eq fun i => by
      rw [Int.cast_add, ← root_frame hX hs, ← coords_spec]
      rfl
  rw [h1]

/-- The set of the coordinates of the weights of a module is closed under root strings. -/
lemma stringClosed_weights :
    StringClosed (univ.image (coords s : Weight k H M → Fin 4 → ℤ)) := by
  classical
  intro v hv a ha
  obtain ⟨χ, -, rfl⟩ := mem_image.1 hv
  obtain ⟨b, rfl⟩ := hX.exists_eq ha
  obtain ⟨n, hn, hstr⟩ := weight_string χ (root_isNonZero b)
  refine ⟨n, ?_, fun i hi => mem_image.2 ⟨⟨_, hstr i hi⟩, mem_univ _, coords_eq fun j => ?_⟩⟩
  · let f : H →ₗ[k] k := Weight.toLinear k H M χ
    have h1 : (4 : ℤ) • f (coroot (b : Weight k H L)) =
        ∑ i, dualVec (X b) i • f (coroot (s i : Weight k H L)) := by
      have h := hX.four_coroot hs b
      rw [← map_zsmul]
      refine (congrArg f h).trans ?_
      rw [map_sum]
      exact sum_congr rfl fun i _ => map_zsmul _ _ _
    have h2 : 4 * n = ∑ i, dualVec (X b) i * coords s χ i := by
      simp only [f, Weight.toLinear_apply, hn, coords_spec, zsmul_eq_mul] at h1
      exact_mod_cast h1
    have h3 : 4 * (n * ∑ i, X b i ^ 2) = 4 * (2 * ∑ i, coords s χ i * X b i) := by
      calc 4 * (n * ∑ i, X b i ^ 2) = ∑ j, (∑ i, X b i ^ 2) * dualVec (X b) j * coords s χ j := by
            rw [← mul_assoc, h2, sum_mul]
            exact sum_congr rfl fun j _ => by ring
        _ = 4 * (2 * ∑ i, coords s χ i * X b i) := by
            rw [mul_sum, mul_sum]
            exact sum_congr rfl fun j _ => by rw [hX.sum_sq_mul_dualVec]; ring
    omega
  · push_cast
    rw [← root_frame hX hs, ← coords_spec]
    simp [nsmul_eq_mul]

/-- A module on which a simple Lie algebra does not act by zero has a nonzero weight. -/
lemma exists_coords_ne_zero [IsSimple k L] (h : ∃ (x : L) (m : M), ⁅x, m⁆ ≠ 0) :
    ∃ χ : Weight k H M, coords s χ ≠ 0 := by
  by_contra! h0
  obtain ⟨b, hb⟩ : ∃ b : H.root, X b = fun j => if j = 0 then 2 else 0 := ⟨s 0, hs 0⟩
  obtain ⟨y, hy, hy0⟩ := (b : Weight k H L).exists_ne_zero
  have h1 : ∀ m : M, ⁅y, m⁆ = 0 := by
    have h2 : (⊤ : Submodule k M) ≤ LinearMap.ker (toEnd k L M y) := by
      rw [← LieSubmodule.top_toSubmodule (R := k) (L := H), ← iSup_genWeightSpace_eq_top' k H M,
        LieSubmodule.iSup_toSubmodule]
      refine iSup_le fun χ m hm => ?_
      have h3 := lie_mem_genWeightSpace_of_mem_genWeightSpace hy hm
      by_contra hne
      have h4 : genWeightSpace M ((b : Weight k H L) + χ : H → k) ≠ ⊥ := fun h => by
        rw [h, LieSubmodule.mem_bot] at h3
        exact hne h3
      have h5 := coords_add hX hs b χ h4 0
      rw [h0, h0, hb] at h5
      simp at h5
    exact fun m => h2 (x := m) trivial
  have h2 := (IsSimple.eq_bot_or_eq_top (R := k) (toEnd k L M).ker).resolve_left fun h => hy0 <| by
    have h3 : y ∈ (toEnd k L M).ker := by
      rw [LieHom.mem_ker]
      exact LinearMap.ext h1
    rwa [h, LieSubmodule.mem_bot] at h3
  obtain ⟨x, m, hxm⟩ := h
  have h3 : x ∈ (toEnd k L M).ker := by rw [h2]; trivial
  rw [LieHom.mem_ker] at h3
  exact hxm (LinearMap.congr_fun h3 m)

/-- The weights of a module of dimension at most 26 of a Lie algebra of type `F₄`, on which the
action is not trivial, are the 24 short roots and possibly `0`. In particular the dimension is at
least 24. -/
theorem weights_of_finrank_le [IsSimple k L] (hM : finrank k M ≤ 26)
    (h : ∃ (x : L) (m : M), ⁅x, m⁆ ≠ 0) :
    (∀ χ : Weight k H M, coords s χ = 0 ∨ coords s χ ∈ shortRoots) ∧
      (∀ w ∈ shortRoots, ∃ χ : Weight k H M, coords s χ = w) ∧ 24 ≤ finrank k M := by
  classical
  have h1 := stringClosed_weights hX hs (M := M)
  obtain ⟨χ, hχ⟩ := exists_coords_ne_zero hX hs h
  have h2 := h1.short_subset (mem_image_of_mem _ (mem_univ χ)) hχ
  have h3 : (univ.image (coords s : Weight k H M → Fin 4 → ℤ)).card ≤ finrank k M := by
    refine card_image_le.trans ?_
    rw [finrank_eq_sum H M, card_eq_sum_ones]
    exact sum_le_sum fun χ _ => zero_lt_finrank_genWeightSpace χ.genWeightSpace_ne_bot
  refine ⟨fun χ => h1.eq_zero_or_short (h3.trans hM) (mem_image_of_mem _ (mem_univ χ)),
    fun w hw => ?_, ?_⟩
  · obtain ⟨χ, -, h4⟩ := mem_image.1 (h2 hw)
    exact ⟨χ, h4⟩
  · have := card_le_card h2
    rw [card_shortRoots] at this
    omega

end Coordinates

/-! ### The highest weight -/

/-- The height, for which `e₁` is the highest short root. -/
def height (v : Fin 4 → ℤ) : ℤ := 11 * v 0 + 5 * v 1 + 3 * v 2 + v 3

private lemma height_ne : ∀ v ∈ f4Roots, height v ≠ 0 := by decide +kernel

private lemma height_le : ∀ v ∈ shortRoots, height v ≤ 22 := by decide +kernel

private lemma first_mem : (fun j => if j = 0 then 2 else 0 : Fin 4 → ℤ) ∈ shortRoots := by
  decide +kernel

private lemma height_first : height (fun j => if j = 0 then 2 else 0) = 22 := by decide +kernel

section Highest

variable [IsKilling k L] {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
  {X : H.root → Fin 4 → ℤ} (hX : HasF4Coordinates (rootSystem H) X)
  {s : Fin 4 → H.root} (hs : ∀ i, X (s i) = fun j => if j = i then 2 else 0)
  {M : Type*} [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]
  [FiniteDimensional k M]

include hX hs

/-- A module of dimension at most 26 has the highest weight `e₁`: there is a weight vector `v` that
is killed by the positive root spaces, and the negative root spaces map the module into a subspace
that does not contain `v`. -/
lemma exists_highest [IsSimple k L] (hM : finrank k M ≤ 26) (h : ∃ (x : L) (m : M), ⁅x, m⁆ ≠ 0) :
    ∃ (χ : Weight k H M) (v : M) (K : Submodule k M),
      coords s χ = (fun j => if j = 0 then 2 else 0) ∧ v ∉ K ∧ (∀ x : H, ⁅(x : L), v⁆ = χ x • v) ∧
      (∀ a : H.root, 0 < height (X a) → ∀ x ∈ rootSpace H (a : Weight k H L), ⁅x, v⁆ = 0) ∧
      ∀ a : H.root, height (X a) < 0 → ∀ x ∈ rootSpace H (a : Weight k H L), ∀ m : M,
        ⁅x, m⁆ ∈ K := by
  obtain ⟨h1, h2, -⟩ := weights_of_finrank_le hX hs hM h
  have hle : ∀ χ : Weight k H M, height (coords s χ) ≤ 22 := fun χ => by
    rcases h1 χ with h | h
    · rw [h]; simp [height]
    · exact height_le _ h
  obtain ⟨χ, hχ⟩ := h2 _ first_mem
  obtain ⟨v, hv0, hv⟩ := exists_forall_lie_eq_smul k H M χ
  have hmem : v ∈ genWeightSpace M (χ : H → k) := by
    refine weightSpace_le_genWeightSpace M _ ?_
    rw [mem_weightSpace]
    exact hv
  have hadd : ∀ (a : H.root) (χ' : Weight k H M)
      (h : genWeightSpace M ((a : Weight k H L) + χ' : H → k) ≠ ⊥),
      height (coords s (⟨_, h⟩ : Weight k H M)) = height (X a) + height (coords s χ') :=
    fun a χ' h => by
      simp only [height, coords_add hX hs a χ' h]
      ring
  let K : Submodule k M := ⨆ (χ' : Weight k H M) (_ : χ' ≠ χ), (genWeightSpace M χ').toSubmodule
  have hind : iSupIndep fun χ : Weight k H M => (genWeightSpace M χ).toSubmodule :=
    LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace' k H M)
  refine ⟨χ, v, K, hχ, fun hvK => hv0 ?_, hv, fun a ha x hx => ?_, fun a ha x hx m => ?_⟩
  · exact (Submodule.disjoint_def.1 (hind χ)) v hmem hvK
  · have h3 := lie_mem_genWeightSpace_of_mem_genWeightSpace hx hmem
    by_contra hne
    have h4 : genWeightSpace M ((a : Weight k H L) + χ : H → k) ≠ ⊥ := fun h => by
      rw [h, LieSubmodule.mem_bot] at h3
      exact hne h3
    have h5 := hle ⟨_, h4⟩
    rw [hadd, hχ, height_first] at h5
    omega
  · have h3 : (⊤ : Submodule k M) ≤ K.comap (toEnd k L M x) := by
      rw [← LieSubmodule.top_toSubmodule (R := k) (L := H), ← iSup_genWeightSpace_eq_top' k H M,
        LieSubmodule.iSup_toSubmodule]
      refine iSup_le fun χ' m hm => ?_
      have h4 := lie_mem_genWeightSpace_of_mem_genWeightSpace hx hm
      change ⁅x, m⁆ ∈ K
      by_cases h5 : genWeightSpace M ((a : Weight k H L) + χ' : H → k) = ⊥
      · rw [h5, LieSubmodule.mem_bot] at h4
        rw [h4]
        exact K.zero_mem
      · have h6 : (⟨_, h5⟩ : Weight k H M) ≠ χ := fun h => by
          have h7 := hadd a χ' h5
          have h8 := hle χ'
          rw [h, hχ, height_first] at h7
          omega
        exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem h6 h4)
    exact h3 (x := m) trivial

/-- Two irreducible modules of dimension at most 26 of a Lie algebra of type `F₄`, on which the
action is not trivial, are isomorphic. -/
theorem nonempty_equiv_of_finrank_le [IsSimple k L] {M' : Type*} [AddCommGroup M'] [Module k M']
    [LieRingModule L M'] [LieModule k L M'] [FiniteDimensional k M']
    [LieModule.IsIrreducible k L M] [LieModule.IsIrreducible k L M']
    (hM : finrank k M ≤ 26) (h : ∃ (x : L) (m : M), ⁅x, m⁆ ≠ 0)
    (hM' : finrank k M' ≤ 26) (h' : ∃ (x : L) (m : M'), ⁅x, m⁆ ≠ 0) :
    Nonempty (M ≃ₗ⁅k, L⁆ M') := by
  obtain ⟨χ, v, K, h1, h2, h3, h4, h5⟩ := exists_highest hX hs hM h
  obtain ⟨χ', v', K', h1', h2', h3', h4', h5'⟩ := exists_highest hX hs hM' h'
  let E : Submodule k L :=
    { carrier := {x | ∃ c : k, ⁅x, v⁆ = c • v ∧ ⁅x, v'⁆ = c • v'}
      add_mem' := by
        rintro x y ⟨c, hc, hc'⟩ ⟨d, hd, hd'⟩
        exact ⟨c + d, by rw [add_lie, hc, hd, add_smul], by rw [add_lie, hc', hd', add_smul]⟩
      zero_mem' := ⟨0, by simp, by simp⟩
      smul_mem' := by
        rintro a x ⟨c, hc, hc'⟩
        exact ⟨a * c, by rw [smul_lie, hc, smul_smul], by rw [smul_lie, hc', smul_smul]⟩ }
  let n : Submodule k L := ⨆ (a : H.root) (_ : height (X a) < 0),
    (rootSpace H (a : Weight k H L)).toSubmodule
  have hnE : n ⊔ E = ⊤ := by
    rw [eq_top_iff, ← LieSubmodule.top_toSubmodule (R := k) (L := H),
      ← cartan_sup_iSup_rootSpace_eq_top H, LieSubmodule.sup_toSubmodule,
      LieSubmodule.iSup_toSubmodule]
    refine sup_le (fun x hx => Submodule.mem_sup_right ?_) (iSup_le fun α => ?_)
    · refine ⟨χ ⟨x, hx⟩, h3 ⟨x, hx⟩, ?_⟩
      rw [eq_of_coords hX hs (h1.trans h1'.symm)]
      exact h3' ⟨x, hx⟩
    · rw [LieSubmodule.iSup_toSubmodule]
      refine iSup_le fun hα => ?_
      let a : H.root := ⟨α, by simpa using hα⟩
      rcases lt_trichotomy (height (X a)) 0 with h | h | h
      · exact le_sup_of_le_left (le_iSup₂_of_le a h le_rfl)
      · exact absurd h (height_ne _ (hX.mem a))
      · exact le_sup_of_le_right fun x hx => ⟨0, by rw [h4 a h x hx, zero_smul],
          by rw [h4' a h x hx, zero_smul]⟩
  refine nonempty_equiv_of_highest hnE (fun x hx => hx) h2 h2' ?_ ?_
  · let F : Submodule k L :=
      { carrier := {x | ∀ m : M, ⁅x, m⁆ ∈ K}
        add_mem' := fun hx hy m => by rw [add_lie]; exact K.add_mem (hx m) (hy m)
        zero_mem' := fun m => by rw [zero_lie]; exact K.zero_mem
        smul_mem' := fun c x hx m => by rw [smul_lie]; exact K.smul_mem c (hx m) }
    have hF : n ≤ F := iSup₂_le fun a ha x hx => h5 a ha x hx
    exact fun x hx => hF hx
  · let F : Submodule k L :=
      { carrier := {x | ∀ m : M', ⁅x, m⁆ ∈ K'}
        add_mem' := fun hx hy m => by rw [add_lie]; exact K'.add_mem (hx m) (hy m)
        zero_mem' := fun m => by rw [zero_lie]; exact K'.zero_mem
        smul_mem' := fun c x hx m => by rw [smul_lie]; exact K'.smul_mem c (hx m) }
    have hF : n ≤ F := iSup₂_le fun a ha x hx => h5' a ha x hx
    exact fun x hx => hF hx

end Highest

end F4Rigidity
