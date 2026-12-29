/-
"Eiconal Algebras in Dimension Twenty-Six", Theorem 13.1 (i), the word "minimal": 27 is the smallest
dimension of a nontrivial module of a Lie algebra of type `E₆`.

The paper cites the tables of the small modules. The proof here has two steps. The Lie algebra
`f4 = Der(H₃(𝕆))` is contained in `e6 k`, and by the results of the library `F4Rigidity` its
nontrivial modules have dimension at least 26, with one module of dimension 26, the space `V` of the
elements of trace zero. So a nontrivial module `M` of `e6 k` with `dim M ≤ 26` has dimension 26, and
on `f4` its trace form is the trace form of `V`. Then the trace form of `M` on `e6 k` is the trace
form of the 27-dimensional module, because `e6 k` is simple. The Casimir operator of this form has
trace 312 on the adjoint module (`casimir_ker_and_index`) and is the scalar `78/26 = 3` on `M`. So
its trace on `Λ²M` is 1872, and the trace of its square is 10764. The eigenvalues are rational and
`dim Λ²M = 325`, but `1872² > 325 · 10764`, a contradiction.
-/
import BareCubic.PsiSpectrum
import BareCubic.TypeE6

namespace BareCubic

open Module LieModule LieAlgebra EiconalAlgebra F4Rigidity TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

-- unfolding the model in unification is slow
attribute [local irreducible] albertModel

universe u v w

/-! ### Modules of the smallest dimension are irreducible -/

/-- Let `L` be a simple Lie algebra, and let every nontrivial irreducible module have dimension at
least `n`. Then every nontrivial module has dimension at least `n`, and those of dimension `n` are
irreducible. -/
theorem finrank_ge_of_irreducible {k : Type u} {L : Type v} [Field k] [LieRing L] [LieAlgebra k L]
    [IsSimple k L] {n : ℕ}
    (H : ∀ (M : Type w) [AddCommGroup M] [Module k M] [FiniteDimensional k M] [LieRingModule L M]
      [LieModule k L M], LieModule.IsIrreducible k L M → ¬ LieModule.IsTrivial L M →
      n ≤ finrank k M) (d : ℕ) :
    ∀ (M : Type w) [AddCommGroup M] [Module k M] [FiniteDimensional k M] [LieRingModule L M]
      [LieModule k L M], finrank k M = d → ¬ LieModule.IsTrivial L M →
      n ≤ d ∧ (d = n → LieModule.IsIrreducible k L M) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro M _ _ _ _ _ hd h0
    by_cases hi : LieModule.IsIrreducible k L M
    · exact ⟨hd ▸ H M hi h0, fun _ => hi⟩
    have : Nontrivial M := by
      by_contra h1
      rw [not_nontrivial_iff_subsingleton] at h1
      exact h0 ⟨fun x m => Subsingleton.elim _ _⟩
    obtain ⟨N, hN, hN'⟩ : ∃ N : LieSubmodule k L M, N ≠ ⊥ ∧ N ≠ ⊤ := by
      by_contra! h1
      exact hi (LieModule.IsIrreducible.mk h1)
    have h1 : finrank k N < d := by
      rw [← hd]
      exact Submodule.finrank_lt fun h => hN' ((LieSubmodule.toSubmodule_eq_top N).1 h)
    have h2 : finrank k (M ⧸ N) < d := by
      have h3 := N.toSubmodule.finrank_quotient_add_finrank
      have h4 : 0 < finrank k N.toSubmodule :=
        Submodule.one_le_finrank_iff.2 fun h => hN ((LieSubmodule.toSubmodule_eq_bot N).1 h)
      have h5 : finrank k (M ⧸ N) = finrank k (M ⧸ N.toSubmodule) := rfl
      omega
    have h3 : n < d := by
      by_cases t1 : LieModule.IsTrivial L N
      · by_cases t2 : LieModule.IsTrivial L (M ⧸ N)
        · exfalso
          have h4 : ∀ (x : L) (m : M), ⁅x, m⁆ ∈ N := fun x m =>
            (LieSubmodule.Quotient.mk_eq_zero' (N := N)).1
              (t2.trivial x (LieSubmodule.Quotient.mk m))
          have h5 : ∀ (x y : L) (m : M), ⁅y, ⁅x, m⁆⁆ = 0 := fun x y m =>
            congrArg Subtype.val (t1.trivial y ⟨_, h4 x m⟩)
          rcases IsSimple.eq_bot_or_eq_top (LieModule.ker k L M) with h6 | h6
          · refine IsSimple.non_abelian k (L := L) ⟨fun x y => ?_⟩
            have h7 : ⁅x, y⁆ ∈ LieModule.ker k L M := by
              rw [LieModule.mem_ker]
              intro m
              rw [lie_lie, h5, h5, sub_zero]
            rwa [h6, LieSubmodule.mem_bot] at h7
          · refine h0 ⟨fun x m => ?_⟩
            have h7 : x ∈ LieModule.ker k L M := by rw [h6]; trivial
            exact (LieModule.mem_ker k L M x).1 h7 m
        · exact lt_of_le_of_lt (ih _ h2 (M ⧸ N) rfl t2).1 h2
      · exact lt_of_le_of_lt (ih _ h1 N rfl t1).1 h1
    exact ⟨h3.le, fun h => absurd h h3.ne'⟩

/-! ### The Casimir operator on a module of dimension 26 -/

/-- A Lie algebra of dimension 78 has no faithful irreducible module `M` of dimension 26 for which
the Casimir operator of the trace form has trace 312 on the adjoint module. -/
theorem not_finrank_26 {k L M ι : Type*} [Field k] [IsAlgClosed k] [CharZero k] [LieRing L]
    [LieAlgebra k L] [FiniteDimensional k L] [IsKilling k L] [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] [LieRingModule L M] [LieModule k L M] [IsFaithful k L M]
    [LieModule.IsIrreducible k L M] [Fintype ι] {b c : ι → L}
    (h : IsDual (traceForm k L M) b c) (hM : finrank k M = 26) (hL : finrank k L = 78)
    (hA : LinearMap.trace k L (casimir k b c L) = 312) : False := by
  have hc : casimir k b c M = (3 : k) • 1 := by
    rw [casimir_scalar h, hM, hL]
    norm_num
  have hT := casimir_tensor_eq h hc
  set σ := (TensorProduct.comm k M M).toLinearMap with hσ
  have h1 : LinearMap.trace k _ (1 : Module.End k (M ⊗[k] M)) = 676 := by
    rw [LinearMap.trace_one, finrank_tensorProduct, hM]
    norm_num
  have h1' : LinearMap.trace k _ ((1 : Module.End k (M ⊗[k] M)) ∘ₗ σ) = 26 := by
    have h2 := trace_map_comm (1 : Module.End k M) 1
    rw [show TensorProduct.map (1 : Module.End k M) (1 : Module.End k M) = 1 from
      TensorProduct.map_id, mul_one, LinearMap.trace_one, hM] at h2
    rw [hσ, h2]
    norm_num
  have h2 : LinearMap.trace k _ (psi k b c M M) = 0 := trace_psi
  have h2' : LinearMap.trace k _ (psi k b c M M ∘ₗ σ) = 78 := by
    rw [trace_psi_comm h, hL]
    norm_num
  have h3 : LinearMap.trace k _ (psi k b c M M ^ 2) = 78 := by
    rw [trace_psi_sq h, hL]
    norm_num
  have h3' : LinearMap.trace k _ ((psi k b c M M ^ 2) ∘ₗ σ) = 78 := by
    rw [trace_psi_sq_comm h hc, hL, hA]
    norm_num
  have e2 : casimir k b c (M ⊗[k] M) ^ 2 = (36 : k) • 1 + (24 : k) • psi k b c M M +
      (4 : k) • psi k b c M M ^ 2 := by
    rw [hT, pow_two, pow_two, add_mul, mul_add, mul_add]
    simp only [smul_mul_smul_comm, mul_one, one_mul]
    module
  have hcomm : ∀ m, casimir k b c (M ⊗[k] M) (TensorProduct.comm k M M m) =
      TensorProduct.comm k M M (casimir k b c (M ⊗[k] M) m) := fun m => by
    simp only [hT, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_add,
      map_smul, psi_comm h]
  have hcomm2 : ∀ m, (casimir k b c (M ⊗[k] M) ^ 2) (TensorProduct.comm k M M m) =
      TensorProduct.comm k M M ((casimir k b c (M ⊗[k] M) ^ 2) m) := fun m => by
    simp only [pow_two, Module.End.mul_apply, hcomm]
  have hg : ∀ x : symPart k L M, casimir k b c (M ⊗[k] M) (x : M ⊗[k] M) =
      (casimir k b c (symPart k L M) x : M ⊗[k] M) := fun x => (casimir_coe _ x).symm
  have hh : ∀ x : altPart k L M, casimir k b c (M ⊗[k] M) (x : M ⊗[k] M) =
      (casimir k b c (altPart k L M) x : M ⊗[k] M) := fun x => (casimir_coe _ x).symm
  obtain ⟨p1, p2⟩ := trace_parts hcomm hg hh
  obtain ⟨q1, q2⟩ := trace_parts hcomm2
    (pow_compat (i := (symPart k L M).toSubmodule.subtype) hg 2)
    (pow_compat (i := (altPart k L M).toSubmodule.subtype) hh 2)
  rw [← hσ] at p2 q2
  rw [hT, map_add, map_smul, map_smul, h1, h2, smul_eq_mul, smul_eq_mul] at p1
  rw [hT, LinearMap.add_comp, LinearMap.smul_comp, LinearMap.smul_comp, map_add, map_smul, map_smul,
    h1', h2', smul_eq_mul, smul_eq_mul] at p2
  rw [e2, map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3, smul_eq_mul, smul_eq_mul,
    smul_eq_mul] at q1
  rw [e2, LinearMap.add_comp, LinearMap.add_comp, LinearMap.smul_comp, LinearMap.smul_comp,
    LinearMap.smul_comp, map_add, map_add, map_smul, map_smul, map_smul, h1', h2', h3', smul_eq_mul,
    smul_eq_mul, smul_eq_mul] at q2
  have hne : (2 : k) ≠ 0 := two_ne_zero
  have t1 : LinearMap.trace k _ (casimir k b c (altPart k L M)) = 1872 :=
    mul_left_cancel₀ hne (by linear_combination -p1 + p2)
  have t2 : LinearMap.trace k _ (casimir k b c (altPart k L M) ^ 2) = 10764 :=
    mul_left_cancel₀ hne (by linear_combination -q1 + q2)
  obtain ⟨a₁, a₂, ha₁, ha₂, ha, -⟩ := trace_sq_le (iSup_eigenspace (M := altPart k L M) h)
  have r1 : a₁ = 1872 := Rat.cast_injective (α := k) (by push_cast; exact ha₁.symm.trans t1)
  have r2 : a₂ = 10764 := Rat.cast_injective (α := k) (by push_cast; exact ha₂.symm.trans t2)
  have hd : finrank k (altPart k L M) = 325 := by
    have := (finrank_parts k L M).2
    rw [hM] at this
    omega
  rw [r1, r2, hd] at ha
  norm_num at ha

/-! ### Invariant forms on a simple Lie algebra -/

/-- An invariant bilinear form on a simple Lie algebra is a multiple of a given nondegenerate
one. -/
theorem exists_eq_smul {k L : Type*} [Field k] [IsAlgClosed k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [IsSimple k L] {s t : LinearMap.BilinForm k L} (ht : t.Nondegenerate)
    (hs : ∀ x y z : L, s ⁅x, y⁆ z = -s y ⁅x, z⁆) (hi : ∀ x y z : L, t ⁅x, y⁆ z = -t y ⁅x, z⁆) :
    ∃ a : k, ∀ x y, s x y = a * t x y := by
  have : Nontrivial L := by
    by_contra h1
    rw [not_nontrivial_iff_subsingleton] at h1
    exact IsSimple.non_abelian k (L := L) ⟨fun x y => Subsingleton.elim _ _⟩
  let f : Module.End k L := (t.toDual ht).symm.toLinearMap ∘ₗ s
  have hf : ∀ x y, t (f x) y = s x y := fun x y =>
    LinearMap.congr_fun ((t.toDual ht).apply_symm_apply (s x)) y
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue f
  obtain ⟨x₀, hx₀, hne⟩ := ha.exists_hasEigenvector
  have h1 : ∀ y, s x₀ y = a * t x₀ y := fun y => by
    rw [← hf, Module.End.mem_eigenspace_iff.1 hx₀, map_smul, LinearMap.smul_apply, smul_eq_mul]
  let I : LieIdeal k L :=
    { carrier := {x | ∀ y, s x y = a * t x y}
      add_mem' := fun {x x'} hx hx' y => by
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx y, hx' y, mul_add]
      zero_mem' := fun y => by simp
      smul_mem' := fun r x hx y => by
        rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hx y, smul_eq_mul,
          smul_eq_mul, mul_left_comm]
      lie_mem := fun {x y} hy z => by
        rw [hs, hi, hy ⁅x, z⁆, mul_neg] }
  have h2 : I = ⊤ := (IsSimple.eq_bot_or_eq_top I).resolve_left fun h => by
    have h3 : x₀ ∈ I := h1
    rw [h, LieSubmodule.mem_bot] at h3
    exact hne h3
  refine ⟨a, fun x => ?_⟩
  have h3 : x ∈ I := by rw [h2]; trivial
  exact h3

/-! ### The smallest dimension -/

section E6

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- The inclusion of `f4 = Der(H₃(𝕆))` in `e6 k`. -/
noncomputable def f4Incl : f4 k →ₗ⁅k⁆ e6 k :=
  derIncl (albertModel_nondegenerate k) (by rw [finrank_albertModel]; norm_num)

omit [IsAlgClosed k] in
lemma f4Incl_injective : Function.Injective (f4Incl (k := k)) := fun A B h =>
  Subtype.ext (LinearMap.ext fun x => J.ofV_injective (by
    have h1 := LinearMap.congr_fun (congrArg Subtype.val h) (J.ofV (albertModel k) x)
    exact h1))

omit [IsAlgClosed k] in
/-- The trace form of `H₃(𝕆)` on `f4` is that of `V`. -/
lemma trace_f4Incl (A B : f4 k) : traceForm k (e6 k) (albertModel k).J (f4Incl A) (f4Incl B) =
    LinearMap.trace k (Std k) ((A : Module.End k (Std k)) * B) := by
  have h1 := LinearMap.trace_comp_comm' (R := k)
    ((A : Module.End k (Std k)) ∘ₗ (B : Module.End k (Std k)) ∘ₗ J.imL (albertModel k))
    (J.ofV (albertModel k))
  exact h1

variable (k) in
lemma e6_isKilling : IsKilling k (e6 k) :=
  isKilling_of_irr _ (e6_irr k) fun _ ha => scalar_eq_zero_of_mem cubicNorm_n_ne_zero ha

variable (k) in
omit [IsAlgClosed k] in
lemma e6_isIrreducible : LieModule.IsIrreducible k (e6 k) (albertModel k).J := by
  have : Nontrivial (albertModel k).J :=
    Module.nontrivial_of_finrank_pos (R := k) (by rw [finrank_model]; norm_num)
  exact LieModule.IsIrreducible.mk fun N hN =>
    (LieSubmodule.toSubmodule_eq_top N).1 ((e6_irr k N.toSubmodule fun X hX u hu =>
      N.lie_mem (x := (⟨X, hX⟩ : e6 k)) hu).resolve_left fun h =>
        hN ((LieSubmodule.toSubmodule_eq_bot N).1 h))

variable {M : Type w} [AddCommGroup M] [Module k M] [FiniteDimensional k M]

omit [IsAlgClosed k] [CharZero k] [FiniteDimensional k M] in
lemma irr_toEnd {L : Type*} [LieRing L] [LieAlgebra k L] [LieRingModule L M] [LieModule k L M]
    [LieModule.IsIrreducible k L M] : Irr (toEnd k L M) := fun U hU => by
  let N : LieSubmodule k L M := { U with lie_mem := fun {x u} hu => hU x u hu }
  rcases eq_bot_or_eq_top N with h | h
  · exact Or.inl ((LieSubmodule.toSubmodule_eq_bot N).2 h)
  · exact Or.inr ((LieSubmodule.toSubmodule_eq_top N).2 h)

omit [IsAlgClosed k] [CharZero k] [FiniteDimensional k M] in
lemma toEnd_ne_zero {L : Type*} [LieRing L] [LieAlgebra k L] [LieRingModule L M] [LieModule k L M]
    (h : ¬ LieModule.IsTrivial L M) : toEnd k L M ≠ 0 := fun h0 =>
  h ⟨fun x m => LinearMap.congr_fun (LieHom.congr_fun h0 x) m⟩

variable [LieRingModule (e6 k) M] [LieModule k (e6 k) M]

omit [FiniteDimensional k M] in
/-- A nontrivial module of `e6 k` is faithful. -/
lemma isFaithful_of_not_isTrivial (h : ¬ LieModule.IsTrivial (e6 k) M) :
    IsFaithful k (e6 k) M := by
  have := e6_isSimple k
  refine (LieModule.isFaithful_iff_ker_eq_bot k (e6 k) M).2
    ((IsSimple.eq_bot_or_eq_top _).resolve_right fun h1 => h ⟨fun x m => ?_⟩)
  have h2 : x ∈ LieModule.ker k (e6 k) M := by rw [h1]; trivial
  exact (LieModule.mem_ker k (e6 k) M x).1 h2 m

/-- A nontrivial module `M` of `e6 k` with `dim M ≤ 26` has dimension 26, it is irreducible, and its
trace form agrees on `f4` with that of the elements of trace zero in `H₃(𝕆)`. -/
theorem trace_f4_of_finrank_le (h : ¬ LieModule.IsTrivial (e6 k) M) (hM : finrank k M ≤ 26) :
    finrank k M = 26 ∧ LieModule.IsIrreducible k (e6 k) M ∧
      ∀ A B : f4 k, traceForm k (e6 k) M (f4Incl A) (f4Incl B) =
        LinearMap.trace k (Std k) ((A : Module.End k (Std k)) * B) := by
  have hF := isTypeF4_f4 (k := k)
  have hs : IsSimple k (f4 k) := hF.choose
  have hn : ∃ A : f4 k, A ≠ 0 := by
    by_contra! h1
    exact IsSimple.non_abelian k (L := f4 k) ⟨fun x y => h1 _⟩
  obtain ⟨A₀, hA₀⟩ := hn
  have hf := isFaithful_of_not_isTrivial h
  let i₁ : LieRingModule (f4 k) M := LieRingModule.compLieHom M f4Incl
  let i₂ : LieModule k (f4 k) M := LieModule.compLieHom M f4Incl
  have ha : ∀ (A : f4 k) (m : M), ⁅A, m⁆ = ⁅f4Incl A, m⁆ := fun A m => rfl
  have ht : ¬ LieModule.IsTrivial (f4 k) M := fun h1 => by
    refine hA₀ (f4Incl_injective ?_)
    rw [map_zero]
    exact IsFaithful.injective_toEnd (R := k) (L := e6 k) (M := M)
      (LinearMap.ext fun m => (h1.trivial A₀ m).trans (by simp))
  have key : ∀ (P : Type w) [AddCommGroup P] [Module k P] [FiniteDimensional k P]
      [LieRingModule (f4 k) P] [LieModule k (f4 k) P], LieModule.IsIrreducible k (f4 k) P →
      ¬ LieModule.IsTrivial (f4 k) P → 26 ≤ finrank k P := fun P _ _ _ _ _ h1 h2 => by
    by_contra h3
    have h4 := hF.finrank_module (toEnd k (f4 k) P) irr_toEnd (toEnd_ne_zero h2) (by omega)
    omega
  obtain ⟨h1, h2⟩ := finrank_ge_of_irreducible key _ M rfl ht
  have h3 : finrank k M = 26 := by omega
  have h4 := h2 h3
  have h5 : LieModule.IsIrreducible k (e6 k) M := by
    have : Nontrivial M := Module.nontrivial_of_finrank_pos (R := k) (by omega)
    refine LieModule.IsIrreducible.mk fun N hN => (LieSubmodule.toSubmodule_eq_top N).1 ?_
    exact (irr_toEnd (k := k) (L := f4 k) (M := M) N.toSubmodule fun A u hu =>
      N.lie_mem (x := f4Incl A) hu).resolve_left fun h => hN
        ((LieSubmodule.toSubmodule_eq_bot N).1 h)
  refine ⟨h3, h5, fun A B => ?_⟩
  obtain ⟨g, hg⟩ := hF.exists_equiv (toEnd k (f4 k) M) (f4 k).incl irr_toEnd
    (fun U hU => f4_irr U fun X hX u hu => hU ⟨X, hX⟩ u hu) (toEnd_ne_zero ht)
    (fun h => hA₀ (Subtype.ext (LieHom.congr_fun h A₀))) h3.le (finrank_albertModel k).le
  have h6 : g.conj (toEnd k (e6 k) M (f4Incl A) ∘ₗ toEnd k (e6 k) M (f4Incl B)) =
      (A : Module.End k (Std k)) * B := LinearMap.ext fun v => by
    obtain ⟨m, rfl⟩ := g.surjective v
    rw [LinearEquiv.conj_apply_apply, g.symm_apply_apply]
    exact (hg A _).trans (congrArg (A : Module.End k (Std k)) (hg B m))
  rw [traceForm_apply_apply, ← h6, LinearMap.trace_conj']

/-- Every nontrivial module of `e6 k` has dimension at least 27. -/
theorem e6_finrank_ge (h : ¬ LieModule.IsTrivial (e6 k) M) : 27 ≤ finrank k M := by
  by_contra hlt
  obtain ⟨h1, h2, h3⟩ := trace_f4_of_finrank_le h (by omega)
  have := isFaithful_of_not_isTrivial h
  have := e6_isKilling k
  have := e6_isSimple k
  have := e6_isIrreducible k
  have ht := traceForm_nondegenerate k (e6 k) (albertModel k).J
  obtain ⟨a, ha⟩ := exists_eq_smul (s := traceForm k (e6 k) M) ht
    (traceForm_apply_lie_apply' k (e6 k) M) (traceForm_apply_lie_apply' k (e6 k) _)
  have h4 : ∃ A B : f4 k, LinearMap.trace k (Std k) ((A : Module.End k (Std k)) * B) ≠ 0 := by
    have hs : IsSimple k (f4 k) := (isTypeF4_f4 (k := k)).choose
    have hK : IsKilling k (f4 k) := inferInstance
    by_contra! h5
    have h6 := traceForm_nondegenerate k (f4 k) (Std k)
    exact IsSimple.non_abelian k (L := f4 k) ⟨fun x y => h6.1 _ fun B => h5 ⁅x, y⁆ B⟩
  obtain ⟨A, B, h4⟩ := h4
  have h5 : a = 1 := by
    have h6 := ha (f4Incl A) (f4Incl B)
    rw [h3, trace_f4Incl] at h6
    exact mul_right_cancel₀ h4 (h6.symm.trans (one_mul _).symm)
  have h6 : traceForm k (e6 k) M = traceForm k (e6 k) (albertModel k).J :=
    LinearMap.ext fun x => LinearMap.ext fun y => by rw [ha, h5, one_mul]
  obtain ⟨b, c, hb⟩ := exists_isDual _ ht
  have hA := (casimir_ker_and_index hb (finrank_model k) (finrank_e6 k)
    (F := (albertModel k).cubicNorm.n) (fun X x y z => X.2 x y z) (albertModel k).cubicNorm.n_swap
    cubicNorm_n_ne_zero).2
  exact not_finrank_26 (M := M) (by rwa [h6]) h1 (finrank_e6 k) hA

/-- Theorem 13.1 (i): every nontrivial module of a Lie algebra of type `E₆` has dimension at least
27. So the 27-dimensional module `W` of Theorem 13.1 is a minimal one. -/
theorem IsTypeE6.finrank_ge {L : Type*} [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
    (hL : IsTypeE6 k L) {M : Type w} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [LieRingModule L M] [LieModule k L M] (h : ¬ LieModule.IsTrivial L M) : 27 ≤ finrank k M := by
  obtain ⟨f⟩ := hL.nonempty_equiv (isTypeE6_e6 k)
  let i₁ : LieRingModule (e6 k) M := LieRingModule.compLieHom M f.symm.toLieHom
  let i₂ : LieModule k (e6 k) M := LieModule.compLieHom M f.symm.toLieHom
  refine e6_finrank_ge (k := k) (M := M) fun h1 => h ⟨fun x m => ?_⟩
  have h2 : ⁅f.symm (f x), m⁆ = 0 := h1.trivial (f x) m
  rwa [f.symm_apply_apply] at h2

end E6

end BareCubic
