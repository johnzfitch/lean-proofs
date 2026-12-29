/-
"The Mock Ending Completed", Section 2: the decorated shadow tower (Definition 2.1) and the last
sentence of Theorem 2.2 (Theorem A). The data, the category `AdmWall`, the ambient tower and the
first sentence are in `Datum.lean`.

A morphism `T : 𝔇 → 𝔇'` preserves decorations if for each letter `d` the pullback `T₋*` maps the
span of the `L'_i⁻` with `δ'_i = d` into the span of the `L_i⁻` with `δ_i = d`. This is the
definition of the paper and of the companion paper "Ramanujan's Completion Machine".

The words `[δ_I]` of the paper are ordered tuples. The last sentence of Theorem 2.2 has the
hypothesis that the walls of every datum are listed according to a linear order on the letters; this
is `sorted_functoriality`. Without it the pullback `⋀^j T₋* ⊗ id` does not always map `Sh_dec^j(𝔇')`
into `Sh_dec^j(𝔇)`: it fails for two data that differ only in the order in which their walls are
listed (`decorated_ordered_fails`). For unordered words, that is multisets of letters, no such
hypothesis is needed (`decorated_functoriality`).
-/
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.Data.Fin.Tuple.Sort
import MockEnding.Datum

namespace MockEnding

open CompletionMachine Module exteriorPower TensorProduct

/-! ### The decorated Plücker map -/

section Tower

variable {V Δ X : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

/-- The element `(v_1 ∧ ⋯ ∧ v_j) ⊗ [w]` for a word `w`. Here `X` is the set of words, and the space
`𝒟^j` with basis `X` is `X →₀ ℝ`. -/
noncomputable def decoTerm {j : ℕ} (w : X) (v : Fin j → Dual ℝ V) :
    ⋀[ℝ]^j (Dual ℝ V) ⊗[ℝ] (X →₀ ℝ) := ιMulti ℝ j v ⊗ₜ[ℝ] Finsupp.single w 1

/-- **Definition 2.1**: the decorated Plücker map
`Pl_j^dec : ⋀^j E_m → ⋀^j V₋* ⊗ 𝒟^j`, `e_I ↦ (L_{i_1}⁻ ∧ ⋯ ∧ L_{i_j}⁻) ⊗ [δ_I]` for
`I = {i_1 < ⋯ < i_j}`. The letters are elements of any type `Δ`; for a datum it is `Face × A`, the
pairs of one of the eight symbols and analytic parameters. The words `[δ_I]` are the ordered tuples
`(δ_{i_1}, …, δ_{i_j})`, and `𝒟^j` is spanned by all words of length `j`, which makes no difference
for the image. The covectors `L_i⁻` are given by the wall data, and `K = ℝ`. -/
noncomputable def decoPl (D : WallData (Fin m) V) (δ : Fin m → Δ) (j : ℕ) :
    ⋀[ℝ]^j (Fin m → ℝ) →ₗ[ℝ] ⋀[ℝ]^j (Dual ℝ V) ⊗[ℝ] ((Fin j → Δ) →₀ ℝ) :=
  ((Pi.basisFun ℝ (Fin m)).exteriorPower j).constr ℝ fun s =>
    decoTerm (δ ∘ Set.powersetCard.ofFinEmbEquiv.symm s)
      (D.wall ∘ Set.powersetCard.ofFinEmbEquiv.symm s)

/-- **Definition 2.1**: the defining formula of `Pl_j^dec`. -/
theorem decoPl_wedge (D : WallData (Fin m) V) (δ : Fin m → Δ) {j : ℕ} {I : Fin j → Fin m}
    (hI : StrictMono I) : decoPl D δ j (ιMulti ℝ j fun r => Pi.single (I r) 1) =
      decoTerm (δ ∘ I) (D.wall ∘ I) := by
  have h1 : ⇑(Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono I hI))) = I := by
    rw [Equiv.symm_apply_apply]; rfl
  have h2 : (ιMulti ℝ j fun r => Pi.single (I r) (1 : ℝ)) = (Pi.basisFun ℝ (Fin m)).exteriorPower j
      (Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono I hI)) := by
    rw [exteriorPower.basis_apply, ιMulti_family, h1]
    congr 1
    funext r
    exact (Pi.basisFun_apply ℝ (Fin m) (I r)).symm
  rw [h2, decoPl, Basis.constr_basis, h1]

/-- **Definition 2.1**: the decorated shadow tower `Sh_dec^j(𝔇) = im(Pl_j^dec)`. -/
noncomputable def ShDec (D : WallData (Fin m) V) (δ : Fin m → Δ) (j : ℕ) :
    Submodule ℝ (⋀[ℝ]^j (Dual ℝ V) ⊗[ℝ] ((Fin j → Δ) →₀ ℝ)) := LinearMap.range (decoPl D δ j)

/-- `Sh_dec^j` is the span of the elements `(L_{i_1}⁻ ∧ ⋯ ∧ L_{i_j}⁻) ⊗ [δ_{i_1}, …, δ_{i_j}]` with
`i_1 < ⋯ < i_j`. -/
theorem ShDec_eq_span (D : WallData (Fin m) V) (δ : Fin m → Δ) (j : ℕ) : ShDec D δ j =
    Submodule.span ℝ {x | ∃ I : Fin j → Fin m, StrictMono I ∧
      x = decoTerm (δ ∘ I) (D.wall ∘ I)} := by
  rw [ShDec, decoPl, Basis.constr_range]
  congr 1
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono, rfl⟩
  · rintro ⟨I, hI, rfl⟩
    refine ⟨Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono I hI), ?_⟩
    simp only [Equiv.symm_apply_apply]
    rfl

/-- **Definition 2.1**, last sentence: `Sh_dec^0` has dimension one. -/
theorem finrank_ShDec_zero (D : WallData (Fin m) V) (δ : Fin m → Δ) :
    finrank ℝ (ShDec D δ 0) = 1 := by
  have h1 : {x | ∃ I : Fin 0 → Fin m, StrictMono I ∧ x = decoTerm (δ ∘ I) (D.wall ∘ I)} =
      {decoTerm (Fin.elim0 : Fin 0 → Δ) (Fin.elim0 : Fin 0 → Dual ℝ V)} := by
    ext x
    constructor
    · rintro ⟨I, -, rfl⟩
      exact congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    · rintro rfl
      exact ⟨Fin.elim0, fun i => i.elim0,
        congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  rw [ShDec_eq_span, h1]
  refine finrank_span_singleton fun h => ?_
  have h2 := congrArg (TensorProduct.lift ((LinearMap.lsmul ℝ ℝ).compl₁₂
    (exteriorPower.zeroEquiv ℝ (Dual ℝ V)).toLinearMap (Finsupp.lapply Fin.elim0))) h
  rw [decoTerm, TensorProduct.lift.tmul, map_zero] at h2
  simp at h2

/-- **Definition 2.1**, last sentence: `Sh_dec^1` is the span of the `L_i⁻ ⊗ [δ_i]`. Here `⋀^1 V₋*`
is a copy of `V₋*`. -/
theorem ShDec_one (D : WallData (Fin m) V) (δ : Fin m → Δ) : ShDec D δ 1 =
    Submodule.span ℝ (Set.range fun i => decoTerm (fun _ : Fin 1 => δ i) fun _ => D.wall i) := by
  rw [ShDec_eq_span]
  congr 1
  ext x
  constructor
  · rintro ⟨I, -, rfl⟩
    refine ⟨I 0, congrArg₂ _ (funext fun r => ?_) (funext fun r => ?_)⟩ <;>
      rw [Subsingleton.elim r 0] <;> rfl
  · rintro ⟨i, rfl⟩
    exact ⟨fun _ => i, Subsingleton.strictMono _, rfl⟩

/-! ### Unordered words -/

/-- The multiset of the letters of a word. -/
def unordered {j : ℕ} (w : Fin j → Δ) : Multiset Δ := Finset.univ.val.map w

lemma unordered_perm {j : ℕ} (w : Fin j → Δ) (σ : Equiv.Perm (Fin j)) :
    unordered (w ∘ σ) = unordered w := by
  have h : (Finset.univ : Finset (Fin j)).val.map σ = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv σ)
  rw [unordered, ← Multiset.map_map, h, unordered]

/-- The decorated shadow tower with unordered words: the image of `Sh_dec^j` under the map that
forgets the order of the letters in a word. -/
noncomputable def ShSym (D : WallData (Fin m) V) (δ : Fin m → Δ) (j : ℕ) :
    Submodule ℝ (⋀[ℝ]^j (Dual ℝ V) ⊗[ℝ] (Multiset Δ →₀ ℝ)) :=
  (ShDec D δ j).map (LinearMap.lTensor _ (Finsupp.lmapDomain ℝ ℝ unordered))

lemma ShSym_eq_span (D : WallData (Fin m) V) (δ : Fin m → Δ) (j : ℕ) : ShSym D δ j =
    Submodule.span ℝ {x | ∃ I : Fin j → Fin m, StrictMono I ∧
      x = decoTerm (unordered (δ ∘ I)) (D.wall ∘ I)} := by
  have h : ∀ I : Fin j → Fin m, LinearMap.lTensor _ (Finsupp.lmapDomain ℝ ℝ unordered)
      (decoTerm (δ ∘ I) (D.wall ∘ I)) = decoTerm (unordered (δ ∘ I)) (D.wall ∘ I) := fun I => by
    rw [decoTerm, LinearMap.lTensor_tmul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  rw [ShSym, ShDec_eq_span, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨I, hI, rfl⟩, rfl⟩
    exact ⟨I, hI, h I⟩
  · rintro ⟨I, hI, rfl⟩
    exact ⟨_, ⟨I, hI, rfl⟩, h I⟩

/-! ### Reordering and expansion -/

/-- A permutation of the factors changes `(v_1 ∧ ⋯ ∧ v_j) ⊗ [w]` by a sign. -/
lemma decoTerm_mem_of_perm {j : ℕ} {P : Submodule ℝ (⋀[ℝ]^j (Dual ℝ V) ⊗[ℝ] (X →₀ ℝ))} {w : X}
    {v : Fin j → Dual ℝ V} (σ : Equiv.Perm (Fin j)) (h : decoTerm w (v ∘ σ) ∈ P) :
    decoTerm w v ∈ P := by
  have h1 : ιMulti ℝ j (v ∘ σ) = Equiv.Perm.sign σ • ιMulti ℝ j v := AlternatingMap.map_perm _ _ _
  rw [decoTerm, h1] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h2 | h2
  · rwa [h2, one_smul] at h
  · rw [h2, Units.neg_smul, one_smul, TensorProduct.neg_tmul] at h
    exact neg_mem_iff.1 h

/-- Every family of walls is, up to a permutation, an increasing one, or its wedge is zero. -/
lemma decoTerm_mem_of_sort (D : WallData (Fin m) V) {j : ℕ}
    {P : Submodule ℝ (⋀[ℝ]^j (Dual ℝ V) ⊗[ℝ] (X →₀ ℝ))} {w : X} (I : Fin j → Fin m)
    (h : StrictMono (I ∘ Tuple.sort I) → decoTerm w (D.wall ∘ I ∘ Tuple.sort I) ∈ P) :
    decoTerm w (D.wall ∘ I) ∈ P := by
  by_cases hI : Function.Injective I
  · exact decoTerm_mem_of_perm (Tuple.sort I)
      (h ((Tuple.monotone_sort I).strictMono_of_injective (hI.comp (Equiv.injective _))))
  · have h1 : ιMulti ℝ j (D.wall ∘ I) = 0 :=
      AlternatingMap.map_eq_zero_of_not_injective _ _ fun h => hI h.of_comp
    rw [decoTerm, h1, TensorProduct.zero_tmul]
    exact zero_mem _

/-- For unordered words every family of walls, increasing or not, gives an element of the tower. -/
lemma term_mem_ShSym (D : WallData (Fin m) V) (δ : Fin m → Δ) {j : ℕ} (I : Fin j → Fin m) :
    decoTerm (unordered (δ ∘ I)) (D.wall ∘ I) ∈ ShSym D δ j := by
  refine decoTerm_mem_of_sort D I fun h => ?_
  rw [ShSym_eq_span, ← unordered_perm (δ ∘ I) (Tuple.sort I)]
  exact Submodule.subset_span ⟨_, h, rfl⟩

/-- For ordered words the same holds if the letters `δ_1 ≤ ⋯ ≤ δ_m` are sorted and the word is. -/
lemma term_mem_ShDec [LinearOrder Δ] (D : WallData (Fin m) V) {δ : Fin m → Δ} (hδ : Monotone δ)
    {j : ℕ} {I : Fin j → Fin m} (hI : Monotone (δ ∘ I)) :
    decoTerm (δ ∘ I) (D.wall ∘ I) ∈ ShDec D δ j := by
  refine decoTerm_mem_of_sort D I fun h => ?_
  have h1 : (δ ∘ I) ∘ Tuple.sort I = (δ ∘ I) ∘ (1 : Equiv.Perm (Fin j)) :=
    Tuple.unique_monotone (hδ.comp h.monotone) hI
  rw [ShDec_eq_span]
  exact Submodule.subset_span ⟨_, h, congrArg₂ _ h1.symm rfl⟩

/-- If a multilinear map sends the products of the sets `S_r` into a subspace, it sends the products
of their spans into it. -/
lemma multilinear_mem {W Y : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup Y] [Module ℝ Y]
    {j : ℕ} (f : MultilinearMap ℝ (fun _ : Fin j => W) Y) (S : Fin j → Set W) (P : Submodule ℝ Y)
    (h : ∀ v, (∀ r, v r ∈ S r) → f v ∈ P) (v : Fin j → W)
    (hv : ∀ r, v r ∈ Submodule.span ℝ (S r)) : f v ∈ P := by
  have key : ∀ (t : Finset (Fin j)) (v : Fin j → W), (∀ r ∈ t, v r ∈ Submodule.span ℝ (S r)) →
      (∀ r, r ∉ t → v r ∈ S r) → f v ∈ P := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun v _ h2 => h v fun r => h2 r (Finset.notMem_empty r)
    | insert a t ha ih =>
      intro v h1 h2
      have h3 : ∀ x ∈ Submodule.span ℝ (S a), f (Function.update v a x) ∈ P := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          refine ih _ (fun r hr => ?_) fun r hr => ?_
          · rw [Function.update_of_ne (ne_of_mem_of_not_mem hr ha)]
            exact h1 r (Finset.mem_insert_of_mem hr)
          · by_cases h4 : r = a
            · subst h4
              rwa [Function.update_self]
            · rw [Function.update_of_ne h4]
              exact h2 r fun h5 => (Finset.mem_insert.1 h5).elim h4 hr
        | zero => rw [f.map_update_zero]; exact zero_mem _
        | add x y _ _ hx hy => rw [f.map_update_add]; exact add_mem hx hy
        | smul c x _ hx => rw [f.map_update_smul]; exact P.smul_mem _ hx
      have h4 := h3 (v a) (h1 a (Finset.mem_insert_self _ _))
      rwa [Function.update_eq_self] at h4
  exact key Finset.univ v (fun r _ => hv r) fun r hr => absurd (Finset.mem_univ r) hr

/-- The span of the covectors `L_i⁻` of the walls with the letter `d`. -/
def letterSpan (D : WallData (Fin m) V) (δ : Fin m → Δ) (d : Δ) : Submodule ℝ (Dual ℝ V) :=
  Submodule.span ℝ {x | ∃ i, δ i = d ∧ x = D.wall i}

/-- `(v_1 ∧ ⋯ ∧ v_j) ⊗ [w]` lies in a subspace if this holds for all walls in place of the `v_r`,
with the letters `u_1, …, u_j`, and `v_r` is a combination of the walls with the letter `u_r`. -/
lemma decoTerm_mem_of_letters (D : WallData (Fin m) V) (δ : Fin m → Δ) {j : ℕ}
    {P : Submodule ℝ (⋀[ℝ]^j (Dual ℝ V) ⊗[ℝ] (X →₀ ℝ))} {w : X} {u : Fin j → Δ}
    (h : ∀ I : Fin j → Fin m, δ ∘ I = u → decoTerm w (D.wall ∘ I) ∈ P) {v : Fin j → Dual ℝ V}
    (hv : ∀ r, v r ∈ letterSpan D δ (u r)) : decoTerm w v ∈ P := by
  refine multilinear_mem (((TensorProduct.mk ℝ (⋀[ℝ]^j (Dual ℝ V)) (X →₀ ℝ)).flip
    (Finsupp.single w 1)).compMultilinearMap (ιMulti ℝ j).toMultilinearMap)
    (fun r => {x | ∃ i, δ i = u r ∧ x = D.wall i}) P (fun v hv => ?_) v hv
  choose I h1 h2 using hv
  have h3 := h I (funext h1)
  rwa [← show v = D.wall ∘ I from funext h2] at h3

end Tower

/-! ### Theorem 2.2, last sentence -/

section Morphism

variable {A X : Type*} {V W Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup Z] [Module ℝ Z] {m n l : ℕ} {D : Datum A m V} {D' : Datum A n W}
  {D'' : Datum A l Z}

/-- A morphism `T : 𝔇 → 𝔇'` preserves the decorations if for each letter `d` the pullback `T₋*` maps
the span of the `L'_i⁻` with `δ'_i = d` into the span of the `L_i⁻` with `δ_i = d`. -/
def Datum.Hom.PreservesDeco (T : D.Hom D') : Prop :=
  ∀ d, (letterSpan D'.wallData D'.deco d).map T.minusDual ≤ letterSpan D.wallData D.deco d

/-- A morphism preserves the decorations if it pulls back each wall of `𝔇'` to a wall of `𝔇` with
the same letter. -/
lemma Datum.Hom.preservesDeco_of_walls {T : D.Hom D'} (h : ∀ i, ∃ k,
    T.minusDual (D'.wallData.wall i) = D.wallData.wall k ∧ D'.deco i = D.deco k) :
    T.PreservesDeco := fun d => by
  rw [letterSpan, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  obtain ⟨k, h1, h2⟩ := h i
  exact Submodule.subset_span ⟨k, h2 ▸ hi, h1⟩

lemma Datum.Hom.PreservesDeco.id (D : Datum A m V) : (Datum.Hom.id D).PreservesDeco := fun d => by
  rw [Datum.Hom.minusDual_id, Submodule.map_id]

lemma Datum.Hom.PreservesDeco.comp {T : D'.Hom D''} {R : D.Hom D'} (hT : T.PreservesDeco)
    (hR : R.PreservesDeco) : (T.comp R).PreservesDeco := fun d => by
  rw [Datum.Hom.minusDual_comp, Submodule.map_comp]
  exact (Submodule.map_mono (hT d)).trans (hR d)

/-- The pullback `⋀^j T₋* ⊗ id` on `⋀^j (V'₋)* ⊗ 𝒟^j`. -/
noncomputable def decoPull (X : Type*) (T : D.Hom D') (j : ℕ) :
    ⋀[ℝ]^j (Dual ℝ D'.neg) ⊗[ℝ] (X →₀ ℝ) →ₗ[ℝ] ⋀[ℝ]^j (Dual ℝ D.neg) ⊗[ℝ] (X →₀ ℝ) :=
  LinearMap.rTensor _ (exteriorPower.map j T.minusDual)

lemma decoPull_term (T : D.Hom D') {j : ℕ} (w : X) (v : Fin j → Dual ℝ D'.neg) :
    decoPull X T j (decoTerm w v) = decoTerm w (T.minusDual ∘ v) := by
  rw [decoPull, decoTerm, LinearMap.rTensor_tmul, map_apply_ιMulti]
  rfl

lemma decoPull_id (D : Datum A m V) (j : ℕ) :
    decoPull X (Datum.Hom.id D) j = LinearMap.id := by
  rw [decoPull, Datum.Hom.minusDual_id, exteriorPower.map_id, LinearMap.rTensor_id]

lemma decoPull_comp (T : D'.Hom D'') (R : D.Hom D') (j : ℕ) :
    decoPull X (T.comp R) j = decoPull X R j ∘ₗ decoPull X T j := by
  rw [decoPull, Datum.Hom.minusDual_comp, exteriorPower.map_comp, LinearMap.rTensor_comp]
  rfl

/-- For unordered words a morphism that preserves the decorations maps the decorated tower of `𝔇'`
into that of `𝔇`. -/
theorem decoPull_ShSym {T : D.Hom D'} (hT : T.PreservesDeco) (j : ℕ)
    {x : ⋀[ℝ]^j (Dual ℝ D'.neg) ⊗[ℝ] (Multiset (Face × A) →₀ ℝ)}
    (hx : x ∈ ShSym D'.wallData D'.deco j) :
    decoPull _ T j x ∈ ShSym D.wallData D.deco j := by
  rw [ShSym_eq_span] at hx
  refine (Submodule.span_le (p := (ShSym D.wallData D.deco j).comap (decoPull _ T j))).2 ?_ hx
  rintro _ ⟨I, -, rfl⟩
  change decoPull _ T j (decoTerm _ _) ∈ ShSym D.wallData D.deco j
  rw [decoPull_term]
  refine decoTerm_mem_of_letters D.wallData D.deco (u := D'.deco ∘ I) (fun I' h => ?_) fun r => ?_
  · rw [← h]
    exact term_mem_ShSym D.wallData D.deco I'
  · exact hT _ ⟨_, Submodule.subset_span ⟨I r, rfl, rfl⟩, rfl⟩

/-- For ordered words the same holds with the additional hypothesis that the walls of both data are
listed in the order of a linear order on the letters: `δ_1 ≤ ⋯ ≤ δ_m` and `δ'_1 ≤ ⋯ ≤ δ'_n`. -/
theorem pull_ShDec_of_sorted [LinearOrder (Face × A)] (hδ : Monotone D.deco)
    (hδ' : Monotone D'.deco) {T : D.Hom D'} (hT : T.PreservesDeco) (j : ℕ)
    {x : ⋀[ℝ]^j (Dual ℝ D'.neg) ⊗[ℝ] ((Fin j → Face × A) →₀ ℝ)}
    (hx : x ∈ ShDec D'.wallData D'.deco j) :
    decoPull _ T j x ∈ ShDec D.wallData D.deco j := by
  rw [ShDec_eq_span] at hx
  refine (Submodule.span_le (p := (ShDec D.wallData D.deco j).comap (decoPull _ T j))).2 ?_ hx
  rintro _ ⟨I, hI, rfl⟩
  change decoPull _ T j (decoTerm _ _) ∈ ShDec D.wallData D.deco j
  rw [decoPull_term]
  refine decoTerm_mem_of_letters D.wallData D.deco (u := D'.deco ∘ I) (fun I' h => ?_) fun r => ?_
  · rw [← h]
    exact term_mem_ShDec D.wallData hδ (h ▸ hδ'.comp hI.monotone)
  · exact hT _ ⟨_, Submodule.subset_span ⟨I r, rfl, rfl⟩, rfl⟩

end Morphism

section Category

open CategoryTheory Opposite

universe u

/-- The morphisms of `AdmWall` that preserve the decorations. -/
def decoProp (A : Type u) : MorphismProperty (AdmWall A) :=
  fun D D' (T : D.datum.Hom D'.datum) => T.PreservesDeco

instance (A : Type u) : (decoProp A).IsMultiplicative where
  id_mem D := Datum.Hom.PreservesDeco.id D.datum
  comp_mem _ _ hR hT := Datum.Hom.PreservesDeco.comp hT hR

/-- The decoration-preserving subcategory of `AdmWall`: all data, with the morphisms that preserve
the decorations. -/
abbrev DecoWall (A : Type u) := WideSubcategory (decoProp A)

/-- A morphism of the decoration-preserving subcategory, as a morphism of data. -/
abbrev decoHom {A : Type u} {D D' : DecoWall A} (T : D ⟶ D') : D.obj.datum.Hom D'.obj.datum := T.hom

/-- The decorated shadow functor with unordered words: `𝔇 ↦ Sh_dec^•(𝔇)`, and on a morphism `T` the
restriction of `⋀^j T₋* ⊗ id`. -/
noncomputable def decoFunctor (A : Type u) : (DecoWall A)ᵒᵖ ⥤ GradedObject ℕ (ModuleCat.{u} ℝ) where
  obj D j := ModuleCat.of ℝ (ShSym D.unop.obj.datum.wallData D.unop.obj.datum.deco j)
  map T j := ModuleCat.ofHom ((decoPull _ (decoHom T.unop) j).restrict
    fun _ h => decoPull_ShSym T.unop.property j h)
  map_id D := funext fun j => by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact LinearMap.congr_fun (decoPull_id D.unop.obj.datum j) x.1
  map_comp T R := funext fun j => by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact LinearMap.congr_fun (decoPull_comp (decoHom T.unop) (decoHom R.unop) j) x.1

/-- A variant of **Theorem 2.2** (Theorem A), last sentence, which is not in the paper: with
unordered words the assignment `𝔇 ↦ Sh_dec^•(𝔇)` is a contravariant functor on the
decoration-preserving subcategory, for walls listed in any order. A morphism `T` acts by the
restriction of `⋀^j T₋* ⊗ id`. With ordered words the order of the walls matters, by
`decorated_ordered_fails`. -/
theorem decorated_functoriality (A : Type u) :
    (∀ (D : DecoWall A) (j : ℕ), (decoFunctor A).obj (op D) j =
      ModuleCat.of ℝ (ShSym D.obj.datum.wallData D.obj.datum.deco j)) ∧
    ∀ {D D' : DecoWall A} (T : D ⟶ D') (j : ℕ)
      (x : ShSym D'.obj.datum.wallData D'.obj.datum.deco j),
      (((decoFunctor A).map T.op j).hom x : ShSym D.obj.datum.wallData D.obj.datum.deco j).1 =
        decoPull _ (decoHom T) j x.1 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- The data whose walls are listed in the order of a given linear order on the letters. -/
def sortedProp (A : Type u) [LinearOrder (Face × A)] : ObjectProperty (DecoWall A) :=
  fun D => Monotone D.obj.datum.deco

/-- The decorated shadow functor with ordered words, on the data with sorted walls. -/
noncomputable def sortedFunctor (A : Type u) [LinearOrder (Face × A)] :
    (sortedProp A).FullSubcategoryᵒᵖ ⥤ GradedObject ℕ (ModuleCat.{u} ℝ) where
  obj D j := ModuleCat.of ℝ (ShDec D.unop.obj.obj.datum.wallData D.unop.obj.obj.datum.deco j)
  map {D D'} T j := ModuleCat.ofHom ((decoPull _ (decoHom T.unop.hom) j).restrict
    fun _ h => pull_ShDec_of_sorted D'.unop.property D.unop.property T.unop.hom.property j h)
  map_id D := funext fun j => by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact LinearMap.congr_fun (decoPull_id D.unop.obj.obj.datum j) x.1
  map_comp T R := funext fun j => by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact LinearMap.congr_fun (decoPull_comp (decoHom T.unop.hom) (decoHom R.unop.hom) j) x.1

/-- **Theorem 2.2** (Theorem A), last sentence: the assignment `𝔇 ↦ Sh_dec^•(𝔇)` is a contravariant
functor on the data whose walls are listed according to a linear order on the letters,
`δ_1 ≤ ⋯ ≤ δ_m`, with the morphisms that preserve the decorations. A morphism `T` acts by the
restriction of `⋀^j T₋* ⊗ id`. -/
theorem sorted_functoriality (A : Type u) [LinearOrder (Face × A)] :
    (∀ (D : (sortedProp A).FullSubcategory) (j : ℕ), (sortedFunctor A).obj (op D) j =
      ModuleCat.of ℝ (ShDec D.obj.obj.datum.wallData D.obj.obj.datum.deco j)) ∧
    ∀ {D D' : (sortedProp A).FullSubcategory} (T : D ⟶ D') (j : ℕ)
      (x : ShDec D'.obj.obj.datum.wallData D'.obj.obj.datum.deco j),
      (((sortedFunctor A).map T.op j).hom x :
        ShDec D.obj.obj.datum.wallData D.obj.obj.datum.deco j).1 =
          decoPull _ (decoHom T.hom) j x.1 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end Category

/-! ### Ordered words -/

section Counterexample

variable {A : Type*}

/-- The lattice `ℤ²` with `Q(x) = -(x_0² + x_1²)`, `V₋ = V`, `𝓑 = 1`, level `1` and two walls, the
coordinates `x_0` with the letter `a` and `x_1` with the letter `b`, listed in the order given by a
permutation `s` of the indices. -/
noncomputable def planeDatum (a b : Face × A) (s : Equiv.Perm (Fin 2)) :
    Datum A 2 (Fin 2 → ℝ) where
  lat := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))
  isLattice := ⟨2, Pi.basisFun ℝ (Fin 2), rfl⟩
  quad := -(QuadraticMap.sq.comp (LinearMap.proj 0) + QuadraticMap.sq.comp (LinearMap.proj 1))
  quad_rational x hx := by
    rw [(Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ] at hx
    obtain ⟨c, hc⟩ := hx 0
    obtain ⟨d, hd⟩ := hx 1
    simp only [Pi.basisFun_repr, algebraMap_int_eq, eq_intCast] at hc hd
    exact ⟨-(c * c + d * d), by simp [← hc, ← hd]⟩
  neg := ⊤
  wall i := LinearMap.proj (s i)
  deco i := ![a, b] (s i)
  coeff _ := 1
  level := 1
  level_pos := one_pos
  level_wall i x hx := by
    rw [(Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ] at hx
    obtain ⟨c, hc⟩ := hx (s i)
    simp only [Pi.basisFun_repr, algebraMap_int_eq, eq_intCast] at hc
    exact ⟨c, by rw [LinearMap.proj_apply, ← hc]; push_cast; ring⟩

/-- The identity of `ℤ²` as a morphism between the data with the two orders of the walls. -/
noncomputable def planeHom (a b : Face × A) :
    (planeDatum a b 1).Hom (planeDatum a b (Equiv.swap 0 1)) where
  toLin := LinearMap.id
  map_lat _ h := h
  quad_eq _ _ := rfl
  map_neg _ h := h
  pullback := by
    rw [WallData.S_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact (planeDatum a b 1).wallData.wall_mem_S (Equiv.swap 0 1 i)

/-- The coefficient of the word `w`. -/
noncomputable def wordCoeff {V X : Type*} [AddCommGroup V] [Module ℝ V] (j : ℕ) (w : X) :
    ⋀[ℝ]^j (Dual ℝ V) ⊗[ℝ] (X →₀ ℝ) →ₗ[ℝ] ⋀[ℝ]^j (Dual ℝ V) :=
  (TensorProduct.rid ℝ _).toLinearMap ∘ₗ LinearMap.lTensor _ (Finsupp.lapply w)

lemma wordCoeff_term {V X : Type*} [AddCommGroup V] [Module ℝ V] {j : ℕ} (w u : X)
    (v : Fin j → Dual ℝ V) :
    wordCoeff j w (decoTerm u v) = Finsupp.single u (1 : ℝ) w • ιMulti ℝ j v := by
  rw [wordCoeff, LinearMap.comp_apply, decoTerm, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul, Finsupp.lapply_apply]

/-- **Theorem 2.2**, last sentence: the order of the walls matters, because the words are ordered.
Let `a ≠ b` be two letters. Let `𝔇` be the lattice `ℤ²` with the walls `x_0`, `x_1` and the letters
`a`, `b`, and let `𝔇'` be the same with the walls listed as `x_1`, `x_0`, with the letters `b`, `a`.
The identity is a morphism `𝔇 → 𝔇'`. It pulls back each wall of `𝔇'` to a wall of `𝔇` with the same
letter, so it preserves the decorations. But the pullback of
`(x_1 ∧ x_0) ⊗ [b, a] ∈ Sh_dec^2(𝔇')` does not lie in `Sh_dec^2(𝔇)`, which is spanned by
`(x_0 ∧ x_1) ⊗ [a, b]`. -/
theorem decorated_ordered_fails {a b : Face × A} (hab : a ≠ b) :
    (∀ i, (planeHom a b).minusDual ((planeDatum a b (Equiv.swap 0 1)).wallData.wall i) =
        (planeDatum a b 1).wallData.wall (Equiv.swap 0 1 i) ∧
      (planeDatum a b (Equiv.swap 0 1)).deco i = (planeDatum a b 1).deco (Equiv.swap 0 1 i)) ∧
    (planeHom a b).PreservesDeco ∧
      ∃ x ∈ ShDec (planeDatum a b (Equiv.swap 0 1)).wallData
          (planeDatum a b (Equiv.swap 0 1)).deco 2,
        decoPull _ (planeHom a b) 2 x ∉
          ShDec (planeDatum a b 1).wallData (planeDatum a b 1).deco 2 := by
  have h0 : ∀ i, (planeHom a b).minusDual ((planeDatum a b (Equiv.swap 0 1)).wallData.wall i) =
        (planeDatum a b 1).wallData.wall (Equiv.swap 0 1 i) ∧
      (planeDatum a b (Equiv.swap 0 1)).deco i = (planeDatum a b 1).deco (Equiv.swap 0 1 i) :=
    fun i => ⟨rfl, rfl⟩
  refine ⟨h0, Datum.Hom.preservesDeco_of_walls fun i => ⟨_, h0 i⟩,
    decoTerm ((planeDatum a b (Equiv.swap 0 1)).deco ∘ id)
      ((planeDatum a b (Equiv.swap 0 1)).wallData.wall ∘ id), ?_, ?_⟩
  · rw [ShDec_eq_span]
    exact Submodule.subset_span ⟨id, strictMono_id, rfl⟩
  · rw [decoPull_term, Function.comp_id, Function.comp_id]
    let w : Fin 2 → Face × A := (planeDatum a b (Equiv.swap 0 1)).deco
    let v : Fin 2 → Dual ℝ (planeDatum a b 1).neg :=
      (planeHom a b).minusDual ∘ (planeDatum a b (Equiv.swap 0 1)).wallData.wall
    change ¬ decoTerm w v ∈ ShDec (planeDatum a b 1).wallData (planeDatum a b 1).deco 2
    intro h
    have h1 : ShDec (planeDatum a b 1).wallData (planeDatum a b 1).deco 2 ≤
        LinearMap.ker (wordCoeff 2 w) := by
      rw [ShDec_eq_span, Submodule.span_le]
      rintro _ ⟨I, hI, rfl⟩
      have h2 : I = id := by
        have h3 : I 0 < I 1 := hI (by decide)
        funext i
        fin_cases i <;> simp <;> omega
      change wordCoeff 2 w _ = 0
      rw [wordCoeff_term, h2, Finsupp.single_eq_of_ne, zero_smul]
      intro h3
      have h4 := congrFun h3 0
      simp [w, planeDatum] at h4
      exact hab h4.symm
    have h5 : wordCoeff 2 w (decoTerm w v) = 0 := h1 h
    rw [wordCoeff_term, Finsupp.single_eq_same, one_smul] at h5
    refine (wedge_ne_zero_iff v).2 ?_ h5
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h6 : ∀ y : Fin 2 → ℝ, g 0 * y 1 + g 1 * y 0 = 0 := fun y => by
      have h7 := LinearMap.congr_fun hg (⟨y, trivial⟩ : (planeDatum a b 1).neg)
      rw [Fin.sum_univ_two] at h7
      exact h7
    have h8 := h6 (Pi.single 1 1)
    have h9 := h6 (Pi.single 0 1)
    rw [Pi.single_eq_same, Pi.single_eq_of_ne zero_ne_one, mul_one, mul_zero, add_zero] at h8
    rw [Pi.single_eq_same, Pi.single_eq_of_ne one_ne_zero, mul_one, mul_zero, zero_add] at h9
    intro i
    fin_cases i
    · exact h8
    · exact h9

end Counterexample

end MockEnding
