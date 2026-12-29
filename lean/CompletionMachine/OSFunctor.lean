/-
"Ramanujan's Completion Machine", Remark 4.4: the map of Orlik-Solomon algebras induced by a
morphism that sends each wall of the target to one wall of the source, or to zero.

Let `φ` be the pullback of covectors, with `φ(L'_j) = L_{σ(j)}` or `φ(L'_j) = 0`. The algebra map
`⋀ℝ^{m'} → ⋀ℝ^m` with `e_j ↦ e_{σ(j)}` or `e_j ↦ 0` sends the boundary of a circuit of `L'` into the
ideal `I_OS` of `L`: the images of the covectors of the circuit are dependent, and for a dependent
family both the wedge `e_{c_0} ∧ ⋯ ∧ e_{c_k}` and its boundary are in `I_OS`
(`wedge_mem_osIdeal`).

The hypothesis asks that a wall that is sent to zero is not itself zero. If `L'_j = 0`, then
`{j}` is a circuit with the boundary `1`, so `OS(L') = 0`, and there is no algebra map from it to a
nonzero algebra (`os_zero_wall`).
-/
import CompletionMachine.LoweringComplex
import CompletionMachine.OrlikSolomon
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

namespace CompletionMachine

open Module

/-! ### Dependent families and the Orlik-Solomon ideal -/

section Ideal

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module ℝ W]

/-- The boundary of a family of indices is the contraction of its wedge with `e_i ↦ 1`. -/
lemma circuitBoundary_eq_contract {k : ℕ} (c : Fin (k + 1) → ι) :
    circuitBoundary c = contract (sumForm ι)
      (ExteriorAlgebra.ιMulti ℝ (k + 1) fun s => (Pi.single (c s) 1 : ι → ℝ)) := by
  rw [contract_ιMulti, circuitBoundary]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sumForm_single, mul_one]
  rfl

omit [Fintype ι] in
/-- If the covectors `L_{c_0}, …, L_{c_k}` are linearly dependent, then `e_{c_0} ∧ ⋯ ∧ e_{c_k}` and
its boundary are in `I_OS`. The indices can be repeated. -/
theorem wedge_mem_osIdeal [Finite ι] {L : ι → W} {k : ℕ} (c : Fin (k + 1) → ι)
    (h : ¬ LinearIndependent ℝ (L ∘ c)) :
    ExteriorAlgebra.ιMulti ℝ (k + 1) (fun s => (Pi.single (c s) 1 : ι → ℝ)) ∈ osIdeal L ∧
      circuitBoundary c ∈ osIdeal L := by
  have := Fintype.ofFinite ι
  induction k with
  | zero =>
    have hc : IsCircuit L c :=
      ⟨fun a b _ => Subsingleton.elim (α := Fin 1) a b, h, fun r => linearIndependent_empty_type⟩
    have h1 := circuitBoundary_mem hc
    refine ⟨?_, h1⟩
    have h2 : circuitBoundary c = 1 := by simp [circuitBoundary]
    rw [h2] at h1
    rw [(Ideal.eq_top_iff_one _).2 h1]
    exact Submodule.mem_top
  | succ k ih =>
    set w : Fin (k + 1 + 1) → ι → ℝ := fun s => Pi.single (c s) 1 with hw
    by_cases hinj : Function.Injective c
    swap
    · have h1 : ExteriorAlgebra.ιMulti ℝ (k + 1 + 1) w = 0 :=
        ExteriorAlgebra.ιMulti_eq_zero_of_not_inj fun h2 => hinj fun a b hab =>
          h2 (by simp only [hw, hab])
      rw [circuitBoundary_eq_contract, h1, map_zero]
      exact ⟨zero_mem _, zero_mem _⟩
    by_cases hc : ∀ r : Fin (k + 1 + 1), LinearIndependent ℝ (L ∘ c ∘ r.succAbove)
    · have h1 := circuitBoundary_mem (L := L) ⟨hinj, h, hc⟩
      refine ⟨?_, h1⟩
      -- `e_{c_0} ∧ ∂e_c = e_c`
      have h2 := contract_homotopy (sumForm ι) (sumForm_single (c 0))
        (ExteriorAlgebra.ιMulti ℝ (k + 1 + 1) w)
      have h3 : ExteriorAlgebra.ι ℝ (Pi.single (c 0) 1 : ι → ℝ) *
          ExteriorAlgebra.ιMulti ℝ (k + 1 + 1) w = 0 := by
        rw [ExteriorAlgebra.ιMulti_succ_apply, ← mul_assoc]
        change ExteriorAlgebra.ι ℝ (w 0) * ExteriorAlgebra.ι ℝ (w 0) * _ = 0
        rw [ExteriorAlgebra.ι_sq_zero, zero_mul]
      rw [h3, map_zero, zero_add, ← circuitBoundary_eq_contract] at h2
      rw [← h2]
      exact Ideal.mul_mem_left _ _ h1
    · push Not at hc
      obtain ⟨r, hr⟩ := hc
      obtain ⟨h1, h2⟩ := ih (c ∘ r.succAbove) hr
      have h3 : ExteriorAlgebra.ιMulti ℝ (k + 1 + 1) w =
          (-1 : ℝ) ^ (r : ℕ) • (ExteriorAlgebra.ι ℝ (Pi.single (c r) 1 : ι → ℝ) *
            ExteriorAlgebra.ιMulti ℝ (k + 1)
              fun s => (Pi.single ((c ∘ r.succAbove) s) 1 : ι → ℝ)) := by
        have h4 : w = r.insertNth (w r) (w ∘ r.succAbove) := by
          rw [Fin.eq_insertNth_iff]; exact ⟨rfl, rfl⟩
        conv_lhs => rw [h4, AlternatingMap.map_insertNth, ExteriorAlgebra.ιMulti_succ_apply]
        rcases neg_one_pow_eq_or ℝ (r : ℕ) with h5 | h5 <;>
          rcases neg_one_pow_eq_or ℤ (r : ℕ) with h6 | h6
        · rw [h5, h6, one_smul, one_smul]; rfl
        · exfalso
          have := congrArg (Int.cast : ℤ → ℝ) h6
          push_cast at this
          rw [h5] at this
          norm_num at this
        · exfalso
          have := congrArg (Int.cast : ℤ → ℝ) h6
          push_cast at this
          rw [h5] at this
          norm_num at this
        · rw [h5, h6, neg_smul, neg_smul, one_smul, one_smul]; rfl
      have h4 : ∀ x ∈ osIdeal L, (-1 : ℝ) ^ (r : ℕ) • x ∈ osIdeal L := fun x hx => by
        rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hx
      refine ⟨by rw [h3]; exact h4 _ (Ideal.mul_mem_left _ _ h1), ?_⟩
      rw [circuitBoundary_eq_contract]
      change contract (sumForm ι) (ExteriorAlgebra.ιMulti ℝ (k + 1 + 1) w) ∈ _
      rw [h3, map_smul, contract_ι_mul, sumForm_single, one_smul, ← circuitBoundary_eq_contract]
      exact h4 _ (sub_mem h1 (Ideal.mul_mem_left _ _ h2))

end Ideal

/-! ### The induced map -/

section Induced

variable {ι κ ν W W' W'' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W']
  [AddCommGroup W''] [Module ℝ W'']

/-- **Remark 4.4**, the hypothesis: the linear map `φ` sends each covector `L'_j` to the covector
`L_{σ(j)}`, or to zero (`σ(j) = none`). In the second case `L'_j` is not zero. -/
structure IsAtomMap (L : ι → W) (L' : κ → W') (φ : W' →ₗ[ℝ] W) (σ : κ → Option ι) : Prop where
  map_some : ∀ j i, σ j = some i → φ (L' j) = L i
  map_none : ∀ j, σ j = none → φ (L' j) = 0
  ne_zero : ∀ j, σ j = none → L' j ≠ 0

/-- The basis vector `e_{σ(j)}`, or `0` if `σ(j) = none`. -/
def atomVec : Option ι → ι → ℝ
  | some i => Pi.single i 1
  | none => 0

/-- The linear map `ℝ^{m'} → ℝ^m` with `e_j ↦ e_{σ(j)}` or `e_j ↦ 0`. -/
noncomputable def atomLin (σ : κ → Option ι) : (κ → ℝ) →ₗ[ℝ] ι → ℝ :=
  Fintype.linearCombination ℝ fun j => atomVec (σ j)

omit [Fintype ι] in
lemma atomLin_single (σ : κ → Option ι) (j : κ) : atomLin σ (Pi.single j 1) = atomVec (σ j) := by
  rw [atomLin, Fintype.linearCombination_apply_single, one_smul]

omit [Fintype ι] in
/-- **Remark 4.4**: `⋀ℝ^{m'} → ⋀ℝ^m` sends the boundary of every circuit of `L'` into `I_OS(L)`. -/
theorem map_circuitBoundary_mem [Finite ι] {L : ι → W} {L' : κ → W'} {φ : W' →ₗ[ℝ] W}
    {σ : κ → Option ι} (h : IsAtomMap L L' φ σ) {k : ℕ} {c : Fin (k + 1) → κ}
    (hc : IsCircuit L' c) :
    ExteriorAlgebra.map (atomLin σ) (circuitBoundary c) ∈ osIdeal L := by
  let w : Fin (k + 1) → ι → ℝ := fun s => atomVec (σ (c s))
  have hw : ExteriorAlgebra.map (atomLin σ) (circuitBoundary c) = ∑ r : Fin (k + 1),
      (-1 : ℝ) ^ (r : ℕ) • ExteriorAlgebra.ιMulti ℝ k (w ∘ r.succAbove) := by
    rw [circuitBoundary, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, ExteriorAlgebra.map_apply_ιMulti]
    congr 2
    funext s
    exact atomLin_single σ _
  -- a relation of the circuit
  obtain ⟨a, ha, s₁, hs₁⟩ := Fintype.not_linearIndependent_iff.1 hc.2.1
  have hφ : ∑ s, a s • φ (L' (c s)) = 0 := by
    have h1 := congrArg φ ha
    simpa only [map_sum, map_smul, map_zero, Function.comp_apply] using h1
  by_cases hn : ∃ s₀, σ (c s₀) = none
  · obtain ⟨s₀, hs₀⟩ := hn
    have h0 : w s₀ = 0 := by simp only [w, hs₀]; rfl
    rw [hw, Finset.sum_eq_single s₀]
    rotate_left
    · intro r _ hr
      obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq (Ne.symm hr)
      rw [(ExteriorAlgebra.ιMulti ℝ k).map_coord_zero t, smul_zero]
      rw [Function.comp_apply, ht, h0]
    · exact fun h => absurd (Finset.mem_univ _) h
    rw [Algebra.smul_def]
    refine Ideal.mul_mem_left _ _ ?_
    by_cases hn' : ∃ t, σ (c (s₀.succAbove t)) = none
    · obtain ⟨t, ht⟩ := hn'
      rw [(ExteriorAlgebra.ιMulti ℝ k).map_coord_zero t]
      · exact zero_mem _
      · simp only [w, Function.comp_apply, ht]; rfl
    push Not at hn'
    choose τ hτ using fun t => Option.ne_none_iff_exists'.1 (hn' t)
    -- some coefficient of the relation outside `s₀` is not zero
    have h1 : ∃ t, a (s₀.succAbove t) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h2 : a s₀ • L' (c s₀) = 0 := by
        rw [← ha, Fin.sum_univ_succAbove _ s₀]
        simp [hcon]
      rcases smul_eq_zero.1 h2 with h3 | h3
      · rcases Fin.eq_self_or_eq_succAbove s₀ s₁ with h4 | ⟨t, h4⟩
        · exact hs₁ (h4 ▸ h3)
        · exact hs₁ (h4 ▸ hcon t)
      · exact h.ne_zero _ hs₀ h3
    obtain ⟨t₀, ht₀⟩ := h1
    have hdep : ¬ LinearIndependent ℝ (L ∘ τ) := by
      rw [Fintype.not_linearIndependent_iff]
      refine ⟨fun t => a (s₀.succAbove t), ?_, t₀, ht₀⟩
      rw [Fin.sum_univ_succAbove _ s₀, h.map_none _ hs₀, smul_zero, zero_add] at hφ
      rw [← hφ]
      exact Finset.sum_congr rfl fun t _ => by rw [h.map_some _ _ (hτ t)]; rfl
    have hwτ : w ∘ s₀.succAbove = fun t => Pi.single (τ t) 1 := by
      funext t
      simp only [w, Function.comp_apply, hτ t]; rfl
    rw [hwτ]
    obtain _ | k := k
    · exact absurd linearIndependent_empty_type hdep
    · exact (wedge_mem_osIdeal τ hdep).1
  · push Not at hn
    choose τ hτ using fun s => Option.ne_none_iff_exists'.1 (hn s)
    have hdep : ¬ LinearIndependent ℝ (L ∘ τ) := by
      rw [Fintype.not_linearIndependent_iff]
      refine ⟨a, ?_, s₁, hs₁⟩
      rw [← hφ]
      exact Finset.sum_congr rfl fun t _ => by rw [h.map_some _ _ (hτ t)]; rfl
    have hwτ : w = fun t => Pi.single (τ t) 1 := by
      funext t
      simp only [w, hτ t]; rfl
    rw [hw, hwτ]
    exact (wedge_mem_osIdeal τ hdep).2

/-- **Remark 4.4**: the algebra map `OS(L') → OS(L)` with `e_j ↦ e_{σ(j)}` or `e_j ↦ 0`. -/
noncomputable def osInduced {L : ι → W} {L' : κ → W'} {φ : W' →ₗ[ℝ] W} {σ : κ → Option ι}
    (h : IsAtomMap L L' φ σ) : OS L' →ₐ[ℝ] OS L :=
  Ideal.Quotient.liftₐ (osIdeal L')
    ((Ideal.Quotient.mkₐ ℝ (osIdeal L)).comp (ExteriorAlgebra.map (atomLin σ))) fun _ hx =>
      osIdeal_le_ker _ (fun _ _ hc => Ideal.Quotient.eq_zero_iff_mem.2
        (map_circuitBoundary_mem h hc)) hx

/-- The class of `e_i` in the Orlik-Solomon algebra. -/
noncomputable def osGen (L : ι → W) (i : ι) : OS L :=
  Ideal.Quotient.mk (osIdeal L) (ExteriorAlgebra.ι ℝ (Pi.single i 1))

lemma osInduced_mk {L : ι → W} {L' : κ → W'} {φ : W' →ₗ[ℝ] W} {σ : κ → Option ι}
    (h : IsAtomMap L L' φ σ) (x : ExteriorAlgebra ℝ (κ → ℝ)) :
    osInduced h (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (ExteriorAlgebra.map (atomLin σ) x) := rfl

/-- The induced map on the generators. -/
theorem osInduced_gen {L : ι → W} {L' : κ → W'} {φ : W' →ₗ[ℝ] W} {σ : κ → Option ι}
    (h : IsAtomMap L L' φ σ) (j : κ) :
    (∀ i, σ j = some i → osInduced h (osGen L' j) = osGen L i) ∧
      (σ j = none → osInduced h (osGen L' j) = 0) := by
  have h1 : osInduced h (osGen L' j) =
      Ideal.Quotient.mk _ (ExteriorAlgebra.ι ℝ (atomVec (σ j))) := by
    rw [osGen, osInduced_mk, ExteriorAlgebra.map_apply_ι, atomLin_single]
  refine ⟨fun i hi => ?_, fun hi => ?_⟩
  · rw [h1, hi]; rfl
  · rw [h1, hi, atomVec, map_zero, map_zero]

omit [Fintype ι] in
/-- Two algebra maps from an Orlik-Solomon algebra are equal if they agree on the generators. -/
lemma os_hom_ext [Finite ι] {L : ι → W} {B : Type*} [Ring B] [Algebra ℝ B] {f g : OS L →ₐ[ℝ] B}
    (h : ∀ i, f (osGen L i) = g (osGen L i)) : f = g := by
  refine Ideal.Quotient.algHom_ext _ (ExteriorAlgebra.hom_ext ?_)
  refine (Pi.basisFun ℝ ι).ext fun i => ?_
  rw [Pi.basisFun_apply]
  exact h i

/-- **Remark 4.4**: the induced map respects the grading. -/
theorem osInduced_graded {L : ι → W} {L' : κ → W'} {φ : W' →ₗ[ℝ] W} {σ : κ → Option ι}
    (h : IsAtomMap L L' φ σ) (j : ℕ) {x : OS L'} (hx : x ∈ osPiece L' j) :
    osInduced h x ∈ osPiece L j := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨exteriorPower.map j (atomLin σ) y,
    congrArg (Ideal.Quotient.mk (osIdeal L)) (exteriorPower.coe_map (atomLin σ) y)⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The identity satisfies the hypothesis of **Remark 4.4**. -/
lemma IsAtomMap.id (L : ι → W) : IsAtomMap L L LinearMap.id some where
  map_some j i h := by rw [Option.some.inj h]; rfl
  map_none j h := by simp at h
  ne_zero j h := by simp at h

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] in
/-- The hypothesis of **Remark 4.4** is stable under composition. -/
lemma IsAtomMap.comp {L : ι → W} {L' : κ → W'} {L'' : ν → W''} {φ : W' →ₗ[ℝ] W}
    {φ' : W'' →ₗ[ℝ] W'} {σ : κ → Option ι} {σ' : ν → Option κ} (h : IsAtomMap L L' φ σ)
    (h' : IsAtomMap L' L'' φ' σ') : IsAtomMap L L'' (φ ∘ₗ φ') fun j => (σ' j).bind σ where
  map_some j i hj := by
    obtain ⟨l, hl, hi⟩ := Option.bind_eq_some_iff.1 hj
    rw [LinearMap.comp_apply, h'.map_some j l hl, h.map_some l i hi]
  map_none j hj := by
    rcases hl : σ' j with _ | l
    · rw [LinearMap.comp_apply, h'.map_none j hl, map_zero]
    · rw [hl] at hj
      rw [LinearMap.comp_apply, h'.map_some j l hl, h.map_none l hj]
  ne_zero j hj := by
    rcases hl : σ' j with _ | l
    · exact h'.ne_zero j hl
    · rw [hl] at hj
      intro h0
      refine h.ne_zero l hj ?_
      rw [← h'.map_some j l hl, h0, map_zero]

/-- **Remark 4.4**, functoriality: the identity induces the identity. -/
theorem osInduced_id (L : ι → W) : osInduced (IsAtomMap.id L) = AlgHom.id ℝ (OS L) :=
  os_hom_ext fun i => (osInduced_gen (IsAtomMap.id L) i).1 i rfl

/-- **Remark 4.4**, functoriality: the map induced by a composition is the composition of the
induced maps. -/
theorem osInduced_comp {L : ι → W} {L' : κ → W'} {L'' : ν → W''} {φ : W' →ₗ[ℝ] W}
    {φ' : W'' →ₗ[ℝ] W'} {σ : κ → Option ι} {σ' : ν → Option κ} (h : IsAtomMap L L' φ σ)
    (h' : IsAtomMap L' L'' φ' σ') :
    osInduced (h.comp h') = (osInduced h).comp (osInduced h') := by
  refine os_hom_ext fun j => ?_
  rw [AlgHom.comp_apply]
  rcases hl : σ' j with _ | l
  · rw [(osInduced_gen h' j).2 hl, map_zero, (osInduced_gen (h.comp h') j).2 (by simp [hl])]
  · rw [(osInduced_gen h' j).1 l hl]
    rcases hi : σ l with _ | i
    · rw [(osInduced_gen h l).2 hi, (osInduced_gen (h.comp h') j).2 (by simp [hl, hi])]
    · rw [(osInduced_gen h l).1 i hi, (osInduced_gen (h.comp h') j).1 i (by simp [hl, hi])]

end Induced

/-- **Remark 4.4** for morphisms of broken-lattice data. Suppose that `T : 𝔇 → 𝔇'` pulls each wall
`L'_j` back to a wall `L_{σ(j)}` on `V`, or to zero, and that the walls of the second kind are not
zero. Then there is an algebra map `OS(𝔇') → OS(𝔇)` with `e_j ↦ e_{σ(j)}` or `e_j ↦ 0`, and it
respects the grading. The hypothesis is about the covectors on `V`, as the algebra is; the morphism
itself controls only their restrictions to `V₋`. -/
theorem Datum.Hom.exists_osInduced {ι κ V W : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    [DecidableEq κ] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {D : Datum ι V}
    {D' : Datum κ W} (T : D.Hom D') {σ : κ → Option ι}
    (h : IsAtomMap D.wall D'.wall T.toLin.dualMap σ) :
    ∃ Φ : OS D'.wall →ₐ[ℝ] OS D.wall,
      (∀ j i, σ j = some i → Φ (osGen D'.wall j) = osGen D.wall i) ∧
      (∀ j, σ j = none → Φ (osGen D'.wall j) = 0) ∧
      ∀ n, ∀ x ∈ osPiece D'.wall n, Φ x ∈ osPiece D.wall n :=
  have := Fintype.ofFinite κ
  ⟨osInduced h, fun j => (osInduced_gen h j).1, fun j => (osInduced_gen h j).2,
    fun n _ hx => osInduced_graded h n hx⟩

/-- **Remark 4.4**, the condition on zero walls is needed. The arrangement `L'` of the zero covector
on `ℝ` and the arrangement `L` of the covector `x` are related by the identity of `ℝ*`, which sends
the wall of `L'` to zero. But `OS(L') = 0` and `OS(L) ≠ 0`, so there is no algebra map
`OS(L') → OS(L)`. -/
theorem os_zero_wall :
    let L : Fin 1 → Dual ℝ ℝ := fun _ => LinearMap.id
    let L' : Fin 1 → Dual ℝ ℝ := fun _ => 0
    (∀ j, (LinearMap.id : Dual ℝ ℝ →ₗ[ℝ] Dual ℝ ℝ) (L' j) = 0) ∧ Subsingleton (OS L') ∧
      Nontrivial (OS L) ∧ IsEmpty (OS L' →ₐ[ℝ] OS L) := by
  intro L L'
  have h1 : (1 : OS L') = 0 := by
    have hc : IsCircuit L' (fun _ : Fin (0 + 1) => (0 : Fin 1)) :=
      ⟨fun a b _ => Subsingleton.elim (α := Fin 1) a b, fun h => h.ne_zero 0 rfl,
        fun r => linearIndependent_empty_type⟩
    have h2 := circuitBoundary_mem hc
    have h3 : circuitBoundary (fun _ : Fin (0 + 1) => (0 : Fin 1)) = 1 := by
      simp [circuitBoundary]
    rw [h3] at h2
    exact Ideal.Quotient.eq_zero_iff_mem.2 h2
  have h2 : (1 : OS L) ≠ 0 := by
    intro h
    have h3 : (1 : ExteriorAlgebra ℝ (Fin 1 → ℝ)) ∈ osIdeal L := Ideal.Quotient.eq_zero_iff_mem.1 h
    have h4 := osIdeal_le_ker (L := L) ExteriorAlgebra.algebraMapInv (fun k c hc => ?_) h3
    · rw [map_one] at h4; exact one_ne_zero h4
    · have hk : k = 0 := by
        have := Fintype.card_le_of_injective c hc.1
        simp only [Fintype.card_fin] at this
        omega
      subst hk
      have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      refine absurd ?_ hc.2.1
      refine LinearIndependent.of_subsingleton 0 fun h5 => ?_
      have := LinearMap.congr_fun h5 1
      simp [L] at this
  refine ⟨fun _ => rfl, subsingleton_of_zero_eq_one h1.symm, ⟨1, 0, h2⟩, ⟨fun f => h2 ?_⟩⟩
  rw [← map_one f, h1, map_zero]

end CompletionMachine
