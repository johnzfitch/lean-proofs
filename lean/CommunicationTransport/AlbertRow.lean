/-
"Beyond the Communication Map", Table 3, the row `H₃(𝕆)`: the Albert algebra has the Peirce
constant `8` and the rank `3`, and Proposition 4.4 gives the law `Beta(4, 8)`.

The Hermitian `3 × 3` matrices over the octonions with `x ∘ y = ½(xy + yx)`, the Jordan identity and
the associativity of the trace form are in the library `WeightFourDatum`. Here the algebra is shown
to be simple, and its primitive idempotents are the idempotents of trace one. So Proposition 4.4 for
a simple `J` applies. The Peirce constant follows from `27 = 3 + 3a`.

The proof of the Beta law does not use that `Aut(J)°` acts transitively on the primitive
idempotents. That it does is `component_transitive`.
-/
import CommunicationTransport.HermCarriers
import CommunicationTransport.PrimitiveOrbit
import WeightFourDatum.MatrixModel
import WeightFourDatum.Units

namespace CommunicationTransport

open Finset MeasureTheory ProbabilityTheory Jordan

/-- The Albert algebra `H₃(𝕆)`. An element is given by its diagonal `x.d 0, x.d 1, x.d 2` and by the
entries `x.o 0, x.o 1, x.o 2` in the places `(1,2)`, `(2,0)`, `(0,1)` of a Hermitian `3 × 3` matrix
over the octonions. -/
abbrev Albert : Type := WeightFourDatum.Albert

open WeightFourDatum (Oct)
open WeightFourDatum.Albert (mul_d mul_o add_d add_o sub_d sub_o smul_d smul_o)

/-- `H₃(𝕆)` consists of the Hermitian `3 × 3` matrices over the octonions, with the product
`½(xy + yx)`. -/
theorem Albert.matrix_model : Function.Injective WeightFourDatum.Albert.toMatrix ∧
    Set.range WeightFourDatum.Albert.toMatrix = {X | X.conjTranspose = X} ∧
    ∀ x y : Albert, (x * y).toMatrix =
      (2⁻¹ : ℝ) • (x.toMatrix * y.toMatrix + y.toMatrix * x.toMatrix) :=
  ⟨WeightFourDatum.Albert.toMatrix_injective, WeightFourDatum.Albert.range_toMatrix,
    WeightFourDatum.Albert.toMatrix_mul⟩

/-- The trace, the sum of the diagonal entries. -/
noncomputable def Albert.tr : Albert →ₗ[ℝ] ℝ := WeightFourDatum.Albert.tr

lemma Albert.tr_apply (x : Albert) : tr x = ∑ i, x.d i := rfl

lemma Albert.tr_one : tr (1 : Albert) = 3 := WeightFourDatum.Albert.tr_one

theorem Albert.tr_assoc (x y z : Albert) : tr (x * y * z) = tr (x * (y * z)) := by
  have h := WeightFourDatum.Albert.inner_mul y x z
  rw [WeightFourDatum.Albert.inner_eq_tr, WeightFourDatum.Albert.inner_eq_tr, mul_comm y x] at h
  exact h

theorem Albert.tr_mul_self_pos (x : Albert) (hx : x ≠ 0) : 0 < tr (x * x) := by
  have h := WeightFourDatum.Albert.inner_eq_tr x x
  exact h ▸ real_inner_self_pos.2 hx

/-! ### The algebra is simple -/

/-- The diagonal idempotent `E_i`. -/
noncomputable def Albert.E (i : Fin 3) : Albert := WeightFourDatum.Albert.mk (Pi.single i 1) 0

/-- The matrix with the entry `a` in the place opposite to `k`, its conjugate, and zeros. -/
noncomputable def Albert.cell (k : Fin 3) (a : Oct) : Albert :=
  WeightFourDatum.Albert.mk 0 (Pi.single k a)

lemma Albert.E_d (i k : Fin 3) : (E i).d k = if k = i then 1 else 0 := Pi.single_apply _ _ _
lemma Albert.E_o (i k : Fin 3) : (E i).o k = 0 := rfl
lemma Albert.cell_d (k : Fin 3) (a : Oct) (j : Fin 3) : (cell k a).d j = 0 := rfl
lemma Albert.cell_o (k : Fin 3) (a : Oct) (j : Fin 3) : (cell k a).o j = if j = k then a else 0 :=
  Pi.single_apply _ _ _

lemma Albert.E_mul_d (i : Fin 3) (x : Albert) (k : Fin 3) :
    (E i * x).d k = if k = i then x.d k else 0 := by
  rw [mul_d, E_d, E_o, E_o]; split_ifs <;> simp

lemma Albert.E_mul_o (i : Fin 3) (x : Albert) (k : Fin 3) :
    (E i * x).o k = if k = i then 0 else (2⁻¹ : ℝ) • x.o k := by
  rw [mul_o, E_d, E_d, E_o, E_o, E_o]
  fin_cases i <;> fin_cases k <;> simp

lemma Albert.E_mul_self (i : Fin 3) : E i * E i = E i := by
  refine WeightFourDatum.Albert.ext (fun k => ?_) fun k => ?_
  · rw [E_mul_d, E_d]; split_ifs <;> rfl
  · rw [E_mul_o, E_o]; simp

lemma Albert.sum_E : ∑ i, E i = 1 := by
  rw [Fin.sum_univ_three]
  refine WeightFourDatum.Albert.ext (fun k => ?_) fun k => ?_
  · rw [add_d, add_d, E_d, E_d, E_d]; fin_cases k <;> simp
  · rw [add_o, add_o, E_o, E_o, E_o]; simp

/-- `2 E_i ∘ (E_i ∘ x) - E_i ∘ x = x_ii E_i`. -/
lemma Albert.proj_diag (i : Fin 3) (x : Albert) :
    (2 : ℝ) • (E i * (E i * x)) - E i * x = x.d i • E i := by
  refine WeightFourDatum.Albert.ext (fun k => ?_) fun k => ?_
  · rw [sub_d, smul_d, smul_d, E_mul_d, E_mul_d, E_d]
    split_ifs with h
    · rw [h]; ring
    · ring
  · rw [sub_o, smul_o, smul_o, E_mul_o, E_mul_o, E_o]
    split_ifs
    · simp
    · module

/-- `4 E_{k+1} ∘ (E_{k+2} ∘ x)` is the matrix with the entry of `x` opposite to `k`, and its
conjugate, and zeros elsewhere. -/
lemma Albert.proj_cell (k : Fin 3) (x : Albert) :
    (4 : ℝ) • (E (k + 1) * (E (k + 2) * x)) = cell k (x.o k) := by
  refine WeightFourDatum.Albert.ext (fun j => ?_) fun j => ?_
  · rw [smul_d, E_mul_d, E_mul_d, cell_d]
    fin_cases k <;> fin_cases j <;> simp
  · rw [smul_o, E_mul_o, E_mul_o, cell_o]
    fin_cases k <;> fin_cases j <;> simp [smul_smul] <;> norm_num

/-- `E_{k+1} ∘ (u ∘ u) = |a|² E_{k+1}` for the matrix `u` with the entry `a` opposite to `k`. -/
lemma Albert.E_mul_cell_sq (k : Fin 3) (a : Oct) :
    E (k + 1) * (cell k a * cell k a) = (inner ℝ a a : ℝ) • E (k + 1) := by
  refine WeightFourDatum.Albert.ext (fun j => ?_) fun j => ?_
  · rw [E_mul_d, smul_d, E_d, mul_d]
    simp only [cell_d, cell_o]
    fin_cases k <;> fin_cases j <;> simp
  · rw [E_mul_o, smul_o, E_o, mul_o]
    simp only [cell_d, cell_o]
    fin_cases k <;> fin_cases j <;> simp

/-- `H₃(𝕆)` is simple. -/
theorem Albert.simple (I : Submodule ℝ Albert) (hI : ∀ x, ∀ y ∈ I, x * y ∈ I) :
    I = ⊥ ∨ I = ⊤ := by
  refine or_iff_not_imp_left.2 fun hbot => ?_
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  -- a nonzero entry gives a diagonal idempotent
  have hcell : ∀ k a, cell k a ∈ I → a ≠ 0 → E (k + 1) ∈ I := by
    intro k a h ha
    have h1 := hI (E (k + 1)) _ (hI (cell k a) _ h)
    rw [E_mul_cell_sq] at h1
    have h2 : (inner ℝ a a : ℝ) ≠ 0 := inner_self_ne_zero.2 ha
    have h3 := I.smul_mem (inner ℝ a a : ℝ)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at h3
  obtain ⟨i, hi⟩ : ∃ i, E i ∈ I := by
    by_cases h : ∃ i, x.d i ≠ 0
    · obtain ⟨i, hi⟩ := h
      have h1 : x.d i • E i ∈ I := by
        rw [← proj_diag]
        exact I.sub_mem (I.smul_mem _ (hI _ _ (hI _ _ hx))) (hI _ _ hx)
      have h2 := I.smul_mem (x.d i)⁻¹ h1
      rw [smul_smul, inv_mul_cancel₀ hi, one_smul] at h2
      exact ⟨i, h2⟩
    · push Not at h
      obtain ⟨k, hk⟩ : ∃ k, x.o k ≠ 0 := by
        by_contra! h1
        exact hx0 (WeightFourDatum.Albert.ext h h1)
      refine ⟨k + 1, hcell k _ ?_ hk⟩
      rw [← proj_cell]
      exact I.smul_mem _ (hI _ _ (hI _ _ hx))
  -- one diagonal idempotent gives the others
  have hnext : ∀ j, E j ∈ I → E (j + 1 + 1) ∈ I := by
    intro j hj
    have h0 : (1 : Oct) ≠ 0 := fun h => by
      have := congrArg (fun z : Oct => z.1.re) h
      exact one_ne_zero this
    refine hcell (j + 1) 1 ?_ h0
    have h1 : cell (j + 1) 1 = (2 : ℝ) • (E j * cell (j + 1) 1) := by
      refine WeightFourDatum.Albert.ext (fun k => ?_) fun k => ?_
      · rw [smul_d, E_mul_d, cell_d]; simp
      · rw [smul_o, E_mul_o, cell_o]
        fin_cases j <;> fin_cases k <;> simp [smul_smul]
    rw [h1, mul_comm]
    exact I.smul_mem _ (hI _ _ hj)
  have hall : ∀ j, E j ∈ I := by
    have h1 := hnext i hi
    have h2 := hnext _ h1
    intro j
    fin_cases i <;> fin_cases j <;> first | exact hi | exact h1 | exact h2
  have h1 : (1 : Albert) ∈ I := by
    rw [← sum_E]; exact I.sum_mem fun j _ => hall j
  refine (Submodule.eq_top_iff').2 fun y => ?_
  rw [← mul_one y]
  exact hI _ _ h1

/-! ### The primitive idempotents and the Peirce constant -/

lemma Albert.tr_E (i : Fin 3) : tr (E i) = 1 := by
  rw [tr_apply]; simp [E_d]

/-- The diagonal idempotents are primitive. -/
theorem Albert.isPrimIdem_E (i : Fin 3) : IsPrimIdem (E i) := by
  refine isPrimIdem_of_line (E_mul_self i) (fun h => ?_) fun x hx => ⟨x.d i, ?_⟩
  · have h1 := tr_E i
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  · have h1 := proj_diag i x
    rw [hx, hx] at h1
    rw [← h1]; module

/-- The primitive idempotents of `H₃(𝕆)` have the trace one. -/
theorem Albert.tr_eq_one (c : Albert) (hc : IsPrimIdem c) : tr c = 1 := by
  rw [tr_eq_of_primitive tr_assoc tr_mul_self_pos simple hc (isPrimIdem_E 0), tr_E]

/-- The primitive idempotents of `H₃(𝕆)` are the idempotents of trace one. -/
theorem Albert.isPrimIdem_iff {c : Albert} : IsPrimIdem c ↔ c * c = c ∧ tr c = 1 := by
  -- a nonzero idempotent is a sum of at least one primitive idempotent
  have h2 : ∀ a : Albert, a * a = a → a ≠ 0 → 1 ≤ tr a := by
    intro a ha ha0
    obtain ⟨s, hs, hsum⟩ := exists_primitive_sum ha
    have h3 : s.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      exact ha0 (by rw [← hsum, sum_empty])
    rw [← hsum, map_sum, sum_congr rfl fun c hc => tr_eq_one c (hs.prim c hc), sum_const,
      nsmul_eq_mul, mul_one]
    exact_mod_cast h3.card_pos
  refine ⟨fun hc => ⟨hc.1, tr_eq_one c hc⟩,
    fun ⟨hc, htc⟩ => ⟨hc, ?_, fun a b ha hb hab hsum => ?_⟩⟩
  · rintro rfl
    rw [map_zero] at htc
    exact zero_ne_one htc
  · by_contra! h
    have h3 := h2 a ha h.1
    have h4 := h2 b hb h.2
    rw [← hsum, map_add] at htc
    linarith

/-- The Peirce constant of `H₃(𝕆)` is `8`: for orthogonal primitive idempotents `c`, `d` the space
`J_cd` has dimension `8`. -/
theorem Albert.finrank_peirceSpace (c d : Albert) (hc : IsPrimIdem c) (hd : IsPrimIdem d)
    (hcd : c * d = 0) : Module.finrank ℝ (peirceSpace c d) = 8 := by
  obtain ⟨a, -, h1, h2⟩ := exists_peirce_constant tr_assoc tr_mul_self_pos tr_eq_one simple
  rw [h1 c d hc hd hcd]
  have h3 : Module.finrank ℝ Albert = 27 := WeightFourDatum.Albert.finrank_eq
  rw [h3, tr_one] at h2
  have h4 : (a : ℝ) = 8 := by push_cast at h2; linarith
  exact_mod_cast h4

/-! ### The Beta law -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {b : Module.Basis κ ℝ Albert}

/-- **Table 3, the row `H₃(𝕆)`**: for two primitive idempotents `c`, `c'` of the Albert algebra and
`k` with the law of Haar measure on `Aut(J)°`, the number `⟨c, k c'⟩ = tr(c ∘ k c')` has the law
`Beta(4, 8)`. -/
theorem beta_law_albert (hb : IsOrthonormalBasis Albert.tr b)
    [MeasurableSpace (AutComponent Albert.tr b)] [BorelSpace (AutComponent Albert.tr b)]
    {μ : Measure (AutComponent Albert.tr b)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {c c' : Albert} (hc : IsPrimIdem c) (hc' : IsPrimIdem c') :
    μ.map (fun k => Albert.tr (c * act k c')) = betaMeasure 4 8 := by
  have hr : c ≠ 1 := fun h => by
    have h1 := Albert.tr_eq_one c hc
    rw [h, Albert.tr_one] at h1
    norm_num at h1
  rw [beta_law_simple Albert.tr_assoc Albert.tr_mul_self_pos Albert.tr_eq_one Albert.simple hb hc
    hc' hr Albert.finrank_peirceSpace, Albert.tr_one]
  norm_num

/-- `Aut(H₃(𝕆))°` is compact, and it acts transitively on the primitive idempotents. -/
theorem Albert.component_transitive (hb : IsOrthonormalBasis tr b) :
    CompactSpace (AutComponent tr b) ∧
    ∀ c c' : Albert, IsPrimIdem c → IsPrimIdem c' → ∃ k : AutComponent tr b, act k c = c' :=
  ⟨compactSpace_autComponent hb tr_mul_self_pos, fun _ _ hc hc' =>
    CommunicationTransport.component_transitive tr_assoc tr_mul_self_pos tr_eq_one simple hb hc hc'⟩

end CommunicationTransport
