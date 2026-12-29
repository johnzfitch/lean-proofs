/-
Section 2.1, Section 3.1, Table 1 and Appendix A of "A Mapping Calculus for the Hyperbolic Atlas":
the parameter `ρ = ½ ∑ m_α α` for `ℍⁿ_𝔽` with `𝔽 = ℝ, ℂ, ℍ`, from the multiplicities of the
restricted roots.

`H` is the boost in the plane of `x₀` and a coordinate `x_i`. For a matrix `X` in `𝔰𝔲(n,1;𝔽)` the
equation `[H, X] = c X` is a list of equations between the entries. They have a nonzero solution
only for `c = 0, ±1, ±2`. The solutions for `c = 1` are given by the entries `X_{j0}`, `j ≠ i`,
which are arbitrary, and those for `c = 2` by the entry `X_{i0}`, which is any `a` with `a* = -a`.
So the multiplicities are `d (n - 1)` and `d - 1` with `d = dim 𝔽`.
-/
import AtlasMapping.Fields
import AtlasMapping.Ladder
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace AtlasMapping

open Matrix Module

attribute [local instance 100] LieRing.ofAssociativeRing

section Roots

variable (𝔽 : Type) [Ring 𝔽] [StarRing 𝔽] [Algebra ℝ 𝔽] [StarModule ℝ 𝔽]
variable {m : Type} [Fintype m] [DecidableEq m]

variable {𝔽} in
/-- The entries of an element of `𝔰𝔲(n,1;𝔽)`. -/
theorem mem_su1_iff (X : Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) 𝔽) :
    X ∈ su1 𝔽 m ↔ (∀ i j, star (X (.inl j) (.inl i)) = -X (.inl i) (.inl j)) ∧
      (∀ i, star (X (.inl i) (.inr 0)) = X (.inr 0) (.inl i)) ∧
      star (X (.inr 0) (.inr 0)) = -X (.inr 0) (.inr 0) ∧ trace X ∈ commutators 𝔽 := by
  rw [mem_su1, ← and_assoc, ← and_assoc]
  refine and_congr_left fun _ => ?_
  rw [← Matrix.ext_iff]
  simp only [formJ, mul_diagonal, Matrix.neg_apply, diagonal_mul, conjTranspose_apply, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_one, mul_one, one_mul, mul_neg, neg_mul, neg_neg,
    neg_inj]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun i j => (h1 i).1 j, fun i => h2.1 i⟩, h2.2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun i => ⟨h1 i, ?_⟩, h2, h3⟩
    rw [← h2 i, star_star]

/-- The boost `H` in the plane of `x₀` and `x_i`: the matrix with the entries `1` at the places
`(i, 0)` and `(0, i)`. -/
def boostF (i : m) : su1 𝔽 m :=
  ⟨fromBlocks 0 (replicateCol (Fin 1) (Pi.single i 1)) (replicateRow (Fin 1) (Pi.single i 1)) 0, by
    rw [mem_su1_iff]
    refine ⟨fun _ _ => by simp, fun j => ?_, by simp, by simp [trace]⟩
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h]⟩

/-- The space `{X | [H, X] = c X}`. -/
def rootSpaceF (i : m) (c : ℝ) : Submodule ℝ (su1 𝔽 m) where
  carrier := {X | ⁅boostF 𝔽 i, X⁆ = c • X}
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at *
    rw [lie_add, hX, hY, smul_add]
  zero_mem' := by simp
  smul_mem' b X hX := by
    simp only [Set.mem_ofPred_eq] at *
    rw [lie_smul, hX, smul_comm]

variable {𝔽}

/-- The equations between the entries. -/
theorem mem_rootSpaceF {i : m} {c : ℝ} {X : su1 𝔽 m} : X ∈ rootSpaceF 𝔽 i c ↔
    (∀ j l, (if j = i then X.1 (.inr 0) (.inl l) else 0) -
        (if l = i then X.1 (.inl j) (.inr 0) else 0) = c • X.1 (.inl j) (.inl l)) ∧
      (∀ j, (if j = i then X.1 (.inr 0) (.inr 0) else 0) - X.1 (.inl j) (.inl i) =
        c • X.1 (.inl j) (.inr 0)) ∧
      (∀ l, X.1 (.inl i) (.inl l) - (if l = i then X.1 (.inr 0) (.inr 0) else 0) =
        c • X.1 (.inr 0) (.inl l)) ∧
      X.1 (.inl i) (.inr 0) - X.1 (.inr 0) (.inl i) = c • X.1 (.inr 0) (.inr 0) := by
  have h1 (j : m) (b) : ((boostF 𝔽 i).1 * X.1) (.inl j) b =
      if j = i then X.1 (.inr 0) b else 0 := by
    simp [boostF, mul_apply, Pi.single_apply]
  have h2 (b) : ((boostF 𝔽 i).1 * X.1) (.inr 0) b = X.1 (.inl i) b := by
    simp [boostF, mul_apply, Pi.single_apply]
  have h3 (l : m) (a) : (X.1 * (boostF 𝔽 i).1) a (.inl l) =
      if l = i then X.1 a (.inr 0) else 0 := by
    simp [boostF, mul_apply, Pi.single_apply]
  have h4 (a) : (X.1 * (boostF 𝔽 i).1) a (.inr 0) = X.1 a (.inl i) := by
    simp [boostF, mul_apply, Pi.single_apply]
  have h5 : X ∈ rootSpaceF 𝔽 i c ↔
      (boostF 𝔽 i).1 * X.1 - X.1 * (boostF 𝔽 i).1 = c • X.1 := Subtype.ext_iff
  rw [h5, ← Matrix.ext_iff]
  simp only [Sum.forall, Fin.forall_fin_one, Matrix.sub_apply, Matrix.smul_apply, h1, h2, h3, h4]
  constructor
  · rintro ⟨h6, h7, h8⟩
    exact ⟨fun j => (h6 j).1, fun j => (h6 j).2, h7, h8⟩
  · rintro ⟨h6, h7, h8, h9⟩
    exact ⟨fun j => ⟨h6 j, h7 j⟩, h8, h9⟩

/-- What the equations say about the entries, for `c ≠ 0`. -/
theorem rootSpaceF_entries {i : m} {c : ℝ} (hc : c ≠ 0) {X : su1 𝔽 m} (hX : X ∈ rootSpaceF 𝔽 i c) :
    (∀ j l, j ≠ i → l ≠ i → X.1 (.inl j) (.inl l) = 0) ∧
      (∀ j, j ≠ i → X.1 (.inl j) (.inl i) = -(c • X.1 (.inl j) (.inr 0)) ∧
        (c * c - 1) • X.1 (.inl j) (.inr 0) = 0) ∧
      X.1 (.inr 0) (.inl i) = -X.1 (.inl i) (.inr 0) ∧
      c • X.1 (.inl i) (.inl i) = -((2 : ℝ) • X.1 (.inl i) (.inr 0)) ∧
      c • X.1 (.inr 0) (.inr 0) = (2 : ℝ) • X.1 (.inl i) (.inr 0) ∧
      (c * c - 4) • X.1 (.inl i) (.inr 0) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_rootSpaceF.1 hX
  have e1 := h1 i i
  have e2 := h2 i
  have e3 := h3 i
  rw [ite_eq_left rfl] at e2 e3
  rw [ite_eq_left rfl, ite_eq_left rfl] at e1
  have e5 : X.1 (.inr 0) (.inl i) = -X.1 (.inl i) (.inr 0) := by
    have h5 : c • (X.1 (.inr 0) (.inl i) + X.1 (.inl i) (.inr 0)) = 0 := by
      rw [smul_add, ← e2, ← e3]
      abel
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 h5).resolve_left hc)
  refine ⟨fun j l hj hl => ?_, fun j hj => ?_, e5, ?_, ?_, ?_⟩
  · have := h1 j l
    rw [ite_eq_right hj, ite_eq_right hl, sub_zero] at this
    exact (smul_eq_zero.1 this.symm).resolve_left hc
  · have e6 := h2 j
    have e7 := h1 j i
    rw [ite_eq_right hj, zero_sub] at e6 e7
    rw [ite_eq_left rfl] at e7
    have e8 : X.1 (.inl j) (.inl i) = -(c • X.1 (.inl j) (.inr 0)) := by rw [← e6, neg_neg]
    refine ⟨e8, ?_⟩
    rw [e8, smul_neg, neg_inj, smul_smul] at e7
    rw [sub_smul, one_smul, ← e7, sub_self]
  · rw [← e1, e5, two_smul]
    abel
  · rw [← h4, e5, two_smul]
    abel
  · have e9 : (c * c) • X.1 (.inl i) (.inr 0) = (4 : ℝ) • X.1 (.inl i) (.inr 0) := by
      rw [mul_smul, ← e2, smul_sub, ← h4, ← e1, e5]
      module
    rw [sub_smul, e9, sub_self]

/-- An element of a root space with `c ≠ 0` is zero if its last column is. -/
theorem rootSpaceF_eq_zero {i : m} {c : ℝ} (hc : c ≠ 0) {X : su1 𝔽 m} (hX : X ∈ rootSpaceF 𝔽 i c)
    (h : ∀ j, X.1 (.inl j) (.inr 0) = 0) : X = 0 := by
  obtain ⟨h1, h2, -, h4, h5, -⟩ := rootSpaceF_entries hc hX
  obtain ⟨s1, s2, -, -⟩ := (mem_su1_iff X.1).1 X.2
  rw [h i, smul_zero] at h4 h5
  rw [neg_zero] at h4
  have h6 (j : m) : X.1 (.inl j) (.inl i) = 0 := by
    rcases eq_or_ne j i with rfl | hj
    · exact (smul_eq_zero.1 h4).resolve_left hc
    · rw [(h2 j hj).1, h j, smul_zero, neg_zero]
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  change X.1 a b = 0
  rcases a with a | a <;> rcases b with b | b
  · rcases eq_or_ne b i with rfl | hb
    · exact h6 a
    · rcases eq_or_ne a i with rfl | ha
      · rw [← neg_eq_zero, ← s1, h6, star_zero]
      · exact h1 a b ha hb
  · rw [Subsingleton.elim b 0]
    exact h a
  · rw [Subsingleton.elim a 0, ← s2, h, star_zero]
  · rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    exact (smul_eq_zero.1 h5).resolve_left hc

/-- The eigenvalues of `ad H` on `𝔰𝔲(n,1;𝔽)` are among `0, ±1, ±2`. -/
theorem eigenvalue_ad_boostF {i : m} {c : ℝ} {X : su1 𝔽 m} (hX : X ∈ rootSpaceF 𝔽 i c)
    (h0 : X ≠ 0) : c = 0 ∨ c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2 := by
  by_contra! h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨-, e1, -, -, -, e2⟩ := rootSpaceF_entries h1 hX
  refine h0 (rootSpaceF_eq_zero h1 hX fun j => ?_)
  rcases eq_or_ne j i with rfl | hj
  · refine (smul_eq_zero.1 e2).resolve_left fun h => ?_
    have : (c - 2) * (c + 2) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · exact h4 (by linarith)
    · exact h5 (by linarith)
  · refine (smul_eq_zero.1 (e1 j hj).2).resolve_left fun h => ?_
    have : (c - 1) * (c + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · exact h2 (by linarith)
    · exact h3 (by linarith)

/-- The last column of a matrix in a root space. -/
def lastCol (i : m) (c : ℝ) : rootSpaceF 𝔽 i c →ₗ[ℝ] (m → 𝔽) where
  toFun X j := X.1.1 (.inl j) (.inr 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lastCol_apply (i : m) (c : ℝ) (X : rootSpaceF 𝔽 i c) (j : m) :
    lastCol i c X j = X.1.1 (.inl j) (.inr 0) := rfl

theorem lastCol_injective (i : m) {c : ℝ} (hc : c ≠ 0) :
    Function.Injective (lastCol (𝔽 := 𝔽) i c) := by
  rw [injective_iff_map_eq_zero]
  exact fun X h => Subtype.ext (rootSpaceF_eq_zero hc X.2 fun j => congrFun h j)

/-- The elements of the root space for `c = 1`. -/
theorem range_lastCol_one (i : m) :
    LinearMap.range (lastCol (𝔽 := 𝔽) i 1) = LinearMap.ker (LinearMap.proj (R := ℝ) i) := by
  ext w
  constructor
  · rintro ⟨X, rfl⟩
    obtain ⟨-, -, -, -, -, h⟩ := rootSpaceF_entries one_ne_zero X.2
    exact (smul_eq_zero.1 h).resolve_left (by norm_num)
  · intro hw
    have hw' : w i = 0 := hw
    have hmem : fromBlocks (of fun j l => (if j = i then star (w l) else 0) -
        if l = i then w j else 0) (replicateCol (Fin 1) w) (replicateRow (Fin 1) (star w)) 0 ∈
          su1 𝔽 m := by
      rw [mem_su1_iff]
      refine ⟨fun j l => ?_, fun j => rfl, by simp, ?_⟩
      · simp only [fromBlocks_apply₁₁, of_apply, star_sub, neg_sub]
        congr 1 <;> split_ifs <;> simp
      · have : trace (fromBlocks (of fun j l => (if j = i then star (w l) else 0) -
            if l = i then w j else 0) (replicateCol (Fin 1) w) (replicateRow (Fin 1) (star w)) 0) =
            0 := by
          rw [trace, Fintype.sum_sum_type]
          simp [hw']
        rw [this]
        exact Submodule.zero_mem _
    refine ⟨⟨⟨_, hmem⟩, mem_rootSpaceF.2 ⟨fun j l => ?_, fun j => ?_, fun l => ?_, ?_⟩⟩, rfl⟩
    · simp
    · by_cases h : j = i <;> simp [h, hw']
    · by_cases h : l = i <;> simp [h, hw']
    · simp [hw']

/-- The elements of the root space for `c = 2`. -/
theorem range_lastCol_two (i : m) : LinearMap.range (lastCol (𝔽 := 𝔽) i 2) =
    (skewAdjoint.submodule ℝ 𝔽).map (LinearMap.single ℝ (fun _ : m => 𝔽) i) := by
  ext w
  constructor
  · rintro ⟨X, rfl⟩
    obtain ⟨-, h1, h2, -, -, -⟩ := rootSpaceF_entries two_ne_zero X.2
    refine ⟨X.1.1 (.inl i) (.inr 0), ?_, funext fun j => ?_⟩
    · exact skewAdjoint.mem_iff.2 ((((mem_su1_iff X.1.1).1 X.1.2).2.1 i).trans h2)
    · rw [lastCol_apply]
      rcases eq_or_ne j i with rfl | hj
      · simp
      · have h3 : X.1.1 (.inl j) (.inr 0) = 0 :=
          (smul_eq_zero.1 (h1 j hj).2).resolve_left (by norm_num)
        simp [hj, h3]
  · rintro ⟨a, ha, rfl⟩
    have ha' : star a = -a := skewAdjoint.mem_iff.1 ha
    have hmem : fromBlocks (of fun j l => if j = i then if l = i then -a else 0 else 0)
        (replicateCol (Fin 1) (Pi.single i a))
        (replicateRow (Fin 1) (Pi.single i (-a))) (of fun _ _ => a) ∈ su1 𝔽 m := by
      rw [mem_su1_iff]
      refine ⟨fun j l => ?_, fun j => ?_, by simpa using ha', ?_⟩
      · by_cases h1 : j = i <;> by_cases h2 : l = i <;> simp [h1, h2, ha']
      · rcases eq_or_ne j i with rfl | h <;> simp [*]
      · have : trace (fromBlocks (of fun j l => if j = i then if l = i then -a else 0 else 0)
        (replicateCol (Fin 1) (Pi.single i a))
            (replicateRow (Fin 1) (Pi.single i (-a))) (of fun _ _ => a)) = 0 := by
          rw [trace, Fintype.sum_sum_type]
          simp
        rw [this]
        exact Submodule.zero_mem _
    refine ⟨⟨⟨_, hmem⟩, mem_rootSpaceF.2 ⟨fun j l => ?_, fun j => ?_, fun l => ?_, ?_⟩⟩, rfl⟩
    · by_cases h1 : j = i <;> by_cases h2 : l = i <;> simp [h1, h2, two_smul]
      abel
    · by_cases h : j = i <;> simp [h, two_smul]
    · by_cases h : l = i <;> simp [h, two_smul]
      abel
    · simp [two_smul]

variable (𝔽) [FiniteDimensional ℝ 𝔽]

/-- **The multiplicity of the restricted root `α`** of `ℍⁿ_𝔽` is `d (n - 1)`, `d = dim 𝔽`. -/
theorem finrank_rootSpaceF_one (i : m) :
    finrank ℝ (rootSpaceF 𝔽 i 1) + finrank ℝ 𝔽 = Fintype.card m * finrank ℝ 𝔽 := by
  rw [← LinearMap.finrank_range_of_inj (lastCol_injective i one_ne_zero), range_lastCol_one]
  have h1 : LinearMap.range (LinearMap.proj (R := ℝ) (φ := fun _ : m => 𝔽) i) = ⊤ :=
    LinearMap.range_eq_top.2 fun a => ⟨Pi.single i a, by simp⟩
  have h2 := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.proj (R := ℝ) (φ := fun _ : m => 𝔽) i)
  rw [h1, finrank_top, finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  rw [← h2, add_comm]

omit [FiniteDimensional ℝ 𝔽] in
/-- The multiplicity of `2α` is the dimension of the space of the `a` with `a* = -a`. -/
theorem finrank_rootSpaceF_two (i : m) :
    finrank ℝ (rootSpaceF 𝔽 i 2) = finrank ℝ (skewAdjoint.submodule ℝ 𝔽) := by
  rw [← LinearMap.finrank_range_of_inj (lastCol_injective i two_ne_zero), range_lastCol_two]
  exact (Submodule.equivMapOfInjective (LinearMap.single ℝ (fun _ : m => 𝔽) i)
    (Pi.single_injective (M := fun _ : m => 𝔽) i) _).finrank_eq.symm

variable (m) in
/-- The space `𝔭`, the `-1`-eigenspace of the Cartan involution: the tangent space of `ℍⁿ_𝔽`. -/
def pSpace : Submodule ℝ (su1 𝔽 m) where
  carrier := {X | cartanF X = -X}
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, hX, hY, neg_add]
  zero_mem' := by simp
  smul_mem' c X hX := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_smul, hX, smul_neg]

/-- **Table 1**, `dim_ℝ ℍⁿ_𝔽 = d n`, and Section 3.1: each step of the ladder M1 has codimension
`d = dim 𝔽`. -/
theorem finrank_pSpace : finrank ℝ (pSpace 𝔽 m) = Fintype.card m * finrank ℝ 𝔽 := by
  let φ : pSpace 𝔽 m →ₗ[ℝ] (m → 𝔽) :=
    { toFun := fun X j => X.1.1 (.inl j) (.inr 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hp (X : su1 𝔽 m) : X ∈ pSpace 𝔽 m ↔ ∀ a b, formJ 𝔽 m a a * X.1 a b * formJ 𝔽 m b b =
      -X.1 a b := by
    change cartanF X = -X ↔ _
    rw [Subtype.ext_iff, cartanF_coe, ← Matrix.ext_iff]
    refine forall_congr' fun a => forall_congr' fun b => ?_
    rw [formJ, mul_diagonal, diagonal_mul, diagonal_apply_eq, diagonal_apply_eq]
    rfl
  have h2 (x : 𝔽) (h : x = -x) : x = 0 := by
    have h3 : (2 : ℝ) • x = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h]
      exact add_neg_cancel x
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    have h1 := (hp X.1).1 X.2
    refine Subtype.ext (Subtype.ext (Matrix.ext fun a b => ?_))
    have h3 (j : m) : X.1.1 (.inl j) (.inr 0) = 0 := congrFun hX j
    change X.1.1 a b = 0
    rcases a with a | a <;> rcases b with b | b
    · exact h2 _ (by simpa [formJ] using h1 (.inl a) (.inl b))
    · rw [Subsingleton.elim b 0]
      exact h3 a
    · rw [Subsingleton.elim a 0, ← ((mem_su1_iff X.1.1).1 X.1.2).2.1, h3, star_zero]
    · exact h2 _ (by simpa [formJ] using h1 (.inr a) (.inr b))
  have hsurj : Function.Surjective φ := by
    intro w
    refine ⟨⟨⟨fromBlocks 0 (replicateCol (Fin 1) w) (replicateRow (Fin 1) (star w)) 0, ?_⟩, ?_⟩,
      rfl⟩
    · rw [mem_su1_iff]
      exact ⟨fun _ _ => by simp, fun _ => rfl, by simp, by simp [trace]⟩
    · rw [hp]
      rintro (a | a) (b | b) <;> simp [formJ]
  rw [(LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq, finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

/-- The half-sum `½ (m_α α + m_{2α} 2α)` of the positive restricted roots of `ℍⁿ_𝔽`, evaluated at
`H`. By `eigenvalue_ad_boostF` there are no other roots. -/
noncomputable def halfSum (i : m) : ℝ :=
  ((finrank ℝ (rootSpaceF 𝔽 i 1) : ℝ) * 1 + (finrank ℝ (rootSpaceF 𝔽 i 2) : ℝ) * 2) / 2

/-- The half-sum is the number `rhoField`, if the elements with `a* = -a` have codimension one. -/
theorem halfSum_eq (h : finrank ℝ (skewAdjoint.submodule ℝ 𝔽) + 1 = finrank ℝ 𝔽) {n : ℕ}
    (i : Fin n) : halfSum 𝔽 i = rhoField (finrank ℝ 𝔽) n := by
  have h1 := finrank_rootSpaceF_one 𝔽 i
  rw [Fintype.card_fin] at h1
  have h2 : (finrank ℝ (rootSpaceF 𝔽 i 1) : ℝ) + finrank ℝ 𝔽 = n * finrank ℝ 𝔽 := by
    exact_mod_cast h1
  have h3 : (finrank ℝ (skewAdjoint.submodule ℝ 𝔽) : ℝ) + 1 = finrank ℝ 𝔽 := by exact_mod_cast h
  rw [halfSum, rhoField, finrank_rootSpaceF_two]
  linear_combination h2 / 2 + h3

/-- If `a* = -a` means that the real part `L a` is zero, these elements have codimension one. -/
theorem finrank_skew (L : 𝔽 →ₗ[ℝ] ℝ) (h1 : L 1 = 1) (h : ∀ a, star a = -a ↔ L a = 0) :
    finrank ℝ (skewAdjoint.submodule ℝ 𝔽) + 1 = finrank ℝ 𝔽 := by
  have e1 : skewAdjoint.submodule ℝ 𝔽 = LinearMap.ker L := by
    ext a
    exact skewAdjoint.mem_iff.trans (h a)
  have e2 : LinearMap.range L = ⊤ :=
    LinearMap.range_eq_top.2 fun c => ⟨c • 1, by rw [map_smul, h1, smul_eq_mul, mul_one]⟩
  have e3 := LinearMap.finrank_range_add_finrank_ker L
  rw [e2, finrank_top, finrank_self] at e3
  rw [e1, ← e3, add_comm]

end Roots

open Quaternion in
/-- **Table 1 and Appendix A**: `ρ` is `(n - 1) / 2` for `ℍⁿ_ℝ`, `n` for `ℍⁿ_ℂ` and `2n + 1` for
`ℍⁿ_ℍ`. -/
theorem halfSum_values {n : ℕ} (i : Fin n) :
    halfSum ℝ i = rho n ∧ halfSum ℂ i = n ∧ halfSum ℍ[ℝ] i = 2 * n + 1 := by
  obtain ⟨h1, h2, h4, -, -⟩ := rhoField_values n
  refine ⟨?_, ?_, ?_⟩
  · rw [halfSum_eq ℝ (finrank_skew ℝ LinearMap.id rfl fun a => ?_), finrank_self, h1]
    change a = -a ↔ a = 0
    exact self_eq_neg
  · rw [halfSum_eq ℂ (finrank_skew ℂ Complex.reLm rfl fun a => ?_), Complex.finrank_real_complex,
      h2]
    rw [Complex.ext_iff]
    simp [self_eq_neg]
  · let L : ℍ[ℝ] →ₗ[ℝ] ℝ :=
      { toFun := fun q => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    rw [halfSum_eq ℍ[ℝ] (finrank_skew ℍ[ℝ] L rfl fun a => ?_), Quaternion.finrank_eq_four, h4]
    change star a = -a ↔ a.re = 0
    rw [Quaternion.ext_iff]
    simp [self_eq_neg]

end AtlasMapping
