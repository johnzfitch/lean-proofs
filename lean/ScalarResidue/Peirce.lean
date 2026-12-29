/-
"The Scalar Residue Completion Theorem", Section 3: the Peirce decomposition of the Albert algebra
`J = H₃(𝕆)` at a primitive idempotent `p`, `27 = 1 + 16 + 10`, and the decomposition of the
traceless part, `26 = 16 + 9 + 1`.

Definition 3.1 has to exclude `p = 0`: zero satisfies the printed condition, and for it the results
are false (`zero_printed_primitive`). The proof in the paper moves `p` to `E₁₁` by the structure
group. This group does not preserve idempotents or the spectrum of `L_p`
(`structure_group_spectrum`); the group needed is the automorphism group `F₄`, and that it is
transitive on the primitive idempotents is a theorem of the library `AlbertPairChannels`. The
dimensions are those of `TripleCoincidence/Frame.lean`. New here are the isomorphism of `J₀(p)` with
the Jordan algebra `H₂(𝕆)` and the statements as direct sums of submodules.
-/
import ScalarResidue.Albert
import AlbertPairChannels.Polar
import Mathlib.LinearAlgebra.Eigenspace.Basic

namespace ScalarResidue

open AlbertPairChannels AlbertPairChannels.J Submodule TripleCoincidence
open RotationSeparation (Oct ofR)
open Module (finrank)

/-! ### Primitive idempotents -/

/-- The condition of **Definition 3.1** as it is printed: `p ∘ p = p`, and `p` is not the sum of two
orthogonal idempotents that are both different from zero. -/
def PrintedPrimitive (p : J) : Prop :=
  p * p = p ∧ ∀ u v : J, u * u = u → v * v = v → u * v = 0 → u + v = p → u = 0 ∨ v = 0

/-- "Mutually orthogonal idempotents", for any number of them: the condition for two summands is the
same as the one for finite families. In a finite family of mutually orthogonal idempotents with the
sum `p` at most one is different from zero. -/
theorem printed_iff_family {p : J} : PrintedPrimitive p ↔ p * p = p ∧
    ∀ (n : ℕ) (u : Fin n → J), (∀ i, u i * u i = u i) → (∀ i j, i ≠ j → u i * u j = 0) →
      ∑ i, u i = p → ∀ i j, i ≠ j → u i = 0 ∨ u j = 0 := by
  refine and_congr_right fun _ => ⟨fun h n u hu ho hs i j hij => ?_, fun h u v hu hv ho hs => ?_⟩
  · have h1 : ∀ k, k ≠ i → u k * ∑ l ∈ Finset.univ.erase i, u l = u k := fun k hk => by
      rw [Finset.mul_sum, Finset.sum_eq_single_of_mem k
        (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩) fun l _ hl => ho k l hl.symm, hu k]
    have h2 : (∑ l ∈ Finset.univ.erase i, u l) * ∑ l ∈ Finset.univ.erase i, u l =
        ∑ l ∈ Finset.univ.erase i, u l := by
      conv_lhs => rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k hk => h1 k (Finset.ne_of_mem_erase hk)
    have h3 : u i * ∑ l ∈ Finset.univ.erase i, u l = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun l hl => ho i l (Finset.ne_of_mem_erase hl).symm
    refine (h _ _ (hu i) h2 h3 (by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hs])).imp_right fun h4 => ?_
    rw [← h1 j hij.symm, h4, mul_zero]
  · refine h 2 ![u, v] (fun i => ?_) (fun i j hij => ?_) (by simpa using hs) 0 1 (by decide)
    · fin_cases i
      · exact hu
      · exact hv
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact ho
      · exact (mul_comm v u).trans ho
      · exact absurd rfl hij

/-- The primitive idempotents of `AlbertPairChannels`, used below, are the ones of Definition 3.1
other than `0`. They are the idempotents of trace `1`. -/
theorem isPrimitive_iff_printed {p : J} :
    (IsPrimitive p ↔ PrintedPrimitive p ∧ p ≠ 0) ∧ (IsPrimitive p ↔ p * p = p ∧ tr p = 1) :=
  ⟨⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩, isPrimitive_iff⟩

/-- The local Peirce direction `h_p = p - (1/3) 1` of **Lemma 3.3**. -/
noncomputable def hP (p : J) : J := p - (1 / 3 : ℝ) • (1 : J)

/-- The condition `p ≠ 0` is needed: `p = 0` satisfies the printed Definition 3.1, but
`J₁(0) = J_{1/2}(0) = 0`, `J₀(0) = J`, so the dimensions are `0 + 0 + 27` and not `1 + 16 + 10`, and
`h_0 = -(1/3) 1` is not traceless. -/
theorem zero_printed_primitive : PrintedPrimitive (0 : J) ∧ peirceSpace ℝ (0 : J) 1 = ⊥ ∧
    peirceSpace ℝ (0 : J) (2⁻¹) = ⊥ ∧ peirceSpace ℝ (0 : J) 0 = ⊤ ∧
    hP 0 ∉ visible tau := by
  refine ⟨⟨mul_zero _, fun u v hu hv _ h => Or.inl (idem_eq_zero hu ?_)⟩, ?_, ?_, ?_, ?_⟩
  · have h1 := congrArg tr h
    rw [map_add, map_zero] at h1
    linarith [tr_idem_nonneg hu, tr_idem_nonneg hv]
  · refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    rw [mem_peirceSpace, zero_mul, one_smul] at hx
    exact hx.symm
  · refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    rw [mem_peirceSpace, zero_mul] at hx
    exact (smul_eq_zero.1 hx.symm).resolve_left (by norm_num)
  · refine eq_top_iff.2 fun x _ => ?_
    rw [mem_peirceSpace, zero_mul, zero_smul]
  · rw [mem_J0, hP, map_sub, map_zero, map_smul, tr_one, smul_eq_mul]; norm_num

/-- The proof of **Lemma 3.1** says that the primitive idempotents are conjugate under the structure
group, "which preserves the eigenvalue spectrum of `L_p`". It does not: the map
`g = P(diag(2, 1, 1/2))` belongs to the structure group and also preserves the norm `N`, and it
sends `E₁₁` to `4 E₁₁`. This is not an idempotent, and its multiplication operator has the
eigenvalue `4`. -/
theorem structure_group_spectrum : ∃ g : J ≃ₗ[ℝ] J, (∀ x, g x = P (diag ![2, 1, 1 / 2]) x) ∧
    g ∈ Str ∧ (∀ x, nrm (g x) = nrm x) ∧
    g (E 0) = (4 : ℝ) • E 0 ∧ g (E 0) * g (E 0) ≠ g (E 0) ∧
    g (E 0) * E 0 = (4 : ℝ) • E 0 := by
  have h1 : nrm (diag ![2, 1, 1 / 2]) = 1 := by
    rw [nrm_diag, Fin.prod_univ_three]
    norm_num [Matrix.cons_val_two]
  have h3 : P (diag ![2, 1, 1 / 2]) (E 0) = (4 : ℝ) • E 0 := by
    refine J.ext (fun k => ?_) fun k => ?_
    · rw [dg_P_diag, J.dg_smul, dg_E]
      by_cases hk : k = 0
      · subst hk; norm_num
      · rw [ite_eq_right hk, mul_zero, mul_zero]
    · rw [en_P_diag, J.en_smul, en_E, smul_zero, smul_zero]
  refine ⟨PE (diag ![2, 1, 1 / 2]) (by rw [h1]; exact one_ne_zero), fun _ => rfl,
    (PE_mem _ _).1, fun x => ?_, h3, ?_, ?_⟩
  · rw [PE_apply, nrm_P, h1, one_pow, one_mul]
  · change P (diag ![2, 1, 1 / 2]) (E 0) * P (diag ![2, 1, 1 / 2]) (E 0) ≠
      P (diag ![2, 1, 1 / 2]) (E 0)
    rw [h3, smul_mul_assoc, mul_smul_comm, E_mul_self, smul_smul]
    intro h
    have h4 := congrArg tr h
    rw [map_smul, map_smul, tr_E] at h4
    norm_num at h4
  · change P (diag ![2, 1, 1 / 2]) (E 0) * E 0 = _
    rw [h3, smul_mul_assoc, E_mul_self]

/-- What replaces it: any two primitive idempotents are conjugate under the automorphism group `F₄`,
and for an automorphism `g` one has `L_{g p} g = g L_p`. So `L_{g p} = g L_p g⁻¹` has the spectrum
of `L_p`, and `g` maps the Peirce spaces of `p` to those of `g p`. -/
theorem primitive_conj {p q : J} (hp : IsPrimitive p) (hq : IsPrimitive q) :
    ∃ g : F4, g p = q ∧ (∀ X, q * g X = g (p * X)) ∧
      ∀ a : ℝ, peirceSpace ℝ q a = (peirceSpace ℝ p a).map (g.1 : J →ₗ[ℝ] J) := by
  obtain ⟨g, rfl⟩ := primitive_transitive hp hq
  exact ⟨g, rfl, fun X => (F4.map_mul g p X).symm, peirceSpace_map g p⟩

/-! ### The Jordan algebra `H₂(𝕆)` -/

/-- `H₂(𝕆)`: the hermitian `2 × 2` matrices of octonions. -/
noncomputable def H2 : Submodule ℝ (Matrix (Fin 2) (Fin 2) Oct) where
  carrier := {x | x.conjTranspose = x}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [Matrix.conjTranspose_add, hx, hy]
  smul_mem' r x hx := by
    refine Matrix.ext fun i j => ?_
    have h := congrFun (congrFun hx i) j
    rw [Matrix.conjTranspose_apply] at h ⊢
    rw [Matrix.smul_apply, Matrix.smul_apply, ← h, RotationSeparation.oct_star_smul]

lemma mem_H2 {x : Matrix (Fin 2) (Fin 2) Oct} : x ∈ H2 ↔ x.conjTranspose = x := Iff.rfl

/-- The Jordan product `(xy + yx) / 2` of `H₂(𝕆)`. -/
noncomputable instance : Mul H2 := ⟨fun x y => ⟨(1 / 2 : ℝ) • (x.1 * y.1 + y.1 * x.1),
  H2.smul_mem _ (by
    rw [mem_H2, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      mem_H2.1 x.2, mem_H2.1 y.2, add_comm])⟩⟩

lemma H2.coe_mul (x y : H2) :
    ((x * y : H2) : Matrix (Fin 2) (Fin 2) Oct) = (1 / 2 : ℝ) • (x.1 * y.1 + y.1 * x.1) := rfl

/-- The unit matrix of `H₂(𝕆)`. -/
noncomputable instance : One H2 := ⟨⟨1, by
  rw [mem_H2]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, RotationSeparation.star_one_oct]⟩⟩

lemma H2.coe_one : ((1 : H2) : Matrix (Fin 2) (Fin 2) Oct) = 1 := rfl

lemma H2.entry {x : Matrix (Fin 2) (Fin 2) Oct} (hx : x ∈ H2) (i j : Fin 2) :
    star (x j i) = x i j := congrFun (congrFun (mem_H2.1 hx) i) j

/-! ### The Peirce spaces of `E₁₁` -/

/-- The matrices of `J₀(E₁₁)` have the first row and the first column zero. -/
lemma mat_zero_block {x : J} (hx : x ∈ peirceSpace ℝ (E 0) 0) (i : Fin 3) :
    x.mat i 0 = 0 ∧ x.mat 0 i = 0 := by
  obtain ⟨h1, h2⟩ := mem_peirce_zero.1 hx
  have h3 := h2 1 (by decide)
  have h4 := h2 2 (by decide)
  rw [mat_eq, h1, h3, h4]
  fin_cases i <;> simp [show ofR 0 = 0 by ext1 <;> simp]

/-- The lower right `2 × 2` block of the matrix of an element of `J`. -/
noncomputable def block : J →ₗ[ℝ] H2 where
  toFun x := ⟨x.mat.submatrix Fin.succ Fin.succ, by
    rw [mem_H2, Matrix.conjTranspose_submatrix, albert_model.1 x]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma block_apply (x : J) (i j : Fin 2) : (block x).1 i j = x.mat i.succ j.succ := rfl

/-- On `J₀(E₁₁)` the block respects the Jordan products. -/
lemma block_mul {x y : J} (hx : x ∈ peirceSpace ℝ (E 0) 0) (hy : y ∈ peirceSpace ℝ (E 0) 0) :
    block (x * y) = block x * block y := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  rw [block_apply, mat_mul, H2.coe_mul]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ (n := 2),
    (mat_zero_block hx _).1, (mat_zero_block hy _).1, zero_mul, zero_add, block_apply]

/-- `J₀(E₁₁)` is the space of the matrices with a hermitian lower right block and zeros
elsewhere. -/
noncomputable def blockEquiv : peirceSpace ℝ (E 0) 0 ≃ₗ[ℝ] H2 :=
  { block ∘ₗ (peirceSpace ℝ (E 0) 0).subtype with
    invFun := fun M => ⟨J.mk ![0, (M.1 0 0).re, (M.1 1 1).re] ![M.1 0 1, 0, 0],
      mem_peirce_zero.2 ⟨by simp, fun k hk => by fin_cases k <;> simp at hk ⊢⟩⟩
    left_inv := fun x => by
      obtain ⟨h1, h2⟩ := mem_peirce_zero.1 x.2
      refine Subtype.ext (J.ext (fun k => ?_) fun k => ?_)
      · rw [dg_mk]
        fin_cases k
        · exact h1.symm
        · rfl
        · rfl
      · rw [en_mk]
        fin_cases k
        · rfl
        · exact (h2 1 (by decide)).symm
        · exact (h2 2 (by decide)).symm
    right_inv := fun M => by
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      have h := H2.entry M.2
      change (J.mk ![0, (M.1 0 0).re, (M.1 1 1).re] ![M.1 0 1, 0, 0]).mat i.succ j.succ = M.1 i j
      rw [mat_mk]
      fin_cases i <;> fin_cases j
      · exact (RotationSeparation.star_eq_self (h 0 0)).symm
      · rfl
      · exact h 1 0
      · exact (RotationSeparation.star_eq_self (h 1 1)).symm }

lemma blockEquiv_apply (x : peirceSpace ℝ (E 0) 0) : blockEquiv x = block x.1 := rfl

/-- The matrices of the proof of **Lemma 3.1**: `E₁₁ = diag(1, 0, 0)`; the elements of `J₁(E₁₁)` are
the matrices `diag(a, 0, 0)`, those of `J_{1/2}(E₁₁)` are the matrices with the first column
`(0, a, b)`, the first row `(0, ā, b̄)` and zeros elsewhere; those of `J₀(E₁₁)` have the first row
and the first column zero. -/
theorem peirce_E11 : (E 0).mat = !![1, 0, 0; 0, 0, 0; 0, 0, 0] ∧
    (∀ x : J, x ∈ peirceSpace ℝ (E 0) 1 ↔
      ∃ a : ℝ, x.mat = !![ofR a, 0, 0; 0, 0, 0; 0, 0, 0]) ∧
    (∀ x : J, x ∈ peirceSpace ℝ (E 0) (2⁻¹) ↔
      ∃ a b : Oct, x.mat = !![0, star a, star b; a, 0, 0; b, 0, 0]) ∧
    ∀ x : J, x ∈ peirceSpace ℝ (E 0) 0 ↔ ∀ i, x.mat i 0 = 0 ∧ x.mat 0 i = 0 := by
  have h0 : ofR 0 = 0 := by ext1 <;> simp
  have h1 : ofR 1 = 1 := by ext1 <;> simp
  refine ⟨?_, fun x => ?_, fun x => ?_, fun x => ⟨mat_zero_block, fun h => ?_⟩⟩
  · rw [mat_eq]
    simp [dg_E, h0, h1]
  · rw [mem_peirce_one]
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨x.dg 0, ?_⟩
      rw [mat_eq, h2 1 (by decide), h2 2 (by decide), h3, h3, h3, h0, star_zero]
    · rintro ⟨a, ha⟩
      refine ⟨fun k hk => ?_, fun k => ?_⟩
      · rw [dg_eq_mat, ha]
        fin_cases k <;> simp at hk ⊢
      · rw [en_eq_mat, ha]
        fin_cases k <;> simp
  · rw [mem_peirce_half]
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨star (x.en 2), x.en 1, ?_⟩
      rw [mat_eq, h2, h2, h2, h3, h0, star_zero, star_star]
    · rintro ⟨a, b, ha⟩
      refine ⟨fun k => ?_, ?_⟩
      · rw [dg_eq_mat, ha]
        fin_cases k <;> simp
      · rw [en_eq_mat, ha]
        simp
  · refine mem_peirce_zero.2 ⟨?_, fun k hk => ?_⟩
    · rw [dg_eq_mat, (h 0).1]; rfl
    · rw [en_eq_mat]
      fin_cases k
      · exact absurd rfl hk
      · exact (h 2).1
      · exact (h 1).2

/-! ### Section 3 at any primitive idempotent -/

/-- An automorphism `g` restricts to an isomorphism from `J_a(p)` to `J_a(g p)`. -/
noncomputable def peirceMap (g : F4) (p : J) (a : ℝ) :
    peirceSpace ℝ p a ≃ₗ[ℝ] peirceSpace ℝ (g p) a where
  toFun x := ⟨g x, (map_mem_peirceSpace g).2 x.2⟩
  map_add' x y := Subtype.ext (F4.map_add g x y)
  map_smul' r x := Subtype.ext (F4.map_smul g x r)
  invFun y := ⟨g⁻¹ y, (map_mem_peirceSpace g).1 (by rw [F4.apply_inv]; exact y.2)⟩
  left_inv x := Subtype.ext (F4.inv_apply g x)
  right_inv y := Subtype.ext (F4.apply_inv g y)

/-- **Lemma 3.1** (Peirce decomposition of `J`): for a primitive idempotent `p ∈ J`,
`J = J₁(p) ⊕ J_{1/2}(p) ⊕ J₀(p)`, the dimensions are `1`, `16` and `10`, and `J₁(p) = ℝp`. -/
theorem peirce {p : J} (hp : IsPrimitive p) :
    DirectSum.IsInternal (fun i : Fin 3 => peirceSpace ℝ p (![1, 2⁻¹, 0] i)) ∧
      finrank ℝ (peirceSpace ℝ p 1) = 1 ∧ finrank ℝ (peirceSpace ℝ p (2⁻¹)) = 16 ∧
      finrank ℝ (peirceSpace ℝ p 0) = 10 ∧ finrank ℝ J = 1 + 16 + 10 ∧
      peirceSpace ℝ p 1 = ℝ ∙ p := by
  obtain ⟨h1, h2, h3, h4⟩ := peirce_dims hp
  refine ⟨?_, h2, h3, h4, finrank_J, h1⟩
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · have h5 : ∀ a : ℝ, peirceSpace ℝ p a = Module.End.eigenspace (LinearMap.mul ℝ J p) a :=
      fun a => by ext x; rw [Module.End.mem_eigenspace_iff]; rfl
    simp only [h5]
    refine (Module.End.eigenspaces_iSupIndep (LinearMap.mul ℝ J p)).comp
      (f := (![1, 2⁻¹, 0] : Fin 3 → ℝ)) fun i j h => ?_
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h
  · refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨m1, m2, m3, hs⟩ := peirce_decomposition (k := ℝ) two_ne_zero hp.1 x
    rw [hs]
    exact add_mem (add_mem (mem_iSup_of_mem 0 m1) (mem_iSup_of_mem 1 m2)) (mem_iSup_of_mem 2 m3)

/-- **Lemma 3.1**: `J_{1/2}(p) ≅ 𝕆²` as a real vector space. -/
theorem half_equiv {p : J} (hp : IsPrimitive p) :
    Nonempty (peirceSpace ℝ p (2⁻¹) ≃ₗ[ℝ] Oct × Oct) := by
  obtain ⟨g, rfl⟩ := exists_E hp
  exact ⟨(peirceMap g (E 0) _).symm.trans halfEquiv⟩

/-- **Lemma 3.1**: `J₀(p) ≅ H₂(𝕆)` as a Jordan algebra. `J₀(p)` is closed under the product of `J`,
and there is a linear isomorphism to `H₂(𝕆)` that maps the product to `(xy + yx) / 2` and the
element `1 - p`, the unit of `J₀(p)`, to the unit matrix. -/
theorem zero_equiv {p : J} (hp : IsPrimitive p) : ∃ φ : peirceSpace ℝ p 0 ≃ₗ[ℝ] H2,
    (∀ x y : peirceSpace ℝ p 0, ∃ h : (x : J) * y ∈ peirceSpace ℝ p 0,
      φ ⟨x * y, h⟩ = φ x * φ y) ∧
    (∃ h : 1 - p ∈ peirceSpace ℝ p 0, φ ⟨1 - p, h⟩ = 1) ∧
    ∀ x : peirceSpace ℝ p 0, (1 - p) * (x : J) = x := by
  obtain ⟨g, rfl⟩ := exists_E hp
  have hE : ∀ {x y : J}, x ∈ peirceSpace ℝ (E 0) 0 → y ∈ peirceSpace ℝ (E 0) 0 →
      x * y ∈ peirceSpace ℝ (E 0) 0 := fun {x y} hx hy => by
    obtain ⟨h1, h2⟩ := mem_peirce_zero.1 hx
    obtain ⟨h3, h4⟩ := mem_peirce_zero.1 hy
    have x1 := h2 1 (by decide)
    have x2 := h2 2 (by decide)
    have y1 := h4 1 (by decide)
    have y2 := h4 2 (by decide)
    refine mem_peirce_zero.2 ⟨?_, fun k hk => ?_⟩
    · rw [dg_mul]
      simp [h1, x1, x2, inn_zero_left]
    · rw [en_mul]
      fin_cases k
      · exact absurd rfl hk
      · simp [x1, x2, y1, y2]
      · simp [x1, x2, y1, y2]
  have hg1 : ∀ z, g⁻¹ (g z) = z := F4.inv_apply g
  refine ⟨(peirceMap g (E 0) _).symm.trans blockEquiv, fun x y => ?_, ?_, fun x => ?_⟩
  · have hx := ((peirceMap g (E 0) 0).symm x).2
    have hy := ((peirceMap g (E 0) 0).symm y).2
    have h1 : g (g⁻¹ x * g⁻¹ y) = (x : J) * y := by
      rw [F4.map_mul, F4.apply_inv, F4.apply_inv]
    refine ⟨by rw [← h1]; exact (map_mem_peirceSpace g).2 (hE hx hy), ?_⟩
    change block (g⁻¹ ((x : J) * y)) = block (g⁻¹ x) * block (g⁻¹ y)
    rw [F4.map_mul]
    exact block_mul hx hy
  · have h1 : g (1 - E 0) = 1 - g (E 0) := by rw [F4.map_sub, F4.map_one]
    have h2 : 1 - E 0 ∈ peirceSpace ℝ (E 0) 0 := by
      rw [mem_peirceSpace, mul_sub, mul_one, E_mul_self, sub_self, zero_smul]
    refine ⟨by rw [← h1]; exact (map_mem_peirceSpace g).2 h2, ?_⟩
    change block (g⁻¹ (1 - g (E 0))) = 1
    rw [← h1, F4.inv_apply]
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    rw [block_apply, mat_eq, H2.coe_one]
    fin_cases i <;> fin_cases j <;> simp [dg_E, show ofR 1 = 1 by ext1 <;> simp]
  · have h1 := mem_peirceSpace.1 x.2
    rw [sub_mul, one_mul, h1, zero_smul, sub_zero]

/-- `dim H₂(𝕆) = 10`. -/
theorem finrank_H2O : finrank ℝ H2 = 10 := by
  rw [← blockEquiv.finrank_eq]
  exact (peirce_dims (isPrimitive_iff.2 ⟨E_mul_self 0, tr_E 0⟩)).2.2.2

/-- The proof of **Lemma 3.2**: `1 - p` is an idempotent of trace `2`, so it is not zero. -/
theorem one_sub_idem {p : J} (hp : IsPrimitive p) :
    (1 - p) * (1 - p) = 1 - p ∧ tr (1 - p) = 2 ∧ 1 - p ≠ 0 := by
  have h : tr (1 - p) = 2 := by rw [map_sub, tr_one, prim_trace hp]; norm_num
  refine ⟨?_, h, fun h0 => ?_⟩
  · rw [mul_sub, sub_mul, sub_mul, one_mul, one_mul, mul_one, hp.1, sub_self, sub_zero]
  · rw [h0, map_zero] at h; norm_num at h

/-- **Lemma 3.2** (The global identity is not the local Peirce anchor): for a primitive idempotent
`p`, `ℝ1 ≠ J₁(p) = ℝp`. As the text after the lemma says, the two lines have only `0` in common. -/
theorem lines_ne {p : J} (hp : IsPrimitive p) : peirceSpace ℝ p 1 = ℝ ∙ p ∧
    (ℝ ∙ (1 : J)) ≠ peirceSpace ℝ p 1 ∧ Disjoint (ℝ ∙ (1 : J)) (ℝ ∙ p) := by
  have h1 := (peirce_dims hp).1
  have h2 : Disjoint (ℝ ∙ (1 : J)) (ℝ ∙ p) := by
    refine disjoint_def.2 fun x hx hx' => ?_
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hx
    obtain ⟨s, hs⟩ := mem_span_singleton.1 hx'
    have h3 := congrArg tr hs
    rw [map_smul, map_smul, tr_one, prim_trace hp, smul_eq_mul, smul_eq_mul, mul_one] at h3
    have h4 : (s - r) • p = 0 := by
      have h5 := congrArg (p * ·) hs
      simp only [mul_smul_comm, hp.1, mul_one] at h5
      rw [sub_smul, h5, sub_self]
    have h6 := (smul_eq_zero.1 h4).resolve_right hp.2.1
    rw [show r = 0 by linarith, zero_smul]
  refine ⟨h1, fun h => ?_, h2⟩
  rw [h1] at h
  rw [h, disjoint_self, span_singleton_eq_bot] at h2
  exact hp.2.1 h2

/-- The coordinates of `h_p`: `h_p = (2/3) p - (1/3)(1 - p)`, so its part along `p` is `2/3`. -/
lemma hP_eq (p : J) : hP p = (2 / 3 : ℝ) • p - (1 / 3 : ℝ) • (1 - p) := by rw [hP]; module

lemma one_sub_mem {p : J} (hp : p * p = p) : 1 - p ∈ peirceSpace ℝ p 0 := by
  rw [mem_peirceSpace, mul_sub, mul_one, hp, sub_self, zero_smul]

/-- `J_{1/2}(p)`, `J₀(p)` and `ℝ h_p` are independent. -/
lemma refinement_zero {p a b : J} {s : ℝ} (hp : IsPrimitive p) (ha : a ∈ peirceSpace ℝ p (2⁻¹))
    (hb : b ∈ peirceSpace ℝ p 0) (h : a + b + s • hP p = 0) : a = 0 ∧ b = 0 ∧ s = 0 := by
  have h1 : (2 / 3 * s) • p ∈ peirceSpace ℝ p 1 := by
    rw [mem_peirceSpace, mul_smul_comm, hp.1, one_smul]
  have h2 : b - (1 / 3 * s) • (1 - p) ∈ peirceSpace ℝ p 0 :=
    sub_mem hb (smul_mem _ _ (one_sub_mem hp.1))
  obtain ⟨h3, h4, h5⟩ := peirce_unique (k := ℝ) two_ne_zero h1 ha h2 (by
    rw [← h, hP_eq]; module)
  have hs : s = 0 := by linarith [(smul_eq_zero.1 h3).resolve_right hp.2.1]
  exact ⟨h4, by simpa [hs] using h5, hs⟩

/-- `1 - 3p = -3 h_p`. -/
lemma three_hP (p : J) : 1 - (3 : ℝ) • p = (-3 : ℝ) • hP p := by rw [hP]; module

/-- **Lemma 3.3** (Local refinement of the visible sector). For a primitive idempotent `p`,
`h_p = p - (1/3) 1` lies in `J°`, `J₀°(p) = J₀(p) ∩ J°` has dimension `9`, and `J°` is the direct
sum of `J_{1/2}(p)`, `J₀°(p)` and `ℝ h_p`, of dimensions `16 + 9 + 1 = 26`. The direct sum is
stated as: the three subspaces are independent, and their sum is `J°`. -/
theorem refinement {p : J} (hp : IsPrimitive p) :
    hP p ∈ visible tau ∧
      iSupIndep ![peirceSpace ℝ p (2⁻¹), peirceSpace ℝ p 0 ⊓ visible tau, ℝ ∙ hP p] ∧
      peirceSpace ℝ p (2⁻¹) ⊔ (peirceSpace ℝ p 0 ⊓ visible tau) ⊔ ℝ ∙ hP p = visible tau ∧
      finrank ℝ (peirceSpace ℝ p (2⁻¹)) = 16 ∧
      finrank ℝ (peirceSpace ℝ p 0 ⊓ visible tau : Submodule ℝ J) = 9 ∧
      finrank ℝ (ℝ ∙ hP p) = 1 ∧ finrank ℝ (visible tau) = 16 + 9 + 1 := by
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := traceless_split hp
  have hh : hP p = (-(1 / 3) : ℝ) • (1 - (3 : ℝ) • p) := by rw [hP]; module
  have h6 : hP p ∈ V := by rw [hh]; exact smul_mem _ _ h3
  have h7 : hP p ≠ 0 := by
    rw [hh]; exact smul_ne_zero (by norm_num) h4
  rw [visible_tau.1]
  refine ⟨h6, ?_, le_antisymm ?_ ?_, (peirce_dims hp).2.2.1, h2, finrank_span_singleton h7,
    finrank_V⟩
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv h
    have hs : ∀ i, (if i ∈ s then v i else 0) ∈
        (![peirceSpace ℝ p (2⁻¹), peirceSpace ℝ p 0 ⊓ V, ℝ ∙ hP p] : Fin 3 → Submodule ℝ J) i :=
      fun i => by
        split_ifs with hi
        · exact hv i hi
        · exact zero_mem _
    have h8 : ∑ i, (if i ∈ s then v i else 0) = 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, h]
    rw [Fin.sum_univ_three] at h8
    obtain ⟨r, hr⟩ := mem_span_singleton.1 (hs 2)
    rw [← hr] at h8
    obtain ⟨e0, e1, e2⟩ := refinement_zero hp (hs 0) (hs 1).1 h8
    rw [e2, zero_smul] at hr
    intro i hi
    have h9 : ∀ i, (if i ∈ s then v i else 0) = 0 := by
      intro i
      fin_cases i
      · exact e0
      · exact e1
      · exact hr.symm
    simpa [hi] using h9 i
  · exact sup_le (sup_le h1 inf_le_right) ((span_singleton_le_iff_mem _ _).2 h6)
  · intro x hx
    obtain ⟨⟨a, b, s⟩, ⟨ha, hb, hs⟩, -⟩ := h5 x hx
    rw [hs, three_hP]
    exact add_mem_sup (add_mem_sup ha hb)
      (smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _)))

/-- **Lemma 3.3**, the formula of the proof: each `X ∈ J°` is `X = X_{1/2} + X₀° + s h_p` for
exactly one `X_{1/2} ∈ J_{1/2}(p)`, one `X₀° ∈ J₀°(p)` and one number `s`. -/
theorem refinement_unique {p : J} (hp : IsPrimitive p) {X : J} (hX : X ∈ visible tau) :
    ∃! q : J × J × ℝ, q.1 ∈ peirceSpace ℝ p (2⁻¹) ∧
      q.2.1 ∈ peirceSpace ℝ p 0 ⊓ visible tau ∧ X = q.1 + q.2.1 + q.2.2 • hP p := by
  rw [visible_tau.1] at hX ⊢
  obtain ⟨⟨a, b, s⟩, ⟨ha, hb, hs⟩, -⟩ := (traceless_split hp).2.2.2 X hX
  refine ⟨(a, b, s * -3), ⟨ha, hb, by rw [hs, three_hP, smul_smul]⟩, ?_⟩
  rintro ⟨a', b', s'⟩ ⟨ha', hb', hs'⟩
  rw [three_hP, smul_smul] at hs
  change X = a' + b' + s' • hP p at hs'
  obtain ⟨e0, e1, e2⟩ := refinement_zero hp (sub_mem ha' ha) (sub_mem hb'.1 hb.1)
    (s := s' - s * -3) (by
      have h1 : a' + b' + s' • hP p - (a + b + (s * -3) • hP p) = 0 := by
        rw [← hs', ← hs]; exact sub_self X
      rw [← h1]; module)
  exact Prod.ext (sub_eq_zero.1 e0) (Prod.ext (sub_eq_zero.1 e1) (sub_eq_zero.1 e2))

/-- The proof of **Lemma 3.3** derives the directness of the sum of three subspaces from "pairwise
trivial intersection". This does not suffice: three lines of the plane meet pairwise in `0`, and
their sum is not direct. The lemma is true; the paper's proof is completed by its last paragraph,
where the three subspaces span `J°` and the dimensions add up to `26`. -/
theorem pairwise_not_direct : ∃ A : Fin 3 → Submodule ℝ (ℝ × ℝ),
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ ¬ iSupIndep A := by
  have key : ∀ u v : ℝ × ℝ, u.1 * v.2 - u.2 * v.1 ≠ 0 → Disjoint (ℝ ∙ u) (ℝ ∙ v) := by
    refine fun u v h => disjoint_def.2 fun x hx hx' => ?_
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hx
    obtain ⟨s, hs⟩ := mem_span_singleton.1 hx'
    have h1 : s * v.1 = r * u.1 := congrArg Prod.fst hs
    have h2 : s * v.2 = r * u.2 := congrArg Prod.snd hs
    have h3 : r * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination -v.2 * h1 + v.1 * h2
    rw [(mul_eq_zero.1 h3).resolve_right h, zero_smul]
  refine ⟨fun i => ℝ ∙ ((![(1, 0), (0, 1), (1, 1)] : Fin 3 → ℝ × ℝ) i), fun i j hij => key _ _ ?_,
    fun h => ?_⟩
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at h
    have h1 := h Finset.univ ![(1, 0), (0, 1), (-1, -1)] (fun i _ => ?_) ?_ 0 (Finset.mem_univ _)
    · simp at h1
    · refine mem_span_singleton.2 ⟨(![1, 1, -1] : Fin 3 → ℝ) i, ?_⟩
      fin_cases i <;> simp
    · rw [Fin.sum_univ_three]; simp

/-- **Remark 3.1**: `h_p` is "the unique scalar Peirce direction with zero global trace": the
traceless elements of the plane spanned by `1` and `p` are the multiples of `h_p`. -/
theorem span_pair_inf {p : J} (hp : IsPrimitive p) :
    span ℝ {1, p} ⊓ visible tau = ℝ ∙ hP p ∧ (1 : J) ∉ visible tau ∧ p ∉ visible tau := by
  have h1 : (1 : J) ∉ visible tau := by rw [mem_J0, tr_one]; norm_num
  have h2 : p ∉ visible tau := by rw [mem_J0, prim_trace hp]; exact one_ne_zero
  refine ⟨?_, h1, h2⟩
  ext x
  rw [mem_inf, mem_span_pair, mem_span_singleton, mem_J0]
  constructor
  · rintro ⟨⟨a, b, rfl⟩, h⟩
    rw [map_add, map_smul, map_smul, tr_one, prim_trace hp, smul_eq_mul, smul_eq_mul] at h
    refine ⟨b, ?_⟩
    rw [hP, show a = -(1 / 3) * b by linarith]; module
  · rintro ⟨b, rfl⟩
    refine ⟨⟨-(1 / 3) * b, b, by rw [hP]; module⟩, ?_⟩
    rw [hP, map_smul, map_sub, map_smul, tr_one, prim_trace hp, smul_eq_mul, smul_eq_mul]
    ring

end ScalarResidue
