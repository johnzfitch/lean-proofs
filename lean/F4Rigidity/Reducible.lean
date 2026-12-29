/-
"Eiconal Algebras in Dimension Twenty-Six", Remark 11.1: "For an arbitrary cubic tensor the
irreducibility hypothesis is needed". An example for this sentence: a nonzero cubic form on
a nondegenerate quadratic space of dimension 26 for which `ker D_c` has dimension 52, but which does
not construct an Albert algebra. So the hypothesis on irreducibility in Corollary 11.7 cannot be
omitted. The same is true for Theorem 11.2, with `𝔥 = ker D_c`.

The space is `V = k²⁶` with the form `∑ x_i y_i`, and `C(x) = x_0 ∑ m_i x_i²`, where `m_0 = 0` and
the numbers `m_1, …, m_25` take the values `1, …, 8` in blocks of the lengths
`9, 4, 4, 3, 2, 1, 1, 1`. A skew matrix `N` annihilates `C` if and only if `N_ij = 0` for all `i`,
`j` with `m_i ≠ m_j`. So `ker D_c` is the sum of the orthogonal Lie algebras of the blocks, of
dimension `36 + 6 + 6 + 3 + 1 = 52`. It annihilates `e_0`, and `e_0 ⋆ e_0 = 0`, so (E) does not hold
for any multiple of `C`.
-/
import F4Rigidity.FiftyTwo

namespace F4Rigidity

open Module Finset EiconalAlgebra EiconalAlgebra.MetricAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The numbers `m_i`. Two coordinates are in the same block if `m_i = m_j`. -/
def blockNo : Fin 26 → ℕ :=
  ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 5, 5, 6, 7, 8]

private lemma blockNo_ne : ∀ j, j ≠ 0 → blockNo 0 ≠ blockNo j := by decide

/-- The pairs `i < j` in the same block. -/
abbrev BlockPair : Type := {p : Fin 26 × Fin 26 // p.1 < p.2 ∧ blockNo p.1 = blockNo p.2}

private lemma card_blockPair : Fintype.card BlockPair = 52 := by decide +kernel

variable (k : Type*) [Field k]

/-- The form `∑ x_i y_i`. -/
def dotForm : LinearMap.BilinForm k (Fin 26 → k) :=
  LinearMap.mk₂ k (fun x y => ∑ i, x i * y i)
    (fun x x' y => by simp only [Pi.add_apply, add_mul, sum_add_distrib])
    (fun a x y => by simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc])
    (fun x y y' => by simp only [Pi.add_apply, mul_add, sum_add_distrib])
    (fun a x y => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => by ring)

/-- The form `∑ m_i x_i y_i`. -/
def blockForm : LinearMap.BilinForm k (Fin 26 → k) :=
  LinearMap.mk₂ k (fun x y => ∑ i, (blockNo i : k) * (x i * y i))
    (fun x x' y => by simp only [Pi.add_apply, add_mul, mul_add, sum_add_distrib])
    (fun a x y => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => by ring)
    (fun x y y' => by simp only [Pi.add_apply, mul_add, sum_add_distrib])
    (fun a x y => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => by ring)

/-- The symmetric trilinear form `F` with `F(x,x,x) = 3 x_0 ∑ m_i x_i²`. -/
def blockCubic : (Fin 26 → k) →ₗ[k] (Fin 26 → k) →ₗ[k] (Fin 26 → k) →ₗ[k] k :=
  LinearMap.mk₂ k (fun x y => x 0 • blockForm k y + y 0 • blockForm k x +
      blockForm k x y • LinearMap.proj 0)
    (fun x x' y => by
      simp only [Pi.add_apply, map_add, LinearMap.add_apply, add_smul, smul_add]; abel)
    (fun a x y => by
      simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; module)
    (fun x y y' => by
      simp only [Pi.add_apply, map_add, add_smul, smul_add]; abel)
    (fun a x y => by
      simp only [Pi.smul_apply, map_smul, smul_eq_mul]; module)

variable {k}

lemma dotForm_apply (x y : Fin 26 → k) : dotForm k x y = ∑ i, x i * y i := rfl

lemma blockForm_apply (x y : Fin 26 → k) :
    blockForm k x y = ∑ i, (blockNo i : k) * (x i * y i) := rfl

lemma blockCubic_apply (x y z : Fin 26 → k) : blockCubic k x y z =
    x 0 * blockForm k y z + y 0 * blockForm k x z + blockForm k x y * z 0 := rfl

lemma dotForm_symm (x y : Fin 26 → k) : dotForm k x y = dotForm k y x := by
  rw [dotForm_apply, dotForm_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma blockForm_symm (x y : Fin 26 → k) : blockForm k x y = blockForm k y x := by
  rw [blockForm_apply, blockForm_apply]
  exact sum_congr rfl fun i _ => by rw [mul_comm (x i)]

lemma dotForm_single (x : Fin 26 → k) (i : Fin 26) : dotForm k x (Pi.single i 1) = x i := by
  simp [dotForm_apply, Pi.single_apply]

lemma blockForm_single (x : Fin 26 → k) (i : Fin 26) :
    blockForm k x (Pi.single i 1) = blockNo i * x i := by
  simp [blockForm_apply, Pi.single_apply]

lemma blockForm_single' (x : Fin 26 → k) (i : Fin 26) :
    blockForm k (Pi.single i 1) x = blockNo i * x i := by rw [blockForm_symm, blockForm_single]

lemma dotForm_nondegenerate : (dotForm k).Nondegenerate := by
  have key : ∀ x, (∀ y, dotForm k x y = 0) → x = 0 := fun x hx =>
    funext fun i => by rw [← dotForm_single x i, hx]; rfl
  exact ⟨key, fun y hy => key y fun x => by rw [dotForm_symm]; exact hy x⟩

variable (k) in
/-- `(V, B, ⋆)` with `B(x ⋆ y, z) = F(x,y,z)`. -/
noncomputable def blockAlgebra : MetricAlgebra k (Fin 26 → k) :=
  MetricAlgebra.ofCubic (dotForm k) dotForm_nondegenerate dotForm_symm (blockCubic k)
    (fun x y z => by
      rw [blockCubic_apply, blockCubic_apply, blockForm_symm x y]; ring)
    (fun x y z => by
      rw [blockCubic_apply, blockCubic_apply, blockForm_symm y z]; ring)

lemma blockAlgebra_c (x y z : Fin 26 → k) : (blockAlgebra k).c x y z =
    x 0 * blockForm k y z + y 0 * blockForm k x z + blockForm k x y * z 0 :=
  ofCubic_c _ _ _ _ _ _ x y z

variable [CharZero k]

/-- `ker D_c` in terms of matrices: the skew matrices with `N_ij = 0` for `m_i ≠ m_j`. -/
lemma mem_kerDefect_block (N : Matrix (Fin 26) (Fin 26) k) :
    Matrix.toLin' N ∈ (blockAlgebra k).kerDefect ↔
      (∀ i j, N i j = -N j i) ∧ ∀ i j, blockNo i ≠ blockNo j → N i j = 0 := by
  have hN : ∀ i j, Matrix.toLin' N (Pi.single j 1) i = N i j := fun i j => by
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]; rfl
  have hNx : ∀ x i, Matrix.toLin' N x i = ∑ j, N i j * x j := fun x i => rfl
  rw [mem_kerDefect, mem_so]
  constructor
  · rintro ⟨h1, h2⟩
    have hs : ∀ i j, N i j = -N j i := fun i j => by
      have h : dotForm k (Matrix.toLin' N (Pi.single j 1)) (Pi.single i 1) =
          -dotForm k (Pi.single j 1) (Matrix.toLin' N (Pi.single i 1)) := h1 _ _
      rwa [dotForm_symm (Pi.single j 1), dotForm_single, dotForm_single, hN, hN] at h
    have h0 : ∀ i, N i i = 0 := fun i => self_eq_neg.1 (hs i i)
    have hD : ∀ x y z : Fin 26 → k, (blockAlgebra k).c (Matrix.toLin' N x) y z +
        (blockAlgebra k).c x (Matrix.toLin' N y) z +
        (blockAlgebra k).c x y (Matrix.toLin' N z) = 0 := fun x y z => by
      rw [← Dc_apply, h2]; rfl
    have hz : ∀ i, i ≠ 0 → N 0 i = 0 := fun i hi => by
      have h := hD (Pi.single i 1) (Pi.single i 1) (Pi.single i 1)
      have h3 : (Pi.single i 1 : Fin 26 → k) 0 = 0 := Pi.single_eq_of_ne (Ne.symm hi) _
      simp only [blockAlgebra_c, blockForm_single, h3, hN, Pi.single_eq_same] at h
      have h4 : (blockNo i : k) ≠ 0 := Nat.cast_ne_zero.2 fun h5 => blockNo_ne i hi h5.symm
      have h5 : (3 * blockNo i : k) * N 0 i = 0 := by linear_combination h
      exact (mul_eq_zero.1 h5).resolve_left (mul_ne_zero three_ne_zero h4)
    refine ⟨hs, fun i j hij => ?_⟩
    rcases eq_or_ne i 0 with rfl | hi
    · exact hz j fun h => hij (by rw [h])
    rcases eq_or_ne j 0 with rfl | hj
    · rw [hs, hz i hi, neg_zero]
    have h := hD (Pi.single 0 1) (Pi.single i 1) (Pi.single j 1)
    have h3 : (Pi.single i 1 : Fin 26 → k) 0 = 0 := Pi.single_eq_of_ne (Ne.symm hi) _
    have h4 : (Pi.single j 1 : Fin 26 → k) 0 = 0 := Pi.single_eq_of_ne (Ne.symm hj) _
    have h5 : (Pi.single 0 1 : Fin 26 → k) 0 = 1 := Pi.single_eq_same _ _
    have h7 : (Pi.single 0 1 : Fin 26 → k) j = 0 := Pi.single_eq_of_ne hj _
    simp only [blockAlgebra_c, blockForm_single, blockForm_single', h3, h4, h5, h7, hN, h0,
      hz j hj] at h
    have h6 : ((blockNo i : k) - blockNo j) * N i j = 0 := by
      linear_combination h - (blockNo j : k) * hs j i
    exact (mul_eq_zero.1 h6).resolve_left
      (sub_ne_zero.2 fun h7 => hij (Nat.cast_injective h7))
  · rintro ⟨hs, hb⟩
    have h0 : ∀ x, Matrix.toLin' N x 0 = 0 := fun x => by
      rw [hNx]
      refine sum_eq_zero fun j _ => ?_
      rcases eq_or_ne j 0 with rfl | hj
      · rw [self_eq_neg.1 (hs 0 0), zero_mul]
      · rw [hb 0 j (blockNo_ne j hj), zero_mul]
    have hq : ∀ x y, blockForm k (Matrix.toLin' N x) y + blockForm k x (Matrix.toLin' N y) = 0 :=
      fun x y => by
        simp only [blockForm_apply, hNx, mul_sum, sum_mul]
        rw [sum_comm (f := fun i j => (blockNo i : k) * (x i * (N i j * y j))),
          ← sum_add_distrib]
        refine sum_eq_zero fun i _ => ?_
        rw [← sum_add_distrib]
        refine sum_eq_zero fun j _ => ?_
        by_cases hij : blockNo i = blockNo j
        · rw [hs j i, hij]; ring
        · rw [hb i j hij, hb j i (Ne.symm hij)]; ring
    refine ⟨fun x y => ?_, ?_⟩
    · change dotForm k _ _ = -dotForm k _ _
      simp only [dotForm_apply, hNx, mul_sum, sum_mul]
      rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by rw [hs j i]; ring
    · refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_
      rw [Dc_apply]
      simp only [blockAlgebra_c, h0, LinearMap.zero_apply]
      linear_combination x 0 * hq y z + y 0 * hq x z + z 0 * hq x y

/-- The skew matrix with given entries at the pairs `i < j` of one block. -/
def blockMatrix : (BlockPair → k) →ₗ[k] Matrix (Fin 26) (Fin 26) k where
  toFun f := Matrix.of fun i j =>
    (if h : i < j ∧ blockNo i = blockNo j then f ⟨(i, j), h⟩ else 0) -
      if h : j < i ∧ blockNo j = blockNo i then f ⟨(j, i), h⟩ else 0
  map_add' f g := by
    ext i j
    simp only [Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
    split_ifs <;> ring
  map_smul' a f := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

omit [CharZero k] in
lemma blockMatrix_apply (f : BlockPair → k) (i j : Fin 26) : blockMatrix f i j =
    (if h : i < j ∧ blockNo i = blockNo j then f ⟨(i, j), h⟩ else 0) -
      if h : j < i ∧ blockNo j = blockNo i then f ⟨(j, i), h⟩ else 0 := rfl

/-- `dim ker D_c = 52`. -/
lemma finrank_kerDefect_block : finrank k (blockAlgebra k).kerDefect = 52 := by
  let T : (BlockPair → k) →ₗ[k] Module.End k (Fin 26 → k) :=
    (Matrix.toLin' (R := k) (m := Fin 26) (n := Fin 26)).toLinearMap ∘ₗ blockMatrix
  have hT : Function.Injective T := by
    refine Matrix.toLin'.injective.comp fun f g hfg => funext fun p => ?_
    have h := congrFun (congrFun hfg p.1.1) p.1.2
    simp only [blockMatrix_apply] at h
    have h1 : ¬ (p.1.2 < p.1.1 ∧ blockNo p.1.2 = blockNo p.1.1) := fun h => lt_asymm p.2.1 h.1
    rwa [dite_eq_left p.2, dite_eq_left p.2, dite_eq_right h1, dite_eq_right h1, sub_zero,
      sub_zero] at h
  have hr : LinearMap.range T = (blockAlgebra k).kerDefect.toSubmodule := by
    refine le_antisymm ?_ fun X hX => ?_
    · rintro _ ⟨f, rfl⟩
      refine (mem_kerDefect_block (blockMatrix f)).2 ⟨fun i j => ?_, fun i j hij => ?_⟩
      · rw [blockMatrix_apply, blockMatrix_apply, neg_sub]
      · rw [blockMatrix_apply, dite_eq_right fun h => hij h.2,
          dite_eq_right fun h => hij h.2.symm, sub_zero]
    · obtain ⟨N, rfl⟩ := Matrix.toLin'.surjective X
      obtain ⟨hs, hb⟩ := (mem_kerDefect_block N).1 hX
      refine ⟨fun p => N p.1.1 p.1.2, congrArg Matrix.toLin' ?_⟩
      ext i j
      rw [blockMatrix_apply]
      by_cases hij : blockNo i = blockNo j
      · rcases lt_trichotomy i j with h | rfl | h
        · rw [dite_eq_left ⟨h, hij⟩, dite_eq_right fun h' => lt_asymm h h'.1, sub_zero]
        · rw [dite_eq_right fun h => lt_irrefl _ h.1, sub_zero, self_eq_neg.1 (hs i i)]
        · rw [dite_eq_right fun h' => lt_asymm h h'.1, dite_eq_left ⟨h, hij.symm⟩, zero_sub, hs i j]
      · rw [dite_eq_right fun h => hij h.2, dite_eq_right fun h => hij h.2.symm, sub_zero,
          hb i j hij]
  have h1 := LinearMap.finrank_range_of_inj hT
  rw [hr, finrank_fintype_fun_eq_card, card_blockPair] at h1
  exact h1

variable (k) in
/-- Remark 11.1, "for an arbitrary cubic tensor the irreducibility hypothesis is needed":
over every field of characteristic zero there are a nondegenerate quadratic space `(V, B)` of
dimension 26 and a nonzero cubic form `C` with `dim ker D_c = 52` that does not construct an Albert
algebra. Here `ker D_c` annihilates a nonzero vector, and `x ⋆ (x ⋆ x) = r B(x,x) x` holds for all
`x` for no `r ≠ 0`, so that no multiple of `C` satisfies (E). -/
theorem irreducibility_needed : ∃ A : MetricAlgebra k (Fin 26 → k), A.B.Nondegenerate ∧
    (∃ x, A.C x ≠ 0) ∧ finrank k A.kerDefect = 52 ∧ (∃ x, x ≠ 0 ∧ ∀ X ∈ A.kerDefect, X x = 0) ∧
    (∀ r : k, (∀ x, A.mul x (A.mul x x) = (r * A.B x x) • x) → r = 0) ∧ ¬ ConstructsAlbert A := by
  have he : (Pi.single 0 1 : Fin 26 → k) ≠ 0 := fun h => by
    have h1 := congrFun h 0
    rw [Pi.single_eq_same] at h1
    exact one_ne_zero h1
  have hr : ∀ r : k, (∀ x, (blockAlgebra k).mul x ((blockAlgebra k).mul x x) =
      (r * (blockAlgebra k).B x x) • x) → r = 0 := fun r h => by
    have h1 : (blockAlgebra k).mul (Pi.single 0 1) (Pi.single 0 1) = 0 := by
      refine eq_zero (E := blockAlgebra k) dotForm_nondegenerate fun z => ?_
      have h2 := blockAlgebra_c (k := k) (Pi.single 0 1) (Pi.single 0 1) z
      rw [blockForm_symm _ z, blockForm_single, blockForm_single] at h2
      have h3 : (blockNo 0 : k) = 0 := Nat.cast_zero
      rw [h3] at h2
      refine h2.trans ?_
      ring
    have h2 := h (Pi.single 0 1)
    rw [h1, map_zero, eq_comm, smul_eq_zero, or_iff_left he] at h2
    have h3 : (blockAlgebra k).B (Pi.single 0 1) (Pi.single 0 1) = 1 :=
      (dotForm_single _ _).trans (Pi.single_eq_same _ _)
    rwa [h3, mul_one] at h2
  refine ⟨blockAlgebra k, dotForm_nondegenerate, ⟨Pi.single 0 1 + Pi.single 1 1, ?_⟩,
    finrank_kerDefect_block, ⟨Pi.single 0 1, he, fun X hX => ?_⟩, hr,
    fun ⟨r, h, h0, _⟩ => h0 (hr r h)⟩
  · have h1 : (Pi.single 1 1 : Fin 26 → k) 0 = 0 := Pi.single_eq_of_ne (by decide) _
    have h2 : (Pi.single 0 1 : Fin 26 → k) 1 = 0 := Pi.single_eq_of_ne (by decide) _
    have h3 : (blockNo 0 : k) = 0 := Nat.cast_zero
    have h4 : (blockNo 1 : k) = 1 := Nat.cast_one
    rw [C, blockAlgebra_c]
    simp only [map_add, LinearMap.add_apply, blockForm_single, Pi.add_apply, Pi.single_eq_same,
      h1, h2, h3, h4]
    norm_num
  · obtain ⟨N, rfl⟩ := Matrix.toLin'.surjective X
    obtain ⟨hs, hb⟩ := (mem_kerDefect_block N).1 hX
    funext i
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
    change N i 0 = 0
    rcases eq_or_ne i 0 with rfl | hi
    · exact self_eq_neg.1 (hs 0 0)
    · exact hb i 0 (Ne.symm (blockNo_ne i hi))

end F4Rigidity
