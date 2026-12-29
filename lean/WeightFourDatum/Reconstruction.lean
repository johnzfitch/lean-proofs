/-
"The Weight-Four Datum", tools for Definition 3.1: vertex algebras from generating fields.

Let `U` be a vector space with a vector `vac` and an operator `T`, `T vac = 0`, and let `Hᵢ` be
fields on `U` that are local to each other, with `Hᵢ(n) vac = 0` for `n ≥ 0` and
`[T, Hᵢ(n)] = -n Hᵢ(n-1)`, such that `U` is spanned by the vectors `H_{i₁}(n₁) ⋯ H_{i_k}(n_k) vac`.
Then there is a vertex algebra on `U` in which `Hᵢ` is the field of the vector `Hᵢ(-1) vac`
(`ofFields`, `ofFields_prod`). This is the existence theorem in the textbooks that the paper cites.

The field of a vector `u` is the unique field `A` that is local to all `Hᵢ`, has the two properties
above, and satisfies `A(-1) vac = u`. Uniqueness is `Good.ext`. Existence follows from the
generation: such fields are closed under `A ↦ Hᵢ_(r) A`.
-/
import WeightFourDatum.FieldProducts
import WeightFourDatum.VertexAlgebra
import Mathlib.Algebra.Module.Submodule.Range

namespace WeightFourDatum

namespace Field

noncomputable section

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- The hypotheses of the existence theorem. -/
structure Generating {I : Type*} (H : I → ℤ → Module.End ℝ U) (vac : U) (T : Module.End ℝ U) :
    Prop where
  isField : ∀ i, IsField (H i)
  isLocal : ∀ i j, Local (H i) (H j)
  creation : ∀ i (n : ℤ), 0 ≤ n → H i n vac = 0
  transl : ∀ i (n : ℤ) c, T (H i n c) - H i n (T c) = -(n • H i (n - 1) c)
  transl_vac : T vac = 0
  generates : ∀ S : Submodule ℝ U, vac ∈ S → (∀ i (n : ℤ), ∀ u ∈ S, H i n u ∈ S) → S = ⊤

variable {I : Type*} {H : I → ℤ → Module.End ℝ U} {vac : U} {T : Module.End ℝ U}

/-- The fields that are local to the `Hᵢ`, create a vector from `vac` and are translation
covariant. -/
structure Good (H : I → ℤ → Module.End ℝ U) (vac : U) (T : Module.End ℝ U)
    (A : ℤ → Module.End ℝ U) : Prop where
  isField : IsField A
  creation : ∀ n : ℤ, 0 ≤ n → A n vac = 0
  transl : ∀ (n : ℤ) c, T (A n c) - A n (T c) = -(n • A (n - 1) c)
  isLocal : ∀ i, Local (H i) A

variable {A B : ℤ → Module.End ℝ U}

lemma IsField.add (hA : IsField A) (hB : IsField B) : IsField (A + B) := fun c => by
  obtain ⟨N, hN⟩ := hA c
  obtain ⟨M, hM⟩ := hB c
  exact ⟨max N M, fun n hn => by
    rw [Pi.add_apply, LinearMap.add_apply, hN n (le_trans (le_max_left N M) hn),
      hM n (le_trans (le_max_right N M) hn), add_zero]⟩

lemma IsField.smul (r : ℝ) (hA : IsField A) : IsField (r • A) := fun c =>
  (hA c).imp fun N hN n hn => by rw [Pi.smul_apply, LinearMap.smul_apply, hN n hn, smul_zero]

lemma Good.add (hA : Good H vac T A) (hB : Good H vac T B) : Good H vac T (A + B) where
  isField := hA.isField.add hB.isField
  creation n hn := by
    rw [Pi.add_apply, LinearMap.add_apply, hA.creation n hn, hB.creation n hn, add_zero]
  transl n c := by
    have h1 := hA.transl n c
    have h2 := hB.transl n c
    simp only [Pi.add_apply, LinearMap.add_apply, map_add, smul_add] at h1 h2 ⊢
    rw [neg_add, ← h1, ← h2]
    abel
  isLocal i := (hA.isLocal i).add (hB.isLocal i)

lemma Good.smul (r : ℝ) (hA : Good H vac T A) : Good H vac T (r • A) where
  isField := hA.isField.smul r
  creation n hn := by rw [Pi.smul_apply, LinearMap.smul_apply, hA.creation n hn, smul_zero]
  transl n c := by
    have h1 := hA.transl n c
    simp only [Pi.smul_apply, LinearMap.smul_apply, map_smul] at h1 ⊢
    rw [← smul_sub, h1, smul_neg, smul_comm]
  isLocal i := (hA.isLocal i).smul r

/-- The identity field. -/
def one : ℤ → Module.End ℝ U := fun n => if n = -1 then 1 else 0

lemma one_apply (n : ℤ) (c : U) : one n c = if n = -1 then c else 0 := by
  rw [one]; split <;> rfl

lemma dif_one (A : ℤ → Module.End ℝ U) (m n : ℤ) : dif one A 0 m n = 0 := by
  rw [dif, one]; split <;> simp

lemma good_one : Good H vac T one where
  isField c := ⟨0, fun n hn => by rw [one_apply, ite_eq_right (by omega)]⟩
  creation n hn := by rw [one_apply, ite_eq_right (by omega)]
  transl n c := by
    rw [one_apply, one_apply, one_apply]
    rcases eq_or_ne n (-1) with rfl | h1
    · simp
    · rw [ite_eq_right h1, ite_eq_right h1, map_zero, sub_zero]
      rcases eq_or_ne n 0 with rfl | h0
      · simp
      · rw [ite_eq_right (by omega), smul_zero, neg_zero]
  isLocal i := Local.symm ⟨0, dif_one _⟩

/-! ### Uniqueness -/

lemma Good.vac_eq_zero (hT : T vac = 0) (hA : Good H vac T A) (h0 : A (-1) vac = 0) (n : ℤ) :
    A n vac = 0 := by
  rcases lt_or_ge n 0 with hn | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -1 - k := ⟨(-1 - n).toNat, by omega⟩
    clear hn
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have h1 := hA.transl (-1 - k) vac
      rw [ih, hT, map_zero, map_zero, sub_zero, zero_eq_neg, ← Int.cast_smul_eq_zsmul ℝ] at h1
      rw [Nat.cast_succ, show -1 - ((k : ℤ) + 1) = -1 - k - 1 by ring]
      exact (smul_eq_zero.1 h1).resolve_left (Int.cast_ne_zero.2 (by omega))
  · exact hA.creation n hn

/-- If `A` is local to a field `D` and all `A_(n)` kill `u`, then they kill `D_(m) u`. -/
lemma kill_of_local {D : ℤ → Module.End ℝ U} (hD : IsField D) (h : Local D A) {u : U}
    (hu : ∀ n, A n u = 0) (m n : ℤ) : A n (D m u) = 0 := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨M, hM⟩ := hD u
  have h1 : ∀ N m n, M ≤ m → dif D A N m n u = 0 := fun N => by
    induction N with
    | zero =>
      intro m n hm
      simp [dif, hu, hM m hm]
    | succ N ih =>
      intro m n hm
      rw [dif, LinearMap.sub_apply, ih _ _ hm, ih _ _ (by omega), sub_zero]
  have h2 : ∀ N, (∀ m n, dif D A N m n u = 0) → ∀ m n, dif D A 0 m n u = 0 := fun N => by
    induction N with
    | zero => exact id
    | succ N ih =>
      intro h3
      refine ih fun m n => ?_
      have h4 : ∀ (k : ℕ) m n, dif D A N m n u = dif D A N (m + k) (n - k) u := fun k => by
        induction k with
        | zero => simp
        | succ k ihk =>
          intro m n
          have h5 := h3 (m + k) (n - k - 1)
          rw [dif, LinearMap.sub_apply, sub_add_cancel, sub_eq_zero] at h5
          rw [ihk, ← h5, Nat.cast_succ, ← add_assoc, ← sub_sub]
      rw [h4 (M - m).toNat]
      exact h1 _ _ _ (by omega)
  have h3 := h2 N (fun m n => by rw [hN, LinearMap.zero_apply]) m n
  simpa [dif, hu] using h3

/-- A field with the three properties is determined by the vector it creates. -/
theorem Good.ext (hG : Generating H vac T) (hA : Good H vac T A) (hB : Good H vac T B)
    (h : A (-1) vac = B (-1) vac) : A = B := by
  have hC : Good H vac T (A + (-1 : ℝ) • B) := hA.add (hB.smul _)
  have hC0 : (A + (-1 : ℝ) • B) (-1) vac = 0 := by
    rw [Pi.add_apply, Pi.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, h]; module
  have h1 := hC.vac_eq_zero hG.transl_vac hC0
  let S : Submodule ℝ U := ⨅ n, LinearMap.ker ((A + (-1 : ℝ) • B) n)
  have hS : S = ⊤ := hG.generates S ((Submodule.mem_iInf _).2 h1) fun i m u hu =>
    (Submodule.mem_iInf _).2 fun n => kill_of_local (hG.isField i) (hC.isLocal i)
      (fun k => (Submodule.mem_iInf _).1 hu k) m n
  funext n
  refine LinearMap.ext fun u => ?_
  have h2 : u ∈ S := by rw [hS]; trivial
  have h3 : A n u + (-1 : ℝ) • B n u = 0 := (Submodule.mem_iInf _).1 h2 n
  rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h3
  exact h3

/-! ### Products of good fields -/

omit [Module ℝ U] in
lemma sum_shift (r : ℤ) (f : ℕ → U) {N : ℕ} (hf : f N = 0) :
    ∑ j ∈ Finset.range N, (((-1) ^ j * Ring.choose r j) * (r - j)) • f (j + 1) +
      ∑ j ∈ Finset.range N, (((-1) ^ j * Ring.choose r j) * (j : ℤ)) • f j = 0 := by
  have h1 : ∀ j : ℕ, ((-1) ^ j * Ring.choose r j) * (r - j) =
      -(((-1) ^ (j + 1) * Ring.choose r (j + 1)) * ((j + 1 : ℕ) : ℤ)) := fun j => by
    have h2 := Ring.choose_smul_choose r (Nat.le_succ j)
    rw [Nat.succ_eq_add_one, Nat.choose_succ_self_right, Nat.add_sub_cancel_left,
      Ring.choose_one_right, nsmul_eq_mul] at h2
    rw [mul_assoc, ← h2]
    ring
  have h3 := Finset.sum_range_succ' (fun j : ℕ =>
    (((-1) ^ j * Ring.choose r j) * (j : ℤ)) • f j) N
  rw [Finset.sum_range_succ, hf, smul_zero, add_zero, Nat.cast_zero, mul_zero, zero_smul,
    add_zero] at h3
  rw [h3, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => by rw [h1, neg_smul, neg_add_cancel]

/-- The product `A_(r) B` creates `A_(r) (B_(-1) vac)`. -/
lemma fprod_vac (hA : Good H vac T A) (hB : Good H vac T B) (r : ℤ) :
    fprod hA.isField hB.isField r (-1) vac = A r (B (-1) vac) ∧
      ∀ n : ℤ, 0 ≤ n → fprod hA.isField hB.isField r n vac = 0 := by
  constructor
  · rw [fprod_apply, J_eq (N := 1) (fun k hk => hA.creation k (by push_cast at hk; omega))
      (fun k hk => hB.creation k (by push_cast at hk; omega)), Finset.sum_range_one]
    simp [hA.creation 0 le_rfl]
  · intro n hn
    rw [fprod_apply, J_eq (N := 0) (fun k hk => hA.creation k (by simpa using hk))
      (fun k hk => hB.creation k (by push_cast at hk; omega)), Finset.sum_range_zero]

lemma fprod_transl (hA : Good H vac T A) (hB : Good H vac T B) (r n : ℤ) (c : U) :
    T (fprod hA.isField hB.isField r n c) - fprod hA.isField hB.isField r n (T c) =
      -(n • fprod hA.isField hB.isField r (n - 1) c) := by
  obtain ⟨N, h1, h2⟩ := exists_bound hA.isField hB.isField (-1) (n - 1) c
  obtain ⟨M, h3, h4⟩ := exists_bound hA.isField hB.isField 0 n (T c)
  have s1 := sum_shift r (fun j => A (r - j) (B (n + j - 1) c)) (N := N + M)
    (by rw [h2 _ (by push_cast; omega), map_zero])
  have s2 := sum_shift r (fun j => (r.negOnePow : ℤ) • B (n + r - j) (A ((j : ℤ) - 1) c))
    (N := N + M) (by rw [h1 _ (by push_cast; omega), map_zero, smul_zero])
  rw [fprod_apply, fprod_apply, fprod_apply,
    J_eq (N := N + M) (fun k hk => h1 k (by push_cast at hk; omega))
      (fun k hk => h2 k (by push_cast at hk; omega)),
    J_eq (N := N + M) (fun k hk => h3 k (by push_cast at hk; omega))
      (fun k hk => h4 k (by push_cast at hk; omega)),
    J_eq (N := N + M) (fun k hk => h1 k (by push_cast at hk; omega))
      (fun k hk => h2 k (by push_cast at hk; omega)), map_sum, ← Finset.sum_sub_distrib,
    Finset.smul_sum, ← Finset.sum_neg_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_add_distrib] at s1 s2
  have s3 := congrArg₂ (· - ·) s2 s1
  simp only [sub_zero, ← Finset.sum_sub_distrib] at s3
  rw [← s3]
  refine Finset.sum_congr rfl fun j _ => ?_
  have t1 : ∀ m k c, T (A m (B k c)) =
      A m (B k (T c)) - k • A m (B (k - 1) c) - m • A (m - 1) (B k c) := fun m k c => by
    have a1 := hA.transl m (B k c)
    have a2 := hB.transl k c
    rw [sub_eq_iff_eq_add] at a1 a2
    rw [a1, a2, map_add, map_neg, map_zsmul]
    abel
  have t2 : ∀ m k c, T (B m (A k c)) =
      B m (A k (T c)) - k • B m (A (k - 1) c) - m • B (m - 1) (A k c) := fun m k c => by
    have a1 := hB.transl m (A k c)
    have a2 := hA.transl k c
    rw [sub_eq_iff_eq_add] at a1 a2
    rw [a1, a2, map_add, map_neg, map_zsmul]
    abel
  rw [map_zsmul, map_sub, map_zsmul, t1, t2]
  have e1 : n + ((j + 1 : ℕ) : ℤ) - 1 = n + j := by push_cast; ring
  have e2 : ((j + 1 : ℕ) : ℤ) - 1 = j := by push_cast; ring
  have e3 : r - ((j + 1 : ℕ) : ℤ) = r - j - 1 := by push_cast; ring
  have e4 : n + r - ((j + 1 : ℕ) : ℤ) = n + r - j - 1 := by push_cast; ring
  have e5 : n - 1 + (j : ℤ) = n + j - 1 := by ring
  have e6 : n - 1 + r - (j : ℤ) = n + r - j - 1 := by ring
  simp only [e1, e2, e3, e4, e5, e6, zero_add]
  module

/-- The products of good fields that are local to each other are good. -/
lemma good_fprod (hA : Good H vac T A) (hB : Good H vac T B)
    (hAB : Local A B) (r : ℤ) : Good H vac T (fprod hA.isField hB.isField r) where
  isField := isField_fprod _ _ r
  creation := (fprod_vac hA hB r).2
  transl := fprod_transl hA hB r
  isLocal i := (hAB.fprod hA.isField hB.isField (hA.isLocal i).symm (hB.isLocal i).symm r).symm

lemma Generating.good (hG : Generating H vac T) (i : I) : Good H vac T (H i) :=
  ⟨hG.isField i, hG.creation i, hG.transl i, fun j => hG.isLocal j i⟩

/-- The fields obtained from the identity by the operations `A ↦ Hᵢ_(r) A` and linear
combinations. -/
inductive Gen (H : I → ℤ → Module.End ℝ U) : (ℤ → Module.End ℝ U) → Prop
  | one : Gen H one
  | add {A B : ℤ → Module.End ℝ U} : Gen H A → Gen H B → Gen H (A + B)
  | smul (r : ℝ) {A : ℤ → Module.End ℝ U} : Gen H A → Gen H (r • A)
  | fprod (i : I) (r : ℤ) {A : ℤ → Module.End ℝ U} (hi : IsField (H i)) (hA : IsField A) :
      Gen H A → Gen H (fprod hi hA r)

lemma Gen.good (hG : Generating H vac T) (hA : Gen H A) : Good H vac T A := by
  induction hA with
  | one => exact good_one
  | add _ _ h1 h2 => exact h1.add h2
  | smul r _ h => exact h.smul r
  | fprod i r hi hA _ h => exact good_fprod (hG.good i) h (h.isLocal i) r

lemma Gen.isLocal (hG : Generating H vac T) (hA : Gen H A) (hB : Good H vac T B) : Local A B := by
  induction hA with
  | one => exact ⟨0, dif_one _⟩
  | add _ _ h1 h2 => exact (h1.symm.add h2.symm).symm
  | smul r _ h => exact (h.symm.smul r).symm
  | fprod i r hi hA h' h =>
    exact ((h'.good hG).isLocal i).fprod hi hA (hB.isLocal i) h r

/-- Every vector is created by a field. -/
lemma exists_gen (hG : Generating H vac T) (u : U) : ∃ A, Gen H A ∧ A (-1) vac = u := by
  let S : Submodule ℝ U :=
    { carrier := {u | ∃ A, Gen H A ∧ A (-1) vac = u}
      zero_mem' := ⟨(0 : ℝ) • one, .smul 0 .one, by simp⟩
      add_mem' := by
        rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
        exact ⟨A + B, hA.add hB, rfl⟩
      smul_mem' := by
        rintro r _ ⟨A, hA, rfl⟩
        exact ⟨r • A, hA.smul r, rfl⟩ }
  have hS : S = ⊤ := hG.generates S ⟨one, .one, by rw [one_apply, ite_eq_left rfl]⟩ (by
    rintro i n _ ⟨A, hA, rfl⟩
    exact ⟨_, hA.fprod i n (hG.isField i) (hA.good hG).isField,
      (fprod_vac (hG.good i) (hA.good hG) n).1⟩)
  have h2 : u ∈ S := by rw [hS]; trivial
  exact h2

/-- The field of a vector. -/
def fieldOf (hG : Generating H vac T) (u : U) : ℤ → Module.End ℝ U := (exists_gen hG u).choose

lemma gen_fieldOf (hG : Generating H vac T) (u : U) : Gen H (fieldOf hG u) :=
  (exists_gen hG u).choose_spec.1

lemma fieldOf_vac (hG : Generating H vac T) (u : U) : fieldOf hG u (-1) vac = u :=
  (exists_gen hG u).choose_spec.2

lemma good_fieldOf (hG : Generating H vac T) (u : U) : Good H vac T (fieldOf hG u) :=
  (gen_fieldOf hG u).good hG

/-- A good field is the field of the vector it creates. -/
lemma fieldOf_eq (hG : Generating H vac T) (hA : Good H vac T A) :
    fieldOf hG (A (-1) vac) = A :=
  (good_fieldOf hG _).ext hG hA (fieldOf_vac hG _)

/-- The existence theorem: the vertex algebra on `U` that the fields `Hᵢ` generate. -/
@[instance_reducible]
def ofFields (hG : Generating H vac T) : VertexAlgebra U where
  prod n :=
    { toFun := fun a => fieldOf hG a n
      map_add' := fun a b => by
        have h := fieldOf_eq hG ((good_fieldOf hG a).add (good_fieldOf hG b))
        rw [Pi.add_apply, LinearMap.add_apply, fieldOf_vac, fieldOf_vac] at h
        rw [h, Pi.add_apply]
      map_smul' := fun r a => by
        have h := fieldOf_eq hG ((good_fieldOf hG a).smul r)
        rw [Pi.smul_apply, LinearMap.smul_apply, fieldOf_vac] at h
        rw [h, Pi.smul_apply, RingHom.id_apply] }
  vac := vac
  truncation a b := (good_fieldOf hG a).isField b
  vac_prod n a := by
    have h := fieldOf_eq hG (good_one (H := H) (vac := vac) (T := T))
    rw [one_apply, ite_eq_left rfl] at h
    change fieldOf hG vac n a = _
    rw [h, one_apply]
  prod_vac := fieldOf_vac hG
  prod_vac_nonneg n a := (good_fieldOf hG a).creation n
  borcherds m n r a b c := by
    have hL : Local (fieldOf hG a) (fieldOf hG b) :=
      (gen_fieldOf hG a).isLocal hG (good_fieldOf hG b)
    have h := borcherds (good_fieldOf hG a).isField (good_fieldOf hG b).isField hL m n r c
    have h1 : ∀ k, fieldOf hG (fieldOf hG a k b) =
        fprod (good_fieldOf hG a).isField (good_fieldOf hG b).isField k := fun k => by
      have h2 := fieldOf_eq hG (good_fprod (good_fieldOf hG a) (good_fieldOf hG b) hL k)
      rwa [(fprod_vac (good_fieldOf hG a) (good_fieldOf hG b) k).1, fieldOf_vac] at h2
    simp only [← h1] at h
    exact h

/-- In the vertex algebra `ofFields`, the field of `Hᵢ(-1) vac` is `Hᵢ`. -/
theorem ofFields_prod (hG : Generating H vac T) (i : I) (n : ℤ) (c : U) :
    (ofFields hG).prod n (H i (-1) vac) c = H i n c :=
  congrFun (congrArg DFunLike.coe (congrFun (fieldOf_eq hG (hG.good i)) n)) c

end

end Field

end WeightFourDatum
