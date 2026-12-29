/-
"Eiconal Algebras in Dimension Twenty-Six" and "The Weight-Four Datum": the split form of the
Albert algebra over a field of characteristic zero.

The tables of `SplitTable.lean` define a nondegenerate eiconal algebra of dimension 26 with `ρ = 0`
over every field of characteristic zero (`splitModel`). A basis of an eiconal algebra with these
tables is called a split basis. Over an algebraically closed field every nondegenerate eiconal
algebra of dimension 26 with `ρ = 0` has one (`exists_splitBasis`), since all these algebras are
isomorphic. If `v₀, …, v₂₅` is a split basis, then so are `v₀, v₁` and the vectors `±vᵢ'`, where
`vᵢ'` has the weight opposite to that of `vᵢ`.
-/
import AlbertModules.SplitTable
import EiconalAlgebra.Coordinates
import EiconalAlgebra.BaseChange

namespace AlbertModules

open EiconalAlgebra EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)

/-! ### Split bases -/

section Basis

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The basis as a function on `ℕ`, with the value `0` for `m ≥ 26`. -/
noncomputable def ext (b : Basis (Fin 26) K V) (m : ℕ) : V := if h : m < 26 then b ⟨m, h⟩ else 0

@[simp] lemma ext_coe (b : Basis (Fin 26) K V) (i : Fin 26) : ext b i = b i := by simp [ext]

lemma ext_of_le (b : Basis (Fin 26) K V) {m : ℕ} (h : 26 ≤ m) : ext b m = 0 := by
  simp [ext, Nat.not_lt.2 h]

lemma basis_induction {ι : Type*} (b : Basis ι K V) {p : V → Prop} (h0 : p 0) (hb : ∀ i, p (b i))
    (ha : ∀ x y, p x → p y → p (x + y)) (hs : ∀ (a : K) x, p x → p (a • x)) (x : V) : p x :=
  Submodule.span_induction (p := fun x _ => p x) (by rintro _ ⟨i, rfl⟩; exact hb i) h0
    (fun x y _ _ => ha x y) (fun a x _ => hs a x) (b.mem_span x)

/-- A basis `b` of a metric algebra is a split basis if product and form are given by the
tables. -/
structure IsSplitBasis (E : MetricAlgebra K V) (b : Basis (Fin 26) K V) : Prop where
  form : ∀ i j : Fin 26, E.B (b i) (b j) = gram i j
  mul : ∀ i j : Fin 26, E.mul (b i) (b j) = (6 : K)⁻¹ • Comb.eval K (ext b) (prod i j)

lemma prod_of_le_left {i : ℕ} (h : 26 ≤ i) (j : ℕ) : prod i j = [] := by
  have h1 : rows.length = 26 := by decide +kernel
  have h2 : rows.getD i [] = [] := by simp [h1, h]
  rw [prod, h2]; rfl

lemma prod_of_le_right (i : ℕ) {j : ℕ} (h : 26 ≤ j) : prod i j = [] := by
  rcases Nat.lt_or_ge i 26 with hi | hi
  · have h1 := allB_iff.1 range_check i hi
    rw [Bool.and_eq_true, List.all_eq_true] at h1
    rw [prod, List.filterMap_eq_nil_iff]
    intro t ht
    have h2 := h1.2 t ht
    simp only [Nat.blt_eq, Bool.and_eq_true] at h2
    have h3 : (t.1 == j) = false := by simp; omega
    rw [h3]; rfl
  · exact prod_of_le_left hi j

lemma opp_lt {i : ℕ} (hi : i < 26) : opp i < 26 := by
  have h1 := allB_iff.1 range_check i hi
  simp only [Bool.and_eq_true, Nat.blt_eq] at h1
  exact h1.1

lemma gram_of_le {i j : ℕ} (h : 26 ≤ i ∨ 26 ≤ j) : gram i j = 0 := by
  have h0 : (Nat.blt i 2 && Nat.blt j 2) = false := by
    rw [← Bool.not_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]; omega
  rw [gram, h0]
  rcases Nat.lt_or_ge i 26 with hi | hi
  · have h1 := opp_lt hi
    have h2 : (opp i == j) = false := by simp; omega
    rw [h2]; rfl
  · have h1 : oppData.length = 26 := by decide +kernel
    have h2 : oppData.getD i (0, 0) = (0, 0) := by simp [h1, hi]
    rw [h2]
    cases opp i == j <;> rfl

namespace IsSplitBasis

variable {E : MetricAlgebra K V} {b : Basis (Fin 26) K V} (h : IsSplitBasis E b)

include h

lemma form' (i j : ℕ) : E.B (ext b i) (ext b j) = gram i j := by
  by_cases hi : i < 26
  · by_cases hj : j < 26
    · simpa [ext, hi, hj] using h.form ⟨i, hi⟩ ⟨j, hj⟩
    · rw [ext_of_le b (not_lt.1 hj), gram_of_le (.inr (not_lt.1 hj))]; simp
  · rw [ext_of_le b (not_lt.1 hi), gram_of_le (.inl (not_lt.1 hi))]; simp

lemma mul' (i j : ℕ) :
    E.mul (ext b i) (ext b j) = (6 : K)⁻¹ • Comb.eval K (ext b) (prod i j) := by
  by_cases hi : i < 26
  · by_cases hj : j < 26
    · simpa [ext, hi, hj] using h.mul ⟨i, hi⟩ ⟨j, hj⟩
    · rw [ext_of_le b (not_lt.1 hj), prod_of_le_right i (not_lt.1 hj)]; simp
  · rw [ext_of_le b (not_lt.1 hi), prod_of_le_left (not_lt.1 hi)]; simp

/-- `6 vᵢ ⋆ l` is computed by `mulLeft`. -/
lemma mul_eval (i : ℕ) (l : Comb) : E.mul (ext b i) (Comb.eval K (ext b) l) =
    (6 : K)⁻¹ • Comb.eval K (ext b) (mulLeft i l) := by
  rw [Comb.map_eval, mulLeft, Comb.eval_bind, ← Comb.eval_smul]
  exact Comb.eval_congr l fun x _ => h.mul' i x.1

lemma form_eval (l : Comb) (j : ℕ) :
    E.B (Comb.eval K (ext b) l) (ext b j) = pairing l j := by
  induction l with
  | nil => simp [pairing]
  | cons x l ih =>
    rw [Comb.eval_cons, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, ih, h.form']
    simp [pairing]

end IsSplitBasis

lemma eval_total (v : ℕ → V) (n : ℕ) (f : ℕ → Comb) :
    Comb.eval K v (total n f) = ∑ i : Fin n, Comb.eval K v (f i) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => Comb.eval K v (f i)) n]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, total, total, List.range_succ, List.flatMap_append,
      Comb.eval_append, List.flatMap_singleton]

/-! ### The split model -/

variable (K) in
/-- The product of the split model on `K²⁶`. -/
noncomputable def splitMul : (Fin 26 → K) →ₗ[K] (Fin 26 → K) →ₗ[K] (Fin 26 → K) :=
  (Pi.basisFun K (Fin 26)).constr K fun i => (Pi.basisFun K (Fin 26)).constr K fun j =>
    (6 : K)⁻¹ • Comb.eval K (ext (Pi.basisFun K (Fin 26))) (prod i j)

variable (K) in
/-- The form of the split model on `K²⁶`. -/
noncomputable def splitForm : LinearMap.BilinForm K (Fin 26 → K) :=
  (Pi.basisFun K (Fin 26)).constr K fun i => (Pi.basisFun K (Fin 26)).constr K fun j =>
    (gram i j : K)

lemma splitForm_symm (x y : Fin 26 → K) : splitForm K x y = splitForm K y x := by
  let e := Pi.basisFun K (Fin 26)
  have h1 : splitForm K = LinearMap.flip (splitForm K) := e.ext fun i => e.ext fun j => by
    have h2 := allB_iff.1 (allB_iff.1 gram_comm_check i i.2) j j.2
    change splitForm K (e i) (e j) = splitForm K (e j) (e i)
    simp only [splitForm, e, Basis.constr_basis]
    rw [eq_of_beq h2]
  exact LinearMap.congr_fun (LinearMap.congr_fun h1 x) y

variable (K) in
/-- The split model as a metric algebra. -/
noncomputable def splitMetric : MetricAlgebra K (Fin 26 → K) where
  B := splitForm K
  mul := splitMul K
  symm := splitForm_symm
  comm x y := by
    let e := Pi.basisFun K (Fin 26)
    have h1 : splitMul K = (splitMul K).flip := e.ext fun i => e.ext fun j => by
      have h2 := allB_iff.1 (allB_iff.1 prod_comm_check i i.2) j j.2
      rw [LinearMap.flip_apply]
      simp only [splitMul, e, Basis.constr_basis]
      rw [Comb.eval_eq_of_same _ h2]
    exact LinearMap.congr_fun (LinearMap.congr_fun h1 x) y
  assoc_form x y z := by
    let e := Pi.basisFun K (Fin 26)
    have hp : ∀ (l : Comb) (k : Fin 26), splitForm K (Comb.eval K (ext e) l) (e k) =
        pairing l k := fun l k => by
      induction l with
      | nil => simp [pairing]
      | cons x l ih =>
        rw [Comb.eval_cons, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, ih]
        have h3 : splitForm K (ext e x.1) (e k) = gram x.1 k := by
          by_cases hx : x.1 < 26
          · simp only [splitForm, ext, hx, e, dite_true, Basis.constr_basis]
          · rw [ext_of_le e (not_lt.1 hx), gram_of_le (.inl (not_lt.1 hx))]; simp
        rw [h3]; simp [pairing]
    have hm : ∀ i j : Fin 26, splitMul K (e i) (e j) =
        (6 : K)⁻¹ • Comb.eval K (ext e) (prod i j) := fun i j => by
      simp only [splitMul, e, Basis.constr_basis]
    refine basis_induction e (p := fun x => splitForm K (splitMul K x y) z =
      splitForm K x (splitMul K y z)) (by simp) (fun i => ?_) (fun x x' h1 h2 => by
        simp only [map_add, LinearMap.add_apply, h1, h2]) (fun a x h1 => by
        simp only [map_smul, LinearMap.smul_apply, h1]) x
    refine basis_induction e (p := fun y => splitForm K (splitMul K (e i) y) z =
      splitForm K (e i) (splitMul K y z)) (by simp) (fun j => ?_) (fun x x' h1 h2 => by
        simp only [map_add, LinearMap.add_apply, h1, h2]) (fun a x h1 => by
        simp only [map_smul, LinearMap.smul_apply, h1]) y
    refine basis_induction e (p := fun z => splitForm K (splitMul K (e i) (e j)) z =
      splitForm K (e i) (splitMul K (e j) z)) (by simp) (fun k => ?_) (fun x x' h1 h2 => by
        simp only [map_add, h1, h2]) (fun a x h1 => by
        simp only [map_smul, h1]) z
    have h4 := allB_iff.1 (allB_iff.1 (allB_iff.1 prod_assoc_check i i.2) j j.2) k k.2
    rw [hm, hm, map_smul, map_smul, LinearMap.smul_apply, splitForm_symm (e i), hp, hp,
      eq_of_beq h4]

variable (K) in
lemma splitMetric_isSplitBasis : IsSplitBasis (splitMetric K) (Pi.basisFun K (Fin 26)) where
  form i j := by simp only [splitMetric, splitForm, Basis.constr_basis]
  mul i j := by simp only [splitMetric, splitMul, Basis.constr_basis]

/-! ### The identities of a split basis -/

section Char

variable [CharZero K] {E : MetricAlgebra K V} {b : Basis (Fin 26) K V}

/-- The eiconal identity follows from the tables. -/
theorem IsSplitBasis.eiconal (h : IsSplitBasis E b) (x : V) :
    E.mul x (E.mul x x) = (6⁻¹ * E.B x x) • x := by
  let Q : V → V → V → Prop := fun x y z =>
    E.mul x (E.mul y z) + E.mul y (E.mul z x) + E.mul z (E.mul x y) =
      (6 : K)⁻¹ • (E.B x y • z + E.B y z • x + E.B z x • y)
  have s1 : ∀ x y z, Q x y z → Q y x z := fun x y z hQ => by
    simp only [Q] at hQ ⊢
    rw [E.comm x z, E.comm z y, E.comm y x, E.symm x z, E.symm z y, E.symm y x]
    linear_combination (norm := module) hQ
  have s2 : ∀ x y z, Q x y z → Q x z y := fun x y z hQ => by
    simp only [Q] at hQ ⊢
    rw [E.comm x z, E.comm z y, E.comm y x, E.symm x z, E.symm z y, E.symm y x]
    linear_combination (norm := module) hQ
  have key : ∀ i j k : Fin 26, i ≤ j → j ≤ k → Q (b i) (b j) (b k) := fun i j k hij hjk => by
    have h1 := allB_iff.1 (allB_iff.1 (allB_iff.1 eic_check i i.2) j j.2) k k.2
    have h2 : (Nat.ble i j && Nat.ble j k) = true := by
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact ⟨hij, hjk⟩
    rw [h2, Bool.cond_true] at h1
    have h3 := Comb.eval_eq_zero (K := K) (ext b) h1
    have e : ∀ x y z : ℕ, Comb.eval K (ext b) (mulLeft x (prod y z)) =
        (36 : K) • E.mul (ext b x) (E.mul (ext b y) (ext b z)) := fun x y z => by
      rw [h.mul', map_smul, h.mul_eval, smul_smul, smul_smul]; norm_num
    simp only [Comb.eval_append, e, Comb.eval_cons, Comb.eval_nil, Int.cast_mul, ← h.form',
      ext_coe] at h3
    simp only [Q]
    push_cast at h3
    linear_combination (norm := module) (36⁻¹ : K) • h3
  have key' : ∀ i j k : Fin 26, Q (b i) (b j) (b k) := fun i j k => by
    rcases le_total i j with h1 | h1 <;> rcases le_total j k with h2 | h2 <;>
      rcases le_total i k with h3 | h3
    · exact key _ _ _ h1 h2
    · exact key _ _ _ h1 h2
    · exact s2 _ _ _ (key _ _ _ h3 h2)
    · exact s2 _ _ _ (s1 _ _ _ (key _ _ _ h3 h1))
    · exact s1 _ _ _ (key _ _ _ h1 h3)
    · exact s1 _ _ _ (s2 _ _ _ (key _ _ _ h2 h3))
    · exact s2 _ _ _ (s1 _ _ _ (s2 _ _ _ (key _ _ _ h2 h1)))
    · exact s2 _ _ _ (s1 _ _ _ (s2 _ _ _ (key _ _ _ h2 h1)))
  have hQ : Q x x x := by
    refine basis_induction b (p := fun u => Q u x x) (by simp [Q]) (fun i => ?_)
      (fun u u' h1 h2 => ?_) (fun a u h1 => ?_) x
    · refine basis_induction b (p := fun u => Q (b i) u x) (by simp [Q]) (fun j => ?_)
        (fun u u' h1 h2 => ?_) (fun a u h1 => ?_) x
      · refine basis_induction b (p := fun u => Q (b i) (b j) u) (by simp [Q]) (fun k => key' i j k)
          (fun u u' h1 h2 => ?_) (fun a u h1 => ?_) x
        · simp only [Q, map_add, LinearMap.add_apply] at h1 h2 ⊢
          linear_combination (norm := module) h1 + h2
        · simp only [Q, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1 ⊢
          linear_combination (norm := module) a • h1
      · simp only [Q, map_add, LinearMap.add_apply] at h1 h2 ⊢
        linear_combination (norm := module) h1 + h2
      · simp only [Q, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1 ⊢
        linear_combination (norm := module) a • h1
    · simp only [Q, map_add, LinearMap.add_apply] at h1 h2 ⊢
      linear_combination (norm := module) h1 + h2
    · simp only [Q, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1 ⊢
      linear_combination (norm := module) a • h1
  simp only [Q] at hQ
  linear_combination (norm := (module)) (3⁻¹ : K) • hQ

omit [CharZero K] in
/-- The dual basis of a split basis, multiplied by 3. -/
lemma IsSplitBasis.form_dual (h : IsSplitBasis E b) (i j : Fin 26) :
    E.B (Comb.eval K (ext b) (dual i)) (b j) = if i = j then 3 else 0 := by
  have h1 := allB_iff.1 (allB_iff.1 dual_check i i.2) j j.2
  have h2 := h.form_eval (dual i) j
  rw [ext_coe] at h2
  rw [h2, eq_of_beq h1]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · have h3 : ((i : ℕ) == (j : ℕ)) = false := by simpa [Fin.val_inj] using hij
    rw [h3, ite_eq_right hij]; simp

/-- The form of an eiconal algebra with a split basis is nondegenerate. -/
theorem IsSplitBasis.nondegenerate (h : IsSplitBasis E b) : E.B.Nondegenerate := by
  have key : ∀ x, (∀ y, E.B x y = 0) → x = 0 := fun x hx => by
    refine b.ext_elem fun i => ?_
    have h1 := hx (Comb.eval K (ext b) (dual i))
    rw [← b.sum_repr x, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun j _ => by
      rw [map_smul, LinearMap.smul_apply, E.symm, h.form_dual]] at h1
    simpa using h1
  exact ⟨key, fun y hy => key y fun x => by rw [E.symm]; exact hy x⟩

lemma IsSplitBasis.dualBasis_eq (h : IsSplitBasis E b) (hB : E.B.Nondegenerate) (i : Fin 26) :
    E.B.dualBasis hB b i = (3 : K)⁻¹ • Comb.eval K (ext b) (dual i) := by
  refine sub_eq_zero.1 (MetricAlgebra.eq_zero hB fun y => ?_)
  refine basis_induction b (p := fun y => E.B _ y = 0) (map_zero _) (fun j => ?_)
    (fun x y h1 h2 => by rw [map_add, h1, h2, add_zero])
    (fun a x h1 => by rw [map_smul, h1, smul_zero]) y
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h.form_dual,
    LinearMap.BilinForm.apply_dualBasis_left]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij, hij.symm]

/-- In an eiconal algebra with a split basis `ρ = ∑ eᵢ ⋆ eⁱ` is zero. -/
theorem IsSplitBasis.rho_eq_zero [FiniteDimensional K V] (h : IsSplitBasis E b)
    (hB : E.B.Nondegenerate) : E.rho hB = 0 := by
  rw [rho_eq_sum hB b]
  have h1 := Comb.eval_eq_zero (K := K) (ext b) rho_check
  rw [eval_total] at h1
  have h2 : ∀ i : Fin 26, E.mul (b i) (E.B.dualBasis hB b i) =
      (18 : K)⁻¹ • Comb.eval K (ext b) (mulLeft i (dual i)) := fun i => by
    have h3 := h.mul_eval i (dual i)
    rw [ext_coe] at h3
    rw [h.dualBasis_eq hB, map_smul, h3, smul_smul]; norm_num
  rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.smul_sum, h1, smul_zero]

variable (K) in
/-- The split model: the eiconal algebra on `K²⁶` with the integer tables. -/
noncomputable def splitModel : EiconalAlgebra K (Fin 26 → K) where
  toMetricAlgebra := splitMetric K
  eiconal := (splitMetric_isSplitBasis K).eiconal

variable (K) in
/-- The split model is a nondegenerate eiconal algebra of dimension 26 with `ρ = 0`, and the
standard basis of `K²⁶` is a split basis. -/
theorem splitModel_spec : IsSplitBasis (splitModel K).toMetricAlgebra (Pi.basisFun K (Fin 26)) ∧
    (splitModel K).B.Nondegenerate ∧ (∀ hB, (splitModel K).rho hB = 0) ∧
    finrank K (Fin 26 → K) = 26 :=
  ⟨splitMetric_isSplitBasis K, (splitMetric_isSplitBasis K).nondegenerate,
    (splitMetric_isSplitBasis K).rho_eq_zero, by simp⟩

end Char

lemma ext_map {V' : Type*} [AddCommGroup V'] [Module K V'] (b : Basis (Fin 26) K V)
    (T : V ≃ₗ[K] V') (m : ℕ) : ext (b.map T) m = T (ext b m) := by
  by_cases h : m < 26 <;> simp [ext, h]

/-- The image of a split basis under an isomorphism is a split basis. -/
lemma IsSplitBasis.map {V' : Type*} [AddCommGroup V'] [Module K V'] {E : MetricAlgebra K V}
    {E' : MetricAlgebra K V'} {b : Basis (Fin 26) K V} (h : IsSplitBasis E b) (T : V ≃ₗ[K] V')
    (h1 : ∀ x y, E'.B (T x) (T y) = E.B x y) (h2 : ∀ x y, E'.mul (T x) (T y) = T (E.mul x y)) :
    IsSplitBasis E' (b.map T) where
  form i j := by rw [Basis.map_apply, Basis.map_apply, h1, h.form]
  mul i j := by
    rw [Basis.map_apply, Basis.map_apply, h2, h.mul, map_smul]
    congr 1
    exact (Comb.map_eval T.toLinearMap (ext b) _).trans
      (Comb.eval_congr _ fun x _ => (ext_map b T _).symm)

/-- Over an algebraically closed field of characteristic zero every nondegenerate eiconal algebra of
dimension 26 with `ρ = 0` has a split basis. -/
theorem exists_splitBasis [CharZero K] [IsAlgClosed K] [FiniteDimensional K V]
    {E : EiconalAlgebra K V} (hB : E.B.Nondegenerate) (h0 : E.rho hB = 0)
    (hn : finrank K V = 26) : ∃ b : Basis (Fin 26) K V, IsSplitBasis E.toMetricAlgebra b := by
  obtain ⟨s1, s2, s3, s4⟩ := splitModel_spec K
  obtain ⟨G, g1, g2⟩ := exists_coordinates hB h0 hn
  obtain ⟨G', g1', g2'⟩ := exists_coordinates s2 (s3 s2) s4
  refine ⟨_, s1.map (G'.symm.trans G) (fun x y => ?_) fun x y => ?_⟩
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, g1, ← g1', G'.apply_symm_apply,
      G'.apply_symm_apply]
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← g2]
    congr 1
    rw [LinearEquiv.eq_symm_apply, g2', G'.apply_symm_apply, G'.apply_symm_apply]

/-! ### The opposite basis -/

/-- `i ↦ i'` as a permutation. -/
def oppEquiv : Fin 26 ≃ Fin 26 where
  toFun i := ⟨opp i, opp_lt i.2⟩
  invFun i := ⟨opp i, opp_lt i.2⟩
  left_inv i := Fin.ext (opp_opp i i.2)
  right_inv i := Fin.ext (opp_opp i i.2)

lemma sgn_mul_self (i : ℕ) : sgn i * sgn i = 1 := by
  rw [sgn]
  cases i == 3 || i == 6 || i == 11 || i == 14 || i == 19 || i == 22 <;> rfl

/-- The sign as a unit of `K`. -/
def sgnUnit (K : Type*) [Field K] (i : Fin 26) : Kˣ where
  val := (sgn i : K)
  inv := (sgn i : K)
  val_inv := by rw [← Int.cast_mul, sgn_mul_self, Int.cast_one]
  inv_val := by rw [← Int.cast_mul, sgn_mul_self, Int.cast_one]

/-- The basis `v₀, v₁, ±vᵢ'`. -/
noncomputable def oppBasis (b : Basis (Fin 26) K V) : Basis (Fin 26) K V :=
  (b.reindex oppEquiv).unitsSMul (sgnUnit K)

lemma oppBasis_apply (b : Basis (Fin 26) K V) (i : Fin 26) :
    oppBasis b i = (sgn i : K) • ext b (opp i) := by
  have h : ext b (opp i) = b (oppEquiv.symm i) := by simp [ext, opp_lt i.2, oppEquiv]
  rw [oppBasis, Basis.unitsSMul_apply, Basis.reindex_apply, h]; rfl

/-- The opposite of a split basis is a split basis. -/
theorem IsSplitBasis.opp {E : MetricAlgebra K V} {b : Basis (Fin 26) K V}
    (h : IsSplitBasis E b) : IsSplitBasis E (oppBasis b) where
  form i j := by
    have h1 := allB_iff.1 (allB_iff.1 swap_check i i.2) j j.2
    rw [Bool.and_eq_true] at h1
    rw [oppBasis_apply, oppBasis_apply, map_smul, map_smul, LinearMap.smul_apply, h.form',
      ← eq_of_beq h1.2]
    push_cast; simp only [smul_eq_mul]; ring
  mul i j := by
    have h1 := allB_iff.1 (allB_iff.1 swap_check i i.2) j j.2
    rw [Bool.and_eq_true] at h1
    have h2 := Comb.eval_eq_of_same (K := K) (ext b) h1.1
    have h3 : ∀ l : Comb, (∀ x ∈ l, x.1 < 26) →
        Comb.eval K (ext (oppBasis b)) l = Comb.eval K (ext b) (swap l) := fun l hl => by
      induction l with
      | nil => rfl
      | cons x l ih =>
        have h4 := oppBasis_apply b ⟨x.1, hl x (by simp)⟩
        rw [← ext_coe] at h4
        rw [swap, List.map_cons, Comb.eval_cons, Comb.eval_cons, h4,
          ih fun y hy => hl y (by simp [hy]), swap, smul_smul, Int.cast_mul, mul_comm (x.2 : K)]
    rw [oppBasis_apply, oppBasis_apply, map_smul, map_smul, LinearMap.smul_apply, h.mul', h3, ← h2,
      Comb.eval_scale, Int.cast_mul]
    · module
    · intro x hx
      rw [AlbertModules.prod, List.mem_filterMap] at hx
      obtain ⟨t, ht, hx⟩ := hx
      have h5 := allB_iff.1 range_check i i.2
      rw [Bool.and_eq_true, List.all_eq_true] at h5
      have h6 := h5.2 t ht
      simp only [Nat.blt_eq, Bool.and_eq_true] at h6
      cases h7 : t.1 == (j : ℕ)
      · rw [h7] at hx; exact absurd hx (by simp)
      · rw [h7, Bool.cond_true, Option.some_inj] at hx
        rw [← hx]; exact h6.2

end Basis

end AlbertModules
