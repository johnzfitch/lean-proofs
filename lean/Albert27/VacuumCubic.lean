/-
"Albert 27", Theorem 9.3: the vectors of the invariant cubic forms in the vacuum module.

The paper gets the isomorphism `(V₃)^𝔤 ≅ (Sym³ 𝔤)^𝔤 ⊕ ℂ∂T` for the universal vacuum module from
the Poincaré-Birkhoff-Witt basis. Mathlib does not have this basis. This file proves the part of
the isomorphism that the basis gives, in another way: the vectors
`X_F = Σ F(e_a, e_b, e_c) J_{-1}(e_a)J_{-1}(e_b)J_{-1}(e_c)|0⟩` of the symmetric trilinear forms
`F` and the vector `∂T = L_{-1}T` are linearly independent in `V^k(g)`, at every level
(`cubic_injective`).

The proof has three steps. First, `L_1` kills `X_F` and `L_1 L_{-1}T = 4T`, and `T` is not 0, so
the coefficient of `∂T` is 0. Second, the negative modes do not see the level (`loop_shift` in
`SimpleVacuum.lean`), so if `X_F` is 0 at one level, then it is 0 at the levels 1, 2 and 3. Third,
`J_1(A)J_1(B)J_1(C)X_F = (k³c₃ + k²c₂ + kc₁)|0⟩` at level `k`, where `c₃`, `c₂`, `c₁` do not
depend on `k` and `c₃` is `6ε³F(A,B,C)` if the basis has `Φ(e_a, e_b) = ε δ_{ab}`. Three levels
give `c₃ = 0`.

`VacuumThreeIso.lean` has the isomorphism.
-/
import Albert27.SimpleVacuum

namespace Albert27

open Module (Basis)
open scoped TensorProduct

noncomputable section

section

variable {g : Type*} [LieRing g] [LieAlgebra ℝ g] {Φ : LinearMap.BilinForm ℝ g}
  {K M : Type*} [Field K] [Algebra ℝ K] [AddCommGroup M] [Module K M] [Module ℝ M]
  [IsScalarTower ℝ K M] {k : K} (S : CurrentModule g Φ K M k)

namespace CurrentModule

/-! ### Matrix elements -/

lemma J_one_vac (A P : g) :
    S.J 1 A (S.J (-1) P S.vac) = (k * algebraMap ℝ K (Φ A P)) • S.vac := by
  rw [S.comm, S.J_vac 1 (by norm_num), map_zero, zero_add, show (1 + -1 : ℤ) = 0 by norm_num,
    S.J_vac 0 le_rfl, zero_add, ite_eq_left rfl, Int.cast_one, one_mul, mul_smul, algebraMap_smul]

lemma J_zero_two (W P Q : g) : S.J 0 W (S.J (-1) P (S.J (-1) Q S.vac)) =
    S.J (-1) ⁅W, P⁆ (S.J (-1) Q S.vac) + S.J (-1) P (S.J (-1) ⁅W, Q⁆ S.vac) := by
  rw [S.comm, S.J_one W Q _ (by norm_num), ite_eq_right (by norm_num), add_zero, zero_add,
    add_comm]

lemma J_one_two (B P Q : g) : S.J 1 B (S.J (-1) P (S.J (-1) Q S.vac)) =
    (k * algebraMap ℝ K (Φ B Q)) • S.J (-1) P S.vac + S.J (-1) ⁅⁅B, P⁆, Q⁆ S.vac +
      (k * algebraMap ℝ K (Φ B P)) • S.J (-1) Q S.vac := by
  rw [S.comm, S.J_one_vac, map_smul, show (1 + -1 : ℤ) = 0 by norm_num,
    S.J_one _ _ _ (by norm_num), ite_eq_left rfl, Int.cast_one, one_mul,
    ← algebraMap_smul K (Φ B P), smul_smul]

/-- The coefficient of `k²` in `J_1(A)J_1(B)J_{-1}(P)J_{-1}(Q)|0⟩`. -/
def m2 (Φ : LinearMap.BilinForm ℝ g) (A B P Q : g) : ℝ := Φ B Q * Φ A P + Φ B P * Φ A Q

/-- The coefficient of `k` in `J_1(A)J_1(B)J_{-1}(P)J_{-1}(Q)|0⟩`. -/
def m1 (Φ : LinearMap.BilinForm ℝ g) (A B P Q : g) : ℝ := Φ A ⁅⁅B, P⁆, Q⁆

lemma J_one_one_two (A B P Q : g) : S.J 1 A (S.J 1 B (S.J (-1) P (S.J (-1) Q S.vac))) =
    (k ^ 2 * algebraMap ℝ K (m2 Φ A B P Q) + k * algebraMap ℝ K (m1 Φ A B P Q)) • S.vac := by
  rw [S.J_one_two, map_add, map_add, map_smul, map_smul, S.J_one_vac, S.J_one_vac, S.J_one_vac,
    m2, m1, map_add, map_mul, map_mul]
  module

lemma J_one_s3 (C X Y Z : g) : S.J 1 C (S.s3 X Y Z) =
    (k * algebraMap ℝ K (Φ C Z)) • S.J (-1) X (S.J (-1) Y S.vac) +
    (k * algebraMap ℝ K (Φ C Y)) • S.J (-1) X (S.J (-1) Z S.vac) +
    (k * algebraMap ℝ K (Φ C X)) • S.J (-1) Y (S.J (-1) Z S.vac) +
    S.J (-1) X (S.J (-1) ⁅⁅C, Y⁆, Z⁆ S.vac) + S.J (-1) ⁅⁅C, X⁆, Y⁆ (S.J (-1) Z S.vac) +
    S.J (-1) Y (S.J (-1) ⁅⁅C, X⁆, Z⁆ S.vac) := by
  rw [s3_apply, S.comm, S.J_one_two, show (1 + -1 : ℤ) = 0 by norm_num, S.J_zero_two,
    ite_eq_left rfl, Int.cast_one, one_mul, ← algebraMap_smul K (Φ C X), smul_smul]
  simp only [map_add, map_smul]
  abel

/-- The coefficient of `k³` in `J_1(A)J_1(B)J_1(C)J_{-1}(X)J_{-1}(Y)J_{-1}(Z)|0⟩`. -/
def t3 (Φ : LinearMap.BilinForm ℝ g) (A B C X Y Z : g) : ℝ :=
  Φ C Z * m2 Φ A B X Y + Φ C Y * m2 Φ A B X Z + Φ C X * m2 Φ A B Y Z

/-- The coefficient of `k²` in `J_1(A)J_1(B)J_1(C)J_{-1}(X)J_{-1}(Y)J_{-1}(Z)|0⟩`. -/
def t2 (Φ : LinearMap.BilinForm ℝ g) (A B C X Y Z : g) : ℝ :=
  Φ C Z * m1 Φ A B X Y + Φ C Y * m1 Φ A B X Z + Φ C X * m1 Φ A B Y Z +
    m2 Φ A B X ⁅⁅C, Y⁆, Z⁆ + m2 Φ A B ⁅⁅C, X⁆, Y⁆ Z + m2 Φ A B Y ⁅⁅C, X⁆, Z⁆

/-- The coefficient of `k` in `J_1(A)J_1(B)J_1(C)J_{-1}(X)J_{-1}(Y)J_{-1}(Z)|0⟩`. -/
def t1 (Φ : LinearMap.BilinForm ℝ g) (A B C X Y Z : g) : ℝ :=
  m1 Φ A B X ⁅⁅C, Y⁆, Z⁆ + m1 Φ A B ⁅⁅C, X⁆, Y⁆ Z + m1 Φ A B Y ⁅⁅C, X⁆, Z⁆

lemma J_one_one_one_s3 (A B C X Y Z : g) : S.J 1 A (S.J 1 B (S.J 1 C (S.s3 X Y Z))) =
    (k ^ 3 * algebraMap ℝ K (t3 Φ A B C X Y Z) + k ^ 2 * algebraMap ℝ K (t2 Φ A B C X Y Z) +
      k * algebraMap ℝ K (t1 Φ A B C X Y Z)) • S.vac := by
  rw [S.J_one_s3]
  simp only [map_add, map_smul, S.J_one_one_two, t3, t2, t1, map_mul]
  module

/-! ### The vector of a cubic form -/

variable {ι : Type*} [Fintype ι]

/-- The vector `Σ F(e_a, e_b, e_c) J_{-1}(e_a)J_{-1}(e_b)J_{-1}(e_c)|0⟩` of a trilinear form `F`
on `g` with values in `K`. -/
def cubic (b : Basis ι ℝ g) : (g →ₗ[ℝ] g →ₗ[ℝ] g →ₗ[ℝ] K) →ₗ[K] M where
  toFun F := ∑ i, ∑ j, ∑ l, F (b i) (b j) (b l) • S.s3 (b i) (b j) (b l)
  map_add' F G := by simp only [LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c F := by
    simp only [LinearMap.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

lemma cubic_apply (b : Basis ι ℝ g) (F : g →ₗ[ℝ] g →ₗ[ℝ] g →ₗ[ℝ] K) :
    S.cubic b F = ∑ i, ∑ j, ∑ l, F (b i) (b j) (b l) • S.s3 (b i) (b j) (b l) := rfl

/-- The contraction `Σ F(e_a, e_b, e_c) t(e_a, e_b, e_c)` of a form with values in `K` with a real
function. -/
def contr (b : Basis ι ℝ g) (F : g →ₗ[ℝ] g →ₗ[ℝ] g →ₗ[ℝ] K) (t : g → g → g → ℝ) : K :=
  ∑ i, ∑ j, ∑ l, F (b i) (b j) (b l) * algebraMap ℝ K (t (b i) (b j) (b l))

lemma J_cubic (b : Basis ι ℝ g) (F : g →ₗ[ℝ] g →ₗ[ℝ] g →ₗ[ℝ] K) (A B C : g) :
    S.J 1 A (S.J 1 B (S.J 1 C (S.cubic b F))) =
      (k ^ 3 * contr b F (t3 Φ A B C) + k ^ 2 * contr b F (t2 Φ A B C) +
        k * contr b F (t1 Φ A B C)) • S.vac := by
  simp only [cubic_apply, map_sum, map_smul, S.J_one_one_one_s3, contr, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [smul_smul]
  congr 1
  ring


lemma L_one_two (Y Z : g) :
    S.L 1 (S.J (-1) Y (S.J (-1) Z S.vac)) = S.J (-1) ⁅Y, Z⁆ S.vac := by
  have h1 : S.L 1 (S.J (-1) Z S.vac) = 0 := by
    rw [S.L_comm 1 (by norm_num) le_rfl, S.L_vac 1 (by norm_num) le_rfl, map_zero,
      show (-1 + 1 : ℤ) = 0 by norm_num, S.J_vac 0 le_rfl, smul_zero, sub_zero]
  rw [S.L_comm 1 (by norm_num) le_rfl, h1, map_zero, zero_sub, show (-1 + 1 : ℤ) = 0 by norm_num,
    S.J_one Y Z _ (by norm_num), Int.cast_neg, Int.cast_one, neg_smul, one_smul, neg_neg]

lemma L_one_s3 (X Y Z : g) : S.L 1 (S.s3 X Y Z) =
    S.J (-1) X (S.J (-1) ⁅Y, Z⁆ S.vac) + S.J (-1) ⁅X, Y⁆ (S.J (-1) Z S.vac) +
      S.J (-1) Y (S.J (-1) ⁅X, Z⁆ S.vac) := by
  rw [s3_apply, S.L_comm 1 (by norm_num) le_rfl, S.L_one_two, show (-1 + 1 : ℤ) = 0 by norm_num,
    S.J_zero_two, Int.cast_neg, Int.cast_one, neg_smul, one_smul, sub_neg_eq_add, add_assoc]

/-- `L_1` kills the vector of a symmetric form. -/
lemma L_one_cubic (b : Basis ι ℝ g) {F : g →ₗ[ℝ] g →ₗ[ℝ] g →ₗ[ℝ] K}
    (h12 : ∀ A B C, F A B C = F B A C) (h23 : ∀ A B C, F A B C = F A C B) :
    S.L 1 (S.cubic b F) = 0 := by
  have hc0 : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  have anti : ∀ f : ι → ι → M, (∀ i j, f i j = -f j i) → ∑ i, ∑ j, f i j = 0 := fun f hf => by
    have h : ∑ i, ∑ j, f i j = -∑ i, ∑ j, f i j := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => hf j i
    have h2 : (2 : K) • ∑ i, ∑ j, f i j = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h]
      exact add_neg_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have e1 : ∑ i, ∑ j, ∑ l, F (b i) (b j) (b l) •
      S.J (-1) (b i) (S.J (-1) ⁅b j, b l⁆ S.vac) = 0 :=
    Finset.sum_eq_zero fun i _ => anti _ fun j l => by
      rw [h23, ← lie_skew (b j) (b l), map_neg, LinearMap.neg_apply, map_neg, smul_neg]
  have e2 : ∑ i, ∑ j, ∑ l, F (b i) (b j) (b l) •
      S.J (-1) ⁅b i, b j⁆ (S.J (-1) (b l) S.vac) = 0 :=
    anti _ fun i j => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => by
        rw [h12, ← lie_skew (b i) (b j), map_neg, LinearMap.neg_apply, smul_neg]
  have e3 : ∑ i, ∑ j, ∑ l, F (b i) (b j) (b l) •
      S.J (-1) (b j) (S.J (-1) ⁅b i, b l⁆ S.vac) = 0 := by
    have h : ∀ i, ∑ j, ∑ l, F (b i) (b j) (b l) • S.J (-1) (b j) (S.J (-1) ⁅b i, b l⁆ S.vac) =
        ∑ l, ∑ j, F (b i) (b j) (b l) • S.J (-1) (b j) (S.J (-1) ⁅b i, b l⁆ S.vac) :=
      fun i => Finset.sum_comm
    rw [Finset.sum_congr rfl fun i _ => h i]
    refine anti _ fun i l => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [h12, h23, h12, ← lie_skew (b i) (b l), map_neg, LinearMap.neg_apply, map_neg, smul_neg]
  simp only [cubic_apply, map_sum, map_smul, S.L_one_s3, smul_add, Finset.sum_add_distrib]
  rw [e1, e2, e3, add_zero, add_zero]

lemma L_zero_s3 (X Y Z : g) : S.L 0 (S.s3 X Y Z) = (3 : K) • S.s3 X Y Z := by
  have h : S.Mon 3 (S.s3 X Y Z) :=
    Mon.cons 0 2 X _ (Mon.cons 0 1 Y _ (Mon.cons 0 0 Z _ Mon.vac))
  have h3 := S.mon_L h
  rwa [Nat.cast_ofNat] at h3

lemma L_zero_cubic (b : Basis ι ℝ g) (F : g →ₗ[ℝ] g →ₗ[ℝ] g →ₗ[ℝ] K) :
    S.L 0 (S.cubic b F) = (3 : K) • S.cubic b F := by
  simp only [cubic_apply, map_sum, map_smul, S.L_zero_s3, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => smul_comm _ _ _

lemma J_suga (b : Basis ι ℝ g) (A B : g) : S.J 1 A (S.J 1 B (S.suga b)) =
    (k ^ 2 * algebraMap ℝ K (∑ i, m2 Φ A B (b i) (b i)) +
      k * algebraMap ℝ K (∑ i, m1 Φ A B (b i) (b i))) • S.vac := by
  simp only [suga, map_sum, S.J_one_one_two, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_smul]

end CurrentModule

end

/-! ### The universal module -/

section Universal

open CurrentModule

variable {g : Type*} [LieRing g] [LieAlgebra ℝ g] {Φ : LinearMap.BilinForm ℝ g}
  (hs : ∀ x y, Φ x y = Φ y x) (hi : ∀ A B C : g, Φ ⁅A, B⁆ C = Φ A ⁅B, C⁆)
  {K : Type*} [Field K] [Algebra ℝ K] {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ℝ}
  {b : Basis ι ℝ g}

/-- The negative modes do not see the level: a linear map between the universal modules at two
levels that maps the monomials `J_{-1}(X)J_{-1}(Y)J_{-1}(Z)|0⟩` to the same monomials. -/
lemma exists_shift (k k' : K) : ∃ φ : VkOf K k hs hi →ₗ[K] VkOf K k' hs hi,
    ∀ X Y Z, φ ((currentUniv K k hs hi).s3 X Y Z) = (currentUniv K k' hs hi).s3 X Y Z := by
  obtain ⟨φ, h1, h2⟩ := loop_shift (scaledForm_symm K k hs) (scaledForm_inv K k hi)
    (scaledForm_symm K k' hs) (scaledForm_inv K k' hi)
  refine ⟨φ, fun X Y Z => ?_⟩
  rw [s3_apply, s3_apply]
  refine (h2 (-1) (by norm_num) _ _).trans ?_
  refine congrArg (loopMode (scaledForm_symm K k' hs) (scaledForm_inv K k' hi) (-1) (1 ⊗ₜ X)) ?_
  refine (h2 (-1) (by norm_num) _ _).trans ?_
  refine congrArg (loopMode (scaledForm_symm K k' hs) (scaledForm_inv K k' hi) (-1) (1 ⊗ₜ Y)) ?_
  exact (h2 (-1) (by norm_num) _ _).trans (congrArg (loopMode (scaledForm_symm K k' hs)
    (scaledForm_inv K k' hi) (-1) (1 ⊗ₜ Z)) h1)

omit [Fintype ι] hs hi in
lemma onb_scaled (hb : ∀ i j, Φ (b i) (b j) = if i = j then ε else 0) (hε : ε ≠ 0) (i j : ι) :
    (ε⁻¹ • Φ) (b i) (b j) = if i = j then 1 else 0 := by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hb, smul_eq_mul]
  split_ifs
  · exact inv_mul_cancel₀ hε
  · exact mul_zero _

omit hs hi in
lemma sum_form (hb : ∀ i j, Φ (b i) (b j) = if i = j then ε else 0) (hε : ε ≠ 0)
    (f : g →ₗ[ℝ] K) (A : g) :
    ∑ i, f (b i) * algebraMap ℝ K (Φ A (b i)) = algebraMap ℝ K ε * f A := by
  have h := onb_apply (onb_scaled hb hε) f A
  have h0 : algebraMap ℝ K ε ≠ 0 := (map_ne_zero (algebraMap ℝ K)).2 hε
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, Algebra.smul_def, map_mul,
    map_inv₀]
  field_simp

omit hs hi in
lemma contr_prod (hb : ∀ i j, Φ (b i) (b j) = if i = j then ε else 0) (hε : ε ≠ 0)
    (F : g →ₗ[ℝ] g →ₗ[ℝ] g →ₗ[ℝ] K) (A₁ A₂ A₃ : g) :
    contr b F (fun X Y Z => Φ A₁ X * Φ A₂ Y * Φ A₃ Z) =
      algebraMap ℝ K ε ^ 3 * F A₁ A₂ A₃ := by
  have e3 : ∀ i j, ∑ l, F (b i) (b j) (b l) * algebraMap ℝ K (Φ A₃ (b l)) =
      algebraMap ℝ K ε * F (b i) (b j) A₃ := fun i j => sum_form hb hε (F (b i) (b j)) A₃
  have e2 : ∀ i, ∑ j, F (b i) (b j) A₃ * algebraMap ℝ K (Φ A₂ (b j)) =
      algebraMap ℝ K ε * F (b i) A₂ A₃ := fun i => sum_form hb hε ((F (b i)).flip A₃) A₂
  have e1 : ∑ i, F (b i) A₂ A₃ * algebraMap ℝ K (Φ A₁ (b i)) =
      algebraMap ℝ K ε * F A₁ A₂ A₃ := sum_form hb hε ((F.flip A₂).flip A₃) A₁
  have c3 : ∀ i j l, F (b i) (b j) (b l) *
      algebraMap ℝ K (Φ A₁ (b i) * Φ A₂ (b j) * Φ A₃ (b l)) =
      algebraMap ℝ K (Φ A₁ (b i)) * (algebraMap ℝ K (Φ A₂ (b j)) *
        (F (b i) (b j) (b l) * algebraMap ℝ K (Φ A₃ (b l)))) := fun i j l => by
    rw [map_mul, map_mul]; ring
  have c2 : ∀ i j, algebraMap ℝ K (Φ A₂ (b j)) * (algebraMap ℝ K ε * F (b i) (b j) A₃) =
      algebraMap ℝ K ε * (F (b i) (b j) A₃ * algebraMap ℝ K (Φ A₂ (b j))) := fun i j => by ring
  have c1 : ∀ i, algebraMap ℝ K (Φ A₁ (b i)) *
      (algebraMap ℝ K ε * (algebraMap ℝ K ε * F (b i) A₂ A₃)) =
      algebraMap ℝ K ε ^ 2 * (F (b i) A₂ A₃ * algebraMap ℝ K (Φ A₁ (b i))) := fun i => by ring
  simp only [contr, c3, ← Finset.mul_sum, e3, c2, e2, c1, e1]
  ring

omit hs hi in
lemma contr_t3 (hb : ∀ i j, Φ (b i) (b j) = if i = j then ε else 0) (hε : ε ≠ 0)
    {F : g →ₗ[ℝ] g →ₗ[ℝ] g →ₗ[ℝ] K} (h12 : ∀ A B C, F A B C = F B A C)
    (h23 : ∀ A B C, F A B C = F A C B) (A B C : g) :
    contr b F (t3 Φ A B C) = 6 * algebraMap ℝ K ε ^ 3 * F A B C := by
  have h : ∀ X Y Z, t3 Φ A B C X Y Z = Φ A X * Φ B Y * Φ C Z + Φ B X * Φ A Y * Φ C Z +
      Φ A X * Φ C Y * Φ B Z + Φ B X * Φ C Y * Φ A Z + Φ C X * Φ A Y * Φ B Z +
      Φ C X * Φ B Y * Φ A Z := fun X Y Z => by simp only [t3, m2]; ring
  have p := contr_prod hb hε F
  simp only [contr] at p
  simp only [contr, h, map_add, mul_add, Finset.sum_add_distrib]
  rw [p, p, p, p, p, p]
  have a1 : F B A C = F A B C := (h12 A B C).symm
  have a2 : F A C B = F A B C := (h23 A B C).symm
  have a3 : F B C A = F A B C := (h23 B C A).trans a1
  have a4 : F C A B = F A B C := (h12 C A B).trans a2
  have a5 : F C B A = F A B C := (h12 C B A).trans a3
  rw [a1, a2, a3, a4, a5]
  ring

/-- `T = Σ_a J_{-1}(e_a)J_{-1}(e_a)|0⟩` is not 0 in `V^k(g)`, at every level. -/
lemma suga_ne_zero_univ (hb : ∀ i j, Φ (b i) (b j) = if i = j then ε else 0) (hε : ε ≠ 0)
    [Nonempty ι] (k : K) : (currentUniv K k hs hi).suga b ≠ 0 := by
  have hc0 : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  intro h
  obtain ⟨p⟩ := ‹Nonempty ι›
  have key : ∀ k' : K, k' ^ 2 * algebraMap ℝ K (∑ i, m2 Φ (b p) (b p) (b i) (b i)) +
      k' * algebraMap ℝ K (∑ i, m1 Φ (b p) (b p) (b i) (b i)) = 0 := fun k' => by
    have h0 : (currentUniv K k' hs hi).suga b = 0 := by
      by_contra h1
      exact suga_ne_zero_of K k hs hi k' b h1 h
    have h2 := (currentUniv K k' hs hi).J_suga b (b p) (b p)
    rw [h0, map_zero, map_zero, eq_comm, smul_eq_zero] at h2
    exact h2.resolve_right (currentUniv_vac K k' hs hi).1
  have e1 := key 1
  have e2 := key 2
  have h2 : algebraMap ℝ K (∑ i, m2 Φ (b p) (b p) (b i) (b i)) = 0 := by
    linear_combination e2 / 2 - e1
  have h3 : ∑ i, m2 Φ (b p) (b p) (b i) (b i) = 2 * (ε * ε) := by
    rw [Finset.sum_eq_single p]
    · simp [m2, hb, two_mul]
    · intro i _ hi'
      simp [m2, hb, Ne.symm hi']
    · intro h'
      exact absurd (Finset.mem_univ p) h'
  rw [h3] at h2
  have h4 := (algebraMap ℝ K).injective (h2.trans (map_zero _).symm)
  have h5 := mul_self_pos.2 hε
  linarith

/-- **Theorem 9.3**, the part of the isomorphism that the paper gets from the
Poincaré-Birkhoff-Witt basis. Let `Φ` be an invariant form on `g` with a basis `e_a` such that
`Φ(e_a, e_b) = ε δ_{ab}`, `ε ≠ 0`. In `V^k(g)`, at every level `k`, the vectors
`X_F = Σ F(e_a, e_b, e_c) J_{-1}(e_a)J_{-1}(e_b)J_{-1}(e_c)|0⟩` of the symmetric trilinear forms
`F` on `g` with values in `K`, and the vector `∂T = L_{-1}T`, are linearly independent: if
`X_F + c ∂T = 0`, then `F = 0` and `c = 0`. -/
theorem cubic_injective (hb : ∀ i j, Φ (b i) (b j) = if i = j then ε else 0) (hε : ε ≠ 0)
    [Nonempty ι] (k : K) {F : g →ₗ[ℝ] g →ₗ[ℝ] g →ₗ[ℝ] K} (h12 : ∀ A B C, F A B C = F B A C)
    (h23 : ∀ A B C, F A B C = F A C B) {c : K}
    (h : (currentUniv K k hs hi).cubic b F +
      c • (currentUniv K k hs hi).L (-1) ((currentUniv K k hs hi).suga b) = 0) :
    F = 0 ∧ c = 0 := by
  have hc0 : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  have hc : c = 0 := by
    have h1 := congrArg ((currentUniv K k hs hi).L 1) h
    rw [map_add, L_one_cubic _ b h12 h23, zero_add, map_smul, L_suga, map_smul, L_one_s2,
      map_zero, smul_smul, smul_smul] at h1
    have h2 := (smul_eq_zero.1 h1).resolve_right (suga_ne_zero_univ hs hi hb hε k)
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right two_ne_zero)).resolve_right two_ne_zero
  refine ⟨?_, hc⟩
  rw [hc, zero_smul, add_zero] at h
  have key : ∀ (k' : K) (A B C : g), k' ^ 3 * contr b F (t3 Φ A B C) +
      k' ^ 2 * contr b F (t2 Φ A B C) + k' * contr b F (t1 Φ A B C) = 0 := fun k' A B C => by
    obtain ⟨φ, h3⟩ := exists_shift hs hi k k'
    have h0 : (currentUniv K k' hs hi).cubic b F = 0 := by
      have h4 := congrArg φ h
      rw [map_zero, cubic_apply] at h4
      simp only [map_sum, map_smul, h3] at h4
      exact h4
    have h2 := (currentUniv K k' hs hi).J_cubic b F A B C
    rw [h0, map_zero, map_zero, map_zero, eq_comm, smul_eq_zero] at h2
    exact h2.resolve_right (currentUniv_vac K k' hs hi).1
  refine LinearMap.ext fun A => LinearMap.ext fun B => LinearMap.ext fun C => ?_
  have e1 := key 1 A B C
  have e2 := key 2 A B C
  have e3 := key 3 A B C
  have h6 : contr b F (t3 Φ A B C) = 0 := by linear_combination (e3 - 3 * e2 + 3 * e1) / 6
  rw [contr_t3 hb hε h12 h23] at h6
  have h0 : algebraMap ℝ K ε ≠ 0 := (map_ne_zero (algebraMap ℝ K)).2 hε
  exact (mul_eq_zero.1 h6).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 h0))

end Universal

end

end Albert27
