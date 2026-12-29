/-
"Softmax Beyond the Simplex", the Albert algebra `H₃(𝕆)`: the last carrier of Example 2.1 and
Table 1.

The Hermitian `3 × 3` matrices over the octonions with `X ∘ Y = (XY + YX)/2` are taken from the
library `EiconalAlgebra`, which has the product in coordinates, the Jordan identity and the
associativity of the trace. Here they are made into a Euclidean Jordan algebra with the trace form
`Σ a_i b_i + 2 Σ ⟨x_i, y_i⟩`. That this form is canonical is read off the standard frame, by
`traceForm_of_frame`. The algebra is simple of dimension 27 and rank 3, so all Peirce blocks of all
frames have dimension 8.
-/
import EiconalAlgebra.AlbertModel
import GibbsChart.CanonicalTrace
import GibbsChart.Dimension

namespace GibbsChart

open scoped InnerProductSpace
open Finset Module
open EiconalAlgebra (Oct Herm3)

/-! ### The norm form of the octonions -/

lemma oct_form_nonneg (x : Oct ℝ) : 0 ≤ Oct.form ℝ x x := by
  rw [EiconalAlgebra.Oct.form_apply, EiconalAlgebra.quatForm_apply, EiconalAlgebra.quatForm_apply]
  have h1 := mul_self_nonneg x.1.re
  have h2 := mul_self_nonneg x.1.imI
  have h3 := mul_self_nonneg x.1.imJ
  have h4 := mul_self_nonneg x.1.imK
  have h5 := mul_self_nonneg x.2.re
  have h6 := mul_self_nonneg x.2.imI
  have h7 := mul_self_nonneg x.2.imJ
  have h8 := mul_self_nonneg x.2.imK
  linarith

lemma oct_form_eq_zero {x : Oct ℝ} (h : Oct.form ℝ x x = 0) : x = 0 := by
  rw [EiconalAlgebra.Oct.form_apply, EiconalAlgebra.quatForm_apply,
    EiconalAlgebra.quatForm_apply] at h
  have h1 := mul_self_nonneg x.1.re
  have h2 := mul_self_nonneg x.1.imI
  have h3 := mul_self_nonneg x.1.imJ
  have h4 := mul_self_nonneg x.1.imK
  have h5 := mul_self_nonneg x.2.re
  have h6 := mul_self_nonneg x.2.imI
  have h7 := mul_self_nonneg x.2.imJ
  have h8 := mul_self_nonneg x.2.imK
  refine Prod.ext (QuaternionAlgebra.ext ?_ ?_ ?_ ?_)
    (QuaternionAlgebra.ext ?_ ?_ ?_ ?_) <;>
    refine mul_self_eq_zero.1 ?_ <;> linarith

/-! ### The algebra -/

/-- The Albert algebra `H₃(𝕆)`: the Hermitian `3 × 3` matrices over the octonions. -/
def Albert : Type := Herm3 ℝ

noncomputable instance : AddCommGroup Albert := inferInstanceAs (AddCommGroup (Herm3 ℝ))
noncomputable instance : Module ℝ Albert := inferInstanceAs (Module ℝ (Herm3 ℝ))

/-- The Hermitian matrix with diagonal `α, β, γ` and entries `x₁, x₂, x₃` at the places
`(2, 3), (3, 1), (1, 2)`. -/
noncomputable def Albert.mk (α β γ : ℝ) (x₁ x₂ x₃ : Oct ℝ) : Albert := Herm3.of α β γ x₁ x₂ x₃

/-- The trace of a Hermitian matrix. -/
noncomputable def Albert.trA (X : Albert) : ℝ :=
  Oct.form ℝ (X.1 0 0) 1 + Oct.form ℝ (X.1 1 1) 1 + Oct.form ℝ (X.1 2 2) 1

/-- The Jordan product `(XY + YX)/2`. -/
noncomputable def Albert.prod (X Y : Albert) : Albert :=
  (show Herm3 ℝ from X) * (show Herm3 ℝ from Y)

/-- `X ∘ Y = (XY + YX)/2` as octonionic matrices. -/
lemma Albert.prod_val (X Y : Albert) : (prod X Y).1 = (2⁻¹ : ℝ) • (X.1 * Y.1 + Y.1 * X.1) := rfl

lemma Albert.eta (X : Albert) : X = mk (Oct.form ℝ (X.1 0 0) 1) (Oct.form ℝ (X.1 1 1) 1)
    (Oct.form ℝ (X.1 2 2) 1) (X.1 1 2) (X.1 2 0) (X.1 0 1) :=
  Herm3.ext6 (Herm3.diag X 0) (Herm3.diag X 1) (Herm3.diag X 2) rfl rfl rfl

lemma Albert.mk_add (α β γ α' β' γ' : ℝ) (x₁ x₂ x₃ y₁ y₂ y₃ : Oct ℝ) :
    mk α β γ x₁ x₂ x₃ + mk α' β' γ' y₁ y₂ y₃ =
      mk (α + α') (β + β') (γ + γ') (x₁ + y₁) (x₂ + y₂) (x₃ + y₃) := Herm3.of_add ..

lemma Albert.smul_mk (a α β γ : ℝ) (x₁ x₂ x₃ : Oct ℝ) :
    a • mk α β γ x₁ x₂ x₃ = mk (a * α) (a * β) (a * γ) (a • x₁) (a • x₂) (a • x₃) :=
  Herm3.smul_of ..

/-- `H₃(𝕆)` as the vector space `ℝ³ × 𝕆³`. -/
noncomputable def Albert.coordEquiv : Albert ≃ₗ[ℝ] ℝ × ℝ × ℝ × Oct ℝ × Oct ℝ × Oct ℝ :=
  LinearEquiv.symm
    { toFun := fun p => mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
      map_add' := fun p q => (mk_add ..).symm
      map_smul' := fun t p => (smul_mk ..).symm
      invFun := fun X => (Oct.form ℝ (X.1 0 0) 1, Oct.form ℝ (X.1 1 1) 1, Oct.form ℝ (X.1 2 2) 1,
        X.1 1 2, X.1 2 0, X.1 0 1)
      left_inv := fun p => by
        refine Prod.ext (Herm3.form_smul_one _) (Prod.ext (Herm3.form_smul_one _)
          (Prod.ext (Herm3.form_smul_one _) rfl))
      right_inv := fun X => (eta X).symm }

lemma Albert.mk_injective {α β γ α' β' γ' : ℝ} {x₁ x₂ x₃ y₁ y₂ y₃ : Oct ℝ}
    (h : mk α β γ x₁ x₂ x₃ = mk α' β' γ' y₁ y₂ y₃) :
    α = α' ∧ β = β' ∧ γ = γ' ∧ x₁ = y₁ ∧ x₂ = y₂ ∧ x₃ = y₃ := by
  have h1 : (α, β, γ, x₁, x₂, x₃) = (α', β', γ', y₁, y₂, y₃) := coordEquiv.symm.injective h
  simpa only [Prod.mk.injEq] using h1

instance : FiniteDimensional ℝ Albert := Module.Finite.equiv Albert.coordEquiv.symm

/-- `dim H₃(𝕆) = 27`. -/
theorem Albert.finrank_eq : finrank ℝ Albert = 27 := by
  rw [coordEquiv.finrank_eq]
  simp only [finrank_prod, finrank_self, Oct.finrank_eq]

lemma Albert.prod_mk (α β γ α' β' γ' : ℝ) (x₁ x₂ x₃ y₁ y₂ y₃ : Oct ℝ) :
    prod (mk α β γ x₁ x₂ x₃) (mk α' β' γ' y₁ y₂ y₃) =
      mk (α * α' + Oct.form ℝ x₂ y₂ + Oct.form ℝ x₃ y₃)
        (β * β' + Oct.form ℝ x₁ y₁ + Oct.form ℝ x₃ y₃)
        (γ * γ' + Oct.form ℝ x₁ y₁ + Oct.form ℝ x₂ y₂)
        ((2⁻¹ : ℝ) • (star (x₂ * y₃) + star (y₂ * x₃) + (β + γ) • y₁ + (β' + γ') • x₁))
        ((2⁻¹ : ℝ) • (star (x₃ * y₁) + star (y₃ * x₁) + (α + γ) • y₂ + (α' + γ') • x₂))
        ((2⁻¹ : ℝ) • (star (x₁ * y₂) + star (y₁ * x₂) + (α + β) • y₃ + (α' + β') • x₃)) :=
  Herm3.of_mul_of ..

lemma Albert.trA_mk (α β γ : ℝ) (x₁ x₂ x₃ : Oct ℝ) : trA (mk α β γ x₁ x₂ x₃) = α + β + γ := by
  rw [trA]
  exact congrArg₂ _ (congrArg₂ _ (Herm3.form_smul_one _) (Herm3.form_smul_one _))
    (Herm3.form_smul_one _)

/-- The trace form in coordinates (Remark 8.1): the off-diagonal entries count twice. -/
lemma Albert.trA_prod (α β γ α' β' γ' : ℝ) (x₁ x₂ x₃ y₁ y₂ y₃ : Oct ℝ) :
    trA (prod (mk α β γ x₁ x₂ x₃) (mk α' β' γ' y₁ y₂ y₃)) = α * α' + β * β' + γ * γ' +
      2 * (Oct.form ℝ x₁ y₁ + Oct.form ℝ x₂ y₂ + Oct.form ℝ x₃ y₃) := by
  rw [prod_mk, trA_mk]; ring

/-! ### Transfer from the unitization -/

/-- The isomorphism with the unitization of the eiconal algebra of dimension 26. -/
noncomputable abbrev Albert.φ := (EiconalAlgebra.albertModelEquiv ℝ)

lemma Albert.φ_mul (z w : (EiconalAlgebra.albertModel ℝ).J) :
    (φ.toLinearEquiv (z * w) : Albert) = prod (φ.toLinearEquiv z) (φ.toLinearEquiv w) :=
  φ.map_mul z w

lemma Albert.trA_φ (z : (EiconalAlgebra.albertModel ℝ).J) :
    trA (φ.toLinearEquiv z) = (EiconalAlgebra.albertModel ℝ).tr z := by
  change trA (mk _ _ _ _ _ _) = _
  rw [trA_mk, EiconalAlgebra.tr_apply]; ring

lemma Albert.prod_comm (X Y : Albert) : prod X Y = prod Y X := by
  obtain ⟨z, rfl⟩ := φ.toLinearEquiv.surjective X
  obtain ⟨w, rfl⟩ := φ.toLinearEquiv.surjective Y
  rw [← φ_mul, ← φ_mul, mul_comm]

lemma Albert.prod_jordan (X Y : Albert) :
    prod X (prod (prod X X) Y) = prod (prod X X) (prod X Y) := by
  obtain ⟨z, rfl⟩ := φ.toLinearEquiv.surjective X
  obtain ⟨w, rfl⟩ := φ.toLinearEquiv.surjective Y
  simp only [← φ_mul]
  congr 1
  have h := IsCommJordan.lmul_comm_rmul_rmul z w
  rw [mul_comm (z * z), ← h, mul_comm (z * z)]

lemma Albert.trA_assoc (X Y Z : Albert) : trA (prod (prod X Y) Z) = trA (prod Y (prod X Z)) := by
  obtain ⟨z, rfl⟩ := φ.toLinearEquiv.surjective X
  obtain ⟨w, rfl⟩ := φ.toLinearEquiv.surjective Y
  obtain ⟨v, rfl⟩ := φ.toLinearEquiv.surjective Z
  simp only [← φ_mul, trA_φ]
  rw [mul_comm z w, ← EiconalAlgebra.traceForm_eq_tr, ← EiconalAlgebra.traceForm_eq_tr,
    EiconalAlgebra.traceForm_assoc]

lemma Albert.prod_add_left (X X' Y : Albert) : prod (X + X') Y = prod X Y + prod X' Y :=
  add_mul (show Herm3 ℝ from X) X' Y

lemma Albert.prod_smul_left (t : ℝ) (X Y : Albert) : prod (t • X) Y = t • prod X Y := by
  obtain ⟨z, rfl⟩ := φ.toLinearEquiv.surjective X
  obtain ⟨w, rfl⟩ := φ.toLinearEquiv.surjective Y
  have h : ∀ v, φ.toLinearEquiv (t • v) = t • φ.toLinearEquiv v := φ.toLinearEquiv.map_smul t
  have h1 : prod (φ.toLinearEquiv (t • z)) (φ.toLinearEquiv w) =
      φ.toLinearEquiv (t • (z * w)) := by rw [← φ_mul, smul_mul_assoc]
  exact (congrArg (prod · _) (h z).symm).trans
    (h1.trans ((h _).trans (congrArg (t • ·) (φ_mul z w))))

lemma Albert.trA_add (X Y : Albert) : trA (X + Y) = trA X + trA Y := by
  rw [eta X, eta Y, mk_add, trA_mk, trA_mk, trA_mk]; ring

lemma Albert.trA_smul (t : ℝ) (X : Albert) : trA (t • X) = t * trA X := by
  rw [eta X, smul_mk, trA_mk, trA_mk]; ring

/-- The inner product `⟨X, Y⟩ = tr (X ∘ Y)`. -/
@[instance_reducible] noncomputable def Albert.core : InnerProductSpace.Core ℝ Albert where
  inner X Y := trA (prod X Y)
  conj_inner_symm X Y := by rw [RCLike.conj_to_real, prod_comm]
  re_inner_nonneg X := by
    change 0 ≤ trA (prod X X)
    rw [eta X, trA_prod]
    have h1 := oct_form_nonneg (X.1 1 2)
    have h2 := oct_form_nonneg (X.1 2 0)
    have h3 := oct_form_nonneg (X.1 0 1)
    have h4 := mul_self_nonneg (Oct.form ℝ (X.1 0 0) 1)
    have h5 := mul_self_nonneg (Oct.form ℝ (X.1 1 1) 1)
    have h6 := mul_self_nonneg (Oct.form ℝ (X.1 2 2) 1)
    linarith
  add_left X Y Z := by rw [prod_add_left, trA_add]
  smul_left X Y t := by rw [prod_smul_left, trA_smul]; rfl
  definite X h := by
    change trA (prod X X) = 0 at h
    rw [eta X, trA_prod] at h
    have h1 := oct_form_nonneg (X.1 1 2)
    have h2 := oct_form_nonneg (X.1 2 0)
    have h3 := oct_form_nonneg (X.1 0 1)
    have h4 := mul_self_nonneg (Oct.form ℝ (X.1 0 0) 1)
    have h5 := mul_self_nonneg (Oct.form ℝ (X.1 1 1) 1)
    have h6 := mul_self_nonneg (Oct.form ℝ (X.1 2 2) 1)
    rw [eta X, mul_self_eq_zero.1 (by linarith : Oct.form ℝ (X.1 0 0) 1 *
        Oct.form ℝ (X.1 0 0) 1 = 0), mul_self_eq_zero.1 (by linarith : Oct.form ℝ (X.1 1 1) 1 *
        Oct.form ℝ (X.1 1 1) 1 = 0), mul_self_eq_zero.1 (by linarith : Oct.form ℝ (X.1 2 2) 1 *
        Oct.form ℝ (X.1 2 2) 1 = 0), oct_form_eq_zero (by linarith : Oct.form ℝ (X.1 1 2)
        (X.1 1 2) = 0), oct_form_eq_zero (by linarith : Oct.form ℝ (X.1 2 0) (X.1 2 0) = 0),
      oct_form_eq_zero (by linarith : Oct.form ℝ (X.1 0 1) (X.1 0 1) = 0)]
    exact coordEquiv.symm.map_zero

open Albert

noncomputable instance : NormedAddCommGroup Albert := core.toNormedAddCommGroup
noncomputable instance : InnerProductSpace ℝ Albert := .ofCore core.toCore

lemma Albert.inner_eq (X Y : Albert) : ⟪X, Y⟫_ℝ = trA (prod X Y) := rfl

/-- The product as a bilinear map. -/
noncomputable def Albert.mulL : Albert →ₗ[ℝ] Albert →ₗ[ℝ] Albert :=
  LinearMap.mk₂ ℝ prod prod_add_left prod_smul_left
    (fun X Y Z => by
      rw [prod_comm X, prod_add_left, prod_comm Y, prod_comm Z])
    (fun t X Y => by rw [prod_comm X, prod_smul_left, prod_comm Y])

/-- The Albert algebra is a Euclidean Jordan algebra. -/
noncomputable instance : EuclideanJordan Albert where
  L := mulL
  e := mk 1 1 1 0 0 0
  comm' := Albert.prod_comm
  one' X := by
    change Albert.prod _ X = X
    conv_lhs => rw [Albert.eta X, prod_mk]
    conv_rhs => rw [Albert.eta X]
    simp only [map_zero, LinearMap.zero_apply, one_mul, add_zero, zero_mul, mul_zero, star_zero,
      zero_add, smul_zero]
    congr 1 <;> module
  jordan' := prod_jordan
  symm' := trA_assoc

/-- `X ∘ Y = (XY + YX)/2` in coordinates. -/
lemma Albert.jmul_mk (α β γ α' β' γ' : ℝ) (x₁ x₂ x₃ y₁ y₂ y₃ : Oct ℝ) :
    mk α β γ x₁ x₂ x₃ ∘ⱼ mk α' β' γ' y₁ y₂ y₃ =
      mk (α * α' + Oct.form ℝ x₂ y₂ + Oct.form ℝ x₃ y₃)
        (β * β' + Oct.form ℝ x₁ y₁ + Oct.form ℝ x₃ y₃)
        (γ * γ' + Oct.form ℝ x₁ y₁ + Oct.form ℝ x₂ y₂)
        ((2⁻¹ : ℝ) • (star (x₂ * y₃) + star (y₂ * x₃) + (β + γ) • y₁ + (β' + γ') • x₁))
        ((2⁻¹ : ℝ) • (star (x₃ * y₁) + star (y₃ * x₁) + (α + γ) • y₂ + (α' + γ') • x₂))
        ((2⁻¹ : ℝ) • (star (x₁ * y₂) + star (y₁ * x₂) + (α + β) • y₃ + (α' + β') • x₃)) :=
  prod_mk ..

/-- Remark 8.1: the canonical trace form of `H₃(𝕆)` in matrix coordinates. The off-diagonal entries
count twice. -/
theorem Albert.inner_mk (α β γ α' β' γ' : ℝ) (x₁ x₂ x₃ y₁ y₂ y₃ : Oct ℝ) :
    ⟪mk α β γ x₁ x₂ x₃, mk α' β' γ' y₁ y₂ y₃⟫_ℝ = α * α' + β * β' + γ * γ' +
      2 * (Oct.form ℝ x₁ y₁ + Oct.form ℝ x₂ y₂ + Oct.form ℝ x₃ y₃) := trA_prod ..

lemma Albert.e_eq : (e : Albert) = mk 1 1 1 0 0 0 := rfl

/-! ### The standard frame -/

/-- The diagonal elements. -/
noncomputable def Albert.dg (a : Fin 3 → ℝ) : Albert := mk (a 0) (a 1) (a 2) 0 0 0

lemma Albert.dg_mul (a : Fin 3 → ℝ) (α β γ : ℝ) (x₁ x₂ x₃ : Oct ℝ) : dg a ∘ⱼ mk α β γ x₁ x₂ x₃ =
    mk (a 0 * α) (a 1 * β) (a 2 * γ) (((a 1 + a 2) / 2) • x₁) (((a 0 + a 2) / 2) • x₂)
      (((a 0 + a 1) / 2) • x₃) := by
  rw [dg, jmul_mk]
  simp only [map_zero, LinearMap.zero_apply, add_zero, zero_mul, mul_zero, star_zero,
    zero_add, smul_zero, smul_smul]
  congr 2 <;> ring

lemma Albert.dg_mul_dg (a b : Fin 3 → ℝ) : dg a ∘ⱼ dg b = dg (a * b) := by
  change dg a ∘ⱼ mk _ _ _ _ _ _ = _
  rw [dg_mul, dg]; simp

/-- The standard Jordan frame of the diagonal matrix units. -/
noncomputable def Albert.diagFrame : Frame Albert (Fin 3) where
  c i := dg (Pi.single i 1)
  prim i := by
    have hi : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    refine isPrim_of_line ?_ (fun h => ?_) fun X hX => ?_
    · change _ ∘ⱼ _ = _
      rw [dg_mul_dg, ← Pi.single_mul, one_mul]
    · have h0 : (0 : Albert) = mk 0 0 0 0 0 0 := (coordEquiv.symm.map_zero).symm
      rw [h0, dg] at h
      obtain ⟨h1, h2, h3, -⟩ := mk_injective h
      rcases hi i with rfl | rfl | rfl <;> simp_all
    · rw [eta X, dg_mul] at hX
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mk_injective hX
      have key : ∀ (t : ℝ) (x : Oct ℝ), t ≠ 1 → t • x = x → x = 0 := fun t x ht hx => by
        have : (t - 1) • x = 0 := by rw [sub_smul, hx, one_smul, sub_self]
        exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ht)
      have e4 := key _ _ (by rcases hi i with rfl | rfl | rfl <;> norm_num [Pi.single_apply]) h4
      have e5 := key _ _ (by rcases hi i with rfl | rfl | rfl <;> norm_num [Pi.single_apply]) h5
      have e6 := key _ _ (by rcases hi i with rfl | rfl | rfl <;> norm_num [Pi.single_apply]) h6
      refine ⟨trA X, ?_⟩
      rw [dg, smul_mk]
      conv_lhs => rw [eta X, e4, e5, e6]
      rw [trA, ← h1, ← h2, ← h3]
      rcases hi i with rfl | rfl | rfl <;> simp
  orth i j hij := by
    have h : (Pi.single i 1 * Pi.single j 1 : Fin 3 → ℝ) = 0 := by
      funext k
      rcases eq_or_ne k i with rfl | h
      · simp [hij]
      · simp [h]
    rw [dg_mul_dg, h]
    exact coordEquiv.symm.map_zero
  sum_eq := by
    rw [Fin.sum_univ_three, dg, dg, dg, mk_add, mk_add, e_eq]
    simp

lemma Albert.diagFrame_diag (a : Fin 3 → ℝ) : diagFrame.diag a = dg a := by
  rw [Frame.diag_def, Fin.sum_univ_three]
  change a 0 • dg _ + a 1 • dg _ + a 2 • dg _ = _
  rw [dg, dg, dg, smul_mk, smul_mk, smul_mk, mk_add, mk_add, dg]
  simp

/-- `tr (X ∘ Y)` is the canonical trace form. -/
instance : TraceForm Albert := traceForm_of_frame diagFrame fun i => by
  change ⟪dg _, dg _⟫_ℝ = 1
  rw [dg, inner_mk]
  fin_cases i <;> simp

/-- The Albert algebra has rank three. -/
theorem Albert.rank_eq : rank Albert = 3 := (card_eq_rank diagFrame).symm

/-- The trace is the sum of the diagonal entries. -/
theorem Albert.tr_eq (X : Albert) : tr X = trA X := by
  rw [tr, e_eq]
  conv_lhs => rw [eta X, inner_mk]
  rw [trA]; simp

instance : Nontrivial Albert := ⟨⟨diagFrame.c 0, 0, (diagFrame.prim 0).ne_zero⟩⟩

/-- The Albert algebra is simple. -/
theorem Albert.isSimple : IsSimple Albert := by
  have key : ∀ (x₁ x₂ x₃ : Oct ℝ) (i j : Fin 3), i ≠ j → (x₁, x₂, x₃) ≠ 0 →
      dg (Pi.single i 1) ∘ⱼ mk 0 0 0 x₁ x₂ x₃ = (1 / 2 : ℝ) • mk 0 0 0 x₁ x₂ x₃ →
      dg (Pi.single j 1) ∘ⱼ mk 0 0 0 x₁ x₂ x₃ = (1 / 2 : ℝ) • mk 0 0 0 x₁ x₂ x₃ →
      diagFrame.Linked i j := by
    intro x₁ x₂ x₃ i j hij h0 h1 h2
    refine ⟨hij, fun h => h0 ?_⟩
    have h3 : mk 0 0 0 x₁ x₂ x₃ ∈ diagFrame.blk i j := Frame.mem_blk.2 ⟨h1, h2⟩
    rw [h, Submodule.mem_bot] at h3
    have h4 : mk 0 0 0 x₁ x₂ x₃ = mk 0 0 0 0 0 0 := h3.trans (coordEquiv.symm.map_zero).symm
    obtain ⟨-, -, -, e1, e2, e3⟩ := mk_injective h4
    rw [e1, e2, e3]; rfl
  have h1 : (1 : Oct ℝ) ≠ 0 := by
    intro h
    have := Herm3.form_one_one (k := ℝ)
    rw [h, map_zero] at this
    exact zero_ne_one this
  refine isSimple_of_connected diagFrame fun i j => ?_
  rcases eq_or_ne i j with rfl | hij
  · exact .refl
  · refine .single ?_
    have a01 : ∀ i j : Fin 3, i ≠ j → i ≠ 2 → j ≠ 2 → diagFrame.Linked i j := fun i j hij hi hj =>
      key 0 0 1 i j hij (by simp [h1]) (by rw [dg_mul, smul_mk]; fin_cases i <;> simp_all)
        (by rw [dg_mul, smul_mk]; fin_cases j <;> simp_all)
    have a02 : ∀ i j : Fin 3, i ≠ j → i ≠ 1 → j ≠ 1 → diagFrame.Linked i j := fun i j hij hi hj =>
      key 0 1 0 i j hij (by simp [h1]) (by rw [dg_mul, smul_mk]; fin_cases i <;> simp_all)
        (by rw [dg_mul, smul_mk]; fin_cases j <;> simp_all)
    have a12 : ∀ i j : Fin 3, i ≠ j → i ≠ 0 → j ≠ 0 → diagFrame.Linked i j := fun i j hij hi hj =>
      key 1 0 0 i j hij (by simp [h1]) (by rw [dg_mul, smul_mk]; fin_cases i <;> simp_all)
        (by rw [dg_mul, smul_mk]; fin_cases j <;> simp_all)
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact a01 _ _ hij (by decide) (by decide)
      | exact a02 _ _ hij (by decide) (by decide)
      | exact a12 _ _ hij (by decide) (by decide)

/-- Every Peirce block of every Jordan frame of the Albert algebra has dimension eight. -/
theorem Albert.finrank_blk {ι : Type*} [Fintype ι] (F : Frame Albert ι) {i j : ι} (hij : i ≠ j) :
    finrank ℝ (F.blk i j) = 8 := by
  classical
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have h1 := isSimple.finrank_eq F hij
  rw [finrank_eq, card_eq_rank F, rank_eq] at h1
  have h2 : Nat.choose 3 2 = 3 := by decide
  rw [h2] at h1
  omega

end GibbsChart
