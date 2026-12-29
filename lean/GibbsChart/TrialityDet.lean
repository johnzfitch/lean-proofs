/-
"Softmax Beyond the Simplex", Corollary 9.22: the members `α₁, α₂, α₃` of a triality triple have
determinant one, so they lie in `SO(8)`, as in the paper, which cites this from Yokota.

Let `M(x)` be the left multiplication by `x` on the octonions and `N(x)` that by `conj x`. For
orthogonal `x`, `y` one has `N(x) M(y) = -N(y) M(x)` and `M(x) N(y) = -M(y) N(x)`. So the
alternating sum of the products `N(x₀) M(x₁) N(x₂) ⋯ M(x₇)` over the permutations of an orthogonal
basis is a nonzero multiple of the product itself, which is the identity for the standard basis.
Replacing the basis by its image under `α₁` multiplies the alternating sum by `det α₁`. By the
relation of the triple it is also conjugated by `α₂`, which does not change a multiple of the
identity. So `det α₁ = 1`.
-/
import GibbsChart.Triality
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Determinant

namespace GibbsChart

open Finset Module
open EiconalAlgebra (Oct)

section Clifford

variable {V A : Type*} [AddCommGroup V] [Module ℝ V] [Ring A] [Algebra ℝ A]

/-- The product `N(x₀) M(x₁) N(x₂) ⋯ N(x₆) M(x₇)`. -/
def altProd (N M : V →ₗ[ℝ] A) (x : Fin 8 → V) : A :=
  N (x 0) * (M (x 1) * (N (x 2) * (M (x 3) * (N (x 4) * (M (x 5) * (N (x 6) * M (x 7)))))))

/-- `altProd` as a multilinear map. -/
noncomputable def altProdM (N M : V →ₗ[ℝ] A) : MultilinearMap ℝ (fun _ : Fin 8 => V) A :=
  (MultilinearMap.mkPiAlgebraFin ℝ 8 A).compLinearMap ![N, M, N, M, N, M, N, M]

lemma altProdM_apply (N M : V →ₗ[ℝ] A) (x : Fin 8 → V) : altProdM N M x = altProd N M x := by
  rw [altProdM, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rfl

variable {N M : V →ₗ[ℝ] A} {B : LinearMap.BilinForm ℝ V}

lemma altProd_swap (hNM : ∀ x y, B x y = 0 → N x * M y = -(N y * M x))
    (hMN : ∀ x y, B x y = 0 → M x * N y = -(M y * N x)) {v : Fin 8 → V}
    (hv : ∀ i j, i ≠ j → B (v i) (v j) = 0) (i : Fin 7) :
    altProd N M (v ∘ Equiv.swap i.castSucc i.succ) = -altProd N M v := by
  have h1 : ∀ x y c, B x y = 0 → N x * (M y * c) = -(N y * (M x * c)) := fun x y c h => by
    rw [← mul_assoc, hNM x y h, neg_mul, mul_assoc]
  have h2 : ∀ x y c, B x y = 0 → M x * (N y * c) = -(M y * (N x * c)) := fun x y c h => by
    rw [← mul_assoc, hMN x y h, neg_mul, mul_assoc]
  simp only [altProd, Function.comp_apply]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.castSucc_zero,
      Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two, Fin.reduceCastSucc,
      Fin.reduceSucc, Equiv.swap_apply_def, reduceIte, Fin.reduceEq]
  · rw [h1 _ _ _ (hv 1 0 (by decide))]
  · rw [h2 _ _ _ (hv 2 1 (by decide)), mul_neg]
  · rw [h1 _ _ _ (hv 3 2 (by decide))]; simp only [mul_neg]
  · rw [h2 _ _ _ (hv 4 3 (by decide))]; simp only [mul_neg]
  · rw [h1 _ _ _ (hv 5 4 (by decide))]; simp only [mul_neg]
  · rw [h2 _ _ _ (hv 6 5 (by decide))]; simp only [mul_neg]
  · rw [hNM _ _ (hv 7 6 (by decide))]; simp only [mul_neg]

lemma altProd_perm (hNM : ∀ x y, B x y = 0 → N x * M y = -(N y * M x))
    (hMN : ∀ x y, B x y = 0 → M x * N y = -(M y * N x)) (σ : Equiv.Perm (Fin 8)) :
    ∀ v : Fin 8 → V, (∀ i j, i ≠ j → B (v i) (v j) = 0) →
      altProd N M (v ∘ σ) = Equiv.Perm.sign σ • altProd N M v := by
  have hσ : σ ∈ Submonoid.closure
      (Set.range fun i : Fin 7 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hσ using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro v hv
    rw [altProd_swap hNM hMN hv, Equiv.Perm.sign_swap (Fin.castSucc_lt_succ).ne]
    simp
  | one => intro v _; simp
  | mul s t _ _ hs ht =>
    intro v hv
    have h := ht (v ∘ s) fun i j h => hv _ _ (s.injective.ne h)
    rw [show v ∘ (s * t) = (v ∘ s) ∘ t from rfl, h, hs v hv, smul_smul, map_mul, mul_comm]

/-- An alternating sum of equal terms. -/
lemma alternatization_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : MultilinearMap ℝ (fun _ : ι => V) A) (v : ι → V) {a : A}
    (h : ∀ σ : Equiv.Perm ι, Equiv.Perm.sign σ • f (v ∘ σ) = a) :
    ∃ c : ℝ, c ≠ 0 ∧ f.alternatization v = c • a := by
  refine ⟨Fintype.card (Equiv.Perm ι), Nat.cast_ne_zero.2 Fintype.card_ne_zero, ?_⟩
  rw [MultilinearMap.alternatization_apply, Nat.cast_smul_eq_nsmul, ← card_univ, ← sum_const]
  exact sum_congr rfl fun σ _ => h σ

lemma alternatization_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : MultilinearMap ℝ (fun _ : ι => V) A) {α : V →ₗ[ℝ] V} {Q : A}
    (h : ∀ v, f (α ∘ v) * Q = Q * f v) (v : ι → V) :
    f.alternatization (α ∘ v) * Q = Q * f.alternatization v := by
  rw [MultilinearMap.alternatization_apply, MultilinearMap.alternatization_apply, sum_mul, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [smul_mul_assoc, mul_smul_comm]
  exact congrArg _ (h (v ∘ σ))

/-- Let `f` be multilinear in `dim V` variables with values in an algebra, alternating on the
permutations of a basis `b` with `f(b)` a nonzero multiple of `1`. If `α` satisfies
`f(α x) Q = Q f(x)` with a fixed `Q ≠ 0`, then `det α = 1`. -/
lemma det_eq_one_of_sign {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)
    (f : MultilinearMap ℝ (fun _ : ι => V) A) {ε : ℝ} (hε : ε ≠ 0)
    (h1 : ∀ σ : Equiv.Perm ι, f (b ∘ σ) = Equiv.Perm.sign σ • (ε • (1 : A)))
    {α : V →ₗ[ℝ] V} {Q : A} (h : ∀ v, f (α ∘ v) * Q = Q * f v) (φ : A →ₗ[ℝ] ℝ) (hφ : φ Q ≠ 0) :
    LinearMap.det α = 1 := by
  obtain ⟨c, hc, h2⟩ := alternatization_eq_smul f b (a := ε • 1) fun σ => by
    rw [h1, smul_smul, Int.units_mul_self, one_smul]
  have h4 := alternatization_comp f h b
  let g : V [⋀^ι]→ₗ[ℝ] ℝ := (φ ∘ₗ LinearMap.mulRight ℝ Q).compAlternatingMap f.alternatization
  have h7 : g (α ∘ b) = g b := by
    change φ (f.alternatization (α ∘ b) * Q) = φ (f.alternatization b * Q)
    rw [h4, h2, smul_smul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
  have h8 : g b ≠ 0 := by
    change φ (f.alternatization b * Q) ≠ 0
    rw [h2, smul_smul, smul_mul_assoc, one_mul, map_smul]
    exact mul_ne_zero (mul_ne_zero hc hε) hφ
  have h9 := congrArg (fun f => f (α ∘ b)) (g.eq_smul_basis_det b)
  simp only [_root_.smul_apply, b.det_comp, b.det_self, mul_one, smul_eq_mul, h7] at h9
  exact mul_left_cancel₀ h8 (by rw [mul_one]; exact h9.symm)

lemma altProd_comp {α : V →ₗ[ℝ] V} {P Q : A} (hM : ∀ x, M (α x) * Q = P * M x)
    (hN : ∀ x, N (α x) * P = Q * N x) (v : Fin 8 → V) :
    altProd N M (α ∘ v) * Q = Q * altProd N M v := by
  have hM' : ∀ x c, M (α x) * (Q * c) = P * (M x * c) := fun x c => by
    rw [← mul_assoc, hM, mul_assoc]
  have hN' : ∀ x c, N (α x) * (P * c) = Q * (N x * c) := fun x c => by
    rw [← mul_assoc, hN, mul_assoc]
  simp only [altProd, Function.comp_apply, mul_assoc, hM, hM', hN']

/-- An isometry of `V` that is intertwined with the two maps `M` and `N` has determinant one. -/
lemma det_eq_one (hNM : ∀ x y, B x y = 0 → N x * M y = -(N y * M x))
    (hMN : ∀ x y, B x y = 0 → M x * N y = -(M y * N x)) (b : Basis (Fin 8) ℝ V)
    (hb : ∀ i j, i ≠ j → B (b i) (b j) = 0) {ε : ℝ} (hε : ε ≠ 0)
    (h1 : altProd N M b = ε • 1) (α : V →ₗ[ℝ] V) {P Q : A} (hM : ∀ x, M (α x) * Q = P * M x)
    (hN : ∀ x, N (α x) * P = Q * N x) (φ : A →ₗ[ℝ] ℝ) (hφ : φ Q ≠ 0) :
    LinearMap.det α = 1 := by
  refine det_eq_one_of_sign b (altProdM N M) hε (fun σ => ?_) (fun v => ?_) φ hφ (Q := Q)
  · rw [altProdM_apply, altProd_perm hNM hMN σ b hb, h1]
  · rw [altProdM_apply, altProdM_apply, altProd_comp hM hN]

end Clifford

/-! ### The octonions -/

open Albert

/-- Left multiplication by `x`. -/
noncomputable def octL : Oct ℝ →ₗ[ℝ] Module.End ℝ (Oct ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => x * y) add_mul Oct.smul_mul mul_add
    fun a x y => Oct.mul_smul a x y

/-- Left multiplication by `conj x`. -/
noncomputable def octLs : Oct ℝ →ₗ[ℝ] Module.End ℝ (Oct ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => star x * y) (fun x y z => by rw [star_add, add_mul])
    (fun a x y => by rw [Oct.star_smul', Oct.smul_mul]) (fun x y z => mul_add _ _ _)
    fun a x y => Oct.mul_smul a _ y

lemma octL_apply (x y : Oct ℝ) : octL x y = x * y := rfl
lemma octLs_apply (x y : Oct ℝ) : octLs x y = star x * y := rfl

lemma oct_form_star (x y : Oct ℝ) : Oct.form ℝ (star x) (star y) = Oct.form ℝ x y := by
  rw [Oct.form_apply, Oct.form_apply, Oct.star_fst, Oct.star_fst, Oct.star_snd, Oct.star_snd,
    EiconalAlgebra.quatForm_star, star_star, map_neg, map_neg, LinearMap.neg_apply, neg_neg]

lemma octLs_mul_octL {x y : Oct ℝ} (h : Oct.form ℝ x y = 0) :
    octLs x * octL y = -(octLs y * octL x) := by
  refine LinearMap.ext fun z => ?_
  change star x * (y * z) = -(star y * (x * z))
  have h1 := Oct.star_mul_mul (x + y) z
  have h2 := Oct.star_mul_mul x z
  have h3 := Oct.star_mul_mul y z
  have h4 : Oct.form ℝ (x + y) (x + y) = Oct.form ℝ x x + Oct.form ℝ y y := by
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Oct.form_symm y x, h]; ring
  rw [h4, star_add, add_mul, add_mul, mul_add, mul_add, h2, h3, add_smul] at h1
  rw [eq_neg_iff_add_eq_zero]
  have h5 : star x * (y * z) + star y * (x * z) =
      Oct.form ℝ x x • z + star x * (y * z) + (star y * (x * z) + Oct.form ℝ y y • z) -
        (Oct.form ℝ x x • z + Oct.form ℝ y y • z) := by abel
  rw [h5, h1, sub_self]

lemma octL_mul_octLs {x y : Oct ℝ} (h : Oct.form ℝ x y = 0) :
    octL x * octLs y = -(octL y * octLs x) := by
  have h1 := octLs_mul_octL (x := star x) (y := star y) (by rw [oct_form_star, h])
  refine LinearMap.ext fun z => ?_
  have h2 := LinearMap.congr_fun h1 z
  change star (star x) * (star y * z) = -(star (star y) * (star x * z)) at h2
  rw [Oct.star_star', Oct.star_star'] at h2
  exact h2

/-- The octonion with the coordinates `c`. -/
def octOf (c : Fin 8 → ℝ) : Oct ℝ := (⟨c 0, c 1, c 2, c 3⟩, ⟨c 4, c 5, c 6, c 7⟩)

/-- The coordinates of an octonion. -/
def octCoord : Oct ℝ ≃ₗ[ℝ] (Fin 8 → ℝ) where
  toFun x := ![x.1.re, x.1.imI, x.1.imJ, x.1.imK, x.2.re, x.2.imI, x.2.imJ, x.2.imK]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' t x := by ext i; fin_cases i <;> rfl
  invFun := octOf
  left_inv x := rfl
  right_inv c := by ext i; fin_cases i <;> rfl

/-- The basis `1, i, j, k, l, …` of the octonions. -/
noncomputable def octBasis : Basis (Fin 8) ℝ (Oct ℝ) := .ofEquivFun octCoord

lemma octBasis_apply (i : Fin 8) : octBasis i = octOf (Pi.single i 1) := by
  rw [octBasis, Basis.coe_ofEquivFun]; rfl

lemma octBasis_orth (i j : Fin 8) (h : i ≠ j) : Oct.form ℝ (octBasis i) (octBasis j) = 0 := by
  rw [octBasis_apply, octBasis_apply, Oct.form_apply, EiconalAlgebra.quatForm_apply,
    EiconalAlgebra.quatForm_apply]
  have : ∀ k : Fin 8, (Pi.single i 1 : Fin 8 → ℝ) k * (Pi.single j 1 : Fin 8 → ℝ) k = 0 :=
    fun k => by
      rcases eq_or_ne k i with rfl | hk
      · rw [Pi.single_eq_of_ne h, mul_zero]
      · rw [Pi.single_eq_of_ne hk, zero_mul]
  simp only [octOf, this, add_zero]

/-- The product of octonions in coordinates. -/
lemma octOf_mul (a c : Fin 8 → ℝ) : octOf a * octOf c = octOf
    ![a 0 * c 0 - a 1 * c 1 - a 2 * c 2 - a 3 * c 3 - a 4 * c 4 - a 5 * c 5 - a 6 * c 6 -
        a 7 * c 7,
      a 0 * c 1 + a 1 * c 0 + a 2 * c 3 - a 3 * c 2 + a 4 * c 5 - a 5 * c 4 - a 6 * c 7 +
        a 7 * c 6,
      a 0 * c 2 - a 1 * c 3 + a 2 * c 0 + a 3 * c 1 + a 4 * c 6 + a 5 * c 7 - a 6 * c 4 -
        a 7 * c 5,
      a 0 * c 3 + a 1 * c 2 - a 2 * c 1 + a 3 * c 0 + a 4 * c 7 - a 5 * c 6 + a 6 * c 5 -
        a 7 * c 4,
      a 0 * c 4 - a 1 * c 5 - a 2 * c 6 - a 3 * c 7 + a 4 * c 0 + a 5 * c 1 + a 6 * c 2 +
        a 7 * c 3,
      a 0 * c 5 + a 1 * c 4 - a 2 * c 7 + a 3 * c 6 - a 4 * c 1 + a 5 * c 0 - a 6 * c 3 +
        a 7 * c 2,
      a 0 * c 6 + a 1 * c 7 + a 2 * c 4 - a 3 * c 5 - a 4 * c 2 + a 5 * c 3 + a 6 * c 0 -
        a 7 * c 1,
      a 0 * c 7 - a 1 * c 6 + a 2 * c 5 + a 3 * c 4 - a 4 * c 3 - a 5 * c 2 + a 6 * c 1 +
        a 7 * c 0] := by
  refine Oct.ext ?_ ?_
  · change (⟨a 0, a 1, a 2, a 3⟩ : Quaternion ℝ) * ⟨c 0, c 1, c 2, c 3⟩ -
      star (⟨c 4, c 5, c 6, c 7⟩ : Quaternion ℝ) * ⟨a 4, a 5, a 6, a 7⟩ = _
    ext <;> simp [octOf] <;> ring
  · change (⟨c 4, c 5, c 6, c 7⟩ : Quaternion ℝ) * ⟨a 0, a 1, a 2, a 3⟩ +
      ⟨a 4, a 5, a 6, a 7⟩ * star (⟨c 0, c 1, c 2, c 3⟩ : Quaternion ℝ) = _
    ext <;> simp [octOf] <;> ring

/-- Conjugation in coordinates. -/
lemma octOf_star (a : Fin 8 → ℝ) :
    star (octOf a) = octOf ![a 0, -a 1, -a 2, -a 3, -a 4, -a 5, -a 6, -a 7] := by
  refine Oct.ext ?_ ?_
  · change star (⟨a 0, a 1, a 2, a 3⟩ : Quaternion ℝ) = _
    ext <;> simp [octOf]
  · change -(⟨a 4, a 5, a 6, a 7⟩ : Quaternion ℝ) = _
    ext <;> simp [octOf]

lemma octOf_prod (c : Fin 8 → ℝ) : star (octOf (Pi.single 0 1)) * (octOf (Pi.single 1 1) *
    (star (octOf (Pi.single 2 1)) * (octOf (Pi.single 3 1) * (star (octOf (Pi.single 4 1)) *
      (octOf (Pi.single 5 1) * (star (octOf (Pi.single 6 1)) * (octOf (Pi.single 7 1) *
        octOf c))))))) = octOf c := by
  simp only [octOf_star, octOf_mul, Pi.single_apply, Matrix.cons_val, Fin.isValue, Fin.reduceEq,
    reduceIte, neg_zero, zero_mul, one_mul, neg_mul, sub_zero, add_zero, zero_add, zero_sub,
    neg_neg]
  rfl

lemma altProd_octBasis : altProd octLs octL octBasis = 1 := by
  refine LinearMap.ext fun y => ?_
  have hy : octOf (octCoord y) = y := octCoord.symm_apply_apply y
  have h := octOf_prod (octCoord y)
  rw [hy] at h
  refine Eq.trans ?_ h
  simp only [altProd, octBasis_apply, Module.End.mul_apply, octL_apply, octLs_apply]

lemma Albert.IsTriality.det₁ {α₁ α₂ α₃ : Oct ℝ →ₗ[ℝ] Oct ℝ} (h : IsTriality α₁ α₂ α₃) :
    LinearMap.det α₁ = 1 := by
  -- `P = conj ∘ α₃ ∘ conj`
  let P : Module.End ℝ (Oct ℝ) :=
    { toFun := fun x => star (α₃ (star x))
      map_add' := fun x y => by rw [star_add, map_add, star_add]
      map_smul' := fun t x => by
        rw [Oct.star_smul', map_smul, Oct.star_smul', RingHom.id_apply] }
  let φ : Module.End ℝ (Oct ℝ) →ₗ[ℝ] ℝ :=
    Oct.form ℝ (α₂ 1) ∘ₗ LinearMap.applyₗ (R := ℝ) (1 : Oct ℝ)
  refine det_eq_one (B := Oct.form ℝ) (N := octLs) (M := octL) (fun x y => octLs_mul_octL)
    (fun x y => octL_mul_octLs) octBasis octBasis_orth one_ne_zero
    (altProd_octBasis.trans (one_smul ℝ _).symm) α₁ (P := P) (Q := α₂) (fun x => ?_)
    (fun x => ?_) φ ?_
  · exact LinearMap.ext fun y => h.rel x y
  · refine LinearMap.ext fun y => ?_
    change star (α₁ x) * star (α₃ (star y)) = α₂ (star x * y)
    rw [← Oct.star_mul', h.cyc.cyc.rel, Oct.star_star', Oct.star_mul', Oct.star_star']
  · change Oct.form ℝ (α₂ 1) (α₂ 1) ≠ 0
    rw [h.iso₂, EiconalAlgebra.Herm3.form_one_one]
    exact one_ne_zero

/-- Corollary 9.22: the three members of a triality triple are isometries of determinant one. -/
theorem Albert.IsTriality.det_eq_one {α₁ α₂ α₃ : Oct ℝ →ₗ[ℝ] Oct ℝ} (h : IsTriality α₁ α₂ α₃) :
    LinearMap.det α₁ = 1 ∧ LinearMap.det α₂ = 1 ∧ LinearMap.det α₃ = 1 :=
  ⟨h.det₁, h.cyc.det₁, h.cyc.cyc.det₁⟩

end GibbsChart
