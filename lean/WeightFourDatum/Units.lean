/-
"The Weight-Four Datum", Section 2.1: matrix units of the Albert algebra. `E i` is the diagonal
idempotent and `off i x` has the entry `x` in the place `(i + 1, i + 2)`. The file gives their
products, an orthonormal basis, a formula for traces, and the traces of `L_x` and `L_x L_y`:
`tr L_x = 9 tr x` and `tr (L_x L_y) = 3 T(x, y) + 2 tr x tr y`.
-/
import WeightFourDatum.InnerDer
import Mathlib.Analysis.InnerProductSpace.Trace

namespace WeightFourDatum

noncomputable section

open LinearMap (trace)

namespace Albert

/-- The diagonal matrix with entries `d₀, d₁, d₂`. -/
def diag : (Fin 3 → ℝ) →ₗ[ℝ] Albert where
  toFun d := mk d 0
  map_add' _ _ := by ext1 <;> simp
  map_smul' _ _ := by ext1 <;> simp

/-- The hermitian matrix with entry `x` in the place `(i + 1, i + 2)` and zeros elsewhere except
for the conjugate entry. -/
def off (i : Fin 3) : Oct →ₗ[ℝ] Albert where
  toFun x := mk 0 (Pi.single i x)
  map_add' _ _ := by ext1 <;> simp [Pi.single_add]
  map_smul' _ _ := by ext1 <;> simp [Pi.single_smul]

/-- The diagonal idempotents. -/
def E (i : Fin 3) : Albert := diag (Pi.single i 1)

@[simp] lemma diag_d (d : Fin 3 → ℝ) : (diag d).d = d := rfl
@[simp] lemma diag_o (d : Fin 3 → ℝ) (i : Fin 3) : (diag d).o i = 0 := rfl
@[simp] lemma off_d (i j : Fin 3) (x : Oct) : (off i x).d j = 0 := rfl
@[simp] lemma off_o (i : Fin 3) (x : Oct) : (off i x).o = Pi.single i x := rfl
@[simp] lemma E_d (i : Fin 3) : (E i).d = Pi.single i 1 := rfl
@[simp] lemma E_o (i j : Fin 3) : (E i).o j = 0 := rfl

lemma eq_sum (x : Albert) : x = (∑ i, x.d i • E i) + ∑ i, off i (x.o i) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  ext1 j <;> fin_cases j <;> simp

lemma sum_E : ∑ i, E i = 1 := by
  rw [Fin.sum_univ_three]
  ext1 j <;> fin_cases j <;> simp

lemma diag_eq (d : Fin 3 → ℝ) : diag d = ∑ i, d i • E i := by
  rw [Fin.sum_univ_three]
  ext1 j <;> fin_cases j <;> simp

lemma diag_mul_diag (d d' : Fin 3 → ℝ) : diag d * diag d' = diag (d * d') := by
  ext1 j <;> simp [mul_d, mul_o]

lemma diag_mul_off (d : Fin 3 → ℝ) (i : Fin 3) (x : Oct) :
    diag d * off i x = (2⁻¹ * (d (i + 1) + d (i + 2)) : ℝ) • off i x := by
  fin_cases i <;> ext1 j <;> fin_cases j <;> simp [mul_d, mul_o, smul_smul]

lemma E_mul_E (i j : Fin 3) : E i * E j = if i = j then E i else 0 := by
  fin_cases i <;> fin_cases j <;> ext1 k <;> fin_cases k <;> simp [mul_d, mul_o]

lemma E_mul_off (i j : Fin 3) (x : Oct) :
    E i * off j x = if i = j then 0 else (2⁻¹ : ℝ) • off j x := by
  fin_cases i <;> fin_cases j <;> ext1 k <;> fin_cases k <;> simp [mul_d, mul_o]

lemma off_mul_off_self (i : Fin 3) (x y : Oct) :
    off i x * off i y = (inner ℝ x y : ℝ) • (E (i + 1) + E (i + 2)) := by
  fin_cases i <;> ext1 k <;> fin_cases k <;> simp [mul_d, mul_o]

lemma off_mul_off_succ (i : Fin 3) (x y : Oct) :
    off i x * off (i + 1) y = (2⁻¹ : ℝ) • off (i + 2) (star (x * y)) := by
  fin_cases i <;> ext1 k <;> fin_cases k <;> simp [mul_d, mul_o]

lemma inner_E_E (i j : Fin 3) : (inner ℝ (E i) (E j) : ℝ) = if i = j then 1 else 0 := by
  rw [inner_def, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp

lemma inner_E_off (i j : Fin 3) (x : Oct) : (inner ℝ (E i) (off j x) : ℝ) = 0 := by
  simp [inner_def]

lemma inner_off_off (i j : Fin 3) (x y : Oct) :
    (inner ℝ (off i x) (off j y) : ℝ) = if i = j then 2 * inner ℝ x y else 0 := by
  fin_cases i <;> fin_cases j <;> simp [inner_def, Fin.sum_univ_three]

lemma inner_E_left (i : Fin 3) (x : Albert) : (inner ℝ (E i) x : ℝ) = x.d i := by
  fin_cases i <;> simp [inner_def, Fin.sum_univ_three]

lemma inner_off_left (i : Fin 3) (x : Oct) (y : Albert) :
    (inner ℝ (off i x) y : ℝ) = 2 * inner ℝ x (y.o i) := by
  fin_cases i <;> simp [inner_def, Fin.sum_univ_three]

lemma inner_self_eq_one {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : OrthonormalBasis ι ℝ F) (i : ι) : (inner ℝ (e i) (e i) : ℝ) = 1 := by
  rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]

/-- The index set of the matrix units: `inl i` for `E i`, `inr (i, k)` for the unit octonion `u k`
in place `i`. -/
abbrev Idx : Type := Fin 3 ⊕ Fin 3 × Fin 8

/-- The orthonormal basis `E i`, `(1/√2) off i (u k)` belonging to an orthonormal basis `u` of the
octonions. -/
def unitBasis (u : OrthonormalBasis (Fin 8) ℝ Oct) : OrthonormalBasis Idx ℝ Albert :=
  OrthonormalBasis.mk (v := Sum.elim E fun p => (√2)⁻¹ • off p.1 (u p.2))
    (by
      have h2 : (√2)⁻¹ * ((√2)⁻¹ * 2) = 1 := by
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt zero_le_two, inv_mul_cancel₀ two_ne_zero]
      rw [orthonormal_iff_ite]
      rintro (i | ⟨i, k⟩) (j | ⟨j, l⟩)
      · simp [inner_E_E]
      · simp [inner_E_off, real_inner_smul_right]
      · rw [real_inner_comm]; simp [inner_E_off, real_inner_smul_right]
      · simp only [Sum.elim_inr, real_inner_smul_left, real_inner_smul_right, inner_off_off,
          orthonormal_iff_ite.1 u.orthonormal, Sum.inr.injEq, Prod.mk.injEq]
        by_cases h : i = j <;> by_cases h' : k = l <;> simp [h, h', h2])
    (by
      intro x _
      rw [eq_sum x]
      refine add_mem (sum_mem fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Sum.inl i, rfl⟩)) (sum_mem fun i _ => ?_)
      rw [← u.sum_repr (x.o i), map_sum]
      refine sum_mem fun k _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      have h : off i (u k) = √2 • ((√2)⁻¹ • off i (u k)) := by
        rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (i, k), rfl⟩))

lemma sum_unitBasis (u : OrthonormalBasis (Fin 8) ℝ Oct) {M : Type*} [AddCommGroup M]
    [Module ℝ M] (B : Albert →ₗ[ℝ] Albert →ₗ[ℝ] M) :
    ∑ i, B (unitBasis u i) (unitBasis u i) =
      ∑ i, B (E i) (E i) + (2⁻¹ : ℝ) • ∑ i, ∑ k, B (off i (u k)) (off i (u k)) := by
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (2⁻¹ : ℝ) := by rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [unitBasis, OrthonormalBasis.coe_mk, Sum.elim_inl, Sum.elim_inr, map_smul,
    LinearMap.smul_apply, smul_smul, h2, Finset.smul_sum]

/-- The trace of an endomorphism in the basis of matrix units. -/
lemma trace_eq (u : OrthonormalBasis (Fin 8) ℝ Oct) (f : Module.End ℝ Albert) :
    trace ℝ Albert f = ∑ i, inner ℝ (E i) (f (E i)) +
      2⁻¹ * ∑ i, ∑ k, inner ℝ (off i (u k)) (f (off i (u k))) := by
  rw [LinearMap.trace_eq_sum_inner f (unitBasis u)]
  exact sum_unitBasis u ((innerₗ Albert).compl₂ f)

end Albert

namespace Oct

/-- An orthonormal basis of the octonions. -/
def stdBasis : OrthonormalBasis (Fin 8) ℝ Oct :=
  (stdOrthonormalBasis ℝ Oct).reindex (finCongr finrank_eq)

end Oct

namespace Albert

theorem finrank_eq : Module.finrank ℝ Albert = 27 := by
  rw [Module.finrank_eq_card_basis (unitBasis Oct.stdBasis).toBasis]; rfl

/-- `tr L_x = 9 tr x`. -/
theorem trace_L (x : Albert) : trace ℝ Albert (L x) = 9 * tr x := by
  have h1 : ∀ i, (inner ℝ (E i) (x * E i) : ℝ) = x.d i := fun i => by
    rw [inner_E_left, mul_d]; simp
  have h2 : ∀ i, ∀ v : Oct, (inner ℝ (off i v) (x * off i v) : ℝ) =
      (x.d (i + 1) + x.d (i + 2)) * inner ℝ v v := fun i v => by
    rw [← inner_mul, mul_comm, inner_mul, off_mul_off_self, real_inner_comm, inner_smul_left,
      inner_add_left, inner_E_left, inner_E_left, RCLike.conj_to_real, mul_comm]
  have h3 : ∀ k, (inner ℝ (Oct.stdBasis k) (Oct.stdBasis k) : ℝ) = 1 := fun k =>
    inner_self_eq_one Oct.stdBasis k
  rw [trace_eq Oct.stdBasis]
  simp only [L_apply, h1, h2, h3, tr_apply, Fin.sum_univ_three, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp only [Fin.isValue, zero_add, show (1 + 1 : Fin 3) = 2 from rfl,
    show (1 + 2 : Fin 3) = 0 from rfl, show (2 + 1 : Fin 3) = 0 from rfl,
    show (2 + 2 : Fin 3) = 1 from rfl]
  push_cast
  ring

end Albert

/-! ### Sums over an orthonormal basis -/

section Basis

variable {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ Albert)

open Albert

/-- `∑ eᵢ ∘ eᵢ = 9` over an orthonormal basis of the Albert algebra. -/
theorem sum_mul_self : ∑ i, e i * e i = (9 : ℝ) • (1 : Albert) := by
  refine ext_inner_right ℝ fun y => ?_
  rw [sum_inner, inner_smul_left, inner_one, RCLike.conj_to_real, ← trace_L,
    LinearMap.trace_eq_sum_inner _ e]
  exact Finset.sum_congr rfl fun i _ => by rw [inner_mul, L_apply, mul_comm]

lemma sum_inner_smul (a : Albert) : ∑ i, (inner ℝ a (e i) : ℝ) • e i = a := by
  conv_rhs => rw [← e.sum_repr a]
  simp only [e.repr_apply_apply, real_inner_comm a]

lemma sum_tr_smul : ∑ i, tr (e i) • e i = 1 := by
  simp only [← inner_one, sum_inner_smul]

/-- `∑ eᵢ ∘ (eᵢ ∘ a) = 3 a + 2 tr a`, the contraction of the polarized cubic identity. -/
theorem sum_mul_mul (a : Albert) :
    ∑ i, e i * (e i * a) = (3 : ℝ) • a + (2 * tr a) • (1 : Albert) := by
  have h : ∀ i, (2 : ℝ) • (e i * (e i * a)) = tr a • (e i * e i) + (2 : ℝ) • (tr (e i) • e i * a)
      - tr a • tr (e i) • e i + (inner ℝ a (e i) : ℝ) • e i
      - (2⁻¹ * (inner ℝ (1 : Albert) (e i) * inner ℝ (1 : Albert) (e i))) • a
      + (2⁻¹ : ℝ) • a - a * (e i * e i)
      + (inner ℝ a (e i * e i) - 2⁻¹ * (tr a + 2 * (inner ℝ (1 : Albert) (e i) * inner ℝ a (e i)))
        + 2⁻¹ * (tr a * (inner ℝ (1 : Albert) (e i) * inner ℝ (1 : Albert) (e i)))) •
          (1 : Albert) := fun i => by
    have h1 := cubic_polar a (e i) (e i)
    have h2 : (inner ℝ (e i) (e i) : ℝ) = 1 := inner_self_eq_one e i
    rw [mul_comm a (e i), h2, real_inner_comm a (e i)] at h1
    rw [inner_one, smul_mul_assoc]
    linear_combination (norm := module) h1
  have hs : ∀ x y : Albert, ∑ i, (inner ℝ x (e i) : ℝ) * inner ℝ y (e i) = inner ℝ x y :=
    fun x y => by
      rw [← e.sum_inner_mul_inner x y]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm y]
  have h0 : (2 : ℝ) • ∑ i, e i * (e i * a) =
      (2 : ℝ) • ((3 : ℝ) • a + (2 * tr a) • (1 : Albert)) := by
    rw [Finset.smul_sum, Finset.sum_congr rfl fun i _ => h i]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul,
      ← Finset.mul_sum, ← Finset.sum_mul, sum_mul_self, sum_tr_smul, sum_inner_smul, hs,
      ← inner_sum]
    have hc : Fintype.card ι = 27 := by
      rw [← finrank_eq, Module.finrank_eq_card_basis e.toBasis]
    rw [inner_smul_right, inner_one, inner_one, real_inner_comm 1 a, inner_one, tr_one,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, hc, one_mul, mul_smul_comm, mul_one]
    module
  exact smul_right_injective Albert (two_ne_zero (α := ℝ)) h0

/-- `tr (L_x L_y) = 3 T(x, y) + 2 tr x tr y`. -/
theorem trace_L_mul_L (x y : Albert) :
    trace ℝ Albert (L x * L y) = 3 * inner ℝ x y + 2 * (tr x * tr y) := by
  let e := unitBasis Oct.stdBasis
  rw [LinearMap.trace_eq_sum_inner _ e]
  have h : ∀ i, (inner ℝ (e i) ((L x * L y) (e i)) : ℝ) = inner ℝ x (e i * (e i * y)) := fun i => by
    rw [Module.End.mul_apply, L_apply, L_apply, ← inner_mul, mul_comm x, inner_mul, mul_comm y]
  rw [Finset.sum_congr rfl fun i _ => h i, ← inner_sum, sum_mul_mul, inner_add_right,
    inner_smul_right, inner_smul_right, real_inner_comm, real_inner_comm 1 x, inner_one]
  ring

end Basis

end

end WeightFourDatum
