/-
"How many points can a rotation separate?", the facts on the Hankel determinants
`D_j(μ) = det (∫ x^{l+l'} dμ)` that the paper quotes before Lemma 6.3: `κ_m = D_m / D_{m-1}` and
Heine's formula, equation (5). The proof of Lemma 6.3 in `Narrow.lean` does not use them.
-/
import RotationSeparation.Extremal
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Pi

namespace RotationSeparation

open MeasureTheory Polynomial Finset

variable {μ : Measure ℝ} {m : ℕ}

/-- The Hankel determinant with `n` rows; the paper's `D_j(μ)` is `hankel μ (j + 1)`. -/
noncomputable def hankel (μ : Measure ℝ) (n : ℕ) : ℝ :=
  (Matrix.of fun l l' : Fin n => ∫ x, x ^ ((l : ℕ) + l') ∂μ).det

/-- A monic polynomial of degree `m` with the least mean square is orthogonal to the polynomials of
lower degree. -/
lemma orthogonal_of_min [IsFiniteMeasure μ] (h : OnUnit μ) {q : ℝ[X]} (hq : q.Monic)
    (hm : q.natDegree = m) (hk : kappa m μ = ∫ x, q.eval x ^ 2 ∂μ) {p : ℝ[X]}
    (hp : p.degree < q.degree) : ∫ x, q.eval x * p.eval x ∂μ = 0 := by
  have h1 : ∀ s : ℝ, 0 ≤ (∫ x, p.eval x ^ 2 ∂μ) * (s * s) + 2 * (∫ x, q.eval x * p.eval x ∂μ) * s
      + 0 := fun s => by
    have hd : (C s * p).degree < q.degree := by
      refine lt_of_le_of_lt ?_ hp
      rw [← smul_eq_C_mul]; exact degree_smul_le s p
    have hle := kappa_le (μ := μ) (m := m) (hq.add_of_left hd)
      (by rw [← hm]; exact natDegree_add_eq_left_of_degree_lt hd)
    have e : ∀ x, (q + C s * p).eval x ^ 2 = q.eval x ^ 2 + (s * s * p.eval x ^ 2 +
        2 * s * (q.eval x * p.eval x)) := fun x => by
      rw [eval_add, eval_mul, eval_C]; ring
    simp only [e] at hle
    rw [integral_add (h.integrable (by fun_prop)) (h.integrable (by fun_prop)),
      integral_add (h.integrable (by fun_prop)) (h.integrable (by fun_prop)),
      integral_const_mul, integral_const_mul, ← hk] at hle
    linarith
  have h2 := discrim_le_zero h1
  rw [discrim] at h2
  nlinarith [sq_nonneg (∫ x, q.eval x * p.eval x ∂μ)]

/-- `D_m(μ) = κ_m(μ) D_{m-1}(μ)`. -/
theorem hankel_succ [IsFiniteMeasure μ] (h : OnUnit μ) (m : ℕ) :
    hankel μ (m + 1) = kappa m μ * hankel μ m := by
  obtain ⟨q, hq, hm, hk⟩ := exists_isMin_kappa h m
  set M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun l l' => ∫ x, x ^ ((l : ℕ) + l') ∂μ with hM
  have hsum : ∀ x, q.eval x = ∑ i : Fin (m + 1), q.coeff i * x ^ (i : ℕ) := fun x => by
    rw [eval_eq_sum_range, hm, Finset.sum_range]
  have hcol : ∀ l : Fin (m + 1), ∑ i : Fin (m + 1), q.coeff i • M l i =
      ∫ x, q.eval x * x ^ (l : ℕ) ∂μ := fun l => by
    simp only [hsum, sum_mul]
    rw [integral_finsetSum _ fun i _ => h.integrable (by fun_prop)]
    refine sum_congr rfl fun i _ => ?_
    rw [hM, Matrix.of_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [pow_add]; ring
  have hlast : q.coeff m = 1 := by rw [← hm]; exact hq
  have h0 : ∀ i : Fin m, ∫ x, q.eval x * x ^ (i : ℕ) ∂μ = 0 := fun i => by
    have := orthogonal_of_min h hq hm hk (p := X ^ (i : ℕ)) (by
      rw [degree_X_pow, degree_eq_natDegree hq.ne_zero, hm]; exact_mod_cast i.2)
    simpa using this
  have h1 : ∫ x, q.eval x * x ^ m ∂μ = kappa m μ := by
    have hd : (q - X ^ m).degree < q.degree := by
      refine degree_sub_lt_left ?_ hq.ne_zero ?_
      · rw [degree_X_pow, degree_eq_natDegree hq.ne_zero, hm]
      · rw [hq.leadingCoeff, (monic_X_pow m).leadingCoeff]
    have h2 := orthogonal_of_min h hq hm hk hd
    have e : ∀ x, q.eval x * (q - X ^ m).eval x = q.eval x ^ 2 - q.eval x * x ^ m := fun x => by
      rw [eval_sub, eval_pow, eval_X]; ring
    simp only [e] at h2
    rw [integral_sub (h.integrable (by fun_prop)) (h.integrable (by fun_prop)), ← hk] at h2
    linarith
  have h3 := M.det_updateCol_sum (Fin.last m) fun i => q.coeff i
  simp only [hcol, Fin.val_last, hlast, one_smul] at h3
  change M.det = _
  rw [← h3, Matrix.det_succ_column _ (Fin.last m), Fin.sum_univ_castSucc, sum_eq_zero, zero_add]
  · rw [Matrix.updateCol_self, Fin.val_last, h1, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    congr 2
    refine Matrix.ext fun i j => ?_
    rw [Matrix.submatrix_apply, Fin.succAbove_last]
    exact Matrix.updateCol_ne (Fin.castSucc_lt_last j).ne
  · intro i _
    rw [Matrix.updateCol_self, Fin.val_castSucc, h0, mul_zero, zero_mul]

/-- `κ_m(μ) > 0` if `μ` is not carried by `m` points. -/
lemma kappa_pos [IsFiniteMeasure μ] (h : OnUnit μ)
    (hS : ∀ S : Finset ℝ, #S ≤ m → μ (S : Set ℝ)ᶜ ≠ 0) : 0 < kappa m μ := by
  obtain ⟨q, hq, hm, hk⟩ := exists_isMin_kappa h m
  refine lt_of_le_of_ne (kappa_nonneg m μ) fun h0 => ?_
  rw [hk] at h0
  have h1 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (q.eval x))
    (h.integrable (by fun_prop))).1 h0.symm
  refine hS q.roots.toFinset ((Multiset.toFinset_card_le _).trans (hm ▸ q.card_roots')) ?_
  refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h1)
  intro hx0
  refine hx ?_
  have h2 : q.eval x = 0 := by simpa using hx0
  exact Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((mem_roots hq.ne_zero).2 h2))

/-- `D_{m-1}(μ) > 0` if `μ` has at least `m` support points, that is, if it is not carried by fewer
than `m` points. -/
theorem hankel_pos [IsFiniteMeasure μ] (h : OnUnit μ) :
    ∀ m : ℕ, (∀ S : Finset ℝ, #S < m → μ (S : Set ℝ)ᶜ ≠ 0) → 0 < hankel μ m
  | 0, _ => by rw [hankel, Matrix.det_isEmpty]; exact one_pos
  | m + 1, hS => by
    rw [hankel_succ h]
    exact mul_pos (kappa_pos h fun S hS' => hS S (Nat.lt_succ_of_le hS'))
      (hankel_pos h m fun S hS' => hS S (hS'.trans (Nat.lt_succ_self m)))

/-- `κ_m(μ) = D_m(μ) / D_{m-1}(μ)` if `μ` has at least `m` support points. -/
theorem kappa_eq_hankel_div [IsFiniteMeasure μ] (h : OnUnit μ)
    (hS : ∀ S : Finset ℝ, #S < m → μ (S : Set ℝ)ᶜ ≠ 0) :
    kappa m μ = hankel μ (m + 1) / hankel μ m := by
  rw [hankel_succ h, mul_div_cancel_right₀ _ (hankel_pos h m hS).ne']

/-- **Equation (5), Heine's formula**:
`D_j(μ) = 1/(j+1)! ∫ ∏_{l < l'} (x_l - x_{l'})² dμ(x_0) ⋯ dμ(x_j)`, here with `n = j + 1`. -/
theorem heine [IsFiniteMeasure μ] (h : OnUnit μ) (n : ℕ) : hankel μ n =
    1 / (n.factorial : ℝ) * ∫ x : Fin n → ℝ, ∏ l, ∏ l' ∈ Ioi l, (x l - x l') ^ 2
      ∂(Measure.pi fun _ => μ) := by
  set P : Measure (Fin n → ℝ) := Measure.pi fun _ => μ with hP
  have hint : ∀ e : Fin n → ℕ, Integrable (fun x : Fin n → ℝ => ∏ i, x i ^ e i) P := fun e =>
    Integrable.fintype_prod_dep (f := fun i y => y ^ e i) fun i => h.integrable (by fun_prop)
  set V : (Fin n → ℝ) → ℝ := fun x => (Matrix.vandermonde x).det with hV
  have hsq : ∀ x : Fin n → ℝ, ∏ l, ∏ l' ∈ Ioi l, (x l - x l') ^ 2 = V x ^ 2 := fun x => by
    rw [hV]
    simp only [Matrix.det_vandermonde, ← prod_pow]
    exact prod_congr rfl fun l _ => prod_congr rfl fun l' _ => by ring
  let G : (Fin n → ℝ) → ℝ := fun x => (∏ i, x i ^ (i : ℕ)) * V x
  -- the square is a sum over the permutations of the variables
  have h1 : ∀ x : Fin n → ℝ, V x ^ 2 = ∑ σ : Equiv.Perm (Fin n), G fun i => x (σ i) := fun x => by
    have e1 : V x = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i, x (σ i) ^ (i : ℕ) := by
      rw [hV]; simp only [Matrix.det_apply', Matrix.vandermonde_apply]
    rw [sq]
    nth_rw 1 [e1]
    rw [sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    have e2 : V (fun i => x (σ i)) = Equiv.Perm.sign σ * V x :=
      Matrix.det_permute σ (Matrix.vandermonde x)
    change _ = (∏ i, x (σ i) ^ (i : ℕ)) * V fun i => x (σ i)
    rw [e2]; ring
  -- `G` as a sum of products
  have h2 : ∀ x, G x = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
      ∏ i, x i ^ ((i : ℕ) + σ i) := fun x => by
    change (∏ i, x i ^ (i : ℕ)) * V x = _
    have e1 : V x = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i, x i ^ (σ i : ℕ) := by
      rw [hV]
      change (Matrix.vandermonde x).det = _
      rw [← Matrix.det_transpose, Matrix.det_apply']; rfl
    rw [e1, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [prod_congr rfl fun i _ => pow_add (x i) i (σ i), prod_mul_distrib]; ring
  have hGi : Integrable G P := by
    rw [funext h2]
    exact integrable_finsetSum _ fun σ _ => (hint fun i => i + σ i).const_mul _
  have h3 : ∫ x, G x ∂P = hankel μ n := by
    simp only [h2]
    rw [integral_finsetSum _ fun σ _ => (hint fun i => i + σ i).const_mul _, hankel,
      ← Matrix.det_transpose, Matrix.det_apply']
    refine sum_congr rfl fun σ _ => ?_
    rw [integral_const_mul, hP,
      integral_fintype_prod_eq_prod (f := fun (i : Fin n) (y : ℝ) => y ^ ((i : ℕ) + σ i))]
    rfl
  have hmp : ∀ σ : Equiv.Perm (Fin n), Integrable (fun x : Fin n → ℝ => G fun i => x (σ i)) P ∧
      ∫ x, G (fun i => x (σ i)) ∂P = ∫ x, G x ∂P := fun σ => by
    have h4 := measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ.symm
    have h5 : ∀ x : Fin n → ℝ, MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm x =
        fun i => x (σ i) := fun x => funext fun i => by
      have := Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℝ) σ.symm x (σ i)
      rwa [σ.symm_apply_apply] at this
    constructor
    · have := (h4.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hGi
      simpa only [Function.comp_def, h5] using this
    · have := h4.integral_comp' G
      simpa only [h5] using this
  simp only [hsq, h1]
  rw [integral_finsetSum _ fun σ _ => (hmp σ).1, sum_congr rfl fun σ _ => (hmp σ).2, h3, sum_const,
    card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    one_div_mul_cancel (by exact_mod_cast n.factorial_ne_zero), one_mul]

end RotationSeparation
