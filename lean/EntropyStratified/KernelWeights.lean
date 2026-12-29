/-
"Entropy-Stratified Filesystem Reconstruction", Section 4.3: Proposition 4.5, the kernel update
shortens no distance, and the numerical example before it.

The kernel `K` (the paper writes `Σ`) is a positive definite matrix, and it gives `ℝⁿ` the metric
`d_K(x, y) = √((x - y)ᵀ K⁻¹ (x - y))`. `KernelSpace` is `ℝⁿ` with this metric. The weights, the
propagation matrix and the number `r₀` of Theorem 4.4 are defined for the feature vectors in any
metric space, so they are used here for the same feature vectors in two metric spaces, that of `K`
and that of the new kernel `K' = K - η u uᵀ`.

By formula (8) no distance is smaller for `K'` than for `K`. So no weight `exp(-λ d)` is larger, no
row sum is larger, and the bounds of Theorem 4.4 for `K'` are at most those with the `r₀` of `K`.
-/
import EntropyStratified.Correction

namespace EntropyStratified

open Finset Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The metric of a kernel -/

/-- The distance (7) of the kernel `K`: `d_K(x, y) = √((x - y)ᵀ K⁻¹ (x - y))`. -/
noncomputable def kernelDist (K : Matrix n n ℝ) (x y : n → ℝ) : ℝ :=
  √((x - y) ⬝ᵥ K⁻¹ *ᵥ (x - y))

/-- `ℝⁿ` with the metric `d_K` of a positive definite kernel `K`. -/
def KernelSpace {K : Matrix n n ℝ} (_ : K.PosDef) : Type _ := n → ℝ

/-- The square of the distance is the quadratic form of the inverse kernel, as in (7). -/
theorem kernelDist_sq {K : Matrix n n ℝ} (hK : K.PosDef) (x y : n → ℝ) :
    kernelDist K x y ^ 2 = (x - y) ⬝ᵥ K⁻¹ *ᵥ (x - y) := by
  refine Real.sq_sqrt ?_
  simpa using hK.inv.posSemidef.dotProduct_mulVec_nonneg (x - y)

lemma kernelDist_comm (K : Matrix n n ℝ) (x y : n → ℝ) : kernelDist K x y = kernelDist K y x := by
  rw [kernelDist, kernelDist, ← neg_sub y x, mulVec_neg, neg_dotProduct_neg]

/-- The triangle inequality, from the Cauchy-Schwarz inequality for the form of `K⁻¹`. -/
lemma kernelDist_triangle {K : Matrix n n ℝ} (hK : K.PosDef) (x y z : n → ℝ) :
    kernelDist K x z ≤ kernelDist K x y + kernelDist K y z := by
  have h1 := kernelDist_sq hK x y
  have h2 := kernelDist_sq hK y z
  have h3 := kernelDist_sq hK x z
  have hx : 0 ≤ kernelDist K x y := Real.sqrt_nonneg _
  have hy : 0 ≤ kernelDist K y z := Real.sqrt_nonneg _
  rw [← sub_add_sub_cancel x y z] at h3
  set a := x - y
  set b := y - z
  have cs := sq_dotProduct_le hK.inv (K⁻¹ *ᵥ a) b
  rw [nonsing_inv_nonsing_inv K ((isUnit_iff_isUnit_det K).1 hK.isUnit), mulVec_inv hK,
    dotProduct_comm _ a, ← h1, ← h2, dotProduct_comm _ b] at cs
  have h4 : b ⬝ᵥ K⁻¹ *ᵥ a ≤ kernelDist K x y * kernelDist K y z :=
    le_of_sq_le_sq (cs.trans_eq (mul_pow _ _ 2).symm) (mul_nonneg hx hy)
  have h5 : a ⬝ᵥ K⁻¹ *ᵥ b = b ⬝ᵥ K⁻¹ *ᵥ a := dotProduct_mulVec_comm hK.inv a b
  refine le_of_sq_le_sq ?_ (add_nonneg hx hy)
  rw [h3, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, h5, ← h1, ← h2]
  linarith

lemma eq_of_kernelDist_eq_zero {K : Matrix n n ℝ} (hK : K.PosDef) {x y : n → ℝ}
    (h : kernelDist K x y = 0) : x = y := by
  by_contra hne
  have h1 := dotProduct_mulVec_self_pos hK.inv (sub_ne_zero.2 hne)
  rw [← kernelDist_sq hK, h] at h1
  norm_num at h1

/-- `d_K` is a metric, because `K⁻¹` is positive definite. -/
noncomputable instance {K : Matrix n n ℝ} (hK : K.PosDef) : MetricSpace (KernelSpace hK) where
  dist := kernelDist K
  dist_self (x : n → ℝ) := by simp [kernelDist]
  dist_comm := kernelDist_comm K
  dist_triangle := kernelDist_triangle hK
  eq_of_dist_eq_zero := eq_of_kernelDist_eq_zero hK

/-- The distance of `KernelSpace` is `d_K`. -/
theorem dist_kernelSpace {K : Matrix n n ℝ} (hK : K.PosDef) (x y : KernelSpace hK) :
    dist x y = kernelDist K x y := rfl

/-- The weight of Definition 4.3 for the metric `d_K` is `exp(-λ d_K(φ_j, φ_k))`. -/
theorem weight_kernelSpace {ι : Type*} {K : Matrix n n ℝ} (hK : K.PosDef) (φ : ι → n → ℝ)
    (lam : ℝ) (j k : ι) :
    weight (E := KernelSpace hK) φ lam j k = Real.exp (-(lam * kernelDist K (φ j) (φ k))) := rfl

/-! ### Proposition 4.5 -/

variable {K : Matrix n n ℝ} {u : n → ℝ} {η : ℝ}

/-- For `u ≠ 0` and `η < 1 / (uᵀ K⁻¹ u)` the new kernel `K' = K - η u uᵀ` is positive definite. -/
theorem kernelUpdate_posDef (hK : K.PosDef) (hu : u ≠ 0) (hη : η < 1 / (u ⬝ᵥ K⁻¹ *ᵥ u)) :
    (kernelUpdate K u η).PosDef :=
  (posDef_update_iff hK hu η).2 hη

/-- **Proposition 4.5**, the first statement: for `u ≠ 0` and `0 < η < 1 / (uᵀ K⁻¹ u)` the new
kernel `K' = K - η u uᵀ` is positive definite, and formula (8) holds: the squared distance grows by
`η (uᵀ K⁻¹ (x - y))² / (1 - η uᵀ K⁻¹ u)`, which is not negative. So no distance gets smaller. -/
theorem kernelDist_kernelUpdate (hK : K.PosDef) (hu : u ≠ 0) (h0 : 0 < η)
    (hη : η < 1 / (u ⬝ᵥ K⁻¹ *ᵥ u)) :
    (kernelUpdate K u η).PosDef ∧ ∀ x y : n → ℝ,
      kernelDist (kernelUpdate K u η) x y ^ 2 = kernelDist K x y ^ 2 +
          η * (u ⬝ᵥ K⁻¹ *ᵥ (x - y)) ^ 2 / (1 - η * (u ⬝ᵥ K⁻¹ *ᵥ u)) ∧
        kernelDist K x y ^ 2 ≤ kernelDist (kernelUpdate K u η) x y ^ 2 ∧
        kernelDist K x y ≤ kernelDist (kernelUpdate K u η) x y := by
  refine ⟨kernelUpdate_posDef hK hu hη, fun x y => ?_⟩
  have h1 : η * (u ⬝ᵥ K⁻¹ *ᵥ u) < 1 := (lt_div_iff₀ (inv_form_pos hK hu)).1 hη
  have e : kernelDist (kernelUpdate K u η) x y ^ 2 = kernelDist K x y ^ 2 +
      η * (u ⬝ᵥ K⁻¹ *ᵥ (x - y)) ^ 2 / (1 - η * (u ⬝ᵥ K⁻¹ *ᵥ u)) := by
    rw [kernelDist_sq hK, kernelDist_sq (kernelUpdate_posDef hK hu hη),
      kernelUpdate_inv_form hK h1]
    ring
  have h2 : kernelDist K x y ^ 2 ≤ kernelDist (kernelUpdate K u η) x y ^ 2 := by
    rw [e]
    have : 0 < 1 - η * (u ⬝ᵥ K⁻¹ *ᵥ u) := by linarith
    have : 0 ≤ η * (u ⬝ᵥ K⁻¹ *ᵥ (x - y)) ^ 2 / (1 - η * (u ⬝ᵥ K⁻¹ *ᵥ u)) := by positivity
    linarith
  exact ⟨e, h2, le_of_sq_le_sq h2 (Real.sqrt_nonneg _)⟩

section weights
variable {ι : Type*} (φ : ι → n → ℝ)

/-- **Proposition 4.5**, the second statement: for fixed `λ ≥ 0` no weight
`w_jk = exp(-λ d(φ_j, φ_k))` gets larger when the kernel is updated. -/
theorem weight_kernelUpdate_le (hK : K.PosDef) (hu : u ≠ 0) (h0 : 0 < η)
    (hη : η < 1 / (u ⬝ᵥ K⁻¹ *ᵥ u)) {lam : ℝ} (hlam : 0 ≤ lam) (j k : ι) :
    weight (E := KernelSpace (kernelUpdate_posDef hK hu hη)) φ lam j k ≤
      weight (E := KernelSpace hK) φ lam j k :=
  Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_left ((kernelDist_kernelUpdate hK hu h0 hη).2 _ _).2.2 hlam))

variable [Fintype ι] [DecidableEq ι]

/-- The largest row sum `r₀` of Theorem 4.4 is no larger for the new kernel than for the old one. -/
theorem rowBound_kernelUpdate_le (hK : K.PosDef) (hu : u ≠ 0) (h0 : 0 < η)
    (hη : η < 1 / (u ⬝ᵥ K⁻¹ *ᵥ u)) {lam : ℝ} (hlam : 0 ≤ lam) :
    rowBound (E := KernelSpace (kernelUpdate_posDef hK hu hη)) φ lam ≤
      rowBound (E := KernelSpace hK) φ lam :=
  Real.iSup_le (fun j => (sum_le_sum fun k _ =>
    weight_kernelUpdate_le φ hK hu h0 hη hlam j k).trans
      (rowSum_le_rowBound (E := KernelSpace hK) φ lam j))
    (rowBound_nonneg (E := KernelSpace hK) φ lam)

/-- **Proposition 4.5**, the last statement: the bounds of Theorem 4.4 hold for the metric of the
new kernel with the number `r₀ < 1` of the old kernel. Here `P'_t` is the propagation matrix for the
new kernel and `λ_t = λ₀ / κ_t²`.
* (a) `ρ(P'_t) ≤ r₀^{1/κ_t²} ≤ r₀ < 1`.
* (b) One answer, about component `k`, changes the distributions `q j` of the other components by at
  most `r₀^{1/κ_t²}` in total variation distance, summed over the components. The weights are those
  of the new kernel. The set `A j` contains the paths of component `j` that are consistent with the
  answer.
* (c) If the errors satisfy `e_{t+1} ≤ P'_t e_t` entrywise, then
  `‖e_T‖ ≤ r₀^{∑_{t<T} 1/κ_t²} ‖e₀‖ ≤ r₀^T ‖e₀‖` in the maximum norm. -/
theorem stability_kernelUpdate (hK : K.PosDef) (hu : u ≠ 0) (h0 : 0 < η)
    (hη : η < 1 / (u ⬝ᵥ K⁻¹ *ᵥ u)) {lam₀ r₀ : ℝ} (hlam : 0 ≤ lam₀)
    (hr₀ : r₀ = rowBound (E := KernelSpace hK) φ lam₀) (hr : r₀ < 1)
    {κ : ℕ → ℝ} (hκ : ∀ t, 0 < κ t) (hκ1 : ∀ t, κ t ≤ 1) :
    (∀ t, spectralRadius ℂ ((propagation (E := KernelSpace (kernelUpdate_posDef hK hu hη)) φ
          (bandwidth lam₀ (κ t))).map Complex.ofReal) ≤ ENNReal.ofReal (r₀ ^ (1 / κ t ^ 2)) ∧
        r₀ ^ (1 / κ t ^ 2) ≤ r₀ ∧ r₀ < 1) ∧
      (∀ (Path : Type*) [Fintype Path] [DecidableEq Path] (q : ι → Path → ℝ), (∀ j, IsDist (q j)) →
        ∀ (k : ι) (A : ι → Finset Path) (t : ℕ),
          ∑ j with j ≠ k, tv (update (weight (E := KernelSpace (kernelUpdate_posDef hK hu hη)) φ
            (bandwidth lam₀ (κ t)) j k) (q j) (A j)) (q j) ≤ r₀ ^ (1 / κ t ^ 2)) ∧
      ∀ e : ℕ → ι → ℝ, (∀ t j, 0 ≤ e t j) →
        (∀ t j, e (t + 1) j ≤ (propagation (E := KernelSpace (kernelUpdate_posDef hK hu hη)) φ
          (bandwidth lam₀ (κ t)) *ᵥ e t) j) →
        ∀ T, ‖e T‖ ≤ r₀ ^ (∑ t ∈ range T, 1 / κ t ^ 2) * ‖e 0‖ ∧
          r₀ ^ (∑ t ∈ range T, 1 / κ t ^ 2) * ‖e 0‖ ≤ r₀ ^ T * ‖e 0‖ := by
  have hr₀0 : 0 ≤ r₀ := hr₀ ▸ rowBound_nonneg (E := KernelSpace hK) φ lam₀
  set hK' := kernelUpdate_posDef hK hu hη
  have hle : rowBound (E := KernelSpace hK') φ lam₀ ≤ r₀ :=
    hr₀ ▸ rowBound_kernelUpdate_le φ hK hu h0 hη hlam
  have h0' := rowBound_nonneg (E := KernelSpace hK') φ lam₀
  have hpow : ∀ s : ℝ, 0 ≤ s → rowBound (E := KernelSpace hK') φ lam₀ ^ s ≤ r₀ ^ s :=
    fun s hs => Real.rpow_le_rpow h0' hle hs
  have hs : ∀ t, 0 ≤ 1 / κ t ^ 2 := fun t => by have := hκ t; positivity
  refine ⟨fun t => ⟨?_, ?_, hr⟩, fun Path _ _ q hq k A t => ?_, fun e he hstep T => ⟨?_, ?_⟩⟩
  · exact (spectralRadius_propagation_le (E := KernelSpace hK') (hle.trans_lt hr) (hκ t)
      (hκ1 t)).1.trans (ENNReal.ofReal_le_ofReal (hpow _ (hs t)))
  · subst hr₀
    exact rowBound_rpow_le (E := KernelSpace hK) hr (hκ t) (hκ1 t)
  · exact (total_change_le (E := KernelSpace hK') φ lam₀ (hκ t) (hκ1 t) hq k A).trans
      (hpow _ (hs t))
  · exact (norm_contraction (E := KernelSpace hK') (hle.trans_lt hr) hκ hκ1 he hstep T).1.trans
      (mul_le_mul_of_nonneg_right (hpow _ (sum_nonneg fun t _ => hs t)) (norm_nonneg _))
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge' hr₀0 hr.le (Nat.cast_nonneg T) ?_
    calc (T : ℝ) = ∑ t ∈ range T, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun t _ => one_le_exponent (hκ t) (hκ1 t)

end weights

/-! ### The example before Proposition 4.5 -/

/-- The example before Proposition 4.5: `K = I`, `u = (2, 0)` and `η = 0.1`, which is below the
limit `1/4`. The new kernel has the diagonal entries `0.6` and `1`. The distance along `u` grows
from `2` to `2/√0.6`, which is `2.58` to two decimals, and the distance along `(0, 2)` stays `2`. -/
theorem kernelUpdate_example (x : Fin 2 → ℝ) :
    1 / (![2, 0] ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *ᵥ ![2, 0]) = (1 / 4 : ℝ) ∧
    kernelUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) ![2, 0] 0.1 = diagonal ![0.6, 1] ∧
    kernelDist 1 (x + ![2, 0]) x = 2 ∧
    kernelDist (kernelUpdate 1 ![2, 0] 0.1) (x + ![2, 0]) x = 2 / √0.6 ∧
    |2 / √0.6 - 2.58| < (0.005 : ℝ) ∧
    kernelDist 1 (x + ![0, 2]) x = 2 ∧
    kernelDist (kernelUpdate 1 ![2, 0] 0.1) (x + ![0, 2]) x = 2 := by
  have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by simp)
  have e : kernelUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) ![2, 0] 0.1 = diagonal ![0.6, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [kernelUpdate, vecMulVec_apply]
  have ei : (diagonal ![0.6, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = diagonal ![1 / 0.6, 1] := by
    refine inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num
  have hs : 0 < √(0.6 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  refine ⟨?_, e, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [dotProduct, Fin.sum_univ_two]
  · rw [kernelDist, add_sub_cancel_left, ← h4]
    norm_num [dotProduct, Fin.sum_univ_two]
  · have : (2 : ℝ) / √0.6 = √(4 / 0.6) := by rw [Real.sqrt_div (by norm_num), h4]
    rw [e, kernelDist, ei, add_sub_cancel_left, this]
    congr 1
    norm_num [dotProduct, mulVec_diagonal, Fin.sum_univ_two]
  · have h1 : (0.7745 : ℝ) < √0.6 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h2 : √(0.6 : ℝ) < 0.7747 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hs]; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hs]; linarith
  · rw [kernelDist, add_sub_cancel_left, ← h4]
    norm_num [dotProduct, Fin.sum_univ_two]
  · rw [e, kernelDist, ei, add_sub_cancel_left, ← h4]
    norm_num [dotProduct, mulVec_diagonal, Fin.sum_univ_two]

end EntropyStratified
