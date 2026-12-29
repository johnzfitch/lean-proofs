/-
Determinants of the eigenfunctions of a strictly totally positive kernel, and the determinant
formula for the Eichler kernel.

With suitable signs of the eigenfunctions all determinants `det[ψ_i(t_j)]`, `0 ≤ i, j < n`, with
increasing points `t_j` are positive (`exists_sign_det_pos`). "Every Context", Appendix C.1, quotes
this from the literature. The proof compares the iterated kernels, whose determinants are positive,
with their expansion in the eigenfunctions. The second part is the formula for
`det[(y_i + y'_j)^{-k}]` as an integral over `0 < s_1 < ⋯ < s_m` in the proof of Theorem 4.1 of
"Shadow Tokens: proofs", with the sign of `det[e^{-y_i s_l}]`.
-/
import EichlerKernel.Kernel
import Mathlib.LinearAlgebra.Vandermonde

namespace EichlerKernel

open MeasureTheory Filter Topology Function Finset
open scoped InnerProductSpace

/-! ### The determinants of the eigenfunctions -/

section

variable {μ : Measure ℝ} [SFinite μ] {a b : ℝ} {K : ℝ → ℝ → ℝ} {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 μ}

/-- The row `K(t, ·)` as an element of `L²`. -/
noncomputable def rowLp (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K)) (t : ℝ) :
    Lp ℝ 2 μ := (hμ.memLp (continuous_right hK t)).toLp (K t)

lemma pow_rowLp (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hs : ∀ t s, K t s = K s t) (s : ℝ) :
    ∀ m, (intOp μ K ^ m) (rowLp hμ hK s) =ᵐ[μ] fun r => iterK μ K m r s
  | 0 => by
    refine ((hμ.memLp (continuous_right hK s)).coeFn_toLp).trans ?_
    exact Eventually.of_forall fun r => hs s r
  | m + 1 => by
    rw [pow_succ', mul_apply_eq_comp]
    refine (intOp_ae (hμ.sqKer hK) _).trans (Eventually.of_forall fun r => ?_)
    exact integral_congr_mul (pow_rowLp hμ hK hs s m) (K r)

omit [SFinite μ] in
lemma inner_rowLp (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K)) (t : ℝ)
    (v : Lp ℝ 2 μ) : ⟪rowLp hμ hK t, v⟫_ℝ = ∫ r, K t r * v r ∂μ := by
  rw [real_inner_comm, inner_eq_integral, rowLp,
    integral_congr_mul (hμ.memLp (continuous_right hK t)).coeFn_toLp v]
  exact integral_congr_ae (Eventually.of_forall fun r => mul_comm _ _)

lemma iterK_eq_inner (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hs : ∀ t s, K t s = K s t) (m : ℕ) (t s : ℝ) :
    iterK μ K (m + 1) t s = ⟪rowLp hμ hK t, (intOp μ K ^ m) (rowLp hμ hK s)⟫_ℝ := by
  rw [inner_rowLp, integral_congr_mul (pow_rowLp hμ hK hs s m) (K t)]
  rfl

/-- On the complement of the first `n` eigenvectors the power `T^m` has norm at most `σ_n^m`. -/
lemma EigenSeq.norm_pow_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {σ : ℕ → ℝ} {ψ : ℕ → H} (h : EigenSeq T σ ψ) (hs : T.IsSymmetric) {n : ℕ}
    {u : H} (hu : ∀ i < n, ⟪ψ i, u⟫_ℝ = 0) :
    ∀ m, (∀ i < n, ⟪ψ i, (T ^ m) u⟫_ℝ = 0) ∧ ‖(T ^ m) u‖ ≤ σ n ^ m * ‖u‖
  | 0 => ⟨by simpa using hu, by simp⟩
  | m + 1 => by
    obtain ⟨h1, h2⟩ := h.norm_pow_le hs hu m
    rw [pow_succ', mul_apply_eq_comp]
    refine ⟨fun i hi => ?_, (h.norm_le n _ h1).trans ?_⟩
    · have := hs (ψ i) ((T ^ m) u)
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [← this, h.eig, real_inner_smul_left, h1 i hi, mul_zero]
    · rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (h.pos n).le

/-- The iterated kernel is its expansion in the first `n` eigenfunctions up to an error of the
order `σ_n^m`. -/
lemma exists_iterK_bound (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hs : ∀ t s, K t s = K s t) (he : EigenSeq (intOp μ K) σ ψ) (n : ℕ) (t s : ℝ) :
    ∃ C, ∀ m : ℕ, |iterK μ K (m + 1) t s - ∑ i ∈ range n, σ i ^ (m + 2) *
      (efun μ K (σ i) (ψ i) t * efun μ K (σ i) (ψ i) s)| ≤ C * σ n ^ m := by
  have hsym := intOp_isSymmetric (hμ.sqKer hK) hs
  have h1 : ∀ i t, ⟪ψ i, rowLp hμ hK t⟫_ℝ = σ i * efun μ K (σ i) (ψ i) t := by
    intro i t
    have := (he.pos i).ne'
    rw [real_inner_comm, inner_rowLp, efun]
    field_simp
  set u : Lp ℝ 2 μ := rowLp hμ hK s - ∑ i ∈ range n, ⟪ψ i, rowLp hμ hK s⟫_ℝ • ψ i with hu
  have h2 : ∀ i < n, ⟪ψ i, u⟫_ℝ = 0 := by
    intro i hi
    rw [hu, inner_sub_right, _root_.inner_sum, sum_eq_single i]
    · rw [real_inner_smul_right, he.inner_self, mul_one, sub_self]
    · intro j _ hj
      rw [real_inner_smul_right, he.inner_ne hj.symm, mul_zero]
    · intro h
      exact absurd (mem_range.2 hi) h
  have hpow : ∀ m i, (intOp μ K ^ m) (ψ i) = σ i ^ m • ψ i := by
    intro m i
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, he.eig, smul_smul, pow_succ]
  refine ⟨‖rowLp hμ hK t‖ * ‖u‖, fun m => ?_⟩
  have h3 : rowLp hμ hK s = u + ∑ i ∈ range n, ⟪ψ i, rowLp hμ hK s⟫_ℝ • ψ i := by
    rw [hu, sub_add_cancel]
  have h4 : iterK μ K (m + 1) t s - ∑ i ∈ range n, σ i ^ (m + 2) *
      (efun μ K (σ i) (ψ i) t * efun μ K (σ i) (ψ i) s) =
      ⟪rowLp hμ hK t, (intOp μ K ^ m) u⟫_ℝ := by
    rw [iterK_eq_inner hμ hK hs, h3, map_add, inner_add_right, map_sum, _root_.inner_sum,
      add_sub_assoc, sub_eq_zero.2, add_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, hpow, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (ψ i) (rowLp hμ hK t), h1, h1]
    ring
  rw [h4]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [mul_assoc, mul_comm ‖u‖]
  exact mul_le_mul_of_nonneg_left (he.norm_pow_le hsym h2 m).2 (norm_nonneg _)

/-- The determinant `det[ψ_i(t_j)]` of the first `n` eigenfunctions. -/
noncomputable def detPsi (μ : Measure ℝ) (K : ℝ → ℝ → ℝ) (σ : ℕ → ℝ) (ψ : ℕ → Lp ℝ 2 μ) {n : ℕ}
    (t : Fin n → ℝ) : ℝ :=
  (Matrix.of fun i j : Fin n => efun μ K (σ i) (ψ i) (t j)).det

/-- Two determinants of eigenfunctions with increasing points, both not zero, have the same
sign. -/
lemma detPsi_mul_pos (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hs : ∀ t s, K t s = K s t) (h : STP (Set.Icc a b) K) (he : EigenSeq (intOp μ K) σ ψ)
    (ha : StrictAnti σ) {n : ℕ} {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (hxS : ∀ i, x i ∈ Set.Icc a b) (hyS : ∀ i, y i ∈ Set.Icc a b) (hx0 : detPsi μ K σ ψ x ≠ 0)
    (hy0 : detPsi μ K σ ψ y ≠ 0) : 0 < detPsi μ K σ ψ x * detPsi μ K σ ψ y := by
  set X : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => efun μ K (σ i) (ψ i) (x j) with hX
  set Y : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => efun μ K (σ i) (ψ i) (y j) with hY
  change X.det ≠ 0 at hx0
  change Y.det ≠ 0 at hy0
  change 0 < X.det * Y.det
  have hXu : IsUnit X.det := isUnit_iff_ne_zero.2 hx0
  have hYu : IsUnit Y.det := isUnit_iff_ne_zero.2 hy0
  let A : ℕ → Matrix (Fin n) (Fin n) ℝ := fun m => kmat (iterK μ K (m + 1)) x y
  let D : ℕ → Matrix (Fin n) (Fin n) ℝ := fun m => Matrix.diagonal fun i => σ i ^ (m + 2)
  let D' : ℕ → Matrix (Fin n) (Fin n) ℝ := fun m => Matrix.diagonal fun i => (σ i ^ (m + 2))⁻¹
  let R : ℕ → Matrix (Fin n) (Fin n) ℝ := fun m => A m - X.transpose * D m * Y
  choose C hC using fun i j => exists_iterK_bound hμ hK hs he n (x i) (y j)
  have hR : ∀ m i j, |R m i j| ≤ C i j * σ n ^ m := by
    intro m i j
    refine le_trans (le_of_eq ?_) (hC i j m)
    congr 1
    simp only [R, A, D, Matrix.sub_apply, kmat, Matrix.of_apply, Matrix.mul_assoc]
    rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range (fun i => σ i ^ (m + 2) *
      (efun μ K (σ i) (ψ i) _ * efun μ K (σ i) (ψ i) _))]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    simp only [Matrix.diagonal_mul, Matrix.transpose_apply, hX, hY, Matrix.of_apply]
    ring
  have hDD : ∀ m, D' m * D m = 1 := by
    intro m
    simp only [D, D', Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (pow_pos (he.pos i) _).ne'
  have hlim : Tendsto (fun m => D' m * (X.transpose⁻¹ * A m * Y⁻¹)) atTop (𝓝 1) := by
    have h1 : ∀ m, D' m * (X.transpose⁻¹ * A m * Y⁻¹) =
        1 + D' m * (X.transpose⁻¹ * R m * Y⁻¹) := by
      intro m
      have h2 : X.transpose⁻¹ * A m * Y⁻¹ = D m + X.transpose⁻¹ * R m * Y⁻¹ := by
        have hXt : IsUnit X.transpose.det := by rwa [Matrix.det_transpose]
        have h3 : A m = X.transpose * D m * Y + R m := by simp only [R]; abel
        rw [h3, mul_add, add_mul]
        congr 1
        rw [mul_assoc X.transpose, Matrix.nonsing_inv_mul_cancel_left _ _ hXt,
          Matrix.mul_nonsing_inv_cancel_right _ _ hYu]
      rw [h2, mul_add, hDD]
    simp only [h1]
    rw [show (𝓝 (1 : Matrix (Fin n) (Fin n) ℝ)) = 𝓝 (1 + 0) by rw [add_zero]]
    refine tendsto_const_nhds.add ?_
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have h4 : ∀ m, (D' m * (X.transpose⁻¹ * R m * Y⁻¹)) i j =
        ∑ k, ∑ l, X.transpose⁻¹ i l * Y⁻¹ k j * ((σ i ^ (m + 2))⁻¹ * R m l k) := by
      intro m
      rw [Matrix.diagonal_mul, Matrix.mul_apply, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_apply, sum_mul, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      ring
    simp only [h4, Matrix.zero_apply]
    rw [show (0 : ℝ) = ∑ k : Fin n, ∑ l : Fin n, X.transpose⁻¹ i l * Y⁻¹ k j * 0 by simp]
    refine tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ =>
      Tendsto.const_mul _ ?_
    have hi := he.pos i
    have hq : σ n / σ i < 1 := (div_lt_one hi).2 (ha i.2)
    have hq0 : 0 ≤ σ n / σ i := div_nonneg (he.pos n).le hi.le
    refine squeeze_zero_norm (a := fun m => C l k / σ i ^ 2 * (σ n / σ i) ^ m) (fun m => ?_) ?_
    · rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (hR m l k) (by positivity)).trans (le_of_eq ?_)
      rw [div_pow]; field_simp; ring
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).const_mul (C l k / σ i ^ 2)
  have hdet : Tendsto (fun m => (D' m * (X.transpose⁻¹ * A m * Y⁻¹)).det) atTop (𝓝 1) := by
    have h1 : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M.det := continuous_id.matrix_det
    have h2 : Tendsto _ atTop (𝓝 (Matrix.det 1)) := (h1.tendsto 1).comp hlim
    rwa [Matrix.det_one] at h2
  obtain ⟨m, hm⟩ := (hdet.eventually (lt_mem_nhds zero_lt_one)).exists
  have hA : 0 < (A m).det := STP.iterK hμ h hK (m + 1) n x y hxS hyS hx hy
  have hD : 0 < (D' m).det := by
    simp only [D', Matrix.det_diagonal]
    exact prod_pos fun i _ => inv_pos.2 (pow_pos (he.pos i) _)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
    Matrix.det_nonsing_inv, Matrix.det_transpose, Ring.inverse_eq_inv'] at hm
  have h5 := (mul_pos_iff_of_pos_left hD).1 hm
  rw [mul_right_comm] at h5
  have h6 := (mul_pos_iff_of_pos_right hA).1 h5
  rw [← mul_inv] at h6
  exact inv_pos.1 h6

omit [SFinite μ] in
lemma continuous_detPsi (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K)) (n : ℕ) :
    Continuous (detPsi μ K σ ψ (n := n)) := by
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  exact (continuous_efun hμ hK _ _).comp (continuous_apply j)

/-- There are increasing points at which the determinant is not zero. -/
lemma exists_detPsi_ne_zero (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (he : EigenSeq (intOp μ K) σ ψ) (n : ℕ) :
    ∃ t : Fin n → ℝ, StrictMono t ∧ (∀ i, t i ∈ Set.Icc a b) ∧ detPsi μ K σ ψ t ≠ 0 := by
  obtain ⟨t, ht, hdet⟩ := exists_points (S := Set.Icc a b)
    (fun i : Fin n => efun μ K (σ i) (ψ i)) fun x hx => by
      by_contra hne
      refine he.sum_ne_zero hne ?_
      refine Lp.ext ?_
      have h1 : ∀ᵐ s ∂μ, ∀ i : Fin n, ψ i s = efun μ K (σ i) (ψ i) s := by
        rw [ae_all_iff]
        exact fun i => efun_ae (hμ.sqKer hK) (he.pos i).ne' (he.eig i)
      have h2 : ∀ᵐ s ∂μ, ∀ i : Fin n, (x i • ψ i : Lp ℝ 2 μ) s = x i * ψ i s := by
        rw [ae_all_iff]
        exact fun i => Lp.coeFn_smul (x i) (ψ i)
      filter_upwards [h1, h2, hμ.ae_mem, Lp.coeFn_zero ℝ 2 μ,
        Lp.coeFn_finsetSum (univ : Finset (Fin n)) fun i => x i • ψ i] with s h3 h4 h5 h6 h7
      rw [h6, h7, Finset.sum_apply, Pi.zero_apply, ← hx s h5]
      exact sum_congr rfl fun i _ => by rw [h4, h3]
  have hi : Injective t := by
    intro i j hij
    by_contra hne
    exact hdet (Matrix.det_zero_of_column_eq hne fun k => by simp [hij])
  refine ⟨t ∘ Tuple.sort t, (Tuple.monotone_sort t).strictMono_of_injective
    (hi.comp (Tuple.sort t).injective), fun i => ht _, ?_⟩
  have := Matrix.det_permute' (Tuple.sort t)
    (Matrix.of fun i j : Fin n => efun μ K (σ i) (ψ i) (t j))
  rw [detPsi]
  change (Matrix.of fun i j : Fin n => efun μ K (σ i) (ψ i) (t (Tuple.sort t j))).det ≠ 0
  rw [show (Matrix.of fun i j : Fin n => efun μ K (σ i) (ψ i) (t (Tuple.sort t j))) =
    (Matrix.of fun i j : Fin n => efun μ K (σ i) (ψ i) (t j)).submatrix id (Tuple.sort t) from rfl,
    this]
  refine mul_ne_zero ?_ hdet
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Tuple.sort t)) with e | e <;> simp [e]

/-- If `ε` times the product of two determinants is nonnegative for increasing points of `U`, it is
nonnegative for all points of `U`. -/
lemma mul_det_mul_det_nonneg {n : ℕ} {U : Set ℝ} {ε : ℝ} (f g : Fin n → ℝ → ℝ)
    (hp : ∀ s : Fin n → ℝ, (∀ l, s l ∈ U) → StrictMono s → 0 ≤ ε *
      ((Matrix.of fun i l => f i (s l)).det * (Matrix.of fun j l => g j (s l)).det))
    (s : Fin n → ℝ) (hs : ∀ l, s l ∈ U) : 0 ≤ ε *
      ((Matrix.of fun i l => f i (s l)).det * (Matrix.of fun j l => g j (s l)).det) := by
  by_cases hi : Injective s
  · set τ := Tuple.sort s
    have h1 := hp (s ∘ τ) (fun l => hs _)
      ((Tuple.monotone_sort s).strictMono_of_injective (hi.comp τ.injective))
    have e : ∀ f : Fin n → ℝ → ℝ, (Matrix.of fun i l => f i ((s ∘ τ) l)).det =
        ((Equiv.Perm.sign τ : ℤ) : ℝ) * (Matrix.of fun i l => f i (s l)).det := fun f =>
      Matrix.det_permute' τ (Matrix.of fun i l => f i (s l))
    rw [e f, e g] at h1
    have h2 : ((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    refine h1.trans (le_of_eq ?_)
    linear_combination (ε * ((Matrix.of fun i l => f i (s l)).det *
      (Matrix.of fun j l => g j (s l)).det)) * h2
  · simp only [Injective, not_forall] at hi
    obtain ⟨i, j, hij, hne⟩ := hi
    rw [Matrix.det_zero_of_column_eq (M := Matrix.of fun i l => f i (s l)) hne
      fun k => by simp [hij], zero_mul, mul_zero]

/-- For every `n` the determinants `det[ψ_i(t_j)]_{i,j<n}` with increasing points of `[a, b]` are
not zero and have the same sign. -/
theorem exists_detPsi_pos (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hs : ∀ t s, K t s = K s t) (h : STP (Set.Icc a b) K) (he : EigenSeq (intOp μ K) σ ψ)
    (n : ℕ) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : Fin n → ℝ, StrictMono t →
      (∀ i, t i ∈ Set.Icc a b) → 0 < ε * detPsi μ K σ ψ t := by
  have ha := (gantmacher_krein hμ hK hs h he).1
  have := hμ.finite
  obtain ⟨t₀, ht₀, ht₀S, hne⟩ := exists_detPsi_ne_zero hμ hK he n
  obtain ⟨ε, hε, hε0⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * detPsi μ K σ ψ t₀ := by
    rcases hne.lt_or_gt with h1 | h1
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨ε, hε, ?_⟩
  -- the weak inequality
  have hweak : ∀ s : Fin n → ℝ, StrictMono s → (∀ i, s i ∈ Set.Icc a b) →
      0 ≤ ε * detPsi μ K σ ψ s := by
    intro s hs1 hsS
    by_cases h0 : detPsi μ K σ ψ s = 0
    · rw [h0, mul_zero]
    · have h1 := detPsi_mul_pos hμ hK hs h he ha ht₀ hs1 ht₀S hsS hne h0
      have h2 : 0 < ε * detPsi μ K σ ψ t₀ * (ε * detPsi μ K σ ψ s) := by
        calc 0 < detPsi μ K σ ψ t₀ * detPsi μ K σ ψ s := h1
          _ = ε * ε * (detPsi μ K σ ψ t₀ * detPsi μ K σ ψ s) := by rw [hεε, one_mul]
          _ = _ := by ring
      exact ((mul_pos_iff_of_pos_left hε0).1 h2).le
  intro t ht htS
  -- the determinant at `t` is an integral over the determinants at all points
  have hsq := hμ.sqKer hK
  have hc : ∀ i, Continuous (efun μ K (σ i) (ψ i)) := fun i => continuous_efun hμ hK _ _
  have hint : ∀ i j : Fin n, Integrable (fun s => K (t i) s * efun μ K (σ j) (ψ j) s) μ :=
    fun i j => hμ.integrable ((continuous_right hK (t i)).mul (hc j))
  obtain ⟨h1, h2⟩ := andreief (fun i : Fin n => K (t i)) (fun j : Fin n => efun μ K (σ j) (ψ j))
    hint
  have h3 : (Matrix.of fun i j : Fin n => ∫ s, K (t i) s * efun μ K (σ j) (ψ j) s ∂μ).det =
      (∏ i : Fin n, σ i) * detPsi μ K σ ψ t := by
    rw [detPsi, ← Matrix.det_diagonal, ← Matrix.det_mul, ← Matrix.det_transpose]
    congr 1
    ext i j
    rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_mul, Matrix.of_apply,
      efun_eq hsq (he.pos i).ne' (he.eig i)]
  let P : (Fin n → ℝ) → ℝ := fun s => (Matrix.of fun i l => K (t i) (s l)).det *
    (Matrix.of fun (j : Fin n) l => efun μ K (σ j) (ψ j) (s l)).det
  have hKdet : ∀ s : Fin n → ℝ, (∀ l, s l ∈ Set.Icc a b) → StrictMono s →
      0 < (Matrix.of fun i l => K (t i) (s l)).det := fun s hsS hs1 => h n t s htS hsS ht hs1
  have hnn : ∀ s : Fin n → ℝ, (∀ l, s l ∈ Set.Icc a b) → 0 ≤ ε * P s := by
    refine mul_det_mul_det_nonneg (fun i => K (t i)) (fun j : Fin n => efun μ K (σ j) (ψ j))
      fun s hsS hs1 => ?_
    rw [mul_left_comm]
    exact mul_nonneg (hKdet s hsS hs1).le (hweak s hs1 hsS)
  -- near `t₀` the integrand is positive
  have hev : ∀ᶠ s in 𝓝 t₀, StrictMono s ∧ 0 < ε * detPsi μ K σ ψ s := by
    refine Eventually.and ?_ ?_
    · have h4 : ∀ᶠ s : Fin n → ℝ in 𝓝 t₀, ∀ i j : Fin n, i < j → s i < s j := by
        refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
        by_cases hij : i < j
        · filter_upwards [(continuous_apply i).continuousAt.eventually_lt
            (continuous_apply j).continuousAt (ht₀ hij)] with s hs4 _ using hs4
        · exact Eventually.of_forall fun s hs4 => absurd hs4 hij
      exact h4.mono fun s hs4 i j hij => hs4 i j hij
    · exact ((continuous_const.mul (continuous_detPsi hμ hK n)).tendsto t₀).eventually
        (lt_mem_nhds hε0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  let J : Fin n → Set ℝ := fun l => Set.Ioo (max a (t₀ l - δ)) (min b (t₀ l + δ))
  have hJ0 : ∀ l, μ (J l) ≠ 0 := by
    intro l
    have hlt := hμ.lt
    have h5 := ht₀S l
    refine hμ.pos _ _ (le_max_left _ _) ?_ (min_le_left _ _)
    exact max_lt (lt_min hlt (by linarith [h5.1])) (lt_min (by linarith [h5.2]) (by linarith))
  have h4 : 0 < ∫ s : Fin n → ℝ, ε * P s ∂(Measure.pi fun _ => μ) := by
    rw [integral_pos_iff_support_of_nonneg_ae ?_ (h1.const_mul ε)]
    · refine lt_of_lt_of_le ?_ (measure_mono (s := Set.pi Set.univ J) ?_)
      · rw [Measure.pi_pi]
        exact pos_iff_ne_zero.2 (prod_ne_zero_iff.2 fun l _ => hJ0 l)
      · intro s hs
        have hs1 : ∀ l, s l ∈ J l := fun l => hs l (Set.mem_univ l)
        have hsS : ∀ l, s l ∈ Set.Icc a b := fun l =>
          ⟨((le_max_left _ _).trans_lt (hs1 l).1).le, ((hs1 l).2.trans_le (min_le_left _ _)).le⟩
        have hsb : s ∈ Metric.ball t₀ δ := by
          rw [Metric.mem_ball, dist_pi_lt_iff hδ]
          intro l
          rw [Real.dist_eq, abs_lt]
          have h6 := (le_max_right a (t₀ l - δ)).trans_lt (hs1 l).1
          have h7 := (hs1 l).2.trans_le (min_le_right b (t₀ l + δ))
          constructor <;> linarith
        obtain ⟨h8, h9⟩ := hball s hsb
        rw [mem_support]
        refine ne_of_gt ?_
        change 0 < ε * ((Matrix.of fun i l => K (t i) (s l)).det * detPsi μ K σ ψ s)
        rw [mul_left_comm]
        exact mul_pos (hKdet s hsS h8) h9
    · have : ∀ᵐ s : Fin n → ℝ ∂(Measure.pi fun _ => μ), ∀ l, s l ∈ Set.Icc a b := by
        rw [ae_all_iff]
        exact fun l => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => μ)
          (i := l)).eventually hμ.ae_mem
      filter_upwards [this] with s hs using hnn s hs
  rw [integral_const_mul, h2, h3] at h4
  have h5 : 0 < (n.factorial : ℝ) * ∏ i : Fin n, σ i :=
    mul_pos (by positivity) (prod_pos fun i _ => he.pos i)
  refine (mul_pos_iff_of_pos_left h5).1 (h4.trans_le (le_of_eq ?_))
  ring

/-- **The determinants of the eigenfunctions** ("Every Context", Appendix C.1). For a continuous
symmetric strictly totally positive kernel the signs `e_i = ±1` can be chosen such that
`det[e_i ψ_i(t_j)]_{0 ≤ i, j < n} > 0` for all `n` and all increasing points of `[a, b]`. -/
theorem exists_sign_det_pos (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hs : ∀ t s, K t s = K s t) (h : STP (Set.Icc a b) K) (he : EigenSeq (intOp μ K) σ ψ) :
    ∃ e : ℕ → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧ ∀ (n : ℕ) (t : Fin n → ℝ), StrictMono t →
      (∀ i, t i ∈ Set.Icc a b) →
        0 < (Matrix.of fun i j : Fin n => e i * efun μ K (σ i) (ψ i) (t j)).det := by
  choose ε hε hpos using exists_detPsi_pos hμ hK hs h he
  have hsq : ∀ n, ε n * ε n = 1 := fun n => by rcases hε n with e | e <;> rw [e] <;> norm_num
  have h0 : ε 0 = 1 := by
    have h1 := hpos 0 Fin.elim0 (fun i => i.elim0) fun i => i.elim0
    rcases hε 0 with e | e
    · exact e
    · rw [detPsi, Matrix.det_fin_zero, e] at h1
      norm_num at h1
  refine ⟨fun i => ε i * ε (i + 1), fun i => ?_, fun n t ht htS => ?_⟩
  · rcases hε i with e1 | e1 <;> rcases hε (i + 1) with e2 | e2 <;> simp [e1, e2]
  · have h1 : ∀ m, ∏ i ∈ range m, (ε i * ε (i + 1)) = ε m := by
      intro m
      induction m with
      | zero => simp [h0]
      | succ m ih => rw [prod_range_succ, ih, ← mul_assoc, hsq, one_mul]
    have h2 := hpos n t ht htS
    rw [← h1, ← Fin.prod_univ_eq_prod_range (fun i => ε i * ε (i + 1)) n, detPsi,
      ← Matrix.det_mul_column] at h2
    exact h2

end

/-- The determinants of the eigenfunctions of `T_α` ("Every Context", Appendix C.1, for `T_PT`):
with suitable signs `e_i = ±1`, `det[e_i ψ_i(t_j)]_{0 ≤ i, j < n} > 0` for all `n` and all
increasing points of `[a, b]`. -/
theorem psiFun_det_pos {k a b : ℝ} (hk : 0 < k) (hab : a < b) (α : ℝ) :
    ∃ e : ℕ → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧ ∀ (n : ℕ) (t : Fin n → ℝ), StrictMono t →
      (∀ i, t i ∈ Set.Icc a b) →
        0 < (Matrix.of fun i j : Fin n => e i * psiFun k α a b i (t j)).det :=
  exists_sign_det_pos (intervalMeasure_volume hab) (continuous_aKer k α) (aKer_symm k α)
    ((stp_aKer hk α).mono (Set.subset_univ _)) (eigenSeq_sigma hk hab α)

/-! ### The formula for the determinants of the Eichler kernel -/

section

variable {n : ℕ} {ν : Measure ℝ} [SigmaFinite ν]

/-- For a measure without atoms almost all points have different coordinates. -/
lemma ae_injective [NullSingletonClass ν] :
    ∀ᵐ s : Fin n → ℝ ∂(Measure.pi fun _ => ν), Injective s := by
  have h1 : ∀ i j : Fin n, i ≠ j → ∀ᵐ s : Fin n → ℝ ∂(Measure.pi fun _ => ν), s i ≠ s j := by
    intro i j hij
    cases n with
    | zero => exact i.elim0
    | succ n =>
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
      have h2 : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂(ν.prod (Measure.pi fun _ => ν)), p.1 ≠ p.2 j' := by
        have hm : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 = p.2 j'} :=
          measurableSet_eq_fun measurable_fst ((measurable_pi_apply j').comp measurable_snd)
        have h3 : ν.prod (Measure.pi fun _ => ν) {p : ℝ × (Fin n → ℝ) | p.1 = p.2 j'} = 0 := by
          rw [Measure.measure_prod_null hm]
          refine Eventually.of_forall fun x => ?_
          refine (measure_congr (Eventually.of_forall fun u => ?_)).trans
            (Measure.pi_hyperplane (fun _ : Fin n => ν) j' x)
          exact propext eq_comm
        simpa [ae_iff] using h3
      have h4 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν)
        i).quasiMeasurePreserving.ae h2
      exact h4
  have h2 : ∀ᵐ s : Fin n → ℝ ∂(Measure.pi fun _ => ν), ∀ i j : Fin n, i ≠ j → s i ≠ s j := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun s h => absurd hij h
    · exact (h1 i j hij).mono fun s hs _ => hs
  exact h2.mono fun s hs i j hij => by_contra fun hne => hs i j hne hij

lemma measurableSet_strictMono : MeasurableSet {s : Fin n → ℝ | StrictMono s} := by
  have : {s : Fin n → ℝ | StrictMono s} = ⋂ i, ⋂ j, ⋂ _ : i < j, {s | s i < s j} := by
    ext s; simp [StrictMono]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

/-- The integral of a symmetric function is `n!` times its integral over the increasing points. -/
theorem integral_eq_factorial_mul [NullSingletonClass ν] {F : (Fin n → ℝ) → ℝ}
    (hF : Integrable F (Measure.pi fun _ => ν))
    (hsymm : ∀ (τ : Equiv.Perm (Fin n)) s, F (s ∘ τ) = F s) :
    ∫ s, F s ∂(Measure.pi fun _ => ν) =
      n.factorial * ∫ s in {s | StrictMono s}, F s ∂(Measure.pi fun _ => ν) := by
  let A : Equiv.Perm (Fin n) → Set (Fin n → ℝ) := fun τ => {s | StrictMono (s ∘ τ)}
  have hcomp : ∀ τ : Equiv.Perm (Fin n), Measurable fun s : Fin n → ℝ => s ∘ τ := fun τ =>
    Measurable.of_eval fun i => measurable_pi_apply (τ i)
  have hA : ∀ τ, MeasurableSet (A τ) := fun τ => hcomp τ measurableSet_strictMono
  have hd : Pairwise (Disjoint on A) := by
    intro τ τ' hne
    refine Set.disjoint_left.2 fun s hs hs' => hne ?_
    have h1 : StrictMono (s ∘ τ) := hs
    have h2 : StrictMono (s ∘ τ') := hs'
    have hi : Injective s := by
      have := h1.injective.comp τ.symm.injective
      rwa [comp_assoc, Equiv.self_comp_symm, comp_id] at this
    have h3 : s ∘ τ = s ∘ τ' := by
      have := (Tuple.comp_sort_eq_comp_iff_monotone (f := s) (σ := τ)).2 h1.monotone
      rw [this, (Tuple.comp_sort_eq_comp_iff_monotone (f := s) (σ := τ')).2 h2.monotone]
    exact Equiv.ext fun i => hi (congrFun h3 i)
  have hU : ∀ᵐ s ∂(Measure.pi fun _ : Fin n => ν), s ∈ ⋃ τ, A τ := by
    filter_upwards [ae_injective (n := n) (ν := ν)] with s hs
    exact Set.mem_iUnion.2 ⟨Tuple.sort s, (Tuple.monotone_sort s).strictMono_of_injective
      (hs.comp (Tuple.sort s).injective)⟩
  have h1 : ∀ τ, ∫ s in A τ, F s ∂(Measure.pi fun _ => ν) =
      ∫ s in {s | StrictMono s}, F s ∂(Measure.pi fun _ => ν) := by
    intro τ
    have hmp : MeasurePreserving (fun s : Fin n → ℝ => s ∘ τ) (Measure.pi fun _ => ν)
        (Measure.pi fun _ => ν) := by
      have := measurePreserving_piCongrLeft (fun _ : Fin n => ν) τ.symm
      convert this using 1
      funext s
      rw [MeasurableEquiv.coe_piCongrLeft]
      funext i
      have h2 := Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℝ) τ.symm s (τ i)
      rw [Equiv.symm_apply_apply] at h2
      exact h2.symm
    have hemb : MeasurableEmbedding fun s : Fin n → ℝ => s ∘ τ := by
      refine MeasurableEquiv.measurableEmbedding
        { toEquiv := Equiv.arrowCongr τ.symm (Equiv.refl ℝ)
          measurable_toFun := hcomp τ
          measurable_invFun := hcomp τ.symm }
    have h3 := hmp.setIntegral_preimage_emb hemb F {s | StrictMono s}
    rw [← h3]
    exact setIntegral_congr_fun (hA τ) fun s _ => (hsymm τ s).symm
  rw [← setIntegral_univ, ← setIntegral_congr_set (s := ⋃ τ, A τ) (eventuallyEqSet_univ.2 hU),
    integral_iUnion_fintype hA hd fun τ => hF.integrableOn, sum_congr rfl fun τ _ => h1 τ,
    sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- **Andréief's identity over the increasing points**, for a measure without atoms:
`det[∫ f_i g_j dν] = ∫_{s_1 < ⋯ < s_n} det[f_i(s_l)] det[g_j(s_l)] dν(s_1)⋯dν(s_n)`. -/
theorem andreief_strictMono [NullSingletonClass ν] (f g : Fin n → ℝ → ℝ)
    (h : ∀ i j, Integrable (fun s => f i s * g j s) ν) :
    (Matrix.of fun i j => ∫ s, f i s * g j s ∂ν).det =
      ∫ s : Fin n → ℝ in {s | StrictMono s}, (Matrix.of fun i l => f i (s l)).det *
        (Matrix.of fun j l => g j (s l)).det ∂(Measure.pi fun _ => ν) := by
  obtain ⟨h1, h2⟩ := andreief f g h
  rw [integral_eq_factorial_mul h1] at h2
  · exact (mul_left_cancel₀ (by positivity) h2).symm
  · intro τ s
    have e : ∀ f : Fin n → ℝ → ℝ, (Matrix.of fun i l => f i ((s ∘ τ) l)).det =
        ((Equiv.Perm.sign τ : ℤ) : ℝ) * (Matrix.of fun i l => f i (s l)).det := fun f =>
      Matrix.det_permute' τ (Matrix.of fun i l => f i (s l))
    have h3 : ((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    rw [e f, e g]
    linear_combination ((Matrix.of fun i l => f i (s l)).det *
      (Matrix.of fun j l => g j (s l)).det) * h3

end

/-- **The sign of `det[e^{-y_i s_l}]`** for increasing `y` and `s` is `(-1)^{m(m-1)/2}`
("Shadow Tokens: proofs", proof of Theorem 4.1). -/
theorem exp_det_sign {m : ℕ} {y s : Fin m → ℝ} (hy : StrictMono y) (hs : StrictMono s) :
    0 < (-1) ^ (m * (m - 1) / 2) * (Matrix.of fun i l => Real.exp (-(y i * s l))).det := by
  have hz : StrictMono fun i : Fin m => ((i : ℕ) : ℝ) := fun i j hij => Nat.cast_lt.2 hij
  have h1 := exp_det_mul_pos hs hy hz
  have h2 : (Matrix.of fun (j : Fin m) l => Real.exp (-(((j : ℕ) : ℝ) * s l))).det =
      (-1) ^ (m * (m - 1) / 2) *
        ∏ i : Fin m, ∏ j ∈ Ioi i, (Real.exp (-s i) - Real.exp (-s j)) := by
    have h3 : (Matrix.of fun (j : Fin m) l => Real.exp (-(((j : ℕ) : ℝ) * s l))) =
        (Matrix.vandermonde fun l => Real.exp (-s l)).transpose := by
      ext j l
      rw [Matrix.transpose_apply, Matrix.vandermonde_apply, Matrix.of_apply, ← Real.exp_nat_mul]
      congr 1; ring
    rw [h3, Matrix.det_transpose, Matrix.det_vandermonde]
    have h4 : ∀ i : Fin m, ∏ j ∈ Ioi i, (Real.exp (-s j) - Real.exp (-s i)) =
        (-1) ^ (m - 1 - i) * ∏ j ∈ Ioi i, (Real.exp (-s i) - Real.exp (-s j)) := by
      intro i
      rw [← Fin.card_Ioi, ← prod_const, ← prod_mul_distrib]
      exact prod_congr rfl fun j _ => by ring
    rw [prod_congr rfl fun i _ => h4 i, prod_mul_distrib, prod_pow_eq_pow_sum]
    congr 2
    rw [Fin.sum_univ_eq_sum_range (fun i => m - 1 - i) m, sum_range_reflect (fun i => i) m,
      sum_range_id]
  have h5 : 0 < ∏ i : Fin m, ∏ j ∈ Ioi i, (Real.exp (-s i) - Real.exp (-s j)) :=
    prod_pos fun i _ => prod_pos fun j hj =>
      sub_pos.2 (Real.exp_lt_exp.2 (neg_lt_neg (hs (mem_Ioi.1 hj))))
  rw [h2, ← mul_assoc] at h1
  rw [mul_comm]
  exact (mul_pos_iff_of_pos_right h5).1 h1

/-- **The determinant formula** in the proof of Theorem 4.1 of "Shadow Tokens: proofs":
`det[(y_i + y'_j)^{-k}] = Γ(k)^{-m} ∫_{0 < s_1 < ⋯ < s_m} det[e^{-y_i s_l}] det[e^{-y'_j s_l}]
∏ s_l^{k-1} ds`. The two determinants have the same sign by `exp_det_sign`. -/
theorem det_eichler_eq {k : ℝ} (hk : 0 < k) {m : ℕ} {y y' : Fin m → ℝ} (hy : ∀ i, 0 < y i)
    (hy' : ∀ i, 0 < y' i) :
    (Matrix.of fun i j => (y i + y' j) ^ (-k)).det = (Real.Gamma k ^ m)⁻¹ *
      ∫ s : Fin m → ℝ in {s | (∀ l, 0 < s l) ∧ StrictMono s},
        (Matrix.of fun i l => Real.exp (-(y i * s l))).det *
          (Matrix.of fun j l => Real.exp (-(y' j * s l))).det * ∏ l, s l ^ (k - 1) := by
  have hpos : ∀ i j, 0 < y i + y' j := fun i j => add_pos (hy i) (hy' j)
  have e : ∀ i j, ∀ r : ℝ, Real.exp (-(y i * r)) * (r ^ (k - 1) * Real.exp (-(y' j * r))) =
      r ^ (k - 1) * Real.exp (-((y i + y' j) * r)) := by
    intro i j r
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have h1 := andreief_strictMono (ν := volume.restrict (Set.Ioi (0 : ℝ)))
    (fun i r => Real.exp (-(y i * r))) (fun j r => r ^ (k - 1) * Real.exp (-(y' j * r)))
    (fun i j => by simp_rw [e]; exact laplace_integrable hk (hpos i j))
  simp_rw [e, laplace hk (hpos _ _)] at h1
  have h2 : (Matrix.of fun i j => Real.Gamma k * (y i + y' j) ^ (-k)) =
      Real.Gamma k • Matrix.of fun i j => (y i + y' j) ^ (-k) := by
    ext i j; simp
  have h3 : ∀ s : Fin m → ℝ, (Matrix.of fun j l => s l ^ (k - 1) * Real.exp (-(y' j * s l))).det =
      (∏ l, s l ^ (k - 1)) * (Matrix.of fun j l => Real.exp (-(y' j * s l))).det := fun s =>
    Matrix.det_mul_row _ (Matrix.of fun j l => Real.exp (-(y' j * s l)))
  rw [h2, Matrix.det_smul, Fintype.card_fin] at h1
  have h4 : ((Measure.pi fun _ : Fin m => volume.restrict (Set.Ioi (0 : ℝ))).restrict
      {s | StrictMono s}) = volume.restrict {s | (∀ l, 0 < s l) ∧ StrictMono s} := by
    rw [← Measure.restrict_pi_pi, Measure.restrict_restrict measurableSet_strictMono, volume_pi]
    congr 1
    ext s
    simp [and_comm]
  rw [h4] at h1
  rw [eq_inv_mul_iff_mul_eq₀ (pow_pos (Real.Gamma_pos_of_pos hk) m).ne', h1]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [h3]
  ring

end EichlerKernel
