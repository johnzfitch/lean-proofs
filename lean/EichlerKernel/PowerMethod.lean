/-
Second half of the proof of the Gantmacher-Krein theorem: under the assumption
`σ (n-1) > σ n` there is an eigenfunction for `σ n` with at most `n` sign changes.

Points `t_0 < ⋯ < t_n` and weights `c_j` are chosen so that `u = ∑ c_j K(·, t_j)` is orthogonal to
`ψ_0, …, ψ_{n-1}` but not to `ψ_n`. The functions `T^m u = ∑ c_j K_m(·, t_j)` have at most `n`
zeros, because the iterated kernels are strictly totally positive. After division by `(σ n)^m` they
converge to an eigenfunction, and a limit has no more alternations of sign than its approximants.
-/
import EichlerKernel.Bordered
import EichlerKernel.Spectral
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace EichlerKernel

open MeasureTheory Filter Topology Function Finset
open scoped InnerProductSpace

/-! ### Choice of points -/

/-- Linearly independent functions on a set `S` have a nonzero determinant at some points. -/
lemma exists_points {S : Set ℝ} : ∀ {n : ℕ} (g : Fin n → ℝ → ℝ),
    (∀ x : Fin n → ℝ, (∀ t ∈ S, ∑ i, x i * g i t = 0) → x = 0) →
    ∃ t : Fin n → ℝ, (∀ i, t i ∈ S) ∧ (Matrix.of fun i j => g i (t j)).det ≠ 0
  | 0, _, _ => ⟨fun i => i.elim0, fun i => i.elim0, by simp⟩
  | n + 1, g, h => by
    obtain ⟨t, ht, hdet⟩ := exists_points (fun i => g i.succ) fun x hx => by
      have := h (Fin.cons 0 x) fun s hs => by
        rw [Fin.sum_univ_succ]; simpa using hx s hs
      funext i
      simpa using congrFun this i.succ
    have e : ∀ s, (Matrix.of fun i j => g i ((Fin.cons s t : Fin (n + 1) → ℝ) j)).det =
        ∑ i : Fin (n + 1), ((-1) ^ (i : ℕ) *
          (Matrix.of fun a b => g (i.succAbove a) (t b)).det) * g i s := by
      intro s
      rw [Matrix.det_succ_column_zero]
      refine sum_congr rfl fun i _ => ?_
      simp only [Matrix.of_apply, Fin.cons_zero]
      rw [mul_right_comm]
      congr 2
    by_contra! hne
    have h1 := h _ fun s hs => (e s).symm.trans (hne (Fin.cons s t) fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hs
      · simpa using ht i)
    have h2 := congrFun h1 0
    simp only [Fin.val_zero, pow_zero, one_mul, Pi.zero_apply] at h2
    exact hdet h2

/-- Increasing points and weights that separate the last function from the others. -/
lemma exists_weights {S : Set ℝ} {n : ℕ} (g : Fin (n + 1) → ℝ → ℝ)
    (h : ∀ x : Fin (n + 1) → ℝ, (∀ t ∈ S, ∑ i, x i * g i t = 0) → x = 0) :
    ∃ t c : Fin (n + 1) → ℝ, StrictMono t ∧ (∀ i, t i ∈ S) ∧
      ∀ i, ∑ j, c j * g i (t j) = if i = Fin.last n then 1 else 0 := by
  obtain ⟨t, ht, hdet⟩ := exists_points g h
  set M := Matrix.of fun i j => g i (t j) with hM
  have hinj : Injective t := by
    intro j j' e
    by_contra hne
    exact hdet (Matrix.det_zero_of_column_eq hne fun i => by simp [hM, e])
  set e0 : Fin (n + 1) → ℝ := fun i => if i = Fin.last n then 1 else 0 with he0
  have h1 : M.mulVec (M⁻¹.mulVec e0) = e0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]
  refine ⟨t ∘ Tuple.sort t, M⁻¹.mulVec e0 ∘ Tuple.sort t,
    (Tuple.monotone_sort t).strictMono_of_injective (hinj.comp (Tuple.sort t).injective),
    fun i => ht _, fun i => ?_⟩
  have h2 := congrFun h1 i
  simp only [comp_apply]
  rw [Equiv.sum_comp (Tuple.sort t) fun j => (M⁻¹.mulVec e0) j * g i (t j)]
  refine Eq.trans ?_ h2
  rw [Matrix.mulVec, dotProduct]
  exact sum_congr rfl fun j _ => by rw [mul_comm]; rfl

/-- An alternation can be extended by one point on the left. -/
lemma Alt.extend {f : ℝ → ℝ} {a b : ℝ} {m : ℕ} (h1 : Alt f a b (m + 1) 1)
    (h2 : Alt f a b (m + 1) (-1)) : ∃ s, Alt f a b (m + 2) s := by
  have key : ∀ (s : ℝ) (t t' : Fin (m + 1) → ℝ), StrictMono t' → t 0 ∈ Set.Icc a b →
      (∀ i, t' i ∈ Set.Icc a b) → 0 < s * f (t 0) →
      (∀ i : Fin (m + 1), 0 < -s * (-1) ^ (i : ℕ) * f (t' i)) → t 0 < t' 0 →
      Alt f a b (m + 2) s := by
    intro s t t' ht' h0 hm hs hs' hlt
    refine ⟨Fin.cons (t 0) t', ?_, ?_, ?_⟩
    · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hlt
      · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
        exact ht' i.castSucc_lt_succ
    · refine Fin.cases ?_ fun i => ?_
      · simpa using h0
      · simpa using hm i
    · refine Fin.cases ?_ fun i => ?_
      · simpa using hs
      · have := hs' i
        simp only [Fin.val_succ, Fin.cons_succ]
        rw [pow_succ]
        linarith
  obtain ⟨t, ht, htm, h1⟩ := h1
  obtain ⟨t', ht', htm', h2⟩ := h2
  have h3 := h1 0
  have h4 := h2 0
  simp only [Fin.val_zero, pow_zero, mul_one, one_mul] at h3 h4
  rcases lt_trichotomy (t 0) (t' 0) with h | h | h
  · exact ⟨1, key 1 t t' ht' (htm 0) htm' (by simpa using h3) h2 h⟩
  · rw [h] at h3; linarith
  · exact ⟨-1, key (-1) t' t ht (htm' 0) htm h4 (fun i => by simpa using h1 i) h⟩

/-! ### Continuous representatives of eigenfunctions -/

variable {μ : Measure ℝ} {a b : ℝ} {K : ℝ → ℝ → ℝ}

/-- The continuous representative `σ⁻¹ ∫ K(t,s) u(s) dμ(s)` of an eigenfunction. -/
noncomputable def efun (μ : Measure ℝ) (K : ℝ → ℝ → ℝ) (l : ℝ) (u : Lp ℝ 2 μ) (t : ℝ) : ℝ :=
  l⁻¹ * ∫ s, K t s * u s ∂μ

lemma continuous_efun (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K)) (l : ℝ)
    (u : Lp ℝ 2 μ) : Continuous (efun μ K l u) := by
  have := hμ.finite
  exact continuous_const.mul
    (hμ.continuous_integral hK ((Lp.memLp u).integrable one_le_two))

lemma efun_of_eq_smul (l : ℝ) {c : ℝ} {u v : Lp ℝ 2 μ} (h : u = c • v) :
    efun μ K l u = fun t => c * efun μ K l v t := by
  funext t
  have h3 : ∫ s, K t s * u s ∂μ = c * ∫ s, K t s * v s ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have h4 : (u : ℝ → ℝ) =ᵐ[μ] (c • v : Lp ℝ 2 μ) := by rw [← h]
    filter_upwards [h4, Lp.coeFn_smul c v] with s h5 h6
    rw [h5, h6, Pi.smul_apply, smul_eq_mul]; ring
  rw [efun, efun, h3]; ring

section

variable [SFinite μ]

lemma efun_ae (hK : SqKer μ K) {l : ℝ} (hl : l ≠ 0) {u : Lp ℝ 2 μ}
    (hu : intOp μ K u = l • u) : u =ᵐ[μ] efun μ K l u := by
  have h1 := intOp_ae hK u
  rw [hu] at h1
  filter_upwards [h1, Lp.coeFn_smul l u] with t h2 h3
  rw [h3, Pi.smul_apply, smul_eq_mul] at h2
  rw [efun, ← h2]; field_simp

/-- The eigenvalue equation holds at every point for the continuous representative. -/
lemma efun_eq (hK : SqKer μ K) {l : ℝ} (hl : l ≠ 0) {u : Lp ℝ 2 μ}
    (hu : intOp μ K u = l • u) (t : ℝ) :
    ∫ s, K t s * efun μ K l u s ∂μ = l * efun μ K l u t := by
  rw [← integral_congr_mul (efun_ae hK hl hu) (K t), efun]
  field_simp

lemma efun_ne_zero (hK : SqKer μ K) (hμ : IntervalMeasure μ a b) {l : ℝ} (hl : l ≠ 0)
    {u : Lp ℝ 2 μ} (hu : intOp μ K u = l • u) (h0 : u ≠ 0) :
    ∃ t ∈ Set.Icc a b, efun μ K l u t ≠ 0 := by
  by_contra! h
  apply h0
  refine Lp.ext ?_
  filter_upwards [efun_ae hK hl hu, hμ.ae_mem, Lp.coeFn_zero ℝ 2 μ] with t h1 h2 h3
  rw [h1, h3, h t h2]; rfl

lemma inner_efun (hK : SqKer μ K) {l : ℝ} (hl : l ≠ 0) {u : Lp ℝ 2 μ}
    (hu : intOp μ K u = l • u) (v : Lp ℝ 2 μ) :
    ⟪v, u⟫_ℝ = ∫ s, v s * efun μ K l u s ∂μ := by
  rw [inner_eq_integral, integral_congr_mul (efun_ae hK hl hu) v]

/-- `∫ (K∘M)(t,s) u(s) ds = ∫ K(t,r) (∫ M(r,s) u(s) ds) dr` at every point `t`. -/
lemma integral_compK {M : ℝ → ℝ → ℝ} (hM : SqKer μ M) {t : ℝ} (hKt : MemLp (K t) 2 μ)
    (u : Lp ℝ 2 μ) : ∫ s, compK μ K M t s * u s ∂μ = ∫ r, K t r * ∫ s, M r s * u s ∂μ ∂μ := by
  have h5 := form_eq_prod hM (Lp.memLp u) hKt
  have h6 := hM.integrable_form (Lp.memLp u) hKt
  rw [show ∫ r, K t r * ∫ s, M r s * u s ∂μ ∂μ = ∫ r, (∫ s, M r s * u s ∂μ) * K t r ∂μ from
    integral_congr_ae (Eventually.of_forall fun s => mul_comm _ _), h5, integral_prod_symm _ h6]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [compK]
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun r => by simp only; ring)

/-! ### Infinite rank -/

/-- The combination `∑ c_j K(·, t_j)` as an element of `L²`. -/
noncomputable def kcomb (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K)) {n : ℕ}
    (t c : Fin n → ℝ) : Lp ℝ 2 μ :=
  (hμ.memLp (f := fun s => ∑ j, c j * K (t j) s)
    (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_right hK (t j)))).toLp _

omit [SFinite μ] in
lemma kcomb_ae (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K)) {n : ℕ}
    (t c : Fin n → ℝ) : kcomb hμ hK t c =ᵐ[μ] fun s => ∑ j, c j * K (t j) s :=
  MemLp.coeFn_toLp _

omit [SFinite μ] in
lemma inner_kcomb (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K)) {n : ℕ}
    (t c : Fin n → ℝ) (u : Lp ℝ 2 μ) :
    ⟪u, kcomb hμ hK t c⟫_ℝ = ∑ j, c j * ∫ s, K (t j) s * u s ∂μ := by
  rw [inner_eq_integral, integral_congr_mul (kcomb_ae hμ hK t c) u]
  simp_rw [mul_sum]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun j _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun s => by simp only; ring)
  · intro j _
    have := (integrable_mul_of_sq (Lp.memLp u) (hμ.memLp (continuous_right hK (t j)))).const_mul
      (c j)
    exact this.congr (Eventually.of_forall fun s => by simp only; ring)

omit [SFinite μ] in
/-- `∫ K(t,r) (∑ c_j M(r, t_j)) dr = ∑ c_j (K∘M)(t, t_j)`. -/
lemma integral_kcomb (hμ : IntervalMeasure μ a b) {M : ℝ → ℝ → ℝ} (hK : Continuous (uncurry K))
    (hM : Continuous (uncurry M)) {n : ℕ} (x c : Fin n → ℝ) (t : ℝ) :
    ∫ r, K t r * ∑ j, c j * M r (x j) ∂μ = ∑ j, c j * compK μ K M t (x j) := by
  simp_rw [mul_sum]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun j _ => ?_
    rw [compK, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun s => by simp only; ring)
  · intro j _
    exact hμ.integrable ((continuous_right hK t).mul (continuous_const.mul
      (hM.comp (Continuous.prodMk_left (x j)))))

/-- On the complement of finitely many functions the operator is not zero. -/
lemma exists_ne_zero_of_stp (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hs : ∀ t s, K t s = K s t) (h : STP (Set.Icc a b) K) (n : ℕ) (v : Fin n → Lp ℝ 2 μ) :
    ∃ u, (∀ i, ⟪v i, u⟫_ℝ = 0) ∧ intOp μ K u ≠ 0 := by
  obtain ⟨p, δ, hδ, hp, hp2⟩ := exists_consecutive hμ.lt (n + 1)
  set t : Fin (n + 1) → ℝ := fun l => p l + δ / 2
  have htS : ∀ l, t l ∈ Set.Icc a b := fun l =>
    ⟨by have := (hp l).1; simp only [t]; linarith, by have := (hp l).2; simp only [t]; linarith⟩
  have htm : StrictMono t := fun l m hlm => hp2 l m hlm _ ⟨by simp only [t]; linarith,
    by simp only [t]; linarith⟩ _ ⟨by simp only [t]; linarith, by simp only [t]; linarith⟩
  obtain ⟨c, hc, hc2⟩ := exists_ne_zero_of_linear (Nat.lt_succ_self n)
    (fun (i : Fin n) j => ∫ s, K (t j) s * v i s ∂μ)
  refine ⟨kcomb hμ hK t c, fun i => by rw [inner_kcomb]; exact hc2 i, fun h0 => hc ?_⟩
  have hKK := hμ.continuous_compK hK hK
  have h1 : (fun s => ∑ j, c j * compK μ K K s (t j)) =ᵐ[μ] fun _ => 0 := by
    have h2 := intOp_ae (hμ.sqKer hK) (kcomb hμ hK t c)
    rw [h0] at h2
    filter_upwards [h2, Lp.coeFn_zero ℝ 2 μ] with s h3 h4
    rw [← integral_kcomb hμ hK hK]
    rw [h4, integral_congr_mul (kcomb_ae hμ hK t c) (K s)] at h3
    simp only [Pi.zero_apply] at h3
    rw [h3]
    simp_rw [hs _ (t _)]
  have h2 := hμ.eq_of_ae (Continuous.continuousOn (continuous_finsetSum _ fun j _ =>
    continuous_const.mul (hKK.comp (Continuous.prodMk_left (t j))))) continuousOn_const h1
  exact (STP.compK hμ h h hK hK).eq_zero htS htS htm htm fun i => h2 (t i) (htS i)

/-! ### Convergence of the powers -/

/-- The power method. If `u ⟂ ψ_i` for `i < n`, `σ n = ⋯ = σ N = l > σ (N+1)`, then
`l^{-m} T^m u` converges to the projection of `u` to the eigenspace of `l`. -/
lemma power_tendsto {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H →L[ℝ] H}
    {σ : ℕ → ℝ} {ψ : ℕ → H} (h : EigenSeq T σ ψ) (hs : T.IsSymmetric) {n N : ℕ}
    (hσ : σ N = σ n) (hN : σ (N + 1) < σ n) {u : H} (hu : ∀ i < n, ⟪ψ i, u⟫_ℝ = 0) :
    ∃ p, T p = σ n • p ∧ (∀ i ≤ N, ⟪ψ i, p⟫_ℝ = ⟪ψ i, u⟫_ℝ) ∧
      Tendsto (fun m => (σ n ^ m)⁻¹ • (T ^ m) u) atTop (𝓝 p) := by
  set p : H := ∑ i : Fin (N + 1), ⟪ψ i, u⟫_ℝ • ψ i with hp
  have hTp : T p = σ n • p := by
    rw [hp, h.map_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_or_ge (i : ℕ) n with hi | hi
    · rw [hu i hi]; simp
    · have h1 : σ i ≤ σ n := h.anti hi
      have h2 : σ N ≤ σ i := h.anti (Nat.lt_succ_iff.1 i.2)
      rw [le_antisymm h1 (hσ ▸ h2), smul_smul]
  have hip : ∀ i ≤ N, ⟪ψ i, p⟫_ℝ = ⟪ψ i, u⟫_ℝ := by
    intro i hi
    rw [real_inner_comm, hp, h.inner_sum]
    have : ∀ j : Fin (N + 1), ⟪ψ j, u⟫_ℝ * ⟪ψ j, ψ i⟫_ℝ =
        if j = ⟨i, Nat.lt_succ_of_le hi⟩ then ⟪ψ j, u⟫_ℝ else 0 := by
      intro j
      rw [h.inner_eq]
      simp only [Fin.ext_iff]
      split_ifs <;> simp
    simp_rw [this]
    simp
  refine ⟨p, hTp, hip, ?_⟩
  set r := u - p with hr
  have hl := h.pos n
  have h1 : ∀ m, (∀ i < N + 1, ⟪ψ i, (T ^ m) r⟫_ℝ = 0) ∧
      ‖(T ^ m) r‖ ≤ σ (N + 1) ^ m * ‖r‖ := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun i hi => ?_, by simp⟩
      rw [pow_zero, one_apply_eq_self, hr, inner_sub_right,
        hip i (Nat.lt_succ_iff.1 hi), sub_self]
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp]
      refine ⟨fun i hi => ?_, ?_⟩
      · have := hs (ψ i) ((T ^ m) r)
        simp only [ContinuousLinearMap.coe_coe] at this
        rw [← this, h.eig, real_inner_smul_left, ih.1 i hi, mul_zero]
      · refine (h.norm_le (N + 1) _ ih.1).trans ?_
        rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left ih.2 (h.pos _).le
  have h2 : ∀ m, (T ^ m) p = σ n ^ m • p := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hTp, smul_smul, pow_succ]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 : Tendsto (fun m => (σ (N + 1) / σ n) ^ m * ‖r‖) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (h.pos (N + 1)).le hl.le)
      ((div_lt_one hl).2 hN)
    simpa using this.mul_const ‖r‖
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) h3
  have h4 : (σ n ^ m)⁻¹ • (T ^ m) u - p = (σ n ^ m)⁻¹ • (T ^ m) r := by
    have : u = p + r := by rw [hr]; abel
    rw [this, map_add, h2, smul_add, smul_smul, inv_mul_cancel₀ (pow_pos hl m).ne', one_smul]
    abel
  rw [h4, norm_smul, norm_inv, Real.norm_of_nonneg (pow_pos hl m).le, div_pow]
  have := mul_le_mul_of_nonneg_left (h1 m).2 (inv_nonneg.2 (pow_pos hl m).le)
  refine this.trans (le_of_eq ?_)
  ring

/-! ### An eigenfunction with few sign changes -/

/-- If `σ i > σ n` for `i < n`, there is an eigenfunction for `σ n`, not orthogonal to `ψ n`, with
at most `n` sign changes. -/
theorem exists_pattern (hμ : IntervalMeasure μ a b) (hK : Continuous (uncurry K))
    (hs : ∀ t s, K t s = K s t) (h : STP (Set.Icc a b) K) {σ : ℕ → ℝ} {ψ : ℕ → Lp ℝ 2 μ}
    (he : EigenSeq (intOp μ K) σ ψ) {n N : ℕ} (hnN : n ≤ N) (hσ : σ N = σ n)
    (hN : σ (N + 1) < σ n) :
    ∃ p, intOp μ K p = σ n • p ∧ p ≠ 0 ∧ (∀ i < n, ⟪ψ i, p⟫_ℝ = 0) ∧
      ∃ S s', #S ≤ n ∧ Pattern (efun μ K (σ n) p) a b S s' := by
  have hsq := hμ.sqKer hK
  have hsym := intOp_isSymmetric hsq hs
  set g : Fin (n + 1) → ℝ → ℝ := fun i => efun μ K (σ i) (ψ i) with hg
  have hσ0 : ∀ i, σ i ≠ 0 := fun i => (he.pos i).ne'
  obtain ⟨t, c, ht, htS, htc⟩ := exists_weights (S := Set.Icc a b) g fun x hx => by
    by_contra hne
    apply he.sum_ne_zero hne
    refine Lp.ext ?_
    have h1 : ∀ᵐ s ∂μ, ∀ i : Fin (n + 1), ψ i s = g i s :=
      ae_all_iff.2 fun i => efun_ae hsq (hσ0 i) (he.eig i)
    have h2 : (∑ i, x i • ψ i : Lp ℝ 2 μ) =ᵐ[μ] fun s => ∑ i, x i * ψ i s := by
      have h3 : ∀ᵐ s ∂μ, ∀ i : Fin (n + 1), (x i • ψ i : Lp ℝ 2 μ) s = x i * ψ i s :=
        ae_all_iff.2 fun i => (Lp.coeFn_smul (x i) (ψ i)).mono fun s hs => by simp [hs]
      filter_upwards [h3, Lp.coeFn_finsetSum univ fun i : Fin (n + 1) => x i • ψ i] with s h4 h5
      rw [h5, Finset.sum_apply]
      exact sum_congr rfl fun i _ => h4 i
    filter_upwards [h1, h2, hμ.ae_mem, Lp.coeFn_zero ℝ 2 μ] with s h4 h5 h6 h7
    rw [h5, h7, Pi.zero_apply, ← hx s h6]
    exact sum_congr rfl fun i _ => by rw [h4 i]
  set u := kcomb hμ hK t c with hu
  have hψu : ∀ i : Fin (n + 1), ⟪ψ i, u⟫_ℝ = σ i * if i = Fin.last n then 1 else 0 := by
    intro i
    rw [hu, inner_kcomb, ← htc i, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have := hσ0 i
    simp only [hg, efun]
    field_simp
  obtain ⟨p, hp, hpi, hlim⟩ := power_tendsto he hsym hσ hN (u := u) fun i hi => by
    have := hψu ⟨i, hi.trans (Nat.lt_succ_self n)⟩
    simp only at this
    rw [this, ite_eq_right (fun e => hi.ne (congrArg Fin.val e)), mul_zero]
  have hpn : ⟪ψ n, p⟫_ℝ = σ n := by
    rw [hpi n hnN]
    have := hψu (Fin.last n)
    simpa using this
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [inner_zero_right] at hpn
    exact hσ0 n hpn.symm
  refine ⟨p, hp, hp0, fun i hi => ?_, ?_⟩
  · rw [hpi i (hi.le.trans hnN)]
    have := hψu ⟨i, hi.trans (Nat.lt_succ_self n)⟩
    simp only at this
    rw [this, ite_eq_right (fun e => hi.ne (congrArg Fin.val e)), mul_zero]
  -- the powers of the operator are given by the iterated kernels
  set F : ℕ → ℝ → ℝ := fun m s => ∑ j, c j * iterK μ K m s (t j) with hF
  have hFc : ∀ m, Continuous (F m) := fun m => continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((hμ.continuous_iterK hK m).comp (Continuous.prodMk_left (t j)))
  have hFu : ∀ m, ((intOp μ K ^ m) u : Lp ℝ 2 μ) =ᵐ[μ] F m := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, one_apply_eq_self]
      refine (kcomb_ae hμ hK t c).trans (Eventually.of_forall fun s => ?_)
      simp only [hF, iterK]
      simp_rw [hs _ (t _)]
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp]
      refine (intOp_ae hsq _).trans (Eventually.of_forall fun s => ?_)
      simp only
      rw [integral_congr_mul ih (K s)]
      exact integral_kcomb hμ hK (hμ.continuous_iterK hK m) t c s
  have hFs : ∀ m s, F (m + 1) s = ∫ r, K s r * ((intOp μ K ^ m) u : Lp ℝ 2 μ) r ∂μ := by
    intro m s
    rw [integral_congr_mul (hFu m) (K s)]
    exact (integral_kcomb hμ hK (hμ.continuous_iterK hK m) t c s).symm
  have hlim2 : ∀ s, Tendsto (fun m => (σ n ^ (m + 1))⁻¹ * F (m + 1) s) atTop
      (𝓝 (efun μ K (σ n) p s)) := by
    intro s
    have hKs := hμ.memLp (continuous_right hK s)
    have h1 : ∀ v : Lp ℝ 2 μ, ⟪hKs.toLp _, v⟫_ℝ = ∫ r, K s r * v r ∂μ := by
      intro v
      rw [real_inner_comm, inner_eq_integral, integral_congr_mul hKs.coeFn_toLp v]
      exact integral_congr_ae (Eventually.of_forall fun r => mul_comm _ _)
    have h2 : Tendsto (fun m => ⟪hKs.toLp _, (σ n ^ m)⁻¹ • (intOp μ K ^ m) u⟫_ℝ) atTop
        (𝓝 ⟪hKs.toLp _, p⟫_ℝ) := tendsto_const_nhds.inner hlim
    rw [h1] at h2
    refine (h2.const_mul (σ n)⁻¹).congr fun m => ?_
    rw [real_inner_smul_right, h1, ← hFs, pow_succ', mul_inv]
    ring
  have hc0 : c ≠ 0 := by
    rintro rfl
    have := htc (Fin.last n)
    simp at this
  have hno : ∀ s, ¬ Alt (efun μ K (σ n) p) a b (n + 2) s := by
    intro s hA
    obtain ⟨m, hm⟩ := (Alt.eventually (fun s _ => hlim2 s) hA).exists
    obtain ⟨x, hx, hxS, hx0⟩ := Alt.zeros (continuous_const.mul (hFc (m + 1))).continuousOn hm
    refine hc0 ((STP.iterK hμ h hK (m + 1)).eq_zero hxS htS hx ht fun i => ?_)
    exact (mul_eq_zero.1 (hx0 i)).resolve_left (inv_ne_zero (pow_pos (he.pos n) _).ne')
  have hs1 : ∃ s, (s = 1 ∨ s = -1) ∧ ¬ Alt (efun μ K (σ n) p) a b (n + 1) s := by
    by_contra! hcon
    obtain ⟨s, hA⟩ := (hcon 1 (Or.inl rfl)).extend (hcon (-1) (Or.inr rfl))
    exact hno s hA
  obtain ⟨s, hs1, hs2⟩ := hs1
  obtain ⟨S, s', h1, h2, h3, h4⟩ := exists_sign_pattern n a s hμ.lt.le
    (continuous_efun hμ hK _ _).continuousOn hs1 hs2
  exact ⟨S, s', h1, h2, h3, h4⟩

end

end EichlerKernel
