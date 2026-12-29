/-
"Shadow Tokens: Mathematical Proofs", Section 7 on a bounded history: Proposition 7.1, Remark 7.4,
Lemma 7.5, and Theorem 7.6(b) (second sentence), (i) and (ii).

New here are Proposition 7.1 and the statements that `T_PT` and `T_K` do not commute with the
recency operator `L_k`, are not functions of it and share no eigenbasis with it. The rest is in the
library `EichlerKernel` and is restated.

An operator commutes with the unbounded operator `L_k` if it maps the domain of `L_k` into itself
and `L_k T u = T L_k u` there. An operator is a function `f(L_k)` in the functional calculus of
`L_k`, whose eigenfunctions `v_n` are a basis, if `T v_n = f(λ_n) v_n` for every `n`.
-/
import RecencyOperator.Eigen
import RecencyOperator.Gap
import EichlerKernel.Limits
import EichlerKernel.Decay
import EichlerKernel.Symbol
import EichlerKernel.Balanced
import ShadowTokens.KernelModes

namespace ShadowTokens

open MeasureTheory Filter Topology Function EichlerKernel
open RecencyOperator (RecencyDom recencyOp phi lam muP)
open scoped InnerProductSpace

variable {k ε Y a b : ℝ}

/-! ### Proposition 7.1 -/

/-- The recency operator takes the constant functions to `0`: `L_k v_0 = 0` for the ground state. -/
lemma recencyDom_ground (hε : 0 < ε) (hY : ε < Y) :
    ∃ u', RecencyDom k ε Y (phi k ε Y 0) u' ∧ recencyOp k u' =ᵐ[measK k ε Y] 0 := by
  obtain ⟨u', h1, h2⟩ := RecencyOperator.recencyDom_phi (k := k) hε hY 0
  refine ⟨u', h1, (RecencyOperator.ae_muP_iff (k := k) hε).2 (h2.mono fun y hy => ?_)⟩
  rw [hy, RecencyOperator.lam_zero, zero_mul]; rfl

/-- The ground state as an element of `L²(μ_k)`. -/
noncomputable def ground (k : ℝ) (hε : 0 < ε) (hY : ε < Y) : Lp ℝ 2 (measK k ε Y) :=
  ((RecencyOperator.isL2Basis_phi (k := k) hε hY).memLp 0).toLp _

lemma ground_ae (hε : 0 < ε) (hY : ε < Y) : ground k hε hY =ᵐ[measK k ε Y] phi k ε Y 0 :=
  MemLp.coeFn_toLp _

/-- The ground state is a positive constant. -/
lemma exists_ground_const (hε : 0 < ε) (hY : ε < Y) :
    ∃ c : ℝ, 0 < c ∧ ground k hε hY =ᵐ[measK k ε Y] fun _ => c := by
  refine ⟨_, div_pos one_pos (Real.sqrt_pos.2 (RecencyOperator.pip_one_pos (k := k) hε hY)), ?_⟩
  filter_upwards [ground_ae (k := k) hε hY, (intervalMeasure_measK k hε hY).ae_mem] with y h1 h2
  rw [h1, RecencyOperator.phi_zero hε hY (hε.trans_le h2.1)]

lemma ground_ne_zero (hε : 0 < ε) (hY : ε < Y) : ground k hε hY ≠ 0 := by
  intro h
  obtain ⟨c, hc, h1⟩ := exists_ground_const (k := k) hε hY
  rw [h] at h1
  have h2 := (intervalMeasure_measK k hε hY).eq_of_ae continuousOn_const continuousOn_const
    ((Lp.coeFn_zero ℝ 2 (measK k ε Y)).symm.trans h1) ε ⟨le_rfl, hY.le⟩
  exact hc.ne h2

/-- `G` inverts `L_k` from the left: `G (L_k u) = u` for every `u` in the domain. -/
def IsLeftInverse (k ε Y : ℝ) (G : Lp ℝ 2 (measK k ε Y) → Lp ℝ 2 (measK k ε Y)) : Prop :=
  ∀ u u' : ℝ → ℝ, RecencyDom k ε Y u u' → ∀ U W : Lp ℝ 2 (measK k ε Y), U =ᵐ[measK k ε Y] u →
    W =ᵐ[measK k ε Y] recencyOp k u' → G W = U

/-- `G` inverts `L_k` from the right: `G f` lies in the domain and `L_k (G f) = f` for every `f`. -/
def IsRightInverse (k ε Y : ℝ) (G : Lp ℝ 2 (measK k ε Y) → Lp ℝ 2 (measK k ε Y)) : Prop :=
  ∀ f : Lp ℝ 2 (measK k ε Y), ∃ u u' : ℝ → ℝ, RecencyDom k ε Y u u' ∧ G f =ᵐ[measK k ε Y] u ∧
    f =ᵐ[measK k ε Y] recencyOp k u'

/-- `L_k` has no linear left inverse, because `L_k v_0 = 0`. -/
theorem not_isLeftInverse (hε : 0 < ε) (hY : ε < Y)
    (G : Lp ℝ 2 (measK k ε Y) →ₗ[ℝ] Lp ℝ 2 (measK k ε Y)) : ¬ IsLeftInverse k ε Y G := by
  intro h
  obtain ⟨u', h1, h2⟩ := recencyDom_ground (k := k) hε hY
  have h3 := h _ _ h1 (ground k hε hY) 0 (ground_ae hε hY) ((Lp.coeFn_zero ℝ 2 _).trans h2.symm)
  rw [map_zero] at h3
  exact ground_ne_zero hε hY h3.symm

/-- `L_k` has no right inverse, because every `L_k u` is orthogonal to `v_0`. -/
theorem not_isRightInverse (hε : 0 < ε) (hY : ε < Y)
    (G : Lp ℝ 2 (measK k ε Y) → Lp ℝ 2 (measK k ε Y)) : ¬ IsRightInverse k ε Y G := by
  intro h
  obtain ⟨u, u', h1, -, h2⟩ := h (ground k hε hY)
  have h3 := h1.pip_op_phi hε hY 0
  rw [RecencyOperator.lam_zero, zero_mul, RecencyOperator.pip_eq hε hY] at h3
  have h4 : ⟪ground k hε hY, ground k hε hY⟫_ℝ = 0 := by
    rw [inner_eq_integral, ← h3]
    refine integral_congr_ae ?_
    filter_upwards [h2, ground_ae (k := k) hε hY] with y h5 h6
    rw [← h5, ← h6]
  exact ground_ne_zero hε hY (inner_self_eq_zero.1 h4)

/-- **Proposition 7.1.** `T_K` is not the Green's function of `L_k`. `L_k` has the eigenvalue `0`,
with the ground state as eigenfunction, so it has no inverse on either side, while `T_K` is
injective. -/
theorem eichler_ne_green (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    (∃ u', RecencyDom k ε Y (phi k ε Y 0) u' ∧ recencyOp k u' =ᵐ[measK k ε Y] 0) ∧
      ground k hε hY ≠ 0 ∧ Injective (opK k ε Y) ∧
      ¬ IsLeftInverse k ε Y (opK k ε Y) ∧ ¬ IsRightInverse k ε Y (opK k ε Y) :=
  ⟨recencyDom_ground hε hY, ground_ne_zero hε hY, opK_injective hk hε hY,
    not_isLeftInverse hε hY (opK k ε Y).toLinearMap, not_isRightInverse hε hY _⟩

/-- **The text after Proposition 7.1.** The products `σ_n λ_n`, which a Green's function would make
constant for `n ≥ 1`, are positive and tend to `0`. Here `α = 0` is `T_PT` and `α = 1` is `T_K`. -/
theorem sigma_mul_lam_tendsto_zero (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun n => sigma k α (Real.log ε) (Real.log Y) n * lam k (Real.log (Y / ε)) n) atTop
      (𝓝 0) ∧ ∀ n, 1 ≤ n →
        0 < sigma k α (Real.log ε) (Real.log Y) n * lam k (Real.log (Y / ε)) n := by
  have hab := Real.log_lt_log hε hY
  have hL : Real.log (Y / ε) = Real.log Y - Real.log ε :=
    Real.log_div (hε.trans hY).ne' hε.ne'
  have hl : ∀ n, 1 ≤ n → lam k (Real.log (Y / ε)) n =
      (k - 1) ^ 2 / 4 + n ^ 2 * Real.pi ^ 2 / (Real.log Y - Real.log ε) ^ 2 := fun n hn => by
    rw [RecencyOperator.lam_of_ne_zero k _ (by omega), hL]
  refine ⟨(sigma_mul_tendsto_zero hk hab hα).congr' ?_, fun n hn => ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hl n hn]
  · rw [hl n hn]
    have h1 : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : 0 < Real.log Y - Real.log ε := by linarith
    exact mul_pos (sigma_pos hk hab α n) (by positivity)

/-- **The text after Proposition 7.1**: "in both cases the products decay exponentially". There are
`C` and `q < 1` with `σ_n λ_n ≤ C qⁿ` for the eigenvalues `σ_n` on the interval (`α = 0` for `T_PT`,
`α = 1` for `T_K`), and likewise for the values `σ̂(nπ/L)` of the symbol in place of `σ_n`. -/
theorem sigma_mul_lam_decay (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) (α : ℝ) :
    (∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n, sigma k α (Real.log ε) (Real.log Y) n *
      lam k (Real.log (Y / ε)) n ≤ C * q ^ n) ∧
    ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n : ℕ,
      ‖Complex.Gamma (k / 2 + (n * Real.pi / Real.log (Y / ε) : ℝ) * Complex.I)‖ ^ 2 /
        Real.Gamma k * lam k (Real.log (Y / ε)) n ≤ C * q ^ n := by
  have hab := Real.log_lt_log hε hY
  have hL : Real.log (Y / ε) = Real.log Y - Real.log ε :=
    Real.log_div (hε.trans hY).ne' hε.ne'
  have hL0 : 0 < Real.log (Y / ε) := by rw [hL]; linarith
  have hl : ∀ n : ℕ, lam k (Real.log (Y / ε)) n ≤
      (k - 1) ^ 2 / 4 + n ^ 2 * (Real.pi ^ 2 / Real.log (Y / ε) ^ 2) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [RecencyOperator.lam_zero]; positivity
    · rw [RecencyOperator.lam_of_ne_zero k _ hn, mul_div_assoc]
  constructor
  · obtain ⟨C, q, h0, h1, h⟩ := sigma_mul_le_geometric hk hab α
    refine ⟨C, q, h0, h1, fun n => le_trans ?_ (h n)⟩
    rw [← hL]
    exact mul_le_mul_of_nonneg_left (hl n) (sigma_pos hk hab α n).le
  · obtain ⟨C, q, h0, h1, h⟩ := symb_mul_le_geometric hk hL0
    exact ⟨C, q, h0, h1, fun n =>
      (mul_le_mul_of_nonneg_left (hl n) (symb_pos hk _).le).trans (h n)⟩

/-! ### Theorem 7.6(b): the kernel operators and `L_k` -/

/-- The bounded operator `T` commutes with `L_k`: for `u` in the domain of `L_k`, `T u` lies in the
domain and `L_k (T u) = T (L_k u)`. -/
def CommutesWithRecency (k ε Y : ℝ) (T : Lp ℝ 2 (measK k ε Y) →L[ℝ] Lp ℝ 2 (measK k ε Y)) : Prop :=
  ∀ u u' : ℝ → ℝ, RecencyDom k ε Y u u' → ∀ U W : Lp ℝ 2 (measK k ε Y), U =ᵐ[measK k ε Y] u →
    W =ᵐ[measK k ε Y] recencyOp k u' → ∃ v v' : ℝ → ℝ, RecencyDom k ε Y v v' ∧
      T U =ᵐ[measK k ε Y] v ∧ T W =ᵐ[measK k ε Y] recencyOp k v'

/-- `T` is a function `f(L_k)` of the recency operator: `T v_n = f(λ_n) v_n` for every `n`. -/
def IsFunctionOfRecency (k ε Y : ℝ) (T : Lp ℝ 2 (measK k ε Y) →L[ℝ] Lp ℝ 2 (measK k ε Y)) : Prop :=
  ∃ f : ℝ → ℝ, ∀ n, ∀ V : Lp ℝ 2 (measK k ε Y), V =ᵐ[measK k ε Y] phi k ε Y n →
    T V = f (lam k (Real.log (Y / ε)) n) • V

/-- The eigenvalue `0` of `L_k` is simple: a function of the domain with `L_k v = 0` is a multiple
of the ground state. -/
lemma eq_smul_ground (hε : 0 < ε) (hY : ε < Y) {V : Lp ℝ 2 (measK k ε Y)} {v v' : ℝ → ℝ}
    (h : RecencyDom k ε Y v v') (hV : V =ᵐ[measK k ε Y] v)
    (h0 : recencyOp k v' =ᵐ[measK k ε Y] 0) : ∃ c : ℝ, V = c • ground k hε hY := by
  obtain ⟨c, hc⟩ := RecencyOperator.recency_eigenspace (n := 0) hε hY h (by
    refine (RecencyOperator.ae_muP_iff (k := k) hε).1 ?_
    filter_upwards [h0] with y h6
    rw [h6, RecencyOperator.lam_zero, zero_mul]; rfl)
  obtain ⟨c0, hc0, h8⟩ := exists_ground_const (k := k) hε hY
  refine ⟨c / c0, Lp.ext ?_⟩
  filter_upwards [hV, h8, Lp.coeFn_smul (c / c0) (ground k hε hY),
    (intervalMeasure_measK k hε hY).ae_mem] with y h9 h10 h11 h12
  rw [h9, h11, Pi.smul_apply, h10, hc y h12,
    RecencyOperator.ymode_zero (hε.trans_le h12.1) hε, smul_eq_mul]
  field_simp

/-- An operator that commutes with `L_k` has `v_0` as an eigenvector, because the eigenvalue `0` of
`L_k` is simple. -/
theorem CommutesWithRecency.ground_eigen (hε : 0 < ε) (hY : ε < Y)
    {T : Lp ℝ 2 (measK k ε Y) →L[ℝ] Lp ℝ 2 (measK k ε Y)} (hT : CommutesWithRecency k ε Y T) :
    ∃ c : ℝ, T (ground k hε hY) = c • ground k hε hY := by
  obtain ⟨u', h1, h2⟩ := recencyDom_ground (k := k) hε hY
  obtain ⟨v, v', h3, h4, h5⟩ := hT _ _ h1 (ground k hε hY) 0 (ground_ae hε hY)
    ((Lp.coeFn_zero ℝ 2 _).trans h2.symm)
  rw [map_zero] at h5
  exact eq_smul_ground hε hY h3 h4 (h5.symm.trans (Lp.coeFn_zero ℝ 2 _))

lemma IsFunctionOfRecency.ground_eigen (hε : 0 < ε) (hY : ε < Y)
    {T : Lp ℝ 2 (measK k ε Y) →L[ℝ] Lp ℝ 2 (measK k ε Y)} (hT : IsFunctionOfRecency k ε Y T) :
    ∃ c : ℝ, T (ground k hε hY) = c • ground k hε hY := by
  obtain ⟨f, hf⟩ := hT
  exact ⟨_, hf 0 _ (ground_ae hε hY)⟩

/-- **The ground state `v_0` of `L_k` is not an eigenvector of `T_PT`** (`k ≠ 1`). In the coordinate
`t` it is the function `e^{(k-1)t/2}`, up to a constant, and the eigenfunctions of `T_PT` are even
or odd about the midpoint. -/
theorem ground_not_eigen_opB (hk : 0 < k) (hk1 : k ≠ 1) (hε : 0 < ε) (hY : ε < Y) (c : ℝ) :
    opB k ε Y (ground k hε hY) ≠ c • ground k hε hY := by
  intro h
  have hab := Real.log_lt_log hε hY
  set a := Real.log ε
  set b := Real.log Y
  obtain ⟨U, hU, hU1, -⟩ := opB_unitary hk.le hε hY
  have h1 : Top k 0 a b (U (ground k hε hY)) = c • U (ground k hε hY) := by
    rw [← hU1, h, map_smul]
  have h2 : U (ground k hε hY) ≠ 0 := (map_ne_zero_iff U U.injective).2 (ground_ne_zero hε hY)
  obtain ⟨n, rfl⟩ := (eigenvalue_iff hk hab 0 c).1 ⟨_, h2, h1⟩
  obtain ⟨c', hc'⟩ := eigenspace_line hk hab h1
  obtain ⟨c0, hc0, h3⟩ := exists_ground_const (k := k) hε hY
  have hS := isSubst_measK k hε hY
  have h4 : (fun t => Real.exp ((k - 1) * t / 2) * c0) =ᵐ[lebI a b]
      fun t => c' * psiFun k 0 a b n t := by
    have h5 := hU (ground k hε hY)
    rw [hc'] at h5
    filter_upwards [h5, hS.ae_iff.1 h3, Lp.coeFn_smul c' (psi k 0 a b n), psi_ae hk hab n]
      with t h6 h7 h8 h9
    rw [← h7, ← h6, h8, Pi.smul_apply, h9, smul_eq_mul]
  have h5 := (intervalMeasure_volume hab).eq_of_ae (by fun_prop)
    ((continuous_psiFun hab n).const_mul c').continuousOn h4
  have h6 := h5 a ⟨le_rfl, hab.le⟩
  have h7 := h5 b ⟨hab.le, le_rfl⟩
  have h8 := psiFun_reflect hk hab n a
  rw [add_sub_cancel_left] at h8
  rw [h8, mul_left_comm, ← h6] at h7
  have h9 : Real.exp ((k - 1) * b / 2) = Real.exp ((k - 1) * a / 2) := by
    have h10 := Real.exp_pos ((k - 1) * b / 2)
    have h11 := Real.exp_pos ((k - 1) * a / 2)
    rcases neg_one_pow_eq_or ℝ n with h12 | h12 <;> rw [h12] at h7
    · exact mul_right_cancel₀ hc0.ne' (h7.trans (one_mul _))
    · nlinarith [mul_pos h10 hc0, mul_pos h11 hc0]
  have h10 : (k - 1) * (b - a) = 0 := by linarith [Real.exp_injective h9]
  rcases mul_eq_zero.1 h10 with h11 | h11
  · exact hk1 (by linarith)
  · exact hab.ne' (by linarith)

/-- `(T_K 1)(y) = ∫_ε^Y (y + y')^{-k} y'^{k-2} dy'` is strictly decreasing in `y > 0`. -/
theorem strictAntiOn_opK_one (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    StrictAntiOn (fun y => ∫ y' in ε..Y, (y + y') ^ (-k) * y' ^ (k - 2)) (Set.Ioi 0) := by
  intro y1 h1 y2 h2 h12
  have hμ := intervalMeasure_measK k hε hY
  have := hμ.finite
  have h1 : 0 < y1 := h1
  have h2 : 0 < y2 := h2
  simp only
  rw [← integral_measK hY hε fun y' => (y1 + y') ^ (-k),
    ← integral_measK hY hε fun y' => (y2 + y') ^ (-k), ← sub_pos]
  have hc : ∀ {y : ℝ}, 0 < y → ContinuousOn (fun y' => (y + y') ^ (-k)) (Set.Icc ε Y) :=
    fun hy => ContinuousOn.rpow_const (by fun_prop) fun y' hy' =>
      .inl (add_pos hy (hε.trans_le hy'.1)).ne'
  have hi : ∀ {y : ℝ}, 0 < y → Integrable (fun y' => (y + y') ^ (-k)) (measK k ε Y) := fun hy => by
    obtain ⟨C, hC⟩ := hμ.bound (hc hy)
    exact Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) C hC
  have hlt : ∀ y' ∈ Set.Icc ε Y, 0 < (y1 + y') ^ (-k) - (y2 + y') ^ (-k) := fun y' hy' =>
    sub_pos.2 (Real.rpow_lt_rpow_of_neg (add_pos h1 (hε.trans_le hy'.1)) (by linarith)
      (by linarith))
  rw [← integral_sub (hi h1) (hi h2)]
  exact hμ.integral_pos (t := ε) ((hc h1).sub (hc h2)) ((hi h1).sub (hi h2))
    (hμ.ae_mem.mono fun y' hy' => (hlt y' hy').le) ⟨le_rfl, hY.le⟩ (hlt ε ⟨le_rfl, hY.le⟩).ne'

lemma exists_mem_Ioo_of_ae {μ : Measure ℝ} (hμ : IntervalMeasure μ a b) {p : ℝ → Prop}
    (h : ∀ᵐ y ∂μ, p y) {c d : ℝ} (hc : a ≤ c) (hcd : c < d) (hd : d ≤ b) :
    ∃ y ∈ Set.Ioo c d, p y := by
  by_contra! hn
  exact hμ.pos c d hc hcd hd (measure_mono_null (fun y hy => hn y hy) (ae_iff.1 h))

/-- **The ground state `v_0` of `L_k` is not an eigenvector of `T_K`**: it is constant, and `T_K 1`
is strictly decreasing. This holds for every `k > 0`. -/
theorem ground_not_eigen_opK (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) (c : ℝ) :
    opK k ε Y (ground k hε hY) ≠ c • ground k hε hY := by
  intro h
  have hμ := intervalMeasure_measK k hε hY
  obtain ⟨c0, hc0, h3⟩ := exists_ground_const (k := k) hε hY
  set F : ℝ → ℝ := fun y => ∫ y' in ε..Y, (y + y') ^ (-k) * y' ^ (k - 2) with hF
  have h4 : ∀ᵐ y ∂(measK k ε Y), F y = c := by
    have h5 := opK_ae hk.le hε hY (ground k hε hY)
    rw [h] at h5
    filter_upwards [h5, Lp.coeFn_smul c (ground k hε hY), h3] with y h6 h7 h8
    rw [h7, Pi.smul_apply, h8, smul_eq_mul, integral_congr_ae (g := fun y' => (y + y') ^ (-k) * c0)
      (h3.mono fun y' hy' => by simp only [hy']), integral_mul_const,
      integral_measK hY hε fun y' => (y + y') ^ (-k)] at h6
    exact (mul_right_cancel₀ hc0.ne' h6).symm
  obtain ⟨m, hm1, hm2⟩ := exists_between hY
  obtain ⟨y1, h5, h6⟩ := exists_mem_Ioo_of_ae hμ h4 le_rfl hm1 hm2.le
  obtain ⟨y2, h7, h8⟩ := exists_mem_Ioo_of_ae hμ h4 hm1.le hm2 le_rfl
  have h9 := strictAntiOn_opK_one hk hε hY (Set.mem_Ioi.2 (hε.trans h5.1))
    (Set.mem_Ioi.2 ((hε.trans hm1).trans h7.1)) (h5.2.trans h7.1)
  exact absurd (h8.trans h6.symm) h9.ne

/-- **Theorem 7.6(b), second sentence, for `T_PT`.** For `k ≠ 1`, in particular for `k > 1`, the
operator `T_PT` on a bounded history does not commute with `L_k`, and it is not a function of `L_k`.
-/
theorem opB_not_commute (hk : 0 < k) (hk1 : k ≠ 1) (hε : 0 < ε) (hY : ε < Y) :
    ¬ CommutesWithRecency k ε Y (opB k ε Y) ∧ ¬ IsFunctionOfRecency k ε Y (opB k ε Y) :=
  ⟨fun h => (h.ground_eigen hε hY).elim (ground_not_eigen_opB hk hk1 hε hY),
    fun h => (h.ground_eigen hε hY).elim (ground_not_eigen_opB hk hk1 hε hY)⟩

/-- **Theorem 7.6(b), second sentence, for `T_K`.** The operator `T_K` on a bounded history does not
commute with `L_k`, and it is not a function of `L_k`. -/
theorem opK_not_commute (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ¬ CommutesWithRecency k ε Y (opK k ε Y) ∧ ¬ IsFunctionOfRecency k ε Y (opK k ε Y) :=
  ⟨fun h => (h.ground_eigen hε hY).elim (ground_not_eigen_opK hk hε hY),
    fun h => (h.ground_eigen hε hY).elim (ground_not_eigen_opK hk hε hY)⟩

/-! ### Remark 7.4 -/

/-- `V` is an eigenvector of `L_k`: it is not `0`, it lies in the domain, and `L_k V = l V` for some
number `l`. -/
def IsRecencyEigenvector (k ε Y : ℝ) (V : Lp ℝ 2 (measK k ε Y)) : Prop :=
  V ≠ 0 ∧ ∃ (l : ℝ) (u u' : ℝ → ℝ), RecencyDom k ε Y u u' ∧ V =ᵐ[measK k ε Y] u ∧
    recencyOp k u' =ᵐ[measK k ε Y] fun y => l * u y

/-- An eigenvector of `L_k` that is not orthogonal to the ground state is a multiple of it. -/
lemma IsRecencyEigenvector.eq_smul_ground (hε : 0 < ε) (hY : ε < Y) {V : Lp ℝ 2 (measK k ε Y)}
    (hV : IsRecencyEigenvector k ε Y V) (h : ⟪V, ground k hε hY⟫_ℝ ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ V = c • ground k hε hY := by
  obtain ⟨hV0, l, u, u', h1, h2, h3⟩ := hV
  have h4 := h1.pip_op_phi hε hY 0
  rw [RecencyOperator.lam_zero, zero_mul, RecencyOperator.pip_eq hε hY] at h4
  have h5 : l * ⟪V, ground k hε hY⟫_ℝ = 0 := by
    rw [inner_eq_integral, ← integral_const_mul, ← h4]
    refine integral_congr_ae ?_
    filter_upwards [h2, h3, ground_ae (k := k) hε hY] with y h6 h7 h8
    rw [h6, h7, h8, mul_assoc]
  have hl : l = 0 := (mul_eq_zero.1 h5).resolve_right h
  obtain ⟨c, hc⟩ := ShadowTokens.eq_smul_ground hε hY h1 h2 (h3.trans (.of_forall fun y => by
    simp [hl]))
  exact ⟨c, fun h => hV0 (by rw [hc, h, zero_smul]), hc⟩

/-- Orthonormal bases of eigenvectors of `L_k` exist: the normalized `v_n` form one. -/
theorem exists_recency_eigenbasis (k : ℝ) (hε : 0 < ε) (hY : ε < Y) :
    ∃ e : HilbertBasis ℕ ℝ (Lp ℝ 2 (measK k ε Y)), ∀ n, IsRecencyEigenvector k ε Y (e n) ∧
      e n =ᵐ[measK k ε Y] phi k ε Y n := by
  have hb := RecencyOperator.isL2Basis_phi (k := k) hε hY
  refine ⟨hb.basis, fun n => ⟨⟨hb.basis.orthonormal.ne_zero n, ?_⟩, hb.coeFn_basis n⟩⟩
  obtain ⟨u', h1, h2⟩ := RecencyOperator.recencyDom_phi (k := k) hε hY n
  exact ⟨_, _, u', h1, hb.coeFn_basis n, (RecencyOperator.ae_muP_iff hε).2 h2⟩

/-- **Remark 7.4, first sentence.** On `[ε, Y]` neither kernel operator shares an eigenbasis with
`L_k` (`k > 1`): in every orthonormal basis of `L²([ε, Y], μ_k)` that consists of eigenvectors of
`L_k` there is a vector that is not an eigenvector of `T_PT`, and one that is not an eigenvector of
`T_K`. It is the multiple of the ground state `v_0`, which such a basis contains because the
eigenvalue `0` is simple. -/
theorem no_common_eigenbasis (hk : 1 < k) (hε : 0 < ε) (hY : ε < Y) {ι : Type*}
    (e : HilbertBasis ι ℝ (Lp ℝ 2 (measK k ε Y))) (he : ∀ i, IsRecencyEigenvector k ε Y (e i)) :
    (∃ i, ∀ c : ℝ, opB k ε Y (e i) ≠ c • e i) ∧ ∃ i, ∀ c : ℝ, opK k ε Y (e i) ≠ c • e i := by
  have h1 : ∃ i, ⟪e i, ground k hε hY⟫_ℝ ≠ 0 := by
    by_contra! h
    refine ground_ne_zero (k := k) hε hY (e.repr.injective ?_)
    ext i
    rw [e.repr_apply_apply, h i, map_zero]; rfl
  obtain ⟨i, hi⟩ := h1
  obtain ⟨c, hc, h2⟩ := (he i).eq_smul_ground hε hY hi
  have key : ∀ T : Lp ℝ 2 (measK k ε Y) →L[ℝ] Lp ℝ 2 (measK k ε Y), ∀ c' : ℝ,
      T (e i) = c' • e i → T (ground k hε hY) = c' • ground k hε hY := fun T c' h => by
    rw [h2, map_smul, smul_comm] at h
    exact smul_right_injective _ hc h
  exact ⟨⟨i, fun c' h => ground_not_eigen_opB (by linarith) hk.ne' hε hY c' (key _ c' h)⟩,
    ⟨i, fun c' h => ground_not_eigen_opK (by linarith) hε hY c' (key _ c' h)⟩⟩

/-- **Remark 7.4, the measure deformation bridge.** The unitary map `(U f)(t) = e^{(k-1)t/2} f(e^t)`
carries `T_K` to `D T_PT D`, where `D` is the multiplication by `e^{-t/2}`. -/
theorem deformation_bridge (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) :
    ∃ U : Lp ℝ 2 (measK k ε Y) ≃ₗᵢ[ℝ] Lp ℝ 2 (lebI (Real.log ε) (Real.log Y)),
      (∀ f, U f =ᵐ[lebI (Real.log ε) (Real.log Y)]
        fun t => Real.exp ((k - 1) * t / 2) * f (Real.exp t)) ∧
      (∀ f, mulD 1 (Real.log ε) (Real.log Y) f =ᵐ[lebI (Real.log ε) (Real.log Y)]
        fun t => Real.exp (-t / 2) * f t) ∧
      ∀ f, U (opK k ε Y f) = mulD 1 (Real.log ε) (Real.log Y)
        (Top k 0 (Real.log ε) (Real.log Y) (mulD 1 (Real.log ε) (Real.log Y) (U f))) := by
  obtain ⟨U, h1, h2⟩ := opK_unitary hk.le hε hY
  refine ⟨U, h1, fun f => ?_, fun f => ?_⟩
  · filter_upwards [mulD_ae 1 (Real.log ε) (Real.log Y) f] with t ht
    rw [ht, neg_one_mul]
  · have h3 := Top_factor k 0 1 (Real.log ε) (Real.log Y)
    rw [zero_add] at h3
    rw [h2, h3]; rfl

/-- **Remark 7.4.** The strict ordering `F_0 > F_1 > ⋯` holds along the whole deformation
`T_α = D_α T_PT D_α`, `D_α = e^{-αt/2}`, for every real `α`. -/
theorem hierarchy_along_deformation (hk : 0 < k) (hab : a < b) (α : ℝ) {l : ℝ} (hl : 0 < l) :
    Top k α a b = mulD α a b ∘L Top k 0 a b ∘L mulD α a b ∧
      StrictAnti fun n => fid (sigma k α a b n) l := by
  refine ⟨?_, fidelity_hierarchy hk hab α hl⟩
  have := Top_factor k 0 α a b
  rwa [zero_add] at this

/-- **Remark 7.4, lower bounds.** With `Y = 1`, or `Y ≤ 1`, every eigenvalue of `T_PT` is below that
of `T_K` with the same index, so every fidelity of `T_PT` is a lower bound for that of `T_K` at the
same `λ`. The inequalities are strict. -/
theorem fidelity_lower_bound (hk : 0 < k) (hε : 0 < ε) (hY : ε < Y) (hY1 : Y ≤ 1) {l : ℝ}
    (hl : 0 < l) (n : ℕ) :
    sigma k 0 (Real.log ε) (Real.log Y) n < sigma k 1 (Real.log ε) (Real.log Y) n ∧
      fid (sigma k 0 (Real.log ε) (Real.log Y) n) l <
        fid (sigma k 1 (Real.log ε) (Real.log Y) n) l := by
  have hab := Real.log_lt_log hε hY
  have hb : Real.log Y ≤ 0 := Real.log_nonpos (hε.trans hY).le hY1
  exact ⟨sigma_lt_sigma_of_alpha hk hab hb zero_lt_one n, fid_pt_lt_fid_K hk hab hb hl n⟩

/-! ### Lemma 7.5 and Theorem 7.6(i), (ii) -/

/-- **Lemma 7.5 (strict monotonicity).** `σ̂(ξ) = |Γ(k/2 + iξ)|² / Γ(k)` is strictly decreasing for
`ξ ≥ 0`, and strictly decreasing in `|ξ|` on the whole line. -/
theorem symbol_strictAnti (hk : 0 < k) :
    StrictAntiOn (fun ξ : ℝ => ‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k)
      (Set.Ici 0) ∧ ∀ ξ η : ℝ, |ξ| < |η| →
        ‖Complex.Gamma (k / 2 + η * Complex.I)‖ ^ 2 / Real.Gamma k <
          ‖Complex.Gamma (k / 2 + ξ * Complex.I)‖ ^ 2 / Real.Gamma k :=
  ⟨symb_strictAntiOn hk, fun _ _ => symb_lt_symb hk⟩

/-- **Theorem 7.6(i).** On `[a, b]` the eigenvalues of `T_PT` are positive and simple, and
`F_n = σ_n / (σ_n + λ)` is strictly decreasing in `n`. Each `σ_n` is below `σ̂(0) = Γ(k/2)²/Γ(k)`,
depends on the length `L` of the interval only, increases with `L`, and tends to `σ̂(0)` as
`L → ∞`. -/
theorem bounded_spectrum (hk : 0 < k) (hab : a < b) {l : ℝ} (hl : 0 < l) :
    StrictAnti (sigma k 0 a b) ∧ (∀ n, 0 < sigma k 0 a b n) ∧
      (∀ n u, Top k 0 a b u = sigma k 0 a b n • u → ∃ c : ℝ, u = c • psi k 0 a b n) ∧
      StrictAnti (fun n => fid (sigma k 0 a b n) l) ∧
      (∀ n, sigma k 0 a b n < Real.Gamma (k / 2) ^ 2 / Real.Gamma k) ∧
      (∀ n a' b', b' - a' = b - a → sigma k 0 a' b' n = sigma k 0 a b n) ∧
      (∀ n a' b', b - a < b' - a' → sigma k 0 a b n < sigma k 0 a' b' n) ∧
      ∀ n, Tendsto (fun L => sigma k 0 a (a + L) n) atTop
        (𝓝 (Real.Gamma (k / 2) ^ 2 / Real.Gamma k)) := by
  refine ⟨sigma_strictAnti hk hab 0, sigma_pos hk hab 0, fun n u h => eigenspace_line hk hab h,
    fidelity_hierarchy hk hab 0 hl, fun n => ?_, fun n a' b' h => ?_,
    fun n a' b' h => sigma_lt_of_length hk hab h n, fun n => ?_⟩
  · rw [← symb_zero]; exact sigma_lt_symb hk hab n
  · rw [sigma_zero_eq hk (show a' < b' by linarith), sigma_zero_eq hk hab, h]
  · rw [← symb_zero]
    refine (sigma_tendsto_symb hk n).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [sigma_zero_eq hk (show a < a + L by linarith), add_sub_cancel_left]

/-- **Theorem 7.6(ii) (geometric decay).** Let `L = b - a`. If `ρ > 1` and
`β = (ρ - ρ⁻¹) L / 4 < π`, then `σ_n ≤ (2L / (ρ - 1)) (2 cos(β/2))^{-k} ρ^{1-n}` for `n ≥ 1`. -/
theorem geometric_decay (hk : 0 < k) (hab : a < b) {ρ β : ℝ} (hρ : 1 < ρ)
    (hβ : β = (ρ - ρ⁻¹) * (b - a) / 4) (hβ1 : β < Real.pi) {n : ℕ} (hn : 1 ≤ n) :
    sigma k 0 a b n ≤
      2 * (b - a) / (ρ - 1) * (2 * Real.cos (β / 2)) ^ (-k) * ρ ^ (1 - n : ℤ) := by
  subst hβ
  exact sigma_decay hk hab hρ hβ1 hn

end ShadowTokens
