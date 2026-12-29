/-
"Shadow Tokens: Mathematical Proofs", Theorem 5.1(a), (b), the first half of (c), and Theorem 6.1,
with the truncation `g^(r) = ∑_{n<r} c_n v_n` in the eigenfunctions of the recency operator `L_k`.

The proofs are in the library `RecencyOperator`; this file puts them in the form of the paper, for
functions with values in `ℝ^d`. Theorem 5.1(b) needs `r ≥ 1`: the eigenvalue of index `0` is `0` and
is not given by the formula in (c), and for `r = 0` the constant function is a counterexample.
-/
import RecencyOperator.Truncation
import RecencyOperator.Isolation
import ShadowTokens.Accumulate

namespace ShadowTokens

open Real MeasureTheory Set Filter Topology
open RecencyOperator hiding step truncation

variable {k ε Y : ℝ} {d : ℕ}

/-- `‖g‖² = ∫_ε^Y ‖g(y)‖² y^{k-2} dy` for `g : [ε, Y] → ℝ^d`. -/
noncomputable def normSq (k ε Y : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y in ε..Y, ‖g y‖ ^ 2 * y ^ (k - 2)

/-- The coefficient `c_n = ⟨g, v_n⟩_{μ_k} ∈ ℝ^d` on the normalized eigenfunction `v_n` of `L_k`. -/
noncomputable def robinCoeff (k ε Y : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    EuclideanSpace ℝ (Fin d) := coeff k ε Y (phi k ε Y n) g

/-- The truncation `g^(r) = ∑_{n=0}^{r-1} c_n v_n`. -/
noncomputable def robinTrunc (k ε Y : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin d)) (r : ℕ) (y : ℝ) :
    EuclideanSpace ℝ (Fin d) := ∑ n ∈ Finset.range r, phi k ε Y n y • robinCoeff k ε Y g n

lemma robinCoeff_eq (g : ℝ → EuclideanSpace ℝ (Fin d)) : robinCoeff k ε Y g = vcoeff k ε Y g :=
  funext fun n => (vcoeff_eq_coeff g n).symm

lemma sub_robinTrunc (g : ℝ → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    (fun y => g y - robinTrunc k ε Y g r y) = remainder k ε Y g r := by
  funext y
  simp only [robinTrunc, remainder, robinCoeff_eq]

/-! ### Theorem 5.1 -/

/-- **Theorem 5.1(a) (Parseval).** `‖g - g^(r)‖² = ∑_{n ≥ r} ‖c_n‖²` for `g ∈ L²([ε, Y], μ_k; ℝ^d)`.
-/
theorem truncation_parseval (hε : 0 < ε) (hY : ε < Y) {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : MemLp g 2 (muP k ε Y)) (r : ℕ) :
    HasSum (fun n => ‖robinCoeff k ε Y g (n + r)‖ ^ 2)
      (normSq k ε Y fun y => g y - robinTrunc k ε Y g r y) := by
  rw [normSq, robinCoeff_eq]
  simp_rw [congrFun (sub_robinTrunc g r) _]
  exact hasSum_remainder hε hY hg r

/-- **Theorem 5.1(b).** If `g` lies in the domain of `L_k^m`, `w = L_k^m g`, and `r ≥ 1`, then
`‖g - g^(r)‖² ≤ λ_r^{-2m} ‖L_k^m g‖²`. The condition `r ≥ 1` is needed; see
`truncation_bound_zero`. -/
theorem truncation_bound (hε : 0 < ε) (hY : ε < Y) {m r : ℕ} (hr : 1 ≤ r)
    {g w : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, IsIter k ε Y m (fun y => g y i) (fun y => w y i)) :
    normSq k ε Y (fun y => g y - robinTrunc k ε Y g r y) ≤
      (lam k (log (Y / ε)) r ^ (2 * m))⁻¹ * normSq k ε Y w := by
  have h1 := (RecencyOperator.truncation hε hY hr h).2
  rw [normSq, normSq, inv_mul_eq_div]
  simp_rw [congrFun (sub_robinTrunc g r) _]
  exact h1

/-- **Theorem 5.1(b) for `m = 1`**: if `g`, with the derivative `g'`, lies in the domain of `L_k`
and `r ≥ 1`, then `‖g - g^(r)‖² ≤ λ_r⁻² ‖L_k g‖²`. -/
theorem truncation_bound_one (hε : 0 < ε) (hY : ε < Y) {r : ℕ} (hr : 1 ≤ r)
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, RecencyDom k ε Y (fun y => g y i) (fun y => g' y i)) :
    normSq k ε Y (fun y => g y - robinTrunc k ε Y g r y) ≤
      (lam k (log (Y / ε)) r ^ 2)⁻¹ *
        ∑ i, ∫ y in ε..Y, recencyOp k (fun y => g' y i) y ^ 2 * y ^ (k - 2) := by
  set w : ℝ → EuclideanSpace ℝ (Fin d) := fun y =>
    WithLp.toLp 2 fun i => recencyOp k (fun y => g' y i) y with hw
  have h1 := truncation_bound (g := g) (w := w) (m := 1) hε hY hr fun i =>
    .succ .rfl (h i) (.zero (h i).sq .rfl)
  refine h1.trans (le_of_eq ?_)
  rw [normSq, integral_norm_sq_muP hε hY,
    IsL2Basis.integral_norm_sq (memLp_piLp_iff.2 fun i => (h i).sq)]
  simp only [mul_one]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => integral_muP hε hY _)

/-- `L_k^{m+1} 1 = 0`: the constant function `1` lies in the domain of every power of `L_k`. -/
lemma isIter_one (hY : ε < Y) (m : ℕ) :
    IsIter k ε Y (m + 1) (fun _ => 1) fun _ => 0 := by
  have h1 : recencyOp k (fun _ => 0) = fun _ => 0 := by
    funext y; simp [recencyOp]
  have hd : ∀ c : ℝ, RecencyDom k ε Y (fun _ => c) fun _ => 0 := fun c => by
    refine ⟨fun y _ => hasDerivWithinAt_const _ _ _, ?_, ?_, rfl, rfl⟩
    · simp only [mul_zero]
      exact ac_of_hasDerivAt hY.le (f' := fun _ => 0) (fun t => hasDerivAt_const _ _)
        continuous_const
    · rw [h1]; exact MemLp.zero'
  have h0 : ∀ m : ℕ, IsIter k ε Y m (fun _ => 0) fun _ => 0 := fun m => by
    induction m with
    | zero => exact .zero MemLp.zero' .rfl
    | succ m ih => exact .succ .rfl (hd 0) (by rwa [h1])
  exact .succ .rfl (hd 1) (by rw [h1]; exact h0 m)

/-- **The bound of Theorem 5.1(b) fails for `r = 0`**, for every `m ≥ 1`. The constant function
`g = 1` lies in the domain of `L_k^m`, with `L_k^m g = 0`, and `‖g - g^(0)‖² = ‖g‖² > 0`; so no
constant in place of `λ_0^{-2m}` would do. -/
theorem truncation_bound_zero (hε : 0 < ε) (hY : ε < Y) {m : ℕ} (hm : 1 ≤ m) :
    ∃ g w : ℝ → EuclideanSpace ℝ (Fin 1), (∀ i, IsIter k ε Y m (fun y => g y i) (fun y => w y i)) ∧
      ∀ C : ℝ, C * normSq k ε Y w < normSq k ε Y fun y => g y - robinTrunc k ε Y g 0 y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  refine ⟨fun _ => EuclideanSpace.single 0 1, fun _ => 0, fun i => ?_, fun C => ?_⟩
  · have e : i = 0 := Subsingleton.elim _ _
    subst e
    simpa using isIter_one hY m
  · simpa [normSq, robinTrunc] using (truncation_zero (k := k) hε hY).2.1

/-- **Theorem 5.1(c), first half.** For `r ≥ 1`, `λ_r = (k-1)²/4 + r²π²/L²`, so
`λ_r^{-2m} ≤ (L/(rπ))^{4m}`, and the bound in (b) is `O(r^{-4m})`. -/
theorem truncation_rate (hε : 0 < ε) (hY : ε < Y) {m r : ℕ} (hr : 1 ≤ r)
    {g w : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, IsIter k ε Y m (fun y => g y i) (fun y => w y i)) :
    lam k (log (Y / ε)) r = (k - 1) ^ 2 / 4 + r ^ 2 * π ^ 2 / log (Y / ε) ^ 2 ∧
      normSq k ε Y (fun y => g y - robinTrunc k ε Y g r y) ≤
        (log (Y / ε) / π) ^ (4 * m) * normSq k ε Y w / r ^ (4 * m) := by
  refine ⟨lam_of_ne_zero k _ (by omega), ?_⟩
  have h1 := RecencyOperator.truncation_rate hε hY hr h
  rw [normSq, normSq]
  simp_rw [congrFun (sub_robinTrunc g r) _]
  refine h1.trans (le_of_eq ?_)
  rw [← div_div, div_right_comm, div_pow _ (r : ℝ)]
  ring

/-! ### Theorem 6.1 -/

lemma memLp_smul_phi (hε : 0 < ε) (hY : ε < Y) (n : ℕ) (c : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun y => phi k ε Y n y • c) 2 (muP k ε Y) := by
  rw [memLp_piLp_iff]
  exact fun i => by simpa [mul_comm] using ((isL2Basis_phi hε hY).memLp n).const_mul (c i)

lemma memLp_robinTrunc (hε : 0 < ε) (hY : ε < Y) (g : ℝ → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    MemLp (robinTrunc k ε Y g r) 2 (muP k ε Y) :=
  memLp_finsetSum _ fun n _ => memLp_smul_phi hε hY n _

lemma robinCoeff_sub (hε : 0 < ε) (hY : ε < Y) {f g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f 2 (muP k ε Y)) (hg : MemLp g 2 (muP k ε Y)) (n : ℕ) :
    robinCoeff k ε Y (fun y => f y - g y) n = robinCoeff k ε Y f n - robinCoeff k ε Y g n := by
  have hb := isL2Basis_phi (k := k) hε hY
  simp only [robinCoeff_eq, vcoeff_eq hε hY]
  rw [← integral_sub (hb.integrable_smul hf n) (hb.integrable_smul hg n)]
  exact integral_congr_ae (.of_forall fun y => by simp only [smul_sub])

/-- The truncation keeps the coefficients of index `< r` and removes the others. -/
theorem robinCoeff_trunc (hε : 0 < ε) (hY : ε < Y) (g : ℝ → EuclideanSpace ℝ (Fin d)) (r n : ℕ) :
    robinCoeff k ε Y (robinTrunc k ε Y g r) n = if n < r then robinCoeff k ε Y g n else 0 := by
  have hb := isL2Basis_phi (k := k) hε hY
  ext i
  have h1 := hb.coeff_apply (memLp_robinTrunc hε hY g r) n i
  rw [robinCoeff_eq, vcoeff_eq hε hY, h1]
  have h2 : ∀ y, robinTrunc k ε Y g r y i =
      ∑ m ∈ Finset.range r, robinCoeff k ε Y g m i * phi k ε Y m y := fun y => by
    simp [robinTrunc, WithLp.ofLp_sum, Finset.sum_apply, mul_comm]
  simp_rw [h2]
  rw [hb.coeff_sum]
  split_ifs <;> rfl

/-- **Theorem 6.1(a) (Bessel).** `‖R_0‖ ≤ ‖R‖` for `R_0 = ⟨R, v_0⟩`. -/
theorem ground_state_bessel (hε : 0 < ε) (hY : ε < Y) {R : ℝ → EuclideanSpace ℝ (Fin d)}
    (hR : MemLp R 2 (muP k ε Y)) : ‖robinCoeff k ε Y R 0‖ ≤ √(normSq k ε Y R) := by
  have h := truncation_parseval hε hY hR 0
  simp only [robinTrunc, Finset.range_zero, Finset.sum_empty, sub_zero, add_zero] at h
  exact le_sqrt_of_sq_le (h.summable.le_tsum 0 (fun n _ => sq_nonneg _) |>.trans_eq h.tsum_eq)

/-- The part `R_⊥ = R - v_0 R_0` is orthogonal to `v_0`. -/
theorem perp_orthogonal (hε : 0 < ε) (hY : ε < Y) {R : ℝ → EuclideanSpace ℝ (Fin d)}
    (hR : MemLp R 2 (muP k ε Y)) :
    robinCoeff k ε Y (fun y => R y - phi k ε Y 0 y • robinCoeff k ε Y R 0) 0 = 0 := by
  have h1 : (fun y => phi k ε Y 0 y • robinCoeff k ε Y R 0) = robinTrunc k ε Y R 1 := by
    funext y; simp [robinTrunc]
  have h2 := robinCoeff_sub hε hY hR (memLp_robinTrunc hε hY R 1) 0
  rw [robinCoeff_trunc hε hY, ite_eq_left one_pos, sub_self] at h2
  rw [← h2]
  simp [robinTrunc]

/-- **Theorem 6.1(b) (gap coercivity).** Write `R = v_0 R_0 + R_⊥`. For `R` in the form domain of
`L_k`, `‖R_⊥‖² ≤ λ_1⁻¹ ⟨L_k R, R⟩`, where `⟨L_k R, R⟩` is the energy `∫ y^k ‖R'‖² dy`. -/
theorem ground_state_gap (hε : 0 < ε) (hY : ε < Y) {R : ℝ → EuclideanSpace ℝ (Fin d)}
    (hR : FormDom k ε Y R) :
    normSq k ε Y (fun y => R y - phi k ε Y 0 y • robinCoeff k ε Y R 0) ≤
      (lam k (log (Y / ε)) 1)⁻¹ * energy k ε Y R := by
  have h := remainder_le_energy hε hY hR one_ne_zero
  rw [inv_mul_eq_div]
  refine le_trans (le_of_eq ?_) h
  simp [normSq, remainder, robinCoeff_eq]

/-- For `R` in the domain of `L_k` the energy is the inner product `⟨L_k R, R⟩_{μ_k}`, the sum over
the components of `∫ (L_k R_i) R_i y^{k-2} dy`. -/
theorem energy_eq_inner_op (hε : 0 < ε) (hY : ε < Y) {R R' : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, RecencyDom k ε Y (fun y => R y i) (fun y => R' y i)) :
    FormDom k ε Y R ∧ energy k ε Y R =
      ∑ i, ∫ y in ε..Y, recencyOp k (fun y => R' y i) y * R y i * y ^ (k - 2) := by
  have hac : AbsolutelyContinuousOnInterval R ε Y :=
    ac_of_apply fun i => ((h i).ac_fun hε hY).1
  obtain ⟨h1, h2⟩ := ac_apply hY hac
  have hsum : ∀ᵐ y ∂volume.restrict (Ioc ε Y),
      ∑ i, y ^ k * ‖deriv (fun y => R y i) y‖ ^ 2 = y ^ k * ‖deriv R y‖ ^ 2 := by
    filter_upwards [h2] with y hy
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hy i]
  have hF : FormDom k ε Y R := by
    refine ⟨hac, ?_⟩
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le]
    have h3 : Integrable (fun y => ∑ i, y ^ k * ‖deriv (fun y => R y i) y‖ ^ 2)
        (volume.restrict (Ioc ε Y)) := integrable_finsetSum _ fun i _ => by
      have := ((h i).formDom hε hY).int
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le] at this
    exact h3.congr hsum
  refine ⟨hF, ?_⟩
  rw [(hF.apply hε hY).2]
  exact Finset.sum_congr rfl fun i _ => (h i).energy_eq_pip hε hY

/-- **Theorem 6.1(c) (geometric gap).** `λ_1 = (k-1)²/4 + π²/L² ≥ (k-1)²/4 > 0` for all `L > 0` and
`k > 1`. -/
theorem geometric_gap {L : ℝ} (hL : 0 < L) (hk : 1 < k) :
    lam k L 1 = (k - 1) ^ 2 / 4 + π ^ 2 / L ^ 2 ∧ (k - 1) ^ 2 / 4 ≤ lam k L 1 ∧
      0 < (k - 1) ^ 2 / 4 := by
  refine ⟨by rw [lam_of_ne_zero k L one_ne_zero]; norm_num, (lt_lam k hL one_ne_zero).le, ?_⟩
  have := sub_pos.2 hk
  positivity

/-- **Theorem 6.1(d).** For `r ≥ 1` the truncation contributes no error in the ground state: the
truncation error has the coefficient `0` on `v_0`, and for `R = g^(r) - g_true` the coefficient
`R_0` is that of `g - g_true`. -/
theorem ground_state_retained (hε : 0 < ε) (hY : ε < Y) {g gt : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : MemLp g 2 (muP k ε Y)) (hgt : MemLp gt 2 (muP k ε Y)) {r : ℕ} (hr : 1 ≤ r) :
    robinCoeff k ε Y (fun y => g y - robinTrunc k ε Y g r y) 0 = 0 ∧
      robinCoeff k ε Y (fun y => robinTrunc k ε Y g r y - gt y) 0 =
        robinCoeff k ε Y (fun y => g y - gt y) 0 := by
  have ht := memLp_robinTrunc (k := k) hε hY g r
  constructor
  · rw [robinCoeff_sub hε hY hg ht, robinCoeff_trunc hε hY, ite_eq_left (by omega), sub_self]
  · rw [robinCoeff_sub hε hY ht hgt, robinCoeff_sub hε hY hg hgt, robinCoeff_trunc hε hY,
      ite_eq_left (by omega)]

/-- The remark after Theorem 6.1: the ground state has no energy, so the gap gives no bound for
`R_0`. For `R = v_0 c` the energy is `0` and `R_0 = c`. -/
theorem ground_state_energy_zero (hε : 0 < ε) (hY : ε < Y) (c : EuclideanSpace ℝ (Fin d)) :
    energy k ε Y (fun y => phi k ε Y 0 y • c) = 0 ∧
      robinCoeff k ε Y (fun y => phi k ε Y 0 y • c) 0 = c := by
  constructor
  · rw [energy, intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro y hy
    rw [uIcc_of_le hY.le] at hy
    have h1 : (fun y => phi k ε Y 0 y • c) =ᶠ[𝓝 y] fun _ => phi k ε Y 0 ε • c := by
      filter_upwards [lt_mem_nhds (hε.trans_le hy.1)] with z hz
      rw [phi_zero hε hY hz, phi_zero hε hY hε]
    simp [h1.deriv_eq]
  have hb := isL2Basis_phi (k := k) hε hY
  ext i
  have h1 := hb.coeff_apply (memLp_smul_phi hε hY 0 c) 0 i
  rw [robinCoeff_eq, vcoeff_eq hε hY, h1]
  have h2 : ∀ y, (phi k ε Y 0 y • c) i * phi k ε Y 0 y =
      c i * (phi k ε Y 0 y * phi k ε Y 0 y) := fun y => by
    rw [PiLp.smul_apply, smul_eq_mul]; ring
  simp_rw [h2]
  rw [integral_const_mul, hb.ortho]
  simp

end ShadowTokens
