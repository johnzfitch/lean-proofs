/-
"Scoped Spectral Memory", Proposition 5.1(a) and (b): what `k` and `λ` trade.

A scope holds `N` units equally spaced in time by `Δt`, and the unit `j` is `j` steps older than the
newest one, so its age is `j Δt`. Its weight is `ρ^j / (1 + ρ + ⋯ + ρ^{N-1})` with
`ρ = e^{-α(2-k)Δt}`. The file bounds the effect of a change in one unit by `w_j F_0`, shows that the
factor for the newest unit decreases in `k` and in `λ`, and that `F_0` does too. For the oldest unit
the weight increases in `k`, and the factor can increase.
-/
import ScopedMemory.Influence

namespace ScopedMemory

open MeasureTheory EichlerKernel Finset Filter Topology
open scoped InnerProductSpace

variable {d : ℕ} (s : Scope) {α Δt : ℝ} {N : ℕ}

/-! ### The weights of equally spaced units -/

/-- The ages of units equally spaced in time by `Δt`; the unit `0` is the newest one. -/
def Scope.spaced (Δt : ℝ) (j : ℕ) : ℝ := j * Δt

/-- For equally spaced units `w_j = ρ^j / (1 + ρ + ⋯ + ρ^{N-1})`, `ρ = e^{-α(2-k)Δt}`. -/
theorem Scope.weight_spaced (α Δt : ℝ) (N j : ℕ) : s.weight α (spaced Δt) N j =
    Real.exp (-(α * (2 - s.k) * Δt)) ^ j /
      ∑ i ∈ range N, Real.exp (-(α * (2 - s.k) * Δt)) ^ i := by
  have h : (fun i => Real.exp (-(α * spaced Δt i)) ^ (2 - s.k)) =
      GroundState.petersson α Δt s.k := by
    funext i
    rw [GroundState.petersson, GroundState.recency, spaced]
    congr 3; ring
  rw [weight, h, GroundState.petersson_eq]
  rfl

/-- **Proposition 5.1(a), the newest weight**: `w = (1 + ρ + ⋯ + ρ^{N-1})⁻¹`. -/
theorem Scope.newest_weight (α Δt : ℝ) (N : ℕ) : s.weight α (spaced Δt) N 0 =
    (∑ i ∈ range N, Real.exp (-(α * (2 - s.k) * Δt)) ^ i)⁻¹ := by
  rw [weight_spaced, pow_zero, one_div]

/-- **Proposition 5.1(a), `k = 2`**: all weights are `1/N`. -/
theorem Scope.weight_two (hk : s.k = 2) (α Δt : ℝ) (N j : ℕ) :
    s.weight α (spaced Δt) N j = 1 / N := by
  rw [weight_spaced, hk]
  simp

/-! ### Changing one unit -/

lemma Scope.combined_update (α : ℝ) (age : ℕ → ℝ) {j : ℕ} (hj : j < N) (g : ℕ → Signal d s)
    (e : Signal d s) : s.combined α age N (Function.update g j (g j + e)) =
      s.combined α age N g + s.weight α age N j • e := by
  have h : ∀ i, s.weight α age N i • Function.update g j (g j + e) i =
      s.weight α age N i • g i + if i = j then s.weight α age N j • e else 0 := by
    intro i
    split_ifs with hi
    · rw [hi, Function.update_self, smul_add]
    · rw [Function.update_of_ne hi, add_zero]
  simp only [combined, h, sum_add_distrib, sum_ite_eq', mem_range, hj, ite_true]

/-- **Proposition 5.1(a), stability.** Changing unit `j` by `e` changes the reconstruction by at
most `w_j F_0 ‖e‖`, whatever the injected parent shadow is. The units need not be equally spaced
here. -/
theorem Scope.unit_change_le {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (J : P →L[ℝ] Signal d s) (G : P) (α : ℝ) (age : ℕ → ℝ) {j : ℕ} (hj : j < N)
    (g : ℕ → Signal d s) (e : Signal d s) :
    ‖s.recon J (s.combined α age N (Function.update g j (g j + e))) G -
      s.recon J (s.combined α age N g) G‖ ≤ s.weight α age N j * s.F 0 * ‖e‖ := by
  have hw := (s.weight_spec α age (Nat.ne_zero_of_lt hj)).1 j
  rw [recon_sub, sub_self, map_zero, add_zero, combined_update s α age hj, add_sub_cancel_left,
    map_smul, norm_smul, Real.norm_of_nonneg hw.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (s.norm_vA_le e) hw.le

/-- The bound of `unit_change_le` is reached for a change `e(t) = ψ_0(t) v` in the identity
component. -/
theorem Scope.unit_change_attained {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (J : P →L[ℝ] Signal d s) (G : P) (α : ℝ) (age : ℕ → ℝ) {j : ℕ} (hj : j < N)
    (g : ℕ → Signal d s) (v : Vec d) :
    ‖s.recon J (s.combined α age N (Function.update g j (g j + tensor v (s.ψ 0)))) G -
      s.recon J (s.combined α age N g) G‖ =
        s.weight α age N j * s.F 0 * ‖(tensor v (s.ψ 0) : Signal d s)‖ := by
  have hw := (s.weight_spec α age (Nat.ne_zero_of_lt hj)).1 j
  rw [recon_sub, sub_self, map_zero, add_zero, combined_update s α age hj, add_sub_cancel_left,
    map_smul, norm_smul, Real.norm_of_nonneg hw.le, vA_mode, norm_smul,
    Real.norm_of_nonneg (s.F_pos 0).le, mul_assoc]

/-- **A change in one unit, followed down the hierarchy** (Theorem 3.1(e) and Proposition 5.1(a)
together). If unit `j` of level `a` changes by `e`, the shadow of level `m ≥ a` changes by at most
`∏_{i=a+1}^m κ_i F_0^{(i)}` times `w_j F_0^{(a)} ‖e‖`. -/
theorem Scope.unit_change_chain {s : ℕ → Scope} {J : ∀ i, Signal d (s i) →L[ℝ] Signal d (s (i + 1))}
    {x : ∀ i, Signal d (s i)} {κ : ℕ → ℝ} {a m : ℕ} (ham : a ≤ m)
    (hJ : ∀ i, a ≤ i → i < m → ‖J i‖ ≤ κ (i + 1)) (α : ℝ) (age : ℕ → ℝ) {j : ℕ} (hj : j < N)
    (g : ℕ → Signal d (s a)) (e : Signal d (s a)) :
    ‖shadow s J (Function.update x a
        ((s a).combined α age N (Function.update g j (g j + e)))) m -
      shadow s J (Function.update x a ((s a).combined α age N g)) m‖ ≤
      (∏ i ∈ Icc (a + 1) m, κ i * (s i).F 0) *
        ((s a).weight α age N j * (s a).F 0 * ‖e‖) := by
  set y := Function.update x a ((s a).combined α age N g) with hy
  set y' := Function.update x a ((s a).combined α age N (Function.update g j (g j + e))) with hy'
  have h1 : ∀ i, i ≠ a → y' i = y i := fun i hi => by
    rw [hy, hy', Function.update_of_ne hi, Function.update_of_ne hi]
  have h2 : ∀ i, i < a → shadow s J y' i = shadow s J y i := fun i hi =>
    shadow_congr s J fun j hj => h1 j (hj.trans_lt hi).ne
  have h3 : injected J (shadow s J y') a = injected J (shadow s J y) a := by
    cases a with
    | zero => rfl
    | succ a => rw [injected, injected, h2 a (Nat.lt_succ_self a)]
  have h4 : ‖shadow s J y' a - shadow s J y a‖ ≤ (s a).weight α age N j * (s a).F 0 * ‖e‖ := by
    have h5 := (s a).unit_change_le (ContinuousLinearMap.id ℝ (Signal d (s a)))
      (injected J (shadow s J y) a) α age hj g e
    simp only [recon, ContinuousLinearMap.id_apply] at h5
    rw [shadow_eq s J y', shadow_eq s J y, h3, hy, hy', Function.update_self, Function.update_self]
    exact h5
  have hrun : IsRun s J y a m (shadow s J y') := fun i hi _ => by
    rw [← h1 (i + 1) (by omega)]; rfl
  have h6 := chain_influence hJ ham (isRun_shadow s J y a m) hrun
    (δ := shadow s J y' a - shadow s J y a) (by abel)
  refine h6.trans (mul_le_mul_of_nonneg_left h4 (prod_nonneg fun i hi => ?_))
  obtain ⟨h7, h8⟩ := mem_Icc.1 hi
  obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  exact mul_nonneg ((norm_nonneg _).trans (hJ l (by omega) (by omega))) ((s _).F_pos 0).le

/-! ### Monotonicity in `k` and `λ` -/

lemma Scope.ratio_le {α Δt k k' : ℝ} (hα : 0 ≤ α * Δt) (h : k ≤ k') :
    Real.exp (-(α * (2 - k) * Δt)) ≤ Real.exp (-(α * (2 - k') * Δt)) :=
  Real.exp_le_exp.2 (by nlinarith)

lemma Scope.ratio_lt {α Δt k k' : ℝ} (hα : 0 < α * Δt) (h : k < k') :
    Real.exp (-(α * (2 - k) * Δt)) < Real.exp (-(α * (2 - k') * Δt)) :=
  Real.exp_lt_exp.2 (by nlinarith)

lemma Scope.geom_pos (α Δt k : ℝ) (hN : N ≠ 0) :
    0 < ∑ i ∈ range N, Real.exp (-(α * (2 - k) * Δt)) ^ i :=
  GroundState.sum_pow_pos (Real.exp_pos _) hN

variable {s} {s' : Scope}

/-- The newest weight does not increase with `k`. -/
lemma Scope.newest_weight_anti (hα : 0 ≤ α * Δt) (hN : N ≠ 0) (h : s.k ≤ s'.k) :
    s'.weight α (spaced Δt) N 0 ≤ s.weight α (spaced Δt) N 0 := by
  rw [newest_weight, newest_weight]
  exact inv_anti₀ (geom_pos α Δt s.k hN) (sum_le_sum fun i _ =>
    pow_le_pow_left₀ (Real.exp_pos _).le (ratio_le hα h) i)

/-- **Proposition 5.1(a), the newest weight is strictly decreasing in `k`** for `N ≥ 2` units and
`α, Δt > 0`. -/
theorem Scope.newest_weight_strictAnti (hα : 0 < α) (hΔ : 0 < Δt) (hN : 2 ≤ N) (h : s.k < s'.k) :
    s'.weight α (spaced Δt) N 0 < s.weight α (spaced Δt) N 0 := by
  rw [newest_weight, newest_weight]
  refine (inv_lt_inv₀ (geom_pos α Δt _ (by omega)) (geom_pos α Δt _ (by omega))).2
    (sum_lt_sum (fun i _ => pow_le_pow_left₀ (Real.exp_pos _).le
      (ratio_lt (mul_pos hα hΔ) h).le i) ⟨1, mem_range.2 (by omega), ?_⟩)
  rw [pow_one, pow_one]
  exact ratio_lt (mul_pos hα hΔ) h

/-- **Proposition 5.1(b), cost.** At a fixed span `F_0` is strictly decreasing in `k` and in `λ`, so
the relative bias `1 - F_0` is strictly increasing in both. -/
theorem Scope.F_zero_strictAnti (hL : s.L = s'.L) (hk : s.k ≤ s'.k) (hl : s.lam ≤ s'.lam)
    (hne : s.k < s'.k ∨ s.lam < s'.lam) : s'.F 0 < s.F 0 ∧ 1 - s.F 0 < 1 - s'.F 0 := by
  have h : s'.F 0 < s.F 0 := by
    have h1 := fid_zero_strictAnti s.k_pos hk s.neg_L_lt 0 s.lam_pos hl hne
    rw [hL] at h1
    rw [F, F, σ, σ, hL]
    exact h1
  exact ⟨h, by linarith⟩

variable (s) in
/-- **Proposition 5.1(b), the bias of the identity coefficient.** The filter leaves the error
`(1 - F_0) c_0` in the coefficient `c_0` on `ψ_0`. -/
theorem Scope.identity_bias (g : Signal d s) :
    coef (s.ψ 0) g - coef (s.ψ 0) (s.vA d g) = (1 - s.F 0) • coef (s.ψ 0) g := by
  rw [coef_vA, sub_smul, one_smul]

/-- **Proposition 5.1(a), the factor for the newest unit.** At a fixed span, `w F_0` for the newest
unit is strictly decreasing in `k` and in `λ`. -/
theorem Scope.newest_factor_strictAnti (hα : 0 ≤ α * Δt) (hN : N ≠ 0) (hL : s.L = s'.L)
    (hk : s.k ≤ s'.k) (hl : s.lam ≤ s'.lam) (hne : s.k < s'.k ∨ s.lam < s'.lam) :
    s'.weight α (spaced Δt) N 0 * s'.F 0 < s.weight α (spaced Δt) N 0 * s.F 0 :=
  mul_lt_mul' (newest_weight_anti hα hN hk) (F_zero_strictAnti hL hk hl hne).1 (s'.F_pos 0).le
    ((s.weight_spec α _ hN).1 0)

/-! ### The oldest unit -/

/-- The weight of the oldest unit is strictly increasing in `k`. -/
theorem Scope.oldest_weight_strictMono (hα : 0 < α) (hΔ : 0 < Δt) (hN : 2 ≤ N) (h : s.k < s'.k) :
    s.weight α (spaced Δt) N (N - 1) < s'.weight α (spaced Δt) N (N - 1) := by
  rw [weight_spaced, weight_spaced]
  set ρ := Real.exp (-(α * (2 - s.k) * Δt)) with hρ
  set ρ' := Real.exp (-(α * (2 - s'.k) * Δt)) with hρ'
  have h0 : 0 < ρ := Real.exp_pos _
  have h1 : ρ < ρ' := ratio_lt (mul_pos hα hΔ) h
  rw [div_lt_div_iff₀ (GroundState.sum_pow_pos h0 (by omega))
    (GroundState.sum_pow_pos (h0.trans h1) (by omega)), mul_sum, mul_sum]
  have key : ∀ i ∈ range N, ρ ^ (N - 1) * ρ' ^ i = ρ ^ i * ρ' ^ i * ρ ^ (N - 1 - i) ∧
      ρ' ^ (N - 1) * ρ ^ i = ρ ^ i * ρ' ^ i * ρ' ^ (N - 1 - i) := by
    intro i hi
    have h2 : N - 1 = i + (N - 1 - i) := by have := mem_range.1 hi; omega
    constructor
    · nth_rw 1 [h2]; rw [pow_add]; ring
    · nth_rw 1 [h2]; rw [pow_add]; ring
  have h3 : ∀ i, 0 < ρ ^ i * ρ' ^ i := fun i =>
    mul_pos (pow_pos h0 i) (pow_pos (h0.trans h1) i)
  refine sum_lt_sum (fun i hi => ?_) ⟨0, mem_range.2 (by omega), ?_⟩
  · rw [(key i hi).1, (key i hi).2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le h1.le _) (h3 i).le
  · rw [(key 0 (mem_range.2 (by omega))).1, (key 0 (mem_range.2 (by omega))).2]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h1 h0.le (by omega)) (h3 0)

/-- **The factor `w_j F_0` is not decreasing in `k` for every unit `j`.** Let `k < 2`. Whatever the
values of `λ` and of the spans are, and in particular if they are the same, there is a spacing for
which the factor of the oldest of `N ≥ 2` units is larger at weight `2` than at weight `k`. The last
claim of Proposition 5.1(a) is for the newest unit only. -/
theorem Scope.oldest_factor_increases (hN : 2 ≤ N) (hk : s.k < 2) (hk' : s'.k = 2) :
    ∃ Δt : ℝ, 0 < Δt ∧ s.weight 1 (spaced Δt) N (N - 1) * s.F 0 <
      s'.weight 1 (spaced Δt) N (N - 1) * s'.F 0 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h0 : 0 < 1 / (N : ℝ) * s'.F 0 := mul_pos (by positivity) (s'.F_pos 0)
  have h1 : Tendsto (fun x : ℝ => Real.exp (-((2 - s.k) * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (sub_pos.2 hk))
  obtain ⟨Δt, h2, h3⟩ := ((h1.eventually_lt_const h0).and (eventually_gt_atTop 0)).exists
  refine ⟨Δt, h3, ?_⟩
  rw [weight_two s' hk', weight_spaced, one_mul]
  set ρ := Real.exp (-((2 - s.k) * Δt)) with hρ
  have h4 : 0 < ρ := Real.exp_pos _
  have h5 : ρ ≤ 1 := Real.exp_le_one_iff.2 (by have := sub_pos.2 hk; nlinarith)
  have h6 : 1 ≤ ∑ i ∈ range N, ρ ^ i := by
    have := single_le_sum (fun i _ => (pow_pos h4 i).le) (mem_range.2 (by omega : 0 < N))
    simpa using this
  have h7 : ρ ^ (N - 1) / ∑ i ∈ range N, ρ ^ i ≤ ρ := by
    refine (div_le_self (pow_pos h4 _).le h6).trans ?_
    exact pow_le_of_le_one h4.le h5 (by omega)
  calc (ρ ^ (N - 1) / ∑ i ∈ range N, ρ ^ i) * s.F 0 ≤ ρ * 1 :=
        mul_le_mul h7 (s.F_lt_one 0).le (s.F_pos 0).le h4.le
    _ < _ := by rwa [mul_one]

/-! ### The two ends of the range of `λ` -/

/-- **At `λ = 0` every fidelity is `1`**, so the strict order `F_0 > F_1 > ⋯` of Theorem 3.1(a)
needs `λ > 0`. -/
theorem Scope.fid_lam_zero {σ : ℝ} (h : σ ≠ 0) : fid σ 0 = 1 := by
  rw [fid, add_zero, div_self h]

/-- The order of Theorem 3.1(a) fails at `λ = 0`: for no `k` and no span do the fidelities decrease
strictly there. -/
theorem Scope.not_order_lam_zero (s : Scope) : ¬ StrictAnti fun n => fid (s.σ n) 0 := by
  intro h
  have h1 := h Nat.zero_lt_one
  simp only [fid_lam_zero (s.eigenSeq.pos _).ne'] at h1
  exact lt_irrefl _ h1

/-- **`λ → ∞`** (Sections 5.3 and 6.4): every fidelity tends to `0`. -/
theorem Scope.fid_tendsto_zero {σ : ℝ} : Tendsto (fun lam => fid σ lam) atTop (𝓝 0) :=
  (tendsto_atTop_add_const_left _ σ tendsto_id).const_div_atTop σ

/-- **`λ → ∞`** (Sections 5.3 and 6.4): the reconstruction operator tends to `0` in norm, so a scope
with a very large `λ` passes on a trivial shadow. -/
theorem Scope.filter_tendsto_zero (s : Scope) :
    Tendsto (fun lam => filterOp (s.vT d) lam) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (fid_tendsto_zero (σ := s.σ 0))
  filter_upwards [eventually_gt_atTop 0] with l hl
  let s' : Scope := { s with lam := l, lam_pos := hl }
  exact ContinuousLinearMap.opNorm_le_bound (s'.vA d) (s'.F_pos 0).le s'.norm_vA_le

end ScopedMemory
