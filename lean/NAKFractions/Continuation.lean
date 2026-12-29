/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity": analytic continuation of the value
of a continued fraction in a parameter. It is used for Entry 25 with general `n`, equation (19), and
for Gauss's fraction off the cut, equation (13).

Let `x_k(w)`, `β_k(w)` be analytic in `w`, and let the convergents `Q_M/P_M` of the fraction that
starts at level `K + 1` have `P_M ≠ 0` and converge to `θ(w)` uniformly. Then `A_{K+1+M}/P_M` and
`B_{K+1+M}/P_M` tend to `𝒜 = A_{K+1} + β_K A_K θ` and `ℬ = B_{K+1} + β_K B_K θ` (`limA`, `limB`),
which are analytic in `w`. A relation `g₀ 𝒜 = g₁ ℬ` with analytic `g₀`, `g₁` that holds near one
point holds on every connected domain where the assumptions hold (`continuation`). So the value of
the fraction is found where it is known, and continued. `𝒜` and `ℬ` do not vanish together when
`β₀ ⋯ β_{K-1} ≠ 0` (`limA_or_limB`).
-/
import NAKFractions.Perturbed
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness

namespace NAKFractions

open Finset Filter Topology Complex

/-! ### A fraction that is cut at one level -/

section Cut

variable {K : Type*} [CommRing K] (x β : ℕ → K)

/-- `A_{k+1+M} = A_{k+1} P_M + β_k A_k Q_M`, where `Q_M`, `P_M` belong to the fraction that starts
at level `k + 1`. -/
lemma num_add (k M : ℕ) : num x β (k + 1 + M) =
    num x β (k + 1) * den (fun i => x (k + 1 + i)) (fun i => β (k + 1 + i)) M +
      β k * num x β k * num (fun i => x (k + 1 + i)) (fun i => β (k + 1 + i)) M := by
  induction M using Nat.twoStepInduction with
  | zero => simp
  | one => rw [num_add_two]; simp; ring
  | more M h1 h2 =>
    rw [show k + 1 + (M + 2) = k + 1 + M + 2 by ring, num_add_two,
      show k + 1 + M + 1 = k + 1 + (M + 1) by ring, h1, h2, den_add_two, num_add_two]
    ring

/-- `B_{k+1+M} = B_{k+1} P_M + β_k B_k Q_M`. -/
lemma den_add (k M : ℕ) : den x β (k + 1 + M) =
    den x β (k + 1) * den (fun i => x (k + 1 + i)) (fun i => β (k + 1 + i)) M +
      β k * den x β k * num (fun i => x (k + 1 + i)) (fun i => β (k + 1 + i)) M := by
  induction M using Nat.twoStepInduction with
  | zero => simp
  | one => rw [den_add_two]; simp; ring
  | more M h1 h2 =>
    rw [show k + 1 + (M + 2) = k + 1 + M + 2 by ring, den_add_two,
      show k + 1 + M + 1 = k + 1 + (M + 1) by ring, h1, h2, den_add_two, num_add_two]
    ring

end Cut

/-! ### The limits of `A_N` and `B_N`, normalized -/

section Limits

variable {x β : ℕ → ℂ} {k : ℕ} {θ g0 g1 : ℂ}

/-- The convergent `Q_M/P_M` of the fraction that starts at level `k + 1`. -/
noncomputable def cutQuot (x β : ℕ → ℂ) (k M : ℕ) : ℂ :=
  num (fun i => x (k + 1 + i)) (fun i => β (k + 1 + i)) M /
    den (fun i => x (k + 1 + i)) (fun i => β (k + 1 + i)) M

/-- `𝒜 = A_{k+1} + β_k A_k θ`. -/
noncomputable def limA (x β : ℕ → ℂ) (k : ℕ) (θ : ℂ) : ℂ := num x β (k + 1) + β k * num x β k * θ

/-- `ℬ = B_{k+1} + β_k B_k θ`. -/
noncomputable def limB (x β : ℕ → ℂ) (k : ℕ) (θ : ℂ) : ℂ := den x β (k + 1) + β k * den x β k * θ

lemma tendsto_limA
    (hP : ∀ᶠ M in atTop, den (fun i => x (k + 1 + i)) (fun i => β (k + 1 + i)) M ≠ 0)
    (hθ : Tendsto (cutQuot x β k) atTop (𝓝 θ)) :
    Tendsto (fun M => num x β (k + 1 + M) /
      den (fun i => x (k + 1 + i)) (fun i => β (k + 1 + i)) M) atTop (𝓝 (limA x β k θ)) := by
  refine ((hθ.const_mul (β k * num x β k)).const_add (num x β (k + 1))).congr' ?_
  filter_upwards [hP] with M hM
  rw [num_add, cutQuot]
  field_simp

lemma tendsto_limB
    (hP : ∀ᶠ M in atTop, den (fun i => x (k + 1 + i)) (fun i => β (k + 1 + i)) M ≠ 0)
    (hθ : Tendsto (cutQuot x β k) atTop (𝓝 θ)) :
    Tendsto (fun M => den x β (k + 1 + M) /
      den (fun i => x (k + 1 + i)) (fun i => β (k + 1 + i)) M) atTop (𝓝 (limB x β k θ)) := by
  refine ((hθ.const_mul (β k * den x β k)).const_add (den x β (k + 1))).congr' ?_
  filter_upwards [hP] with M hM
  rw [den_add, cutQuot]
  field_simp

/-- `𝒜` and `ℬ` do not vanish together when `β₀ ⋯ β_{k-1} ≠ 0`. -/
lemma limA_or_limB (h : ∀ i < k, β i ≠ 0) (θ : ℂ) : limA x β k θ ≠ 0 ∨ limB x β k θ ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨hA, hB⟩ := hc
  have h1 := num_den_det (x := x) (β := β) k
  have h2 : num x β (k + 1) * den x β k - num x β k * den x β (k + 1) = 0 := by
    rw [limA] at hA
    rw [limB] at hB
    linear_combination den x β k * hA - num x β k * hB
  rw [h2] at h1
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (prod_ne_zero_iff.2 fun i hi => h i (mem_range.1 hi)) h1.symm

/-- If the convergents `A_N/B_N` tend to `L`, then `𝒜 = L ℬ`. -/
lemma limA_eq (hP : ∀ᶠ M in atTop, den (fun i => x (k + 1 + i)) (fun i => β (k + 1 + i)) M ≠ 0)
    (hθ : Tendsto (cutQuot x β k) atTop (𝓝 θ)) {L : ℂ} (h0 : ∀ᶠ N in atTop, den x β N ≠ 0)
    (hL : Tendsto (fun N => num x β N / den x β N) atTop (𝓝 L)) :
    limA x β k θ = L * limB x β k θ := by
  have t : Tendsto (fun M => k + 1 + M) atTop atTop :=
    tendsto_atTop_mono (fun M => Nat.le_add_left M (k + 1)) tendsto_id
  refine tendsto_nhds_unique (tendsto_limA hP hθ) ?_
  refine ((hL.comp t).mul (tendsto_limB hP hθ)).congr' ?_
  filter_upwards [t.eventually h0] with M hM
  simp only [Function.comp]
  field_simp

/-- The conclusion for the convergents: with `g₀ 𝒜 = g₁ ℬ` and `(𝒜, ℬ) ≠ (0, 0)` the convergents
`A_N/B_N` tend to `g₁/g₀` when `g₀ ≠ 0`, and `B_N/A_N → 0` when `g₀ = 0` and `g₁ ≠ 0`. -/
theorem tendsto_of_limits
    (hP : ∀ᶠ M in atTop, den (fun i => x (k + 1 + i)) (fun i => β (k + 1 + i)) M ≠ 0)
    (hθ : Tendsto (cutQuot x β k) atTop (𝓝 θ))
    (hne : limA x β k θ ≠ 0 ∨ limB x β k θ ≠ 0)
    (hg : g0 * limA x β k θ = g1 * limB x β k θ) :
    (g0 ≠ 0 → (∀ᶠ N in atTop, den x β N ≠ 0) ∧
      Tendsto (fun N => num x β N / den x β N) atTop (𝓝 (g1 / g0))) ∧
    (g0 = 0 → g1 ≠ 0 → (∀ᶠ N in atTop, num x β N ≠ 0) ∧
      Tendsto (fun N => den x β N / num x β N) atTop (𝓝 0)) := by
  have hA := tendsto_limA hP hθ
  have hB := tendsto_limB hP hθ
  have shift : ∀ {p : ℕ → Prop}, (∀ᶠ M in atTop, p (k + 1 + M)) → ∀ᶠ N in atTop, p N := by
    intro p hp
    obtain ⟨m, hm⟩ := eventually_atTop.1 hp
    refine eventually_atTop.2 ⟨k + 1 + m, fun N hN => ?_⟩
    have := hm (N - (k + 1)) (by omega)
    rwa [show k + 1 + (N - (k + 1)) = N by omega] at this
  have shift' : ∀ {f : ℕ → ℂ} {l : ℂ}, Tendsto (fun M => f (k + 1 + M)) atTop (𝓝 l) →
      Tendsto f atTop (𝓝 l) := by
    intro f l h
    refine (tendsto_add_atTop_iff_nat (k + 1)).1 (h.congr fun M => ?_)
    rw [add_comm]
  constructor
  · intro h0
    have hB0 : limB x β k θ ≠ 0 := by
      intro h
      rw [h, mul_zero] at hg
      exact hne.elim (fun h' => h' ((mul_eq_zero.1 hg).resolve_left h0)) fun h' => h' h
    have e1 : ∀ᶠ M in atTop, den x β (k + 1 + M) ≠ 0 := by
      filter_upwards [hB.eventually_ne hB0] with M hM h
      exact hM (by rw [h, zero_div])
    refine ⟨shift e1, shift' ?_⟩
    have e2 : g1 / g0 = limA x β k θ / limB x β k θ := by
      rw [div_eq_div_iff h0 hB0]; linear_combination -hg
    rw [e2]
    refine (hA.div hB hB0).congr' ?_
    filter_upwards [hP] with M hM
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hM]
  · intro h0 h1
    have hB0 : limB x β k θ = 0 := by
      rw [h0, zero_mul] at hg
      exact (mul_eq_zero.1 hg.symm).resolve_left h1
    have hA0 : limA x β k θ ≠ 0 := hne.resolve_right fun h => h hB0
    have e1 : ∀ᶠ M in atTop, num x β (k + 1 + M) ≠ 0 := by
      filter_upwards [hA.eventually_ne hA0] with M hM h
      exact hM (by rw [h, zero_div])
    refine ⟨shift e1, shift' ?_⟩
    have := hB.div hA hA0
    rw [hB0, zero_div] at this
    refine this.congr' ?_
    filter_upwards [hP] with M hM
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hM]

end Limits

/-! ### Analytic dependence on a parameter -/

section Parameter

variable {X B : ℕ → ℂ → ℂ} {V : Set ℂ} {k : ℕ} {θ g0 g1 : ℂ → ℂ}

lemma differentiableOn_num (hX : ∀ n, DifferentiableOn ℂ (X n) V)
    (hB : ∀ n, DifferentiableOn ℂ (B n) V) (N : ℕ) :
    DifferentiableOn ℂ (fun w => num (fun n => X n w) (fun n => B n w) N) V := by
  induction N using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more N h1 h2 => exact ((hX (N + 1)).mul h2).add ((hB N).mul h1)

lemma differentiableOn_den (hX : ∀ n, DifferentiableOn ℂ (X n) V)
    (hB : ∀ n, DifferentiableOn ℂ (B n) V) (N : ℕ) :
    DifferentiableOn ℂ (fun w => den (fun n => X n w) (fun n => B n w) N) V := by
  induction N using Nat.twoStepInduction with
  | zero => simp
  | one => exact hX 0
  | more N h1 h2 => exact ((hX (N + 1)).mul h2).add ((hB N).mul h1)

/-- **Continuation of the value.** If the relation `g₀ 𝒜 = g₁ ℬ` holds at points that accumulate
at one point of the connected open set `V`, it holds on `V`. -/
theorem continuation (hV : IsOpen V) (hVc : IsPreconnected V)
    (hX : ∀ n, DifferentiableOn ℂ (X n) V) (hB : ∀ n, DifferentiableOn ℂ (B n) V)
    (hP : ∀ M, ∀ w ∈ V, den (fun i => X (k + 1 + i) w) (fun i => B (k + 1 + i) w) M ≠ 0)
    (hθ : TendstoLocallyUniformlyOn
      (fun M w => cutQuot (fun n => X n w) (fun n => B n w) k M) θ atTop V)
    (h0 : DifferentiableOn ℂ g0 V) (h1 : DifferentiableOn ℂ g1 V) {w1 : ℂ} (hw1 : w1 ∈ V)
    (h : ∃ᶠ w in 𝓝[≠] w1, g0 w * limA (fun n => X n w) (fun n => B n w) k (θ w) =
      g1 w * limB (fun n => X n w) (fun n => B n w) k (θ w)) :
    ∀ w ∈ V, g0 w * limA (fun n => X n w) (fun n => B n w) k (θ w) =
      g1 w * limB (fun n => X n w) (fun n => B n w) k (θ w) := by
  have dθ : DifferentiableOn ℂ θ V := by
    refine hθ.differentiableOn (Eventually.of_forall fun M => ?_) hV
    exact (differentiableOn_num (X := fun i => X (k + 1 + i)) (B := fun i => B (k + 1 + i))
      (fun n => hX _) (fun n => hB _) M).div
      (differentiableOn_den (X := fun i => X (k + 1 + i)) (B := fun i => B (k + 1 + i))
      (fun n => hX _) (fun n => hB _) M) (hP M)
  have dA : DifferentiableOn ℂ
      (fun w => g0 w * limA (fun n => X n w) (fun n => B n w) k (θ w)) V :=
    h0.mul ((differentiableOn_num hX hB _).add
      (((hB k).mul (differentiableOn_num hX hB _)).mul dθ))
  have dB : DifferentiableOn ℂ
      (fun w => g1 w * limB (fun n => X n w) (fun n => B n w) k (θ w)) V :=
    h1.mul ((differentiableOn_den hX hB _).add
      (((hB k).mul (differentiableOn_den hX hB _)).mul dθ))
  exact (dA.analyticOnNhd hV).eqOn_of_preconnected_of_frequently_eq (dB.analyticOnNhd hV) hVc hw1 h

/-- Uniform convergence from an estimate of Cauchy type. -/
lemma exists_uniform_limit {u : ℕ → ℂ → ℂ} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ w ∈ V, ∀ m, ∀ N ≥ m, ∀ M ≥ m, ‖u N w - u M w‖ ≤ e m) :
    ∃ θ : ℂ → ℂ, TendstoUniformlyOn u θ atTop V := by
  have hc : UniformCauchySeqOn u atTop V := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := (he.eventually_lt_const hε).exists
    exact ⟨m, fun N hN M hM w hw => (dist_eq_norm _ _).trans_lt ((h w hw m N hN M hM).trans_lt hm)⟩
  have hl : ∀ w ∈ V, ∃ l, Tendsto (fun N => u N w) atTop (𝓝 l) := fun w hw =>
    cauchySeq_tendsto_of_complete (hc.cauchySeq hw)
  classical
  refine ⟨fun w => if hw : w ∈ V then (hl w hw).choose else 0,
    hc.tendstoUniformlyOn_of_tendsto fun w hw => ?_⟩
  simp only [hw, dite_eq_left]
  exact (hl w hw).choose_spec

lemma lower_anti {β b : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (h0 : ∀ n, 0 < β n) (h : ∀ n, β n ≤ b n)
    (n : ℕ) : lower b r n ≤ lower β r n := by
  rw [lower, lower]
  have : ∀ i, 1 / √(b i) ≤ 1 / √(β i) := fun i =>
    one_div_le_one_div_of_le (Real.sqrt_pos.2 (h0 i)) (Real.sqrt_le_sqrt (h i))
  have h2 := sum_le_sum fun i (_ : i ∈ range n) => this i
  gcongr

/-- Uniform convergence for `Re x_n(w) ≥ r > 0` and `β_n(w)` close to positive numbers, with
`|β_n(w)| ≤ b_n` and `∑ 1/√b_n = ∞`. -/
theorem near_uniform {r : ℝ} {b : ℕ → ℝ} (hr : 0 < r) (hX : ∀ w ∈ V, ∀ n, r ≤ (X n w).re)
    (hB : ∀ w ∈ V, NearPos r fun n => B n w) (hB0 : ∀ w ∈ V, ∀ n, 0 < ‖B n w‖)
    (hb : ∀ w ∈ V, ∀ n, ‖B n w‖ ≤ b n) (hdiv : ¬ Summable fun n => 1 / √(b n)) :
    ∃ θ : ℂ → ℂ, TendstoUniformlyOn
      (fun M w => num (fun n => X n w) (fun n => B n w) M / den (fun n => X n w) (fun n => B n w) M)
        θ atTop V := by
  have hl : Tendsto (fun n => 2 / lower b (r / 2) (n - 2)) atTop (𝓝 0) :=
    (tendsto_two_div_lower hdiv (half_pos hr)).comp (tendsto_sub_atTop_nat 2)
  have key : ∀ w ∈ V, ∀ m, 2 ≤ m → ∀ N ≥ m, ∀ M ≥ m,
      ‖num (fun n => X n w) (fun n => B n w) N / den (fun n => X n w) (fun n => B n w) N -
        num (fun n => X n w) (fun n => B n w) M / den (fun n => X n w) (fun n => B n w) M‖ ≤
        2 / lower b (r / 2) (m - 2) := by
    intro w hw m hm N hN M hM
    have e : ∀ N, 1 ≤ N → num (fun n => X n w) (fun n => B n w) N /
        den (fun n => X n w) (fun n => B n w) N =
        approx (fun n => X n w) (fun n => B n w) (N - 1) := fun N hN => by
      rw [approx_eq (N - 1) fun j _ => tail_ne_zero_near (hB w hw) hr (hX w hw) _ _,
        Nat.sub_add_cancel hN]
    rw [e N (by omega), e M (by omega)]
    refine (norm_approx_sub_le_near (n := m - 2) (hB0 w hw) (hB w hw) hr (hX w hw)
      (by omega) (by omega)).trans ?_
    exact div_le_div_of_nonneg_left two_pos.le (lower_pos (half_pos hr) _)
      (lower_anti (half_pos hr) (hB0 w hw) (hb w hw) _)
  obtain ⟨θ, hθ⟩ := exists_uniform_limit (V := V) (u := fun M w =>
    num (fun n => X n w) (fun n => B n w) (M + 2) / den (fun n => X n w) (fun n => B n w) (M + 2))
    (e := fun m => 2 / lower b (r / 2) (m + 2 - 2)) (hl.comp (tendsto_add_atTop_nat 2))
    fun w hw m N hN M hM => key w hw (m + 2) (by omega) (N + 2) (by omega) (M + 2) (by omega)
  refine ⟨θ, fun u hu => ?_⟩
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hθ u hu)
  refine eventually_atTop.2 ⟨m + 2, fun N hN => ?_⟩
  have := hm (N - 2) (by omega)
  simpa only [show N - 2 + 2 = N by omega] using this

end Parameter

end NAKFractions
