/-
"Research Note: The Transformer as Harmonic Completion Solver", Section 5, step 3: the operator
`L_k` in token positions, and the discrete operator of the experiment.

With `y = e^{-α(N-j)}`, the positions counted from the oldest unit, the chain rule gives
`α² L_k = -∂_j² + κ ∂_j`, `κ = (1-k)α`. If they are counted from the newest unit, `y = e^{-αj}`, the
sign of `κ` changes.

The discrete operator is `(1 + κ/2)(x_j - x_{j-1}) - (1 - κ/2)(x_{j+1} - x_j)`. So for `κ ≠ ±2` the
differences of a solution of `Δ x = 0` form a geometric sequence with the ratio
`ρ = (2+κ)/(2-κ)`, and for `|κ| ≤ 2` the value `x_j` is a convex combination of its two neighbours.
The file proves that the discrete operator is consistent with `α² L_k`, finds its solutions, and
proves the discrete maximum principle for `|κ| ≤ 2`, a form of it with an error term for
approximate solutions, and that it fails for `|κ| > 2`.
-/
import RecencyOperator.Isolation
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace HarmonicCompletion

open Set Filter Topology RecencyOperator

/-! ### The change of variables -/

/-- The chain rule for `v(s) = u(e^{c + βs})`: `β² L_k u = -v'' - (k-1)β v'`. -/
theorem recencyOp_exp {u u' : ℝ → ℝ} {u'' : ℝ} (k β c s : ℝ)
    (h1 : ∀ᶠ y in 𝓝 (Real.exp (c + β * s)), HasDerivAt u (u' y) y)
    (h2 : HasDerivAt u' u'' (Real.exp (c + β * s))) :
    β ^ 2 * recencyOp k u' (Real.exp (c + β * s)) =
      -deriv (deriv fun s => u (Real.exp (c + β * s))) s -
        (k - 1) * β * deriv (fun s => u (Real.exp (c + β * s))) s := by
  have he : ∀ s, HasDerivAt (fun s => Real.exp (c + β * s)) (Real.exp (c + β * s) * β) s :=
    fun s => by
      have h := ((hasDerivAt_id s).const_mul β).const_add c
      simpa using h.exp
  have hv : ∀ᶠ s in 𝓝 s, HasDerivAt (fun s => u (Real.exp (c + β * s)))
      (u' (Real.exp (c + β * s)) * (Real.exp (c + β * s) * β)) s := by
    have h3 : Tendsto (fun s => Real.exp (c + β * s)) (𝓝 s) (𝓝 (Real.exp (c + β * s))) :=
      (he s).continuousAt
    filter_upwards [h3.eventually h1] with s hs using hs.comp s (he s)
  have hv1 : deriv (fun s => u (Real.exp (c + β * s))) =ᶠ[𝓝 s]
      fun s => u' (Real.exp (c + β * s)) * (Real.exp (c + β * s) * β) :=
    hv.mono fun s hs => hs.deriv
  have hv2 := (h2.comp s (he s)).mul ((he s).mul_const β)
  rw [hv1.deriv_eq, hv1.self_of_nhds, (hypLaplacian_eq (Real.exp_pos _) h1 h2 0).1]
  have h3 := hv2.deriv
  simp only [Function.comp_def] at h3
  rw [show deriv (fun s => u' (Real.exp (c + β * s)) * (Real.exp (c + β * s) * β)) s = _ from h3]
  ring

/-- **Section 5, step 3, with the positions counted from the newest unit.** With `y = e^{-αj}` the
operator `α² L_k` acts on functions of `j` as `-∂_j² + κ ∂_j`, where `κ = (k-1)α`. Here `u` is
differentiable near `y`, with derivative `u'`, and `u'` is differentiable at `y`. -/
theorem recencyOp_position {u u' : ℝ → ℝ} {u'' : ℝ} (k α j : ℝ)
    (h1 : ∀ᶠ y in 𝓝 (Real.exp (-α * j)), HasDerivAt u (u' y) y)
    (h2 : HasDerivAt u' u'' (Real.exp (-α * j))) :
    α ^ 2 * recencyOp k u' (Real.exp (-α * j)) =
      -deriv (deriv fun j => u (Real.exp (-α * j))) j +
        (k - 1) * α * deriv (fun j => u (Real.exp (-α * j))) j := by
  have h := recencyOp_exp (u := u) (u' := u') (u'' := u'') k (-α) 0 j (by simpa using h1)
    (by simpa using h2)
  simp only [zero_add, neg_sq] at h
  rw [h]; ring

/-- **Section 5, step 3**, with the positions counted from the oldest unit, as in the note. The
recency variable is `y = e^{-α(N-j)}`, with `y = 1` at the newest position `N` and the smallest
value at position `0`. Then `α² L_k` acts as `-∂_j² + κ ∂_j` with `κ = -(k-1)α = (1-k)α`. -/
theorem recencyOp_position_oldest {u u' : ℝ → ℝ} {u'' : ℝ} (k α N j : ℝ)
    (h1 : ∀ᶠ y in 𝓝 (Real.exp (-α * (N - j))), HasDerivAt u (u' y) y)
    (h2 : HasDerivAt u' u'' (Real.exp (-α * (N - j)))) :
    α ^ 2 * recencyOp k u' (Real.exp (-α * (N - j))) =
      -deriv (deriv fun j => u (Real.exp (-α * (N - j)))) j +
        -((k - 1) * α) * deriv (fun j => u (Real.exp (-α * (N - j)))) j := by
  have e : ∀ j, -α * (N - j) = -α * N + α * j := fun j => by ring
  simp only [e] at h1 h2 ⊢
  rw [recencyOp_exp k α (-α * N) j h1 h2]; ring

/-! ### The discrete operator -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The discrete operator of Section 5, step 3:
`Δ_disc^κ x_j = -(x_{j+1} - 2x_j + x_{j-1}) + (κ/2)(x_{j+1} - x_{j-1})`. -/
noncomputable def discOp (κ : ℝ) (x : ℤ → E) (j : ℤ) : E :=
  -(x (j + 1) - (2 : ℝ) • x j + x (j - 1)) + (κ / 2) • (x (j + 1) - x (j - 1))

/-- **Section 5, step 3.** For `κ = 0` the operator is the second difference alone, and with
`κ = (1-k)α` or `κ = (k-1)α`, `α ≠ 0`, this is the case `k = 1`. -/
theorem discOp_zero (x : ℤ → E) (j : ℤ) {k α : ℝ} (hα : α ≠ 0) :
    discOp 0 x j = -(x (j + 1) - (2 : ℝ) • x j + x (j - 1)) ∧ ((k - 1) * α = 0 ↔ k = 1) := by
  refine ⟨by simp [discOp], ?_⟩
  rw [mul_eq_zero, sub_eq_zero]
  simp [hα]

/-- In terms of the differences: `(1 + κ/2)(x_j - x_{j-1}) - (1 - κ/2)(x_{j+1} - x_j)`. -/
lemma discOp_eq (κ : ℝ) (x : ℤ → E) (j : ℤ) :
    discOp κ x j = (1 + κ / 2) • (x j - x (j - 1)) - (1 - κ / 2) • (x (j + 1) - x j) := by
  rw [discOp]; module

lemma discOp_add (κ : ℝ) (x z : ℤ → E) (j : ℤ) :
    discOp κ (fun j => x j + z j) j = discOp κ x j + discOp κ z j := by
  simp only [discOp]; module

lemma discOp_smul (κ c : ℝ) (x : ℤ → E) (j : ℤ) :
    discOp κ (fun j => c • x j) j = c • discOp κ x j := by
  simp only [discOp]; module

/-- `Δ_disc^κ x_j = 0` says that `x_j` is a combination of its neighbours with the weights
`1/2 - κ/4` and `1/2 + κ/4`. -/
lemma discOp_eq_zero_iff_avg (κ : ℝ) (x : ℤ → E) (j : ℤ) :
    discOp κ x j = 0 ↔ x j = (1 / 2 - κ / 4) • x (j + 1) + (1 / 2 + κ / 4) • x (j - 1) := by
  have h : discOp κ x j =
      (2 : ℝ) • (x j - ((1 / 2 - κ / 4) • x (j + 1) + (1 / 2 + κ / 4) • x (j - 1))) := by
    rw [discOp]; module
  rw [h, smul_eq_zero, sub_eq_zero]
  simp

/-! ### Consistency -/

/-- The symmetric difference quotients of a twice differentiable function. -/
lemma tendsto_differences {v v' : ℝ → ℝ} {v'' s : ℝ} (h1 : ∀ᶠ t in 𝓝 s, HasDerivAt v (v' t) t)
    (h2 : HasDerivAt v' v'' s) :
    Tendsto (fun h => (v (s + h) - v (s - h)) / (2 * h)) (𝓝[≠] 0) (𝓝 (v' s)) ∧
      Tendsto (fun h => (v (s + h) - 2 * v s + v (s - h)) / h ^ 2) (𝓝[≠] 0) (𝓝 v'') := by
  have sym : ∀ {w : ℝ → ℝ} {w' : ℝ}, HasDerivAt w w' s →
      Tendsto (fun h => (w (s + h) - w (s - h)) / (2 * h)) (𝓝[≠] 0) (𝓝 w') := by
    intro w w' hw
    have h3 : HasDerivAt (fun h => w (s + h) - w (s - h)) (2 * w') 0 := by
      have e1 : HasDerivAt (fun h => w (s + h)) w' 0 := by
        have := (hasDerivAt_id (0 : ℝ)).const_add s
        have h4 := HasDerivAt.comp (0 : ℝ) (h₂ := w) (h := fun h => s + h) (by simpa using hw) this
        simpa [Function.comp_def] using h4
      have e2 : HasDerivAt (fun h => w (s - h)) (-w') 0 := by
        have := (hasDerivAt_id (0 : ℝ)).const_sub s
        have h4 := HasDerivAt.comp (0 : ℝ) (h₂ := w) (h := fun h => s - h) (by simpa using hw) this
        simpa [Function.comp_def] using h4
      exact (e1.sub e2).congr_deriv (by ring)
    have h5 := (hasDerivAt_iff_tendsto_slope.1 h3).div_const 2
    have h6 : 2 * w' / 2 = w' := by ring
    rw [h6] at h5
    refine h5.congr fun h => ?_
    simp only [slope_def_field, add_zero, sub_zero, sub_self]
    rw [div_div, mul_comm h 2]
  refine ⟨sym h1.self_of_nhds, ?_⟩
  have t1 : Tendsto (fun h : ℝ => s + h) (𝓝 0) (𝓝 s) := by
    have : ContinuousAt (fun h : ℝ => s + h) 0 := by fun_prop
    simpa [ContinuousAt] using this
  have t2 : Tendsto (fun h : ℝ => s - h) (𝓝 0) (𝓝 s) := by
    have : ContinuousAt (fun h : ℝ => s - h) 0 := by fun_prop
    simpa [ContinuousAt] using this
  have d : ∀ᶠ h in 𝓝 (0 : ℝ), HasDerivAt (fun h => v (s + h) - 2 * v s + v (s - h))
      (v' (s + h) - v' (s - h)) h := by
    filter_upwards [t1.eventually h1, t2.eventually h1] with h e1 e2
    have e3 := HasDerivAt.comp h (h₂ := v) (h := fun h => s + h) e1
      ((hasDerivAt_id h).const_add s)
    have e4 := HasDerivAt.comp h (h₂ := v) (h := fun h => s - h) e2
      ((hasDerivAt_id h).const_sub s)
    exact ((e3.sub_const (2 * v s)).add e4).congr_deriv (by ring)
  have c : ContinuousAt v s := h1.self_of_nhds.continuousAt
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun h => v' (s + h) - v' (s - h))
    (g' := fun h => 2 * h) (d.filter_mono nhdsWithin_le_nhds)
    (.of_forall fun h => by simpa using hasDerivAt_pow 2 h) ?_ ?_ ?_ (sym h2)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact mul_ne_zero two_ne_zero hh
  · have h3 : Tendsto (fun h => v (s + h) - 2 * v s + v (s - h)) (𝓝 0)
        (𝓝 (v s - 2 * v s + v s)) :=
      ((c.tendsto.comp t1).sub_const _).add (c.tendsto.comp t2)
    rw [show v s - 2 * v s + v s = 0 by ring] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  · have h3 : ContinuousAt (fun h : ℝ => h ^ 2) 0 := by fun_prop
    have h4 := h3.tendsto
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h4
    exact h4.mono_left nhdsWithin_le_nhds

/-- **Section 5, step 3: the discrete operator approximates `α² L_k`.** Let `u` be twice
differentiable at `y > 0`, and sample it at `x_j = u(y e^{-αj})`. Then, with `κ = (k-1)α`,
`α^{-2} Δ_disc^κ x_0 → (L_k u)(y)` as `α → 0`. Here `α` can be negative, and this is the case of the
note, with `x_j = u(y e^{|α|j})` and `κ = (1-k)|α|`. -/
theorem discOp_consistent {u u' : ℝ → ℝ} {u'' y : ℝ} (k : ℝ) (hy : 0 < y)
    (h1 : ∀ᶠ z in 𝓝 y, HasDerivAt u (u' z) z) (h2 : HasDerivAt u' u'' y) :
    Tendsto (fun α : ℝ =>
      discOp ((k - 1) * α) (fun j : ℤ => u (y * Real.exp (-α * j))) 0 / α ^ 2)
      (𝓝[≠] 0) (𝓝 (recencyOp k u' y)) := by
  -- `v(s) = u(y e^{-s})`
  have he : ∀ s, HasDerivAt (fun s => y * Real.exp (-s)) (-(y * Real.exp (-s))) s := fun s => by
    have h := ((hasDerivAt_id s).neg.exp).const_mul y
    simpa using h
  have h0 : y * Real.exp (-0) = y := by simp
  have hv : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s => u (y * Real.exp (-s)))
      (u' (y * Real.exp (-s)) * -(y * Real.exp (-s))) s := by
    have h3 : Tendsto (fun s => y * Real.exp (-s)) (𝓝 0) (𝓝 y) := by
      have := (he 0).continuousAt
      rwa [ContinuousAt, h0] at this
    filter_upwards [h3.eventually h1] with s hs using hs.comp s (he s)
  have hv2 : HasDerivAt (fun s => u' (y * Real.exp (-s)) * -(y * Real.exp (-s)))
      (u'' * y ^ 2 + u' y * y) 0 := by
    have h3 := (HasDerivAt.comp (0 : ℝ) (h₂ := u') (h := fun s => y * Real.exp (-s))
      (by rwa [h0]) (he 0)).mul (he 0).neg
    refine h3.congr_deriv ?_
    simp only [Function.comp_def, h0, Pi.neg_apply]
    ring
  obtain ⟨l1, l2⟩ := tendsto_differences hv hv2
  rw [h0] at l1
  rw [(hypLaplacian_eq hy h1 h2 0).1]
  have l3 := l2.neg.add (l1.const_mul (k - 1))
  rw [show -(u'' * y ^ 2 + u' y * y) + (k - 1) * (u' y * -y) = -y ^ 2 * u'' - k * y * u' y by
    ring] at l3
  refine l3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hα : α ≠ 0 := hα
  simp only [discOp, zero_add, zero_sub, smul_eq_mul, Int.cast_one, Int.cast_neg, Int.cast_zero,
    mul_zero, mul_one, neg_neg, neg_zero, mul_neg]
  field_simp

/-! ### The solutions of the discrete equation -/

/-- The ratio `ρ = (2 + κ)/(2 - κ)`. -/
noncomputable def ratio (κ : ℝ) : ℝ := (2 + κ) / (2 - κ)

lemma ratio_pos {κ : ℝ} (h : |κ| < 2) : 0 < ratio κ := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  exact div_pos (by linarith) (by linarith)

lemma ratio_eq_one_iff {κ : ℝ} (h : κ ≠ 2) : ratio κ = 1 ↔ κ = 0 := by
  have h1 : 2 - κ ≠ 0 := sub_ne_zero.2 h.symm
  rw [ratio, div_eq_one_iff_eq h1]
  constructor <;> intro h <;> linarith

/-- **Section 5, step 3: the reading of `k` from the fitted `κ`.** By `discOp_eq_zero_iff` a
solution of the discrete equation is `A + ρ^j B`, so its differences decay away from position `0`
exactly if `ρ < 1`. With `κ = -(k-1)α`, the value of the note, for positions counted from the oldest
unit, this is `k > 1`. With `κ = (k-1)α`, for positions counted from the newest, it is `k < 1`. -/
theorem ratio_lt_one_iff {k α : ℝ} (hα : 0 < α) (h : |(k - 1) * α| < 2) :
    (ratio ((k - 1) * α) < 1 ↔ k < 1) ∧ (ratio (-((k - 1) * α)) < 1 ↔ 1 < k) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have key : ∀ κ : ℝ, κ < 2 → (ratio κ < 1 ↔ κ < 0) := fun κ hκ => by
    rw [ratio, div_lt_one (by linarith)]
    constructor <;> intro h <;> linarith
  rw [key _ h2, key _ (by linarith)]
  constructor
  · rw [mul_neg_iff]
    constructor
    · rintro (h | h) <;> linarith [h.1, h.2]
    · exact fun h => .inr ⟨by linarith, hα⟩
  · rw [neg_lt_zero, mul_pos_iff_of_pos_right hα, sub_pos]

/-- **The solutions of the discrete equation.** Let `κ ≠ 0`, `κ ≠ ±2`. On the positions `0, …, n`
the equation `Δ_disc^κ x_j = 0`, `0 < j < n`, holds if and only if `x_j = A + ρ^j B` with
`ρ = (2+κ)/(2-κ)`. -/
theorem discOp_eq_zero_iff {κ : ℝ} (h0 : κ ≠ 0) (h2 : κ ≠ 2) (h2' : κ ≠ -2) (n : ℕ) (x : ℤ → E) :
    (∀ j : ℤ, 0 < j → j < n → discOp κ x j = 0) ↔
      ∃ A B : E, ∀ j : ℕ, j ≤ n → x j = A + ratio κ ^ j • B := by
  have h3 : 2 - κ ≠ 0 := sub_ne_zero.2 h2.symm
  have h4 : 2 + κ ≠ 0 := fun h => h2' (by linarith)
  have hr : ratio κ - 1 ≠ 0 := sub_ne_zero.2 fun h => h0 ((ratio_eq_one_iff h2).1 h)
  have hr0 : ratio κ ≠ 0 := div_ne_zero h4 h3
  have hr1 : (1 - κ / 2) * ratio κ = 1 + κ / 2 := by rw [ratio]; field_simp
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨x 0, 0, fun j hj => by simp [Nat.le_zero.1 hj]⟩
    have step : ∀ j : ℕ, j + 1 ≤ n → x ((j : ℤ) + 1) - x j = ratio κ ^ j • (x 1 - x 0) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have e1 := h ((j : ℤ) + 1) (by positivity) (by omega)
        rw [discOp_eq, sub_eq_zero, add_sub_cancel_right, ih (by omega), ← hr1, mul_smul] at e1
        have e2 := smul_right_injective E (r := 1 - κ / 2) (fun h => h3 (by linarith)) e1
        push_cast
        rw [← e2, smul_smul, ← pow_succ']
    refine ⟨x 0 - (ratio κ - 1)⁻¹ • (x 1 - x 0), (ratio κ - 1)⁻¹ • (x 1 - x 0), fun j => ?_⟩
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have e1 := step j hj
      rw [ih (by omega), sub_eq_iff_eq_add] at e1
      push_cast
      rw [e1, pow_succ]
      have e2 : ratio κ ^ j • (x 1 - x 0) =
          (ratio κ ^ j * (ratio κ - 1)) • (ratio κ - 1)⁻¹ • (x 1 - x 0) := by
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hr, mul_one]
      rw [e2]; module
  · rintro ⟨A, B, h⟩ j hj hjn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 1 := ⟨(j - 1).toNat, by omega⟩
    have e0 := h m (by omega)
    have e1 := h (m + 1) (by omega)
    have e2 := h (m + 2) (by omega)
    push_cast at e1 e2
    rw [discOp_eq, add_sub_cancel_right, show ((m : ℤ) + 1 + 1) = m + 2 by ring, e0, e1, e2,
      ← hr1, pow_succ, pow_succ]
    module

/-! ### Positions of the maximum -/

/-- The solution `S_j = 1 + ρ + ⋯ + ρ^{j-1}`, continued to negative `j`; it is `j` for `ρ = 1`. -/
noncomputable def geo (ρ : ℝ) (j : ℤ) : ℝ := if ρ = 1 then j else (ρ ^ j - 1) / (ρ - 1)

lemma geo_zero (ρ : ℝ) : geo ρ 0 = 0 := by simp [geo]

lemma geo_succ {ρ : ℝ} (hρ : 0 < ρ) (j : ℤ) : geo ρ (j + 1) - geo ρ j = ρ ^ j := by
  rw [geo, geo]
  split_ifs with h
  · simp [h]
  · have h1 : ρ - 1 ≠ 0 := sub_ne_zero.2 h
    rw [zpow_add_one₀ hρ.ne']
    field_simp
    ring

lemma geo_strictMono {ρ : ℝ} (hρ : 0 < ρ) : StrictMono (geo ρ) :=
  strictMono_int_of_lt_succ fun j => by
    have := geo_succ hρ j
    have h1 : 0 < ρ ^ j := zpow_pos hρ j
    linarith

lemma discOp_geo {κ : ℝ} (h : |κ| < 2) (j : ℤ) : discOp κ (geo (ratio κ)) j = 0 := by
  have h1 := ratio_pos h
  have h2 : (2 - κ) ≠ 0 := by have := (abs_lt.1 h).2; linarith
  have e1 := geo_succ h1 (j - 1)
  rw [sub_add_cancel] at e1
  rw [discOp_eq, geo_succ h1 j, e1, smul_eq_mul, smul_eq_mul,
    show ratio κ ^ j = ratio κ ^ (j - 1) * ratio κ by
      rw [← zpow_add_one₀ h1.ne', sub_add_cancel]]
  have hr1 : (1 - κ / 2) * ratio κ = 1 + κ / 2 := by rw [ratio]; field_simp
  linear_combination (-ratio κ ^ (j - 1)) * hr1

lemma discOp_const (κ c : ℝ) (j : ℤ) : discOp κ (fun _ => c) j = 0 := by
  simp [discOp]; ring

/-- **Section 3.2, in positions: the end with the maximum is not a consequence.** For `|κ| < 2` the
equation `Δ_disc^κ x = 0` has a positive solution that is strictly increasing, so that it is
smallest at position `0`, and one that is strictly decreasing on every context `0, …, n`, so that it
is largest at position `0`. -/
theorem disc_either_end {κ : ℝ} (h : |κ| < 2) (n : ℕ) :
    (∃ x : ℤ → ℝ, (∀ j, discOp κ x j = 0) ∧ (∀ j, 0 ≤ j → 0 < x j) ∧ StrictMono x) ∧
    ∃ x : ℤ → ℝ, (∀ j, discOp κ x j = 0) ∧ (∀ j : ℤ, j ≤ n → 0 < x j) ∧ StrictAnti x := by
  have h1 := geo_strictMono (ratio_pos h)
  refine ⟨⟨fun j => 1 + geo (ratio κ) j, fun j => ?_, fun j hj => ?_, fun a b hab => ?_⟩,
    fun j => (1 + geo (ratio κ) n) + (-1 : ℝ) • geo (ratio κ) j, fun j => ?_, fun j hj => ?_,
    fun a b hab => ?_⟩
  · rw [discOp_add, discOp_const, discOp_geo h, add_zero]
  · have := h1.monotone hj
    rw [geo_zero] at this
    simp only; linarith
  · have := h1 hab
    simp only; linarith
  · rw [discOp_add, discOp_const, discOp_smul, discOp_geo h]; simp
  · have := h1.monotone (show j ≤ (n : ℤ) from hj)
    simp only [smul_eq_mul]; linarith
  · have := h1 hab
    simp only [smul_eq_mul]; linarith

/-- A sequence that satisfies `f_j ≤ a f_{j+1} + b f_{j-1}` with weights `a, b ≥ 0`, `a + b = 1`,
for `0 < j < n`, is at most `max(f_0, f_n)`. -/
lemma le_max_of_subharmonic {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) {n : ℕ}
    {f : ℕ → ℝ} (hf : ∀ j, j + 1 < n → f (j + 1) ≤ a * f (j + 2) + b * f j) {j : ℕ} (hj : j ≤ n) :
    f j ≤ max (f 0) (f n) := by
  rcases ha.eq_or_lt with rfl | ha
  · -- every interior value is at most its left neighbour
    obtain rfl : b = 1 := by linarith
    rcases hj.eq_or_lt with rfl | hj
    · exact le_max_right _ _
    refine le_max_of_le_left ?_
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have := hf j hj
      rw [zero_mul, one_mul, zero_add] at this
      exact this.trans (ih (by omega) (by omega))
  -- once the sequence has stopped decreasing it does not decrease again
  have key : ∀ i, i + 1 < n → f i ≤ f (i + 1) → f (i + 1) ≤ f (i + 2) := by
    intro i hi h1
    have h2 := hf i hi
    by_contra h3
    push Not at h3
    have h4 : a * f (i + 1) + b * f (i + 1) = f (i + 1) := by rw [← add_mul, hab, one_mul]
    linarith [mul_lt_mul_of_pos_left h3 ha, mul_le_mul_of_nonneg_left h1 hb]
  by_cases h0 : f j ≤ f 0
  · exact le_max_of_le_left h0
  push Not at h0
  refine le_max_of_le_right ?_
  -- there is a step to the left of `j` at which `f` increases
  obtain ⟨i, hij, hi⟩ : ∃ i < j, f i < f (i + 1) := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ i ≤ j, f i ≤ f 0 := by
      intro i
      induction i with
      | zero => intro _; exact le_rfl
      | succ i ih => intro hi; exact (hcon i (by omega)).trans (ih (by omega))
    exact absurd (h1 j le_rfl) (not_le.2 h0)
  have h1 : ∀ m, i + m + 1 ≤ n → f (i + m) ≤ f (i + m + 1) := by
    intro m
    induction m with
    | zero => intro _; exact hi.le
    | succ m ih =>
      intro hm
      exact key (i + m) (by omega) (ih (by omega))
  have h2 : ∀ m, j + m ≤ n → f j ≤ f (j + m) := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih =>
      intro hm
      have h3 := h1 (j + m - i) (by omega)
      rw [show i + (j + m - i) = j + m by omega] at h3
      exact (ih (by omega)).trans h3
  have h3 := h2 (n - j) (by omega)
  rwa [show j + (n - j) = n by omega] at h3

/-- **The discrete maximum principle.** Let `|κ| ≤ 2` and `Δ_disc^κ x_j = 0` for `0 < j < n`. Then
`|x_j| ≤ max(|x_0|, |x_n|)` for `0 ≤ j ≤ n`, for values in any real normed space. -/
theorem disc_max_principle {κ : ℝ} (h : |κ| ≤ 2) {n : ℕ} {x : ℤ → E}
    (hx : ∀ j : ℤ, 0 < j → j < n → discOp κ x j = 0) {j : ℤ} (h0 : 0 ≤ j) (hj : j ≤ n) :
    ‖x j‖ ≤ max ‖x 0‖ ‖x n‖ := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  lift j to ℕ using h0
  refine le_max_of_subharmonic (a := 1 / 2 - κ / 4) (b := 1 / 2 + κ / 4) (f := fun j => ‖x j‖)
    (by linarith) (by linarith) (by ring) (fun i hi => ?_) (by exact_mod_cast hj)
  have h3 := (discOp_eq_zero_iff_avg κ x (i + 1)).1
    (hx (i + 1) (by positivity) (by exact_mod_cast hi))
  rw [add_sub_cancel_right, show (i : ℤ) + 1 + 1 = i + 2 by ring] at h3
  push_cast
  rw [h3]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]

/-- Counting the positions from the other end changes the sign of `κ`. -/
lemma discOp_reverse (κ : ℝ) (n : ℤ) (x : ℤ → E) (j : ℤ) :
    discOp κ (fun j => x (n - j)) j = discOp (-κ) x (n - j) := by
  simp only [discOp]
  rw [show n - (j + 1) = n - j - 1 by ring, show n - (j - 1) = n - j + 1 by ring]
  module

/-- **The discrete maximum principle with an error term.** Let `|κ| ≤ 2` and
`|Δ_disc^κ x_j| ≤ r` for `0 < j < n`. Then `|x_j| ≤ max(|x_0|, |x_n|) + n² r/2`. -/
theorem disc_max_principle_error {κ : ℝ} (h : |κ| ≤ 2) {n : ℕ} {x : ℤ → E} {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ j : ℤ, 0 < j → j < n → ‖discOp κ x j‖ ≤ r) {j : ℤ} (h0 : 0 ≤ j) (hj : j ≤ n) :
    ‖x j‖ ≤ max ‖x 0‖ ‖x n‖ + (n : ℝ) ^ 2 / 2 * r := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  lift j to ℕ using h0
  have hj' : j ≤ n := by exact_mod_cast hj
  -- the norms are subharmonic up to `r / 2`
  have hf : ∀ i : ℕ, i + 1 < n → ‖x ((i + 1 : ℕ) : ℤ)‖ ≤
      (1 / 2 - κ / 4) * ‖x ((i + 2 : ℕ) : ℤ)‖ + (1 / 2 + κ / 4) * ‖x (i : ℤ)‖ + r / 2 := by
    intro i hi
    have h3 := hx (i + 1) (by positivity) (by exact_mod_cast hi)
    have h4 : x ((i : ℤ) + 1) = ((1 / 2 - κ / 4) • x ((i : ℤ) + 2) + (1 / 2 + κ / 4) • x (i : ℤ)) +
        (1 / 2 : ℝ) • discOp κ x (i + 1) := by
      rw [discOp, add_sub_cancel_right, show (i : ℤ) + 1 + 1 = i + 2 by ring]; module
    push_cast
    calc ‖x ((i : ℤ) + 1)‖ ≤ ‖(1 / 2 - κ / 4) • x ((i : ℤ) + 2)‖ + ‖(1 / 2 + κ / 4) • x (i : ℤ)‖ +
          ‖(1 / 2 : ℝ) • discOp κ x (i + 1)‖ := by
          conv_lhs => rw [h4]
          exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ _ := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by norm_num)]
          linarith
  -- subtract a multiple of a function `w` with `0 ≤ w ≤ n²` that is superharmonic by `1`
  have key : ∀ w : ℕ → ℝ, (∀ i ≤ n, 0 ≤ w i ∧ w i ≤ (n : ℝ) ^ 2) →
      (∀ i, i + 1 < n → (1 / 2 - κ / 4) * w (i + 2) + (1 / 2 + κ / 4) * w i + 1 ≤ w (i + 1)) →
      ‖x (j : ℤ)‖ ≤ max ‖x 0‖ ‖x n‖ + (n : ℝ) ^ 2 / 2 * r := by
    intro w hw hw'
    have h3 := le_max_of_subharmonic (a := 1 / 2 - κ / 4) (b := 1 / 2 + κ / 4)
      (f := fun i => ‖x (i : ℤ)‖ - r / 2 * w i) (by linarith) (by linarith) (by ring)
      (fun i hi => by
        have h4 := hf i hi
        have h5 := mul_le_mul_of_nonneg_left (hw' i hi) (by linarith : 0 ≤ r / 2)
        linarith) hj'
    have h4 : max (‖x ((0 : ℕ) : ℤ)‖ - r / 2 * w 0) (‖x (n : ℤ)‖ - r / 2 * w n) ≤
        max ‖x 0‖ ‖x n‖ := by
      have a1 := mul_nonneg (by linarith : 0 ≤ r / 2) (hw 0 (Nat.zero_le n)).1
      have a2 := mul_nonneg (by linarith : 0 ≤ r / 2) (hw n le_rfl).1
      exact max_le_max (by simpa using a1) (by linarith)
    have h5 := mul_le_mul_of_nonneg_left (hw j hj').2 (by linarith : 0 ≤ r / 2)
    linarith
  rcases le_total 0 κ with hκ | hκ
  · refine key (fun i => (i : ℝ) * (2 * n - i)) (fun i hi => ?_) fun i hi => ?_
    · have hi : (i : ℝ) ≤ n := by exact_mod_cast hi
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      exact ⟨mul_nonneg hi0 (by linarith), by nlinarith [sq_nonneg ((n : ℝ) - i)]⟩
    · have hi : (i : ℝ) + 1 < n := by exact_mod_cast hi
      push_cast
      nlinarith [mul_nonneg hκ (by linarith : (0 : ℝ) ≤ n - (i + 1))]
  · refine key (fun i => (n : ℝ) ^ 2 - (i : ℝ) ^ 2) (fun i hi => ?_) fun i hi => ?_
    · have hi : (i : ℝ) ≤ n := by exact_mod_cast hi
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      exact ⟨by nlinarith, by nlinarith [sq_nonneg (i : ℝ)]⟩
    · have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      push_cast
      nlinarith [mul_nonneg (neg_nonneg.2 hκ) (by linarith : (0 : ℝ) ≤ i + 1)]

/-- For `κ < -2` and `n ≥ 2` there is a solution that is larger at position `1` than at both ends:
`2 - ρ^j`, with `-1 < ρ < 0`. -/
lemma exists_interior_max {κ : ℝ} (h : κ < -2) {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : ℤ → ℝ, (∀ j, discOp κ x j = 0) ∧ max |x 0| |x n| < |x 1| := by
  have h2 : 0 < 2 - κ := by linarith
  set ρ := ratio κ with hρ
  have hr0 : ρ < 0 := div_neg_of_neg_of_pos (by linarith) h2
  have hr1 : (1 - κ / 2) * ρ = 1 + κ / 2 := by rw [hρ, ratio]; field_simp
  have hr2 : -1 < ρ := by rw [hρ, ratio, lt_div_iff₀ h2]; linarith
  refine ⟨fun j => 2 - ρ ^ j, fun j => ?_, ?_⟩
  · have e1 : ρ ^ j = ρ ^ (j - 1) * ρ := by rw [← zpow_add_one₀ hr0.ne, sub_add_cancel]
    rw [discOp_eq, zpow_add_one₀ hr0.ne, smul_eq_mul, smul_eq_mul, e1]
    linear_combination (-(ρ ^ (j - 1) * (1 - ρ))) * hr1
  · have h3 : |ρ ^ n| < -ρ := by
      rw [abs_pow, abs_of_neg hr0]
      calc (-ρ) ^ n ≤ (-ρ) ^ 2 := pow_le_pow_of_le_one (by linarith) (by linarith) hn
        _ < -ρ := by nlinarith
    obtain ⟨h4, h5⟩ := abs_lt.1 h3
    simp only [zpow_zero, zpow_one, zpow_natCast]
    rw [abs_of_pos (by linarith : 0 < 2 - ρ), abs_of_pos (by linarith : 0 < 2 - ρ ^ n)]
    exact max_lt (by norm_num; linarith) (by linarith)

/-- **The range `|κ| ≤ 2` is the right one.** For every `n ≥ 2` the maximum principle holds on the
positions `0, …, n` for all real solutions if and only if `|κ| ≤ 2`. -/
theorem disc_max_principle_iff (κ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (∀ x : ℤ → ℝ, (∀ j : ℤ, 0 < j → j < n → discOp κ x j = 0) →
      ∀ j : ℤ, 0 ≤ j → j ≤ n → |x j| ≤ max |x 0| |x n|) ↔ |κ| ≤ 2 := by
  constructor
  · intro h
    by_contra hκ
    push Not at hκ
    rcases lt_abs.1 hκ with h1 | h1
    · obtain ⟨x, h2, h3⟩ := exists_interior_max (κ := -κ) (by linarith) hn
      have h4 := h (fun j => x (n - j)) (fun j _ _ => by rw [discOp_reverse, h2]) (n - 1)
        (by omega) (by omega)
      simp only [sub_sub_cancel, sub_zero, sub_self] at h4
      rw [max_comm] at h4
      exact not_le.2 h3 h4
    · obtain ⟨x, h2, h3⟩ := exists_interior_max (κ := κ) (by linarith) hn
      exact not_le.2 h3 (h x (fun j _ _ => h2 j) 1 zero_le_one (by omega))
  · intro h x hx j h0 hj
    exact disc_max_principle h hx h0 hj

end HarmonicCompletion
