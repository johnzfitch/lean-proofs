/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", equation (13) at `z = 1`:
"At `z = 1` it converges to the ratio when `Re(c-a-b) > 0` and none of the values involved
vanishes."

`KAxis.lean` proves this for `Re a > 0` and `Re b > 0`. Here `a` and `b` are arbitrary complex
numbers and `c` is not one of `0, -1, -2, …`. Gauss's summation theorem is extended first: both
sides satisfy the contiguous relation that raises `a` and `b`, and for `Re a, Re b > 0` it is
`gauss_sum`.
The closed forms `gaussF` and `gaussH` of `KAxis.lean` solve the recurrence for all parameters,
because `1/Γ(s) = s/Γ(s+1)` holds for every `s`, with the value `0` of `1/Γ` at the poles.
-/
import NAKFractions.HyperSeries
import NAKFractions.GaussCut

namespace NAKFractions

open Finset Filter Topology Complex

/-! ### Gauss's summation theorem for all parameters -/

/-- `Γ(c)Γ(c-a-b)/(Γ(c-a)Γ(c-b))`. -/
noncomputable def gaussG (a b c : ℂ) : ℂ :=
  Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b))

/-- `Γ(c)/(Γ(a)Γ(b))`. -/
noncomputable def gaussK (a b c : ℂ) : ℂ := Gamma c / (Gamma a * Gamma b)

lemma gaussG_symm (a b c : ℂ) : gaussG a b c = gaussG b a c := by
  rw [gaussG, gaussG, sub_right_comm, mul_comm (Gamma (c - a))]

lemma gaussK_symm (a b c : ℂ) : gaussK a b c = gaussK b a c := by
  rw [gaussK, gaussK, mul_comm (Gamma a)]

section Sum

variable {a b c : ℂ}

lemma inv_Gamma (s : ℂ) : (Gamma s)⁻¹ = s * (Gamma (s + 1))⁻¹ :=
  one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s

lemma gaussG_rec (a b : ℂ) (hc : ∀ k : ℕ, c ≠ -k) : gaussG a b c =
    gaussG a (b + 1) (c + 1) - a * (c - b) / (c * (c + 1)) * gaussG (a + 1) (b + 1) (c + 2) := by
  have h0 : c ≠ 0 := by simpa using add_nat_ne hc 0
  have h1 : c + 1 ≠ 0 := by simpa using add_nat_ne hc 1
  rw [gaussG, gaussG, gaussG, show c + 1 - a - (b + 1) = c - a - b by ring,
    show c + 2 - (a + 1) - (b + 1) = c - a - b by ring, show c + 1 - (b + 1) = c - b by ring,
    show c + 2 - (a + 1) = c - a + 1 by ring, show c + 2 - (b + 1) = c - b + 1 by ring,
    show c + 1 - a = c - a + 1 by ring, show c + 2 = c + 1 + 1 by ring, Gamma_add_one _ h1,
    Gamma_add_one _ h0]
  simp only [div_eq_mul_inv, mul_inv]
  rw [inv_Gamma (c - a), inv_Gamma (c - b)]
  field_simp

lemma gaussK_rec (a b : ℂ) (hc : ∀ k : ℕ, c ≠ -k) : gaussK a b c =
    gaussK a (b + 1) (c + 1) - a * (c - b) / (c * (c + 1)) * gaussK (a + 1) (b + 1) (c + 2) := by
  have h0 : c ≠ 0 := by simpa using add_nat_ne hc 0
  have h1 : c + 1 ≠ 0 := by simpa using add_nat_ne hc 1
  rw [gaussK, gaussK, gaussK, show c + 2 = c + 1 + 1 by ring, Gamma_add_one _ h1,
    Gamma_add_one _ h0]
  simp only [div_eq_mul_inv, mul_inv]
  rw [inv_Gamma a, inv_Gamma b]
  field_simp
  ring

/-- The base case `Re a > 0`, `Re b > 0`. -/
lemma hasSum_gauss_base (ha : 0 < a.re) (hb : 0 < b.re) (hc : a.re + b.re < c.re) :
    HasSum (hyperC a b c) (gaussG a b c) := by
  have hcb : 0 < (c - b).re := by rw [sub_re]; linarith
  have hc0 : 0 < c.re := by linarith
  have nb := Gamma_ne_zero_of_re_pos hb
  have nc := Gamma_ne_zero_of_re_pos hc0
  have ncb := Gamma_ne_zero_of_re_pos hcb
  have h := (hasSum_beta ha hb hc).mul_left (Gamma c / (Gamma b * Gamma (c - b)))
  have hs : Summable (hyperC a b c) := by
    refine h.summable.congr fun n => ?_
    have hbn : 0 < (b + n).re := by rw [add_re, natCast_re]; positivity
    have hcn : 0 < (c + n).re := by rw [add_re, natCast_re]; positivity
    have ncn := Gamma_ne_zero_of_re_pos hcn
    rw [betaIntegral_eq_Gamma_mul_div _ _ hbn hcb, show b + n + (c - b) = c + n by ring,
      Gamma_add_nat hb, Gamma_add_nat hc0, prod_div_distrib, hyperC]
    have h2 : ∏ i ∈ range n, ((i : ℂ) + 1) = (n.factorial : ℂ) := by
      rw [← prod_range_add_one_eq_factorial]; push_cast; rfl
    rw [Gamma_add_nat hc0] at ncn
    have h3 := left_ne_zero_of_mul ncn
    have h4 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [h2]
    field_simp
  have e : ∑' n, hyperC a b c n = gaussG a b c := by
    rw [gaussG, ← gauss_sum ha hb hc, ordinaryHypergeometric_eq_tsum]
    refine tsum_congr fun n => ?_
    rw [hyperC, ascPochhammer_eval_eq, ascPochhammer_eval_eq, ascPochhammer_eval_eq, one_pow,
      smul_eq_mul, mul_one, div_eq_mul_inv, mul_inv]
    ring
  rw [← e]; exact hs.hasSum

/-- One step: the sums for `(a,b+1;c+1)` and `(a+1,b+1;c+2)` give the sum for `(a,b;c)`. -/
lemma hasSum_gauss_step (hc : ∀ k : ℕ, c ≠ -k)
    (h1 : HasSum (hyperC a (b + 1) (c + 1)) (gaussG a (b + 1) (c + 1)))
    (h2 : HasSum (hyperC (a + 1) (b + 1) (c + 2)) (gaussG (a + 1) (b + 1) (c + 2))) :
    HasSum (hyperC a b c) (gaussG a b c) := by
  have h3 := ((hasSum_nat_add_iff' 1).2 h1).sub (h2.mul_left (a * (c - b) / (c * (c + 1))))
  refine (hasSum_nat_add_iff' 1).1 ?_
  rw [gaussG_rec a b hc]
  simp only [sum_range_one, hyperC_zero] at h3 ⊢
  rw [sub_right_comm] at h3
  exact h3.congr_fun fun k => hyperC_rec hc k

/-- The hypergeometric series at `z = 1`, for all complex `a`, `b`. -/
theorem hasSum_gauss (hc : ∀ k : ℕ, c ≠ -k) (h : a.re + b.re < c.re) :
    HasSum (hyperC a b c) (gaussG a b c) := by
  have key : ∀ (N : ℕ) (a b c : ℂ), (∀ k : ℕ, c ≠ -k) → a.re + b.re < c.re → -(N : ℝ) < a.re →
      -(N : ℝ) < b.re → HasSum (hyperC a b c) (gaussG a b c) := by
    intro N
    induction N with
    | zero =>
      intro a b c _ h h1 h2
      rw [Nat.cast_zero, neg_zero] at h1 h2
      exact hasSum_gauss_base h1 h2 h
    | succ N ih =>
      intro a b c hc h h1 h2
      have hc1 := add_one_ne hc
      have hc2 := add_one_ne hc1
      have hc3 := add_one_ne hc2
      push_cast at h1 h2
      have g2 := ih (a + 1) (b + 1) (c + 1 + 1) hc2 (by simp only [add_re, one_re]; linarith)
        (by rw [add_re, one_re]; linarith) (by rw [add_re, one_re]; linarith)
      have g3 := ih (b + 1 + 1) (a + 1) (c + 1 + 1 + 1) hc3
        (by simp only [add_re, one_re]; linarith) (by simp only [add_re, one_re]; linarith)
        (by rw [add_re, one_re]; linarith)
      have g1 : HasSum (hyperC (b + 1) a (c + 1)) (gaussG (b + 1) a (c + 1)) := by
        refine hasSum_gauss_step hc1 ?_ (by rw [show c + 1 + 2 = c + 1 + 1 + 1 by ring]; exact g3)
        rw [gaussG_symm]
        exact g2.congr_fun fun k => hyperC_symm _ _ _ k
      refine hasSum_gauss_step hc ?_ (by rw [show c + 2 = c + 1 + 1 by ring]; exact g2)
      rw [gaussG_symm]
      exact g1.congr_fun fun k => hyperC_symm _ _ _ k
  obtain ⟨N, hN⟩ := exists_nat_gt (max (-a.re) (-b.re))
  have h1 := (le_max_left _ _).trans_lt hN
  have h2 := (le_max_right _ _).trans_lt hN
  exact key N a b c hc h (by linarith) (by linarith)

/-- **Gauss's summation theorem** `₂F₁(a,b;c;1) = Γ(c)Γ(c-a-b)/(Γ(c-a)Γ(c-b))` for all complex `a`,
`b` with `Re(c-a-b) > 0` and `c` not one of `0, -1, -2, …`. Where `c-a` or `c-b` is one of
`0, -1, -2, …`, the right side is read as `0`. -/
theorem gauss_sum_general (hc : ∀ k : ℕ, c ≠ -k) (h : a.re + b.re < c.re) :
    ₂F₁ a b c (1 : ℂ) = Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)) := by
  change _ = gaussG a b c
  rw [← (hasSum_gauss hc h).tsum_eq, ordinaryHypergeometric_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [hyperC, ascPochhammer_eval_eq, ascPochhammer_eval_eq, ascPochhammer_eval_eq, one_pow,
    smul_eq_mul, mul_one, div_eq_mul_inv, mul_inv]
  ring

end Sum

/-! ### The two solutions of the recurrence -/

section Fraction

variable {a b c : ℂ}

/-- A function with the contiguous relation gives a solution of the recurrence of the fraction. -/
lemma family_rec {Φ : ℂ → ℂ → ℂ → ℂ} (h1 : ∀ a b c : ℂ, (∀ k : ℕ, c ≠ -k) →
      Φ a b c = Φ a (b + 1) (c + 1) - a * (c - b) / (c * (c + 1)) * Φ (a + 1) (b + 1) (c + 2))
    (h2 : ∀ a b c, Φ a b c = Φ b a c) (hc : ∀ k : ℕ, c ≠ -k) (n : ℕ) :
    Φ (a + (n / 2 : ℕ)) (b + ((n + 1) / 2 : ℕ)) (c + n) =
      Φ (a + ((n + 1) / 2 : ℕ)) (b + ((n + 1 + 1) / 2 : ℕ)) (c + (n + 1 : ℕ)) -
        gaussCoeff a b c (n + 1) *
          Φ (a + ((n + 2) / 2 : ℕ)) (b + ((n + 2 + 1) / 2 : ℕ)) (c + (n + 2 : ℕ)) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h := h1 (a + m) (b + m) (c + (2 * m : ℕ)) (shift_ne hc (2 * m))
    rw [show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega,
      show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 2 + 1) / 2 = m + 1 by omega, h,
      gaussCoeff_odd]
    push_cast
    rw [show c + (2 * m + 1 : ℂ) = c + 2 * m + 1 by ring,
      show c + (2 * m + 2 : ℂ) = c + 2 * m + 2 by ring, ← add_assoc, ← add_assoc,
      show c + 2 * m - (b + m) = c - b + m by ring]
  · have h := h1 (b + (m + 1 : ℕ)) (a + m) (c + (2 * m + 1 : ℕ)) (shift_ne hc (2 * m + 1))
    rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1 + 2 + 1) / 2 = m + 1 + 1 by omega, h2, h, h2 (b + _), h2 (b + _ + 1),
      show 2 * m + 1 + 1 = 2 * m + 2 by ring, gaussCoeff_even]
    push_cast
    rw [show c + (2 * m + 1 : ℂ) = c + 2 * m + 1 by ring,
      show c + (2 * m + 2 : ℂ) = c + 2 * m + 1 + 1 by ring,
      show c + (2 * m + 1 + 2 : ℂ) = c + 2 * m + 1 + 2 by ring, ← add_assoc, ← add_assoc,
      ← add_assoc, ← add_assoc, show c + 2 * m + 1 - (a + m) = c - a + m + 1 by ring,
      show c + 2 * m + 1 + 1 = c + 2 * m + 2 by ring]

lemma half_add_half (n : ℕ) : ((n / 2 : ℕ) : ℂ) + ((n + 1) / 2 : ℕ) = n := by
  have : n / 2 + (n + 1) / 2 = n := by omega
  exact_mod_cast this

lemma gaussF_eq_gaussG (a b c : ℂ) (n : ℕ) :
    gaussF a b c n = gaussG (a + (n / 2 : ℕ)) (b + ((n + 1) / 2 : ℕ)) (c + n) := by
  have h := half_add_half n
  rw [gaussF, gaussG]
  congr 3
  · linear_combination h
  · linear_combination h
  · linear_combination h

lemma gaussF_rec' (a b : ℂ) (hc : ∀ k : ℕ, c ≠ -k) (n : ℕ) :
    gaussF a b c n = gaussF a b c (n + 1) - gaussCoeff a b c (n + 1) * gaussF a b c (n + 2) := by
  rw [gaussF_eq_gaussG, gaussF_eq_gaussG, gaussF_eq_gaussG]
  exact family_rec (fun a b _ h => gaussG_rec a b h) gaussG_symm hc n

lemma gaussH_rec' (a b : ℂ) (hc : ∀ k : ℕ, c ≠ -k) (n : ℕ) :
    gaussH a b c n = gaussH a b c (n + 1) - gaussCoeff a b c (n + 1) * gaussH a b c (n + 2) :=
  family_rec (fun a b _ h => gaussK_rec a b h) gaussK_symm hc n

/-- `F₀ = ₂F₁(a,b;c;1)` and `F₁ = ₂F₁(a,b+1;c+1;1)`. -/
lemma gaussF_zero_one (hc : ∀ k : ℕ, c ≠ -k) (h : a.re + b.re < c.re) :
    gaussF a b c 0 = ₂F₁ a b c (1 : ℂ) ∧
      gaussF a b c 1 = ₂F₁ a (b + 1) (c + 1) (1 : ℂ) := by
  rw [gauss_sum_general hc h, gauss_sum_general (add_one_ne hc)
    (by simp only [add_re, one_re]; linarith), gaussF_eq_gaussG, gaussF_eq_gaussG]
  simp [gaussG]

/-- `Γ(a+m)/Γ(a+d+m) → 0` for `Re d > 0` and every complex `a`. -/
lemma tendsto_Gamma_ratio' (a : ℂ) {d : ℂ} (hd : 0 < d.re) :
    Tendsto (fun m : ℕ => Gamma (a + m) / Gamma (a + d + m)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (-a.re)
  refine (tendsto_add_atTop_iff_nat M).1 ?_
  refine (tendsto_Gamma_ratio (a := a + M) (by rw [add_re, natCast_re]; linarith) hd).congr
    fun m => ?_
  push_cast
  congr 2 <;> ring

/-- `α₁ ⋯ α_n Z_{n+1} = Z₁ B_n - Z₀ A_n` for every solution `Z` of the recurrence. -/
lemma solution_identity {α Z : ℕ → ℂ} (hZ : ∀ n, Z n = Z (n + 1) - α (n + 1) * Z (n + 2)) (n : ℕ) :
    (∏ i ∈ range n, α (i + 1)) * Z (n + 1) =
      Z 1 * den (fun _ => 1) (fun n => -α (n + 1)) n -
        Z 0 * num (fun _ => 1) (fun n => -α (n + 1)) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have := hZ 0
    simp only [prod_range_one, zero_add, num_one, den_one] at this ⊢
    linear_combination this
  | more n h1 h2 =>
    have h3 := hZ (n + 1)
    rw [num_add_two, den_add_two, prod_range_succ, prod_range_succ]
    rw [prod_range_succ] at h2
    simp only [show n + 2 + 1 = n + 1 + 2 by ring]
    linear_combination h2 - α (n + 1) * h1 +
      (∏ i ∈ range n, α (i + 1)) * α (n + 1) * h3

/-- The limit of the convergents for a recurrence with a solution `F` that is small against a
second solution `H`. This is `tendsto_of_minimal` with the case `F₀ = 0` added. -/
lemma tendsto_of_minimal' {α F H : ℕ → ℂ} (hF : ∀ n, F n = F (n + 1) - α (n + 1) * F (n + 2))
    (hH : ∀ n, H n = H (n + 1) - α (n + 1) * H (n + 2)) (hα : ∀ n, α (n + 1) ≠ 0)
    (hH0 : ∀ n, H (n + 1) ≠ 0) (hr : Tendsto (fun n => F n / H n) atTop (𝓝 0)) :
    (F 0 ≠ 0 → (∀ᶠ n in atTop, den (fun _ => 1) (fun n => -α (n + 1)) n ≠ 0) ∧
      Tendsto (fun n => num (fun _ => 1) (fun n => -α (n + 1)) n /
        den (fun _ => 1) (fun n => -α (n + 1)) n) atTop (𝓝 (F 1 / F 0))) ∧
    (F 0 = 0 → F 1 ≠ 0 → (∀ᶠ n in atTop, num (fun _ => 1) (fun n => -α (n + 1)) n ≠ 0) ∧
      Tendsto (fun n => den (fun _ => 1) (fun n => -α (n + 1)) n /
        num (fun _ => 1) (fun n => -α (n + 1)) n) atTop (𝓝 0)) := by
  set A := num (fun _ => (1 : ℂ)) (fun n => -α (n + 1)) with hA
  set B := den (fun _ => (1 : ℂ)) (fun n => -α (n + 1)) with hB
  set Q : ℕ → ℂ := fun n => ∏ i ∈ range n, α (i + 1) with hQ
  have hQ0 : ∀ n, Q n ≠ 0 := fun n => prod_ne_zero_iff.2 fun i _ => hα i
  have key : ∀ Z : ℕ → ℂ, (∀ n, Z n = Z (n + 1) - α (n + 1) * Z (n + 2)) →
      ∀ n, Q n * Z (n + 1) = Z 1 * B n - Z 0 * A n := fun Z hZ => solution_identity hZ
  set W := F 1 * H 0 - F 0 * H 1 with hW
  set r : ℕ → ℂ := fun n => F (n + 1) / H (n + 1) with hrdef
  have hr1 : Tendsto r atTop (𝓝 0) := hr.comp (tendsto_add_atTop_nat 1)
  have hFr : ∀ n, F (n + 1) = r n * H (n + 1) := fun n => (div_mul_cancel₀ _ (hH0 _)).symm
  have eB : ∀ n, B n * W = Q n * H (n + 1) * (r n * H 0 - F 0) := fun n => by
    have h1 := key F hF n
    rw [hFr n] at h1
    linear_combination (-H 0) * h1 + F 0 * key H hH n
  have eA : ∀ n, A n * W = Q n * H (n + 1) * (r n * H 1 - F 1) := fun n => by
    have h1 := key F hF n
    rw [hFr n] at h1
    linear_combination (-H 1) * h1 + F 1 * key H hH n
  have l1 : Tendsto (fun n => r n * H 0 - F 0) atTop (𝓝 (-F 0)) := by
    simpa using (hr1.mul_const (H 0)).sub_const (F 0)
  have l2 : Tendsto (fun n => r n * H 1 - F 1) atTop (𝓝 (-F 1)) := by
    simpa using (hr1.mul_const (H 1)).sub_const (F 1)
  have hQH : ∀ n, Q n * H (n + 1) ≠ 0 := fun n => mul_ne_zero (hQ0 n) (hH0 n)
  constructor
  · intro h0
    have h1 := l1.eventually_ne (neg_ne_zero.2 h0)
    obtain ⟨n0, hn0⟩ := h1.exists
    have hW0 : W ≠ 0 := fun h => by
      have := eB n0
      rw [h, mul_zero] at this
      exact mul_ne_zero (hQH _) hn0 this.symm
    constructor
    · filter_upwards [h1] with n hn h
      have := eB n
      rw [h, zero_mul] at this
      exact mul_ne_zero (hQH _) hn this.symm
    · have l3 := l2.div l1 (neg_ne_zero.2 h0)
      rw [neg_div_neg_eq] at l3
      refine l3.congr fun n => ?_
      simp only [Pi.div_apply]
      rw [← mul_div_mul_left _ _ (hQH n), ← eA, ← eB, mul_div_mul_right _ _ hW0]
  · intro h0 hF1
    have h1 := l2.eventually_ne (neg_ne_zero.2 hF1)
    obtain ⟨n0, hn0⟩ := h1.exists
    have hW0 : W ≠ 0 := fun h => by
      have := eA n0
      rw [h, mul_zero] at this
      exact mul_ne_zero (hQH _) hn0 this.symm
    constructor
    · filter_upwards [h1] with n hn h
      have := eA n
      rw [h, zero_mul] at this
      exact mul_ne_zero (hQH _) hn this.symm
    · have l3 := l1.div l2 (neg_ne_zero.2 hF1)
      rw [h0, neg_zero, zero_div] at l3
      refine l3.congr fun n => ?_
      simp only [Pi.div_apply]
      rw [← mul_div_mul_left _ _ (hQH n), ← eA, ← h0, ← eB, mul_div_mul_right _ _ hW0]

lemma Gamma_ne (hc : ∀ k : ℕ, c + k ≠ 0) (n : ℕ) : Gamma (c + n) ≠ 0 :=
  Gamma_ne_zero fun m h => hc (n + m) (by push_cast; linear_combination h)

/-- What `α_n ≠ 0` says about the parameters. -/
lemma params_ne (hα : ∀ n, gaussCoeff a b c (n + 1) ≠ 0) (m : ℕ) :
    a + m ≠ 0 ∧ c - b + m ≠ 0 ∧ b + 1 + m ≠ 0 ∧ c - a + 1 + m ≠ 0 := by
  have h1 := hα (2 * m)
  have h2 := hα (2 * m + 1)
  rw [gaussCoeff_odd] at h1
  rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, gaussCoeff_even] at h2
  have h3 := (div_ne_zero_iff.1 h1).1
  have h4 := (div_ne_zero_iff.1 h2).1
  exact ⟨left_ne_zero_of_mul h3, right_ne_zero_of_mul h3,
    by rw [add_right_comm]; exact left_ne_zero_of_mul h4,
    by rw [add_right_comm]; exact right_ne_zero_of_mul h4⟩

/-- Both statements at `z = 1`. -/
lemma gauss_one (hc : ∀ k : ℕ, c ≠ -k) (hα : ∀ n, gaussCoeff a b c (n + 1) ≠ 0)
    (h : a.re + b.re < c.re) :
    (₂F₁ a b c (1 : ℂ) ≠ 0 → (∀ᶠ n in atTop, gaussDen a b c 1 n ≠ 0) ∧
      Tendsto (fun n => gaussNum a b c 1 n / gaussDen a b c 1 n) atTop
        (𝓝 (₂F₁ a (b + 1) (c + 1) (1 : ℂ) / ₂F₁ a b c (1 : ℂ)))) ∧
    (₂F₁ a b c (1 : ℂ) = 0 → ₂F₁ a (b + 1) (c + 1) (1 : ℂ) ≠ 0 →
      (∀ᶠ n in atTop, gaussNum a b c 1 n ≠ 0) ∧
        Tendsto (fun n => gaussDen a b c 1 n / gaussNum a b c 1 n) atTop (𝓝 0)) := by
  have hd : 0 < (c - a - b).re := by rw [sub_re, sub_re]; linarith
  have gc := Gamma_ne (add_nat_ne hc)
  obtain ⟨e0, e1⟩ := gaussF_zero_one hc h
  have hH0 : ∀ n, gaussH a b c (n + 1) ≠ 0 := by
    intro n
    refine div_ne_zero (gc _) (mul_ne_zero (Gamma_ne (fun k => (params_ne hα k).1) _) ?_)
    obtain ⟨m, hm⟩ : ∃ m, (n + 1 + 1) / 2 = m + 1 := ⟨n / 2, by omega⟩
    have := Gamma_ne (fun k => (params_ne hα k).2.2.1) m
    rw [hm]
    push_cast
    rwa [add_comm (m : ℂ), ← add_assoc]
  have hr : Tendsto (fun n => gaussF a b c n / gaussH a b c n) atTop (𝓝 0) := by
    have t1 : Tendsto (fun n : ℕ => n / 2) atTop atTop := Nat.tendsto_div_const_atTop two_ne_zero
    have t2 : Tendsto (fun n : ℕ => (n + 1) / 2) atTop atTop :=
      t1.comp (tendsto_add_atTop_nat 1)
    have h3 := (((tendsto_Gamma_ratio' a hd).comp t1).mul
      ((tendsto_Gamma_ratio' b hd).comp t2)).const_mul (Gamma (c - a - b))
    rw [mul_zero, mul_zero] at h3
    refine h3.congr fun n => ?_
    have n1 := gc n
    simp only [Function.comp, gaussF, gaussH]
    rw [show a + (c - a - b) = c - b by ring, show b + (c - a - b) = c - a by ring]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    generalize Gamma (c + n) = X at *
    linear_combination (-(Gamma (c - a - b) * (Gamma (c - a + ((n + 1) / 2 : ℕ)))⁻¹ *
      (Gamma (c - b + (n / 2 : ℕ)))⁻¹ * Gamma (a + (n / 2 : ℕ)) *
        Gamma (b + ((n + 1) / 2 : ℕ)))) * mul_inv_cancel₀ n1
  have key := tendsto_of_minimal' (gaussF_rec' a b hc) (gaussH_rec' a b hc) hα hH0 hr
  rw [e0, e1] at key
  simp only [gaussNum, gaussDen, mul_one]
  exact key

/-- **Gauss's fraction at `z = 1`** (the sentence after equation (14) of the paper), for all complex
`a`, `b`, `c` with `Re(c-a-b) > 0`, `c` not one of `0, -1, -2, …` and no `α_n` zero: when
`₂F₁(a,b;c;1) ≠ 0`, the denominators `B_n` are not zero from some `n` on and
`A_n/B_n → ₂F₁(a,b+1;c+1;1)/₂F₁(a,b;c;1)`. -/
theorem gauss_fraction_one (hc : ∀ k : ℕ, c ≠ -k) (hα : ∀ n, gaussCoeff a b c (n + 1) ≠ 0)
    (h : a.re + b.re < c.re) (h0 : ₂F₁ a b c (1 : ℂ) ≠ 0) :
    (∀ᶠ n in atTop, gaussDen a b c 1 n ≠ 0) ∧
      Tendsto (fun n => gaussNum a b c 1 n / gaussDen a b c 1 n) atTop
        (𝓝 (₂F₁ a (b + 1) (c + 1) (1 : ℂ) / ₂F₁ a b c (1 : ℂ))) :=
  (gauss_one hc hα h).1 h0

/-- The exceptional case at `z = 1`: when no `α_n` is zero, `₂F₁(a,b;c;1) = 0` holds only for
`c = a`. Then `₂F₁(a,b+1;c+1;1) ≠ 0`, and the convergents tend to `∞`. -/
theorem gauss_fraction_one_pole (hc : ∀ k : ℕ, c ≠ -k) (hα : ∀ n, gaussCoeff a b c (n + 1) ≠ 0)
    (h : a.re + b.re < c.re) :
    (₂F₁ a b c (1 : ℂ) = 0 ↔ c = a) ∧ ₂F₁ a (b + 1) (c + 1) (1 : ℂ) ≠ 0 ∧
      (c = a → (∀ᶠ n in atTop, gaussNum a b c 1 n ≠ 0) ∧
        Tendsto (fun n => gaussDen a b c 1 n / gaussNum a b c 1 n) atTop (𝓝 0)) := by
  have hd : 0 < (c - a - b).re := by rw [sub_re, sub_re]; linarith
  have gd := Gamma_ne_zero_of_re_pos hd
  have gc := Gamma_ne (add_nat_ne hc)
  have g1 := Gamma_ne (fun k => (params_ne hα k).2.1) 0
  have g2 := Gamma_ne (fun k => (params_ne hα k).2.2.2) 0
  have gc0 := gc 0
  have gc1 := gc 1
  rw [Nat.cast_zero, add_zero] at g1 g2 gc0
  rw [Nat.cast_one] at gc1
  have hF1 : ₂F₁ a (b + 1) (c + 1) (1 : ℂ) ≠ 0 := by
    rw [gauss_sum_general (add_one_ne hc) (by simp only [add_re, one_re]; linarith),
      show c + 1 - a - (b + 1) = c - a - b by ring, show c + 1 - (b + 1) = c - b by ring,
      show c + 1 - a = c - a + 1 by ring]
    exact div_ne_zero (mul_ne_zero gc1 gd) (mul_ne_zero g2 g1)
  have hF0 : ₂F₁ a b c (1 : ℂ) = 0 ↔ c = a := by
    rw [gauss_sum_general hc h]
    constructor
    · intro h0
      by_contra hne
      have h1 : Gamma (c - a) ≠ 0 := by
        rw [Gamma_add_one _ (sub_ne_zero.2 hne)] at g2
        exact right_ne_zero_of_mul g2
      exact div_ne_zero (mul_ne_zero gc0 gd) (mul_ne_zero h1 g1) h0
    · rintro rfl
      rw [sub_self, Gamma_zero, zero_mul, div_zero]
  exact ⟨hF0, hF1, fun hca => (gauss_one hc hα h).2 (hF0.2 hca) hF1⟩

/-- Gauss's fraction at `z = 1` when some `α_n` is zero. If `α_{n+1} = 0` and `α₁, …, α_n` are not
zero, the fraction ends with `α_n`, and its value `A_{n+1}/B_{n+1}` is the ratio:
`₂F₁(a,b;c;1) A_{n+1} = ₂F₁(a,b+1;c+1;1) B_{n+1}`, where `A_{n+1}` and `B_{n+1}` are not both
zero. When both hypergeometric values are zero the equation says nothing; for this case see
`gauss_fraction_one_finite_zero`. -/
theorem gauss_fraction_one_finite (hc : ∀ k : ℕ, c ≠ -k) (h : a.re + b.re < c.re) {n : ℕ}
    (h0 : gaussCoeff a b c (n + 1) = 0) (hα : ∀ i < n, gaussCoeff a b c (i + 1) ≠ 0) :
    ₂F₁ a b c (1 : ℂ) * gaussNum a b c 1 (n + 1) =
        ₂F₁ a (b + 1) (c + 1) (1 : ℂ) * gaussDen a b c 1 (n + 1) ∧
      (gaussNum a b c 1 (n + 1) ≠ 0 ∨ gaussDen a b c 1 (n + 1) ≠ 0) := by
  obtain ⟨e0, e1⟩ := gaussF_zero_one hc h
  simp only [gaussNum, gaussDen, mul_one]
  constructor
  · have h1 := solution_identity (gaussF_rec' a b hc) (n + 1)
    rw [prod_range_succ, h0, e0, e1] at h1
    linear_combination h1
  · by_contra! h1
    have hd := num_den_det (x := fun _ => (1 : ℂ)) (β := fun n => -gaussCoeff a b c (n + 1)) n
    rw [h1.1, h1.2] at hd
    have h2 : (-1 : ℂ) ^ n * ∏ i ∈ range n, -gaussCoeff a b c (i + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (prod_ne_zero_iff.2 fun i hi =>
        neg_ne_zero.2 (hα i (mem_range.1 hi)))
    exact h2 (by linear_combination -hd)

end Fraction

end NAKFractions
