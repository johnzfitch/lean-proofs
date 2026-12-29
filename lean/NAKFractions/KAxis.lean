/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", Theorem 3.2: Gauss's continued
fraction at `z = 1` on the K-axis and its value.

The convergents are `A_n/B_n` with `A₀ = 0`, `A₁ = B₀ = B₁ = 1`, as in the paper's proof. The
recurrence `Z_{n-1} = Z_n - α_n Z_{n+1}` has two solutions in closed form at `z = 1`: the values
`F_n` of the paper, by Gauss's summation theorem, and
`H_{2m} = Γ(c+2m)/(Γ(a+m)Γ(b+m))`, `H_{2m+1} = Γ(c+2m+1)/(Γ(a+m)Γ(b+m+1))`.
The quotient `F_n/H_n` is of order `n^{-2δ}` with `δ = c - a - b`, so it tends to `0`, and the
convergents tend to `F₁/F₀`. The paper sums the differences `B_n/X_n - B_{n-1}/X_{n-1}` instead.
-/
import NAKFractions.Approx
import NAKFractions.GaussSum

namespace NAKFractions

open Finset Complex Filter Topology

/-! ### Convergents from a minimal solution -/

/-- If `F` and `H` solve `Z_n = Z_{n+1} - α_{n+1} Z_{n+2}` and `F_n/H_n → 0`, the convergents of
`1/(1 - α₁/(1 - α₂/(1 - ⋯)))` tend to `F₁/F₀`. -/
theorem tendsto_of_minimal {α F H : ℕ → ℂ} (hF : ∀ n, F n = F (n + 1) - α (n + 1) * F (n + 2))
    (hH : ∀ n, H n = H (n + 1) - α (n + 1) * H (n + 2)) (hα : ∀ n, α (n + 1) ≠ 0)
    (hH0 : ∀ n, H n ≠ 0) (hF0 : F 0 ≠ 0) (hr : Tendsto (fun n => F n / H n) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, den (fun _ => 1) (fun n => -α (n + 1)) n ≠ 0) ∧
      Tendsto (fun n => num (fun _ => 1) (fun n => -α (n + 1)) n /
        den (fun _ => 1) (fun n => -α (n + 1)) n) atTop (𝓝 (F 1 / F 0)) := by
  set A := num (fun _ => (1 : ℂ)) (fun n => -α (n + 1))
  set B := den (fun _ => (1 : ℂ)) (fun n => -α (n + 1))
  set Q : ℕ → ℂ := fun n => ∏ i ∈ range n, α (i + 1) with hQ
  have hQ0 : ∀ n, Q n ≠ 0 := fun n => prod_ne_zero_iff.2 fun i _ => hα i
  -- the paper's identity `α₁ ⋯ α_n Z_{n+1} = Z₁ B_n - Z₀ A_n`
  have key : ∀ Z : ℕ → ℂ, (∀ n, Z n = Z (n + 1) - α (n + 1) * Z (n + 2)) →
      ∀ n, Q n * Z (n + 1) = Z 1 * B n - Z 0 * A n := by
    intro Z hZ n
    induction n using Nat.twoStepInduction with
    | zero => simp [Q, A, B]
    | one =>
      have := hZ 0
      simp only [Q, A, B, prod_range_one, zero_add, num_one, den_one] at this ⊢
      linear_combination this
    | more n h1 h2 =>
      have e1 : A (n + 2) = A (n + 1) - α (n + 1) * A n := by
        simp only [A]; rw [num_add_two]; ring
      have e2 : B (n + 2) = B (n + 1) - α (n + 1) * B n := by
        simp only [B]; rw [den_add_two]; ring
      have e3 : Q (n + 1) = Q n * α (n + 1) := prod_range_succ _ _
      have e4 : Q (n + 2) = Q (n + 1) * α (n + 2) := prod_range_succ _ _
      have e5 := hZ (n + 1)
      rw [e1, e2]
      have e6 : Q (n + 2) * Z (n + 2 + 1) = Q (n + 1) * Z (n + 2) - Q (n + 1) * Z (n + 1) := by
        rw [e4]
        linear_combination Q (n + 1) * e5
      rw [e6, h2, e3]
      linear_combination (-α (n + 1)) * h1
  have kF := key F hF
  have kH := key H hH
  set W := F 1 * H 0 - F 0 * H 1 with hW
  set r : ℕ → ℂ := fun n => F (n + 1) / H (n + 1) with hrdef
  have hr1 : Tendsto r atTop (𝓝 0) := hr.comp (tendsto_add_atTop_nat 1)
  have hFr : ∀ n, F (n + 1) = r n * H (n + 1) := fun n => (div_mul_cancel₀ _ (hH0 _)).symm
  have eB : ∀ n, B n * W = Q n * H (n + 1) * (r n * H 0 - F 0) := fun n => by
    have h1 := kF n
    rw [hFr n] at h1
    linear_combination (-H 0) * h1 + F 0 * kH n
  have eA : ∀ n, A n * W = Q n * H (n + 1) * (r n * H 1 - F 1) := fun n => by
    have h1 := kF n
    rw [hFr n] at h1
    linear_combination (-H 1) * h1 + F 1 * kH n
  have l1 : Tendsto (fun n => r n * H 0 - F 0) atTop (𝓝 (0 * H 0 - F 0)) :=
    (hr1.mul_const _).sub_const _
  have l2 : Tendsto (fun n => r n * H 1 - F 1) atTop (𝓝 (0 * H 1 - F 1)) :=
    (hr1.mul_const _).sub_const _
  have hne : 0 * H 0 - F 0 ≠ 0 := by simpa using hF0
  have h1 : ∀ᶠ n in atTop, r n * H 0 - F 0 ≠ 0 := l1.eventually_ne hne
  have h2 : ∀ᶠ n in atTop, B n ≠ 0 := by
    filter_upwards [h1] with n hn h
    have := eB n
    rw [h, zero_mul] at this
    exact mul_ne_zero (mul_ne_zero (hQ0 n) (hH0 _)) hn this.symm
  have hW0 : W ≠ 0 := by
    obtain ⟨n, hn⟩ := h1.exists
    intro h
    have := eB n
    rw [h, mul_zero] at this
    exact mul_ne_zero (mul_ne_zero (hQ0 n) (hH0 _)) hn this.symm
  refine ⟨h2, ?_⟩
  have l3 := l2.div l1 hne
  rw [zero_mul, zero_mul, zero_sub, zero_sub, neg_div_neg_eq] at l3
  refine l3.congr' ?_
  filter_upwards [h1, h2] with n hn hB
  have hQH := mul_ne_zero (hQ0 n) (hH0 (n + 1))
  change (r n * H 1 - F 1) / (r n * H 0 - F 0) = A n / B n
  rw [← mul_div_mul_left _ _ hQH, ← eA, ← eB, mul_div_mul_right _ _ hW0]

/-! ### Gauss's fraction at `z = 1` -/

/-- The coefficients `α_{2m+1} = (a+m)(c-b+m)/((c+2m)(c+2m+1))` and
`α_{2m+2} = (b+m+1)(c-a+m+1)/((c+2m+1)(c+2m+2))` of Gauss's fraction (14), with the
paper's numbering. The value at `0` is not used. -/
noncomputable def gaussCoeff (a b c : ℂ) (n : ℕ) : ℂ :=
  if n % 2 = 1 then
    (a + (n / 2 : ℕ)) * (c - b + (n / 2 : ℕ)) /
      ((c + 2 * (n / 2 : ℕ)) * (c + 2 * (n / 2 : ℕ) + 1))
  else
    (b + (n / 2 : ℕ)) * (c - a + (n / 2 : ℕ)) /
      ((c + 2 * (n / 2 : ℕ) - 1) * (c + 2 * (n / 2 : ℕ)))

lemma gaussCoeff_odd (a b c : ℂ) (m : ℕ) : gaussCoeff a b c (2 * m + 1) =
    (a + m) * (c - b + m) / ((c + 2 * m) * (c + 2 * m + 1)) := by
  rw [gaussCoeff, ite_eq_left (by omega), show (2 * m + 1) / 2 = m by omega]

lemma gaussCoeff_even (a b c : ℂ) (m : ℕ) : gaussCoeff a b c (2 * m + 2) =
    (b + m + 1) * (c - a + m + 1) / ((c + 2 * m + 1) * (c + 2 * m + 2)) := by
  rw [gaussCoeff, ite_eq_right (by omega), show (2 * m + 2) / 2 = m + 1 by omega]
  push_cast
  congr 1 <;> ring

/-- `F_{2m} = ₂F₁(a+m, b+m; c+2m; 1)` and `F_{2m+1} = ₂F₁(a+m, b+m+1; c+2m+1; 1)` in closed form. -/
noncomputable def gaussF (a b c : ℂ) (n : ℕ) : ℂ :=
  Gamma (c + n) * Gamma (c - a - b) /
    (Gamma (c - a + ((n + 1) / 2 : ℕ)) * Gamma (c - b + (n / 2 : ℕ)))

/-- The second solution `Γ(c+2m)/(Γ(a+m)Γ(b+m))`, `Γ(c+2m+1)/(Γ(a+m)Γ(b+m+1))`. -/
noncomputable def gaussH (a b c : ℂ) (n : ℕ) : ℂ :=
  Gamma (c + n) / (Gamma (a + (n / 2 : ℕ)) * Gamma (b + ((n + 1) / 2 : ℕ)))

section Gauss

variable {a b c : ℂ}

lemma ne_zero_add (ha : 0 < a.re) (m : ℕ) : a + m ≠ 0 := fun h => by
  have := congr_arg re h
  rw [add_re, natCast_re, zero_re] at this
  linarith [m.cast_nonneg (α := ℝ)]

lemma Gamma_add_nat_ne_zero (ha : 0 < a.re) (m : ℕ) : Gamma (a + m) ≠ 0 :=
  Gamma_ne_zero_of_re_pos (by rw [add_re, natCast_re]; positivity)

lemma Gamma_add_nat_succ (ha : 0 < a.re) (m : ℕ) :
    Gamma (a + (m + 1 : ℕ)) = (a + m) * Gamma (a + m) := by
  rw [Nat.cast_succ, ← add_assoc, Gamma_add_one _ (ne_zero_add ha m)]

lemma gaussF_even (a b c : ℂ) (m : ℕ) : gaussF a b c (2 * m) =
    Gamma (c + (2 * m : ℕ)) * Gamma (c - a - b) / (Gamma (c - a + m) * Gamma (c - b + m)) := by
  rw [gaussF, show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega]

lemma gaussF_odd (a b c : ℂ) (m : ℕ) : gaussF a b c (2 * m + 1) =
    Gamma (c + (2 * m + 1 : ℕ)) * Gamma (c - a - b) /
      (Gamma (c - a + (m + 1 : ℕ)) * Gamma (c - b + m)) := by
  rw [gaussF, show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega]

lemma gaussH_even (a b c : ℂ) (m : ℕ) : gaussH a b c (2 * m) =
    Gamma (c + (2 * m : ℕ)) / (Gamma (a + m) * Gamma (b + m)) := by
  rw [gaussH, show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega]

lemma gaussH_odd (a b c : ℂ) (m : ℕ) : gaussH a b c (2 * m + 1) =
    Gamma (c + (2 * m + 1 : ℕ)) / (Gamma (a + m) * Gamma (b + (m + 1 : ℕ))) := by
  rw [gaussH, show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega]

lemma gaussF_rec (ha : 0 < a.re) (hb : 0 < b.re) (hc : a.re + b.re < c.re) (n : ℕ) :
    gaussF a b c n = gaussF a b c (n + 1) - gaussCoeff a b c (n + 1) * gaussF a b c (n + 2) := by
  have hcb : 0 < (c - b).re := by rw [sub_re]; linarith
  have hca : 0 < (c - a).re := by rw [sub_re]; linarith
  have hc0 : 0 < c.re := by linarith
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h1 := ne_zero_add hc0 (2 * m)
    have h2 := ne_zero_add hc0 (2 * m + 1)
    have h3 := ne_zero_add hca m
    have h4 := ne_zero_add hcb m
    have g1 := Gamma_add_nat_ne_zero hc0 (2 * m)
    have g2 := Gamma_add_nat_ne_zero hca m
    have g3 := Gamma_add_nat_ne_zero hcb m
    rw [show 2 * m + 2 = 2 * (m + 1) by ring, gaussCoeff_odd, gaussF_even, gaussF_odd, gaussF_even,
      show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Gamma_add_nat_succ hc0 (2 * m + 1),
      Gamma_add_nat_succ hc0 (2 * m), Gamma_add_nat_succ hca, Gamma_add_nat_succ hcb]
    generalize Gamma (c + (2 * m : ℕ)) = G at *
    generalize Gamma (c - a + m) = G1 at *
    generalize Gamma (c - b + m) = G2 at *
    push_cast at h1 h2 ⊢
    rw [← add_assoc] at h2 ⊢
    field_simp
    ring
  · have h1 := ne_zero_add hc0 (2 * m + 1)
    have h2 := ne_zero_add hc0 (2 * m + 2)
    have h3 := ne_zero_add hca (m + 1)
    have h4 := ne_zero_add hcb m
    have g1 := Gamma_add_nat_ne_zero hc0 (2 * m + 1)
    have g2 := Gamma_add_nat_ne_zero hca (m + 1)
    have g3 := Gamma_add_nat_ne_zero hcb m
    rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, show 2 * m + 1 + 1 = 2 * m + 2 by ring,
      gaussCoeff_even, show 2 * m + 2 = 2 * (m + 1) by ring, gaussF_odd, gaussF_even, gaussF_odd,
      show 2 * (m + 1) = 2 * m + 2 by ring, Gamma_add_nat_succ hc0 (2 * m + 2),
      show 2 * m + 2 = 2 * m + 1 + 1 by ring, Gamma_add_nat_succ hc0 (2 * m + 1),
      Gamma_add_nat_succ hca (m + 1), Gamma_add_nat_succ hcb]
    generalize Gamma (c + (2 * m + 1 : ℕ)) = G at *
    generalize Gamma (c - a + (m + 1 : ℕ)) = G1 at *
    generalize Gamma (c - b + m) = G2 at *
    have e1 : c + ((2 * m + 1 : ℕ) : ℂ) = c + 2 * m + 1 := by push_cast; ring
    have e2 : c + ((2 * m + 1 + 1 : ℕ) : ℂ) = c + 2 * m + 2 := by push_cast; ring
    have e2' : c + ((2 * m + 2 : ℕ) : ℂ) = c + 2 * m + 2 := by push_cast; ring
    have e3 : c - a + ((m + 1 : ℕ) : ℂ) = c - a + m + 1 := by push_cast; ring
    rw [e1] at h1 ⊢
    rw [e2'] at h2
    rw [e2]
    rw [e3] at h3 ⊢
    field_simp
    ring

lemma gaussH_rec (ha : 0 < a.re) (hb : 0 < b.re) (hc : a.re + b.re < c.re) (n : ℕ) :
    gaussH a b c n = gaussH a b c (n + 1) - gaussCoeff a b c (n + 1) * gaussH a b c (n + 2) := by
  have hc0 : 0 < c.re := by linarith
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h1 := ne_zero_add hc0 (2 * m)
    have h2 := ne_zero_add hc0 (2 * m + 1)
    have h3 := ne_zero_add ha m
    have h4 := ne_zero_add hb m
    have g1 := Gamma_add_nat_ne_zero hc0 (2 * m)
    have g2 := Gamma_add_nat_ne_zero ha m
    have g3 := Gamma_add_nat_ne_zero hb m
    rw [show 2 * m + 2 = 2 * (m + 1) by ring, gaussCoeff_odd, gaussH_even, gaussH_odd, gaussH_even,
      show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Gamma_add_nat_succ hc0 (2 * m + 1),
      Gamma_add_nat_succ hc0 (2 * m), Gamma_add_nat_succ ha, Gamma_add_nat_succ hb]
    generalize Gamma (c + (2 * m : ℕ)) = G at *
    generalize Gamma (a + m) = G1 at *
    generalize Gamma (b + m) = G2 at *
    push_cast at h1 h2 ⊢
    rw [← add_assoc] at h2 ⊢
    field_simp
    ring
  · have h1 := ne_zero_add hc0 (2 * m + 1)
    have h2 := ne_zero_add hc0 (2 * m + 2)
    have h3 := ne_zero_add ha m
    have h4 := ne_zero_add hb (m + 1)
    have g1 := Gamma_add_nat_ne_zero hc0 (2 * m + 1)
    have g2 := Gamma_add_nat_ne_zero ha m
    have g3 := Gamma_add_nat_ne_zero hb (m + 1)
    rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, show 2 * m + 1 + 1 = 2 * m + 2 by ring,
      gaussCoeff_even, show 2 * m + 2 = 2 * (m + 1) by ring, gaussH_odd, gaussH_even, gaussH_odd,
      show 2 * (m + 1) = 2 * m + 2 by ring, Gamma_add_nat_succ hc0 (2 * m + 2),
      show 2 * m + 2 = 2 * m + 1 + 1 by ring, Gamma_add_nat_succ hc0 (2 * m + 1),
      Gamma_add_nat_succ hb (m + 1), Gamma_add_nat_succ ha]
    generalize Gamma (c + (2 * m + 1 : ℕ)) = G at *
    generalize Gamma (b + (m + 1 : ℕ)) = G1 at *
    generalize Gamma (a + m) = G2 at *
    have e1 : c + ((2 * m + 1 : ℕ) : ℂ) = c + 2 * m + 1 := by push_cast; ring
    have e2 : c + ((2 * m + 1 + 1 : ℕ) : ℂ) = c + 2 * m + 2 := by push_cast; ring
    have e2' : c + ((2 * m + 2 : ℕ) : ℂ) = c + 2 * m + 2 := by push_cast; ring
    have e3 : b + ((m + 1 : ℕ) : ℂ) = b + m + 1 := by push_cast; ring
    rw [e1] at h1 ⊢
    rw [e2'] at h2
    rw [e2]
    rw [e3] at h4 ⊢
    field_simp
    ring

lemma gaussCoeff_ne_zero (ha : 0 < a.re) (hb : 0 < b.re) (hc : a.re + b.re < c.re) (n : ℕ) :
    gaussCoeff a b c (n + 1) ≠ 0 := by
  have hcb : 0 < (c - b).re := by rw [sub_re]; linarith
  have hca : 0 < (c - a).re := by rw [sub_re]; linarith
  have hc0 : 0 < c.re := by linarith
  have e1 : ∀ (w : ℂ) (m : ℕ), w + ((m + 1 : ℕ) : ℂ) = w + m + 1 := fun w m => by push_cast; ring
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h1 := ne_zero_add hc0 (2 * m)
    have h2 := ne_zero_add hc0 (2 * m + 1)
    rw [e1] at h2
    push_cast at h1 h2
    rw [gaussCoeff_odd]
    exact div_ne_zero (mul_ne_zero (ne_zero_add ha m) (ne_zero_add hcb m)) (mul_ne_zero h1 h2)
  · have h1 := ne_zero_add hc0 (2 * m + 1)
    have h2 := ne_zero_add hc0 (2 * m + 2)
    have h3 := ne_zero_add hb (m + 1)
    have h4 := ne_zero_add hca (m + 1)
    rw [e1] at h1 h3 h4
    push_cast at h1 h2
    rw [← add_assoc] at h2
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, gaussCoeff_even]
    exact div_ne_zero (mul_ne_zero h3 h4) (mul_ne_zero h1 h2)

/-- `Γ(a+m)/Γ(a+d+m) = B(a+m, d)/Γ(d) → 0` for `Re d > 0`. -/
lemma tendsto_Gamma_ratio {a d : ℂ} (ha : 0 < a.re) (hd : 0 < d.re) :
    Tendsto (fun m : ℕ => Gamma (a + m) / Gamma (a + d + m)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => betaIntegral (a + m) d) atTop (𝓝 0) := by
    simp_rw [betaIntegral_eq_Ioo]
    rw [show (0 : ℂ) = ∫ t in Set.Ioo (0 : ℝ) 1, (0 : ℂ) by simp]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun t => t ^ (a.re - 1) * (1 - t) ^ (d.re - 1)) (fun m => ?_) ?_ (fun m => ?_) ?_
    · exact (integrableOn_beta (u := a + m) (by rw [add_re, natCast_re]; positivity) hd).1
    · exact MeasureTheory.IntegrableOn.congr_fun (integrableOn_beta ha hd).norm
        (fun t ht => norm_beta ht) measurableSet_Ioo
    · refine (MeasureTheory.ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
      rw [norm_beta ht]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (sub_pos.2 ht.2).le _)
      refine Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le ?_
      rw [add_re, natCast_re]
      linarith [m.cast_nonneg (α := ℝ)]
    · refine (MeasureTheory.ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
      have h2 : Tendsto (fun m : ℕ => (t : ℂ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one
          (by rw [norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2)
      have h3 := h2.const_mul ((t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (d - 1))
      rw [mul_zero] at h3
      refine h3.congr fun m => ?_
      rw [show a + m - 1 = a - 1 + m by ring, cpow_add _ _ ht0, cpow_natCast]
      ring
  have h2 := h1.div_const (Gamma d)
  rw [zero_div] at h2
  refine h2.congr fun m => ?_
  rw [betaIntegral_eq_Gamma_mul_div _ _ (by rw [add_re, natCast_re]; positivity) hd,
    show a + m + d = a + d + m by ring]
  have := Gamma_ne_zero_of_re_pos hd
  field_simp

lemma tendsto_gaussF_div_gaussH (ha : 0 < a.re) (hb : 0 < b.re) (hc : a.re + b.re < c.re) :
    Tendsto (fun n => gaussF a b c n / gaussH a b c n) atTop (𝓝 0) := by
  have hd : 0 < (c - a - b).re := by rw [sub_re, sub_re]; linarith
  have hc0 : 0 < c.re := by linarith
  have h1 := tendsto_Gamma_ratio ha hd
  have h2 := tendsto_Gamma_ratio hb hd
  rw [show a + (c - a - b) = c - b by ring] at h1
  rw [show b + (c - a - b) = c - a by ring] at h2
  have t1 : Tendsto (fun n : ℕ => n / 2) atTop atTop := Nat.tendsto_div_const_atTop two_ne_zero
  have t2 : Tendsto (fun n : ℕ => (n + 1) / 2) atTop atTop := t1.comp (tendsto_add_atTop_nat 1)
  have h3 := ((h1.comp t1).mul (h2.comp t2)).const_mul (Gamma (c - a - b))
  rw [mul_zero, mul_zero] at h3
  refine h3.congr fun n => ?_
  have n1 := Gamma_add_nat_ne_zero hc0 n
  simp only [Function.comp, gaussF, gaussH]
  field_simp

/-- `F_{2m} = ₂F₁(a+m, b+m; c+2m; 1)`, by Gauss's summation theorem. -/
theorem gaussF_eq_even {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : a.re + b.re < c.re) (m : ℕ) :
    gaussF a b c (2 * m) = ₂F₁ (a + m) (b + m) (c + 2 * m) (1 : ℂ) := by
  have hm := m.cast_nonneg (α := ℝ)
  have e : (2 * m : ℂ).re = 2 * m := by simp
  rw [gaussF_even, gauss_sum (by rw [add_re, natCast_re]; linarith)
    (by rw [add_re, natCast_re]; linarith)
    (by rw [add_re, add_re, add_re, natCast_re, e]; linarith)]
  push_cast
  congr 3 <;> ring

/-- `F_{2m+1} = ₂F₁(a+m, b+m+1; c+2m+1; 1)`, by Gauss's summation theorem. -/
theorem gaussF_eq_odd {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : a.re + b.re < c.re) (m : ℕ) :
    gaussF a b c (2 * m + 1) = ₂F₁ (a + m) (b + m + 1) (c + 2 * m + 1) (1 : ℂ) := by
  have hm := m.cast_nonneg (α := ℝ)
  have e : (2 * m : ℂ).re = 2 * m := by simp
  rw [gaussF_odd, gauss_sum (by rw [add_re, natCast_re]; linarith)
    (by rw [add_re, add_re, natCast_re, one_re]; linarith)
    (by rw [add_re, add_re, add_re, add_re, add_re, natCast_re, e, one_re]; linarith)]
  push_cast
  congr 3 <;> ring

/-- **Gauss's fraction at `z = 1`**, equation (13): for `Re a > 0`, `Re b > 0`
and `Re(c-a-b) > 0` the denominators `B_n` are not zero for large `n`, and
`A_n/B_n → ₂F₁(a,b+1;c+1;1)/₂F₁(a,b;c;1)`. -/
theorem gauss_fraction {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : a.re + b.re < c.re) :
    (∀ᶠ n in atTop, den (fun _ => 1) (fun n => -gaussCoeff a b c (n + 1)) n ≠ 0) ∧
      Tendsto (fun n => num (fun _ => 1) (fun n => -gaussCoeff a b c (n + 1)) n /
        den (fun _ => 1) (fun n => -gaussCoeff a b c (n + 1)) n) atTop
        (𝓝 (₂F₁ a (b + 1) (c + 1) (1 : ℂ) / ₂F₁ a b c (1 : ℂ))) := by
  have hcb : 0 < (c - b).re := by rw [sub_re]; linarith
  have hca : 0 < (c - a).re := by rw [sub_re]; linarith
  have hc0 : 0 < c.re := by linarith
  have hd : 0 < (c - a - b).re := by rw [sub_re, sub_re]; linarith
  have h := tendsto_of_minimal (gaussF_rec ha hb hc) (gaussH_rec ha hb hc)
    (gaussCoeff_ne_zero ha hb hc)
    (fun n => div_ne_zero (Gamma_add_nat_ne_zero hc0 n)
      (mul_ne_zero (Gamma_add_nat_ne_zero ha _) (Gamma_add_nat_ne_zero hb _)))
    (div_ne_zero (mul_ne_zero (Gamma_add_nat_ne_zero hc0 0) (Gamma_ne_zero_of_re_pos hd))
      (mul_ne_zero (Gamma_add_nat_ne_zero hca _) (Gamma_add_nat_ne_zero hcb _)))
    (tendsto_gaussF_div_gaussH ha hb hc)
  have e0 := gaussF_eq_even ha hb hc 0
  have e1 := gaussF_eq_odd ha hb hc 0
  simp only [mul_zero, Nat.cast_zero, add_zero, zero_add] at e0 e1
  rw [e0, e1] at h
  exact h

/-- The value of the ratio: `₂F₁(a,b+1;c+1;1)/₂F₁(a,b;c;1) = c/(c-a)`. -/
theorem gauss_ratio {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : a.re + b.re < c.re) :
    ₂F₁ a (b + 1) (c + 1) (1 : ℂ) / ₂F₁ a b c (1 : ℂ) = c / (c - a) := by
  have hcb : 0 < (c - b).re := by rw [sub_re]; linarith
  have hca : 0 < (c - a).re := by rw [sub_re]; linarith
  have hc0 : 0 < c.re := by linarith
  have hd : 0 < (c - a - b).re := by rw [sub_re, sub_re]; linarith
  have n1 := Gamma_ne_zero_of_re_pos hcb
  have n2 := Gamma_ne_zero_of_re_pos hca
  have n3 := Gamma_ne_zero_of_re_pos hc0
  have n4 := Gamma_ne_zero_of_re_pos hd
  have m1 : c ≠ 0 := by simpa using ne_zero_add hc0 0
  have m2 : c - a ≠ 0 := by simpa using ne_zero_add hca 0
  rw [gauss_sum ha hb hc, gauss_sum ha (by rw [add_re, one_re]; linarith)
    (by rw [add_re, add_re, one_re]; linarith), show c + 1 - a - (b + 1) = c - a - b by ring,
    show c + 1 - (b + 1) = c - b by ring, show c + 1 - a = c - a + 1 by ring,
    Gamma_add_one _ m1, Gamma_add_one _ m2]
  field_simp

end Gauss

/-! ### Theorem 3.2 -/

/-- The coefficients `γ_{2m+1}(ξ) = (3/4+iξ+m)(1+2iξ+m)/((7/4+iξ+2m)(11/4+iξ+2m))` and
`γ_{2m+2}(ξ) = (7/4-iξ+m)(2+m)/((11/4+iξ+2m)(15/4+iξ+2m))` of (16), with the paper's
numbering. The value at `0` is not used. -/
noncomputable def gammaK (ξ : ℝ) (n : ℕ) : ℂ :=
  gaussCoeff (3 / 4 + I * ξ) (3 / 4 - I * ξ) (7 / 4 + I * ξ) n

/-- **Theorem 3.2**, equation (16), odd index. -/
theorem gammaK_odd (ξ : ℝ) (m : ℕ) : gammaK ξ (2 * m + 1) =
    (3 / 4 + I * ξ + m) * (1 + 2 * I * ξ + m) /
      ((7 / 4 + I * ξ + 2 * m) * (11 / 4 + I * ξ + 2 * m)) := by
  rw [gammaK, gaussCoeff_odd]
  congr 2 <;> ring

/-- **Theorem 3.2**, equation (16), even index. -/
theorem gammaK_even (ξ : ℝ) (m : ℕ) : gammaK ξ (2 * m + 2) =
    (7 / 4 - I * ξ + m) * (2 + m) /
      ((11 / 4 + I * ξ + 2 * m) * (15 / 4 + I * ξ + 2 * m)) := by
  rw [gammaK, gaussCoeff_even]
  congr 1 <;> ring

/-- **Theorem 3.2**: for real `ξ` the convergents `A_n/B_n` of
`1/(1 - γ₁(ξ)/(1 - γ₂(ξ)/(1 - ⋯)))` have `B_n ≠ 0` for large `n` and tend to `7/4 + iξ`. -/
theorem K_fraction (ξ : ℝ) :
    (∀ᶠ n in atTop, den (fun _ => 1) (fun n => -gammaK ξ (n + 1)) n ≠ 0) ∧
      Tendsto (fun n => num (fun _ => 1) (fun n => -gammaK ξ (n + 1)) n /
        den (fun _ => 1) (fun n => -gammaK ξ (n + 1)) n) atTop (𝓝 (7 / 4 + I * ξ)) := by
  have ha : 0 < (3 / 4 + I * ξ : ℂ).re := by simp
  have hb : 0 < (3 / 4 - I * ξ : ℂ).re := by simp
  have hc : (3 / 4 + I * ξ : ℂ).re + (3 / 4 - I * ξ : ℂ).re < (7 / 4 + I * ξ : ℂ).re := by
    simp; norm_num
  have h := gauss_fraction ha hb hc
  rw [gauss_ratio ha hb hc, show (7 / 4 + I * ξ - (3 / 4 + I * ξ) : ℂ) = 1 by ring, div_one] at h
  exact h

/-- **Theorem 3.2**, equation (15): the ratio of the two hypergeometric values is
`7/4 + iξ`. -/
theorem K_ratio (ξ : ℝ) :
    ₂F₁ (3 / 4 + I * ξ : ℂ) (3 / 4 - I * ξ + 1) (7 / 4 + I * ξ + 1) (1 : ℂ) /
      ₂F₁ (3 / 4 + I * ξ : ℂ) (3 / 4 - I * ξ) (7 / 4 + I * ξ) (1 : ℂ) = 7 / 4 + I * ξ := by
  rw [gauss_ratio (by simp) (by simp) (by simp; norm_num),
    show (7 / 4 + I * ξ - (3 / 4 + I * ξ) : ℂ) = 1 by ring, div_one]

/-- **Theorem 3.2**, equation (17):
`₂F₁(a,b+1;c+1;1) = (7/4 + iξ)(3/4 + iξ) c^raw(ξ)`. -/
theorem K_contiguous (ξ : ℝ) :
    ₂F₁ (3 / 4 + I * ξ : ℂ) (3 / 4 - I * ξ + 1) (7 / 4 + I * ξ + 1) (1 : ℂ) =
      (7 / 4 + I * ξ) * (3 / 4 + I * ξ) * craw ξ := by
  have h1 := craw_eq_hypergeometric ξ
  have h2 := K_ratio ξ
  have h3 : (3 / 4 + I * ξ : ℂ) ≠ 0 := fun h => by
    have := congr_arg re h; simp at this
  have h4 : ₂F₁ (3 / 4 + I * ξ : ℂ) (3 / 4 - I * ξ) (7 / 4 + I * ξ) (1 : ℂ) =
      (3 / 4 + I * ξ) * craw ξ := by
    rw [h1, ← mul_assoc, mul_one_div_cancel h3, one_mul]
  rw [div_eq_iff (by rw [h4]; exact mul_ne_zero h3 (craw_ne_zero ξ)), h4] at h2
  rw [h2, mul_assoc]

end NAKFractions
