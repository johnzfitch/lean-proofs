/-
"How many points can a rotation separate?", Proposition 11.3 (The real case), the values for the
measures of the real idempotents: `κ_2 = (3/16)(1 - a)`, `κ_3 = 1/16` at `a = 1/3`, the strict
inequality for three points, and the limits `3/4` and `1` of the shares of three and four points.
-/
import RotationSeparation.RealMeasure

namespace RotationSeparation

open Finset MeasureTheory Polynomial Filter Topology

variable {a φ ψ L : ℝ} {k n : ℕ}

/-! ### Three points: the inequality is strict -/

lemma quad_mem (b : ℝ) : (X ^ 2 - C b : ℝ[X]) ∈ parityPoly 2 := by
  refine mem_parityPoly_of_eval ?_ fun x => ?_
  · rw [natDegree_X_pow_sub_C]
  · simp

lemma avg_quad (b : ℝ) :
    avg (fun x => (X ^ 2 - C b : ℝ[X]).eval (Real.sin x) ^ 2) = 3 / 8 - b + b ^ 2 := by
  have h : (fun x => (X ^ 2 - C b : ℝ[X]).eval (Real.sin x) ^ 2) =
      fun x => (Real.sin x ^ 4 + (-2 * b) * Real.sin x ^ 2) + b ^ 2 := by
    funext x; simp only [eval_sub, eval_pow, eval_X, eval_C]; ring
  rw [h, avg_add (by fun_prop) (by fun_prop), avg_add (by fun_prop) (by fun_prop), avg_const_mul,
    avg_sin_four, avg_sin_sq, avg_const]
  ring

/-- The bound for `λ_3` from the polynomial `y² - b`. -/
lemma three_real_le (ha : a ∈ Set.Icc (0 : ℝ) 1) (φ b : ℝ) :
    lamMin (toep 3 (nu (massR a) (tref φ))) * (3 / 8 - b + b ^ 2) ≤
      1 / 4 * (1 - 3 * a) ^ 2 * b ^ 2 + 3 * a * (1 - a) * (Real.sin (φ / 2) ^ 2 - b) ^ 2 +
        3 / 4 * (1 - a) ^ 2 * (Real.sin φ ^ 2 - b) ^ 2 := by
  have := nu_prob (isMass_massR ha) (tref φ)
  have h := lamMin_mul_avg_le (nu_symm (massR a) (tref φ)) (quad_mem b)
  rw [avg_quad] at h
  refine h.trans (le_of_eq ?_)
  rw [integral_massR ha φ fun x => (X ^ 2 - C b : ℝ[X]).eval (Real.sin (x / 2)) ^ 2]
  simp only [eval_sub, eval_pow, eval_X, eval_C, neg_div, Real.sin_neg, zero_div, Real.sin_zero]
  rw [mul_div_cancel_left₀ φ two_ne_zero]; ring

/-- For every real idempotent and every angle `φ ≤ ψ` the bound `B_3(ψ)` is not attained. -/
theorem three_real_lt (ha : a ∈ Set.Icc (0 : ℝ) 1) (h0 : 0 ≤ φ) (h1 : φ ≤ ψ) (h2 : 0 < ψ)
    (h3 : ψ < Real.pi / 2) : lamMin (toep 3 (nu (massR a) (tref φ))) < B 2 ψ := by
  have hpi := Real.pi_pos
  have key := three_real_le ha φ
  have hσ : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi h2 (by linarith)
  have hB : B 2 ψ * (3 / 8 - Real.sin ψ ^ 2 / 2 + (Real.sin ψ ^ 2 / 2) ^ 2) =
      (Real.sin ψ ^ 2 / 2) ^ 2 := by
    have h4 : 0 < 1 + 2 * Real.cos ψ ^ 4 := by positivity
    have h5 : Real.cos ψ ^ 4 = (1 - Real.sin ψ ^ 2) ^ 2 := by rw [← Real.cos_sq']; ring
    rw [B_two ⟨h2.le, h3.le⟩, div_mul_eq_mul_div, div_eq_iff h4.ne', h5]; ring
  have hBpos : 0 < B 2 ψ := B_pos h2 (by linarith)
  have hs : Real.sin φ ≤ Real.sin ψ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h3.le h1
  set lam := lamMin (toep 3 (nu (massR a) (tref φ)))
  set S := Real.sin ψ ^ 2 with hS
  have hSpos : 0 < S := by positivity
  have hS1 : S ≤ 1 := Real.sin_sq_le_one ψ
  have hD : ∀ b : ℝ, 0 < 3 / 8 - b + b ^ 2 := fun b => by nlinarith [sq_nonneg (b - 1 / 2)]
  -- it is enough to find one `b` with a smaller quotient
  have fin : ∀ b : ℝ, 1 / 4 * (1 - 3 * a) ^ 2 * b ^ 2 +
      3 * a * (1 - a) * (Real.sin (φ / 2) ^ 2 - b) ^ 2 +
        3 / 4 * (1 - a) ^ 2 * (Real.sin φ ^ 2 - b) ^ 2 < B 2 ψ * (3 / 8 - b + b ^ 2) →
      lam < B 2 ψ := fun b hb =>
    lt_of_mul_lt_mul_right ((key b).trans_lt hb) (hD b).le
  rcases h0.eq_or_lt with rfl | h0
  · refine fin 0 ?_
    rw [zero_div, Real.sin_zero]
    have := mul_pos hBpos (hD 0)
    linarith
  rcases ha.2.eq_or_lt with rfl | ha1
  · refine fin 0 ?_
    have := mul_pos hBpos (hD 0)
    linarith
  obtain ⟨p1, p2⟩ := sin_facts h0 (by linarith)
  have q0 : 0 < Real.sin φ := p1.trans p2
  have q1 : Real.sin φ ^ 2 ≤ S := pow_le_pow_left₀ q0.le hs 2
  have q2 : Real.sin (φ / 2) ^ 2 < S := (pow_lt_pow_left₀ p2 p1.le two_ne_zero).trans_le q1
  have q3 : 0 < Real.sin (φ / 2) ^ 2 := by positivity
  have q4 : 0 < Real.sin φ ^ 2 := by positivity
  have sqle : ∀ x : ℝ, 0 ≤ x → x ≤ S → (x - S / 2) ^ 2 ≤ (S / 2) ^ 2 := fun x h h' => by
    nlinarith [mul_nonneg h (sub_nonneg.2 h')]
  have sqlt : ∀ x : ℝ, 0 < x → x < S → (x - S / 2) ^ 2 < (S / 2) ^ 2 := fun x h h' => by
    nlinarith [mul_pos h (sub_pos.2 h')]
  have hsum : 1 / 4 * (1 - 3 * a) ^ 2 + 3 * a * (1 - a) + 3 / 4 * (1 - a) ^ 2 = 1 := by ring
  rcases ha.1.eq_or_lt with rfl | ha0
  · rcases q1.eq_or_lt with hq | hq
    · -- `a = 0`, `φ = ψ`: move `b` away from `S / 2`
      set c := S / 2 - B 2 ψ * (1 - S) with hc
      have hc0 : 0 < c := by
        have h4 : B 2 ψ * (1 - S) * (3 / 8 - S / 2 + (S / 2) ^ 2) <
            S / 2 * (3 / 8 - S / 2 + (S / 2) ^ 2) := by
          have : B 2 ψ * (1 - S) * (3 / 8 - S / 2 + (S / 2) ^ 2) = (S / 2) ^ 2 * (1 - S) := by
            linear_combination (1 - S) * hB
          rw [this]
          nlinarith [mul_pos hSpos (by nlinarith [sq_nonneg (S - 2 / 3)] :
            0 < 3 - 8 * S + 6 * S ^ 2)]
        have := lt_of_mul_lt_mul_right h4 (hD (S / 2)).le
        linarith
      refine fin (S / 2 + c / 2) ?_
      rw [hq]
      have e1 : B 2 ψ * (3 / 8 - (S / 2 + c / 2) + (S / 2 + c / 2) ^ 2) =
          (S / 2) ^ 2 - B 2 ψ * (1 - S) * (c / 2) + B 2 ψ * (c / 2) ^ 2 := by
        linear_combination hB
      have e2 : B 2 ψ * (1 - S) = S / 2 - c := by rw [hc]; ring
      rw [e1, e2]
      have h5 : 0 ≤ B 2 ψ * (c / 2) ^ 2 := by positivity
      nlinarith [mul_pos hc0 hc0]
    · refine fin (S / 2) ?_
      rw [hB]
      have := sqlt _ q4 hq
      linarith
  · refine fin (S / 2) ?_
    rw [hB]
    have e1 := sqlt _ q3 q2
    have e2 := sqle _ q4.le q1
    have w1 : 0 < 3 * a * (1 - a) := mul_pos (by linarith) (by linarith)
    have w2 : 0 ≤ 3 / 4 * (1 - a) ^ 2 := by positivity
    have := mul_lt_mul_of_pos_left e1 w1
    have := mul_le_mul_of_nonneg_left e2 w2
    have h6 : (S / 2) ^ 2 = (1 / 4 * (1 - 3 * a) ^ 2 + 3 * a * (1 - a) + 3 / 4 * (1 - a) ^ 2) *
        (S / 2) ^ 2 := by rw [hsum, one_mul]
    linarith

/-- The supremum is attained. -/
lemma LamRS_attained (hk : 0 < k) (hL : L ∈ Set.Ico (0 : ℝ) (4 / 5)) :
    ∃ φ, 0 ≤ φ ∧ φ ≤ phiL 1 L ∧ ∃ a ∈ Set.Icc (0 : ℝ) 1,
      LamRS k L = lamMin (toep k (nu (massR a) (tref φ))) := by
  obtain ⟨h1, h2, h3, h4⟩ := le_phiL_of_lt hL
  have hpi := Real.pi_pos
  set A : Set (ℝ × ℝ) := Set.Icc 0 (phiL 1 L) ×ˢ Set.Icc 0 1 with hA
  have hcomp : IsCompact A := isCompact_Icc.prod isCompact_Icc
  have hne : A.Nonempty := ⟨(0, 0), ⟨le_rfl, h1.1⟩, le_rfl, zero_le_one⟩
  have husc : UpperSemicontinuousOn (fun p : ℝ × ℝ =>
      lamMin (toep k (nu (massR p.2) (tref p.1)))) A := by
    rw [show (fun p : ℝ × ℝ => lamMin (toep k (nu (massR p.2) (tref p.1)))) = fun p =>
      ⨅ c : {c : Fin k → ℝ // c ⬝ᵥ c = 1},
        c.1 ⬝ᵥ ((toep k (nu (massR p.2) (tref p.1))).mulVec c.1) from
      funext fun p => lamMin_eq_iInf (isHermitian_toep _ _) hk]
    refine upperSemicontinuousOn_ciInf (fun p hp => ?_) fun c => ?_
    · refine ⟨lamMin (toep k (nu (massR p.2) (tref p.1))), ?_⟩
      rintro _ ⟨c, rfl⟩
      have := lamMin_mul_le (isHermitian_toep k (nu (massR p.2) (tref p.1))) hk c.1
      rwa [c.2, mul_one] at this
    · refine ContinuousOn.upperSemicontinuousOn ?_
      have : ContinuousOn (fun p : ℝ × ℝ => ∑ i, c.1 i * ∑ j : Fin k,
          (1 / 4 * (1 - 3 * p.2) ^ 2 + 3 * p.2 * (1 - p.2) * Real.cos (((i : ℝ) - j) * p.1) +
            3 / 4 * (1 - p.2) ^ 2 * Real.cos (((i : ℝ) - j) * (2 * p.1))) * c.1 j) A := by
        fun_prop
      refine this.congr fun p hp => ?_
      simp only [dotProduct, Matrix.mulVec, toep_massR hp.2]
  obtain ⟨⟨φ, a⟩, ⟨hφ, ha⟩, hmax⟩ := husc.exists_isMaxOn hne hcomp
  refine ⟨φ, hφ.1, hφ.2, a, ha, le_antisymm (csSup_le (LamRS_nonempty hL.1 k) ?_) ?_⟩
  · rintro _ ⟨φ', hφ', a', ha', hd, rfl⟩
    exact hmax (a := (φ', a')) ⟨⟨hφ'.1, h4 φ' hφ' hd⟩, ha'⟩
  · refine le_LamRS hk ⟨hφ.1, by linarith [hφ.2]⟩ ha ?_
    rw [← h2]
    exact (strictMonoOn_Dref 1).monotoneOn ⟨hφ.1, hφ.2.trans h1.2⟩ h1 hφ.2

/-- Proposition 11.3: `Λ_3(L) < B_3(L)` for `0 < L < 4/5`. -/
theorem LamRS_three_lt (hL : L ∈ Set.Ioo (0 : ℝ) (4 / 5)) : LamRS 3 L < B 2 (phiL 1 L) := by
  obtain ⟨h1, h2, h3, -⟩ := le_phiL_of_lt ⟨hL.1.le, hL.2⟩
  have hpi := Real.pi_pos
  have h5 : 0 < phiL 1 L := lt_of_le_of_ne h1.1 fun h => by
    rw [← h, Dref_zero] at h2; exact hL.1.ne h2
  obtain ⟨φ, hφ0, hφ1, a, ha, he⟩ := LamRS_attained (k := 3) (by norm_num) ⟨hL.1.le, hL.2⟩
  rw [he]
  exact three_real_lt ha hφ0 hφ1 h5 (by linarith)

/-! ### The extremal problem -/

lemma tref_eq_smul (φ : ℝ) : tref φ = (2 * φ) • om := by
  funext i; fin_cases i <;> simp [tref, om] <;> ring

lemma integral_massR_om (ha : a ∈ Set.Icc (0 : ℝ) 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂(nu (massR a) om) = 1 / 4 * (1 - 3 * a) ^ 2 * f 0 +
      3 * a * (1 - a) / 2 * (f (1 / 2) + f (-(1 / 2))) + 3 / 8 * (1 - a) ^ 2 * (f 1 + f (-1)) := by
  have h : om = tref (1 / 2) := by rw [tref_eq_smul]; norm_num
  rw [h, integral_massR ha]; norm_num

/-- Proposition 11.3: `κ_2(μ_a) = (3/16)(1 - a)` for the measure `μ_a` with the masses
`(1/4)(1-3a)²` at `0`, `3a(1-a)/2` at `±1/2` and `(3/8)(1-a)²` at `±1`. -/
theorem kappa_two_massR (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    kappa 2 (nu (massR a) om) = 3 / 16 * (1 - a) := by
  refine le_antisymm ?_ (le_kappa fun q hq h2 => ?_)
  · have hm : (X ^ 2 - C (3 / 4 * (1 - a)) : ℝ[X]).Monic := monic_X_pow_sub_C _ two_ne_zero
    refine (kappa_le hm natDegree_X_pow_sub_C).trans (le_of_eq ?_)
    rw [integral_massR_om ha fun x => (X ^ 2 - C (3 / 4 * (1 - a)) : ℝ[X]).eval x ^ 2]
    simp only [eval_sub, eval_pow, eval_X, eval_C]; ring
  · rw [integral_massR_om ha fun x => q.eval x ^ 2]
    simp only [eval_quad hq h2]
    have h1 : 0 ≤ (q.coeff 0 + 3 / 4 * (1 - a)) ^ 2 + 3 / 4 * (1 - a) * q.coeff 1 ^ 2 := by
      have := ha.2
      have : 0 ≤ 3 / 4 * (1 - a) := by linarith
      positivity
    linarith

lemma massR_third : massR (1 / 3) = massStar := by
  funext v
  rw [massR, massC, massStar]
  split
  · obtain ⟨k, s⟩ := v
    fin_cases k <;> simp <;> norm_num
  · rfl

/-! ### The limits -/

/-- The share of the Chebyshev bound: if `E` is the largest value of `κ_n(μ_a)`, then
`Λ_{n+1}(L) / B_{n+1}(L) → 4^{n-1} E`. -/
theorem LamRS_ratio (hn : 1 ≤ n) {E : ℝ}
    (hE : ∀ a ∈ Set.Icc (0 : ℝ) 1, kappa n (nu (massR a) om) ≤ E)
    (hE' : ∃ a ∈ Set.Icc (0 : ℝ) 1, kappa n (nu (massR a) om) = E) :
    Tendsto (fun L => LamRS (n + 1) L / B n (phiL 1 L)) (𝓝[>] 0) (𝓝 (4 ^ (n - 1) * E)) := by
  obtain ⟨a₀, ha₀, he₀⟩ := hE'
  have hE0 : 0 ≤ E := by rw [← he₀]; exact kappa_nonneg _ _
  obtain ⟨s₀, hs₀, C, hC⟩ := narrow n
  have hN := one_le_centralBinom n
  set N : ℝ := (n.centralBinom : ℝ)
  have hpi := Real.pi_pos
  have hval : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ φ, 0 < φ → 2 * φ ≤ s₀ → ∃ η : ℝ, |η| ≤ |C| * (2 * φ) ^ 2 ∧
      lamMin (toep (n + 1) (nu (massR a) (tref φ))) =
        (2 * φ) ^ (2 * n) / N * kappa n (nu (massR a) om) * (1 + η) := by
    intro a ha φ h0 h1
    have := nu_prob (isMass_massR ha) om
    obtain ⟨η, h2, h3⟩ := hC (nu (massR a) om) (nu_onUnit nsq_om) (nu_symm _ _) (2 * φ)
      (by linarith) h1
    refine ⟨η, h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)), ?_⟩
    rw [tref_eq_smul, nu_smul, scale]; exact h3
  have hφ0 := tendsto_phiL 1
  have hφ1 : Tendsto (phiL 1) (𝓝[>] 0) (𝓝 0) := hφ0.mono_right nhdsWithin_le_nhds
  -- the quotient by `(2φ_L)^{2n} / N`
  have h1 : Tendsto (fun L => LamRS (n + 1) L / ((2 * phiL 1 L) ^ (2 * n) / N)) (𝓝[>] 0) (𝓝 E) := by
    have hlow : Tendsto (fun L => E * (1 - |C| * (2 * phiL 1 L) ^ 2)) (𝓝[>] 0) (𝓝 E) := by
      have h := (((hφ1.const_mul 2).pow 2).const_mul |C|).const_sub 1 |>.const_mul E
      simpa using h
    have hup : Tendsto (fun L => E * (1 + |C| * (2 * phiL 1 L) ^ 2)) (𝓝[>] 0) (𝓝 E) := by
      have h := (((hφ1.const_mul 2).pow 2).const_mul |C|).const_add 1 |>.const_mul E
      simpa using h
    have hev : ∀ᶠ L in 𝓝[>] (0 : ℝ), L ∈ Set.Ioo (0 : ℝ) (4 / 5) ∧ 0 < phiL 1 L ∧
        2 * phiL 1 L ≤ s₀ := by
      have e1 : ∀ᶠ L in 𝓝[>] (0 : ℝ), L ∈ Set.Ioo (0 : ℝ) (4 / 5) :=
        Ioo_mem_nhdsGT (by norm_num)
      have e2 : ∀ᶠ L in 𝓝[>] (0 : ℝ), phiL 1 L < s₀ / 2 :=
        hφ1.eventually (gt_mem_nhds (by linarith))
      filter_upwards [e1, e2, eventually_phiL 1] with L h1 h2 h3
      exact ⟨h1, h3.1, by linarith⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
    · filter_upwards [hev] with L hL
      obtain ⟨hL1, hL2, hL3⟩ := hL
      obtain ⟨r1, r2, r3, r4⟩ := le_phiL_of_lt ⟨hL1.1.le, hL1.2⟩
      obtain ⟨η, h2, h3⟩ := hval a₀ ha₀ _ hL2 hL3
      have hp : 0 < (2 * phiL 1 L) ^ (2 * n) / N := by positivity
      rw [le_div_iff₀ hp]
      refine le_trans ?_ (le_LamRS n.succ_pos ⟨r1.1, by linarith⟩ ha₀ r2.le)
      rw [h3, he₀]
      have h4 := (abs_le.1 h2).1
      have h5 : E * (1 - |C| * (2 * phiL 1 L) ^ 2) ≤ E * (1 + η) :=
        mul_le_mul_of_nonneg_left (by linarith) hE0
      calc _ ≤ E * (1 + η) * ((2 * phiL 1 L) ^ (2 * n) / N) := mul_le_mul_of_nonneg_right h5 hp.le
        _ = _ := by ring
    · filter_upwards [hev] with L hL
      obtain ⟨hL1, hL2, hL3⟩ := hL
      obtain ⟨r1, r2, r3, r4⟩ := le_phiL_of_lt ⟨hL1.1.le, hL1.2⟩
      have hp : 0 < (2 * phiL 1 L) ^ (2 * n) / N := by positivity
      rw [div_le_iff₀ hp]
      obtain ⟨φ, hφ, hφ', a, ha, he⟩ := LamRS_attained n.succ_pos ⟨hL1.1.le, hL1.2⟩
      rw [he]
      rcases hφ.eq_or_lt with rfl | hφp
      · have h2 : lamMin (toep (n + 1) (nu (massR a) (tref 0))) = 0 := by
          refine lamMin_eq_zero_of_cos (isMass_massR ha) (by omega) fun w _ => ?_
          have : tref 0 = 0 := by rw [tref_eq_smul]; simp
          rw [this, ang_zero_right, Real.cos_zero]
        rw [h2]; positivity
      · obtain ⟨η, h2, h3⟩ := hval a ha φ hφp (by linarith)
        rw [h3]
        have h4 := (abs_le.1 h2).2
        have h5 : (2 * φ) ^ 2 ≤ (2 * phiL 1 L) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        have h6 : (2 * φ) ^ (2 * n) / N ≤ (2 * phiL 1 L) ^ (2 * n) / N :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) _)
            (by linarith)
        have h7 : 1 + η ≤ 1 + |C| * (2 * phiL 1 L) ^ 2 := by
          have := mul_le_mul_of_nonneg_left h5 (abs_nonneg C); linarith
        have h8 : 0 ≤ 1 + |C| * (2 * phiL 1 L) ^ 2 := by positivity
        have hk0 := kappa_nonneg n (nu (massR a) om)
        calc _ ≤ (2 * φ) ^ (2 * n) / N * kappa n (nu (massR a) om) *
              (1 + |C| * (2 * phiL 1 L) ^ 2) := mul_le_mul_of_nonneg_left h7 (by positivity)
          _ ≤ (2 * phiL 1 L) ^ (2 * n) / N * E * (1 + |C| * (2 * phiL 1 L) ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul h6 (hE a ha) hk0 hp.le) h8
          _ = _ := by ring
  -- the quotient `φ_L / sin φ_L`
  have h2 : Tendsto (fun L => (Real.sinc (phiL 1 L)) ^ (2 * n)) (𝓝[>] 0) (𝓝 1) := by
    have h := ((Real.continuous_sinc.tendsto 0).comp hφ1).pow (2 * n)
    simpa using h
  have h3 := (tendsto_B hn).comp hφ0
  have h4 := (h1.div (h2.mul h3) (by positivity)).mul_const (4 ^ n / N)
  have e : E / (1 * (4 / N)) * (4 ^ n / N) = 4 ^ (n - 1) * E := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have : N ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, pow_succ]; field_simp
  rw [e] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_phiL 1] with L hL
  have hs := sin_pos_of_mem hL.2.1 hL.1.ne'
  have hB : 0 < B n (phiL 1 L) := B_pos hL.1 (by linarith [hL.2.1.2])
  have hp := hL.1
  simp only [Function.comp, Pi.div_apply]
  rw [Real.sinc_of_ne_zero hp.ne', mul_pow, pow_mul 2 2 n, div_pow]
  have : N ≠ 0 := by positivity
  norm_num
  field_simp

/-- Proposition 11.3: `Λ_3(L) / B_3(L) → 3/4` as `L → 0`. -/
theorem LamRS_three_limit : Tendsto (fun L => LamRS 3 L / B 2 (phiL 1 L)) (𝓝[>] 0) (𝓝 (3 / 4)) := by
  have h := LamRS_ratio (n := 2) (E := 3 / 16) (by norm_num)
    (fun a ha => by rw [kappa_two_massR ha]; linarith [ha.1])
    ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [kappa_two_massR ⟨le_rfl, zero_le_one⟩]; norm_num⟩
  norm_num at h; exact h

/-- Proposition 11.3: `Λ_4(L) / B_4(L) → 1` as `L → 0`. -/
theorem LamRS_four_limit : Tendsto (fun L => LamRS 4 L / B 3 (phiL 1 L)) (𝓝[>] 0) (𝓝 1) := by
  have h := LamRS_ratio (n := 3) (E := 1 / 16) (by norm_num)
    (fun a ha => by
      have := nu_prob (isMass_massR ha) om
      have h := kappa_le_four_zpow (nu_onUnit (m := massR a) nsq_om) (m := 3) (by norm_num)
      norm_num at h ⊢; exact h)
    ⟨1 / 3, ⟨by norm_num, by norm_num⟩, by rw [massR_third, kappa_star_om]⟩
  norm_num at h; exact h

end RotationSeparation
