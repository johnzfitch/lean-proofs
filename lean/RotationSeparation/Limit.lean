/-
"How many points can a rotation separate?", the reduction of the small-defect problem to `E_m`
(Propositions 6.6 and 8.4), for a compact set `S` of mass distributions.

`LamS_bounds` is the two-sided estimate `Λ_k(L) = (4nL / (d + 4))^m (E_m + O(L)) / C(2m, m)`, and
`tendsto_ratio` the limit `Λ_k(L) / B_k(L) → 4^{m-1} E_m`.
-/
import RotationSeparation.Spectral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace RotationSeparation

open MeasureTheory Finset Filter Topology

/-! ### The angle `φ_L` -/

/-- The angle `φ_L ∈ [0, π/2]` with `Δ_{φ_L} = L`, by the solution of the quadratic equation for
`cos φ_L`. See `phiL_spec` and `existsUnique_phi`. -/
noncomputable def phiL (d : ℕ) (L : ℝ) : ℝ :=
  Real.arccos ((√((d + 4) ^ 2 - 4 * L * (3 * d + 2)) - d) / 4)

lemma Dref_pi_div_two (d : ℕ) : Dref d (Real.pi / 2) = (2 * d + 4) / (3 * d + 2) := by
  have : (3 * d + 2 : ℝ) ≠ 0 := by positivity
  rw [Dref_eq, Real.cos_pi_div_two]; field_simp; ring

theorem phiL_spec {d : ℕ} {L : ℝ} (hL : L ∈ Set.Icc 0 (Dref d (Real.pi / 2))) :
    phiL d L ∈ Set.Icc 0 (Real.pi / 2) ∧ Dref d (phiL d L) = L := by
  have hn : (0 : ℝ) < 3 * d + 2 := by positivity
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨h0, h1⟩ := hL
  rw [Dref_pi_div_two, le_div_iff₀ hn] at h1
  set D := ((d : ℝ) + 4) ^ 2 - 4 * L * (3 * d + 2) with hD
  have hD1 : (d : ℝ) ^ 2 ≤ D := by rw [hD]; nlinarith
  have hD2 : D ≤ ((d : ℝ) + 4) ^ 2 := by rw [hD]; nlinarith [mul_nonneg h0 hn.le]
  have hr1 : (d : ℝ) ≤ √D := Real.le_sqrt_of_sq_le hD1
  have hr2 : √D ≤ d + 4 := by
    rw [Real.sqrt_le_left (by positivity)]; exact hD2
  have hsq : √D ^ 2 = D := Real.sq_sqrt ((sq_nonneg _).trans hD1)
  set c := (√D - d) / 4 with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hc1 : c ≤ 1 := by rw [hc]; linarith
  have hφ : phiL d L = Real.arccos c := rfl
  have hcos : Real.cos (phiL d L) = c := by rw [hφ, Real.cos_arccos (by linarith) hc1]
  refine ⟨⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 hc0⟩, ?_⟩
  have h2 : (d : ℝ) - 2 + 2 * d * c + 4 * c ^ 2 = (3 * d + 2) * (1 - L) := by
    rw [hc]; linear_combination (1 / 4 : ℝ) * hsq + (1 / 4 : ℝ) * hD
  rw [Dref_eq, hcos, h2]; field_simp; ring

lemma continuous_phiL (d : ℕ) : Continuous (phiL d) := by unfold phiL; fun_prop

lemma phiL_zero (d : ℕ) : phiL d 0 = 0 := by
  have hd : (0 : ℝ) ≤ d + 4 := by positivity
  rw [phiL, mul_zero, zero_mul, sub_zero, Real.sqrt_sq hd]
  rw [show ((d : ℝ) + 4 - d) / 4 = 1 by ring, Real.arccos_one]

lemma phiL_Dref {d : ℕ} {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) : phiL d (Dref d φ) = φ := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have h := phiL_spec (d := d) (L := Dref d φ) ⟨Dref_nonneg d φ,
    (strictMonoOn_Dref d).monotoneOn hφ ⟨hpi, le_rfl⟩ hφ.2⟩
  exact (strictMonoOn_Dref d).injOn h.1 hφ h.2

lemma phiL_pos {d : ℕ} {L : ℝ} (h0 : 0 < L) (hL : L ≤ Dref d (Real.pi / 2)) : 0 < phiL d L := by
  have h := phiL_spec (d := d) ⟨h0.le, hL⟩
  refine lt_of_le_of_ne h.1.1 fun h1 => ?_
  rw [← h1, Dref_zero] at h
  exact h0.ne h.2

/-- Close to `0`, `φ_L` is positive and `Δ_{φ_L} = L`. -/
lemma eventually_phiL (d : ℕ) : ∀ᶠ L in 𝓝[>] (0 : ℝ), 0 < phiL d L ∧
    phiL d L ∈ Set.Icc 0 (Real.pi / 2) ∧ Dref d (phiL d L) = L := by
  have hpos : 0 < Dref d (Real.pi / 2) := by rw [Dref_pi_div_two]; positivity
  filter_upwards [Ioo_mem_nhdsGT hpos] with L hL
  exact ⟨phiL_pos hL.1 hL.2.le, phiL_spec ⟨hL.1.le, hL.2.le⟩⟩

lemma tendsto_phiL (d : ℕ) : Tendsto (phiL d) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, (eventually_phiL d).mono fun L hL => hL.1⟩
  have := (continuous_phiL d).tendsto 0
  rw [phiL_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- `Δ_φ / sin² φ → (d + 4) / n` as `φ → 0`. -/
lemma tendsto_Dref_div (d : ℕ) :
    Tendsto (fun φ => Dref d φ / Real.sin φ ^ 2) (𝓝[>] 0) (𝓝 ((d + 4) / (3 * d + 2))) := by
  have h1 : Tendsto (fun φ => (2 * d / (1 + Real.cos φ) + 4) / (3 * d + 2)) (𝓝[>] 0)
      (𝓝 ((d + 4) / (3 * d + 2))) := by
    have : ContinuousAt (fun φ => (2 * d / (1 + Real.cos φ) + 4) / (3 * (d : ℝ) + 2)) 0 := by
      refine ContinuousAt.div_const (ContinuousAt.add ?_ continuousAt_const) _
      exact continuousAt_const.div (by fun_prop) (by simp)
    have h := this.tendsto
    simp only [Real.cos_zero] at h
    rw [show (2 * (d : ℝ) / (1 + 1) + 4) = d + 4 by ring] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 2 by positivity)] with φ hφ
  have hs : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hn : (3 * d + 2 : ℝ) ≠ 0 := by positivity
  have hs2 : Real.sin φ ^ 2 = (1 - Real.cos φ) * (1 + Real.cos φ) := by
    rw [Real.sin_sq]; ring
  have h1c : 1 - Real.cos φ ≠ 0 := by
    intro h; rw [h, zero_mul] at hs2; exact (pow_pos hs 2).ne' hs2
  rw [Dref, Real.cos_two_mul, hs2]
  field_simp
  ring

/-! ### The two bounds -/

variable {K : Alg} {S : Set (Pl → ℝ)} {n : ℕ}

/-- `Y = 4 n L / (d + 4)`, the square of the length of `t` to leading order. -/
noncomputable def Yof (K : Alg) (L : ℝ) : ℝ := 4 * K.n * L / (K.d + 4)

lemma pow_one_add_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (n : ℕ) : (1 + a) ^ n ≤ 1 + 3 ^ n * a := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have h3 : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    have h4 : (1 + 3 ^ n * a) * (1 + a) ≤ 1 + 3 ^ n * 3 * a := by
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_le_mul_of_nonneg_right h3 h0,
        mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (zero_le_one.trans h3)]
    exact (mul_le_mul_of_nonneg_right ih (by linarith)).trans h4

lemma ang_eq_zero_of_nsq {t : Fin 4 → ℝ} (h : nsq t = 0) (w : Pl) : ang w t = 0 := by
  have := sq_ang_le_nsq w t
  rw [h] at this
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))

/-- The upper half of Proposition 8.4. -/
lemma MassSet.limit_upper (hS : MassSet K S) (hn : 1 ≤ n) : ∃ C ≥ 0, ∃ Y₀ > 0, ∀ L, 0 ≤ L →
    Yof K L ≤ Y₀ → LamS K S (n + 1) L ≤
      Yof K L ^ n * ES K S n / n.centralBinom * (1 + C * Yof K L) := by
  have hC := narrowC_nonneg n
  have hs0 := narrowS_pos n
  set C₀ := narrowC n
  have hd : (0 : ℝ) < K.d + 4 := by positivity
  have hKn := n_pos K
  have hd2 : (K.d : ℝ) + 4 ≤ 12 := by cases K <;> norm_num [Alg.d, Alg.h]
  refine ⟨3 ^ n + 5 / 2 * C₀ + 3 ^ n * (5 / 2 * C₀), by positivity,
    min (narrowS n ^ 2 / (5 / 2)) (1 / 2), by positivity, fun L hL hY => ?_⟩
  set Y := Yof K L with hYdef
  have hY0 : 0 ≤ Y := by rw [hYdef, Yof]; positivity
  have hY1 : Y ≤ narrowS n ^ 2 / (5 / 2) := hY.trans (min_le_left _ _)
  have hY2 : Y ≤ 1 / 2 := hY.trans (min_le_right _ _)
  have hN := one_le_centralBinom n
  have hE := hS.ES_nonneg n
  have hYL : Y * (K.d + 4) = 4 * K.n * L := by rw [hYdef, Yof]; field_simp
  refine hS.LamS_le hL fun t ht m hm hdt => ?_
  have hmass := hS.mass m hm
  have hsmall : K.n * defT K t < 16 / 9 := by
    have : K.n * defT K t ≤ K.n * L := by gcongr
    nlinarith
  obtain ⟨t', ht', hang, hns⟩ := short_torus hsmall
  rw [toep_nu_congr hmass hang]
  have hdef : defT K t' ≤ L := by rwa [← defT_congr hang]
  set x := nsq t' with hx
  have hx0 : 0 ≤ x := nsq_nonneg t'
  have hxY : x ≤ 5 / 2 * Y := by
    refine hns.trans ?_
    have h1 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have h2 : Real.pi ^ 2 * K.n / (K.d + 4) * defT K t ≤ 10 * K.n / (K.d + 4) * L := by
      have := defT_nonneg K t
      gcongr
    refine h2.trans (le_of_eq ?_)
    rw [hYdef, Yof]; field_simp; ring
  rcases hx0.eq_or_lt with h0 | hxpos
  · rw [lamMin_eq_zero_of_cos hmass (by omega) fun w _ => by
      rw [ang_eq_zero_of_nsq h0.symm, Real.cos_zero]]
    positivity
  set s := √x with hs
  have hspos : 0 < s := Real.sqrt_pos.2 hxpos
  have hssq : s ^ 2 = x := Real.sq_sqrt hx0
  set u := s⁻¹ • t' with hu
  have hsu : s • u = t' := by rw [hu, smul_smul, mul_inv_cancel₀ hspos.ne', one_smul]
  have hut : u ∈ torus K := smul_mem_torus ht' _
  have hu1 : nsq u = 1 := by
    rw [hu, nsq_smul, ← hx, inv_pow, hssq, inv_mul_cancel₀ hxpos.ne']
  have hsS : s ≤ narrowS n := by
    refine abs_le_of_sq_le_sq' ?_ hs0.le |>.2
    rw [hssq]
    calc x ≤ 5 / 2 * Y := hxY
      _ ≤ 5 / 2 * (narrowS n ^ 2 / (5 / 2)) := by gcongr
      _ = _ := by ring
  have hprob := nu_prob hmass u
  have h1 := narrow_upper (m := n) (nu_onUnit (m := m) hu1) (nu_symm m u) hspos hsS
  rw [← nu_smul, hsu] at h1
  refine h1.trans ?_
  -- the size of `x`
  have hx2 : x ≤ Y * (1 + Y) := by
    have h2 := (abs_le.1 (defT_smul hut hu1 s)).1
    rw [hsu, show s ^ 4 = (s ^ 2) ^ 2 by ring, hssq] at h2
    have h3 : (K.d + 4) / (4 * K.n) * x - (K.d + 4) / (48 * K.n) * x ^ 2 ≤ L := by linarith
    have h4 : x - x ^ 2 / 12 ≤ Y := by
      have h5 : x - x ^ 2 / 12 = 4 * K.n / (K.d + 4) *
          ((K.d + 4) / (4 * K.n) * x - (K.d + 4) / (48 * K.n) * x ^ 2) := by
        field_simp; ring
      rw [h5, hYdef, Yof]
      calc _ ≤ 4 * K.n / (K.d + 4) * L := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    nlinarith
  have hk : kappa n (nu m u) ≤ ES K S n := hS.le_ES hut hu1 hm
  have hk0 := kappa_nonneg n (nu m u)
  have hpow : s ^ (2 * n) = x ^ n := by rw [pow_mul, hssq]
  rw [hpow, hssq]
  have h6 : x ^ n ≤ Y ^ n * (1 + 3 ^ n * Y) := by
    calc x ^ n ≤ (Y * (1 + Y)) ^ n := pow_le_pow_left₀ hx0 hx2 n
      _ = Y ^ n * (1 + Y) ^ n := mul_pow _ _ _
      _ ≤ _ := by gcongr; exact pow_one_add_le hY0 (by linarith) n
  have h7 : (1 + 3 ^ n * Y) * (1 + C₀ * x) ≤
      1 + (3 ^ n + 5 / 2 * C₀ + 3 ^ n * (5 / 2 * C₀)) * Y := by
    have h8 : C₀ * x ≤ 5 / 2 * C₀ * Y := by nlinarith
    have h9 : 0 ≤ (3 : ℝ) ^ n * Y := by positivity
    calc (1 + 3 ^ n * Y) * (1 + C₀ * x) ≤ (1 + 3 ^ n * Y) * (1 + 5 / 2 * C₀ * Y) := by gcongr
      _ = 1 + (3 ^ n + 5 / 2 * C₀) * Y + 3 ^ n * (5 / 2 * C₀) * Y * Y := by ring
      _ ≤ 1 + (3 ^ n + 5 / 2 * C₀) * Y + 3 ^ n * (5 / 2 * C₀) * Y * 1 := by
          gcongr; linarith
      _ = _ := by ring
  calc x ^ n / n.centralBinom * kappa n (nu m u) * (1 + C₀ * x)
      ≤ Y ^ n * (1 + 3 ^ n * Y) / n.centralBinom * ES K S n * (1 + C₀ * x) := by gcongr
    _ = Y ^ n * ES K S n / n.centralBinom * ((1 + 3 ^ n * Y) * (1 + C₀ * x)) := by ring
    _ ≤ _ := by gcongr

/-- The lower half of Proposition 8.4, for one direction and one distribution of mass. The torus
element is explicit: `t = s u` with `s² = Y (1 - Y / 12)`. -/
lemma limit_lower_one {m : Pl → ℝ} (hmass : IsMass K m) {u : Fin 4 → ℝ} (hut : u ∈ torus K)
    (hu1 : nsq u = 1) : ∀ L, 0 < L → Yof K L ≤ min (narrowS n ^ 2) (1 / 2) →
      ∃ s : ℝ, defT K (s • u) ≤ L ∧ Yof K L ^ n * kappa n (nu m u) / n.centralBinom *
        (1 - (n + narrowC n) * Yof K L) ≤ lamMin (toep (n + 1) (nu m (s • u))) := by
  intro L hL hY
  have hC := narrowC_nonneg n
  have hs0 := narrowS_pos n
  set C₀ := narrowC n
  have hd : (0 : ℝ) < K.d + 4 := by positivity
  have hKn := n_pos K
  set Y := Yof K L with hYdef
  have hY0 : 0 < Y := by rw [hYdef, Yof]; positivity
  have hY1 : Y ≤ narrowS n ^ 2 := hY.trans (min_le_left _ _)
  have hY2 : Y ≤ 1 / 2 := hY.trans (min_le_right _ _)
  have hN := one_le_centralBinom n
  set x := Y * (1 - Y / 12) with hx
  have hxpos : 0 < x := mul_pos hY0 (by linarith)
  have hxY : x ≤ Y := by rw [hx]; nlinarith
  set s := √x with hs
  have hspos : 0 < s := Real.sqrt_pos.2 hxpos
  have hssq : s ^ 2 = x := Real.sq_sqrt hxpos.le
  refine ⟨s, ?_, ?_⟩
  · have h2 := (abs_le.1 (defT_smul hut hu1 s)).2
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hssq] at h2
    have h3 : x + x ^ 2 / 12 ≤ Y := by
      have : x ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hxpos.le hxY 2
      rw [hx] at this ⊢; nlinarith
    have h4 : (K.d + 4) / (4 * K.n) * x + (K.d + 4) / (48 * K.n) * x ^ 2 =
        (K.d + 4) / (4 * K.n) * (x + x ^ 2 / 12) := by field_simp; ring
    have h5 : (K.d + 4) / (4 * K.n) * Y = L := by rw [hYdef, Yof]; field_simp
    have h6 : (K.d + 4) / (4 * K.n) * (x + x ^ 2 / 12) ≤ (K.d + 4) / (4 * K.n) * Y :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  · have hsS : s ≤ narrowS n := by
      refine abs_le_of_sq_le_sq' ?_ hs0.le |>.2
      rw [hssq]; exact hxY.trans hY1
    have hprob := nu_prob hmass u
    have h1 := narrow_lower (m := n) (nu_onUnit (m := m) hu1) hspos hsS
    rw [← nu_smul, pow_mul, hssq] at h1
    refine le_trans ?_ h1
    have hk0 := kappa_nonneg n (nu m u)
    have hbern : 1 - n * Y ≤ (1 - Y / 12) ^ n := by
      have h := one_add_mul_le_pow (a := -(Y / 12)) (by linarith) n
      have h' : (0 : ℝ) ≤ n * Y := by positivity
      calc 1 - n * Y ≤ 1 + n * -(Y / 12) := by linarith
        _ ≤ _ := h
        _ = _ := by ring
    have h2 : x ^ n = Y ^ n * (1 - Y / 12) ^ n := mul_pow _ _ _
    have h3 : 1 - (n + C₀) * Y ≤ (1 - Y / 12) ^ n * (1 - C₀ * x) := by
      have hpn : 0 ≤ (1 - Y / 12) ^ n := pow_nonneg (by linarith) n
      have hpn1 : (1 - Y / 12) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have h4 : 0 ≤ C₀ * x := by positivity
      have h5 : C₀ * x ≤ C₀ * Y := by gcongr
      nlinarith
    calc Y ^ n * kappa n (nu m u) / n.centralBinom * (1 - (n + C₀) * Y)
        ≤ Y ^ n * kappa n (nu m u) / n.centralBinom * ((1 - Y / 12) ^ n * (1 - C₀ * x)) := by
          gcongr
      _ = _ := by rw [h2]; ring

lemma MassSet.limit_lower (hS : MassSet K S) (L : ℝ) (hL : 0 < L)
    (hY : Yof K L ≤ min (narrowS n ^ 2) (1 / 2)) :
    Yof K L ^ n * ES K S n / n.centralBinom * (1 - (n + narrowC n) * Yof K L) ≤
      LamS K S (n + 1) L := by
  obtain ⟨u, hu, hu1, m, hm, he⟩ := hS.ES_attained n
  obtain ⟨s, hs1, hs2⟩ := limit_lower_one (n := n) (hS.mass m hm) hu hu1 L hL hY
  rw [he]
  exact hs2.trans (hS.le_LamS n.succ_pos (smul_mem_torus hu s) hm hs1)

/-- **Propositions 6.6 and 8.4, the asymptotic formula**:
`Λ_k(L) = (4nL / (d + 4))^m (E_m + O(L)) / C(2m, m)` as `L → 0`, with `k = m + 1`. For `K = ℂ` the
factor is `16 L / 3`. -/
theorem MassSet.asymp (hS : MassSet K S) (hn : 1 ≤ n) : ∃ C : ℝ, ∃ L₀ > 0, ∀ L, 0 < L → L < L₀ →
    ∃ R, |R| ≤ C * L ∧
      LamS K S (n + 1) L = (4 * K.n * L / (K.d + 4)) ^ n * (ES K S n + R) / n.centralBinom := by
  obtain ⟨C₁, hC₁, Y₁, hY₁, hup⟩ := hS.limit_upper hn
  have hE := hS.ES_nonneg n
  have hd : (0 : ℝ) < K.d + 4 := by positivity
  have hKn := n_pos K
  have hC := narrowC_nonneg n
  have hs0 := narrowS_pos n
  set C₂ := n + narrowC n with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  set q := 4 * (K.n : ℝ) / (K.d + 4) with hq
  have hq0 : 0 < q := by positivity
  set Y₀ := min Y₁ (min (narrowS n ^ 2) (1 / 2)) with hY₀
  have hY₀0 : 0 < Y₀ := by positivity
  refine ⟨(C₁ + C₂) * ES K S n * q, Y₀ / q, by positivity, fun L hL hL' => ?_⟩
  have hYL : Yof K L = q * L := by rw [Yof, hq]; ring
  have hYL' : (4 * K.n * L / (K.d + 4) : ℝ) = Yof K L := rfl
  have hYle : Yof K L ≤ Y₀ := by
    rw [hYL, mul_comm]; exact ((lt_div_iff₀ hq0).1 hL').le
  have h1 := hup L hL.le (hYle.trans (min_le_left _ _))
  have h2 := hS.limit_lower L hL (hYle.trans (min_le_right _ _))
  rw [hYL']
  set Y := Yof K L with hY
  have hY0 : 0 < Y := by rw [hYL]; positivity
  have hN := one_le_centralBinom n
  have hN0 : (0 : ℝ) < n.centralBinom := by linarith
  set N : ℝ := (n.centralBinom : ℝ)
  set E := ES K S n
  set lam := LamS K S (n + 1) L
  have hYn : 0 < Y ^ n := by positivity
  refine ⟨lam * N / Y ^ n - E, ?_, by field_simp; ring⟩
  have h3 : lam * N / Y ^ n ≤ E * (1 + C₁ * Y) := by
    rw [div_le_iff₀ hYn]
    calc lam * N ≤ Y ^ n * E / N * (1 + C₁ * Y) * N := by gcongr
      _ = _ := by field_simp
  have h4 : E * (1 - C₂ * Y) ≤ lam * N / Y ^ n := by
    rw [le_div_iff₀ hYn]
    calc E * (1 - C₂ * Y) * Y ^ n = Y ^ n * E / N * (1 - C₂ * Y) * N := by field_simp
      _ ≤ _ := by gcongr
  have h5 : (C₁ + C₂) * E * q * L = E * (C₁ * Y) + E * (C₂ * Y) := by rw [hYL]; ring
  have h6 : 0 ≤ E * (C₁ * Y) := by positivity
  have h7 : 0 ≤ E * (C₂ * Y) := by positivity
  rw [h5, abs_le]
  constructor <;> linarith

lemma MassSet.tendsto_div_Y (hS : MassSet K S) (hn : 1 ≤ n) :
    Tendsto (fun L => LamS K S (n + 1) L / Yof K L ^ n) (𝓝[>] 0)
      (𝓝 (ES K S n / n.centralBinom)) := by
  obtain ⟨C, L₀, hL₀, h⟩ := hS.asymp hn
  have hN := one_le_centralBinom n
  have hC : 0 ≤ C := by
    obtain ⟨R, hR, -⟩ := h (L₀ / 2) (by positivity) (by linarith)
    have := (abs_nonneg R).trans hR
    by_contra hc
    push Not at hc
    nlinarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun L : ℝ => C * L) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun L : ℝ => C * L) (𝓝 0) (𝓝 (C * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [Ioo_mem_nhdsGT hL₀] with L hL
  obtain ⟨R, hR, he⟩ := h L hL.1 hL.2
  have hd : (0 : ℝ) < K.d + 4 := by positivity
  have hKn := n_pos K
  have hY0 : 0 < Yof K L := by have := hL.1; rw [Yof]; positivity
  have h1 : LamS K S (n + 1) L / Yof K L ^ n - ES K S n / n.centralBinom = R / n.centralBinom := by
    rw [he]
    change Yof K L ^ n * _ / _ / _ - _ = _
    field_simp; ring
  rw [h1, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : (0 : ℝ) < n.centralBinom)]
  exact (div_le_self (abs_nonneg R) hN).trans hR

/-- **Propositions 6.6 and 8.4, the ratio**: `Λ_k(L) / B_k(L) → 4^{m-1} E_m` as `L → 0`, with
`k = m + 1`. -/
theorem MassSet.tendsto_ratio (hS : MassSet K S) (hn : 1 ≤ n) :
    Tendsto (fun L => LamS K S (n + 1) L / B n (phiL K.d L)) (𝓝[>] 0)
      (𝓝 (4 ^ (n - 1) * ES K S n)) := by
  have hN := one_le_centralBinom n
  have hd : (0 : ℝ) < K.d + 4 := by positivity
  have hKn := n_pos K
  have hKn' : (K.n : ℝ) = 3 * K.d + 2 := by rw [Alg.n]; push_cast; ring
  have h1 := hS.tendsto_div_Y hn
  -- `Y / sin² φ → 4`
  have h2 : Tendsto (fun L => Yof K L / Real.sin (phiL K.d L) ^ 2) (𝓝[>] 0) (𝓝 4) := by
    have h := ((tendsto_Dref_div K.d).comp (tendsto_phiL K.d)).const_mul (4 * K.n / (K.d + 4) : ℝ)
    rw [show (4 * K.n / (K.d + 4) : ℝ) * ((K.d + 4) / (3 * K.d + 2)) = 4 by
      rw [← hKn']; field_simp] at h
    refine h.congr' ?_
    filter_upwards [eventually_phiL K.d] with L hL
    simp only [Function.comp]
    rw [hL.2.2, Yof]; ring
  have h3 := (tendsto_B hn).comp (tendsto_phiL K.d)
  have h4 := (h1.mul (h2.pow n)).div h3 (by positivity)
  have e : ES K S n / n.centralBinom * 4 ^ n / (4 / n.centralBinom) = 4 ^ (n - 1) * ES K S n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, pow_succ]; field_simp
  rw [e] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_phiL K.d, self_mem_nhdsWithin] with L hL hL0
  have hY0 : 0 < Yof K L := by have : 0 < L := hL0; rw [Yof]; positivity
  have hs := sin_pos_of_mem hL.2.1 hL.1.ne'
  have hB : 0 < B n (phiL K.d L) := B_pos hL.1 (by linarith [hL.2.1.2, Real.pi_pos])
  simp only [Function.comp, Pi.div_apply]
  rw [div_pow, ← pow_mul]
  field_simp

end RotationSeparation
