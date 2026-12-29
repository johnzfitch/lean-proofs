/-
"Every Context Casts a Shadow", Section 2.2, equation (5), and Section 8.2: the order of growth of
the coefficients of a cusp form.

The paper cites the theorem of Rankin, `Σ_{n ≤ X} |a_n|² ~ C X^k` for a cusp form of weight `k`.
This file proves the weaker statement that the sum lies between two positive multiples of `X^k`
(`coeff_growth_two_sided`), for every real weight `k > 0`, every multiplier of modulus one and every
subgroup of finite index. It is enough for what the paper uses: coefficients that are bounded do not
belong to a cusp form of weight `k > 1` (`cuspForm_coeff_not_bounded`), and the exponent of the
growth is the weight (`cuspForm_weight_of_growth`).

By Parseval's identity the sums are controlled by `∫_0^1 |f(x + iy)|² dx` for small `y`. This is
`O(y^{-k})` because `|f|² y^k` is bounded. For the lower bound, the points `x + iy` with
`|x - a/c| ≤ y` and `c` of the size `y^{-1/2}` are mapped by a matrix with the bottom row `(c, -a)`
into a band at a fixed height, where the form is not small. The intervals around different fractions
are disjoint, and by the formula `Σ_{d ∣ n} φ(d) = n` there are so many of them that their total
length does not depend on `y`.
-/
import ContextShadow.CoefficientGrowth
import ContextShadow.CuspBounds
import Mathlib.Data.Nat.Totient

namespace ContextShadow

open Set Complex Filter Topology MeasureTheory
open scoped MatrixGroups Manifold Function
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {k : ℝ} {ν : SL(2, ℤ) → ℂ} {Γ : Subgroup SL(2, ℤ)} {f g : ℂ → ℂ} {b : ℕ → ℂ}

/-! ### The number of the fractions -/

/-- `Σ_{c ≤ X} φ(c) ⌊X/c⌋ = X(X+1)/2`. -/
lemma sum_totient_mul_div (X : ℕ) :
    2 * ∑ c ∈ Finset.Ioc 0 X, c.totient * (X / c) = X * (X + 1) := by
  have h1 : ∑ c ∈ Finset.Ioc 0 X, c.totient * (X / c) = ∑ n ∈ Finset.Ioc 0 X, n := by
    have h2 : ∀ n ∈ Finset.Ioc 0 X, n = ∑ c ∈ Finset.Ioc 0 X with c ∣ n, c.totient :=
      fun n hn => by
      have hn := Finset.mem_Ioc.1 hn
      conv_lhs => rw [← Nat.sum_totient n]
      refine Finset.sum_congr (Finset.ext fun c => ?_) fun _ _ => rfl
      rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn.1, (Nat.le_of_dvd hn.1 h.1).trans hn.2⟩, h.1⟩,
        fun h => ⟨h.2, by omega⟩⟩
    rw [Finset.sum_congr rfl h2]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, smul_eq_mul,
      mul_comm]
  rw [h1]
  have h3 := Finset.sum_range_id_mul_two (X + 1)
  have h4 : ∑ n ∈ Finset.Ioc 0 X, n = ∑ n ∈ Finset.range (X + 1), n := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos X), zero_add]
    rfl
  rw [h4]
  simp only [Nat.add_sub_cancel] at h3
  linarith

/-- There are many fractions with denominator between `X/4` and `X`. -/
lemma sq_le_sum_totient (X : ℕ) :
    X ^ 2 ≤ 12 * ∑ c ∈ Finset.Ioc (X / 4) X, c.totient := by
  have h1 := sum_totient_mul_div X
  have h2 : ∑ c ∈ Finset.Ioc 0 X, c.totient * (X / c) =
      ∑ c ∈ Finset.Ioc 0 (X / 4), c.totient * (X / c) +
        ∑ c ∈ Finset.Ioc (X / 4) X, c.totient * (X / c) :=
    (Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.div_le_self _ _)).symm
  have h3 : ∑ c ∈ Finset.Ioc 0 (X / 4), c.totient * (X / c) ≤ X / 4 * X := by
    calc _ ≤ ∑ c ∈ Finset.Ioc 0 (X / 4), X := Finset.sum_le_sum fun c _ =>
          (Nat.mul_le_mul_right _ (Nat.totient_le c)).trans (Nat.mul_div_le X c)
      _ = _ := by simp
  have h4 : ∑ c ∈ Finset.Ioc (X / 4) X, c.totient * (X / c) ≤
      3 * ∑ c ∈ Finset.Ioc (X / 4) X, c.totient := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    have hc := Finset.mem_Ioc.1 hc
    have h5 : X / c ≤ 3 := by
      have : X / c < 4 := Nat.div_lt_of_lt_mul (by omega)
      omega
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ h5
  have h6 : 4 * (X / 4) ≤ X := Nat.mul_div_le X 4
  have h7 : 4 * (X / 4 * X) ≤ X * X := by nlinarith
  nlinarith

/-! ### Intervals around the fractions -/

/-- A function of period one that is at least `m` near the fractions `a/c`, `X/4 < c ≤ X`, has a
large integral. -/
lemma integral_ge_of_fractions {φ : ℝ → ℝ} (hφ : Continuous φ) (h0 : ∀ x, 0 ≤ φ x)
    (hper : Function.Periodic φ 1) {H y m : ℝ} (hH : 1 < H) (hy : 0 < y) (hm : 0 ≤ m) {X : ℕ}
    (hX : 1 ≤ X) (h1 : 2 * H * y * X ^ 2 ≤ 1) (h2 : 1 < 2 * H * y * (X + 1) ^ 2)
    (h : ∀ c a : ℕ, X / 4 < c → c ≤ X → a < c → c.Coprime a → ∀ x : ℝ, |x - a / c| ≤ y →
      m ≤ φ x) : m / (144 * H) ≤ ∫ x in (0 : ℝ)..1, φ x := by
  classical
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  set T : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.Ioc (X / 4) X).sigma fun c => (Finset.range c).filter c.Coprime with hT
  have hmem : ∀ p ∈ T, X / 4 < p.1 ∧ p.1 ≤ X ∧ p.2 < p.1 ∧ p.1.Coprime p.2 := fun p hp => by
    rw [hT, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Finset.mem_range] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
  set J : (Σ _ : ℕ, ℕ) → Set ℝ := fun p => Icc ((p.2 : ℝ) / p.1 - y) ((p.2 : ℝ) / p.1 + y) with hJ
  have hy2 : y ≤ 1 / 2 := by nlinarith [mul_pos (by linarith : 0 < H) hy, sq_nonneg ((X : ℝ) - 1)]
  -- the intervals lie in `(-1, 2]`
  have hsub : ∀ p ∈ T, J p ⊆ Ioc (-1) 2 := fun p hp x hx => by
    obtain ⟨-, -, h3, -⟩ := hmem p hp
    have h4 : (0 : ℝ) < p.1 := by exact_mod_cast (Nat.zero_le _).trans_lt h3
    have h5 : (p.2 : ℝ) / p.1 < 1 := by rw [div_lt_one h4]; exact_mod_cast h3
    have h6 : 0 ≤ (p.2 : ℝ) / p.1 := by positivity
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- they are disjoint
  have hdisj : (T : Set (Σ _ : ℕ, ℕ)).Pairwise (Disjoint on J) := by
    intro p hp p' hp' hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    refine hne ?_
    obtain ⟨-, h3, h4, h5⟩ := hmem p hp
    obtain ⟨-, h3', h4', h5'⟩ := hmem p' hp'
    have c0 : (0 : ℝ) < p.1 := by exact_mod_cast (Nat.zero_le _).trans_lt h4
    have c0' : (0 : ℝ) < p'.1 := by exact_mod_cast (Nat.zero_le _).trans_lt h4'
    have hc : (p.1 : ℝ) ≤ X := by exact_mod_cast h3
    have hc' : (p'.1 : ℝ) ≤ X := by exact_mod_cast h3'
    have h6 : |(p.2 : ℝ) / p.1 - p'.2 / p'.1| ≤ 2 * y := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
    have h7 : |((p.2 * p'.1 - p'.2 * p.1 : ℤ) : ℝ)| < 1 := by
      have h8 : ((p.2 * p'.1 - p'.2 * p.1 : ℤ) : ℝ) =
          ((p.2 : ℝ) / p.1 - p'.2 / p'.1) * (p.1 * p'.1) := by push_cast; field_simp
      rw [h8, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < p.1 * p'.1)]
      calc _ ≤ 2 * y * (X * X) := by gcongr
        _ < 1 := by nlinarith [mul_pos hy (by positivity : (0 : ℝ) < X * X)]
    have h8 : (p.2 * p'.1 : ℤ) = p'.2 * p.1 := by
      have : |(p.2 * p'.1 - p'.2 * p.1 : ℤ)| < 1 := by exact_mod_cast h7
      linarith [Int.abs_lt_one_iff.1 this]
    have h9 : p.2 * p'.1 = p'.2 * p.1 := by exact_mod_cast h8
    have h10 : p.1 = p'.1 := Nat.dvd_antisymm
      (h5.dvd_of_dvd_mul_left (Dvd.intro_left _ h9.symm))
      (h5'.dvd_of_dvd_mul_left (Dvd.intro_left _ h9))
    have h11 : p.2 = p'.2 := by
      rw [h10] at h9
      exact Nat.eq_of_mul_eq_mul_right ((Nat.zero_le _).trans_lt h4') h9
    obtain ⟨c, a⟩ := p
    obtain ⟨c', a'⟩ := p'
    simp only at h10 h11
    rw [h10, h11]
  -- their number
  have hcard : (X : ℝ) ^ 2 ≤ 12 * (T.card : ℝ) := by
    have h3 : T.card = ∑ c ∈ Finset.Ioc (X / 4) X, c.totient := by
      rw [hT, Finset.card_sigma]; rfl
    rw [h3]
    exact_mod_cast sq_le_sum_totient X
  -- three periods
  have h3 : ∫ x in (-1 : ℝ)..2, φ x = 3 * ∫ x in (0 : ℝ)..1, φ x := by
    have hi : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b =>
      hφ.intervalIntegrable a b
    have e1 := hper.intervalIntegral_add_eq (-1) 0
    have e2 := hper.intervalIntegral_add_eq 1 0
    rw [zero_add] at e1 e2
    rw [show (-1 : ℝ) + 1 = 0 by norm_num] at e1
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at e2
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) 0) (hi 0 2),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 2), e1, e2]
    ring
  have hint : IntegrableOn φ (Ioc (-1) 2) := hφ.integrableOn_Ioc
  have h4 : ∑ p ∈ T, ∫ x in J p, φ x ≤ ∫ x in (-1 : ℝ)..2, φ x := by
    rw [← integral_biUnion_finset T (fun p _ => measurableSet_Icc) hdisj
      (fun p hp => hint.mono_set (hsub p hp)), intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_mono_set hint (.of_forall fun x => h0 x)
      (.of_forall (iUnion₂_subset hsub))
  have h5 : ∀ p ∈ T, 2 * y * m ≤ ∫ x in J p, φ x := fun p hp => by
    obtain ⟨h6, h7, h8, h9⟩ := hmem p hp
    have h10 : ∫ _ in J p, m = 2 * y * m := by
      rw [setIntegral_const, hJ, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal
        (by linarith), smul_eq_mul]
      ring
    rw [← h10]
    refine setIntegral_mono_on (by simp [hJ]) (hint.mono_set (hsub p hp))
      measurableSet_Icc fun x hx => h _ _ h6 h7 h8 h9 x ?_
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have h6 : (T.card : ℝ) * (2 * y * m) ≤ 3 * ∫ x in (0 : ℝ)..1, φ x := by
    rw [← h3, ← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum h5).trans h4
  -- the size
  have h7 : 1 ≤ 8 * H * y * X ^ 2 := by nlinarith [mul_pos (by linarith : 0 < H) hy]
  rw [div_le_iff₀ (by positivity)]
  have h8 : m ≤ 8 * H * y * (12 * T.card) * m := by
    refine le_mul_of_one_le_left hm (h7.trans ?_)
    gcongr
  nlinarith


lemma norm_sq_ge_near_fraction {H δ : ℝ} (hH : 1 < H)
    (hb : ∀ (A : SL(2, ℤ)) (w : ℂ), H ≤ w.im → w.im ≤ 32 * H →
      δ ≤ ‖atCusp k f A w‖ ^ 2 * w.im ^ k) {y : ℝ} (hy : 0 < y) {X : ℕ}
    (h1 : 2 * H * y * X ^ 2 ≤ 1) (h2 : 1 < 2 * H * y * (X + 1) ^ 2) {c a : ℕ} (hc : X / 4 < c)
    (hcX : c ≤ X) (hac : c.Coprime a) {x : ℝ} (hx : |x - a / c| ≤ y) :
    δ * y ^ (-k) ≤ ‖f (x + y * I)‖ ^ 2 := by
  have hcop : IsCoprime (c : ℤ) (-(a : ℤ)) := by
    rw [IsCoprime.neg_right_iff]
    exact_mod_cast hac.isCoprime
  obtain ⟨g, hg1, hg2⟩ := hcop.exists_SL2_row 1
  set z : ℂ := x + y * I with hz
  have hzim : z.im = y := by simp [hz]
  have hzre : z.re = x := by simp [hz]
  have hz0 : 0 < z.im := by rw [hzim]; exact hy
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (Nat.zero_le _).trans_lt hc
  have hcX' : (c : ℝ) ≤ X := by exact_mod_cast hcX
  have hc4 : (X + 1 : ℝ) ≤ 4 * c := by
    have : X + 1 ≤ 4 * c := by omega
    exact_mod_cast this
  have hnorm : normSq (den g z) = (c * x - a) ^ 2 + (c * y) ^ 2 := by
    rw [den, hg1, hg2, normSq_apply]
    simp only [add_re, mul_re, add_im, mul_im, hzre, hzim]
    push_cast
    simp
    ring
  have hw : (act g z).im = y / ((c * x - a) ^ 2 + (c * y) ^ 2) := by rw [act_im, hzim, hnorm]
  have h3 : (c * x - a) ^ 2 ≤ (c * y) ^ 2 := by
    have h4 : c * x - a = c * (x - a / c) := by field_simp
    rw [h4, mul_pow, mul_pow]
    have := sq_le_sq' (by linarith [(abs_le.1 hx).1]) (abs_le.1 hx).2
    gcongr
  have hD : 0 < (c * x - a) ^ 2 + (c * y) ^ 2 := by positivity
  have hHy : 0 < H * y := by positivity
  have h5 : H ≤ (act g z).im := by
    rw [hw, le_div_iff₀ hD]
    have h6 : H * y * c ^ 2 ≤ H * y * X ^ 2 := by gcongr
    nlinarith
  have h6 : (act g z).im ≤ 32 * H := by
    rw [hw, div_le_iff₀ hD]
    have h7 : H * y * (X + 1) ^ 2 ≤ H * y * (4 * c) ^ 2 := by gcongr
    have h8 : 1 ≤ 32 * H * y * c ^ 2 := by nlinarith
    have h9 : 32 * H * (c * y) ^ 2 ≤ 32 * H * ((c * x - a) ^ 2 + (c * y) ^ 2) := by
      gcongr; exact le_add_of_nonneg_left (sq_nonneg _)
    have h10 : y * 1 ≤ y * (32 * H * y * c ^ 2) := by gcongr
    nlinarith
  have h7 := hb g⁻¹ (act g z) h5 h6
  rw [← norm_sq_act g⁻¹ (act_im_pos g hz0), ← act_mul _ _ hz0, inv_mul_cancel,
    show act 1 z = z by simp [act, den], hzim] at h7
  rw [Real.rpow_neg hy.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hy k)]
  exact h7

/-! ### The mean square on a horizontal line -/

lemma IsQSeries.continuous_line (h : IsQSeries b g) {y : ℝ} (hy : 0 < y) :
    Continuous fun x : ℝ => ‖g (x + y * I)‖ ^ 2 := by
  refine Continuous.pow (Continuous.norm ?_) 2
  exact h.holo.continuousOn.comp_continuous (by fun_prop) fun x => by
    rw [mem_uhp]; simpa using hy

/-- The mean square at height `y` is at most a constant times `y^{-k}`. -/
lemma IsCuspForm.mean_sq_le [Γ.FiniteIndex] (hk : 0 < k) (hf : IsCuspForm k ν Γ f)
    (h : IsQSeries b f) : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 < y →
      ∫ x in (0 : ℝ)..1, ‖f (x + y * I)‖ ^ 2 ≤ C * y ^ (-k) := by
  obtain ⟨C, hC, hb⟩ := hf.exists_bound hk
  refine ⟨C, hC, fun y hy => ?_⟩
  have h1 : ∀ x ∈ Icc (0 : ℝ) 1, ‖f (x + y * I)‖ ^ 2 ≤ C * y ^ (-k) := fun x _ => by
    have h2 := hb 1 (x + y * I) (by simpa using hy)
    rw [atCusp_one, show ((x : ℂ) + y * I).im = y by simp] at h2
    rw [Real.rpow_neg hy.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hy k)]
    exact h2
  have h2 := intervalIntegral.integral_mono_on zero_le_one
    ((h.continuous_line hy).intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable (μ := volume) 0 1) h1
  simpa using h2

/-- The mean square at a small height `y` is at least a constant times `y^{-k}`. -/
lemma IsModular.mean_sq_ge [Γ.FiniteIndex] (hf : IsModular k ν Γ f) (h : IsQSeries b f)
    (hne : ∃ τ : ℂ, 0 < τ.im ∧ f τ ≠ 0) : ∃ c y₀ : ℝ, 0 < c ∧ 0 < y₀ ∧ ∀ y : ℝ, 0 < y → y ≤ y₀ →
      c * y ^ (-k) ≤ ∫ x in (0 : ℝ)..1, ‖f (x + y * I)‖ ^ 2 := by
  obtain ⟨H, δ, hH, hδ, hb⟩ := hf.exists_band hne
  have hH0 : 0 < H := by linarith
  refine ⟨δ / (144 * H), 1 / (2 * H), by positivity, by positivity, fun y hy hy0 => ?_⟩
  set s := √(1 / (2 * H * y)) with hs
  have hs2 : s ^ 2 = 1 / (2 * H * y) := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 1 ≤ s := by
    rw [hs, Real.one_le_sqrt, le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hy0
    linarith
  have hs3 : 2 * H * y * s ^ 2 = 1 := by rw [hs2]; field_simp
  have hX1 := Nat.floor_le hs0
  have hX2 := Nat.lt_floor_add_one s
  set X := ⌊s⌋₊
  have hHy : 0 < 2 * H * y := by positivity
  have h1 : 2 * H * y * (X : ℝ) ^ 2 ≤ 1 := by rw [← hs3]; gcongr
  have h2 : 1 < 2 * H * y * ((X : ℝ) + 1) ^ 2 :=
    calc 1 = 2 * H * y * s ^ 2 := hs3.symm
      _ < _ := by gcongr
  have h3 := integral_ge_of_fractions (h.continuous_line hy) (fun x => sq_nonneg _)
    (fun x => by
      have := h.add_one (τ := x + y * I) (by simpa using hy)
      simp only
      rw [← this]; congr 3; push_cast; ring) hH hy
    (m := δ * y ^ (-k)) (by have := Real.rpow_pos_of_pos hy (-k); positivity)
    (Nat.le_floor (by exact_mod_cast hs1)) h1 h2
    fun c a hc hcX _ hac x hx => norm_sq_ge_near_fraction hH hb hy h1 h2 hc hcX hac hx
  refine le_trans (le_of_eq ?_) h3
  ring

/-! ### The sums of the coefficients -/

lemma IsQSeries.exists_ne_zero (h : IsQSeries b g) (hb : ∃ n, b n ≠ 0) :
    ∃ τ : ℂ, 0 < τ.im ∧ g τ ≠ 0 := by
  by_contra! h0
  obtain ⟨n, hn⟩ := hb
  have h1 := h.parseval one_pos
  have h2 : ∫ x in (0 : ℝ)..1, ‖g (x + (1 : ℝ) * I)‖ ^ 2 = 0 := by
    have : ∀ x : ℝ, ‖g (x + (1 : ℝ) * I)‖ ^ 2 = 0 := fun x => by rw [h0 _ (by simp)]; simp
    simp only [this, intervalIntegral.integral_zero]
  rw [h2] at h1
  have h3 := (hasSum_zero_iff_of_nonneg fun n => by positivity).1 h1
  have h4 := congrFun h3 n
  have := norm_pos_iff.2 hn
  have h5 : 0 < ‖b n‖ ^ 2 * Real.exp (-(4 * Real.pi * (n + 1 : ℕ) * 1)) := by positivity
  exact h5.ne' h4

/-- **The rate (5), the order of growth.** Let `f = Σ_{n ≥ 1} a_n e^{2πinτ}` be a nonzero cusp form
of weight `k > 0` with a multiplier of modulus one on a subgroup of finite index of `SL(2,ℤ)`. Then
there are `c > 0` and `C` with `c X^k ≤ Σ_{n ≤ X} |a_n|² ≤ C X^k` for all large `X`. The sequence
`b` is indexed by `n - 1`. This is weaker than the asymptotic formula `Σ_{n ≤ X} |a_n|² ~ C X^k`,
the theorem of Rankin that the paper cites as (5); that a limit exists is not proved here. -/
theorem coeff_growth_two_sided [Γ.FiniteIndex] (hk : 0 < k) (hf : IsCuspForm k ν Γ f)
    (h : IsQSeries b f) (hb : ∃ n, b n ≠ 0) : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * (X : ℝ) ^ k ≤ ∑ n ∈ Finset.range X, ‖b n‖ ^ 2 ∧
        ∑ n ∈ Finset.range X, ‖b n‖ ^ 2 ≤ C * (X : ℝ) ^ k := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC, hup⟩ := hf.mean_sq_le hk h
  obtain ⟨c, y₀, hc, hy₀, hlow⟩ := hf.toIsModular.mean_sq_ge h (h.exists_ne_zero hb)
  set W : ℝ → ℝ := fun y => ∫ x in (0 : ℝ)..1, ‖f (x + y * I)‖ ^ 2
  have hW0 : ∀ y, 0 ≤ W y := fun y =>
    intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  -- a large constant `B`
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 < B ∧ Real.exp (-(2 * Real.pi * B)) * (C * 2 ^ k) ≤ c / 2 := by
    have h1 : Tendsto (fun B : ℝ => Real.exp (-(2 * Real.pi * B)) * (C * 2 ^ k)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun B : ℝ => 2 * Real.pi * B) atTop atTop :=
        tendsto_id.const_mul_atTop (by positivity)
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).mul_const (C * 2 ^ k)
    obtain ⟨B, h2, h3⟩ := ((h1.eventually (ge_mem_nhds (half_pos hc))).and
      (eventually_gt_atTop 0)).exists
    exact ⟨B, h3, h2⟩
  refine ⟨c / 2 * B ^ (-k), Real.exp (4 * Real.pi) * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (B / y₀))] with X hX hXB
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  constructor
  · -- the lower bound, at the height `B / X`
    set y := B / X with hy
    have hy0 : 0 < y := by positivity
    have hyX : y * X = B := by rw [hy]; field_simp
    have h1 : c * y ^ (-k) ≤ W y := hlow y hy0 (by
      rw [hy, div_le_iff₀ hX0]
      rw [div_le_iff₀ hy₀] at hXB
      linarith)
    have h2 : W y ≤ ∑ n ∈ Finset.range X, ‖b n‖ ^ 2 +
        Real.exp (-(2 * Real.pi * B)) * W (y / 2) := by
      have h3 : HasSum (fun n => if n ∈ Finset.range X then ‖b n‖ ^ 2 else 0)
          (∑ n ∈ Finset.range X, ‖b n‖ ^ 2) := by
        have := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := Finset.range X)
          (f := fun n => if n ∈ Finset.range X then ‖b n‖ ^ 2 else 0)
          fun n hn => ite_eq_right hn
        rwa [Finset.sum_congr rfl fun n hn => ite_eq_left hn] at this
      refine hasSum_le (fun n => ?_) (h.parseval hy0)
        (h3.add ((h.parseval (half_pos hy0)).mul_left _))
      have hbn := sq_nonneg ‖b n‖
      by_cases hn : n ∈ Finset.range X
      · rw [ite_eq_left hn]
        have h4 : Real.exp (-(4 * Real.pi * (n + 1 : ℕ) * y)) ≤ 1 := by
          rw [Real.exp_le_one_iff, neg_nonpos]; positivity
        have h5 := mul_le_mul_of_nonneg_left h4 hbn
        have h6 : 0 ≤ Real.exp (-(2 * Real.pi * B)) *
          (‖b n‖ ^ 2 * Real.exp (-(4 * Real.pi * (n + 1 : ℕ) * (y / 2)))) := by positivity
        linarith
      · rw [ite_eq_right hn, zero_add, mul_left_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hbn
        have hn' : (X : ℝ) ≤ (n + 1 : ℕ) := by
          have : X ≤ n + 1 := by rw [Finset.mem_range] at hn; omega
          exact_mod_cast this
        have h4 : B ≤ (n + 1 : ℕ) * y := by rw [← hyX, mul_comm]; gcongr
        nlinarith
    have h3 : W (y / 2) ≤ C * 2 ^ k * y ^ (-k) := by
      refine (hup _ (half_pos hy0)).trans (le_of_eq ?_)
      rw [Real.div_rpow hy0.le zero_le_two, Real.rpow_neg zero_le_two k]
      field_simp
    have hyk : 0 < y ^ (-k) := Real.rpow_pos_of_pos hy0 _
    have h4 : Real.exp (-(2 * Real.pi * B)) * W (y / 2) ≤ c / 2 * y ^ (-k) :=
      calc _ ≤ Real.exp (-(2 * Real.pi * B)) * (C * 2 ^ k * y ^ (-k)) := by gcongr
        _ = Real.exp (-(2 * Real.pi * B)) * (C * 2 ^ k) * y ^ (-k) := by ring
        _ ≤ _ := by gcongr
    have h5 : c / 2 * B ^ (-k) * (X : ℝ) ^ k = c / 2 * y ^ (-k) := by
      rw [hy, Real.div_rpow hB0.le hX0.le, Real.rpow_neg hX0.le]
      field_simp
    rw [h5]; linarith
  · -- the upper bound, at the height `1 / X`
    have hy0 : (0 : ℝ) < 1 / X := by positivity
    have h1 := sum_le_hasSum (Finset.range X) (fun n _ => by positivity) (h.parseval hy0)
    have h2 : ∀ n ∈ Finset.range X, ‖b n‖ ^ 2 ≤ Real.exp (4 * Real.pi) *
        (‖b n‖ ^ 2 * Real.exp (-(4 * Real.pi * (n + 1 : ℕ) * (1 / X)))) := fun n hn => by
      rw [mul_left_comm, ← Real.exp_add]
      refine le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp ?_)
      have h3 : ((n + 1 : ℕ) : ℝ) * (1 / X) ≤ 1 := by
        rw [mul_one_div, div_le_one hX0]
        exact_mod_cast Finset.mem_range.1 hn
      nlinarith
    calc ∑ n ∈ Finset.range X, ‖b n‖ ^ 2 ≤ Real.exp (4 * Real.pi) * W (1 / X) := by
          refine (Finset.sum_le_sum h2).trans ?_
          rw [← Finset.mul_sum]
          gcongr
      _ ≤ Real.exp (4 * Real.pi) * (C * (1 / X : ℝ) ^ (-k)) := by gcongr; exact hup _ hy0
      _ = _ := by
          rw [one_div, Real.inv_rpow hX0.le, Real.rpow_neg hX0.le, inv_inv]; ring

/-- **Section 2.2.** A nonzero cusp form of weight `k > 1` does not have bounded coefficients. So if
the value vectors are bounded, the attention `q`-series is not a cusp form of any weight `k > 1`.
The theorem of Rankin is not used. -/
theorem cuspForm_coeff_not_bounded [Γ.FiniteIndex] (hk : 1 < k) (hf : IsCuspForm k ν Γ f)
    (h : IsQSeries b f) (hb : ∃ n, b n ≠ 0) : ¬ ∃ B : ℝ, ∀ n, ‖b n‖ ≤ B := by
  rintro ⟨B, hB⟩
  obtain ⟨c, C, hc, h1⟩ := coeff_growth_two_sided (by linarith) hf h hb
  have h2 : Tendsto (fun X : ℕ => (X : ℝ) ^ (k - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨X, ⟨h3, -⟩, h4, h5⟩ := (h1.and ((h2.eventually (eventually_gt_atTop (B ^ 2 / c))).and
    (eventually_ge_atTop 1))).exists
  have hX0 : (0 : ℝ) < X := by exact_mod_cast h5
  have h6 : ∑ n ∈ Finset.range X, ‖b n‖ ^ 2 ≤ B ^ 2 * X :=
    calc _ ≤ ∑ n ∈ Finset.range X, B ^ 2 := Finset.sum_le_sum fun n _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hB n) 2
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  rw [div_lt_iff₀ hc, Real.rpow_sub_one hX0.ne', div_mul_eq_mul_div, lt_div_iff₀ hX0] at h4
  linarith

/-- **Section 8.2, without Rankin's theorem.** If the sums `Σ_{n ≤ X} |a_n|²` of the coefficients of
a nonzero cusp form of weight `k > 0` are asymptotic to `C X^p` with `C > 0`, then `k = p`. -/
theorem cuspForm_weight_of_growth [Γ.FiniteIndex] (hk : 0 < k) (hf : IsCuspForm k ν Γ f)
    (h : IsQSeries b f) (hb : ∃ n, b n ≠ 0) {C p : ℝ} (hC : 0 < C)
    (hS : Asymptotics.IsEquivalent atTop (fun X : ℕ => ∑ n ∈ Finset.range X, ‖b n‖ ^ 2)
      fun X : ℕ => C * (X : ℝ) ^ p) : k = p := by
  obtain ⟨c, C', hc, h1⟩ := coeff_growth_two_sided hk hf h hb
  have hpos : ∀ X : ℕ, 0 ≤ ∑ n ∈ Finset.range X, ‖b n‖ ^ 2 := fun X =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrp : ∀ (X : ℕ) (r : ℝ), ‖(X : ℝ) ^ r‖ = (X : ℝ) ^ r := fun X r =>
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) r)
  have h2 : (fun X : ℕ => (X : ℝ) ^ k) =O[atTop] fun X : ℕ =>
      ∑ n ∈ Finset.range X, ‖b n‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound c⁻¹ (h1.mono fun X hX => ?_)
    rw [hrp, Real.norm_of_nonneg (hpos X), ← div_eq_inv_mul, le_div_iff₀ hc]
    linarith [hX.1]
  have h3 : (fun X : ℕ => ∑ n ∈ Finset.range X, ‖b n‖ ^ 2) =O[atTop] fun X : ℕ =>
      (X : ℝ) ^ k := by
    refine Asymptotics.IsBigO.of_bound C' (h1.mono fun X hX => ?_)
    rw [hrp, Real.norm_of_nonneg (hpos X)]
    exact hX.2
  have h4 : (fun X : ℕ => (X : ℝ) ^ k) =O[atTop] fun X : ℕ => (X : ℝ) ^ p :=
    (h2.trans hS.isBigO).trans (Asymptotics.isBigO_const_mul_self C _ _)
  have h5 : (fun X : ℕ => (X : ℝ) ^ p) =O[atTop] fun X : ℕ => (X : ℝ) ^ k :=
    ((Asymptotics.isBigO_self_const_mul hC.ne' _ _).trans hS.symm.isBigO).trans h3
  have key : ∀ {p q : ℝ}, (fun X : ℕ => (X : ℝ) ^ q) =O[atTop] (fun X : ℕ => (X : ℝ) ^ p) →
      q ≤ p := fun {p q} hO => by
    by_contra! hlt
    have h6 := hO.trans_isLittleO (natCast_rpow_isLittleO hlt)
    exact Asymptotics.isLittleO_irrefl ((eventually_ge_atTop 1).frequently.mono fun X hX => by
      have : (0 : ℝ) < X := by exact_mod_cast hX
      positivity) h6
  exact le_antisymm (key h4) (key h5)

end ContextShadow
