/-
"Ramanujan's Completion Machine", Proposition 6.2(4) and Section 11.4, the sign / false theta /
quantum face: the false theta functions `F_{j,N}(τ) = ∑_{n ≡ j (2N)} sgn(n) q^{n²/4N}`.

The file proves the first statement of Proposition 6.2(4): `F_{j,N}` is the holomorphic Eichler
integral of the unary theta function `f_{j,N}(τ) = ∑_{n ≡ j (2N)} n q^{n²/4N}` of weight `3/2`. It
also proves that `F_{j,N}` has a radial limit at every rational point, with its value. Both follow
from Lemma 11.1 and Lemma 11.3(1), which hold for every odd bounded function `χ` on `ℤ`: with
`χ_{j,N}(n) = 1_{n ≡ j (2N)} - 1_{n ≡ -j (2N)}` one has `F_{j,N}(τ) = P_χ(τ/4N)`, as Section 11.4
says.

The transformation law of the vector `(F_{j,N})_j` under `SL₂(ℤ)` and its quantum modularity are
theorems of Bringmann and Nazaroglu, which the paper quotes. They are not proved here.
-/
import CompletionMachine.RadialLimit

namespace CompletionMachine

open Complex MeasureTheory Set Filter Topology Finset

/-- The odd function `χ_{j,N}(n) = 1_{n ≡ j (2N)} - 1_{n ≡ -j (2N)}` on `ℤ`. -/
noncomputable def falseChar (j : ℤ) (N : ℕ) (n : ℤ) : ℂ :=
  (if (2 * N : ℤ) ∣ n - j then 1 else 0) - (if (2 * N : ℤ) ∣ n + j then 1 else 0)

/-- The false theta function `F_{j,N}(τ) = ∑_{n ≡ j (2N)} sgn(n) q^{n²/4N}`, `q = e^{2πiτ}`. -/
noncomputable def falseTheta (j : ℤ) (N : ℕ) (τ : ℂ) : ℂ :=
  ∑' n : ℤ, if (2 * N : ℤ) ∣ n - j then (n.sign : ℂ) * qSq n (τ / (4 * N)) else 0

/-- The unary theta function `f_{j,N}(τ) = ∑_{n ≡ j (2N)} n q^{n²/4N}` of weight `3/2`. -/
noncomputable def unaryFalse (j : ℤ) (N : ℕ) (τ : ℂ) : ℂ :=
  ∑' n : ℤ, if (2 * N : ℤ) ∣ n - j then (n : ℂ) * qSq n (τ / (4 * N)) else 0

lemma falseChar_neg (j : ℤ) (N : ℕ) (n : ℤ) : falseChar j N (-n) = -falseChar j N n := by
  have h1 : (2 * N : ℤ) ∣ -n - j ↔ (2 * N : ℤ) ∣ n + j := by
    rw [show -n - j = -(n + j) by ring, dvd_neg]
  have h2 : (2 * N : ℤ) ∣ -n + j ↔ (2 * N : ℤ) ∣ n - j := by
    rw [show -n + j = -(n - j) by ring, dvd_neg]
  simp only [falseChar, h1, h2, neg_sub]

lemma norm_falseChar_le (j : ℤ) (N : ℕ) (n : ℤ) : ‖falseChar j N n‖ ≤ 1 := by
  unfold falseChar
  split_ifs <;> simp

lemma falseChar_add_period (j : ℤ) (N : ℕ) (n : ℤ) :
    falseChar j N (n + (2 * N : ℕ)) = falseChar j N n := by
  have h1 : (2 * N : ℤ) ∣ n + (2 * N : ℕ) - j ↔ (2 * N : ℤ) ∣ n - j := by
    rw [show n + ((2 * N : ℕ) : ℤ) - j = n - j + 2 * N by push_cast; ring]
    exact dvd_add_left dvd_rfl
  have h2 : (2 * N : ℤ) ∣ n + (2 * N : ℕ) + j ↔ (2 * N : ℤ) ∣ n + j := by
    rw [show n + ((2 * N : ℕ) : ℤ) + j = n + j + 2 * N by push_cast; ring]
    exact dvd_add_left dvd_rfl
  simp only [falseChar, h1, h2]

lemma im_div_level_pos {N : ℕ} (hN : 0 < N) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < (τ / (4 * N)).im := by
  have h : (4 * N : ℂ) = ((4 * N : ℝ) : ℂ) := by push_cast; rfl
  rw [h, div_ofReal_im]
  positivity

section

variable (j : ℤ) (N : ℕ) {w : ℂ}

lemma summable_norm_qSq (hw : 0 < w.im) : Summable fun n : ℕ => ‖qSq (n + 1) w‖ := by
  simpa using summable_halfLattice (χ := fun _ => 1) (C := 1) (fun _ => by simp) hw

/-- `F_{j,N}(τ) = P_χ(τ/4N)` for `χ = χ_{j,N}`: the terms of `n` and `-n` are collected. -/
theorem falseTheta_eq_halfLattice {τ : ℂ} (hτ : 0 < (τ / (4 * N)).im) :
    falseTheta j N τ = halfLattice (falseChar j N) (τ / (4 * N)) := by
  set w := τ / (4 * N) with hw
  set g : ℤ → ℂ := fun n => if (2 * N : ℤ) ∣ n - j then (n.sign : ℂ) * qSq n w else 0 with hg
  have hs := summable_norm_qSq hτ
  have e1 : ∀ n : ℕ, g (n + 1) = if (2 * N : ℤ) ∣ (n + 1 : ℤ) - j then qSq (n + 1) w else 0 :=
    fun n => by
      have : ((n : ℤ) + 1).sign = 1 := Int.sign_eq_one_of_pos (by positivity)
      simp only [hg, this, Int.cast_one, one_mul]
  have e2 : ∀ n : ℕ, g (-(n + 1)) =
      -(if (2 * N : ℤ) ∣ (n + 1 : ℤ) + j then qSq (n + 1) w else 0) := fun n => by
    have h1 : (-((n : ℤ) + 1)).sign = -1 :=
      Int.sign_eq_neg_one_of_neg (by linarith [n.cast_nonneg (α := ℤ)])
    have h2 : (2 * N : ℤ) ∣ -((n : ℤ) + 1) - j ↔ (2 * N : ℤ) ∣ (n + 1 : ℤ) + j := by
      rw [show -((n : ℤ) + 1) - j = -((n + 1 : ℤ) + j) by ring, dvd_neg]
    simp only [hg, h1, h2, qSq_neg]
    split_ifs <;> simp
  have h1 : Summable fun n : ℕ => g (n + 1) := by
    refine Summable.of_norm_bounded hs fun n => ?_
    rw [e1]
    split_ifs <;> simp
  have h2 : Summable fun n : ℕ => g (-(n + 1)) := by
    refine Summable.of_norm_bounded hs fun n => ?_
    rw [e2]
    split_ifs <;> simp
  have h0 : g 0 = 0 := by simp [hg]
  rw [falseTheta, tsum_of_add_one_of_neg_add_one h1 h2, h0, add_zero, ← h1.tsum_add h2,
    halfLattice]
  refine tsum_congr fun n => ?_
  rw [e1, e2, falseChar]
  split_ifs <;> ring

lemma norm_int_mul_qSq_le (n : ℕ) (w : ℂ) : ‖((n + 1 : ℤ) : ℂ) * qSq (n + 1) w‖ ≤
    1 * (((n : ℝ) + 1) * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) ^ 2 * w.im))) := by
  simpa using norm_theta_term_le (χ := fun _ => 1) (C := 1) (fun _ => by simp) n w

lemma summable_unaryFalse_term (hw : 0 < w.im) :
    Summable fun n : ℤ => if (2 * N : ℤ) ∣ n - j then (n : ℂ) * qSq n w else 0 := by
  have hs := (summable_succ_mul_exp hw).mul_left 1
  refine Summable.of_add_one_of_neg_add_one ?_ ?_
  · refine Summable.of_norm_bounded hs fun n => ?_
    split_ifs
    · exact_mod_cast norm_int_mul_qSq_le n w
    · rw [norm_zero]; positivity
  · refine Summable.of_norm_bounded hs fun n => ?_
    split_ifs
    · rw [qSq_neg, Int.cast_neg, neg_mul, norm_neg]
      exact_mod_cast norm_int_mul_qSq_le n w
    · rw [norm_zero]; positivity

/-- `Θ_χ(τ/4N) = 2 f_{j,N}(τ)` for `χ = χ_{j,N}`. -/
theorem unaryTheta_falseChar {τ : ℂ} (hτ : 0 < (τ / (4 * N)).im) :
    unaryTheta (falseChar j N) (τ / (4 * N)) = 2 * unaryFalse j N τ := by
  set w := τ / (4 * N) with hw
  set a : ℤ → ℂ := fun n => if (2 * N : ℤ) ∣ n - j then (n : ℂ) * qSq n w else 0 with ha
  have hs : Summable a := summable_unaryFalse_term j N hτ
  have hs' : Summable fun n : ℤ => a (-n) := (Equiv.neg ℤ).summable_iff.2 hs
  have e : ∀ n : ℤ, (n : ℂ) * falseChar j N n * qSq n w = a n + a (-n) := fun n => by
    have h1 : (2 * N : ℤ) ∣ -n - j ↔ (2 * N : ℤ) ∣ n + j := by
      rw [show -n - j = -(n + j) by ring, dvd_neg]
    simp only [ha, falseChar, h1, qSq_neg, Int.cast_neg]
    split_ifs <;> ring
  have e' : ∑' n : ℤ, a (-n) = ∑' n : ℤ, a n := (Equiv.neg ℤ).tsum_eq a
  rw [unaryTheta, tsum_congr e, hs.tsum_add hs', e', unaryFalse, two_mul]

end

lemma ofReal_mul_I_cpow {t : ℝ} (ht : 0 < t) :
    ((t : ℂ) * I) ^ (-(1 / 2) : ℂ) = ((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * I ^ (-(1 / 2) : ℂ) := by
  rw [ofReal_cpow ht.le, cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 ht.ne') I_ne_zero),
    log_ofReal_mul ht I_ne_zero, ofReal_log ht.le, add_mul, Complex.exp_add,
    ← cpow_def_of_ne_zero (ofReal_ne_zero.2 ht.ne'), ← cpow_def_of_ne_zero I_ne_zero]
  push_cast
  rfl

/-- **Proposition 6.2(4)**, first statement: the false theta function is a holomorphic Eichler
integral of a unary theta function of weight `3/2`. For `N ≥ 1`, every `j` and `τ` in the upper
half-plane,
`F_{j,N}(τ) = (i^{-1/2} / √(2N)) ∫_τ^{i∞} f_{j,N}(z) (z - τ)^{-1/2} dz`
along the vertical ray `z = τ + it`, on the principal branch. The paper has `1 ≤ j ≤ N - 1`. -/
theorem falseTheta_eq_eichler (j : ℤ) {N : ℕ} (hN : 0 < N) {τ : ℂ} (hτ : 0 < τ.im) :
    falseTheta j N τ = I ^ (-(1 / 2) : ℂ) / (√(2 * N) : ℝ) *
      ∫ t in Ioi (0 : ℝ), unaryFalse j N (τ + t * I) * (t * I) ^ (-(1 / 2) : ℂ) * I := by
  have hw := im_div_level_pos hN hτ
  have hN' : (0 : ℝ) < 4 * N := by positivity
  set G : ℝ → ℂ := fun s => unaryFalse j N (τ + s * I) * (s * I) ^ (-(1 / 2) : ℂ) * I with hG
  have hcongr : ∀ t ∈ Ioi (0 : ℝ),
      unaryTheta (falseChar j N) (τ / (4 * N) + t * I) * (t * I) ^ (-(1 / 2) : ℂ) * I =
        (2 * ((4 * N : ℝ) ^ (1 / 2 : ℝ) : ℝ)) * G (4 * N * t) := fun t ht => by
    have ht0 : (0 : ℝ) < t := ht
    have h1 : τ / (4 * N) + t * I = (τ + (4 * N * t : ℝ) * I) / (4 * N) := by
      have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      push_cast; field_simp
    have h2 : 0 < ((τ + (4 * N * t : ℝ) * I) / (4 * N)).im :=
      im_div_level_pos hN (by rw [add_im, mul_I_im, ofReal_re]; positivity)
    have h3 : (t ^ (-(1 / 2) : ℝ) : ℝ) =
        (4 * N : ℝ) ^ (1 / 2 : ℝ) * (4 * N * t) ^ (-(1 / 2) : ℝ) := by
      rw [Real.mul_rpow hN'.le ht0.le, ← mul_assoc, ← Real.rpow_add hN']
      norm_num
    rw [h1, unaryTheta_falseChar j N h2, ofReal_mul_I_cpow ht0, h3]
    simp only [hG]
    rw [ofReal_mul_I_cpow (mul_pos hN' ht0)]
    push_cast
    ring
  rw [falseTheta_eq_halfLattice j N hw,
    halfLattice_eq_eichler (falseChar_neg j N) (norm_falseChar_le j N) hw,
    setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi G 0 hN', mul_zero]
  have h4 : ((4 * N : ℝ) ^ (1 / 2 : ℝ) : ℝ) = √2 * √(2 * N) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
    congr 1; ring
  have h5 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h6 : (√(2 * N) : ℝ) * √(2 * N) = 2 * N := Real.mul_self_sqrt (by positivity)
  have h7 : (√2 : ℝ) ≠ 0 := by positivity
  have h8 : (√(2 * N) : ℝ) ≠ 0 := by positivity
  rw [h4, real_smul]
  have h9 : ((4 * N : ℝ)⁻¹ : ℝ) = (√2 * √2 * (√(2 * N) * √(2 * N)))⁻¹ := by
    rw [h5, h6]; ring_nf
  have h10 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [h9]
  push_cast
  field_simp
  rw [h10]

/-- **Proposition 6.2(4)**, the quantum set `ℚ`: the false theta function has a limit at every
rational point `x`, inside every sector `|Re τ - x| ≤ M Im τ`. With `y = x/4N`, `b` the denominator
of `y` and `L = 2Nb`, the limit is `-(1/L) ∑_{r=1}^{L} r χ_{j,N}(r) e^{2πi r² y}`. -/
theorem falseTheta_radial (j : ℤ) {N : ℕ} (hN : 0 < N) (x : ℚ) (M : ℝ) :
    Tendsto (falseTheta j N) (𝓝[sectorNear M x] ((x : ℝ) : ℂ))
      (𝓝 (-(1 / (((x / (4 * N)).den * (2 * N) : ℕ) : ℂ)) *
        ∑ r ∈ range ((x / (4 * N)).den * (2 * N)), ((r : ℂ) + 1) *
          (falseChar j N (r + 1) * qSq (r + 1) ((x / (4 * N) : ℚ) : ℝ)))) := by
  set y : ℚ := x / (4 * N) with hy
  have hN' : (0 : ℝ) < 4 * N := by positivity
  have hyx : ((y : ℝ) : ℂ) = ((x : ℝ) : ℂ) / (4 * N) := by rw [hy]; push_cast; rfl
  have hlim := halfLattice_radial (falseChar_neg j N) (x := (y : ℝ))
    (Nat.mul_pos y.den_pos (by positivity : 0 < 2 * N))
    (radialSeq_period (falseChar_add_period j N) y) M
  have hmap : Tendsto (fun τ : ℂ => τ / (4 * N)) (𝓝[sectorNear M x] ((x : ℝ) : ℂ))
      (𝓝[sectorNear M y] ((y : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun τ : ℂ => τ / (4 * N) := by fun_prop
      have := (h.tendsto ((x : ℝ) : ℂ)).mono_left (nhdsWithin_le_nhds (s := sectorNear M x))
      rwa [← hyx] at this
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      have h : (4 * N : ℂ) = ((4 * N : ℝ) : ℂ) := by push_cast; rfl
      refine ⟨im_div_level_pos hN hτ.1, ?_⟩
      have h1 : ((y : ℚ) : ℝ) = (x : ℝ) / (4 * N) := by rw [hy]; push_cast; rfl
      rw [h, div_ofReal_re, div_ofReal_im, h1, ← sub_div, abs_div, abs_of_pos hN', ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hτ.2 hN'.le
  refine (hlim.comp hmap).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (falseTheta_eq_halfLattice j N (im_div_level_pos hN hτ.1)).symm

end CompletionMachine
