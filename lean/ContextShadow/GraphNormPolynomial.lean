/-
"Every Context Casts a Shadow", Lemma 5.5, the second inequality of (25) and Proposition 6.7: the
constant is at most polynomial in `Y` and `1/ε`.

`GraphNormConstant.lean` has the lemma with the explicit constant `graphConst`, which is made of
`Y - ε`, powers of `Y` and `ε`, the decay constant of `g` and the constants `B_j` of Lemma A.1. If
the coefficients satisfy `|b_n| ≤ A n^m`, then `B_j ≤ A (2π)^j (m+j)! (1 + 1/ε)^{m+j+1}`
(`HeckeBound.lean`), and every factor is bounded by a power of `1 + Y` or of `1 + 1/ε`. The result
is `graphConst ≤ C₀ (1+Y)^{k+7} (1+1/ε)^{2(k+m+6)}` with the constant `C₀` of `polyConst`. For a
cusp form of weight `2-k ≤ 2` Hecke's bound gives `m = 1`, and the exponent of `1+1/ε` is `2k+14`.
-/
import ContextShadow.GraphNormConstant
import ContextShadow.HeckeBound

namespace ContextShadow

open Complex UpperHalfPlane MeasureTheory Set Filter Topology RecencyOperator
open scoped ComplexConjugate MatrixGroups Nat

variable {k p : ℝ} {g : ℂ → ℂ} {N : ℕ} {C A : ℝ} {m : ℕ} {B : ℕ → ℝ}

/-! ### The polynomial bound of the constant -/

/-- `z_p = A ((2π)² (m+2)! + 2π p (m+1)! + p(p+1) m!/4) / 2^p`. -/
noncomputable def polyZ (A : ℝ) (m : ℕ) (p : ℝ) : ℝ :=
  A * ((2 * Real.pi) ^ 2 * (m + 2)! + 2 * Real.pi * p * (m + 1)! + p * (p + 1) * m ! / 4) / 2 ^ p

/-- `κ_p = z_p/12 + C (1+N)/(2π)`. -/
noncomputable def polyH (N : ℕ) (C A : ℝ) (m : ℕ) (p : ℝ) : ℝ :=
  polyZ A m p / 12 + C * (1 + N) / (2 * Real.pi)

/-- `C₀ = |c_k|² (κ_k² + k² κ_{k+1}² + (k² κ_{k+1} + k(k+1) κ_{k+2})²)`, the coefficient of the
polynomial bound of the constant of Lemma 5.5. It depends on `k`, `N`, the decay constant `C` of `g`
and a bound `|b_n| ≤ A n^m` of its coefficients, and not on `ε` and `Y`. -/
noncomputable def polyConst (N : ℕ) (C A : ℝ) (m : ℕ) (k : ℝ) : ℝ :=
  4 ^ (k - 1) * (polyH N C A m k ^ 2 + k ^ 2 * polyH N C A m (k + 1) ^ 2 +
    (k ^ 2 * polyH N C A m (k + 1) + k * (k + 1) * polyH N C A m (k + 2)) ^ 2)

lemma polyZ_nonneg (hA : 0 ≤ A) (m : ℕ) (hp : 0 ≤ p) : 0 ≤ polyZ A m p := by
  have := Real.pi_pos
  rw [polyZ]
  positivity

lemma polyH_nonneg (N : ℕ) (hC : 0 ≤ C) (hA : 0 ≤ A) (m : ℕ) (hp : 0 ≤ p) :
    0 ≤ polyH N C A m p := by
  have := Real.pi_pos
  have := polyZ_nonneg hA m hp
  rw [polyH]
  positivity

lemma polyConst_nonneg (N : ℕ) (C A : ℝ) (m : ℕ) (k : ℝ) : 0 ≤ polyConst N C A m k := by
  rw [polyConst]
  positivity

lemma rpow_neg_le_one_add {ε : ℝ} (hε : 0 < ε) {q : ℝ} (hq : 0 ≤ q) :
    ε ^ (-q) ≤ (1 + 1 / ε) ^ q := by
  rw [Real.rpow_neg hε.le, ← Real.inv_rpow hε.le]
  exact Real.rpow_le_rpow (by positivity) (by rw [one_div]; linarith) hq

/-- `ζ_p ≤ z_p (1 + 1/ε)^{m+3+p}` if `B_j ≤ A (2π)^j (m+j)! (1 + 1/ε)^{m+j+1}`. -/
lemma zetaConst_le (hp : 0 ≤ p) {ε : ℝ} (hε : 0 < ε)
    (hB : ∀ j ≤ 2, 0 ≤ B j ∧ B j ≤ A * (2 * Real.pi) ^ j * (m + j)! * (1 + 1 / ε) ^ (m + j + 1)) :
    zetaConst B p ε ≤ polyZ A m p * ((1 + 1 / ε) ^ (m + 3) * (1 + 1 / ε) ^ p) := by
  have hπ := Real.pi_pos
  have hε' : 0 < 1 / ε := by positivity
  set u := 1 + 1 / ε with hu
  have hu1 : 1 ≤ u := by linarith
  have hεu : 1 / ε ≤ u := by linarith
  obtain ⟨b0, c0⟩ := hB 0 (by norm_num)
  obtain ⟨b1, c1⟩ := hB 1 (by norm_num)
  obtain ⟨b2, c2⟩ := hB 2 le_rfl
  have n1 : p * B 1 / ε ≤ p * (A * (2 * Real.pi) * (m + 1)! * u ^ (m + 2)) * u := by
    have h1 : B 1 ≤ A * (2 * Real.pi) * (m + 1)! * u ^ (m + 2) := by simpa using c1
    rw [div_eq_mul_one_div]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hp) hεu hε'.le
      (mul_nonneg hp (b1.trans h1))
  have n0 : p * (p + 1) * B 0 / (4 * ε ^ 2) ≤
      p * (p + 1) * (A * m ! * u ^ (m + 1)) / 4 * u ^ 2 := by
    have h0 : B 0 ≤ A * m ! * u ^ (m + 1) := by simpa using c0
    have e : p * (p + 1) * B 0 / (4 * ε ^ 2) = p * (p + 1) * B 0 / 4 * (1 / ε) ^ 2 := by
      field_simp
    rw [e]
    have h2 : (1 / ε) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hε'.le hεu 2
    exact mul_le_mul (by gcongr) h2 (by positivity) (by have := b0.trans h0; positivity)
  have hnum : B 2 + p * B 1 / ε + p * (p + 1) * B 0 / (4 * ε ^ 2) ≤
      A * ((2 * Real.pi) ^ 2 * (m + 2)! + 2 * Real.pi * p * (m + 1)! + p * (p + 1) * m ! / 4) *
        u ^ (m + 3) := by
    calc _ ≤ A * (2 * Real.pi) ^ 2 * (m + 2)! * u ^ (m + 2 + 1) +
          p * (A * (2 * Real.pi) * (m + 1)! * u ^ (m + 2)) * u +
          p * (p + 1) * (A * m ! * u ^ (m + 1)) / 4 * u ^ 2 := add_le_add (add_le_add c2 n1) n0
      _ = _ := by ring
  have hnum0 : 0 ≤ B 2 + p * B 1 / ε + p * (p + 1) * B 0 / (4 * ε ^ 2) := by positivity
  have hden : 1 / (2 * ε) ^ p ≤ u ^ p / 2 ^ p := by
    rw [Real.mul_rpow (by norm_num) hε.le, one_div, mul_inv, ← Real.inv_rpow hε.le, mul_comm,
      ← div_eq_mul_inv]
    have : ε⁻¹ ^ p ≤ u ^ p := Real.rpow_le_rpow (by positivity) (by rw [← one_div]; exact hεu) hp
    gcongr
  have hexp : Real.exp (-(2 * Real.pi * ε)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 < 2 * Real.pi * ε := by positivity
    linarith)
  rw [zetaConst, polyZ]
  calc _ ≤ (B 2 + p * B 1 / ε + p * (p + 1) * B 0 / (4 * ε ^ 2)) / (2 * ε) ^ p * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (B 2 + p * B 1 / ε + p * (p + 1) * B 0 / (4 * ε ^ 2)) * (1 / (2 * ε) ^ p) := by ring
    _ ≤ (A * ((2 * Real.pi) ^ 2 * (m + 2)! + 2 * Real.pi * p * (m + 1)! +
          p * (p + 1) * m ! / 4) * u ^ (m + 3)) * (u ^ p / 2 ^ p) :=
        mul_le_mul hnum hden (by positivity) (hnum0.trans hnum)
    _ = _ := by ring

/-- `0 ≤ Q_p ≤ κ_p (1+Y) (1 + 1/ε)^{m+3+p}`. -/
lemma residConst_le (hk : 0 ≤ k) (hp : k ≤ p) (hC : 0 ≤ C) (hA : 0 ≤ A) {ε Y : ℝ} (hε : 0 < ε)
    (hY : ε < Y)
    (hB : ∀ j ≤ 2, 0 ≤ B j ∧ B j ≤ A * (2 * Real.pi) ^ j * (m + j)! * (1 + 1 / ε) ^ (m + j + 1)) :
    0 ≤ residConst N C B k p ε Y ∧ residConst N C B k p ε Y ≤
      polyH N C A m p * ((1 + Y) * ((1 + 1 / ε) ^ (m + 3) * (1 + 1 / ε) ^ p)) := by
  have hπ := Real.pi_pos
  have hp0 : 0 ≤ p := hk.trans hp
  have hε' : 0 < 1 / ε := by positivity
  have hζ0 := zetaConst_nonneg hp0 hε fun j hj => (hB j hj).1
  have hζ := zetaConst_le hp0 hε hB
  have q1 := rpow_neg_le_one_add hε hp0
  have q2 := rpow_neg_le_one_add hε (sub_nonneg.2 hp)
  rw [neg_sub] at q2
  set u := 1 + 1 / ε with hu
  have hu1 : 1 ≤ u := by linarith
  have hv1 : 1 ≤ 1 + Y := by linarith
  have hYε : 0 ≤ Y - ε := (sub_pos.2 hY).le
  have q3 : u ^ (p - k) ≤ u ^ p := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  set U := u ^ (m + 3) * u ^ p with hU
  have hup : 1 ≤ u ^ p := Real.one_le_rpow hu1 hp0
  have hum : 1 ≤ u ^ (m + 3) := one_le_pow₀ hu1
  have hU1 : u ^ p ≤ (1 + Y) * U := by
    calc u ^ p = 1 * (1 * u ^ p) := by ring
      _ ≤ (1 + Y) * (u ^ (m + 3) * u ^ p) := by gcongr
  have hZ0 := polyZ_nonneg hA m hp0
  have hU0 : 0 ≤ U := by positivity
  have t1 : (Y - ε) / 12 * zetaConst B p ε ≤ (1 + Y) / 12 * (polyZ A m p * U) :=
    mul_le_mul (by linarith) hζ hζ0 (by positivity)
  have t2 : C / (2 * Real.pi) * ε ^ (-p) ≤ C / (2 * Real.pi) * ((1 + Y) * U) :=
    mul_le_mul_of_nonneg_left (q1.trans hU1) (by positivity)
  have t3 : C * N / (2 * Real.pi) * ε ^ (k - p) ≤ C * N / (2 * Real.pi) * ((1 + Y) * U) :=
    mul_le_mul_of_nonneg_left ((q2.trans q3).trans hU1) (by positivity)
  rw [residConst]
  refine ⟨by positivity, ?_⟩
  rw [polyH]
  calc _ ≤ (1 + Y) / 12 * (polyZ A m p * U) + C / (2 * Real.pi) * ((1 + Y) * U) +
        C * N / (2 * Real.pi) * ((1 + Y) * U) := add_le_add (add_le_add t1 t2) t3
    _ = _ := by ring

/-- The algebraic step of `graphConst_le`. -/
lemma graph_sum_le {k ε Y u v W K₀ K₁ K₂ H₀ H₁ H₂ : ℝ} (hk : 0 ≤ k) (hε : 0 < ε) (hY : 0 ≤ Y)
    (hεu : 1 / ε ≤ u) (hu1 : 1 ≤ u) (hYv : Y ≤ v) (hv1 : 1 ≤ v) (hW : 0 ≤ W) (a0 : 0 ≤ K₀)
    (b0 : 0 ≤ K₁) (c0 : 0 ≤ K₂) (hH1 : 0 ≤ H₁) (hH2 : 0 ≤ H₂) (a1 : K₀ ≤ H₀ * W)
    (b1 : K₁ ≤ H₁ * (W * u)) (c1 : K₂ ≤ H₂ * (W * u ^ 2)) :
    K₀ ^ 2 / ε ^ 2 + k ^ 2 * K₁ ^ 2 + (k ^ 2 * Y * K₁ + k * (k + 1) * Y ^ 2 * K₂) ^ 2 / ε ^ 2 ≤
      (H₀ ^ 2 + k ^ 2 * H₁ ^ 2 + (k ^ 2 * H₁ + k * (k + 1) * H₂) ^ 2) *
        (W ^ 2 * u ^ 6 * v ^ 4) := by
  have hε' : 0 < 1 / ε := by positivity
  have hu0 : 0 ≤ u := zero_le_one.trans hu1
  have hv0 : 0 ≤ v := zero_le_one.trans hv1
  have hu26 : u ^ 2 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  have hv4 : 1 ≤ v ^ 4 := one_le_pow₀ hv1
  have hv2 : v ≤ v ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_left hv0 hv1
  have hu2 : u ≤ u ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_left hu0 hu1
  have hY2 : Y ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hY hYv 2
  have hWu : (W * u) ^ 2 ≤ W ^ 2 * u ^ 6 * v ^ 4 := by
    calc (W * u) ^ 2 = W ^ 2 * u ^ 2 * 1 := by ring
      _ ≤ W ^ 2 * u ^ 6 * v ^ 4 := by gcongr
  have s1 : K₀ / ε ≤ H₀ * (W * u) := by
    rw [div_eq_mul_one_div]
    calc K₀ * (1 / ε) ≤ H₀ * W * u := mul_le_mul a1 hεu hε'.le (a0.trans a1)
      _ = _ := by ring
  have s2 : k * K₁ ≤ k * H₁ * (W * u) := by
    calc k * K₁ ≤ k * (H₁ * (W * u)) := mul_le_mul_of_nonneg_left b1 hk
      _ = _ := by ring
  have i1 : k ^ 2 * Y * K₁ ≤ k ^ 2 * H₁ * (W * u ^ 2 * v ^ 2) := by
    have h1 : H₁ * (W * u) ≤ H₁ * (W * u ^ 2) := by gcongr
    have h2 := b1.trans h1
    have h3 := hYv.trans hv2
    calc k ^ 2 * Y * K₁ ≤ k ^ 2 * v ^ 2 * (H₁ * (W * u ^ 2)) := by gcongr
      _ = _ := by ring
  have i2 : k * (k + 1) * Y ^ 2 * K₂ ≤ k * (k + 1) * H₂ * (W * u ^ 2 * v ^ 2) := by
    calc k * (k + 1) * Y ^ 2 * K₂ ≤ k * (k + 1) * v ^ 2 * (H₂ * (W * u ^ 2)) := by gcongr
      _ = _ := by ring
  have s3 : (k ^ 2 * Y * K₁ + k * (k + 1) * Y ^ 2 * K₂) / ε ≤
      (k ^ 2 * H₁ + k * (k + 1) * H₂) * (W * u ^ 3 * v ^ 2) := by
    rw [div_eq_mul_one_div]
    calc (k ^ 2 * Y * K₁ + k * (k + 1) * Y ^ 2 * K₂) * (1 / ε)
        ≤ (k ^ 2 * H₁ * (W * u ^ 2 * v ^ 2) + k * (k + 1) * H₂ * (W * u ^ 2 * v ^ 2)) * u :=
          mul_le_mul (add_le_add i1 i2) hεu hε'.le (by positivity)
      _ = _ := by ring
  have r1 := pow_le_pow_left₀ (by positivity) s1 2
  have r2 := pow_le_pow_left₀ (by positivity) s2 2
  have r3 := pow_le_pow_left₀ (by positivity) s3 2
  have x1 : K₀ ^ 2 / ε ^ 2 ≤ H₀ ^ 2 * (W ^ 2 * u ^ 6 * v ^ 4) := by
    calc K₀ ^ 2 / ε ^ 2 = (K₀ / ε) ^ 2 := by rw [div_pow]
      _ ≤ (H₀ * (W * u)) ^ 2 := r1
      _ = H₀ ^ 2 * (W * u) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hWu (sq_nonneg _)
  have x2 : k ^ 2 * K₁ ^ 2 ≤ k ^ 2 * H₁ ^ 2 * (W ^ 2 * u ^ 6 * v ^ 4) := by
    calc k ^ 2 * K₁ ^ 2 = (k * K₁) ^ 2 := by ring
      _ ≤ (k * H₁ * (W * u)) ^ 2 := r2
      _ = k ^ 2 * H₁ ^ 2 * (W * u) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hWu (by positivity)
  have x3 : (k ^ 2 * Y * K₁ + k * (k + 1) * Y ^ 2 * K₂) ^ 2 / ε ^ 2 ≤
      (k ^ 2 * H₁ + k * (k + 1) * H₂) ^ 2 * (W ^ 2 * u ^ 6 * v ^ 4) := by
    calc _ = ((k ^ 2 * Y * K₁ + k * (k + 1) * Y ^ 2 * K₂) / ε) ^ 2 := by rw [div_pow]
      _ ≤ ((k ^ 2 * H₁ + k * (k + 1) * H₂) * (W * u ^ 3 * v ^ 2)) ^ 2 := r3
      _ = _ := by rw [mul_pow]; congr 1; ring
  calc _ ≤ H₀ ^ 2 * (W ^ 2 * u ^ 6 * v ^ 4) + k ^ 2 * H₁ ^ 2 * (W ^ 2 * u ^ 6 * v ^ 4) +
        (k ^ 2 * H₁ + k * (k + 1) * H₂) ^ 2 * (W ^ 2 * u ^ 6 * v ^ 4) :=
        add_le_add (add_le_add x1 x2) x3
    _ = _ := by rw [add_mul, add_mul]

lemma graph_total_le {c a b a' X S D : ℝ} (hc : 0 ≤ c) (hX : 0 ≤ X) (hw : a * b ≤ a')
    (ha' : 0 ≤ a') (key : X ≤ S * D) : c * a * b * X ≤ c * S * (a' * D) := by
  calc c * a * b * X = c * (a * b) * X := by ring
    _ ≤ c * a' * (S * D) := mul_le_mul (mul_le_mul_of_nonneg_left hw hc) key hX (mul_nonneg hc ha')
    _ = _ := by ring

/-- **Lemma 5.5, the constant is at most polynomial in `Y` and `1/ε`.** If the constants `B_j` of
Lemma A.1 satisfy `B_j ≤ A (2π)^j (m+j)! (1 + 1/ε)^{m+j+1}`, then the constant `Q` of the lemma
satisfies `Q ≤ C₀ (1+Y)^{k+7} (1 + 1/ε)^{2(k+m+6)}`, where `C₀` does not depend on `ε` and `Y`. -/
theorem graphConst_le (hk : 0 ≤ k) (hC : 0 ≤ C) (hA : 0 ≤ A) {ε Y : ℝ} (hε : 0 < ε) (hY : ε < Y)
    (hB : ∀ j ≤ 2, 0 ≤ B j ∧ B j ≤ A * (2 * Real.pi) ^ j * (m + j)! * (1 + 1 / ε) ^ (m + j + 1)) :
    graphConst N C B k ε Y ≤
      polyConst N C A m k * (1 + Y) ^ (k + 7) * (1 + 1 / ε) ^ (2 * (k + m + 6)) := by
  have hε' : 0 < 1 / ε := by positivity
  have hY0 : 0 < Y := hε.trans hY
  have hu1 : 1 ≤ 1 + 1 / ε := by linarith
  have hu0 : 0 < 1 + 1 / ε := by linarith
  have hv1 : 1 ≤ 1 + Y := by linarith
  have hv0 : 0 < 1 + Y := by linarith
  obtain ⟨a0, a1⟩ := residConst_le (N := N) hk le_rfl hC hA hε hY hB
  obtain ⟨b0, b1⟩ := residConst_le (N := N) hk (by linarith : k ≤ k + 1) hC hA hε hY hB
  obtain ⟨c0, c1⟩ := residConst_le (N := N) hk (by linarith : k ≤ k + 2) hC hA hε hY hB
  have hH1 := polyH_nonneg N hC hA m (by linarith : 0 ≤ k + 1)
  have hH2 := polyH_nonneg N hC hA m (by linarith : 0 ≤ k + 2)
  have e1 : (1 + 1 / ε) ^ (k + 1) = (1 + 1 / ε) ^ k * (1 + 1 / ε) := Real.rpow_add_one hu0.ne' k
  have e2 : (1 + 1 / ε) ^ (k + 2) = (1 + 1 / ε) ^ k * (1 + 1 / ε) ^ 2 := by
    rw [show k + 2 = k + 1 + 1 by ring, Real.rpow_add_one hu0.ne', e1]; ring
  have key := graph_sum_le hk hε hY0.le (by linarith : 1 / ε ≤ 1 + 1 / ε) hu1
    (by linarith : Y ≤ 1 + Y) hv1
    (by positivity : 0 ≤ (1 + Y) * ((1 + 1 / ε) ^ (m + 3) * (1 + 1 / ε) ^ k)) a0 b0 c0 hH1 hH2 a1
    (b1.trans_eq (by rw [e1]; ring)) (c1.trans_eq (by rw [e2]; ring))
  have hw : (Y - ε) * Y ^ k ≤ (1 + Y) * (1 + Y) ^ k :=
    mul_le_mul (by linarith) (Real.rpow_le_rpow hY0.le (by linarith) hk) (by positivity) hv0.le
  have ev : (1 + Y) ^ (k + 7) = (1 + Y) ^ k * (1 + Y) ^ 7 := by
    rw [Real.rpow_add hv0]; norm_cast
  have eu : (1 + 1 / ε) ^ (2 * (k + m + 6)) =
      ((1 + 1 / ε) ^ k) ^ 2 * (1 + 1 / ε) ^ (2 * m + 12) := by
    have : 2 * (k + m + 6) = k * 2 + ((2 * m + 12 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_add hu0, Real.rpow_natCast, Real.rpow_mul hu0.le, Real.rpow_two]
  rw [graphConst, polyConst]
  refine (graph_total_le (by positivity) (by positivity) hw (by positivity) key).trans_eq ?_
  rw [mul_assoc (4 ^ (k - 1) * _), ev, eu]
  congr 1
  generalize 1 + Y = v
  generalize 1 + 1 / ε = u
  ring

/-! ### Lemma 5.5, equation (25) and Proposition 6.7 with the polynomial constant -/

/-- The constants `B_j` of Lemma A.1 for coefficients with `|b_n| ≤ A n^m`. -/
lemma qBound_poly {b : ℕ → ℂ} (hb : ∀ n : ℕ, ‖b n‖ ≤ A * ((n + 1 : ℕ) : ℝ) ^ m) {ε : ℝ}
    (hε : 0 < ε) (j : ℕ) : 0 ≤ qBound b ε j ∧
      qBound b ε j ≤ A * (2 * Real.pi) ^ j * (m + j)! * (1 + 1 / ε) ^ (m + j + 1) := by
  have hπ := Real.pi_gt_three
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hb 0)
  refine ⟨tsum_nonneg fun n => by positivity, (qBound_le hb hε j).trans ?_⟩
  have h1 : 1 / (2 * Real.pi * ε) ≤ 1 / ε := one_div_le_one_div_of_le hε (by nlinarith)
  have h2 : (0 : ℝ) ≤ 1 / (2 * Real.pi * ε) := by positivity
  gcongr

/-- **Lemma 5.5 with a constant that is polynomial in `Y` and `1/ε`.** Let `k ≥ 0`, let
`g(τ) = Σ_{n≥1} b_n e^{2πinτ}` with `|b_n| ≤ A n^m`, `|g(it)| ≤ C e^{-2πt}` and
`|g(it)| ≤ C t^{k-2} e^{-2π/(Nt)}` for `t > 0`. Then for all `0 < ε < Y` and every mesh of width `δ`
the quadrature residual of Theorem 4.8 lies in `H²` and `‖R‖² + E(R) + ‖L_k R‖² ≤
C₀ (1+Y)^{k+7} (1+1/ε)^{2(k+m+6)} (δ² + e^{-2πY} + e^{-2π/(Nε)})²` with the constant `C₀` of
`polyConst`, which does not depend on `ε`, `Y` and the mesh. -/
theorem graph_norm_residual_poly (hk : 0 ≤ k) (hN : 0 < N) (hC : 0 ≤ C) (h : AxisDecay k N g C)
    {b : ℕ → ℂ} (hb : IsQSeries b g) (hbA : ∀ n : ℕ, ‖b n‖ ≤ A * ((n + 1 : ℕ) : ℝ) ^ m)
    {ε Y δ : ℝ} (hε : 0 < ε) (hY : ε < Y) {M : ℕ} {r : ℕ → ℝ} (hr : IsMesh M r ε Y δ) :
    H2Dom k ε Y (shadowResidual k g M r) (deriv (shadowResidual k g M r)) ∧
    graphNormSq k ε Y (shadowResidual k g M r) (deriv (shadowResidual k g M r)) ≤
      polyConst N C A m k * (1 + Y) ^ (k + 7) * (1 + 1 / ε) ^ (2 * (k + m + 6)) *
        errScale N ε Y δ ^ 2 := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hbA 0)
  have hB : AxisBound g ε Y (qBound b ε) := fun j _ t ht => (hb.bound hε j).2 t ht.1
  obtain ⟨h1, h2⟩ := graph_norm_residual_explicit hk hN hb.holo hC h hε hY hB hr
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right
    (graphConst_le hk hC hA hε hY fun j _ => qBound_poly hbA hε j) (sq_nonneg _))⟩

/-- **Lemma 5.5.** Let `k ≥ 0` and let `g` be a cusp form of weight `2-k` for `Γ₀(N)` whose
multiplier is trivial at `T` and at `(1,0;-N,1)`. Then `g(τ) = Σ_{n≥1} b_n e^{2πinτ}`, there is
`C_g` with `|g(it)| ≤ C_g e^{-2πt}` and `|g(it)| ≤ C_g t^{k-2} e^{-2π/(Nt)}` for `t > 0`, and there
is `C₀`, which depends on `k`, `N` and `g` only, such that for all `0 < ε < Y`: the series `B_j` of
Lemma A.1 bound the derivatives of `g` on the axis, the constant `Q` of `graphConst` satisfies
`Q ≤ C₀ (1+Y)^{k+7} (1+1/ε)^{2k+14}`, and for every mesh of width `δ` the quadrature residual `R`
of Theorem 4.8 lies in `H²` and `‖R‖² + E(R) + ‖L_k R‖² ≤ Q (δ² + e^{-2πY} + e^{-2π/(Nε)})²`. -/
theorem graph_norm_residual_polynomial (hk : 0 ≤ k) (hN : 0 < N) {ν : SL(2, ℤ) → ℂ}
    (h : IsCuspForm (2 - k) ν (CongruenceSubgroup.Gamma0 N) g) (hνT : ν ModularGroup.T = 1)
    (hνL : ν (lowerN N) = 1) :
    ∃ (C : ℝ) (b : ℕ → ℂ) (C₀ : ℝ), 0 ≤ C ∧ AxisDecay k N g C ∧ IsQSeries b g ∧ 0 ≤ C₀ ∧
      ∀ ε Y : ℝ, 0 < ε → ε < Y → AxisBound g ε Y (qBound b ε) ∧
        graphConst N C (qBound b ε) k ε Y ≤
          C₀ * (1 + Y) ^ (k + 7) * (1 + 1 / ε) ^ (2 * k + 14) ∧
        ∀ (δ : ℝ) (M : ℕ) (r : ℕ → ℝ), IsMesh M r ε Y δ →
          H2Dom k ε Y (shadowResidual k g M r) (deriv (shadowResidual k g M r)) ∧
          graphNormSq k ε Y (shadowResidual k g M r) (deriv (shadowResidual k g M r)) ≤
            graphConst N C (qBound b ε) k ε Y * errScale N ε Y δ ^ 2 := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨C, hC, hd⟩ := h.axis_decay hN (T_mem_Gamma0 N) hνT (lowerN_mem_Gamma0 N) hνL
  obtain ⟨b, hb⟩ := h.exists_qSeries (T_mem_Gamma0 N) hνT
  obtain ⟨A, hA, hbA⟩ := h.coeff_le hb (m := 1) (by push_cast; linarith)
  refine ⟨C, b, polyConst N C A 1 k, hC, hd, hb, polyConst_nonneg _ _ _ _ _,
    fun ε Y hε hY => ?_⟩
  have hB : AxisBound g ε Y (qBound b ε) := fun j _ t ht => (hb.bound hε j).2 t ht.1
  refine ⟨hB, ?_, fun δ M r hr => graph_norm_residual_explicit hk hN hb.holo hC hd hε hY hB hr⟩
  have h1 := graphConst_le (N := N) hk hC hA hε hY fun j _ => qBound_poly hbA hε j
  rwa [show 2 * (k + (1 : ℕ) + 6) = 2 * k + 14 by push_cast; ring] at h1

/-- **Theorem 5.6, equation (25), with the polynomial constant**: for a cusp form `g` as in
Lemma 5.5 the coefficients `c_n` of the quadrature residual on the eigenfunctions of `L_k` satisfy
`Σ_{λ_n > Λ} |c_n|² ≤ Λ⁻¹ E(R) ≤ C₀ (1+Y)^{k+7} (1+1/ε)^{2k+14} Λ⁻¹ (δ² + e^{-2πY} +
e^{-2π/(Nε)})²` for every `Λ > 0`, with a constant `C₀` that depends on `k`, `N` and `g` only. -/
theorem spectral_concentration_polynomial (hk : 0 ≤ k) (hN : 0 < N) {ν : SL(2, ℤ) → ℂ}
    (h : IsCuspForm (2 - k) ν (CongruenceSubgroup.Gamma0 N) g) (hνT : ν ModularGroup.T = 1)
    (hνL : ν (lowerN N) = 1) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε Y : ℝ, 0 < ε → ε < Y → ∀ (δ : ℝ) (M : ℕ) (r : ℕ → ℝ),
      IsMesh M r ε Y δ → ∀ Λ : ℝ, 0 < Λ →
      ∑' n, {n | Λ < lam k (Real.log (Y / ε)) n}.indicator
          (fun n => ‖coef k ε Y (shadowResidual k g M r) n‖ ^ 2) n ≤
        Λ⁻¹ * energy k ε Y (shadowResidual k g M r) ∧
      Λ⁻¹ * energy k ε Y (shadowResidual k g M r) ≤
        C₀ * (1 + Y) ^ (k + 7) * (1 + 1 / ε) ^ (2 * k + 14) * Λ⁻¹ * errScale N ε Y δ ^ 2 := by
  obtain ⟨C, b, C₀, hC, hd, hb, hC₀, h1⟩ := graph_norm_residual_polynomial hk hN h hνT hνL
  refine ⟨C₀, hC₀, fun ε Y hε hY δ M r hr Λ hΛ => ?_⟩
  obtain ⟨hB, hK, -⟩ := h1 ε Y hε hY
  obtain ⟨h2, h3⟩ := spectral_concentration_explicit hk hN hb.holo hC hd hε hY hB hr hΛ
  exact ⟨h2, h3.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (inv_nonneg.2 hΛ.le)) (sq_nonneg _))⟩

/-- **Proposition 6.7, with the polynomial constant.** For a cusp form `g` as in Lemma 5.5 the
trace of the quadrature residual at the prompt boundary `Y` satisfies
`|R(Y)| ≤ C_sob (‖R‖² + E(R))^{1/2} ≤
C_sob C₁ (1+Y)^{(k+7)/2} (1+1/ε)^{k+7} (δ² + e^{-2πY} + e^{-2π/(Nε)})`, with the Sobolev constant
`C_sob` of `sobC` and a constant `C₁` that depends on `k`, `N` and `g` only. -/
theorem boundary_trace_polynomial (hk : 0 ≤ k) (hN : 0 < N) {ν : SL(2, ℤ) → ℂ}
    (h : IsCuspForm (2 - k) ν (CongruenceSubgroup.Gamma0 N) g) (hνT : ν ModularGroup.T = 1)
    (hνL : ν (lowerN N) = 1) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ ε Y : ℝ, 0 < ε → ε < Y → ∀ (δ : ℝ) (M : ℕ) (r : ℕ → ℝ),
      IsMesh M r ε Y δ →
      ‖shadowResidual k g M r Y‖ ≤ sobC k ε Y * √(normSq k ε Y (shadowResidual k g M r) +
        energy k ε Y (shadowResidual k g M r)) ∧
      sobC k ε Y * √(normSq k ε Y (shadowResidual k g M r) +
        energy k ε Y (shadowResidual k g M r)) ≤ sobC k ε Y *
          (C₁ * (1 + Y) ^ ((k + 7) / 2) * (1 + 1 / ε) ^ (k + 7) * errScale N ε Y δ) := by
  obtain ⟨C, b, C₀, hC, hd, hb, hC₀, h1⟩ := graph_norm_residual_polynomial hk hN h hνT hνL
  refine ⟨√C₀, Real.sqrt_nonneg _, fun ε Y hε hY δ M r hr => ?_⟩
  obtain ⟨hB, hK, -⟩ := h1 ε Y hε hY
  obtain ⟨h2, h3⟩ := boundary_trace_explicit hk hN hb.holo hC hd hε hY hB hr
  refine ⟨h2, h3.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ?_ (errScale_pos N ε Y δ).le) (sobC_nonneg hY))⟩
  have hY1 : 0 < 1 + Y := by linarith only [hε, hY]
  have hε1 : 0 < 1 + 1 / ε := by positivity
  have e1 : ((1 + Y) ^ ((k + 7) / 2)) ^ 2 = (1 + Y) ^ (k + 7) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY1.le]
    congr 1
    push_cast
    ring
  have e2 : ((1 + 1 / ε) ^ (k + 7)) ^ 2 = (1 + 1 / ε) ^ (2 * k + 14) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε1.le]
    congr 1
    push_cast
    ring
  refine Real.sqrt_le_iff.2 ⟨by positivity, hK.trans (le_of_eq ?_)⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt hC₀, e1, e2]

end ContextShadow
