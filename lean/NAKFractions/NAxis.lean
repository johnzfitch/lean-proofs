/-
"Polynomial-Coefficient Continued Fractions of the NAK Trinity", Theorem 4.2 (N-axis Whittaker
continued fraction) on the plane cut along `(-∞, 0]`.

* `N_fraction`: the Jacobi fraction with `d_m = z + 2m + 2 - 2κ` and `β_m = (m + 1/2 - κ)² + ξ²`
  converges to `W_{κ-1,iξ}(z)/W_{κ,iξ}(z)`, and to `∞` at the zeros of `W_{κ,iξ}`.
* `N_sfraction`: the fraction with coefficients `a/z, (b+1)/z, (a+1)/z, (b+2)/z, …` converges to
  `z^{1/2} W_{κ-1/2,iξ-1/2}(z)/W_{κ,iξ}(z)`.
* `odd_part`: the odd convergents of the second fraction are `1 - a` times those of the first.

The paper takes the convergence of the second fraction from DLMF 13.5.3 and derives the first from
it. Here the first is proved in `JCutPlane.lean`, and the second follows: its odd convergents come
from the Jacobi fraction with parameters `(a, b)` and its even ones from the one with `(a, b+1)`.
The convergents are the quotients `num/den` of the three-term recurrences.
-/
import NAKFractions.JCutPlane
import NAKFractions.Whittaker

namespace NAKFractions

open Filter Topology Complex

/-! ### Projective limits -/

/-- `(A_n : B_n)` converges to `(P : Q)`. -/
def ProjLim (A B : ℕ → ℂ) (P Q : ℂ) : Prop :=
  ∃ c : ℕ → ℂ, (∀ᶠ n in atTop, c n ≠ 0) ∧
    Tendsto (fun n => A n / c n) atTop (𝓝 P) ∧ Tendsto (fun n => B n / c n) atTop (𝓝 Q)

lemma ProjLim.quot {A B : ℕ → ℂ} {P Q : ℂ} (h : ProjLim A B P Q) (hQ : Q ≠ 0) :
    (∀ᶠ n in atTop, B n ≠ 0) ∧ Tendsto (fun n => A n / B n) atTop (𝓝 (P / Q)) := by
  obtain ⟨c, h1, h2, h3⟩ := h
  refine ⟨?_, ?_⟩
  · filter_upwards [h3.eventually_ne hQ] with n hn h0
    exact hn (by rw [h0, zero_div])
  · refine (h2.div h3 hQ).congr' ?_
    filter_upwards [h1] with n hn
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hn]

lemma ProjLim.symm {A B : ℕ → ℂ} {P Q : ℂ} (h : ProjLim A B P Q) : ProjLim B A Q P := by
  obtain ⟨c, h1, h2, h3⟩ := h
  exact ⟨c, h1, h3, h2⟩

lemma eventually_of_odd_even {P : ℕ → Prop} (h1 : ∀ᶠ m in atTop, P (2 * m + 1))
    (h2 : ∀ᶠ m in atTop, P (2 * m + 2)) : ∀ᶠ n in atTop, P n := by
  obtain ⟨N₁, h1⟩ := eventually_atTop.1 h1
  obtain ⟨N₂, h2⟩ := eventually_atTop.1 h2
  filter_upwards [eventually_ge_atTop (2 * (N₁ + N₂) + 2)] with n hn
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have := h2 (m - 1) (by omega)
    rwa [show 2 * (m - 1) + 2 = 2 * m by omega] at this
  · exact h1 m (by omega)

/-- Limits along the odd and the even indices. -/
lemma quot_of_odd_even {A B : ℕ → ℂ} {P Q : ℂ}
    (h1 : ProjLim (fun m => A (2 * m + 1)) (fun m => B (2 * m + 1)) P Q)
    (h2 : ProjLim (fun m => A (2 * m + 2)) (fun m => B (2 * m + 2)) P Q) (hQ : Q ≠ 0) :
    (∀ᶠ n in atTop, B n ≠ 0) ∧ Tendsto (fun n => A n / B n) atTop (𝓝 (P / Q)) := by
  obtain ⟨a1, a2⟩ := h1.quot hQ
  obtain ⟨b1, b2⟩ := h2.quot hQ
  refine ⟨eventually_of_odd_even a1 b1, ?_⟩
  intro s hs
  exact eventually_of_odd_even (a2 hs) (b2 hs)

/-! ### The fraction with linear coefficients -/

/-- The coefficients `a/z, (b+1)/z, (a+1)/z, (b+2)/z, …` of the fraction in equation (28). -/
noncomputable def sc (a b z : ℂ) (n : ℕ) : ℂ :=
  if n % 2 = 0 then (a + (n / 2 : ℕ)) / z else (b + (n / 2 : ℕ) + 1) / z

lemma sc_even (a b z : ℂ) (m : ℕ) : sc a b z (2 * m) = (a + m) / z := by
  rw [sc, ite_eq_left (by omega), show 2 * m / 2 = m by omega]

lemma sc_odd (a b z : ℂ) (m : ℕ) : sc a b z (2 * m + 1) = (b + m + 1) / z := by
  rw [sc, ite_eq_right (by omega), show (2 * m + 1) / 2 = m by omega]

/-- Numerators of `1/(1 + (a/z)/(1 + ((b+1)/z)/(1 + ⋯)))`. -/
noncomputable def sA (a b z : ℂ) (n : ℕ) : ℂ := num (fun _ => 1) (sc a b z) n

/-- Denominators of `1/(1 + (a/z)/(1 + ((b+1)/z)/(1 + ⋯)))`. -/
noncomputable def sB (a b z : ℂ) (n : ℕ) : ℂ := den (fun _ => 1) (sc a b z) n

/-- Contraction of `y_{n+2} = y_{n+1} + c_n y_n` to every other index. -/
lemma contract {c y : ℕ → ℂ} (h : ∀ n, y (n + 2) = y (n + 1) + c n * y n) (n : ℕ) :
    y (n + 4) = (1 + c (n + 1) + c (n + 2)) * y (n + 2) - c n * c (n + 1) * y n := by
  have h1 := h n
  have h2 := h (n + 1)
  have h3 := h (n + 2)
  rw [show n + 1 + 2 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring] at h2
  rw [show n + 2 + 2 = n + 4 by ring, show n + 2 + 1 = n + 3 by ring] at h3
  linear_combination h3 + h2 - c (n + 1) * h1

section Contraction

variable {a b z : ℂ} (hz : z ≠ 0) {y : ℕ → ℂ}
  (hy : ∀ n, y (n + 2) = y (n + 1) + sc a b z n * y n)
include hz hy

lemma contract_odd (m : ℕ) : z ^ (m + 2) * y (2 * (m + 2) + 1) =
    jd a b z (m + 1) * (z ^ (m + 1) * y (2 * (m + 1) + 1)) +
      jg a b m * (z ^ m * y (2 * m + 1)) := by
  have h := contract hy (2 * m + 1)
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring,
    sc_even, sc_odd, sc_odd] at h
  rw [show 2 * (m + 2) + 1 = 2 * m + 1 + 4 by ring, h, jd, jg]
  push_cast
  field_simp
  ring

lemma contract_even (m : ℕ) : z ^ (m + 2) * y (2 * (m + 2) + 2) =
    jd a (b + 1) z (m + 1) * (z ^ (m + 1) * y (2 * (m + 1) + 2)) +
      jg a (b + 1) m * (z ^ m * y (2 * m + 2)) := by
  have h := contract hy (2 * m + 2)
  rw [show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring,
    show 2 * m + 2 + 2 = 2 * (m + 1 + 1) by ring, show 2 * m + 2 = 2 * (m + 1) by ring,
    sc_even, sc_odd, sc_even] at h
  rw [show 2 * (m + 2) + 2 = 2 * (m + 1) + 4 by ring, h, jd, jg,
    show 2 * (m + 1) + 2 = 2 * (m + 1 + 1) by ring, show 2 * m + 2 = 2 * (m + 1) by ring]
  push_cast
  field_simp
  ring

end Contraction

/-- Two solutions of a three-term recurrence that agree at `0` and `1` are equal. -/
lemma rec_unique {x β u v : ℕ → ℂ} (hu : ∀ n, u (n + 2) = x (n + 1) * u (n + 1) + β n * u n)
    (hv : ∀ n, v (n + 2) = x (n + 1) * v (n + 1) + β n * v n) (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (n : ℕ) : u n = v n := by
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n h2 h3 => rw [hu, hv, h2, h3]

lemma sA_rec (a b z : ℂ) (n : ℕ) :
    sA a b z (n + 2) = sA a b z (n + 1) + sc a b z n * sA a b z n := by
  rw [sA, sA, sA, num_add_two, one_mul]

lemma sB_rec (a b z : ℂ) (n : ℕ) :
    sB a b z (n + 2) = sB a b z (n + 1) + sc a b z n * sB a b z n := by
  rw [sB, sB, sB, den_add_two, one_mul]

section OddEven

variable {a b z : ℂ} (hz : z ≠ 0)
include hz

lemma sB_odd (m : ℕ) : z ^ m * sB a b z (2 * m + 1) = jB a b z m := by
  refine rec_unique (u := fun m => z ^ m * sB a b z (2 * m + 1))
    (contract_odd hz (sB_rec a b z)) (jB_rec a b z) ?_ ?_ m
  · simp [sB, jB]
  · have h0 := sc_even a b z 0
    have h1 := sc_odd a b z 0
    simp only [mul_zero, Nat.cast_zero, add_zero, zero_add] at h0 h1
    simp only [sB, jB, den_add_two, den_one, den_zero, h0, h1, jd, Nat.cast_zero, mul_one,
      zero_add]
    field_simp
    ring

lemma sA_odd (m : ℕ) : z ^ m * sA a b z (2 * m + 1) = jB a b z m - a * jA a b z m := by
  refine rec_unique (u := fun m => z ^ m * sA a b z (2 * m + 1))
    (contract_odd hz (sA_rec a b z)) (v := fun m => jB a b z m - a * jA a b z m)
    (fun n => ?_) ?_ ?_ m
  · simp only [jA_rec, jB_rec]; ring
  · simp [sA, jB, jA]
  · have h0 := sc_even a b z 0
    have h1 := sc_odd a b z 0
    simp only [mul_zero, Nat.cast_zero, add_zero, zero_add] at h0 h1
    simp only [sA, jB, jA, num_add_two, num_one, num_zero, den_one, h0, h1, jd, Nat.cast_zero,
      mul_one, zero_add]
    field_simp
    ring

lemma sA_even (m : ℕ) : z ^ m * sA a b z (2 * m + 2) = jB a (b + 1) z m := by
  refine rec_unique (u := fun m => z ^ m * sA a b z (2 * m + 2))
    (contract_even hz (sA_rec a b z)) (jB_rec a (b + 1) z) ?_ ?_ m
  · simp [sA, jB, num_add_two]
  · have h0 := sc_even a b z 0
    have h1 := sc_odd a b z 0
    have h2 := sc_even a b z 1
    simp only [mul_zero, mul_one, Nat.cast_zero, Nat.cast_one, add_zero, zero_add] at h0 h1 h2
    simp only [sA, jB, num_add_two, num_one, num_zero, den_one, h0, h1, h2, jd, Nat.cast_zero,
      mul_one, zero_add]
    field_simp
    ring

lemma sB_even (m : ℕ) : z ^ m * sB a b z (2 * m + 2) =
    jB a (b + 1) z m + a / z * (jB a (b + 1) z m - (b + 1) * jA a (b + 1) z m) := by
  refine rec_unique (u := fun m => z ^ m * sB a b z (2 * m + 2))
    (contract_even hz (sB_rec a b z)) (v := fun m =>
    jB a (b + 1) z m + a / z * (jB a (b + 1) z m - (b + 1) * jA a (b + 1) z m))
    (fun n => ?_) ?_ ?_ m
  · simp only [jA_rec, jB_rec]; ring
  · have h0 := sc_even a b z 0
    simp only [mul_zero, Nat.cast_zero, add_zero] at h0
    simp [sB, jB, jA, den_add_two, h0]
  · have h0 := sc_even a b z 0
    have h1 := sc_odd a b z 0
    have h2 := sc_even a b z 1
    simp only [mul_zero, mul_one, Nat.cast_zero, Nat.cast_one, add_zero, zero_add] at h0 h1 h2
    simp only [sB, jB, jA, num_one, den_add_two, den_one, den_zero, h0, h1, h2, jd, Nat.cast_zero,
      mul_one, zero_add]
    field_simp
    ring

/-- **Theorem 4.2, Step 2** (odd part): the odd convergents of the fraction with coefficients
`a/z, (b+1)/z, (a+1)/z, …` are `1 - a A_m/B_m`, where `A_m/B_m` are the convergents of the Jacobi
fraction. -/
theorem odd_part {m : ℕ} (hB : jB a b z m ≠ 0) :
    sA a b z (2 * m + 1) / sB a b z (2 * m + 1) = 1 - a * (jA a b z m / jB a b z m) := by
  rw [← mul_div_mul_left _ _ (pow_ne_zero m hz), sA_odd hz, sB_odd hz, sub_div, div_self hB,
    mul_div_assoc]

end OddEven

/-- Projective convergence of the fraction with linear coefficients along the odd indices. -/
lemma projLim_odd {a b z : ℂ} (h : Adm a b) (hz : z ∈ slitPlane) :
    ProjLim (fun m => sA a b z (2 * m + 1)) (fun m => sB a b z (2 * m + 1))
      (z * kerV a (b + 1) z) (z * kerV a b z) := by
  have hz0 := slitPlane_ne_zero hz
  obtain ⟨c, h1, h2, h3⟩ := proj_slitPlane h hz (kerV_ne h.re b hz)
  refine ⟨fun m => c m / z ^ m, ?_, ?_, ?_⟩
  · filter_upwards [h1] with n hn using div_ne_zero hn (pow_ne_zero _ hz0)
  · have h4 := h3.sub (h2.const_mul a)
    have h5 : z * kerV a b z - a * kerV (a + 1) (b + 1) z = z * kerV a (b + 1) z := by
      rw [kerV_lower h.re b hz]; field_simp; ring
    rw [h5] at h4
    refine h4.congr fun m => ?_
    rw [div_div_eq_mul_div, mul_comm _ (z ^ m), sA_odd hz0]
    ring
  · refine h3.congr fun m => ?_
    rw [div_div_eq_mul_div, mul_comm _ (z ^ m), sB_odd hz0]

/-- Projective convergence of the fraction with linear coefficients along the even indices. -/
lemma projLim_even {a b z : ℂ} (h : Adm a (b + 1)) (hz : z ∈ slitPlane) :
    ProjLim (fun m => sA a b z (2 * m + 2)) (fun m => sB a b z (2 * m + 2))
      (z * kerV a (b + 1) z) (z * kerV a b z) := by
  have hz0 := slitPlane_ne_zero hz
  obtain ⟨c, h1, h2, h3⟩ := proj_slitPlane h hz (kerV_ne h.re (b + 1) hz)
  refine ⟨fun m => c m / z ^ m, ?_, ?_, ?_⟩
  · filter_upwards [h1] with n hn using div_ne_zero hn (pow_ne_zero _ hz0)
  · refine h3.congr fun m => ?_
    rw [div_div_eq_mul_div, mul_comm _ (z ^ m), sA_even hz0]
  · have h4 := h3.add ((h3.sub (h2.const_mul (b + 1))).const_mul (a / z))
    have h5 : z * kerV a (b + 1) z + a / z * (z * kerV a (b + 1) z -
        (b + 1) * kerV (a + 1) (b + 1 + 1) z) = z * kerV a b z := by
      have e1 := kerV_lower h.re b hz
      have e2 := kerV_raise h.re (b + 1) hz
      have e3 : kerV (a + 1) (b + 1) z =
        kerV a (b + 1) z - (b + 1) / z * kerV (a + 1) (b + 1 + 1) z := by rw [e2]; ring
      rw [e1, e3]
      field_simp
    rw [h5] at h4
    refine h4.congr fun m => ?_
    rw [div_div_eq_mul_div, mul_comm _ (z ^ m), sB_even hz0]
    ring

/-! ### Theorem 4.2 -/

/-- The partial denominators `z + 2 - 2κ, z + 4 - 2κ, …` in equation (26). -/
noncomputable def nD (κ : ℝ) (z : ℂ) (m : ℕ) : ℂ := z + 2 * (m + 1) - 2 * κ

/-- The coefficients `β_m = (m + 1/2 - κ)² + ξ²`, used for `m ≥ 1`. -/
noncomputable def nBeta (κ ξ : ℝ) (m : ℕ) : ℂ := (((m + 1 / 2 - κ) ^ 2 + ξ ^ 2 : ℝ) : ℂ)

/-- `a = 1/2 - κ + iξ`. -/
noncomputable def nA (κ ξ : ℝ) : ℂ := 1 / 2 - κ + I * ξ

/-- `b = 1/2 - κ - iξ`. -/
noncomputable def nB (κ ξ : ℝ) : ℂ := 1 / 2 - κ - I * ξ

lemma nB_eq_conj (κ ξ : ℝ) : nB κ ξ = (starRingEnd ℂ) (nA κ ξ) := by
  rw [nA, nB]
  apply Complex.ext <;> simp

lemma nA_re {κ : ℝ} (hκ : κ < 3 / 2) (ξ : ℝ) : -1 < (nA κ ξ).re := by
  have : (nA κ ξ).re = 1 / 2 - κ := by rw [nA]; simp
  rw [this]; linarith

lemma nD_eq (κ ξ : ℝ) (z : ℂ) (m : ℕ) : nD κ z m = jd (nA κ ξ) (nB κ ξ) z m := by
  rw [nD, jd, nA, nB]; ring

lemma nBeta_eq (κ ξ : ℝ) (m : ℕ) : -nBeta κ ξ (m + 1) = jg (nA κ ξ) (nB κ ξ) m := by
  rw [nBeta, jg, nA, nB]
  push_cast
  linear_combination -(ξ : ℂ) ^ 2 * I_sq

lemma num_nD (κ ξ : ℝ) (z : ℂ) (N : ℕ) :
    num (nD κ z) (fun m => -nBeta κ ξ (m + 1)) N = jA (nA κ ξ) (nB κ ξ) z N := by
  simp only [jA, funext (nD_eq κ ξ z), nBeta_eq]

lemma den_nD (κ ξ : ℝ) (z : ℂ) (N : ℕ) :
    den (nD κ z) (fun m => -nBeta κ ξ (m + 1)) N = jB (nA κ ξ) (nB κ ξ) z N := by
  simp only [jB, funext (nD_eq κ ξ z), nBeta_eq]

lemma whitW_nA (κ ξ : ℝ) (z : ℂ) :
    whitW κ (I * ξ) z = cexp (-z / 2) * z ^ (κ : ℂ) * kerV (nA κ ξ) (nB κ ξ) z := by
  rw [whitW, nA, nB, show 1 / 2 + I * (ξ : ℂ) - κ = 1 / 2 - κ + I * ξ by ring,
    show 1 / 2 - I * (ξ : ℂ) - κ = 1 / 2 - κ - I * ξ by ring]

lemma whitW_sub_one_nA (κ ξ : ℝ) {z : ℂ} (hz : z ∈ slitPlane) :
    whitW (κ - 1) (I * ξ) z =
      cexp (-z / 2) * z ^ (κ : ℂ) / z * kerV (nA κ ξ + 1) (nB κ ξ + 1) z := by
  rw [whitW_sub_one hz, nA, nB, show 1 / 2 + I * (ξ : ℂ) - κ = 1 / 2 - κ + I * ξ by ring,
    show 1 / 2 - I * (ξ : ℂ) - κ = 1 / 2 - κ - I * ξ by ring]

lemma whitW_half_nA (κ ξ : ℝ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ (1 / 2 : ℂ) * whitW (κ - 1 / 2) (I * ξ - 1 / 2) z =
      cexp (-z / 2) * z ^ (κ : ℂ) * kerV (nA κ ξ) (nB κ ξ + 1) z := by
  rw [whitW_half hz, nA, nB, show 1 / 2 + I * (ξ : ℂ) - κ = 1 / 2 - κ + I * ξ by ring,
    show 1 / 2 - I * (ξ : ℂ) - κ = 1 / 2 - κ - I * ξ by ring]

lemma ProjLim.scale {A B : ℕ → ℂ} {P Q l : ℂ} (h : ProjLim A B P Q) (hl : l ≠ 0) :
    ProjLim A B (l * P) (l * Q) := by
  obtain ⟨c, h1, h2, h3⟩ := h
  refine ⟨fun n => c n / l, h1.mono fun n hn => div_ne_zero hn hl, ?_, ?_⟩
  · refine (h2.const_mul l).congr fun n => ?_
    rw [div_div_eq_mul_div]; ring
  · refine (h3.const_mul l).congr fun n => ?_
    rw [div_div_eq_mul_div]; ring

/-- The convergents of the Jacobi fraction converge to `(W_{κ-1,iξ}(z) : W_{κ,iξ}(z))` on the
projective line. -/
lemma N_projLim {κ : ℝ} (hκ : κ < 3 / 2) (ξ : ℝ) {z : ℂ} (hz : z ∈ slitPlane) :
    ProjLim (num (nD κ z) fun m => -nBeta κ ξ (m + 1))
      (den (nD κ z) fun m => -nBeta κ ξ (m + 1)) (whitW (κ - 1) (I * ξ) z)
      (whitW κ (I * ξ) z) := by
  have hz0 := slitPlane_ne_zero hz
  have ha := nA_re hκ ξ
  have had : Adm (nA κ ξ) (nB κ ξ) := by rw [nB_eq_conj]; exact Adm.conj ha
  obtain ⟨c, h1, h2, h3⟩ := proj_slitPlane had hz (kerV_ne ha _ hz)
  have h4 : ProjLim (num (nD κ z) fun m => -nBeta κ ξ (m + 1))
      (den (nD κ z) fun m => -nBeta κ ξ (m + 1)) _ _ :=
    ⟨c, h1, by simpa only [num_nD] using h2, by simpa only [den_nD] using h3⟩
  have h5 := h4.scale (div_ne_zero (whit_factor_ne_zero hz (κ : ℂ)) hz0)
  convert! h5 using 1
  · exact whitW_sub_one_nA κ ξ hz
  · rw [whitW_nA]; field_simp

/-- **Theorem 4.2** (N-axis Whittaker continued fraction), equation (26), for real `κ < 3/2`,
`ξ ∈ ℝ` and every `z` with `|arg z| < π` that is not a zero of `W_{κ,iξ}`: the fraction
`1/(z + 2 - 2κ - β₁/(z + 4 - 2κ - β₂/(z + 6 - 2κ - ⋯)))` with `β_m = (m + 1/2 - κ)² + ξ²`
converges to `W_{κ-1,iξ}(z)/W_{κ,iξ}(z)`. The convergents are `A_N/B_N` with `A_N`, `B_N` from the
three-term recurrence, and `B_N ≠ 0` for all large `N`. -/
theorem N_fraction {κ : ℝ} (hκ : κ < 3 / 2) (ξ : ℝ) {z : ℂ} (hz : z ∈ slitPlane)
    (hW : whitW κ (I * ξ) z ≠ 0) :
    (∀ᶠ N in atTop, den (nD κ z) (fun m => -nBeta κ ξ (m + 1)) N ≠ 0) ∧
      Tendsto (fun N => num (nD κ z) (fun m => -nBeta κ ξ (m + 1)) N /
        den (nD κ z) (fun m => -nBeta κ ξ (m + 1)) N) atTop
        (𝓝 (whitW (κ - 1) (I * ξ) z / whitW κ (I * ξ) z)) :=
  (N_projLim hκ ξ hz).quot hW

/-- **Theorem 4.2**, equation (26) at the poles of the ratio: where `W_{κ,iξ}(z) = 0`, the
numerator `W_{κ-1,iξ}(z)` is not zero and the reciprocals of the convergents tend to `0`. -/
theorem N_fraction_pole {κ : ℝ} (hκ : κ < 3 / 2) (ξ : ℝ) {z : ℂ} (hz : z ∈ slitPlane)
    (hW : whitW κ (I * ξ) z = 0) :
    whitW (κ - 1) (I * ξ) z ≠ 0 ∧
      (∀ᶠ N in atTop, num (nD κ z) (fun m => -nBeta κ ξ (m + 1)) N ≠ 0) ∧
      Tendsto (fun N => den (nD κ z) (fun m => -nBeta κ ξ (m + 1)) N /
        num (nD κ z) (fun m => -nBeta κ ξ (m + 1)) N) atTop (𝓝 0) := by
  have h1 : -1 < (1 / 2 + I * (ξ : ℂ) - κ).re := by
    have := nA_re hκ ξ
    rwa [nA, show 1 / 2 - (κ : ℂ) + I * ξ = 1 / 2 + I * ξ - κ by ring] at this
  have h2 := (whitW_ne h1 hz).resolve_left (not_not.2 hW)
  have h3 := (N_projLim hκ ξ hz).symm.quot h2
  rw [hW, zero_div] at h3
  exact ⟨h2, h3⟩

/-- The convergents of the fraction with linear coefficients, along odd and even indices. -/
lemma N_projLim_linear {κ : ℝ} (hκ : κ < 3 / 2) (ξ : ℝ) {z : ℂ} (hz : z ∈ slitPlane) :
    ProjLim (fun m => num (fun _ => 1) (sc (nA κ ξ) (nB κ ξ) z) (2 * m + 1))
        (fun m => den (fun _ => 1) (sc (nA κ ξ) (nB κ ξ) z) (2 * m + 1))
        (z ^ (1 / 2 : ℂ) * whitW (κ - 1 / 2) (I * ξ - 1 / 2) z) (whitW κ (I * ξ) z) ∧
      ProjLim (fun m => num (fun _ => 1) (sc (nA κ ξ) (nB κ ξ) z) (2 * m + 2))
        (fun m => den (fun _ => 1) (sc (nA κ ξ) (nB κ ξ) z) (2 * m + 2))
        (z ^ (1 / 2 : ℂ) * whitW (κ - 1 / 2) (I * ξ - 1 / 2) z) (whitW κ (I * ξ) z) := by
  have hz0 := slitPlane_ne_zero hz
  have ha := nA_re hκ ξ
  have h1 : Adm (nA κ ξ) (nB κ ξ) := by rw [nB_eq_conj]; exact Adm.conj ha
  have h2 : Adm (nA κ ξ) (nB κ ξ + 1) := by rw [nB_eq_conj]; exact Adm.conj_add_one ha
  have hl : cexp (-z / 2) * z ^ (κ : ℂ) / z ≠ 0 :=
    div_ne_zero (whit_factor_ne_zero hz (κ : ℂ)) hz0
  have e1 : z ^ (1 / 2 : ℂ) * whitW (κ - 1 / 2) (I * ξ - 1 / 2) z =
      cexp (-z / 2) * z ^ (κ : ℂ) / z * (z * kerV (nA κ ξ) (nB κ ξ + 1) z) := by
    rw [whitW_half_nA κ ξ hz]; field_simp
  have e2 : whitW κ (I * ξ) z =
      cexp (-z / 2) * z ^ (κ : ℂ) / z * (z * kerV (nA κ ξ) (nB κ ξ) z) := by
    rw [whitW_nA]; field_simp
  rw [e1, e2]
  exact ⟨(projLim_odd h1 hz).scale hl, (projLim_even h2 hz).scale hl⟩

/-- **Theorem 4.2**, equation (28), for real `κ < 3/2`, `ξ ∈ ℝ` and every `z` with
`|arg z| < π` that is not a zero of `W_{κ,iξ}`: the fraction
`1/(1 + (a/z)/(1 + ((b+1)/z)/(1 + ((a+1)/z)/(1 + ((b+2)/z)/(1 + ⋯)))))` with `a = 1/2 - κ + iξ`,
`b = 1/2 - κ - iξ` converges to `z^{1/2} W_{κ-1/2,iξ-1/2}(z)/W_{κ,iξ}(z)`. -/
theorem N_sfraction {κ : ℝ} (hκ : κ < 3 / 2) (ξ : ℝ) {z : ℂ} (hz : z ∈ slitPlane)
    (hW : whitW κ (I * ξ) z ≠ 0) :
    (∀ᶠ N in atTop, den (fun _ => 1) (sc (nA κ ξ) (nB κ ξ) z) N ≠ 0) ∧
      Tendsto (fun N => num (fun _ => 1) (sc (nA κ ξ) (nB κ ξ) z) N /
        den (fun _ => 1) (sc (nA κ ξ) (nB κ ξ) z) N) atTop
        (𝓝 (z ^ (1 / 2 : ℂ) * whitW (κ - 1 / 2) (I * ξ - 1 / 2) z / whitW κ (I * ξ) z)) :=
  quot_of_odd_even (N_projLim_linear hκ ξ hz).1 (N_projLim_linear hκ ξ hz).2 hW

/-- **Theorem 4.2**, equation (28) at the poles of the ratio: where `W_{κ,iξ}(z) = 0`, the
numerator is not zero and the reciprocals of the convergents tend to `0`. -/
theorem N_sfraction_pole {κ : ℝ} (hκ : κ < 3 / 2) (ξ : ℝ) {z : ℂ} (hz : z ∈ slitPlane)
    (hW : whitW κ (I * ξ) z = 0) :
    z ^ (1 / 2 : ℂ) * whitW (κ - 1 / 2) (I * ξ - 1 / 2) z ≠ 0 ∧
      (∀ᶠ N in atTop, num (fun _ => 1) (sc (nA κ ξ) (nB κ ξ) z) N ≠ 0) ∧
      Tendsto (fun N => den (fun _ => 1) (sc (nA κ ξ) (nB κ ξ) z) N /
        num (fun _ => 1) (sc (nA κ ξ) (nB κ ξ) z) N) atTop (𝓝 0) := by
  have hz0 := slitPlane_ne_zero hz
  have ha := nA_re hκ ξ
  have hE := whit_factor_ne_zero hz (κ : ℂ)
  have h1 : kerV (nA κ ξ) (nB κ ξ) z = 0 := by
    rw [whitW_nA] at hW
    exact (mul_eq_zero.1 hW).resolve_left hE
  have h2 : z ^ (1 / 2 : ℂ) * whitW (κ - 1 / 2) (I * ξ - 1 / 2) z ≠ 0 := by
    rw [whitW_half_nA κ ξ hz]
    refine mul_ne_zero hE fun h0 => ?_
    have h3 := kerV_lower ha (nB κ ξ) hz
    have h4 := (kerV_ne ha (nB κ ξ) hz).resolve_left (not_not.2 h1)
    have h5 : nA κ ξ = 0 := by
      rw [h1, h0, zero_add] at h3
      have := (mul_eq_zero.1 h3.symm).resolve_right h4
      exact (div_eq_zero_iff.1 this).resolve_right hz0
    exact kerV_zero_ne (nB κ ξ) hz (h5 ▸ h1)
  have h3 := quot_of_odd_even (N_projLim_linear hκ ξ hz).1.symm
    (N_projLim_linear hκ ξ hz).2.symm h2
  rw [hW, zero_div] at h3
  exact ⟨h2, h3⟩

/-! ### Truncations off the real axis -/

/-- For `Im z ≠ 0` the function `W_{κ,iξ}` does not vanish, no inner denominator of a truncation is
zero, and the truncations of the fraction (26), evaluated as written, converge to
`W_{κ-1,iξ}(z)/W_{κ,iξ}(z)`. -/
theorem N_fraction_truncations {κ : ℝ} (hκ : κ < 3 / 2) (ξ : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    whitW κ (I * ξ) z ≠ 0 ∧ Tendsto (jfrac 1 (nD κ z) (nBeta κ ξ)) atTop
      (𝓝 (whitW (κ - 1) (I * ξ) z / whitW κ (I * ξ) z)) := by
  have hzs : z ∈ slitPlane := Or.inr hz
  have hz0 := slitPlane_ne_zero hzs
  have ha := nA_re hκ ξ
  have had : Adm (nA κ ξ) (nB κ ξ) := by rw [nB_eq_conj]; exact Adm.conj ha
  obtain ⟨σ, hσ, h1⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * z.im = |z.im| := by
    rcases abs_choice z.im with h1 | h1
    · exact ⟨1, Or.inl rfl, by rw [h1, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h1]; ring⟩
  have hη : 0 < |z.im| / 2 := by have := abs_pos.2 hz; linarith
  have hz1 : |z.im| / 2 < σ * z.im := by rw [h1]; linarith
  have hnear : NearPos (|z.im| / 2) fun n => -jg (nA κ ξ) (nB κ ξ) n := by
    intro n
    simp only [← nBeta_eq, neg_neg]
    have h2 : (‖nBeta κ ξ (n + 1)‖ : ℂ) = nBeta κ ξ (n + 1) := by
      rw [nBeta, norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h2, sub_self, norm_zero]
    positivity
  obtain ⟨F, hF⟩ := exists_limit had hη hσ hnear
  obtain ⟨h2, h3⟩ := hF z hz1
  have hV0 : kerV (nA κ ξ) (nB κ ξ) z ≠ 0 := by
    intro h0
    rcases kerV_ne ha (nB κ ξ) hzs with h4 | h4
    · exact h4 h0
    · rw [h0, mul_zero, mul_zero] at h3
      exact h4 h3.symm
  have hE := whit_factor_ne_zero hzs (κ : ℂ)
  have hW : whitW κ (I * ξ) z ≠ 0 := by rw [whitW_nA]; exact mul_ne_zero hE hV0
  refine ⟨hW, ?_⟩
  have h4 : whitW (κ - 1) (I * ξ) z / whitW κ (I * ξ) z = F z := by
    rw [whitW_sub_one_nA κ ξ hzs, whitW_nA, ← h3]
    clear hW
    generalize cexp (-z / 2) * z ^ (κ : ℂ) = E at *
    field_simp
  rw [h4]
  refine h2.congr fun N => ?_
  rw [jfrac_eq, one_mul, funext (nD_eq κ ξ z)]
  simp only [nBeta_eq]

/-! ### The two signs -/

/-- `κ = sgn(n) · 3/4`. -/
noncomputable def kap (n : ℤ) : ℝ := (n.sign : ℝ) * (3 / 4)

lemma kap_pos {n : ℤ} (hn : 0 < n) : kap n = 3 / 4 := by rw [kap, Int.sign_eq_one_of_pos hn]; simp

lemma kap_neg {n : ℤ} (hn : n < 0) : kap n = -(3 / 4) := by
  rw [kap, Int.sign_eq_neg_one_of_neg hn]; simp

lemma kap_lt (n : ℤ) : kap n < 3 / 2 := by
  rcases lt_trichotomy n 0 with h | h | h
  · rw [kap_neg h]; norm_num
  · rw [h, kap]; norm_num
  · rw [kap_pos h]; norm_num

/-- Equation (27): `β_m = (m - 1/4)² + ξ²` for `n > 0` and `β_m = (m + 5/4)² + ξ²` for
`n < 0`. -/
theorem nBeta_kap {n : ℤ} (hn : n ≠ 0) (ξ : ℝ) (m : ℕ) : nBeta (kap n) ξ m =
    if 0 < n then (((m - 1 / 4) ^ 2 + ξ ^ 2 : ℝ) : ℂ) else (((m + 5 / 4) ^ 2 + ξ ^ 2 : ℝ) : ℂ) := by
  split_ifs with h
  · rw [nBeta, kap_pos h]; congr 1; ring
  · rw [nBeta, kap_neg (lt_of_le_of_ne (not_lt.1 h) hn)]; congr 1; ring

/-- **Theorem 4.2** for the mode `n`, `κ = sgn(n) · 3/4`: both fractions converge at every `z` with
`|arg z| < π` that is not a zero of `W_{κ,iξ}`. -/
theorem N_axis_fractions (n : ℤ) (ξ : ℝ) {z : ℂ} (hz : z ≠ 0) (hz' : arg z ≠ Real.pi)
    (hW : whitW (kap n) (I * ξ) z ≠ 0) :
    ((∀ᶠ N in atTop, den (nD (kap n) z) (fun m => -nBeta (kap n) ξ (m + 1)) N ≠ 0) ∧
      Tendsto (fun N => num (nD (kap n) z) (fun m => -nBeta (kap n) ξ (m + 1)) N /
        den (nD (kap n) z) (fun m => -nBeta (kap n) ξ (m + 1)) N) atTop
        (𝓝 (whitW (kap n - 1) (I * ξ) z / whitW (kap n) (I * ξ) z))) ∧
    (∀ᶠ N in atTop, den (fun _ => 1) (sc (nA (kap n) ξ) (nB (kap n) ξ) z) N ≠ 0) ∧
      Tendsto (fun N => num (fun _ => 1) (sc (nA (kap n) ξ) (nB (kap n) ξ) z) N /
        den (fun _ => 1) (sc (nA (kap n) ξ) (nB (kap n) ξ) z) N) atTop
        (𝓝 (z ^ (1 / 2 : ℂ) * whitW (kap n - 1 / 2) (I * ξ - 1 / 2) z /
          whitW (kap n) (I * ξ) z)) := by
  have hzs : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨hz', hz⟩
  exact ⟨N_fraction (kap_lt n) ξ hzs hW, N_sfraction (kap_lt n) ξ hzs hW⟩

/-- **Theorem 4.2**, "it is the odd part": the convergent of index `2N + 1` of (28) is
`1 - a` times the convergent of index `N` of (26). -/
theorem N_odd_part (κ ξ : ℝ) {z : ℂ} (hz : z ≠ 0) {N : ℕ}
    (hB : den (nD κ z) (fun m => -nBeta κ ξ (m + 1)) N ≠ 0) :
    num (fun _ => 1) (sc (nA κ ξ) (nB κ ξ) z) (2 * N + 1) /
        den (fun _ => 1) (sc (nA κ ξ) (nB κ ξ) z) (2 * N + 1) =
      1 - nA κ ξ * (num (nD κ z) (fun m => -nBeta κ ξ (m + 1)) N /
        den (nD κ z) (fun m => -nBeta κ ξ (m + 1)) N) := by
  rw [den_nD] at hB ⊢
  rw [num_nD]
  exact odd_part hz hB

/-! ### Remark 4.1 -/

/-- **Remark 4.1**, the K-types: with `κ = sgn(n) k/2`, the ratio passes from `k = 3/2` to
`k = -1/2` for `n > 0`, and from `k = 3/2` to `k = 7/2` for `n < 0`. -/
theorem kap_types (n : ℤ) :
    (0 < n → kap n = n.sign * (3 / 2) / 2 ∧ kap n - 1 = n.sign * (-1 / 2) / 2) ∧
      (n < 0 → kap n = n.sign * (3 / 2) / 2 ∧ kap n - 1 = n.sign * (7 / 2) / 2) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [kap_pos h, Int.sign_eq_one_of_pos h]; norm_num
  · rw [kap_neg h, Int.sign_eq_neg_one_of_neg h]; norm_num

/-- **Remark 4.1**, "iterating the recurrence gives the same coefficients":
`W_{κ-m} = (z + 2m + 2 - 2κ) W_{κ-m-1} - β_{m+1} W_{κ-m-2}`. -/
theorem N_iterate {κ : ℝ} (hκ : κ < 3 / 2) (ξ : ℝ) {z : ℂ} (hz : z ∈ slitPlane) (m : ℕ) :
    whitW (κ - m) (I * ξ) z = nD κ z m * whitW (κ - m - 1) (I * ξ) z -
      nBeta κ ξ (m + 1) * whitW (κ - m - 2) (I * ξ) z := by
  have h1 : 0 < (1 / 2 + I * (ξ : ℂ) - (κ - m - 1)).re := by
    have : (1 / 2 + I * (ξ : ℂ) - (κ - m - 1)).re = 1 / 2 - (κ - m - 1) := by simp
    rw [this]
    linarith [m.cast_nonneg (α := ℝ)]
  have h2 := whitW_recurrence h1 hz
  rw [show (κ : ℂ) - m - 1 + 1 = κ - m by ring, show (κ : ℂ) - m - 1 - 1 = κ - m - 2 by ring] at h2
  rw [nD, nBeta]
  push_cast
  linear_combination h2 + ((ξ : ℂ) ^ 2 * whitW (κ - m - 2) (I * ξ) z) * I_sq

end NAKFractions
