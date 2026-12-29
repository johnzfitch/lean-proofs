/-
The program of `Program.lean` computes approximations of the moments of `Moments.lean` and lower
approximations of the binomial coefficients `c_l`.
-/
import KernelCertificates.Approx
import KernelCertificates.Moments

namespace KernelCertificates

open Finset

/-- The weight `k = p/q`. -/
noncomputable def Params.k (P : Params) : ℝ := (P.p : ℝ) / P.q

/-- The deformation parameter `α = an/ad`. -/
noncomputable def Params.α (P : Params) : ℝ := (P.an : ℝ) / P.ad

/-- The factor of the boundary term with the index `n`. -/
noncomputable def bdry (k α L : ℝ) (n : ℕ) : ℝ :=
  Real.cosh (L / 4) ^ (-(2 * k)) * (Real.exp (-(α * L / 2)) - (-1) ^ n * Real.exp (α * L / 2))

lemma bdry_add_two (k α L : ℝ) (n : ℕ) : bdry k α L (n + 2) = bdry k α L n := by
  rw [bdry, bdry, pow_add]; norm_num

/-- What the numbers `x`, `be`, `bo`, `W` of the parameters have to satisfy. -/
structure Params.Fits (P : Params) (L : ℝ) : Prop where
  pos : 0 < L
  p : 0 < P.p
  q : 0 < P.q
  ad : 0 < P.ad
  S : 0 < P.S
  hx : Near P.S (Real.tanh (L / 4)) P.x
  he : Near P.S (bdry P.k P.α L 0) P.be
  ho : Near P.S (bdry P.k P.α L 1) P.bo
  hW : L * Real.exp (P.α * L / 2) ≤ P.W

variable {P : Params} {L : ℝ}

lemma Params.Fits.k_pos (h : P.Fits L) : 0 < P.k := by
  have h1 : (0 : ℝ) < P.p := by exact_mod_cast h.p
  have h2 : (0 : ℝ) < P.q := by exact_mod_cast h.q
  exact div_pos h1 h2

lemma Params.Fits.α_nonneg (_ : P.Fits L) : 0 ≤ P.α := by rw [Params.α]; positivity

/-- The recursion for the moments, in the form used by the program. -/
lemma mom_rec' (k α L : ℝ) (n : ℕ) :
    (n + 1) * mom k α L n = 2 * α * mom k α L (n + 1) + (n + 1 + 2 * k) * mom k α L (n + 2) +
      2 * (Real.tanh (L / 4) ^ (n + 1) * bdry k α L (n + 1)) := by
  rw [mom_rec, momFun_boundary, bdry]

lemma abs_mul_le_of {c x r : ℝ} (hc : 0 ≤ c) (h : |x| ≤ r) : |c * x| ≤ c * r := by
  rw [abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left h hc

lemma nextMom_sound (h : P.Fits L) (n : ℕ) {A B b : Ball}
    (hA : Near P.S (mom P.k P.α L (n + 1)) A) (hB : Near P.S (mom P.k P.α L (n + 2)) B)
    (hb : Near P.S (Real.tanh (L / 4) ^ (n + 1) * bdry P.k P.α L (n + 1)) b) :
    Near P.S (mom P.k P.α L n) (nextMom P (n + 1) A B b) := by
  have hq : (0 : ℝ) < P.q := by exact_mod_cast h.q
  have ha : (0 : ℝ) < P.ad := by exact_mod_cast h.ad
  have hD : 0 < (n + 1) * P.ad * P.q := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) h.ad) h.q
  refine near_div hD ?_
  set t := Real.tanh (L / 4) ^ (n + 1) * bdry P.k P.α L (n + 1) with ht
  set M0 := mom P.k P.α L n
  set M1 := mom P.k P.α L (n + 1)
  set M2 := mom P.k P.α L (n + 2)
  have h1 : (n + 1) * M0 = 2 * P.α * M1 + (n + 1 + 2 * P.k) * M2 + 2 * t := mom_rec' _ _ _ n
  have h2 : ((n + 1) * P.ad * P.q) * M0 = 2 * P.an * P.q * M1 +
      ((n + 1) * P.q + 2 * P.p) * P.ad * M2 + 2 * P.ad * P.q * t := by
    have e : ((n + 1) * P.ad * P.q) * M0 = P.ad * P.q * ((n + 1) * M0) := by ring
    rw [e, h1, Params.α, Params.k]
    field_simp
  push_cast
  have e : ((n : ℝ) + 1) * P.ad * P.q * (P.S * M0) - (2 * P.an * P.q * A.mid +
      ((n + 1) * P.q + 2 * P.p) * P.ad * B.mid + 2 * P.ad * P.q * b.mid) =
      2 * P.an * P.q * (P.S * M1 - A.mid) + ((n + 1) * P.q + 2 * P.p) * P.ad * (P.S * M2 - B.mid) +
        2 * P.ad * P.q * (P.S * t - b.mid) := by
    linear_combination P.S * h2
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  have c1 : (0 : ℝ) ≤ 2 * P.an * P.q := by positivity
  have c2 : (0 : ℝ) ≤ ((n + 1) * P.q + 2 * P.p) * P.ad := by positivity
  have c3 : (0 : ℝ) ≤ 2 * P.ad * P.q := by positivity
  exact add_le_add_three (abs_mul_le_of c1 hA) (abs_mul_le_of c2 hB) (abs_mul_le_of c3 hb)

lemma tanh_quarter_nonneg (hL : 0 ≤ L) : 0 ≤ Real.tanh (L / 4) := by
  have := monotone_tanh_half (show 0 ≤ L / 2 by linarith)
  simp only [zero_div, Real.tanh_zero] at this
  rwa [show L / 2 / 2 = L / 4 by ring] at this

/-- The start of the recursion. -/
lemma mom_near_zero (h : P.Fits L) {s n : ℕ} (hn : s ≤ n) {pw : Ball}
    (hp : Near P.S (Real.tanh (L / 4) ^ s) pw) :
    Near P.S (mom P.k P.α L n) ⟨0, P.W * (pw.mid.natAbs + pw.rad)⟩ := by
  have h0 := tanh_quarter_nonneg h.pos.le
  have h1 : |mom P.k P.α L n| ≤ Real.tanh (L / 4) ^ n * P.W :=
    abs_mom_le h.k_pos.le h.pos.le (by rw [abs_of_nonneg h.α_nonneg]; exact h.hW) n
  have h2 : Real.tanh (L / 4) ^ n ≤ Real.tanh (L / 4) ^ s :=
    pow_le_pow_of_le_one h0 (Real.tanh_lt_one _).le hn
  have h3 : P.S * Real.tanh (L / 4) ^ s ≤ |(pw.mid : ℝ)| + pw.rad := by
    have := (abs_le.1 hp).2
    linarith [le_abs_self (pw.mid : ℝ)]
  have hS : (0 : ℝ) ≤ P.S := Nat.cast_nonneg _
  have hW : (0 : ℝ) ≤ P.W := Nat.cast_nonneg _
  rw [Near]
  push_cast [natAbs_real]
  rw [sub_zero, abs_mul, abs_of_nonneg hS]
  calc P.S * |mom P.k P.α L n| ≤ P.S * (Real.tanh (L / 4) ^ s * P.W) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 hW)) hS
    _ = P.W * (P.S * Real.tanh (L / 4) ^ s) := by ring
    _ ≤ _ := by gcongr

/-- **The list `moms` consists of approximations of the moments.** -/
lemma moms_sound (h : P.Fits L) : ∀ (n s : ℕ) {pw b b' : Ball},
    Near P.S (Real.tanh (L / 4) ^ s) pw → Near P.S (bdry P.k P.α L s) b →
    Near P.S (bdry P.k P.α L (s + 1)) b' →
    NearL P.S (fun i => mom P.k P.α L (s + i)) (moms P n s pw b b') ∧
      (moms P n s pw b b').length = n + 2
  | 0, s, pw, b, b', hp, _, _ => by
    refine ⟨⟨mom_near_zero h (by simp) hp, mom_near_zero h (by simp) hp, trivial⟩, rfl⟩
  | n + 1, s, pw, b, b', hp, hb, hb' => by
    have hp' : Near P.S (Real.tanh (L / 4) ^ (s + 1)) (pw.mulR P.S P.x) := by
      rw [pow_succ]; exact hp.mulR h.S h.hx
    obtain ⟨h1, h2⟩ := moms_sound h n (s + 1) hp' hb' (by rw [bdry_add_two]; exact hb)
    rw [moms]
    generalize moms P n (s + 1) (pw.mulR P.S P.x) b' b = l at h1 h2
    match l with
    | [] => simp at h2
    | [_] => simp at h2
    | A :: B :: l =>
      simp only
      refine ⟨⟨?_, ?_⟩, by simpa using h2⟩
      · exact nextMom_sound h s h1.1 h1.2.1 (hp'.mulR h.S hb')
      · convert h1 using 3 with i
        omega

/-- The numbers `coeffs` are nonnegative and at most `Sc c_l`. -/
lemma coeffs_sound (hq : 0 < P.q) : ∀ (n l c : ℕ), (c : ℝ) ≤ P.Sc * cf P.k l →
    (coeffs P n l c).length = n ∧ (∀ x ∈ coeffs P n l c, 0 ≤ x) ∧
      ∀ i < n, (((coeffs P n l c).getD i 0 : ℤ) : ℝ) ≤ P.Sc * cf P.k (l + i)
  | 0, _, _, _ => ⟨rfl, by simp [coeffs], by simp⟩
  | n + 1, l, c, hc => by
    have hq' : (0 : ℝ) < P.q := by exact_mod_cast hq
    have h1 : ((c * (P.p + l * P.q) / (P.q * (l + 1)) : ℕ) : ℝ) ≤ P.Sc * cf P.k (l + 1) := by
      refine Nat.cast_div_le.trans ?_
      push_cast
      rw [cf, Params.k, div_le_iff₀ (by positivity)]
      have e : P.Sc * (cf (P.p / P.q : ℝ) l * ((P.p / P.q : ℝ) + l) / (l + 1)) * (P.q * (l + 1)) =
          P.Sc * cf (P.p / P.q : ℝ) l * (P.p + l * P.q) := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    obtain ⟨h2, h3, h4⟩ := coeffs_sound hq n (l + 1) _ h1
    refine ⟨by rw [coeffs, List.length_cons, h2], ?_, ?_⟩
    · intro x hx
      rw [coeffs, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Int.natCast_nonneg _
      · exact h3 x hx
    · intro i hi
      cases i with
      | zero => simpa [coeffs] using hc
      | succ i =>
        have := h4 i (by omega)
        rw [show l + 1 + i = l + (i + 1) by ring] at this
        simpa [coeffs] using this

end KernelCertificates
