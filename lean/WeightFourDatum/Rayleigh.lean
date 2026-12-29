/-
"The Weight-Four Datum", Lemmas 5.4, 6.1 and 6.2 and Remark 6.1: channel weights, the slaving
relation and the Rayleigh ratio `r(a, b; c) = 2 ‖D_{a,b} c‖² / (𝒜(a, b) ‖c‖²)`.

The bound `r ≤ 1` is `‖X c‖² ≤ ‖X‖² ‖c‖²` for `X` in `𝔣₄` (`norm_act_le`). The paper reads it off
the weights of `V`. Here it follows from `½ ‖X c‖² = ⟨D_{Xc,c}, X⟩`, the Cauchy-Schwarz inequality
and `𝒜(c, y) ≤ ½ ‖c‖² ‖y‖²`, which is seen on a diagonal `c`.
-/
import WeightFourDatum.Cyclic

namespace WeightFourDatum

noncomputable section

open Albert LinearMap
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Channel weights -/

/-- The weight `‖Π₂₆ t‖²`. -/
def w26 (t : T) : ℝ := ‖Pi26 t‖ ^ 2

/-- The weight `‖Π₂₇₃ t‖²`. -/
def w273 (t : T) : ℝ := ‖Pi273 t‖ ^ 2

/-- The weight `‖Π₁₀₅₃ t‖²`. -/
def w1053 (t : T) : ℝ := ‖Pi1053 t‖ ^ 2

lemma w26_eq (t : T) : w26 t = inner ℝ t (Pi26 t) := by
  rw [w26, ← real_inner_self_eq_norm_sq, projectors_symm.1, ← Module.End.mul_apply,
    projectors.1.eq]

lemma w273_eq (t : T) : w273 t = inner ℝ t (Pi273 t) := by
  rw [w273, ← real_inner_self_eq_norm_sq, projectors_symm.2.1, ← Module.End.mul_apply,
    projectors.2.1.eq]

lemma w1053_eq (t : T) : w1053 t = inner ℝ t (Pi1053 t) := by
  rw [w1053, ← real_inner_self_eq_norm_sq, projectors_symm.2.2, ← Module.End.mul_apply,
    projectors.2.2.1.eq]

/-- `M₀ = w₂₆ + w₂₇₃ + w₁₀₅₃`. -/
lemma w_sum (t : T) : w26 t + w273 t + w1053 t = ‖t‖ ^ 2 := by
  rw [w26_eq, w273_eq, w1053_eq, ← inner_add_right, ← inner_add_right, Pi_sum,
    real_inner_self_eq_norm_sq]

/-- `M₁ = -9 w₂₆ - 3 w₂₇₃ + w₁₀₅₃`. -/
lemma moment (t : T) : (inner ℝ t (cross t) : ℝ) = -9 * w26 t - 3 * w273 t + w1053 t := by
  have h : cross t = (-9 : ℝ) • Pi26 t - (3 : ℝ) • Pi273 t + Pi1053 t := by
    rw [Pi26_apply, Pi273_apply, Pi1053_apply]; module
  rw [w26_eq, w273_eq, w1053_eq, h, inner_add_right, inner_sub_right, inner_smul_right,
    inner_smul_right]

lemma w26_eq_q (t : T) : w26 t = ‖q t‖ ^ 2 / 12 := by
  rw [w26_eq, Pi26_eq, LinearMap.smul_apply, inner_smul_right, qq, LinearMap.comp_apply,
    LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  ring

/-- Lemma 5.4 on `ker q`: with `η = M₁/M₀`, the weights are `w₂₇₃/M₀ = (1 - η)/4` and
`w₁₀₅₃/M₀ = (3 + η)/4`. -/
theorem weights_ker {t : T} (ht : t ≠ 0) (hq : q t = 0) :
    w273 t / ‖t‖ ^ 2 = (1 - inner ℝ t (cross t) / ‖t‖ ^ 2) / 4 ∧
      w1053 t / ‖t‖ ^ 2 = (3 + inner ℝ t (cross t) / ‖t‖ ^ 2) / 4 := by
  have h0 : ‖t‖ ^ 2 ≠ 0 := by positivity
  have h1 := w_sum t
  have h2 := moment t
  have h3 : w26 t = 0 := by rw [w26_eq_q, hq, norm_zero]; norm_num
  rw [h3] at h1 h2
  constructor <;> field_simp <;> linarith

/-- Lemma 5.4: the weights of `Θ = 𝒪(a, b, c)`, when it is not zero. -/
theorem weights_Ob (a b c : V) (h : Ob a b c ≠ 0) :
    w273 (Ob a b c) / ‖Ob a b c‖ ^ 2 =
        (1 - inner ℝ (Ob a b c) (cross (Ob a b c)) / ‖Ob a b c‖ ^ 2) / 4 ∧
      w1053 (Ob a b c) / ‖Ob a b c‖ ^ 2 =
        (3 + inner ℝ (Ob a b c) (cross (Ob a b c)) / ‖Ob a b c‖ ^ 2) / 4 :=
  weights_ker h (q_Ob a b c)

/-- `M₀ = ‖𝒪(a, b, c)‖²` in terms of the `Dᵢ` and `vᵢ` with `𝒪 = ∑ᵢ Dᵢ ⊗ vᵢ`. -/
theorem norm_Ob_sq (a b c : V) : ‖Ob a b c‖ ^ 2 =
    inner ℝ (dd (a : Albert) b) (dd (a : Albert) b) * inner ℝ c c +
      inner ℝ (dd (b : Albert) c) (dd (b : Albert) c) * inner ℝ a a +
      inner ℝ (dd (c : Albert) a) (dd (c : Albert) a) * inner ℝ b b +
      2 * (inner ℝ (dd (a : Albert) b) (dd (b : Albert) c) * inner ℝ c a +
        inner ℝ (dd (b : Albert) c) (dd (c : Albert) a) * inner ℝ a b +
        inner ℝ (dd (c : Albert) a) (dd (a : Albert) b) * inner ℝ b c) := by
  rw [← real_inner_self_eq_norm_sq, Ob]
  simp only [inner_add_left, inner_add_right, TensorProduct.inner_tmul,
    real_inner_comm (dd (a : Albert) b) (dd (b : Albert) c),
    real_inner_comm (dd (b : Albert) c) (dd (c : Albert) a),
    real_inner_comm (dd (c : Albert) a) (dd (a : Albert) b), real_inner_comm a b,
    real_inner_comm b c, real_inner_comm c a]
  ring

/-- `M₁ = 2 ∑_{i<j} (⟨Dⱼ vᵢ, Dᵢ vⱼ⟩ - ⟨Dᵢ vᵢ, Dⱼ vⱼ⟩) = 2 ∑_{i<j} ⟨vᵢ, [Dᵢ, Dⱼ] vⱼ⟩`. -/
theorem moment_Ob (a b c : V) : (inner ℝ (Ob a b c) (cross (Ob a b c)) : ℝ) =
    2 * (inner ℝ (act (dd (b : Albert) c) c) (act (dd (a : Albert) b) a) -
          inner ℝ (act (dd (a : Albert) b) c) (act (dd (b : Albert) c) a) +
        (inner ℝ (act (dd (c : Albert) a) a) (act (dd (b : Albert) c) b) -
          inner ℝ (act (dd (b : Albert) c) a) (act (dd (c : Albert) a) b)) +
        (inner ℝ (act (dd (a : Albert) b) b) (act (dd (c : Albert) a) c) -
          inner ℝ (act (dd (c : Albert) a) b) (act (dd (a : Albert) b) c))) := by
  have h : ∀ (X Y : f4) (d u : V), (inner ℝ (cross (X ⊗ₜ[ℝ] d)) (Y ⊗ₜ[ℝ] u) : ℝ) =
      inner ℝ (act Y d) (act X u) - inner ℝ (act X d) (act Y u) := inner_cross
  rw [real_inner_comm, Ob]
  simp only [map_add, inner_add_left, inner_add_right, h]
  rw [real_inner_comm (act (dd (a : Albert) b) c) (act (dd (b : Albert) c) a),
    real_inner_comm (act (dd (b : Albert) c) c) (act (dd (a : Albert) b) a),
    real_inner_comm (act (dd (b : Albert) c) a) (act (dd (c : Albert) a) b),
    real_inner_comm (act (dd (c : Albert) a) a) (act (dd (b : Albert) c) b),
    real_inner_comm (act (dd (c : Albert) a) b) (act (dd (a : Albert) b) c),
    real_inner_comm (act (dd (a : Albert) b) b) (act (dd (c : Albert) a) c)]
  ring

/-! ### Lemma 6.1 -/

/-- Lemma 6.1, first part, for `X ⊗ c` with any `X` in `𝔣₄`: the first moment is zero. -/
theorem moment_tmul (X : f4) (c : V) :
    (inner ℝ (X ⊗ₜ[ℝ] c) (cross (X ⊗ₜ[ℝ] c)) : ℝ) = 0 := by
  rw [real_inner_comm, inner_cross, sub_self]

/-- Lemma 6.1: `w₁₀₅₃ = 9 w₂₆ + 3 w₂₇₃` for the pure tensor `D_{a,b} ⊗ c`. -/
theorem slaving (a b c : V) : w1053 (dd (a : Albert) b ⊗ₜ[ℝ] c) =
    9 * w26 (dd (a : Albert) b ⊗ₜ[ℝ] c) + 3 * w273 (dd (a : Albert) b ⊗ₜ[ℝ] c) := by
  have h := moment (dd (a : Albert) b ⊗ₜ[ℝ] c)
  rw [moment_tmul] at h
  linarith

/-! ### Lemma 6.2 -/

lemma curv_map {g : Albert →L[ℝ] Albert} (hg : IsAut g) (x y : Albert) :
    curv (g x) (g y) = curv x y := by
  simp only [curv, ← hg.map_mul, hg.inner_map]

lemma curv_diag (d : Fin 3 → ℝ) (y : Albert) :
    curv (diag d) y = 2⁻¹ * ∑ i, (d (i + 1) - d (i + 2)) ^ 2 * inner ℝ (y.o i) (y.o i) := by
  have h : (ev (dd (diag d) y) (diag d)).d = 0 := by
    funext i
    rw [ev_dd_apply, mul_comm y (diag d), diag_mul_diag, sub_d]
    simp only [mul_d, diag_o, diag_d, inner_zero_left, inner_zero_right, add_zero, Pi.mul_apply,
      Pi.zero_apply]
    ring
  have h1 : (inner ℝ y (ev (dd (diag d) y) (diag d)) : ℝ) = -curv (diag d) y := by
    rw [inner_ev, dd_swap (diag d) y, inner_neg_left, inner_dd_self]; ring
  rw [← neg_inj, ← h1, inner_def, h]
  simp only [dd_diag_apply, inner_smul_right, Pi.zero_apply, mul_zero, Finset.mul_sum,
    ← Finset.sum_neg_distrib, zero_add]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `𝒜(x, y) ≤ ½ ‖x‖² ‖y‖²`. -/
theorem curv_le (x y : Albert) : curv x y ≤ 2⁻¹ * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  obtain ⟨g, hg, d, hd⟩ := exists_diag x
  rw [← curv_map hg, ← hg.norm_map x, ← hg.norm_map y, hd, curv_diag]
  have h1 : ‖diag d‖ ^ 2 = ∑ i, d i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_def]; simp [pow_two]
  have h2 : ‖g y‖ ^ 2 = ∑ i, (g y).d i ^ 2 + 2 * ∑ i, inner ℝ ((g y).o i) ((g y).o i) := by
    rw [← real_inner_self_eq_norm_sq, inner_def, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [pow_two]
  have h3 : ∀ i, (d (i + 1) - d (i + 2)) ^ 2 ≤ 2 * ∑ j, d j ^ 2 := fun i => by
    rw [sum_three i]
    nlinarith [sq_nonneg (d (i + 1) + d (i + 2)), sq_nonneg (d i)]
  have h4 : ∑ i, (d (i + 1) - d (i + 2)) ^ 2 * (inner ℝ ((g y).o i) ((g y).o i) : ℝ) ≤
      ∑ i, 2 * (∑ j, d j ^ 2) * inner ℝ ((g y).o i) ((g y).o i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h3 i) real_inner_self_nonneg
  rw [← Finset.mul_sum] at h4
  have h5 : 0 ≤ (∑ j, d j ^ 2) * ∑ i, (g y).d i ^ 2 := by positivity
  rw [h1, h2]
  linarith

/-- `‖X c‖² ≤ ‖X‖² ‖c‖²` for `X` in `𝔣₄`, with the root form: the largest weight of `V` has the
length 1. -/
theorem norm_ev_le (X : f4) (c : Albert) : ‖ev X c‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖c‖ ^ 2 := by
  set y := ev X c
  have h1 : (inner ℝ (dd y c) X : ℝ) = 2⁻¹ * ‖y‖ ^ 2 := by
    rw [inner_dd, real_inner_self_eq_norm_sq]
  have h2 : ‖dd y c‖ ^ 2 ≤ 4⁻¹ * (‖y‖ ^ 2 * ‖c‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, inner_dd_self]
    linarith [curv_le y c]
  have h3 : (2⁻¹ * ‖y‖ ^ 2) ^ 2 ≤ ‖dd y c‖ ^ 2 * ‖X‖ ^ 2 := by
    rw [← h1, ← mul_pow]
    exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm _ _)) (real_inner_le_norm _ _)
  rcases (sq_nonneg ‖y‖).eq_or_lt with h | h
  · rw [← h]; positivity
  · have h4 : ‖y‖ ^ 2 * ‖y‖ ^ 2 ≤ ‖y‖ ^ 2 * (‖X‖ ^ 2 * ‖c‖ ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖X‖)]
    exact le_of_mul_le_mul_left h4 h

lemma norm_act_le (X : f4) (c : V) : ‖act X c‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖c‖ ^ 2 := by
  have h : ‖act X c‖ = ‖ev X c‖ := rfl
  have h1 : ‖c‖ = ‖(c : Albert)‖ := rfl
  rw [h, h1]
  exact norm_ev_le X c

/-- The Rayleigh ratio `r(a, b; c) = 2 ‖D_{a,b} c‖² / (𝒜(a, b) ‖c‖²)`. -/
def ray (a b c : V) : ℝ :=
  2 * ‖act (dd (a : Albert) b) c‖ ^ 2 / (curv a b * ‖c‖ ^ 2)

lemma ray_eq (a b c : V) : ray a b c =
    ‖act (dd (a : Albert) b) c‖ ^ 2 / ‖dd (a : Albert) b ⊗ₜ[ℝ] c‖ ^ 2 := by
  have h1 : curv a b = 2 * ‖dd (a : Albert) b‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_dd_self]; ring
  rw [ray, h1, TensorProduct.norm_tmul, mul_pow, mul_assoc, mul_div_mul_left _ _ two_ne_zero]

lemma rayleigh_aux {M n u v w r : ℝ} (h0 : 0 < M) (hn : 0 ≤ n) (hle : n ≤ M) (h1 : u = n / 12)
    (h2 : w = 9 * u + 3 * v) (h3 : u + v + w = M) (hr : r = n / M) :
    (0 ≤ r ∧ r ≤ 1) ∧ (u / M = r / 12 ∧ v / M = (6 - 5 * r) / 24 ∧ w / M = (6 + r) / 8) ∧
      1 / 24 ≤ v / M ∧ (v / M = 1 / 24 ↔ r = 1) := by
  have hn' : n = r * M := by rw [hr]; field_simp
  have hv : v = (6 - 5 * r) / 24 * M := by rw [hn'] at h1; linarith
  have hu : u = r / 12 * M := by rw [hn'] at h1; linarith
  have hw : w = (6 + r) / 8 * M := by linarith
  have h4 : v / M = (6 - 5 * r) / 24 := by rw [hv, mul_div_cancel_right₀ _ h0.ne']
  have h5 : 0 ≤ r := by rw [hr]; positivity
  have h6 : r ≤ 1 := by rw [hr]; exact (div_le_one h0).2 hle
  refine ⟨⟨h5, h6⟩, ⟨?_, h4, ?_⟩, ?_, ?_⟩
  · rw [hu, mul_div_cancel_right₀ _ h0.ne']
  · rw [hw, mul_div_cancel_right₀ _ h0.ne']
  · rw [h4]; linarith
  · rw [h4]; constructor <;> intro h <;> linarith

/-- Lemma 6.2: let `D_{a,b} ≠ 0` (equivalently `𝒜(a, b) ≠ 0`) and `c ≠ 0`. Then `0 ≤ r ≤ 1`, the
channel weights of `D_{a,b} ⊗ c` are `r/12`, `(6 - 5r)/24`, `(6 + r)/8` times `M₀`, and
`w₂₇₃/M₀ ≥ 1/24` with equality exactly for `r = 1`. -/
theorem rayleigh (a b c : V) (hab : curv a b ≠ 0) (hc : c ≠ 0) :
    (0 ≤ ray a b c ∧ ray a b c ≤ 1) ∧
      (w26 (dd (a : Albert) b ⊗ₜ[ℝ] c) / ‖dd (a : Albert) b ⊗ₜ[ℝ] c‖ ^ 2 = ray a b c / 12 ∧
        w273 (dd (a : Albert) b ⊗ₜ[ℝ] c) / ‖dd (a : Albert) b ⊗ₜ[ℝ] c‖ ^ 2 =
          (6 - 5 * ray a b c) / 24 ∧
        w1053 (dd (a : Albert) b ⊗ₜ[ℝ] c) / ‖dd (a : Albert) b ⊗ₜ[ℝ] c‖ ^ 2 =
          (6 + ray a b c) / 8) ∧
      1 / 24 ≤ w273 (dd (a : Albert) b ⊗ₜ[ℝ] c) / ‖dd (a : Albert) b ⊗ₜ[ℝ] c‖ ^ 2 ∧
      (w273 (dd (a : Albert) b ⊗ₜ[ℝ] c) / ‖dd (a : Albert) b ⊗ₜ[ℝ] c‖ ^ 2 = 1 / 24 ↔
        ray a b c = 1) := by
  have hD : dd (a : Albert) b ≠ 0 := fun h => hab (by
    have h1 := inner_dd_self (a : Albert) b
    rw [h, inner_zero_left] at h1
    linarith)
  have h0 : 0 < ‖dd (a : Albert) b ⊗ₜ[ℝ] c‖ ^ 2 := by
    rw [TensorProduct.norm_tmul]; positivity
  have h1 := w26_eq_q (dd (a : Albert) b ⊗ₜ[ℝ] c)
  rw [q_tmul] at h1
  have hle : ‖act (dd (a : Albert) b) c‖ ^ 2 ≤ ‖dd (a : Albert) b ⊗ₜ[ℝ] c‖ ^ 2 := by
    rw [TensorProduct.norm_tmul, mul_pow]
    exact norm_act_le _ c
  exact rayleigh_aux h0 (sq_nonneg _) hle h1 (slaving a b c) (w_sum _) (ray_eq a b c)

/-- `∑ᵢ ‖X eᵢ‖² = 6 ‖X‖²` over an orthonormal basis of `V`: the index of `V` is 6. -/
lemma sum_norm_act {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V) (X : f4) :
    ∑ i, ‖act X (e i)‖ ^ 2 = 6 * ‖X‖ ^ 2 := by
  let f := unitBasis Oct.stdBasis
  have h1 : ∀ i, ‖act X (e i)‖ ^ 2 = ∑ k, (inner ℝ (act X (f k)) (e i) : ℝ) ^ 2 := fun i => by
    rw [← real_inner_self_eq_norm_sq]
    change (inner ℝ (ev X (e i)) (ev X (e i)) : ℝ) = _
    rw [← sum_inner_mul_inner' f]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_act, ev_skew X (f k), real_inner_comm (f k)]
    ring
  have h2 : ∀ k, ∑ i, (inner ℝ (act X (f k)) (e i) : ℝ) ^ 2 = inner ℝ (ev X (f k)) (ev X (f k)) :=
    fun k => by
      simp only [pow_two, sum_inner_mul_inner']; rfl
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm, Finset.sum_congr rfl fun k _ => h2 k,
    ← real_inner_self_eq_norm_sq X, inner_f4_eq_sum f]
  ring

/-- Lemma 6.2, the mean: the average of `r(a, b; c)` over an orthonormal basis of `V` is `3/13`. -/
theorem ray_mean {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V) (a b : V)
    (hab : curv a b ≠ 0) : (∑ i, ray a b (e i)) / Fintype.card ι = 3 / 13 := by
  have h1 : curv a b = 2 * ‖dd (a : Albert) b‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_dd_self]; ring
  have h2 : Fintype.card ι = 26 := by
    rw [← finrank_V, Module.finrank_eq_card_basis e.toBasis]
  have h3 : ∀ i, ray a b (e i) = 2 / curv a b * ‖act (dd (a : Albert) b) (e i)‖ ^ 2 := fun i => by
    rw [ray, e.orthonormal.1 i]; ring
  rw [Finset.sum_congr rfl fun i _ => h3 i, ← Finset.mul_sum, sum_norm_act, h2, h1]
  rw [h1] at hab
  have h4 : ‖dd (a : Albert) b‖ ^ 2 ≠ 0 := fun h => hab (by rw [h, mul_zero])
  generalize ‖dd (a : Albert) b‖ ^ 2 = M at h4
  push_cast
  field_simp
  norm_num

/-! ### Remark 6.1 -/

/-- Remark 6.1, the second moment: with `M₂ = ⟨Θ, Δ² Θ⟩` for `Θ = D_{a,b} ⊗ c` one has
`ξ = M₂/M₀ = 3 + 5 r`, and `3 ≤ ξ ≤ 8`. -/
theorem second_moment (a b c : V) (hab : curv a b ≠ 0) (hc : c ≠ 0) :
    (inner ℝ (dd (a : Albert) b ⊗ₜ[ℝ] c) (cross (cross (dd (a : Albert) b ⊗ₜ[ℝ] c))) : ℝ) /
        ‖dd (a : Albert) b ⊗ₜ[ℝ] c‖ ^ 2 = 3 + 5 * ray a b c ∧
      3 ≤ 3 + 5 * ray a b c ∧ 3 + 5 * ray a b c ≤ 8 := by
  have hr := (rayleigh a b c hab hc).1
  refine ⟨?_, by linarith, by linarith⟩
  have hD : dd (a : Albert) b ≠ 0 := fun h => hab (by
    have h1 := inner_dd_self (a : Albert) b
    rw [h, inner_zero_left] at h1
    linarith)
  have h0 : ‖dd (a : Albert) b ⊗ₜ[ℝ] c‖ ^ 2 ≠ 0 := by
    rw [TensorProduct.norm_tmul]; positivity
  have h1 := moment_tmul (dd (a : Albert) b) c
  have h2 : (inner ℝ (dd (a : Albert) b ⊗ₜ[ℝ] c) (qq (dd (a : Albert) b ⊗ₜ[ℝ] c)) : ℝ) =
      ‖act (dd (a : Albert) b) c‖ ^ 2 := by
    rw [qq, LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
      q_tmul]
  rw [ray_eq]
  generalize dd (a : Albert) b ⊗ₜ[ℝ] c = t at *
  have h3 := congrArg (fun s => (inner ℝ t s : ℝ)) (LinearMap.congr_fun cross_quadratic t)
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, map_sub, inner_add_right, inner_sub_right, real_inner_smul_right, h1, h2,
    real_inner_self_eq_norm_sq] at h3
  rw [div_eq_iff h0, add_mul, mul_assoc, div_mul_cancel₀ _ h0]
  linarith

/-- Remark 6.1, the averages: over an orthonormal basis of `V` the channel weights of `D_{a,b} ⊗ c`
have the means `26/1352`, `273/1352`, `1053/1352`. -/
theorem weights_mean {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V) (a b : V)
    (hab : curv a b ≠ 0) :
    (∑ i, w26 (dd (a : Albert) b ⊗ₜ[ℝ] e i) / ‖dd (a : Albert) b ⊗ₜ[ℝ] e i‖ ^ 2) /
        Fintype.card ι = 26 / 1352 ∧
      (∑ i, w273 (dd (a : Albert) b ⊗ₜ[ℝ] e i) / ‖dd (a : Albert) b ⊗ₜ[ℝ] e i‖ ^ 2) /
        Fintype.card ι = 273 / 1352 ∧
      (∑ i, w1053 (dd (a : Albert) b ⊗ₜ[ℝ] e i) / ‖dd (a : Albert) b ⊗ₜ[ℝ] e i‖ ^ 2) /
        Fintype.card ι = 1053 / 1352 := by
  have h := ray_mean e a b hab
  have hn : (Fintype.card ι : ℝ) = 26 := by
    rw [← Module.finrank_eq_card_basis e.toBasis, finrank_V]; norm_num
  have hw := fun i => (rayleigh a b (e i) hab (e.orthonormal.ne_zero i)).2.1
  rw [hn] at h ⊢
  have h' : ∑ i, ray a b (e i) = 6 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun i _ => (hw i).1, ← Finset.sum_div, h']; norm_num
  · rw [Finset.sum_congr rfl fun i _ => (hw i).2.1, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.mul_sum, h', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
    norm_num
  · rw [Finset.sum_congr rfl fun i _ => (hw i).2.2, ← Finset.sum_div, Finset.sum_add_distrib, h',
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
    norm_num

end

end WeightFourDatum
