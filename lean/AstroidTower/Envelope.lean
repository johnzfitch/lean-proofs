/-
"The Astroid Tower", Sections 2 and 3: Lamé's envelope law (Theorem 2.1), its version in any number
of variables (the paragraph after it), the astroid as the first envelope (Corollary 2.2) and the
envelope orbit of the circle (Theorem 3.1).

The envelope of a family `G s q = 0` is the classical one: the points `q` at which `G` and `∂G/∂s`
vanish for some admissible parameter `s`. The proof is the paper's: the two conditions force the
split `(x/ξ)^m = ξ^n`, `(y/η)^m = η^n`. An extra statement, by Hölder's inequality, says that every
member of the family lies on one side of the envelope and touches it.
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace AstroidTower

open Finset Real

/-! ### Definitions -/

/-- The envelope of a one-parameter family of plane curves `G s q = 0`, `s ∈ I`: the points at which
`G` and its derivative in the parameter vanish for some `s ∈ I`. -/
def envelopeOf (G : ℝ → ℝ × ℝ → ℝ) (I : Set ℝ) : Set (ℝ × ℝ) :=
  {q | ∃ s ∈ I, G s q = 0 ∧ HasDerivAt (fun s => G s q) 0 s}

/-- The second semi-axis `η = (1 - ξ^n)^(1/n)`, from the budget `ξ^n + η^n = 1`. -/
noncomputable def axis (n ξ : ℝ) : ℝ := (1 - ξ ^ n) ^ (1 / n)

/-- `F(x, y, ξ) = (x/ξ)^m + (y/η)^m - 1` with `η = (1 - ξ^n)^(1/n)`. -/
noncomputable def F (m n ξ : ℝ) (q : ℝ × ℝ) : ℝ := (q.1 / ξ) ^ m + (q.2 / axis n ξ) ^ m - 1

/-- The open first quadrant. -/
def quadrant : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2}

/-- The Lamé curve `x^μ + y^μ = 1` in the open first quadrant. -/
def lameQuadrant (μ : ℝ) : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2 ∧ q.1 ^ μ + q.2 ^ μ = 1}

/-- The envelope, in the open first quadrant, of the family of Lamé curves of index `m` over the
budget `ξ^n + η^n = 1`, `ξ, η > 0`. -/
noncomputable def envelope (m n : ℝ) : Set (ℝ × ℝ) :=
  envelopeOf (F m n) (Set.Ioo 0 1) ∩ quadrant

/-! ### The budget -/

variable {m n μ ξ x y : ℝ}

lemma rpow_lt_one_of_mem (hn : 0 < n) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) : 0 < 1 - ξ ^ n :=
  sub_pos.2 (Real.rpow_lt_one hξ.1.le hξ.2 hn)

lemma axis_pos (hn : 0 < n) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) : 0 < axis n ξ :=
  Real.rpow_pos_of_pos (rpow_lt_one_of_mem hn hξ) _

lemma axis_rpow (hn : 0 < n) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) : axis n ξ ^ n = 1 - ξ ^ n := by
  rw [axis, ← Real.rpow_mul (rpow_lt_one_of_mem hn hξ).le, one_div_mul_cancel hn.ne', Real.rpow_one]

/-- The parameters of the family are exactly the pairs with `ξ, η > 0` and `ξ^n + η^n = 1`. -/
theorem budget_iff (hn : 0 < n) {ξ η : ℝ} :
    (0 < ξ ∧ 0 < η ∧ ξ ^ n + η ^ n = 1) ↔ ξ ∈ Set.Ioo (0 : ℝ) 1 ∧ η = axis n ξ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hη := Real.rpow_pos_of_pos h2 n
    have hξ : ξ ∈ Set.Ioo (0 : ℝ) 1 := ⟨h1, by
      by_contra h
      have := Real.one_le_rpow (not_lt.1 h) hn.le
      linarith⟩
    refine ⟨hξ, ?_⟩
    rw [axis, show 1 - ξ ^ n = η ^ n by linarith, ← Real.rpow_mul h2.le,
      mul_one_div_cancel hn.ne', Real.rpow_one]
  · rintro ⟨h1, rfl⟩
    exact ⟨h1.1, axis_pos hn h1, by rw [axis_rpow hn h1]; ring⟩

/-! ### The envelope conditions -/

/-- `∂F/∂ξ`, in the form that the paper differentiates to. -/
lemma hasDerivAt_F (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => F m n s (x, y)) (m * ξ ^ (n - 1) *
      (y ^ m * axis n ξ ^ (-m - n) - x ^ m * ξ ^ (-m - n))) ξ := by
  have h0 := hξ.1
  have hB := rpow_lt_one_of_mem hn hξ
  have e : (fun s => F m n s (x, y)) =ᶠ[nhds ξ]
      fun s => x ^ m * s ^ (-m) + y ^ m * (1 - s ^ n) ^ (-m / n) - 1 := by
    filter_upwards [isOpen_Ioo.mem_nhds hξ] with s hs
    have h1 := rpow_lt_one_of_mem hn hs
    simp only [F]
    rw [Real.div_rpow hx.le hs.1.le, Real.div_rpow hy.le (axis_pos hn hs).le, axis,
      ← Real.rpow_mul h1.le, Real.rpow_neg hs.1.le, neg_div, Real.rpow_neg h1.le,
      one_div_mul_eq_div]
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  have d1 := (Real.hasDerivAt_rpow_const (p := -m) (Or.inl h0.ne')).const_mul (x ^ m)
  have d2 := (((Real.hasDerivAt_rpow_const (p := n) (Or.inl h0.ne')).const_sub 1).rpow_const
    (p := -m / n) (Or.inl hB.ne')).const_mul (y ^ m)
  convert (d1.add d2).sub_const 1 using 1
  have e1 : ξ ^ (-m - 1) = ξ ^ (n - 1) * ξ ^ (-m - n) := by
    rw [← Real.rpow_add h0]; ring_nf
  have e2 : axis n ξ ^ (-m - n) = (1 - ξ ^ n) ^ (-m / n - 1) := by
    rw [axis, ← Real.rpow_mul hB.le]; congr 1; field_simp
  rw [e1, e2]
  field_simp
  ring

/-- The split in the proof of Theorem 2.1: the envelope conditions `F = 0`, `F_ξ = 0` hold if and
only if `(x/ξ)^m = ξ^n` and `(y/η)^m = η^n`. -/
theorem envelope_split (hm : 0 < m) (hn : 0 < n) (hx : 0 < x) (hy : 0 < y)
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    (F m n ξ (x, y) = 0 ∧ HasDerivAt (fun s => F m n s (x, y)) 0 ξ) ↔
      (x / ξ) ^ m = ξ ^ n ∧ (y / axis n ξ) ^ m = axis n ξ ^ n := by
  have h0 := hξ.1
  have hη := axis_pos hn hξ
  have hd := hasDerivAt_F (m := m) hn hx hy hξ
  have key : ∀ {z ζ : ℝ}, 0 < z → 0 < ζ → (z / ζ) ^ m = z ^ m * ζ ^ (-m - n) * ζ ^ n := by
    intro z ζ hz hζ
    rw [mul_assoc, ← Real.rpow_add hζ, Real.div_rpow hz.le hζ.le, div_eq_mul_inv,
      ← Real.rpow_neg hζ.le]
    ring_nf
  have hξn := Real.rpow_pos_of_pos h0 n
  have hηn := Real.rpow_pos_of_pos hη n
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := hd.unique h2
    have h4 : y ^ m * axis n ξ ^ (-m - n) = x ^ m * ξ ^ (-m - n) := by
      have : m * ξ ^ (n - 1) ≠ 0 := (mul_pos hm (Real.rpow_pos_of_pos h0 _)).ne'
      linarith [(mul_eq_zero.1 h3).resolve_left this]
    simp only [F] at h1
    rw [key hx h0, key hy hη, h4, axis_rpow hn hξ] at h1
    have h5 : x ^ m * ξ ^ (-m - n) = 1 := by linear_combination h1
    rw [key hx h0, key hy hη, h4, h5]
    simp
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simp only [F]
      rw [h1, h2, axis_rpow hn hξ]; ring
    · rw [key hx h0] at h1
      rw [key hy hη] at h2
      have h1' := mul_right_cancel₀ hξn.ne' (h1.trans (one_mul _).symm)
      have h2' := mul_right_cancel₀ hηn.ne' (h2.trans (one_mul _).symm)
      rw [h1', h2', sub_self, mul_zero] at hd
      exact hd

/-- Index composition for one coordinate: `(x/ξ)^m = ξ^n` says `x^μ = ξ^n`. -/
lemma split_iff (hm : 0 < m) (hn : 0 < n) (hμ : 1 / μ = 1 / m + 1 / n) (hx : 0 < x) (hξ : 0 < ξ) :
    (x / ξ) ^ m = ξ ^ n ↔ x ^ μ = ξ ^ n := by
  have hμ' : μ = m * n / (m + n) := by
    have h : μ = 1 / (1 / μ) := by rw [one_div_one_div]
    rw [h, hμ]; field_simp; ring
  have h1 : (x / ξ) ^ m = ξ ^ n ↔ x ^ m = ξ ^ (m + n) := by
    rw [Real.div_rpow hx.le hξ.le, div_eq_iff (Real.rpow_pos_of_pos hξ m).ne', Real.rpow_add hξ,
      mul_comm]
  have hs : 0 < m + n := by positivity
  rw [h1]
  constructor
  · intro h
    rw [hμ', mul_div_assoc, Real.rpow_mul hx.le, h, ← Real.rpow_mul hξ.le]
    congr 1; field_simp
  · intro h
    have : x ^ m = (x ^ μ) ^ ((m + n) / n) := by
      rw [← Real.rpow_mul hx.le, hμ']; congr 1; field_simp
    rw [this, h, ← Real.rpow_mul hξ.le]
    congr 1; field_simp

/-! ### Theorem 2.1 -/

/-- **Theorem 2.1** (Lamé's envelope law). For `m, n > 0` the envelope of the family
`(x/ξ)^m + (y/η)^m = 1`, `ξ^n + η^n = 1`, `ξ, η > 0`, is, in the open first quadrant, the Lamé curve
`x^μ + y^μ = 1` with `1/μ = 1/m + 1/n`. -/
theorem lame_envelope (hm : 0 < m) (hn : 0 < n) (hμ : 1 / μ = 1 / m + 1 / n) :
    envelope m n = lameQuadrant μ := by
  have hμ0 : 0 < μ := by
    have : 0 < 1 / μ := by rw [hμ]; positivity
    exact one_div_pos.1 this
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨ξ, hξ, h1, h2⟩, hx, hy⟩
    obtain ⟨h3, h4⟩ := (envelope_split hm hn hx hy hξ).1 ⟨h1, h2⟩
    refine ⟨hx, hy, ?_⟩
    simp only
    rw [(split_iff hm hn hμ hx hξ.1).1 h3, (split_iff hm hn hμ hy (axis_pos hn hξ)).1 h4,
      axis_rpow hn hξ]
    ring
  · rintro ⟨hx, hy, h⟩
    simp only at hx hy h
    have hyμ := Real.rpow_pos_of_pos hy μ
    have hxμ := Real.rpow_pos_of_pos hx μ
    have hξ0 : 0 < x ^ (μ / n) := Real.rpow_pos_of_pos hx _
    have e1 : (x ^ (μ / n)) ^ n = x ^ μ := by
      rw [← Real.rpow_mul hx.le, div_mul_cancel₀ _ hn.ne']
    have e2 : (y ^ (μ / n)) ^ n = y ^ μ := by
      rw [← Real.rpow_mul hy.le, div_mul_cancel₀ _ hn.ne']
    obtain ⟨hξ, hη⟩ := (budget_iff hn).1
      ⟨hξ0, Real.rpow_pos_of_pos hy (μ / n), by rw [e1, e2, h]⟩
    refine ⟨⟨x ^ (μ / n), hξ, (envelope_split hm hn hx hy hξ).2 ⟨?_, ?_⟩⟩, hx, hy⟩
    · exact (split_iff hm hn hμ hx hξ0).2 e1.symm
    · rw [split_iff hm hn hμ hy (axis_pos hn hξ), ← hη, e2]

/-- For `μ ≠ 0` the Lamé curve meets the diagonal at `x = y = 2^(-1/μ)`. -/
lemma diag_mem_lameQuadrant (hμ : μ ≠ 0) :
    ((2⁻¹ : ℝ) ^ (1 / μ), (2⁻¹ : ℝ) ^ (1 / μ)) ∈ lameQuadrant μ := by
  have h2 : (0 : ℝ) < 2⁻¹ := by norm_num
  have hx : 0 < (2⁻¹ : ℝ) ^ (1 / μ) := Real.rpow_pos_of_pos h2 _
  refine ⟨hx, hx, ?_⟩
  simp only
  rw [← Real.rpow_mul h2.le, one_div_mul_cancel hμ, Real.rpow_one]; norm_num

/-- For the index `0` the equation is `1 + 1 = 1`, so there is no point. -/
lemma lameQuadrant_zero : lameQuadrant 0 = ∅ := by
  ext q
  simp [lameQuadrant]

/-- The index of a Lamé curve in the first quadrant is determined by the curve. -/
theorem lameQuadrant_injective : Function.Injective lameQuadrant := by
  intro μ ν h
  rcases eq_or_ne μ 0 with rfl | hμ
  · by_contra hν
    have h1 := diag_mem_lameQuadrant (Ne.symm hν)
    rw [← h, lameQuadrant_zero] at h1
    exact h1
  have h2 : (0 : ℝ) < 2⁻¹ := by norm_num
  have e := diag_mem_lameQuadrant hμ
  rw [h] at e
  have hν : ν ≠ 0 := by
    rintro rfl
    rw [lameQuadrant_zero] at e
    exact e
  have h3 : ((2⁻¹ : ℝ) ^ (1 / μ)) ^ ν = 2⁻¹ ^ (1 : ℝ) := by
    have := e.2.2
    simp only at this
    rw [Real.rpow_one]; linarith
  rw [← Real.rpow_mul h2.le] at h3
  have h4 := (Real.rpow_right_inj h2 (by norm_num)).1 h3
  field_simp at h4
  exact h4.symm

/-! ### Corollary 2.2 -/

/-- **Corollary 2.2**. The envelope of the coaxial ellipses with constant sum of semi-axes is the
regular astroid `x^(2/3) + y^(2/3) = 1`. -/
theorem astroid_envelope : envelope 2 1 = lameQuadrant (2 / 3) :=
  lame_envelope two_pos one_pos (by norm_num)

/-! ### Theorem 3.1 -/

/-- **Theorem 3.1** (envelope orbit of the circle). Let `p 0 = 2` and let `p (k+1)` be the index of
the envelope of the `p k`-family over the linear budget `ξ + η = 1`. Then `1/p (k+1) = 1/p k + 1`
and `p k = 2/(2k+1)`. -/
theorem tower_orbit {p : ℕ → ℝ} (h0 : p 0 = 2)
    (h : ∀ k, envelope (p k) 1 = lameQuadrant (p (k + 1))) (k : ℕ) :
    1 / p (k + 1) = 1 / p k + 1 ∧ p k = 2 / (2 * k + 1) := by
  have step : ∀ k, 0 < p k → 1 / p (k + 1) = 1 / p k + 1 := by
    intro k hk
    have hμ : 1 / (1 / (1 / p k + 1)) = 1 / p k + 1 / 1 := by rw [one_div_one_div, div_one]
    have h1 := (h k).symm.trans (lame_envelope hk one_pos hμ)
    rw [lameQuadrant_injective h1, one_div_one_div]
  have main : ∀ k : ℕ, 0 < p k ∧ p k = 2 / (2 * k + 1) := by
    intro k
    induction k with
    | zero => rw [h0]; norm_num
    | succ k ih =>
      have h1 := step k ih.1
      have h2 : p (k + 1) = 2 / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
        rw [← one_div_one_div (p (k + 1)), h1, ih.2]
        push_cast; field_simp; ring
      exact ⟨by rw [h2]; positivity, h2⟩
  exact ⟨step k (main k).1, (main k).2⟩

/-- The index `p_k = 2/(2k+1)` of the tower. -/
noncomputable def p (k : ℕ) : ℝ := 2 / (2 * k + 1)

lemma p_pos (k : ℕ) : 0 < p k := by rw [p]; positivity

lemma one_div_p (k : ℕ) : 1 / p k = k + 1 / 2 := by rw [p]; field_simp

/-- The orbit of Theorem 3.1 exists: the numbers `2/(2k+1)` have the defining property. -/
theorem p_envelope (k : ℕ) : p 0 = 2 ∧ envelope (p k) 1 = lameQuadrant (p (k + 1)) :=
  ⟨by rw [p]; norm_num, lame_envelope (p_pos k) one_pos (by
    rw [one_div_p, one_div_p]; push_cast; ring)⟩

/-- The first indices of the tower, as listed in Theorem 3.1. -/
theorem p_values : p 0 = 2 ∧ p 1 = 2 / 3 ∧ p 2 = 2 / 5 ∧ p 3 = 2 / 7 ∧ p 4 = 2 / 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · rw [p]; norm_num

/-! ### Any number of variables -/

variable {ι : Type*} [Fintype ι]

/-- The envelope in several variables, with a Lagrange multiplier `c` for the budget `∑ ξ_i^n = 1`:
the points `x` with positive coordinates on a member `∑ (x_i/ξ_i)^m = 1` at whose parameter the
function `∑ (x_i/ξ_i)^m - c ∑ ξ_i^n` has derivative zero. -/
def envelopeN (ι : Type*) [Fintype ι] (m n : ℝ) : Set (ι → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∃ ξ : ι → ℝ, (∀ i, 0 < ξ i) ∧ ∑ i, ξ i ^ n = 1 ∧ ∑ i, (x i / ξ i) ^ m = 1 ∧
    ∃ c : ℝ, HasFDerivAt (fun ζ : ι → ℝ => ∑ i, (x i / ζ i) ^ m - c * ∑ i, ζ i ^ n)
      (0 : (ι → ℝ) →L[ℝ] ℝ) ξ}

lemma hasFDerivAt_lagrange {x ξ : ι → ℝ} (hx : ∀ i, 0 < x i) (hξ : ∀ i, 0 < ξ i) (c : ℝ) :
    HasFDerivAt (fun ζ : ι → ℝ => ∑ i, (x i / ζ i) ^ m - c * ∑ i, ζ i ^ n)
      (∑ i, (-(ξ i ^ (n - 1) * (m * (x i ^ m * ξ i ^ (-m - n)) + c * n))) •
        (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) ξ := by
  have e : (fun ζ : ι → ℝ => ∑ i, (x i / ζ i) ^ m - c * ∑ i, ζ i ^ n) =ᶠ[nhds ξ]
      fun ζ => ∑ i, (x i ^ m * ζ i ^ (-m) - c * ζ i ^ n) := by
    have : ∀ᶠ ζ : ι → ℝ in nhds ξ, ∀ i, 0 < ζ i :=
      Filter.eventually_all.2 fun i =>
        (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hξ i))
    filter_upwards [this] with ζ hζ
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Real.div_rpow (hx i).le (hζ i).le, Real.rpow_neg (hζ i).le, div_eq_mul_inv]
  refine HasFDerivAt.congr_of_eventuallyEq (HasFDerivAt.fun_sum fun i _ => ?_) e
  have d1 := (Real.hasDerivAt_rpow_const (p := -m) (Or.inl (hξ i).ne')).const_mul (x i ^ m)
  have d2 := (Real.hasDerivAt_rpow_const (p := n) (Or.inl (hξ i).ne')).const_mul c
  have d3 := (d1.sub d2).comp_hasFDerivAt ξ
    (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt
  refine d3.congr_fderiv ?_
  congr 1
  have e1 : ξ i ^ (-m - 1) = ξ i ^ (n - 1) * ξ i ^ (-m - n) := by
    rw [← Real.rpow_add (hξ i)]; ring_nf
  rw [e1]; ring

/-- The envelope law in any number of variables (the paragraph after Theorem 2.1): the envelope of
`∑ (x_i/ξ_i)^m = 1` over the budget `∑ ξ_i^n = 1` is `∑ x_i^μ = 1`, `1/μ = 1/m + 1/n`. -/
theorem lame_envelopeN (hm : 0 < m) (hn : 0 < n) (hμ : 1 / μ = 1 / m + 1 / n) :
    envelopeN ι m n = {x | (∀ i, 0 < x i) ∧ ∑ i, x i ^ μ = 1} := by
  classical
  have key : ∀ {z ζ : ℝ}, 0 < z → 0 < ζ → (z / ζ) ^ m = z ^ m * ζ ^ (-m - n) * ζ ^ n := by
    intro z ζ hz hζ
    rw [mul_assoc, ← Real.rpow_add hζ, Real.div_rpow hz.le hζ.le, div_eq_mul_inv,
      ← Real.rpow_neg hζ.le]
    ring_nf
  ext x
  constructor
  · rintro ⟨hx, ξ, hξ, h1, h2, c, h3⟩
    refine ⟨hx, ?_⟩
    have h4 := (hasFDerivAt_lagrange hx hξ c).unique h3
    have h5 : ∀ i, x i ^ m * ξ i ^ (-m - n) = -(c * n / m) := by
      intro i
      have h6 := congrArg (fun L : (ι → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) h4
      simp only [_root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, zero_apply,
        smul_eq_mul] at h6
      rw [sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
        (fun h => absurd (mem_univ i) h), Pi.single_eq_same, mul_one, neg_eq_zero] at h6
      have h7 := (mul_eq_zero.1 h6).resolve_left (Real.rpow_pos_of_pos (hξ i) _).ne'
      field_simp
      linarith
    have h6 : -(c * n / m) = 1 := by
      rw [← h2, sum_congr rfl fun i _ => key (hx i) (hξ i), sum_congr rfl fun i _ => by rw [h5 i],
        ← mul_sum, h1, mul_one]
    rw [← h1]
    refine sum_congr rfl fun i _ => (split_iff hm hn hμ (hx i) (hξ i)).1 ?_
    rw [key (hx i) (hξ i), h5 i, h6, one_mul]
  · rintro ⟨hx, h⟩
    have hξ : ∀ i, 0 < x i ^ (μ / n) := fun i => Real.rpow_pos_of_pos (hx i) _
    have e : ∀ i, (x i ^ (μ / n)) ^ n = x i ^ μ := fun i => by
      rw [← Real.rpow_mul (hx i).le, div_mul_cancel₀ _ hn.ne']
    have s : ∀ i, (x i / x i ^ (μ / n)) ^ m = (x i ^ (μ / n)) ^ n := fun i =>
      (split_iff hm hn hμ (hx i) (hξ i)).2 (e i).symm
    refine ⟨hx, fun i => x i ^ (μ / n), hξ, ?_, ?_, -(m / n), ?_⟩
    · simp only [e]; exact h
    · simp only [s, e]; exact h
    · refine (hasFDerivAt_lagrange hx hξ _).congr_fderiv ?_
      refine sum_eq_zero fun i _ => ?_
      have h1 := s i
      rw [key (hx i) (hξ i)] at h1
      have h2 := mul_right_cancel₀ (Real.rpow_pos_of_pos (hξ i) n).ne' (h1.trans (one_mul _).symm)
      rw [h2]
      have : m * 1 + -(m / n) * n = 0 := by field_simp; ring
      rw [this, mul_zero, neg_zero, zero_smul]

/-! ### The members of the family lie on one side of the envelope -/

/-- Hölder's inequality for the budget: at every admissible parameter,
`(∑ x_i^μ)^((m+n)/n) ≤ ∑ (x_i/ξ_i)^m`. -/
theorem holder_budget (hm : 0 < m) (hn : 0 < n) (hμ : 1 / μ = 1 / m + 1 / n) {x ξ : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hξ : ∀ i, 0 < ξ i) (hb : ∑ i, ξ i ^ n = 1) :
    (∑ i, x i ^ μ) ^ ((m + n) / n) ≤ ∑ i, (x i / ξ i) ^ m := by
  have hμ' : μ = m * n / (m + n) := by
    have h : μ = 1 / (1 / μ) := by rw [one_div_one_div]
    rw [h, hμ]; field_simp; ring
  have hs : 0 < m + n := by positivity
  have hpq : ((m + n) / n).HolderConjugate ((m + n) / m) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ hn]; linarith, ?_⟩
    field_simp; ring
  have h1 := Real.inner_le_Lp_mul_Lq_of_nonneg univ hpq (f := fun i => (x i / ξ i) ^ μ)
    (g := fun i => ξ i ^ μ) (fun i _ => Real.rpow_nonneg (div_nonneg (hx i) (hξ i).le) _)
    (fun i _ => Real.rpow_nonneg (hξ i).le _)
  have e1 : ∀ i, (x i / ξ i) ^ μ * ξ i ^ μ = x i ^ μ := fun i => by
    rw [← Real.mul_rpow (div_nonneg (hx i) (hξ i).le) (hξ i).le, div_mul_cancel₀ _ (hξ i).ne']
  have e2 : ∀ i, ((x i / ξ i) ^ μ) ^ ((m + n) / n) = (x i / ξ i) ^ m := fun i => by
    rw [← Real.rpow_mul (div_nonneg (hx i) (hξ i).le), hμ']; congr 1; field_simp
  have e3 : ∀ i, (ξ i ^ μ) ^ ((m + n) / m) = ξ i ^ n := fun i => by
    rw [← Real.rpow_mul (hξ i).le, hμ']; congr 1; field_simp
  simp only [e1, e2, e3, hb, Real.one_rpow, mul_one] at h1
  have h0 : 0 ≤ ∑ i, x i ^ μ := sum_nonneg fun i _ => Real.rpow_nonneg (hx i) _
  have h2 : 0 ≤ ∑ i, (x i / ξ i) ^ m :=
    sum_nonneg fun i _ => Real.rpow_nonneg (div_nonneg (hx i) (hξ i).le) _
  calc (∑ i, x i ^ μ) ^ ((m + n) / n)
      ≤ ((∑ i, (x i / ξ i) ^ m) ^ (1 / ((m + n) / n))) ^ ((m + n) / n) :=
        Real.rpow_le_rpow h0 h1 (by positivity)
    _ = ∑ i, (x i / ξ i) ^ m := by
        rw [← Real.rpow_mul h2, one_div_mul_cancel (by positivity), Real.rpow_one]

/-- The envelope is touched from one side: a point of any member of the family has
`∑ x_i^μ ≤ 1`. -/
theorem member_le_envelope (hm : 0 < m) (hn : 0 < n) (hμ : 1 / μ = 1 / m + 1 / n) {x ξ : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hξ : ∀ i, 0 < ξ i) (hb : ∑ i, ξ i ^ n = 1)
    (h : ∑ i, (x i / ξ i) ^ m = 1) : ∑ i, x i ^ μ ≤ 1 := by
  have h1 := holder_budget hm hn hμ hx hξ hb
  rw [h] at h1
  by_contra h2
  exact absurd h1 (not_le.2 (Real.one_lt_rpow (not_le.1 h2) (by positivity)))

/-- Every member of the family has exactly one point in common with the envelope: on the member with
the parameter `ξ` the only point with `∑ x_i^μ = 1` is `x_i = ξ_i^(n/μ)`. -/
theorem member_touches (hm : 0 < m) (hn : 0 < n) (hμ : 1 / μ = 1 / m + 1 / n) {ξ : ι → ℝ}
    (hξ : ∀ i, 0 < ξ i) (hb : ∑ i, ξ i ^ n = 1) :
    {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, (x i / ξ i) ^ m = 1 ∧ ∑ i, x i ^ μ = 1} =
      {fun i => ξ i ^ (n / μ)} := by
  have hμ' : μ = m * n / (m + n) := by
    have h : μ = 1 / (1 / μ) := by rw [one_div_one_div]
    rw [h, hμ]; field_simp; ring
  have hs : 0 < m + n := by positivity
  have hμ0 : 0 < μ := by rw [hμ']; positivity
  have e1 : ∀ i, ξ i ^ (n / μ) / ξ i = ξ i ^ (n / m) := fun i => by
    conv_lhs => rw [← Real.rpow_one (ξ i), ← Real.rpow_mul (hξ i).le, one_mul]
    rw [← Real.rpow_sub (hξ i)]
    congr 1; rw [hμ']; field_simp; ring
  rw [Set.eq_singleton_iff_unique_mem]
  refine ⟨⟨fun i => Real.rpow_nonneg (hξ i).le _, ?_, ?_⟩, ?_⟩
  · rw [← hb]
    refine sum_congr rfl fun i _ => ?_
    rw [e1, ← Real.rpow_mul (hξ i).le, div_mul_cancel₀ _ hm.ne']
  · rw [← hb]
    refine sum_congr rfl fun i _ => ?_
    rw [← Real.rpow_mul (hξ i).le, div_mul_cancel₀ _ hμ0.ne']
  rintro x ⟨hx, h1, h2⟩
  -- `x^μ = t^α u^β ≤ α t + β u` for `t = (x/ξ)^m`, `u = ξ^n`, with equality only for `t = u`
  set w : Fin 2 → ℝ := ![n / (m + n), m / (m + n)] with hw
  have hw0 : ∀ j ∈ (univ : Finset (Fin 2)), 0 < w j := by
    intro j _; fin_cases j
    · exact div_pos hn hs
    · exact div_pos hm hs
  have hw1 : ∑ j, w j = 1 := by simp [hw, Fin.sum_univ_two]; field_simp; ring
  have ht : ∀ i, 0 ≤ x i / ξ i := fun i => div_nonneg (hx i) (hξ i).le
  have hz : ∀ i, ∀ j ∈ (univ : Finset (Fin 2)),
      0 ≤ (![(x i / ξ i) ^ m, ξ i ^ n] : Fin 2 → ℝ) j := by
    intro i j _; fin_cases j
    · exact Real.rpow_nonneg (ht i) _
    · exact Real.rpow_nonneg (hξ i).le _
  have hprod : ∀ i, ∏ j, (![(x i / ξ i) ^ m, ξ i ^ n] : Fin 2 → ℝ) j ^ w j = x i ^ μ := by
    intro i
    rw [Fin.prod_univ_two]
    simp only [hw, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Real.rpow_mul (ht i), ← Real.rpow_mul (hξ i).le, ← mul_div_assoc, ← hμ', ← mul_div_assoc,
      mul_comm n m, ← hμ', ← Real.mul_rpow (ht i) (hξ i).le, div_mul_cancel₀ _ (hξ i).ne']
  have hsum : ∀ i, ∑ j, w j * (![(x i / ξ i) ^ m, ξ i ^ n] : Fin 2 → ℝ) j =
      n / (m + n) * (x i / ξ i) ^ m + m / (m + n) * ξ i ^ n := by
    intro i; rw [Fin.sum_univ_two]; simp [hw]
  have hle : ∀ i ∈ univ, x i ^ μ ≤ n / (m + n) * (x i / ξ i) ^ m + m / (m + n) * ξ i ^ n := by
    intro i _
    rw [← hprod, ← hsum]
    exact Real.geom_mean_le_arith_mean_weighted _ _ _ (fun j hj => (hw0 j hj).le) hw1 (hz i)
  have htot : ∑ i, x i ^ μ = ∑ i, (n / (m + n) * (x i / ξ i) ^ m + m / (m + n) * ξ i ^ n) := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, h1, h2, hb]; field_simp; ring
  have heq := (sum_eq_sum_iff_of_le hle).1 htot
  funext i
  have h3 := heq i (mem_univ i)
  rw [← hprod, ← hsum] at h3
  have h4 := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos _ _ _ hw0 hw1 (hz i)).1 h3
    0 (mem_univ _) 1 (mem_univ _)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h4
  have h5 : x i / ξ i = ξ i ^ (n / m) := by
    rw [← Real.rpow_one (x i / ξ i), ← mul_one_div_cancel hm.ne', Real.rpow_mul (ht i), h4,
      ← Real.rpow_mul (hξ i).le, mul_one_div]
  rw [← e1, div_left_inj' (hξ i).ne'] at h5
  exact h5

end AstroidTower
