/-
"The Shadow Line", Definition 2.1: the model of complex hyperbolic space that the proof of Lemma 2.1
uses.

The points of `ℂHⁿ(-4)` are the complex lines in `ℂ^{1,n}` on which the hermitian form of signature
`(1,n)` is negative, given by vectors `z` with `form z z = -1`, that is by points of the
anti-de Sitter space `H_1^{2n+1}`. The distance is `cosh d = |form z w|`. The ideal points are the
null lines. Mathlib has no complex hyperbolic space; this file has the definitions and the facts
that are used later: the distance is well defined, a curve has at most one ideal endpoint in each
direction, and a curve with an ideal endpoint is not bounded.
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

namespace ShadowLine

open Complex ComplexConjugate Filter Topology

variable {n : ℕ}

/-! ### The hermitian form -/

/-- The hermitian form of signature `(1,n)` on `ℂ^{n+1}`, conjugate linear in the first
argument. -/
def form (z w : Fin (n + 1) → ℂ) : ℂ :=
  -(conj (z 0) * w 0) + ∑ i : Fin n, conj (z i.succ) * w i.succ

lemma form_add_left (x y z : Fin (n + 1) → ℂ) : form (x + y) z = form x z + form y z := by
  simp only [form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]; ring

lemma form_add_right (x y z : Fin (n + 1) → ℂ) : form x (y + z) = form x y + form x z := by
  simp only [form, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

lemma form_smul_left (c : ℂ) (x y : Fin (n + 1) → ℂ) : form (c • x) y = conj c * form x y := by
  simp only [form, Pi.smul_apply, smul_eq_mul, map_mul, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

lemma form_smul_right (c : ℂ) (x y : Fin (n + 1) → ℂ) : form x (c • y) = c * form x y := by
  simp only [form, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

lemma form_neg_right (x y : Fin (n + 1) → ℂ) : form x (-y) = -form x y := by
  rw [← neg_one_smul ℂ y, form_smul_right, neg_one_mul]

lemma form_sub_right (x y z : Fin (n + 1) → ℂ) : form x (y - z) = form x y - form x z := by
  rw [sub_eq_add_neg, form_add_right, form_neg_right, sub_eq_add_neg]

lemma form_conj (x y : Fin (n + 1) → ℂ) : conj (form x y) = form y x := by
  simp only [form, map_add, map_neg, map_mul, map_sum, conj_conj]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- `form x x = -|x₀|² + ∑ |xᵢ|²` is real. -/
lemma form_self (x : Fin (n + 1) → ℂ) :
    form x x = ((-‖x 0‖ ^ 2 + ∑ i : Fin n, ‖x i.succ‖ ^ 2 : ℝ) : ℂ) := by
  simp only [form, conj_mul']
  push_cast; ring

lemma form_self_im (x : Fin (n + 1) → ℂ) : (form x x).im = 0 := by
  rw [form_self, ofReal_im]

/-- The form is continuous. -/
lemma continuous_form : Continuous fun p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) =>
    form p.1 p.2 := by
  unfold form
  fun_prop

/-- The product rule for the form. -/
lemma hasDerivAt_form {x y : ℝ → Fin (n + 1) → ℂ} {x' y' : Fin (n + 1) → ℂ} {s : ℝ}
    (hx : HasDerivAt x x' s) (hy : HasDerivAt y y' s) :
    HasDerivAt (fun s => form (x s) (y s)) (form x' (y s) + form (x s) y') s := by
  have h1 := hasDerivAt_pi.1 hx
  have h2 := hasDerivAt_pi.1 hy
  have h3 : ∀ i, HasDerivAt (fun s => conj (x s i) * y s i)
      (conj (x' i) * y s i + conj (x s i) * y' i) s := fun i => (h1 i).star.mul (h2 i)
  refine ((h3 0).neg.add (HasDerivAt.fun_sum fun (i : Fin n) _ => h3 i.succ)).congr_deriv ?_
  simp only [form, Finset.sum_add_distrib]
  ring

/-- A vector that is orthogonal to a negative vector and null is zero. -/
lemma eq_zero_of_null {z p : Fin (n + 1) → ℂ} (hz : form z z = -1) (hzp : form z p = 0)
    (hp : form p p = 0) : p = 0 := by
  have h1 : (∑ i : Fin n, ‖z i.succ‖ ^ 2) = ‖z 0‖ ^ 2 - 1 := by
    rw [form_self] at hz
    have : (-‖z 0‖ ^ 2 + ∑ i : Fin n, ‖z i.succ‖ ^ 2 : ℝ) = -1 := by exact_mod_cast hz
    linarith
  have h2 : (∑ i : Fin n, ‖p i.succ‖ ^ 2) = ‖p 0‖ ^ 2 := by
    rw [form_self] at hp
    have : (-‖p 0‖ ^ 2 + ∑ i : Fin n, ‖p i.succ‖ ^ 2 : ℝ) = 0 := by exact_mod_cast hp
    linarith
  have h3 : ‖z 0‖ * ‖p 0‖ ≤ ∑ i : Fin n, ‖z i.succ‖ * ‖p i.succ‖ := by
    have h4 : conj (z 0) * p 0 = ∑ i : Fin n, conj (z i.succ) * p i.succ := by
      rw [form] at hzp
      linear_combination -hzp
    calc ‖z 0‖ * ‖p 0‖ = ‖conj (z 0) * p 0‖ := by rw [norm_mul, RCLike.norm_conj]
      _ ≤ ∑ i : Fin n, ‖conj (z i.succ) * p i.succ‖ := by rw [h4]; exact norm_sum_le _ _
      _ = _ := by simp only [norm_mul, RCLike.norm_conj]
  have h5 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => ‖z i.succ‖)
    fun i => ‖p i.succ‖
  rw [h1, h2] at h5
  have h6 : (‖z 0‖ * ‖p 0‖) ^ 2 ≤ (‖z 0‖ ^ 2 - 1) * ‖p 0‖ ^ 2 :=
    (pow_le_pow_left₀ (by positivity) h3 2).trans h5
  have h7 : ‖p 0‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  rw [h7, Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _] at h2
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using h7
  · simpa using h2 i (Finset.mem_univ i)

/-! ### Points, distance, ideal endpoints -/

/-- The distance in `ℂHⁿ(-4)` between the points given by two vectors with `form z z = -1`:
`cosh d = |form z w|`. -/
noncomputable def hdist (z w : Fin (n + 1) → ℂ) : ℝ := Real.arcosh ‖form z w‖

/-- The reversed Cauchy inequality: `|form z w| ≥ 1` for two vectors with `form z z = -1`. -/
lemma one_le_norm_form {z w : Fin (n + 1) → ℂ} (hz : form z z = -1) (hw : form w w = -1) :
    1 ≤ ‖form z w‖ := by
  have h : ∀ {x : Fin (n + 1) → ℂ}, form x x = -1 →
      (∑ i : Fin n, ‖x i.succ‖ ^ 2) = ‖x 0‖ ^ 2 - 1 := fun {x} hx => by
    rw [form_self] at hx
    have : (-‖x 0‖ ^ 2 + ∑ i : Fin n, ‖x i.succ‖ ^ 2 : ℝ) = -1 := by exact_mod_cast hx
    linarith
  set S := ∑ i : Fin n, conj (z i.succ) * w i.succ with hS
  have h1 : ‖S‖ ^ 2 ≤ (‖z 0‖ ^ 2 - 1) * (‖w 0‖ ^ 2 - 1) := by
    rw [← h hz, ← h hw]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp only [norm_mul, RCLike.norm_conj]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hz0 : 1 ≤ ‖z 0‖ ^ 2 := by
    have := Finset.sum_nonneg fun (i : Fin n) (_ : i ∈ Finset.univ) => sq_nonneg ‖z i.succ‖
    linarith [h hz]
  have hw0 : 1 ≤ ‖w 0‖ ^ 2 := by
    have := Finset.sum_nonneg fun (i : Fin n) (_ : i ∈ Finset.univ) => sq_nonneg ‖w i.succ‖
    linarith [h hw]
  have h2 : ‖z 0‖ * ‖w 0‖ - ‖S‖ ≤ ‖form z w‖ := by
    have h3 : ‖z 0‖ * ‖w 0‖ = ‖S - form z w‖ := by
      rw [form, ← hS, sub_add_cancel_right, neg_neg, norm_mul, RCLike.norm_conj]
    linarith [norm_sub_le S (form z w)]
  have ha : 1 ≤ ‖z 0‖ * ‖w 0‖ := by
    have := (one_le_sq_iff₀ (norm_nonneg _)).1 hz0
    have := (one_le_sq_iff₀ (norm_nonneg _)).1 hw0
    nlinarith
  have h4 : ‖S‖ ≤ ‖z 0‖ * ‖w 0‖ - 1 := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    nlinarith [sq_nonneg (‖z 0‖ - ‖w 0‖)]
  linarith

lemma cosh_hdist {z w : Fin (n + 1) → ℂ} (hz : form z z = -1) (hw : form w w = -1) :
    Real.cosh (hdist z w) = ‖form z w‖ := Real.cosh_arcosh (one_le_norm_form hz hw)

/-- The distance depends only on the complex lines. -/
lemma hdist_smul {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (z w : Fin (n + 1) → ℂ) :
    hdist (a • z) (b • w) = hdist z w := by
  rw [hdist, form_smul_left, form_smul_right, norm_mul, norm_mul, RCLike.norm_conj, ha, hb,
    one_mul, one_mul, hdist]

/-- A curve in `ℂHⁿ` is bounded. -/
def IsBoundedCurve (γ : ℝ → Fin (n + 1) → ℂ) : Prop := ∃ C : ℝ, ∀ s t, hdist (γ s) (γ t) ≤ C

/-- The null vector `p` represents the ideal endpoint of the curve along the filter `l`: the complex
lines of the curve converge to the line of `p`. -/
def TendsToIdeal (γ : ℝ → Fin (n + 1) → ℂ) (l : Filter ℝ) (p : Fin (n + 1) → ℂ) : Prop :=
  p ≠ 0 ∧ form p p = 0 ∧ ∃ c : ℝ → ℂ, Tendsto (fun s => c s • γ s) l (𝓝 p)

/-- The curve has two ideal endpoints: it converges to ideal points in both directions, and the two
points are different. -/
def HasTwoIdealEnds (γ : ℝ → Fin (n + 1) → ℂ) : Prop :=
  ∃ p q, TendsToIdeal γ atTop p ∧ TendsToIdeal γ atBot q ∧ ∀ c : ℂ, q ≠ c • p

/-- The curve has exactly one ideal endpoint: it converges to the same ideal point in both
directions. -/
def HasOneIdealEnd (γ : ℝ → Fin (n + 1) → ℂ) : Prop :=
  ∃ p, TendsToIdeal γ atTop p ∧ TendsToIdeal γ atBot p

/-- The ideal endpoint in one direction is unique. -/
theorem TendsToIdeal.unique {γ : ℝ → Fin (n + 1) → ℂ} {l : Filter ℝ} [l.NeBot]
    {p q : Fin (n + 1) → ℂ} (hp : TendsToIdeal γ l p) (hq : TendsToIdeal γ l q) :
    ∃ c : ℂ, c ≠ 0 ∧ q = c • p := by
  obtain ⟨hp0, -, c, hc⟩ := hp
  obtain ⟨hq0, -, d, hd⟩ := hq
  have h1 : ∀ i j, p i * q j = p j * q i := fun i j => by
    have a1 := ((tendsto_pi_nhds.1 hc i).mul (tendsto_pi_nhds.1 hd j))
    have a2 := ((tendsto_pi_nhds.1 hc j).mul (tendsto_pi_nhds.1 hd i))
    refine tendsto_nhds_unique a1 (a2.congr fun s => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hp0
  rw [Pi.zero_apply] at hi
  have h2 : q = (q i / p i) • p := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
    linear_combination h1 i j
  refine ⟨q i / p i, fun h0 => hq0 ?_, h2⟩
  rw [h2, h0, zero_smul]

/-- For curves with `form z z = -1` that converge to an ideal point, the factors tend to zero. -/
lemma TendsToIdeal.tendsto_factor {γ : ℝ → Fin (n + 1) → ℂ} {l : Filter ℝ}
    {p : Fin (n + 1) → ℂ} (hγ : ∀ s, form (γ s) (γ s) = -1) {c : ℝ → ℂ} (hp : form p p = 0)
    (hc : Tendsto (fun s => c s • γ s) l (𝓝 p)) : Tendsto (fun s => ‖c s‖) l (𝓝 0) := by
  have h1 : Tendsto (fun s => ‖form (c s • γ s) (c s • γ s)‖) l (𝓝 0) := by
    have := ((continuous_form (n := n)).tendsto (p, p)).comp (hc.prodMk_nhds hc)
    simpa [hp] using this.norm
  have h2 : (fun s => ‖form (c s • γ s) (c s • γ s)‖) = fun s => ‖c s‖ ^ 2 := by
    funext s
    rw [form_smul_left, form_smul_right, hγ, norm_mul, norm_mul, RCLike.norm_conj, norm_neg,
      norm_one, mul_one, sq]
  rw [h2] at h1
  simpa using h1.sqrt

/-- A curve with an ideal endpoint is not bounded. -/
theorem TendsToIdeal.not_bounded {γ : ℝ → Fin (n + 1) → ℂ} {l : Filter ℝ} [l.NeBot]
    {p : Fin (n + 1) → ℂ} (hγ : ∀ s, form (γ s) (γ s) = -1) (h : TendsToIdeal γ l p) :
    ¬ IsBoundedCurve γ := by
  rintro ⟨C, hC⟩
  obtain ⟨hp0, hp, c, hc⟩ := h
  have h1 := TendsToIdeal.tendsto_factor hγ hp hc
  have h2 : Tendsto (fun s => form (γ 0) (c s • γ s)) l (𝓝 (form (γ 0) p)) :=
    ((show Continuous fun w => form (γ 0) w by unfold form; fun_prop).tendsto p).comp hc
  have h3 : ∀ s, ‖form (γ 0) (c s • γ s)‖ ≤ ‖c s‖ * Real.cosh C := fun s => by
    rw [form_smul_right, norm_mul, ← cosh_hdist (hγ 0) (hγ s)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h4 : 0 ≤ hdist (γ 0) (γ s) := Real.arcosh_nonneg (one_le_norm_form (hγ 0) (hγ s))
    rw [Real.cosh_le_cosh, abs_of_nonneg h4, abs_of_nonneg (h4.trans (hC 0 s))]
    exact hC 0 s
  have h4 : Tendsto (fun s => ‖c s‖ * Real.cosh C) l (𝓝 0) := by
    simpa using h1.mul_const (Real.cosh C)
  have h5 : Tendsto (fun s => form (γ 0) (c s • γ s)) l (𝓝 0) := squeeze_zero_norm h3 h4
  exact hp0 (eq_zero_of_null (hγ 0) (tendsto_nhds_unique h2 h5) hp)

/-- A bounded curve has no ideal endpoint, and a curve cannot have one and two ideal endpoints, so
the three kinds of behaviour exclude each other. -/
theorem ends_exclusive {γ : ℝ → Fin (n + 1) → ℂ} (hγ : ∀ s, form (γ s) (γ s) = -1) :
    (IsBoundedCurve γ → ¬ HasTwoIdealEnds γ ∧ ¬ HasOneIdealEnd γ) ∧
      (HasTwoIdealEnds γ → ¬ HasOneIdealEnd γ) := by
  refine ⟨fun h => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨p, q, hp, -, -⟩
    exact hp.not_bounded hγ h
  · rintro ⟨p, hp, -⟩
    exact hp.not_bounded hγ h
  · rintro ⟨p, q, hp, hq, hpq⟩ ⟨r, hr, hr'⟩
    obtain ⟨a, ha, h1⟩ := hr.unique hp
    obtain ⟨b, -, h2⟩ := hr'.unique hq
    refine hpq (b / a) ?_
    rw [h1, smul_smul, div_mul_cancel₀ _ ha, h2]

end ShadowLine
