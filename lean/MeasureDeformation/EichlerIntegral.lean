/-
"Spectral Foundations of the Bridge Theorem" (supplement to "The Measure Deformation Bridge"),
Remark 3.1, the last row of the table: the Eichler integral takes weight `k` to weight `2-k`.

For an integer `k = n + 2 ≥ 2` and a holomorphic function `f` on the upper half-plane, an Eichler
integral of `f` is a holomorphic `F` with `D^{k-1} F = f` (`IsEichler`), which is the paper's
`∂^{1-k} f` up to the factor `(2πi)^{k-1}`.

* `eichler_slash`: if `F` is an Eichler integral of `f`, then `F|_{2-k} γ` is one of `f|_k γ`. This
  follows from Bol's identity.
* `eichler_exists`, `eichler_unique`: every `f` has an Eichler integral, and it is unique up to
  polynomials of degree at most `k - 2`.
* `eichler_period`: if `f|_k γ = f`, then `F|_{2-k} γ - F` is such a polynomial.
-/
import MeasureDeformation.Intertwiners
import Mathlib.Analysis.Complex.HasPrimitives

namespace MeasureDeformation

open Complex Filter Topology Finset

/-- The upper half-plane, as a set. -/
def upper : Set ℂ := {z | 0 < z.im}

lemma isOpen_upper : IsOpen upper := isOpen_lt continuous_const continuous_im

lemma isPreconnected_upper : IsPreconnected upper :=
  ((convex_Ioi (0 : ℝ)).linear_preimage imLm).isPreconnected

/-- `F` is an **Eichler integral** of `f`, for the weight `k = n + 2`: `F` is holomorphic on the
upper half-plane, and `D^{k-1} F = f` there. -/
def IsEichler (n : ℕ) (f F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F upper ∧ ∀ τ ∈ upper, bol n F τ = f τ

lemma act_mem (γ : SL2) {τ : ℂ} (hτ : τ ∈ upper) : γ.act τ ∈ upper := by
  have h : 0 < τ.im := hτ
  change 0 < (γ.act τ).im
  rw [act_im γ h]
  have := norm_pos_iff.2 (den_ne_zero γ h)
  positivity

/-- **The Eichler integral takes weight `k` to weight `2-k`** (Remark 3.1, last row), for the
integers `k = n + 2 ≥ 2`: if `F` is an Eichler integral of `f`, then `F|_{2-k} γ` is an Eichler
integral of `f|_k γ`. -/
theorem eichler_slash {n : ℕ} {f F : ℂ → ℂ} (γ : SL2) (h : IsEichler n f F) :
    IsEichler n (slash (n + 2 : ℕ) γ f) (slash (2 - (n + 2 : ℕ)) γ F) := by
  refine ⟨?_, fun τ hτ => ?_⟩
  · have h1 : slash (2 - (n + 2 : ℕ)) γ F = fun z => γ.den z ^ n * F (γ.act z) := by
      funext z
      rw [slash, show (-((2 - (n + 2 : ℕ) : ℝ) : ℂ)) = (n : ℂ) by push_cast; ring, cpow_natCast]
    rw [h1]
    intro τ hτ
    exact (((hasDerivAt_den γ τ).differentiableAt.pow n).mul
      (((h.1.differentiableAt (isOpen_upper.mem_nhds (act_mem γ hτ))).comp τ
        (hasDerivAt_act γ hτ).differentiableAt))).differentiableWithinAt
  · rw [bol_slash γ h.1 n hτ, slash, slash, h.2 _ (act_mem γ hτ)]

/-! ### Existence -/

/-- A holomorphic function on the upper half-plane has a primitive there. -/
lemma exists_primitive_upper {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f upper) :
    ∃ F, ∀ τ ∈ upper, HasDerivAt F (f τ) τ := by
  have hne : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 - w ≠ 0 := fun w hw h => by
    rw [← sub_eq_zero.1 h] at hw; simp at hw
  have hc : ∀ w ∈ Metric.ball (0 : ℂ) 1, I * (1 + w) / (1 - w) ∈ upper := fun w hw => by
    have h1 := hne w hw
    have h2 : ‖w‖ < 1 := by simpa using hw
    have h3 : I * (1 + w) / (1 - w) = I * ((1 + w) * (starRingEnd ℂ) (1 - w)) / normSq (1 - w) := by
      rw [← mul_conj]
      have := (map_ne_zero (starRingEnd ℂ)).2 h1
      field_simp
    have h4 : 0 < normSq (1 - w) := normSq_pos.2 h1
    have h5 : w.re * w.re + w.im * w.im < 1 := by
      rw [← normSq_apply, normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
    change 0 < (I * (1 + w) / (1 - w)).im
    rw [h3, div_ofReal_im]
    refine div_pos ?_ h4
    simp
    nlinarith
  obtain ⟨G, hG⟩ := DifferentiableOn.isExactOn_ball (c := 0) (r := 1)
    (f := fun w => f (I * (1 + w) / (1 - w)) * (2 * I / (1 - w) ^ 2)) (fun w hw => by
      have h1 := hne w hw
      refine DifferentiableAt.differentiableWithinAt (.mul ?_ ?_)
      · refine (hf.differentiableAt (isOpen_upper.mem_nhds (hc w hw))).comp w ?_
        fun_prop (disch := exact h1)
      · fun_prop (disch := exact pow_ne_zero 2 h1))
  refine ⟨fun τ => G ((τ - I) / (τ + I)), fun τ hτ => ?_⟩
  have h0 : 0 < τ.im := hτ
  have h1 : τ + I ≠ 0 := fun h => by
    have := congrArg im h; simp at this; linarith
  have h2 : (τ - I) / (τ + I) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 h1),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
      normSq_apply, normSq_apply]
    simp; nlinarith
  have h3 : HasDerivAt (fun τ : ℂ => (τ - I) / (τ + I)) (2 * I / (τ + I) ^ 2) τ := by
    refine (((hasDerivAt_id τ).sub_const I).div ((hasDerivAt_id τ).add_const I) h1).congr_deriv ?_
    simp only [id]; ring
  have h4 : 1 - (τ - I) / (τ + I) = 2 * I / (τ + I) := by field_simp; ring
  have h5 : I * (1 + (τ - I) / (τ + I)) / (1 - (τ - I) / (τ + I)) = τ := by
    rw [h4]; field_simp; ring
  refine ((hG _ h2).comp τ h3).congr_deriv ?_
  beta_reduce
  rw [h5, h4]
  field_simp

/-- **An Eichler integral exists** for every holomorphic `f` on the upper half-plane. -/
theorem eichler_exists (n : ℕ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f upper) :
    ∃ F, IsEichler n f F := by
  have key : ∀ (m : ℕ) (f : ℂ → ℂ), DifferentiableOn ℂ f upper →
      ∃ F, DifferentiableOn ℂ F upper ∧ ∀ τ ∈ upper, iteratedDeriv m F τ = f τ := by
    intro m
    induction m with
    | zero => exact fun f hf => ⟨f, hf, fun τ _ => by rw [iteratedDeriv_zero]⟩
    | succ m ih =>
      intro f hf
      obtain ⟨G, hG⟩ := exists_primitive_upper hf
      obtain ⟨F, hF, h⟩ := ih G fun τ hτ => (hG τ hτ).differentiableAt.differentiableWithinAt
      refine ⟨F, hF, fun τ hτ => ?_⟩
      rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq (f := G)]
      · exact (hG τ hτ).deriv
      · filter_upwards [isOpen_upper.mem_nhds hτ] with z hz using h z hz
  obtain ⟨F, hF, h⟩ := key (n + 1) (fun τ => (2 * Real.pi * I) ^ (n + 1) * f τ) (hf.const_mul _)
  refine ⟨F, hF, fun τ hτ => ?_⟩
  rw [bol, h τ hτ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_pow,
    one_mul]

/-! ### Uniqueness up to polynomials -/

lemma iteratedDeriv_poly (m : ℕ) : ∀ a : ℕ → ℂ,
    iteratedDeriv m (fun z => ∑ i ∈ range m, a i * z ^ i) = fun _ => 0 := by
  induction m with
  | zero => intro a; simp [iteratedDeriv_zero]
  | succ m ih =>
    intro a
    rw [iteratedDeriv_succ']
    have h : deriv (fun z => ∑ i ∈ range (m + 1), a i * z ^ i) =
        fun z => ∑ i ∈ range m, a (i + 1) * (i + 1) * z ^ i := by
      funext z
      have h1 : HasDerivAt (fun z : ℂ => ∑ i ∈ range (m + 1), a i * z ^ i)
          (∑ i ∈ range (m + 1), a i * (i * z ^ (i - 1))) z :=
        HasDerivAt.fun_sum fun i _ => (hasDerivAt_pow i z).const_mul (a i)
      rw [h1.deriv, sum_range_succ']
      simp [mul_assoc]
    rw [h]
    exact ih fun i => a (i + 1) * (i + 1)

/-- A holomorphic function on the upper half-plane whose `m`-th derivative vanishes is a polynomial
with `m` coefficients. -/
lemma poly_of_iteratedDeriv (m : ℕ) : ∀ {H : ℂ → ℂ}, DifferentiableOn ℂ H upper →
    (∀ τ ∈ upper, iteratedDeriv m H τ = 0) →
      ∃ a : ℕ → ℂ, ∀ τ ∈ upper, H τ = ∑ i ∈ range m, a i * τ ^ i := by
  induction m with
  | zero => exact fun _ h => ⟨0, fun τ hτ => by simpa using h τ hτ⟩
  | succ m ih =>
    intro H hH h
    obtain ⟨a, ha⟩ := ih (hH.deriv isOpen_upper) fun τ hτ => by
      rw [← iteratedDeriv_succ']; exact h τ hτ
    set P : ℂ → ℂ := fun z => ∑ i ∈ range m, a i / (i + 1) * z ^ (i + 1) with hP
    have hPd : ∀ z, HasDerivAt P (∑ i ∈ range m, a i * z ^ i) z := fun z => by
      refine (HasDerivAt.fun_sum fun i _ =>
        (hasDerivAt_pow (i + 1) z).const_mul (a i / (i + 1))).congr_deriv
          (sum_congr rfl fun i _ => ?_)
      have : (i + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero i
      rw [Nat.add_sub_cancel]
      push_cast
      field_simp
    obtain ⟨c, hc⟩ := isOpen_upper.exists_is_const_of_deriv_eq_zero isPreconnected_upper
      (f := fun z => H z - P z) (hH.sub fun z _ => (hPd z).differentiableAt.differentiableWithinAt)
      fun z hz => by
        have h1 := (hH.differentiableAt (isOpen_upper.mem_nhds hz)).hasDerivAt.sub (hPd z)
        have h2 := h1.deriv
        rw [ha z hz, sub_self] at h2
        exact h2
    refine ⟨fun i => if i = 0 then c else a (i - 1) / ((i - 1 : ℕ) + 1), fun τ hτ => ?_⟩
    rw [sum_range_succ']
    have := hc τ hτ
    simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false, ite_true, pow_zero, mul_one]
    simp only [hP] at this
    linear_combination this

/-- **The Eichler integral is unique up to polynomials of degree at most `k - 2 = n`.** -/
theorem eichler_unique {n : ℕ} {f F : ℂ → ℂ} (h : IsEichler n f F) (G : ℂ → ℂ) :
    IsEichler n f G ↔
      ∃ a : ℕ → ℂ, ∀ τ ∈ upper, G τ = F τ + ∑ i ∈ range (n + 1), a i * τ ^ i := by
  have hC : (2 * Real.pi * I)⁻¹ ^ (n + 1) ≠ 0 := by simp [Real.pi_ne_zero]
  have hcd : ∀ {H : ℂ → ℂ}, DifferentiableOn ℂ H upper → ∀ τ ∈ upper,
      ContDiffAt ℂ (n + 1 : ℕ) H τ := fun hH τ hτ =>
    (hH.contDiffOn isOpen_upper).contDiffAt (isOpen_upper.mem_nhds hτ)
  constructor
  · intro hG
    obtain ⟨a, ha⟩ := poly_of_iteratedDeriv (n + 1) (H := fun z => G z - F z) (hG.1.sub h.1)
      fun τ hτ => by
        rw [iteratedDeriv_fun_sub (hcd hG.1 τ hτ) (hcd h.1 τ hτ), sub_eq_zero]
        exact mul_left_cancel₀ hC ((hG.2 τ hτ).trans (h.2 τ hτ).symm)
    exact ⟨a, fun τ hτ => by rw [← ha τ hτ]; ring⟩
  · rintro ⟨a, ha⟩
    have hp : Differentiable ℂ fun z : ℂ => ∑ i ∈ range (n + 1), a i * z ^ i := by fun_prop
    refine ⟨(h.1.add hp.differentiableOn).congr ha, fun τ hτ => ?_⟩
    rw [← h.2 τ hτ, bol, bol]
    congr 1
    have h1 : G =ᶠ[𝓝 τ] fun z => F z + ∑ i ∈ range (n + 1), a i * z ^ i := by
      filter_upwards [isOpen_upper.mem_nhds hτ] with z hz using ha z hz
    rw [h1.iteratedDeriv_eq, iteratedDeriv_fun_add (hcd h.1 τ hτ) (hcd hp.differentiableOn τ hτ),
      iteratedDeriv_poly, add_zero]

/-- If `f` has weight `k = n + 2` for `γ`, then the Eichler integral has weight `2-k` for `γ` up to
a polynomial of degree at most `k - 2`. -/
theorem eichler_period {n : ℕ} {f F : ℂ → ℂ} (γ : SL2) (h : IsEichler n f F)
    (hf : ∀ τ ∈ upper, slash (n + 2 : ℕ) γ f τ = f τ) :
    ∃ a : ℕ → ℂ, ∀ τ ∈ upper,
      slash (2 - (n + 2 : ℕ)) γ F τ = F τ + ∑ i ∈ range (n + 1), a i * τ ^ i := by
  have h1 := eichler_slash γ h
  exact (eichler_unique h _).1 ⟨h1.1, fun τ hτ => (h1.2 τ hτ).trans (hf τ hτ)⟩

end MeasureDeformation
