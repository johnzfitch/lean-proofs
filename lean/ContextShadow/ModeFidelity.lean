/-
"Every Context Casts a Shadow", Remark 5.4 and Appendix C.2: the fidelity of vectors that are not
eigenfunctions of the kernel operator.

`fidFun` is the fidelity `F(φ) = ⟨T_PT (T_PT + λ)⁻¹ φ, φ⟩` of the normalized function `f / ‖f‖`.
`fidFun_bounds` bounds it by the numbers `⟨T_PT f, f⟩` and `‖T_PT f‖²`, which are integrals of the
kernel; the bounds follow from the eigenfunction expansion and inequalities for `σ / (σ + λ)`.
`ptFun_expansion` is the expansion of the kernel near the diagonal. The files CosineOrder and
Crossing use both.
-/
import ContextShadow.CosineModes
import ContextShadow.Fidelity
import EichlerKernel.Limits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace ContextShadow

open MeasureTheory Set Function EichlerKernel Filter Topology
open scoped InnerProductSpace

section general

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : H →L[ℝ] H} {σ : ℕ → ℝ} {ψ : ℕ → H} {lam : ℝ}

/-- The three series over the eigenvalues. -/
lemma EigenSeq_series (h : EigenSeq T σ ψ) (hc : IsCompactOperator T) (hs : T.IsSymmetric)
    (hi : ∀ u, T u = 0 → u = 0) (φ : H) :
    HasSum (fun j => ⟪ψ j, φ⟫_ℝ ^ 2) (‖φ‖ ^ 2) ∧
      HasSum (fun j => σ j * ⟪ψ j, φ⟫_ℝ ^ 2) ⟪T φ, φ⟫_ℝ ∧
        HasSum (fun j => σ j ^ 2 * ⟪ψ j, φ⟫_ℝ ^ 2) (‖T φ‖ ^ 2) := by
  have h1 := fun x y => (h.basis hc hi).hasSum_inner_mul_inner x y
  simp only [h.basis_apply] at h1
  have h2 : ∀ j, ⟪ψ j, T φ⟫_ℝ = σ j * ⟪ψ j, φ⟫_ℝ := fun j => h.inner_apply hs j φ
  have h4 : ∀ j x, ⟪x, ψ j⟫_ℝ = ⟪ψ j, x⟫_ℝ := fun j x => real_inner_comm _ _
  simp only [h4] at h1
  refine ⟨?_, ?_, ?_⟩
  · have h3 := h1 φ φ
    rw [real_inner_self_eq_norm_sq] at h3
    exact h3.congr_fun fun j => sq _
  · refine (h1 (T φ) φ).congr_fun fun j => ?_
    rw [h2]; ring
  · have h3 := h1 (T φ) (T φ)
    rw [real_inner_self_eq_norm_sq] at h3
    refine h3.congr_fun fun j => ?_
    rw [h2]; ring

variable (h : EigenSeq T σ ψ) (hc : IsCompactOperator T) (hs : T.IsSymmetric)
  (hi : ∀ u, T u = 0 → u = 0) (hl : 0 < lam) (φ : H)
include h hc hs hi hl

/-- `F(φ) ≤ λ⁻¹ ⟨Tφ, φ⟩`. -/
lemma filter_le : ⟪filterOp T lam φ, φ⟫_ℝ ≤ ⟪T φ, φ⟫_ℝ / lam := by
  refine hasSum_le (fun j => ?_) (h.hasSum_fidelity hc hs hi hl φ)
    ((EigenSeq_series h hc hs hi φ).2.1.div_const lam)
  have h1 := h.pos j
  rw [mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [fid]
  gcongr
  linarith

/-- `F(φ) ≥ λ⁻¹ ⟨Tφ, φ⟩ - λ⁻² ‖Tφ‖²`. -/
lemma le_filter : ⟪T φ, φ⟫_ℝ / lam - ‖T φ‖ ^ 2 / lam ^ 2 ≤ ⟪filterOp T lam φ, φ⟫_ℝ := by
  obtain ⟨-, h2, h3⟩ := EigenSeq_series h hc hs hi φ
  refine hasSum_le (fun j => ?_) ((h2.div_const lam).sub (h3.div_const (lam ^ 2)))
    (h.hasSum_fidelity hc hs hi hl φ)
  have h1 := h.pos j
  have h4 : σ j * ⟪ψ j, φ⟫_ℝ ^ 2 / lam - σ j ^ 2 * ⟪ψ j, φ⟫_ℝ ^ 2 / lam ^ 2 =
      (σ j / lam - σ j ^ 2 / lam ^ 2) * ⟪ψ j, φ⟫_ℝ ^ 2 := by ring
  rw [h4]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [fid, le_div_iff₀ (by positivity)]
  have h5 : (σ j / lam - σ j ^ 2 / lam ^ 2) * (σ j + lam) = σ j - σ j ^ 3 / lam ^ 2 := by
    field_simp; ring
  rw [h5]
  have : 0 ≤ σ j ^ 3 / lam ^ 2 := by positivity
  linarith

/-- `F(φ) ≥ (S + λ)⁻¹ ⟨Tφ, φ⟩` if no eigenvalue is larger than `S`. -/
lemma le_filter' {S : ℝ} (hS : ∀ j, σ j ≤ S) :
    ⟪T φ, φ⟫_ℝ / (S + lam) ≤ ⟪filterOp T lam φ, φ⟫_ℝ := by
  refine hasSum_le (fun j => ?_) ((EigenSeq_series h hc hs hi φ).2.1.div_const (S + lam))
    (h.hasSum_fidelity hc hs hi hl φ)
  have h1 := h.pos j
  rw [mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [fid]
  gcongr
  exact hS j

/-- `F(φ) ≤ S / (S + λ) ‖φ‖²` if no eigenvalue is larger than `S`. -/
lemma filter_le_sup {S : ℝ} (hS : ∀ j, σ j ≤ S) :
    ⟪filterOp T lam φ, φ⟫_ℝ ≤ S / (S + lam) * ‖φ‖ ^ 2 := by
  refine hasSum_le (fun j => ?_) (h.hasSum_fidelity hc hs hi hl φ)
    ((EigenSeq_series h hc hs hi φ).1.mul_left (S / (S + lam)))
  have h1 := h.pos j
  have h2 := hS j
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [fid, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Jensen's inequality for the concave function `x / (x + λ)`: if `⟨Tφ, φ⟩ ≤ m ‖φ‖²`, then
`F(φ) ≤ m / (m + λ) ‖φ‖²`. -/
lemma filter_le_jensen {m : ℝ} (hm : 0 ≤ m) (hφ : ⟪T φ, φ⟫_ℝ ≤ m * ‖φ‖ ^ 2) :
    ⟪filterOp T lam φ, φ⟫_ℝ ≤ m / (m + lam) * ‖φ‖ ^ 2 := by
  obtain ⟨h1, h2, -⟩ := EigenSeq_series h hc hs hi φ
  have hm' : 0 < m + lam := by linarith
  have h3 := (h1.mul_left (m ^ 2 / (m + lam) ^ 2)).add (h2.mul_left (lam / (m + lam) ^ 2))
  have h4 := hasSum_le (fun j => ?_) (h.hasSum_fidelity hc hs hi hl φ) h3
  · refine h4.trans ?_
    have h5 : lam / (m + lam) ^ 2 * ⟪T φ, φ⟫_ℝ ≤ lam / (m + lam) ^ 2 * (m * ‖φ‖ ^ 2) := by gcongr
    refine (add_le_add_right h5 _).trans (le_of_eq ?_)
    field_simp
  · have h5 := h.pos j
    have h6 : m ^ 2 / (m + lam) ^ 2 * ⟪ψ j, φ⟫_ℝ ^ 2 +
        lam / (m + lam) ^ 2 * (σ j * ⟪ψ j, φ⟫_ℝ ^ 2) =
        (m ^ 2 + lam * σ j) / (m + lam) ^ 2 * ⟪ψ j, φ⟫_ℝ ^ 2 := by ring
    rw [h6]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [fid, div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith [mul_nonneg hl.le (sq_nonneg (σ j - m))]

end general

/-! ### Continuous functions as vectors -/

section functions

variable {k a b lam : ℝ}

/-- The fidelity `F(φ) = ⟨T_PT (T_PT + λ)⁻¹ φ, φ⟩` of the normalized function `φ = f / ‖f‖`. -/
noncomputable def fidFun (k a b lam : ℝ) {f : ℝ → ℝ} (hf : MemLp f 2 (lebI a b)) : ℝ :=
  ⟪filterOp (Top k 0 a b) lam (hf.toLp f), hf.toLp f⟫_ℝ / ‖hf.toLp f‖ ^ 2

/-- `fidFun` is the fidelity of the unit vector `f / ‖f‖`. -/
lemma fidFun_eq {f : ℝ → ℝ} (hf : MemLp f 2 (lebI a b)) : fidFun k a b lam hf =
    ⟪filterOp (Top k 0 a b) lam (‖hf.toLp f‖⁻¹ • hf.toLp f), ‖hf.toLp f‖⁻¹ • hf.toLp f⟫_ℝ := by
  rw [fidFun, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

lemma memLp_lebI (hab : a < b) {f : ℝ → ℝ} (hf : Continuous f) : MemLp f 2 (lebI a b) :=
  (intervalMeasure_volume hab).memLp hf

lemma normSq_toLp (hab : a < b) {f : ℝ → ℝ} (hf : MemLp f 2 (lebI a b)) :
    ‖hf.toLp f‖ ^ 2 = ∫ t in a..b, f t ^ 2 := by
  rw [norm_sq_toLp, intervalIntegral.integral_of_le hab.le]

lemma inner_Top_toLp (hab : a < b) {f : ℝ → ℝ} (hf : MemLp f 2 (lebI a b)) :
    ⟪Top k 0 a b (hf.toLp f), hf.toLp f⟫_ℝ =
      ∫ t in a..b, ∫ s in a..b, ptFun k (t - s) * f t * f s := by
  rw [EichlerKernel.Top, inner_intOp_toLp_self (sqKer_aKer k 0 a b), qform, aKer_zero_eq,
    intervalIntegral.integral_of_le hab.le]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only
  rw [intervalIntegral.integral_of_le hab.le, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [ptKer, ptFun]
  ring

lemma normSq_Top_toLp (hab : a < b) {f : ℝ → ℝ} (hf : MemLp f 2 (lebI a b)) :
    ‖Top k 0 a b (hf.toLp f)‖ ^ 2 = ∫ t in a..b, (∫ s in a..b, ptFun k (t - s) * f s) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral, intervalIntegral.integral_of_le hab.le]
  refine integral_congr_ae ?_
  have h1 := Top_ae (k := k) (α := 0) (hf.toLp f)
  filter_upwards [h1] with t ht
  have h2 : ∫ s in Ioc a b, aKer k 0 t s * hf.toLp f s = ∫ s in a..b, ptFun k (t - s) * f s := by
    rw [intervalIntegral.integral_of_le hab.le]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with s hs
    rw [hs, aKer_zero]; rfl
  rw [ht, h2, sq]

/-- The numbers `‖f‖²`, `⟨T_PT f, f⟩`, `‖T_PT f‖²` on `[a, a+L]`, for the function shifted to
`[0, L]`. -/
lemma shift_integrals (a L : ℝ) (f : ℝ → ℝ) :
    (∫ t in a..a + L, f t ^ 2) = (∫ t in 0..L, f (t + a) ^ 2) ∧
      (∫ t in a..a + L, ∫ s in a..a + L, ptFun k (t - s) * f t * f s) =
        (∫ t in 0..L, ∫ s in 0..L, ptFun k (t - s) * f (t + a) * f (s + a)) ∧
      (∫ t in a..a + L, (∫ s in a..a + L, ptFun k (t - s) * f s) ^ 2) =
        ∫ t in 0..L, (∫ s in 0..L, ptFun k (t - s) * f (s + a)) ^ 2 := by
  have h1 : ∀ g : ℝ → ℝ, ∫ t in a..a + L, g t = ∫ t in 0..L, g (t + a) := fun g => by
    rw [intervalIntegral.integral_comp_add_right]
    simp [add_comm]
  refine ⟨h1 _, ?_, ?_⟩
  · rw [h1]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [h1]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [add_sub_add_right_eq_sub]
  · rw [h1]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [h1]
    refine congrArg (· ^ 2) (intervalIntegral.integral_congr fun s _ => ?_)
    simp only [add_sub_add_right_eq_sub]

/-- The bounds for the fidelity of a continuous function `f` on `[a, a+L]`, in terms of
`g(t) = f(t+a)` on `[0, L]`. Here `N = ‖g‖²`, `J = ⟨T_PT g, g⟩` and `Q = ‖T_PT g‖²`. -/
theorem fidFun_bounds (hk : 0 < k) (hl : 0 < lam) {L : ℝ} (hL : 0 < L) (a : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (hN : 0 < ∫ t in 0..L, f (t + a) ^ 2) :
    let N := ∫ t in 0..L, f (t + a) ^ 2
    let J := ∫ t in 0..L, ∫ s in 0..L, ptFun k (t - s) * f (t + a) * f (s + a)
    let Q := ∫ t in 0..L, (∫ s in 0..L, ptFun k (t - s) * f (s + a)) ^ 2
    let F := fidFun k a (a + L) lam (memLp_lebI (lt_add_of_pos_right a hL) hf)
    F ≤ J / N / lam ∧ J / N / lam - Q / N / lam ^ 2 ≤ F ∧ J / N / (symb k 0 + lam) ≤ F ∧
      F ≤ symb k 0 / (symb k 0 + lam) ∧ ∀ m, 0 ≤ m → J ≤ m * N → F ≤ m / (m + lam) := by
  intro N J Q F
  have hab : a < a + L := lt_add_of_pos_right a hL
  have h := eigenSeq_sigma hk hab 0
  have hc := Top_isCompact k 0 a (a + L)
  have hs := Top_isSymmetric k 0 a (a + L)
  have hi : ∀ u, EichlerKernel.Top k 0 a (a + L) u = 0 → u = 0 := fun _ => Top_injective hk hab
  obtain ⟨e1, e2, e3⟩ := shift_integrals (k := k) a L f
  set v := (memLp_lebI hab hf).toLp f with hv
  have n1 : ‖v‖ ^ 2 = N := (normSq_toLp hab _).trans e1
  have n2 : ⟪EichlerKernel.Top k 0 a (a + L) v, v⟫_ℝ = J := (inner_Top_toLp hab _).trans e2
  have n3 : ‖EichlerKernel.Top k 0 a (a + L) v‖ ^ 2 = Q := (normSq_Top_toLp hab _).trans e3
  have hF : F = ⟪filterOp (EichlerKernel.Top k 0 a (a + L)) lam v, v⟫_ℝ / N := by rw [← n1]; rfl
  have hN' : 0 < N := hN
  rw [hF]
  refine ⟨?_, ?_, ?_, ?_, fun m hm hJ => ?_⟩
  · rw [div_right_comm, ← n2]
    exact div_le_div_of_nonneg_right (filter_le h hc hs hi hl v) hN'.le
  · rw [div_right_comm J, div_right_comm Q, ← sub_div, ← n2, ← n3]
    exact div_le_div_of_nonneg_right (le_filter h hc hs hi hl v) hN'.le
  · rw [div_right_comm, ← n2]
    exact div_le_div_of_nonneg_right
      (le_filter' h hc hs hi hl v fun j => (sigma_lt_symb hk hab j).le) hN'.le
  · rw [div_le_iff₀ hN', ← n1]
    exact filter_le_sup h hc hs hi hl v fun j => (sigma_lt_symb hk hab j).le
  · rw [div_le_iff₀ hN', ← n1]
    exact filter_le_jensen h hc hs hi hl v hm (by rw [n1, n2]; exact hJ)

end functions

/-! ### The kernel near the diagonal -/

section taylor

variable {k u : ℝ}

/-- `K(u) = 2^{-k} (1 - (k/8) u² + O(u⁴))`, with an explicit constant for `|u| ≤ 1`. -/
theorem ptFun_expansion (hk : 0 ≤ k) (hu : |u| ≤ 1) :
    |ptFun k u - 2 ^ (-k) * (1 - k / 8 * u ^ 2)| ≤ (k + k ^ 2) * u ^ 4 := by
  set p := k / 2 with hp
  set w := Real.sinh (u / 2) ^ 2 with hw
  have hu2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hu
  have hw0 : 0 ≤ w := sq_nonneg _
  have h1 : Real.cosh u = 1 + 2 * w := by
    have h2 := Real.cosh_two_mul (u / 2)
    rw [Real.cosh_sq, mul_div_cancel₀ u two_ne_zero] at h2
    rw [h2, hw]; ring
  have h2 : ptFun k u = 2 ^ (-k) * (1 + w) ^ (-p) := by
    have h3 : 1 + w = Real.cosh (u / 2) ^ 2 := by rw [Real.cosh_sq, hw]; ring
    have hc := Real.cosh_pos (u / 2)
    rw [ptFun, Real.mul_rpow (by norm_num) hc.le, h3, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    congr 2
    rw [hp]; push_cast; ring
  -- the bounds for `w`
  have h3 : u ^ 2 / 4 ≤ w := by
    have e1 : |u / 2| ≤ |Real.sinh (u / 2)| := by
      rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 (abs_nonneg _)
    have e2 := sq_le_sq.2 e1
    rw [hw]
    linarith
  have h4 : w ≤ u ^ 2 / 4 + u ^ 4 / 8 := by
    have e1 := Real.cosh_le_exp_half_sq u
    have e2 : |u ^ 2 / 2| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith
    have e3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le e2)).2
    nlinarith
  have h5 : w ≤ u ^ 2 / 2 := by nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
  have h6 : w ^ 2 ≤ u ^ 4 / 4 := by nlinarith
  have hp0 : 0 ≤ p := by positivity
  -- the bounds for `(1 + w)^{-p}`
  have h7 : 1 - p * w ≤ (1 + w) ^ (-p) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    have e1 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + w)
    have e2 := Real.add_one_le_exp (Real.log (1 + w) * -p)
    nlinarith
  have h8 : (1 + w) ^ (-p) ≤ 1 - p * w + (p + p ^ 2) / 2 * w ^ 2 := by
    set x := p * Real.log (1 + w) with hx
    have e0 : (1 + w) ^ (-p) = Real.exp (-x) := by
      rw [Real.rpow_def_of_pos (by linarith), hx]; congr 1; ring
    have e1 : w - w ^ 2 / 2 ≤ Real.log (1 + w) := by
      refine le_trans ?_ (Real.le_log_one_add_of_nonneg hw0)
      rw [le_div_iff₀ (by linarith)]
      nlinarith [pow_nonneg hw0 3]
    have e2 : Real.log (1 + w) ≤ w := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + w); linarith
    have e3 : 0 ≤ Real.log (1 + w) := Real.log_nonneg (by linarith)
    have e4 : 0 ≤ x := mul_nonneg hp0 e3
    have e5 : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
      have := Real.quadratic_le_exp_of_nonneg e4
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by nlinarith [sq_nonneg (x - 1)])]
      refine le_trans ?_ this
      rw [inv_le_iff_one_le_mul₀ (by nlinarith [sq_nonneg (x - 1)])]
      nlinarith [sq_nonneg (x ^ 2)]
    have e6 : p * (w - w ^ 2 / 2) ≤ x := mul_le_mul_of_nonneg_left e1 hp0
    have e7 : x ≤ p * w := mul_le_mul_of_nonneg_left e2 hp0
    have e8 : x ^ 2 ≤ (p * w) ^ 2 := by gcongr
    rw [e0]
    nlinarith
  have h9 : |(1 + w) ^ (-p) - (1 - k / 8 * u ^ 2)| ≤ (k + k ^ 2) * u ^ 4 := by
    have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
    have hu4 : 0 ≤ u ^ 4 := by positivity
    have e1 : p * w ≤ k / 8 * u ^ 2 + k / 16 * u ^ 4 := by
      calc p * w ≤ p * (u ^ 2 / 4 + u ^ 4 / 8) := by gcongr
        _ = _ := by rw [hp]; ring
    have e2 : k / 8 * u ^ 2 ≤ p * w := by
      calc k / 8 * u ^ 2 = p * (u ^ 2 / 4) := by rw [hp]; ring
        _ ≤ _ := by gcongr
    have e3 : (p + p ^ 2) / 2 * w ^ 2 ≤ (p + p ^ 2) / 2 * (u ^ 4 / 4) := by gcongr
    have e4 : (p + p ^ 2) / 2 * (u ^ 4 / 4) = (k / 16 + k ^ 2 / 32) * u ^ 4 := by rw [hp]; ring
    have e5 : 0 ≤ k * u ^ 4 := by positivity
    have e6 : 0 ≤ k ^ 2 * u ^ 4 := by positivity
    rw [abs_le, add_mul]
    constructor <;> linarith
  have hc : (0 : ℝ) < 2 ^ (-k) := by positivity
  have hc1 : (2 : ℝ) ^ (-k) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  rw [h2, ← mul_sub, abs_mul, abs_of_pos hc]
  calc (2 : ℝ) ^ (-k) * |(1 + w) ^ (-p) - (1 - k / 8 * u ^ 2)| ≤
      1 * |(1 + w) ^ (-p) - (1 - k / 8 * u ^ 2)| := by gcongr
    _ ≤ _ := by rw [one_mul]; exact h9

end taylor

end ContextShadow
