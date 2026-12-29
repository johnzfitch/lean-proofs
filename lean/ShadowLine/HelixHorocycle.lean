/-
"The Shadow Line", Definition 2.1 and Lemma 2.1: horospheres, horocycles, and the helix at the cusp
parameter.

Definition 2.1. The Busemann function of an ideal point `p` in the model of
`ShadowLine/HyperbolicModel.lean` is `log |form p z|` up to a constant; `busemann_limit` derives
this from the distance to a geodesic ray. A horocycle is an orbit of a one-parameter group of
unipotent matrices in `SU(1,n)` that fixes `p` (`IsHorocycle`). It lies on a horosphere
(`IsHorocycle.horosphere`). The sentences on the ideal endpoint and on the curvatures are in
`ShadowLine/Horocycle.lean`.

Lemma 2.1. At the cusp parameter the matrix `A - iK/3` is nilpotent (`cusp_nilpotent`), and the
helix is a horocycle whose centre is its only ideal endpoint (`cusp_horocycle`).
-/
import ShadowLine.HelixTrichotomy
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

namespace ShadowLine

open Complex ComplexConjugate Filter Topology Matrix

/-! ### Horospheres and horocycles -/

section Horo

variable {n : ℕ}

/-- **Definition 2.1**: the horosphere at height `h` centred at the ideal point `p`. The Busemann
function is `log (2 |form p z|)`; see `busemann_limit`. -/
def horosphere (p : Fin (n + 1) → ℂ) (h : ℝ) : Set (Fin (n + 1) → ℂ) :=
  {z | form z z = -1 ∧ Real.log (2 * ‖form p z‖) = h}

/-- The Busemann function from its definition: along the geodesic ray `cosh t • z₀ + sinh t • u`
with the ideal endpoint `p = (z₀ + u)/2` the numbers `d(z, c(t)) - t` tend to
`log (2 |form p z|)`. -/
theorem busemann_limit {z z₀ u : Fin (n + 1) → ℂ} (hz : form z z = -1) (h0 : form z₀ z₀ = -1)
    (hu : form u u = 1) (h0u : form z₀ u = 0) :
    Tendsto (fun t : ℝ => hdist z ((Real.cosh t : ℂ) • z₀ + (Real.sinh t : ℂ) • u) - t) atTop
      (𝓝 (Real.log (2 * ‖form ((1 / 2 : ℂ) • (z₀ + u)) z‖))) := by
  have hu0 : form u z₀ = 0 := by rw [← form_conj, h0u, map_zero]
  set p := (1 / 2 : ℂ) • (z₀ + u) with hp
  have hpp : form p p = 0 := by
    simp only [hp, form_smul_left, form_smul_right, form_add_left, form_add_right, h0, hu, h0u, hu0]
    ring
  have hp0 : p ≠ 0 := fun h => by
    have h1 : form z₀ p = -1 / 2 := by
      simp only [hp, form_smul_right, form_add_right, h0, h0u]; ring
    rw [h] at h1
    simp [form] at h1
    norm_num at h1
  have hzp : ‖form p z‖ = ‖form z p‖ := by rw [← form_conj, RCLike.norm_conj]
  have hzp0 : form z p ≠ 0 := fun h => hp0 (eq_zero_of_null hz h hpp)
  set c : ℝ → Fin (n + 1) → ℂ := fun t => (Real.cosh t : ℂ) • z₀ + (Real.sinh t : ℂ) • u with hc
  have hcc : ∀ t, form (c t) (c t) = -1 := fun t => by
    have h1 : (Real.cosh t : ℂ) ^ 2 - (Real.sinh t : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq t
    simp only [hc, form_smul_left, form_smul_right, form_add_left, form_add_right, h0, hu, h0u, hu0,
      conj_ofReal]
    linear_combination -h1
  have hE : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  -- `e^{-t} |form z (c t)|` tends to `|form z p|`
  have h2 : Tendsto (fun t : ℝ => Real.exp (-t) * ‖form z (c t)‖) atTop (𝓝 ‖form z p‖) := by
    have h3 : ∀ t : ℝ, Real.exp (-t) * ‖form z (c t)‖ =
        ‖form z p + ((Real.exp (-t) ^ 2 / 2 : ℝ) : ℂ) * (form z z₀ - form z u)‖ := fun t => by
      have h0' : Real.exp (-t) * ‖form z (c t)‖ = ‖(Real.exp (-t) : ℂ) * form z (c t)‖ := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos (-t)).le]
      rw [h0']
      congr 1
      have h4 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
      have h5 : (Real.exp (-t) : ℂ) * (Real.cosh t : ℂ) =
          ((1 + Real.exp (-t) ^ 2) / 2 : ℝ) := by
        rw [Real.cosh_eq]; norm_cast; linear_combination (1 / 2) * h4
      have h6 : (Real.exp (-t) : ℂ) * (Real.sinh t : ℂ) =
          ((1 - Real.exp (-t) ^ 2) / 2 : ℝ) := by
        rw [Real.sinh_eq]; norm_cast; linear_combination (1 / 2) * h4
      simp only [hc, hp, form_smul_right, form_add_right]
      push_cast at h5 h6 ⊢
      linear_combination form z z₀ * h5 + form z u * h6
    have h7 : Tendsto (fun t : ℝ =>
        ‖form z p + ((Real.exp (-t) ^ 2 / 2 : ℝ) : ℂ) * (form z z₀ - form z u)‖) atTop
        (𝓝 ‖form z p + (((0 : ℝ) ^ 2 / 2 : ℝ) : ℂ) * (form z z₀ - form z u)‖) :=
      (tendsto_const_nhds.add (((continuous_ofReal.tendsto _).comp
        ((hE.pow 2).div_const 2)).mul_const _)).norm
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, ofReal_zero,
      zero_mul, add_zero] at h7
    exact h7.congr fun t => (h3 t).symm
  -- the logarithm
  have h8 : ∀ t : ℝ, hdist z (c t) - t = Real.log (Real.exp (-t) * ‖form z (c t)‖ +
      √((Real.exp (-t) * ‖form z (c t)‖) ^ 2 - Real.exp (-t) ^ 2)) := fun t => by
    have h9 := one_le_norm_form hz (hcc t)
    have h10 : 0 < ‖form z (c t)‖ + √(‖form z (c t)‖ ^ 2 - 1) := by positivity
    have h11 : (Real.exp (-t) * ‖form z (c t)‖) ^ 2 - Real.exp (-t) ^ 2 =
        Real.exp (-t) ^ 2 * (‖form z (c t)‖ ^ 2 - 1) := by ring
    rw [h11, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le, ← mul_add,
      Real.log_mul (Real.exp_pos _).ne' h10.ne', Real.log_exp, hdist, Real.arcosh]
    ring
  have h12 : Tendsto (fun t : ℝ => Real.exp (-t) * ‖form z (c t)‖ +
      √((Real.exp (-t) * ‖form z (c t)‖) ^ 2 - Real.exp (-t) ^ 2)) atTop
      (𝓝 (‖form z p‖ + √(‖form z p‖ ^ 2 - 0 ^ 2))) :=
    h2.add ((h2.pow 2).sub (hE.pow 2)).sqrt
  have h13 : ‖form z p‖ + √(‖form z p‖ ^ 2 - 0 ^ 2) = 2 * ‖form z p‖ := by
    rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq (norm_nonneg _)]; ring
  rw [h13] at h12
  rw [hzp]
  exact (h12.log (by simpa using hzp0)).congr fun t => (h8 t).symm

/-- **Definition 2.1**: the curve with the lift `γ` is a horocycle with the centre `p`. It is an
orbit of a non-trivial one-parameter group `U` of unipotent matrices in `SU(1,n)` that fixes `p`. -/
def IsHorocycle (p : Fin (n + 1) → ℂ) (γ : ℝ → Fin (n + 1) → ℂ) : Prop :=
  (p ≠ 0 ∧ form p p = 0) ∧ ∃ U : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
    (∀ s t, U (s + t) = U s * U t) ∧ Continuous U ∧ (∃ s, U s ≠ 1) ∧
    (∀ s, IsNilpotent (U s - 1)) ∧ (∀ s, (U s).det = 1) ∧
    (∀ s v w, form (U s *ᵥ v) (U s *ᵥ w) = form v w) ∧ (∀ s, U s *ᵥ p = p) ∧
    ∀ s, ∃ c : ℂ, ‖c‖ = 1 ∧ γ s = c • U s *ᵥ γ 0

/-- **Definition 2.1**: a horocycle lies on a horosphere. -/
theorem IsHorocycle.horosphere {p : Fin (n + 1) → ℂ} {γ : ℝ → Fin (n + 1) → ℂ}
    (h : IsHorocycle p γ) (h0 : form (γ 0) (γ 0) = -1) : ∃ b, ∀ s, γ s ∈ horosphere p b := by
  obtain ⟨-, U, -, -, -, -, -, hU, hp, hγ⟩ := h
  refine ⟨Real.log (2 * ‖form p (γ 0)‖), fun s => ?_⟩
  obtain ⟨c, hc, h1⟩ := hγ s
  have hc2 : conj c * c = 1 := by rw [conj_mul', hc]; simp
  refine ⟨?_, ?_⟩
  · rw [h1, form_smul_left, form_smul_right, hU, h0, ← mul_assoc, hc2, one_mul]
  · have h2 : form p (γ s) = c * form p (γ 0) := by
      rw [h1, form_smul_right]
      conv_lhs => rw [← hp s, hU]
    rw [h2, norm_mul, hc, one_mul]

/-- The one-parameter group of a matrix with `N³ = 0`. -/
noncomputable def unip (N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (s : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := 1 + (s : ℂ) • N + ((s : ℂ) ^ 2 / 2) • N ^ 2

variable {N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}

lemma unip_mul (hN : N ^ 3 = 0) (s t : ℝ) : unip N s * unip N t = unip N (s + t) := by
  have h1 : N * N ^ 2 = 0 := by rw [← pow_succ', hN]
  have h2 : N ^ 2 * N = 0 := by rw [← pow_succ, hN]
  have h3 : N ^ 2 * N ^ 2 = 0 := by rw [← pow_add, pow_succ, hN, zero_mul]
  simp only [unip, add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, h1, h2, h3, smul_zero,
    add_zero, ofReal_add, ← sq]
  module

lemma unip_zero : unip N 0 = 1 := by simp [unip]

lemma unip_mulVec (s : ℝ) (v : Fin (n + 1) → ℂ) :
    unip N s *ᵥ v = v + (s : ℂ) • N *ᵥ v + ((s : ℂ) ^ 2 / 2) • N *ᵥ N *ᵥ v := by
  rw [unip, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec, sq N, ← mulVec_mulVec]

/-- The orbit of a point under `1 + sN + s²N²/2` is a horocycle if `N ≠ 0` is skew for the form and
`N³ = 0`. -/
lemma isHorocycle_unip (hN : N ^ 3 = 0) (hN0 : N ≠ 0)
    (hskew : ∀ v w, form (N *ᵥ v) w = -form v (N *ᵥ w)) {p : Fin (n + 1) → ℂ} (hp0 : p ≠ 0)
    (hpp : form p p = 0) (hNp : N *ᵥ p = 0) {γ : ℝ → Fin (n + 1) → ℂ}
    (hγ : ∀ s, ∃ c : ℂ, ‖c‖ = 1 ∧ γ s = c • unip N s *ᵥ γ 0) : IsHorocycle p γ := by
  have hadj : ∀ (s : ℝ) v w, form (unip N s *ᵥ v) w = form v (unip N (-s) *ᵥ w) := fun s v w => by
    have h1 : conj ((s : ℂ) ^ 2 / 2) = (s : ℂ) ^ 2 / 2 := by
      rw [map_div₀, map_pow, conj_ofReal, map_ofNat]
    rw [unip_mulVec, unip_mulVec]
    simp only [form_add_left, form_add_right, form_smul_left, form_smul_right, hskew,
      conj_ofReal, h1, ofReal_neg]
    ring
  have hnil : ∀ s, IsNilpotent (unip N s - 1) := fun s => by
    have h1 : unip N s - 1 = N * ((s : ℂ) • 1 + ((s : ℂ) ^ 2 / 2) • N) := by
      rw [unip, mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one, sq N]
      abel
    rw [h1]
    refine Commute.isNilpotent_mul_right ?_ ⟨3, hN⟩
    exact ((Commute.one_right N).smul_right _).add_right ((Commute.refl N).smul_right _)
  refine ⟨⟨hp0, hpp⟩, unip N, fun s t => (unip_mul hN s t).symm, ?_, ⟨1, fun h => hN0 ?_⟩, hnil,
    fun s => ?_, fun s v w => ?_, fun s => ?_, hγ⟩
  · unfold unip
    fun_prop
  · -- `N + N²/2 = 0` gives `N² = 0` and `N = 0`
    have h1 : N + (1 / 2 : ℂ) • N ^ 2 = 0 := by
      have h2 := sub_eq_zero.2 h
      rw [unip] at h2
      rw [← h2]; push_cast; module
    have h3 : N ^ 2 = 0 := by
      have h4 := congrArg (fun M => N * M) h1
      simp only [mul_add, Matrix.mul_smul, mul_zero, ← pow_succ', hN, smul_zero, add_zero] at h4
      rw [sq]; exact h4
    rw [h3, smul_zero, add_zero] at h1
    exact h1
  · -- the determinant of a unipotent matrix
    have h1 := (hnil s).neg
    have h2 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h1
    have h3 := sub_eq_zero.1 h2.eq_zero
    have h4 := congrArg (Polynomial.eval 1) h3
    rw [Matrix.eval_charpoly, Polynomial.eval_pow, Polynomial.eval_X, one_pow, map_one] at h4
    rw [← h4]; congr 1; abel
  · rw [hadj, mulVec_mulVec, unip_mul hN, neg_add_cancel, unip_zero, one_mulVec]
  · rw [unip_mulVec, hNp, mulVec_zero, smul_zero, smul_zero, add_zero, add_zero]

end Horo

/-! ### The helix at the cusp parameter -/

/-- The matrix of the system with the sign `σ`; for `σ = 1` it is `helixMatrix`. -/
noncomputable def sysMatrix (κ₁ κ₂ σ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0;
    1, I * σ * (κ₁ ^ 2 / bigK κ₁ κ₂), -(κ₁ * κ₂ / bigK κ₁ κ₂);
    0, κ₁ * κ₂ / bigK κ₁ κ₂, I * σ * (κ₂ ^ 2 / bigK κ₁ κ₂)]

lemma sysMatrix_one (κ₁ κ₂ : ℝ) : sysMatrix κ₁ κ₂ 1 = helixMatrix κ₁ κ₂ := by
  simp [sysMatrix, helixMatrix]

lemma sysMatrix_skew (κ₁ κ₂ σ : ℝ) (v w : Fin 3 → ℂ) :
    form (sysMatrix κ₁ κ₂ σ *ᵥ v) w + form v (sysMatrix κ₁ κ₂ σ *ᵥ w) = 0 := by
  simp only [form, sysMatrix, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
  simp [map_div₀]
  ring

/-- `(1, 0, 0)`. -/
def e₀ : Fin 3 → ℂ := ![1, 0, 0]

/-- If the frame `γ, u, v` satisfies the linear system and `y` is a solution of `y' = Ay` with
`y(0) = (1, 0, 0)`, then `γ(t)` is the combination of the initial vectors with the components
of `y(t)`. -/
lemma frame_eq_mulVec {κ₁ κ₂ σ : ℝ} {γ u v : ℝ → Fin 3 → ℂ} (hγ : ∀ s, HasDerivAt γ (u s) s)
    (hu : ∀ s, HasDerivAt u (γ s + (I * σ * (κ₁ ^ 2 / bigK κ₁ κ₂)) • u s +
      (κ₁ * κ₂ / bigK κ₁ κ₂ : ℂ) • v s) s)
    (hv : ∀ s, HasDerivAt v (-(κ₁ * κ₂ / bigK κ₁ κ₂ : ℂ) • u s +
      (I * σ * (κ₂ ^ 2 / bigK κ₁ κ₂)) • v s) s)
    {y : ℝ → Fin 3 → ℂ} (hy : ∀ s, HasDerivAt y (sysMatrix κ₁ κ₂ σ *ᵥ y s) s) (hy0 : y 0 = e₀)
    (t : ℝ) : γ t = frameMap (γ 0) (u 0) (v 0) (y t) := by
  set W : ℝ → Fin 3 → ℂ := fun s => y (t - s) 0 • γ s + y (t - s) 1 • u s + y (t - s) 2 • v s
    with hW
  have hsub : ∀ s, HasDerivAt (fun s : ℝ => t - s) (-1) s := fun s => by
    simpa using (hasDerivAt_id s).const_sub t
  have hcomp : ∀ i s, HasDerivAt (fun s => y (t - s) i)
      (-(sysMatrix κ₁ κ₂ σ *ᵥ y (t - s)) i) s := fun i s => by
    simpa [Function.comp_def] using (hasDerivAt_pi.1 (hy (t - s)) i).scomp s (hsub s)
  have hW' : ∀ s, HasDerivAt W 0 s := fun s => by
    refine ((((hcomp 0 s).smul (hγ s)).add ((hcomp 1 s).smul (hu s))).add
      ((hcomp 2 s).smul (hv s))).congr_deriv ?_
    have e0 : (sysMatrix κ₁ κ₂ σ *ᵥ y (t - s)) 0 = y (t - s) 1 := by
      simp [sysMatrix, mulVec, dotProduct, Fin.sum_univ_three]
    have e1 : (sysMatrix κ₁ κ₂ σ *ᵥ y (t - s)) 1 = y (t - s) 0 +
        I * σ * (κ₁ ^ 2 / bigK κ₁ κ₂) * y (t - s) 1 -
          κ₁ * κ₂ / bigK κ₁ κ₂ * y (t - s) 2 := by
      simp [sysMatrix, mulVec, dotProduct, Fin.sum_univ_three]; ring
    have e2 : (sysMatrix κ₁ κ₂ σ *ᵥ y (t - s)) 2 = κ₁ * κ₂ / bigK κ₁ κ₂ * y (t - s) 1 +
        I * σ * (κ₂ ^ 2 / bigK κ₁ κ₂) * y (t - s) 2 := by
      simp [sysMatrix, mulVec, dotProduct, Fin.sum_univ_three]
    rw [e0, e1, e2]
    module
  have h4 := is_const_of_deriv_eq_zero (fun s => (hW' s).differentiableAt)
    (fun s => (hW' s).deriv) t 0
  simp only [hW, sub_self, sub_zero, hy0] at h4
  rw [frameMap]
  simpa [e₀] using h4

/-- The values of the curvatures at the cusp parameter. -/
lemma cusp_values : bigK (2 * √6 / 3) (1 / √3) = √3 ∧
    (2 * √6 / 3) ^ 2 / √3 = 8 / 9 * √3 ∧ (1 / √3) ^ 2 / √3 = 1 / 9 * √3 ∧
    (2 * √6 / 3 * (1 / √3) / √3) ^ 2 = (8 / 27 : ℝ) := by
  have h6 : √6 ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h0 : √3 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bigK]; congr 1
    rw [div_pow, div_pow, mul_pow, h6, h3]; norm_num
  · rw [div_eq_iff h0, div_pow, mul_pow, h6, mul_assoc, ← sq, h3]; norm_num
  · rw [div_eq_iff h0, div_pow, mul_assoc, ← sq, h3]; norm_num
  · rw [div_pow, mul_pow, div_pow, div_pow, mul_pow, h6, h3]; norm_num

/-- The nilpotent part `A - iσK/3` of the system at the cusp parameter. -/
noncomputable def cuspN (σ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  sysMatrix (2 * √6 / 3) (1 / √3) σ - (I * σ * (√3 / 3 : ℝ)) • 1

lemma cuspN_eq (σ : ℝ) : ∃ b : ℝ, b ^ 2 = 8 / 27 ∧ cuspN σ =
    !![-(I * σ * (√3 / 3 : ℝ)), 1, 0;
      1, I * σ * (5 / 9 * √3 : ℝ), -b;
      0, b, -(I * σ * (2 / 9 * √3 : ℝ))] := by
  obtain ⟨hK, ha, hd, hb⟩ := cusp_values
  refine ⟨_, hb, ?_⟩
  have ha' : ((2 * √6 / 3 : ℝ) : ℂ) ^ 2 / (√3 : ℝ) = (8 / 9 * √3 : ℝ) := by exact_mod_cast ha
  have hd' : ((1 / √3 : ℝ) : ℂ) ^ 2 / (√3 : ℝ) = (1 / 9 * √3 : ℝ) := by exact_mod_cast hd
  have hb' : ((2 * √6 / 3 : ℝ) : ℂ) * (1 / √3 : ℝ) / (√3 : ℝ) =
      (2 * √6 / 3 * (1 / √3) / √3 : ℝ) := by push_cast; ring
  rw [cuspN, sysMatrix, hK, ha', hd', hb']
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Proof of **Lemma 2.1**: at the cusp parameter `A - iK/3` is nilpotent of order three. -/
theorem cusp_nilpotent {σ : ℝ} (hσ : σ ^ 2 = 1) : cuspN σ ^ 3 = 0 := by
  obtain ⟨b, hb, h⟩ := cuspN_eq σ
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hb' : (b : ℂ) ^ 2 = 8 / 27 := by rw [← ofReal_pow, hb]; norm_num
  have hσ' : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hx : (I * σ * √3 : ℂ) ^ 2 = -3 := by
    linear_combination σ ^ 2 * (√3 : ℂ) ^ 2 * I_sq - (√3 : ℂ) ^ 2 * hσ' - h3
  rw [h, pow_succ, sq]
  set x : ℂ := I * σ * √3 with hxdef
  have e1 : (I * σ * (√3 / 3 : ℝ) : ℂ) = x / 3 := by rw [hxdef]; push_cast; ring
  have e2 : (I * σ * (5 / 9 * √3 : ℝ) : ℂ) = 5 / 9 * x := by rw [hxdef]; push_cast; ring
  have e3 : (I * σ * (2 / 9 * √3 : ℝ) : ℂ) = 2 / 9 * x := by rw [hxdef]; push_cast; ring
  rw [e1, e2, e3]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three]
  · linear_combination -x / 27 * hx
  · linear_combination 19 / 81 * hx - hb'
  · ring
  · linear_combination 19 / 81 * hx - hb'
  · linear_combination 125 * x / 729 * hx - 8 * x / 9 * hb'
  · linear_combination -19 * b / 81 * hx + b * hb'
  · ring
  · linear_combination 19 * b / 81 * hx - b * hb'
  · linear_combination -8 * x / 729 * hx - x / 9 * hb'

/-- `N` is skew for the form. -/
lemma cuspN_skew (σ : ℝ) (v w : Fin 3 → ℂ) :
    form (cuspN σ *ᵥ v) w = -form v (cuspN σ *ᵥ w) := by
  have h := sysMatrix_skew (2 * √6 / 3) (1 / √3) σ v w
  have hm : conj (I * σ * (√3 / 3 : ℝ) : ℂ) = -(I * σ * (√3 / 3 : ℝ)) := by
    simp only [map_mul, conj_I, conj_ofReal]; ring
  rw [cuspN, sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec,
    form_sub_right, sub_eq_add_neg, ← neg_one_smul ℂ (_ • v), form_add_left, form_smul_left,
    form_smul_left, form_smul_right, hm]
  simp only [map_neg, map_one]
  linear_combination h

/-- **Lemma 2.1**, last statement: at the cusp parameter `(2√6/3, 1/√3)` the helix is a horocycle,
and the centre of the horocycle is its ideal endpoint in both directions. -/
theorem cusp_horocycle {γ : ℝ → Fin 3 → ℂ} {V : Fin 3 → ℝ → Fin 3 → ℂ}
    (H : IsHolomorphicHelix (2 * √6 / 3) (1 / √3) γ V) :
    ∃ p, IsHorocycle p γ ∧ TendsToIdeal γ atTop p ∧ TendsToIdeal γ atBot p := by
  have h1 : 0 < 2 * √6 / 3 := by positivity
  have h2 : 0 < 1 / √3 := by positivity
  obtain ⟨σ, ε, hσ, h⟩ := helix_frame H h1 h2
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set m : ℂ := I * σ * (√3 / 3 : ℝ) with hm
  have hm0 : m.re = 0 := by simp [hm]
  set N := cuspN σ with hN
  have hN3 : N ^ 3 = 0 := cusp_nilpotent hσ2
  -- the solution of the system
  have hy : ∀ s, HasDerivAt (fun s : ℝ => ex m s • unip N s *ᵥ e₀)
      (sysMatrix (2 * √6 / 3) (1 / √3) σ *ᵥ (ex m s • unip N s *ᵥ e₀)) s := fun s => by
    have hS : sysMatrix (2 * √6 / 3) (1 / √3) σ = N + m • 1 := by rw [hN, cuspN, hm]; abel
    have hNNN : N *ᵥ N *ᵥ N *ᵥ e₀ = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec, ← sq, ← pow_succ, hN3, zero_mulVec]
    have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := (hasDerivAt_id (s : ℂ)).comp_ofReal
    have hP : HasDerivAt (fun s : ℝ => unip N s *ᵥ e₀) (N *ᵥ e₀ + (s : ℂ) • N *ᵥ N *ᵥ e₀) s := by
      simp only [unip_mulVec]
      refine (((hid.smul_const (N *ᵥ e₀)).const_add e₀).add
        (((hid.pow 2).div_const 2).smul_const (N *ᵥ N *ᵥ e₀))).congr_deriv ?_
      simp
    refine ((hasDerivAt_ex m s).smul hP).congr_deriv ?_
    rw [hS, add_mulVec, smul_mulVec, one_mulVec, mulVec_smul, unip_mulVec]
    simp only [mulVec_add, mulVec_smul, hNNN]
    module
  have hγ := frame_eq_mulVec (fun s => (h s).2.2.2.1) (fun s => (h s).2.2.2.2.1)
    (fun s => (h s).2.2.2.2.2) hy (by rw [ex_zero, unip_zero, one_mulVec, one_smul])
  -- the matrix of the initial frame
  have hF := formMap_frame (H.point 0) (H.form_self_eq 0 0) (h 0).1.1 (H.horizontal 0 0)
    (h 0).1.2.1 (h 0).1.2.2
  set F : Matrix (Fin 3) (Fin 3) ℂ := (of ![γ 0, V 0 0, ε 0])ᵀ with hFdef
  have hFe : ∀ x, frameMap (γ 0) (V 0 0) (ε 0) x = F *ᵥ x := fun x => by
    funext i
    simp [frameMap, hFdef, mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have hFform : ∀ x y, form (F *ᵥ x) (F *ᵥ y) = form x y := fun x y => by
    rw [← hFe, ← hFe, hF.map_form]; rfl
  have hinj : Function.Injective F.mulVec := fun x y hxy => hF.injective (by
    rw [hFe, hFe]; exact hxy)
  have hdet : IsUnit F.det := (isUnit_iff_isUnit_det F).1 (mulVec_injective_iff_isUnit.1 hinj)
  have hFi : F⁻¹ * F = 1 := nonsing_inv_mul F hdet
  have hiF : F * F⁻¹ = 1 := mul_nonsing_inv F hdet
  set N' := F * N * F⁻¹ with hN'
  have hc1 : N' * F = F * N := by rw [hN', mul_assoc, hFi, mul_one]
  have hc2 : N' ^ 2 * F = F * N ^ 2 := by rw [sq, sq, mul_assoc, hc1, ← mul_assoc, hc1, mul_assoc]
  have hc3 : N' ^ 3 * F = F * N ^ 3 := by
    rw [pow_succ, mul_assoc, hc1, ← mul_assoc, hc2, mul_assoc, ← pow_succ]
  have hN'3 : N' ^ 3 = 0 := by
    calc N' ^ 3 = N' ^ 3 * F * F⁻¹ := by rw [mul_assoc, hiF, mul_one]
      _ = 0 := by rw [hc3, hN3, mul_zero, zero_mul]
  have hcv : ∀ x, N' *ᵥ F *ᵥ x = F *ᵥ N *ᵥ x := fun x => by
    rw [mulVec_mulVec, hc1, mulVec_mulVec]
  have hγ0 : F *ᵥ e₀ = γ 0 := by
    rw [← hFe]; simp [frameMap, e₀]
  obtain ⟨b, hb, hNe⟩ := cuspN_eq σ
  have hb0 : (b : ℂ) ≠ 0 := by
    have : b ≠ 0 := fun h0 => by rw [h0] at hb; norm_num at hb
    exact_mod_cast this
  have hq2 : (N *ᵥ N *ᵥ e₀) 2 = b := by
    rw [hN, hNe]; simp [e₀, mulVec, dotProduct, Fin.sum_univ_three]
  have hN'0 : N' ≠ 0 := fun h0 => by
    have h3 := hcv (N *ᵥ e₀)
    rw [h0, zero_mulVec, ← mulVec_zero F] at h3
    exact hb0 (by rw [← hq2, ← hinj h3]; rfl)
  have hskew : ∀ v w, form (N' *ᵥ v) w = -form v (N' *ᵥ w) := fun v w => by
    have e : ∀ x, x = F *ᵥ F⁻¹ *ᵥ x := fun x => by rw [mulVec_mulVec, hiF, one_mulVec]
    rw [e v, e w, hcv, hcv, hFform, hFform, cuspN_skew]
  have hN4 : ∀ x, N *ᵥ N *ᵥ N *ᵥ x = 0 := fun x => by
    rw [mulVec_mulVec, mulVec_mulVec, ← sq, ← pow_succ, hN3, zero_mulVec]
  have hp0 : F *ᵥ N *ᵥ N *ᵥ e₀ ≠ 0 := fun h0 => by
    rw [← mulVec_zero F] at h0
    exact hb0 (by rw [← hq2, hinj h0]; rfl)
  have hpp : form (F *ᵥ N *ᵥ N *ᵥ e₀) (F *ᵥ N *ᵥ N *ᵥ e₀) = 0 := by
    rw [hFform, cuspN_skew, hN4]; simp [form]
  have horb : ∀ s, γ s = ex m s • unip N' s *ᵥ γ 0 := fun s => by
    rw [hγ s, hFe, mulVec_smul, unip_mulVec, unip_mulVec, ← hγ0]
    simp only [hcv, mulVec_add, mulVec_smul]
  have hnorm : ∀ s, ‖ex m s‖ = 1 := fun s => by rw [norm_ex, hm0, zero_mul, Real.exp_zero]
  have hnorm' : ∀ s, ‖ex (-m) s‖ ≤ 1 := fun s => by
    rw [norm_ex, neg_re, hm0, neg_zero, zero_mul, Real.exp_zero]
  -- the ideal endpoint
  have hend : ∀ (l : Filter ℝ) [l.NeBot], Tendsto (fun s : ℝ => |s|) l atTop →
      TendsToIdeal γ l (F *ᵥ N *ᵥ N *ᵥ e₀) := fun l _ hl => by
    have t1 : Tendsto (fun s : ℝ => (s : ℂ)⁻¹) l (𝓝 0) := by
      simpa using tendsto_inv_mul hl (f := fun _ => 1) (M := 1) (by simp)
    refine tendsToIdeal_of H.point (c := fun s => 2 * ((s : ℂ)⁻¹ * ((s : ℂ)⁻¹ * ex (-m) s))) ?_ ?_
      hp0
    · simpa using (t1.mul (tendsto_inv_mul hl hnorm')).const_mul 2
    · have t2 : Tendsto (fun s : ℝ => (2 * ((s : ℂ)⁻¹ * (s : ℂ)⁻¹)) • γ 0 +
          (2 * (s : ℂ)⁻¹) • F *ᵥ N *ᵥ e₀ + (1 : ℂ) • F *ᵥ N *ᵥ N *ᵥ e₀) l
          (𝓝 ((2 * (0 * 0) : ℂ) • γ 0 + (2 * 0 : ℂ) • F *ᵥ N *ᵥ e₀ +
            (1 : ℂ) • F *ᵥ N *ᵥ N *ᵥ e₀)) :=
        ((((t1.mul t1).const_mul 2).smul_const _).add ((t1.const_mul 2).smul_const _)).add
          tendsto_const_nhds
      simp only [mul_zero, zero_smul, one_smul, zero_add] at t2
      refine t2.congr' ?_
      filter_upwards [hl.eventually_gt_atTop 0] with s hs
      have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast abs_pos.1 hs
      have hself : ex (-m) s * ex m s = 1 := by rw [ex_mul, sub_self]; simp [ex]
      rw [horb s, unip_mulVec, ← hγ0, hcv, hcv]
      simp only [smul_add, smul_smul]
      conv_lhs => arg 2; rw [← one_smul ℂ (F *ᵥ N *ᵥ N *ᵥ e₀)]
      refine comb_congr ?_ ?_ ?_
      · field_simp
        linear_combination -hself
      · field_simp
        linear_combination -hself
      · field_simp
        linear_combination -hself
  refine ⟨_, isHorocycle_unip hN'3 hN'0 hskew hp0 hpp ?_ fun s => ⟨_, hnorm s, horb s⟩,
    hend _ tendsto_abs_atTop_atTop, hend _ tendsto_abs_atBot_atTop⟩
  rw [hcv, hN4, mulVec_zero]

end ShadowLine
