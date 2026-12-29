/-
"The Astroid Tower", Proposition 5.2 (the Laurent two-mode tower): the boundary image of
`w = az + bz^{1-ν}` has cusps exactly when `a = (ν-1)b`, and the level `|z| = 3^{-1/4}` of Amstein's
map is the four-petal rose. The first sentence of the proposition is in `Curves.lean`, the capacity
in `Capacity.lean`.

A cusp is a parameter value at which the unit tangent jumps to its opposite. For `a = (ν-1)b` the
derivative factors as `-2a sin(νθ/2) e^{i(1-ν/2)θ}`, a real factor with simple zeros times a unit
vector.
-/
import AstroidTower.Curves
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace AstroidTower

open Complex Filter Topology Set
open scoped Real

/-- The curve `γ` has a cusp at `θ`: the unit tangent has limits from both sides, and they are
opposite. -/
def HasCusp (γ : ℝ → ℂ) (θ : ℝ) : Prop :=
  ∃ T : ℂ, T ≠ 0 ∧ Tendsto (fun x => deriv γ x / ‖deriv γ x‖) (𝓝[>] θ) (𝓝 T) ∧
    Tendsto (fun x => deriv γ x / ‖deriv γ x‖) (𝓝[<] θ) (𝓝 (-T))

lemma hasCusp_of_pos {γ E : ℝ → ℂ} {σ : ℝ → ℝ} {θ s : ℝ} (hd : ∀ x, deriv γ x = σ x * E x)
    (hE : Continuous E) (hE1 : ∀ x, ‖E x‖ = 1) (hσ : HasDerivAt σ s θ) (hs : 0 < s)
    (h0 : σ θ = 0) : HasCusp γ θ := by
  have h1 := eventually_nhdsWithin_sign_eq_of_deriv_pos (by rw [hσ.deriv]; exact hs) h0
  refine ⟨E θ, fun h => ?_, ?_, ?_⟩
  · have := hE1 θ; rw [h, norm_zero] at this; exact zero_ne_one this
  · refine (hE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with x hx hx'
    have hx' : θ < x := hx'
    rw [sign_pos (sub_pos.2 hx'), sign_eq_one_iff] at hx
    rw [hd, norm_mul, hE1, mul_one, Complex.norm_real, Real.norm_of_nonneg hx.le]
    have : (σ x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    field_simp
  · refine (hE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).neg.congr' ?_
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with x hx hx'
    have hx' : x < θ := hx'
    rw [sign_neg (sub_neg.2 hx'), sign_eq_neg_one_iff] at hx
    rw [hd, norm_mul, hE1, mul_one, Complex.norm_real, Real.norm_of_nonpos hx.le]
    have : (σ x : ℂ) ≠ 0 := by exact_mod_cast hx.ne
    push_cast
    field_simp

/-- A curve with derivative `σ E`, where `E` is a continuous unit vector and `σ` is real with a
simple zero at `θ`, has a cusp at `θ`. -/
lemma hasCusp_of {γ E : ℝ → ℂ} {σ : ℝ → ℝ} {θ s : ℝ} (hd : ∀ x, deriv γ x = σ x * E x)
    (hE : Continuous E) (hE1 : ∀ x, ‖E x‖ = 1) (hσ : HasDerivAt σ s θ) (hs : s ≠ 0)
    (h0 : σ θ = 0) : HasCusp γ θ := by
  rcases lt_or_gt_of_ne hs with hs | hs
  · exact hasCusp_of_pos (σ := fun x => -σ x) (E := fun x => -E x)
      (fun x => by rw [hd]; push_cast; ring) hE.neg (fun x => by rw [norm_neg, hE1])
      hσ.fun_neg (neg_pos.2 hs) (by rw [h0, neg_zero])
  · exact hasCusp_of_pos hd hE hE1 hσ hs h0

lemma not_hasCusp {γ : ℝ → ℂ} {θ : ℝ} (hc : ContinuousAt (deriv γ) θ) (h : deriv γ θ ≠ 0) :
    ¬ HasCusp γ θ := by
  rintro ⟨T, hT, h1, h2⟩
  have h3 : ContinuousAt (fun x => deriv γ x / ‖deriv γ x‖) θ :=
    hc.div (continuous_ofReal.continuousAt.comp hc.norm)
      (by exact_mod_cast (norm_pos_iff.2 h).ne')
  have e1 := tendsto_nhds_unique h1 (h3.tendsto.mono_left nhdsWithin_le_nhds)
  have e2 := tendsto_nhds_unique h2 (h3.tendsto.mono_left nhdsWithin_le_nhds)
  rw [← e1] at e2
  exact hT (self_eq_neg.1 e2.symm)

/-- The boundary image `θ ↦ w(e^{iθ})` of the two-mode map `w = az + bz^{1-ν}`. -/
noncomputable def twoMode (a b : ℝ) (ν : ℕ) (θ : ℝ) : ℂ :=
  a * exp (θ * I) + b * exp (θ * I) ^ (1 - ν : ℤ)

lemma twoMode_eq (a b : ℝ) (ν : ℕ) (θ : ℝ) :
    twoMode a b ν θ = a * exp (θ * I) + b * exp ((1 - ν) * θ * I) := by
  rw [twoMode, ← Complex.exp_int_mul]; push_cast; ring_nf

lemma deriv_twoMode (a b : ℝ) (ν : ℕ) (θ : ℝ) : deriv (twoMode a b ν) θ =
    I * (a * exp (θ * I) - (ν - 1) * b * exp ((1 - ν) * θ * I)) := by
  have h1 : HasDerivAt (fun x : ℝ => exp (x * I)) (exp (θ * I) * I) θ := by
    simpa using ((hasDerivAt_id (θ : ℂ)).mul_const I).cexp.comp_ofReal
  have h2 : HasDerivAt (fun x : ℝ => exp ((1 - ν) * x * I)) (exp ((1 - ν) * θ * I) *
      ((1 - ν) * I)) θ := by
    simpa using (((hasDerivAt_id (θ : ℂ)).const_mul (1 - ν : ℂ)).mul_const I).cexp.comp_ofReal
  have h3 := (h1.const_mul (a : ℂ)).fun_add (h2.const_mul (b : ℂ))
  have e : twoMode a b ν = fun x : ℝ => (a : ℂ) * exp (x * I) + b * exp ((1 - ν) * x * I) :=
    funext (twoMode_eq a b ν)
  rw [e, h3.deriv]; ring

lemma deriv_twoMode_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {ν : ℕ} (hν : 2 ≤ ν)
    (h : a ≠ (ν - 1) * b) (θ : ℝ) : deriv (twoMode a b ν) θ ≠ 0 := by
  have h2 : (2 : ℝ) ≤ ν := by exact_mod_cast hν
  rw [deriv_twoMode]
  intro h0
  have h1 : (a : ℂ) * exp (θ * I) = (((ν - 1) * b : ℝ) : ℂ) * exp (((1 - ν) * θ : ℝ) * I) := by
    have := (mul_eq_zero.1 h0).resolve_left I_ne_zero
    push_cast; linear_combination this
  have h3 := congrArg norm h1
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one,
    mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha.le,
    Real.norm_of_nonneg (mul_nonneg (by linarith) hb.le)] at h3
  exact h h3

lemma continuous_deriv_twoMode (a b : ℝ) (ν : ℕ) : Continuous (deriv (twoMode a b ν)) := by
  rw [funext (deriv_twoMode a b ν)]; fun_prop

/-- For `a = (ν-1)b` the derivative is `-2a sin(νθ/2) e^{i(1-ν/2)θ}`. -/
lemma deriv_twoMode_balanced (b : ℝ) (ν : ℕ) (θ : ℝ) : deriv (twoMode ((ν - 1) * b) b ν) θ =
    ((-2 * ((ν - 1) * b) * Real.sin (ν * θ / 2) : ℝ) : ℂ) * exp (((1 - ν / 2) * θ : ℝ) * I) := by
  have e1 : exp (θ * I) = exp (((1 - ν / 2) * θ : ℝ) * I) * exp ((ν * θ / 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : exp ((1 - ν) * θ * I) =
      exp (((1 - ν / 2) * θ : ℝ) * I) * exp ((-(ν * θ / 2) : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [deriv_twoMode, e1, e2, Complex.exp_mul_I ((ν * θ / 2 : ℝ) : ℂ),
    Complex.exp_mul_I ((-(ν * θ / 2) : ℝ) : ℂ), ← Complex.ofReal_cos, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  linear_combination (2 * (ν - 1) * b * sin (ν * θ / 2) * exp ((1 - ν / 2) * θ * I)) * I_sq

/-- For `a = (ν-1)b > 0`, `ν ≥ 2`, the cusps are at the `ν`-th roots of unity. -/
theorem hasCusp_iff {b : ℝ} (hb : 0 < b) {ν : ℕ} (hν : 2 ≤ ν) (θ : ℝ) :
    HasCusp (twoMode ((ν - 1) * b) b ν) θ ↔ exp (θ * I) ^ ν = 1 := by
  have h2 : (2 : ℝ) ≤ ν := by exact_mod_cast hν
  have ha : 0 < (ν - 1) * b := mul_pos (by linarith) hb
  have key : exp (θ * I) ^ ν = 1 ↔ Real.sin (ν * θ / 2) = 0 := by
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff, Real.sin_eq_zero_iff]
    refine exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
    · have h3 : ((ν * θ : ℝ) : ℂ) * I = ((n * (2 * π) : ℝ) : ℂ) * I := by
        push_cast; linear_combination h
      have h4 := Complex.ofReal_injective (mul_right_cancel₀ I_ne_zero h3)
      linarith
    · have h3 : (ν : ℂ) * θ = n * (2 * π) := by
        have : (ν * θ : ℝ) = n * (2 * π) := by linarith
        exact_mod_cast this
      linear_combination I * h3
  rw [key]
  constructor
  · intro h
    by_contra h0
    refine not_hasCusp (continuous_deriv_twoMode _ _ _).continuousAt ?_ h
    rw [deriv_twoMode_balanced]
    refine mul_ne_zero ?_ (exp_ne_zero _)
    exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') h0
  · intro h0
    have hd : HasDerivAt (fun x : ℝ => -2 * ((ν - 1) * b) * Real.sin (ν * x / 2))
        (-2 * ((ν - 1) * b) * (Real.cos (ν * θ / 2) * (ν / 2))) θ := by
      have h1 : HasDerivAt (fun x : ℝ => ν * x / 2) (ν / 2 : ℝ) θ := by
        simpa using ((hasDerivAt_id θ).const_mul (ν : ℝ)).div_const 2
      exact h1.sin.const_mul _
    refine hasCusp_of (deriv_twoMode_balanced b ν) (by fun_prop)
      (fun x => Complex.norm_exp_ofReal_mul_I _) hd ?_ (by rw [h0, mul_zero])
    have hc : Real.cos (ν * θ / 2) ≠ 0 := by
      intro hc
      have := Real.sin_sq_add_cos_sq (ν * θ / 2)
      rw [h0, hc] at this; norm_num at this
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') (mul_ne_zero hc (by positivity))

/-- **Proposition 5.2**, the cusp criterion: for `a, b > 0` and `ν ≥ 2` the boundary image of
`w = az + bz^{1-ν}` has a cusp if and only if `a = (ν-1)b`. -/
theorem cusp_criterion {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {ν : ℕ} (hν : 2 ≤ ν) :
    (∃ θ, HasCusp (twoMode a b ν) θ) ↔ a = (ν - 1) * b := by
  constructor
  · rintro ⟨θ, h⟩
    by_contra hne
    exact not_hasCusp (continuous_deriv_twoMode a b ν).continuousAt
      (deriv_twoMode_ne ha hb hν hne θ) h
  · rintro rfl
    exact ⟨0, (hasCusp_iff hb hν 0).2 (by simp)⟩

/-- In the balanced case the boundary image has exactly `ν` cusps. -/
theorem ncard_cusps {b : ℝ} (hb : 0 < b) {ν : ℕ} (hν : 2 ≤ ν) :
    (twoMode ((ν - 1) * b) b ν '' {θ | HasCusp (twoMode ((ν - 1) * b) b ν) θ}).ncard = ν := by
  have hν0 : 0 < ν := by omega
  have e : twoMode ((ν - 1) * b) b ν '' {θ | HasCusp (twoMode ((ν - 1) * b) b ν) θ} =
      (fun ζ : ℂ => ((ν * b : ℝ) : ℂ) * ζ) '' (Polynomial.nthRootsFinset ν (1 : ℂ) : Set ℂ) := by
    have hval : ∀ θ : ℝ, exp (θ * I) ^ ν = 1 →
        twoMode ((ν - 1) * b) b ν θ = ((ν * b : ℝ) : ℂ) * exp (θ * I) := by
      intro θ h
      rw [twoMode, zpow_sub₀ (exp_ne_zero _), zpow_one, zpow_natCast, h]
      push_cast; ring
    ext w
    constructor
    · rintro ⟨θ, h, rfl⟩
      have h1 := (hasCusp_iff hb hν θ).1 h
      exact ⟨exp (θ * I), by simpa [Polynomial.mem_nthRootsFinset hν0] using h1, (hval θ h1).symm⟩
    · rintro ⟨ζ, h, rfl⟩
      have h1 : ζ ^ ν = 1 := by simpa [Polynomial.mem_nthRootsFinset hν0] using h
      obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff ζ).1 (norm_eq_one_of_pow_eq_one h1 hν0.ne')
      exact ⟨θ, (hasCusp_iff hb hν θ).2 h1, hval θ h1⟩
  have hb' : ((ν * b : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < ν * b := mul_pos (by exact_mod_cast hν0) hb
    exact_mod_cast this.ne'
  rw [e, Set.ncard_image_of_injective _ (mul_right_injective₀ hb'), Set.ncard_coe_finset,
    (Complex.isPrimitiveRoot_exp ν hν0.ne').card_nthRootsFinset]

/-- The boundary image of the case `a = (ν-1)/ν`, `b = 1/ν` is the `ν`-cusped hypocycloid, so for
`ν ≥ 2` the hypocycloid has exactly `ν` cusps. -/
theorem hypocycloid_cusps {ν : ℕ} (hν : 2 ≤ ν) :
    twoMode ((ν - 1) * (1 / ν)) (1 / ν) ν = rolling 1 (1 / ν) ∧
      (rolling 1 (1 / ν) '' {θ | HasCusp (rolling 1 (1 / ν)) θ}).ncard = ν := by
  have hν0 : ν ≠ 0 := by omega
  have h : twoMode ((ν - 1) * (1 / ν)) (1 / ν) ν = rolling 1 (1 / ν) := by
    funext θ
    rw [← laurent_exp hν0, twoMode, laurent]; push_cast; ring
  refine ⟨h, ?_⟩
  rw [← h]
  exact ncard_cusps (one_div_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hν0)) hν

/-- **Proposition 5.2**, the rose: Amstein's map `w₄ = ¼(3z + z⁻³)` sends the circle
`|z| = 3^{-1/4}` onto the four-petal rose `r = 3/(2·3^{1/4}) cos 2θ`. -/
theorem rose_level : laurent 4 '' Metric.sphere 0 (3 ^ (-(1 / 4) : ℝ)) =
    Set.range fun θ : ℝ =>
      ((3 / (2 * 3 ^ (1 / 4 : ℝ)) * Real.cos (2 * θ) : ℝ) : ℂ) * exp (θ * I) := by
  set q : ℝ := 3 ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq4 : q ^ 4 = 3 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hr : (3 : ℝ) ^ (-(1 / 4) : ℝ) = q⁻¹ := Real.rpow_neg (by norm_num) _
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hq4c : (q : ℂ) ^ 4 = 3 := by exact_mod_cast hq4
  have key : ∀ θ : ℝ, laurent 4 (((q⁻¹ : ℝ) : ℂ) * exp ((-θ : ℝ) * I)) =
      ((3 / (2 * q) * Real.cos (2 * θ) : ℝ) : ℂ) * exp (θ * I) := by
    intro θ
    have e1 : (((q⁻¹ : ℝ) : ℂ) * exp ((-θ : ℝ) * I)) ^ (1 - (4 : ℕ) : ℤ) =
        q ^ 3 * exp ((2 * θ : ℝ) * I) * exp (θ * I) := by
      have : (1 - (4 : ℕ) : ℤ) = -(3 : ℕ) := by norm_num
      rw [this, zpow_neg, zpow_natCast, mul_pow, ← Complex.exp_nat_mul, mul_inv, ← Complex.exp_neg,
        mul_assoc, ← Complex.exp_add]
      push_cast
      rw [inv_pow, inv_inv]; congr 2; ring
    have e2 : exp ((-θ : ℝ) * I) = exp ((-(2 * θ) : ℝ) * I) * exp (θ * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [laurent, e1, e2, Complex.exp_mul_I ((2 * θ : ℝ) : ℂ),
      Complex.exp_mul_I ((-(2 * θ) : ℝ) : ℂ), ← Complex.ofReal_cos, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    have e3 : ((q⁻¹ : ℝ) : ℂ) = (q : ℂ) ^ 3 / 3 := by
      push_cast; field_simp; linear_combination -hq4c
    have e4 : ((3 / (2 * q) * Real.cos (2 * θ) : ℝ) : ℂ) =
        (q : ℂ) ^ 3 / 2 * (Real.cos (2 * θ) : ℝ) := by
      have : (3 / (2 * q) : ℝ) = q ^ 3 / 2 := by field_simp; linarith
      rw [this]; push_cast; ring
    rw [e3, e4]; push_cast; ring
  rw [hr]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    have h1 : z = ((q⁻¹ : ℝ) : ℂ) * exp ((-(-arg z) : ℝ) * I) := by
      rw [← hz, neg_neg]; exact (norm_mul_exp_arg_mul_I z).symm
    exact ⟨-arg z, (key _).symm.trans (congrArg _ h1.symm)⟩
  · rintro ⟨θ, rfl⟩
    refine ⟨((q⁻¹ : ℝ) : ℂ) * exp ((-θ : ℝ) * I), ?_, key θ⟩
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hq0).le]

end AstroidTower
