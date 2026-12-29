/-
"The Astroid Tower", Proposition 5.3 (the Skarabäe): the pedal of the regular astroid of tangent
length `l = 2a` with respect to a point at distance `c` on the bisector of the cusp tangents. It has
the polar equation `ρ = a cos 2ω - c cos ω`, its equation is of degree 6 with a quadruple point at
the pole, and it has cusps at the two cyclic points.

The proposition is quoted from Loria in the paper, without proof. The pedal is defined by feet of
perpendiculars on tangent lines. At a cusp the tangent line is the limit of the tangent lines
nearby.
-/
import AstroidTower.Curves
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace AstroidTower

open Complex Filter Topology Set
open scoped Real

/-! ### Tangent lines and pedals -/

/-- `T` is a direction of the tangent line of `γ` at the parameter `φ`: the directions of the
tangents at the parameters `x ≠ φ` tend to the direction of `T`, up to sign. This makes sense at
regular points and at cusps. -/
def IsTangentDir (γ : ℝ → ℂ) (φ : ℝ) (T : ℂ) : Prop :=
  T ≠ 0 ∧ Tendsto (fun x => (deriv γ x * starRingEnd ℂ T).im / ‖deriv γ x‖) (𝓝[≠] φ) (𝓝 0)

/-- At a regular point the tangent directions are the real multiples of the derivative. -/
lemma isTangentDir_iff {γ : ℝ → ℂ} {φ : ℝ} (hc : ContinuousAt (deriv γ) φ) (h : deriv γ φ ≠ 0)
    (T : ℂ) : IsTangentDir γ φ T ↔ T ≠ 0 ∧ (deriv γ φ * starRingEnd ℂ T).im = 0 := by
  refine and_congr_right fun _ => ?_
  have h1 : Tendsto (fun x => (deriv γ x * starRingEnd ℂ T).im / ‖deriv γ x‖) (𝓝[≠] φ)
      (𝓝 ((deriv γ φ * starRingEnd ℂ T).im / ‖deriv γ φ‖)) :=
    ((continuous_im.continuousAt.comp (hc.mul continuousAt_const)).div hc.norm
      (norm_ne_zero_iff.2 h)).tendsto.mono_left nhdsWithin_le_nhds
  constructor
  · intro h2
    exact (div_eq_zero_iff.1 (tendsto_nhds_unique h1 h2)).resolve_right (norm_ne_zero_iff.2 h)
  · intro h2; rwa [h2, zero_div] at h1

/-- The pedal of `γ` with respect to `P`: the feet of the perpendiculars from `P` to the tangent
lines of `γ`. -/
def pedal (γ : ℝ → ℂ) (P : ℂ) : Set ℂ :=
  {Q | ∃ (φ : ℝ) (T : ℂ), IsTangentDir γ φ T ∧ (∃ t : ℝ, Q = γ φ + t * T) ∧
    ((Q - P) * starRingEnd ℂ T).re = 0}

/-- The foot of the perpendicular from `P` to the line through `X` with unit direction `u`. -/
lemma foot_iff {u : ℂ} (hu : u * starRingEnd ℂ u = 1) (X P Q : ℂ) :
    ((∃ s : ℝ, Q = X + s * u) ∧ ((Q - P) * starRingEnd ℂ u).re = 0) ↔
      Q = P + (((X - P) * starRingEnd ℂ u).im : ℝ) * (I * u) := by
  set d := (X - P) * starRingEnd ℂ u with hd
  have hX : X = P + d * u := by rw [hd]; linear_combination (-(X - P)) * hu
  have hd' : d = d.re + d.im * I := (Complex.re_add_im d).symm
  constructor
  · rintro ⟨⟨s, rfl⟩, h⟩
    have e : (X + s * u - P) * starRingEnd ℂ u = d + s := by
      rw [hd]; linear_combination (s : ℂ) * hu
    rw [e, Complex.add_re, Complex.ofReal_re] at h
    have hs : (s : ℂ) = -d.re := by exact_mod_cast (by linarith : s = -d.re)
    rw [hs, hX]; nth_rw 1 [hd']; ring
  · rintro rfl
    refine ⟨⟨-d.re, ?_⟩, ?_⟩
    · push_cast; linear_combination -hX - u * hd'
    · have e : (P + (d.im : ℝ) * (I * u) - P) * starRingEnd ℂ u = (d.im : ℝ) * I := by
        linear_combination ((d.im : ℝ) * I) * hu
      rw [e, Complex.re_ofReal_mul, I_re, mul_zero]

/-! ### The astroid -/

/-- The regular astroid `(l cos³ φ, l sin³ φ)`. -/
noncomputable def astroidCurve (l φ : ℝ) : ℂ := ⟨l * Real.cos φ ^ 3, l * Real.sin φ ^ 3⟩

lemma astroidCurve_one (φ : ℝ) : astroidCurve 1 φ ∈ astroid := by
  rw [astroid_eq_range]
  exact ⟨φ, by rw [astroidCurve, one_mul, one_mul]⟩

lemma exp_neg_mul_I (φ : ℝ) : exp ((-φ : ℝ) * I) = ⟨Real.cos φ, -Real.sin φ⟩ := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]

lemma hasDerivAt_astroidCurve (l φ : ℝ) : HasDerivAt (astroidCurve l)
    ((-(3 * l / 2) * Real.sin (2 * φ) : ℝ) * exp ((-φ : ℝ) * I)) φ := by
  have h1 : HasDerivAt (fun x : ℝ => l * Real.cos x ^ 3)
      (l * (3 * Real.cos φ ^ 2 * -Real.sin φ)) φ := by
    simpa using ((Real.hasDerivAt_cos φ).pow 3).const_mul l
  have h2 : HasDerivAt (fun x : ℝ => l * Real.sin x ^ 3)
      (l * (3 * Real.sin φ ^ 2 * Real.cos φ)) φ := by
    simpa using ((Real.hasDerivAt_sin φ).pow 3).const_mul l
  have h3 := h1.ofReal_comp.fun_add (h2.ofReal_comp.mul_const I)
  have e : astroidCurve l = fun x : ℝ =>
      ((l * Real.cos x ^ 3 : ℝ) : ℂ) + ((l * Real.sin x ^ 3 : ℝ) : ℂ) * I := by
    funext x; exact (Complex.mk_eq_add_mul_I _ _)
  rw [e]
  refine h3.congr_deriv ?_
  rw [exp_neg_mul_I, Complex.mk_eq_add_mul_I, Real.sin_two_mul]
  push_cast; ring

lemma sin_two_mul_ne (φ : ℝ) : ∀ᶠ x in 𝓝[≠] φ, Real.sin (2 * x) ≠ 0 := by
  have hd : HasDerivAt (fun x : ℝ => Real.sin (2 * x)) (Real.cos (2 * φ) * 2) φ := by
    simpa using ((hasDerivAt_id φ).const_mul 2).sin
  by_cases h : Real.sin (2 * φ) = 0
  · refine hd.eventually_ne (mul_ne_zero (fun hc => ?_) two_ne_zero)
    have := Real.sin_sq_add_cos_sq (2 * φ)
    rw [h, hc] at this; norm_num at this
  · exact nhdsWithin_le_nhds (hd.continuousAt.eventually_ne h)

/-- The tangent line of the astroid at every `φ`, cusps included, has the direction `e^{-iφ}`. -/
lemma isTangentDir_astroid {l : ℝ} (hl : l ≠ 0) (φ : ℝ) (T : ℂ) :
    IsTangentDir (astroidCurve l) φ T ↔ ∃ r : ℝ, r ≠ 0 ∧ T = r * exp ((-φ : ℝ) * I) := by
  have hu : exp ((-φ : ℝ) * I) * starRingEnd ℂ (exp ((-φ : ℝ) * I)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
  have key : Tendsto (fun x => (deriv (astroidCurve l) x * starRingEnd ℂ T).im /
      ‖deriv (astroidCurve l) x‖) (𝓝[≠] φ) (𝓝 0) ↔
        (exp ((-φ : ℝ) * I) * starRingEnd ℂ T).im = 0 := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have h1 : Tendsto (fun x : ℝ => |(exp ((-x : ℝ) * I) * starRingEnd ℂ T).im|) (𝓝[≠] φ)
        (𝓝 |(exp ((-φ : ℝ) * I) * starRingEnd ℂ T).im|) := by
      have : Continuous fun x : ℝ => |(exp ((-x : ℝ) * I) * starRingEnd ℂ T).im| := by fun_prop
      exact (this.tendsto φ).mono_left nhdsWithin_le_nhds
    have h2 : (abs ∘ fun x => (deriv (astroidCurve l) x * starRingEnd ℂ T).im /
        ‖deriv (astroidCurve l) x‖) =ᶠ[𝓝[≠] φ]
          fun x : ℝ => |(exp ((-x : ℝ) * I) * starRingEnd ℂ T).im| := by
      filter_upwards [sin_two_mul_ne φ] with x hx
      have hσ : -(3 * l / 2) * Real.sin (2 * x) ≠ 0 :=
        mul_ne_zero (by simpa using hl) hx
      simp only [Function.comp]
      rw [(hasDerivAt_astroidCurve l x).deriv, mul_assoc, Complex.im_ofReal_mul, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_mul, abs_abs, mul_div_cancel_left₀ _ (abs_ne_zero.2 hσ)]
    rw [tendsto_congr' h2]
    constructor
    · intro h; exact abs_eq_zero.1 (tendsto_nhds_unique h1 h)
    · intro h; rwa [h, abs_zero] at h1
  rw [IsTangentDir, key]
  constructor
  · rintro ⟨hT, h⟩
    set w := exp ((-φ : ℝ) * I) * starRingEnd ℂ T with hw
    have hwr : w = (w.re : ℂ) := by apply Complex.ext <;> simp [h]
    have hT2 : T = starRingEnd ℂ w * exp ((-φ : ℝ) * I) := by
      rw [hw, map_mul, Complex.conj_conj]; linear_combination (-T) * hu
    refine ⟨w.re, fun h0 => hT ?_, ?_⟩
    · rw [hT2, hwr, h0]; simp
    · nth_rw 1 [hT2]; rw [hwr, Complex.conj_ofReal, Complex.ofReal_re]
  · rintro ⟨r, hr, rfl⟩
    refine ⟨mul_ne_zero (by exact_mod_cast hr) (exp_ne_zero _), ?_⟩
    rw [map_mul, Complex.conj_ofReal, mul_left_comm, hu, mul_one, Complex.ofReal_im]

/-- The tangent length: the tangent line at `φ` meets the axes in `(l cos φ, 0)` and
`(0, l sin φ)`, two points at distance `l`. -/
theorem astroid_tangent_length {l : ℝ} (hl : 0 < l) (φ : ℝ) :
    ((l * Real.cos φ : ℝ) : ℂ) =
        astroidCurve l φ + ((l * Real.sin φ ^ 2 : ℝ) : ℂ) * exp ((-φ : ℝ) * I) ∧
      ((l * Real.sin φ : ℝ) : ℂ) * I =
        astroidCurve l φ + ((-(l * Real.cos φ ^ 2) : ℝ) : ℂ) * exp ((-φ : ℝ) * I) ∧
      dist ((l * Real.cos φ : ℝ) : ℂ) (((l * Real.sin φ : ℝ) : ℂ) * I) = l := by
  have h := Real.sin_sq_add_cos_sq φ
  refine ⟨?_, ?_, ?_⟩
  · rw [exp_neg_mul_I]
    apply Complex.ext
    · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, astroidCurve]
      linear_combination -(l * Real.cos φ) * h
    · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, astroidCurve]; ring
  · rw [exp_neg_mul_I]
    apply Complex.ext
    · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, I_re, astroidCurve]; ring
    · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, I_im, astroidCurve]
      linear_combination -(l * Real.sin φ) * h
  · have e : ((l * Real.cos φ : ℝ) : ℂ) - ((l * Real.sin φ : ℝ) : ℂ) * I =
        l * exp ((-φ : ℝ) * I) := by
      rw [exp_neg_mul_I, Complex.mk_eq_add_mul_I]; push_cast; ring
    rw [dist_eq_norm, e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hl.le]

/-! ### The pedal -/

/-- The point at the distance `c` from the centre on the bisector `y = x` of the cusp tangents (the
two axes). -/
noncomputable def bisectorPoint (c : ℝ) : ℂ := c * exp ((π / 4 : ℝ) * I)

/-- The curve with polar equation `ρ = a cos 2ω - c cos ω`, `ρ` with either sign. -/
noncomputable def skarabae (a c : ℝ) : Set ℂ :=
  Set.range fun ω : ℝ => ((a * Real.cos (2 * ω) - c * Real.cos ω : ℝ) : ℂ) * exp (ω * I)

/-- **Proposition 5.3** (Skarabäe): the pedal of the regular astroid of tangent length `l = 2a` with
respect to the point `P` at distance `c` on the bisector has, with pole `P` and the bisector as
polar axis, the equation `ρ = a cos 2ω - c cos ω`. -/
theorem pedal_astroid {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    pedal (astroidCurve (2 * a)) (bisectorPoint c) =
      (fun z => bisectorPoint c + exp ((π / 4 : ℝ) * I) * z) '' skarabae a c := by
  have hu : ∀ φ : ℝ, exp ((-φ : ℝ) * I) * starRingEnd ℂ (exp ((-φ : ℝ) * I)) = 1 := fun φ => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
  have hcon : ∀ φ : ℝ, starRingEnd ℂ (exp ((-φ : ℝ) * I)) = exp (φ * I) := fun φ => by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, conj_I]; congr 1; push_cast; ring
  -- the foot of the perpendicular on the tangent at `φ = π/4 - ω`
  have key : ∀ ω : ℝ, bisectorPoint c + ((((astroidCurve (2 * a) (π / 4 - ω) - bisectorPoint c) *
      starRingEnd ℂ (exp ((-(π / 4 - ω) : ℝ) * I))).im : ℝ) : ℂ) *
        (I * exp ((-(π / 4 - ω) : ℝ) * I)) =
      bisectorPoint c + exp ((π / 4 : ℝ) * I) *
        (((a * Real.cos (2 * ω) - c * Real.cos ω : ℝ) : ℂ) * exp (ω * I)) := by
    intro ω
    set φ := π / 4 - ω with hφ
    have e1 : ((astroidCurve (2 * a) φ - bisectorPoint c) * starRingEnd ℂ (exp ((-φ : ℝ) * I))).im =
        a * Real.cos (2 * ω) - c * Real.cos ω := by
      have h1 : (astroidCurve (2 * a) φ * exp (φ * I)).im = a * Real.sin (2 * φ) := by
        rw [Complex.mul_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, astroidCurve,
          Real.sin_two_mul]
        linear_combination (2 * a * Real.sin φ * Real.cos φ) * Real.sin_sq_add_cos_sq φ
      have h2 : (bisectorPoint c * exp (φ * I)).im = c * Real.sin (π / 4 + φ) := by
        have : bisectorPoint c * exp (φ * I) = c * exp ((π / 4 + φ : ℝ) * I) := by
          rw [bisectorPoint, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [this, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      rw [hcon, sub_mul, Complex.sub_im, h1, h2, hφ,
        show 2 * (π / 4 - ω) = π / 2 - 2 * ω by ring, Real.sin_pi_div_two_sub,
        show π / 4 + (π / 4 - ω) = π / 2 - ω by ring, Real.sin_pi_div_two_sub]
    have e2 : I * exp ((-φ : ℝ) * I) = exp ((π / 4 : ℝ) * I) * exp (ω * I) := by
      have h1 : I * exp ((-φ : ℝ) * I) = exp (π / 2 * I) * exp ((-φ : ℝ) * I) := by
        rw [Complex.exp_pi_div_two_mul_I]
      rw [h1, ← Complex.exp_add, ← Complex.exp_add, hφ]
      congr 1; push_cast; ring
    rw [e1, e2]; ring
  ext Q
  constructor
  · rintro ⟨φ, T, hT, ⟨t, ht⟩, h⟩
    obtain ⟨r, hr, rfl⟩ := (isTangentDir_astroid (mul_ne_zero two_ne_zero ha) φ T).1 hT
    have h1 : ((Q - bisectorPoint c) * starRingEnd ℂ (exp ((-φ : ℝ) * I))).re = 0 := by
      rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul] at h
      exact (mul_eq_zero.1 h).resolve_left hr
    have h2 := (foot_iff (hu φ) _ _ _).1 ⟨⟨t * r, by rw [ht]; push_cast; ring⟩, h1⟩
    have h3 := key (π / 4 - φ)
    rw [sub_sub_cancel] at h3
    rw [h2, h3]
    exact mem_image_of_mem _ ⟨π / 4 - φ, rfl⟩
  · rintro ⟨_, ⟨ω, rfl⟩, rfl⟩
    obtain ⟨⟨s, hs⟩, h⟩ := (foot_iff (hu (π / 4 - ω)) (astroidCurve (2 * a) (π / 4 - ω))
      (bisectorPoint c) _).2 (key ω).symm
    refine ⟨π / 4 - ω, exp ((-(π / 4 - ω) : ℝ) * I), ?_, ⟨s, hs⟩, h⟩
    exact (isTangentDir_astroid (mul_ne_zero two_ne_zero ha) _ _).2 ⟨1, one_ne_zero, by simp⟩

/-- At `c = 0` the pedal is the four-petal rose `ρ = a cos 2ω` (the Corolla), turned by `π/4`. -/
theorem pedal_center {a : ℝ} (ha : a ≠ 0) : pedal (astroidCurve (2 * a)) 0 =
    (fun z => exp ((π / 4 : ℝ) * I) * z) ''
      Set.range fun ω : ℝ => ((a * Real.cos (2 * ω) : ℝ) : ℂ) * exp (ω * I) := by
  have h := pedal_astroid ha 0
  simpa [bisectorPoint, skarabae] using h

/-! ### The sextic -/

/-- **Proposition 5.3**, the equation of the pedal in Cartesian coordinates about the pole:
`(x² + y²)(x² + y² + cx)² = a²(x² - y²)²`. -/
theorem skarabae_eq {a : ℝ} (ha : a ≠ 0) (c : ℝ) : skarabae a c =
    {z | (z.re ^ 2 + z.im ^ 2) * (z.re ^ 2 + z.im ^ 2 + c * z.re) ^ 2 =
      a ^ 2 * (z.re ^ 2 - z.im ^ 2) ^ 2} := by
  have hre : ∀ ρ ω : ℝ, ((ρ : ℂ) * exp (ω * I)).re = ρ * Real.cos ω := fun ρ ω => by
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : ∀ ρ ω : ℝ, ((ρ : ℂ) * exp (ω * I)).im = ρ * Real.sin ω := fun ρ ω => by
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hr : ∀ ρ ω : ℝ, (ρ * Real.cos ω) ^ 2 + (ρ * Real.sin ω) ^ 2 = ρ ^ 2 := fun ρ ω => by
    linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq ω
  have hd : ∀ ρ ω : ℝ, (ρ * Real.cos ω) ^ 2 - (ρ * Real.sin ω) ^ 2 = ρ ^ 2 * Real.cos (2 * ω) :=
    fun ρ ω => by rw [Real.cos_two_mul']; ring
  ext z
  rw [mem_ofPred_eq]
  constructor
  · rintro ⟨ω, rfl⟩
    simp only
    rw [hre, him, hr, hd]; ring
  · intro h
    by_cases hz : z = 0
    · -- the pole is on the curve: `ρ` changes sign
      have hc : Continuous fun ω : ℝ => a * Real.cos (2 * ω) - c * Real.cos ω := by fun_prop
      have h0 : ∃ ω, a * Real.cos (2 * ω) - c * Real.cos ω = 0 := by
        have v0 : a * Real.cos (2 * 0) - c * Real.cos 0 = a - c := by simp
        have v1 : a * Real.cos (2 * (π / 2)) - c * Real.cos (π / 2) = -a := by
          rw [show 2 * (π / 2) = π by ring, Real.cos_pi, Real.cos_pi_div_two]; ring
        have v2 : a * Real.cos (2 * π) - c * Real.cos π = a + c := by
          rw [Real.cos_two_pi, Real.cos_pi]; ring
        have sgn : ∀ s t : ℝ, a * Real.cos (2 * s) - c * Real.cos s ≤ 0 →
            0 ≤ a * Real.cos (2 * t) - c * Real.cos t →
              ∃ ω, a * Real.cos (2 * ω) - c * Real.cos ω = 0 := fun s t hs ht => by
          obtain ⟨ω, hω⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨s, hs⟩ ⟨t, ht⟩
          exact ⟨ω, hω⟩
        rcases lt_or_gt_of_ne ha with ha | ha
        · rcases le_total 0 c with hc | hc
          · exact sgn 0 (π / 2) (by rw [v0]; linarith) (by rw [v1]; linarith)
          · exact sgn π (π / 2) (by rw [v2]; linarith) (by rw [v1]; linarith)
        · rcases le_total 0 c with hc | hc
          · exact sgn (π / 2) π (by rw [v1]; linarith) (by rw [v2]; linarith)
          · exact sgn (π / 2) 0 (by rw [v1]; linarith) (by rw [v0]; linarith)
      obtain ⟨ω, hω⟩ := h0
      exact ⟨ω, by simp only; rw [hω, hz]; simp⟩
    · set ρ := ‖z‖ with hρ
      set ω := arg z with hω
      have hρ0 : 0 < ρ := norm_pos_iff.2 hz
      have hzp : z = ρ * exp (ω * I) := (norm_mul_exp_arg_mul_I z).symm
      rw [hzp, hre, him, hr, hd] at h
      have h1 : (ρ + c * Real.cos ω - a * Real.cos (2 * ω)) *
          (ρ + c * Real.cos ω + a * Real.cos (2 * ω)) = 0 := by
        have : ρ ^ 4 * ((ρ + c * Real.cos ω - a * Real.cos (2 * ω)) *
          (ρ + c * Real.cos ω + a * Real.cos (2 * ω))) = 0 := by linear_combination h
        exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 4 hρ0.ne')
      rcases mul_eq_zero.1 h1 with h1 | h1
      · refine ⟨ω, ?_⟩
        simp only
        rw [hzp, show a * Real.cos (2 * ω) - c * Real.cos ω = ρ by linarith]
      · refine ⟨ω + π, ?_⟩
        simp only
        have e1 : a * Real.cos (2 * (ω + π)) - c * Real.cos (ω + π) = -ρ := by
          rw [show 2 * (ω + π) = 2 * ω + 2 * π by ring, Real.cos_add_two_pi, Real.cos_add_pi]
          linarith
        have e2 : exp ((ω + π : ℝ) * I) = -exp (ω * I) := by
          push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
        rw [e1, e2, hzp]; push_cast; ring

/-! ### Degree, quadruple point, and the cyclic points -/

open MvPolynomial in
/-- The polynomial `(x² + y²)(x² + y² + cx)² - a²(x² - y²)²`. -/
noncomputable def skarabPoly (a c : ℝ) : MvPolynomial (Fin 2) ℝ :=
  (X 0 ^ 2 + X 1 ^ 2) * (X 0 ^ 2 + X 1 ^ 2 + C c * X 0) ^ 2 - C (a ^ 2) * (X 0 ^ 2 - X 1 ^ 2) ^ 2

/-- The pedal is the zero set of `skarabPoly`. -/
lemma skarabae_eq_zeros {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    skarabae a c = {z | MvPolynomial.eval ![z.re, z.im] (skarabPoly a c) = 0} := by
  rw [skarabae_eq ha]
  ext z
  simp [skarabPoly, sub_eq_zero]

section
open MvPolynomial

/-- The homogeneous part of degree 6. -/
noncomputable def skarab6 : MvPolynomial (Fin 2) ℝ := (X 0 ^ 2 + X 1 ^ 2) ^ 3

/-- The homogeneous part of degree 5. -/
noncomputable def skarab5 (c : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C (2 * c) * X 0 * (X 0 ^ 2 + X 1 ^ 2) ^ 2

/-- The homogeneous part of degree 4. -/
noncomputable def skarab4 (a c : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C (c ^ 2) * X 0 ^ 2 * (X 0 ^ 2 + X 1 ^ 2) - C (a ^ 2) * (X 0 ^ 2 - X 1 ^ 2) ^ 2

lemma skarab_split (a c : ℝ) : skarabPoly a c = skarab6 + skarab5 c + skarab4 a c := by
  rw [skarabPoly, skarab6, skarab5, skarab4]
  simp only [map_mul, map_pow, map_ofNat]
  ring

lemma hX (i : Fin 2) (k : ℕ) : (X i ^ k : MvPolynomial (Fin 2) ℝ).IsHomogeneous k := by
  simpa using (isHomogeneous_X ℝ i).pow k

lemma skarab6_hom : skarab6.IsHomogeneous 6 := ((hX 0 2).add (hX 1 2)).pow 3

lemma skarab5_hom (c : ℝ) : (skarab5 c).IsHomogeneous 5 := by
  have := ((isHomogeneous_C (Fin 2) (2 * c)).mul (isHomogeneous_X ℝ 0)).mul
    (((hX 0 2).add (hX 1 2)).pow 2)
  exact this

lemma skarab4_hom (a c : ℝ) : (skarab4 a c).IsHomogeneous 4 := by
  have h1 := ((isHomogeneous_C (Fin 2) (c ^ 2)).mul (hX 0 2)).mul ((hX 0 2).add (hX 1 2))
  have h2 := (isHomogeneous_C (Fin 2) (a ^ 2)).mul (((hX 0 2).sub (hX 1 2)).pow 2)
  exact IsHomogeneous.sub h1 h2

lemma skarab_component (a c : ℝ) (k : ℕ) : homogeneousComponent k (skarabPoly a c) =
    (if k = 6 then skarab6 else 0) + (if k = 5 then skarab5 c else 0) +
      (if k = 4 then skarab4 a c else 0) := by
  rw [skarab_split, map_add, map_add, homogeneousComponent_of_mem skarab6_hom,
    homogeneousComponent_of_mem (skarab5_hom c), homogeneousComponent_of_mem (skarab4_hom a c)]

/-- **Proposition 5.3**: the equation of the pedal has degree 6. -/
theorem skarab_totalDegree (a c : ℝ) : (skarabPoly a c).totalDegree = 6 := by
  refine le_antisymm ?_ ?_
  · rw [skarab_split]
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · exact skarab6_hom.totalDegree_le
    · exact (skarab5_hom c).totalDegree_le.trans (by norm_num)
    · exact (skarab4_hom a c).totalDegree_le.trans (by norm_num)
  · by_contra h
    have h1 := homogeneousComponent_eq_zero 6 (skarabPoly a c) (not_le.1 h)
    rw [skarab_component] at h1
    have h2 := congrArg (MvPolynomial.eval ![1, 0]) h1
    simp [skarab6] at h2

/-- **Proposition 5.3**: the pole is a quadruple point. The equation has no homogeneous part of
degree less than 4, and the part of degree 4 is not zero. -/
theorem skarab_quadruple {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    (∀ k < 4, homogeneousComponent k (skarabPoly a c) = 0) ∧
      homogeneousComponent 4 (skarabPoly a c) ≠ 0 := by
  refine ⟨fun k hk => ?_, fun h => ?_⟩
  · rw [skarab_component, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), add_zero, add_zero]
  · rw [skarab_component] at h
    have h2 := congrArg (MvPolynomial.eval ![0, 1]) h
    simp [skarab4, ha] at h2

end

/-- The homogeneous equation of the pedal in the complex projective plane, over any algebra. -/
def skarabHom {R : Type*} [CommRing R] (a c x y z : R) : R :=
  (x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2 + c * x * z) ^ 2 - a ^ 2 * z ^ 2 * (x ^ 2 - y ^ 2) ^ 2

/-- The points at infinity of the pedal are the two cyclic points `(1 : ±i : 0)`. -/
theorem skarab_infinity (a c x y : ℂ) :
    skarabHom a c x y 0 = 0 ↔ y = I * x ∨ y = -I * x := by
  have h : skarabHom a c x y 0 = ((y - I * x) * (y - -I * x)) ^ 3 := by
    rw [skarabHom]
    have e : (y - I * x) * (y - -I * x) = x ^ 2 + y ^ 2 := by linear_combination -x ^ 2 * I_sq
    rw [e]; ring
  rw [h, pow_eq_zero_iff three_ne_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]

open Polynomial in
/-- **Proposition 5.3**: the pedal has cusps at the cyclic points `(1 : j : 0)`, `j = ±i`. In the
local coordinates `y = j + η`, `z` the equation has no part of degree 0 or 1, its part of degree 2
is the square `-(2az)²`, so the two tangents fall together in `z = 0`, and on that tangent the part
of degree 3 is `(2jη)³`, which is not zero. The parts are read off as the coefficients of the
powers of `t` along the line `t ↦ (1 : j + tη : tz)`. -/
theorem skarab_cyclic_cusps {j : ℂ} (hj : j ^ 2 = -1) (a c η z : ℂ) :
    let P : ℂ[X] := skarabHom (C a) (C c) 1 (C j + C η * X) (C z * X)
    P.coeff 0 = 0 ∧ P.coeff 1 = 0 ∧ P.coeff 2 = -(2 * a * z) ^ 2 ∧
      (z = 0 → P.coeff 3 = (2 * j * η) ^ 3) := by
  intro P
  have hj' : (C j : ℂ[X]) ^ 2 = -1 := by rw [← C_pow, hj, C_neg, C_1]
  set A : ℂ[X] := (C (2 * j * η) + C (η ^ 2) * X) * (C (2 * j * η + c * z) + C (η ^ 2) * X) ^ 2 -
    C (a ^ 2 * z ^ 2) * (C (-4 * (2 * j * η)) + C (-4 * η ^ 2 + (2 * j * η) ^ 2) * X +
      C (2 * (2 * j * η) * η ^ 2) * X ^ 2 + C (η ^ 4) * X ^ 3) with hA
  have hP : P = A * X ^ 3 + C (-(2 * a * z) ^ 2) * X ^ 2 := by
    have hu : (1 : ℂ[X]) ^ 2 + (C j + C η * X) ^ 2 = X * (C (2 * j * η) + C (η ^ 2) * X) := by
      simp only [C_mul, C_pow, C_ofNat]; linear_combination hj'
    have hv : (1 : ℂ[X]) ^ 2 - (C j + C η * X) ^ 2 =
        2 - X * (C (2 * j * η) + C (η ^ 2) * X) := by
      linear_combination -hu
    simp only [P, skarabHom]
    rw [hu, hv, hA]
    simp only [C_mul, C_pow, C_add, C_neg, C_ofNat]
    ring
  rw [hP]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [coeff_X_pow]
  · simp [coeff_mul_X_pow']
  · rw [coeff_add, coeff_mul_X_pow', coeff_C_mul_X_pow]; simp
  · rintro rfl
    simp [coeff_mul_X_pow', hA, coeff_zero_eq_eval_zero]
    ring

end AstroidTower
