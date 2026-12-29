/-
"Two Apparatuses", Theorem 3.2(i): the Stone-von Neumann theorem. The paper cites it (Folland,
Theorem 1.50); here it is proved with von Neumann's argument.

Let `R` be a unitary representation of `H₃(ℝ)`, strongly continuous, with central character
`e^{iaz}`, `a > 0`, and let `W(p) = R(exp(xP + yQ))` for `p = x + iy`. The operator
`A = ∫ e^{-a|p|²/4} W(p) dp` satisfies `A W(q) A = (2π/a) e^{-a|q|²/4} A`, it is symmetric and it is
not zero. A unit vector `u` in its range has the matrix coefficient `⟨u, W(q) u⟩ = e^{-a|q|²/4}`,
which does not depend on `R`. Two irreducible representations with cyclic vectors that have the same
matrix coefficient are equivalent. The case `a < 0` follows by the automorphism
`(x, y, z) ↦ (-x, y, -z)` of `H₃(ℝ)`.
-/
import TwoApparatuses.ShaleWeil
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

namespace TwoApparatuses

open Complex MeasureTheory Filter Topology ComplexConjugate
open scoped Real InnerProductSpace FourierTransform

/-! ### Cyclic vectors with the same matrix coefficient -/

section Cyclic

variable {G H H' : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

lemma rep_inner (R : G →* (H ≃ₗᵢ[ℂ] H)) (g : G) (f f' : H) : ⟪R g f, f'⟫_ℂ = ⟪f, R g⁻¹ f'⟫_ℂ := by
  rw [← LinearIsometryEquiv.inner_map_map (R g) f]
  simp

lemma rep_mul (R : G →* (H ≃ₗᵢ[ℂ] H)) (g k : G) (f : H) : R (g * k) f = R g (R k f) := by
  rw [map_mul]; rfl

/-- In an irreducible representation the orbit of a non-zero vector spans a dense subspace. -/
lemma dense_orbit {R : G →* (H ≃ₗᵢ[ℂ] H)} (hR : IsIrred R) {u : H} (hu : u ≠ 0) :
    Dense (Submodule.span ℂ (Set.range fun g => R g u) : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  refine (hR.2 _ (Submodule.isClosed_topologicalClosure _) fun g f hf => ?_).resolve_left
    fun h => ?_
  · have h1 : Set.MapsTo (R g) (Submodule.span ℂ (Set.range fun g => R g u) : Set H)
        (Submodule.span ℂ (Set.range fun g => R g u) : Set H) := by
      intro f hf
      have h2 : Submodule.span ℂ (Set.range fun g => R g u) ≤
          (Submodule.span ℂ (Set.range fun g => R g u)).comap
            (R g).toLinearEquiv.toLinearMap := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact Submodule.subset_span ⟨g * k, rep_mul R g k u⟩
      exact h2 hf
    exact h1.closure (R g).continuous hf
  · have h1 : u ∈ (Submodule.span ℂ (Set.range fun g => R g u)).topologicalClosure :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, by simp⟩)
    rw [h, Submodule.mem_bot] at h1
    exact hu h1

/-- Two irreducible unitary representations of a group with non-zero vectors that have the same
matrix coefficient are unitarily equivalent. -/
theorem equiv_of_coeff [CompleteSpace H] [CompleteSpace H'] {R : G →* (H ≃ₗᵢ[ℂ] H)}
    {R' : G →* (H' ≃ₗᵢ[ℂ] H')} (hR : IsIrred R) (hR' : IsIrred R') {u : H} {u' : H'}
    (hu : u ≠ 0) (hu' : u' ≠ 0) (h : ∀ g, ⟪u, R g u⟫_ℂ = ⟪u', R' g u'⟫_ℂ) :
    ∃ U : H ≃ₗᵢ[ℂ] H', ∀ g f, U (R g f) = R' g (U f) := by
  have hG : ∀ g k, ⟪R' g u', R' k u'⟫_ℂ = ⟪R g u, R k u⟫_ℂ := fun g k => by
    rw [rep_inner, rep_inner, ← rep_mul, ← rep_mul, h]
  have hd : DenseRange (Finsupp.linearCombination ℂ fun g => R g u) := by
    have h1 : Set.range (Finsupp.linearCombination ℂ fun g => R g u) =
        (Submodule.span ℂ (Set.range fun g => R g u) : Set H) := by
      rw [← Finsupp.range_linearCombination]; rfl
    rw [DenseRange, h1]
    exact dense_orbit hR hu
  set U : H →ₗᵢ[ℂ] H' := (Finsupp.linearCombination ℂ fun g => R' g u').extendOfIsometry hd
    (norm_linearCombination_eq hG) with hU
  have hUg : ∀ g, U (R g u) = R' g u' := fun g => by
    have h1 := LinearMap.extendOfIsometry_eq (Finsupp.linearCombination ℂ fun g => R' g u') hd
      (norm_linearCombination_eq hG) (Finsupp.single g 1)
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
      one_smul] at h1
    exact h1
  have hUR : ∀ g f, U (R g f) = R' g (U f) := by
    intro g f
    have h1 : U.toContinuousLinearMap.comp
          (R g).toContinuousLinearEquiv.toContinuousLinearMap =
        (R' g).toContinuousLinearEquiv.toContinuousLinearMap.comp U.toContinuousLinearMap := by
      refine ContinuousLinearMap.ext_on (dense_orbit hR hu) ?_
      rintro _ ⟨k, rfl⟩
      change U (R g (R k u)) = R' g (U (R k u))
      rw [← rep_mul, hUg, hUg, rep_mul]
    exact congrArg (fun T : H →L[ℂ] H' => T f) h1
  have hs : LinearMap.range U.toLinearMap = ⊤ := by
    refine (hR'.2 _ ?_ ?_).resolve_left fun h0 => ?_
    · exact U.isometry.isClosedEmbedding.isClosed_range
    · rintro g _ ⟨f, rfl⟩
      exact ⟨R g f, hUR g f⟩
    · have h1 : u' ∈ LinearMap.range U.toLinearMap := ⟨u, by
        have h2 := hUg 1
        simpa using h2⟩
      rw [h0, Submodule.mem_bot] at h1
      exact hu' h1
  exact ⟨LinearIsometryEquiv.ofSurjective U (LinearMap.range_eq_top.1 hs), hUR⟩

end Cyclic

/-! ### A Gaussian integral over the plane -/

/-- `∫ e^{-b|r|² + c₁ Re r + c₂ Im r + d} dr = (π/b) e^{d + (c₁² + c₂²)/(4b)}` over `ℂ`. -/
lemma integral_plane {b : ℝ} (hb : 0 < b) (c₁ c₂ d : ℂ) :
    ∫ r : ℂ, exp (-b * ‖r‖ ^ 2 + c₁ * r.re + c₂ * r.im + d) =
      π / b * exp (d + (c₁ ^ 2 + c₂ ^ 2) / (4 * b)) := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  obtain ⟨K, hK⟩ : ∃ K : ℝ × ℝ → ℂ, ∀ p, K p = exp (-b * (p.1 : ℂ) ^ 2 + c₁ * p.1 + d) *
    exp (-b * (p.2 : ℂ) ^ 2 + c₂ * p.2 + 0) := ⟨_, fun _ => rfl⟩
  have h1 : ∀ r : ℂ, exp (-b * ‖r‖ ^ 2 + c₁ * r.re + c₂ * r.im + d) =
      K (measurableEquivRealProd r) := fun r => by
    rw [hK, measurableEquivRealProd_apply, ← exp_add]
    congr 1
    have h2 : (‖r‖ : ℂ) ^ 2 = (r.re : ℂ) ^ 2 + (r.im : ℂ) ^ 2 := by
      have h3 : ‖r‖ ^ 2 = r.re ^ 2 + r.im ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]; ring
      exact_mod_cast h3
    rw [h2]; ring
  simp only [h1]
  rw [volume_preserving_equiv_real_prod.integral_comp measurableEquivRealProd.measurableEmbedding K]
  simp only [hK]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x : ℝ => exp (-b * (x : ℂ) ^ 2 + c₁ * x + d))
    (fun x : ℝ => exp (-b * (x : ℂ) ^ 2 + c₂ * x + 0)),
    integral_cexp_quadratic (by simpa using hb), integral_cexp_quadratic (by simpa using hb),
    neg_neg]
  have h3 : ((π : ℂ) / b) ^ (1 / 2 : ℂ) * (π / b) ^ (1 / 2 : ℂ) = π / b := by
    rw [← pow_two, sq_cpow_half]
  calc _ = ((π : ℂ) / b) ^ (1 / 2 : ℂ) * (π / b) ^ (1 / 2 : ℂ) *
        (exp (d - c₁ ^ 2 / (4 * -b)) * exp (0 - c₂ ^ 2 / (4 * -b))) := by ring
    _ = _ := by
        rw [h3, ← exp_add]
        congr 2
        field_simp
        ring

/-! ### Von Neumann's operator -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `W(p) = R(exp(xP + yQ))` for `p = x + iy`. -/
noncomputable def weylOp (R : Heis →* (H ≃ₗᵢ[ℂ] H)) (p : ℂ) : H ≃ₗᵢ[ℂ] H := R ⟨p.re, p.im, 0⟩

/-- The symplectic form `σ(p,q) = Re p Im q - Im p Re q`. -/
def sympl (p q : ℂ) : ℝ := p.re * q.im - p.im * q.re

/-- The Gaussian `e^{-a|p|²/4}`. -/
noncomputable def gsn (a : ℝ) (p : ℂ) : ℂ := exp (-(a / 4) * ‖p‖ ^ 2)

/-- Von Neumann's operator `A f = ∫ e^{-a|p|²/4} W(p) f dp`. -/
noncomputable def vnOp (R : Heis →* (H ≃ₗᵢ[ℂ] H)) (a : ℝ) (f : H) : H :=
  ∫ p : ℂ, gsn a p • weylOp R p f

variable {R : Heis →* (H ≃ₗᵢ[ℂ] H)} {a : ℝ}

/-- `R` is strongly continuous with central character `e^{iaz}`. -/
structure IsCentral (R : Heis →* (H ≃ₗᵢ[ℂ] H)) (a : ℝ) : Prop where
  cont : ∀ f, Continuous fun u => R u f
  center : ∀ z f, R ⟨0, 0, z⟩ f = exp (a * z * I) • f

lemma IsCentral.weyl_mul (h : IsCentral R a) (p q : ℂ) (f : H) :
    weylOp R p (weylOp R q f) = exp (a * (sympl p q / 2 : ℝ) * I) • weylOp R (p + q) f := by
  have h1 : (⟨p.re, p.im, 0⟩ : Heis) * ⟨q.re, q.im, 0⟩ =
      ⟨0, 0, sympl p q / 2⟩ * ⟨(p + q).re, (p + q).im, 0⟩ := by
    ext <;> simp [sympl]
  rw [weylOp, weylOp, weylOp, ← rep_mul, h1, rep_mul, h.center]

lemma IsCentral.continuous_weyl (h : IsCentral R a) (f : H) : Continuous fun p => weylOp R p f :=
  (h.cont f).comp (Heis.continuous_mk continuous_re continuous_im continuous_const)

lemma continuous_gsn (a : ℝ) : Continuous (gsn a) := by unfold gsn; fun_prop

lemma gsn_eq (a : ℝ) (p : ℂ) : gsn a p = ((Real.exp (-(a / 4) * ‖p‖ ^ 2) : ℝ) : ℂ) := by
  rw [gsn]; push_cast; rfl

lemma norm_gsn (a : ℝ) (p : ℂ) : ‖gsn a p‖ = Real.exp (-(a / 4) * ‖p‖ ^ 2) := by
  rw [gsn_eq, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma integrable_gsn (ha : 0 < a) : Integrable (gsn a) := by
  have h1 : (∫ p : ℂ, gsn a p) ≠ 0 := by
    have h2 := integral_plane (b := a / 4) (by positivity) 0 0 0
    have h3 : ∀ p : ℂ, gsn a p = exp (-((a / 4 : ℝ) : ℂ) * ‖p‖ ^ 2 + 0 * p.re + 0 * p.im + 0) :=
      fun p => by rw [gsn]; congr 1; push_cast; ring
    simp only [h3]
    rw [h2]
    have := Real.pi_ne_zero
    refine mul_ne_zero (div_ne_zero (by exact_mod_cast this) ?_) (exp_ne_zero _)
    exact_mod_cast (by positivity : a / 4 ≠ 0)
  by_contra h
  exact h1 (integral_undef h)

lemma IsCentral.integrable (h : IsCentral R a) (ha : 0 < a) (f : H) :
    Integrable fun p => gsn a p • weylOp R p f := by
  refine ((integrable_gsn ha).norm.mul_const ‖f‖).mono'
    ((continuous_gsn a).smul (h.continuous_weyl f)).aestronglyMeasurable (.of_forall fun p => ?_)
  rw [norm_smul, LinearIsometryEquiv.norm_map]

lemma IsCentral.inner_vnOp [CompleteSpace H] (h : IsCentral R a) (ha : 0 < a) (f f' : H) :
    ⟪f, vnOp R a f'⟫_ℂ = ∫ p, gsn a p * ⟪f, weylOp R p f'⟫_ℂ := by
  rw [vnOp, ← integral_inner (h.integrable ha f')]
  simp only [inner_smul_right]

lemma weylOp_inner (R : Heis →* (H ≃ₗᵢ[ℂ] H)) (p : ℂ) (f f' : H) :
    ⟪weylOp R p f, f'⟫_ℂ = ⟪f, weylOp R (-p) f'⟫_ℂ := by
  rw [weylOp, rep_inner, weylOp]
  congr 3
  ext <;> simp

/-- `A` is symmetric. -/
lemma IsCentral.vnOp_symm [CompleteSpace H] (h : IsCentral R a) (ha : 0 < a) (f f' : H) :
    ⟪vnOp R a f, f'⟫_ℂ = ⟪f, vnOp R a f'⟫_ℂ := by
  rw [← inner_conj_symm, h.inner_vnOp ha, h.inner_vnOp ha, ← integral_conj,
    ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have h1 : conj (gsn a (-p)) = gsn a p := by rw [gsn_eq, conj_ofReal, gsn_eq, norm_neg]
  simp only
  rw [map_mul, inner_conj_symm, weylOp_inner, neg_neg, h1]

/-- The Gaussian integral behind `A W(q) A = (2π/a) e^{-a|q|²/4} A`. -/
lemma integral_vn (ha : 0 < a) (q s : ℂ) :
    ∫ r : ℂ, gsn a (s - q - r) * gsn a r * exp (a * (sympl (s - q - r) q / 2 : ℝ) * I) *
      exp (a * (sympl (s - r) r / 2 : ℝ) * I) = 2 * π / a * gsn a q * gsn a s := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have n1 : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2 := fun z => by
    have h3 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; ring
    exact_mod_cast h3
  have h1 : ∀ r : ℂ, gsn a (s - q - r) * gsn a r * exp (a * (sympl (s - q - r) q / 2 : ℝ) * I) *
      exp (a * (sympl (s - r) r / 2 : ℝ) * I) = exp (-((a / 2 : ℝ) : ℂ) * ‖r‖ ^ 2 +
        (a / 2 * (s.re - q.re) - I * a / 2 * (s.im + q.im)) * r.re +
        (a / 2 * (s.im - q.im) + I * a / 2 * (s.re + q.re)) * r.im +
        (-(a / 4) * ((s.re - q.re) ^ 2 + (s.im - q.im) ^ 2) +
          I * a / 2 * (s.re * q.im - s.im * q.re))) := fun r => by
    rw [gsn, gsn, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    rw [n1, n1, sympl, sympl]
    simp only [sub_re, sub_im]
    push_cast; ring
  simp only [h1]
  rw [integral_plane (by positivity), gsn, gsn, mul_assoc, ← exp_add]
  have h2 : (π : ℂ) / ((a / 2 : ℝ) : ℂ) = 2 * π / a := by push_cast; field_simp
  rw [h2]
  congr 2
  rw [n1, n1]
  push_cast
  field_simp
  linear_combination ((s.im + q.im) ^ 2 + (s.re + q.re) ^ 2 : ℂ) * I_sq

/-- Von Neumann's identity `A W(q) A = (2π/a) e^{-a|q|²/4} A`. -/
lemma IsCentral.vnOp_weyl [CompleteSpace H] (h : IsCentral R a) (ha : 0 < a) (q : ℂ) (f : H) :
    vnOp R a (weylOp R q (vnOp R a f)) = (2 * π / a * gsn a q) • vnOp R a f := by
  -- the integrand after the three operators are multiplied
  set F : ℂ → ℂ → H := fun p r => (gsn a p * gsn a r * exp (a * (sympl p q / 2 : ℝ) * I) *
    exp (a * (sympl (p + q) r / 2 : ℝ) * I)) • weylOp R (p + q + r) f with hF
  have h1 : vnOp R a (weylOp R q (vnOp R a f)) = ∫ p, ∫ r, F p r := by
    rw [vnOp]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only
    have e1 : weylOp R p (weylOp R q (vnOp R a f)) =
        ∫ r, gsn a r • weylOp R p (weylOp R q (weylOp R r f)) := by
      have e2 := ((weylOp R q).trans (weylOp R p)).toContinuousLinearEquiv.toContinuousLinearMap
        |>.integral_comp_comm (h.integrable ha f)
      rw [vnOp]
      refine Eq.trans e2.symm (integral_congr_ae (.of_forall fun r => ?_))
      change weylOp R p (weylOp R q (gsn a r • weylOp R r f)) = _
      rw [map_smul, map_smul]
    rw [e1, ← integral_smul]
    refine integral_congr_ae (.of_forall fun r => ?_)
    simp only [hF]
    rw [h.weyl_mul p q, h.weyl_mul (p + q) r, smul_smul, smul_smul, smul_smul]
  have hFi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have i1 := (integrable_gsn ha).norm.mul_prod (integrable_gsn ha).norm
    refine (i1.mul_const ‖f‖).mono' ?_ (.of_forall fun p => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      simp only [hF, Function.uncurry_def]
      refine Continuous.smul ?_ ((h.continuous_weyl f).comp (by fun_prop))
      have c1 := continuous_gsn a
      unfold sympl
      fun_prop
    · obtain ⟨p, r⟩ := p
      have e1 : ∀ x : ℝ, ‖exp (a * (x : ℂ) * I)‖ = 1 := fun x => by
        have := norm_exp_ofReal_mul_I (a * x)
        rwa [ofReal_mul] at this
      simp only [hF, Function.uncurry_apply_pair]
      rw [norm_smul, norm_mul, norm_mul, norm_mul, e1, e1, LinearIsometryEquiv.norm_map, mul_one,
        mul_one]
  rw [h1, integral_integral_swap hFi]
  have h2 : ∀ r, ∫ p, F p r = ∫ s, (gsn a (s - q - r) * gsn a r *
      exp (a * (sympl (s - q - r) q / 2 : ℝ) * I) * exp (a * (sympl (s - r) r / 2 : ℝ) * I)) •
        weylOp R s f := fun r => by
    rw [← integral_add_right_eq_self (fun s => (gsn a (s - q - r) * gsn a r *
      exp (a * (sympl (s - q - r) q / 2 : ℝ) * I) * exp (a * (sympl (s - r) r / 2 : ℝ) * I)) •
        weylOp R s f) (q + r)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [hF]
    have e1 : p + (q + r) - q - r = p := by ring
    have e2 : p + (q + r) - r = p + q := by ring
    rw [e1, e2, add_assoc]
  simp only [h2]
  rw [integral_integral_swap]
  · have h3 : ∀ s, ∫ r, (gsn a (s - q - r) * gsn a r *
        exp (a * (sympl (s - q - r) q / 2 : ℝ) * I) * exp (a * (sympl (s - r) r / 2 : ℝ) * I)) •
          weylOp R s f = (2 * π / a * gsn a q) • (gsn a s • weylOp R s f) := fun s => by
      rw [integral_smul_const, integral_vn ha, smul_smul]
    simp only [h3]
    rw [integral_smul]; rfl
  · -- integrability after the substitution
    have e := (((measurePreserving_sub_right (volume : Measure ℂ) q).prod
      (MeasurePreserving.id (volume : Measure ℂ))).comp
        (measurePreserving_sub_prod (volume : Measure ℂ) volume)).comp
          (Measure.measurePreserving_swap (μ := (volume : Measure ℂ)) (ν := volume))
    refine (e.integrable_comp_of_integrable hFi).congr (.of_forall fun p => ?_)
    obtain ⟨r, s⟩ := p
    simp only [hF, Function.comp_apply, Prod.swap_prod_mk, Prod.map_apply, id_eq,
      Function.uncurry_apply_pair]
    have e1 : s - r - q = s - q - r := by ring
    have e2 : s - q - r + q = s - r := by ring
    rw [e1, e2, sub_add_cancel]

/-- `A` is not zero: otherwise the Fourier transform of `p ↦ e^{-a|p|²/4} ⟨v, W(p) v⟩` vanishes. -/
lemma IsCentral.exists_vnOp_ne_zero [CompleteSpace H] [Nontrivial H] (h : IsCentral R a)
    (ha : 0 < a) : ∃ f, vnOp R a f ≠ 0 := by
  by_contra! h0
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  set F : ℂ → ℂ := fun p => gsn a p * ⟪v, weylOp R p v⟫_ℂ with hF
  have hc : Continuous F := (continuous_gsn a).mul (continuous_const.inner (h.continuous_weyl v))
  have hi : Integrable F := by
    have h1 := (h.integrable ha v).const_inner (𝕜 := ℂ) v
    simpa only [inner_smul_right] using h1
  have h1 : ∀ q : ℂ, ∫ p, exp (a * (sympl p q : ℝ) * I) * F p = 0 := fun q => by
    have e1 := h.inner_vnOp ha (weylOp R q v) (weylOp R q v)
    rw [h0, inner_zero_right] at e1
    rw [e1]
    refine integral_congr_ae (.of_forall fun p => ?_)
    have e2 : weylOp R p (weylOp R q v) = exp (a * (sympl p q : ℝ) * I) •
        weylOp R q (weylOp R p v) := by
      rw [h.weyl_mul p q, h.weyl_mul q p, smul_smul, ← exp_add, add_comm q p]
      congr 2
      simp only [sympl]
      push_cast; ring
    simp only [hF]
    rw [e2, inner_smul_right, LinearIsometryEquiv.inner_map_map]
    ring
  have h2 : 𝓕 F = 0 := by
    funext ξ
    rw [Real.fourier_eq', Pi.zero_apply, ← h1 ⟨2 * π * ξ.im / a, -(2 * π * ξ.re / a)⟩]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [smul_eq_mul]
    congr 2
    have e3 : (-2 * π * ⟪p, ξ⟫_ℝ : ℝ) =
        a * sympl p ⟨2 * π * ξ.im / a, -(2 * π * ξ.re / a)⟩ := by
      rw [Complex.inner, sympl, mul_re, conj_re, conj_im]
      field_simp
      ring
    rw [e3]; push_cast; rfl
  have h3 := hc.fourierInv_fourier_eq hi (by rw [h2]; exact integrable_zero _ _ _)
  have h4 : F 0 = 0 := by
    rw [← h3, h2, Real.fourierInv_eq']
    simp
  have h5 : weylOp R 0 v = v := by
    have : (⟨(0 : ℂ).re, (0 : ℂ).im, 0⟩ : Heis) = 1 := by ext <;> simp
    rw [weylOp, this, map_one]; rfl
  simp only [hF] at h4
  rw [h5] at h4
  rcases mul_eq_zero.1 h4 with h6 | h6
  · exact exp_ne_zero _ h6
  · exact hv (inner_self_eq_zero.1 h6)

/-- There is a unit vector with `⟨u, W(q) u⟩ = e^{-a|q|²/4}` for all `q`. -/
lemma IsCentral.exists_vacuum [CompleteSpace H] [Nontrivial H] (h : IsCentral R a) (ha : 0 < a) :
    ∃ u : H, ‖u‖ = 1 ∧ ∀ q, ⟪u, weylOp R q u⟫_ℂ = gsn a q := by
  obtain ⟨f, hf⟩ := h.exists_vnOp_ne_zero ha
  set g := vnOp R a f with hg
  set N : ℂ := 2 * π / a with hN
  have hN0 : N ≠ 0 := by
    have h1 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have h2 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact div_ne_zero (mul_ne_zero two_ne_zero h2) h1
  have h0 : weylOp R 0 g = g := by
    have : (⟨(0 : ℂ).re, (0 : ℂ).im, 0⟩ : Heis) = 1 := by ext <;> simp
    rw [weylOp, this, map_one]; rfl
  have h1 : vnOp R a g = N • g := by
    have h2 := h.vnOp_weyl ha 0 f
    have h3 : gsn a 0 = 1 := by simp [gsn]
    rwa [← hg, h0, h3, mul_one] at h2
  -- `⟨g, W(q) g⟩ = e^{-a|q|²/4} ‖g‖²`
  have h4 : ∀ q, ⟪g, weylOp R q g⟫_ℂ = gsn a q * ⟪g, g⟫_ℂ := fun q => by
    have h5 := h.vnOp_symm ha g (weylOp R q g)
    rw [h1, h.vnOp_weyl ha q f, ← hg, inner_smul_left, inner_smul_right] at h5
    have h6 : conj N = N := by
      rw [hN, map_div₀, map_mul, conj_ofReal, conj_ofReal, map_ofNat]
    rw [h6, mul_assoc] at h5
    exact mul_left_cancel₀ hN0 h5
  have hn : (‖g‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hf
  refine ⟨((‖g‖⁻¹ : ℝ) : ℂ) • g, ?_, fun q => ?_⟩
  · rw [norm_smul, norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hf)]
  · rw [map_smul, inner_smul_left, inner_smul_right, h4, inner_self_eq_norm_sq_to_K, conj_ofReal]
    push_cast
    change (‖g‖ : ℂ)⁻¹ * ((‖g‖ : ℂ)⁻¹ * (gsn a q * (‖g‖ : ℂ) ^ 2)) = gsn a q
    field_simp

/-! ### The theorem -/

/-- Two irreducible strongly continuous unitary representations of `H₃(ℝ)` with the same central
character `e^{iaz}`, `a > 0`, are equivalent. -/
lemma svn_pos {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H]
    [CompleteSpace H'] {R' : Heis →* (H' ≃ₗᵢ[ℂ] H')} (ha : 0 < a) (h : IsCentral R a)
    (h' : IsCentral R' a) (hi : IsIrred R) (hi' : IsIrred R') :
    ∃ U : H ≃ₗᵢ[ℂ] H', ∀ u f, U (R u f) = R' u (U f) := by
  have := hi.1
  have := hi'.1
  obtain ⟨v, hv, hc⟩ := h.exists_vacuum ha
  obtain ⟨v', hv', hc'⟩ := h'.exists_vacuum ha
  refine equiv_of_coeff hi hi' (norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero))
    (norm_ne_zero_iff.1 (by rw [hv']; exact one_ne_zero)) fun u => ?_
  have h1 : u = ⟨0, 0, u.z⟩ * ⟨(⟨u.x, u.y⟩ : ℂ).re, (⟨u.x, u.y⟩ : ℂ).im, 0⟩ := by
    ext <;> simp
  rw [h1, rep_mul, rep_mul, h.center, h'.center, inner_smul_right, inner_smul_right]
  congr 1
  exact (hc _).trans (hc' _).symm

/-- The automorphism `(x, y, z) ↦ (-x, y, -z)` of the Heisenberg group. -/
def heisFlip : Heis →* Heis where
  toFun u := ⟨-u.x, u.y, -u.z⟩
  map_one' := by ext <;> simp
  map_mul' u v := by ext <;> simp <;> ring

lemma heisFlip_flip (u : Heis) : heisFlip (heisFlip u) = u := by
  ext <;> simp [heisFlip]

lemma IsCentral.flip (h : IsCentral R a) : IsCentral (R.comp heisFlip) (-a) where
  cont f := (h.cont f).comp
    (Heis.continuous_mk Heis.continuous_x.neg Heis.continuous_y Heis.continuous_z.neg)
  center z f := by
    have h1 : heisFlip ⟨0, 0, z⟩ = ⟨0, 0, -z⟩ := by ext <;> simp [heisFlip]
    rw [MonoidHom.comp_apply, h1, h.center]
    congr 2; push_cast; ring

lemma IsIrred.flip (h : IsIrred R) : IsIrred (R.comp heisFlip) :=
  ⟨h.1, fun K hK hinv => h.2 K hK fun u f hf => by
    have h1 := hinv (heisFlip u) f hf
    rwa [MonoidHom.comp_apply, heisFlip_flip] at h1⟩

/-- **Theorem 3.2(i)** (Stone-von Neumann). Let `h ≠ 0` and let `R` be an irreducible strongly
continuous unitary representation of `H₃(ℝ)` on a Hilbert space `H` with central character
`χ_h(exp(zZ)) = e^{2πihz}`. Then `R` is unitarily equivalent to the Schrödinger representation
`ρ_h` on `L²(ℝ)`. By `schr_irreducible`, `continuous_schr'` and `schr_Z`, `ρ_h` is itself such a
representation. -/
theorem stone_von_neumann [CompleteSpace H] {h : ℝ} (hh : h ≠ 0) (R : Heis →* (H ≃ₗᵢ[ℂ] H))
    (hcont : ∀ f, Continuous fun u => R u f)
    (hcenter : ∀ z f, R ⟨0, 0, z⟩ f = exp (2 * π * I * h * z) • f) (hR : IsIrred R) :
    ∃ U : L2R ≃ₗᵢ[ℂ] H, ∀ u f, U (schr (2 * π * h) u f) = R u (U f) := by
  have ha : 2 * π * h ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hh
  have h1 : IsCentral R (2 * π * h) := ⟨hcont, fun z f => by
    rw [hcenter]; congr 2; push_cast; ring⟩
  have h2 : IsCentral (schr (2 * π * h)) (2 * π * h) := ⟨continuous_schr' ha, schr_center _⟩
  have h3 := schr_irreducible hh
  rcases ha.lt_or_gt with h4 | h4
  · obtain ⟨U, hU⟩ := svn_pos (neg_pos.2 h4) h2.flip h1.flip h3.flip hR.flip
    refine ⟨U, fun u f => ?_⟩
    have h5 := hU (heisFlip u) f
    rwa [MonoidHom.comp_apply, MonoidHom.comp_apply, heisFlip_flip] at h5
  · exact svn_pos h4 h2 h1 h3 hR

/-- The equivalence in the Stone-von Neumann theorem is unique up to a scalar of modulus one. -/
theorem stone_von_neumann_unique {h : ℝ} (hh : h ≠ 0) {R : Heis →* (H ≃ₗᵢ[ℂ] H)}
    {U V : L2R ≃ₗᵢ[ℂ] H} (hU : ∀ u f, U (schr (2 * π * h) u f) = R u (U f))
    (hV : ∀ u f, V (schr (2 * π * h) u f) = R u (V f)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f, V f = c • U f := by
  have ha : 2 * π * h ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hh
  obtain ⟨c, hc, h1⟩ := intertwiner_unique ha (γ := 1) (T := 1) (S := V.trans U.symm)
    (fun u f => by rw [one_smul]; rfl) (fun u f => by
      rw [one_smul]
      change U.symm (V _) = schr _ u (U.symm (V f))
      rw [LinearIsometryEquiv.symm_apply_eq, hU, LinearIsometryEquiv.apply_symm_apply, hV])
  refine ⟨c, hc, fun f => ?_⟩
  have h2 : U.symm (V f) = c • f := h1 f
  rw [LinearIsometryEquiv.symm_apply_eq, map_smul] at h2
  exact h2

end TwoApparatuses
