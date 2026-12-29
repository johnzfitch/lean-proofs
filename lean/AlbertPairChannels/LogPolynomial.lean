/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Corollary 6.17: the logarithm of the compact factor `𝒰(q, K)` is a polynomial of degree at most `12`
in `𝒰(q, K)`.

The logarithm is a skew operator `Z` with `exp Z = 𝒰(q, K)`. It is assumed that the operator norm of
`Z` is less than `π`; this is the condition of Definition 5.23 that every weight has its values in
`(-π, π)`. The symmetric operator `-Z²` has an orthonormal basis of eigenvectors with eigenvalues
`θ²`, `0 ≤ θ < π`, and on the eigenspace of `θ²` one has `exp Z = cos θ + (sin θ / θ) Z`. So `Z` is
the product of `(exp Z - exp (-Z))/2` and of a polynomial in `(exp Z + exp (-Z))/2` which has the
value `θ / sin θ` at `cos θ`, and `exp (-Z)`, the inverse of `𝒰(q, K)`, is a polynomial in
`𝒰(q, K)`.
-/
import AlbertPairChannels.PolarSpectrum
import AlbertPairChannels.LogChart
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.Analysis.InnerProductSpace.Spectrum

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open NormedSpace (exp)
open scoped RealInnerProductSpace

section general

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- On an eigenvector of `Z²` for `-θ²` the exponential is `cos θ + (sin θ / θ) Z`. -/
lemma exp_apply_eigen {Z : H →L[ℝ] H} {x : H} {θ : ℝ} (hθ : θ ≠ 0)
    (hx : Z (Z x) = -(θ ^ 2) • x) : exp Z x = Real.cos θ • x + (Real.sin θ / θ) • Z x := by
  let F : ℝ → H := fun t => Real.cos (t * θ) • x + (Real.sin (t * θ) / θ) • Z x
  have hF : ∀ t, HasDerivAt F (Z (F t)) t := fun t => by
    have h0 : HasDerivAt (fun t : ℝ => t * θ) θ t := by
      simpa using (hasDerivAt_id t).mul_const θ
    have h1 := (h0.cos.smul_const x).add ((h0.sin.div_const θ).smul_const (Z x))
    refine h1.congr_deriv ?_
    change _ = Z (Real.cos (t * θ) • x + (Real.sin (t * θ) / θ) • Z x)
    rw [map_add, map_smul, map_smul, hx, mul_div_assoc, div_self hθ, mul_one, smul_smul, add_comm]
    congr 1
    rw [show Real.sin (t * θ) / θ * -θ ^ 2 = -Real.sin (t * θ) * θ by field_simp]
  have hG : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (t • -Z) (F t)) 0 t := fun t => by
    have h2 := (hasDerivAt_exp_smul_const (-Z) t).clm_apply (hF t)
    refine h2.congr_deriv ?_
    change exp (t • -Z) (-Z (F t)) + exp (t • -Z) (Z (F t)) = 0
    rw [← map_add, neg_add_cancel, map_zero]
  have h3 := is_const_of_deriv_eq_zero (fun t => (hG t).differentiableAt)
    (fun t => (hG t).deriv) 1 0
  have h4 : exp (-Z) (F 1) = x := by
    have h5 : exp ((0 : ℝ) • -Z) (F 0) = x := by
      simp [F]
    rw [← h5, ← h3, one_smul]
  have h6 := exp_neg_apply (-Z) (F 1)
  rw [h4, neg_neg] at h6
  rw [h6]; simp [F]

lemma exp_apply_of_zero {Z : H →L[ℝ] H} {x : H} (hx : Z x = 0) : exp Z x = x := by
  have hG : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (t • Z) x) 0 t := fun t => by
    have h2 := (hasDerivAt_exp_smul_const Z t).clm_apply (hasDerivAt_const t x)
    refine h2.congr_deriv ?_
    change exp (t • Z) (Z x) + exp (t • Z) 0 = 0
    rw [hx, map_zero, add_zero]
  have h3 := is_const_of_deriv_eq_zero (fun t => (hG t).differentiableAt)
    (fun t => (hG t).deriv) 1 0
  simpa using h3

omit [FiniteDimensional ℝ H] in
lemma aeval_apply_eigen {A : Module.End ℝ H} {x : H} {c : ℝ} (h : A x = c • x)
    (p : Polynomial ℝ) : Polynomial.aeval A p x = p.eval c • x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n r =>
    have h1 : ∀ n : ℕ, (A ^ n) x = c ^ n • x := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ]
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, h1, Polynomial.eval_monomial,
      Module.algebraMap_end_apply, smul_smul]

/-- A skew operator of norm less than `π` is a polynomial in `exp Z` and `exp (-Z)`. -/
lemma skew_eq_poly {Z : H →L[ℝ] H} (hs : ∀ x y, ⟪Z x, y⟫ = -⟪x, Z y⟫) (hn : ‖Z‖ < Real.pi) :
    ∃ g : Polynomial ℝ, Z.toLinearMap =
      Polynomial.aeval ((1 / 2 : ℝ) • ((exp Z).toLinearMap + (exp (-Z)).toLinearMap)) g *
        ((1 / 2 : ℝ) • ((exp Z).toLinearMap - (exp (-Z)).toLinearMap)) := by
  let S : H →ₗ[ℝ] H := -(Z.toLinearMap ∘ₗ Z.toLinearMap)
  have hS : ∀ x, S x = -Z (Z x) := fun _ => rfl
  have hSs : S.IsSymmetric := fun x y => by
    rw [hS, hS, inner_neg_left, inner_neg_right, hs, hs x, neg_neg]
  let b := hSs.eigenvectorBasis rfl
  let μ : Fin (Module.finrank ℝ H) → ℝ := hSs.eigenvalues rfl
  have hb : ∀ i, Z (Z (b i)) = -μ i • b i := fun i => by
    have h : S (b i) = μ i • b i := hSs.apply_eigenvectorBasis rfl i
    rw [hS] at h
    rw [neg_smul, ← h, neg_neg]
  have hμ : ∀ i, μ i = ‖Z (b i)‖ ^ 2 := fun i => by
    have h1 : ⟪b i, b i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]
    have h2 := hs (b i) (Z (b i))
    rw [hb, real_inner_smul_right, h1, real_inner_self_eq_norm_sq] at h2
    linarith
  let θ : Fin (Module.finrank ℝ H) → ℝ := fun i => ‖Z (b i)‖
  have hθ0 : ∀ i, 0 ≤ θ i := fun i => norm_nonneg _
  have hθ1 : ∀ i, θ i < Real.pi := fun i => by
    have h := Z.le_opNorm (b i)
    rw [b.norm_eq_one, mul_one] at h
    exact h.trans_lt hn
  have hc : ∀ i, Real.arccos (Real.cos (θ i)) = θ i := fun i =>
    Real.arccos_cos (hθ0 i) (hθ1 i).le
  let G : ℝ → ℝ := fun c => Real.arccos c / Real.sin (Real.arccos c)
  let s : Finset ℝ := univ.image fun i => Real.cos (θ i)
  let g : Polynomial ℝ := Lagrange.interpolate s id G
  have hg : ∀ i, g.eval (Real.cos (θ i)) = θ i / Real.sin (θ i) := fun i => by
    have h := Lagrange.eval_interpolate_at_node (s := s) (v := id) (i := Real.cos (θ i)) G
      Function.injective_id.injOn (mem_image_of_mem _ (mem_univ i))
    change g.eval (Real.cos (θ i)) = G (Real.cos (θ i)) at h
    rw [h]; simp only [G, hc]
  refine ⟨g, b.toBasis.ext fun i => ?_⟩
  rw [b.coe_toBasis, Module.End.mul_apply]
  change Z (b i) =
    (Polynomial.aeval ((1 / 2 : ℝ) • ((exp Z).toLinearMap + (exp (-Z)).toLinearMap)) g :
      Module.End ℝ H) ((1 / 2 : ℝ) • (exp Z (b i) - exp (-Z) (b i)))
  by_cases h0 : θ i = 0
  · have h1 : Z (b i) = 0 := norm_eq_zero.1 h0
    rw [h1, exp_apply_of_zero h1, exp_apply_of_zero (Z := -Z) (by
      change -Z (b i) = 0
      rw [h1, neg_zero]), sub_self, smul_zero, map_zero]
  have key : ∀ x, Z (Z x) = -(θ i) ^ 2 • x →
      exp Z x = Real.cos (θ i) • x + (Real.sin (θ i) / θ i) • Z x ∧
      exp (-Z) x = Real.cos (θ i) • x - (Real.sin (θ i) / θ i) • Z x := fun x hx => by
    refine ⟨exp_apply_eigen h0 hx, (exp_apply_eigen (Z := -Z) h0 ?_).trans ?_⟩
    · change -Z (-Z x) = _
      rw [map_neg, neg_neg, hx]
    · change _ + _ • -Z x = _
      rw [smul_neg, sub_eq_add_neg]
  have hbi : Z (Z (b i)) = -(θ i) ^ 2 • b i := by rw [hb, hμ]
  obtain ⟨k1, k2⟩ := key (b i) hbi
  obtain ⟨k3, k4⟩ := key (Z (b i)) (by rw [hbi, map_smul])
  have hs0 : Real.sin (θ i) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne (hθ0 i) (Ne.symm h0)) (hθ1 i)).ne'
  have k5 : ((1 / 2 : ℝ) • ((exp Z).toLinearMap + (exp (-Z)).toLinearMap)) (Z (b i)) =
      Real.cos (θ i) • Z (b i) := by
    change (1 / 2 : ℝ) • (exp Z (Z (b i)) + exp (-Z) (Z (b i))) = _
    rw [k3, k4]; module
  rw [k1, k2]
  have k6 : (1 / 2 : ℝ) • (Real.cos (θ i) • b i + (Real.sin (θ i) / θ i) • Z (b i) -
      (Real.cos (θ i) • b i - (Real.sin (θ i) / θ i) • Z (b i))) =
      (Real.sin (θ i) / θ i) • Z (b i) := by module
  rw [k6, map_smul, aeval_apply_eigen k5, hg, smul_smul, div_mul_div_cancel₀ h0, div_self hs0,
    one_smul]

/-- The inverse of an invertible operator is a polynomial in it. -/
lemma exists_inv_poly {A B : Module.End ℝ H} (h : A * B = 1) :
    ∃ p : Polynomial ℝ, B = Polynomial.aeval A p := by
  have h0 : A.charpoly.coeff 0 ≠ 0 := fun h0 => by
    have h1 := LinearMap.det_eq_sign_charpoly_coeff A
    have h2 := congrArg LinearMap.det h
    rw [_root_.map_mul, h1, h0, mul_zero, zero_mul, _root_.map_one] at h2
    exact zero_ne_one h2
  have hBA : B * A = 1 := mul_eq_one_comm.1 h
  have h1 := LinearMap.aeval_self_charpoly A
  have h2 : A.charpoly = A.charpoly.divX * Polynomial.X + Polynomial.C (A.charpoly.coeff 0) :=
    (Polynomial.divX_mul_X_add _).symm
  rw [h2, map_add, _root_.map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h1
  have h3 := congrArg (· * B) h1
  simp only [add_mul, mul_assoc, h, mul_one, zero_mul] at h3
  refine ⟨Polynomial.C (-(A.charpoly.coeff 0)⁻¹) * A.charpoly.divX, ?_⟩
  rw [_root_.map_mul, Polynomial.aeval_C, eq_neg_of_add_eq_zero_left h3, mul_neg, ← neg_mul,
    ← map_neg, neg_neg, ← mul_assoc, ← _root_.map_mul, inv_mul_cancel₀ h0, _root_.map_one, one_mul]

/-- A skew operator of norm less than `π` is a polynomial in its exponential. -/
theorem skew_mem_adjoin {Z : H →L[ℝ] H} (hs : ∀ x y, ⟪Z x, y⟫ = -⟪x, Z y⟫) (hn : ‖Z‖ < Real.pi) :
    ∃ p : Polynomial ℝ, Z.toLinearMap = Polynomial.aeval (exp Z).toLinearMap p := by
  obtain ⟨g, hg⟩ := skew_eq_poly hs hn
  obtain ⟨p, hp⟩ := exists_inv_poly (A := (exp Z).toLinearMap) (B := (exp (-Z)).toLinearMap)
    (LinearMap.ext fun x => by
      have h := exp_neg_apply (-Z) x
      rwa [neg_neg] at h)
  let A := (exp Z).toLinearMap
  have h1 : ∀ r : ℝ, ∀ q : Polynomial ℝ, r • Polynomial.aeval A q = Polynomial.aeval A (r • q) :=
    fun r q => (map_smul _ r q).symm
  refine ⟨g.comp ((1 / 2 : ℝ) • (Polynomial.X + p)) * ((1 / 2 : ℝ) • (Polynomial.X - p)), ?_⟩
  rw [hg, hp, _root_.map_mul, Polynomial.aeval_comp, map_smul, map_smul, map_add, map_sub,
    Polynomial.aeval_X]

end general

/-- **Corollary 6.17**: the logarithm of `𝒰(q, K)` is a polynomial of degree at most `12` in
`𝒰(q, K)`. Here the logarithm is a derivation `Z` with `exp Z = 𝒰(q, K)` whose operator norm is less
than `π`, so that its eigenvalues are in `i (-π, π)`. -/
theorem polar_log_mem {q K : J} (hq : q ∈ Om) (hK : K ∈ Om) {Z : J →L[ℝ] J} (hZ : Z ∈ derC)
    (hn : ‖Z‖ < Real.pi) (h : exp Z = F4.toCLM (Uc q K)) :
    ∃ p : Polynomial ℝ, p.degree < 13 ∧ Z.toLinearMap = Polynomial.aeval (F4.toEnd (Uc q K)) p := by
  obtain ⟨p, hp⟩ := skew_mem_adjoin (fun x y => DerJ.inner_left (D := Z.toLinearMap) hZ x y) hn
  have h1 : (exp Z).toLinearMap = F4.toEnd (Uc q K) := by rw [h]; rfl
  rw [h1] at hp
  obtain ⟨p', hp', h2⟩ := mem_poly12.1 (polar_poly_mem hq hK p)
  exact ⟨p', hp', hp.trans h2⟩

/-- **Corollary 6.17** for the logarithm in a chart of `F₄` (Definition 5.23) whose elements have
norm less than `π`: on the logarithm chart, `Log 𝒰(q, K)` is a polynomial of degree at most `12` in
`𝒰(q, K)`. -/
theorem polar_logF_mem {q K : J} (hq : q ∈ Om) (hK : K ∈ Om) {B : Set (J →L[ℝ] J)}
    (hB : IsLogChart B) (hn : ∀ Z ∈ B, ‖Z‖ < Real.pi)
    (h : ∃ Z ∈ B, exp Z = F4.toCLM (Uc q K)) :
    ∃ p : Polynomial ℝ, p.degree < 13 ∧
      (logF B (Uc q K)).toLinearMap = Polynomial.aeval (F4.toEnd (Uc q K)) p := by
  obtain ⟨Z, hZ, h1⟩ := h
  rw [logF_eq hB hZ h1.symm]
  exact polar_log_mem hq hK (hB.mem_derC hZ) (hn Z hZ) h1

end AlbertPairChannels
