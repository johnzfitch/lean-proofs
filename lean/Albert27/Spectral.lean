/-
"Albert 27", Proposition 5.1 and the tools for Sections 4 to 7: the spectral theorem in the carrier
and the transitivity of the automorphism group on ordered frames.

For an idempotent vector `w` the element `p = ⅓(1 + w)` is a primitive idempotent of `J`, and a
triple `a + b + c = 0` of idempotent vectors is a Jordan frame `p₁, p₂, p₃` of `J`. The paper quotes
the spectral theorem and the transitivity of `F₄` on frames. Here both are proved for every carrier,
with no Lie theory:

* a real root `t` of `X³ - ½B(x,x)X - C(x)` gives the idempotent vector `(x⋆x + t x)/μ`, and `x` is
  `½t` times it plus a vector of its `(-1)`-eigenspace;
* for an idempotent vector `w` the Peirce reflection, `-1` on `V_½(w)` and `1` on `ℝw ⊕ V_{-1}(w)`,
  is an automorphism, and one or two such reflections carry any idempotent vector to any other, also
  with a second idempotent vector held fixed.
-/
import Albert27.Carrier
import EiconalAlgebra.Idempotents
import EiconalAlgebra.InvariantPolynomials
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)

/-! ### The Peirce reflections -/

section Reflection

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V] {E : EiconalAlgebra k V}

/-- The Peirce reflection of an idempotent vector as a linear map: `1 - 2 pr`, with `pr` the
projection onto `V_½(w)`. -/
noncomputable def reflMap (E : EiconalAlgebra k V) (w : V) : V →ₗ[k] V := 1 - (2 : k) • halfProj E w

variable {w : V} (hw : IsIdem E w)

include hw

lemma reflMap_half {v : V} (hv : v ∈ half E w) : reflMap E w v = -v := by
  rw [reflMap, LinearMap.sub_apply, LinearMap.smul_apply, hw.halfProj_isProj.map_id v hv,
    Module.End.one_apply]
  module

lemma reflMap_self : reflMap E w w = w := by
  simp only [reflMap, halfProj, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    Module.End.one_apply, LinearMap.smulRight_apply, hw.form, L, hw.2]
  module

lemma reflMap_neg {v : V} (hv : v ∈ neg E w) : reflMap E w v = v := by
  simp only [reflMap, halfProj, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    Module.End.one_apply, LinearMap.smulRight_apply, hw.form_neg hv, L, mem_neg.1 hv]
  module

lemma reflMap_involutive : Function.Involutive (reflMap E w) := by
  intro x
  obtain ⟨u, hu, v, hv, hx⟩ := hw.decomp x
  rw [hx]
  simp only [map_add, map_smul, reflMap_half hw hu, reflMap_self hw, reflMap_neg hw hv, map_neg,
    neg_neg]

omit [CharZero k] hw in
/-- The product of two vectors given by their Peirce components. -/
private lemma parts [CharZero k] (hw : IsIdem E w) {u u' v v' : V} (s s' : k) (hu : u ∈ half E w)
    (hv : v ∈ neg E w) (hu' : u' ∈ half E w) (hv' : v' ∈ neg E w) :
    reflMap E w (E.mul (s • w + u + v) (s' • w + u' + v')) =
      E.mul (s • w - u + v) (s' • w - u' + v') := by
  have h1 : reflMap E w (E.mul u u') = E.mul u u' := by
    have h := hw.half_mul_half hu hu'
    have h2 : E.mul u u' = (12⁻¹ * E.B u u') • w + (E.mul u u' - (12⁻¹ * E.B u u') • w) := by abel
    rw [h2, map_add, map_smul, reflMap_self hw, reflMap_neg hw h]
  have h2 := reflMap_half hw (hw.half_mul_neg hu hv')
  have h3 := reflMap_half hw (hw.half_mul_neg hu' hv)
  have h4 : reflMap E w (E.mul v v') = E.mul v v' := by
    rw [hw.neg_mul_neg hv hv', map_neg, map_smul, reflMap_self hw]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, hw.2, E.comm u w, E.comm v w, mem_half.1 hu, mem_half.1 hu',
    mem_neg.1 hv, mem_neg.1 hv', E.comm v u', h1, h2, h3, h4, reflMap_self hw, map_neg,
    reflMap_half hw hu, reflMap_half hw hu', reflMap_neg hw hv, reflMap_neg hw hv']
  module

/-- The Peirce reflection as an invertible map. -/
noncomputable def refl : V ≃ₗ[k] V := LinearEquiv.ofInvolutive (reflMap E w) (reflMap_involutive hw)

lemma refl_apply (x : V) : refl hw x = reflMap E w x := rfl

/-- The Peirce reflection of an idempotent vector is an automorphism. -/
theorem refl_mem : refl hw ∈ Aut E := by
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · obtain ⟨u, hu, v, hv, hx⟩ := hw.decomp x
    obtain ⟨u', hu', v', hv', hy⟩ := hw.decomp y
    have e1 := form_half_neg hu hv'
    have e2 := form_half_neg hu' hv
    rw [E.symm] at e2
    rw [refl_apply, refl_apply, hx, hy]
    simp only [map_add, map_smul, reflMap_half hw hu, reflMap_self hw, reflMap_neg hw hv,
      reflMap_half hw hu', reflMap_neg hw hv', LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, map_neg, hw.form_half hu', E.symm u w, hw.form_half hu, e1, e2]
    simp
  · obtain ⟨u, hu, v, hv, hx⟩ := hw.decomp x
    obtain ⟨u', hu', v', hv', hy⟩ := hw.decomp y
    rw [refl_apply, refl_apply, refl_apply, hx, hy, parts hw _ _ hu hv hu' hv']
    simp only [map_add, map_smul, reflMap_half hw hu, reflMap_self hw, reflMap_neg hw hv,
      reflMap_half hw hu', reflMap_neg hw hv', ← sub_eq_add_neg]

end Reflection

/-! ### Rescaling and idempotent vectors over `ℝ` -/

section Real

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V} (hE : IsCarrier E)

include hE

lemma IsCarrier.exists_unit {y : V} (hy : y ≠ 0) {c : ℝ} (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ E.B (t • y) (t • y) = c := by
  have h := hE.pos y hy
  refine ⟨√(c / E.B y y), Real.sqrt_pos.2 (div_pos hc h), ?_⟩
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.mul_self_sqrt (div_pos hc h).le, div_mul_cancel₀ _ h.ne']

/-- In a subspace of positive dimension there are vectors of every positive length. -/
lemma IsCarrier.exists_form_eq (S : Submodule ℝ V) (hd : 0 < finrank ℝ S) {c : ℝ} (hc : 0 < c) :
    ∃ y ∈ S, E.B y y = c := by
  have := hE.finite
  obtain ⟨⟨x, hx⟩, hx0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).1 hd
  obtain ⟨t, -, ht⟩ := hE.exists_unit (y := x) (fun h => hx0 (Subtype.ext h)) hc
  exact ⟨t • x, S.smul_mem t hx, ht⟩

lemma IsCarrier.finrank_neg {w : V} (hw : IsIdem E w) :
    3 * finrank ℝ (neg E w) = finrank ℝ V + 1 := by
  have := hE.finite
  exact hw.finrank_neg_rho hE.nondeg hE.rho

lemma IsCarrier.finrank_half {w : V} (hw : IsIdem E w) :
    3 * finrank ℝ (half E w) + 4 = 2 * finrank ℝ V := by
  have := hE.finite
  exact hw.finrank_half_rho hE.nondeg hE.rho

lemma IsCarrier.finrank_U (f : Frame E) : 3 * finrank ℝ f.U + 2 = finrank ℝ V := by
  have := hE.finite
  exact f.finrank_U hE.nondeg hE.rho

lemma IsCarrier.two_le_neg {w : V} (hw : IsIdem E w) : 2 ≤ finrank ℝ (neg E w) := by
  have h1 := hE.finrank_neg hw
  have h2 := hE.three_le
  omega

/-- Every idempotent vector is the first vector of a frame. -/
lemma IsCarrier.exists_frame {w : V} (hw : IsIdem E w) : ∃ f : Frame E, f.a = w := by
  obtain ⟨y, hy, hyy⟩ := hE.exists_form_eq (neg E w) (by have := hE.two_le_neg hw; omega)
    (c := 9 / 2) (by norm_num)
  exact ⟨frameOf hw hy hyy, rfl⟩

omit hE in
/-- The cubic `X³ - pX - q` has a real root. -/
lemma exists_cubic_root (p q : ℝ) : ∃ t : ℝ, t ^ 3 - p * t - q = 0 := by
  let M := 1 + |p| + |q|
  have hM : 1 ≤ M := by simp only [M]; linarith [abs_nonneg p, abs_nonneg q]
  have h1 : (-M) ^ 3 - p * (-M) - q ≤ 0 := by
    have hp := le_abs_self p
    have hq := neg_abs_le q
    have : p * M ≤ |p| * M := by gcongr
    nlinarith [abs_nonneg p, abs_nonneg q, mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ M),
      sq_nonneg M, mul_nonneg (abs_nonneg q) (sub_nonneg.2 hM)]
  have h2 : 0 ≤ M ^ 3 - p * M - q := by
    have hp := le_abs_self p
    have hq := le_abs_self q
    have : p * M ≤ |p| * M := by gcongr
    nlinarith [abs_nonneg p, abs_nonneg q, mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ M),
      sq_nonneg M, mul_nonneg (abs_nonneg q) (sub_nonneg.2 hM)]
  have hc : Continuous fun t : ℝ => t ^ 3 - p * t - q := by fun_prop
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hc.continuousOn ⟨h1, h2⟩
  exact ⟨t, ht⟩

/-- For `x ≠ 0` there are an idempotent vector `w` and a number `r` with `x - ½r w` in
`V_{-1}(w)`. Here `w` is a multiple of `x⋆x + t x` for a real root `t` of `X³ - ½B(x,x)X - C(x)`, or
of `x` if that vector is 0. -/
lemma IsCarrier.exists_idem {x : V} (hx : x ≠ 0) :
    ∃ w, ∃ r : ℝ, IsIdem E w ∧ x - (r / 2) • w ∈ neg E w := by
  obtain ⟨t, ht⟩ := exists_cubic_root (E.B x x / 2) (E.C x)
  set s := E.B x x with hs
  have hs0 : 0 < s := hE.pos x hx
  have hC : E.C x = t ^ 3 - s / 2 * t := by linarith
  have hqx : E.B (E.mul x x) x = 3 * E.C x := by rw [C_def]; ring
  by_cases hv : E.mul x x + t • x = 0
  · have h1 : E.mul x x = -(t • x) := by rw [← add_eq_zero_iff_eq_neg, hv]
    have ht0 : t ≠ 0 := by
      rintro rfl
      have h2 := E.form_sq_sq x
      rw [h1, zero_smul, neg_zero, map_zero, ← hs] at h2
      have : 0 < 6⁻¹ * s ^ 2 := by positivity
      linarith
    refine ⟨(-t⁻¹) • x, -2 * t, ⟨smul_ne_zero (neg_ne_zero.2 (inv_ne_zero ht0)) hx, ?_⟩, ?_⟩
    · simp only [map_smul, LinearMap.smul_apply, h1, smul_neg, smul_smul]
      rw [← neg_smul]
      congr 1; field_simp
    · have h2 : x - (-2 * t / 2) • (-t⁻¹) • x = 0 := by
        rw [smul_smul, show -2 * t / 2 * -t⁻¹ = 1 by field_simp, one_smul, sub_self]
      rw [h2]; exact zero_mem _
  · set v := E.mul x x + t • x with hvd
    set m := t ^ 2 - s / 6 with hm
    have hvv : E.mul v v = m • v := by
      simp only [hvd, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, E.sq_mul_sq,
        E.comm (E.mul x x) x, E.eiconal, ← hs, hC, hm]
      module
    have hBv : E.B v v = 6 * m ^ 2 := by
      have e : E.B x (E.mul x x) = 3 * E.C x := by rw [E.symm, hqx]
      simp only [hvd, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, E.form_sq_sq,
        hqx, e, smul_eq_mul, ← hs, hC, hm]
      ring
    have hm0 : m ≠ 0 := by
      intro h
      have := hE.pos v hv
      rw [hBv, h] at this
      norm_num at this
    refine ⟨m⁻¹ • v, t, ⟨smul_ne_zero (inv_ne_zero hm0) hv, ?_⟩, ?_⟩
    · rw [map_smul, map_smul, LinearMap.smul_apply, hvv, smul_smul, smul_smul]
      congr 1; field_simp
    · have hvx : E.mul v x = t • v - m • x := by
        simp only [hvd, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          E.comm (E.mul x x) x, E.eiconal, ← hs, hm]
        module
      rw [mem_neg, map_smul, LinearMap.smul_apply, map_sub, map_smul, map_smul, hvv, hvx]
      have h1 : m⁻¹ • m • x = x := inv_smul_smul₀ hm0 x
      have h2 : m⁻¹ • m • v = v := inv_smul_smul₀ hm0 v
      clear_value v
      rw [smul_sub, smul_sub, h1, h2]
      module

omit hE in
/-- The vector `⅓(r w₁ + s w₂ + t w₃)` of a frame. For `r + s + t = 0` it is the diagonal element
`r p₁ + s p₂ + t p₃` with `pᵢ = ⅓(1 + wᵢ)`, see `ofV_diag`. -/
noncomputable def diag (f : Frame E) (r s t : ℝ) : V := (3⁻¹ : ℝ) • (r • f.a + s • f.b + t • f.c)

omit hE in
/-- In `J` the vector `diag f r s t` is `r p₁ + s p₂ + t p₃`, if `r + s + t = 0`. -/
lemma ofV_diag (f : Frame E) {r s t : ℝ} (h : r + s + t = 0) : J.ofV E (diag f r s t) =
    r • idemOf E f.a + s • idemOf E f.b + t • idemOf E f.c := by
  ext
  · simp only [J.ofV_re, idemOf, J.add_re, J.smul_re]
    linear_combination -(3⁻¹ : ℝ) * h
  · simp only [diag, J.ofV_im, idemOf, J.add_im, J.smul_im]
    module

/-- Spectral theorem in the carrier. Every `x` is `r₁ p₁ + r₂ p₂ + r₃ p₃` with `r₁ + r₂ + r₃ = 0`,
for a Jordan frame `p₁, p₂, p₃`. -/
theorem IsCarrier.spectral (x : V) : ∃ (f : Frame E) (r s t : ℝ), r + s + t = 0 ∧
    x = diag f r s t := by
  have := hE.finite
  have := hE.nontrivial
  by_cases hx : x = 0
  · obtain ⟨z, hz⟩ := exists_ne (0 : V)
    obtain ⟨w, -, hw, -⟩ := hE.exists_idem hz
    obtain ⟨f, -⟩ := hE.exists_frame hw
    exact ⟨f, 0, 0, 0, by simp, by simp [diag, hx]⟩
  · obtain ⟨w, t, hw, hy⟩ := hE.exists_idem hx
    set y := x - (t / 2) • w with hyd
    by_cases hy0 : y = 0
    · obtain ⟨f, rfl⟩ := hE.exists_frame hw
      refine ⟨f, t, -(t / 2), -(t / 2), by ring, ?_⟩
      have h1 : x = (t / 2) • f.a := by rw [← sub_eq_zero, ← hyd, hy0]
      rw [diag, f.c_eq]
      conv_lhs => rw [h1]
      module
    · obtain ⟨r, hr, hrr⟩ := hE.exists_unit hy0 (c := 9 / 2) (by norm_num)
      refine ⟨frameOf hw ((neg E w).smul_mem r hy) hrr, t, -(t / 2) + 3 / (2 * r),
        -(t / 2) - 3 / (2 * r), by ring, ?_⟩
      have h1 : x = (t / 2) • w + y := by rw [hyd]; abel
      conv_lhs => rw [h1]
      simp only [diag, frameOf]
      match_scalars <;> field_simp <;> ring

omit hE in
/-- The invariants of a diagonal element with `r + s + t = 0` are the elementary symmetric functions
of the eigenvalues: `B(x,x) = -2 e₂` and `C(x) = e₃`. -/
lemma form_diag (f : Frame E) {r s t : ℝ} (h : r + s + t = 0) :
    E.B (diag f r s t) (diag f r s t) = -2 * (r * s + r * t + s * t) ∧
      E.C (diag f r s t) = r * s * t := by
  have h1 := form_plane f (3⁻¹ * r) (3⁻¹ * s) (3⁻¹ * t) (by linear_combination 3⁻¹ * h)
  simp only [diag, smul_add, smul_smul]
  exact ⟨h1.1.trans (by ring), h1.2.trans (by ring)⟩

/-- The idempotent vectors span `V`. -/
theorem IsCarrier.span_idem : Submodule.span ℝ {w | IsIdem E w} = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨f, r, s, t, -, rfl⟩ := hE.spectral x
  have h : ∀ w, IsIdem E w → w ∈ Submodule.span ℝ {w | IsIdem E w} :=
    fun w hw => Submodule.subset_span hw
  exact Submodule.smul_mem _ _ (add_mem (add_mem (Submodule.smul_mem _ _ (h _ f.ha))
    (Submodule.smul_mem _ _ (h _ f.hb))) (Submodule.smul_mem _ _ (h _ f.hc)))

omit hE in
lemma diag_rot (f : Frame E) (r s t : ℝ) : diag f.rot r s t = diag f t r s := by
  simp only [diag, Frame.rot]; module

omit hE in
lemma diag_swap (f : Frame E) (r s t : ℝ) : diag f.swap r s t = diag f s r t := by
  simp only [diag, Frame.swap]; module

/-- The spectral theorem with the eigenvalues in decreasing order. -/
theorem IsCarrier.spectral_sorted (x : V) : ∃ (f : Frame E) (r s t : ℝ), r + s + t = 0 ∧ s ≤ r ∧
    t ≤ s ∧ x = diag f r s t := by
  obtain ⟨f, r, s, t, h, hx⟩ := hE.spectral x
  rcases le_total r s with h1 | h1 <;> rcases le_total s t with h2 | h2 <;>
    rcases le_total r t with h3 | h3
  · exact ⟨f.swap.rot.rot, t, s, r, by linarith, h2, h1, by
      rw [diag_rot, diag_rot, diag_swap]; exact hx⟩
  · exact ⟨f.swap.rot.rot, t, s, r, by linarith, h2, h1, by
      rw [diag_rot, diag_rot, diag_swap]; exact hx⟩
  · exact ⟨f.rot, s, t, r, by linarith, h2, h3, by rw [diag_rot]; exact hx⟩
  · exact ⟨f.swap, s, r, t, by linarith, h1, h3, by rw [diag_swap]; exact hx⟩
  · exact ⟨f.rot.rot, t, r, s, by linarith, h3, h1, by rw [diag_rot, diag_rot]; exact hx⟩
  · exact ⟨f.swap.rot, r, t, s, by linarith, h3, h2, by rw [diag_rot, diag_swap]; exact hx⟩
  · exact ⟨f, r, s, t, h, h1, h2, hx⟩
  · exact ⟨f, r, s, t, h, h1, h2, hx⟩

omit hE in
/-- An ordered triple of numbers is determined by its elementary symmetric functions. -/
lemma sorted_unique {r s t r' s' t' : ℝ} (h1 : r + s + t = r' + s' + t')
    (h2 : r * s + r * t + s * t = r' * s' + r' * t' + s' * t') (h3 : r * s * t = r' * s' * t')
    (hs : s ≤ r) (ht : t ≤ s) (hs' : s' ≤ r') (ht' : t' ≤ s') : r = r' ∧ s = s' ∧ t = t' := by
  have key : ∀ {r s t r' s' t' : ℝ}, r + s + t = r' + s' + t' →
      r * s + r * t + s * t = r' * s' + r' * t' + s' * t' → r * s * t = r' * s' * t' →
      ∀ u, (u = r' ∨ u = s' ∨ u = t') → u = r ∨ u = s ∨ u = t := by
    intro r s t r' s' t' h1 h2 h3 u hu
    have h4 : (u - r') * (u - s') * (u - t') = 0 := by
      rcases hu with h | h | h <;> rw [h] <;> ring
    have h5 : (u - r) * (u - s) * (u - t) = 0 := by
      linear_combination h4 - u ^ 2 * h1 + u * h2 - h3
    rcases mul_eq_zero.1 h5 with h5 | h5
    · rcases mul_eq_zero.1 h5 with h5 | h5
      · exact Or.inl (sub_eq_zero.1 h5)
      · exact Or.inr (Or.inl (sub_eq_zero.1 h5))
    · exact Or.inr (Or.inr (sub_eq_zero.1 h5))
  have a1 : r' ≤ r := by
    rcases key h1 h2 h3 r' (Or.inl rfl) with h | h | h <;> linarith
  have a2 : r ≤ r' := by
    rcases key h1.symm h2.symm h3.symm r (Or.inl rfl) with h | h | h <;> linarith
  have a3 : t ≤ t' := by
    rcases key h1 h2 h3 t' (Or.inr (Or.inr rfl)) with h | h | h <;> linarith
  have a4 : t' ≤ t := by
    rcases key h1.symm h2.symm h3.symm t (Or.inr (Or.inr rfl)) with h | h | h <;> linarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### Transitivity -/

variable (E) in
/-- The group generated by the Peirce reflections of the idempotent vectors. -/
noncomputable def reflGroup : Subgroup (V ≃ₗ[ℝ] V) :=
  Subgroup.closure {g | ∃ (w : V) (hw : IsIdem E w), g = refl hw}

omit hE in
lemma refl_mem_reflGroup {w : V} (hw : IsIdem E w) : refl hw ∈ reflGroup E :=
  Subgroup.subset_closure ⟨w, hw, rfl⟩

omit hE in
lemma reflGroup_le : reflGroup E ≤ Aut E :=
  (Subgroup.closure_le _).2 fun _ ⟨_, hw, h⟩ => h ▸ refl_mem hw

omit hE in
/-- The reflection in `m = -½a + z`, `z ∈ V_{-1}(a)`, `B(z,z) = 9/2`, fixes `a` and is the
reflection in the line of `z` on `V_{-1}(a)`. -/
lemma refl_second' {a z : V} (ha : IsIdem E a) (hz : z ∈ neg E a) (hzz : E.B z z = 9 / 2) :
    ∃ g ∈ reflGroup E, g a = a ∧ ∀ y ∈ neg E a, g y = -y + (4 / 9 * E.B z y) • z := by
  let f := frameOf ha hz hzz
  have hb : f.b = -((2⁻¹ : ℝ) • a) + z := rfl
  refine ⟨refl f.hb, refl_mem_reflGroup f.hb, ?_⟩
  have h1 : refl f.hb a = a := by
    have h2 : a + (2⁻¹ : ℝ) • f.b ∈ neg E f.b := by
      have h3 : E.mul f.b a = f.c := by rw [E.comm]; exact f.mul_ab
      rw [mem_neg, map_add, map_smul, f.hb.2, h3, f.c_eq]
      change -a - f.b + _ = _
      module
    have h4 := reflMap_neg f.hb h2
    rw [map_add, map_smul, reflMap_self f.hb] at h4
    exact add_right_cancel h4
  refine ⟨h1, fun y hy => ?_⟩
  have hz1 : refl f.hb z = z := by
    have h2 : z = f.b + (2⁻¹ : ℝ) • a := by rw [hb]; abel
    conv_lhs => rw [h2, map_add, map_smul, h1, refl_apply, reflMap_self f.hb]
    exact h2.symm
  have h5 : y - (2 / 9 * E.B z y) • z ∈ half E f.b := by
    have h6 : E.B z (y - (2 / 9 * E.B z y) • z) = 0 := by
      rw [map_sub, map_smul, hzz, smul_eq_mul]; ring
    have h7 : y - (2 / 9 * E.B z y) • z ∈ neg E a := sub_mem hy (Submodule.smul_mem _ _ hz)
    rw [mem_half, hb, map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, mem_neg.1 h7, ha.neg_mul_neg hz h7, h6]
    module
  have h8 := reflMap_half f.hb h5
  rw [← refl_apply f.hb, map_sub, map_smul, hz1] at h8
  linear_combination (norm := module) h8

omit hE in
lemma refl_second {a z : V} (ha : IsIdem E a) (hz : z ∈ neg E a) (hzz : E.B z z = 9 / 2) :
    ∃ g ∈ Aut E, g a = a ∧ ∀ y ∈ neg E a, g y = -y + (4 / 9 * E.B z y) • z := by
  obtain ⟨g, hg, h⟩ := refl_second' ha hz hzz
  exact ⟨g, reflGroup_le hg, h⟩

/-- The group fixing an idempotent vector `a` is transitive on the vectors of length² `9/2` in
`V_{-1}(a)`. -/
lemma IsCarrier.exists_fix' {a y y' : V} (ha : IsIdem E a) (hy : y ∈ neg E a) (hy' : y' ∈ neg E a)
    (h : E.B y y = 9 / 2) (h' : E.B y' y' = 9 / 2) :
    ∃ g ∈ reflGroup E, g a = a ∧ g y = y' := by
  have := hE.finite
  by_cases h0 : y + y' = 0
  · have h1 := finrank_inf_ker (E := E) (neg E a) y
    have h2 := hE.two_le_neg ha
    obtain ⟨z, hz, hzz⟩ := hE.exists_form_eq (neg E a ⊓ LinearMap.ker (E.B y)) (by omega)
      (c := 9 / 2) (by norm_num)
    obtain ⟨g, hg, hga, hgy⟩ := refl_second' ha hz.1 hzz
    refine ⟨g, hg, hga, ?_⟩
    have h3 : E.B z y = 0 := by rw [E.symm]; exact hz.2
    rw [hgy y hy, h3, mul_zero, zero_smul, add_zero]
    exact neg_eq_of_add_eq_zero_right h0
  · obtain ⟨t, ht, htt⟩ := hE.exists_unit h0 (c := 9 / 2) (by norm_num)
    obtain ⟨g, hg, hga, hgy⟩ := refl_second' ha ((neg E a).smul_mem t (add_mem hy hy')) htt
    refine ⟨g, hg, hga, ?_⟩
    rw [hgy y hy, smul_smul]
    simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, h, h',
      E.symm y' y] at htt ⊢
    have : 4 / 9 * (t * (9 / 2 + E.B y y')) * t = 1 := by linear_combination (2 / 9) * htt
    rw [this]; module

lemma IsCarrier.exists_fix {a y y' : V} (ha : IsIdem E a) (hy : y ∈ neg E a) (hy' : y' ∈ neg E a)
    (h : E.B y y = 9 / 2) (h' : E.B y' y' = 9 / 2) : ∃ g ∈ Aut E, g a = a ∧ g y = y' := by
  obtain ⟨g, hg, h⟩ := hE.exists_fix' ha hy hy' h h'
  exact ⟨g, reflGroup_le hg, h⟩

omit hE in
/-- Two different idempotent vectors `w`, `w'` have a common neighbour: an idempotent vector `v`
that forms a frame with each of them. -/
lemma exists_common {w w' : V} (hw : IsIdem E w) (hw' : IsIdem E w') (h : E.B w w' < 6) :
    ∃ v, IsIdem E v ∧ IsIdem E (-w - v) ∧ IsIdem E (-w' - v) := by
  set b := E.B w w' with hb
  set z := E.mul w w' with hz
  have h6 : 6 - b ≠ 0 := by intro h0; linarith
  have e1 : E.mul w z = (6⁻¹ * b) • w + (2⁻¹ : ℝ) • w' - (2⁻¹ : ℝ) • z := by
    have h1 := E.linE w w'
    rw [hw.2, hw.form, E.comm w' w, ← hb, ← hz] at h1
    linear_combination (norm := module) (2⁻¹ : ℝ) • h1
  have e2 : E.mul w' z = (6⁻¹ * b) • w' + (2⁻¹ : ℝ) • w - (2⁻¹ : ℝ) • z := by
    have h1 := E.linE w' w
    rw [hw'.2, hw'.form, E.comm w' w, E.symm w' w, ← hb, ← hz] at h1
    linear_combination (norm := module) (2⁻¹ : ℝ) • h1
  have b1 : E.B w z = b := by rw [hz, ← E.mul_adj, hw.2]
  have b2 : E.B w' z = b := by rw [hz, E.comm w w', ← E.mul_adj, hw'.2, E.symm]
  have e3 : E.mul z z = (6⁻¹ * b) • (z + w + w') - E.mul w (E.mul w' z) -
      E.mul w' (E.mul w z) := by
    have h1 := E.polarized z w w'
    rw [← hz, E.comm z w, E.symm z w, b1, b2, ← hb] at h1
    linear_combination (norm := module) h1
  rw [e2, e1] at e3
  simp only [map_add, map_sub, map_smul, hw.2, hw'.2, e1, e2, ← hz, E.comm w' w] at e3
  let v := (3 / (6 - b)) • ((2 : ℝ) • z - w - w')
  have bv : E.B w v = -3 := by
    simp only [v, map_smul, map_sub, b1, hw.form, ← hb, smul_eq_mul]; field_simp; ring
  have bv' : E.B w' v = -3 := by
    simp only [v, map_smul, map_sub, b2, hw'.form, E.symm w' w, ← hb, smul_eq_mul]
    field_simp; ring
  have m1 : E.mul w v = -w - v := by
    simp only [v, map_smul, map_sub, e1, hw.2, ← hz]
    match_scalars <;> field_simp <;> ring
  have m2 : E.mul w' v = -w' - v := by
    simp only [v, map_smul, map_sub, e2, hw'.2, E.comm w' w, ← hz]
    match_scalars <;> field_simp <;> ring
  have hv : IsIdem E v := by
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [h0, map_zero] at bv; norm_num at bv
    · simp only [v, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, e1, e2, e3,
        hw.2, hw'.2, E.comm z w, E.comm z w', E.comm w' w, ← hz]
      match_scalars <;> field_simp <;> ring
  have key : ∀ u, IsIdem E u → E.B u v = -3 → E.mul u v = -u - v → IsIdem E (-u - v) := by
    intro u hu h1 h2
    refine ⟨fun h0 => ?_, ?_⟩
    · have h3 := congrArg (E.B u) h0
      rw [map_sub, map_neg, hu.form, h1, map_zero] at h3
      norm_num at h3
    · simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, hu.2, hv.2,
        E.comm v u, h2]
      module
  exact ⟨v, hv, key w hw bv m1, key w' hw' bv' m2⟩

lemma IsCarrier.form_lt {w w' : V} (hw : IsIdem E w) (hw' : IsIdem E w') (h : w ≠ w') :
    E.B w w' < 6 := by
  have h1 := hE.pos (w - w') (sub_ne_zero.2 h)
  simp only [map_sub, LinearMap.sub_apply, hw.form, hw'.form, E.symm w' w] at h1
  linarith

omit hE in
/-- In a frame `b = -½a + y` with `y` in `V_{-1}(a)` and `B(y,y) = 9/2`. -/
lemma frame_second (f : Frame E) : f.b + (2⁻¹ : ℝ) • f.a ∈ neg E f.a ∧
    E.B (f.b + (2⁻¹ : ℝ) • f.a) (f.b + (2⁻¹ : ℝ) • f.a) = 9 / 2 := by
  constructor
  · rw [mem_neg, map_add, map_smul, f.ha.2, f.mul_ab, f.c_eq]; module
  · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, f.ha.form, f.hb.form,
      f.form_ab, E.symm f.b f.a, smul_eq_mul]
    norm_num

lemma IsCarrier.idem_transitive' {w w' : V} (hw : IsIdem E w) (hw' : IsIdem E w') :
    ∃ g ∈ reflGroup E, g w = w' := by
  by_cases h : w = w'
  · exact ⟨1, one_mem _, h⟩
  obtain ⟨v, hv, h1, h2⟩ := exists_common hw hw' (hE.form_lt hw hw' h)
  let f : Frame E := ⟨v, w, -w - v, hv, hw, h1, by abel⟩
  let f' : Frame E := ⟨v, w', -w' - v, hv, hw', h2, by abel⟩
  obtain ⟨m, mm⟩ := frame_second f
  obtain ⟨m', mm'⟩ := frame_second f'
  obtain ⟨g, hg, hga, hgy⟩ := hE.exists_fix' hv m m' mm mm'
  refine ⟨g, hg, ?_⟩
  rw [map_add, map_smul] at hgy
  change g w + (2⁻¹ : ℝ) • g v = w' + (2⁻¹ : ℝ) • v at hgy
  rw [hga] at hgy
  exact add_right_cancel hgy

/-- Automorphisms carry any idempotent vector to any other: `F₄` is transitive on the primitive
idempotents. -/
theorem IsCarrier.idem_transitive {w w' : V} (hw : IsIdem E w) (hw' : IsIdem E w') :
    ∃ g ∈ Aut E, g w = w' := by
  obtain ⟨g, hg, h⟩ := hE.idem_transitive' hw hw'
  exact ⟨g, reflGroup_le hg, h⟩

/-- The group generated by the Peirce reflections is transitive on the ordered frames. -/
lemma IsCarrier.frame_transitive' (f f' : Frame E) :
    ∃ g ∈ reflGroup E, g f.a = f'.a ∧ g f.b = f'.b ∧ g f.c = f'.c := by
  obtain ⟨g, hg, hga⟩ := hE.idem_transitive' f.ha f'.ha
  obtain ⟨m, mm⟩ := frame_second (Aut.frame (reflGroup_le hg) f)
  obtain ⟨m', mm'⟩ := frame_second f'
  have e : (Aut.frame (reflGroup_le hg) f).a = f'.a := hga
  rw [e] at m mm
  obtain ⟨h, hh, hha, hhy⟩ := hE.exists_fix' f'.ha m m' mm mm'
  have e1 : h (g f.a) = f'.a := by rw [hga, hha]
  have e2 : h (g f.b) = f'.b := by
    rw [map_add, map_smul, hha] at hhy
    exact add_right_cancel hhy
  refine ⟨h * g, mul_mem hh hg, e1, e2, ?_⟩
  change h (g f.c) = f'.c
  rw [f.c_eq, f'.c_eq, map_sub, map_neg, map_sub, map_neg, e1, e2]

/-- Proposition 5.1, first claim: `F₄ = Aut(J)` acts transitively on the ordered Jordan frames. The
paper states it for `H₃(𝕆)`; it is proved for every carrier. -/
theorem IsCarrier.frame_transitive (f f' : Frame E) :
    ∃ g ∈ Aut E, g f.a = f'.a ∧ g f.b = f'.b ∧ g f.c = f'.c := by
  obtain ⟨g, hg, h⟩ := hE.frame_transitive' f f'
  exact ⟨g, reflGroup_le hg, h⟩

/-- Two vectors with the same values of `q` and `N` lie in the same orbit of `Aut(J)`. -/
theorem IsCarrier.conjugate {x y : V} (h2 : E.B x x = E.B y y) (h3 : E.C x = E.C y) :
    ∃ g ∈ Aut E, g x = y := by
  obtain ⟨f, r, s, t, h, h1, h1', rfl⟩ := hE.spectral_sorted x
  obtain ⟨f', r', s', t', h', h4, h4', rfl⟩ := hE.spectral_sorted y
  rw [(form_diag f h).1, (form_diag f' h').1] at h2
  rw [(form_diag f h).2, (form_diag f' h').2] at h3
  obtain ⟨rfl, rfl, rfl⟩ := sorted_unique (h.trans h'.symm) (by linarith) h3 h1 h1' h4 h4'
  obtain ⟨g, hg, ha, hb, hc⟩ := hE.frame_transitive f f'
  refine ⟨g, hg, ?_⟩
  simp only [diag, map_smul, map_add, ha, hb, hc]

end Real

end Albert27
