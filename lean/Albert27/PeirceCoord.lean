/-
Peirce coordinates of `J` with respect to a frame.

This file contains no numbered statement of the paper; it is used for Theorem 2.4 and Proposition
6.1. For a frame with primitive idempotents `p₁, p₂, p₃` every element of `J` is
`pv f x₁ x₂ x₃ u v w = x₁p₁ + x₂p₂ + x₃p₃ + u + v + w` with `u, v, w` in the blocks `V₁₂, V₂₃, V₁₃`.
In these coordinates
`N = x₁x₂x₃ - ½(x₃q(u,u) + x₁q(v,v) + x₂q(w,w)) + 2d(u,v,w)`,
and the operator `U_a = 2L_a² - L_{a∘a}` of a diagonal element `a = Σ aᵢpᵢ` multiplies `pᵢ` by `aᵢ²`
and `V_{ij}` by `aᵢaⱼ`. Hence `N(U_a z) = N(a)² N(z)`.
-/
import Albert27.PeirceAt

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V} (f : Frame E)

/-- The diagonal element `λ₁p₁ + λ₂p₂ + λ₃p₃` of a frame. -/
def diagJ (l₁ l₂ l₃ : ℝ) : E.J := l₁ • idemOf E f.a + l₂ • idemOf E f.b + l₃ • idemOf E f.c

/-- The element of `J` with the Peirce coordinates `x₁, x₂, x₃, u, v, w`. -/
def pv (x₁ x₂ x₃ : ℝ) (u v w : V) : E.J := diagJ f x₁ x₂ x₃ + J.ofV E (u + v + w)

lemma pv_re (x₁ x₂ x₃ : ℝ) (u v w : V) : (pv f x₁ x₂ x₃ u v w).re = (x₁ + x₂ + x₃) / 3 := by
  simp [pv, diagJ, idemOf]; ring

lemma pv_im (x₁ x₂ x₃ : ℝ) (u v w : V) :
    (pv f x₁ x₂ x₃ u v w).im = diag f x₁ x₂ x₃ + (u + v + w) := by
  simp [pv, diagJ, idemOf, diag]; module

/-- Every element of `J` has Peirce coordinates. -/
lemma exists_pv (z : E.J) : ∃ x₁ x₂ x₃ : ℝ, ∃ u ∈ f.U, ∃ v ∈ f.rot.U, ∃ w ∈ f.rot.rot.U,
    z = pv f x₁ x₂ x₃ u v w := by
  obtain ⟨s, t, u, hu, v, hv, w, hw, h⟩ := f.decomp z.im
  refine ⟨z.re + 2 * s, z.re - s + 3 * t, z.re - s - 3 * t, u, hu, v, hv, w, hw, J.ext ?_ ?_⟩
  · rw [pv_re]; ring
  · rw [pv_im, h, diag, f.c_eq]; module

variable {f} {u v w u' v' w' : V}

/-- The three blocks and the plane of the frame are orthogonal. -/
lemma blocks_orth (hu : u ∈ f.U) (hv : v ∈ f.rot.U) (hw : w ∈ f.rot.rot.U) :
    E.B u v = 0 ∧ E.B u w = 0 ∧ E.B v w = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact form_half_neg hu.1 (f.rot.U_le_neg hv)
  · exact form_half_neg hu.2 (f.rot.rot.U_le_neg hw)
  · exact form_half_neg hv.1 (f.rot.rot.U_le_neg hw)

lemma idem_ortho (f : Frame E) : idemOf E f.a * idemOf E f.b = 0 := by
  rw [idemOf_mul]
  ext
  · simp only [idemOf, map_smul, smul_eq_mul, f.form_ab, J.zero_re]; norm_num
  · simp only [idemOf, map_smul, f.mul_ab, J.zero_im, f.c_eq]; module

/-- The idempotents of a frame act on the blocks with the eigenvalues ½, ½, 0. -/
lemma idem_mul_block (hu : u ∈ f.U) : idemOf E f.a * J.ofV E u = (2⁻¹ : ℝ) • J.ofV E u ∧
    idemOf E f.b * J.ofV E u = (2⁻¹ : ℝ) • J.ofV E u ∧ idemOf E f.c * J.ofV E u = 0 := by
  refine ⟨mem_peirce.1 (half_mem_peirce f.ha hu.1), mem_peirce.1 (half_mem_peirce f.hb hu.2), ?_⟩
  have h := mem_peirce.1 (neg_mem_peirce f.hc (f.U_le_neg hu))
  rwa [zero_smul] at h

/-- The product with a diagonal element in Peirce coordinates. -/
lemma diagJ_mul (a₁ a₂ a₃ x₁ x₂ x₃ : ℝ) (hu : u ∈ f.U) (hv : v ∈ f.rot.U)
    (hw : w ∈ f.rot.rot.U) : diagJ f a₁ a₂ a₃ * pv f x₁ x₂ x₃ u v w =
      pv f (a₁ * x₁) (a₂ * x₂) (a₃ * x₃) (((a₁ + a₂) / 2) • u) (((a₂ + a₃) / 2) • v)
        (((a₁ + a₃) / 2) • w) := by
  obtain ⟨u1, u2, u3⟩ := idem_mul_block hu
  obtain ⟨v1, v2, v3⟩ := idem_mul_block hv
  obtain ⟨w1, w2, w3⟩ := idem_mul_block hw
  change idemOf E f.b * _ = _ at v1
  change idemOf E f.c * _ = _ at v2
  change idemOf E f.a * _ = _ at v3
  change idemOf E f.c * _ = _ at w1
  change idemOf E f.a * _ = _ at w2
  change idemOf E f.b * _ = _ at w3
  have h1 := idem_ortho f
  have h2 : idemOf E f.b * idemOf E f.c = 0 := idem_ortho f.rot
  have h3 : idemOf E f.c * idemOf E f.a = 0 := idem_ortho f.rot.rot
  have h1' := h1
  have h2' := h2
  have h3' := h3
  rw [mul_comm] at h1' h2' h3'
  simp only [pv, diagJ, map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    f.ha.idemOf_sq, f.hb.idemOf_sq, f.hc.idemOf_sq, h1, h2, h3, h1', h2', h3', u1, u2, u3, v1, v2,
    v3, w1, w2, w3, smul_zero, add_zero, zero_add]
  module

/-- The trace form in Peirce coordinates. -/
lemma traceForm_pv (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) (hu : u ∈ f.U) (hv : v ∈ f.rot.U)
    (hw : w ∈ f.rot.rot.U) (hu' : u' ∈ f.U) (hv' : v' ∈ f.rot.U) (hw' : w' ∈ f.rot.rot.U) :
    E.traceForm (pv f x₁ x₂ x₃ u v w) (pv f y₁ y₂ y₃ u' v' w') =
      x₁ * y₁ + x₂ * y₂ + x₃ * y₃ + E.B u u' + E.B v v' + E.B w w' := by
  obtain ⟨h1, h2, -⟩ := blocks_orth hu hv' hw'
  obtain ⟨h3, -, h4⟩ := blocks_orth hu' hv hw'
  obtain ⟨-, h5, h6⟩ := blocks_orth hu' hv' hw
  rw [E.symm] at h3 h5 h6
  have key : ∀ {u}, u ∈ f.U → E.B f.a u = 0 ∧ E.B f.b u = 0 ∧ E.B f.c u = 0 := fun hu =>
    ⟨f.ha.form_half hu.1, f.hb.form_half hu.2, f.hc.form_neg (f.U_le_neg hu)⟩
  have key' : ∀ {v}, v ∈ f.rot.U → E.B f.b v = 0 ∧ E.B f.c v = 0 ∧ E.B f.a v = 0 := fun hv =>
    ⟨f.hb.form_half hv.1, f.hc.form_half hv.2, f.ha.form_neg (f.rot.U_le_neg hv)⟩
  have key'' : ∀ {w}, w ∈ f.rot.rot.U → E.B f.c w = 0 ∧ E.B f.a w = 0 ∧ E.B f.b w = 0 :=
    fun hw => ⟨f.hc.form_half hw.1, f.ha.form_half hw.2, f.hb.form_neg (f.rot.rot.U_le_neg hw)⟩
  have s1 : E.B f.a f.b = -3 := f.form_ab
  have s2 : E.B f.b f.c = -3 := f.rot.form_ab
  have s3 : E.B f.c f.a = -3 := f.rot.rot.form_ab
  have s1' := s1
  have s2' := s2
  have s3' := s3
  rw [E.symm] at s1' s2' s3'
  have j1 := key hu; have j2 := key hu'; have j3 := key' hv; have j4 := key' hv'
  have j5 := key'' hw; have j6 := key'' hw'
  have l1 : E.B u f.a = 0 := by rw [E.symm, j1.1]
  have l2 : E.B u f.b = 0 := by rw [E.symm, j1.2.1]
  have l3 : E.B u f.c = 0 := by rw [E.symm, j1.2.2]
  have l4 : E.B v f.b = 0 := by rw [E.symm, j3.1]
  have l5 : E.B v f.c = 0 := by rw [E.symm, j3.2.1]
  have l6 : E.B v f.a = 0 := by rw [E.symm, j3.2.2]
  have l7 : E.B w f.c = 0 := by rw [E.symm, j5.1]
  have l8 : E.B w f.a = 0 := by rw [E.symm, j5.2.1]
  have l9 : E.B w f.b = 0 := by rw [E.symm, j5.2.2]
  rw [traceForm_apply, pv_re, pv_re, pv_im, pv_im]
  simp only [diag, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    f.ha.form, f.hb.form, f.hc.form, s1, s2, s3, s1', s2', s3', h1, h2, h3, h4, h5, h6, l1, l2, l3,
    l4, l5, l6, l7, l8, l9, j2.1, j2.2.1, j2.2.2, j4.1, j4.2.1, j4.2.2, j6.1, j6.2.1, j6.2.2]
  ring

/-- The norm in Peirce coordinates. -/
lemma norm_pv (x₁ x₂ x₃ : ℝ) (hu : u ∈ f.U) (hv : v ∈ f.rot.U) (hw : w ∈ f.rot.rot.U) :
    E.norm (pv f x₁ x₂ x₃ u v w) = x₁ * x₂ * x₃ -
      (x₃ * E.B u u + x₁ * E.B v v + x₂ * E.B w w) / 2 + 2 * E.c u v w := by
  -- `N(z) = ⅓ T(z ∘ z^#)` is a polynomial; the square is computed in coordinates
  have ra := fun x y z => Aut.tensor (refl_mem f.ha) x y z
  have rb := fun x y z => Aut.tensor (refl_mem f.hb) x y z
  have ua : refl f.ha u = -u := reflMap_half f.ha hu.1
  have ub : refl f.hb u = -u := reflMap_half f.hb hu.2
  have vb : refl f.hb v = -v := reflMap_half f.hb hv.1
  have va : refl f.ha v = v := reflMap_neg f.ha (f.rot.U_le_neg hv)
  have wa : refl f.ha w = -w := reflMap_half f.ha hw.2
  have wb : refl f.hb w = w := reflMap_neg f.hb (f.rot.rot.U_le_neg hw)
  have hn : ∀ x y z, E.c (-x) y z = -E.c x y z := fun x y z => by simp [MetricAlgebra.c]
  have hn' : ∀ x y z, E.c x (-y) z = -E.c x y z := fun x y z => by simp [MetricAlgebra.c]
  have hn'' : ∀ x y z, E.c x y (-z) = -E.c x y z := fun x y z => by simp [MetricAlgebra.c]
  have c1 : E.c u u u = 0 := by have := ra u u u; rw [ua, hn, hn', hn''] at this; linarith
  have c2 : E.c v v v = 0 := by have := rb v v v; rw [vb, hn, hn', hn''] at this; linarith
  have c3 : E.c w w w = 0 := by have := ra w w w; rw [wa, hn, hn', hn''] at this; linarith
  have c4 : E.c u u v = 0 := by have := rb u u v; rw [ub, vb, hn, hn', hn''] at this; linarith
  have c5 : E.c u u w = 0 := by have := ra u u w; rw [ua, wa, hn, hn', hn''] at this; linarith
  have c6 : E.c v v u = 0 := by have := rb v v u; rw [ub, vb, hn, hn', hn''] at this; linarith
  have c7 : E.c v v w = 0 := by
    have := ra v v w; rw [va, wa, hn''] at this; linarith
  have c8 : E.c w w u = 0 := by have := ra w w u; rw [ua, wa, hn, hn', hn''] at this; linarith
  have c9 : E.c w w v = 0 := by
    have := rb w w v; rw [vb, wb, hn''] at this; linarith
  obtain ⟨o1, o2, o3⟩ := blocks_orth hu hv hw
  have o1' := o1; have o2' := o2; have o3' := o3
  rw [E.symm] at o1' o2' o3'
  have au := mem_half.1 hu.1
  have bu : E.mul f.b u = (2⁻¹ : ℝ) • u := mem_half.1 hu.2
  have cu := mem_neg.1 (f.U_le_neg hu)
  have bv : E.mul f.b v = (2⁻¹ : ℝ) • v := mem_half.1 hv.1
  have cv : E.mul f.c v = (2⁻¹ : ℝ) • v := mem_half.1 hv.2
  have av : E.mul f.a v = -v := mem_neg.1 (f.rot.U_le_neg hv)
  have cw : E.mul f.c w = (2⁻¹ : ℝ) • w := mem_half.1 hw.1
  have aw : E.mul f.a w = (2⁻¹ : ℝ) • w := mem_half.1 hw.2
  have bw : E.mul f.b w = -w := mem_neg.1 (f.rot.rot.U_le_neg hw)
  -- the cubic form of a sum
  have hC : ∀ d h : V, E.C (d + h) = E.C d + E.B (E.mul d d) h + E.B (E.mul d h) h + E.C h :=
    fun d h => by
      have e1 := E.c_swap' d h d
      have e2 := E.c_rot h d d
      have e3 := E.c_rot d h h
      have e4 := E.c_rot h h d
      simp only [MetricAlgebra.c] at e1 e2 e3 e4
      simp only [MetricAlgebra.C, MetricAlgebra.c, map_add, LinearMap.add_apply]
      linarith
  set m := (x₁ + x₂ + x₃) / 3 with hm
  have hd : diag f x₁ x₂ x₃ = diag f (x₁ - m) (x₂ - m) (x₃ - m) := by
    have h1 : f.c = -f.a - f.b := by rw [f.c_eq]
    simp only [diag, h1]; module
  have h0 : (x₁ - m) + (x₂ - m) + (x₃ - m) = 0 := by rw [hm]; ring
  obtain ⟨q1, q2⟩ := form_diag f h0
  rw [← hd] at q1 q2
  have mulu : E.mul (diag f x₁ x₂ x₃) u = ((m - x₃) / 2) • u := by
    simp only [diag, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, au, bu, cu, hm]
    module
  have mulv : E.mul (diag f x₁ x₂ x₃) v = ((m - x₁) / 2) • v := by
    simp only [diag, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, av, bv, cv, hm]
    module
  have mulw : E.mul (diag f x₁ x₂ x₃) w = ((m - x₂) / 2) • w := by
    simp only [diag, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, aw, bw, cw, hm]
    module
  have ou : E.B (diag f x₁ x₂ x₃) u = 0 := by
    simp only [diag, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
      f.ha.form_half hu.1, f.hb.form_half hu.2, f.hc.form_neg (f.U_le_neg hu), smul_eq_mul]
    ring
  have ov : E.B (diag f x₁ x₂ x₃) v = 0 := by
    have k1 : E.B f.b v = 0 := f.hb.form_half hv.1
    have k2 : E.B f.c v = 0 := f.hc.form_half hv.2
    have k3 : E.B f.a v = 0 := f.ha.form_neg (f.rot.U_le_neg hv)
    simp only [diag, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, k1, k2, k3,
      smul_eq_mul]
    ring
  have ow : E.B (diag f x₁ x₂ x₃) w = 0 := by
    have k1 : E.B f.c w = 0 := f.hc.form_half hw.1
    have k2 : E.B f.a w = 0 := f.ha.form_half hw.2
    have k3 : E.B f.b w = 0 := f.hb.form_neg (f.rot.rot.U_le_neg hw)
    simp only [diag, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, k1, k2, k3,
      smul_eq_mul]
    ring
  have mulh : E.mul (diag f x₁ x₂ x₃) (u + v + w) =
      ((m - x₃) / 2) • u + ((m - x₁) / 2) • v + ((m - x₂) / 2) • w := by
    rw [map_add, map_add, mulu, mulv, mulw]
  have o4 : E.B (E.mul (diag f x₁ x₂ x₃) (diag f x₁ x₂ x₃)) (u + v + w) = 0 := by
    rw [E.mul_adj, mulh]
    simp only [map_add, map_smul, ou, ov, ow]; simp
  have o5 : E.B (E.mul (diag f x₁ x₂ x₃) (u + v + w)) (u + v + w) =
      (m - x₃) / 2 * E.B u u + (m - x₁) / 2 * E.B v v + (m - x₂) / 2 * E.B w w := by
    rw [mulh]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, o1, o2,
      o3, o1', o2', o3']
    ring
  have o6 : E.B (diag f x₁ x₂ x₃ + (u + v + w)) (diag f x₁ x₂ x₃ + (u + v + w)) =
      E.B (diag f x₁ x₂ x₃) (diag f x₁ x₂ x₃) + E.B u u + E.B v v + E.B w w := by
    have k1 := E.symm u (diag f x₁ x₂ x₃)
    have k2 := E.symm v (diag f x₁ x₂ x₃)
    have k3 := E.symm w (diag f x₁ x₂ x₃)
    simp only [map_add, LinearMap.add_apply, o1, o2, o3, o1', o2', o3', ou, ov, ow, k1, k2, k3]
    ring
  have o7 : E.C (u + v + w) = 2 * E.c u v w := by
    have t1 := E.c_swap u v w
    have t2 := E.c_rot u v w
    have t3 := E.c_rot v w u
    have t4 := E.c_rot v u w
    have t5 := E.c_rot u w v
    have s1 : ∀ {x y : V}, E.c x x y = 0 → E.c x y x = 0 ∧ E.c y x x = 0 := fun {x y} h =>
      ⟨by rw [E.c_swap', h], by rw [E.c_rot, h]⟩
    obtain ⟨d1, d2⟩ := s1 c4
    obtain ⟨d3, d4⟩ := s1 c5
    obtain ⟨d5, d6⟩ := s1 c6
    obtain ⟨d7, d8⟩ := s1 c7
    obtain ⟨d9, d10⟩ := s1 c8
    obtain ⟨d11, d12⟩ := s1 c9
    have ad : ∀ x y z z', E.c x y (z + z') = E.c x y z + E.c x y z' := fun x y z z' => by
      simp [MetricAlgebra.c]
    have ad' : ∀ x y y' z, E.c x (y + y') z = E.c x y z + E.c x y' z := fun x y y' z => by
      simp [MetricAlgebra.c]
    have ad'' : ∀ x x' y z, E.c (x + x') y z = E.c x y z + E.c x' y z := fun x x' y z => by
      simp [MetricAlgebra.c]
    simp only [MetricAlgebra.C, ad, ad', ad'', c1, c2, c3, c4, c5, c6, c7, c8, c9, d1, d2, d3, d4,
      d5, d6, d7, d8, d9, d10, d11, d12]
    linarith
  have o8 : E.norm (pv f x₁ x₂ x₃ u v w) = m ^ 3 - 2⁻¹ * m * E.B (diag f x₁ x₂ x₃ + (u + v + w))
      (diag f x₁ x₂ x₃ + (u + v + w)) + E.C (diag f x₁ x₂ x₃ + (u + v + w)) := by
    rw [← pv_im, hm, ← pv_re f x₁ x₂ x₃ u v w, EiconalAlgebra.norm]; ring
  rw [o8, o6, hC, o4, o5, o7, q1, q2, hm]
  ring

end

end Albert27
