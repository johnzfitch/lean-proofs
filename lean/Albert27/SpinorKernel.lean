/-
"Albert 27", Proposition 5.4: the kernel of the product `Sym² V_½(p) → J` is an irreducible module
of the stabilizer of `p`, for `n = 26` of dimension 126.

The proof uses `tensor_irreducible` for a vector `u` of `V_½(p)`. Take a frame `(w, b, c)` with
`p = ⅓(1 + w)` and `u` in `V₁₂`. A self-adjoint operator `T` on `V_½(p) = V₁₂ ⊕ V₃₁` that commutes
with the automorphisms fixing `w` and `u` preserves the line of `u`, its complement in `V₁₂` and
`V₃₁`, and is a scalar on each of the three. For the complement of `u` the products of two
reflections are used. The same products act on `V₃₁` as the operators `L_z L_z'` with `z ⟂ z'` in
`V₁₂`, both orthogonal to `u`. They are skew, so `Tv` is orthogonal to `z*(z'*v)`, and it follows
that `Tv` is a multiple of `v`. For the octonions the group fixing `w` and `u` is `Spin(7)`, and the
three spaces have the dimensions 1, 7 and 8. So `T` is a combination of `1`, of `L_b` and of
`q(u,·)u`, and `T` is orthogonal to the first two if it comes from the kernel.
-/
import Albert27.Abelian
import Albert27.Irreducible
import Albert27.Squaring

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open LinearMap (trace)
open Module (Basis finrank)
open TensorProduct

/-! ### Operators on `V_½(a)` that commute with the stabilizer of `a` and of a vector -/

section Spinor

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}

/-- For `z` in `V_{-1}(a)` with `q(z,z) = 9/2` there is an automorphism that fixes `a`, is the
reflection in the line of `z` on `V_{-1}(a)`, and is `-4/3 L_z` on `V_½(a)`. -/
lemma refl_second_half {a z : V} (ha : IsIdem E a) (hz : z ∈ neg E a) (hzz : E.B z z = 9 / 2) :
    ∃ g ∈ Aut E, g a = a ∧ (∀ y ∈ neg E a, g y = -y + (4 / 9 * E.B z y) • z) ∧
      ∀ v ∈ half E a, g v = -((4 / 3 : ℝ) • E.mul z v) := by
  let f := frameOf ha hz hzz
  have hb : f.b = -((2⁻¹ : ℝ) • a) + z := rfl
  have h1 : ∀ x, refl f.hb x = x - (2 : ℝ) • ((2 / 3 : ℝ) • (E.mul f.b x + x) -
      (2 / 9 * E.B f.b x) • f.b) := fun x => by
    rw [refl_apply]
    simp only [reflMap, halfProj, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
      Module.End.one_apply, LinearMap.smulRight_apply, L, smul_smul]
  refine ⟨refl f.hb, refl_mem f.hb, ?_, fun y hy => ?_, fun v hv => ?_⟩
  · have h2 : E.mul f.b a = -a - f.b := by
      rw [E.comm]; exact f.mul_ab.trans f.c_eq
    have h3 : E.B f.b a = -3 := by rw [E.symm]; exact f.form_ab
    rw [h1, h2, h3]
    module
  · have h2 : E.B a y = 0 := ha.form_neg hy
    rw [h1, hb]
    simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, mem_neg.1 hy, ha.neg_mul_neg hz hy, h2]
    module
  · have h2 : E.B a v = 0 := ha.form_half hv
    have h3 : E.B z v = 0 := by rw [E.symm]; exact form_half_neg hv hz
    rw [h1, hb]
    simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, mem_half.1 hv, h2, h3]
    module

/-- For orthogonal `z`, `z'` in `V₁₂` the operator `v ↦ z*(z'*v)` is skew on `V₂₃ ⊕ V₃₁`. -/
lemma clifford_skew (f : Frame E) {z z' x y : V} (hz : z ∈ f.U) (hz' : z' ∈ f.U)
    (h : E.B z z' = 0) (hx : x ∈ half E f.c) :
    E.B (E.mul z (E.mul z' x)) y = -E.B x (E.mul z (E.mul z' y)) := by
  have h1 := f.comp' hz hz' hx
  rw [h, mul_zero, zero_smul] at h1
  have h2 : E.mul z (E.mul z' x) = -E.mul z' (E.mul z x) := by
    linear_combination (norm := module) h1
  rw [h2, map_neg, LinearMap.neg_apply, E.mul_adj, E.mul_adj]

variable (hE : IsCarrier E)

include hE

section Comm

variable (f : Frame E) {u : V} (hu : u ∈ f.U) {T : V →ₗ[ℝ] V}
  (hm : ∀ x ∈ half E f.a, T x ∈ half E f.a)
  (hs : ∀ x ∈ half E f.a, ∀ y ∈ half E f.a, E.B (T x) y = E.B x (T y))
  (hg : ∀ g ∈ Aut E, g f.a = f.a → g u = u → ∀ x ∈ half E f.a, T (g x) = g (T x))

include hu hm hg

omit hE in
lemma spinor_blocks : (∀ x ∈ f.U, T x ∈ f.U) ∧ ∀ v ∈ f.rot.rot.U, T v ∈ f.rot.rot.U := by
  have ha : refl f.hc f.a = f.a := (refl_frame f.rot.rot).2.1
  have h := hg _ (refl_mem f.hc) ha (reflMap_neg f.hc (f.U_le_neg hu))
  constructor
  · intro x hx
    have h1 := h x hx.1
    have h2 := hm x hx.1
    rw [f.half_eq] at h2
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 h2
    rw [show refl f.hc x = x from reflMap_neg f.hc (f.U_le_neg hx), ← hpq, map_add,
      show refl f.hc p = p from reflMap_neg f.hc (f.U_le_neg hp),
      show refl f.hc q = -q from reflMap_half f.hc hq.1] at h1
    have h3 : (2 : ℝ) • q = 0 := by linear_combination (norm := module) h1
    rw [← hpq, (smul_eq_zero.1 h3).resolve_left (by norm_num), add_zero]
    exact hp
  · intro v hv
    have h1 := h v hv.2
    rw [show refl f.hc v = -v from reflMap_half f.hc hv.1, map_neg] at h1
    exact ⟨mem_half_of_refl f.hc h1.symm, hm v hv.2⟩

/-- For `δ ≥ 3` the vector `u` is an eigenvector of `T`. -/
lemma IsCarrier.spinor_line (hd : 3 ≤ finrank ℝ f.U) (hu0 : u ≠ 0) :
    T u = (E.B u (T u) / E.B u u) • u := by
  have hT := (spinor_blocks f hu hm hg).1 u hu
  have hup := hE.pos u hu0
  set y := T u - (E.B u (T u) / E.B u u) • u with hy
  have hyU : y ∈ f.U := sub_mem hT (f.U.smul_mem _ hu)
  have hyu : E.B u y = 0 := by
    rw [hy, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hup.ne', sub_self]
  by_contra h0
  have hy0 : y ≠ 0 := fun h => h0 (sub_eq_zero.1 h)
  obtain ⟨t, ht0, ht⟩ := hE.exists_unit hy0 (c := 9 / 2) (by norm_num)
  obtain ⟨z, hz, h1z, h2z, hzz⟩ := hE.exists_orth hd u y
  obtain ⟨g, hgA, ga, gb, gc, gy⟩ := exists_flip f (f.U.smul_mem t hyU) ht
  obtain ⟨k, hk, ka, kb, kc, ky⟩ := exists_flip f hz hzz
  have e1 : g u = -u := by
    rw [gy u hu, map_smul, LinearMap.smul_apply, E.symm y, hyu, smul_zero, mul_zero, zero_smul,
      add_zero]
  have e2 : k u = -u := by rw [ky u hu, E.symm z, h1z, mul_zero, zero_smul, add_zero]
  have e3 : g y = y := by
    refine smul_right_injective V ht0.ne' ?_
    change t • g y = t • y
    rw [← map_smul, gy _ (f.U.smul_mem t hyU), ht]
    module
  have e4 : k y = -y := by rw [ky y hyU, E.symm z, h2z, mul_zero, zero_smul, add_zero]
  have hku : (k * g) u = u := by
    change k (g u) = u
    rw [e1, map_neg, e2, neg_neg]
  have h := hg (k * g) (mul_mem hk hgA) (by change k (g f.a) = _; rw [ga, kb]) hku u hu.1
  have h1 : T u = (E.B u (T u) / E.B u u) • u + y := by rw [hy]; abel
  rw [hku, h1, map_add, map_smul, hku] at h
  change _ = _ + k (g y) at h
  rw [e3, e4] at h
  have h2 : (2 : ℝ) • y = 0 := by linear_combination (norm := module) h
  exact hy0 ((smul_eq_zero.1 h2).resolve_left (by norm_num))

include hs

/-- For `δ ≥ 4` the operator `T` is a scalar on the orthogonal complement of `u` in `V₁₂`. -/
lemma IsCarrier.spinor_vector (hd : 4 ≤ finrank ℝ f.U) (hu0 : u ≠ 0) :
    ∃ σ : ℝ, ∀ y ∈ f.U, E.B u y = 0 → T y = σ • y := by
  have := hE.finite
  have hT := hE.spinor_line f hu hm hg (by omega) hu0
  have hd' := finrank_inf_ker (E := E) f.U u
  obtain ⟨σ, h⟩ := hE.scalar_of_comm f.hc (S := f.U ⊓ LinearMap.ker (E.B u))
    (fun x hx => f.U_le_neg hx.1) (by omega) T (fun x hx => ⟨(spinor_blocks f hu hm hg).1 x hx.1, by
      have h1 : E.B u x = 0 := hx.2
      change E.B u (T x) = 0
      rw [← hs u hu.1 x hx.1.1, hT, map_smul, LinearMap.smul_apply, h1, smul_zero]⟩)
    fun g hgA gc h1 x hx => by
      have h2 : f.a - f.b ∈ neg E f.c := by
        have h2 : E.mul f.c f.a = f.b := f.rot.rot.mul_ab
        have h3 : E.mul f.c f.b = f.a := by rw [E.comm]; exact f.rot.mul_ab
        rw [mem_neg, map_sub, h2, h3, neg_sub]
      have h3 := h1 _ h2 fun s hs' => by
        rw [map_sub, E.symm s, E.symm s, f.ha.form_half hs'.1.1, f.hb.form_half hs'.1.2, sub_zero]
      have h4 := h1 u (f.U_le_neg hu) fun s hs' => by rw [E.symm]; exact hs'.2
      have h5 : f.a = (2⁻¹ : ℝ) • ((f.a - f.b) - f.c) := by rw [f.c_eq]; module
      have h6 : g f.a = f.a := by
        conv_lhs => rw [h5]
        rw [map_smul, map_sub, h3, gc, ← h5]
      exact hg g hgA h6 h4 x hx.1.1
  exact ⟨σ, fun y hy hy' => h y ⟨hy, hy'⟩⟩

/-- For `δ ≥ 4` the operator `T` is a scalar on `V₃₁`. The elements used act on `V₃₁` as the
products `L_z L_z'` with `z`, `z'` in `V₁₂` orthogonal to each other and to `u`. -/
lemma IsCarrier.spinor_scalar (hd : 4 ≤ finrank ℝ f.U) (hu0 : u ≠ 0) :
    ∃ ρ : ℝ, ∀ v ∈ f.rot.rot.U, T v = ρ • v := by
  have := hE.finite
  have hT := (spinor_blocks f hu hm hg).2
  have hup := hE.pos u hu0
  -- `T` commutes with `L_z L_z'`
  have hc : ∀ z ∈ f.U, ∀ z' ∈ f.U, E.B z z = 9 / 2 → E.B z' z' = 9 / 2 → E.B u z = 0 →
      E.B u z' = 0 → ∀ v ∈ f.rot.rot.U, T (E.mul z (E.mul z' v)) = E.mul z (E.mul z' (T v)) := by
    intro z hz z' hz' hzz hzz' huz huz' v hv
    obtain ⟨g, hgA, gc, gn, gh⟩ := refl_second_half f.hc (f.U_le_neg hz) hzz
    obtain ⟨k, hkA, kc, kn, kh⟩ := refl_second_half f.hc (f.U_le_neg hz') hzz'
    have hab : f.a - f.b ∈ neg E f.c := by
      have h2 : E.mul f.c f.a = f.b := f.rot.rot.mul_ab
      have h3 : E.mul f.c f.b = f.a := by rw [E.comm]; exact f.rot.mul_ab
      rw [mem_neg, map_sub, h2, h3, neg_sub]
    have hz0 : ∀ x ∈ f.U, E.B x (f.a - f.b) = 0 := fun x hx => by
      rw [map_sub, E.symm x, E.symm x, f.ha.form_half hx.1, f.hb.form_half hx.2, sub_zero]
    have e1 : (g * k) (f.a - f.b) = f.a - f.b := by
      change g (k _) = _
      rw [kn _ hab, hz0 z' hz', mul_zero, zero_smul, add_zero, map_neg, gn _ hab, hz0 z hz,
        mul_zero, zero_smul, add_zero, neg_neg]
    have e2 : (g * k) u = u := by
      change g (k _) = _
      rw [kn _ (f.U_le_neg hu), E.symm z', huz', mul_zero, zero_smul, add_zero, map_neg,
        gn _ (f.U_le_neg hu), E.symm z, huz, mul_zero, zero_smul, add_zero, neg_neg]
    have e3 : (g * k) f.a = f.a := by
      have h5 : f.a = (2⁻¹ : ℝ) • ((f.a - f.b) - f.c) := by rw [f.c_eq]; module
      have h6 : (g * k) f.c = f.c := by change g (k _) = _; rw [kc, gc]
      conv_lhs => rw [h5]
      rw [map_smul, map_sub, e1, h6, ← h5]
    have e4 : ∀ x ∈ half E f.c, (g * k) x = (16 / 9 : ℝ) • E.mul z (E.mul z' x) := by
      intro x hx
      change g (k x) = _
      have h7 : E.mul z' x ∈ half E f.c := by
        rw [E.comm]; exact f.hc.half_mul_neg hx (f.U_le_neg hz')
      rw [kh x hx, map_neg, map_smul, gh _ h7]
      module
    have h := hg (g * k) (mul_mem hgA hkA) e3 e2 v hv.2
    rw [e4 v hv.1, e4 _ (hT v hv).1, map_smul] at h
    exact smul_right_injective V (by norm_num : (16 / 9 : ℝ) ≠ 0) h
  have key : ∀ v ∈ f.rot.rot.U, ∃ r : ℝ, T v = r • v := by
    intro v hv
    by_cases hv0 : v = 0
    · exact ⟨0, by rw [hv0, map_zero, smul_zero]⟩
    have hvp := hE.pos v hv0
    refine ⟨E.B (T v) v / E.B v v, ?_⟩
    set y := T v - (E.B (T v) v / E.B v v) • v with hy
    have hyU : y ∈ f.rot.rot.U := sub_mem (hT v hv) (Submodule.smul_mem _ _ hv)
    have hyv : E.B y v = 0 := by
      rw [hy, LinearMap.BilinForm.sub_left, map_smul, LinearMap.smul_apply, smul_eq_mul,
        div_mul_cancel₀ _ hvp.ne', sub_self]
    -- `y` is orthogonal to `z*(z'*v)`
    have h1 : ∀ z ∈ f.U, ∀ z' ∈ f.U, E.B z z = 9 / 2 → E.B z' z' = 9 / 2 → E.B u z = 0 →
        E.B u z' = 0 → E.B z z' = 0 → E.B y (E.mul z (E.mul z' v)) = 0 := by
      intro z hz z' hz' hzz hzz' huz huz' hzz0
      have hw : E.mul z (E.mul z' v) ∈ f.rot.rot.U := by
        have h7 : E.mul z' v ∈ f.rot.U := f.mul_mem' hz' hv
        exact f.mul_mem hz h7
      have a1 : E.B v (E.mul z (E.mul z' v)) = 0 := by
        have a2 := clifford_skew f hz hz' hzz0 hv.1 (y := v)
        rw [E.symm] at a2
        linarith
      have a3 : E.B (T v) (E.mul z (E.mul z' v)) = 0 := by
        have a4 := hs v hv.2 _ hw.2
        rw [hc z hz z' hz' hzz hzz' huz huz' v hv] at a4
        have a5 := clifford_skew f hz hz' hzz0 hv.1 (y := T v)
        rw [E.symm] at a5
        linarith
      rw [hy, LinearMap.BilinForm.sub_left, a3, map_smul, LinearMap.smul_apply, a1, smul_zero,
        sub_zero]
    -- `(z*y)*v` is a multiple of `u`
    have h2 : ∀ z ∈ f.U, E.B z z = 9 / 2 → E.B u z = 0 →
        ∃ r : ℝ, E.mul (E.mul z y) v = r • u := by
      intro z hz hzz huz
      have hzy : E.mul z y ∈ f.rot.U := f.mul_mem' hz hyU
      have hZ : E.mul (E.mul z y) v ∈ f.U := f.rot.mul_mem hzy hv
      set Z := E.mul (E.mul z y) v with hZd
      have b1 : ∀ x, E.B Z x = E.B y (E.mul z (E.mul x v)) := fun x => by
        rw [hZd, E.assoc_form, E.mul_adj, E.comm v x]
      set s := Z - (E.B u Z / E.B u u) • u with hsd
      have hsU : s ∈ f.U := sub_mem hZ (f.U.smul_mem _ hu)
      have hus : E.B u s = 0 := by
        rw [hsd, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hup.ne', sub_self]
      set p := s - (E.B z s / E.B z z) • z with hpd
      have hpU : p ∈ f.U := sub_mem hsU (f.U.smul_mem _ hz)
      have hup' : E.B u p = 0 := by
        rw [hpd, map_sub, map_smul, hus, huz, smul_zero, sub_zero]
      have hzp : E.B z p = 0 := by
        rw [hpd, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (by rw [hzz]; norm_num),
          sub_self]
      have b2 : E.B Z p = 0 := by
        by_cases hp0 : p = 0
        · rw [hp0, map_zero]
        obtain ⟨t, ht0, ht⟩ := hE.exists_unit hp0 (c := 9 / 2) (by norm_num)
        have b3 := h1 z hz (t • p) (f.U.smul_mem t hpU) hzz ht huz
          (by rw [map_smul, hup', smul_zero]) (by rw [map_smul, hzp, smul_zero])
        rw [← b1, map_smul, smul_eq_mul] at b3
        exact (mul_eq_zero.1 b3).resolve_left ht0.ne'
      have b3 : E.B Z z = 0 := by
        rw [b1, f.comp hz hv.1, map_smul, hyv, smul_zero]
      have b4 : E.B Z s = 0 := by
        have h7 : s = p + (E.B z s / E.B z z) • z := by rw [hpd]; abel
        rw [h7, map_add, map_smul, b2, b3, smul_zero, add_zero]
      have b5 : E.B s s = 0 := by
        have h8 : ∀ x, E.B s x = E.B Z x - E.B u Z / E.B u u * E.B u x := fun x => by
          rw [hsd, LinearMap.BilinForm.sub_left, map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [h8, b4, hus, mul_zero, sub_zero]
      exact ⟨_, sub_eq_zero.1 (hE.eq_zero b5)⟩
    obtain ⟨z, hz, huz, -, hzz⟩ := hE.exists_orth (S := f.U) (by omega) u u
    obtain ⟨z', hz', huz', hzz0, hzz'⟩ := hE.exists_orth (S := f.U) (by omega) u z
    obtain ⟨r, hr⟩ := h2 z hz hzz huz
    obtain ⟨r', hr'⟩ := h2 z' hz' hzz' huz'
    have hzy : E.mul z y ∈ f.rot.U := f.mul_mem' hz hyU
    have hzy' : E.mul z' y ∈ f.rot.U := f.mul_mem' hz' hyU
    have hvm : ∀ x ∈ f.rot.U, E.mul v (E.mul v x) = (8⁻¹ * E.B v v) • x := fun x hx =>
      f.rot.rot.comp hv hx.1
    have c1 : E.B (E.mul z y) (E.mul z' y) = 0 := by
      have c2 := congrArg (E.B y) (f.comp' hz hz' hyU.1)
      rw [hzz0, mul_zero, zero_smul, map_zero, map_add, ← E.mul_adj z y, ← E.mul_adj z' y,
        E.symm (E.mul z' y)] at c2
      linarith
    have c3 : E.B (E.mul (E.mul z y) v) (E.mul (E.mul z' y) v) = 0 := by
      rw [E.comm _ v, E.comm _ v, E.mul_adj, hvm _ hzy', map_smul, c1, smul_zero]
    have c4 : ∀ x ∈ f.U, E.B x x = 9 / 2 → E.mul (E.mul x y) v = 0 → y = 0 := by
      intro x hx hxx h0
      have c5 := hvm _ (f.mul_mem' hx hyU)
      rw [E.comm v (E.mul x y), h0, map_zero] at c5
      have c6 := (smul_eq_zero.1 c5.symm).resolve_left (by positivity)
      have c7 := f.comp hx hyU.1
      rw [c6, map_zero, hxx] at c7
      exact (smul_eq_zero.1 c7.symm).resolve_left (by norm_num)
    suffices h7 : y = 0 from sub_eq_zero.1 (hy ▸ h7)
    rw [hr, hr', map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at c3
    rcases mul_eq_zero.1 c3 with h7 | h7
    · exact c4 z' hz' hzz' (by rw [hr', h7, zero_smul])
    · exact c4 z hz hzz (by rw [hr, (mul_eq_zero.1 h7).resolve_right hup.ne', zero_smul])
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
    (f := T.restrict hT) fun v => by
      obtain ⟨σ, h⟩ := key v v.2
      rw [LinearIndependent.pair_iff]
      intro h1
      have := (h1 σ (-1) (Subtype.ext (by
        change σ • (v : V) + (-1 : ℝ) • T v = 0
        rw [h]; module))).2
      norm_num at this
  exact ⟨ρ, fun v hv => congrArg Subtype.val (LinearMap.congr_fun hρ ⟨v, hv⟩)⟩

end Comm

/-- Proposition 5.4: the kernel of the product `Sym² V_½(p) → J` is an irreducible module of the
stabilizer of `p` in `Aut(J)`, for `n = 14` and `n = 26`. For `n = 26` its dimension is 126. -/
theorem IsCarrier.irreducible_spinor (hn : 8 < finrank ℝ V) {w : V} (hw : IsIdem E w)
    (U : Submodule ℝ (half E w ⊗[ℝ] half E w)) (hU : U ≤ sqKer E w)
    (h : ∀ g, ∀ t ∈ U, sqRep E w g t ∈ U) : U = ⊥ ∨ U = sqKer E w := by
  have := hE.finite
  obtain ⟨f, rfl⟩ := hE.exists_frame hw
  obtain ⟨u, hu, hu0⟩ := hE.exists_block f
  have hun : u ≠ 0 := fun h => by simp [h] at hu0
  have hd : 4 ≤ finrank ℝ f.U := by
    have h1 := hE.finrank_U f
    have h2 := hE.finrank_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    omega
  let β : LinearMap.BilinForm ℝ (half E f.a) := E.B.restrict (half E f.a)
  have hβ : ∀ x y : half E f.a, β x y = E.B x y := fun _ _ => rfl
  have hs : ∀ x y, β x y = β y x := fun x y => E.symm x y
  have hp : ∀ x, x ≠ 0 → 0 < β x x := fun x hx => hE.pos x fun h => hx (Subtype.ext h)
  -- the two equations that define the kernel
  have hre : ∀ t ∈ sqKer E f.a, TensorProduct.lift β t = 0 := fun t ht => by
    have h1 : E.tr ∘ₗ sqMap E f.a = TensorProduct.lift β := TensorProduct.ext' fun x y => by
      rw [LinearMap.comp_apply, sqMap_tmul, TensorProduct.lift.tmul, hβ]
      simp only [EiconalAlgebra.tr_apply, J.mul_re, J.ofV_re, J.ofV_im]
      ring
    rw [← h1, LinearMap.comp_apply, LinearMap.mem_ker.1 ht.2, map_zero]
  let μ : half E f.a →ₗ[ℝ] half E f.a →ₗ[ℝ] V :=
    E.mul.compl₁₂ (half E f.a).subtype (half E f.a).subtype
  have him : ∀ t ∈ sqKer E f.a, TensorProduct.lift μ t = 0 := fun t ht => by
    have h1 : J.imL E ∘ₗ sqMap E f.a = TensorProduct.lift μ := TensorProduct.ext' fun x y => by
      rw [LinearMap.comp_apply, sqMap_tmul, TensorProduct.lift.tmul]
      change (J.ofV E x * J.ofV E y).im = E.mul x y
      simp [J.mul_im]
    rw [← h1, LinearMap.comp_apply, LinearMap.mem_ker.1 ht.2, map_zero]
  -- multiplication by the second vector of the frame
  have hbU : ∀ x ∈ f.U, E.mul f.b x = (2⁻¹ : ℝ) • x := fun x hx => mem_half.1 hx.2
  have hbU' : ∀ x ∈ f.rot.rot.U, E.mul f.b x = -x := fun x hx =>
    mem_neg.1 (f.rot.rot.U_le_neg hx)
  have hbm : ∀ x ∈ half E f.a, E.L f.b x ∈ half E f.a := fun x hx => by
    rw [f.half_eq] at hx
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
    change E.mul f.b (p + q) ∈ _
    rw [map_add, hbU p hp, hbU' q hq]
    exact add_mem (Submodule.smul_mem _ _ hp.1) (neg_mem hq.2)
  let M : Module.End ℝ (half E f.a) := (E.L f.b).restrict hbm
  let P : V →ₗ[ℝ] half E f.a := f.ha.halfProj_isProj.codRestrict
  have hP : ∀ x : half E f.a, P x = x := f.ha.halfProj_isProj.codRestrict_apply_cod
  refine tensor_irreducible hs hp (halfRep E f.a) (fun g x y => Aut.form g.2.1 x y) (sqKer E f.a)
    inf_le_left (fun g t ht => sqKer_invariant f.a g ht) ⟨u, hu.1⟩ (fun t ht h1 => ?_)
    (fun t ht h1 => ?_) U hU h
  · have hT := op_self_adjoint β hs ht.1
    have h3 : ∀ x : half E f.a, β (op β t x) x = 0 := fun x => by
      by_cases hx : x = 0
      · rw [hx, map_zero]
      obtain ⟨r, hr0, hr⟩ := hE.exists_unit (fun h => hx (Subtype.ext h)) hu0 (y := (x : V))
      obtain ⟨g, hg, ga, gu⟩ := hE.half_sphere f.ha hu.1 ((half E f.a).smul_mem r x.2) hr.symm
      have h4 := h1 ⟨g, hg, ga⟩
      have h5 : halfRep E f.a ⟨g, hg, ga⟩ ⟨u, hu.1⟩ = r • x := Subtype.ext gu
      rw [h5, map_smul, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        ← mul_assoc] at h4
      exact (mul_eq_zero.1 h4).resolve_left (mul_pos hr0 hr0).ne'
    refine LinearMap.ext fun x => ?_
    by_contra h0
    refine (hp _ h0).ne' ?_
    have h4 : ∀ y, β (op β t x) y = 0 := fun y => by
      have a1 := h3 (x + y)
      have a2 : β (op β t y) x = β (op β t x) y := by rw [hT, hs]
      simp only [map_add, LinearMap.add_apply, h3, a2] at a1
      linarith
    exact h4 _
  · have hT := op_self_adjoint β hs ht.1
    -- the operator of `t`, extended by 0
    let T : V →ₗ[ℝ] V := (half E f.a).subtype ∘ₗ op β t ∘ₗ P
    have hTx : ∀ x : half E f.a, T x = op β t x := fun x => by
      change ((op β t (P x) : half E f.a) : V) = _
      rw [hP]
    have hm : ∀ x ∈ half E f.a, T x ∈ half E f.a := fun x _ => (op β t (P x)).2
    have hs' : ∀ x ∈ half E f.a, ∀ y ∈ half E f.a, E.B (T x) y = E.B x (T y) :=
      fun x hx y hy => by
        rw [hTx ⟨x, hx⟩, hTx ⟨y, hy⟩]
        exact hT ⟨x, hx⟩ ⟨y, hy⟩
    have hg' : ∀ g ∈ Aut E, g f.a = f.a → g u = u → ∀ x ∈ half E f.a, T (g x) = g (T x) :=
      fun g hg ga gu x hx => by
        have h2 := h1 ⟨g, hg, ga⟩ (Subtype.ext gu) ⟨x, hx⟩
        have h3 := congrArg Subtype.val h2
        rw [halfRep_apply] at h3
        rw [hTx ⟨x, hx⟩]
        exact (hTx (halfRep E f.a ⟨g, hg, ga⟩ ⟨x, hx⟩)).trans h3
    have h2 := hE.spinor_line f hu hm hg' (by omega) hun
    obtain ⟨σ, h3⟩ := hE.spinor_vector f hu hm hs' hg' hd hun
    obtain ⟨ρ, h4⟩ := hE.spinor_scalar f hu hm hs' hg' hd hun
    set τ := E.B u (T u) / E.B u u
    refine ⟨((2 * σ + ρ) / 3) • 1 + (2 / 3 * (σ - ρ)) • M, (τ - σ) / E.B u u, ?_, ?_⟩
    · refine LinearMap.ext fun x => Subtype.ext ?_
      rw [← hTx]
      obtain ⟨x, hx⟩ := x
      change T x = ((2 * σ + ρ) / 3) • x + (2 / 3 * (σ - ρ)) • E.mul f.b x +
        ((τ - σ) / E.B u u) • E.B u x • u
      have hx' := hx
      rw [f.half_eq] at hx'
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx'
      have hq0 : E.B u q = 0 := f.form_U_rot' hu hq
      set c := E.B u p / E.B u u with hc
      have hc' : E.B u p = c * E.B u u := by rw [hc, div_mul_cancel₀ _ hu0.ne']
      have hp' : T (p - c • u) = σ • (p - c • u) := h3 _ (sub_mem hp (f.U.smul_mem c hu)) (by
        rw [map_sub, map_smul, hc', smul_eq_mul, sub_self])
      have hp2 : T p = σ • (p - c • u) + c • τ • u := by
        have h7 : p = (p - c • u) + c • u := by abel
        conv_lhs => rw [h7]
        rw [map_add, hp', map_smul, h2]
      rw [map_add, map_add, map_add, hp2, h4 q hq, hbU p hp, hbU' q hq, hq0, hc']
      match_scalars <;> field_simp <;> ring
    · have h5 : trace ℝ _ (op β t) = 0 := by
        rw [← one_mul (op β t), ← lift_eq_trace β hs 1 β (fun _ _ => rfl), hre t ht]
      have h6 : trace ℝ _ (M * op β t) = 0 := by
        rw [← lift_eq_trace β hs M (μ.compr₂ (E.B f.b)) fun x y => ?_]
        · have h7 : TensorProduct.lift (μ.compr₂ (E.B f.b)) =
              (E.B f.b) ∘ₗ TensorProduct.lift μ := TensorProduct.ext' fun x y => rfl
          rw [h7, LinearMap.comp_apply, him t ht, map_zero]
        · exact (E.assoc_form f.b x y).symm
      rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, map_add, map_smul, map_smul, h5,
        LinearMap.trace_mul_comm, h6, smul_zero, smul_zero, add_zero]

end Spinor

end Albert27
