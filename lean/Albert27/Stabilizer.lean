/-
"Albert 27", Sections 5.1 and 5.2: how the stabilizer of a frame, and of one primitive idempotent,
acts on the Peirce spaces.

The paper names the stabilizers `Spin(8)` and `Spin(9)` and quotes that the Peirce spaces are
irreducible modules. Here the irreducibility is proved directly, in every carrier: the stabilizer in
`Aut(J)` of a frame is transitive on the vectors of given length in each of the three spaces
`V₁₂, V₂₃, V₃₁`, and the stabilizer of an idempotent vector `w` is transitive on the vectors of
given length in `V_½(w)` and in `V_{-1}(w)`. The maps are products of Peirce reflections. The key
fact is that every vector `u` of `V_½(w)` lies in `V₁₂` for a frame `(w, b, c)`, with `b - c` a
multiple of the `V_{-1}(w)`-part of `u⋆u`.
-/
import Albert27.Spectral

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)

section Real

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V} (hE : IsCarrier E)

lemma Aut.mem_half {g : V ≃ₗ[ℝ] V} (hg : g ∈ Aut E) {w v : V} (hv : v ∈ half E w) :
    g v ∈ half E (g w) := by
  rw [EiconalAlgebra.mem_half, ← Aut.map_mul hg, EiconalAlgebra.mem_half.1 hv, map_smul]

lemma Aut.mem_neg {g : V ≃ₗ[ℝ] V} (hg : g ∈ Aut E) {w v : V} (hv : v ∈ neg E w) :
    g v ∈ neg E (g w) := by
  rw [EiconalAlgebra.mem_neg, ← Aut.map_mul hg, EiconalAlgebra.mem_neg.1 hv, map_neg]

/-- The `V_{-1}(w)`-part of `u⋆u` for `u` in `V_½(w)`. -/
noncomputable def sqNeg (E : EiconalAlgebra ℝ V) (w u : V) : V :=
  E.mul u u - (12⁻¹ * E.B u u) • w

lemma sqNeg_smul (w u : V) (r : ℝ) : sqNeg E w (r • u) = r ^ 2 • sqNeg E w u := by
  simp only [sqNeg, map_smul, LinearMap.smul_apply, smul_eq_mul]
  module

lemma sqNeg_map {g : V ≃ₗ[ℝ] V} (hg : g ∈ Aut E) (w u : V) :
    sqNeg E (g w) (g u) = g (sqNeg E w u) := by
  rw [sqNeg, sqNeg, map_sub, map_smul, Aut.map_mul hg, Aut.form hg]

/-- The Peirce reflection of the first vector of a frame fixes the frame. -/
lemma refl_frame (f : Frame E) :
    refl f.ha f.a = f.a ∧ refl f.ha f.b = f.b ∧ refl f.ha f.c = f.c := by
  have ha : refl f.ha f.a = f.a := reflMap_self f.ha
  have hb : refl f.ha f.b = f.b := by
    have h1 := reflMap_neg f.ha (frame_second f).1
    rw [map_add, map_smul, reflMap_self f.ha] at h1
    exact add_right_cancel h1
  exact ⟨ha, hb, by rw [f.c_eq, map_sub, map_neg, ha, hb]⟩

section Idem

variable {w : V} (hw : IsIdem E w)

include hw

lemma sqNeg_mem {u : V} (hu : u ∈ half E w) : sqNeg E w u ∈ neg E w := hw.half_mul_half hu hu

omit hw in
/-- `y⋆u = ⅛ q(u,u) u` for the `V_{-1}(w)`-part `y` of `u⋆u`. -/
lemma sqNeg_mul {u : V} (hu : u ∈ half E w) :
    E.mul (sqNeg E w u) u = (8⁻¹ * E.B u u) • u := by
  have h := E.eiconal u
  rw [sqNeg, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, mem_half.1 hu, E.comm, h]
  module

/-- `|y|² = ⅛ |u|⁴` for the `V_{-1}(w)`-part `y` of `u⋆u`. -/
lemma form_sqNeg {u : V} (hu : u ∈ half E w) :
    E.B (sqNeg E w u) (sqNeg E w u) = 8⁻¹ * E.B u u ^ 2 := by
  have h1 := E.form_sq_sq u
  have h2 : E.B (E.mul u u) w = 2⁻¹ * E.B u u := by
    rw [E.mul_adj, E.comm, mem_half.1 hu, map_smul, smul_eq_mul]
  have h3 : E.B w (E.mul u u) = 2⁻¹ * E.B u u := by rw [E.symm, h2]
  simp only [sqNeg, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1, h2, h3,
    hw.form, smul_eq_mul]
  ring

end Idem

include hE

/-- Every vector of `V_½(w)` lies in `V₁₂` for a frame whose first vector is `w`. If the vector `u`
is not 0, the second vector of the frame is `-½w + (6/q(u,u)) y` with `y` the `V_{-1}(w)`-part of
`u⋆u`. -/
theorem IsCarrier.exists_frame_half {w : V} (hw : IsIdem E w) {u : V} (hu : u ∈ half E w) :
    ∃ f : Frame E, f.a = w ∧ u ∈ f.U ∧
      sqNeg E w u = (E.B u u / 12) • (f.b - f.c) := by
  by_cases h0 : u = 0
  · obtain ⟨f, rfl⟩ := hE.exists_frame hw
    exact ⟨f, rfl, h0 ▸ zero_mem _, by simp [sqNeg, h0]⟩
  · have hs := hE.pos u h0
    have hy := sqNeg_mem hw hu
    have hyy : E.B ((6 / E.B u u) • sqNeg E w u) ((6 / E.B u u) • sqNeg E w u) = 9 / 2 := by
      rw [map_smul, map_smul, LinearMap.smul_apply, form_sqNeg hw hu, smul_eq_mul, smul_eq_mul]
      field_simp; norm_num
    refine ⟨frameOf hw ((neg E w).smul_mem _ hy) hyy, rfl, ⟨hu, ?_⟩, ?_⟩
    · refine mem_half.2 ?_
      change E.mul (-((2⁻¹ : ℝ) • w) + (6 / E.B u u) • sqNeg E w u) u = _
      rw [map_add, map_neg, map_smul, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, mem_half.1 hu, sqNeg_mul hu]
      match_scalars; field_simp; norm_num
    · change _ = (E.B u u / 12) • ((-((2⁻¹ : ℝ) • w) + (6 / E.B u u) • sqNeg E w u) -
        (-((2⁻¹ : ℝ) • w) - (6 / E.B u u) • sqNeg E w u))
      match_scalars <;> field_simp <;> norm_num

omit hE in
/-- For `z` in `V₁₂` with `q(z,z) = 9/2` there is an automorphism that exchanges `a` and `b`, fixes
`c`, and is the reflection in the line of `z` on `V₁₂`. -/
lemma exists_flip (f : Frame E) {z : V} (hz : z ∈ f.U) (hzz : E.B z z = 9 / 2) :
    ∃ g ∈ Aut E, g f.a = f.b ∧ g f.b = f.a ∧ g f.c = f.c ∧
      ∀ y ∈ f.U, g y = -y + (4 / 9 * E.B z y) • z := by
  obtain ⟨g, hg, hc, h⟩ := refl_second f.hc (f.U_le_neg hz) hzz
  have h1 : f.a - f.b ∈ neg E f.c := by
    have h2 : E.mul f.c f.a = f.b := f.rot.rot.mul_ab
    have h3 : E.mul f.c f.b = f.a := by rw [E.comm]; exact f.rot.mul_ab
    rw [mem_neg, map_sub, h2, h3, neg_sub]
  have h2 := h _ h1
  have h3 : E.B z (f.a - f.b) = 0 := by
    rw [map_sub, E.symm z, E.symm z, f.ha.form_half hz.1, f.hb.form_half hz.2, sub_zero]
  rw [h3, mul_zero, zero_smul, add_zero, map_sub] at h2
  have h4 : g f.a + g f.b = f.a + f.b := by
    have h5 : f.a + f.b = -f.c := by rw [f.c_eq]; abel
    rw [← map_add, h5, map_neg, hc]
  refine ⟨g, hg, ?_, ?_, hc, fun y hy => h y (f.U_le_neg hy)⟩
  · linear_combination (norm := module) (2⁻¹ : ℝ) • h2 + (2⁻¹ : ℝ) • h4
  · linear_combination (norm := module) (2⁻¹ : ℝ) • h4 - (2⁻¹ : ℝ) • h2

/-- The stabilizer of a frame is transitive on the vectors of given length in `V₁₂`. -/
theorem IsCarrier.frame_sphere (f : Frame E) {u u' : V} (hu : u ∈ f.U) (hu' : u' ∈ f.U)
    (h : E.B u u = E.B u' u') :
    ∃ g ∈ Aut E, g f.a = f.a ∧ g f.b = f.b ∧ g f.c = f.c ∧ g u = u' := by
  by_cases h0 : u + u' = 0
  · refine ⟨refl f.ha, refl_mem f.ha, reflMap_self f.ha, ?_, ?_, ?_⟩
    · exact (refl_frame f).2.1
    · exact (refl_frame f).2.2
    · rw [refl_apply, reflMap_half f.ha hu.1]
      exact neg_eq_of_add_eq_zero_right h0
  · have hu0 : u ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact h0 (by rw [hE.eq_zero h.symm, zero_add])
    obtain ⟨s, hs, hss⟩ := hE.exists_unit hu0 (c := 9 / 2) (by norm_num)
    obtain ⟨t, ht, htt⟩ := hE.exists_unit h0 (c := 9 / 2) (by norm_num)
    obtain ⟨g, hg, ga, gb, gc, gu⟩ := exists_flip f (f.U.smul_mem s hu) hss
    obtain ⟨k, hk, ka, kb, kc, ku⟩ := exists_flip f (f.U.smul_mem t (add_mem hu hu')) htt
    refine ⟨k * g, mul_mem hk hg, ?_, ?_, ?_, ?_⟩
    · change k (g f.a) = _; rw [ga, kb]
    · change k (g f.b) = _; rw [gb, ka]
    · change k (g f.c) = _; rw [gc, kc]
    · change k (g u) = _
      have h1 : g u = u := by
        rw [gu u hu, smul_smul]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hss ⊢
        have : 4 / 9 * (s * E.B u u) * s = 2 := by linear_combination (4 / 9) * hss
        rw [this]; module
      rw [h1, ku u hu, smul_smul]
      simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, ← h,
        E.symm u' u] at htt ⊢
      have : 4 / 9 * (t * (E.B u u + E.B u u')) * t = 1 := by linear_combination (2 / 9) * htt
      rw [this]; module

/-- The stabilizer of an idempotent vector `w` is transitive on the vectors of given length in
`V_½(w)`. For the octonions this is the transitivity of `Spin(9)` on the 15-sphere. -/
theorem IsCarrier.half_sphere {w : V} (hw : IsIdem E w) {u u' : V} (hu : u ∈ half E w)
    (hu' : u' ∈ half E w) (h : E.B u u = E.B u' u') : ∃ g ∈ Aut E, g w = w ∧ g u = u' := by
  obtain ⟨f, rfl, hf, -⟩ := hE.exists_frame_half hw hu
  obtain ⟨f', hf', hu', -⟩ := hE.exists_frame_half hw hu'
  obtain ⟨g, hg, ga, gb, gc⟩ := hE.frame_transitive f f'
  have h1 : g u ∈ f'.U := ⟨ga ▸ Aut.mem_half hg hf.1, gb ▸ Aut.mem_half hg hf.2⟩
  obtain ⟨k, hk, ka, -, -, ku⟩ := hE.frame_sphere f' h1 hu' (by rw [Aut.form hg, h])
  refine ⟨k * g, mul_mem hk hg, ?_, ku⟩
  change k (g f.a) = _
  rw [ga, ka, hf']

/-- The stabilizer of `w` is transitive on the vectors of given length in `V_{-1}(w)`. -/
theorem IsCarrier.neg_sphere {w : V} (hw : IsIdem E w) {y y' : V} (hy : y ∈ neg E w)
    (hy' : y' ∈ neg E w) (h : E.B y y = E.B y' y') : ∃ g ∈ Aut E, g w = w ∧ g y = y' := by
  by_cases h0 : y = 0
  · refine ⟨1, one_mem _, rfl, ?_⟩
    rw [h0, map_zero] at h
    rw [h0, hE.eq_zero h.symm]; rfl
  · obtain ⟨t, ht, htt⟩ := hE.exists_unit h0 (c := 9 / 2) (by norm_num)
    have h' : E.B (t • y') (t • y') = 9 / 2 := by
      rw [← htt]; simp only [map_smul, LinearMap.smul_apply, h]
    obtain ⟨g, hg, gw, gy⟩ := hE.exists_fix hw ((neg E w).smul_mem t hy)
      ((neg E w).smul_mem t hy') htt h'
    exact ⟨g, hg, gw, smul_right_injective V ht.ne' ((map_smul g t y).symm.trans gy)⟩

/-- A subspace that contains with a vector all vectors of the same length in `S` is 0 or `S`. -/
lemma IsCarrier.eq_bot_or_eq {S U : Submodule ℝ V} (hU : U ≤ S)
    (h : ∀ u ∈ U, ∀ v ∈ S, E.B u u = E.B v v → v ∈ U) : U = ⊥ ∨ U = S := by
  by_cases h0 : U = ⊥
  · exact Or.inl h0
  · obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    refine Or.inr (le_antisymm hU fun v hv => ?_)
    by_cases hv0 : v = 0
    · rw [hv0]; exact zero_mem _
    · obtain ⟨t, ht, htt⟩ := hE.exists_unit hu0 (hE.pos v hv0)
      exact h (t • u) (U.smul_mem t hu) v hv htt

/-- Proposition 5.2: `V_½(w)` and `V_{-1}(w)` are irreducible modules of the stabilizer of `w`. -/
theorem IsCarrier.peirce_irreducible {w : V} (hw : IsIdem E w) :
    (∀ U ≤ half E w, (∀ g ∈ Aut E, g w = w → ∀ u ∈ U, g u ∈ U) → U = ⊥ ∨ U = half E w) ∧
      ∀ U ≤ neg E w, (∀ g ∈ Aut E, g w = w → ∀ u ∈ U, g u ∈ U) → U = ⊥ ∨ U = neg E w := by
  refine ⟨fun U hU h => hE.eq_bot_or_eq hU fun u hu v hv huv => ?_,
    fun U hU h => hE.eq_bot_or_eq hU fun u hu v hv huv => ?_⟩
  · obtain ⟨g, hg, gw, gu⟩ := hE.half_sphere hw (hU hu) hv huv
    exact gu ▸ h g hg gw u hu
  · obtain ⟨g, hg, gw, gu⟩ := hE.neg_sphere hw (hU hu) hv huv
    exact gu ▸ h g hg gw u hu

omit hE in
/-- Proposition 5.2: the modules `V_½(w)` and `V_{-1}(w)` of the stabilizer of `w` are not
equivalent; every equivariant linear map between them is 0. -/
theorem peirce_inequivalent {w : V} (hw : IsIdem E w) (T : V →ₗ[ℝ] V)
    (hT : ∀ g ∈ Aut E, g w = w → ∀ u ∈ half E w, T (g u) = g (T u))
    (h : ∀ u ∈ half E w, T u ∈ neg E w) : ∀ u ∈ half E w, T u = 0 := by
  intro u hu
  have h1 := hT _ (refl_mem hw) (reflMap_self hw) u hu
  rw [refl_apply, refl_apply, reflMap_half hw hu, reflMap_neg hw (h u hu), map_neg] at h1
  have h2 : (2 : ℝ) • T u = 0 := by linear_combination (norm := module) -h1
  exact (smul_eq_zero.1 h2).resolve_left (by norm_num)

/-- Proposition 5.1: `V₁₂` is an irreducible module of the stabilizer of the frame. For the other
two blocks apply this to `f.rot` and `f.rot.rot`. -/
theorem IsCarrier.block_irreducible (f : Frame E) (U : Submodule ℝ V) (hU : U ≤ f.U)
    (h : ∀ g ∈ Aut E, g f.a = f.a → g f.b = f.b → g f.c = f.c → ∀ u ∈ U, g u ∈ U) :
    U = ⊥ ∨ U = f.U :=
  hE.eq_bot_or_eq hU fun u hu v hv huv => by
    obtain ⟨g, hg, ga, gb, gc, gu⟩ := hE.frame_sphere f (hU hu) hv huv
    exact gu ▸ h g hg ga gb gc u hu

omit hE in
/-- Proposition 5.1: the blocks `V₁₂` and `V₂₃` are inequivalent modules of the stabilizer of the
frame: every equivariant linear map between them is 0. The Peirce reflection of the first vector of
the frame is `-1` on `V₁₂` and `1` on `V₂₃`. -/
theorem block_inequivalent (f : Frame E) (T : V →ₗ[ℝ] V)
    (hT : ∀ g ∈ Aut E, g f.a = f.a → g f.b = f.b → g f.c = f.c → ∀ u ∈ f.U, T (g u) = g (T u))
    (h : ∀ u ∈ f.U, T u ∈ f.rot.U) : ∀ u ∈ f.U, T u = 0 := by
  intro u hu
  obtain ⟨ha, hb, hc⟩ := refl_frame f
  have h1 := hT _ (refl_mem f.ha) ha hb hc u hu
  rw [refl_apply, refl_apply, reflMap_half f.ha hu.1,
    reflMap_neg f.ha (f.rot.U_le_neg (h u hu)), map_neg] at h1
  have h2 : (2 : ℝ) • T u = 0 := by linear_combination (norm := module) -h1
  exact (smul_eq_zero.1 h2).resolve_left (by norm_num)

/-- Proposition 5.1: the permutations of the frame are induced by automorphisms. The one given here
is a cyclic permutation; it carries `V₁₂` to `V₂₃`, `V₂₃` to `V₃₁` and `V₃₁` to `V₁₂`.
`exists_flip` gives the transpositions. -/
theorem IsCarrier.block_rotation (f : Frame E) : ∃ g ∈ Aut E, g f.a = f.b ∧ g f.b = f.c ∧
    g f.c = f.a ∧ f.U.map g.toLinearMap = f.rot.U ∧ f.rot.U.map g.toLinearMap = f.rot.rot.U ∧
      f.rot.rot.U.map g.toLinearMap = f.U := by
  obtain ⟨g, hg, ga, gb, gc⟩ := hE.frame_transitive f f.rot
  have ga : g f.a = f.b := ga
  have gb : g f.b = f.c := gb
  have gc : g f.c = f.a := gc
  have key : ∀ (p q p' q' : V), g p = p' → g q = q' →
      (half E p ⊓ half E q).map g.toLinearMap = half E p' ⊓ half E q' := by
    rintro p q p' q' rfl rfl
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Aut.mem_half hg hu.1, Aut.mem_half hg hu.2⟩
    · intro hx
      refine ⟨g.symm x, ⟨?_, ?_⟩, g.apply_symm_apply x⟩
      · have := Aut.mem_half (inv_mem hg) hx.1
        rwa [show g⁻¹ (g p) = p from g.symm_apply_apply p] at this
      · have := Aut.mem_half (inv_mem hg) hx.2
        rwa [show g⁻¹ (g q) = q from g.symm_apply_apply q] at this
  exact ⟨g, hg, ga, gb, gc, key _ _ _ _ ga gb, key _ _ _ _ gb gc, key _ _ _ _ gc ga⟩

end Real

end Albert27
