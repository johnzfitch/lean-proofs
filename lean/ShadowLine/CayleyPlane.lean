/-
"The Shadow Line", Proposition 6.1, the last sentence, and Lemma 9.1: the Cayley plane
`𝕆P² = F₄/Spin(9)`.

The points of the plane are the primitive idempotents `p` of `J = J₃(𝕆)`. `F₄` acts transitively on
them, and the coset space of the stabilizer of `p` is homeomorphic to the plane
(`plane_homeomorph`). The stabilizer is `Spin(9)`: `AlbertPairChannels.face_stabilizer` shows that
it is a connected double covering of `SO(9)`. The plane is a symmetric space (`plane_symmetry`) of
rank one (`plane_rank_one`). The dimension 16 is `plane_dim` in `ShadowLine/NormSlice.lean`.

Rank one. The tangent space at `p` is `𝔪 = {[L_p, L_z] : z ∈ J_{1/2}(p)}`. For `z, w ∈ J_{1/2}(p)`
the curvature is `(⟨z², w²⟩ - |z ∘ w|²)/4` (`inner_lie_half`). If `z` and `w` are orthogonal and not
zero, this number is positive, so the two elements of `𝔪` do not commute (`lie_half_ne`). The proof
uses that `z² = |z|²/2 p + b` with an element `b` of the light cone of `J₀(p)`.
-/
import AlbertPairChannels.FaceLadder
import AlbertPairChannels.FaceSpin
import Mathlib.Topology.Algebra.Group.Quotient
import ShadowLine.CartanInvolution
import TripleCoincidence.Exponential
import TripleCoincidence.Frame

namespace ShadowLine

open AlbertPairChannels hiding Str polar
open AlbertPairChannels.J TripleCoincidence
open Module (finrank)
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {p z w : J}

/-- The product of two elements of `J_{1/2}(p)` is `(⟨z, w⟩/2) p` plus an element of `J₀(p)`. -/
lemma half_product (hp : IsPrimitive p) (hz : z ∈ Jh p) (hw : w ∈ Jh p) :
    ∃ b ∈ J0 p, z * w = (⟪z, w⟫ / 2) • p + b := by
  have e : ∀ {x : J}, x ∈ Jh p → x ∈ peirceSpace ℝ p (2⁻¹ : ℝ) := fun h => by
    rw [mem_peirceSpace, mem_Jh.1 h]; norm_num
  obtain ⟨h1, h2⟩ := half_mul_half_mem (k := ℝ) two_ne_zero hp.1 (e hz) (e hw)
  rw [(peirce_dims hp).1, Submodule.mem_span_singleton] at h1
  obtain ⟨r, hr⟩ := h1
  refine ⟨z * w - p * (z * w), by rwa [mem_J0, ← zero_smul ℝ (z * w - p * (z * w))], ?_⟩
  have hpp : ⟪p, p⟫ = 1 := by rw [inner_eq, hp.1, prim_trace hp]
  have h3 : r = ⟪z, w⟫ / 2 := by
    have h4 : ⟪p, p * (z * w)⟫ = ⟪z, w⟫ / 2 := by
      rw [← inner_mul_left, hp.1, real_inner_comm, inner_mul_left, mul_comm z p, mem_Jh.1 hz,
        inner_smul_right, real_inner_comm]
      ring
    rw [← hr, inner_smul_right, hpp, mul_one] at h4
    exact h4
  rw [← h3, hr]; abel

/-- The part in `J₀(p)` of the square of an element of `J_{1/2}(p)` has the determinant zero. -/
lemma sig_half_square (hp : IsPrimitive p) (hz : z ∈ Jh p) {b : J} (hb : b ∈ J0 p)
    (h : z * z = (⟪z, z⟫ / 2) • p + b) : sig b = 0 := by
  by_cases h0 : z = 0
  · rw [h0, mul_zero, inner_zero_left, zero_div, zero_smul, zero_add] at h
    rw [← h, sig, mul_zero, map_zero]; norm_num
  · have h1 : nrm z = 0 := by
      have h2 := F4.nrm_map (zF hp).1 z
      rw [zF_Jh hp hz, ← neg_one_smul ℝ z, nrm_smul] at h2
      linarith
    have h3 : nrm (z * z) = 0 := by rw [← P_apply_one, nrm_P, h1]; ring
    rw [h, nrm_add_smul hp hb] at h3
    exact (mul_eq_zero.1 h3).resolve_left (by
      have := real_inner_self_pos.2 h0
      linarith)

/-- Two elements of `J₀(p)` with nonnegative trace and the determinant zero have a nonnegative inner
product. -/
lemma inner_nonneg_of_sig {b d : J} (hp : IsPrimitive p) (hb : b ∈ J0 p) (hd : d ∈ J0 p)
    (h1 : sig b = 0) (h2 : sig d = 0) (h3 : 0 ≤ tr b) (h4 : 0 ≤ tr d) : 0 ≤ ⟪b, d⟫ := by
  have e1 : ⟪b, b⟫ = tr b ^ 2 := by
    have : sig b = (tr b ^ 2 - ⟪b, b⟫) / 2 := rfl
    linarith
  have e2 : ⟪d, d⟫ = tr d ^ 2 := by
    have : sig d = (tr d ^ 2 - ⟪d, d⟫) / 2 := rfl
    linarith
  obtain ⟨c, hcb, hcd, hc⟩ : ∃ c : J, ⟪c, b⟫ = tr b ∧ ⟪c, d⟫ = tr d ∧ ⟪c, c⟫ = 2 :=
    ⟨1 - p, inner_compl hb, inner_compl hd, by
      rw [inner_compl (compl_mem hp), map_sub, tr_one, prim_trace hp]; norm_num⟩
  have hbc : ⟪b, c⟫ = tr b := by rw [real_inner_comm, hcb]
  have hdc : ⟪d, c⟫ = tr d := by rw [real_inner_comm, hcd]
  have h5 := real_inner_mul_inner_self_le (b - (tr b / 2) • c) (d - (tr d / 2) • c)
  have n1 : ⟪b - (tr b / 2) • c, d - (tr d / 2) • c⟫ = ⟪b, d⟫ - tr b * tr d / 2 := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hc, hcd,
      hbc, conj_trivial]; ring
  have n2 : ⟪b - (tr b / 2) • c, b - (tr b / 2) • c⟫ = tr b ^ 2 / 2 := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hc, hcb, hbc,
      e1, conj_trivial]; ring
  have n3 : ⟪d - (tr d / 2) • c, d - (tr d / 2) • c⟫ = tr d ^ 2 / 2 := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hc, hcd, hdc,
      e2, conj_trivial]; ring
  rw [n1, n2, n3] at h5
  have h6 : |⟪b, d⟫ - tr b * tr d / 2| ≤ tr b * tr d / 2 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  linarith [(abs_le.1 h6).1]

/-- The curvature of `F₄/Spin(9)`: `⟨[[L_p, L_z], [L_p, L_w]] z, w⟩ = (⟨z², w²⟩ - |z ∘ w|²)/4`. -/
lemma inner_lie_half (hp : IsPrimitive p) (hz : z ∈ Jh p) (hw : w ∈ Jh p) :
    ⟪(⁅brD p z, brD p w⁆ : DerJ).1 z, w⟫ = (⟪z * z, w * w⟫ - ⟪z * w, z * w⟫) / 4 := by
  have key : ∀ {x y : J}, x ∈ Jh p → y ∈ Jh p → br p x y = p * (x * y) - (1 / 2 : ℝ) • (x * y) :=
    fun {x y} hx hy => by
      rw [br_apply, mem_Jh.1 hy, mul_smul_comm]
  have sk : ∀ x a b : J, ⟪br p x a, b⟫ = -⟪a, br p x b⟫ := fun x a b => by
    simp only [br_apply, inner_sub_left, inner_sub_right, inner_mul_left]; ring
  have hQ : ∀ {x y x' y' : J}, x ∈ Jh p → y ∈ Jh p → x' ∈ Jh p → y' ∈ Jh p →
      ⟪p * (x * y) - (1 / 2 : ℝ) • (x * y), p * (x' * y') - (1 / 2 : ℝ) • (x' * y')⟫ =
        ⟪x * y, x' * y'⟫ / 4 := fun {x y x' y'} hx hy hx' hy' => by
    obtain ⟨b, hb, e⟩ := half_product hp hx hy
    obtain ⟨b', hb', e'⟩ := half_product hp hx' hy'
    have f1 : ⟪p, b'⟫ = 0 := by
      rw [← hp.1, inner_mul_left, mem_J0.1 hb', inner_zero_right]
    have f2 : ⟪b, p⟫ = 0 := by
      rw [real_inner_comm, ← hp.1, inner_mul_left, mem_J0.1 hb, inner_zero_right]
    rw [e, e', mul_add, mul_add, mul_smul_comm, mul_smul_comm, hp.1, mem_J0.1 hb, mem_J0.1 hb']
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, f1, f2, conj_trivial, inner_zero_left, inner_zero_right]
    ring
  change ⟪br p z (br p w z) - br p w (br p z z), w⟫ = _
  rw [inner_sub_left, sk z (br p w z), sk w (br p z z), key hw hz, key hz hz, key hz hw, key hw hw,
    mul_comm w z, hQ hz hw hz hw, hQ hz hz hw hw]
  ring

/-- For orthogonal elements different from zero the two derivations do not commute. -/
lemma lie_half_ne (hp : IsPrimitive p) (hz : z ∈ Jh p) (hw : w ∈ Jh p) (hz0 : z ≠ 0) (hw0 : w ≠ 0)
    (h : ⟪z, w⟫ = 0) : ⁅brD p z, brD p w⁆ ≠ 0 := by
  intro h0
  have h1 := inner_lie_half hp hz hw
  rw [h0] at h1
  change ⟪(0 : J), w⟫ = _ at h1
  rw [inner_zero_left] at h1
  obtain ⟨b, hb, eb⟩ := half_product hp hz hz
  obtain ⟨d, hd, ed⟩ := half_product hp hw hw
  obtain ⟨c, hc, ec⟩ := half_product hp hz hw
  rw [h, zero_div, zero_smul, zero_add] at ec
  have sb := sig_half_square hp hz hb eb
  have sd := sig_half_square hp hw hd ed
  have hpp : ⟪p, p⟫ = 1 := by rw [inner_eq, hp.1, prim_trace hp]
  have tb : tr b = ⟪z, z⟫ / 2 := by
    have h2 := congrArg tr eb
    rw [← inner_eq, map_add, map_smul, prim_trace hp, smul_eq_mul] at h2; linarith
  have td : tr d = ⟪w, w⟫ / 2 := by
    have h2 := congrArg tr ed
    rw [← inner_eq, map_add, map_smul, prim_trace hp, smul_eq_mul] at h2; linarith
  have tc : tr c = 0 := by rw [← ec, ← inner_eq, h]
  have s1 : ∀ t : ℝ, sig (b + (2 * t) • c + t ^ 2 • d) = 0 := fun t => by
    refine sig_half_square hp ((Jh p).add_mem hz ((Jh p).smul_mem t hw))
      ((J0 p).add_mem ((J0 p).add_mem hb ((J0 p).smul_mem _ hc)) ((J0 p).smul_mem _ hd)) ?_
    have h2 : (z + t • w) * (z + t • w) = z * z + (2 * t) • (z * w) + t ^ 2 • (w * w) := by
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        mul_comm w z]; module
    rw [h2, eb, ec, ed]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h,
      real_inner_comm z w, conj_trivial]
    module
  have s2 := s1 1
  have s3 := s1 (-1)
  have e0 : ∀ x : J, sig x = (tr x ^ 2 - ⟪x, x⟫) / 2 := fun _ => rfl
  rw [e0] at sb sd s2 s3
  simp only [map_add, map_smul, smul_eq_mul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, conj_trivial, real_inner_comm b c, real_inner_comm b d, real_inner_comm c d,
    tc] at s2 s3
  have h3 : 0 ≤ ⟪b, d⟫ := by
    refine inner_nonneg_of_sig hp hb hd (by rw [e0]; exact sb) (by rw [e0]; exact sd) ?_ ?_
    · rw [tb]; have := real_inner_self_nonneg (x := z); linarith
    · rw [td]; have := real_inner_self_nonneg (x := w); linarith
  have h4 : ⟪z * z, w * w⟫ = ⟪z, z⟫ * ⟪w, w⟫ / 4 + ⟪b, d⟫ := by
    have f1 : ⟪p, d⟫ = 0 := by rw [← hp.1, inner_mul_left, mem_J0.1 hd, inner_zero_right]
    have f2 : ⟪b, p⟫ = 0 := by
      rw [real_inner_comm, ← hp.1, inner_mul_left, mem_J0.1 hb, inner_zero_right]
    rw [eb, ed]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, f1, f2,
      conj_trivial, hpp]
    ring
  rw [h4, ec] at h1
  have h5 : 0 < ⟪z, z⟫ * ⟪w, w⟫ := mul_pos (real_inner_self_pos.2 hz0) (real_inner_self_pos.2 hw0)
  rw [tb] at sb s2 s3
  rw [td] at sd s2 s3
  nlinarith

/-- **Proposition 6.1**, **Lemma 9.1**: the rank of `F₄/Spin(9)` is 1. The space
`𝔪 = {[L_p, L_z] : z ∈ J_{1/2}(p)}` is the complement of the Lie algebra of the stabilizer of `p` in
`Der(J)`, of dimension 16. A subspace of `𝔪` whose elements commute has dimension at most 1. -/
theorem plane_rank_one (hp : IsPrimitive p) (𝔞 : Submodule ℝ DerJ) (h𝔞 : 𝔞 ≤ derHalf p)
    (h : ∀ D ∈ 𝔞, ∀ E ∈ 𝔞, ⁅D, E⁆ = 0) : finrank ℝ 𝔞 ≤ 1 := by
  by_cases h0 : 𝔞 = ⊥
  · rw [h0, finrank_bot]; exact zero_le_one
  obtain ⟨D, hD, hD0⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨z, hz, rfl⟩ := mem_derHalf.1 (h𝔞 hD)
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hD0 (Subtype.ext (map_zero (br p)))
  refine finrank_le_one (⟨_, hD⟩ : 𝔞) fun ⟨E, hE⟩ => ?_
  obtain ⟨w, hw, rfl⟩ := mem_derHalf.1 (h𝔞 hE)
  refine ⟨⟪z, w⟫ / ⟪z, z⟫, Subtype.ext (Subtype.ext ?_)⟩
  change (⟪z, w⟫ / ⟪z, z⟫) • br p z = br p w
  have hzz : ⟪z, z⟫ ≠ 0 := (real_inner_self_pos.2 hz0).ne'
  have hw' : w - (⟪z, w⟫ / ⟪z, z⟫) • z ∈ Jh p := (Jh p).sub_mem hw ((Jh p).smul_mem _ hz)
  by_contra hne
  have h1 : w - (⟪z, w⟫ / ⟪z, z⟫) • z ≠ 0 := fun h2 =>
    hne ((congrArg (br p) (sub_eq_zero.1 h2)).trans (map_smul _ _ _)).symm
  refine lie_half_ne hp hz hw' hz0 h1 ?_ ?_
  · rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hzz, sub_self]
  · have h2 : brD p (w - (⟪z, w⟫ / ⟪z, z⟫) • z) = brD p w - (⟪z, w⟫ / ⟪z, z⟫) • brD p z :=
      Subtype.ext (by
        change br p (w - _) = br p w - _ • br p z
        rw [map_sub, map_smul])
    rw [h2, lie_sub, lie_smul, h _ hD _ hE, lie_self, smul_zero, sub_zero]

lemma map_br (g : F4) (x y u : J) : g (br x y u) = br (g x) (g y) (g u) := by
  simp only [br_apply, F4.map_sub, F4.map_mul]

/-- **Lemma 9.1**: `F₄/Spin(9)` is a symmetric space. The automorphism `s = P(e - 2p)` fixes `p`,
has the square `1`, and is `-1` on the tangent space `J_{1/2}(p) = {D p : D ∈ Der(J)}`. The
conjugation by `s` is an involution of `Der(J)`; its `+1` eigenspace is the Lie algebra of the
stabilizer of `p`, and its `-1` eigenspace is `𝔪`. -/
theorem plane_symmetry (hp : IsPrimitive p) : ∃ s : F4, s p = p ∧ (∀ x, s (s x) = x) ∧
    (∀ u ∈ Jh p, s u = -u) ∧ (∀ u, u ∈ Jh p ↔ ∃ D : DerJ, D.1 p = u) ∧
    ∀ D : DerJ, ((∀ x, s (D.1 (s x)) = D.1 x) ↔ D ∈ derStab p) ∧
      ((∀ x, s (D.1 (s x)) = -D.1 x) ↔ D ∈ derHalf p) := by
  obtain ⟨s, e⟩ : ∃ s : F4, s = (zF hp).1 := ⟨_, rfl⟩
  have s1 : s p = p := by rw [e]; exact (zF hp).2
  have s2 : ∀ x, s (s x) = x := fun x => by rw [e]; exact P_sq (sub_sq hp) x
  have s3 : ∀ u ∈ Jh p, s u = -u := fun u hu => by rw [e]; exact zF_Jh hp hu
  have s4 : ∀ u ∈ J0 p, s u = u := fun u hu => by rw [e]; exact zF_J0 hp hu
  have k1 : ∀ D ∈ derStab p, ∀ x, s (D.1 (s x)) = D.1 x := fun D hD => by
    have h := derStab_mem hD
    have h1 : D.1 p = 0 := hD
    refine LinearMap.congr_fun (peirce_ext hp (S := s.1.toLinearMap ∘ₗ D.1 ∘ₗ s.1.toLinearMap)
      (T := D.1) ?_ ?_ (fun w hw => ?_) fun z hz => ?_)
    · change s (D.1 (s p)) = _
      rw [s1, h1, F4.map_zero]
    · change s (D.1 (s (1 - p))) = _
      rw [s4 _ (compl_mem hp), s4 _ (h.1 _ (compl_mem hp))]
    · change s (D.1 (s w)) = _
      rw [s4 _ hw.1, s4 _ (h.1 _ hw.1)]
    · change s (D.1 (s z)) = _
      rw [s3 _ hz, map_neg, s3 _ ((Jh p).neg_mem (h.2.2 _ hz)), neg_neg]
  have k2 : ∀ D ∈ derHalf p, ∀ x, s (D.1 (s x)) = -D.1 x := fun D hD x => by
    obtain ⟨z, hz, rfl⟩ := mem_derHalf.1 hD
    change s (br p z (s x)) = -br p z x
    rw [map_br, s1, s2, s3 z hz, map_neg]; rfl
  refine ⟨s, s1, s2, s3, fun u => ⟨fun hu => ⟨(-4 : ℝ) • brD p u, ?_⟩, ?_⟩, fun D => ?_⟩
  · change (-4 : ℝ) • br p u p = u
    rw [br_apply_self hp hu]; module
  · rintro ⟨D, rfl⟩
    exact der_apply_mem hp D
  · obtain ⟨D₀, h0, D₁, h1, hD⟩ := Submodule.mem_sup.1
      ((der_split hp).1.sup_eq_top ▸ Submodule.mem_top : D ∈ (derStab p).toSubmodule ⊔ derHalf p)
    have h2 : ∀ x, s (D.1 (s x)) = D₀.1 x - D₁.1 x := fun x => by
      rw [← hD]
      change s (D₀.1 (s x) + D₁.1 (s x)) = _
      rw [F4.map_add, k1 _ h0, k2 _ h1, sub_eq_add_neg]
    have h3 : ∀ x, D.1 x = D₀.1 x + D₁.1 x := fun x => by rw [← hD]; rfl
    refine ⟨⟨fun h => ?_, k1 D⟩, ⟨fun h => ?_, k2 D⟩⟩
    · have h4 : D₁ = 0 := Subtype.ext (LinearMap.ext fun x => by
        have h5 := h x
        rw [h2, h3, sub_eq_iff_eq_add, add_assoc, left_eq_add] at h5
        exact zero_of_eq_neg (eq_neg_of_add_eq_zero_left h5))
      rw [← hD, h4, add_zero]; exact h0
    · have h4 : D₀ = 0 := Subtype.ext (LinearMap.ext fun x => by
        have h5 := h x
        rw [h2, h3, neg_add, sub_eq_add_neg, add_left_inj] at h5
        exact zero_of_eq_neg h5)
      rw [← hD, h4, zero_add]; exact h1

/-- **Lemma 9.1**: `F₄/Spin(9)` is the space of the primitive idempotents of `J₃(𝕆)`. The map
`g ↦ g p` is a homeomorphism of the coset space of the stabilizer of `p`. By
`AlbertPairChannels.face_stabilizer` the stabilizer is a connected double covering of `SO(9)`. -/
theorem plane_homeomorph (hp : IsPrimitive p) :
    ∃ Φ : (F4 ⧸ stF p) ≃ₜ {q : J // IsPrimitive q},
      ∀ g : F4, (Φ (QuotientGroup.mk g) : J) = g p := by
  have hprim : ∀ g : F4, IsPrimitive (g p) := fun g => by
    rw [isPrimitive_iff, ← F4.map_mul, hp.1, F4.tr_map]
    exact ⟨rfl, prim_trace hp⟩
  let f : F4 ⧸ stF p → {q : J // IsPrimitive q} :=
    Quotient.lift (fun g : F4 => ⟨g p, hprim g⟩) fun a b h => Subtype.ext (by
      have h0 : a⁻¹ * b ∈ stF p := QuotientGroup.leftRel_apply.1 h
      have h1 : a⁻¹ (b p) = p := h0
      change a p = b p
      nth_rw 1 [← h1]
      rw [F4.apply_inv])
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a⟩ ⟨b⟩ h
      have h1 : a p = b p := congrArg Subtype.val h
      refine Quotient.sound (QuotientGroup.leftRel_apply.2 ?_)
      change a⁻¹ (b p) = p
      rw [← h1, F4.inv_apply]
    · rintro ⟨q, hq⟩
      obtain ⟨g, hg⟩ := primitive_transitive hp hq
      exact ⟨QuotientGroup.mk g, Subtype.ext hg⟩
  have hc : Continuous f := by
    refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (Continuous.subtype_mk ?_ _)
    exact continuous_F4_iff.1 continuous_id p
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) hc, fun g => rfl⟩

end ShadowLine
