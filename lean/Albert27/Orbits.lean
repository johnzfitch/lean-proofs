/-
"Albert 27", Theorem 4.2 (iii)–(v): the orbits of `Aut(J)` on the unit sphere of `V`.

`Φ` maps the unit sphere onto `[-1,1]` and induces a homeomorphism of the orbit space with `[-1,1]`;
the level `Φ = 1` is the set of the vectors `(3p - 1)/√6` with `p² = p`, `tr p = 1`, and is one
orbit; the levels `-1 < t < 1` are single orbits. The tangent spaces `Der(J) x` have the dimensions
`2δ` and `3δ`, that is 16 and 24 for the octonions. The space `V` carries any topology that makes it
a Hausdorff topological vector space; there is only one.

Not proved: the identification of the orbits as manifolds with `F₄/Spin(9)` and `F₄/Spin(8)`.
-/
import Albert27.CartanCubic

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)

attribute [local instance 100] LieRing.ofAssociativeRing

section Real

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}

/-- The unit sphere `S(V)` with the action of `Aut(J)`. -/
def sphere (E : EiconalAlgebra ℝ V) : SubMulAction (Aut E) V where
  carrier := {x | E.B x x = 1}
  smul_mem' g x hx := (Aut.form g.2 x x).trans hx

lemma mem_sphere {x : V} : x ∈ sphere E ↔ E.B x x = 1 := Iff.rfl

lemma cartan_aut {g : V ≃ₗ[ℝ] V} (hg : g ∈ Aut E) (x : V) : cartan E (g x) = cartan E x := by
  rw [cartan, cartan, Aut.cubic hg]

/-- On the unit sphere `|x*x - x/√6|² = (1 - Φ(x))/3`. -/
lemma dist_sq {x : V} (hx : E.B x x = 1) :
    E.B (E.mul x x - (√6)⁻¹ • x) (E.mul x x - (√6)⁻¹ • x) = (1 - cartan E x) / 3 := by
  have h1 : E.B x (E.mul x x) = 3 * E.C x := by rw [E.symm, C_def]; ring
  have h2 : E.B (E.mul x x) x = 3 * E.C x := by rw [C_def]; ring
  have h6 : (√6)⁻¹ * (√6)⁻¹ = (6⁻¹ : ℝ) := by rw [← mul_inv, sqrt_six_sq]
  have h7 : (√6)⁻¹ = √6 / 6 := by
    have h8 : √6 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    field_simp
    linarith [sqrt_six_sq]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    E.form_sq_sq, h1, h2, hx, cartan]
  rw [h7] at h6 ⊢
  linear_combination h6

variable (hE : IsCarrier E)

include hE

/-- `Φ ≤ 1` on the unit sphere, with equality exactly for `x*x = x/√6`. -/
lemma IsCarrier.cartan_le_one {x : V} (hx : E.B x x = 1) :
    cartan E x ≤ 1 ∧ (cartan E x = 1 ↔ E.mul x x = (√6)⁻¹ • x) := by
  have h := dist_sq hx
  refine ⟨by linarith [hE.nonneg (E.mul x x - (√6)⁻¹ • x)], fun h1 => ?_, fun h1 => ?_⟩
  · rw [h1, sub_self, zero_div] at h
    exact sub_eq_zero.1 (hE.eq_zero h)
  · rw [h1, sub_self, map_zero] at h
    linarith

lemma IsCarrier.cartan_mem {x : V} (hx : E.B x x = 1) : cartan E x ∈ Set.Icc (-1 : ℝ) 1 := by
  refine ⟨?_, (hE.cartan_le_one hx).1⟩
  have h := (hE.cartan_le_one (x := -x) (by simpa using hx)).1
  rw [cartan_neg] at h
  linarith

/-- Two unit vectors with the same value of `Φ` lie in the same orbit. -/
lemma IsCarrier.conjugate_of_cartan {x y : V} (hx : E.B x x = 1) (hy : E.B y y = 1)
    (h : cartan E x = cartan E y) : ∃ g ∈ Aut E, g x = y := by
  refine hE.conjugate (hx.trans hy.symm) ?_
  have : (3 * √6 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.2 (by norm_num))
  exact mul_left_cancel₀ this h

/-- Theorem 4.2 (iii), first claim: `Φ` maps the unit sphere onto `[-1, 1]`. -/
theorem IsCarrier.cartan_image : cartan E '' (sphere E : Set V) = Set.Icc (-1) 1 := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hE.cartan_mem hx
  · rintro ⟨h1, h2⟩
    obtain ⟨f, -⟩ := hE.spectral 0
    refine ⟨circle f (Real.arccos t / 3), (cartan_circle f _).2.1, ?_⟩
    rw [(cartan_circle f _).2.2, mul_div_cancel₀ _ (by norm_num), Real.cos_arccos h1 h2]

/-! ### The orbit space -/

/-- `Φ` on the orbit space of the unit sphere. -/
noncomputable def IsCarrier.orbitMap :
    MulAction.orbitRel.Quotient (Aut E) (sphere E) → Set.Icc (-1 : ℝ) 1 :=
  Quotient.lift (fun x => ⟨cartan E x.1, hE.cartan_mem x.2⟩) fun x y h => by
    obtain ⟨g, hg⟩ := h
    refine Subtype.ext ?_
    change cartan E x.1 = cartan E y.1
    rw [← hg]
    exact cartan_aut g.2 y.1

lemma IsCarrier.orbitMap_mk (x : sphere E) :
    (hE.orbitMap (Quotient.mk _ x) : ℝ) = cartan E x.1 := rfl

lemma IsCarrier.orbitMap_bijective : Function.Bijective hE.orbitMap := by
  constructor
  · intro p q
    induction p using Quotient.inductionOn with | h x => ?_
    induction q using Quotient.inductionOn with | h y => ?_
    intro h
    obtain ⟨g, hg, h1⟩ := hE.conjugate_of_cartan y.2 x.2 (congrArg Subtype.val h).symm
    exact Quotient.sound ⟨⟨g, hg⟩, Subtype.ext h1⟩
  · rintro ⟨t, ht⟩
    rw [← hE.cartan_image] at ht
    obtain ⟨x, hx, h⟩ := ht
    exact ⟨Quotient.mk _ ⟨x, hx⟩, Subtype.ext h⟩

section Topology

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]

lemma IsCarrier.continuous_cartan : Continuous (cartan E) := by
  have := hE.finite
  have h1 : Continuous fun x : V => E.mul x x := by
    have h2 : Continuous fun x : V => (E.mul x : V →ₗ[ℝ] V) x := by
      obtain ⟨b, hb⟩ := hE.exists_onb
      have h3 : (fun x : V => E.mul x x) = fun x => ∑ i, E.B x (b i) • E.mul (b i) x := by
        funext x
        have h4 := congrArg (E.mul.flip x) (hb.sum_form x)
        rw [map_sum] at h4
        refine h4.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
        rw [map_smul, LinearMap.flip_apply]
      rw [h3]
      refine continuous_finsetSum _ fun i _ => Continuous.smul ?_ ?_
      · exact (E.B.flip (b i)).continuous_of_finiteDimensional
      · exact (E.mul (b i)).continuous_of_finiteDimensional
    exact h2
  obtain ⟨b, hb⟩ := hE.exists_onb
  have h3 : cartan E = fun x => 3 * √6 * (3⁻¹ * ∑ i, E.B x (b i) * E.B (E.mul x x) (b i)) := by
    funext x
    rw [cartan, MetricAlgebra.C, MetricAlgebra.c]
    congr 2
    have h4 := congrArg (E.B (E.mul x x)) (hb.sum_form x)
    rw [map_sum] at h4
    refine h4.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul, smul_eq_mul]
  rw [h3]
  refine (continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)))
  exact ((E.B.flip (b i)).continuous_of_finiteDimensional).mul
    ((E.B.flip (b i)).continuous_of_finiteDimensional.comp h1)

omit [T2Space V] in
/-- The unit sphere is compact. -/
lemma IsCarrier.isCompact_sphere : IsCompact (sphere E : Set V) := by
  obtain ⟨b, hb⟩ := hE.exists_onb
  have h : (sphere E : Set V) = (fun y : EuclideanSpace ℝ (Fin (finrank ℝ V)) =>
      ∑ i, y i • b i) '' Metric.sphere 0 1 := by
    have key : ∀ y : EuclideanSpace ℝ (Fin (finrank ℝ V)),
        E.B (∑ i, y i • b i) (∑ i, y i • b i) = ∑ i, y i ^ 2 := fun y => by
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hb _ _, smul_eq_mul]
      simp [sq]
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.toLp 2 fun i => E.B x (b i), ?_, hb.sum_form x⟩
      have h1 := key (WithLp.toLp 2 fun i => E.B x (b i))
      have h2 : ∑ i, (WithLp.toLp 2 (fun i => E.B x (b i)) :
          EuclideanSpace ℝ (Fin (finrank ℝ V))) i • b i = x := hb.sum_form x
      rw [h2, mem_sphere.1 hx] at h1
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      rw [h1]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
    · rintro ⟨y, hy, rfl⟩
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hy
      change E.B _ _ = 1
      rw [key, ← hy]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [h]
  exact (_root_.isCompact_sphere _ _).image (by fun_prop)

/-- Theorem 4.2 (iii): `Φ` induces a homeomorphism of the orbit space `S(V)/Aut(J)` with
`[-1, 1]`. -/
theorem IsCarrier.orbit_homeomorph :
    ∃ h : MulAction.orbitRel.Quotient (Aut E) (sphere E) ≃ₜ Set.Icc (-1 : ℝ) 1,
      ∀ x : sphere E, (h (Quotient.mk _ x) : ℝ) = cartan E x.1 := by
  have : CompactSpace (sphere E) := isCompact_iff_compactSpace.1 hE.isCompact_sphere
  have hc : Continuous hE.orbitMap := by
    refine Continuous.quotient_lift ?_ _
    exact (hE.continuous_cartan.comp continuous_subtype_val).subtype_mk _
  let e := Equiv.ofBijective hE.orbitMap hE.orbitMap_bijective
  have he : Continuous e := hc
  exact ⟨he.homeoOfEquivCompactToT2, fun x => rfl⟩

end Topology

/-! ### The levels -/

omit hE in
/-- For an idempotent vector `w = 3p - 1`: the unit vector `w/√6` has `Φ = 1`. -/
lemma cartan_idem {w : V} (hw : IsIdem E w) :
    E.B ((√6)⁻¹ • w) ((√6)⁻¹ • w) = 1 ∧ cartan E ((√6)⁻¹ • w) = 1 := by
  have h6 : √6 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have h := sqrt_six_sq
  constructor
  · simp only [map_smul, LinearMap.smul_apply, hw.form, smul_eq_mul]
    field_simp; linarith
  · simp only [cartan, MetricAlgebra.C, MetricAlgebra.c, map_smul, LinearMap.smul_apply, hw.2,
      hw.form, smul_eq_mul]
    field_simp; linarith

/-- The level `Φ = 1` in terms of the idempotent vectors. -/
lemma IsCarrier.level_one_idem (x : V) : E.B x x = 1 ∧ cartan E x = 1 ↔
    ∃ w, IsIdem E w ∧ x = (√6)⁻¹ • w := by
  have h6 : √6 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := ((hE.cartan_le_one h1).2.1 h2)
    refine ⟨√6 • x, ⟨smul_ne_zero h6 fun h => by simp [h] at h1, ?_⟩, ?_⟩
    · rw [map_smul, map_smul, LinearMap.smul_apply, h3, smul_smul, smul_smul]
      congr 1; field_simp
    · rw [smul_smul, inv_mul_cancel₀ h6, one_smul]
  · rintro ⟨w, hw, rfl⟩
    exact cartan_idem hw

omit hE in
/-- The idempotents `p` of trace one are the elements `⅓(1 + w)`, and `3p - 1 = w`. -/
lemma idem_trace_one (p : E.J) : p * p = p ∧ E.tr p = 1 ↔ ∃ w, IsIdem E w ∧ p = idemOf E w := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases idem_cases h1 with rfl | rfl | ⟨w, hw, rfl | rfl⟩
    · simp [EiconalAlgebra.tr] at h2
    · simp [EiconalAlgebra.tr] at h2
    · exact ⟨w, hw, rfl⟩
    · simp [EiconalAlgebra.tr, idemOf] at h2
      norm_num at h2
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hw.idemOf_sq, by simp [EiconalAlgebra.tr, idemOf]⟩

omit hE in
lemma three_idemOf (w : V) : (3 : ℝ) • idemOf E w - 1 = J.ofV E w := by
  ext <;> simp [idemOf]

/-- Theorem 4.2 (iv), first claim: `Φ⁻¹(1) ∩ S(V) = {(3p - 1)/√6 : p² = p, tr p = 1}`. -/
theorem IsCarrier.level_one : {x : V | E.B x x = 1 ∧ cartan E x = 1} =
    {x | ∃ p : E.J, p * p = p ∧ E.tr p = 1 ∧ J.ofV E x = (√6)⁻¹ • ((3 : ℝ) • p - 1)} := by
  ext x
  rw [Set.mem_ofPred_eq, hE.level_one_idem]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, h2⟩ := (idem_trace_one _).2 ⟨w, hw, rfl⟩
    exact ⟨_, h1, h2, by rw [three_idemOf, map_smul]⟩
  · rintro ⟨p, h1, h2, h3⟩
    obtain ⟨w, hw, rfl⟩ := (idem_trace_one p).1 ⟨h1, h2⟩
    rw [three_idemOf, ← map_smul] at h3
    exact ⟨w, hw, J.ofV_injective h3⟩

omit hE in
/-- Theorem 4.2 (iv), last claim: `Φ⁻¹(-1) ∩ S(V) = -(Φ⁻¹(1) ∩ S(V))`. -/
theorem level_neg_one : {x : V | E.B x x = 1 ∧ cartan E x = -1} =
    {x | E.B (-x) (-x) = 1 ∧ cartan E (-x) = 1} := by
  ext x
  simp only [Set.mem_ofPred_eq, cartan_neg, map_neg, LinearMap.neg_apply, neg_neg,
    neg_eq_iff_eq_neg]

omit hE in
lemma tangent_smul {a : ℝ} (ha : a ≠ 0) (x : V) : tangent E (a • x) = tangent E x := by
  ext v
  rw [mem_tangent, mem_tangent]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨a • A, E.kerDefect.smul_mem a hA, by rw [LinearMap.smul_apply, map_smul]⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨a⁻¹ • A, E.kerDefect.smul_mem _ hA, by
      rw [LinearMap.smul_apply, map_smul, smul_smul, inv_mul_cancel₀ ha, one_smul]⟩

/-- Theorem 4.2 (iv): the level `Φ = 1` is a single orbit, and its tangent space at each point has
dimension `2δ` with `n = 3δ + 2`. -/
theorem IsCarrier.level_one_orbit {x : V} (hx : E.B x x = 1) (h : cartan E x = 1) :
    (∀ y, E.B y y = 1 → cartan E y = 1 → ∃ g ∈ Aut E, g x = y) ∧
      3 * finrank ℝ (tangent E x) + 4 = 2 * finrank ℝ V := by
  refine ⟨fun y hy h' => hE.conjugate_of_cartan hx hy (h.trans h'.symm), ?_⟩
  obtain ⟨w, hw, rfl⟩ := (hE.level_one_idem x).1 ⟨hx, h⟩
  rw [tangent_smul (inv_ne_zero (Real.sqrt_ne_zero'.2 (by norm_num))),
    tangent_idem hE.nondeg hw, hE.finrank_half hw]

/-- Theorem 4.2 (v): each level `Φ = t` with `-1 < t < 1` on the unit sphere is a single orbit, and
its tangent space at each point has dimension `3δ = n - 2`. -/
theorem IsCarrier.level_regular {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    (∃ x, E.B x x = 1 ∧ cartan E x = t) ∧
      (∀ x y, E.B x x = 1 → cartan E x = t → E.B y y = 1 → cartan E y = t →
        ∃ g ∈ Aut E, g x = y) ∧
      ∀ x, E.B x x = 1 → cartan E x = t → finrank ℝ (tangent E x) + 2 = finrank ℝ V := by
  refine ⟨?_, fun x y hx h hy h' => hE.conjugate_of_cartan hx hy (h.trans h'.symm), ?_⟩
  · have : t ∈ cartan E '' (sphere E : Set V) := by rw [hE.cartan_image]; exact ⟨h1.le, h2.le⟩
    obtain ⟨x, hx, h⟩ := this
    exact ⟨x, hx, h⟩
  · intro x hx h
    obtain ⟨f, r, s, u, h0, rfl⟩ := hE.spectral x
    rw [(form_diag f h0).1] at hx
    rw [cartan, (form_diag f h0).2] at h
    have key : ∀ r s u : ℝ, r + s + u = 0 → -2 * (r * s + r * u + s * u) = 1 →
        3 * √6 * (r * s * u) = t → r ≠ s := by
      rintro r s u h0 hx h rfl
      obtain rfl : u = -2 * r := by linarith
      have h3 : 6 * r ^ 2 = 1 := by linear_combination hx
      have h4 : t ^ 2 = 1 := by
        rw [← h]
        linear_combination (36 * r ^ 6) * sqrt_six_sq + (36 * r ^ 4 + 6 * r ^ 2 + 1) * h3
      nlinarith
    rw [hE.tangent_diag f (key r s u h0 hx h)
      (key s u r (by linarith) (by linarith) (by rw [← h]; ring))
      (key r u s (by linarith) (by linarith) (by rw [← h]; ring)), hE.finrank_offDiag f]

/-- Theorem 4.2 (iv) and (v) for `n = 26`: the orbits have tangent spaces of dimension 16 and
24. -/
theorem IsCarrier.level_dims (hn : finrank ℝ V = 26) {x : V} (hx : E.B x x = 1) :
    (cartan E x = 1 → finrank ℝ (tangent E x) = 16) ∧
      (-1 < cartan E x → cartan E x < 1 → finrank ℝ (tangent E x) = 24) := by
  refine ⟨fun h => ?_, fun h1 h2 => ?_⟩
  · have := (hE.level_one_orbit hx h).2
    omega
  · have := (hE.level_regular h1 h2).2.2 x hx rfl
    omega

end Real

end Albert27
