/-
"Two Apparatuses", Theorem 3.2(ii): the Shale-Weil theorem in full, for every real `h ≠ 0`.

The metaplectic group is perfect: it has a perfect quotient `SL₂(ℝ)` with kernel of order two, and
the cover does not split. Two unitary representations of `Mp` that both satisfy the covariance
relation `ω(g) ρ_h(u) = ρ_h(g·u) ω(g)` differ by scalars, by Schur's lemma, hence they agree on
commutators and so everywhere. The representation for `h < 0` is the complex conjugate of the one
for `|h|`, as the paper says. The file also proves the strong continuity of `ω`.
-/
import TwoApparatuses.Weil
import Mathlib.GroupTheory.Abelianization.Defs

namespace TwoApparatuses

open Complex MeasureTheory Filter Topology ComplexConjugate MatrixGroups ThreeModels
open scoped Real InnerProductSpace UpperHalfPlane commutatorElement

variable {a : ℝ}

/-! ### The metaplectic group is perfect -/

/-- `Mp` is its own commutator subgroup. -/
theorem commutator_mp : commutator Mp = ⊤ := by
  have h1 : (commutator Mp).map Mp.proj = ⊤ := by
    have h2 : (⊤ : Subgroup Mp).map Mp.proj = ⊤ :=
      Subgroup.map_top_of_surjective _ Mp.proj_surjective
    have h3 : commutator SL(2, ℝ) = ⊤ := Matrix.SL2.commutator_eq_top
      (a := (2 : ℝ)) (by norm_num) (by norm_num)
    rw [commutator_def, Subgroup.map_commutator, h2, ← commutator_def, h3]
  have h4 : ∀ γ : SL(2, ℝ), ∃ d ∈ commutator Mp, Mp.proj d = γ := fun γ => by
    have : γ ∈ (commutator Mp).map Mp.proj := by rw [h1]; trivial
    exact Subgroup.mem_map.1 this
  by_cases he : Mp.eps ∈ commutator Mp
  · rw [Subgroup.eq_top_iff']
    intro g
    obtain ⟨d, hd, hdg⟩ := h4 (Mp.proj g)
    rcases Mp.eq_or_eq_mul_eps (g := g) (h := d) hdg.symm with h | h
    · rw [h]; exact hd
    · rw [h]; exact mul_mem hd he
  · exfalso
    have hb : Function.Bijective (Mp.proj.comp (commutator Mp).subtype) := by
      constructor
      · rw [injective_iff_map_eq_one]
        rintro ⟨d, hd⟩ h
        rcases (Mp.proj_eq_one_iff d).1 h with h5 | h5
        · exact Subtype.ext h5
        · exact absurd (h5 ▸ hd) he
      · intro γ
        obtain ⟨d, hd, hdg⟩ := h4 γ
        exact ⟨⟨d, hd⟩, hdg⟩
    set e := MulEquiv.ofBijective _ hb with he'
    exact Mp.not_split ⟨(commutator Mp).subtype.comp e.symm.toMonoidHom, fun γ =>
      e.apply_symm_apply γ⟩

/-! ### Strong continuity -/

/-- The topology of the metaplectic group: `Mp` as a subset of `M₂(ℝ) × ℂ`, by the matrix `γ` and
the value of the square root of `cτ + d` at `τ = i`. These data determine the element. -/
noncomputable instance : TopologicalSpace Mp :=
  TopologicalSpace.induced (fun g => ((g.mat : Matrix (Fin 2) (Fin 2) ℝ), g.root UpperHalfPlane.I))
    inferInstance

lemma mp_coord_injective : Function.Injective
    fun g : Mp => ((g.mat : Matrix (Fin 2) (Fin 2) ℝ), g.root UpperHalfPlane.I) := fun g h e => by
  have h1 : g.mat = h.mat := Subtype.ext (congrArg Prod.fst e)
  exact Mp.ext_I (by rw [h1]) (congrArg Prod.snd e)

lemma continuous_mat (i j : Fin 2) : Continuous fun g : Mp => g.mat i j := by
  have h : Continuous fun g : Mp =>
    ((g.mat : Matrix (Fin 2) (Fin 2) ℝ), g.root UpperHalfPlane.I) := continuous_induced_dom
  exact (continuous_apply_apply i j).comp (continuous_fst.comp h)

lemma continuous_root : Continuous fun g : Mp => g.root UpperHalfPlane.I := by
  have h : Continuous fun g : Mp =>
    ((g.mat : Matrix (Fin 2) (Fin 2) ℝ), g.root UpperHalfPlane.I) := continuous_induced_dom
  exact continuous_snd.comp h

/-- The oscillator representation is strongly continuous. -/
theorem continuous_weil (ha : 0 < a) (f : L2R) : Continuous fun g => weil ha g f := by
  rw [continuous_iff_continuousAt]
  intro g₀
  refine tendsto_isometry (U := fun g => weilHom ha g) (U₀ := weilHom ha g₀) (dense_gvec_I ha) ?_ f
  rintro _ ⟨w, rfl⟩
  have h2 : ⟪gvec ha UpperHalfPlane.I w, gvec ha UpperHalfPlane.I w⟫_ℂ =
      ⟪weilHom ha g₀ (gvec ha UpperHalfPlane.I w), weilHom ha g₀ (gvec ha UpperHalfPlane.I w)⟫_ℂ :=
    (LinearIsometry.inner_map_map _ _ _).symm
  rw [h2]
  have h1 : ∀ g, weilHom ha g (gvec ha UpperHalfPlane.I w) = _ := fun g =>
    weil_gvec ha g UpperHalfPlane.I w
  simp only [h1, inner_smul_left, inner_smul_right, inner_gvec]
  have m := continuous_mat
  have r := continuous_root
  have hj : Continuous fun g : Mp => conj (jac g.mat UpperHalfPlane.I) := by
    unfold jac
    exact continuous_conj.comp (((continuous_ofReal.comp (m 1 0)).mul continuous_const).add
      (continuous_ofReal.comp (m 1 1)))
  have hj0 : ∀ g : Mp, conj (jac g.mat UpperHalfPlane.I) ≠ 0 := fun g => conj_jac_ne_zero _ _
  have hr : Continuous fun g : Mp => (conj (g.root UpperHalfPlane.I))⁻¹ :=
    (continuous_conj.comp r).inv₀ fun g => (map_ne_zero _).2 (g.root_ne_zero _)
  have hw : Continuous fun g : Mp => w / conj (jac g.mat UpperHalfPlane.I) :=
    continuous_const.div hj hj0
  have hq : Continuous fun g : Mp =>
      qb a (g₀.mat • UpperHalfPlane.I) (g.mat • UpperHalfPlane.I) := by
    unfold qb
    simp only [conj_act]
    exact continuous_const.mul (continuous_const.sub
      ((((continuous_ofReal.comp (m 0 0)).mul continuous_const).add
        (continuous_ofReal.comp (m 0 1))).div hj hj0))
  have hq0 : ∀ g : Mp, qb a (g₀.mat • UpperHalfPlane.I) (g.mat • UpperHalfPlane.I) ≠ 0 :=
    fun g => qb_ne_zero ha _ _
  have he : Continuous fun g : Mp => exp (-(I * (g.mat 1 0 : ℝ) / (2 * a)) * w ^ 2 /
      conj (jac g.mat UpperHalfPlane.I)) := by
    refine continuous_exp.comp (Continuous.div ?_ hj hj0)
    exact (((continuous_const.mul (continuous_ofReal.comp (m 1 0))).div_const _).neg).mul
      continuous_const
  have hp : Continuous fun g : Mp =>
      ((π : ℂ) / qb a (g₀.mat • UpperHalfPlane.I) (g.mat • UpperHalfPlane.I)) ^ (1 / 2 : ℂ) :=
    (continuous_const.div hq hq0).cpow continuous_const fun g =>
      mem_slitPlane_iff.2 (Or.inl (pi_div_qb_re_pos ha _ _))
  refine Continuous.tendsto ?_ g₀
  refine (hr.mul he).mul (continuous_const.mul (hp.mul (continuous_exp.comp ?_)))
  exact ((continuous_const.add hw).pow 2).div (continuous_const.mul hq) fun g =>
    mul_ne_zero (by norm_num) (hq0 g)

/-! ### Complex conjugation and the case `h < 0` -/

lemma lstar_add (f g : L2R) : star (f + g) = star f + star g := by
  ext1
  filter_upwards [Lp.coeFn_star (f + g), Lp.coeFn_add f g, Lp.coeFn_add (star f) (star g),
    Lp.coeFn_star f, Lp.coeFn_star g] with t h1 h2 h3 h4 h5
  rw [h1, h3, Pi.add_apply, h4, h5, Pi.star_apply, h2, Pi.add_apply, star_add]; rfl

lemma lstar_smul (c : ℂ) (f : L2R) : star (c • f) = conj c • star f := by
  ext1
  filter_upwards [Lp.coeFn_star (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul (conj c) (star f),
    Lp.coeFn_star f] with t h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h4, Pi.star_apply, h2, Pi.smul_apply, star_smul]; rfl

lemma norm_lstar (f : L2R) : ‖star f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Lp.coeFn_star f] with t h1
  rw [h1, Pi.star_apply, norm_star]

lemma continuous_lstar : Continuous fun f : L2R => star f := by
  refine Metric.continuous_iff.2 fun f ε hε => ⟨ε, hε, fun g hg => ?_⟩
  have h1 : star g - star f = star (g - f) := by
    have h2 := lstar_add (g - f) f
    rw [sub_add_cancel] at h2
    rw [h2, add_sub_cancel_right]
  rwa [dist_eq_norm, h1, norm_lstar, ← dist_eq_norm]

/-- The conjugate `J T J` of an operator by the complex conjugation `J` of `L²(ℝ)`. -/
noncomputable def starOp : (L2R →ₗᵢ[ℂ] L2R) →* (L2R →ₗᵢ[ℂ] L2R) where
  toFun T :=
    { toFun := fun f => star (T (star f))
      map_add' := fun f g => by rw [lstar_add, map_add, lstar_add]
      map_smul' := fun c f => by
        rw [lstar_smul, map_smul, lstar_smul, conj_conj, RingHom.id_apply]
      norm_map' := fun f => by
        change ‖star (T (star f))‖ = _
        rw [norm_lstar, LinearIsometry.norm_map, norm_lstar] }
  map_one' := by ext1 f; exact star_star f
  map_mul' T S := by
    ext1 f
    change star (T (S (star f))) = star (T (star (star (S (star f)))))
    rw [star_star]

lemma starOp_apply (T : L2R →ₗᵢ[ℂ] L2R) (f : L2R) : starOp T f = star (T (star f)) := rfl

/-- `ρ_{-h}` is the complex conjugate of `ρ_h`. -/
lemma schr_neg (a : ℝ) (u : Heis) (f : L2R) : schr (-a) u f = star (schr a u (star f)) := by
  ext1
  filter_upwards [schr_ae (-a) u f, Lp.coeFn_star (schr a u (star f)), schr_ae a u (star f),
    ae_shift (Lp.coeFn_star f) u.x] with t h1 h2 h3 h4
  rw [h1, h2, Pi.star_apply, h3, h4, Pi.star_apply, star_mul', star_star]
  congr 1
  rw [weylPhase, weylPhase, Complex.star_def, ← exp_conj, map_mul, conj_ofReal, conj_I]
  congr 1
  push_cast; ring

/-- **Schur's lemma for the Schrödinger representation** `ρ_h`, `h ≠ 0`: a bounded operator that
commutes with `ρ_h` is a scalar. -/
theorem schr_schur' (ha : a ≠ 0) {T : L2R →L[ℂ] L2R}
    (hT : ∀ u f, T (schr a u f) = schr a u (T f)) : ∃ c : ℂ, ∀ f, T f = c • f := by
  rcases ha.lt_or_gt with h | h
  · -- `J T J` commutes with `ρ_{-a}`
    set S : L2R →L[ℂ] L2R := LinearMap.mkContinuous
      { toFun := fun f => star (T (star f))
        map_add' := fun f g => by rw [lstar_add, map_add, lstar_add]
        map_smul' := fun c f => by
          rw [lstar_smul, map_smul, lstar_smul, conj_conj, RingHom.id_apply] } ‖T‖ (fun f => by
        change ‖star (T (star f))‖ ≤ _
        rw [norm_lstar]
        exact (T.le_opNorm _).trans_eq (by rw [norm_lstar])) with hS
    have hS' : ∀ f, S f = star (T (star f)) := fun f => rfl
    obtain ⟨c, hc⟩ := schr_schur (neg_pos.2 h) (T := S) fun u f => by
      rw [hS', hS', schr_neg, schr_neg, star_star, star_star, hT]
    refine ⟨conj c, fun f => ?_⟩
    have h1 := congrArg star (hc (star f))
    rwa [hS', star_star, star_star, lstar_smul, star_star] at h1
  · exact schr_schur h hT

instance : Nontrivial L2R := by
  refine ⟨⟨gvec one_pos UpperHalfPlane.I 0, 0, fun h => ?_⟩⟩
  have h1 := norm_gvec_sq one_pos 0
  rw [h] at h1
  have h2 : 0 < √(π / 1) * Real.exp ((0 : ℂ).re ^ 2 / 1) := by
    have := Real.pi_pos; positivity
  rw [← h1] at h2
  simp at h2

/-- **Theorem 3.2(i)**: for `h ≠ 0` the Schrödinger representation `ρ_h` is irreducible. -/
theorem schr_irreducible {h : ℝ} (hh : h ≠ 0) : IsIrred (schr (2 * π * h)) :=
  isIrred_of_commutant fun _ hT =>
    schr_schur' (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hh) hT

/-- The Schrödinger representation `ρ_h` is strongly continuous, `h ≠ 0`. -/
theorem continuous_schr' (ha : a ≠ 0) (f : L2R) : Continuous fun u => schr a u f := by
  rcases ha.lt_or_gt with h | h
  · have h1 : ∀ u, schr a u f = star (schr (-a) u (star f)) := fun u => by
      rw [← schr_neg, neg_neg]
    simp only [h1]
    refine Continuous.comp ?_ (continuous_schr (neg_pos.2 h) (star f))
    refine Isometry.continuous (Isometry.of_dist_eq fun f g => ?_)
    rw [dist_eq_norm, dist_eq_norm, ← norm_lstar (f - g)]
    congr 1
    have h2 := lstar_add (f - g) g
    rw [sub_add_cancel] at h2
    rw [h2, add_sub_cancel_right]
  · exact continuous_schr h f

/-! ### Uniqueness -/

/-- Two unitary operators that intertwine `ρ_h` with `u ↦ ρ_h(g·u)` differ by a scalar of modulus
one. This is the uniqueness of `ω(g)` up to a phase. -/
theorem intertwiner_unique (ha : a ≠ 0) {γ : SL(2, ℝ)} {T S : L2R ≃ₗᵢ[ℂ] L2R}
    (hT : ∀ u f, T (schr a u f) = schr a (γ • u) (T f))
    (hS : ∀ u f, S (schr a u f) = schr a (γ • u) (S f)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f, S f = c • T f := by
  have h1 : ∀ u f, T.symm (schr a (γ • u) f) = schr a u (T.symm f) := fun u f => by
    rw [LinearIsometryEquiv.symm_apply_eq, hT, LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨c, hc⟩ := schr_schur' ha
    (T := (S.trans T.symm).toContinuousLinearEquiv.toContinuousLinearMap) fun u f => by
      change T.symm (S (schr a u f)) = schr a u (T.symm (S f))
      rw [hS, h1]
  have h2 : ∀ f, S f = c • T f := fun f => by
    have h3 : T.symm (S f) = c • f := hc f
    rw [LinearIsometryEquiv.symm_apply_eq, map_smul] at h3
    exact h3
  refine ⟨c, ?_, h2⟩
  obtain ⟨f, hf⟩ := exists_ne (0 : L2R)
  have h3 := congrArg norm (h2 f)
  rw [norm_smul, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h3
  exact (mul_right_cancel₀ (norm_ne_zero_iff.2 hf) (by rw [one_mul]; exact h3)).symm

/-- A representation of `Mp` that satisfies the covariance relation is unique. -/
theorem weil_unique (ha : a ≠ 0) {ω ω' : Mp →* (L2R ≃ₗᵢ[ℂ] L2R)}
    (h : ∀ g u f, ω g (schr a u f) = schr a (g.mat • u) (ω g f))
    (h' : ∀ g u f, ω' g (schr a u f) = schr a (g.mat • u) (ω' g f)) : ω = ω' := by
  have hs : ∀ g, ∃ c : ℂ, c ≠ 0 ∧ ∀ f, ω' g f = c • ω g f := fun g => by
    obtain ⟨c, hc, h1⟩ := intertwiner_unique ha (h g) (h' g)
    exact ⟨c, norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero), h1⟩
  have key : commutator Mp ≤ ω.eqLocus ω' := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g _ k _
    change ω ⁅g, k⁆ = ω' ⁅g, k⁆
    obtain ⟨c, hc0, hc⟩ := hs g
    obtain ⟨d, hd0, hd⟩ := hs k
    have e1 : ω' g * ω' k = ω' k * ω' g * (ω' ⁅g⁻¹, k⁻¹⁆) := by
      rw [← map_mul, ← map_mul, ← map_mul]; congr 1
      rw [commutatorElement_def]; group
    have hinv : ∀ (g : Mp) (c : ℂ), c ≠ 0 → (∀ f, ω' g f = c • ω g f) →
        ∀ f, ω' g⁻¹ f = c⁻¹ • ω g⁻¹ f := fun g c hc0 hc f => by
      have h2 : ω' g (ω' g⁻¹ f) = ω' g (c⁻¹ • ω g⁻¹ f) := by
        rw [map_smul, hc (ω g⁻¹ f), smul_smul, inv_mul_cancel₀ hc0, one_smul, map_inv, map_inv]
        simp
      exact (ω' g).injective h2
    ext1 f
    rw [commutatorElement_def]
    simp only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [hinv k d hd0 hd, map_smul, hinv g c hc0 hc, map_smul, map_smul, map_smul, map_smul,
      hd, map_smul, hc]
    simp only [smul_smul]
    have h3 : d⁻¹ * (c⁻¹ * (d * c)) = 1 := by field_simp
    rw [h3, one_smul]
  ext1 g
  have : g ∈ commutator Mp := by rw [commutator_mp]; trivial
  exact key this

/-- The oscillator representation `ω_h` for `h ≠ 0`, `a = 2πh`; for `a < 0` it is the complex
conjugate of `ω_{-h}`. -/
noncomputable def weilRep (a : ℝ) (ha : a ≠ 0) : Mp →* (L2R ≃ₗᵢ[ℂ] L2R) :=
  if h : 0 < a then weil h
  else unitaryOfHom (starOp.comp (weilHom (neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) ha))))

lemma weilRep_pos (ha : 0 < a) : weilRep a ha.ne' = weil ha := by
  rw [weilRep, dite_eq_left ha]

lemma weilRep_neg (ha : a < 0) (g : Mp) (f : L2R) :
    weilRep a ha.ne g f = star (weil (neg_pos.2 ha) g (star f)) := by
  rw [weilRep, dite_eq_right (not_lt.2 ha.le)]; rfl

/-- **Theorem 3.2(ii), covariance** of `ω_h` for every `h ≠ 0`. -/
theorem weilRep_schr (ha : a ≠ 0) (g : Mp) (u : Heis) (f : L2R) :
    weilRep a ha g (schr a u f) = schr a (g.mat • u) (weilRep a ha g f) := by
  rcases ha.lt_or_gt with h1 | h1
  · have e : ∀ u f, schr a u f = star (schr (-a) u (star f)) := fun u f => by
      rw [← schr_neg, neg_neg]
    rw [weilRep_neg h1, weilRep_neg h1, e, e, star_star, star_star, weil_schr]
  · rw [weilRep_pos h1, weil_schr]

/-- `ω_h` is strongly continuous for every `h ≠ 0`. -/
theorem continuous_weilRep (ha : a ≠ 0) (f : L2R) : Continuous fun g => weilRep a ha g f := by
  rcases ha.lt_or_gt with h1 | h1
  · simp only [weilRep_neg h1]
    exact continuous_lstar.comp (continuous_weil (neg_pos.2 h1) (star f))
  · rw [weilRep_pos h1]
    exact continuous_weil h1 f

/-- **Theorem 3.2(ii), the projective representation.** Let `h ≠ 0`. For every `γ` in `SL₂(ℝ)` there
is a unitary operator `T` on `L²(ℝ)` with `T ρ_h(u) = ρ_h(γ·u) T` for all `u` in `H₃(ℝ)`, and it is
unique up to a scalar of modulus one. -/
theorem shale_weil_projective {h : ℝ} (hh : h ≠ 0) (γ : SL(2, ℝ)) : ∃ T : L2R ≃ₗᵢ[ℂ] L2R,
    (∀ u f, T (schr (2 * π * h) u f) = schr (2 * π * h) (γ • u) (T f)) ∧
      ∀ S : L2R ≃ₗᵢ[ℂ] L2R, (∀ u f, S (schr (2 * π * h) u f) = schr (2 * π * h) (γ • u) (S f)) →
        ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f, S f = c • T f := by
  have ha : 2 * π * h ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hh
  obtain ⟨g, rfl⟩ := Mp.proj_surjective γ
  exact ⟨weilRep _ ha g, weilRep_schr ha g, fun S hS =>
    intertwiner_unique ha (weilRep_schr ha g) hS⟩

/-- **Theorem 3.2(ii)** (Shale-Weil). Let `h ≠ 0`. There is one and only one homomorphism `ω` from
the metaplectic group to the unitary group of `L²(ℝ)` with `ω(g) ρ_h(u) = ρ_h(g·u) ω(g)` for all
`g` and all `u` in `H₃(ℝ)`, where `g` acts on `H₃(ℝ)` through its matrix, and it is strongly
continuous. It is `weilRep`. The uniqueness does not assume continuity. -/
theorem shale_weil {h : ℝ} (hh : h ≠ 0) : ∃ ω : Mp →* (L2R ≃ₗᵢ[ℂ] L2R),
    (∀ f, Continuous fun g => ω g f) ∧
      (∀ g u f, ω g (schr (2 * π * h) u f) = schr (2 * π * h) (g.mat • u) (ω g f)) ∧
      ∀ ω' : Mp →* (L2R ≃ₗᵢ[ℂ] L2R), (∀ g u f, ω' g (schr (2 * π * h) u f) =
        schr (2 * π * h) (g.mat • u) (ω' g f)) → ω' = ω := by
  have ha : 2 * π * h ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hh
  exact ⟨weilRep _ ha, continuous_weilRep ha, weilRep_schr ha, fun ω' h' =>
    weil_unique ha h' (weilRep_schr ha)⟩

end TwoApparatuses
