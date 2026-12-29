/-
"Albert 27", Proposition 2.2: automorphism, structure, and similarity groups.

`Aut(J)` is the isotropy group of the unit, `Str(J)° ≅ ℝ_{>0} × Str₀(J)`, and the infinitesimal
groups have the dimensions 52, 78 and 79 for the Albert algebra. The names `F₄` and `E₆₍₋₂₆₎` are
not formalized.
-/
import Albert27.Slice
import Albert27.Tangent
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)

noncomputable section

attribute [local instance] glTop
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The dilations `z ↦ tz`, `t > 0`. -/
def dilation (M : Type*) [AddCommGroup M] [Module ℝ M] : {t : ℝ // 0 < t} →* (M ≃ₗ[ℝ] M) where
  toFun t := LinearEquiv.smulOfNeZero ℝ M t.1 t.2.ne'
  map_one' := LinearEquiv.ext fun z => one_smul ℝ z
  map_mul' s t := LinearEquiv.ext fun z => mul_smul s.1 t.1 z

lemma dilation_apply {M : Type*} [AddCommGroup M] [Module ℝ M] (t : {t : ℝ // 0 < t}) (z : M) :
    dilation M t z = t.1 • z := rfl

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}

lemma dilation_mem (t : {t : ℝ // 0 < t}) : dilation E.J t ∈ strComp E := by
  let γ : ℝ → E.J ≃ₗ[ℝ] E.J := fun s => dilation E.J ⟨Real.exp s, Real.exp_pos s⟩
  have h : γ (Real.log t.1) = dilation E.J t := by
    change dilation E.J _ = _
    congr 1
    exact Subtype.ext (Real.exp_log t.2)
  rw [← h]
  refine curve_mem_idComp (H := simGroup E) (γ := γ) (continuous_gl.2 fun φ z => ?_) ?_
    (fun s => ⟨Real.exp s ^ 3, fun z => norm_smul _ z⟩) _
  · change Continuous fun s => φ (Real.exp s • z)
    simp only [map_smul, smul_eq_mul]
    fun_prop
  · refine LinearEquiv.ext fun z => ?_
    change Real.exp 0 • z = z
    rw [Real.exp_zero, one_smul]

/-- The multiplier `χ(g) = N(g1)` is positive on `Str(J)°`. -/
lemma multiplier_pos [FiniteDimensional ℝ V] {g : E.J ≃ₗ[ℝ] E.J} (hg : g ∈ strComp E) :
    0 < E.norm (g 1) := by
  by_contra h
  have h1 := (isPreconnected_idComp (simGroup E)).intermediate_value hg (idComp _).one_mem
    (continuous_norm_comp (wcont_gl (E := E) 1)).continuousOn
  obtain ⟨k, hk, h0⟩ := h1 ⟨not_lt.1 h, by
    change 0 ≤ E.norm 1
    rw [norm_one]; exact zero_le_one⟩
  exact multiplier_ne (strComp_le hk) h0

/-- Every element of `Str(J)°` is `χ(g)^{1/3}` times an element of `Str₀(J)`. -/
lemma exists_factor [FiniteDimensional ℝ V] {g : E.J ≃ₗ[ℝ] E.J} (hg : g ∈ strComp E) :
    ∃ (t : {t : ℝ // 0 < t}) (h : E.J ≃ₗ[ℝ] E.J), h ∈ str0 E ∧ g = dilation E.J t * h := by
  let c : strComp E → {t : ℝ // 0 < t} := fun k =>
    ⟨E.norm (k.1 1) ^ (-(1 / 3 : ℝ)), Real.rpow_pos_of_pos (multiplier_pos k.2) _⟩
  have hc : ∀ k : strComp E, (c k).1 ^ 3 * E.norm (k.1 1) = 1 := fun k => by
    change (E.norm (k.1 1) ^ (-(1 / 3 : ℝ))) ^ 3 * _ = 1
    have h := multiplier_pos k.2
    rw [← Real.rpow_natCast, ← Real.rpow_mul h.le]
    norm_num
    rw [Real.rpow_neg h.le, Real.rpow_one, inv_mul_cancel₀ h.ne']
  let ψ : strComp E → E.J ≃ₗ[ℝ] E.J := fun k => dilation E.J (c k) * k.1
  have hψ : Continuous ψ := by
    refine continuous_gl.2 fun φ z => ?_
    change Continuous fun k : strComp E => φ ((c k).1 • k.1 z)
    simp only [map_smul, smul_eq_mul]
    refine Continuous.mul ?_ ((continuous_entry φ z).comp continuous_subtype_val)
    exact ((continuous_norm_comp (wcont_gl (E := E) 1)).comp continuous_subtype_val).rpow_const
      fun k => Or.inl (multiplier_pos k.2).ne'
  have : PreconnectedSpace (strComp E) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_idComp (simGroup E))
  have hs : Set.range ψ ⊆ str0 E := by
    refine subset_idComp (isPreconnected_range hψ) ⟨1, ?_⟩ ?_
    · refine LinearEquiv.ext fun z => ?_
      change E.norm (1 : E.J) ^ (-(1 / 3 : ℝ)) • z = z
      rw [norm_one, Real.one_rpow, one_smul]
    · rintro _ ⟨k, rfl⟩ z
      change E.norm ((c k).1 • k.1 z) = _
      rw [norm_smul, multiplier_eq (strComp_le k.2), ← mul_assoc, hc, one_mul]
  refine ⟨(c ⟨g, hg⟩)⁻¹, ψ ⟨g, hg⟩, hs ⟨_, rfl⟩, ?_⟩
  change g = dilation E.J (c ⟨g, hg⟩)⁻¹ * (dilation E.J (c ⟨g, hg⟩) * g)
  rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- The map `(t, g) ↦ tg` from `ℝ_{>0} × Str₀(J)` to `Str(J)°`. -/
def similarityHom (E : EiconalAlgebra ℝ V) : {t : ℝ // 0 < t} × str0 E →* strComp E where
  toFun p := ⟨dilation E.J p.1 * p.2.1, mul_mem (dilation_mem p.1) (str0_le_strComp p.2.2)⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun z => one_smul ℝ z)
  map_mul' p q := Subtype.ext (LinearEquiv.ext fun z => by
    change (p.1.1 * q.1.1) • p.2.1 (q.2.1 z) = p.1.1 • p.2.1 (q.1.1 • q.2.1 z)
    rw [map_smul, smul_smul])

lemma similarityHom_apply (p : {t : ℝ // 0 < t} × str0 E) (z : E.J) :
    (similarityHom E p).1 z = p.1.1 • p.2.1 z := rfl

/-- `Str(J)° ≅ ℝ_{>0} × Str₀(J)`. -/
def similarityEquiv [FiniteDimensional ℝ V] (E : EiconalAlgebra ℝ V) :
    {t : ℝ // 0 < t} × str0 E ≃* strComp E :=
  MulEquiv.ofBijective (similarityHom E) ⟨fun p q h => by
      have h1 : ∀ z, p.1.1 • p.2.1 z = q.1.1 • q.2.1 z := fun z =>
        congrArg (fun k : strComp E => k.1 z) h
      have h2 : p.1.1 ^ 3 = q.1.1 ^ 3 := by
        have := congrArg E.norm (h1 1)
        rwa [norm_smul, norm_smul, str0_le p.2.2, str0_le q.2.2, norm_one, mul_one, mul_one] at this
      have h3 : p.1.1 = q.1.1 := (pow_left_inj₀ p.1.2.le q.1.2.le three_ne_zero).1 h2
      refine Prod.ext (Subtype.ext h3) (Subtype.ext (LinearEquiv.ext fun z => ?_))
      have h4 := h1 z
      rw [h3] at h4
      exact smul_right_injective _ q.1.2.ne' h4,
    fun g => by
      obtain ⟨t, h, hh, hg⟩ := exists_factor g.2
      exact ⟨(t, ⟨h, hh⟩), Subtype.ext hg.symm⟩⟩

lemma similarityEquiv_apply [FiniteDimensional ℝ V] (p : {t : ℝ // 0 < t} × str0 E) (z : E.J) :
    (similarityEquiv E p).1 z = p.1.1 • p.2.1 z := rfl

/-! ### The infinitesimal similarity group -/

variable (E) in
/-- The infinitesimal norm similarities: the `X` with `(dN)_z(Xz) = cN(z)` for some `c` and all `z`.
Here `(dN)_z(w) = T(z^#, w)`. -/
def simLie : Submodule ℝ (Module.End ℝ E.J) where
  carrier := {X | ∃ c, ∀ z, E.traceForm (E.sharp z) (X z) = c * E.norm z}
  add_mem' := by
    rintro X Y ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, fun z => by rw [LinearMap.add_apply, map_add, hc, hd, add_mul]⟩
  zero_mem' := ⟨0, fun z => by rw [LinearMap.zero_apply, map_zero, zero_mul]⟩
  smul_mem' a X := by
    rintro ⟨c, hc⟩
    exact ⟨a * c, fun z => by rw [LinearMap.smul_apply, map_smul, hc, smul_eq_mul, mul_assoc]⟩

/-- `T(z^#, z) = 3N(z)`. -/
lemma sharp_self (z : E.J) : E.traceForm (E.sharp z) z = 3 * E.norm z := by
  rw [traceForm_symm, traceForm_eq_tr, mul_sharp, map_smul, tr_apply, J.one_re, smul_eq_mul]
  ring

/-- The map `(X, c) ↦ X + c1` from the infinitesimal isometries and the scalars to the infinitesimal
similarities. -/
def simLieMap (E : EiconalAlgebra ℝ V) : (strz E × ℝ) →ₗ[ℝ] simLie E :=
  LinearMap.codRestrict (simLie E)
    (LinearMap.coprod (strz E).toSubmodule.subtype
      (LinearMap.toSpanSingleton ℝ (Module.End ℝ E.J) 1)) fun p => ⟨3 * p.2, fun z => by
        change E.traceForm _ (p.1.1 z + p.2 • z) = _
        rw [map_add, mem_strz.1 p.1.2, map_smul, sharp_self, smul_eq_mul]
        ring⟩

lemma simLieMap_apply (p : strz E × ℝ) :
    (simLieMap E p : Module.End ℝ E.J) = p.1.1 + p.2 • (1 : Module.End ℝ E.J) := rfl

/-- The infinitesimal similarity group is the sum of the infinitesimal isometry group and the scalar
operators. -/
def simLieEquiv (E : EiconalAlgebra ℝ V) : (strz E × ℝ) ≃ₗ[ℝ] simLie E :=
  LinearEquiv.ofBijective (simLieMap E) ⟨by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro p hp
      have h : p.1.1 + p.2 • (1 : Module.End ℝ E.J) = 0 := by
        rw [← simLieMap_apply, hp]; rfl
      have h1 : p.2 = 0 := by
        have h2 := mem_strz.1 p.1.2 1
        rw [eq_neg_of_add_eq_zero_left h, LinearMap.neg_apply, LinearMap.smul_apply,
          Module.End.one_apply, map_neg, map_smul, sharp_self, norm_one, smul_eq_mul] at h2
        linarith
      rw [h1, zero_smul, add_zero] at h
      exact Prod.ext (Subtype.ext h) h1, by
      rintro ⟨X, c, hc⟩
      refine ⟨(⟨X - (c / 3) • 1, mem_strz.2 fun z => ?_⟩, c / 3), Subtype.ext ?_⟩
      · rw [LinearMap.sub_apply, map_sub, hc, LinearMap.smul_apply, Module.End.one_apply, map_smul,
          sharp_self, smul_eq_mul]
        ring
      · rw [simLieMap_apply]; exact sub_add_cancel _ _⟩

lemma finrank_simLie (hE : IsCarrier E) : finrank ℝ (simLie E) = finrank ℝ (strz E) + 1 := by
  have := hE.finite
  rw [← (simLieEquiv E).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- **Proposition 2.2 (Automorphism, structure, and similarity groups).** For the unitization `J` of
a carrier: `Aut(J)` is the isotropy group of the unit in the group of all norm isometries, the
isotropy group of the unit in `Str₀(J)` is `Aut(J) ∩ Str₀(J)`, and `(t, g) ↦ tg` is an isomorphism
`ℝ_{>0} × Str₀(J) ≅ Str(J)°`, with multiplier `t³`. For `dim J = 27` the Lie algebras of `Aut(J)`,
of the norm isometries and of the norm similarities have the dimensions 52, 78 and 79.

The Lie algebras are given by their equations: `Der(J)`, `{X : (dN)_z(Xz) = 0}` and
`{X : (dN)_z(Xz) = cN(z)}`. The identification with the Lie groups `F₄` and `E₆₍₋₂₆₎` is not
formalized. That `Aut(J)` lies in `Str₀(J)` for `dim J = 27` is in `AutConnected.lean`. -/
theorem groups (hE : IsCarrier E) [FiniteDimensional ℝ V] :
    (∀ g : E.J ≃ₗ[ℝ] E.J, g ∈ JAut E ↔ g ∈ normGroup E ∧ g 1 = 1) ∧
    MulAction.stabilizer (str0 E) (1 : E.J) = (JAut E).subgroupOf (str0 E) ∧
    (∃ Φ : {t : ℝ // 0 < t} × str0 E ≃* strComp E, ∀ p z,
      (Φ p).1 z = p.1.1 • p.2.1 z ∧ E.norm ((Φ p).1 z) = p.1.1 ^ 3 * E.norm z) ∧
    (finrank ℝ V = 26 → finrank ℝ E.kerDefect = 52 ∧ finrank ℝ (strz E) = 78 ∧
      finrank ℝ (simLie E) = 79) := by
  refine ⟨fun g => hE.fix_one_iff.symm, hE.isotropy_eq, ⟨similarityEquiv E, fun p z =>
    ⟨rfl, ?_⟩⟩, fun hn => ?_⟩
  · rw [similarityEquiv_apply, norm_smul, str0_le p.2.2]
  · obtain ⟨h1, h2, -, -, -, h3⟩ := Env.finrank_eq hE
    have h4 := finrank_simLie hE
    have h5 := h3 hn
    refine ⟨by omega, by omega, by omega⟩

end

end Albert27
