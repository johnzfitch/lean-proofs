/-
"Beyond the Communication Map", Proposition 4.4: `Aut(J)°` acts transitively on the primitive
idempotents of a simple Euclidean Jordan algebra `J`.

The proof of the proposition in the paper integrates over the orbit of a primitive idempotent. The
proof of the Beta law in this library does not need the orbit, so the transitivity can be read off
the law. For primitive idempotents `c`, `c'` the number `⟨c, k c'⟩` has a law with a positive
density on `(0, 1)`, so its supremum over `k` is at least `1`. The group is compact, so
`⟨c, k c'⟩ ≥ 1` for some `k`, and then `|c - k c'|² = 2 - 2⟨c, k c'⟩ ≤ 0`.
-/
import CommunicationTransport.SimpleNull

namespace CommunicationTransport

open Finset MeasureTheory ProbabilityTheory Jordan

/-- `Beta(α, β)` gives a positive mass to every interval `(t, 1)` with `t < 1`. -/
lemma betaMeasure_Ioo_pos {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : t < 1) :
    0 < betaMeasure α β (Set.Ioo t 1) := by
  refine lt_of_lt_of_le ?_ (measure_mono (Set.Ioo_subset_Ioo_left (le_max_left t 0)))
  rw [betaMeasure, withDensity_apply _ measurableSet_Ioo]
  refine (setLIntegral_pos_iff (measurable_betaPDFReal α β).ennreal_ofReal).2 ?_
  have h1 : (Function.support fun x => ENNReal.ofReal (betaPDFReal α β x)) ∩
      Set.Ioo (max t 0) 1 = Set.Ioo (max t 0) 1 := by
    refine Set.inter_eq_right.2 fun x hx => ?_
    have h2 := betaPDFReal_pos ((le_max_right t 0).trans_lt hx.1) hx.2 hα hβ
    exact (ENNReal.ofReal_pos.2 h2).ne'
  rw [h1, Real.volume_Ioo, ENNReal.ofReal_pos]
  exact sub_pos.2 (max_lt ht one_pos)

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J] [IsScalarTower ℝ J J] [SMulCommClass ℝ J J]
  [IsCommJordan J] [FiniteDimensional ℝ J] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {tr : J →ₗ[ℝ] ℝ} {b : Module.Basis κ ℝ J}

/-- **`Aut(J)°` acts transitively on the primitive idempotents** of a simple Euclidean Jordan
algebra `J`. The paper uses it in the proof of the Beta law of Proposition 4.4. -/
theorem component_transitive (htr : ∀ x y z, tr (x * y * z) = tr (x * (y * z)))
    (hpos : ∀ x, x ≠ 0 → 0 < tr (x * x)) (hone : ∀ c : J, IsPrimIdem c → tr c = 1)
    (hsimple : ∀ I : Submodule ℝ J, (∀ x, ∀ y ∈ I, x * y ∈ I) → I = ⊥ ∨ I = ⊤)
    (hb : IsOrthonormalBasis tr b) {c c' : J} (hc : IsPrimIdem c) (hc' : IsPrimIdem c') :
    ∃ k : AutComponent tr b, act k c = c' := by
  suffices h : ∃ k : AutComponent tr b, act k c' = c by
    obtain ⟨k, hk⟩ := h
    refine ⟨k⁻¹, ?_⟩
    change autRep tr b (k.1)⁻¹ c = c'
    rw [← hk, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  by_cases hr : c = 1
  · -- in rank one the unit is the only primitive idempotent
    refine ⟨1, ?_⟩
    have h1 : act (1 : AutComponent tr b) c' = c' := by simp [act]
    subst hr
    rw [h1]
    rcases hc.2.2 c' (1 - c') hc'.1 (by rw [mul_sub, sub_mul, sub_mul, hc'.1]; simp)
      (by rw [mul_sub, hc'.1, mul_one, sub_self]) (by abel) with h | h
    · exact absurd h hc'.2.1
    · exact (sub_eq_zero.1 h).symm
  have : CompactSpace (AutComponent tr b) := compactSpace_autComponent hb hpos
  let : MeasurableSpace (AutComponent tr b) := borel _
  have : BorelSpace (AutComponent tr b) := ⟨rfl⟩
  let μ : Measure (AutComponent tr b) := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  obtain ⟨a, ha, ha2, -⟩ := exists_peirce_constant htr hpos hone hsimple
  have hlaw := beta_law_simple (μ := μ) htr hpos hone hsimple hb hc hc' hr ha2
  have hcont : Continuous fun k : AutComponent tr b => tr (c * act k c') :=
    (continuous_autRep c c').comp (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨k, -, hk⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  have h1 : 1 ≤ tr (c * act k c') := by
    by_contra! hlt
    have h2 : (1 : ℝ) < tr 1 := by
      have h4 := hpos (1 - c) (sub_ne_zero.2 (Ne.symm hr))
      have h5 : (1 - c) * (1 - c) = 1 - c := by rw [mul_sub, sub_mul, sub_mul, hc.1]; simp
      rw [h5, map_sub, hone c hc] at h4
      linarith
    have h3 := betaMeasure_Ioo_pos (α := (a : ℝ) / 2) (β := a * (tr 1 - 1) / 2) (by positivity)
      (div_pos (mul_pos (by exact_mod_cast ha) (sub_pos.2 h2)) two_pos) hlt
    rw [← hlaw, Measure.map_apply hcont.measurable measurableSet_Ioo] at h3
    refine h3.ne' (measure_mono_null (fun k' hk' => ?_) measure_empty)
    exact absurd (hk (Set.mem_univ k')) (not_le.2 hk'.1)
  refine ⟨k, ?_⟩
  by_contra hne
  have h2 := hpos (c - act k c') (sub_ne_zero.2 (Ne.symm hne))
  have h3 : tr (act k c' * act k c') = 1 := by
    have h4 : act k c' * act k c' = act k c' := by
      rw [← (isAut_autRep k.1).2, hc'.1]
    rw [h4, ← hone c' hc']
    exact k.1.2.2 c'
  have h5 : (c - act k c') * (c - act k c') =
      c * c - (2 : ℝ) • (c * act k c') + act k c' * act k c' := by
    rw [sub_mul, mul_sub, mul_sub, mul_comm (act k c') c]; module
  rw [h5, map_add, map_sub, map_smul, h3, hc.1, hone c hc, smul_eq_mul] at h2
  linarith

end CommunicationTransport
