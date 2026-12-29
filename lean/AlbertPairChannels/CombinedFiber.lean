/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Corollary 6.36: the invariants of a pair and the compact factor together do not see two directions.

The orbit part of the statement is proved for the group: the pairs `(q', K')` in the `F₄`-orbit of
`(q, K)` with the same compact factor are the pairs `(g q, g K)` with `g` in the centralizer of
`𝒰(q, K)`, and they correspond to the cosets of the stabilizer in this centralizer. The dimension
is proved for the differentials: at a generic pair with independent pair words the common kernel of
the ten differentials and of the derivative of `𝒰` has the dimension `dim z(𝒰) - 8`, which is at
least two, with equality exactly at the strongly regular pairs. The paper uses that the ten words
separate the orbits of the generic pairs. This is proved in `OrbitSeparation.lean` and is not
needed here.
-/
import AlbertPairChannels.StrongCentralizer
import AlbertPairChannels.Triples

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J

variable {q K : J}

/-! ### The fiber in the group -/

/-- **Corollary 6.36**, the fiber: a pair in the orbit of `(q, K)` has the same compact factor
exactly if it is `(g q, g K)` for an automorphism `g` that commutes with `𝒰(q, K)`. Two pairs lie
in the same orbit exactly if every function that is invariant under the diagonal action takes the
same value at them. -/
theorem combined_fiber (p : J × J) :
    ((∃ g : F4, p = (g q, g K)) ∧ Uc p.1 p.2 = Uc q K) ↔
      ∃ g ∈ Subgroup.centralizer {Uc q K}, p = (g q, g K) := by
  constructor
  · rintro ⟨⟨g, rfl⟩, h⟩
    refine ⟨g, Subgroup.mem_centralizer_singleton_iff.2 ?_, rfl⟩
    have h1 : g * Uc q K * g⁻¹ = Uc q K := (Uc_map g q K).symm.trans h
    exact (mul_inv_eq_iff_eq_mul.1 h1)
  · rintro ⟨g, hg, rfl⟩
    refine ⟨⟨g, rfl⟩, ?_⟩
    have h1 := Subgroup.mem_centralizer_singleton_iff.1 hg
    change Uc (g q) (g K) = _
    rw [Uc_map, h1, mul_inv_cancel_right]

/-- Two pairs lie in the same orbit exactly if all invariant functions agree on them. -/
theorem same_orbit_iff (p p' : J × J) : (∃ g : F4, p' = (g p.1, g p.2)) ↔
    ∀ f : J × J → ℝ, (∀ (g : F4) (x : J × J), f (g x.1, g x.2) = f x) → f p' = f p := by
  classical
  constructor
  · rintro ⟨g, rfl⟩ f hf
    exact hf g p
  · intro h
    have h1 := h (fun x => if ∃ g : F4, x = (g p.1, g p.2) then 1 else 0) fun g x => by
      have e : (∃ h : F4, (g x.1, g x.2) = (h p.1, h p.2)) ↔ ∃ h : F4, x = (h p.1, h p.2) := by
        constructor
        · rintro ⟨h, hh⟩
          have h1 : g x.1 = h p.1 := congrArg Prod.fst hh
          have h2 : g x.2 = h p.2 := congrArg Prod.snd hh
          refine ⟨g⁻¹ * h, Prod.ext ?_ ?_⟩
          · simp only [F4.mul_apply]; rw [← h1, F4.inv_apply]
          · simp only [F4.mul_apply]; rw [← h2, F4.inv_apply]
        · rintro ⟨h, rfl⟩
          exact ⟨g * h, rfl⟩
      simp only [e]
    by_contra h2
    have h3 : ∃ g : F4, p = (g p.1, g p.2) := ⟨1, rfl⟩
    simp only [ite_eq_right h2, ite_eq_left h3] at h1
    exact zero_ne_one h1

/-- **Corollary 6.36**: the fiber through `(q, K)` is the coset space `Z(𝒰)/H` of the stabilizer
`H` of the pair in the centralizer of `𝒰(q, K)`; the coset of `g` corresponds to `(g q, g K)`. -/
noncomputable def fiberEquiv (q K : J) : Subgroup.centralizer {Uc q K} ⧸
    (stabPair q K).subgroupOf (Subgroup.centralizer {Uc q K}) ≃
      {p : J × J // (∃ g : F4, p = (g q, g K)) ∧ Uc p.1 p.2 = Uc q K} :=
  Equiv.ofBijective (fun c => Quotient.liftOn' c
    (fun g => ⟨(g.1 q, g.1 K), (combined_fiber _).2 ⟨g.1, g.2, rfl⟩⟩)
    fun g h hgh => Subtype.ext (by
      have h1 : g⁻¹ * h ∈ (stabPair q K).subgroupOf _ := QuotientGroup.leftRel_apply.1 hgh
      have h2 : g.1⁻¹ * h.1 ∈ stabPair q K := h1
      have h3 : ∀ x, (g.1⁻¹ * h.1) x = x → g.1 x = h.1 x := fun x hx => by
        have h4 := congrArg g.1 hx
        rw [F4.mul_apply, F4.apply_inv] at h4
        exact h4.symm
      exact Prod.ext (h3 q h2.1) (h3 K h2.2))) (by
    constructor
    · rintro ⟨g⟩ ⟨h⟩ hgh
      refine QuotientGroup.eq.2 ?_
      have h1 : (g.1 q, g.1 K) = (h.1 q, h.1 K) := congrArg Subtype.val hgh
      have h2 : g.1 q = h.1 q := congrArg Prod.fst h1
      have h3 : g.1 K = h.1 K := congrArg Prod.snd h1
      change g.1⁻¹ * h.1 ∈ stabPair q K
      refine ⟨?_, ?_⟩
      · rw [F4.mul_apply, ← h2, F4.inv_apply]
      · rw [F4.mul_apply, ← h3, F4.inv_apply]
    · rintro ⟨p, hp⟩
      obtain ⟨g, hg, rfl⟩ := (combined_fiber p).1 hp
      exact ⟨QuotientGroup.mk ⟨g, hg⟩, rfl⟩)

/-! ### The common kernel of the differentials -/

/-- The derivative of the compact factor in the direction `(D q, D K)` of the orbit is the
commutator of `D` with `𝒰(q, K)`. -/
lemma fderiv_Uc_orbit {x : J × J} (hx : x ∈ Om ×ˢ Om) (D : DerJ) :
    fderiv ℝ (fun p : J × J => F4.toCLM (Uc p.1 p.2)) x (orb2 x D) =
      toC D.1 * F4.toCLM (Uc x.1 x.2) - F4.toCLM (Uc x.1 x.2) * toC D.1 := by
  have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (toC D.1) (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, mul_one] at h1
  let Φ : (J →L[ℝ] J) →L[ℝ] J × J :=
    (ContinuousLinearMap.apply ℝ J x.1).prod (ContinuousLinearMap.apply ℝ J x.2)
  have h2 : HasDerivAt (fun t : ℝ => Φ (NormedSpace.exp (t • toC D.1))) (orb2 x D) 0 :=
    Φ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h0 : Φ (NormedSpace.exp ((0 : ℝ) • toC D.1)) = x := by
    rw [zero_smul, NormedSpace.exp_zero]; rfl
  have h3 : HasDerivAt (fun t : ℝ => (fun p : J × J => F4.toCLM (Uc p.1 p.2))
      (Φ (NormedSpace.exp (t • toC D.1))))
      (fderiv ℝ (fun p : J × J => F4.toCLM (Uc p.1 p.2)) x (orb2 x D)) 0 := by
    have h4 := (Uc_analytic x hx).differentiableAt.hasFDerivAt
    have h5 : HasFDerivAt (fun p : J × J => F4.toCLM (Uc p.1 p.2))
        (fderiv ℝ (fun p : J × J => F4.toCLM (Uc p.1 p.2)) x)
        (Φ (NormedSpace.exp ((0 : ℝ) • toC D.1))) := by rw [h0]; exact h4
    exact h5.comp_hasDerivAt (0 : ℝ) h2
  -- the relation `𝒰(g q, g K) g = g 𝒰(q, K)` along `g = exp(t D)`
  have h4 : (fun t : ℝ => (fun p : J × J => F4.toCLM (Uc p.1 p.2))
      (Φ (NormedSpace.exp (t • toC D.1))) * NormedSpace.exp (t • toC D.1)) =
      fun t : ℝ => NormedSpace.exp (t • toC D.1) * F4.toCLM (Uc x.1 x.2) := by
    funext t
    obtain ⟨g, hg⟩ := exp_mem_F4 (derC.smul_mem t (toC_mem_derC.2 D.2))
    rw [← hg]
    change F4.toCLM (Uc (g x.1) (g x.2)) * F4.toCLM g = F4.toCLM g * F4.toCLM (Uc x.1 x.2)
    rw [Uc_map]
    refine ContinuousLinearMap.ext fun y => ?_
    change (g * Uc x.1 x.2 * g⁻¹) (g y) = g (Uc x.1 x.2 y)
    rw [F4.mul_apply, F4.inv_apply, F4.mul_apply]
  have h5 := (h3.mul h1).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq h4.symm)
  have h6 := h5.unique (h1.mul_const (F4.toCLM (Uc x.1 x.2)))
  simp only [zero_smul, NormedSpace.exp_zero, mul_one] at h6
  exact eq_sub_of_add_eq h6

/-- The derivative of the compact factor vanishes in the direction `(D q, D K)` exactly if `D` lies
in the centralizer of `𝒰(q, K)`. -/
lemma fderiv_Uc_orbit_eq_zero {x : J × J} (hx : x ∈ Om ×ˢ Om) (D : DerJ) :
    fderiv ℝ (fun p : J × J => F4.toCLM (Uc p.1 p.2)) x (orb2 x D) = 0 ↔
      D ∈ zDer (Uc x.1 x.2) := by
  rw [fderiv_Uc_orbit hx, sub_eq_zero, mem_zDer]
  constructor
  · intro h
    refine Subtype.ext (LinearMap.ext fun y => ?_)
    rw [AdJ_apply]
    have h1 := congrArg (fun T : J →L[ℝ] J => T ((Uc x.1 x.2)⁻¹ y)) h
    change (D : Module.End ℝ J) (Uc x.1 x.2 ((Uc x.1 x.2)⁻¹ y)) =
      Uc x.1 x.2 ((D : Module.End ℝ J) ((Uc x.1 x.2)⁻¹ y)) at h1
    rw [F4.apply_inv] at h1
    exact h1.symm
  · intro h
    refine ContinuousLinearMap.ext fun y => ?_
    change (D : Module.End ℝ J) (Uc x.1 x.2 y) = Uc x.1 x.2 ((D : Module.End ℝ J) y)
    have h1 := congrArg (fun D : DerJ => (D : Module.End ℝ J) (Uc x.1 x.2 y)) h
    simp only [AdJ_apply, F4.inv_apply] at h1
    exact h1.symm

/-- **Corollary 6.36**, the dimension: let `x = (q, K)` be a generic pair of `Ω × Ω` at which the
ten pair words have independent differentials (an open dense set of full measure). The directions in
which the ten words and the compact factor are constant to first order are the directions
`(D q, D K)` with `D` in the centralizer of `𝒰(q, K)`. They form a space of dimension
`dim z(𝒰) - 8 ≥ 2`, and the dimension is two exactly if the compact factor is strongly regular. So
the differential of the combined observable has rank at most `52`, with equality in this case. -/
theorem combined_kernel {x : J × J} (hx : x ∈ Om ×ˢ Om) (h1 : IsGeneric x.1 x.2)
    (h2 : LinearIndependent ℝ (dPair x)) {N : Submodule ℝ (J × J)}
    (hN : N = (⨅ i, LinearMap.ker (dPair x i).toLinearMap) ⊓
      LinearMap.ker (fderiv ℝ (fun p : J × J => F4.toCLM (Uc p.1 p.2)) x).toLinearMap) :
    N = (zDer (Uc x.1 x.2)).map (orb2 x) ∧
    Module.finrank ℝ N + 8 = Module.finrank ℝ (zDer (Uc x.1 x.2)) ∧ 2 ≤ Module.finrank ℝ N ∧
    (Module.finrank ℝ N = 2 ↔ StronglyRegular x.1 x.2) := by
  have h3 : N = (zDer (Uc x.1 x.2)).map (orb2 x) := by
    rw [hN, (pair_words_coordinates h1 h2).1]
    ext v
    constructor
    · rintro ⟨⟨D, rfl⟩, hD⟩
      exact ⟨D, (fderiv_Uc_orbit_eq_zero hx D).1 hD, rfl⟩
    · rintro ⟨D, hD, rfl⟩
      exact ⟨⟨D, rfl⟩, (fderiv_Uc_orbit_eq_zero hx D).2 hD⟩
  have h4 : LinearMap.ker (orb2 x) = stabDer x.1 x.2 := by
    ext D
    exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩
  have h5 : stabDer x.1 x.2 ≤ zDer (Uc x.1 x.2) := fun D hD => by
    rw [← h4] at hD
    rw [← fderiv_Uc_orbit_eq_zero hx, show orb2 x D = 0 from hD, map_zero]
  have h6 := ((orb2 x).domRestrict (zDer (Uc x.1 x.2))).finrank_range_add_finrank_ker
  have h7 : LinearMap.range ((orb2 x).domRestrict (zDer (Uc x.1 x.2))) = N := by
    rw [h3, LinearMap.range_domRestrict]
  have h8 : Module.finrank ℝ (LinearMap.ker ((orb2 x).domRestrict (zDer (Uc x.1 x.2)))) = 8 := by
    rw [LinearMap.ker_domRestrict, h4, ← (generic_pair_dims h1).1]
    exact (Submodule.comapSubtypeEquivOfLe h5).finrank_eq
  rw [h7, h8] at h6
  have h9 := ten_le_finrank_zDer hx.1 hx.2
  have h10 := stronglyRegular_iff_ten hx.1 hx.2
  refine ⟨h3, h6, by omega, ?_⟩
  rw [h10]
  omega

end AlbertPairChannels
