/-
Propositions 5.7 and 6.3 and Lemma A.2 of "Exactly Three Channels Generate F₄-Equivariant Pair
Transport": the three Peirce views of a Jordan frame, the shared-square lane, and the edge
convention.

A Jordan frame `e` of the Albert algebra is arbitrary here; the fixed diagonal frame is `E`. The
`a`-th view is `S_a = J_{1/2}(e_a)`, written `Jh (e a)`, and `peirceHalf (e a)` is the projection
`Π^{1/2}_a` onto it. The indices are `0, 1, 2`, counted modulo three, and the edge `k` is the one
opposite the vertex `k`, so it joins `k + 1` and `k + 2`; its projection is
`peirceHalf (e (k + 1)) ∘ peirceHalf (e (k + 2))`.

Every frame is carried to the diagonal frame by an automorphism `g`, and in the coordinates of
`g x` each projection keeps or kills whole entries. That reduces each statement to one entry at a
time, as in the paper.
-/
import AlbertEdgeTransport.Defect
import AlbertPairChannels.Face
import AlbertPairChannels.ConeExp
import AlbertPairChannels.Derivations

namespace AlbertEdgeTransport

open AlbertPairChannels
open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset AlbertPairChannels.J
open scoped RealInnerProductSpace

/-! ### Coordinates along a frame -/

section coordinates

variable {e : Fin 3 → J} {g : F4} (hg : ∀ i, g (e i) = E i)
include hg

lemma dg_half (a : Fin 3) (x : J) (k : Fin 3) : (g (peirceHalf (e a) x)).dg k = 0 := by
  rw [← peirceHalf_map, hg, dg_peirceHalf_E]

lemma en_half (a : Fin 3) (x : J) (k : Fin 3) :
    (g (peirceHalf (e a) x)).en k = if k = a then 0 else (g x).en k := by
  rw [← peirceHalf_map, hg, en_peirceHalf_E]

lemma map_peirce1 (a : Fin 3) (x : J) : g (peirce1 (e a) x) = (g x).dg a • E a := by
  rw [← peirce1_map, hg, peirce1_E]

lemma mem_Jh_iff (a : Fin 3) (x : J) : x ∈ Jh (e a) ↔ (∀ k, (g x).dg k = 0) ∧ (g x).en a = 0 := by
  rw [← mem_Jh_map g, hg, mem_Jh]
  constructor
  · intro h
    have h1 := fun k => congrArg (fun x => J.dg x k) h
    have h2 := congrArg (fun x => J.en x a) h
    simp only [dg_E_mul, J.dg_smul] at h1
    simp only [en_E_mul, ite_true, J.en_smul] at h2
    refine ⟨fun k => ?_, ?_⟩
    · have := h1 k
      split_ifs at this <;> linarith
    · exact (smul_eq_zero.mp h2.symm).resolve_left (by norm_num)
  · rintro ⟨h1, h2⟩
    refine J.ext (fun k => ?_) fun k => ?_
    · rw [dg_E_mul, J.dg_smul, h1, mul_zero, ite_self]
    · rw [en_E_mul, J.en_smul]
      split_ifs with h
      · rw [h, h2, smul_zero]
      · rfl

lemma mem_Eoff_iff (x : J) : x ∈ Eoff e ↔ ∀ k, (g x).dg k = 0 := by
  rw [mem_Eoff]
  refine forall_congr' fun a => ?_
  constructor
  · intro h
    have h1 := map_peirce1 hg a x
    rw [h, F4.map_zero] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_right (E_ne_zero a)
  · intro h
    refine F4.injective g ?_
    rw [map_peirce1 hg, h, zero_smul, F4.map_zero]

end coordinates

lemma half_mem {p : J} (hp : p * p = p) (x : J) : peirceHalf p x ∈ Jh p :=
  mem_Jh.mpr (peirce_spectral hp x).2.2.1

lemma half_of_mem {p x : J} (hp : p * p = p) (hx : x ∈ Jh p) : peirceHalf p x = x :=
  (peirce_of_half hp (mem_Jh.mp hx)).2.1

/-! ### The two interfaces of Definition 5.1 -/

section views

variable {e : Fin 3 → J} (he : IsFrame e)

/-- The projection `Π^{1/2}_a : J → S_a` onto the `a`-th Peirce view. -/
noncomputable def viewProj (a : Fin 3) : J →ₗ[ℝ] Jh (e a) :=
  (peirceHalf (e a)).codRestrict (Jh (e a)) (half_mem (he.idem a))

@[simp] lemma coe_viewProj (a : Fin 3) (x : J) : (viewProj he a x : J) = peirceHalf (e a) x := rfl

/-- The projection `π_Eoff : J → Eoff`, `x ↦ x - Σ_a (Peirce-one part of x at e_a)`. -/
noncomputable def offProj : J →ₗ[ℝ] Eoff e :=
  (LinearMap.id - ∑ a, peirce1 (e a)).codRestrict (Eoff e) fun x => by
    obtain ⟨g, hg⟩ := frame_conj he
    rw [mem_Eoff_iff hg]
    intro k
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply, F4.map_sub,
      F4.map_sum, map_peirce1 hg, J.dg_sub, dg_sum, J.dg_smul, dg_E]
    simp

lemma coe_offProj (x : J) : (offProj he x : J) = x - ∑ a, peirce1 (e a) x := by
  simp [offProj]

/-- **Definition 5.1**, the reference Peirce interface: `D = S_a` and `d = Π^{1/2}_a`; the right
inverse is the inclusion of `S_a`. -/
noncomputable def peirceInterface (a : Fin 3) : DefectInterface ℝ J (Jh (e a)) where
  d := viewProj he a
  Q := (Jh (e a)).subtype
  dQ := LinearMap.ext fun x => Subtype.ext (half_of_mem (he.idem a) x.2)

/-- **Definition 5.1**, the strict interface: `D = Eoff` and `d = π_Eoff`; the right inverse is the
inclusion of `Eoff`. -/
noncomputable def strictInterface : DefectInterface ℝ J (Eoff e) where
  d := offProj he
  Q := (Eoff e).subtype
  dQ := LinearMap.ext fun x => Subtype.ext (by
    simp [coe_offProj, mem_Eoff.mp x.2])

/-! ### Proposition 5.7 -/

include he in
lemma Jh_le_Eoff (a b : Fin 3) (x : Jh (e a)) : peirceHalf (e b) (x : J) ∈ Eoff e := by
  obtain ⟨g, hg⟩ := frame_conj he
  rw [mem_Eoff_iff hg]
  exact dg_half hg b _

/-- The map `Ψ r = (π_1 r, π_2 r, π_3 r)` of Proposition 5.7. -/
noncomputable def Psi : Eoff e →ₗ[ℝ] ∀ a, Jh (e a) :=
  LinearMap.pi fun a => viewProj he a ∘ₗ (Eoff e).subtype

/-- The mismatch map `Δ_P` of Proposition 5.7: on the edge joining `a` and `a + 1` it compares the
copy in the view `a` with the copy in the view `a + 1`. The edge component of `s_a` is
`peirceHalf (e (a + 1)) s_a`. In the paper's edge coordinates the three terms are `x₁₂ - y₁₂`,
`y₂₃ - z₂₃` and `z₃₁ - x₃₁`. -/
noncomputable def mismatch : (∀ a, Jh (e a)) →ₗ[ℝ] Eoff e :=
  ∑ a, (((peirceHalf (e (a + 1)) ∘ₗ (Jh (e a)).subtype).codRestrict (Eoff e)
      (Jh_le_Eoff he a (a + 1))) ∘ₗ LinearMap.proj a -
    ((peirceHalf (e a) ∘ₗ (Jh (e (a + 1))).subtype).codRestrict (Eoff e)
      (Jh_le_Eoff he (a + 1) a)) ∘ₗ LinearMap.proj (a + 1))

lemma coe_mismatch (s : ∀ a, Jh (e a)) : (mismatch he s : J) =
    ∑ a, (peirceHalf (e (a + 1)) (s a : J) - peirceHalf (e a) (s (a + 1) : J)) := by
  rw [mismatch, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]
  rfl

include he in
lemma finrank_Eoff : Module.finrank ℝ (Eoff e) = 24 := by
  obtain ⟨g, hg⟩ := frame_conj he
  let φ : Eoff e ≃ₗ[ℝ] (Fin 3 → Oct) :=
    { toFun := fun x k => (g x).en k
      map_add' := fun x y => funext fun k => by simp [F4.map_add]
      map_smul' := fun r x => funext fun k => by simp
      invFun := fun o => ⟨g⁻¹ (J.mk 0 o), (mem_Eoff_iff hg _).mpr fun k => by simp⟩
      left_inv := fun x => Subtype.ext (F4.injective g (J.ext (fun k => by
        simp [(mem_Eoff_iff hg _).mp x.2 k]) fun k => by simp))
      right_inv := fun o => funext fun k => by simp }
  rw [φ.finrank_eq, Module.finrank_pi_fintype]
  simp [finrank_Oct]

lemma mem_ker_viewProj {g : F4} (hg : ∀ i, g (e i) = E i) (a : Fin 3) (x : J) :
    x ∈ LinearMap.ker (viewProj he a) ↔ ∀ k, k ≠ a → (g x).en k = 0 := by
  rw [LinearMap.mem_ker, Subtype.ext_iff, coe_viewProj, Submodule.coe_zero]
  constructor
  · intro h k hk
    have h1 := en_half hg a x k
    rw [h, F4.map_zero, J.en_zero, ite_eq_right hk] at h1
    exact h1.symm
  · intro h
    refine F4.injective g (J.ext (fun k => ?_) fun k => ?_)
    · rw [dg_half hg, F4.map_zero, J.dg_zero]
    · rw [en_half hg, F4.map_zero, J.en_zero]
      split_ifs with hk
      · rfl
      · exact h k hk

lemma mem_ker_offProj {g : F4} (hg : ∀ i, g (e i) = E i) (x : J) :
    x ∈ LinearMap.ker (offProj he) ↔ ∀ k, (g x).en k = 0 := by
  have h1 : ∀ k, (g (offProj he x : J)).en k = (g x).en k := fun k => by
    rw [coe_offProj]
    simp [F4.map_sub, map_peirce1 hg, en_sum]
  rw [LinearMap.mem_ker, Subtype.ext_iff, Submodule.coe_zero]
  constructor
  · intro h k
    rw [← h1, h, F4.map_zero, J.en_zero]
  · intro h
    refine F4.injective g (J.ext (fun k => ?_) fun k => ?_)
    · rw [(mem_Eoff_iff hg _).mp (offProj he x).2, F4.map_zero, J.dg_zero]
    · rw [h1, h, F4.map_zero, J.en_zero]

lemma ker_offProj : LinearMap.ker (offProj he) = Submodule.span ℝ (Set.range e) := by
  obtain ⟨g, hg⟩ := frame_conj he
  ext x
  rw [mem_ker_offProj he hg]
  constructor
  · intro h
    have h1 : x = ∑ i, (g x).dg i • e i := by
      refine F4.injective g ?_
      rw [F4.map_sum]
      simp only [F4.map_smul, hg]
      rw [← diag_eq_sum]
      exact J.ext (fun k => by simp) fun k => by simp [h k]
    rw [h1]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro h k
    induction h using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; rw [hg, en_E]
    | zero => rw [F4.map_zero, J.en_zero]
    | add x y _ _ hx hy => rw [F4.map_add, J.en_add, hx, hy, add_zero]
    | smul r x _ hx => rw [F4.map_smul, J.en_smul, hx, smul_zero]

/-- **Proposition 5.7.** For every Jordan frame `e` the sequence
`0 → Eoff → S_1 ⊕ S_2 ⊕ S_3 → Eoff → 0` with maps `Ψ` and `Δ_P` is exact, with dimensions 24, 48
and 24: `Ψ` is injective, `Δ_P` is onto, and `im Ψ = ker Δ_P`. The kernel of `Π^{1/2}_a` has
dimension 11, the three kernels intersect in the span of the frame, of dimension 3, and
`ker π_Eoff` has dimension 3 (it is that same span). -/
theorem peirce_compatibility :
    (Function.Injective (Psi he) ∧ Function.Surjective (mismatch he) ∧
      LinearMap.range (Psi he) = LinearMap.ker (mismatch he)) ∧
    (Module.finrank ℝ (Eoff e) = 24 ∧ Module.finrank ℝ (∀ a, Jh (e a)) = 48) ∧
    (∀ a, Module.finrank ℝ (LinearMap.ker (viewProj he a)) = 11) ∧
    (⨅ a, LinearMap.ker (viewProj he a) = Submodule.span ℝ (Set.range e) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range e)) = 3) ∧
    LinearMap.ker (offProj he) = Submodule.span ℝ (Set.range e) ∧
      Module.finrank ℝ (LinearMap.ker (offProj he)) = 3 := by
  obtain ⟨g, hg⟩ := frame_conj he
  have hJ := finrank_J
  have h24 := finrank_Eoff he
  have h16 : ∀ a, Module.finrank ℝ (Jh (e a)) = 16 := fun a => (finrank_peirce (he.prim a)).2.2
  have h3 : Module.finrank ℝ (LinearMap.ker (offProj he)) = 3 := by
    have hs : Function.Surjective (offProj he) := (strictInterface he).surjective
    have h1 := LinearMap.finrank_range_add_finrank_ker (offProj he)
    rw [LinearMap.range_eq_top.mpr hs, finrank_top] at h1
    omega
  have enΔ : ∀ (s : ∀ a, Jh (e a)) k, (g (mismatch he s : J)).en k =
      (g (s (k + 1) : J)).en k - (g (s (k + 2) : J)).en k := by
    intro s k
    rw [coe_mismatch, F4.map_sum, en_sum]
    simp only [F4.map_sub, J.en_sub, en_half hg]
    have z : ∀ a, (g (s a : J)).en a = 0 := fun a => ((mem_Jh_iff hg a _).mp (s a).2).2
    fin_cases k <;> simp [Fin.sum_univ_three, z]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨h24, ?_⟩, fun a => ?_, ⟨?_, ?_⟩, ker_offProj he, h3⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro r hr
    refine Subtype.ext (F4.injective g (J.ext (fun k => ?_) fun k => ?_))
    · rw [(mem_Eoff_iff hg _).mp r.2, Submodule.coe_zero, F4.map_zero, J.dg_zero]
    · have h1 : viewProj he (k + 1) r = 0 := congrFun hr (k + 1)
      rw [Submodule.coe_zero, F4.map_zero, J.en_zero]
      exact (mem_ker_viewProj he hg _ _).mp h1 k (by fin_cases k <;> decide)
  · intro w
    refine ⟨fun a => viewProj he a (peirceHalf (e (a + 1)) (w : J)), Subtype.ext
      (F4.injective g (J.ext (fun k => ?_) fun k => ?_))⟩
    · rw [(mem_Eoff_iff hg _).mp w.2, (mem_Eoff_iff hg _).mp (mismatch he _).2]
    · rw [enΔ]
      simp only [coe_viewProj, en_half hg]
      fin_cases k <;> simp
  · ext s
    constructor
    · rintro ⟨r, rfl⟩
      refine LinearMap.mem_ker.mpr (Subtype.ext (F4.injective g (J.ext (fun k => ?_) fun k => ?_)))
      · rw [(mem_Eoff_iff hg _).mp (mismatch he _).2, Submodule.coe_zero, F4.map_zero, J.dg_zero]
      · rw [enΔ, Submodule.coe_zero, F4.map_zero, J.en_zero]
        change (g (peirceHalf (e (k + 1)) (r : J))).en k -
          (g (peirceHalf (e (k + 2)) (r : J))).en k = 0
        rw [en_half hg, en_half hg]
        fin_cases k <;> simp
    · intro h
      have h1 : ∀ k, (g (s (k + 1) : J)).en k = (g (s (k + 2) : J)).en k := fun k => by
        rw [← sub_eq_zero, ← enΔ, LinearMap.mem_ker.mp h, Submodule.coe_zero, F4.map_zero,
          J.en_zero]
      have z : ∀ a, (g (s a : J)).en a = 0 := fun a => ((mem_Jh_iff hg a _).mp (s a).2).2
      refine ⟨⟨g⁻¹ (J.mk 0 fun k => (g (s (k + 1) : J)).en k),
        (mem_Eoff_iff hg _).mpr fun k => by simp⟩, ?_⟩
      funext a
      refine Subtype.ext (F4.injective g (J.ext (fun k => ?_) fun k => ?_))
      · rw [((mem_Jh_iff hg a _).mp (s a).2).1]
        exact dg_half hg a _ k
      · refine (en_half hg a _ k).trans ?_
        change (if k = a then 0 else (g (g⁻¹ (J.mk 0 fun k => (g (s (k + 1) : J)).en k))).en k) = _
        rw [F4.apply_inv, J.en_mk]
        split_ifs with hk
        · rw [hk, z]
        · rcases (show a = k + 1 ∨ a = k + 2 by revert hk; revert a k; decide) with rfl | rfl
          · rfl
          · exact h1 k
  · rw [Module.finrank_pi_fintype]
    simp [h16]
  · have hs : Function.Surjective (viewProj he a) := (peirceInterface he a).surjective
    have h1 := LinearMap.finrank_range_add_finrank_ker (viewProj he a)
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, h16] at h1
    omega
  · rw [← ker_offProj he]
    ext x
    rw [Submodule.mem_iInf, mem_ker_offProj he hg]
    simp only [mem_ker_viewProj he hg]
    refine ⟨fun h k => h (k + 1) k (by revert k; decide), fun h a k _ => h k⟩
  · rw [← ker_offProj he, h3]

end views

/-! ### Proposition 6.3 -/

section lane

lemma nonneg_of_diag {x : J} {g : F4} {d : Fin 3 → ℝ} (h : g x = diag d) (hd : ∀ i, 0 ≤ d i)
    (y : J) : 0 ≤ ⟪x * y, y⟫ := by
  rw [← F4.inner_map g, F4.map_mul, h]
  exact inner_diag_mul_nonneg hd _

/-- `x` is positive semidefinite, `x ⪰ 0`: the multiplication operator `L_x` is. -/
def PosSemi (x : J) : Prop := ∀ y : J, 0 ≤ ⟪x * y, y⟫

lemma posSemi_mul_self (r : J) : PosSemi (r * r) := by
  obtain ⟨g, d, h⟩ := exists_diag (r * r)
  exact nonneg_of_diag h (square_nonneg h)

/-- `x ⪰ 0` means that `x` lies in the closure of the open cone `Ω`. -/
theorem posSemi_iff {x : J} : PosSemi x ↔ x ∈ closure Om := by
  constructor
  · intro h
    have h1 : ∀ t : ℝ, 0 < t → x + t • (1 : J) ∈ Om := fun t ht y hy => by
      rw [add_mul, inner_add_left, smul_mul_assoc, one_mul, real_inner_smul_left]
      have := real_inner_self_pos.mpr hy
      nlinarith [h y, mul_pos ht this]
    have h2 : Filter.Tendsto (fun t : ℝ => x + t • (1 : J)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (x + (0 : ℝ) • (1 : J))) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    rw [zero_smul, add_zero] at h2
    exact mem_closure_of_tendsto h2 (Filter.eventually_iff_exists_mem.mpr
      ⟨_, self_mem_nhdsWithin, fun t ht => h1 t ht⟩)
  · intro h y
    have hc : IsClosed {x : J | 0 ≤ ⟪x * y, y⟫} := by
      have h1 : Continuous fun x : J => ⟪x, y * y⟫ := by fun_prop
      have h2 : ∀ x : J, ⟪x * y, y⟫ = ⟪x, y * y⟫ := fun x => (inner_mul_right x y y).symm
      rw [show {x : J | 0 ≤ ⟪x * y, y⟫} = (fun x : J => ⟪x, y * y⟫) ⁻¹' Set.Ici 0 from
        Set.ext fun x => by rw [Set.mem_ofPred_eq, h2]; rfl]
      exact isClosed_Ici.preimage h1
    refine closure_minimal (fun z hz => ?_) hc h
    by_cases hy : y = 0
    · simp [hy]
    · exact (hz y hy).le

/-- The projection `π_ab` onto the edge `J_ab` opposite the vertex `k`, for `{a, b, k} = {1, 2, 3}`:
`Π^{1/2}_a Π^{1/2}_b`. -/
noncomputable def edgeProj (e : Fin 3 → J) (k : Fin 3) : J →ₗ[ℝ] J :=
  peirceHalf (e (k + 1)) ∘ₗ peirceHalf (e (k + 2))

/-- The edge energy `a_ab = Σ_ℓ ⟨π_ab r_ℓ, π_ab r_ℓ⟩ / 2` of Proposition 6.3, for the edge opposite
the vertex `k`. -/
noncomputable def edgeEnergy {ℓ : Type*} [Fintype ℓ] (e : Fin 3 → J) (r : ℓ → J) (k : Fin 3) : ℝ :=
  ∑ l, ⟪edgeProj e k (r l), edgeProj e k (r l)⟫ / 2

/-- The shared-square lane `ε e + Σ_ℓ r_ℓ ∘ r_ℓ`. -/
noncomputable def lane {ℓ : Type*} [Fintype ℓ] (ε : ℝ) (r : ℓ → J) : J :=
  ε • (1 : J) + ∑ l, r l * r l

variable {e : Fin 3 → J} (he : IsFrame e)

lemma inner_edgeProj {g : F4} (hg : ∀ i, g (e i) = E i) (k : Fin 3) (r : J) :
    ⟪edgeProj e k r, edgeProj e k r⟫ = 2 * inn ((g r).en k) ((g r).en k) := by
  have h1 : ∀ i, (g (edgeProj e k r)).dg i = 0 := fun i => by
    rw [edgeProj, LinearMap.comp_apply, dg_half hg]
  have h2 : ∀ i, (g (edgeProj e k r)).en i = if i = k then (g r).en k else 0 := fun i => by
    rw [edgeProj, LinearMap.comp_apply, en_half hg, en_half hg]
    fin_cases i <;> fin_cases k <;> simp
  rw [← F4.inner_map g, inner_coord]
  simp only [h1, h2, mul_zero, sum_const_zero, zero_add]
  congr 1
  rw [sum_eq_single k (fun i _ hi => by rw [ite_eq_right hi, inn_zero_left]) (by simp),
    ite_eq_left rfl]

lemma inner_frame {g : F4} (hg : ∀ i, g (e i) = E i) (x : J) (i : Fin 3) :
    ⟪x, e i⟫ = (g x).dg i := by
  rw [← F4.inner_map g, hg, inner_coord]
  simp [dg_E, inn_zero_right]

include he in
/-- **Proposition 6.3.** Let `r_ℓ ∈ Eoff` and `q = ε e + Σ_ℓ r_ℓ ∘ r_ℓ`, with edge energies `a_k`
(`k` the vertex opposite the edge) and diagonal `d_i = ⟨q, e_i⟩`. Then
`d_i = ε + a_{i+1} + a_{i+2}`, the sum of `ε` and the energies of the two edges at `i`;
`d_{k+1} + d_{k+2} - d_k = ε + 2 a_k ≥ ε`; and `q ⪰ ε e`. -/
theorem lane_diagonal {ℓ : Type*} [Fintype ℓ] (ε : ℝ) (r : ℓ → J) (hr : ∀ l, r l ∈ Eoff e) :
    (∀ i, ⟪lane ε r, e i⟫ = ε + edgeEnergy e r (i + 1) + edgeEnergy e r (i + 2)) ∧
      (∀ k, ⟪lane ε r, e (k + 1)⟫ + ⟪lane ε r, e (k + 2)⟫ - ⟪lane ε r, e k⟫ =
        ε + 2 * edgeEnergy e r k) ∧
      (∀ k, 0 ≤ edgeEnergy e r k) ∧ PosSemi (lane ε r - ε • (1 : J)) := by
  obtain ⟨g, hg⟩ := frame_conj he
  have h1 : ∀ i, ⟪lane ε r, e i⟫ = ε + edgeEnergy e r (i + 1) + edgeEnergy e r (i + 2) := by
    intro i
    simp only [inner_frame hg, lane, F4.map_add, F4.map_smul, F4.map_one, F4.map_sum,
      F4.map_mul, J.dg_add, J.dg_smul, J.dg_one, dg_sum, J.dg_mul, edgeEnergy, inner_edgeProj hg]
    simp only [(mem_Eoff_iff hg _).mp (hr _), mul_zero, zero_add, sum_add_distrib, mul_one]
    simp only [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), add_assoc]
  refine ⟨h1, fun k => ?_, fun k => ?_, ?_⟩
  · rw [h1, h1, h1]
    have e1 : k + 1 + 1 = k + 2 := by revert k; decide
    have e2 : k + 1 + 2 = k := by revert k; decide
    have e3 : k + 2 + 1 = k := by revert k; decide
    have e4 : k + 2 + 2 = k + 1 := by revert k; decide
    rw [e1, e2, e3, e4]; ring
  · exact sum_nonneg fun l _ => div_nonneg real_inner_self_nonneg two_pos.le
  · intro y
    rw [lane, add_sub_cancel_left, sum_mul, sum_inner]
    exact sum_nonneg fun l _ => posSemi_mul_self (r l) y

include he in
lemma lane_ne (ε : ℝ) {a b c : ℝ} (h : b + c - a < ε) {ℓ : Type*} [Fintype ℓ] (r : ℓ → J)
    (hr : ∀ l, r l ∈ Eoff e) : lane ε r ≠ a • e 0 + b • e 1 + c • e 2 := by
  obtain ⟨g, hg⟩ := frame_conj he
  intro h'
  have h1 := (lane_diagonal he ε r hr).2.1 0
  have h2 := (lane_diagonal he ε r hr).2.2.1 0
  rw [h', inner_frame hg, inner_frame hg, inner_frame hg] at h1
  simp only [F4.map_add, F4.map_smul, hg, J.dg_add, J.dg_smul, dg_E] at h1
  simp at h1
  linarith

include he in
/-- **Proposition 6.3**, the unreachable elements: for `ε ≥ 0` the element `diag(100, 1, 1)` in any
frame is not of the form `ε e + Σ_ℓ r_ℓ ∘ r_ℓ` with `r_ℓ ∈ Eoff`, since `d_2 + d_3 - d_1 = -98`; and
for every `M > ε` the element `diag(M, ε, ε)` is `⪰ ε e` and is not of that form. So the image of
the lane is a proper subset of `{q ⪰ ε e}`. -/
theorem lane_proper {ℓ : Type*} [Fintype ℓ] (ε : ℝ) :
    (0 ≤ ε → ∀ r : ℓ → J, (∀ l, r l ∈ Eoff e) → lane ε r ≠ (100 : ℝ) • e 0 + e 1 + e 2) ∧
      (∀ M, ε < M → PosSemi (M • e 0 + ε • e 1 + ε • e 2 - ε • (1 : J)) ∧
        ∀ r : ℓ → J, (∀ l, r l ∈ Eoff e) → lane ε r ≠ M • e 0 + ε • e 1 + ε • e 2) ∧
      lane ε '' {r : ℓ → J | ∀ l, r l ∈ Eoff e} ⊂ {q | PosSemi (q - ε • (1 : J))} := by
  have hM : ∀ M, ε < M → PosSemi (M • e 0 + ε • e 1 + ε • e 2 - ε • (1 : J)) ∧
      ∀ r : ℓ → J, (∀ l, r l ∈ Eoff e) → lane ε r ≠ M • e 0 + ε • e 1 + ε • e 2 := by
    obtain ⟨g, hg⟩ := frame_conj he
    refine fun M hM => ⟨?_, fun r => lane_ne he ε (by linarith) r⟩
    refine nonneg_of_diag (g := g) (d := ![M - ε, 0, 0]) ?_ ?_
    · refine J.ext (fun k => ?_) fun k => ?_
      · simp only [F4.map_sub, F4.map_add, F4.map_smul, F4.map_one, hg, J.dg_sub, J.dg_add,
          J.dg_smul, dg_E, J.dg_one, dg_diag]
        fin_cases k <;> simp
      · simp [F4.map_sub, F4.map_add, F4.map_one, hg]
    · intro i
      fin_cases i <;> simp [hM.le]
  refine ⟨fun h r hr => ?_, hM, ⟨?_, fun h => ?_⟩⟩
  · have := lane_ne he ε (a := 100) (b := 1) (c := 1) (by linarith) r hr
    rwa [one_smul, one_smul] at this
  · rintro _ ⟨r, hr, rfl⟩
    exact (lane_diagonal he ε r hr).2.2.2
  · obtain ⟨r, hr, h1⟩ := h (hM (ε + 1) (by linarith)).1
    exact (hM (ε + 1) (by linarith)).2 r hr h1

end lane

/-! ### Lemma A.2 -/

section edge

variable {e : Fin 3 → J}

lemma third_index : ∀ i j k l : Fin 3, i ≠ j → k ≠ i → k ≠ j → l ≠ k → l = i ∨ l = j := by
  decide

lemma third_univ : ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j →
    ({i, j, k} : Finset (Fin 3)) = univ := by
  decide

/-- **Lemma A.2**, first display: for a frame `e`, an edge vector `z ∈ J_ij` and the third index
`k`, `[L_z, L_{e k}] = 0`. Here `J_ij = J_{1/2}(e_i) ∩ J_{1/2}(e_j)`. -/
theorem br_third (he : IsFrame e) {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    {z : J} (hi : z ∈ Jh (e i)) (hj : z ∈ Jh (e j)) : br z (e k) = 0 := by
  obtain ⟨g, hg⟩ := frame_conj he
  have h1 : ∀ l, l ≠ k → (g z).en l = 0 := fun l hl => by
    rcases third_index i j k l hij hki hkj hl with rfl | rfl
    · exact ((mem_Jh_iff hg _ _).mp hi).2
    · exact ((mem_Jh_iff hg _ _).mp hj).2
  obtain ⟨g', ⟨d, hd⟩, h2⟩ := exists_block_diag k (h1 (k + 1) (by fin_cases k <;> decide))
    (h1 (k + 2) (by fin_cases k <;> decide))
  obtain ⟨d', hd'⟩ := h2 (Pi.single k 1) (by fin_cases k <;> simp)
  have hc : Commute (L z) (L (e k)) := (commute_iff_frame z (e k)).mpr
    ⟨g' * g, d, d', by rw [F4.mul_apply, hd], by rw [F4.mul_apply, hg]; exact hd'⟩
  rw [br_eq, sub_eq_zero]
  exact hc

/-- **Lemma A.2.** For a frame `e`, an edge vector `z ∈ J_ij` and the third index `k`,
`[L_z, L_{e k}] = 0` and hence `[L_z, L_{e j}] = -[L_z, L_{e i}]`. -/
theorem edge_convention (he : IsFrame e) {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    {z : J} (hi : z ∈ Jh (e i)) (hj : z ∈ Jh (e j)) :
    br z (e k) = 0 ∧ br z (e j) = -br z (e i) := by
  have h := br_third he hij hki hkj hi hj
  refine ⟨h, ?_⟩
  have h1 : br z (e i) + br z (e j) + br z (e k) = br z 1 := by
    rw [← map_add, ← map_add, ← he.sum]
    congr 1
    have : ({i, j, k} : Finset (Fin 3)) = univ := third_univ i j k hij hki hkj
    rw [← this, sum_insert (by simp [hij, hki.symm]), sum_insert (by simp [hkj.symm]),
      sum_singleton, add_assoc]
  have h2 : br z 1 = 0 := by ext x; simp [br_apply]
  rw [h, h2, add_zero] at h1
  exact (neg_eq_of_add_eq_zero_right h1).symm

/-- The derivative predicted by Proposition A.1 (2), `Σ 4 [L_{z_p}, L_{c}]` over the edges
`p = {k + 1, k + 2}`, with the idempotent of the vertex `k + 1` (`s = 1`) or `k + 2` (`s = 2`) of
the edge opposite `k`. -/
noncomputable def edgeDer (e : Fin 3 → J) (z : Fin 3 → J) (s : Fin 3) : Module.End ℝ J :=
  ∑ k, (4 : ℝ) • br (z k) (e (k + s))

/-- **Lemma A.2**, the consequence for Proposition A.1 (2): with `z_k` in the edge opposite `k`,
replacing the idempotent at one end of every edge by the idempotent at the other end negates
`D = Σ 4 [L_z, L_c]`. If `D ≠ 0`, the relative residual of the replaced prediction against `D` is
exactly `2`, in every norm; here `p` is a seminorm that does not vanish at `D`. -/
theorem edge_convention_residual (he : IsFrame e) (z : Fin 3 → J)
    (h1 : ∀ k, z k ∈ Jh (e (k + 1))) (h2 : ∀ k, z k ∈ Jh (e (k + 2))) :
    edgeDer e z 2 = -edgeDer e z 1 ∧
      ∀ p : Seminorm ℝ (Module.End ℝ J), p (edgeDer e z 1) ≠ 0 →
        p (edgeDer e z 1 - edgeDer e z 2) / p (edgeDer e z 1) = 2 := by
  have h : edgeDer e z 2 = -edgeDer e z 1 := by
    rw [edgeDer, edgeDer, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [(edge_convention he (i := k + 1) (j := k + 2) (k := k) (by fin_cases k <;> decide)
      (by fin_cases k <;> decide) (by fin_cases k <;> decide) (h1 k) (h2 k)).2, smul_neg]
  refine ⟨h, fun p hp => ?_⟩
  rw [h, sub_neg_eq_add, ← two_smul ℝ, map_smul_eq_mul, Real.norm_eq_abs, abs_two,
    mul_div_assoc, div_self hp, mul_one]

end edge

end AlbertEdgeTransport
