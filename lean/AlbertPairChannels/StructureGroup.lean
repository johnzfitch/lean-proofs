/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Definition 2.2 and Proposition 5.21: the group `Str₊(J)` and the bundle `Str₊(J)/H`.

The library defines `Str₊` as the group of the elements of the structure group that preserve the
cone. This file proves that it is the path component of the unit in the structure group, which is
the definition of the paper, and that it scales the cubic norm by a positive character. A path from
the unit to `g = P(p^{1/2}) φ` is `P(exp_J(s log p)^{1/2}) φ_s`, where `φ_s` lies in a torus of `F₄`
that contains `φ`. Conversely, an element of the structure group maps the unit into `Ω` or
into `-Ω`, and along a path from the unit the image cannot leave `Ω`.
-/
import AlbertPairChannels.FrameBundle
import AlbertPairChannels.FixedFrame

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open scoped RealInnerProductSpace

/-! ### The character of the cubic norm -/

/-- **Definition 2.2**: the elements of `Str₊` scale the cubic norm by a positive factor. -/
theorem StrP.nrm_eq {g : J ≃ₗ[ℝ] J} (hg : g ∈ StrP) :
    0 < nrm (g 1) ∧ ∀ x, nrm (g x) = nrm (g 1) * nrm x := by
  obtain ⟨h1, ⟨φ, h2, -⟩, -⟩ := StrP.decomposition hg
  refine ⟨nrm_pos h1, fun x => ?_⟩
  have h3 := nrm_P (sqrtJ (g 1)) 1
  rw [show P (sqrtJ (g 1)) 1 = g 1 from Ps_one h1, nrm_one, mul_one] at h3
  rw [h2, Ps, nrm_P, F4.nrm_map, ← h3]

/-- The factor `N(g e)` as a homomorphism of `Str₊` into the positive real numbers. -/
noncomputable def chiN : StrP →* {r : ℝ // 0 < r} where
  toFun g := ⟨nrm (g.1 1), (StrP.nrm_eq g.2).1⟩
  map_one' := Subtype.ext nrm_one
  map_mul' g h := Subtype.ext ((StrP.nrm_eq g.2).2 (h.1 1))

/-! ### The path component of the unit -/

/-- The structure group as a set of continuous operators. -/
def setStr : Set (J →L[ℝ] J) := {A | ∃ g ∈ Str, A = toC g.toLinearMap}

/-- An element of the structure group maps the unit into `Ω` or into `-Ω`. -/
lemma Str.map_one_mem {g : J ≃ₗ[ℝ] J} (hg : g ∈ Str) : g 1 ∈ Om ∨ -g 1 ∈ Om := by
  have h1 : ∀ y : J, y ≠ 0 → 0 < ⟪P (g 1) y, y⟫ := fun y hy => by
    have e : P (1 : J) = 1 := P_one
    rw [hg 1, e, mul_one, Module.End.mul_apply, ← LinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
    have h2 : LinearMap.adjoint g.toLinearMap y ≠ 0 := fun h => hy (by
      have h3 : LinearMap.adjoint (g⁻¹).toLinearMap (LinearMap.adjoint g.toLinearMap y) = y := by
        have h4 := toLin_inv_mul g⁻¹
        rw [inv_inv] at h4
        rw [← Module.End.mul_apply, ← adj_mul, h4, adj_one]; rfl
      rw [← h3, h, map_zero])
    positivity
  obtain ⟨h, d, hd⟩ := exists_diag (g 1)
  have h3 : ∀ k, 0 < d (k + 1) * d (k + 2) := fun k => by
    have h4 := h1 (h⁻¹ (cell k 1)) fun h0 => by
      have := congrArg h h0
      rw [F4.apply_inv, F4.map_zero] at this
      have h5 := congrArg (fun z => z.en k) this
      simp only [en_cell_self, en_zero] at h5
      have h6 := congrArg Oct.re h5
      simp at h6
    have h5 : P (diag d) (cell k 1) = (d (k + 1) * d (k + 2)) • cell k 1 := by
      refine J.ext (fun i => ?_) fun i => ?_
      · rw [dg_P_diag, J.dg_smul, dg_cell, mul_zero, mul_zero]
      · rw [en_P_diag, J.en_smul, en_cell]
        split_ifs with hi
        · rw [hi]
        · rw [smul_zero, smul_zero]
    rw [← F4.inner_map h, ← F4.P_map, F4.apply_inv, hd, h5, real_inner_smul_left] at h4
    exact pos_of_mul_pos_left h4 real_inner_self_nonneg
  have h6 := h3 0
  have h7 := h3 1
  have h8 := h3 2
  change 0 < d 1 * d 2 at h6
  change 0 < d 2 * d 0 at h7
  change 0 < d 0 * d 1 at h8
  rcases lt_trichotomy (d 0) 0 with h0 | h0 | h0
  · right
    have h9 : h (-g 1) = diag (-d) := by
      rw [F4.map_neg, hd]
      exact J.ext (fun k => by simp) fun k => by simp
    refine (mem_Om_of h9).2 fun i => ?_
    fin_cases i
    · exact neg_pos.2 h0
    · exact neg_pos.2 (neg_of_mul_pos_right h8 h0.le)
    · exact neg_pos.2 (neg_of_mul_pos_left h7 h0.le)
  · rw [h0, mul_zero] at h7; exact absurd h7 (lt_irrefl 0)
  · left
    refine (mem_Om_of hd).2 fun i => ?_
    fin_cases i
    · exact h0
    · exact pos_of_mul_pos_right h8 h0.le
    · exact pos_of_mul_pos_left h7 h0.le

/-- An element of the structure group belongs to `Str₊` if and only if it maps the unit into
`Ω`. -/
lemma mem_StrP_iff {g : J ≃ₗ[ℝ] J} : g ∈ StrP ↔ g ∈ Str ∧ g 1 ∈ Om := by
  refine ⟨fun h => ⟨h.1, (h.2 1).2 one_mem_Om⟩, fun ⟨h, h1⟩ => ?_⟩
  have h2 : (PsE (g 1) h1)⁻¹ * g ∈ F4 := by
    refine Str.fix_one (Str.mul_mem (Str.inv_mem (PsE_mem h1).1) h) ?_
    rw [LinearEquiv.mul_apply, PsE_inv_apply, Pn_self h1]
  have h3 := StrP.mul_mem (PsE_mem h1) (F4_le_StrP h2)
  rwa [mul_inv_cancel_left] at h3

/-- `Str₊` has index two in the structure group: `Str = Str₊ ∪ -Str₊`. -/
theorem Str_eq (g : J ≃ₗ[ℝ] J) :
    g ∈ Str ↔ g ∈ StrP ∨ ∃ h ∈ StrP, ∀ x, g x = -h x := by
  constructor
  · intro hg
    rcases Str.map_one_mem hg with h | h
    · exact Or.inl (mem_StrP_iff.2 ⟨hg, h⟩)
    · -- the opposite operator is in `Str₊`
      obtain ⟨n, hn⟩ : ∃ n : J ≃ₗ[ℝ] J, ∀ x, n x = -x := ⟨LinearEquiv.neg ℝ, fun _ => rfl⟩
      have h1 : n * g ∈ Str := fun x => by
        have e : (n * g).toLinearMap = -g.toLinearMap := LinearMap.ext fun x => hn (g x)
        have e' : (n * g) x = -g x := hn (g x)
        have e2 : P (-g x) = P (g x) := LinearMap.ext fun y => by
          simp only [P_apply, neg_mul, mul_neg, neg_neg]
        rw [e, e', e2, hg x, map_neg, neg_mul, neg_mul_neg]
      have h2 : ∀ x, (n * g) x = -g x := fun x => hn (g x)
      exact Or.inr ⟨n * g, mem_StrP_iff.2 ⟨h1, by rwa [h2]⟩, fun x => by rw [h2, neg_neg]⟩
  · rintro (h | ⟨h, hh, hx⟩)
    · exact h.1
    · intro x
      have e : g.toLinearMap = -h.toLinearMap := LinearMap.ext hx
      have e2 : P (-h x) = P (h x) := LinearMap.ext fun y => by
        simp only [P_apply, neg_mul, mul_neg, neg_neg]
      rw [hx, e, e2, hh.1 x, map_neg, neg_mul, neg_mul_neg]

/-- The torus is a continuous image of `ℝ⁴`. -/
lemma continuous_torF : Continuous fun t : Fin 4 → ℝ => F4.toCLM (torF t) := by
  rw [continuous_clm_apply]
  intro x
  have h1 : ∀ t, F4.toCLM (torF t) x =
      torE.symm (LinearMap.prodMap LinearMap.id (mulV fun p => circ (RotationSeparation.ang p t))
        (torE x)) := fun t => LinearMap.congr_fun (torF_eq t) x
  simp only [h1]
  refine (LinearMap.continuous_of_finiteDimensional torE.symm.toLinearMap).comp ?_
  refine continuous_const.prodMk (continuous_pi fun p => ?_)
  change Continuous fun t => circ (RotationSeparation.ang p t) * (torE x).2 p
  refine Continuous.mul ?_ continuous_const
  unfold circ RotationSeparation.ang dotR
  fun_prop

lemma torF_zero : torF 0 = 1 := F4.ext fun x => by
  have h1 : torF 0 x = torE.symm (LinearMap.prodMap LinearMap.id
      (mulV fun p => circ (RotationSeparation.ang p 0)) (torE x)) :=
    LinearMap.congr_fun (torF_eq 0) x
  have h2 : ∀ p, circ (RotationSeparation.ang p 0) = 1 := fun p => by
    rw [RotationSeparation.ang_zero_right, circ]; simp
  rw [h1]
  have h3 : LinearMap.prodMap LinearMap.id (mulV fun p => circ (RotationSeparation.ang p 0))
      (torE x) = torE x := Prod.ext rfl (funext fun p => by
    change circ (RotationSeparation.ang p 0) * (torE x).2 p = (torE x).2 p
    rw [h2, one_mul])
  rw [h3, torE.symm_apply_apply]; rfl

/-- Every automorphism is joined to the unit by a path in `F₄`. -/
lemma joined_F4 (φ : F4) : ∃ c : ℝ → F4, Continuous (fun s => F4.toCLM (c s)) ∧ c 0 = 1 ∧
    c 1 = φ := by
  obtain ⟨h, t, rfl⟩ := exists_torF φ
  refine ⟨fun s => h * torF (s • t) * h⁻¹, ?_, ?_, ?_⟩
  · have h1 : ∀ s : ℝ, F4.toCLM (h * torF (s • t) * h⁻¹) =
        F4.toCLM h * F4.toCLM (torF (s • t)) * F4.toCLM h⁻¹ := fun s => rfl
    simp only [h1]
    exact (continuous_const.mul (continuous_torF.comp (continuous_id.smul continuous_const))).mul
      continuous_const
  · change h * torF ((0 : ℝ) • t) * h⁻¹ = 1
    rw [zero_smul, torF_zero, mul_one, mul_inv_cancel]
  · change h * torF ((1 : ℝ) • t) * h⁻¹ = _
    rw [one_smul]

/-- **Definition 2.2**: `Str₊` is the path component of the unit in the structure group. (The
structure group is a closed subgroup of `GL(J)`, so this is its identity component.) -/
theorem StrP_component (g : J ≃ₗ[ℝ] J) :
    g ∈ StrP ↔ JoinedIn setStr 1 (toC g.toLinearMap) := by
  constructor
  · intro hg
    obtain ⟨h1, ⟨φ, h2, -⟩, -⟩ := StrP.decomposition hg
    obtain ⟨c, hc, hc0, hc1⟩ := joined_F4 φ
    have h3 := expJ_logJ h1
    have h4 : ∀ s : ℝ, toC (Ps (expJ (s • logJ (g 1)))) =
        NormedSpace.exp (s • toC (L (logJ (g 1)))) := fun s => by
      rw [Ps, P_sqrtJ_expJ, map_smul, map_smul]
    refine ⟨⟨⟨fun s => NormedSpace.exp ((s : ℝ) • toC (L (logJ (g 1)))) * F4.toCLM (c s), ?_⟩,
      ?_, ?_⟩, fun s => ?_⟩
    · have h5 : Continuous fun s : ℝ => NormedSpace.exp (s • toC (L (logJ (g 1)))) :=
        continuous_iff_continuousAt.2 fun s =>
          (hasDerivAt_exp_smul_const (𝕂 := ℝ) (toC (L (logJ (g 1)))) s).continuousAt
      exact (h5.mul hc).comp continuous_subtype_val
    · change NormedSpace.exp ((0 : ℝ) • toC (L (logJ (g 1)))) * F4.toCLM (c 0) = 1
      rw [zero_smul, NormedSpace.exp_zero, hc0, one_mul]; rfl
    · change NormedSpace.exp ((1 : ℝ) • toC (L (logJ (g 1)))) * F4.toCLM (c 1) = _
      rw [← h4, hc1, one_smul, h3]
      exact ContinuousLinearMap.ext fun x => (h2 x).symm
    · refine ⟨PsE _ (expJ_mem ((s : ℝ) • logJ (g 1))) * (c s).1,
        (StrP.mul_mem (PsE_mem _) (F4_le_StrP (c s).2)).1, ?_⟩
      change NormedSpace.exp ((s : ℝ) • toC (L (logJ (g 1)))) * F4.toCLM (c s) = _
      rw [← h4]; rfl
  · rintro ⟨γ, hγ⟩
    -- the image of the unit along the path stays in the cone
    have h1 : ∀ s, (γ s) 1 ∈ Om ∨ -(γ s) 1 ∈ Om := fun s => by
      obtain ⟨h, hh, e⟩ := hγ s
      rw [e]; exact Str.map_one_mem hh
    have hc : Continuous fun s => (γ s) 1 := γ.continuous.clm_apply continuous_const
    have h2 : IsClopen {s | (γ s) 1 ∈ Om} := by
      refine ⟨⟨?_⟩, isOpen_Om.preimage hc⟩
      have h3 : {s | (γ s) 1 ∈ Om}ᶜ = {s | -(γ s) 1 ∈ Om} := by
        ext s
        refine ⟨fun h => (h1 s).resolve_left h, fun h h' => ?_⟩
        have h4 := tr_pos h
        have h5 := tr_pos (show (γ s) 1 ∈ Om from h')
        rw [map_neg] at h4
        linarith
      rw [h3]
      exact isOpen_Om.preimage hc.neg
    have h3 : {s | (γ s) 1 ∈ Om} = Set.univ := h2.eq_univ ⟨0, by
      change (γ 0) 1 ∈ Om
      rw [γ.source]; exact one_mem_Om⟩
    have h4 : (γ 1) 1 ∈ Om := by
      have : (1 : unitInterval) ∈ {s | (γ s) 1 ∈ Om} := by rw [h3]; trivial
      exact this
    obtain ⟨h, hh, e⟩ := hγ 1
    rw [γ.target] at h4 e
    have h5 : g = h := LinearEquiv.toLinearMap_injective (toC_injective e)
    exact mem_StrP_iff.2 ⟨h5 ▸ hh, h4⟩

/-! ### The bundle `Str₊/H` -/

/-- The pointwise stabilizer `H` of the diagonal frame as a subgroup of `Str₊`. -/
def FrameStab : Subgroup StrP where
  carrier := {g | ∀ i, g.1 (E i) = E i}
  one_mem' _ := rfl
  mul_mem' {g h} hg hh i := by
    change g.1 (h.1 (E i)) = E i
    rw [hh i, hg i]
  inv_mem' {g} hg i := by
    change g.1⁻¹ (E i) = E i
    conv_lhs => rw [← hg i]
    rw [← LinearEquiv.mul_apply, inv_mul_cancel]; rfl

/-- The elements of `H` are automorphisms. -/
lemma mem_FrameStab {g : StrP} : g ∈ FrameStab ↔ ∃ h : g.1 ∈ F4, (⟨g.1, h⟩ : F4) ∈ FrameAut :=
  cone_frame_bundle.2.1 g.1 g.2

/-- **Proposition 5.21**, the bundle: `Str₊/H` is the set of the pairs of a point of `Ω` and a
Jordan frame. The class of `g` is mapped to the point `x = g e` and to the frame
`P(x^{-1/2}) g E_i`; the first component is the projection `G/H → G/K ≃ Ω`, and the second one
identifies every fiber with the set `K/H` of the Jordan frames. -/
noncomputable def coneFrameEquiv : StrP ⧸ FrameStab ≃ Om × {e : Fin 3 → J // IsFrame e} :=
  Equiv.ofBijective (fun c => Quotient.liftOn' c
    (fun g => ((⟨g.1 1, (g.2.2 1).2 one_mem_Om⟩ : Om),
      (⟨fun i => Pn (g.1 1) (g.1 (E i)), by
        obtain ⟨h1, ⟨φ, h2, -⟩, -⟩ := StrP.decomposition g.2
        have h3 : (fun i => Pn (g.1 1) (g.1 (E i))) = fun i => φ (E i) :=
          funext fun i => by rw [h2 (E i), Pn_Ps h1]
        rw [h3]; exact isFrame_E.map φ⟩ : {e : Fin 3 → J // IsFrame e})))
    fun g h hgh => by
      have h1 : g⁻¹ * h ∈ FrameStab := QuotientGroup.leftRel_apply.1 hgh
      have h2 : ∀ i, h.1 (E i) = g.1 (E i) := fun i => by
        have h3 := congrArg g.1 (h1 i)
        change (g.1 * (g.1⁻¹ * h.1)) (E i) = g.1 (E i) at h3
        rwa [mul_inv_cancel_left] at h3
      have h3 : h.1 1 = g.1 1 := by
        rw [← sum_E, map_sum, map_sum]; exact sum_congr rfl fun i _ => h2 i
      refine Prod.ext (Subtype.ext h3.symm) (Subtype.ext (funext fun i => ?_))
      change Pn (g.1 1) (g.1 (E i)) = Pn (h.1 1) (h.1 (E i))
      rw [h3, h2]) (by
    constructor
    · rintro ⟨g⟩ ⟨h⟩ hgh
      refine QuotientGroup.eq.2 fun i => ?_
      have h1 : g.1 1 = h.1 1 := congrArg Subtype.val (Prod.ext_iff.1 hgh).1
      have h2 : Pn (g.1 1) (g.1 (E i)) = Pn (h.1 1) (h.1 (E i)) :=
        congrFun (congrArg Subtype.val (Prod.ext_iff.1 hgh).2) i
      have h3 : g.1 (E i) = h.1 (E i) := by
        have hO : g.1 1 ∈ Om := (g.2.2 1).2 one_mem_Om
        have h4 := congrArg (Ps (g.1 1)) h2
        rwa [Ps_Pn hO, ← h1, Ps_Pn hO] at h4
      change (g.1⁻¹ * h.1) (E i) = E i
      rw [LinearEquiv.mul_apply, ← h3, ← LinearEquiv.mul_apply, inv_mul_cancel]; rfl
    · rintro ⟨⟨x, hx⟩, ⟨e, he⟩⟩
      obtain ⟨g, hg⟩ := frame_conj he
      refine ⟨QuotientGroup.mk ⟨PsE x hx * (g⁻¹).1,
        StrP.mul_mem (PsE_mem hx) (F4_le_StrP (g⁻¹).2)⟩, ?_⟩
      have h1 : (PsE x hx * (g⁻¹).1) 1 = x := by
        change Ps x (g⁻¹ 1) = x
        rw [F4.map_one, Ps_one hx]
      refine Prod.ext (Subtype.ext h1) (Subtype.ext (funext fun i => ?_))
      change Pn ((PsE x hx * (g⁻¹).1) 1) (Ps x (g⁻¹ (E i))) = e i
      rw [h1, Pn_Ps hx, ← hg, F4.inv_apply])

lemma coneFrameEquiv_mk (g : StrP) :
    ((coneFrameEquiv (QuotientGroup.mk g)).1 : J) = g.1 1 ∧
    ∀ i, (coneFrameEquiv (QuotientGroup.mk g)).2.1 i = P (invJ (sqrtJ (g.1 1))) (g.1 (E i)) :=
  ⟨rfl, fun _ => rfl⟩

end AlbertPairChannels
