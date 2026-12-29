/-
"The Shadow Line", Proposition 6.1: the symmetric space `E₆₍₋₂₆₎/F₄` has rank 2.

The rank is the largest dimension of a subspace `𝔞` of `𝔭 = {L_u : u ∈ J₀}` whose elements commute.
The traceless diagonal elements are such a subspace of dimension 2. For the upper bound let `u ≠ 0`
be in `𝔞` and make it diagonal with an automorphism. Then all elements of `𝔞` have the form
`diag(c, b + β, b - β) + cell a` for the same place of the cell. If two of them commute, then
`β a' = β' a`, and `a`, `a'` are linearly dependent. So the pairs `(β, a)` span at most a line.
-/
import ShadowLine.CartanInvolution

namespace ShadowLine

open AlbertPairChannels AlbertPairChannels.J TripleCoincidence
open RotationSeparation (Oct inn inn_comm inn_self inn_smul_left inn_smul_right)
open Module (finrank)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The elements `L_u` and `L_v` of `𝔭` commute if and only if `[L_u, L_v] = 0` on `J`. -/
lemma lie_mulEl_eq_zero (u v : V) : ⁅mulEl u, mulEl v⁆ = 0 ↔ br (u : J) v = 0 :=
  Subtype.ext_iff

lemma br_map (g : F4) (x y : J) (h : br x y = 0) : br (g x) (g y) = 0 := by
  refine LinearMap.ext fun z => ?_
  have h1 := congrArg (fun T : Module.End ℝ J => g (T (g⁻¹ z))) h
  simp only [br_apply, LinearMap.zero_apply, F4.map_zero, F4.map_sub, F4.map_mul,
    F4.apply_inv] at h1
  rw [br_apply, LinearMap.zero_apply, h1]

section

variable {x y : J} {k : Fin 3}

/-- The entry number `k` of a product of two elements with one cell. -/
lemma en_mul_cell (hx1 : x.en (k + 1) = 0) (hx2 : x.en (k + 2) = 0) :
    (x * y).en k = (1 / 2 : ℝ) • ((x.dg (k + 1) + x.dg (k + 2)) • y.en k +
      (y.dg (k + 1) + y.dg (k + 2)) • x.en k) := by
  rw [en_mul, hx1, hx2, zero_mul, mul_zero, star_zero, add_zero, add_zero]

/-- The commutator of two elements with one cell, first relation. -/
lemma br_cell_one (hx1 : x.en (k + 1) = 0) (hx2 : x.en (k + 2) = 0)
    (hy1 : y.en (k + 1) = 0) (hy2 : y.en (k + 2) = 0) (h : br x y = 0) :
    (x.dg (k + 1) - x.dg (k + 2)) • y.en k = (y.dg (k + 1) - y.dg (k + 2)) • x.en k := by
  have key : ∀ y : J, y.en (k + 1) = 0 → y.en (k + 2) = 0 →
      (y * E (k + 1)).en k = (1 / 2 : ℝ) • y.en k ∧ (y * E (k + 1)).dg (k + 1) = y.dg (k + 1) ∧
        (y * E (k + 1)).dg (k + 2) = 0 := fun y h1 h2 => by
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_comm, E, en_diag_mul]; fin_cases k <;> simp
    · rw [mul_comm, E, dg_diag_mul]; simp
    · rw [mul_comm, E, dg_diag_mul]; fin_cases k <;> simp
  have h1 := congrArg (fun T : Module.End ℝ J => (T (E (k + 1))).en k) h
  simp only [br_apply, LinearMap.zero_apply, J.en_sub, J.en_zero] at h1
  rw [en_mul_cell (y := y * _) hx1 hx2, en_mul_cell (y := x * _) hy1 hy2,
    (key x hx1 hx2).1, (key x hx1 hx2).2.1,
    (key x hx1 hx2).2.2, (key y hy1 hy2).1, (key y hy1 hy2).2.1, (key y hy1 hy2).2.2] at h1
  rw [← sub_eq_zero]
  have h2 : (x.dg (k + 1) - x.dg (k + 2)) • y.en k - (y.dg (k + 1) - y.dg (k + 2)) • x.en k =
      (-4 : ℝ) • ((1 / 2 : ℝ) • ((x.dg (k + 1) + x.dg (k + 2)) • (1 / 2 : ℝ) • y.en k +
        (y.dg (k + 1) + 0) • x.en k) - (1 / 2 : ℝ) • ((y.dg (k + 1) + y.dg (k + 2)) •
          (1 / 2 : ℝ) • x.en k + (x.dg (k + 1) + 0) • y.en k)) := by module
  rw [h2, h1, smul_zero]

/-- The commutator of two elements with one cell, second relation. -/
lemma br_cell_two (hx1 : x.en (k + 1) = 0) (hx2 : x.en (k + 2) = 0)
    (hy1 : y.en (k + 1) = 0) (hy2 : y.en (k + 2) = 0) (h : br x y = 0) (b : Oct) :
    inn (y.en k) b • x.en k = inn (x.en k) b • y.en k := by
  have i1 : k + 1 + 1 = k + 2 := by rw [add_assoc]; rfl
  have i2 : k + 1 + 2 = k := by rw [add_assoc]; exact add_zero k
  have i3 : k + 2 + 1 = k := by rw [add_assoc]; exact add_zero k
  have i4 : k + 2 + 2 = k + 1 := by rw [add_assoc]; rfl
  have key : ∀ y : J, y.en (k + 1) = 0 → y.en (k + 2) = 0 →
      (y * cell k b).en k = ((y.dg (k + 1) + y.dg (k + 2)) / 2) • b ∧
        (y * cell k b).dg (k + 1) = inn (y.en k) b ∧
          (y * cell k b).dg (k + 2) = inn (y.en k) b := fun y h1 h2 => by
    refine ⟨?_, ?_, ?_⟩
    · rw [en_mul_cell h1 h2, en_cell_self, dg_cell, dg_cell]; module
    · rw [dg_mul, i1, i2, h2, dg_cell, en_cell_self, inn_zero_left]; ring
    · rw [dg_mul, i3, i4, h1, dg_cell, en_cell_self, inn_zero_left]; ring
  have h1 := congrArg (fun T : Module.End ℝ J => (T (cell k b)).en k) h
  simp only [br_apply, LinearMap.zero_apply, J.en_sub, J.en_zero] at h1
  rw [en_mul_cell (y := y * _) hx1 hx2, en_mul_cell (y := x * _) hy1 hy2,
    (key x hx1 hx2).1, (key x hx1 hx2).2.1,
    (key x hx1 hx2).2.2, (key y hy1 hy2).1, (key y hy1 hy2).2.1, (key y hy1 hy2).2.2] at h1
  rw [← sub_eq_zero, ← h1]
  module

end

/-- **Proposition 6.1**: the rank of `E₆₍₋₂₆₎/F₄` is 2. The traceless diagonal elements are an
abelian subspace of `𝔭 ≅ J₀` of dimension 2, and no abelian subspace of `𝔭` has a larger
dimension. -/
theorem rank_two :
    (∃ 𝔞 : Submodule ℝ V, finrank ℝ 𝔞 = 2 ∧ (∀ u ∈ 𝔞, ∃ d, (u : J) = diag d) ∧
      ∀ u ∈ 𝔞, ∀ v ∈ 𝔞, ⁅mulEl u, mulEl v⁆ = 0) ∧
    ∀ 𝔞 : Submodule ℝ V, (∀ u ∈ 𝔞, ∀ v ∈ 𝔞, ⁅mulEl u, mulEl v⁆ = 0) → finrank ℝ 𝔞 ≤ 2 := by
  constructor
  · let f : ℝ × ℝ →ₗ[ℝ] V :=
      { toFun := fun p => ⟨diag ![p.1, p.2, -p.1 - p.2], by
          rw [mem_V, tr_diag, Fin.sum_univ_three]; simp⟩
        map_add' := fun p q => Subtype.ext (by
          rw [Submodule.coe_add, diag_add]
          refine congrArg diag (funext fun i => ?_)
          fin_cases i <;> simp; ring)
        map_smul' := fun r p => Subtype.ext (by
          rw [Submodule.coe_smul, diag_smul]
          refine congrArg diag (funext fun i => ?_)
          fin_cases i <;> simp; ring) }
    have hf : Function.Injective f := fun p q h => by
      have h1 := diag_injective (congrArg Subtype.val h)
      exact Prod.ext (congrFun h1 0) (congrFun h1 1)
    refine ⟨LinearMap.range f, ?_, ?_, ?_⟩
    · rw [LinearMap.finrank_range_of_inj hf]; simp
    · rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩
    · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
      rw [lie_mulEl_eq_zero]
      refine LinearMap.ext fun z => J.ext (fun k => ?_) fun k => ?_
      · change (br (diag _) (diag _) z).dg k = _
        rw [br_apply, J.dg_sub, dg_diag_mul, dg_diag_mul, dg_diag_mul, dg_diag_mul,
          LinearMap.zero_apply, J.dg_zero]
        ring
      · change (br (diag _) (diag _) z).en k = _
        rw [br_apply, J.en_sub, en_diag_mul, en_diag_mul, en_diag_mul, en_diag_mul,
          LinearMap.zero_apply, J.en_zero]
        module
  · intro 𝔞 h𝔞
    rcases eq_or_ne 𝔞 ⊥ with rfl | hne
    · simp
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hne
    obtain ⟨g, d, hd⟩ := exists_diag (u : J)
    have hcomm : ∀ v ∈ 𝔞, ∀ w ∈ 𝔞, br (g (v : J)) (g (w : J)) = 0 := fun v hv w hw =>
      br_map g _ _ ((lie_mulEl_eq_zero v w).1 (h𝔞 v hv w hw))
    -- a place with a simple eigenvalue
    obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin 3, d k ≠ d (k + 1) ∧ d k ≠ d (k + 2) := by
      by_contra hcon
      push Not at hcon
      have c0 := hcon 0
      have c1 := hcon 1
      have c2 := hcon 2
      change d 0 ≠ d 1 → d 0 = d 2 at c0
      change d 1 ≠ d 2 → d 1 = d 0 at c1
      change d 2 ≠ d 0 → d 2 = d 1 at c2
      have h8 : tr (diag d) = 0 := by rw [← hd, F4.tr_map, tr_coe]
      rw [tr_diag, Fin.sum_univ_three] at h8
      have e1 : d 0 = d 1 := by
        by_contra h1
        have h2 := c0 h1
        by_cases h3 : d 1 = d 2
        · exact h1 (h2.trans h3.symm)
        · exact h1 (c1 h3).symm
      have e2 : d 1 = d 2 := by
        by_contra h1
        by_cases h3 : d 2 = d 0
        · exact h1 (e1.symm.trans h3.symm)
        · exact h1 (c2 h3).symm
      have h9 : ∀ i, d i = 0 := Fin.forall_fin_succ.2 ⟨by linarith, Fin.forall_fin_two.2
        ⟨by change d 1 = 0; linarith, by change d 2 = 0; linarith⟩⟩
      refine hu0 (Subtype.ext (F4.injective g ?_))
      rw [hd, Submodule.coe_zero, F4.map_zero]
      exact J.ext (fun k => by simp [h9]) fun k => by simp
    -- the other entries of the elements of `𝔞` vanish
    have hen : ∀ v ∈ 𝔞, (g (v : J)).en (k + 1) = 0 ∧ (g (v : J)).en (k + 2) = 0 := fun v hv => by
      have i1 : k + 1 + 1 = k + 2 := by rw [add_assoc]; rfl
      have i2 : k + 1 + 2 = k := by rw [add_assoc]; exact add_zero k
      have i3 : k + 2 + 1 = k := by rw [add_assoc]; exact add_zero k
      have i4 : k + 2 + 2 = k + 1 := by rw [add_assoc]; rfl
      have h1 := hcomm u hu v hv
      rw [hd] at h1
      have h2 := en_br_diag d (g (v : J)) (k + 1)
      have h3 := en_br_diag d (g (v : J)) (k + 2)
      rw [h1, i1, i2] at h2
      rw [h1, i3, i4] at h3
      exact ⟨(smul_eq_zero.1 h2.symm).resolve_left
        (div_ne_zero (sub_ne_zero.2 hk2) four_ne_zero), (smul_eq_zero.1 h3.symm).resolve_left
        (div_ne_zero (sub_ne_zero.2 hk1.symm) four_ne_zero)⟩
    -- an element of `𝔞` is zero if `d_k`, `β` and `a` vanish
    have hzero : ∀ v ∈ 𝔞, (g (v : J)).dg k = 0 → (g (v : J)).dg (k + 1) = (g (v : J)).dg (k + 2) →
        (g (v : J)).en k = 0 → v = 0 := fun v hv h1 h2 h3 => by
      have h4 : (g (v : J)).dg k + (g (v : J)).dg (k + 1) + (g (v : J)).dg (k + 2) = 0 := by
        have h5 : tr (g (v : J)) = 0 := by rw [F4.tr_map, tr_coe]
        rw [tr_eq] at h5
        rw [← h5]; fin_cases k <;> simp <;> ring
      have h6 : (g (v : J)).dg (k + 1) = 0 := by linarith
      have hall : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
      refine Subtype.ext (F4.injective g ?_)
      rw [Submodule.coe_zero, F4.map_zero]
      refine J.ext (fun i => ?_) fun i => ?_
      · rw [J.dg_zero]
        rcases hall k i with rfl | rfl | rfl
        · exact h1
        · exact h6
        · exact h2 ▸ h6
      · rw [J.en_zero]
        rcases hall k i with rfl | rfl | rfl
        · exact h3
        · exact (hen v hv).1
        · exact (hen v hv).2
    -- a second coordinate that determines `β` and `a`
    obtain ⟨φ, hφ⟩ : ∃ φ : J →ₗ[ℝ] ℝ, ∀ v ∈ 𝔞, φ (g (v : J)) = 0 →
        (g (v : J)).dg (k + 1) = (g (v : J)).dg (k + 2) ∧ (g (v : J)).en k = 0 := by
      by_cases hβ : ∃ v ∈ 𝔞, (g (v : J)).dg (k + 1) ≠ (g (v : J)).dg (k + 2)
      · obtain ⟨v₁, hv₁, h1⟩ := hβ
        refine ⟨dgL (k + 1) - dgL (k + 2), fun v hv h2 => ?_⟩
        have h3 : (g (v : J)).dg (k + 1) = (g (v : J)).dg (k + 2) := sub_eq_zero.1 h2
        refine ⟨h3, ?_⟩
        have h4 := br_cell_one (hen v₁ hv₁).1 (hen v₁ hv₁).2 (hen v hv).1 (hen v hv).2
          (hcomm v₁ hv₁ v hv)
        rw [h3, sub_self, zero_smul] at h4
        exact (smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 h1)
      · push Not at hβ
        by_cases ha : ∃ v ∈ 𝔞, (g (v : J)).en k ≠ 0
        · obtain ⟨v₁, hv₁, h1⟩ := ha
          refine ⟨{ toFun := fun x => inn (x.en k) ((g (v₁ : J)).en k)
                    map_add' := fun x y => by rw [J.en_add, inn_add_left]
                    map_smul' := fun r x => by rw [J.en_smul, inn_smul_left]; rfl },
            fun v hv h2 => ⟨hβ v hv, ?_⟩⟩
          have h3 := br_cell_two (hen v hv).1 (hen v hv).2 (hen v₁ hv₁).1 (hen v₁ hv₁).2
            (hcomm v hv v₁ hv₁) ((g (v₁ : J)).en k)
          have h4 : inn ((g (v : J)).en k) ((g (v₁ : J)).en k) = 0 := h2
          rw [h4, zero_smul, inn_self] at h3
          exact (smul_eq_zero.1 h3).resolve_left fun h5 => h1 (normSq_eq_zero' h5)
        · push Not at ha
          exact ⟨0, fun v hv _ => ⟨hβ v hv, ha v hv⟩⟩
    let ψ : 𝔞 →ₗ[ℝ] ℝ × ℝ :=
      ((dgL k).prod φ) ∘ₗ (g.1 : J →ₗ[ℝ] J) ∘ₗ V.subtype ∘ₗ 𝔞.subtype
    have hψ : Function.Injective ψ := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 : (g (v.1 : J)).dg k = 0 := congrArg Prod.fst hv
      have h2 : φ (g (v.1 : J)) = 0 := congrArg Prod.snd hv
      obtain ⟨h3, h4⟩ := hφ v.1 v.2 h2
      exact Subtype.ext (hzero v.1 v.2 h1 h3 h4)
    refine (LinearMap.finrank_le_finrank_of_injective hψ).trans ?_
    simp

end ShadowLine
