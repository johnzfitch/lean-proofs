/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 6.1(2), without the Weyl group: the continuous class functions on `F₄` are the
continuous functions on a torus of dimension four that are constant on the conjugacy classes, and
four is a bound for the number of independent class coordinates.

The torus is `torF t`, `t ∈ ℝ⁴`, and every automorphism is conjugate to an element of it. The
conjugation map from `F₄ × [0, 2π]⁴` onto `F₄` is a map of compact spaces, so a function on the
torus that is constant on the classes gives a continuous class function. For the bound let `T` be
the derivative at `u` of finitely many class functions along the curves `u exp(sD)`. It takes the
same value at `D` and at `v D v⁻¹` for every `v` that commutes with `u`. If `u` is in the torus,
then `T` vanishes on the orthogonal complement of the derivations that commute with the torus, and
these have dimension at most four.

The conjugation to the torus also gives Proposition 6.21 for the group `F₄`.

That two elements of the torus are conjugate exactly if they belong to one orbit of the Weyl group
is not proved here.
-/
import AlbertPairChannels.StructureGroup
import AlbertPairChannels.WeightSplit
import AlbertPairChannels.FrameLadder
import AlbertPairChannels.ClassRank

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J Topology
open NormedSpace (exp)
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The topology of `F₄` -/

/-- The topology of `F₄` as a set of operators of `J`. -/
@[instance_reducible] noncomputable def F4.topology : TopologicalSpace F4 :=
  TopologicalSpace.induced F4.toCLM inferInstance

attribute [local instance] F4.topology

lemma F4.toCLM_mul (g h : F4) : F4.toCLM (g * h) = F4.toCLM g * F4.toCLM h := rfl

lemma F4.toCLM_injective : Function.Injective F4.toCLM := fun _ _ e =>
  F4.ext fun x => congrArg (fun A : J →L[ℝ] J => A x) e

lemma F4.isInducing_toCLM : IsInducing F4.toCLM := ⟨rfl⟩

lemma F4.continuous_iff {X : Type*} [TopologicalSpace X] {c : X → F4} :
    Continuous c ↔ Continuous fun x => F4.toCLM (c x) := F4.isInducing_toCLM.continuous_iff

theorem F4.compactSpace : CompactSpace F4 := by
  rw [← isCompact_univ_iff, F4.isInducing_toCLM.isCompact_iff, Set.image_univ]
  exact isCompact_range_toCLM

theorem F4.t2Space : T2Space F4 :=
  T2Space.of_injective_continuous F4.toCLM_injective F4.isInducing_toCLM.continuous

attribute [local instance] F4.compactSpace F4.t2Space

lemma F4.continuous_mul {X : Type*} [TopologicalSpace X] {c d : X → F4} (hc : Continuous c)
    (hd : Continuous d) : Continuous fun x => c x * d x := by
  rw [F4.continuous_iff] at *
  exact hc.mul hd

/-! ### The torus -/

lemma torF_add (s t : Fin 4 → ℝ) : torF (s + t) = torF s * torF t :=
  F4.ext fun x => congrArg (fun f : AutJ .O => f x) (torAut_add (K := .O) s t)

lemma torF_continuous : Continuous torF := F4.continuous_iff.2 continuous_torF

lemma cpt_torF (t : Fin 4 → ℝ) (x : J) (k : Fin 3) (s : Fin 4) :
    cpt s ((torF t x).en k) = circ (RotationSeparation.ang (k, s) t) * cpt s (x.en k) :=
  en_torAut t x k s

lemma ang_add_int (p : Pl) (t : Fin 4 → ℝ) (N : Fin 4 → ℤ) :
    ∃ m : ℤ, RotationSeparation.ang p (fun a => t a + 2 * Real.pi * N a) =
      RotationSeparation.ang p t + 2 * Real.pi * m := by
  refine ⟨∑ a, wt p a * N a, ?_⟩
  rw [RotationSeparation.ang, RotationSeparation.ang, dotR, dotR]
  push_cast
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by ring

/-- The torus has the periods `2πℤ⁴`. -/
lemma torF_add_int (t : Fin 4 → ℝ) (N : Fin 4 → ℤ) :
    torF (fun a => t a + 2 * Real.pi * N a) = torF t := by
  rw [torF, torF]
  exact congrArg F4.ofAut (torAut_congr fun p _ => ang_add_int p t N)

/-- Every automorphism is conjugate to an element `torF t` with `t` in `[0, 2π]⁴`. -/
lemma exists_torF_Icc (g : F4) : ∃ (h : F4) (t : Fin 4 → ℝ),
    t ∈ Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (0 : ℝ) (2 * Real.pi)) ∧
      h * torF t = g * h := by
  obtain ⟨h, t, rfl⟩ := exists_torF g
  have hpi : 0 < 2 * Real.pi := by positivity
  refine ⟨h, fun a => t a + 2 * Real.pi * (-⌊t a / (2 * Real.pi)⌋ : ℤ), fun a _ => ?_, ?_⟩
  · have h1 := Int.floor_le (t a / (2 * Real.pi))
    have h2 := (Int.lt_floor_add_one (t a / (2 * Real.pi))).le
    rw [le_div_iff₀ hpi] at h1
    rw [div_le_iff₀ hpi] at h2
    push_cast
    constructor
    · linarith
    · linarith
  · rw [torF_add_int, inv_mul_cancel_right]

/-- **Proposition 6.1**(2), without the Weyl group: the continuous class functions on `F₄` are
the continuous functions `φ` on the torus `torF t`, `t ∈ ℝ⁴`, that take the same value at conjugate
elements. In other words, the space of the conjugacy classes is the quotient of the
four-dimensional torus by the conjugacy relation. (In the paper the relation is the one of the
orbits of the Weyl group, and the quotient is an alcove.) -/
theorem class_functions_torus {Y : Type*} [TopologicalSpace Y] (φ : (Fin 4 → ℝ) → Y) :
    (Continuous φ ∧ ∀ t t', IsConj (torF t) (torF t') → φ t = φ t') ↔
      ∃! f : F4 → Y, Continuous f ∧ (∀ g u, f (g * u * g⁻¹) = f u) ∧ ∀ t, f (torF t) = φ t := by
  constructor
  · rintro ⟨hφ, h⟩
    choose k τ hτ hk using exists_torF_Icc
    have key : ∀ (g k' : F4) (t : Fin 4 → ℝ), k' * torF t = g * k' → φ (τ g) = φ t := by
      intro g k' t e
      refine h _ _ (isConj_iff.2 ⟨k'⁻¹ * k g, ?_⟩)
      have e1 : torF (τ g) = (k g)⁻¹ * g * k g := by rw [mul_assoc, ← hk]; group
      have e2 : torF t = k'⁻¹ * g * k' := by rw [mul_assoc, ← e]; group
      rw [e1, e2]; group
    refine ⟨fun g => φ (τ g), ⟨?_, fun g u => ?_, fun t => key _ 1 t (by
      rw [one_mul, mul_one])⟩, ?_⟩
    · -- the preimage of a closed set is the projection of a compact set
      refine continuous_iff_isClosed.2 fun C hC => ?_
      let S : Set (F4 × (F4 × (Fin 4 → ℝ))) := {p | p.2.1 * torF p.2.2 = p.1 * p.2.1} ∩
        (Set.univ ×ˢ (Set.univ ×ˢ (Set.pi Set.univ
          (fun _ : Fin 4 => Set.Icc (0 : ℝ) (2 * Real.pi)) ∩ φ ⁻¹' C)))
      have hS : IsCompact S := by
        refine IsCompact.inter_left (isCompact_univ.prod (isCompact_univ.prod
          ((isCompact_univ_pi fun _ => isCompact_Icc).inter_right (hC.preimage hφ)))) ?_
        exact isClosed_eq (F4.continuous_mul (continuous_fst.comp continuous_snd)
          (torF_continuous.comp (continuous_snd.comp continuous_snd)))
          (F4.continuous_mul continuous_fst (continuous_fst.comp continuous_snd))
      have e : (fun g => φ (τ g)) ⁻¹' C = Prod.fst '' S := by
        ext g
        constructor
        · intro hg
          exact ⟨(g, (k g, τ g)), ⟨hk g, trivial, trivial, hτ g, hg⟩, rfl⟩
        · rintro ⟨⟨g', k', t⟩, ⟨h1, -, -, -, h2⟩, rfl⟩
          change φ (τ g') ∈ C
          rw [key g' k' t h1]; exact h2
      rw [e]
      exact (hS.image continuous_fst).isClosed
    · refine key _ (g * k u) _ ?_
      rw [mul_assoc, hk]; group
    · rintro f ⟨-, h1, h2⟩
      funext g
      have e1 : g = k g * torF (τ g) * (k g)⁻¹ := by rw [hk]; group
      conv_lhs => rw [e1]
      rw [h1, h2]
  · rintro ⟨f, ⟨h1, h2, h3⟩, -⟩
    have e : φ = f ∘ torF := funext fun t => (h3 t).symm
    refine ⟨e ▸ h1.comp torF_continuous, fun t t' htt => ?_⟩
    obtain ⟨c, hc⟩ := isConj_iff.1 htt
    rw [← h3, ← h3, ← hc, h2]

/-- **Proposition 6.1**(2) for the compact factor: a class function of `𝒰(q, K)` is a function of
four angles. -/
theorem class_of_Uc {Y : Type*} (f : F4 → Y) (hf : ∀ g u, f (g * u * g⁻¹) = f u) (q K : J) :
    ∃ t : Fin 4 → ℝ, f (Uc q K) = f (torF t) := by
  obtain ⟨h, t, e⟩ := exists_torF (Uc q K)
  exact ⟨t, by rw [e, hf]⟩

/-- **Proposition 6.21** for the group `F₄`: if a subgroup `H` contains a conjugate of the torus
`torF t`, `t ∈ ℝ⁴`, then every element of `F₄` fixes a point of `F₄/H`. The paper states this for
every compact connected Lie group and every closed subgroup of maximal rank. -/
theorem exists_fixed_coset (H : Subgroup F4) (c : F4) (hH : ∀ t, c * torF t * c⁻¹ ∈ H) (g : F4) :
    ∃ x : F4 ⧸ H, g • x = x := by
  obtain ⟨h, t, e⟩ := exists_torF g
  refine ⟨((h * c⁻¹ : F4) : F4 ⧸ H), ?_⟩
  change ((g * (h * c⁻¹) : F4) : F4 ⧸ H) = _
  refine (QuotientGroup.eq.2 ?_).symm
  convert hH t using 1
  rw [e]; group

/-! ### The derivations that commute with the torus -/

/-- The derivations that commute with the torus. -/
noncomputable def torDer : Submodule ℝ DerJ where
  carrier := {D | ∀ t, AdJ (torF t) D = D}
  zero_mem' _ := map_zero _
  add_mem' h h' t := by rw [map_add, h t, h' t]
  smul_mem' r _ h t := by rw [map_smul, h t]

lemma torDer_apply {D : DerJ} (hD : D ∈ torDer) (t : Fin 4 → ℝ) (x : J) :
    D.1 (torF t x) = torF t (D.1 x) := by
  have h := congrArg (fun E : DerJ => (E : Module.End ℝ J) (torF t x)) (hD t)
  change (AdJ (torF t) D : Module.End ℝ J) (torF t x) = _ at h
  rw [AdJ_apply, F4.inv_apply] at h
  exact h.symm

/-- An element with prescribed angles on the entry `(1, 2)`. -/
lemma exists_ang_two (a : Fin 4 → ℝ) :
    ∃ t : Fin 4 → ℝ, ∀ s, RotationSeparation.ang (2, s) t = a s := by
  refine ⟨![(a 2 + a 3) / 2, (a 0 + a 1) / 2, (a 1 - a 0) / 2, (a 3 - a 2) / 2], fun s => ?_⟩
  obtain ⟨-, -, h0, -, -, h1, -, -, h2, -, -, h3⟩ :=
    ang_values ![(a 2 + a 3) / 2, (a 0 + a 1) / 2, (a 1 - a 0) / 2, (a 3 - a 2) / 2]
  fin_cases s
  · refine h0.trans ?_; simp; ring
  · refine h1.trans ?_; simp; ring
  · refine h2.trans ?_; simp; ring
  · refine h3.trans ?_; simp; ring

lemma exists_ang_pi (p : Pl) : ∃ t : Fin 4 → ℝ, RotationSeparation.ang p t = Real.pi := by
  refine ⟨fun a => Real.pi / 2 * wt p a, ?_⟩
  have h : ∑ a, wt p a * wt p a = 2 := by revert p; decide
  rw [RotationSeparation.ang, dotR]
  have h2 : ∑ a, (wt p a : ℝ) * (wt p a : ℝ) = 2 := by exact_mod_cast h
  calc ∑ a, (wt p a : ℝ) * (Real.pi / 2 * wt p a) =
      Real.pi / 2 * ∑ a, (wt p a : ℝ) * (wt p a : ℝ) := by
        rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    _ = Real.pi := by rw [h2]; ring

lemma circ_pi : circ Real.pi = -1 := by rw [circ, Complex.exp_pi_mul_I]
lemma circ_zero' : circ 0 = 1 := by rw [circ]; simp
lemma circ_half_pi : circ (Real.pi / 2) = Complex.I := by
  rw [circ_eq_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

/-- An element fixed by the torus is diagonal. -/
lemma en_eq_zero_of_fixed {x : J} (h : ∀ t, torF t x = x) (k : Fin 3) : x.en k = 0 := by
  have h1 : ∀ s, cpt s (x.en k) = 0 := fun s => by
    obtain ⟨t, ht⟩ := exists_ang_pi (k, s)
    have h2 := cpt_torF t x k s
    rw [h t, ht, circ_pi] at h2
    have h3 : (2 : ℂ) * cpt s (x.en k) = 0 := by linear_combination h2
    exact (mul_eq_zero.1 h3).resolve_left two_ne_zero
  rw [← oct_cpt (x.en k)]
  simp only [h1]; exact oct_zero

/-- A derivation that commutes with the torus vanishes on the diagonal frame. -/
lemma torDer_frame {D : DerJ} (hD : D ∈ torDer) : D ∈ derFr E := by
  have h : D ∈ derFrame := by
    rw [← ker_derEntries, LinearMap.mem_ker]
    funext k
    refine en_eq_zero_of_fixed (x := D.1 (E (k + 1))) (fun t => ?_) k
    rw [← torDer_apply hD]
    congr 1
    refine J.ext (fun i => congrFun (dg_torAut t (E (k + 1))) i) fun i => ?_
    rw [← oct_cpt ((torF t (E (k + 1))).en i), en_E, ← oct_zero]
    congr 1
    funext s
    rw [cpt_torF, en_E]
    have : cpt s (0 : Oct) = 0 := by rw [← oct_zero, cpt_oct]
    rw [this, mul_zero]
  exact h

/-- The two basis vectors of the plane `s` of the entry `(1, 2)`. -/
noncomputable def plV (s : Fin 4) (c : ℂ) : J := cell 2 (oct (Pi.single s c))

lemma torF_plV {t : Fin 4 → ℝ} {s : Fin 4} (h : RotationSeparation.ang (2, s) t = Real.pi / 2)
    (c : ℂ) : torF t (plV s c) = plV s (Complex.I * c) := by
  refine torE.injective (Prod.ext ?_ (funext fun p => ?_))
  · refine (dg_torAut t (plV s c)).trans ?_
    funext i
    exact (dg_cell 2 _ i).trans (dg_cell 2 _ i).symm
  · change cpt p.2 ((torF t (plV s c)).en p.1) = cpt p.2 ((plV s (Complex.I * c)).en p.1)
    rw [cpt_torF, plV, plV, en_cell, en_cell]
    have h0 : ∀ s, cpt s (0 : Oct) = 0 := fun s => by rw [← oct_zero, cpt_oct]
    by_cases hp : p.1 = 2
    · rw [ite_eq_left hp, ite_eq_left hp, cpt_oct, cpt_oct]
      by_cases hs : p.2 = s
      · obtain ⟨p1, p2⟩ := p
        simp only at hp hs
        subst hp; subst hs
        rw [h, circ_half_pi, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hs, Pi.single_eq_of_ne hs, mul_zero]
    · rw [ite_eq_right hp, ite_eq_right hp, h0, mul_zero]

/-- The derivations that commute with the torus have dimension at most four: such a derivation acts
on each of the four planes of the entry `(1, 2)` as a multiple of the rotation, and these four
numbers determine it. -/
theorem finrank_torDer_le : Module.finrank ℝ torDer ≤ 4 := by
  let Λ : torDer →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun D s => (cpt s ((D.1.1 (plV s 1)).en 2)).im
      map_add' := fun D D' => funext fun s => by
        change (cpt s ((D.1.1 (plV s 1) + D'.1.1 (plV s 1)).en 2)).im = _
        rw [J.en_add, cpt_add, Complex.add_im]; rfl
      map_smul' := fun r D => funext fun s => by
        change (cpt s ((r • D.1.1 (plV s 1)).en 2)).im = _
        rw [J.en_smul, cpt_smul, Complex.smul_im]; rfl }
  have hinj : Function.Injective Λ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨D, hD⟩ h0
    have hF := torDer_frame hD
    have hJ : ∀ s c, plV s c ∈ J12 E := fun s c => by
      have h1 := blk_mem_J12 (oct (Pi.single s c))
      convert h1 using 1
      refine J.ext (fun k => ?_) fun k => ?_
      · rw [plV, dg_cell]; fin_cases k <;> simp [blk]
      · rw [plV, en_cell]; fin_cases k <;> simp [blk]
    -- the elements of `J₁₂`
    have h12 : ∀ y ∈ J12 E, y = cell 2 (y.en 2) := fun y hy => by
      obtain ⟨a, b, o, rfl⟩ := exists_blk (J12_le isFrame_E hy).1
      have h1 := (congrArg (fun x => x.dg 0) (mem_Jh.1 hy.1))
      have h2 := (congrArg (fun x => x.dg 1) (mem_Jh.1 hy.2))
      rw [dg_E_mul, J.dg_smul] at h1 h2
      simp only [blk, dg_mk, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      obtain rfl : a = 0 := by linarith
      obtain rfl : b = 0 := by linarith
      refine J.ext (fun k => ?_) fun k => ?_
      · rw [dg_cell]; fin_cases k <;> simp [blk]
      · rw [en_cell]; fin_cases k <;> simp [blk]
    have h1 : ∀ s, D.1 (plV s 1) = 0 := fun s => by
      obtain ⟨t, ht⟩ := exists_ang_two (Pi.single s (Real.pi / 2))
      have hts : RotationSeparation.ang (2, s) t = Real.pi / 2 := by
        rw [ht, Pi.single_eq_same]
      have h2 : torF t (torF t (D.1 (plV s 1))) = -D.1 (plV s 1) := by
        rw [← torDer_apply hD, ← torDer_apply hD, torF_plV hts, torF_plV hts, ← map_neg]
        congr 1
        rw [mul_one, Complex.I_mul_I]
        refine J.ext (fun k => ?_) fun k => ?_
        · rw [J.dg_neg, plV, plV, dg_cell, dg_cell, neg_zero]
        · rw [J.en_neg, plV, plV, en_cell, en_cell]
          split_ifs
          · rw [Pi.single_neg]
            have h3 : ∀ z : Fin 4 → ℂ, oct (-z) = -oct z := fun z => by
              ext1 <;> ext <;> simp [oct]
            exact h3 _
          · rw [neg_zero]
      have hy := (derFr_le hF).2 _ (hJ s 1)
      have h3 : ∀ s', cpt s' ((D.1 (plV s 1)).en 2) = 0 := fun s' => by
        by_cases hs : s' = s
        · subst hs
          refine Complex.ext ?_ (congrFun h0 s')
          have h4 : ⟪D.1 (plV s' 1), plV s' 1⟫ = 0 := by
            have h5 := DerJ.inner_left D.2 (plV s' 1) (plV s' 1)
            rw [real_inner_comm (D.1 (plV s' 1))] at h5
            linarith
          rw [inner_eq_sum, Fin.sum_univ_three, Fin.sum_univ_three] at h4
          have h6 : ∀ k, (plV s' 1).dg k = 0 := fun k => dg_cell 2 _ k
          have h7 : ∀ k, k ≠ 2 → (plV s' 1).en k = 0 := fun k hk => by
            rw [plV, en_cell, ite_eq_right hk]
          have h8 : (plV s' 1).en 2 = oct (Pi.single s' 1) := en_cell_self 2 _
          have h9 : ∀ a, inn a 0 = 0 := fun a => by
            rw [inn]
            refine sum_eq_zero fun i _ => ?_
            rw [← oct_zero, cpt_oct]; simp
          rw [h6, h6, h6, h7 0 (by decide), h7 1 (by decide), h8, h9, h9, inn] at h4
          simp only [cpt_oct] at h4
          rw [Finset.sum_eq_single s' (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; simp)
            (fun h => absurd (mem_univ s') h), Pi.single_eq_same] at h4
          simp only [mul_zero, add_zero, zero_add, map_one, mul_one] at h4
          simpa using h4
        · have h4 := congrArg (fun x : J => cpt s' (x.en 2)) h2
          rw [cpt_torF, cpt_torF, ht, Pi.single_eq_of_ne hs, circ_zero', one_mul, one_mul,
            J.en_neg, ← neg_one_smul ℝ, cpt_smul] at h4
          have h5 : (2 : ℂ) * cpt s' ((D.1 (plV s 1)).en 2) = 0 := by
            rw [neg_one_smul] at h4
            linear_combination h4
          exact (mul_eq_zero.1 h5).resolve_left two_ne_zero
      rw [h12 _ hy, ← oct_cpt ((D.1 (plV s 1)).en 2)]
      simp only [h3]
      rw [oct_zero]
      exact J.ext (fun k => by rw [dg_cell, dg_zero]) fun k => by
        rw [en_cell, en_zero, ite_self]
    have h2 : ∀ s, D.1 (plV s Complex.I) = 0 := fun s => by
      obtain ⟨t, ht⟩ := exists_ang_two (Pi.single s (Real.pi / 2))
      have hts : RotationSeparation.ang (2, s) t = Real.pi / 2 := by
        rw [ht, Pi.single_eq_same]
      have h3 := torF_plV hts 1
      rw [mul_one] at h3
      rw [← h3, torDer_apply hD, h1, F4.map_zero]
    have h3 : ∀ y ∈ J12 E, D.1 y = 0 := fun y hy => by
      have h4 : y = ∑ s, ((cpt s (y.en 2)).re • plV s 1 +
          (cpt s (y.en 2)).im • plV s Complex.I) := by
        conv_lhs => rw [h12 y hy]
        have h5 : ∀ (r r' : ℝ) (s : Fin 4), r • plV s 1 + r' • plV s Complex.I =
            plV s ⟨r, r'⟩ := fun r r' s => by
          have h6 : r • oct (Pi.single s 1) + r' • oct (Pi.single s Complex.I) =
              oct (Pi.single s ⟨r, r'⟩) := by
            fin_cases s <;> ext1 <;> ext <;> simp [oct]
          rw [plV, plV, plV, ← h6]
          change r • cellL 2 _ + r' • cellL 2 _ = cellL 2 _
          rw [map_add, map_smul, map_smul]
        simp only [h5, Complex.eta]
        have h6 : ∑ s, plV s (cpt s (y.en 2)) =
            cellL 2 (∑ s, oct (Pi.single s (cpt s (y.en 2)))) := by
          rw [map_sum]; rfl
        rw [h6]
        change cellL 2 _ = _
        congr 1
        rw [Fin.sum_univ_four]
        ext1 <;> ext <;> simp [oct, cpt]
      rw [h4, map_sum]
      exact sum_eq_zero fun s _ => by
        rw [map_add, map_smul, map_smul, h1, h2, smul_zero, smul_zero, add_zero]
    refine Subtype.ext (derStab_eq_zero (isFrame_E.prim 2) (hF 2) fun x hx => ?_)
    obtain ⟨a, u, hu, rfl⟩ := W0_split isFrame_E hx
    rw [map_add, map_smul, map_sub, hF, hF, h3 u hu, sub_self, smul_zero, add_zero]
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_fin_fun] at this

/-! ### The rank of the class functions -/

lemma toC_AdJ (g : F4) (D : DerJ) :
    toC (AdJ g D : Module.End ℝ J) = F4.toCLM g * toC (D : Module.End ℝ J) * F4.toCLM g⁻¹ :=
  ContinuousLinearMap.ext fun _ => rfl

/-- The derivatives of the class functions at `u` along the curves `u exp(sD)`. -/
lemma exists_class_differential {ι : Type*} {f : ι → F4 → ℝ} (hf : ∀ i, IsC1Class (f i))
    (u : F4) : ∃ T : DerJ →ₗ[ℝ] (ι → ℝ), ∀ (D : DerJ) (c : ℝ → F4),
      (∀ s, F4.toCLM (c s) = F4.toCLM u * exp (s • toC (D : Module.End ℝ J))) →
        ∀ i, HasDerivAt (fun s => f i (c s)) (T D i) 0 := by
  choose F hF hF' using fun i => (hf i).2
  refine ⟨LinearMap.pi fun i => (fderiv ℝ (F i) (F4.toCLM u)).toLinearMap ∘ₗ
    LinearMap.mulLeft ℝ (F4.toCLM u) ∘ₗ toC.toLinearMap ∘ₗ DerJ.toSubmodule.subtype,
    fun D c hc i => ?_⟩
  simp only [hF', hc]
  have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (toC (D : Module.End ℝ J)) 0).const_mul
    (F4.toCLM u)
  have h2 : F4.toCLM u * exp ((0 : ℝ) • toC (D : Module.End ℝ J)) = F4.toCLM u := by
    rw [zero_smul, NormedSpace.exp_zero, mul_one]
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h1
  have h3 := ((hF i).differentiable one_ne_zero (F4.toCLM u)).hasFDerivAt
  rw [← h2] at h3
  have h4 := h3.comp_hasDerivAt 0 h1
  rw [h2] at h4
  exact h4

/-- The curves `u exp(sD)` lie in `F₄`. -/
lemma exists_curve (u : F4) (D : DerJ) : ∃ c : ℝ → F4,
    ∀ s, F4.toCLM (c s) = F4.toCLM u * exp (s • toC (D : Module.End ℝ J)) := by
  choose e he using fun s : ℝ =>
    exp_mem_F4 (derC.smul_mem s (toC_mem_derC.2 D.2))
  exact ⟨fun s => u * e s, fun s => by rw [F4.toCLM_mul, he]⟩

/-- **Proposition 6.1**, the last sentence: four is an upper bound for the number of the independent
continuously differentiable class functions. For class functions `f_i` and every `u` in `F₄` the
differential of `(f_i)_i` at `u` has rank at most four. The differential is the linear map
`D ↦ (d/ds f_i(u exp(sD)))_i` at `s = 0` on the Lie algebra. -/
theorem class_rank_le_four {ι : Type*} {f : ι → F4 → ℝ} (hf : ∀ i, IsC1Class (f i)) (u : F4) :
    ∃ T : DerJ →ₗ[ℝ] (ι → ℝ), (∀ (D : DerJ) (c : ℝ → F4),
      (∀ s, F4.toCLM (c s) = F4.toCLM u * exp (s • toC (D : Module.End ℝ J))) →
        ∀ i, HasDerivAt (fun s => f i (c s)) (T D i) 0) ∧
    Module.finrank ℝ (LinearMap.range T) ≤ 4 := by
  obtain ⟨T, hT⟩ := exists_class_differential hf u
  refine ⟨T, hT, ?_⟩
  obtain ⟨h, t, e⟩ := exists_torF u
  -- the differential is invariant under the centralizer of `u`
  have key : ∀ v : F4, v * u = u * v → ∀ D, T (AdJ v D) = T D := by
    intro v hv D
    funext i
    obtain ⟨c, hc⟩ := exists_curve u D
    have h1 : ∀ s, F4.toCLM (v * c s * v⁻¹) =
        F4.toCLM u * exp (s • toC (AdJ v D : Module.End ℝ J)) := fun s => by
      have h2 : s • toC (AdJ v D : Module.End ℝ J) =
          F4.toCLM v * (s • toC (D : Module.End ℝ J)) * F4.toCLM v⁻¹ := by
        rw [toC_AdJ, mul_smul_comm, smul_mul_assoc]
      rw [h2, exp_conj, F4.toCLM_mul, F4.toCLM_mul, hc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        ← F4.toCLM_mul, ← F4.toCLM_mul, hv]
    have h3 := hT (AdJ v D) _ h1 i
    simp only [(hf i).1] at h3
    exact h3.unique (hT D c hc i)
  -- the gradients commute with the torus
  let A : Submodule ℝ DerJ := torDer.map (AdJ h).toLinearMap
  have h1 : ∀ D ∈ Aᗮ, T D = 0 := by
    intro D hD
    funext i
    let l : DerJ →ₗ[ℝ] ℝ := LinearMap.proj i ∘ₗ T
    let a : DerJ := (InnerProductSpace.toDual ℝ DerJ).symm l.toContinuousLinearMap
    have ha : ∀ D, ⟪a, D⟫ = T D i := fun D => InnerProductSpace.toDual_symm_apply
    have h2 : a ∈ A := by
      refine ⟨AdJ h⁻¹ a, fun s => ?_, ?_⟩
      · have h3 : AdJ (h * torF s * h⁻¹) a = a := by
          refine ext_inner_right ℝ fun D => ?_
          have h4 : (h * torF s * h⁻¹) * u = u * (h * torF s * h⁻¹) := by
            have h5 : torF s * torF t = torF t * torF s := by
              rw [← torF_add, ← torF_add, add_comm]
            rw [e]
            calc h * torF s * h⁻¹ * (h * torF t * h⁻¹) = h * (torF s * torF t) * h⁻¹ := by group
              _ = h * torF t * h⁻¹ * (h * torF s * h⁻¹) := by rw [h5]; group
          have h6 : D = AdJ (h * torF s * h⁻¹) (AdJ (h * torF s * h⁻¹)⁻¹ D) := by
            rw [← AdJ_mul, mul_inv_cancel]; rfl
          rw [h6, inner_AdJ, ha, ha, key _ h4]
        conv_rhs => rw [← h3]
        rw [← AdJ_mul, ← AdJ_mul]
        congr 1
        group
      · change AdJ h (AdJ h⁻¹ a) = a
        rw [← AdJ_mul, mul_inv_cancel]; rfl
    exact (ha D).symm.trans (hD a h2)
  have h2 : LinearMap.range T ≤ A.map T := by
    rintro _ ⟨D, rfl⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := A.exists_add_mem_mem_orthogonal D
    exact ⟨y, hy, by rw [map_add, h1 z hz, add_zero]⟩
  exact (Submodule.finrank_mono h2).trans ((Submodule.finrank_map_le _ _).trans
    ((Submodule.finrank_map_le _ _).trans finrank_torDer_le))

end AlbertPairChannels
