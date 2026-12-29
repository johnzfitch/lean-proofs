/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 6.14: the summand `m` of `f₄ = h ⊕ h' ⊕ m` and the separate criteria for the part of the
centralizer of the compact factor in `h'` and in `m`.

For a generic pair, `h` is the annihilator of the pair, `h'` its centralizer, and `m` is defined as
the orthogonal complement of `h ⊕ h'` for the invariant form `-tr(D E)`. In the coordinates
`(Z, X, S)` of the derivations `m` consists of the elements `(0, 0, S)`: the center of `SU(3)`
fixes `Z` and `X` and multiplies `S` by a nontrivial cube root of unity, so the two parts are
orthogonal. The fixed space of `Ad 𝒰` is then computed on each of the parts.
-/
import AlbertPairChannels.StrongCentralizer

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open Matrix
open scoped RealInnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance 100] LieRing.ofAssociativeRing

variable {q K : J} {w : Fin 3 → ℂ}

/-! ### The orthogonal complement of `h ⊕ h'` -/

/-- The adjoint action preserves the form `-tr(D E)`. -/
lemma inner_AdJ (g : F4) (D E : DerJ) : ⟪AdJ g D, AdJ g E⟫ = ⟪D, E⟫ := by
  rw [inner_der, inner_der]
  have h : (AdJ g D).1 ∘ₗ (AdJ g E).1 = g.1.conj (D.1 ∘ₗ E.1) := LinearMap.ext fun x => by
    change (AdJ g D : Module.End ℝ J) ((AdJ g E : Module.End ℝ J) x) = _
    rw [AdJ_apply, AdJ_apply, F4.inv_apply]; rfl
  rw [h, LinearMap.trace_conj']

/-- A primitive cube root of unity. -/
noncomputable def zet : ℂ := ⟨-1 / 2, √3 / 2⟩

lemma zet_sum : 1 + zet + zet ^ 2 = 0 := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine Complex.ext ?_ ?_
  · simp only [zet, pow_two, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.zero_re]
    linear_combination (-1 / 4 : ℝ) * h
  · simp only [zet, pow_two, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.zero_im]
    ring

lemma zet_cube : zet ^ 3 = 1 := by linear_combination (zet - 1) * zet_sum

lemma zet_isTor : IsTor fun _ : Fin 3 => zet := by
  refine ⟨fun _ => ?_, by linear_combination zet_cube⟩
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [Complex.mul_conj, Complex.normSq_apply]
  change ((-1 / 2 * (-1 / 2) + √3 / 2 * (√3 / 2) : ℝ) : ℂ) = 1
  rw [show (-1 / 2 * (-1 / 2) + √3 / 2 * (√3 / 2) : ℝ) = 1 by linear_combination (1 / 4 : ℝ) * h]
  exact Complex.ofReal_one

/-- The parts `h ⊕ h'` and `m` are orthogonal. -/
lemma inner_hm (Z X : su3) (S : Fin 3 → Sym3) : ⟪cder ((Z, X), 0), cder (0, S)⟫ = 0 := by
  obtain ⟨W, hW⟩ : ∃ W, W = dS _ zet_isTor := ⟨_, rfl⟩
  have hW' : (W : M3) = zet • (1 : M3) := by
    rw [hW, dS_val]; ext i j; simp [diagonal_apply, Matrix.one_apply]
  have hz : zet * conj zet = 1 := zet_isTor.1 0
  have h1 : conjData W ((Z, X), 0) = ((Z, X), 0) := by
    refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) (funext fun l => Subtype.ext ?_)
    · change (W : M3) * Z * (W : M3)ᴴ = Z
      rw [hW', conjTranspose_smul, conjTranspose_one, smul_mul_assoc, one_mul, smul_mul_smul_comm,
        mul_one]
      change (zet * conj zet) • (Z : M3) = Z
      rw [hz, one_smul]
    · change (W : M3) * (0 : M3) * (W : M3)ᵀ = 0
      rw [mul_zero, zero_mul]
  -- the sum of the three images of `S` is zero
  have h2 : (0, S) + conjData W (0, S) + conjData W (conjData W (0, S)) = (0 : DerData) := by
    refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) (funext fun l => Subtype.ext ?_)
    · change (0 : M3) + W * (0 : M3) * (W : M3)ᴴ + W * (W * (0 : M3) * (W : M3)ᴴ) * (W : M3)ᴴ = 0
      simp
    · change (0 : M3) + 0 + 0 = 0
      simp
    · change (S l : M3) + W * (S l : M3) * (W : M3)ᵀ +
        W * (W * (S l : M3) * (W : M3)ᵀ) * (W : M3)ᵀ = 0
      rw [hW', transpose_smul, transpose_one]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
      have h3 : 1 + zet * zet + zet * (zet * (zet * zet)) = 0 := by
        linear_combination zet_sum + zet * zet_cube
      calc _ = (1 + zet * zet + zet * (zet * (zet * zet))) • (S l : M3) := by module
        _ = _ := by rw [h3, zero_smul]
  have h4 : ∀ p : DerData, ⟪cder ((Z, X), 0), cder (conjData W p)⟫ =
      ⟪cder ((Z, X), 0), cder p⟫ := fun p => by
    conv_lhs => rw [← h1]
    rw [← AdJ_act, ← AdJ_act, inner_AdJ]
  have h5 := congrArg (fun p => ⟪cder ((Z, X), 0), cder p⟫) h2
  simp only [map_add, inner_add_right, h4, map_zero, inner_zero_right] at h5
  linarith

/-- The part `m` of the Lie algebra: the orthogonal complement of `h ⊕ h'`, where `h` is the
annihilator of the pair and `h'` its centralizer. -/
noncomputable def mDer (q K : J) : Submodule ℝ DerJ := (stabDer q K ⊔ cenDer q K)ᗮ

lemma mem_mDer {D : DerJ} : D ∈ mDer q K ↔
    (∀ E ∈ stabDer q K, ⟪E, D⟫ = 0) ∧ ∀ E ∈ cenDer q K, ⟪E, D⟫ = 0 := by
  rw [mDer, ← Submodule.inf_orthogonal, Submodule.mem_inf, Submodule.mem_orthogonal,
    Submodule.mem_orthogonal]

lemma mem_mDer_map (g : F4) {D : DerJ} : AdJ g D ∈ mDer (g q) (g K) ↔ D ∈ mDer q K := by
  rw [mem_mDer, mem_mDer]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun E hE => by rw [← inner_AdJ g]; exact h1 _ ((mem_stabDer_map g).2 hE),
      fun E hE => by rw [← inner_AdJ g]; exact h2 _ ((mem_cenDer_map g).2 hE)⟩
  · rintro ⟨h1, h2⟩
    have hE' : ∀ E, AdJ g ((AdJ g).symm E) = E := (AdJ g).apply_symm_apply
    exact ⟨fun E hE => by
        rw [← hE' E, inner_AdJ]; exact h1 _ ((mem_stabDer_map g).1 (by rwa [hE'])),
      fun E hE => by
        rw [← hE' E, inner_AdJ]; exact h2 _ ((mem_cenDer_map g).1 (by rwa [hE']))⟩

/-- In the standard copy `m` consists of the derivations with the data `(0, 0, S)`. -/
lemma mDer_copy (hq : q ∈ HC) (hK : K ∈ HC) (h : IsGeneric q K) :
    mDer q K = LinearMap.range mInc := by
  ext D
  rw [mem_mDer, stabDer_copy hq hK h, cenDer_copy hq hK h]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨⟨⟨Z, X⟩, S⟩, rfl⟩ := derEquiv.surjective D
    rw [derEquiv_apply] at h1 h2 ⊢
    have h3 : ((Z, X), S) = ((Z, X), 0) + ((0, S) : DerData) :=
      Prod.ext (Prod.ext (add_zero Z).symm (add_zero X).symm) (zero_add S).symm
    have h4 : (((Z, X), 0) : DerData) = ((Z, 0), 0) + ((0, X), 0) :=
      Prod.ext (Prod.ext (add_zero Z).symm (zero_add X).symm) (add_zero 0).symm
    have h5 : ⟪cder ((Z, X), 0), cder ((Z, X), S)⟫ = 0 := by
      conv_lhs => rw [h4, map_add]
      rw [inner_add_left]
      have e1 := h2 _ ⟨Z, rfl⟩
      have e2 := h1 _ ⟨X, rfl⟩
      rw [hInc'_apply] at e1
      rw [hInc_apply] at e2
      rw [e1, e2, add_zero]
    rw [h3, map_add, inner_add_right, inner_hm, add_zero, inner_self_eq_zero] at h5
    exact ⟨S, by rw [mInc_apply, h3, map_add, h5, zero_add]⟩
  · rintro ⟨S, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨X, rfl⟩; exact inner_hm 0 X S
    · rintro _ ⟨Z, rfl⟩; exact inner_hm Z 0 S

/-! ### The centralizer on the two parts -/

/-- The data `w` belong to a diagonal form of the compact factor in the standard copy. -/
lemma PolarEig.exists_diag (h : PolarEig q K w) : ∃ g : F4, g q ∈ HC ∧ g K ∈ HC ∧
    g * Uc q K * g⁻¹ = act (dS w h.isTor, 1) := by
  obtain ⟨g, a, b, s, W, ha, hb, hs, h, h1, h2, hw⟩ := h
  obtain ⟨ht, V, hV⟩ := hw.exists_conj
  have hh : ∀ {a : M3}, a.PosDef → (a * a).IsHermitian := fun {a} ha => by
    rw [IsHermitian, conjTranspose_mul, ha.1]
  have h3 : g * Uc q K * g⁻¹ = act (W, 1) := by rw [← Uc_map, h1, h2, Uc_copy ha hb hs h]
  refine ⟨act (V⁻¹, 1) * g, ?_, ?_, ?_⟩
  · rw [F4.mul_apply, h1, act_phi _ _ (hh ha)]; exact phi_mem_HC _
  · rw [F4.mul_apply, h2, act_phi _ _ (hh hb)]; exact phi_mem_HC _
  · have h4 : act (V⁻¹, 1) * g * Uc q K * (act (V⁻¹, 1) * g)⁻¹ =
        act (V⁻¹, 1) * (g * Uc q K * g⁻¹) * (act (V⁻¹, 1))⁻¹ := by group
    rw [h4, h3, ← map_inv, ← map_mul, ← map_mul]
    congr 1
    refine Prod.ext ?_ (by simp)
    change V⁻¹ * W * V⁻¹⁻¹ = dS w ht
    rw [hV]; group

/-- The coordinates of the derivations after a conjugation. -/
noncomputable def coordE (g : F4) : Mod52 ≃ₗ[ℝ] DerJ :=
  derE.symm.trans (derEquiv.trans (AdJ g).symm)

lemma AdJ_coordE (g : F4) (m : Mod52) : AdJ g (coordE g m) = cder (derE.symm m) :=
  (AdJ g).apply_symm_apply _

lemma mem_zDer_coordE {g : F4} (ht : IsTor w) (hg : g * Uc q K * g⁻¹ = act (dS w ht, 1))
    (m : Mod52) : coordE g m ∈ zDer (Uc q K) ↔ mulV (df w) m.2 = m.2 := by
  rw [← mem_zDer_map g, hg, AdJ_coordE, mem_zDer, AdJ_act, cder_injective.eq_iff,
    ← derE.injective.eq_iff, derE_conj, derE.apply_symm_apply]
  exact ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩

/-- The number of the trivial factors on `h'`. -/
lemma card_df_inl (h : IsTor w) :
    #{j | df w (Sum.inl j) = 1} = #{k | w (k + 1) = w (k + 2)} := by
  have h4 : ∀ i j, w i * conj (w j) = 1 ↔ w i = w j := fun i j => by
    constructor
    · intro h1; linear_combination w j * h1 - w i * h.1 j
    · intro h1; rw [h1]; exact h.1 _
  rw [card_filter, card_filter, Fin.sum_univ_three, Fin.sum_univ_three]
  change (if w 0 * conj (w 1) = 1 then 1 else 0) + (if w 0 * conj (w 2) = 1 then 1 else 0) +
    (if w 1 * conj (w 2) = 1 then 1 else 0) = (if w 1 = w 2 then 1 else 0) +
    (if w 2 = w 0 then 1 else 0) + (if w 0 = w 1 then 1 else 0)
  simp only [h4, eq_comm (a := w 2) (b := w 0)]
  ring

/-- The number of the trivial factors on `m`. -/
lemma card_df_inr (h : IsTor w) :
    #{p | df w (Sum.inr p) = 1} = 3 * (#{k | w k = 1} + #{k | w k ^ 2 = 1}) := by
  obtain ⟨c0, c1, c2⟩ := h.conj_eq
  have h5 : ∀ k, conj (w k) = 1 ↔ w k = 1 := fun k => map_eq_one_iff _ (RingHom.injective _)
  rw [card_filter, card_filter, card_filter, Fintype.sum_prod_type]
  have e2 : ∀ l : Fin 3, ∑ j, (if df w (Sum.inr (l, j)) = 1 then 1 else 0) =
      ∑ k, (if w k = 1 then 1 else 0) + ∑ k, if w k ^ 2 = 1 then 1 else 0 := fun l => by
    rw [Fin.sum_univ_six, Fin.sum_univ_three, Fin.sum_univ_three]
    change (if w 0 * w 0 = 1 then 1 else 0) + (if w 0 * w 1 = 1 then 1 else 0) +
      (if w 0 * w 2 = 1 then 1 else 0) + (if w 1 * w 1 = 1 then 1 else 0) +
      (if w 1 * w 2 = 1 then 1 else 0) + (if w 2 * w 2 = 1 then 1 else 0) = _
    rw [mul_comm (w 0) (w 2), ← c0, ← c1, ← c2]
    simp only [h5, pow_two]
    ring
  simp only [e2, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Proposition 6.14**, the decomposition `f₄ = h ⊕ h' ⊕ m` for a generic pair, with the
dimensions `52 = 8 + 8 + 36`, and the fixed space of `Ad 𝒰` on `h'` and on `m`: on `h'` it has
dimension two plus two for every coincidence of two of the `w_k`, and on `m` dimension six for every
`w_k = 1` and for every `w_k² = 1`. -/
theorem weights_finrank (hg : IsGeneric q K) (hw : PolarEig q K w) :
    IsCompl (stabDer q K ⊔ cenDer q K) (mDer q K) ∧ Disjoint (stabDer q K) (cenDer q K) ∧
    Module.finrank ℝ (stabDer q K) = 8 ∧ Module.finrank ℝ (cenDer q K) = 8 ∧
    Module.finrank ℝ (mDer q K) = 36 ∧
    Module.finrank ℝ ((cenDer q K ⊓ zDer (Uc q K) : Submodule ℝ DerJ)) =
      2 + 2 * #{k | w (k + 1) = w (k + 2)} ∧
    Module.finrank ℝ ((mDer q K ⊓ zDer (Uc q K) : Submodule ℝ DerJ)) =
      6 * (#{k | w k = 1} + #{k | w k ^ 2 = 1}) := by
  obtain ⟨g, h1, h2, h3⟩ := hw.exists_diag
  have hg' := (isGeneric_map g).2 hg
  have ht := hw.isTor
  have hs : ∀ m, coordE g m ∈ stabDer q K ↔ m.1.1 = 0 ∧ m.2 = 0 := fun m => by
    rw [← mem_stabDer_map g, stabDer_copy h1 h2 hg', AdJ_coordE]
    constructor
    · rintro ⟨X, hX⟩
      rw [hInc_apply, cder_injective.eq_iff] at hX
      have : m = derE ((0, X), 0) := by rw [hX, derE.apply_symm_apply]
      rw [this]
      refine ⟨?_, funext fun i => ?_⟩
      · change (su3Equiv.symm 0).1 = 0
        rw [map_zero]; rfl
      · rcases i with k | i
        · change (su3Equiv.symm 0).2 k = 0
          rw [map_zero]; rfl
        · change symEquiv.symm 0 i.2 = 0
          rw [map_zero]; rfl
    · rintro ⟨h4, h5⟩
      refine ⟨m.1.2, ?_⟩
      rw [hInc_apply]
      congr 1
      refine Prod.ext (Prod.ext ?_ rfl) (funext fun l => ?_)
      · change 0 = su3Equiv (m.1.1, fun k => m.2 (Sum.inl k))
        rw [h4, h5]; exact (map_zero su3Equiv).symm
      · change 0 = symEquiv fun j => m.2 (Sum.inr (l, j))
        rw [h5]; exact (map_zero symEquiv).symm
  have hc : ∀ m, coordE g m ∈ cenDer q K ↔ m.1.2 = 0 ∧ ∀ p, m.2 (Sum.inr p) = 0 := fun m => by
    rw [← mem_cenDer_map g, cenDer_copy h1 h2 hg', AdJ_coordE]
    constructor
    · rintro ⟨Z, hZ⟩
      rw [hInc'_apply, cder_injective.eq_iff] at hZ
      have : m = derE ((Z, 0), 0) := by rw [hZ, derE.apply_symm_apply]
      rw [this]
      refine ⟨rfl, fun p => ?_⟩
      change symEquiv.symm 0 p.2 = 0
      rw [map_zero]; rfl
    · rintro ⟨h4, h5⟩
      refine ⟨su3Equiv (m.1.1, fun k => m.2 (Sum.inl k)), ?_⟩
      rw [hInc'_apply]
      congr 1
      refine Prod.ext (Prod.ext rfl h4.symm) (funext fun l => ?_)
      change 0 = symEquiv fun j => m.2 (Sum.inr (l, j))
      rw [show (fun j => m.2 (Sum.inr (l, j))) = 0 from funext fun j => h5 _]
      exact (map_zero symEquiv).symm
  have hm : ∀ m, coordE g m ∈ mDer q K ↔ m.1 = 0 ∧ ∀ k, m.2 (Sum.inl k) = 0 := fun m => by
    rw [← mem_mDer_map g, mDer_copy h1 h2 hg', AdJ_coordE]
    constructor
    · rintro ⟨S, hS⟩
      rw [mInc_apply, cder_injective.eq_iff] at hS
      have : m = derE (0, S) := by rw [hS, derE.apply_symm_apply]
      rw [this]
      refine ⟨Prod.ext ?_ rfl, fun k => ?_⟩
      · change (su3Equiv.symm 0).1 = 0
        rw [map_zero]; rfl
      · change (su3Equiv.symm 0).2 k = 0
        rw [map_zero]; rfl
    · rintro ⟨h4, h5⟩
      refine ⟨fun l => symEquiv fun j => m.2 (Sum.inr (l, j)), ?_⟩
      rw [mInc_apply]
      congr 1
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · change 0 = su3Equiv (m.1.1, fun k => m.2 (Sum.inl k))
        rw [show (fun k => m.2 (Sum.inl k)) = 0 from funext h5, h4]
        exact (map_zero su3Equiv).symm
      · change 0 = m.1.2
        rw [h4]; rfl
  obtain ⟨h8, h8'⟩ := cenDer_finrank hg
  have hdisj : Disjoint (stabDer q K) (cenDer q K) := by
    rw [Submodule.disjoint_def]
    intro D hD hD'
    obtain ⟨m, rfl⟩ := (coordE g).surjective D
    obtain ⟨h4, h5⟩ := (hs m).1 hD
    have : m = 0 := Prod.ext (Prod.ext h4 ((hc m).1 hD').1) h5
    rw [this, map_zero]
  have hcompl : IsCompl (stabDer q K ⊔ cenDer q K) (mDer q K) :=
    Submodule.isCompl_orthogonal _
  have h16 : Module.finrank ℝ ((stabDer q K ⊔ cenDer q K : Submodule ℝ DerJ)) = 16 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (stabDer q K) (cenDer q K)
    rw [hdisj.eq_bot, finrank_bot, h8, h8'] at this
    omega
  have h52 : Module.finrank ℝ DerJ = 52 := finrank_DerJ
  refine ⟨hcompl, hdisj, h8, h8', ?_, ?_, ?_⟩
  · have := Submodule.finrank_add_eq_of_isCompl hcompl
    omega
  · -- the part in `h'`
    let j : ((ℝ × ℝ) × (Fin 3 → ℂ)) →ₗ[ℝ] Mod52 :=
      { toFun := fun x => ((x.1, 0), Sum.elim x.2 0)
        map_add' := fun x y => Prod.ext (Prod.ext rfl (add_zero 0).symm) (funext fun i => by
          rcases i with k | i
          · rfl
          · exact (add_zero 0).symm)
        map_smul' := fun r x => Prod.ext (Prod.ext rfl (smul_zero r).symm) (funext fun i => by
          rcases i with k | i
          · rfl
          · exact (smul_zero r).symm) }
    have hj : Function.Injective j := fun x y hxy => by
      refine Prod.ext (congrArg (fun m : Mod52 => m.1.1) hxy) (funext fun k => ?_)
      exact congrArg (fun m : Mod52 => m.2 (Sum.inl k)) hxy
    have e : (cenDer q K ⊓ zDer (Uc q K) : Submodule ℝ DerJ) = (LinearMap.ker
        (LinearMap.prodMap (LinearMap.id : Module.End ℝ (ℝ × ℝ))
          (mulV fun k => df w (Sum.inl k)) - LinearMap.id)).map
        ((coordE g).toLinearMap ∘ₗ j) := by
      ext D
      obtain ⟨m, rfl⟩ := (coordE g).surjective D
      rw [Submodule.mem_inf, hc, mem_zDer_coordE ht h3, Submodule.mem_map]
      constructor
      · rintro ⟨⟨h4, h5⟩, h6⟩
        refine ⟨(m.1.1, fun k => m.2 (Sum.inl k)), ?_, ?_⟩
        · rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
          exact Prod.ext rfl (funext fun k => congrFun h6 (Sum.inl k))
        · refine congrArg (coordE g) (Prod.ext (Prod.ext rfl h4.symm) (funext fun i => ?_))
          rcases i with k | i
          · rfl
          · exact (h5 i).symm
      · rintro ⟨x, hx, hxm⟩
        have hxm' : j x = m := (coordE g).injective hxm
        rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hx
        rw [← hxm']
        refine ⟨⟨rfl, fun p => rfl⟩, funext fun i => ?_⟩
        rcases i with k | i
        · exact congrFun (congrArg Prod.snd hx) k
        · exact mul_zero _
    have hcj : Function.Injective ((coordE g).toLinearMap ∘ₗ j) := (coordE g).injective.comp hj
    rw [e, ← (Submodule.equivMapOfInjective _ hcj _).finrank_eq,
      finrank_fix_id_prodMap, card_df_inl ht, Module.finrank_prod, Module.finrank_self]
  · -- the part in `m`
    let j : (Fin 3 × Fin 6 → ℂ) →ₗ[ℝ] Mod52 :=
      { toFun := fun x => (0, Sum.elim 0 x)
        map_add' := fun x y => Prod.ext (add_zero 0).symm (funext fun i => by
          rcases i with k | i
          · exact (add_zero 0).symm
          · rfl)
        map_smul' := fun r x => Prod.ext (smul_zero r).symm (funext fun i => by
          rcases i with k | i
          · exact (smul_zero r).symm
          · rfl) }
    have hj : Function.Injective j := fun x y hxy =>
      funext fun p => congrArg (fun m : Mod52 => m.2 (Sum.inr p)) hxy
    have e : (mDer q K ⊓ zDer (Uc q K) : Submodule ℝ DerJ) = (LinearMap.ker
        (mulV (fun p => df w (Sum.inr p)) - LinearMap.id)).map ((coordE g).toLinearMap ∘ₗ j) := by
      ext D
      obtain ⟨m, rfl⟩ := (coordE g).surjective D
      rw [Submodule.mem_inf, hm, mem_zDer_coordE ht h3, Submodule.mem_map]
      constructor
      · rintro ⟨⟨h4, h5⟩, h6⟩
        refine ⟨fun p => m.2 (Sum.inr p), ?_, ?_⟩
        · rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
          exact funext fun p => congrFun h6 (Sum.inr p)
        · refine congrArg (coordE g) (Prod.ext h4.symm (funext fun i => ?_))
          rcases i with k | i
          · exact (h5 k).symm
          · rfl
      · rintro ⟨x, hx, hxm⟩
        have hxm' : j x = m := (coordE g).injective hxm
        rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hx
        rw [← hxm']
        refine ⟨⟨rfl, fun p => rfl⟩, funext fun i => ?_⟩
        rcases i with k | i
        · exact mul_zero _
        · exact congrFun hx i
    have hcj : Function.Injective ((coordE g).toLinearMap ∘ₗ j) := (coordE g).injective.comp hj
    rw [e, ← (Submodule.equivMapOfInjective _ hcj _).finrank_eq,
      finrank_fix_mulV, card_df_inr ht]
    ring

/-- **Proposition 6.14**, the three criteria. Let `(q, K)` be a generic pair whose compact factor
has the angles `t₁, t₂, t₃`. Then

* the centralizer of `𝒰` in `h'` has dimension two, the rank of `h'`, if and only if
  `t_i - t_j ∉ ℤ` for `i ≠ j`;
* `Ad 𝒰` has no fixed vector in `m` except zero if and only if `t_k ∉ ½ℤ` for all `k`;
* `dim Fix_J 𝒰 = 3` if and only if `t_k ∉ ℤ` for all `k` and `t_i - t_j ∉ ℤ` for `i ≠ j`. -/
theorem weights_criteria (hg : IsGeneric q K) {t : Fin 3 → ℝ} (hw : PolarEig q K (tor t)) :
    (Module.finrank ℝ ((cenDer q K ⊓ zDer (Uc q K) : Submodule ℝ DerJ)) = 2 ↔
      ∀ i j, i ≠ j → ¬ ∃ n : ℤ, t i - t j = n) ∧
    (mDer q K ⊓ zDer (Uc q K) = ⊥ ↔ ∀ k, ¬ ∃ n : ℤ, t k = n / 2) ∧
    (Module.finrank ℝ (LinearMap.ker (F4.toEnd (Uc q K) - 1)) = 3 ↔
      (∀ k, ¬ ∃ n : ℤ, t k = n) ∧ ∀ i j, i ≠ j → ¬ ∃ n : ℤ, t i - t j = n) := by
  obtain ⟨-, -, -, -, -, h1, h2⟩ := weights_finrank hg hw
  have e1 : (∀ i j, i ≠ j → ¬ ∃ n : ℤ, t i - t j = n) ↔ ∀ i j, i ≠ j → tor t i ≠ tor t j :=
    forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ =>
      not_congr (tor_eq_iff t i j).symm
  have e2 : (∀ k, ¬ ∃ n : ℤ, t k = n / 2) ↔ ∀ k, tor t k ^ 2 ≠ 1 :=
    forall_congr' fun k => not_congr (tor_sq_eq_one_iff t k).symm
  have e3 : (∀ k, ¬ ∃ n : ℤ, t k = n) ↔ ∀ k, tor t k ≠ 1 :=
    forall_congr' fun k => not_congr (by
      rw [tor, exp_eq_one_iff_int])
  rw [e1, e2, e3, finrank_fix_eq_three_iff hw, h1, ← ne_ratio_iff, ← Submodule.finrank_eq_zero, h2]
  refine ⟨?_, ?_, Iff.rfl⟩
  · constructor
    · intro h k hk
      have : #{k | tor t (k + 1) = tor t (k + 2)} = 0 := by omega
      rw [card_eq_zero, filter_eq_empty_iff] at this
      exact this (mem_univ k) hk
    · intro h
      rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => h k)]
  · constructor
    · intro h k hk
      have : #{k | tor t k ^ 2 = 1} = 0 := by omega
      rw [card_eq_zero, filter_eq_empty_iff] at this
      exact this (mem_univ k) hk
    · intro h
      rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => h k),
        card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ h' => h k (by rw [h', one_pow]))]

/-- **Proposition 6.14**, the torus: `𝒰(q, K)` lies in a maximal torus of `H'`. Its Lie algebra `t'`
is an abelian subspace of `h'` of dimension two that contains every element of `h'` commuting with
it, it is fixed by `Ad 𝒰`, and it is the whole centralizer of `𝒰` in `h'` if and only if
`w_i ≠ w_j` for `i ≠ j`. -/
theorem weights_torus (hg : IsGeneric q K) (hw : PolarEig q K w) :
    ∃ T : Submodule ℝ DerJ, Module.finrank ℝ T = 2 ∧ T ≤ cenDer q K ⊓ zDer (Uc q K) ∧
      (∀ D ∈ T, ∀ D' ∈ T, ⁅D, D'⁆ = 0) ∧
      (∀ D ∈ cenDer q K, (∀ D' ∈ T, ⁅D, D'⁆ = 0) → D ∈ T) ∧
      (cenDer q K ⊓ zDer (Uc q K) = T ↔ ∀ i j, i ≠ j → w i ≠ w j) := by
  obtain ⟨-, -, -, -, -, h4, -⟩ := weights_finrank hg hw
  obtain ⟨g, h1, h2, h3⟩ := hw.exists_diag
  have hg' := (isGeneric_map g).2 hg
  have ht := hw.isTor
  let j : (ℝ × ℝ) →ₗ[ℝ] DerJ := (AdJ g).symm.toLinearMap ∘ₗ hInc' ∘ₗ su3Equiv.toLinearMap ∘ₗ
    LinearMap.inl ℝ (ℝ × ℝ) (Fin 3 → ℂ)
  have hj : Function.Injective j := (AdJ g).symm.injective.comp
    (hInc'_injective.comp (su3Equiv.injective.comp LinearMap.inl_injective))
  have hT : ∀ D, D ∈ LinearMap.range j ↔ ∃ Z : su3, (∀ i j, i ≠ j → (Z : M3) i j = 0) ∧
      AdJ g D = hInc' Z := fun D => by
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨su3Equiv (x, 0), fun i j hij => ?_, (AdJ g).apply_symm_apply _⟩
      change su3Mk (x, 0) i j = 0
      fin_cases i <;> fin_cases j <;> simp [su3Mk] at hij ⊢
    · rintro ⟨Z, hZ, hD⟩
      refine ⟨(su3Equiv.symm Z).1, ?_⟩
      change (AdJ g).symm (hInc' (su3Equiv ((su3Equiv.symm Z).1, 0))) = D
      have h5 : ((su3Equiv.symm Z).1, (0 : Fin 3 → ℂ)) = su3Equiv.symm Z := by
        refine Prod.ext rfl (funext fun k => ?_)
        fin_cases k
        exacts [(hZ 0 1 (by decide)).symm, (hZ 0 2 (by decide)).symm, (hZ 1 2 (by decide)).symm]
      rw [h5, LinearEquiv.apply_symm_apply, ← hD, LinearEquiv.symm_apply_apply]
  have hc : ∀ D, D ∈ cenDer q K ↔ ∃ Z, AdJ g D = hInc' Z := fun D => by
    rw [← mem_cenDer_map g, cenDer_copy h1 h2 hg']
    exact exists_congr fun Z => eq_comm
  have hf : Module.finrank ℝ (LinearMap.range j) = 2 := by
    rw [LinearMap.finrank_range_of_inj hj, Module.finrank_prod, Module.finrank_self]
  have hle : LinearMap.range j ≤ cenDer q K ⊓ zDer (Uc q K) := fun D hD => by
    obtain ⟨Z, hZ, hDZ⟩ := (hT D).1 hD
    refine Submodule.mem_inf.2 ⟨(hc D).2 ⟨Z, hDZ⟩, ?_⟩
    rw [← mem_zDer_map g, h3, hDZ, hInc'_apply, mem_zDer_act]
    refine ⟨(conj_diag_iff ht _).2 fun i j hij => hZ i j fun h => hij (by rw [h]), fun l => ?_⟩
    change diagonal w * (0 : M3) * _ = 0
    rw [mul_zero, zero_mul]
  refine ⟨LinearMap.range j, hf, hle, ?_, ?_, ?_⟩
  · intro D hD D' hD'
    obtain ⟨Z, hZ, e⟩ := (hT D).1 hD
    obtain ⟨Z', hZ', e'⟩ := (hT D').1 hD'
    refine (AdJ g).injective ?_
    rw [AdJ_lie, e, e', map_zero, hInc'_comm]
    have hdiag : ∀ {A : M3}, (∀ i j, i ≠ j → A i j = 0) → A = diagonal fun i => A i i :=
      fun {A} hA => by
        ext i j
        by_cases hij : i = j
        · rw [hij, diagonal_apply_eq]
        · rw [hA i j hij, diagonal_apply_ne _ hij]
    rw [hdiag hZ, hdiag hZ', diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg _ (funext fun i => mul_comm _ _)
  · intro D hD hD'
    obtain ⟨Z, hZ⟩ := (hc D).1 hD
    refine (hT D).2 ⟨Z, ?_, hZ⟩
    -- the diagonal element `i diag(1, 0, -1)`
    have hI : diagonal ![Complex.I, 0, -Complex.I] ∈ su3 := by
      refine mem_su3.2 ⟨?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [diagonal]
      · rw [trace_diagonal, Fin.sum_univ_three]; simp
    have h4 := hD' ((AdJ g).symm (hInc' ⟨_, hI⟩)) ((hT _).2 ⟨⟨_, hI⟩, fun i j hij =>
      diagonal_apply_ne _ hij, LinearEquiv.apply_symm_apply _ _⟩)
    have h5 := congrArg (AdJ g) h4
    rw [AdJ_lie, hZ, LinearEquiv.apply_symm_apply, map_zero, hInc'_comm] at h5
    intro i j hij
    have h6 := congrFun (congrFun h5 i) j
    change ((Z : M3) * diagonal ![Complex.I, 0, -Complex.I]) i j =
      (diagonal ![Complex.I, 0, -Complex.I] * (Z : M3)) i j at h6
    rw [mul_diagonal, diagonal_mul, mul_comm, ← sub_eq_zero, ← sub_mul] at h6
    refine (mul_eq_zero.1 h6).resolve_left fun h7 => hij ?_
    have h8 := congrArg Complex.im h7
    clear h6 h7 hij
    revert h8
    fin_cases i <;> fin_cases j <;> norm_num
  · rw [← ne_ratio_iff]
    constructor
    · intro h k hk
      rw [h, hf] at h4
      have : #{k | w (k + 1) = w (k + 2)} = 0 := by omega
      rw [card_eq_zero, filter_eq_empty_iff] at this
      exact this (mem_univ k) hk
    · intro h
      rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => h k)] at h4
      exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hf, h4])).symm

end AlbertPairChannels
