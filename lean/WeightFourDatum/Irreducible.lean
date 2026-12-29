/-
"The Weight-Four Datum", Section 2.2: the channels **26**, **273**, **1053** of `𝔣₄ ⊗ V` are
irreducible representations of `F₄`, and so are `V`, `𝔣₄` and the channels **273** and **1053** of
`Λ³V`. All this follows from the commutant (4): the orthogonal projection onto an invariant subspace
commutes with `F₄`, so it is a scalar on each channel. The channel **1274** of `Λ³V` is not treated.
-/
import WeightFourDatum.Commutant
import Mathlib.RepresentationTheory.Irreducible

namespace WeightFourDatum

noncomputable section

open Albert
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section General

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ρ : Representation ℝ F4 W}

/-- The orthogonal projection onto an invariant subspace commutes with an isometric action. -/
lemma proj_comm (hρ : ∀ g x y, (inner ℝ (ρ g x) (ρ g y) : ℝ) = inner ℝ x y) {U : Submodule ℝ W}
    (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) (g : F4) (x : W) :
    U.starProjection (ρ g x) = ρ g (U.starProjection x) := by
  have h : ∀ x, ρ g (ρ g⁻¹ x) = x := fun x => by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hU g _ (Submodule.starProjection_apply_mem U x)) fun w hw => ?_
  rw [← map_sub, ← h w, hρ]
  exact Submodule.starProjection_inner_eq_zero x _ (hU _ w hw)

/-- If every equivariant endomorphism is a scalar on `S`, then `S` has no invariant subspace except
zero and `S`. -/
lemma eq_bot_or_eq (hρ : ∀ g x y, (inner ℝ (ρ g x) (ρ g y) : ℝ) = inner ℝ x y) {S : Submodule ℝ W}
    (h : ∀ Φ : Module.End ℝ W, (∀ g x, Φ (ρ g x) = ρ g (Φ x)) → ∃ r : ℝ, ∀ x ∈ S, Φ x = r • x)
    {U : Submodule ℝ W} (hUS : U ≤ S) (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) : U = ⊥ ∨ U = S := by
  obtain ⟨r, hr⟩ := h (U.starProjection : W →ₗ[ℝ] W) (proj_comm hρ hU)
  refine or_iff_not_imp_left.2 fun h0 => le_antisymm hUS fun x hx => ?_
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 h0
  have h1 : u = r • u := by
    rw [← hr u (hUS hu)]; exact (Submodule.starProjection_eq_self_iff.2 hu).symm
  have h2 : r = 1 := by
    have h3 : (r - 1) • u = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right hu0)
  have h4 : U.starProjection x = x := by have := hr x hx; rwa [h2, one_smul] at this
  exact Submodule.starProjection_eq_self_iff.1 h4

omit [FiniteDimensional ℝ W] in
/-- The representation on an invariant subspace is irreducible if the subspace is not zero and
contains no other invariant subspace. -/
lemma irreducible_sub (S : Subrepresentation ρ) (h0 : S.toSubmodule ≠ ⊥)
    (h : ∀ U ≤ S.toSubmodule, (∀ g, ∀ x ∈ U, ρ g x ∈ U) → U = ⊥ ∨ U = S.toSubmodule) :
    S.toRepresentation.IsIrreducible := by
  have key : ∀ W' : Subrepresentation S.toRepresentation, W'.toSubmodule = ⊥ ∨ W'.toSubmodule = ⊤ :=
    fun W' => by
      refine (h (W'.toSubmodule.map S.toSubmodule.subtype) (Submodule.map_subtype_le _ _)
        ?_).imp (fun h1 => ?_) fun h1 => ?_
      · rintro g _ ⟨x, hx, rfl⟩
        exact ⟨S.toRepresentation g x, W'.apply_mem_toSubmodule g hx, rfl⟩
      · refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
        have h2 : (x : W) ∈ W'.toSubmodule.map S.toSubmodule.subtype := ⟨x, hx, rfl⟩
        rw [h1] at h2
        exact Subtype.ext h2
      · rw [eq_top_iff]
        rintro ⟨x, hx⟩ -
        obtain ⟨y, hy, hxy⟩ := h1.ge hx
        rwa [← show y = ⟨x, hx⟩ from Subtype.ext hxy]
  have hn : (⊥ : Subrepresentation S.toRepresentation) ≠ ⊤ := fun h1 => h0 <| by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have h2 : (⟨x, hx⟩ : S.toSubmodule) ∈ (⊤ : Subrepresentation S.toRepresentation) := trivial
    rw [← h1] at h2
    exact congrArg Subtype.val h2
  exact { exists_pair_ne := ⟨⊥, ⊤, hn⟩
          eq_bot_or_eq_top := fun W' => (key W').imp
            (fun h1 => Subrepresentation.toSubmodule_injective h1)
            fun h1 => Subrepresentation.toSubmodule_injective h1 }

omit [FiniteDimensional ℝ W] in
/-- A representation is irreducible if it is not zero and has no invariant subspace except zero and
the whole space. -/
lemma irreducible_top (h0 : ∃ x : W, x ≠ 0)
    (h : ∀ U : Submodule ℝ W, (∀ g, ∀ x ∈ U, ρ g x ∈ U) → U = ⊥ ∨ U = ⊤) : ρ.IsIrreducible := by
  obtain ⟨x, hx⟩ := h0
  have hn : (⊥ : Subrepresentation ρ) ≠ ⊤ := fun h1 => hx <| by
    have h2 : x ∈ (⊤ : Subrepresentation ρ) := trivial
    rw [← h1] at h2
    exact h2
  exact { exists_pair_ne := ⟨⊥, ⊤, hn⟩
          eq_bot_or_eq_top := fun W' => (h W'.toSubmodule fun g x hx =>
            W'.apply_mem_toSubmodule g hx).imp
            (fun h1 => Subrepresentation.toSubmodule_injective h1)
            fun h1 => Subrepresentation.toSubmodule_injective h1 }

end General

/-! ### The channels of `𝔣₄ ⊗ V` -/

lemma qq_Ch {t : T} (ht : t ∈ Ch273 ⊔ Ch1053) : qq t = 0 := by
  rw [← ker_q] at ht
  exact qq_apply_eq_zero ht

/-- An equivariant endomorphism of `𝔣₄ ⊗ V` is a scalar on each channel. -/
lemma scalar_on {S : Submodule ℝ T} (hS : S = Ch26 ∨ S = Ch273 ∨ S = Ch1053) {Φ : Module.End ℝ T}
    (hΦ : ∀ g t, Φ (F4.onT g t) = F4.onT g (Φ t)) : ∃ r : ℝ, ∀ t ∈ S, Φ t = r • t := by
  obtain ⟨x, y, z, rfl⟩ := commutant_aux hΦ
  rcases hS with rfl | rfl | rfl
  · refine ⟨x + 12 * y - 9 * z, fun t ht => ?_⟩
    have h : qq t = (12 : ℝ) • t := by
      have h1 := isProj_Pi26.map_id t ht
      rw [Pi26_eq, LinearMap.smul_apply] at h1
      rw [← h1, smul_smul, h1]; norm_num
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, mem_Ch26.1 ht, h]
    module
  · refine ⟨x - 3 * z, fun t ht => ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, mem_Ch273.1 ht,
      qq_Ch (Submodule.mem_sup_left ht)]
    module
  · refine ⟨x + z, fun t ht => ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, mem_Ch1053.1 ht,
      qq_Ch (Submodule.mem_sup_right ht)]
    module

/-- The channels **26**, **273**, **1053** of `𝔣₄ ⊗ V` contain no invariant subspace except zero
and themselves. -/
theorem channel_sub {S U : Submodule ℝ T} (hS : S = Ch26 ∨ S = Ch273 ∨ S = Ch1053) (hUS : U ≤ S)
    (hU : ∀ g, ∀ t ∈ U, F4.onT g t ∈ U) : U = ⊥ ∨ U = S :=
  eq_bot_or_eq F4.inner_onT (fun _ hΦ => scalar_on hS hΦ) hUS hU

/-- The eigenspace of `Δ` for `r`, as a subrepresentation of `𝔣₄ ⊗ V`. -/
def repT (r : ℝ) : Subrepresentation F4.onT :=
  ⟨Module.End.eigenspace cross r, fun g t ht => by
    rw [Module.End.mem_eigenspace_iff] at ht ⊢
    rw [F4.cross_onT, ht, map_smul]⟩

/-- The eigenspace of `Ω` for `r`, as a subrepresentation of `Λ³V`. -/
def repL (r : ℝ) : Subrepresentation F4.onL :=
  ⟨Module.End.eigenspace Om r, fun g x hx => by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [Om_onL, hx, map_smul]⟩

/-- The three summands in (1) are irreducible: the channels **26**, **273**, **1053** of `𝔣₄ ⊗ V`,
the eigenspaces of `Δ` for `-9`, `-3`, `1`, are irreducible representations of `F₄`. -/
theorem irreducible_channels : (repT (-9)).toRepresentation.IsIrreducible ∧
    (repT (-3)).toRepresentation.IsIrreducible ∧ (repT 1).toRepresentation.IsIrreducible :=
  ⟨irreducible_sub _ channel_ne_bot.1 fun _ h h' => channel_sub (.inl rfl) h h',
    irreducible_sub _ channel_ne_bot.2.1 fun _ h h' => channel_sub (.inr (.inl rfl)) h h',
    irreducible_sub _ channel_ne_bot.2.2 fun _ h h' => channel_sub (.inr (.inr rfl)) h h'⟩

/-! ### The channels of `Λ³V` -/

/-- The channels **273** and **1053** of `Λ³V`, the eigenspaces of `Ω` for `-6` and `-2`, are
irreducible representations of `F₄`. By Theorem 5.3 they are isomorphic to the channels of
`𝔣₄ ⊗ V` with the same name. -/
theorem irreducible_La : (repL (-6)).toRepresentation.IsIrreducible ∧
    (repL (-2)).toRepresentation.IsIrreducible := by
  have key : ∀ {r : ℝ} {S : Submodule ℝ T}, r ≠ 0 → (S = Ch26 ∨ S = Ch273 ∨ S = Ch1053) → S ≠ ⊥ →
      (Module.End.eigenspace Om r).map ObL = S → (repL r).toRepresentation.IsIrreducible := by
    intro r S hr hS hS0 hmap
    have hinj : ∀ x ∈ Module.End.eigenspace Om r, ObL x = 0 → x = 0 := fun x hx h =>
      inj_ObL hr (Module.End.mem_eigenspace_iff.1 hx) h
    refine irreducible_sub _ (fun h => hS0 ?_) fun U hU hUg => ?_
    · change Module.End.eigenspace Om r = ⊥ at h
      rw [← hmap, h, Submodule.map_bot]
    · change U ≤ Module.End.eigenspace Om r at hU
      change U = ⊥ ∨ U = Module.End.eigenspace Om r
      have h1 : U.map ObL ≤ S := hmap ▸ Submodule.map_mono hU
      refine (channel_sub hS h1 ?_).imp (fun h2 => ?_) fun h2 => le_antisymm hU fun x hx => ?_
      · rintro g _ ⟨x, hx, rfl⟩
        exact ⟨F4.onL g x, hUg g x hx, ObL_onL g x⟩
      · refine (Submodule.eq_bot_iff _).2 fun x hx => hinj x (hU hx) ?_
        have h3 : ObL x ∈ U.map ObL := ⟨x, hx, rfl⟩
        rwa [h2] at h3
      · have h3 : ObL x ∈ U.map ObL := by rw [h2, ← hmap]; exact ⟨x, hx, rfl⟩
        obtain ⟨u, hu, hux⟩ := h3
        have h4 := hinj (u - x) (sub_mem (hU hu) hx) (by rw [map_sub, hux, sub_self])
        rwa [← sub_eq_zero.1 h4]
  exact ⟨key (by norm_num) (.inr (.inl rfl)) channel_ne_bot.2.1 map_ObL_channels.1,
    key (by norm_num) (.inr (.inr rfl)) channel_ne_bot.2.2 map_ObL_channels.2.1⟩

/-! ### `V` and `𝔣₄` -/

/-- `V` is an irreducible representation of `F₄`. -/
theorem irreducible_V : F4.onV.IsIrreducible := by
  have e1 : ∀ t, LinearMap.adjoint q (q t) = qq t := fun t => rfl
  have e2 : ∀ v, q (LinearMap.adjoint q v) = (12 : ℝ) • v := fun v =>
    LinearMap.congr_fun q_adjoint_q v
  have hinj : ∀ v, LinearMap.adjoint q v = 0 → v = 0 := fun v h => by
    have h1 := e2 v
    rw [h, map_zero, eq_comm, smul_eq_zero] at h1
    exact h1.resolve_left (by norm_num)
  have hqq : ∀ (g : F4) t, qq (F4.onT g t) = F4.onT g (qq t) := fun g t => by
    have e : qq = (12 : ℝ) • Pi26 := by rw [Pi26_eq, smul_smul]; norm_num
    have h : qq ∈ Submodule.span ℝ {Pi26, Pi273, Pi1053} := by
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    exact (commutant qq).2 h g t
  have hg : ∀ (g : F4) (v : V), LinearMap.adjoint q (F4.onV g v) =
      F4.onT g (LinearMap.adjoint q v) := fun g v => by
      obtain ⟨t, rfl⟩ := q_surjective v
      rw [← F4.q_onT, e1, e1, hqq]
  have hm : ∀ v, LinearMap.adjoint q v ∈ Ch26 := fun v => by
    obtain ⟨t, rfl⟩ := q_surjective v
    rw [e1, mem_Ch26, ← Module.End.mul_apply, cross_mul_qq, LinearMap.smul_apply]
  refine irreducible_top ⟨⟨E 1 - E 2, ?_⟩, fun h => ?_⟩ fun U hU => ?_
  · rw [LinearMap.mem_ker, map_sub, tr_apply, tr_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp
  · have h1 := congrArg (fun v : V => Albert.d (v : Albert) 1) h
    simp at h1
  · refine (channel_sub (U := U.map (LinearMap.adjoint q)) (.inl rfl) ?_ ?_).imp (fun h2 => ?_)
      fun h2 => eq_top_iff.2 fun v _ => ?_
    · rintro _ ⟨v, -, rfl⟩; exact hm v
    · rintro g _ ⟨v, hv, rfl⟩
      exact ⟨F4.onV g v, hU g v hv, hg g v⟩
    · refine (Submodule.eq_bot_iff _).2 fun v hv => hinj v ?_
      have h3 : LinearMap.adjoint q v ∈ U.map (LinearMap.adjoint q) := ⟨v, hv, rfl⟩
      rwa [h2] at h3
    · obtain ⟨u, hu, huv⟩ := h2.ge (hm v)
      have h4 := hinj (u - v) (by rw [map_sub, huv, sub_self])
      rwa [← sub_eq_zero.1 h4]

/-- `𝔣₄` is an irreducible representation of `F₄`. -/
theorem irreducible_f4 : F4.onF.IsIrreducible := by
  refine irreducible_top (Module.finrank_pos_iff_exists_ne_zero.1
    (by rw [finrank_f4]; norm_num : 0 < Module.finrank ℝ f4)) fun U hU => ?_
  refine eq_bot_or_eq F4.inner_onF (fun Φ hΦ => ?_) le_top hU
  have hl : ∀ Z X, Φ ⁅Z, X⁆ = ⁅Z, Φ X⁆ := fun Z X => by
    have h1 := hasDerivAt_onF Z (Φ X)
    have h2 := (LinearMap.toContinuousLinearMap Φ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_onF Z X)
    have h3 : (fun s => F4.onF (flow Z s) (Φ X)) = fun s => Φ (F4.onF (flow Z s) X) :=
      funext fun s => (hΦ _ _).symm
    rw [h3] at h1
    exact h2.unique h1
  obtain ⟨α, hα⟩ := invariant_form (N := innerₗ f4 ∘ₗ Φ)
    (fun Z X Y => by
      change (inner ℝ (Φ ⁅Z, X⁆) Y : ℝ) + inner ℝ (Φ X) ⁅Z, Y⁆ = 0
      rw [hl, ← lie_skew, inner_neg_left, inner_lie]; ring)
    fun g X Y => by
      change (inner ℝ (Φ (F4.onF g X)) (F4.onF g Y) : ℝ) = inner ℝ (Φ X) Y
      rw [hΦ, F4.inner_onF]
  refine ⟨α, fun X _ => ext_inner_right ℝ fun Y => ?_⟩
  rw [real_inner_smul_left]; exact hα X Y

end

end WeightFourDatum
