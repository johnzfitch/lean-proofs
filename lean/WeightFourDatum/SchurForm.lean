/-
"The Weight-Four Datum", Theorem 5.3 with its scalars, and what follows for Theorems 5.5 and 7.2.

The channels are eigenspaces of `Δ` and `Ω`, which commute with the group `F₄` and with its Lie
algebra, so they are invariant (`channels_invariant`). On the channels **273** and **1053** of `Λ³V`
the map `𝒪` multiplies the norm by `√(3/2)` and `√(1/2)` (`norm_ObL_channels`). Dividing by these
numbers gives equivariant isometries onto the channels with the same name in `𝔣₄ ⊗ V`, and
with these identifications `𝒪 = √(3/2) · id ⊕ √(1/2) · id ⊕ 0` (`schur_form`). The paper gets this
form, without the values, from Schur's lemma.
-/
import WeightFourDatum.GroupHom
import WeightFourDatum.TwoFields
import WeightFourDatum.Witness

namespace WeightFourDatum

noncomputable section

open Albert LinearMap
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The action of `F₄` on `Λ³V` -/

/-- The action of `F₄` on `Λ³V`. -/
def F4.onL : Representation ℝ F4 (⋀[ℝ]^3 V) where
  toFun g := exteriorPower.map 3 (F4.onV g)
  map_one' := by rw [map_one, Module.End.one_eq_id, exteriorPower.map_id]; rfl
  map_mul' g h := by
    rw [_root_.map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, exteriorPower.map_comp]

@[simp] lemma F4.onL_wedge (g : F4) (a b c : V) :
    F4.onL g (wedge a b c) = wedge (F4.onV g a) (F4.onV g b) (F4.onV g c) := by
  change exteriorPower.map 3 (F4.onV g) (wedge a b c) = _
  rw [wedge, exteriorPower.map_apply_ιMulti]
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

/-- Lemma 5.1: `𝒪`, as a map on `Λ³V`, commutes with the group `F₄`. -/
theorem ObL_onL (g : F4) (x : ⋀[ℝ]^3 V) : ObL (F4.onL g x) = F4.onT g (ObL x) := by
  have h : ObL ∘ₗ F4.onL g = F4.onT g ∘ₗ ObL := wedge_ext fun a b c => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, F4.onL_wedge, ObL_wedge, ObL_wedge, F4.onT_Ob]
  exact LinearMap.congr_fun h x

/-- `F₄` acts on `𝔣₄ ⊗ V` by isometries. -/
lemma F4.inner_onT (g : F4) (s t : T) : (inner ℝ (F4.onT g s) (F4.onT g t) : ℝ) = inner ℝ s t := by
  have h1 : LinearMap.adjoint (F4.onT g) ∘ₗ F4.onT g = LinearMap.id := ext_T fun X Y d u => by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, F4.onT_tmul, F4.onT_tmul,
      TensorProduct.inner_tmul, F4.inner_onF, LinearMap.id_apply, TensorProduct.inner_tmul]
    exact congrArg _ (F4.inner_map g d u)
  rw [← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, h1, LinearMap.id_apply]

/-- `F₄` acts on `Λ³V` by isometries. -/
lemma F4.inner_onL (g : F4) (x y : ⋀[ℝ]^3 V) :
    (inner ℝ (F4.onL g x) (F4.onL g y) : ℝ) = inner ℝ x y := by
  have h1 : LinearMap.adjoint (F4.onL g) ∘ₗ F4.onL g = LinearMap.id :=
    ext_wedge fun a b c a' b' c' => by
      have h2 : ∀ u v : V, (inner ℝ (F4.onV g u) (F4.onV g v) : ℝ) = inner ℝ u v :=
        fun u v => F4.inner_map g u v
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, F4.onL_wedge, F4.onL_wedge,
        inner_wedge, LinearMap.id_apply, inner_wedge]
      simp only [h2]
  rw [← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, h1, LinearMap.id_apply]

/-- `Ω` commutes with the group `F₄`. -/
theorem Om_onL (g : F4) (x : ⋀[ℝ]^3 V) : Om (F4.onL g x) = F4.onL g (Om x) := by
  have h : ∀ x y : ⋀[ℝ]^3 V, (inner ℝ (Om x) y : ℝ) = -4 * inner ℝ (ObL x) (ObL y) :=
    fun x y => by
      rw [← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, adjoint_ObL_comp,
        LinearMap.smul_apply, real_inner_smul_left]
      ring
  refine ext_inner_right ℝ fun y => ?_
  obtain ⟨z, rfl⟩ : ∃ z, F4.onL g z = y := ⟨F4.onL g⁻¹ y, by
    rw [← Module.End.mul_apply, ← _root_.map_mul, mul_inv_cancel, map_one, Module.End.one_apply]⟩
  rw [F4.inner_onL, h, h, ObL_onL, ObL_onL, F4.inner_onT]

/-- The six channels are invariant under the group `F₄` and under the Lie algebra `𝔣₄`. -/
theorem channels_invariant :
    (∀ S ∈ ({Ch26, Ch273, Ch1053} : Set (Submodule ℝ T)),
      (∀ g, ∀ t ∈ S, F4.onT g t ∈ S) ∧ ∀ Z, ∀ t ∈ S, lieT Z t ∈ S) ∧
    ∀ S ∈ ({La273, La1053, La1274} : Set (Submodule ℝ (⋀[ℝ]^3 V))),
      (∀ g, ∀ x ∈ S, F4.onL g x ∈ S) ∧ ∀ Z, ∀ x ∈ S, lieL Z x ∈ S := by
  have h1 : ∀ r : ℝ, (∀ g, ∀ t ∈ Module.End.eigenspace cross r,
      F4.onT g t ∈ Module.End.eigenspace cross r) ∧
      ∀ Z, ∀ t ∈ Module.End.eigenspace cross r, lieT Z t ∈ Module.End.eigenspace cross r := by
    refine fun r => ⟨fun g t ht => ?_, fun Z t ht => ?_⟩ <;>
      rw [Module.End.mem_eigenspace_iff] at ht ⊢
    · rw [F4.cross_onT, ht, map_smul]
    · rw [← lieT_cross, ht, map_smul]
  have h2 : ∀ r : ℝ, (∀ g, ∀ x ∈ Module.End.eigenspace Om r,
      F4.onL g x ∈ Module.End.eigenspace Om r) ∧
      ∀ Z, ∀ x ∈ Module.End.eigenspace Om r, lieL Z x ∈ Module.End.eigenspace Om r := by
    refine fun r => ⟨fun g x hx => ?_, fun Z x hx => ?_⟩ <;>
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
    · rw [Om_onL, hx, map_smul]
    · rw [← lieL_Om, hx, map_smul]
  constructor
  · rintro S (rfl | rfl | rfl)
    exacts [h1 _, h1 _, h1 _]
  · rintro S (rfl | rfl | rfl)
    exacts [h2 _, h2 _, h2 _]

/-! ### Theorem 5.3 -/

/-- If `𝒪` maps `S` onto `R` and multiplies the squared norm by `s > 0` there, then `𝒪 = √s φ` on
`S` for an isometry `φ` of `S` onto `R`. -/
lemma exists_isometry {S : Submodule ℝ (⋀[ℝ]^3 V)} {R : Submodule ℝ T} (hS : S.map ObL = R) {s : ℝ}
    (hs : 0 < s) (hn : ∀ x ∈ S, ‖ObL x‖ ^ 2 = s * ‖x‖ ^ 2) :
    ∃ φ : S ≃ₗᵢ[ℝ] R, ∀ x : S, ObL x = √s • (φ x : T) := by
  have h0 : √s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hm : ∀ x ∈ S, ((√s)⁻¹ • ObL) x ∈ R := fun x hx =>
    R.smul_mem _ (hS ▸ Submodule.mem_map_of_mem hx)
  have hnorm : ∀ x : S, ‖((√s)⁻¹ • ObL).restrict hm x‖ = ‖x‖ := fun x => by
    change ‖(√s)⁻¹ • ObL x‖ = ‖(x : ⋀[ℝ]^3 V)‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_smul, mul_pow, hn x x.2, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hs.le,
      inv_mul_cancel_left₀ hs.ne']
  let f : S →ₗᵢ[ℝ] R := ⟨((√s)⁻¹ • ObL).restrict hm, hnorm⟩
  refine ⟨LinearIsometryEquiv.ofSurjective f fun t => ?_, fun x => ?_⟩
  · obtain ⟨x, hx, h⟩ : (t : T) ∈ S.map ObL := hS ▸ t.2
    refine ⟨√s • ⟨x, hx⟩, Subtype.ext ?_⟩
    change (√s)⁻¹ • ObL (√s • x) = t
    rw [map_smul, smul_smul, inv_mul_cancel₀ h0, one_smul, h]
  · change ObL x = √s • ((√s)⁻¹ • ObL x)
    rw [smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- Theorem 5.3, the Schur form: there are isometries `φ` and `ψ` from the channels **273** and
**1053** of `Λ³V` onto the channels of the same name in `𝔣₄ ⊗ V`, equivariant under the group `F₄`,
such that `𝒪 = α φ` on the first, `𝒪 = β ψ` on the second and `𝒪 = 0` on the **1274**. The scalars
are `α = √(3/2)` and `β = √(1/2)`. -/
theorem schur_form : ∃ (φ : La273 ≃ₗᵢ[ℝ] Ch273) (ψ : La1053 ≃ₗᵢ[ℝ] Ch1053),
    (∀ x : La273, ObL x = √(3 / 2) • (φ x : T)) ∧
    (∀ x : La1053, ObL x = √(1 / 2) • (ψ x : T)) ∧ (∀ x ∈ La1274, ObL x = 0) ∧
    (∀ (g : F4) (x y : La273), (y : ⋀[ℝ]^3 V) = F4.onL g x → (φ y : T) = F4.onT g (φ x)) ∧
    ∀ (g : F4) (x y : La1053), (y : ⋀[ℝ]^3 V) = F4.onL g x → (ψ y : T) = F4.onT g (ψ x) := by
  obtain ⟨φ, hφ⟩ := exists_isometry map_ObL_channels.1 (s := 3 / 2) (by norm_num)
    fun x hx => (norm_ObL_channels x).1 hx
  obtain ⟨ψ, hψ⟩ := exists_isometry map_ObL_channels.2.1 (s := 1 / 2) (by norm_num)
    fun x hx => (norm_ObL_channels x).2.1 hx
  have key : ∀ {s : ℝ}, 0 < s → ∀ {u w : T} {x y : ⋀[ℝ]^3 V} (g : F4), ObL x = √s • u →
      ObL y = √s • w → y = F4.onL g x → w = F4.onT g u := fun {s} hs {u w x y} g h1 h2 h => by
    rw [h, ObL_onL, h1, map_smul] at h2
    exact (smul_right_injective T (Real.sqrt_pos.2 hs).ne' h2).symm
  exact ⟨φ, ψ, hφ, hψ, fun x hx => by rwa [← ker_ObL, LinearMap.mem_ker] at hx,
    fun g x y h => key (by norm_num) g (hφ x) (hφ y) h,
    fun g x y h => key (by norm_num) g (hψ x) (hψ y) h⟩

/-! ### Theorems 5.5 and 7.2 -/

lemma channel_ne_bot : Ch26 ≠ ⊥ ∧ Ch273 ≠ ⊥ ∧ Ch1053 ≠ ⊥ := by
  have h : ∀ {S : Submodule ℝ T} {n : ℕ}, Module.finrank ℝ S = n → n ≠ 0 → S ≠ ⊥ :=
    fun {S n} h hn h' => hn (by rw [← h, h', finrank_bot])
  exact ⟨h finrank_channels.1 (by norm_num), h finrank_channels.2.1 (by norm_num),
    h finrank_channels.2.2 (by norm_num)⟩

/-- Theorem 5.5: for the witness, `η = M₁/M₀ = -½`. -/
theorem witness_eta : (inner ℝ (Ob wa wb wc) (cross (Ob wa wb wc)) : ℝ) / ‖Ob wa wb wc‖ ^ 2 =
    -1 / 2 := by
  rw [witness_moments.1, witness_moments.2]; norm_num

/-- Theorem 5.5: the projected obstructions `d₂₇₃ = Π₂₇₃ 𝒪` and `d₁₀₅₃ = Π₁₀₅₃ 𝒪` are not zero. -/
theorem projected_ne_zero : Pi273 ∘ₗ ObL ≠ 0 ∧ Pi1053 ∘ₗ ObL ≠ 0 := by
  constructor <;> intro h
  · exact channel_ne_bot.2.1 (by rw [← range_projected.1, h, LinearMap.range_zero])
  · exact channel_ne_bot.2.2 (by rw [← range_projected.2, h, LinearMap.range_zero])

/-- Theorem 7.2, "in particular": the projections of the hook part to the three channels are onto,
hence not zero. -/
theorem hook_projected : LinearMap.range (Pi26 ∘ₗ Bhook) = Ch26 ∧
    LinearMap.range (Pi273 ∘ₗ Bhook) = Ch273 ∧ LinearMap.range (Pi1053 ∘ₗ Bhook) = Ch1053 ∧
    Pi26 ∘ₗ Bhook ≠ 0 ∧ Pi273 ∘ₗ Bhook ≠ 0 ∧ Pi1053 ∘ₗ Bhook ≠ 0 := by
  have h : ∀ {P : Module.End ℝ T} {S : Submodule ℝ T}, LinearMap.IsProj S P →
      LinearMap.range (P ∘ₗ Bhook) = S := fun {P S} hP => by
    rw [LinearMap.range_comp, range_Bhook, Submodule.map_top, hP.range]
  have h' : ∀ {P : Module.End ℝ T} {S : Submodule ℝ T}, LinearMap.IsProj S P → S ≠ ⊥ →
      P ∘ₗ Bhook ≠ 0 := fun {P S} hP hS h0 => hS (by rw [← h hP, h0, LinearMap.range_zero])
  exact ⟨h isProj_Pi26, h isProj_Pi273, h isProj_Pi1053, h' isProj_Pi26 channel_ne_bot.1,
    h' isProj_Pi273 channel_ne_bot.2.1, h' isProj_Pi1053 channel_ne_bot.2.2⟩

end

end WeightFourDatum
