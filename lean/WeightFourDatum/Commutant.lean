/-
"The Weight-Four Datum", Section 2.3, equation (4): the commutant of `F₄` on `𝔣₄ ⊗ V` is spanned by
the three channel projectors, it is three-dimensional, and the cross operator `Δ` generates it. That
the channels are irreducible is deduced from this in `Irreducible.lean`.

The paper gets (4) from the table of the irreducible summands and Schur's lemma. Here (4) is proved
first, and the irreducibility follows from it. Let `Φ` commute with `F₄`, and let
`G(a, b; X, Y) = ⟨Φ(X ⊗ a), Y ⊗ b⟩`. For `a = b = 1 - 3 E₀` this is a bilinear form on `𝔣₄` that is
invariant under the stabilizer of `E₀`, hence known up to two scalars (`stab_form`). Subtracting
the corresponding combination of `1` and `q* q` gives a form `G` with `G(a, a) = 0` for
`a = 1 - 3 E₀`, then for all diagonal `a` by a cyclic permutation, and then for all `a`, since an
automorphism makes `a` diagonal. So `G` is alternating in `(a, b)`, and `alternating_form` with
`stab_form` shows that it is a multiple of the form of `Δ`.
-/
import WeightFourDatum.AlternatingForms
import WeightFourDatum.SchurForm

namespace WeightFourDatum

noncomputable section

open Albert
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Invariant forms on `𝔣₄` -/

/-- The brackets and the `D_{a,b}` span `𝔣₄`, so a bilinear form is determined by its values
there. -/
lemma ext_lie_dd {M : Type*} [AddCommGroup M] [Module ℝ M] {N N' : f4 →ₗ[ℝ] f4 →ₗ[ℝ] M}
    (h : ∀ (X Y : f4) (a b : V), N ⁅X, Y⁆ (dd (a : Albert) b) = N' ⁅X, Y⁆ (dd (a : Albert) b)) :
    N = N' := by
  have h1 : ∀ X Y, N ⁅X, Y⁆ = N' ⁅X, Y⁆ := fun X Y => by
    refine LinearMap.ext fun D => ?_
    have hD : D ∈ Submodule.span ℝ (Set.range fun p : V × V => dd (p.1 : Albert) p.2) := by
      rw [settled.1]; trivial
    induction hD using Submodule.span_induction with
    | mem x hx => obtain ⟨p, rfl⟩ := hx; exact h X Y p.1 p.2
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul r x _ hx => rw [map_smul, map_smul, hx]
  refine LinearMap.ext fun W => ?_
  let t := stdOrthonormalBasis ℝ f4
  have h2 : W = -((18 : ℝ)⁻¹ • ∑ c, ⁅t c, ⁅t c, W⁆⁆) := by
    rw [sum_lie_lie, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  rw [h2]
  simp only [map_neg, map_smul, map_sum, h1]

/-- An invariant bilinear form on `𝔣₄` is a multiple of the root form. -/
theorem invariant_form {N : f4 →ₗ[ℝ] f4 →ₗ[ℝ] ℝ}
    (hN : ∀ Z X Y : f4, N ⁅Z, X⁆ Y + N X ⁅Z, Y⁆ = 0)
    (h : ∀ (g : F4) X Y, N (F4.onF g X) (F4.onF g Y) = N X Y) :
    ∃ α : ℝ, ∀ X Y, N X Y = α * inner ℝ X Y := by
  obtain ⟨α, β, hαβ⟩ := stab_form (fun Z X Y _ => hN Z X Y) (h _) (h _)
  let Z := dd (E 0) (off 1 1)
  let X := dd del9 (off 0 1)
  let Y := dd (E 0) (off 2 1)
  have k0 : ev X (E 0) = 0 := dd_W9_E0 del9_mem (off_mem_W9 1)
  have k1 : ev ⁅Z, X⁆ (E 0) = (8⁻¹ : ℝ) • off 2 1 := by
    have e1 : ev Z (E 0) = -((4⁻¹ : ℝ) • off 1 1) := dd_E0_off 1 (by decide) 1
    have e2 : ev X (off 1 1) = (2⁻¹ : ℝ) • off 2 (star (1 * 1)) := (dd_del9_off 1 1).1
    rw [ev_lie_apply, k0, map_zero, e1, map_neg, map_smul, e2, mul_one, star_one]
    module
  have k2 : ev Y (E 0) = -((4⁻¹ : ℝ) • off 2 1) := dd_E0_off 2 (by decide) 1
  have k3 : (inner ℝ ⁅Z, X⁆ Y : ℝ) = -inner ℝ X ⁅Z, Y⁆ := by
    rw [← lie_skew, inner_neg_left, inner_lie]
  have h1 := hN Z X Y
  rw [hαβ, hαβ, k0, k1, k2, k3, inner_zero_left, inner_neg_right, real_inner_smul_left,
    real_inner_smul_right, inner_off_off, ite_eq_left rfl, Oct.inner_one_one] at h1
  have hβ : β = 0 := by linarith
  exact ⟨α, fun X Y => by rw [hαβ, hβ]; ring⟩

/-! ### The form of an equivariant endomorphism -/

/-- `G(a, b; X, Y) = ⟨Φ(X ⊗ a), Y ⊗ b⟩`. -/
def form (Φ : Module.End ℝ T) : V →ₗ[ℝ] V →ₗ[ℝ] f4 →ₗ[ℝ] f4 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => (innerₗ T ∘ₗ Φ).compl₁₂ ((TensorProduct.mk ℝ f4 V).flip a)
    ((TensorProduct.mk ℝ f4 V).flip b))
    (fun a a' b => LinearMap.ext₂ fun X Y => by simp)
    (fun r a b => LinearMap.ext₂ fun X Y => by simp)
    (fun a b b' => LinearMap.ext₂ fun X Y => by simp [inner_add_right])
    (fun r a b => LinearMap.ext₂ fun X Y => by simp)

lemma form_apply (Φ : Module.End ℝ T) (a b : V) (X Y : f4) :
    form Φ a b X Y = inner ℝ (Φ (X ⊗ₜ[ℝ] a)) (Y ⊗ₜ[ℝ] b) := rfl

section Form

variable {Φ : Module.End ℝ T} (hΦ : ∀ (g : F4) (t : T), Φ (F4.onT g t) = F4.onT g (Φ t))

include hΦ

lemma form_onF (g : F4) (a b : V) (X Y : f4) :
    form Φ (F4.onV g a) (F4.onV g b) (F4.onF g X) (F4.onF g Y) = form Φ a b X Y := by
  rw [form_apply, form_apply, ← F4.onT_tmul, ← F4.onT_tmul, hΦ, F4.inner_onT]

/-- An endomorphism that commutes with `F₄` commutes with the Lie algebra `𝔣₄`. -/
lemma lieT_comm (Z : f4) (t : T) : Φ (lieT Z t) = lieT Z (Φ t) := by
  have h1 := hasDerivAt_onT Z (Φ t)
  have h2 := (LinearMap.toContinuousLinearMap Φ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_onT Z t)
  have h3 : (fun s => F4.onT (flow Z s) (Φ t)) = fun s => Φ (F4.onT (flow Z s) t) :=
    funext fun s => (hΦ _ _).symm
  rw [h3] at h1
  exact h2.unique h1

lemma form_lie (Z : f4) (a b : V) (X Y : f4) : form Φ (act Z (a : Albert)) b X Y +
    form Φ a (act Z (b : Albert)) X Y + form Φ a b ⁅Z, X⁆ Y + form Φ a b X ⁅Z, Y⁆ = 0 := by
  have h1 := lieT_skew Z (Φ (X ⊗ₜ[ℝ] a)) (Y ⊗ₜ[ℝ] b)
  rw [← lieT_comm hΦ, lieT_tmul, lieT_tmul, map_add, inner_add_left, inner_add_right] at h1
  simp only [form_apply]
  linarith

/-- If `⟨Φ(X ⊗ a), Y ⊗ a⟩ = 0` for `a = 1 - 3 E₀`, then for all `a`. -/
lemma form_self {p : V} (hp : (p : Albert) = 1 - (3 : ℝ) • E 0) (h : form Φ p p = 0) (a : V) :
    form Φ a a = 0 := by
  -- the elements `1 - 3 Eᵢ`
  have h1 : ∀ i : Fin 3, ∃ g : F4, g.1 (E 0) = E i := fun i => by
    have r1 : rot.1 (E 0) = E 2 := rot_E 2
    have r2 : rot.1 (E 2) = E 1 := rot_E 1
    fin_cases i
    · exact ⟨1, rfl⟩
    · exact ⟨rot * rot, by change rot.1 (rot.1 (E 0)) = E 1; rw [r1, r2]⟩
    · exact ⟨rot, r1⟩
  have h2 : ∀ (g : F4) (b : V), form Φ b b = 0 → form Φ (F4.onV g b) (F4.onV g b) = 0 :=
    fun g b hb => LinearMap.ext₂ fun X Y => by
      have e : ∀ X, F4.onF g (F4.onF g⁻¹ X) = X := fun X => by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      rw [← e X, ← e Y, form_onF hΦ, hb]; rfl
  have h3 : ∀ i : Fin 3, ∃ b : V, (b : Albert) = 1 - (3 : ℝ) • E i ∧ form Φ b b = 0 := fun i => by
    obtain ⟨g, hg⟩ := h1 i
    have g1 : g.1 1 = 1 := by
      have h4 : ∀ x, g.1 1 * g.1 x = g.1 x := fun x => by rw [← F4.map_mul, one_mul]
      have h5 := h4 (g⁻¹.1 1)
      rwa [F4.apply_inv, mul_one] at h5
    refine ⟨F4.onV g p, ?_, h2 g p h⟩
    rw [F4.coe_onV, hp, map_sub, map_smul, hg, g1]
  -- diagonal elements
  have h4 : ∀ (d : Fin 3 → ℝ) (b : V), (b : Albert) = diag d → form Φ b b = 0 := fun d b hb => by
    obtain ⟨p0, e0, f0⟩ := h3 0
    obtain ⟨p1, e1, f1⟩ := h3 1
    obtain ⟨p2, e2, f2⟩ := h3 2
    have h01 : p2 = -p0 - p1 := Subtype.ext (by
      change (p2 : Albert) = -(p0 : Albert) - p1
      rw [e0, e1, e2, ← sum_E, Fin.sum_univ_three]; module)
    have h02 : form Φ p1 p0 + form Φ p0 p1 = 0 := by
      rw [h01] at f2
      simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, f0, f1] at f2
      linear_combination (norm := module) f2
    have ht : d 0 + d 1 + d 2 = 0 := by
      have := b.2
      rwa [LinearMap.mem_ker, hb, tr_apply, Fin.sum_univ_three] at this
    have hb' : b = (-(3⁻¹ * (2 * d 0 + d 1))) • p0 + (-(3⁻¹ * (d 0 + 2 * d 1))) • p1 :=
      Subtype.ext (by
        change (b : Albert) = (-(3⁻¹ * (2 * d 0 + d 1))) • (p0 : Albert) +
          (-(3⁻¹ * (d 0 + 2 * d 1))) • (p1 : Albert)
        rw [hb, e0, e1]
        ext1 i <;> fin_cases i <;> simp <;> linarith)
    rw [hb']
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, f0, f1, smul_zero,
      zero_add, add_zero]
    rw [smul_comm, ← smul_add, ← smul_add, h02, smul_zero, smul_zero]
  -- the general element
  obtain ⟨g, hg, d, hd⟩ := exists_diag (a : Albert)
  let g' : F4 := ⟨LinearEquiv.ofBijective (g : Albert →ₗ[ℝ] Albert) ⟨hg.injective, hg.surjective⟩,
    hg.map_mul⟩
  have h5 := h4 d (F4.onV g' a) hd
  have h6 := h2 g'⁻¹ _ h5
  rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h6

/-- An equivariant `Φ` with `⟨Φ(X ⊗ a), Y ⊗ a⟩ = 0` is a multiple of the cross operator. -/
lemma eq_smul_cross (h : ∀ a, form Φ a a = 0) : ∃ γ : ℝ, Φ = γ • cross := by
  have hA : ∀ a b, form Φ a b = -form Φ b a := fun a b => by
    have h1 := h (a + b)
    simp only [map_add, LinearMap.add_apply, h, zero_add, add_zero] at h1
    exact eq_neg_of_add_eq_zero_left (by rwa [add_comm] at h1)
  obtain ⟨N, hN⟩ := alternating_form (form_lie hΦ) hA
  have h1 : ∀ Z X Y, N ⁅Z, X⁆ Y + N X ⁅Z, Y⁆ = 0 := fun Z X Y => by
    have h2 : N ∘ₗ (LieAlgebra.ad ℝ f4 Z : Module.End ℝ f4) +
        N.compl₂ (LieAlgebra.ad ℝ f4 Z : Module.End ℝ f4) = 0 := ext_lie_dd fun X Y a b => by
      change N ⁅Z, ⁅X, Y⁆⁆ (dd (a : Albert) b) + N ⁅X, Y⁆ ⁅Z, dd (a : Albert) b⁆ = 0
      have h3 := form_lie hΦ Z a b X Y
      rw [hN, hN, hN, hN] at h3
      rw [leibniz_lie Z X Y, lie_dd, map_add, map_add, LinearMap.add_apply]
      simp only [coe_act] at h3
      linarith
    exact LinearMap.congr_fun (LinearMap.congr_fun h2 X) Y
  have h2 : ∀ (g : F4) X Y, N (F4.onF g X) (F4.onF g Y) = N X Y := fun g X Y => by
    have hl : ∀ X Y, F4.onF g ⁅X, Y⁆ = ⁅F4.onF g X, F4.onF g Y⁆ := fun X Y => by
      refine ev_injective (LinearMap.ext fun x => ?_)
      rw [ev_lie_apply, F4.ev_onF, ev_lie_apply, F4.ev_onF, F4.ev_onF, F4.ev_onF, F4.ev_onF,
        F4.inv_apply, F4.inv_apply, map_sub]
    have h3 : N.compl₁₂ (F4.onF g) (F4.onF g) = N := ext_lie_dd fun X Y a b => by
      rw [LinearMap.compl₁₂_apply, hl, F4.onF_dd]
      have h4 := form_onF hΦ g a b X Y
      rwa [hN, hN] at h4
    exact LinearMap.congr_fun (LinearMap.congr_fun h3 X) Y
  obtain ⟨α, hα⟩ := invariant_form h1 h2
  refine ⟨2⁻¹ * α, ext_T fun X Y d u => ?_⟩
  have h3 := hN d u X Y
  rw [form_apply] at h3
  rw [h3, hα, LinearMap.smul_apply, real_inner_smul_left, inner_cross, real_inner_comm, inner_dd,
    ev_lie_apply, inner_sub_right]
  have h4 := ev_skew X (d : Albert) (ev Y u)
  have h5 := ev_skew Y (d : Albert) (ev X u)
  linear_combination (2⁻¹ * α) * (h4 - h5)

/-- An endomorphism of `𝔣₄ ⊗ V` that commutes with `F₄` is a combination of `1`, `q* q` and `Δ`. -/
lemma commutant_aux : ∃ x y z : ℝ, Φ = x • 1 + y • qq + z • cross := by
  let p : V := ⟨1 - (3 : ℝ) • E 0, by
    rw [LinearMap.mem_ker, map_sub, map_smul, tr_one, tr_apply, Fin.sum_univ_three]; simp⟩
  have hp : (p : Albert) = 1 - (3 : ℝ) • E 0 := rfl
  have hZ : ∀ Z, ev Z (E 0) = 0 → act Z (p : Albert) = 0 := fun Z hZ => Subtype.ext (by
    rw [coe_act, hp, map_sub, map_smul, hZ, ev_one]; simp)
  have hs : ∀ i, F4.onV (sgn i) p = p := fun i => Subtype.ext (by
    have e1 : (sgn i).1 1 = 1 := by rw [← sum_E, map_sum]; simp only [sgn_E]
    rw [F4.coe_onV, hp, map_sub, map_smul, sgn_E, e1])
  have hinv : ∀ i X Y, form Φ p p (F4.onF (sgn i) X) (F4.onF (sgn i) Y) = form Φ p p X Y :=
    fun i X Y => by
      have h := form_onF hΦ (sgn i) p p X Y
      rwa [hs] at h
  obtain ⟨α, β, h⟩ := stab_form (S := form Φ p p) (fun Z X Y h0 => by
    have h := form_lie hΦ Z p p X Y
    rw [hZ Z h0] at h
    simpa using h) (hinv 0) (hinv 1)
  have hpp : (inner ℝ (p : Albert) (p : Albert) : ℝ) = 6 := by
    rw [hp, inner_def, Fin.sum_univ_three]; simp; norm_num
  have hevp : ∀ X, ev X p = -((3 : ℝ) • ev X (E 0)) := fun X => by
    rw [hp, map_sub, map_smul, ev_one, zero_sub]
  -- the difference
  let Ψ : Module.End ℝ T := Φ - (6⁻¹ * α) • 1 - (9⁻¹ * β) • qq
  have hqq : ∀ (g : F4) t, qq (F4.onT g t) = F4.onT g (qq t) := fun g t => by
    have e : qq = (12 : ℝ) • Pi26 := by rw [Pi26_eq, smul_smul]; norm_num
    rw [e, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, Pi26_apply, Pi26_apply]
    simp only [F4.cross_onT, map_smul, map_sub, map_add]
  have hΨ : ∀ (g : F4) t, Ψ (F4.onT g t) = F4.onT g (Ψ t) := fun g t => by
    simp only [Ψ, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
      map_smul, hΦ, hqq]
  have h0 : form Ψ p p = 0 := LinearMap.ext₂ fun X Y => by
    have h1 := h X Y
    rw [form_apply] at h1
    rw [form_apply]
    simp only [Ψ, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, inner_sub_left,
      real_inner_smul_left, h1, inner_qq, TensorProduct.inner_tmul, LinearMap.zero_apply, hevp,
      inner_neg_neg, real_inner_smul_right]
    have h2 : (inner ℝ p p : ℝ) = 6 := hpp
    rw [h2]; ring
  obtain ⟨γ, hγ⟩ := eq_smul_cross hΨ (form_self hΨ hp h0)
  exact ⟨6⁻¹ * α, 9⁻¹ * β, γ, by rw [← hγ]; simp only [Ψ]; abel⟩

end Form

/-- Equation (4): the endomorphisms of `𝔣₄ ⊗ V` that commute with the group `F₄` are the linear
combinations of `Π₂₆`, `Π₂₇₃`, `Π₁₀₅₃`. -/
theorem commutant (Φ : Module.End ℝ T) : (∀ (g : F4) (t : T), Φ (F4.onT g t) = F4.onT g (Φ t)) ↔
    Φ ∈ Submodule.span ℝ {Pi26, Pi273, Pi1053} := by
  have hc : cross = (-9 : ℝ) • Pi26 + (-3 : ℝ) • Pi273 + Pi1053 := LinearMap.ext fun t => by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi26_apply, Pi273_apply, Pi1053_apply]
    module
  have hq : qq = (12 : ℝ) • Pi26 := by rw [Pi26_eq, smul_smul]; norm_num
  constructor
  · intro h
    obtain ⟨x, y, z, rfl⟩ := commutant_aux h
    have h1 : x • (1 : Module.End ℝ T) + y • qq + z • cross =
        (x + 12 * y - 9 * z) • Pi26 + (x - 3 * z) • Pi273 + (x + z) • Pi1053 := by
      rw [hc, hq, ← projectors.2.2.2.1]; module
    rw [h1]
    refine add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      (Submodule.smul_mem _ _ (Submodule.subset_span ?_)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ?_)) <;> simp
  · intro h g t
    induction h using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · simp only [Pi26_apply, F4.cross_onT, map_smul, map_sub, map_add]
      · simp only [Pi273_apply, F4.cross_onT, map_smul, map_sub, map_add]
      · simp only [Pi1053_apply, F4.cross_onT, map_smul, map_add]
    | zero => simp
    | add x y _ _ hx hy => rw [LinearMap.add_apply, LinearMap.add_apply, hx, hy, map_add]
    | smul r x _ hx => rw [LinearMap.smul_apply, LinearMap.smul_apply, hx, map_smul]

/-- The three projectors are linearly independent. With `commutant` this says that the algebra of
invariant endomorphisms is three-dimensional. -/
theorem projectors_independent : LinearIndependent ℝ ![Pi26, Pi273, Pi1053] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have h : ∀ {S : Submodule ℝ T} {r : ℝ}, S ≠ ⊥ → S = Module.End.eigenspace cross r →
      g 0 * ((60 : ℝ)⁻¹ * (r * r + 2 * r - 3)) + g 1 * ((-24 : ℝ)⁻¹ * (r * r + 8 * r - 9)) +
        g 2 * ((40 : ℝ)⁻¹ * (r * r + 12 * r + 27)) = 0 := by
    intro S r hS hr
    obtain ⟨t, ht, h0⟩ := (Submodule.ne_bot_iff _).1 hS
    rw [hr, Module.End.mem_eigenspace_iff] at ht
    have h1 := LinearMap.congr_fun hg t
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.zero_apply, Pi26_apply, Pi273_apply, Pi1053_apply, ht,
      map_smul] at h1
    refine (smul_eq_zero.1 ?_).resolve_right h0
    rw [← h1]; module
  have h1 := h channel_ne_bot.1 rfl
  have h2 := h channel_ne_bot.2.1 rfl
  have h3 := h channel_ne_bot.2.2 rfl
  intro i
  fin_cases i
  · change g 0 = 0; linarith
  · change g 1 = 0; linarith
  · change g 2 = 0; linarith

/-- Section 2.3: the cross operator generates the commutant, `End_{F₄}(𝔣₄ ⊗ V) = ℝ[Δ]`. -/
theorem commutant_adjoin (Φ : Module.End ℝ T) :
    (∀ (g : F4) (t : T), Φ (F4.onT g t) = F4.onT g (Φ t)) ↔ Φ ∈ Algebra.adjoin ℝ {cross} := by
  constructor
  · intro h
    have hc : cross ∈ Algebra.adjoin ℝ {cross} := Algebra.subset_adjoin rfl
    have h1 : ∀ r : ℝ, r • (1 : Module.End ℝ T) ∈ Algebra.adjoin ℝ {cross} := fun r =>
      Subalgebra.smul_mem _ (one_mem _) r
    refine Submodule.span_le (p := (Algebra.adjoin ℝ {cross}).toSubmodule).2 ?_
      ((commutant Φ).1 h)
    rintro _ (rfl | rfl | rfl)
    · exact Subalgebra.smul_mem _ (mul_mem (add_mem hc (h1 _)) (sub_mem hc (one_mem _))) _
    · exact Subalgebra.smul_mem _ (mul_mem (add_mem hc (h1 _)) (sub_mem hc (one_mem _))) _
    · exact Subalgebra.smul_mem _ (mul_mem (add_mem hc (h1 _)) (add_mem hc (h1 _))) _
  · intro h g
    induction h using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact F4.cross_onT g
    | algebraMap r => intro t; simp [Algebra.algebraMap_eq_smul_one]
    | add x y _ _ hx hy =>
      intro t; rw [LinearMap.add_apply, LinearMap.add_apply, hx, hy, map_add]
    | mul x y _ _ hx hy =>
      intro t; rw [Module.End.mul_apply, Module.End.mul_apply, hy, hx]

end

end WeightFourDatum
