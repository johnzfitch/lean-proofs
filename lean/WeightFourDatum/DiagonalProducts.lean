/-
"The Weight-Four Datum", Lemma 4.1, the sentence on the mixed products `A × X` and the diagonal
products `A × A`.

The mixed product `A_D(0) X_c` is linear in `D ⊗ c`, so its values are the sum of the images of the
three channels **26**, **273**, **1053** of `𝔣₄ ⊗ V` (`range_mixedAX`). The diagonal product
`A_D(1) A_E` is a bilinear map on `𝔣₄` that commutes with `F₄`. Such a map with values in a
representation on which the Casimir operator is a scalar `l` is zero if it is symmetric and `l` is
not `0`, `26` or `40` (`HasCasimir.hom_symF`), and if it is alternating and `l` is not `18` or `36`
(`HasCasimir.hom_altF`). These are the values of `C₂` on `Sym² 𝔣₄ = 1 ⊕ 324 ⊕ V_{2ω₁}` and on
`Λ² 𝔣₄ = 52 ⊕ 1274`. The values `24` and `32` of the **273** and of the **1053** of `𝔣₄ ⊗ V` are
not among them, so every equivariant map from the span of the diagonal products to one of these
two channels is zero (`diag_no_273`, `diag_no_1053`): the only module of dimension 1053 that
`A × A` can contain is `V_{2ω₁}`, with `C₂ = 40`.

For the symmetric maps we use `symSq_eq_zero`. For an alternating map `B` and an orthonormal basis
`T_c` of `𝔣₄` one has `2 ∑ B([T_c, Y], [T_c, Z]) = ∑ B(T_c, [[Y, Z], T_c])`, by the Jacobi
identity, and the right side is an equivariant map on `𝔣₄` applied to `[Y, Z]`.
-/
import WeightFourDatum.CompositeSpan

namespace WeightFourDatum

noncomputable section

open Albert VertexAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Bilinear maps on `𝔣₄` -/

section Algebraic

variable {κ : Type*} [Fintype κ] (t : OrthonormalBasis κ ℝ f4)
variable {M : Type*} [AddCommGroup M] [Module ℝ M] {τ : f4 → Module.End ℝ M} {l : ℝ}

/-- The Casimir operator on a bilinear map `B` that commutes with the action:
`∑ B([T_c, X], [T_c, Y]) = (36 - l)/2 B(X, Y)`. -/
lemma sum_lie_bil {B : f4 →ₗ[ℝ] f4 →ₗ[ℝ] M}
    (h : ∀ Z X Y, τ Z (B X Y) = B ⁅Z, X⁆ Y + B X ⁅Z, Y⁆)
    (hr : ∀ r, ∑ c, τ (t c) (τ (t c) r) = -l • r) (X Y : f4) :
    ∑ c, B ⁅t c, X⁆ ⁅t c, Y⁆ = ((36 - l) / 2 : ℝ) • B X Y := by
  have h2 : ∀ c, τ (t c) (τ (t c) (B X Y)) = B ⁅t c, ⁅t c, X⁆⁆ Y +
      (2 : ℝ) • B ⁅t c, X⁆ ⁅t c, Y⁆ + B X ⁅t c, ⁅t c, Y⁆⁆ := fun c => by
    rw [h, map_add, h, h]; module
  have h3 := hr (B X Y)
  rw [Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← LinearMap.sum_apply, ← map_sum, ← map_sum, sum_lie_lie, sum_lie_lie, ← Finset.smul_sum]
    at h3
  simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply] at h3
  linear_combination (norm := module) (2⁻¹ : ℝ) • h3

/-- A symmetric bilinear map on `𝔣₄` that commutes with the action is zero if `l` is not `0`, `26`
or `40`. -/
lemma hom_symF {B : f4 →ₗ[ℝ] f4 →ₗ[ℝ] M} (hB : ∀ X Y, B X Y = B Y X)
    (h : ∀ Z X Y, τ Z (B X Y) = B ⁅Z, X⁆ Y + B X ⁅Z, Y⁆)
    (hr : ∀ r, ∑ c, τ (t c) (τ (t c) r) = -l • r) (h0 : l ≠ 0) (h26 : l ≠ 26) (h40 : l ≠ 40) :
    B = 0 := by
  have h1 := sum_lie_bil t h hr
  refine LinearMap.ext₂ fun X Y => ?_
  simp only [LinearMap.zero_apply]
  refine (Module.forall_dual_apply_eq_zero_iff ℝ (B X Y)).1 fun φ => ?_
  let S : Module.End ℝ f4 := ∑ c, (LinearMap.toSpanSingleton ℝ f4 (t c)) ∘ₗ φ ∘ₗ B.flip (t c)
  have hSd : ∀ X, S X = ∑ c, φ (B X (t c)) • t c := fun X => by
    simp only [S, LinearMap.sum_apply]; rfl
  have hS : ∀ X Y, (inner ℝ (S X) Y : ℝ) = φ (B X Y) := fun X Y => by
    conv_rhs => rw [← t.sum_repr Y, map_sum, map_sum]
    rw [hSd, sum_inner]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [real_inner_smul_left, map_smul, map_smul, smul_eq_mul, t.repr_apply_apply, mul_comm]
  have hsym : ∀ X Y, (inner ℝ (S X) Y : ℝ) = inner ℝ X (S Y) := fun X Y => by
    rw [hS, real_inner_comm (S Y) X, hS, hB]
  have hν : ∀ X, ∑ c, ⁅t c, S ⁅t c, X⁆⁆ = -(((36 - l) / 2) • S X) := fun X => by
    refine ext_inner_right ℝ fun Y => ?_
    have h3 : ∀ c, (inner ℝ ⁅t c, S ⁅t c, X⁆⁆ Y : ℝ) = -φ (B ⁅t c, X⁆ ⁅t c, Y⁆) :=
      fun c => by rw [← lie_skew, inner_neg_left, inner_lie, hS]
    rw [sum_inner, Finset.sum_congr rfl fun c _ => h3 c, Finset.sum_neg_distrib, ← map_sum, h1,
      map_smul, inner_neg_left, real_inner_smul_left, hS, smul_eq_mul]
  have h4 := symSq_eq_zero t hsym hν (fun h => h0 (by linarith)) (fun h => h26 (by linarith))
    (fun h => h40 (by linarith))
  rw [← hS, h4, LinearMap.zero_apply, inner_zero_left]

/-- An alternating bilinear map on `𝔣₄` that commutes with the action is zero if `l` is not `18`
or `36`. -/
lemma hom_altF {B : f4 →ₗ[ℝ] f4 →ₗ[ℝ] M} (hB : ∀ X Y, B X Y = -B Y X)
    (h : ∀ Z X Y, τ Z (B X Y) = B ⁅Z, X⁆ Y + B X ⁅Z, Y⁆)
    (hr : ∀ r, ∑ c, τ (t c) (τ (t c) r) = -l • r) (h18 : l ≠ 18) (h36 : l ≠ 36) : B = 0 := by
  have h1 := sum_lie_bil t h hr
  -- the contraction of `B` with the bracket
  let G : f4 →ₗ[ℝ] M :=
    ∑ c, B (t c) ∘ₗ (LieAlgebra.ad ℝ f4 : f4 →ₗ[ℝ] Module.End ℝ f4).flip (t c)
  have hG : ∀ W, G W = ∑ c, B (t c) ⁅W, t c⁆ := fun W => by
    simp only [G, LinearMap.sum_apply]; rfl
  -- a bracket moves from one factor to the other
  have key : ∀ Z W : f4, ∑ c, B ⁅Z, t c⁆ ⁅W, t c⁆ = -∑ c, B (t c) ⁅W, ⁅Z, t c⁆⁆ := fun Z W =>
    sum_transpose_lie t (B.compl₂ (LieAlgebra.ad ℝ f4 W)) Z
  have e1 : ∀ Y Z : f4, ∑ c, B ⁅t c, Y⁆ ⁅t c, Z⁆ = -∑ c, B (t c) ⁅Z, ⁅Y, t c⁆⁆ := fun Y Z => by
    rw [← key Y Z]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← lie_skew Y (t c), ← lie_skew Z (t c), map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  have e2 : ∀ Y Z : f4, (2 : ℝ) • ∑ c, B ⁅t c, Y⁆ ⁅t c, Z⁆ = G ⁅Y, Z⁆ := fun Y Z => by
    have a1 := e1 Y Z
    have a2 : ∑ c, B ⁅t c, Y⁆ ⁅t c, Z⁆ = ∑ c, B (t c) ⁅Y, ⁅Z, t c⁆⁆ := by
      rw [Finset.sum_congr rfl fun c _ => hB _ _, Finset.sum_neg_distrib, e1 Z Y, neg_neg]
    have a3 : G ⁅Y, Z⁆ = ∑ c, B (t c) ⁅Y, ⁅Z, t c⁆⁆ - ∑ c, B (t c) ⁅Z, ⁅Y, t c⁆⁆ := by
      rw [hG, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by rw [lie_lie, map_sub]
    linear_combination (norm := module) a1 + a2 - a3
  -- `G` commutes with the action
  have hGe : ∀ Z W, τ Z (G W) = G ⁅Z, W⁆ := fun Z W => by
    rw [hG, hG, map_sum, Finset.sum_congr rfl fun c _ => h Z (t c) ⁅W, t c⁆,
      Finset.sum_add_distrib, key Z W, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [lie_lie, map_sub]; abel
  have hG0 : G = 0 := hom_f4 t hGe (fun W => hr _) h18
  refine LinearMap.ext₂ fun X Y => ?_
  have h5 := e2 X Y
  rw [h1, hG0, LinearMap.zero_apply] at h5
  have h6 : (36 - l) • B X Y = 0 := by linear_combination (norm := module) h5
  exact (smul_eq_zero.1 h6).resolve_left (sub_ne_zero.2 (Ne.symm h36))

end Algebraic

/-! ### Maps that commute with the group -/

section Group

variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] {σ : Representation ℝ F4 R} {l : ℝ}

/-- A symmetric equivariant bilinear map `𝔣₄ × 𝔣₄ → R` is zero if `l` is not `0`, `26` or `40`, the
values of `C₂` on `Sym² 𝔣₄ = 1 ⊕ 324 ⊕ V_{2ω₁}`. -/
theorem HasCasimir.hom_symF (hσ : HasCasimir σ l) {β : f4 →ₗ[ℝ] f4 →ₗ[ℝ] R}
    (hβ : ∀ X Y, β X Y = β Y X) (h : ∀ g X Y, σ g (β X Y) = β (F4.onF g X) (F4.onF g Y))
    (h0 : l ≠ 0) (h26 : l ≠ 26) (h40 : l ≠ 40) : β = 0 := by
  obtain ⟨τ, h1, h2⟩ := hσ
  refine WeightFourDatum.hom_symF _ hβ (fun Z X Y => ?_) h2 h0 h26 h40
  have h3 := h1 Z (β X Y)
  have h4 := hasDerivAt_bilin β (hasDerivAt_onF Z X) (hasDerivAt_onF Z Y)
  simp only [flow_zero, map_one, Module.End.one_apply, ← h] at h4
  exact h3.unique h4

/-- An alternating equivariant bilinear map `𝔣₄ × 𝔣₄ → R` is zero if `l` is not `18` or `36`, the
values of `C₂` on `Λ² 𝔣₄ = 52 ⊕ 1274`. -/
theorem HasCasimir.hom_altF (hσ : HasCasimir σ l) {β : f4 →ₗ[ℝ] f4 →ₗ[ℝ] R}
    (hβ : ∀ X Y, β X Y = -β Y X) (h : ∀ g X Y, σ g (β X Y) = β (F4.onF g X) (F4.onF g Y))
    (h18 : l ≠ 18) (h36 : l ≠ 36) : β = 0 := by
  obtain ⟨τ, h1, h2⟩ := hσ
  refine WeightFourDatum.hom_altF _ hβ (fun Z X Y => ?_) h2 h18 h36
  have h3 := h1 Z (β X Y)
  have h4 := hasDerivAt_bilin β (hasDerivAt_onF Z X) (hasDerivAt_onF Z Y)
  simp only [flow_zero, map_one, Module.End.one_apply, ← h] at h4
  exact h3.unique h4

/-- An equivariant bilinear map `𝔣₄ × 𝔣₄ → R` is zero if `l` is not one of `0`, `18`, `26`, `36`,
`40`. -/
theorem HasCasimir.hom_bilF (hσ : HasCasimir σ l) {β : f4 →ₗ[ℝ] f4 →ₗ[ℝ] R}
    (h : ∀ g X Y, σ g (β X Y) = β (F4.onF g X) (F4.onF g Y)) (h0 : l ≠ 0) (h18 : l ≠ 18)
    (h26 : l ≠ 26) (h36 : l ≠ 36) (h40 : l ≠ 40) : β = 0 := by
  have hs : β + β.flip = 0 := hσ.hom_symF (fun X Y => by
    simp only [LinearMap.add_apply, LinearMap.flip_apply]; abel) (fun g X Y => by
    simp only [LinearMap.add_apply, LinearMap.flip_apply, map_add, h]) h0 h26 h40
  have ha : β - β.flip = 0 := hσ.hom_altF (fun X Y => by
    simp only [LinearMap.sub_apply, LinearMap.flip_apply]; abel) (fun g X Y => by
    simp only [LinearMap.sub_apply, LinearMap.flip_apply, map_sub, h]) h18 h36
  refine LinearMap.ext₂ fun X Y => ?_
  have e1 := LinearMap.congr_fun₂ hs X Y
  have e2 := LinearMap.congr_fun₂ ha X Y
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.flip_apply,
    LinearMap.zero_apply] at e1 e2 ⊢
  have e3 : (2 : ℝ) • β X Y = 0 := by linear_combination (norm := module) e1 + e2
  exact (smul_eq_zero.1 e3).resolve_left two_ne_zero

end Group

/-! ### The products in a vertex algebra -/

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [VertexAlgebra U]
variable {X : V →ₗ[ℝ] U} {A : f4 →ₗ[ℝ] U} {w : U} {ρ : Representation ℝ F4 U}

/-- The mixed products `A_D(0) X_c`, as a linear map on `𝔣₄ ⊗ V`. -/
def mixedAX (A : f4 →ₗ[ℝ] U) (X : V →ₗ[ℝ] U) : T →ₗ[ℝ] U :=
  TensorProduct.lift ((prod 0 ∘ₗ A).compl₂ X)

@[simp] lemma mixedAX_tmul (D : f4) (c : V) : mixedAX A X (D ⊗ₜ[ℝ] c) = prod 0 (A D) (X c) := rfl

/-- The mixed product commutes with `F₄`. -/
theorem mixedAX_equivariant (hρ : Acts ρ X A w) (g : F4) (u : T) :
    ρ g (mixedAX A X u) = mixedAX A X (F4.onT g u) := by
  induction u using TensorProduct.inductionOn with
  | tmul D c =>
    rw [mixedAX_tmul, hρ.prod, hρ.A, hρ.X]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- **Lemma 4.1**, `A × X → 26 ⊕ 273 ⊕ 1053` (Proposition I.1 (ii)): the values of the mixed
product `A_D(0) X_c` are the sums of its values on the three channels of `𝔣₄ ⊗ V`. -/
theorem range_mixedAX (A : f4 →ₗ[ℝ] U) (X : V →ₗ[ℝ] U) : LinearMap.range (mixedAX A X) =
    Ch26.map (mixedAX A X) ⊔ Ch273.map (mixedAX A X) ⊔ Ch1053.map (mixedAX A X) := by
  refine le_antisymm ?_ (sup_le (sup_le ?_ ?_) ?_)
  · rintro _ ⟨u, rfl⟩
    rw [← Pi_sum u, map_add, map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem _
      (Submodule.mem_sup_left ⟨_, isProj_Pi26.map_mem u, rfl⟩)
      (Submodule.mem_sup_right ⟨_, isProj_Pi273.map_mem u, rfl⟩)))
      (Submodule.mem_sup_right ⟨_, isProj_Pi1053.map_mem u, rfl⟩)
  all_goals
    rintro _ ⟨u, -, rfl⟩
    exact ⟨u, rfl⟩

/-- The span of the diagonal products `A_D(1) A_E`. -/
def diagSpan (A : f4 →ₗ[ℝ] U) : Submodule ℝ U :=
  Submodule.span ℝ (Set.range fun p : f4 × f4 => prod 1 (A p.1) (A p.2))

/-- The span of the diagonal products is invariant. -/
lemma Acts.diagSpan (hρ : Acts ρ X A w) (g : F4) {x : U} (hx : x ∈ diagSpan A) :
    ρ g x ∈ WeightFourDatum.diagSpan A := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    rw [hρ.prod, hρ.A, hρ.A]
    exact Submodule.subset_span ⟨(_, _), rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] {σ : Representation ℝ F4 R} {l : ℝ}

/-- **Lemma 4.1**, `A × A` (Proposition I.1 (iii)). Let `F₄` act on `U` by automorphisms, with
`A` equivariant. An equivariant map from the span of the diagonal products `A_D(1) A_E` to a
representation of `F₄` on which the Casimir operator is a scalar `l` is zero, unless `l` is one of
the values `0`, `26`, `40` of `1`, **324**, `V_{2ω₁}` in `Sym² 𝔣₄` or one of the values `18`, `36`
of **52**, **1274** in `Λ² 𝔣₄`. -/
theorem diag_no_other_channel (hρ : Acts ρ X A w) (hσ : HasCasimir σ l) (h0 : l ≠ 0)
    (h18 : l ≠ 18) (h26 : l ≠ 26) (h36 : l ≠ 36) (h40 : l ≠ 40) (φ : diagSpan A →ₗ[ℝ] R)
    (hφ : ∀ g (x : diagSpan A), φ ⟨ρ g x, hρ.diagSpan g x.2⟩ = σ g (φ x)) : φ = 0 := by
  have hm : ∀ D E : f4, prod 1 (A D) (A E) ∈ diagSpan A := fun D E =>
    Submodule.subset_span ⟨(D, E), rfl⟩
  let β : f4 →ₗ[ℝ] f4 →ₗ[ℝ] R := LinearMap.mk₂ ℝ (fun D E => φ ⟨prod 1 (A D) (A E), hm D E⟩)
    (fun D D' E => by rw [← map_add]; exact congrArg φ (Subtype.ext (by simp)))
    (fun c D E => by rw [← map_smul]; exact congrArg φ (Subtype.ext (by simp)))
    (fun D E E' => by rw [← map_add]; exact congrArg φ (Subtype.ext (by simp)))
    (fun c D E => by rw [← map_smul]; exact congrArg φ (Subtype.ext (by simp)))
  have hβ : β = 0 := hσ.hom_bilF (fun g D E => by
    change σ g (φ ⟨prod 1 (A D) (A E), hm D E⟩) = φ ⟨prod 1 (A (F4.onF g D)) (A (F4.onF g E)), _⟩
    rw [← hφ]
    refine congrArg φ (Subtype.ext ?_)
    change ρ g (prod 1 (A D) (A E)) = _
    rw [hρ.prod, hρ.A, hρ.A]) h0 h18 h26 h36 h40
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, hx⟩ := x
  rw [LinearMap.zero_apply]
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact LinearMap.congr_fun₂ hβ p.1 p.2
  | zero => exact map_zero φ
  | add x y hx hy ihx ihy =>
    have e : (⟨x + y, Submodule.add_mem _ hx hy⟩ : diagSpan A) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, map_add, ihx, ihy, add_zero]
  | smul c x hx ih =>
    have e : (⟨c • x, Submodule.smul_mem _ c hx⟩ : diagSpan A) = c • ⟨x, hx⟩ := rfl
    rw [e, map_smul, ih, smul_zero]

/-- **Lemma 4.1**: the diagonal products `A × A` contain no **1053** of `𝔣₄ ⊗ V`. Every
equivariant map from their span to the channel **1053** of `𝔣₄ ⊗ V`, on which `C₂ = 32`, is zero.
So the only module of dimension 1053 in `A × A` is the other one, `V_{2ω₁}` with `C₂ = 40`. -/
theorem diag_no_1053 (hρ : Acts ρ X A w) (φ : diagSpan A →ₗ[ℝ] (repT 1).toSubmodule)
    (hφ : ∀ g (x : diagSpan A),
      φ ⟨ρ g x, hρ.diagSpan g x.2⟩ = (repT 1).toRepresentation g (φ x)) : φ = 0 :=
  diag_no_other_channel hρ (hasCasimir_repT 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) φ hφ

/-- **Lemma 4.1**: the diagonal products `A × A` contain no **273**. -/
theorem diag_no_273 (hρ : Acts ρ X A w) (φ : diagSpan A →ₗ[ℝ] (repT (-3)).toSubmodule)
    (hφ : ∀ g (x : diagSpan A),
      φ ⟨ρ g x, hρ.diagSpan g x.2⟩ = (repT (-3)).toRepresentation g (φ x)) : φ = 0 :=
  diag_no_other_channel hρ (hasCasimir_repT (-3)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) φ hφ

end

end WeightFourDatum
