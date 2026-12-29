/-
"The Albert-Griess Carrier": the statements that follow from the mode calculus alone.

* Lemma 1.1, the weights (`weights_forced`).
* Remark 3.1: `σ = 3/4` or `X = 0` if the fields are primary (`sigma_primary`).
* Remark 3.2: skew-symmetry of `X_a(0) X_b` (`skew_X`), and the reason why the
  antisymmetric part is a function of `D_{a,b}` when there is no `273` in weight three
  (`factor_of_no_273`, `hom_273_small`).
* Lemma 5.2, the action on weight two (`antisymmetric_part`, `action_weight_two`).

The identity `X_a(0) X_b + X_b(0) X_a = ∂(X_a(1) X_b)` of Remark 3.2 is not true for all even fields
of weight two. In general there are the further terms `-½ ∂²(X_a(2) X_b) + ⅙ ∂³(X_a(3) X_b)`, see
`skew_zero`. They are zero by the relations (13) and (12). `skew_counterexample` in
`Heisenberg.lean` shows that the identity can fail without such relations.
-/
import AlbertCarrier.Field273

namespace AlbertCarrier

noncomputable section

open WeightFourDatum WeightFourDatum.Albert VertexAlgebra
open Representation hiding prod
open Module (finrank)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [VertexAlgebra U] {gr : Grading U} {ω : U}
  {c : ℂ}

/-! ### Lemma 1.1 -/

/-- Lemma 1.1: let `X_a` have weight `r` and let `A_{D_{a,b}}` be the antisymmetric part of
`X_a(0) X_b`. Then `A_D` has weight `2r - 1` and `A_D(0) X_c` has weight `3r - 2`. If some product
`A_D(0) X_c` is not zero and lies in weight four, then `r = 2`, and `A_D` has weight `3`. -/
theorem weights_forced (gr : Grading U) {r : ℤ} {X : V →ₗ[ℝ] U} {A : f4 →ₗ[ℝ] U}
    (hX : ∀ a, X a ∈ gr.wt r)
    (hA : ∀ a b : V, A (dd (a : Albert) b) =
      (1 / 2 : ℂ) • (prod 0 (X a) (X b) - prod 0 (X b) (X a))) :
    (∀ D, A D ∈ gr.wt (2 * r - 1)) ∧ (∀ D c, prod 0 (A D) (X c) ∈ gr.wt (3 * r - 2)) ∧
      ((∃ D c, prod 0 (A D) (X c) ≠ 0 ∧ prod 0 (A D) (X c) ∈ gr.wt 4) →
        r = 2 ∧ ∀ D, A D ∈ gr.wt 3) := by
  have h1 : ∀ D, A D ∈ gr.wt (2 * r - 1) := fun D => by
    have hD : D ∈ Submodule.span ℝ (Set.range fun p : V × V => dd (p.1 : Albert) p.2) := by
      rw [settled.1]; trivial
    induction hD using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hx
      have h : ∀ a b, prod 0 (X a) (X b) ∈ gr.wt (2 * r - 1) := fun a b => by
        have h := gr.prod_mem 0 (hX a) (hX b)
        rwa [show r + r - 0 - 1 = 2 * r - 1 by ring] at h
      change A (dd (a : Albert) b) ∈ _
      rw [hA]
      exact Submodule.smul_mem _ _ (sub_mem (h a b) (h b a))
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul t x _ hx => rw [map_smul, ← Complex.coe_smul]; exact Submodule.smul_mem _ _ hx
  have h2 : ∀ D c, prod 0 (A D) (X c) ∈ gr.wt (3 * r - 2) := fun D c => by
    have h := gr.prod_mem 0 (h1 D) (hX c)
    rwa [show 2 * r - 1 + r - 0 - 1 = 3 * r - 2 by ring] at h
  refine ⟨h1, h2, fun ⟨D, c, h0, h4⟩ => ?_⟩
  have h5 : 3 * r - 2 = 4 := by
    by_contra hne
    exact h0 (gr.eq_zero_of_mem hne (h2 D c) h4)
  obtain rfl : r = 2 := by omega
  exact ⟨rfl, h1⟩

/-! ### Remark 3.1 -/

/-- Remark 3.1: if `X_a` and `A_D` are primary, of weights 2 and 3, then `L₁` applied to (17) gives
`3 X_{Da} = 4σ X_{Da}`, so `σ = 3/4` unless all `X_{Da}` are zero. -/
theorem sigma_primary (hc : gr.IsConformal ω c) {σ : ℂ} {X : V →ₗ[ℝ] U} {A : f4 →ₗ[ℝ] U}
    (hX : ∀ a, X a ∈ gr.wt 2) (hA : ∀ D, A D ∈ gr.wt 3)
    (hX1 : ∀ a, prod 2 ω (X a) = 0) (hA1 : ∀ D, prod 2 ω (A D) = 0)
    (h16 : ∀ D a, prod 2 (A D) (X a) = X (act D a))
    (h17 : ∀ D a, prod 1 (A D) (X a) = σ • transl (X (act D a))) :
    (∀ (D : f4) (a : V), (3 : ℂ) • X (act D a) = (4 * σ) • X (act D a)) ∧
      ((∃ (D : f4) (a : V), X (act D a) ≠ 0) → σ = 3 / 4) := by
  have key : ∀ (D : f4) (a : V), (3 : ℂ) • X (act D a) = (4 * σ) • X (act D a) := fun D a => by
    have h1 := commutator 2 1 ω (A D) (X a)
    have h2 : prod 2 ω (transl (X (act D a))) = (4 : ℂ) • X (act D a) := by
      have h3 := transl_prod_right 2 ω (X (act D a))
      rw [hX1, map_zero, transl_prod, show (2 : ℤ) - 1 = 1 by norm_num,
        hc.prod_one 2 _ (hX _), ← Int.cast_smul_eq_zsmul ℂ, smul_smul] at h3
      push_cast at h3
      linear_combination (norm := module) -h3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h1
    push_cast at h1
    rw [hX1, map_zero, sub_zero, h17, map_smul, h2, hA1, map_zero, LinearMap.zero_apply, smul_zero,
      add_zero, hc.prod_zero, hc.prod_one 3 _ (hA D), transl_prod, ← Int.cast_smul_eq_zsmul ℂ,
      map_smul, LinearMap.smul_apply] at h1
    norm_num at h1
    rw [h16] at h1
    linear_combination (norm := module) -h1
  refine ⟨key, fun ⟨D, a, h0⟩ => ?_⟩
  have h1 := key D a
  rw [← sub_eq_zero, ← sub_smul] at h1
  have h2 := (smul_eq_zero.1 h1).resolve_right h0
  linear_combination (-1 / 4 : ℂ) * h2

/-! ### Remark 3.2 -/

/-- Remark 3.2: if `X_a` has weight two in a vertex algebra without negative weights and
`X_a(2) X_b = 0`, `X_a(3) X_b = z 1`, as in (12) and (13), then
`X_a(0) X_b + X_b(0) X_a = ∂(X_a(1) X_b)`. -/
theorem skew_X (hneg : ∀ n < 0, gr.wt n = ⊥) {x y : U} (hx : x ∈ gr.wt 2) (hy : y ∈ gr.wt 2)
    (h2 : prod 2 x y = 0) {z : ℂ} (h3 : prod 3 x y = z • vac) :
    prod 0 x y + prod 0 y x = transl (prod 1 x y) := by
  rw [skew_zero x y fun n hn => ?_, h2, h3, map_smul transl, transl_vac]
  · simp only [map_zero, smul_zero, sub_zero, add_zero]
  · have h := gr.prod_mem n hx hy
    rwa [hneg _ (by omega), Submodule.mem_bot] at h

/-- Remark 3.2: with (12), up to a factor, (13) and (14), the symmetric part of `X_a(0) X_b` is
`½ ∂(X_{a*b} + μ⟨a,b⟩ω)`, so what remains is antisymmetric in `(a, b)`. -/
theorem skew_antisymmetric (hneg : ∀ n < 0, gr.wt n = ⊥) {X : V →ₗ[ℝ] U} {μ : ℂ}
    (hX : ∀ a, X a ∈ gr.wt 2)
    {k : ℂ} (h12 : ∀ a b, prod 3 (X a) (X b) = (k * ((inner ℝ a b : ℝ) : ℂ)) • vac)
    (h13 : ∀ a b, prod 2 (X a) (X b) = 0)
    (h14 : ∀ a b, prod 1 (X a) (X b) = X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω)
    (a b : V) :
    (1 / 2 : ℂ) • (prod 0 (X a) (X b) + prod 0 (X b) (X a)) =
        (1 / 2 : ℂ) • transl (X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω) ∧
      prod 0 (X b) (X a) - (1 / 2 : ℂ) • transl (prod 1 (X b) (X a)) =
        -(prod 0 (X a) (X b) - (1 / 2 : ℂ) • transl (prod 1 (X a) (X b))) := by
  have h := skew_X hneg (hX a) (hX b) (h13 a b) (h12 a b)
  have h' : prod 1 (X b) (X a) = prod 1 (X a) (X b) := by
    rw [h14, h14, vmul_comm, real_inner_comm]
  refine ⟨by rw [h, h14], ?_⟩
  rw [h']
  linear_combination (norm := module) h

/-- Remark 3.2: an equivariant map on `Λ²V` with values in a representation without a `273`
factors through `a ∧ b ↦ D_{a,b}`, in one way. -/
theorem factor_of_no_273 {W : Type*} [AddCommGroup W] [Module ℝ W] {σ : Representation ℝ F4 W}
    (hW : ∀ f : on273.IntertwiningMap σ, f = 0) (F : onL2.IntertwiningMap σ) :
    ∃! A : F4.onF.IntertwiningMap σ, ∀ a b : V, F (wedge2 a b) = A (dd (a : Albert) b) := by
  obtain ⟨⟨A, B⟩, h, hu⟩ := exists_split F
  have hB : ∀ (B : on273.IntertwiningMap σ) x, B x = 0 := fun B x => by rw [hW B]; rfl
  refine ⟨A, fun a b => ?_, fun A' hA' => ?_⟩
  · rw [h a b, hB, add_zero]
  · exact congrArg Prod.fst (hu (A', B) fun a b => by rw [hA' a b, hB, add_zero])

/-- Remark 3.2: a representation that contains only `1`, `26` and `52`, in the sense that the
equivariant maps to these three separate its vectors, contains no `273`. -/
theorem hom_273_small {W : Type*} [AddCommGroup W] [Module ℝ W] {σ : Representation ℝ F4 W}
    (hW : ∀ w : W, (∀ f : σ.IntertwiningMap (Representation.trivial ℝ F4 ℝ), f w = 0) →
      (∀ f : σ.IntertwiningMap F4.onV, f w = 0) → (∀ f : σ.IntertwiningMap F4.onF, f w = 0) →
      w = 0) (f : on273.IntertwiningMap σ) : f = 0 := by
  have h273 := irreducible_273
  have small : ∀ {W' : Type} [AddCommGroup W'] [Module ℝ W'] [FiniteDimensional ℝ W']
      {τ : Representation ℝ F4 W'} (_ : finrank ℝ W' < 273) (g : on273.IntertwiningMap τ),
      g = 0 := fun {W'} _ _ _ {τ} hd g => by
    refine (IsIrreducible.injective_or_eq_zero g).resolve_left fun h => ?_
    have h1 := LinearMap.finrank_le_finrank_of_injective (f := g.toLinearMap) h
    rw [finrank_W273] at h1
    omega
  refine IntertwiningMap.ext (LinearMap.ext fun x => hW _ (fun g => ?_) (fun g => ?_) fun g => ?_)
  · exact DFunLike.congr_fun (small (by rw [Module.finrank_self]; norm_num) (g.comp f)) x
  · exact DFunLike.congr_fun (small (by rw [finrank_V]; norm_num) (g.comp f)) x
  · exact DFunLike.congr_fun (hom_273_52 (g.comp f)) x

/-! ### Lemma 5.2 -/

/-- If `U = ℂ1 ⊕ U₂ ⊕ U₃ ⊕ ⋯` and `x ∈ U₂`, then `x_(1) ω = 2x`. -/
lemma prod_one_conformal (hc : gr.IsConformal ω c) (hneg : ∀ n < 0, gr.wt n = ⊥)
    (h0 : gr.wt 0 = Submodule.span ℂ {vac}) (h1 : gr.wt 1 = ⊥) {x : U} (hx : x ∈ gr.wt 2) :
    prod 1 x ω = (2 : ℂ) • x := by
  have hw : ∀ k : ℤ, prod k ω x ∈ gr.wt (3 - k) := fun k => by
    have h := gr.prod_mem k hc.mem hx
    rwa [show (2 : ℤ) + 2 - k - 1 = 3 - k by ring] at h
  have h2 : prod 2 ω x = 0 := by
    have h := hw 2
    rwa [show (3 : ℤ) - 2 = 1 by norm_num, h1, Submodule.mem_bot] at h
  have h3 : transl (prod 3 ω x) = 0 := by
    have h := hw 3
    rw [show (3 : ℤ) - 3 = 0 by norm_num, h0] at h
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 h
    rw [← hz, map_smul, transl_vac, smul_zero]
  rw [skew 1 ω x (N := 3) fun k hk => by
    have h := hw k
    rwa [hneg _ (by push_cast at hk; omega), Submodule.mem_bot] at h]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, Int.negOnePow_one]
  push_cast
  rw [h2, show (transl ^ 2 : U →ₗ[ℂ] U) (prod 3 ω x) = 0 by
      rw [pow_two, Module.End.mul_apply, h3, map_zero], map_zero, hc.prod_one 2 x hx]
  simp

/-- Lemma 5.2, the definition of `F_{a,b}`: if `U = ℂ1 ⊕ U₂ ⊕ U₃ ⊕ ⋯` and `x, y ∈ U₂`, then
`x_(0) y - ½ ∂(x_(1) y)` is the antisymmetric part of `x_(0) y`. -/
theorem antisymmetric_part (hneg : ∀ n < 0, gr.wt n = ⊥)
    (h0 : gr.wt 0 = Submodule.span ℂ {vac}) (h1 : gr.wt 1 = ⊥) {x y : U} (hx : x ∈ gr.wt 2)
    (hy : y ∈ gr.wt 2) : prod 0 x y - (1 / 2 : ℂ) • transl (prod 1 x y) =
      (1 / 2 : ℂ) • (prod 0 x y - prod 0 y x) := by
  have h2 := gr.prod_mem 2 hx hy
  rw [show (2 : ℤ) + 2 - 2 - 1 = 1 by norm_num, h1, Submodule.mem_bot] at h2
  have h3 := gr.prod_mem 3 hx hy
  rw [show (2 : ℤ) + 2 - 3 - 1 = 0 by norm_num, h0] at h3
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 h3
  linear_combination (norm := module) (1 / 2 : ℂ) • skew_X hneg hx hy h2 hz.symm

/-- **Lemma 5.2**. Let `U = ℂ1 ⊕ U₂ ⊕ U₃ ⊕ ⋯` be a vertex algebra with conformal vector `ω`, and let
`X : V → U₂` be linear with `X_a(1) X_b = X_{a*b} + μ⟨a,b⟩ω`. Let
`F_{a,b} = X_a(0) X_b - ½ ∂(X_a(1) X_b)`. Then
`F_{a,b}(2) X_c = X_{D_{a,b} c} + (2μ - ⅓) X_{⟨b,c⟩a - ⟨a,c⟩b}`. -/
theorem action_weight_two (hc : gr.IsConformal ω c) (hneg : ∀ n < 0, gr.wt n = ⊥)
    (h0 : gr.wt 0 = Submodule.span ℂ {vac}) (h1 : gr.wt 1 = ⊥) {X : V →ₗ[ℝ] U} {μ : ℂ}
    (hX : ∀ a, X a ∈ gr.wt 2)
    (h14 : ∀ a b, prod 1 (X a) (X b) = X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω)
    (a b c : V) :
    prod 2 (prod 0 (X a) (X b) - (1 / 2 : ℂ) • transl (prod 1 (X a) (X b))) (X c) =
      X (act (dd (a : Albert) b) c) +
        (2 * μ - 1 / 3) • X ((inner ℝ b c : ℝ) • a - (inner ℝ a c : ℝ) • b) := by
  have e1 : ∀ a b c, prod 1 (X a) (prod 1 (X b) (X c)) = X (vmul a (vmul b c)) +
      (μ * ((inner ℝ a (vmul b c) : ℝ) : ℂ)) • ω +
      (2 * μ * ((inner ℝ b c : ℝ) : ℂ)) • X a := fun a b c => by
    rw [h14 b c, map_add, map_smul, prod_one_conformal hc hneg h0 h1 (hX a), h14 a (vmul b c)]
    module
  have e2 := commutator 1 1 (X a) (X b) (X c)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at e2
  push_cast at e2
  norm_num at e2
  have e3 : prod 2 (transl (prod 1 (X a) (X b))) (X c) =
      (-2 : ℂ) • prod 1 (prod 1 (X a) (X b)) (X c) := by
    rw [transl_prod, ← Int.cast_smul_eq_zsmul ℂ]
    norm_num
  rw [e1, e1, inner_vmul_swap a b c] at e2
  have h2 : ∀ (r : ℝ) (a : V), X (r • a) = (r : ℂ) • X a := fun r a => by
    rw [map_smul, ← Complex.coe_smul]
  rw [map_sub (prod 2), LinearMap.sub_apply, map_smul (prod 2), LinearMap.smul_apply, e3,
    act_dd_eq]
  simp only [map_sub, map_add, h2]
  push_cast
  linear_combination (norm := module) -e2

/-- Lemma 5.2 at `μ = 1/6`: the antisymmetric part of `X_a(0) X_b` acts on the `X_c` as the inner
derivation `D_{a,b}`. -/
theorem action_at_sixth (hc : gr.IsConformal ω c) (hneg : ∀ n < 0, gr.wt n = ⊥)
    (h0 : gr.wt 0 = Submodule.span ℂ {vac}) (h1 : gr.wt 1 = ⊥) {X : V →ₗ[ℝ] U}
    (hX : ∀ a, X a ∈ gr.wt 2)
    (h14 : ∀ a b, prod 1 (X a) (X b) =
      X (vmul a b) + (1 / 6 * ((inner ℝ a b : ℝ) : ℂ)) • ω) (a b c : V) :
    prod 2 (prod 0 (X a) (X b) - (1 / 2 : ℂ) • transl (prod 1 (X a) (X b))) (X c) =
      X (act (dd (a : Albert) b) c) := by
  rw [action_weight_two hc hneg h0 h1 hX h14, show (2 * (1 / 6) - 1 / 3 : ℂ) = 0 by norm_num,
    zero_smul, add_zero]

end

end AlbertCarrier
