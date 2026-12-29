/-
"The Albert-Griess Carrier", Theorem 5.3: the step of its proof that follows Roitman's theorem.

Theorem 5.3 itself, the existence of a carrier with a `273`, is not proved here. It rests on
Roitman's theorem that every commutative algebra with an invariant form is the weight-two space of a
vertex algebra, and that construction is not formalized.

`carrier_of_griess` is the last paragraph of the paper's proof. It starts from a vertex algebra
`U = ℂ1 ⊕ U₂ ⊕ U₃ ⊕ ⋯` with an action of `F₄` that already contains the Albert algebra in `U₂`, with
`x_(1) y = x ∘ y`, `x_(3) y = (c/24) ⟨x, y⟩ 1` and `ω = 2 · 1_J`. From these data it constructs `X`,
`A` and `B` and proves all the relations listed in Theorem 5.3. That `U` is simple is not needed.
The injectivity of `B` is obtained from the last relation and not from Schur's lemma.
-/
import AlbertCarrier.Modes
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace AlbertCarrier

noncomputable section

open WeightFourDatum WeightFourDatum.Albert VertexAlgebra
open Representation hiding prod
open Module (finrank)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {U : Type*} [AddCommGroup U] [Module ℂ U]

/-! ### Injectivity on the complexified module -/

/-- The `ℂ`-linear extension to `ℂ ⊗ M` of a real-linear map `M → U`. -/
def cext {M : Type*} [AddCommGroup M] [Module ℝ M] (f : M →ₗ[ℝ] U) : (ℂ ⊗[ℝ] M) →ₗ[ℂ] U :=
  TensorProduct.AlgebraTensorModule.lift ((LinearMap.toSpanSingleton ℂ (M →ₗ[ℝ] U) f))

@[simp] lemma cext_tmul {M : Type*} [AddCommGroup M] [Module ℝ M] (f : M →ₗ[ℝ] U) (z : ℂ) (x : M) :
    cext f (z ⊗ₜ[ℝ] x) = z • f x := rfl

lemma exists_re_im {M : Type*} [AddCommGroup M] [Module ℝ M] (t : ℂ ⊗[ℝ] M) :
    ∃ x y : M, t = 1 ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y := by
  induction t using TensorProduct.inductionOn with
  | tmul z m =>
    refine ⟨z.re • m, z.im • m, ?_⟩
    rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
    congr 1
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  | add s t hs ht =>
    obtain ⟨x, y, rfl⟩ := hs
    obtain ⟨x', y', rfl⟩ := ht
    refine ⟨x + x', y + y', ?_⟩
    rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
    abel

/-- The `ℂ`-linear extension of `f` is injective if `f x + i f y = 0` holds only for
`x = y = 0`. -/
lemma cext_injective {M : Type*} [AddCommGroup M] [Module ℝ M] {f : M →ₗ[ℝ] U}
    (h : ∀ x y, f x + Complex.I • f y = 0 → x = 0 ∧ y = 0) : Function.Injective (cext f) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  obtain ⟨x, y, rfl⟩ := exists_re_im t
  rw [map_add, cext_tmul, cext_tmul, one_smul] at ht
  obtain ⟨rfl, rfl⟩ := h x y ht
  rw [TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]

/-! ### The construction -/

lemma F4_one (g : F4) : g.1 (1 : Albert) = 1 := by
  have h : ∀ x : Albert, g.1 1 * x = x := fun x => by
    rw [← F4.apply_inv g x, ← g.2, one_mul]
  simpa only [mul_one] using h 1

lemma act_eq_zero {D : f4} (h : ∀ a : V, act D a = 0) : D = 0 :=
  ev_injective <| LinearMap.ext fun x => by
    rw [← ev_traceless, ← coe_act, h, map_zero]; rfl

lemma Phi_eq_zero {u : W273} (h : ∀ a : V, phi (u ⊗ₜ[ℝ] a) = 0) : u = 0 := by
  refine Phi_injective ?_
  rw [map_zero]
  change transp phi.toLinearMap u = 0
  rw [transp_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [IntertwiningMap.toLinearMap_apply, h, TensorProduct.zero_tmul]

variable [VertexAlgebra U] {ρ : Representation ℂ F4 U} {gr : Grading U} {ω : U} {c : ℂ}

/-- There is no `52` in weight zero if `U₀ = ℂ1`. -/
lemma no_52_in_zero (h0 : gr.wt 0 = Submodule.span ℂ {vac})
    (f : F4.onF.IntertwiningMap (realRep ρ)) (hf : ∀ D, f D ∈ gr.wt 0) : f = 0 := by
  have := irreducible_f4
  refine (IsIrreducible.injective_or_eq_zero f).resolve_left fun hi => ?_
  let S : Submodule ℝ U := (Submodule.span ℂ {(vac : U)}).restrictScalars ℝ
  have hS : finrank ℝ S ≤ 2 := by
    have h1 : finrank ℝ (Submodule.span ℂ {(vac : U)}) =
        2 * finrank ℂ (Submodule.span ℂ {(vac : U)}) := finrank_real_of_complex _
    have h2 := finrank_span_le_card (R := ℂ) ({(vac : U)} : Set U)
    rw [Set.toFinset_singleton, Finset.card_singleton] at h2
    change finrank ℝ (Submodule.span ℂ {(vac : U)}) ≤ 2
    omega
  have : Module.Finite ℝ S := Module.Finite.trans (R := ℝ) ℂ (Submodule.span ℂ {(vac : U)})
  have h1 := LinearMap.finrank_le_finrank_of_injective
    (f := f.toLinearMap.codRestrict S fun D => by
      have h := hf D
      rw [h0] at h
      exact (Submodule.restrictScalars_mem ℝ _ _).2 h) fun x y hxy =>
        hi (congrArg Subtype.val hxy)
  rw [finrank_f4] at h1
  omega

/-- The step of the proof of Theorem 5.3 that follows Roitman's theorem. Let `c ≠ 0` and let
`U = ℂ1 ⊕ U₂ ⊕ U₃ ⊕ ⋯` be a nonzero vertex algebra with conformal vector `ω` of central charge `c`,
on which `F₄` acts by automorphisms and which is a sum of finite-dimensional modules. Suppose that
`Y : J → U₂` is linear and equivariant with

`Y_x(1) Y_y = Y_{x∘y}`,  `Y_x(3) Y_y = (c/24) ⟨x, y⟩ 1`,  `ω = 2 Y_1`.

Let `X` be the restriction of `Y` to `V`. Then there are equivariant linear maps `A : 𝔣₄ → U₃` and
`B : 273 → U₃` such that `X`, `A`, `B` are injective on the complexified modules and satisfy all the
relations of Theorem 5.3, with (24) for `μ = 1/6`. -/
theorem carrier_of_griess (hρ : IsAction ρ) (hU : IsLocallyFinite (realRep ρ))
    (hvac : (vac : U) ≠ 0) (hc0 : c ≠ 0) (hc : gr.IsConformal ω c) (hneg : ∀ n < 0, gr.wt n = ⊥)
    (h0 : gr.wt 0 = Submodule.span ℂ {vac}) (h1 : gr.wt 1 = ⊥) (Y : Albert →ₗ[ℝ] U)
    (hY2 : ∀ x, Y x ∈ gr.wt 2) (hYρ : ∀ (g : F4) x, Y (g.1 x) = ρ g (Y x))
    (hY1 : ∀ x y, prod 1 (Y x) (Y y) = Y (x * y))
    (hY3 : ∀ x y, prod 3 (Y x) (Y y) = (c / 24 * ((inner ℝ x y : ℝ) : ℂ)) • vac)
    (hω : ω = (2 : ℂ) • Y 1) :
    ∃ (X : V →ₗ[ℝ] U) (A : f4 →ₗ[ℝ] U) (B : W273 →ₗ[ℝ] U), (∀ a, X a = Y a) ∧
      ((∀ a, X a ∈ gr.wt 2) ∧ (∀ D, A D ∈ gr.wt 3) ∧ ∀ u, B u ∈ gr.wt 3) ∧
      ((∀ g a, X (F4.onV g a) = ρ g (X a)) ∧ (∀ g D, A (F4.onF g D) = ρ g (A D)) ∧
        ∀ g u, B (on273 g u) = ρ g (B u)) ∧
      (Function.Injective (cext X) ∧ Function.Injective (cext A) ∧
        Function.Injective (cext B)) ∧
      (∀ a b, prod 3 (X a) (X b) = (c / 24 * ((inner ℝ a b : ℝ) : ℂ)) • vac) ∧
      (∀ a b, prod 2 (X a) (X b) = 0) ∧
      (∀ a b, prod 1 (X a) (X b) =
        X (vmul a b) + (1 / 6 * ((inner ℝ a b : ℝ) : ℂ)) • ω) ∧
      (∀ D a, prod 2 (A D) (X a) = X (act D a)) ∧ (∀ u a, prod 2 (B u) (X a) = 0) ∧
      (∀ u a, p52 hU (prod 1 (B u) (X a)) = (1 / 2 : ℂ) • A (phi (u ⊗ₜ[ℝ] a))) ∧
      ∀ a b, prod 0 (X a) (X b) =
        (1 / 2 : ℂ) • transl (X (vmul a b) + (1 / 6 * ((inner ℝ a b : ℝ) : ℂ)) • ω) +
          (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) := by
  let X : V →ₗ[ℝ] U := Y ∘ₗ V.subtype
  have hX : ∀ a, X a = Y a := fun a => rfl
  have hX2 : ∀ a, X a ∈ gr.wt 2 := fun a => hY2 a
  have hXρ : ∀ g a, X (F4.onV g a) = ρ g (X a) := fun g a => hYρ g a
  have hωρ : ∀ g, ρ g ω = ω := fun g => by rw [hω, map_smul, ← hYρ, F4_one]
  have r3 : ∀ a b, prod 3 (X a) (X b) = (c / 24 * ((inner ℝ a b : ℝ) : ℂ)) • vac :=
    fun a b => hY3 a b
  have r2 : ∀ a b, prod 2 (X a) (X b) = 0 := fun a b => by
    have h := gr.prod_mem 2 (hX2 a) (hX2 b)
    rwa [show (2 : ℤ) + 2 - 2 - 1 = 1 by norm_num, h1, Submodule.mem_bot] at h
  have r1 : ∀ a b, prod 1 (X a) (X b) =
      X (vmul a b) + (1 / 6 * ((inner ℝ a b : ℝ) : ℂ)) • ω := fun a b => by
    rw [hX, hX, hY1, mul_eq, map_add, map_smul, hX, hω, smul_smul, ← Complex.coe_smul]
    congr 2
    push_cast
    ring
  -- the antisymmetric part of `X_a(0) X_b`
  let F0 : V → V → U := fun a b =>
    prod 0 (X a) (X b) - (1 / 2 : ℂ) • transl (prod 1 (X a) (X b))
  have hF : ∀ a b, F0 b a = -F0 a b := fun a b =>
    (skew_antisymmetric hneg hX2 r3 r2 r1 a b).2
  let F1 : V →ₗ[ℝ] V →ₗ[ℝ] U := (rprod 0).compl₁₂ X X -
    ((rprod 1).compl₁₂ X X).compr₂ (((1 / 2 : ℂ) • transl : U →ₗ[ℂ] U).restrictScalars ℝ)
  have hF1 : ∀ a b, F1 a b = F0 a b := fun a b => rfl
  let F2 : (⋀[ℝ]^2 V) →ₗ[ℝ] U := lift2 F0
    (fun a a' b => by rw [← hF1, ← hF1, ← hF1, map_add, LinearMap.add_apply])
    (fun r a b => by rw [← hF1, ← hF1, map_smul, LinearMap.smul_apply]) hF
    (fun a => by
      have h := hF a a
      rw [eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h
      exact (smul_eq_zero.1 h).resolve_left two_ne_zero)
  have hF2 : ∀ a b, F2 (wedge2 a b) = F0 a b := fun a b => lift2_apply _ _ _ _ _ _ _
  let F : onL2.IntertwiningMap (realRep ρ) :=
    { toLinearMap := F2
      isIntertwining' := fun g => wedge2_ext fun a b => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, onL2_wedge2, hF2, hF2, realRep_apply]
        change prod 0 (X (F4.onV g a)) (X (F4.onV g b)) -
          (1 / 2 : ℂ) • transl (prod 1 (X (F4.onV g a)) (X (F4.onV g b))) = ρ g (F0 a b)
        rw [hXρ, hXρ, ← hρ, ← hρ, ← hρ.transl, ← map_smul, ← map_sub] }
  have hF3 : ∀ x, F2 x ∈ gr.wt 3 := fun x => by
    have hx : x ∈ Submodule.span ℝ {x | ∃ a b : V, x = wedge2 a b} := by rw [span_wedge2]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, b, rfl⟩ := hy
      rw [hF2]
      refine sub_mem ?_ (Submodule.smul_mem _ _ ?_)
      · exact gr.prod_mem 0 (hX2 a) (hX2 b)
      · exact gr.transl_mem (gr.prod_mem 1 (hX2 a) (hX2 b))
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul r y _ hy => rw [map_smul, ← Complex.coe_smul]; exact Submodule.smul_mem _ _ hy
  obtain ⟨⟨A, B⟩, hAB, -⟩ := exists_split F
  have hsplit : ∀ x, F2 x = A (D2 x) + B (pi273 x) := fun x => by
    have h : F2 = A.toLinearMap ∘ₗ D2 + B.toLinearMap ∘ₗ pi273 := wedge2_ext fun a b => by
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, D2_wedge2]
      exact hAB a b
    exact LinearMap.congr_fun h x
  have hA' : ∀ D, A D = F2 (sec52 D) := fun D => by
    rw [hsplit, D2_sec52, pi273_sec52, map_zero, add_zero]
  have hB' : ∀ u : W273, B u = F2 u := fun u => by
    rw [hsplit, LinearMap.mem_ker.1 u.2, pi273_coe, map_zero, zero_add]
  have hA3 : ∀ D, A D ∈ gr.wt 3 := fun D => by rw [hA']; exact hF3 _
  have hB3 : ∀ u, B u ∈ gr.wt 3 := fun u => by rw [hB']; exact hF3 _
  have hAρ : ∀ g D, A (F4.onF g D) = ρ g (A D) := fun g D => A.isIntertwining _ _ g D
  have hBρ : ∀ g u, B (on273 g u) = ρ g (B u) := fun g u => B.isIntertwining _ _ g u
  have r0 : ∀ a b, prod 0 (X a) (X b) =
      (1 / 2 : ℂ) • transl (X (vmul a b) + (1 / 6 * ((inner ℝ a b : ℝ) : ℂ)) • ω) +
        (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) := fun a b => by
    have h : F0 a b = A (dd (a : Albert) b) + B (pi273 (wedge2 a b)) := by
      rw [← hF2]; exact hAB a b
    rw [← h, ← r1, add_sub_cancel]
  -- the products with `X` in weight two
  have hF4 : ∀ (x : ⋀[ℝ]^2 V) (d : V), prod 2 (F2 x) (X d) = X (act (D2 x) d) := fun x d => by
    have h : (rprod 2).flip (X d) ∘ₗ F2 = X ∘ₗ (act.flip (d : Albert)) ∘ₗ D2 :=
      wedge2_ext fun a b => by
        rw [LinearMap.comp_apply, hF2]
        change prod 2 (F0 a b) (X d) = X (act (D2 (wedge2 a b)) d)
        rw [D2_wedge2]
        exact action_at_sixth hc hneg h0 h1 hX2 r1 a b d
    exact LinearMap.congr_fun h x
  have rA : ∀ D a, prod 2 (A D) (X a) = X (act D a) := fun D a => by rw [hA', hF4, D2_sec52]
  have rB : ∀ u a, prod 2 (B u) (X a) = 0 := fun u a => by
    rw [hB', hF4, LinearMap.mem_ker.1 u.2, map_zero, LinearMap.zero_apply, map_zero]
  have rP : ∀ u a, p52 hU (prod 1 (B u) (X a)) = (1 / 2 : ℂ) • A (phi (u ⊗ₜ[ℝ] a)) :=
    condition_B273_graded (X := X) (A := A.toLinearMap) (B := B.toLinearMap) hρ hU hc hωρ hneg
      hXρ hAρ hBρ r0 hX2 hA3 hB3 (no_52_in_zero h0)
      (fun f hf => IntertwiningMap.ext (LinearMap.ext fun D => by
        have h := hf D
        rwa [h1, Submodule.mem_bot] at h))
      fun u a => by
        change p52 hU (prod 2 (B u) (X a)) = 0
        rw [rB, map_zero]
  -- injectivity
  have iX : ∀ a b, X a + Complex.I • X b = 0 → a = 0 ∧ b = 0 := fun a b hab => by
    have h : ∀ d : V, (inner ℝ d a : ℝ) = 0 ∧ (inner ℝ d b : ℝ) = 0 := fun d => by
      have h2 := congrArg (prod 3 (X d)) hab
      rw [map_add, map_smul, r3, r3, map_zero, smul_smul, ← add_smul] at h2
      have h3 := (smul_eq_zero.1 h2).resolve_right hvac
      have h4 : ((inner ℝ d a : ℝ) : ℂ) + ((inner ℝ d b : ℝ) : ℂ) * Complex.I = 0 := by
        refine (mul_eq_zero.1 (?_ : c / 24 * _ = 0)).resolve_left
          (div_ne_zero hc0 (by norm_num))
        linear_combination h3
      exact ⟨by simpa using congrArg Complex.re h4, by simpa using congrArg Complex.im h4⟩
    exact ⟨inner_self_eq_zero.1 (h a).1, inner_self_eq_zero.1 (h b).2⟩
  have iA : ∀ D E, A D + Complex.I • A E = 0 → D = 0 ∧ E = 0 := fun D E hDE => by
    have h : ∀ a : V, act D a = 0 ∧ act E a = 0 := fun a => iX _ _ <| by
      have h2 := congrArg (fun z => prod 2 z (X a)) hDE
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_zero,
        LinearMap.zero_apply, rA] at h2
      exact h2
    exact ⟨act_eq_zero fun a => (h a).1, act_eq_zero fun a => (h a).2⟩
  have iB : ∀ u v, B u + Complex.I • B v = 0 → u = 0 ∧ v = 0 := fun u v huv => by
    have h : ∀ a, phi (u ⊗ₜ[ℝ] a) = 0 ∧ phi (v ⊗ₜ[ℝ] a) = 0 := fun a => iA _ _ <| by
      have h2 := congrArg (fun z => p52 hU (prod 1 z (X a))) huv
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_zero,
        LinearMap.zero_apply, rP] at h2
      have h3 : (1 / 2 : ℂ) • (A (phi (u ⊗ₜ[ℝ] a)) + Complex.I • A (phi (v ⊗ₜ[ℝ] a))) = 0 := by
        rw [← h2]; module
      exact (smul_eq_zero.1 h3).resolve_left (by norm_num)
    exact ⟨Phi_eq_zero fun a => (h a).1, Phi_eq_zero fun a => (h a).2⟩
  exact ⟨X, A.toLinearMap, B.toLinearMap, hX, ⟨hX2, hA3, hB3⟩, ⟨hXρ, hAρ, hBρ⟩,
    ⟨cext_injective iX, cext_injective iA, cext_injective iB⟩, r3, r2, r1, rA, rB, rP, r0⟩

end

end AlbertCarrier
