/-
"The Albert-Griess Carrier", Section 5: the decomposition of the antisymmetric part of `X_a(0) X_b`
by (11), and Proposition 5.1, the condition on the field `B` in the `273`.

`exists_split` says that an equivariant map on `Λ²V` is `A_{D_{a,b}} + B_{π(a ∧ b)}` for unique
equivariant `A` and `B`.

The proof of Proposition 5.1 applies an equivariant map `f : U → 𝔣₄` to the Jacobi identity. All
terms become equivariant maps to `𝔣₄`, and (10) says what these are. The Jacobi identity with (24)
also has the term `½ ∂B` at `π(a ∧ (b * c) - b ∧ (a * c))`. It has no `52`-component, because
`Hom(273, 𝔣₄) = 0` (`hom_273_52`). Since the maps `f` detect the vectors of the `52`-isotypic part
(`ext52`), the identity (25) follows.
-/
import AlbertCarrier.NoCarrier
import AlbertCarrier.Component52

namespace AlbertCarrier

noncomputable section

open WeightFourDatum WeightFourDatum.Albert VertexAlgebra
open Representation hiding prod
open Module (finrank)
open scoped TensorProduct Nat

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Equivariant maps on `Λ²V` -/

section Split

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {σ : Representation ℝ F4 W}

/-- The inclusion of `𝔣₄` into `Λ²V`, a section of `a ∧ b ↦ D_{a,b}`. -/
def sec52 : F4.onF.IntertwiningMap onL2 :=
  (4 * 3⁻¹ : ℝ) • adj isometric_onL2 isometric_onF D2Map

/-- The inclusion of the `273` into `Λ²V`. -/
def incl273 : on273.IntertwiningMap onL2 where
  toLinearMap := W273.subtype
  isIntertwining' _ := rfl

lemma D2_sec52 (D : f4) : D2 (sec52 D) = D := by
  have h : D2 (LinearMap.adjoint D2 D) = (3 * 4⁻¹ : ℝ) • D := LinearMap.congr_fun D2_adjoint D
  change D2 ((4 * 3⁻¹ : ℝ) • LinearMap.adjoint D2 D) = D
  rw [map_smul, h, smul_smul]
  norm_num

lemma split_apply (x : ⋀[ℝ]^2 V) : x = sec52 (D2 x) + (pi273 x : ⋀[ℝ]^2 V) := by
  change x = (4 * 3⁻¹ : ℝ) • LinearMap.adjoint D2 (D2 x) + _
  rw [coe_pi273, add_sub_cancel]

lemma pi273_sec52 (D : f4) : pi273 (sec52 D) = 0 := by
  have h := split_apply (sec52 D)
  rw [D2_sec52] at h
  exact Subtype.ext (left_eq_add.1 h)

/-- By (11), an equivariant map on `Λ²V` has the form `A_{D_{a,b}} + B_{π(a ∧ b)}` with `A` and `B`
equivariant, and `A` and `B` are unique. -/
theorem exists_split (F : onL2.IntertwiningMap σ) :
    ∃! p : F4.onF.IntertwiningMap σ × on273.IntertwiningMap σ,
      ∀ a b : V, F (wedge2 a b) = p.1 (dd (a : Albert) b) + p.2 (pi273 (wedge2 a b)) := by
  have key : ∀ p : F4.onF.IntertwiningMap σ × on273.IntertwiningMap σ,
      (∀ a b : V, F (wedge2 a b) = p.1 (dd (a : Albert) b) + p.2 (pi273 (wedge2 a b))) →
      ∀ x, F x = p.1 (D2 x) + p.2 (pi273 x) := fun p hp x => by
    have h : F.toLinearMap = p.1.toLinearMap ∘ₗ D2 + p.2.toLinearMap ∘ₗ pi273 :=
      wedge2_ext fun a b => by
        rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, D2_wedge2]
        exact hp a b
    exact LinearMap.congr_fun h x
  refine ⟨(F.comp sec52, F.comp incl273), fun a b => ?_, fun p hp => ?_⟩
  · have h := split_apply (wedge2 a b)
    rw [D2_wedge2] at h
    exact (congrArg F h).trans (map_add F _ _)
  · refine Prod.ext (IntertwiningMap.ext (LinearMap.ext fun D => ?_))
      (IntertwiningMap.ext (LinearMap.ext fun u => ?_))
    · have h := key p hp (sec52 D)
      rw [D2_sec52, pi273_sec52, map_zero, add_zero] at h
      exact h.symm
    · have h := key p hp (u : ⋀[ℝ]^2 V)
      rw [pi273_coe, LinearMap.mem_ker.1 u.2, map_zero, zero_add] at h
      exact h.symm

end Split

/-! ### Proposition 5.1 -/

section Prop51

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [VertexAlgebra U] {ρ : Representation ℂ F4 U}

/-- `F₄` acts on the vertex algebra `U` by automorphisms. -/
def IsAction (ρ : Representation ℂ F4 U) : Prop :=
  ∀ g n u v, ρ g (prod n u v) = prod n (ρ g u) (ρ g v)

/-- Automorphisms fix the vacuum. -/
lemma IsAction.vac (hρ : IsAction ρ) (g : F4) :
    ρ g (VertexAlgebra.vac : U) = VertexAlgebra.vac := by
  have h1 : ∀ u : U, ρ g (ρ g⁻¹ u) = u := fun u => by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have h2 := hρ g (-1) VertexAlgebra.vac (ρ g⁻¹ VertexAlgebra.vac)
  rw [h1, vac_prod, ite_eq_left rfl, h1, prod_vac] at h2
  exact h2.symm

/-- Automorphisms commute with `∂`. -/
lemma IsAction.transl (hρ : IsAction ρ) (g : F4) (u : U) :
    ρ g (VertexAlgebra.transl u) = VertexAlgebra.transl (ρ g u) := by
  rw [transl_apply, hρ, hρ.vac, transl_apply]

/-- `w ⊗ w' ↦ f(P_w (n) Q_{w'})` for equivariant `f : U → 𝔣₄`, `P` and `Q`. -/
def prodMap (hρ : IsAction ρ) (f : (realRep ρ).IntertwiningMap F4.onF) (n : ℤ) {W W' : Type*}
    [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W'] {τ : Representation ℝ F4 W}
    {τ' : Representation ℝ F4 W'} {P : W →ₗ[ℝ] U} {Q : W' →ₗ[ℝ] U}
    (hP : ∀ g w, P (τ g w) = ρ g (P w)) (hQ : ∀ g w, Q (τ' g w) = ρ g (Q w)) :
    (τ.tprod τ').IntertwiningMap F4.onF where
  toLinearMap := f.toLinearMap ∘ₗ TensorProduct.lift ((rprod n).compl₁₂ P Q)
  isIntertwining' g := TensorProduct.ext' fun w w' => by
    change f (prod n (P (τ g w)) (Q (τ' g w'))) = F4.onF g (f (prod n (P w) (Q w')))
    rw [hP, hQ, ← f.isIntertwining, realRep_apply, hρ]

/-- `w ⊗ w' ↦ f(Q_{w'} (n) P_w)` for equivariant `f : U → 𝔣₄`, `P` and `Q`. -/
def prodMap' (hρ : IsAction ρ) (f : (realRep ρ).IntertwiningMap F4.onF) (n : ℤ) {W W' : Type*}
    [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W'] {τ : Representation ℝ F4 W}
    {τ' : Representation ℝ F4 W'} {P : W →ₗ[ℝ] U} {Q : W' →ₗ[ℝ] U}
    (hP : ∀ g w, P (τ g w) = ρ g (P w)) (hQ : ∀ g w, Q (τ' g w) = ρ g (Q w)) :
    (τ.tprod τ').IntertwiningMap F4.onF where
  toLinearMap := f.toLinearMap ∘ₗ TensorProduct.lift ((rprod n).compl₁₂ Q P).flip
  isIntertwining' g := TensorProduct.ext' fun w w' => by
    change f (prod n (Q (τ' g w')) (P (τ g w))) = F4.onF g (f (prod n (Q w') (P w)))
    rw [hP, hQ, ← f.isIntertwining, realRep_apply, hρ]

/-- `w ↦ f(t(P_w))` for equivariant `f : U → 𝔣₄`, `t : U → U` and `P`. -/
def linMap (f : (realRep ρ).IntertwiningMap F4.onF) {W : Type*} [AddCommGroup W] [Module ℝ W]
    {τ : Representation ℝ F4 W} {P : W →ₗ[ℝ] U} (hP : ∀ g w, P (τ g w) = ρ g (P w))
    {t : U →ₗ[ℂ] U} (ht : ∀ g u, t (ρ g u) = ρ g (t u)) : τ.IntertwiningMap F4.onF where
  toLinearMap := f.toLinearMap ∘ₗ t.restrictScalars ℝ ∘ₗ P
  isIntertwining' g := LinearMap.ext fun w => by
    change f (t (P (τ g w))) = F4.onF g (f (t (P w)))
    rw [hP, ht, ← f.isIntertwining, realRep_apply]

lemma Jac_witness_ne_zero : Jac wb wk wk ≠ 0 := fun h => by
  rw [Jac_self] at h
  exact dd_witness_ne_zero ((smul_eq_zero.1 h).resolve_left (by norm_num))

/-- The Jacobi identity of Theorem 4.2 with (24), after an equivariant map `f : U → 𝔣₄`. If `P`, `Q`
and `S` are the constants that describe `X_a(0) B_u`, `B_u(0) X_a` and `½ ∂A_D` after `f`, then
`S = P + Q`. This is the paper's `P + Q = ½ ∂A`. -/
lemma component_identity (hρ : IsAction ρ) {ω : U} (hω : ∀ g, ρ g ω = ω) {μ : ℂ}
    {X : V →ₗ[ℝ] U} {A : f4 →ₗ[ℝ] U} {B : W273 →ₗ[ℝ] U}
    (hX : ∀ g a, X (F4.onV g a) = ρ g (X a)) (hA : ∀ g D, A (F4.onF g D) = ρ g (A D))
    (hB : ∀ g u, B (on273 g u) = ρ g (B u))
    (h : ∀ a b, prod 0 (X a) (X b) =
      (1 / 2 : ℂ) • transl (X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω) +
        (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))))
    (f : (realRep ρ).IntertwiningMap F4.onF) (u : W273) (a : V) :
    f ((1 / 2 : ℂ) • transl (A (phi (u ⊗ₜ[ℝ] a)))) =
      f (prod 0 (X a) (B u) + prod 0 (B u) (X a)) := by
  -- `z ∂`, `z ∂²` and `u ↦ z ∂(u_(0) ω)` commute with `F₄`
  have ht : ∀ (z : ℂ) g u, (z • transl : U →ₗ[ℂ] U) (ρ g u) = ρ g ((z • transl : U →ₗ[ℂ] U) u) :=
    fun z g u => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hρ.transl]
  have ht2 : ∀ (z : ℂ) g u, (z • transl ∘ₗ transl : U →ₗ[ℂ] U) (ρ g u) =
      ρ g ((z • transl ∘ₗ transl : U →ₗ[ℂ] U) u) := fun z g u => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, LinearMap.comp_apply,
      LinearMap.comp_apply, hρ.transl, hρ.transl]
  have ht3 : ∀ (z : ℂ) g u, (z • transl ∘ₗ (prod 0).flip ω : U →ₗ[ℂ] U) (ρ g u) =
      ρ g ((z • transl ∘ₗ (prod 0).flip ω : U →ₗ[ℂ] U) u) := fun z g u => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, LinearMap.comp_apply,
      LinearMap.comp_apply, hρ.transl, LinearMap.flip_apply, LinearMap.flip_apply, hρ, hω]
  -- the terms with no `52`-component
  have hXA : ∀ D a, f (prod 0 (X a) (A D)) = 0 := fun D a =>
    DFunLike.congr_fun (hom_T_f4 (prodMap' hρ f 0 hA hX)) (D ⊗ₜ[ℝ] a)
  have hAX : ∀ D a, f (prod 0 (A D) (X a)) = 0 := fun D a =>
    DFunLike.congr_fun (hom_T_f4 (prodMap hρ f 0 hA hX)) (D ⊗ₜ[ℝ] a)
  have hXω : ∀ a, f ((μ / 2) • transl (prod 0 (X a) ω)) = 0 := fun a =>
    DFunLike.congr_fun (hom_V_f4 (linMap f hX (ht3 (μ / 2)))) a
  have hXX : ∀ a, f ((1 / 4 : ℂ) • transl (transl (X a))) = 0 := fun a =>
    DFunLike.congr_fun (hom_V_f4 (linMap f hX (ht2 (1 / 4)))) a
  have hBB : ∀ u, f ((1 / 2 : ℂ) • transl (B u)) = 0 := fun u =>
    DFunLike.congr_fun (hom_273_52 (linMap f hB (ht (1 / 2)))) u
  -- the other terms
  obtain ⟨p, hp'⟩ := hom_273_f4 (prodMap' hρ f 0 hB hX)
  obtain ⟨q, hq'⟩ := hom_273_f4 (prodMap hρ f 0 hB hX)
  obtain ⟨s, hs'⟩ := end_f4 (linMap f hA (ht (1 / 2)))
  have hp : ∀ u a, f (prod 0 (X a) (B u)) = p • phi (u ⊗ₜ[ℝ] a) := fun u a =>
    DFunLike.congr_fun hp' (u ⊗ₜ[ℝ] a)
  have hq : ∀ u a, f (prod 0 (B u) (X a)) = q • phi (u ⊗ₜ[ℝ] a) := fun u a =>
    DFunLike.congr_fun hq' (u ⊗ₜ[ℝ] a)
  have hs : ∀ D, f ((1 / 2 : ℂ) • transl (A D)) = s • D := hs'
  have key : ∀ a b c, s • Jac a b c = (p + q) • Jac a b c := fun a b c => by
    have h1 := congrArg f (jacobi
      (F := fun a b : V => A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) h a b c)
    beta_reduce at h1
    have e2 : f ((1 / 2 : ℂ) • transl
        (A (dd (a : Albert) (vmul b c)) + B (pi273 (wedge2 a (vmul b c))) -
          (A (dd (b : Albert) (vmul a c)) + B (pi273 (wedge2 b (vmul a c)))))) =
        s • Jac a b c := by
      have e : (1 / 2 : ℂ) • transl
          (A (dd (a : Albert) (vmul b c)) + B (pi273 (wedge2 a (vmul b c))) -
            (A (dd (b : Albert) (vmul a c)) + B (pi273 (wedge2 b (vmul a c))))) =
          (1 / 2 : ℂ) • transl (A (Jac a b c)) +
            ((1 / 2 : ℂ) • transl (B (pi273 (wedge2 a (vmul b c)))) -
              (1 / 2 : ℂ) • transl (B (pi273 (wedge2 b (vmul a c))))) := by
        rw [Jac, map_sub A]
        simp only [map_add, map_sub]
        module
      rw [e, map_add f, map_sub f, hBB, hBB, hs, sub_zero, add_zero]
    have e4 : ∀ x y z : V, f (prod 0 (X x) (A (dd (y : Albert) z) + B (pi273 (wedge2 y z)))) =
        p • Jac y z x := fun x y z => by
      rw [map_add (prod 0 (X x)), map_add f, hXA, zero_add, hp, ← Jac_eq_phi]
    have e5 : f (prod 0 (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) (X c)) =
        q • Jac a b c := by
      rw [map_add (prod 0), LinearMap.add_apply, map_add f, hAX, zero_add, hq, ← Jac_eq_phi]
    rw [map_add f, map_add f, map_add f, map_sub f, hXX, hXω, e2, e4, e4, e5, zero_add,
      add_zero] at h1
    have h5 := Jac_cyclic a b c
    rw [Jac_swap c a b] at h1
    linear_combination (norm := module) h1 - p • h5
  have h6 : s = p + q := by
    have h7 := key wb wk wk
    rw [← sub_eq_zero, ← sub_smul] at h7
    exact sub_eq_zero.1 ((smul_eq_zero.1 h7).resolve_right Jac_witness_ne_zero)
  rw [hs, map_add, hp, hq, h6, add_smul]

/-- **Proposition 5.1**, the identity (25), with a finite sum: it goes over the `j ≥ 1` with
`j ≤ N`, if `B_u(k) X_a = 0` for `k > N`. -/
lemma condition_finite (hρ : IsAction ρ) (hU : IsLocallyFinite (realRep ρ)) {ω : U}
    (hω : ∀ g, ρ g ω = ω) {μ : ℂ} {X : V →ₗ[ℝ] U} {A : f4 →ₗ[ℝ] U} {B : W273 →ₗ[ℝ] U}
    (hX : ∀ g a, X (F4.onV g a) = ρ g (X a)) (hA : ∀ g D, A (F4.onF g D) = ρ g (A D))
    (hB : ∀ g u, B (on273 g u) = ρ g (B u))
    (h : ∀ a b, prod 0 (X a) (X b) =
      (1 / 2 : ℂ) • transl (X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω) +
        (A (dd (a : Albert) b) + B (pi273 (wedge2 a b)))) (u : W273) (a : V) {N : ℕ}
    (hN : ∀ k : ℤ, N + 1 ≤ k → prod k (B u) (X a) = 0) :
    ∑ j ∈ Finset.range N, ((-1) ^ (j + 2) / ((j + 1)! : ℂ)) •
      (transl ^ (j + 1)) (p52 hU (prod ((j + 1 : ℕ) : ℤ) (B u) (X a))) =
        (1 / 2 : ℂ) • transl (A (phi (u ⊗ₜ[ℝ] a))) := by
  have ht : ∀ (j : ℕ) g u, (transl ^ j : U →ₗ[ℂ] U) (ρ g u) = ρ g ((transl ^ j) u) := by
    intro j
    induction j with
    | zero => exact fun g u => rfl
    | succ j ih =>
      exact fun g u => by
        rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hρ.transl]
  have h1 : ∑ j ∈ Finset.range N, ((-1) ^ (j + 2) / ((j + 1)! : ℂ)) •
      (transl ^ (j + 1)) (p52 hU (prod ((j + 1 : ℕ) : ℤ) (B u) (X a))) =
        p52 hU (prod 0 (X a) (B u) + prod 0 (B u) (X a)) := by
    rw [skew_sum (X a) (B u) hN, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, p52_comm hU _ (ht (j + 1))]
  have h2 : (1 / 2 : ℂ) • transl (A (phi (u ⊗ₜ[ℝ] a))) ∈ iso52 ρ :=
    Submodule.smul_mem _ _ <| map_iso52 transl (fun g u => (hρ.transl g u).symm) <|
      mem_iso52 (ρ := ρ) ⟨A, fun g => LinearMap.ext fun D => hA g D⟩ _
  rw [h1]
  exact ext52 hU (p52_mem hU _) h2 fun f => by
    rw [map_p52, component_identity hρ hω hX hA hB h]

/-- **Proposition 5.1**, the identity (25). Let `F₄` act on the vertex algebra `U` by automorphisms,
and let `U` be a sum of finite-dimensional modules. Let `X : V → U`, `A : 𝔣₄ → U` and `B : 273 → U`
be linear and equivariant and `ω ∈ U` invariant, and suppose that (24) holds,

`X_a(0) X_b = ½ ∂(X_{a*b} + μ⟨a,b⟩ω) + A_{D_{a,b}} + B_{π(a ∧ b)}`.

Then `∑_{j ≥ 1} (-1)^(j+1)/j! ∂^j [B_u(j) X_a]₅₂ = ½ ∂A_{φ(u,a)}`. -/
theorem condition_B273 (hρ : IsAction ρ) (hU : IsLocallyFinite (realRep ρ)) {ω : U}
    (hω : ∀ g, ρ g ω = ω) {μ : ℂ} {X : V →ₗ[ℝ] U} {A : f4 →ₗ[ℝ] U} {B : W273 →ₗ[ℝ] U}
    (hX : ∀ g a, X (F4.onV g a) = ρ g (X a)) (hA : ∀ g D, A (F4.onF g D) = ρ g (A D))
    (hB : ∀ g u, B (on273 g u) = ρ g (B u))
    (h : ∀ a b, prod 0 (X a) (X b) =
      (1 / 2 : ℂ) • transl (X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω) +
        (A (dd (a : Albert) b) + B (pi273 (wedge2 a b)))) (u : W273) (a : V) :
    ∑ᶠ (j : ℕ) (_ : 1 ≤ j), ((-1) ^ (j + 1) / (j ! : ℂ)) •
      (transl ^ j) (p52 hU (prod j (B u) (X a))) =
        (1 / 2 : ℂ) • transl (A (phi (u ⊗ₜ[ℝ] a))) := by
  obtain ⟨N, hN⟩ := truncation (B u) (X a)
  have hN' : ∀ k : ℤ, N.toNat + 1 ≤ k → prod k (B u) (X a) = 0 := fun k hk => hN k (by omega)
  rw [← condition_finite hρ hU hω hX hA hB h u a hN']
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (N.toNat + 1)) _ fun j hj => ?_,
    Finset.sum_range_succ', finsum_eq_if, ite_eq_right (by omega), add_zero]
  · exact Finset.sum_congr rfl fun j _ => by rw [finsum_eq_if, ite_eq_left (by omega)]
  · rw [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    refine hj ?_
    beta_reduce
    rw [finsum_eq_if, hN' j (by omega), map_zero, map_zero, smul_zero, ite_self]

end Prop51

/-! ### The graded case -/

namespace Grading

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [VertexAlgebra U] (gr : Grading U) {ω : U}
  {c : ℂ}

/-- The projection to the space of weight `n`. -/
def proj (n : ℤ) : U →ₗ[ℂ] U :=
  (gr.wt n).subtype ∘ₗ DirectSum.component ℂ ℤ (fun n => gr.wt n) n ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap gr.wt) gr.isInternal).symm.toLinearMap

lemma proj_mem (n : ℤ) (u : U) : gr.proj n u ∈ gr.wt n := Subtype.property _

lemma proj_apply {m : ℤ} (n : ℤ) {u : U} (hu : u ∈ gr.wt m) :
    gr.proj n u = if m = n then u else 0 := by
  have h : (LinearEquiv.ofBijective (DirectSum.coeLinearMap gr.wt) gr.isInternal).symm u =
      DirectSum.lof ℂ ℤ (fun n => gr.wt n) m ⟨u, hu⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_lof gr.wt m ⟨u, hu⟩).symm
  rw [proj, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h]
  split_ifs with hmn
  · subst hmn
    rw [DirectSum.component.lof_self]; rfl
  · rw [DirectSum.component.of, dite_eq_right hmn]; rfl

/-- To prove something on all vectors that is closed under sums, it is enough to prove it for the
vectors that have a weight. -/
lemma induction {p : U → Prop} (h : ∀ n, ∀ u ∈ gr.wt n, p u) (h0 : p 0)
    (hadd : ∀ u v, p u → p v → p (u + v)) (u : U) : p u :=
  Submodule.iSup_induction gr.wt (motive := p)
    (by rw [gr.isInternal.submodule_iSup_eq_top]; trivial) h h0 hadd

lemma eq_zero_of_proj {u : U} (h : ∀ n, gr.proj n u = 0) : u = 0 := by
  refine (LinearEquiv.ofBijective (DirectSum.coeLinearMap gr.wt) gr.isInternal).symm.injective ?_
  rw [map_zero]
  exact DFinsupp.ext fun n => Subtype.ext (h n)

variable {gr}

/-- An eigenvector of `ω_(1)` with eigenvalue `m` has weight `m`. -/
lemma IsConformal.mem_of_eigen (hc : gr.IsConformal ω c) {m : ℤ} {u : U}
    (h : prod 1 ω u = (m : ℂ) • u) : u ∈ gr.wt m := by
  have h1 : ∀ n u, gr.proj n (prod 1 ω u) = (n : ℂ) • gr.proj n u := fun n u => by
    refine gr.induction (p := fun u => gr.proj n (prod 1 ω u) = (n : ℂ) • gr.proj n u)
      (fun k u hu => ?_) ?_ (fun u v hu hv => ?_) u
    · rw [hc.prod_one k u hu, map_smul, gr.proj_apply n hu]
      split_ifs with hk
      · rw [hk]
      · rw [smul_zero, smul_zero]
    · rw [map_zero, map_zero, smul_zero]
    · rw [map_add, map_add, map_add, hu, hv, smul_add]
  have h2 : u - gr.proj m u = 0 := gr.eq_zero_of_proj fun n => by
    rw [map_sub, gr.proj_apply n (gr.proj_mem m u)]
    split_ifs with hn
    · rw [hn, sub_self]
    · have h3 := h1 n u
      rw [h, map_smul, ← sub_eq_zero, ← sub_smul] at h3
      rw [(smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (Int.cast_injective.ne hn)), sub_zero]
  rw [sub_eq_zero.1 h2]
  exact gr.proj_mem m u

end Grading

section Graded

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [VertexAlgebra U] {ρ : Representation ℂ F4 U}
  {gr : Grading U} {ω : U} {c : ℂ}

/-- If `ω` is invariant, then `F₄` preserves the weights. -/
lemma rho_mem (hρ : IsAction ρ) (hc : gr.IsConformal ω c) (hω : ∀ g, ρ g ω = ω) (g : F4) {n : ℤ}
    {u : U} (hu : u ∈ gr.wt n) : ρ g u ∈ gr.wt n := by
  refine hc.mem_of_eigen ?_
  have h := hρ g 1 ω u
  rw [hc.prod_one n u hu, map_smul, hω] at h
  exact h.symm

lemma proj_rho (hρ : IsAction ρ) (hc : gr.IsConformal ω c) (hω : ∀ g, ρ g ω = ω) (n : ℤ) (g : F4)
    (u : U) : gr.proj n (ρ g u) = ρ g (gr.proj n u) := by
  refine gr.induction (p := fun u => gr.proj n (ρ g u) = ρ g (gr.proj n u))
    (fun k u hu => ?_) ?_ (fun u v hu hv => ?_) u
  · rw [gr.proj_apply n hu, gr.proj_apply n (rho_mem hρ hc hω g hu)]
    split_ifs
    · rfl
    · rw [map_zero]
  · rw [map_zero, map_zero, map_zero]
  · rw [map_add, map_add, map_add, map_add, hu, hv]

/-- If there is no `52` in weight `n`, then the vectors of weight `n` have no `52`-component. -/
lemma p52_eq_zero (hρ : IsAction ρ) (hU : IsLocallyFinite (realRep ρ)) (hc : gr.IsConformal ω c)
    (hω : ∀ g, ρ g ω = ω) {n : ℤ}
    (h : ∀ f : F4.onF.IntertwiningMap (realRep ρ), (∀ D, f D ∈ gr.wt n) → f = 0) {u : U}
    (hu : u ∈ gr.wt n) : p52 hU u = 0 := by
  have h1 : ∀ v ∈ iso52 ρ, gr.proj n v = 0 := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, D, rfl⟩ := hx
      exact DFunLike.congr_fun (h (compMap _ (proj_rho hρ hc hω n) f) fun D => gr.proj_mem n _) D
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul z x _ hx => rw [map_smul, hx, smul_zero]
  have h2 := p52_comm hU _ (proj_rho hρ hc hω n) u
  rw [h1 _ (p52_mem hU u), gr.proj_apply n hu, ite_eq_left rfl] at h2
  exact h2

/-- **Proposition 5.1**, the graded case. Let `U` be graded by nonnegative weights with `ω`
conformal and invariant, let `X` have weight 2 and `A` and `B` weight 3, and suppose that there is
no `52` in weights `0` and `1` and none in the products `B_u(2) X_a`. Then the identity (25) for `u`
and `a` holds if and only if `[B_u(1) X_a]₅₂ = ½ A_{φ(u,a)}`. -/
theorem condition_iff (hρ : IsAction ρ) (hU : IsLocallyFinite (realRep ρ))
    (hc : gr.IsConformal ω c) (hω : ∀ g, ρ g ω = ω) (hneg : ∀ n < 0, gr.wt n = ⊥)
    {X : V →ₗ[ℝ] U} {A : f4 →ₗ[ℝ] U} {B : W273 →ₗ[ℝ] U}
    (hX2 : ∀ a, X a ∈ gr.wt 2) (hA3 : ∀ D, A D ∈ gr.wt 3) (hB3 : ∀ u, B u ∈ gr.wt 3)
    (h0 : ∀ f : F4.onF.IntertwiningMap (realRep ρ), (∀ D, f D ∈ gr.wt 0) → f = 0)
    (h1 : ∀ f : F4.onF.IntertwiningMap (realRep ρ), (∀ D, f D ∈ gr.wt 1) → f = 0)
    (u : W273) (a : V) (h2 : p52 hU (prod 2 (B u) (X a)) = 0) :
    ∑ᶠ (j : ℕ) (_ : 1 ≤ j), ((-1) ^ (j + 1) / (j ! : ℂ)) •
      (transl ^ j) (p52 hU (prod j (B u) (X a))) =
        (1 / 2 : ℂ) • transl (A (phi (u ⊗ₜ[ℝ] a))) ↔
      p52 hU (prod 1 (B u) (X a)) = (1 / 2 : ℂ) • A (phi (u ⊗ₜ[ℝ] a)) := by
  have hw : ∀ k : ℤ, prod k (B u) (X a) ∈ gr.wt (4 - k) := fun k => by
    have h := gr.prod_mem k (hB3 u) (hX2 a)
    rwa [show (3 : ℤ) + 2 - k - 1 = 4 - k by ring] at h
  have hz : ∀ j : ℕ, 2 ≤ j → p52 hU (prod j (B u) (X a)) = 0 := fun j hj => by
    rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4 ∨ 5 ≤ j) with rfl | rfl | rfl | h5
    · exact h2
    · exact p52_eq_zero hρ hU hc hω h1 (hw 3)
    · exact p52_eq_zero hρ hU hc hω h0 (hw 4)
    · have h := hw j
      rw [hneg _ (by omega), Submodule.mem_bot] at h
      rw [h, map_zero]
  have hs : ∑ᶠ (j : ℕ) (_ : 1 ≤ j), ((-1) ^ (j + 1) / (j ! : ℂ)) •
      (transl ^ j) (p52 hU (prod j (B u) (X a))) = transl (p52 hU (prod 1 (B u) (X a))) := by
    rw [finsum_eq_single _ 1 fun j hj => ?_, finsum_eq_if, ite_eq_left le_rfl]
    · simp
    · rw [finsum_eq_if]
      split_ifs with h
      · rw [hz j (by omega), map_zero, smul_zero]
      · rfl
  rw [hs]
  refine ⟨fun h => ?_, fun h => by rw [h, map_smul]⟩
  refine sub_eq_zero.1 (eq_zero_of_transl (ω := ω) (k := ((3 : ℤ) : ℂ)) (by norm_num) ?_ ?_)
  · have h3 : ∀ v ∈ gr.wt 3, prod 1 ω v = ((3 : ℤ) : ℂ) • v := hc.prod_one 3
    have h4 := p52_comm hU (prod 1 ω) (fun g u => by rw [hρ, hω]) (prod 1 (B u) (X a))
    rw [h3 _ (hw 1), map_smul] at h4
    rw [map_sub, map_smul, h3 _ (hA3 _), ← h4]
    module
  · rw [map_sub, map_smul, h, sub_self]

/-- **Proposition 5.1**, the boxed identity: in the graded case (24) implies
`[B_u(1) X_a]₅₂ = ½ A_{φ(u,a)}`. -/
theorem condition_B273_graded (hρ : IsAction ρ) (hU : IsLocallyFinite (realRep ρ))
    (hc : gr.IsConformal ω c) (hω : ∀ g, ρ g ω = ω) (hneg : ∀ n < 0, gr.wt n = ⊥) {μ : ℂ}
    {X : V →ₗ[ℝ] U} {A : f4 →ₗ[ℝ] U} {B : W273 →ₗ[ℝ] U}
    (hX : ∀ g a, X (F4.onV g a) = ρ g (X a)) (hA : ∀ g D, A (F4.onF g D) = ρ g (A D))
    (hB : ∀ g u, B (on273 g u) = ρ g (B u))
    (h : ∀ a b, prod 0 (X a) (X b) =
      (1 / 2 : ℂ) • transl (X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω) +
        (A (dd (a : Albert) b) + B (pi273 (wedge2 a b))))
    (hX2 : ∀ a, X a ∈ gr.wt 2) (hA3 : ∀ D, A D ∈ gr.wt 3) (hB3 : ∀ u, B u ∈ gr.wt 3)
    (h0 : ∀ f : F4.onF.IntertwiningMap (realRep ρ), (∀ D, f D ∈ gr.wt 0) → f = 0)
    (h1 : ∀ f : F4.onF.IntertwiningMap (realRep ρ), (∀ D, f D ∈ gr.wt 1) → f = 0)
    (h2 : ∀ u a, p52 hU (prod 2 (B u) (X a)) = 0) (u : W273) (a : V) :
    p52 hU (prod 1 (B u) (X a)) = (1 / 2 : ℂ) • A (phi (u ⊗ₜ[ℝ] a)) :=
  (condition_iff hρ hU hc hω hneg hX2 hA3 hB3 h0 h1 u a (h2 u a)).1
    (condition_B273 hρ hU hω hX hA hB h u a)

end Graded

end

end AlbertCarrier
