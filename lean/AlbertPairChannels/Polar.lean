/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Section 5: the factorization of `P(q^{1/2}) P(K^{1/2})` into scale, shape and rotation
(Theorem 5.1), the compact factor as an associator (Proposition 5.2), its symmetries
(Corollary 5.4, Proposition 5.6), the basepoint identity (Proposition 5.15), the effect family
(Proposition 5.18), flatness (Proposition 5.20) and the transport of frames (Proposition 5.21).

All statements are for the Albert algebra `J = H₃(𝕆)`, of rank `3`; Theorem 5.1, Proposition 5.2
and Corollary 5.4 are stated in the paper for every Euclidean Jordan algebra.

The structure group is defined by `P(g x) = g P(x) g*`. The group `Str₊` is defined as the subgroup
that preserves the cone `Ω`; the paper gives this description of the identity component. An element
of the structure group that fixes the unit is an automorphism (`Str.fix_one`): for `x = e` the
equation gives `g g* = 1`, so `P(g x) = g P(x) g⁻¹`, and the value at `e` is `(g x)² = g(x²)`.
-/
import AlbertPairChannels.ConeExp
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open LinearMap (adjoint)
open scoped RealInnerProductSpace

/-! ### Uniqueness of the polar decomposition -/

section generic

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

lemma adj_mul (A B : Module.End ℝ W) : adjoint (A * B) = adjoint B * adjoint A :=
  LinearMap.adjoint_comp A B

lemma adj_one : adjoint (1 : Module.End ℝ W) = 1 := LinearMap.adjoint_id

/-- A positive definite square root is unique among the positive operators. -/
lemma posSqrt_unique {B C : Module.End ℝ W} (hB : LinearMap.IsSymmetric B)
    (hB' : ∀ x ≠ 0, 0 < ⟪B x, x⟫) (hC : C.IsPositive) (h : B * B = C * C) : B = C := by
  have hD : (B - C).IsSymmetric := hB.sub hC.isSymmetric
  have h0 : ∀ i, (B - C) (hD.eigenvectorBasis rfl i) = 0 := by
    intro i
    obtain ⟨v, hv⟩ : ∃ v, v = hD.eigenvectorBasis rfl i := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = hD.eigenvalues rfl i := ⟨_, rfl⟩
    have h1 : (B - C) v = m • v := by
      rw [hv, hm]; exact hD.apply_eigenvectorBasis rfl i
    have hv0 : v ≠ 0 := by rw [hv]; exact (hD.eigenvectorBasis rfl).orthonormal.ne_zero i
    have h2 : ⟪B ((B - C) v) + (B - C) (C v), v⟫ = 0 := by
      have h3 : B * (B - C) + (B - C) * C = 0 := by rw [mul_sub, sub_mul, h]; abel
      have h4 := LinearMap.congr_fun h3 v
      change B ((B - C) v) + (B - C) (C v) = 0 at h4
      rw [h4, inner_zero_left]
    rw [inner_add_left, hD (C v) v, h1, map_smul, real_inner_smul_left, real_inner_smul_right,
      ← mul_add] at h2
    have h3 := hB' v hv0
    have h4 : 0 ≤ ⟪C v, v⟫ := hC.inner_nonneg_left v
    have h5 := (mul_eq_zero.1 h2).resolve_right (by linarith)
    rw [← hv, h1, h5, zero_smul]
  exact sub_eq_zero.1 ((hD.eigenvectorBasis rfl).toBasis.ext fun i => by
    rw [OrthonormalBasis.coe_toBasis, h0]; rfl)

/-- The polar decomposition of an operator with a positive definite factor is unique. -/
theorem polar_unique' {A B U Q : Module.End ℝ W} (hA : LinearMap.IsSymmetric A)
    (hA' : ∀ x ≠ 0, 0 < ⟪A x, x⟫) (hB : B.IsPositive) (hU : ∀ y z, ⟪U y, U z⟫ = ⟪y, z⟫)
    (hQ : ∀ y z, ⟪Q y, Q z⟫ = ⟪y, z⟫) (h : A * U = B * Q) : B = A ∧ Q = U := by
  have key : ∀ {W' : Module.End ℝ W}, (∀ y z, ⟪W' y, W' z⟫ = ⟪y, z⟫) → W' * adjoint W' = 1 := by
    intro W' hW
    refine mul_eq_one_comm.1 (LinearMap.ext fun y => ext_inner_right ℝ fun z => ?_)
    change ⟪adjoint W' (W' y), z⟫ = ⟪y, z⟫
    rw [LinearMap.adjoint_inner_left, hW]
  have hBs : adjoint B = B := ((LinearMap.eq_adjoint_iff B B).2 hB.isSymmetric).symm
  have hAs : adjoint A = A := ((LinearMap.eq_adjoint_iff A A).2 hA).symm
  have h1 : A * A = B * B := by
    have h2 := congrArg (fun A : Module.End ℝ W => A * adjoint A) h
    simp only [adj_mul, hBs, hAs] at h2
    calc A * A = A * (U * adjoint U) * A := by rw [key hU, mul_one]
      _ = B * (Q * adjoint Q) * B := by simp only [mul_assoc] at h2 ⊢; exact h2
      _ = B * B := by rw [key hQ, mul_one]
  have h2 := posSqrt_unique hA hA' hB h1
  refine ⟨h2.symm, LinearMap.ext fun y => sub_eq_zero.1 ?_⟩
  rw [← h2] at h
  have h3 : A (Q y - U y) = 0 := by
    rw [map_sub, sub_eq_zero]; exact (LinearMap.congr_fun h y).symm
  by_contra hne
  have h4 := hA' _ hne
  rw [h3, inner_zero_left] at h4
  exact lt_irrefl _ h4

end generic

/-! ### The structure group -/

lemma toLin_mul (g h : J ≃ₗ[ℝ] J) :
    (g * h).toLinearMap = g.toLinearMap * h.toLinearMap := rfl
lemma toLin_one : (1 : J ≃ₗ[ℝ] J).toLinearMap = 1 := rfl
lemma toLin_inv_mul (g : J ≃ₗ[ℝ] J) : g⁻¹.toLinearMap * g.toLinearMap = 1 := by
  rw [← toLin_mul, inv_mul_cancel, toLin_one]

/-- The structure group `Str(J)`: the invertible linear maps with `P(g x) = g P(x) g*`. -/
def Str : Subgroup (J ≃ₗ[ℝ] J) where
  carrier := {g | ∀ x, P (g x) = g.toLinearMap * P x * adjoint g.toLinearMap}
  one_mem' x := by rw [toLin_one, adj_one, one_mul, mul_one, LinearEquiv.coe_one, id_eq]
  mul_mem' {g h} hg hh x := by
    rw [toLin_mul, adj_mul, LinearEquiv.mul_apply, hg, hh]
    simp only [mul_assoc]
  inv_mem' {g} hg x := by
    have h1 := toLin_inv_mul g
    have h2 : adjoint g.toLinearMap * adjoint g⁻¹.toLinearMap = 1 := by
      rw [← adj_mul, h1, adj_one]
    have h3 := hg (g⁻¹ x)
    rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq] at h3
    rw [h3]
    calc P (g⁻¹ x) = (g⁻¹.toLinearMap * g.toLinearMap) * P (g⁻¹ x) *
          (adjoint g.toLinearMap * adjoint g⁻¹.toLinearMap) := by rw [h1, h2, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]

lemma mem_Str {g : J ≃ₗ[ℝ] J} :
    g ∈ Str ↔ ∀ x, P (g x) = g.toLinearMap * P x * adjoint g.toLinearMap := Iff.rfl

/-- An element of the structure group that fixes the unit is an automorphism. -/
theorem Str.fix_one {g : J ≃ₗ[ℝ] J} (hg : g ∈ Str) (h1 : g 1 = 1) : g ∈ F4 := by
  have h2 := hg 1
  have e : P (1 : J) = 1 := P_one
  rw [h1, e, mul_one] at h2
  have h3 : adjoint g.toLinearMap * g.toLinearMap = 1 := mul_eq_one_comm.1 h2.symm
  -- `g` maps squares to squares
  have h4 : ∀ x, g x * g x = g (x * x) := fun x => by
    have h5 := LinearMap.congr_fun (hg x) 1
    have h6 : adjoint g.toLinearMap 1 = 1 := by
      have := LinearMap.congr_fun h3 1
      change adjoint g.toLinearMap (g 1) = 1 at this
      rwa [h1] at this
    rw [P_apply_one, Module.End.mul_apply, Module.End.mul_apply, h6, P_apply_one] at h5
    exact h5
  intro x y
  have h5 := h4 (x + y)
  rw [map_add, mul_add, add_mul, add_mul, h4, h4, mul_add, add_mul, add_mul, map_add, map_add,
    map_add, mul_comm (g y) (g x), mul_comm y x] at h5
  have h6 : (2 : ℝ) • g (x * y) = (2 : ℝ) • (g x * g y) := by
    rw [two_smul, two_smul]
    have := congrArg (fun z => z - g (x * x) - g (y * y)) h5
    rw [← sub_eq_zero] at this ⊢
    rw [← neg_eq_zero, ← this]; abel
  exact smul_right_injective J (two_ne_zero (α := ℝ)) h6

/-- The group `Str₊(J)`: the elements of the structure group that preserve the cone `Ω`. -/
def StrP : Subgroup (J ≃ₗ[ℝ] J) where
  carrier := {g | g ∈ Str ∧ ∀ x, g x ∈ Om ↔ x ∈ Om}
  one_mem' := ⟨Str.one_mem, fun _ => Iff.rfl⟩
  mul_mem' hg hh := ⟨Str.mul_mem hg.1 hh.1, fun x => (hg.2 _).trans (hh.2 x)⟩
  inv_mem' {g} hg := ⟨Str.inv_mem hg.1, fun x => by
    rw [← hg.2]; rw [show g (g⁻¹ x) = x from g.apply_symm_apply x]⟩

/-- The automorphisms belong to `Str₊`. -/
theorem F4_le_StrP : F4 ≤ StrP := by
  intro g hg
  refine ⟨fun x => ?_, fun x => mem_Om_map ⟨g, hg⟩⟩
  have h : adjoint g.toLinearMap = (g⁻¹).toLinearMap := by
    symm
    rw [LinearMap.eq_adjoint_iff]
    intro x y
    exact (F4.inner_map_right (⟨g, hg⟩ : F4) x y).symm
  rw [h]
  exact P_map_eq ⟨g, hg⟩ x

lemma adjoint_P (x : J) : adjoint (P x) = P x := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  exact fun y z => inner_P x y z

/-- The operator `P(x)` of an invertible element, as an invertible linear map. -/
noncomputable def PE (x : J) (hx : nrm x ≠ 0) : J ≃ₗ[ℝ] J :=
  LinearEquiv.ofLinearMap (P x) (P (invJ x)) (P_mul_invJ hx) (P_invJ_mul hx)

@[simp] lemma PE_apply (x : J) (hx : nrm x ≠ 0) (y : J) : PE x hx y = P x y := rfl

lemma nrm_invJ_ne {x : J} (hx : nrm x ≠ 0) : nrm (invJ x) ≠ 0 := fun h => by
  have h1 := congrArg nrm (LinearMap.congr_fun (P_mul_invJ hx) 1)
  rw [Module.End.mul_apply, nrm_P, nrm_P, h] at h1
  change _ = nrm 1 at h1
  rw [nrm_one] at h1; norm_num at h1

lemma PE_mem (x : J) (hx : nrm x ≠ 0) : PE x hx ∈ StrP := by
  refine ⟨fun y => ?_, fun y => ⟨fun h => ?_, P_mem_Om hx⟩⟩
  · change P (P x y) = P x * P y * adjoint (P x)
    rw [adjoint_P, fundamental, mul_assoc]; rfl
  · have h1 := P_mem_Om (nrm_invJ_ne hx) h
    have h2 := LinearMap.congr_fun (P_invJ_mul hx) y
    change P (invJ x) (P x y) = y at h2
    rwa [PE_apply, h2] at h1

/-! ### The transvection section -/

/-- The canonical section `𝔰(x) = P(x^{1/2})` over the cone. -/
noncomputable def Ps (x : J) : Module.End ℝ J := P (sqrtJ x)

/-- The operator `P(x^{-1/2})`. -/
noncomputable def Pn (x : J) : Module.End ℝ J := P (invJ (sqrtJ x))

/-- The operation `x ⋆ y = P(x^{1/2}) y`, so that `S = q ⋆ K`. -/
noncomputable def starJ (x y : J) : J := Ps x y

section cone

variable {q K x y z : J}

lemma nrm_sqrtJ_ne (hx : x ∈ Om) : nrm (sqrtJ x) ≠ 0 := (nrm_pos (sqrtJ_mem hx)).ne'

lemma Pn_mul_Ps (hx : x ∈ Om) : Pn x * Ps x = 1 := P_invJ_mul (nrm_sqrtJ_ne hx)
lemma Ps_mul_Pn (hx : x ∈ Om) : Ps x * Pn x = 1 := P_mul_invJ (nrm_sqrtJ_ne hx)
lemma Pn_Ps (hx : x ∈ Om) (y : J) : Pn x (Ps x y) = y := LinearMap.congr_fun (Pn_mul_Ps hx) y
lemma Ps_Pn (hx : x ∈ Om) (y : J) : Ps x (Pn x y) = y := LinearMap.congr_fun (Ps_mul_Pn hx) y
lemma Ps_one (hx : x ∈ Om) : Ps x 1 = x := P_sqrtJ_one hx
lemma Pn_self (hx : x ∈ Om) : Pn x x = 1 := by
  conv_lhs => rw [← Ps_one hx]
  rw [Ps_one hx]
  conv_lhs => arg 2; rw [← Ps_one hx]
  exact Pn_Ps hx 1

lemma Pn_eq (hx : x ∈ Om) : Pn x = Ps (invJ x) := by rw [Pn, Ps, sqrtJ_invJ hx]

lemma starJ_mem (hx : x ∈ Om) (hy : y ∈ Om) : starJ x y ∈ Om := P_mem_Om (nrm_sqrtJ_ne hx) hy

lemma Pn_mem_Om (hx : x ∈ Om) (hy : y ∈ Om) : Pn x y ∈ Om :=
  P_mem_Om (nrm_invJ_ne (nrm_sqrtJ_ne hx)) hy

lemma Ps_symm (x y z : J) : ⟪Ps x y, z⟫ = ⟪y, Ps x z⟫ := inner_P _ _ _
lemma Pn_symm (x y z : J) : ⟪Pn x y, z⟫ = ⟪y, Pn x z⟫ := inner_P _ _ _

/-- The equivariance `φ 𝔰(z) = 𝔰(φ z) φ` of the section. -/
lemma Ps_map (g : F4) (x y : J) : Ps (g x) (g y) = g (Ps x y) := by
  rw [Ps, sqrtJ_map, F4.P_map, Ps]

lemma Pn_map (g : F4) (x y : J) : Pn (g x) (g y) = g (Pn x y) := by
  rw [Pn, sqrtJ_map, invJ_map, F4.P_map, Pn]

/-- `P(x^{1/2})` as an element of `Str₊`. -/
noncomputable def PsE (x : J) (hx : x ∈ Om) : J ≃ₗ[ℝ] J := PE (sqrtJ x) (nrm_sqrtJ_ne hx)

lemma PsE_apply (hx : x ∈ Om) (y : J) : PsE x hx y = Ps x y := rfl
lemma PsE_inv_apply (hx : x ∈ Om) (y : J) : (PsE x hx)⁻¹ y = Pn x y := rfl
lemma PsE_mem (hx : x ∈ Om) : PsE x hx ∈ StrP := PE_mem _ _

/-- Every `g` in `Str₊` has a unique expression `g = 𝔰(p) φ` with `p` in `Ω` and an automorphism
`φ`, and `p = g e`. -/
theorem StrP.decomposition {g : J ≃ₗ[ℝ] J} (hg : g ∈ StrP) :
    g 1 ∈ Om ∧ (∃! φ : F4, ∀ y, g y = Ps (g 1) (φ y)) ∧
      ∀ p ∈ Om, ∀ φ : F4, (∀ y, g y = Ps p (φ y)) → p = g 1 := by
  have h1 : g 1 ∈ Om := (hg.2 1).2 one_mem_Om
  refine ⟨h1, ?_, fun p hp φ h => ?_⟩
  · have h2 : (PsE (g 1) h1)⁻¹ * g ∈ F4 := by
      refine Str.fix_one (Str.mul_mem (Str.inv_mem (PsE_mem h1).1) hg.1) ?_
      rw [LinearEquiv.mul_apply, PsE_inv_apply, Pn_self h1]
    obtain ⟨φ, hφ⟩ : ∃ φ : F4, ∀ y, φ y = Pn (g 1) (g y) := ⟨⟨_, h2⟩, fun y => by
      change ((PsE (g 1) h1)⁻¹ * g) y = _
      rw [LinearEquiv.mul_apply, PsE_inv_apply]⟩
    refine ⟨φ, fun y => ?_, fun φ' h => F4.ext fun y => ?_⟩
    · rw [hφ, Ps_Pn h1]
    · rw [hφ, h y, Pn_Ps h1]
  · have := h 1
    rw [F4.map_one, Ps_one hp] at this
    exact this.symm

/-! ### The compact factor -/

lemma Ps_isPositive (hx : x ∈ Om) : (Ps x).IsPositive := by
  rw [LinearMap.isPositive_iff]
  refine ⟨Ps_symm x, fun y => ?_⟩
  by_cases hy : y = 0
  · rw [hy, inner_zero_right]
  · exact (P_posDef (sqrtJ_mem hx) hy).le

/-- The operator `P(S^{-1/2}) P(q^{1/2}) P(K^{1/2})` with `S = P(q^{1/2}) K`. -/
noncomputable def UcL (q K : J) : Module.End ℝ J := Pn (starJ q K) * Ps q * Ps K

lemma UcL_mem (hq : q ∈ Om) (hK : K ∈ Om) : ∃ g : F4, ∀ y, g y = UcL q K y := by
  have hS := starJ_mem hq hK
  have h : (PsE _ hS)⁻¹ * PsE q hq * PsE K hK ∈ F4 := by
    refine Str.fix_one (Str.mul_mem (Str.mul_mem (Str.inv_mem (PsE_mem hS).1) (PsE_mem hq).1)
      (PsE_mem hK).1) ?_
    rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, PsE_inv_apply, PsE_apply, PsE_apply,
      Ps_one hK]
    exact Pn_self hS
  refine ⟨⟨_, h⟩, fun y => ?_⟩
  change ((PsE _ hS)⁻¹ * PsE q hq * PsE K hK) y = _
  rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, PsE_inv_apply, PsE_apply, PsE_apply]; rfl

open Classical in
/-- The compact factor `𝒰(q, K) = P(S^{-1/2}) P(q^{1/2}) P(K^{1/2})` as an element of `F₄`, for
`q, K` in `Ω`; for other arguments the value is `1`. -/
noncomputable def Uc (q K : J) : F4 :=
  if h : q ∈ Om ∧ K ∈ Om then (UcL_mem h.1 h.2).choose else 1

lemma Uc_apply (hq : q ∈ Om) (hK : K ∈ Om) (y : J) :
    Uc q K y = Pn (starJ q K) (Ps q (Ps K y)) := by
  rw [Uc, dite_eq_left (And.intro hq hK)]
  exact (UcL_mem hq hK).choose_spec y

/-- The first identity of Proposition 5.2: `𝔰(x) 𝔰(y) = 𝔰(x ⋆ y) 𝒰(x, y)`. -/
theorem Ps_Ps (hx : x ∈ Om) (hy : y ∈ Om) (z : J) :
    Ps x (Ps y z) = Ps (starJ x y) (Uc x y z) := by
  rw [Uc_apply hx hy, Ps_Pn (starJ_mem hx hy)]

/-- The compact factor is determined by `𝔰(x) 𝔰(y) = 𝔰(p) φ`. -/
lemma Uc_unique (hx : x ∈ Om) (hy : y ∈ Om) {p : J} (hp : p ∈ Om) {φ : F4}
    (h : ∀ z, Ps x (Ps y z) = Ps p (φ z)) : p = starJ x y ∧ φ = Uc x y := by
  have h1 : p = starJ x y := by
    have := h 1
    rw [F4.map_one, Ps_one hp, Ps_one hy] at this
    exact this.symm
  refine ⟨h1, F4.ext fun z => ?_⟩
  rw [Uc_apply hx hy, h, ← h1, Pn_Ps hp]

/-- **Theorem 5.1**, for `J = H₃(𝕆)`: `A(q, K) = P(q^{1/2}) P(K^{1/2})` is the product of the
positive operator `P(S^{1/2})`, `S = P(q^{1/2}) K`, and the automorphism `𝒰(q, K)`, and this is the
only expression of `A(q, K)` as a product of a positive self-adjoint operator and an orthogonal
one. -/
theorem polar (hq : q ∈ Om) (hK : K ∈ Om) :
    P (sqrtJ q) * P (sqrtJ K) = P (sqrtJ (P (sqrtJ q) K)) * (Uc q K).1.toLinearMap ∧
    (P (sqrtJ (P (sqrtJ q) K))).IsPositive ∧
    (∀ y, Uc q K y = P (invJ (sqrtJ (P (sqrtJ q) K))) (P (sqrtJ q) (P (sqrtJ K) y))) ∧
    ∀ B W : Module.End ℝ J, B.IsPositive → (∀ y z, ⟪W y, W z⟫ = ⟪y, z⟫) →
      P (sqrtJ q) * P (sqrtJ K) = B * W →
      B = P (sqrtJ (P (sqrtJ q) K)) ∧ W = (Uc q K).1.toLinearMap := by
  have h1 : P (sqrtJ q) * P (sqrtJ K) =
      P (sqrtJ (P (sqrtJ q) K)) * (Uc q K).1.toLinearMap := LinearMap.ext fun y => Ps_Ps hq hK y
  refine ⟨h1, Ps_isPositive (starJ_mem hq hK), Uc_apply hq hK, fun B W hB hW h => ?_⟩
  exact polar_unique' (Ps_symm (starJ q K))
    (fun y hy => P_posDef (sqrtJ_mem (starJ_mem hq hK)) hy) hB
    (fun y z => F4.inner_map (Uc q K) y z) hW (h1.symm.trans h)

/-- The scale `δ = ⅓ log det S`. -/
noncomputable def dil (q K : J) : ℝ := Real.log (nrm (starJ q K)) / 3

/-- The shape `S̃ = e^{-δ} S`. -/
noncomputable def shp (q K : J) : J := Real.exp (-dil q K) • starJ q K

lemma sqrtJ_smul (hx : x ∈ Om) {r : ℝ} (hr : 0 < r) : sqrtJ (r • x) = √r • sqrtJ x := by
  refine sqrtJ_unique (smul_mem_Om (sqrtJ_mem hx) (Real.sqrt_pos.2 hr)) ?_
  rw [smul_mul_smul_comm, sqrtJ_mul_self hx, Real.mul_self_sqrt hr.le]

lemma Ps_smul (hx : x ∈ Om) {r : ℝ} (hr : 0 < r) : Ps (r • x) = r • Ps x := by
  rw [Ps, sqrtJ_smul hx hr, P_smul, Real.sq_sqrt hr.le, Ps]

/-- **Theorem 5.1**, the splitting into scale, shape and rotation:
`A(q, K) = e^δ P(S̃^{1/2}) 𝒰(q, K)` with `det S̃ = 1`. -/
theorem scale_shape_rotation (hq : q ∈ Om) (hK : K ∈ Om) :
    nrm (shp q K) = 1 ∧
    P (sqrtJ q) * P (sqrtJ K) =
      Real.exp (dil q K) • (P (sqrtJ (shp q K)) * (Uc q K).1.toLinearMap) := by
  have hS := starJ_mem hq hK
  constructor
  · rw [shp, nrm_smul, ← Real.exp_nat_mul]
    have h : ((3 : ℕ) : ℝ) * -dil q K = -Real.log (nrm (starJ q K)) := by
      rw [dil]; push_cast; ring
    rw [h, Real.exp_neg, Real.exp_log (nrm_pos hS), inv_mul_cancel₀ (nrm_pos hS).ne']
  · have h1 : P (sqrtJ (shp q K)) = Real.exp (-dil q K) • Ps (starJ q K) :=
      Ps_smul hS (Real.exp_pos _)
    rw [h1, smul_mul_assoc, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    exact (polar hq hK).1

/-- **Proposition 5.2**: `x ⋆ (y ⋆ z) = (x ⋆ y) ⋆ (𝒰(x, y) z)` and
`𝒰(x, y ⋆ z) 𝒰(y, z) = 𝒰(x ⋆ y, 𝒰(x, y) z) 𝒰(x, y)`. -/
theorem associator (hx : x ∈ Om) (hy : y ∈ Om) (hz : z ∈ Om) :
    (∀ w, Ps x (Ps y w) = Ps (starJ x y) (Uc x y w)) ∧
    starJ x (starJ y z) = starJ (starJ x y) (Uc x y z) ∧
    Uc x (starJ y z) * Uc y z = Uc (starJ x y) (Uc x y z) * Uc x y := by
  have hxy := starJ_mem hx hy
  have hyz := starJ_mem hy hz
  have hu : Uc x y z ∈ Om := (mem_Om_map _).2 hz
  refine ⟨Ps_Ps hx hy, Ps_Ps hx hy z, F4.ext fun w => ?_⟩
  have h1 : Ps x (Ps y (Ps z w)) =
      Ps (starJ x (starJ y z)) (Uc x (starJ y z) (Uc y z w)) := by
    rw [Ps_Ps hy hz, Ps_Ps hx hyz]
  have h2 : Ps x (Ps y (Ps z w)) = Ps (starJ (starJ x y) (Uc x y z))
      (Uc (starJ x y) (Uc x y z) (Uc x y w)) := by
    rw [Ps_Ps hx hy, ← Ps_map, Ps_Ps hxy hu]
  have h3 : starJ x (starJ y z) = starJ (starJ x y) (Uc x y z) := Ps_Ps hx hy z
  rw [h1, h3] at h2
  have h4 := congrArg (Pn (starJ (starJ x y) (Uc x y z))) h2
  rwa [Pn_Ps (starJ_mem hxy hu), Pn_Ps (starJ_mem hxy hu)] at h4

/-- **Corollary 5.4**: `δ(q, K) = ⅓ (log det q + log det K)`. -/
theorem dilation_split (hq : q ∈ Om) (hK : K ∈ Om) :
    dil q K = (Real.log (nrm q) + Real.log (nrm K)) / 3 := by
  have h : nrm (starJ q K) = nrm q * nrm K := by
    rw [starJ, Ps, nrm_P]
    have h1 := congrArg nrm (P_sqrtJ_one hq)
    rw [nrm_P, nrm_one, mul_one] at h1
    rw [h1]
  rw [dil, h, Real.log_mul (nrm_pos hq).ne' (nrm_pos hK).ne']

/-- **Proposition 5.6**: `𝒰(K, q) = 𝒰(q, K)⁻¹` and `𝒰(q⁻¹, K⁻¹) = 𝒰(q, K)`. -/
theorem symmetries (hq : q ∈ Om) (hK : K ∈ Om) :
    Uc K q = (Uc q K)⁻¹ ∧ Uc (invJ q) (invJ K) = Uc q K := by
  have hS := starJ_mem hq hK
  -- the adjoint of `𝔰(q) 𝔰(K) = 𝔰(S) 𝒰`
  have key : ∀ z, Ps K (Ps q z) = (Uc q K)⁻¹ (Ps (starJ q K) z) := fun z => by
    refine ext_inner_right ℝ fun w => ?_
    rw [Ps_symm, Ps_symm, Ps_Ps hq hK, ← Ps_symm, F4.inner_map_right]
  constructor
  · refine ((Uc_unique hK hq (p := (Uc q K)⁻¹ (starJ q K)) ((mem_Om_map _).2 hS)
      (φ := (Uc q K)⁻¹) fun z => ?_).2).symm
    rw [key, Ps_map]
  · refine ((Uc_unique (invJ_mem hq) (invJ_mem hK) (invJ_mem hS) (φ := Uc q K) fun z => ?_).2).symm
    rw [← Pn_eq hq, ← Pn_eq hK, ← Pn_eq hS]
    -- both sides are inverse to the adjoint
    have h1 : Pn q (Pn K z) = Pn q (Pn K (Ps K (Ps q (Pn (starJ q K) (Uc q K z))))) := by
      rw [key, Ps_Pn hS, F4.inv_apply]
    rw [h1, Pn_Ps hK, Pn_Ps hq]

/-! ### The based holonomy and the effect family -/

/-- The based holonomy `P(k^{-1/2}) P(q^{1/2}) P(c^{1/2})`, `c = P(q^{-1/2}) k`, of the geodesic
triangle with the vertices `e, q, k`. -/
noncomputable def hol (q k : J) : Module.End ℝ J :=
  P (invJ (sqrtJ k)) * P (sqrtJ q) * P (sqrtJ (P (invJ (sqrtJ q)) k))

/-- **Proposition 5.15**: `hol(q, k) = 𝒰(q, P(q^{-1/2}) k)`. -/
theorem basepoint {k : J} (hq : q ∈ Om) (hk : k ∈ Om) :
    hol q k = (Uc q (P (invJ (sqrtJ q)) k)).1.toLinearMap := by
  have hc : Pn q k ∈ Om := Pn_mem_Om hq hk
  refine LinearMap.ext fun y => ?_
  refine Eq.trans ?_ (Uc_apply hq hc y).symm
  rw [starJ, Ps_Pn hq]; rfl

/-- **Proposition 5.18**: with `K = ∑ k_j`, `S = P(q^{1/2}) K`, `E_j = P(S^{-1/2}) P(q^{1/2}) k_j`
and `Ê_j = P(K^{-1/2}) k_j`, one has `∑ E_j = e` and `E_j = 𝒰(q, K) Ê_j` for every `j`; and
`∑ a_j E_j = P(S^{-1/2}) P(q^{1/2}) M` with `M = ∑ a_j k_j`. The family is not empty. -/
theorem effects {ι : Type*} [Fintype ι] [Nonempty ι] (hq : q ∈ Om) {k : ι → J}
    (hk : ∀ j, k j ∈ Om) (hK : K = ∑ j, k j) {S : J} (hS : S = P (sqrtJ q) K) {Ef Eh : ι → J}
    (hEf : ∀ j, Ef j = P (invJ (sqrtJ S)) (P (sqrtJ q) (k j)))
    (hEh : ∀ j, Eh j = P (invJ (sqrtJ K)) (k j)) :
    ∑ j, Ef j = 1 ∧ (∀ j, Ef j = Uc q K (Eh j)) ∧
      ∀ a : ι → ℝ, ∑ j, a j • Ef j = P (invJ (sqrtJ S)) (P (sqrtJ q) (∑ j, a j • k j)) := by
  have hK' : K ∈ Om := by rw [hK]; exact sum_mem_Om univ_nonempty fun j _ => hk j
  have hS' : S ∈ Om := by rw [hS]; exact starJ_mem hq hK'
  refine ⟨?_, fun j => ?_, fun a => ?_⟩
  · simp only [hEf]
    rw [← map_sum, ← map_sum, ← hK, ← hS]
    exact Pn_self hS'
  · rw [hEf, hEh, Uc_apply hq hK']
    have h := Ps_Pn hK' (k j)
    rw [Pn] at h
    rw [h, hS]; rfl
  · simp only [hEf]
    rw [map_sum, map_sum]
    exact sum_congr rfl fun j _ => by rw [map_smul, map_smul]

/-- The moments `K = ∑ k_j` and `M = ∑ a_j k_j` add over a disjoint union of index sets. -/
theorem moments_union {ι : Type*} [DecidableEq ι] {B C : Finset ι} (h : Disjoint B C) (k : ι → J)
    (a : ι → ℝ) : ∑ j ∈ B ∪ C, k j = ∑ j ∈ B, k j + ∑ j ∈ C, k j ∧
      ∑ j ∈ B ∪ C, a j • k j = ∑ j ∈ B, a j • k j + ∑ j ∈ C, a j • k j :=
  ⟨sum_union h, sum_union h⟩

end cone

end AlbertPairChannels
