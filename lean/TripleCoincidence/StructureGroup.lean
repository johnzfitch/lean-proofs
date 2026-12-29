/-
"The Triple Coincidence at c = 26", Theorem 5.1 (Albert / supergravity identification), which is
Proposition 1.1 (i), and the statements of Section 2 on the reduced structure group that it uses.

As in Section 2.4, `Str` is the group of the linear bijections of `J` that preserve the cubic norm.
It is proved that the stabilizer of the unit in it is `Aut(J)` (`stab_one`), that its Lie algebra
is `redStr = L(J₀) ⊕ Der(J)` (`norm_algebra`, `exp_mem_Str_iff`), of dimension `78`, and that the
quotient of this Lie algebra by `Der(J)`, the tangent space of the coset space at the identity, is
isomorphic to `J₀` as an `F₄`-module by `A ↦ A 1` (`tangent_iso`). The paper refers to the
literature for these facts. The names `E₆₍₋₂₆₎` and `F₄` for the two groups are not proved.
-/
import TripleCoincidence.CubicInvariant
import AlbertPairChannels.StructureAlgebra
import AlbertPairChannels.LogChart

namespace TripleCoincidence

open AlbertPairChannels AlbertPairChannels.J
open Module (finrank)
open scoped RealInnerProductSpace
open NormedSpace (exp)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The reduced structure group: the linear bijections of `J` that preserve the cubic norm. -/
def Str : Subgroup (J ≃ₗ[ℝ] J) where
  carrier := {g | ∀ x, nrm (g x) = nrm x}
  mul_mem' {f g} hf hg x := (hf (g x)).trans (hg x)
  one_mem' _ := rfl
  inv_mem' {g} hg x := by
    change nrm (g.symm x) = nrm x
    rw [← hg, LinearEquiv.apply_symm_apply]

lemma mem_Str {g : J ≃ₗ[ℝ] J} : g ∈ Str ↔ ∀ x, nrm (g x) = nrm x := Iff.rfl

lemma sharp_one : sharp (1 : J) = 1 := by
  rw [sharp_eq, sig, one_mul, tr_one]; module

lemma nrm_one_add (t : ℝ) (y : J) :
    nrm ((1 : J) + t • y) = 1 + t * tr y + t ^ 2 * sig y + t ^ 3 * nrm y := by
  rw [nrm_add, nrm_one, sharp_one, inner_one_left, inner_one_left, sharp_smul, map_smul, map_smul,
    tr_sharp, nrm_smul, smul_eq_mul, smul_eq_mul]

/-- **Section 2.3**: `F₄ = Aut(J)` is the stabilizer of the unit in the group of the linear maps
that preserve the cubic norm. -/
theorem stab_one {g : J ≃ₗ[ℝ] J} : g ∈ Str ∧ g 1 = 1 ↔ g ∈ F4 := by
  constructor
  · rintro ⟨hg, h1⟩
    have key : ∀ (y : J) (t : ℝ), 1 + t * tr (g y) + t ^ 2 * sig (g y) + t ^ 3 * nrm (g y) =
        1 + t * tr y + t ^ 2 * sig y + t ^ 3 * nrm y := fun y t => by
      rw [← nrm_one_add, ← nrm_one_add, ← hg (1 + t • y), map_add, map_smul, h1]
    have ht : ∀ y, tr (g y) = tr y := fun y => by
      have a := key y 1
      have b := key y (-1)
      rw [hg y] at a b
      linarith
    have hs : ∀ y, sig (g y) = sig y := fun y => by
      have a := key y 1
      rw [hg y, ht y] at a
      linarith
    have hq : ∀ y, tr (g y * g y) = tr (y * y) := fun y => by
      have a := hs y
      rw [sig, sig, ht] at a
      linarith
    let f : V →ₗ[ℝ] V := (g.toLinearMap ∘ₗ V.subtype).codRestrict V fun x =>
      mem_V.2 ((ht _).trans (tr_coe x))
    let f' : V →ₗ[ℝ] V := (g.symm.toLinearMap ∘ₗ V.subtype).codRestrict V fun x => mem_V.2 (by
      change tr (g.symm x) = 0
      rw [← ht, LinearEquiv.apply_symm_apply, tr_coe])
    let e : V ≃ₗ[ℝ] V := LinearEquiv.ofLinearMap f f'
      (LinearMap.ext fun x => Subtype.ext (g.apply_symm_apply _))
      (LinearMap.ext fun x => Subtype.ext (g.symm_apply_apply _))
    let h : V ≃ₗᵢ[ℝ] V := ⟨e, fun x => by
      rw [@norm_eq_sqrt_real_inner V, @norm_eq_sqrt_real_inner V]
      exact congrArg Real.sqrt (hq x)⟩
    obtain ⟨k, hk⟩ := (fixes_norm_iff (h := h)).1 fun x => hg x
    have : g = k.1 := LinearEquiv.ext fun z => by
      rw [eq_tr_add z, map_add, map_smul, h1]
      change _ = k ((tr z / 3) • (1 : J) + (pi0 z : J))
      rw [F4.map_add, F4.map_smul, F4.map_one]
      exact congrArg (fun w : V => (tr z / 3) • (1 : J) + (w : J))
        (congrArg (fun q : V ≃ₗᵢ[ℝ] V => q (pi0 z)) hk).symm
    rw [this]; exact k.2
  · intro hg
    exact ⟨fun x => F4.nrm_map ⟨g, hg⟩ x, F4.map_one ⟨g, hg⟩⟩

lemma F4_le_Str : F4 ≤ Str := fun _ hg => (stab_one.2 hg).1

/-! ### The Lie algebra of the structure group -/

/-- A linear map that annihilates the cubic norm is the sum of the multiplication by a traceless
element and a derivation. With `AlbertPairChannels.redStr_sharp` this determines the Lie algebra of
the structure group. -/
theorem norm_algebra {A : Module.End ℝ J} : (∀ x, ⟪sharp x, A x⟫ = 0) ↔ A ∈ redStr := by
  refine ⟨fun h => ?_, redStr_sharp⟩
  have h1 : tr (A 1) = 0 := by rw [← inner_one_left, ← h 1, sharp_one]
  set B : Module.End ℝ J := A - L (A 1) with hB
  have hL : L (A 1) ∈ redStr := ⟨⟨A 1, mem_V.2 h1⟩, 0, DerJ.zero_mem, (add_zero _).symm⟩
  have hB1 : B 1 = 0 := by
    rw [hB, LinearMap.sub_apply, L_apply, mul_one, sub_self]
  have h2 : ∀ x, ⟪sharp x, B x⟫ = 0 := fun x => by
    rw [hB, LinearMap.sub_apply, inner_sub_right, h, redStr_sharp hL, sub_zero]
  have key : ∀ (y : J) (s : ℝ),
      s * tr (B y) + s ^ 2 * (tr y * tr (B y) - ⟪y, B y⟫) = 0 := fun y s => by
    have a := h2 (1 + s • y)
    have b := h2 y
    rw [map_add, hB1, zero_add, map_smul, real_inner_smul_right, sharp_add, sharp_one, sharp_smul,
      cross_eq, tr_one, one_mul, inner_one_left, inner_add_left, inner_add_left, inner_add_left,
      inner_sub_left, inner_sub_left] at a
    simp only [real_inner_smul_left, map_smul, smul_eq_mul, inner_one_left, b] at a
    linear_combination a
  have ht : ∀ y, tr (B y) = 0 := fun y => by linarith [key y 1, key y (-1)]
  have hs : ∀ y, ⟪y, B y⟫ = 0 := fun y => by
    have := key y 1
    rw [ht] at this; linarith
  have hsk : ∀ y z, ⟪y, B z⟫ = -⟪B y, z⟫ := fun y z => by
    have a := hs (y + z)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hs, hs,
      real_inner_comm (B y) z] at a
    linarith
  have hc : ∀ y, ⟪y * y, B y⟫ = 0 := fun y => by
    have a := h2 y
    rw [sharp_eq, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      inner_one_left, ht, hs] at a
    linarith
  have hd : ∀ y, B (y * y) = (2 : ℝ) • (y * B y) := fun y => ext_inner_right ℝ fun z => by
    have a := hc (y + z)
    have b := hc (y - z)
    have c := hc z
    have d := hc y
    simp only [map_add, map_sub, add_mul, mul_add, sub_mul, mul_sub, inner_add_left,
      inner_add_right, inner_sub_left, inner_sub_right, mul_comm z y] at a b
    have e : ⟪y * z, B y⟫ = ⟪y * B y, z⟫ := by
      rw [inner_mul_left, real_inner_comm]
    have f := hsk (y * y) z
    rw [real_inner_smul_left]
    linarith
  have hD : B ∈ DerJ := fun x y => by
    have a := hd (x + y)
    have b1 := hd x
    have b2 := hd y
    simp only [add_mul, mul_add, map_add, mul_comm y x, smul_add] at a
    have b : (2 : ℝ) • B (x * y) = (2 : ℝ) • (B x * y + x * B y) := by
      rw [mul_comm (B x) y]
      linear_combination (norm := module) a - b1 - b2
    exact smul_right_injective J (two_ne_zero (α := ℝ)) b
  have : A = L (A 1) + B := by rw [hB]; abel
  rw [this]
  exact redStr.add_mem hL ⟨0, B, hD, by rw [Submodule.coe_zero, map_zero, zero_add]⟩

lemma hasFDerivAt_nrm (x : J) : HasFDerivAt (fun x : J => nrm x) (innerSL ℝ (sharp x)) x := by
  have h0 : (fun x : J => nrm x) =
      fun x => (1 / 6 : ℝ) * ⟪crossL.toContinuousBilinearMap x x, x⟫ := funext fun x => by
    change _ = (1 / 6 : ℝ) * ⟪cross x x, x⟫
    rw [inner_cross_dN, dN_self]; ring
  rw [h0]
  have h1 := (crossL.toContinuousBilinearMap.hasFDerivAt_of_bilinear (hasFDerivAt_id x)
    (hasFDerivAt_id x)).inner ℝ (hasFDerivAt_id x)
  refine (h1.const_mul (1 / 6 : ℝ)).congr_fderiv ?_
  ext h
  change (1 / 6 : ℝ) * (⟪cross x x, h⟫ + ⟪cross x h + cross h x, x⟫) = ⟪sharp x, h⟫
  rw [cross_comm h x, inner_add_left, real_inner_comm x (cross x h), inner_cross_self, cross_self,
    real_inner_smul_left]
  ring

/-- The Lie algebra of the structure group: the maps `e^{tA}` preserve the cubic norm for all real
`t` if and only if `A` is in `redStr = L(J₀) ⊕ Der(J)`. -/
theorem exp_mem_Str_iff {A : Module.End ℝ J} :
    (∀ (t : ℝ) x, nrm (exp (t • toC A) x) = nrm x) ↔ A ∈ redStr := by
  have hd : ∀ (x : J) (t : ℝ), HasDerivAt (fun t : ℝ => nrm (exp (t • toC A) x))
      ⟪sharp (exp (t • toC A) x), A (exp (t • toC A) x)⟫ t := fun x t => by
    have h2 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (toC A) t).clm_apply (hasDerivAt_const t x)
    have h3 := (hasFDerivAt_nrm (exp (t • toC A) x)).comp_hasDerivAt t h2
    refine h3.congr_deriv ?_
    rw [map_zero, add_zero]; rfl
  rw [← norm_algebra]
  constructor
  · intro h x
    have h1 := hd x 0
    have h2 : (fun t : ℝ => nrm (exp (t • toC A) x)) = fun _ => nrm x := funext fun t => h t x
    rw [h2, zero_smul, NormedSpace.exp_zero] at h1
    exact h1.unique (hasDerivAt_const 0 _)
  · intro h t x
    have h1 := is_const_of_deriv_eq_zero (fun t => (hd x t).differentiableAt)
      (fun t => (hd x t).deriv.trans (h _)) t 0
    rw [h1, zero_smul, NormedSpace.exp_zero]; rfl

/-! ### The tangent space of the coset space -/

/-- The derivations as a subspace of the Lie algebra of the structure group. -/
noncomputable def derStr : Submodule ℝ redStr := DerJ.toSubmodule.comap redStr.toSubmodule.subtype

lemma mem_derStr {A : redStr} : A ∈ derStr ↔ A.1 1 = 0 := by
  obtain ⟨_, u, D, hD, rfl⟩ := A
  change L (u : J) + D ∈ DerJ ↔ (L (u : J) + D) 1 = 0
  rw [L_add_der_one _ hD]
  constructor
  · intro h
    have := DerJ.map_one h
    rwa [L_add_der_one _ hD] at this
  · intro h
    rwa [h, map_zero, zero_add]

/-- The action of `F₄` on the Lie algebra of the structure group, `A ↦ g A g⁻¹`. -/
noncomputable def rhoStr : Representation ℝ F4 redStr where
  toFun g :=
    { toFun := fun A => ⟨g.1.toLinearMap ∘ₗ A.1 ∘ₗ (g⁻¹).1.toLinearMap, norm_algebra.1 fun x => by
        change ⟪sharp x, g (A.1 (g⁻¹ x))⟫ = 0
        rw [F4.inner_map_right, ← F4.sharp_map]
        exact redStr_sharp A.2 _⟩
      map_add' := fun D E => Subtype.ext (LinearMap.ext fun x => F4.map_add g _ _)
      map_smul' := fun r D => Subtype.ext (LinearMap.ext fun x => F4.map_smul g _ r) }
  map_one' := rfl
  map_mul' _ _ := rfl

lemma rhoStr_apply (g : F4) (A : redStr) (x : J) : (rhoStr g A).1 x = g (A.1 (g⁻¹ x)) := rfl

lemma rhoStr_one (g : F4) (A : redStr) : (rhoStr g A).1 1 = g (A.1 1) := by
  rw [rhoStr_apply, F4.map_one]

lemma derStr_le (g : F4) : derStr ≤ derStr.comap (rhoStr g) := fun A hA => by
  rw [Submodule.mem_comap, mem_derStr, rhoStr_one, mem_derStr.1 hA, F4.map_zero]

/-- The action of `F₄` on the tangent space `Lie(Str) / Der(J)` of the coset space at the
identity. -/
noncomputable def rhoTan : Representation ℝ F4 (redStr ⧸ derStr) where
  toFun g := derStr.mapQ derStr (rhoStr g) (derStr_le g)
  map_one' := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨A, rfl⟩ := derStr.mkQ_surjective x
    rfl
  map_mul' g h := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨A, rfl⟩ := derStr.mkQ_surjective x
    rfl

/-- The velocity `A 1` of the curve `e^{tA} 1`. -/
noncomputable def velocity : redStr →ₗ[ℝ] V where
  toFun A := ⟨A.1 1, by
    obtain ⟨_, u, D, hD, rfl⟩ := A
    change (L (u : J) + D) 1 ∈ V
    rw [L_add_der_one _ hD]; exact u.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ker_velocity : LinearMap.ker velocity = derStr := by
  ext A
  rw [LinearMap.mem_ker, mem_derStr]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

lemma range_velocity : LinearMap.range velocity = ⊤ := by
  refine LinearMap.range_eq_top.2 fun u => ⟨⟨L (u : J), u, 0, DerJ.zero_mem, (add_zero _).symm⟩, ?_⟩
  exact Subtype.ext (mul_one (u : J))

/-- **Theorem 5.1**, which is **Proposition 1.1** (i). Let `Str` be the group of the linear maps of
`J` that preserve the cubic norm, with Lie algebra `redStr` (`exp_mem_Str_iff`), and `F₄ = Aut(J)`,
the stabilizer of the unit in it. The tangent space `Lie(Str) / Lie(F₄)` of `Str / F₄` at the
identity is isomorphic to `J₀` as an `F₄`-module by `A ↦ A 1`. Both are irreducible of dimension
`78 - 52 = 26`. That `Str` is the real form `E₆₍₋₂₆₎` and `Aut(J)` the compact form of `F₄` is not
proved. -/
theorem tangent_iso :
    (∃ e : (redStr ⧸ derStr) ≃ₗ[ℝ] V, (∀ A : redStr, (e (derStr.mkQ A) : J) = A.1 1) ∧
      ∀ g x, e (rhoTan g x) = F4.onV g (e x)) ∧
    repV.IsIrreducible ∧ rhoTan.IsIrreducible ∧
    finrank ℝ redStr = 78 ∧ finrank ℝ DerJ = 52 ∧ finrank ℝ (redStr ⧸ derStr) = 26 ∧
    finrank ℝ V = 26 := by
  let e : (redStr ⧸ derStr) ≃ₗ[ℝ] V := (Submodule.quotEquivOfEq _ _ ker_velocity.symm).trans
    (velocity.quotKerEquivOfSurjective (LinearMap.range_eq_top.1 range_velocity))
  have h1 : ∀ A : redStr, (e (derStr.mkQ A) : J) = A.1 1 := fun _ => rfl
  have h2 : ∀ g x, e (rhoTan g x) = F4.onV g (e x) := fun g x => by
    obtain ⟨A, rfl⟩ := derStr.mkQ_surjective x
    exact Subtype.ext (rhoStr_one g A)
  refine ⟨⟨e, h1, h2⟩, repV_irreducible, ?_, finrank_redStr, finrank_DerJ,
    e.finrank_eq.trans finrank_V, finrank_V⟩
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · have h3 : (⊥ : Submodule ℝ (redStr ⧸ derStr)) = ⊤ := congrArg Subrepresentation.toSubmodule h
    obtain ⟨u, hu⟩ := exists_ne (0 : V)
    have h4 : e.symm u ∈ (⊥ : Submodule ℝ (redStr ⧸ derStr)) := h3 ▸ Submodule.mem_top
    exact hu (e.symm.map_eq_zero_iff.1 h4)
  · have h3 := invariant_subspace (W := W.toSubmodule.map e.toLinearMap) (by
      rintro g _ ⟨x, hx, rfl⟩
      exact ⟨rhoTan g x, W.apply_mem_toSubmodule g hx, h2 g x⟩)
    rcases h3 with h | h
    · refine Or.inl (Subrepresentation.toSubmodule_injective ?_)
      refine eq_bot_iff.2 fun x hx => ?_
      have h4 : e x ∈ (⊥ : Submodule ℝ V) := h ▸ ⟨x, hx, rfl⟩
      exact e.map_eq_zero_iff.1 h4
    · refine Or.inr (Subrepresentation.toSubmodule_injective ?_)
      refine eq_top_iff.2 fun x _ => ?_
      obtain ⟨y, hy, hyx⟩ := h.ge (Submodule.mem_top : e x ∈ ⊤)
      exact e.injective hyx ▸ hy

end TripleCoincidence
