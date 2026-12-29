/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Corollary 6.9, the statements about the structure algebra `str(J)`: the annihilator of an invertible
element has dimension `52`; for `p` in the cone it is conjugate to `Der(J)` under `Str₊`, and for an
indefinite invertible `p` it is not.

An operator `A` belongs to `str(J)` if and only if the derivative of the cubic norm along `A` is a
multiple of the norm (`mem_strJ_iff`). The elements of `Str₊` multiply the norm by a constant, so
they normalize `str(J)`.
-/
import AlbertPairChannels.StructureAlgebra
import AlbertPairChannels.Polar
import AlbertPairChannels.Words

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The structure algebra by the cubic norm -/

/-- The two linear terms of `⟨x#, B x⟩ = 0`. -/
lemma sharp_polar {B : Module.End ℝ J} (hB : ∀ x, ⟪sharp x, B x⟫ = 0) (x y : J) :
    ⟪cross x y, B x⟫ + ⟪sharp x, B y⟫ = 0 := by
  have h1 := hd_inner (hd_sharp (hasFDerivAt_id x)) (toC B).hasFDerivAt
  have h2 : (fun y : J => ⟪sharp (id y), toC B y⟫) = fun _ => 0 := funext hB
  rw [h2] at h1
  have h3 := congrArg (fun T : J →L[ℝ] ℝ => T y) (h1.unique (hasFDerivAt_const _ _))
  change ⟪B x, cross x y⟫ + ⟪sharp x, B y⟫ = 0 at h3
  rwa [real_inner_comm] at h3

/-- An operator that kills the unit and along which the norm is constant is a derivation. -/
lemma der_of_sharp {B : Module.End ℝ J} (h1 : B 1 = 0) (hB : ∀ x, ⟪sharp x, B x⟫ = 0) :
    B ∈ DerJ := by
  have h1x : ∀ x, cross x 1 = tr x • (1 : J) - x := fun x => by
    rw [cross_eq, mul_one, tr_one, inner_one_right]; module
  have hs1 : sharp (1 : J) = 1 := by
    rw [sharp_eq, mul_one, tr_one, sig, mul_one, tr_one]; module
  have htr : ∀ y, tr (B y) = 0 := fun y => by
    have h := sharp_polar hB 1 y
    rwa [h1, inner_zero_right, zero_add, hs1, inner_one_left] at h
  have hsk0 : ∀ x, ⟪x, B x⟫ = 0 := fun x => by
    have h := sharp_polar hB x 1
    rw [h1, inner_zero_right, add_zero, h1x, inner_sub_left, inner_smul_left, inner_one_left,
      htr, mul_zero, zero_sub, neg_eq_zero] at h
    exact h
  have hsk : ∀ x y, ⟪B x, y⟫ = -⟪x, B y⟫ := fun x y => by
    have h := hsk0 (x + y)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsk0, hsk0,
      real_inner_comm (B x) y] at h
    linarith
  have hsq : ∀ x, B (x * x) = (2 : ℝ) • (x * B x) := fun x => by
    have h2 : B (sharp x) = cross x (B x) := ext_inner_right ℝ fun y => by
      have h := sharp_polar hB x y
      have h3 : ⟪cross x y, B x⟫ = ⟪cross x (B x), y⟫ := by
        rw [cross_comm x y, inner_cross_right, real_inner_comm]
      rw [hsk]; linarith
    rw [sharp_eq, map_add, map_sub, map_smul, map_smul, h1, cross_eq, htr, hsk0] at h2
    have h3 : B (x * x) = (B (x * x) - tr x • B x + sig x • (0 : J)) + tr x • B x := by module
    rw [h3, h2]; module
  intro x y
  have h := hsq (x + y)
  rw [add_mul, mul_add, mul_add, map_add, map_add, map_add, hsq, hsq, map_add, mul_add, add_mul,
    add_mul, mul_comm y x] at h
  have h3 : (2 : ℝ) • B (x * y) = (2 : ℝ) • (B x * y + x * B y) := by
    rw [mul_comm (B x) y]
    have h4 : (2 : ℝ) • B (x * y) = (2 : ℝ) • (x * B x) + B (x * y) +
        (B (x * y) + (2 : ℝ) • (y * B y)) - (2 : ℝ) • (x * B x) - (2 : ℝ) • (y * B y) := by module
    rw [h4, h]; module
  exact smul_right_injective J (two_ne_zero (α := ℝ)) h3

/-- An operator belongs to `str(J)` if and only if the derivative `⟨x#, A x⟩` of the norm along it
is a multiple of the norm. -/
theorem mem_strJ_iff {A : Module.End ℝ J} :
    A ∈ strJ ↔ ∃ c : ℝ, ∀ x, ⟪sharp x, A x⟫ = c * nrm x := by
  have hL : ∀ a x : J, ⟪sharp x, a * x⟫ = tr a * nrm x := fun a x => by
    rw [mul_comm, inner_mul_right, sharp_mul_self, real_inner_smul_left, inner_one_left, mul_comm]
  constructor
  · rintro ⟨a, D, hD, rfl⟩
    refine ⟨tr a, fun x => ?_⟩
    have h1 : D ∈ redStr := mem_redStr.2 ⟨⟨0, D, hD, by rw [map_zero, zero_add]⟩, by
      have h2 := (mem_redStr.1 (show L (0 : J) + D ∈ redStr from ⟨0, D, hD, by simp⟩)).2
      rwa [map_zero, zero_add] at h2⟩
    rw [LinearMap.add_apply, inner_add_right, redStr_sharp h1, add_zero]
    exact hL a x
  · rintro ⟨c, hc⟩
    have hs1 : sharp (1 : J) = 1 := by
      rw [sharp_eq, mul_one, tr_one, sig, mul_one, tr_one]; module
    have h0 : c = tr (A 1) := by
      have h := hc 1
      rw [hs1, inner_one_left, nrm_one, mul_one] at h
      exact h.symm
    refine ⟨A 1, A - L (A 1), der_of_sharp ?_ fun x => ?_, by abel⟩
    · rw [LinearMap.sub_apply, L_apply, mul_one, sub_self]
    · rw [LinearMap.sub_apply, inner_sub_right, hc, L_apply, hL, h0, sub_self]

/-! ### The structure group acts on the structure algebra -/

/-- The elements of `Str₊` multiply the norm by a constant. -/
lemma StrP.nrm_map {T : J ≃ₗ[ℝ] J} (hT : T ∈ StrP) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x, nrm (T x) = c * nrm x := by
  obtain ⟨h1, ⟨φ, hφ, -⟩, -⟩ := StrP.decomposition hT
  refine ⟨nrm (sqrtJ (T 1)) ^ 2, pow_ne_zero 2 (nrm_sqrtJ_ne h1), fun x => ?_⟩
  rw [hφ x, Ps, nrm_P, F4.nrm_map]

/-- The conjugate `T⁻¹ A T` of an element of `str(J)` with `T` in `Str₊` belongs to `str(J)`. -/
lemma strJ_conj {T : J ≃ₗ[ℝ] J} (hT : T ∈ StrP) {A : Module.End ℝ J} (hA : A ∈ strJ) :
    T⁻¹.toLinearMap * A * T.toLinearMap ∈ strJ := by
  obtain ⟨k, hk, hN⟩ := StrP.nrm_map hT
  obtain ⟨c, hc⟩ := mem_strJ_iff.1 hA
  -- the derivative of the norm along `T`
  have h1 : ∀ x v, ⟪sharp (T x), T v⟫ = k * ⟪sharp x, v⟫ := fun x v => by
    have h2 := hd_nrm (toC T.toLinearMap).hasFDerivAt (x := x)
    have h3 := (hd_nrm (hasFDerivAt_id x)).const_mul k
    have h4 : (fun y : J => nrm (toC T.toLinearMap y)) = fun y => k * nrm (id y) := funext hN
    rw [h4] at h2
    exact congrArg (fun S : J →L[ℝ] ℝ => S v) (h2.unique h3)
  refine mem_strJ_iff.2 ⟨c, fun x => mul_left_cancel₀ hk ?_⟩
  rw [← h1]
  change ⟪sharp (T x), T (T.symm (A (T x)))⟫ = _
  rw [T.apply_symm_apply, hc, hN]; ring

/-- The conjugation `A ↦ T⁻¹ A T` of `str(J)`. -/
noncomputable def conjS (T : J ≃ₗ[ℝ] J) (hT : T ∈ StrP) : strJ ≃ₗ[ℝ] strJ where
  toFun A := ⟨T⁻¹.toLinearMap * A.1 * T.toLinearMap, strJ_conj hT A.2⟩
  invFun A := ⟨T.toLinearMap * A.1 * T⁻¹.toLinearMap, by
    have h := strJ_conj (inv_mem hT) A.2
    rwa [inv_inv] at h⟩
  map_add' A B := Subtype.ext (by
    change _ * (A.1 + B.1) * _ = _ * A.1 * _ + _ * B.1 * _
    rw [mul_add, add_mul])
  map_smul' r A := Subtype.ext (by
    change _ * (r • A.1) * _ = r • (_ * A.1 * _)
    rw [mul_smul_comm, smul_mul_assoc])
  left_inv A := Subtype.ext (LinearMap.ext fun x => by
    change T (T.symm (A.1 (T (T.symm x)))) = A.1 x
    rw [T.apply_symm_apply, T.apply_symm_apply])
  right_inv A := Subtype.ext (LinearMap.ext fun x => by
    change T.symm (T (A.1 (T.symm (T x)))) = A.1 x
    rw [T.symm_apply_apply, T.symm_apply_apply])

lemma conjS_apply (T : J ≃ₗ[ℝ] J) (hT : T ∈ StrP) (A : strJ) (x : J) :
    (conjS T hT A).1 x = T.symm (A.1 (T x)) := rfl

/-! ### The annihilators in `str(J)` -/

/-- The joint annihilator of a family in `str(J)`. -/
def strAnn {ι : Type*} (x : ι → J) : Submodule ℝ strJ where
  carrier := {A | ∀ i, A.1 (x i) = 0}
  zero_mem' _ := rfl
  add_mem' {A B} hA hB i := by
    change A.1 (x i) + B.1 (x i) = 0
    rw [hA i, hB i, add_zero]
  smul_mem' r A hA i := by
    change r • A.1 (x i) = 0
    rw [hA i, smul_zero]

/-- The joint annihilator of a family in `Der(J)`. -/
def derAnn {ι : Type*} (x : ι → J) : Submodule ℝ DerJ where
  carrier := {D | ∀ i, D.1 (x i) = 0}
  zero_mem' _ := rfl
  add_mem' {A B} hA hB i := by
    change A.1 (x i) + B.1 (x i) = 0
    rw [hA i, hB i, add_zero]
  smul_mem' r A hA i := by
    change r • A.1 (x i) = 0
    rw [hA i, smul_zero]

/-- The elements of `str(J)` that annihilate the unit are the derivations. -/
lemma strJ_one {A : Module.End ℝ J} (hA : A ∈ strJ) : A 1 = 0 ↔ A ∈ DerJ := by
  refine ⟨fun h => ?_, fun h => DerJ.map_one h⟩
  have h1 := strJ_sub_mem hA
  rwa [h, map_zero, sub_zero] at h1

/-- For `p` in `Ω` the map `A ↦ 𝔰(p)⁻¹ A 𝔰(p)` is an isomorphism of the annihilator of `p` and the
elements `xᵢ` in `str(J)` onto the annihilator of the elements `𝔰(p)⁻¹ xᵢ` in `Der(J)`. -/
noncomputable def annEquiv {n : ℕ} {p : J} (hp : p ∈ Om) (x : Fin n → J) :
    strAnn (Fin.cons p x : Fin (n + 1) → J) ≃ₗ[ℝ] derAnn fun i => Pn p (x i) where
  toFun A := ⟨⟨(conjS _ (PsE_mem hp) A.1).1, (strJ_one (conjS _ (PsE_mem hp) A.1).2).1 (by
      rw [conjS_apply, PsE_apply, Ps_one hp]
      have h : A.1.1 p = 0 := A.2 0
      rw [h, map_zero])⟩, fun i => by
      change (conjS _ (PsE_mem hp) A.1).1 (Pn p (x i)) = 0
      rw [conjS_apply, PsE_apply, Ps_Pn hp]
      have h : A.1.1 (x i) = 0 := A.2 i.succ
      rw [h, map_zero]⟩
  invFun D := ⟨(conjS _ (PsE_mem hp)).symm ⟨D.1.1, 0, D.1.1, D.1.2, by rw [map_zero, zero_add]⟩, by
      have hD : ∀ y, ((conjS _ (PsE_mem hp)).symm
          ⟨D.1.1, 0, D.1.1, D.1.2, by rw [map_zero, zero_add]⟩).1 y = Ps p (D.1.1 (Pn p y)) :=
        fun y => rfl
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [Fin.cons_zero, hD, Pn_self hp, DerJ.map_one D.1.2, map_zero]
      · rw [Fin.cons_succ, hD]
        have h : D.1.1 (Pn p (x i)) = 0 := D.2 i
        rw [h, map_zero]⟩
  map_add' A B := Subtype.ext (Subtype.ext (congrArg Subtype.val
    (map_add (conjS _ (PsE_mem hp)) A.1 B.1) :))
  map_smul' r A := Subtype.ext (Subtype.ext (congrArg Subtype.val
    (map_smul (conjS _ (PsE_mem hp)) r A.1) :))
  left_inv A := Subtype.ext ((conjS _ (PsE_mem hp)).symm_apply_apply A.1)
  right_inv D := Subtype.ext (Subtype.ext (congrArg Subtype.val
    ((conjS _ (PsE_mem hp)).apply_symm_apply
      ⟨D.1.1, 0, D.1.1, D.1.2, by rw [map_zero, zero_add]⟩) :))

/-- **Corollary 6.9**: every invertible `p` has an annihilator of dimension `52` in `str(J)`. -/
theorem strAnn_invertible {p : J} (hp : nrm p ≠ 0) :
    Module.finrank ℝ (strAnn fun _ : Fin 1 => p) = 52 := by
  let e : strJ →ₗ[ℝ] J := (LinearMap.applyₗ p) ∘ₗ strJ.toSubmodule.subtype
  have he : ∀ A : strJ, e A = A.1 p := fun _ => rfl
  have h1 : LinearMap.ker e = strAnn fun _ : Fin 1 => p := by
    ext A
    exact ⟨fun h _ => h, fun h => h 0⟩
  have h2 : LinearMap.range e = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro v hv
    have h3 : ∀ A ∈ strJ, ⟪A p, v⟫ = 0 := fun A hA =>
      (Submodule.mem_orthogonal _ _).1 hv _ ⟨⟨A, hA⟩, rfl⟩
    have h4 : p * v = 0 := by
      refine ext_inner_left ℝ fun x => ?_
      rw [inner_zero_right, inner_mul_right]
      exact h3 (L x) ⟨x, 0, DerJ.zero_mem, (add_zero _).symm⟩
    have h5 : Commute (L p) (L v) := by
      refine LinearMap.ext fun x => ext_inner_left ℝ fun y => ?_
      have h6 := h3 (br y x) ⟨0, _, br_mem_DerJ y x, by rw [map_zero, zero_add]⟩
      have h7 : br y x p = y * (x * p) - x * (y * p) := rfl
      have k1 : ⟪y * (x * p), v⟫ = ⟪y, v * (p * x)⟫ := by
        rw [mul_comm y, inner_mul_left, mul_comm (x * p) v, mul_comm x p]
      have k2 : ⟪x * (y * p), v⟫ = ⟪y, p * (v * x)⟫ := by
        rw [inner_mul_left, mul_comm y p, inner_mul_left, mul_comm x v]
      rw [h7, inner_sub_left, k1, k2] at h6
      change ⟪y, p * (v * x)⟫ = ⟪y, v * (p * x)⟫
      linarith
    obtain ⟨g, d, d', hd, hd'⟩ := (commute_iff_frame p v).1 h5
    have h6 : ∀ i, d i ≠ 0 := by
      have h7 : nrm (g p) ≠ 0 := by rwa [F4.nrm_map]
      rw [hd, nrm_diag] at h7
      exact fun i => prod_ne_zero_iff.1 h7 i (mem_univ i)
    have h8 := congrArg g h4
    rw [F4.map_mul, hd, hd', F4.map_zero, diag_mul_diag] at h8
    have h9 : d' = 0 := funext fun i => by
      have := congrArg (fun z => z.dg i) h8
      simp only [dg_diag, dg_zero, Pi.mul_apply] at this
      exact (mul_eq_zero.1 this).resolve_left (h6 i)
    refine F4.injective g ?_
    rw [hd', h9, F4.map_zero]
    exact J.ext (fun k => by simp) fun k => by simp
  have h3 := LinearMap.finrank_range_add_finrank_ker e
  rw [h2, finrank_top, finrank_J, finrank_strJ, h1] at h3
  omega

/-- An element that is annihilated by all derivations is a multiple of the unit. -/
lemma eq_smul_one_of_der {x : J} (h : ∀ D ∈ DerJ, D x = 0) : ∃ r : ℝ, x = r • (1 : J) := by
  obtain ⟨g, d, hd⟩ := exists_diag x
  -- the derivation `[L_y, L_x]` gives `y ∘ x² = x ∘ (y ∘ x)`
  have h1 : ∀ y : J, diag (d * d) * y = diag d * (diag d * y) := fun y => by
    have h2 := congrArg g (h _ (br_mem_DerJ (g⁻¹ y) x))
    rw [br_apply, F4.map_sub, F4.map_mul, F4.map_mul, F4.map_mul, F4.map_mul, F4.apply_inv, hd,
      diag_mul_diag, F4.map_zero, sub_eq_zero] at h2
    rw [mul_comm _ y, h2, mul_comm y]
  have h3 : ∀ k : Fin 3, d (k + 1) = d (k + 2) := fun k => by
    have h4 := congrArg (fun z => (z.en k).re) (h1 (J.mk 0 fun _ => 1))
    simp only [en_diag_mul, en_mk, Pi.mul_apply] at h4
    simp at h4
    have h5 : (d (k + 1) - d (k + 2)) ^ 2 = 0 := by linarith
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)
  refine ⟨d 0, F4.injective g ?_⟩
  rw [hd, F4.map_smul, F4.map_one, ← diag_one]
  have h01 : d 1 = d 0 := by
    have h5 := h3 0
    have h6 := h3 1
    change d 1 = d 2 at h5
    change d 2 = d 0 at h6
    rw [h5, h6]
  have h02 : d 2 = d 0 := h3 1
  refine J.ext (fun k => ?_) fun k => by simp
  fin_cases k <;> simp [h01, h02]

/-- **Corollary 6.9**: for `p` in `Ω` the annihilator of `p` in `str(J)` is `T Der(J) T⁻¹` with
`T = 𝔰(p)` in `Str₊`. An invertible `p` with neither `p` nor `-p` in `Ω`, that is, an indefinite
`p`, has an annihilator that is not conjugate to `Der(J)` under `Str₊`. -/
theorem strAnn_conj {p : J} (hN : nrm p ≠ 0) :
    (∃ T ∈ StrP, ∀ A ∈ strJ, A p = 0 ↔ T⁻¹.toLinearMap * A * T.toLinearMap ∈ DerJ) ↔
      p ∈ Om ∨ -p ∈ Om := by
  constructor
  · rintro ⟨T, hT, h⟩
    -- the derivations annihilate `T⁻¹ p`
    have h1 : ∀ D ∈ DerJ, D (T.symm p) = 0 := fun D hD => by
      have hDs : D ∈ strJ := ⟨0, D, hD, by rw [map_zero, zero_add]⟩
      have h2 := strJ_conj (inv_mem hT) hDs
      rw [inv_inv] at h2
      have h3 := (h _ h2).2 (by
        have e : T⁻¹.toLinearMap * (T.toLinearMap * D * T⁻¹.toLinearMap) * T.toLinearMap = D :=
          LinearMap.ext fun x => by
            change T.symm (T (D (T.symm (T x)))) = D x
            rw [T.symm_apply_apply, T.symm_apply_apply]
        rwa [e])
      have h4 : T (D (T.symm p)) = 0 := h3
      exact T.map_eq_zero_iff.1 h4
    obtain ⟨r, hr⟩ := eq_smul_one_of_der h1
    have h2 : p = r • T 1 := by rw [← map_smul, ← hr, T.apply_symm_apply]
    have h3 : T 1 ∈ Om := (hT.2 1).2 one_mem_Om
    rcases lt_trichotomy r 0 with h4 | h4 | h4
    · right
      rw [h2, ← neg_smul]; exact smul_mem_Om h3 (by linarith)
    · rw [h2, h4, zero_smul] at hN
      exact absurd (by rw [← diag_one] at *; simp [nrm]) hN
    · left
      rw [h2]; exact smul_mem_Om h3 h4
  · have key : ∀ (q : J) (hq : q ∈ Om), ∀ A ∈ strJ, A q = 0 ↔
        (PsE q hq)⁻¹.toLinearMap * A * (PsE q hq).toLinearMap ∈ DerJ := fun q hq A hA => by
      rw [← strJ_one (strJ_conj (PsE_mem hq) hA)]
      change A q = 0 ↔ (PsE q hq).symm (A (PsE q hq 1)) = 0
      rw [PsE_apply, Ps_one hq, LinearEquiv.map_eq_zero_iff]
    rintro (hp | hp)
    · exact ⟨PsE p hp, PsE_mem hp, key p hp⟩
    · refine ⟨PsE (-p) hp, PsE_mem hp, fun A hA => ?_⟩
      rw [← key (-p) hp A hA, map_neg, neg_eq_zero]

end AlbertPairChannels
