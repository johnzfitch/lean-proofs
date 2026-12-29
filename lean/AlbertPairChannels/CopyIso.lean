/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Theorem 6.15, for an arbitrary isomorphism onto `H₃(ℂ)`.

`Herm3` is the real vector space of the hermitian `3 × 3` matrices over `ℂ`. A copy of `H₃(ℂ)` in
`J` is a linear map `χ : Herm3 → J` with `χ e = e` and `χ (½(xy + yx)) = χ x ∘ χ y`. For a generic
pair the fixed space `B` of the stabilizer is the image of an isomorphism of this kind. For every
such `χ` the compact factor of `χ(a²)`, `χ(b²)` is `χ y ↦ χ(W y W*)`, where `a b = s W` is the
polar decomposition. The proof uses only that `P(χ x) χ y = χ(x y x)` and that the square root in
`Ω` is unique, so no classification of the isomorphisms is needed.
-/
import AlbertPairChannels.PairFactor

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open Matrix
open scoped RealInnerProductSpace ComplexConjugate ComplexOrder

/-- The real vector space of the hermitian `3 × 3` matrices over `ℂ`. -/
def Herm3 : Submodule ℝ M3 where
  carrier := {y | y.IsHermitian}
  zero_mem' := conjTranspose_zero
  add_mem' h h' := h.add h'
  smul_mem' r _ h := herm_rsmul r h

lemma herm_jmul {x y : M3} (hx : x.IsHermitian) (hy : y.IsHermitian) :
    ((1 / 2 : ℝ) • (x * y + y * x)).IsHermitian := by
  refine herm_rsmul _ ?_
  rw [IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hx, hy, add_comm]

/-- The Jordan product `½(xy + yx)` of `H₃(ℂ)`. -/
noncomputable def hmul (x y : Herm3) : Herm3 :=
  ⟨(1 / 2 : ℝ) • ((x : M3) * y + (y : M3) * x), herm_jmul x.2 y.2⟩

/-- The unit of `H₃(ℂ)`. -/
def hone : Herm3 := ⟨1, conjTranspose_one⟩

/-- The square `a²` of a hermitian matrix. -/
def hsq (a : Herm3) : Herm3 := ⟨(a : M3) * a, herm_sq a.2⟩

/-- The hermitian matrix `W y W*`. -/
def hconj (W : M3) (y : Herm3) : Herm3 := ⟨W * y * Wᴴ, herm_conj W y.2⟩

/-- A linear map from `H₃(ℂ)` to `J` that respects the units and the Jordan products. -/
structure IsCopy (χ : Herm3 →ₗ[ℝ] J) : Prop where
  map_one : χ hone = 1
  map_mul : ∀ x y, χ (hmul x y) = χ x * χ y

/-- The standard copy. -/
lemma isCopy_phi : IsCopy (phi ∘ₗ Herm3.subtype) where
  map_one := phi_one
  map_mul x y := (phi_mul x.2 y.2).symm

lemma hmul_self (x : Herm3) : hmul x x = hsq x := Subtype.ext (by
  change (1 / 2 : ℝ) • ((x : M3) * x + (x : M3) * x) = (x : M3) * x
  module)

section
variable {χ : Herm3 →ₗ[ℝ] J}

/-- `P(χ x) χ y = χ(x y x)`. -/
lemma IsCopy.map_P (h : IsCopy χ) (x y : Herm3) : P (χ x) (χ y) = χ (hconj x y) := by
  rw [P_apply, ← h.map_mul, ← h.map_mul, ← h.map_mul, ← h.map_mul, ← map_smul, ← map_sub]
  congr 1
  refine Subtype.ext ?_
  change (2 : ℝ) • ((1 / 2 : ℝ) • ((x : M3) * ((1 / 2 : ℝ) • ((x : M3) * y + (y : M3) * x)) +
    ((1 / 2 : ℝ) • ((x : M3) * y + (y : M3) * x)) * x)) - (1 / 2 : ℝ) •
    (((1 / 2 : ℝ) • ((x : M3) * x + (x : M3) * x)) * y + y * ((1 / 2 : ℝ) •
      ((x : M3) * x + (x : M3) * x))) = (x : M3) * y * (x : M3)ᴴ
  rw [show (x : M3)ᴴ = x from x.2]
  simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, ← mul_assoc]
  module

lemma IsCopy.map_sq (h : IsCopy χ) (x : Herm3) : χ (hsq x) = χ x * χ x := by
  rw [← h.map_mul, hmul_self]

/-- An invertible hermitian matrix is mapped to an invertible element. -/
lemma IsCopy.nrm_ne_zero (h : IsCopy χ) {x : Herm3} (hx : IsUnit (x : M3)) : nrm (χ x) ≠ 0 := by
  have hd : IsUnit (x : M3).det := (isUnit_iff_isUnit_det _).1 hx
  have hi : ((x : M3)⁻¹).IsHermitian := by
    rw [IsHermitian, conjTranspose_nonsing_inv, show (x : M3)ᴴ = x from x.2]
  have h1 := h.map_P x (hsq ⟨(x : M3)⁻¹, hi⟩)
  have h2 : hconj x (hsq ⟨(x : M3)⁻¹, hi⟩) = hone := by
    refine Subtype.ext ?_
    change (x : M3) * ((x : M3)⁻¹ * (x : M3)⁻¹) * (x : M3)ᴴ = 1
    rw [show (x : M3)ᴴ = x from x.2, ← mul_assoc, mul_nonsing_inv _ hd, one_mul,
      nonsing_inv_mul _ hd]
  rw [h2, h.map_one] at h1
  intro h0
  have h3 := nrm_P (χ x) (χ (hsq ⟨(x : M3)⁻¹, hi⟩))
  rw [h1, h0, nrm_one] at h3
  norm_num at h3

/-- A positive definite matrix is mapped into the cone. -/
lemma IsCopy.mem_Om (h : IsCopy χ) {a : Herm3} (ha : (a : M3).PosDef) : χ a ∈ Om := by
  obtain ⟨c, hc, hc2⟩ : ∃ c : M3, c.PosDef ∧ c * c = a := by
    have hO := (phi_mem_Om a.2).2 ha
    have h0 : mp (sqrtJ (phi (a : M3))) = 0 := mp_sqrtJ (mp_phi _)
    have hh := yp_herm (sqrtJ (phi (a : M3)))
    refine ⟨_, (phi_mem_Om hh).1 (by rw [← eq_phi h0]; exact sqrtJ_mem hO), ?_⟩
    refine phi_injective (herm_sq hh) a.2 ?_
    have h : ∀ r : M3, (1 / 2 : ℝ) • (r * r + r * r) = r * r := fun r => by module
    rw [← h, ← phi_mul hh hh, ← eq_phi h0, sqrtJ_mul_self hO]
  have h1 : a = hsq ⟨c, hc.1⟩ := Subtype.ext hc2.symm
  exact mem_Om_iff_square.2 ⟨χ ⟨c, hc.1⟩, h.nrm_ne_zero hc.isUnit, by rw [← h.map_sq, ← h1]⟩

/-- The square root of `χ(a²)` is `χ a`. -/
lemma IsCopy.sqrt_sq (h : IsCopy χ) {a : Herm3} (ha : (a : M3).PosDef) :
    sqrtJ (χ (hsq a)) = χ a :=
  sqrtJ_unique (h.mem_Om ha) (h.map_sq a).symm

/-- **Theorem 6.15**(2), for every copy `χ` of `H₃(ℂ)` in `J`: if `q = χ(a²)` and `K = χ(b²)` with
positive definite `a, b`, and `a b = s W` is the polar decomposition, `s` positive definite and `W`
unitary, then `W` is in `SU(3)`, `s² = a b² a`, and `𝒰(q, K)` maps `χ y` to `χ(W y W*)`. -/
theorem IsCopy.Uc_apply (h : IsCopy χ) {a b s : Herm3} {W : M3} (ha : (a : M3).PosDef)
    (hb : (b : M3).PosDef) (hs : (s : M3).PosDef) (hW : W ∈ unitaryGroup (Fin 3) ℂ)
    (hp : (a : M3) * b = (s : M3) * W) :
    W ∈ specialUnitaryGroup (Fin 3) ℂ ∧ (s : M3) * s = (a : M3) * ((b : M3) * b) * a ∧
    ∀ y : Herm3, Uc (χ (hsq a)) (χ (hsq b)) (χ y) = χ (hconj W y) := by
  obtain ⟨h1, h2⟩ := polar_factor ha hb hs hW hp
  refine ⟨h2, h1, fun y => ?_⟩
  have hO : ∀ {c : Herm3}, (c : M3).PosDef → χ (hsq c) ∈ Om := fun {c} hc =>
    h.mem_Om (a := hsq c) (posDef_sq hc)
  have hPs : ∀ {c : Herm3}, (c : M3).PosDef → ∀ y : Herm3,
      Ps (χ (hsq c)) (χ y) = χ (hconj c y) := fun {c} hc y => by
    rw [Ps, h.sqrt_sq hc, h.map_P]
  have ea : (a : M3)ᴴ = a := a.2
  have eb : (b : M3)ᴴ = b := b.2
  have es : (s : M3)ᴴ = s := s.2
  have hS : starJ (χ (hsq a)) (χ (hsq b)) = χ (hsq s) := by
    rw [starJ, hPs ha]
    congr 1
    refine Subtype.ext ?_
    change (a : M3) * ((b : M3) * b) * (a : M3)ᴴ = (s : M3) * s
    rw [ea, h1]
  have key := Ps_Ps (hO ha) (hO hb) (χ y)
  rw [hS, hPs hb, hPs ha] at key
  have h3 : Ps (χ (hsq s)) (χ (hconj W y)) = Ps (χ (hsq s)) (Uc (χ (hsq a)) (χ (hsq b)) (χ y)) := by
    rw [← key, hPs hs]
    congr 1
    refine Subtype.ext ?_
    have e : (b : M3) * a = Wᴴ * s := by
      have := congrArg conjTranspose hp
      rwa [conjTranspose_mul, conjTranspose_mul, ea, eb, es] at this
    change (s : M3) * (W * y * Wᴴ) * (s : M3)ᴴ = (a : M3) * ((b : M3) * y * (b : M3)ᴴ) * (a : M3)ᴴ
    rw [ea, eb, es]
    calc _ = (s : M3) * W * y * (Wᴴ * s) := by simp only [mul_assoc]
      _ = _ := by rw [← hp, ← e]; simp only [mul_assoc]
  rw [← Pn_Ps (hO hs) (Uc _ _ _), ← h3, Pn_Ps (hO hs)]

/-- An element of the cone in the image of an injective copy is `χ(a²)` with a positive definite
`a`, if the image is closed under the square root and the inverse. -/
lemma IsCopy.exists_sq (h : IsCopy χ) (hi : Function.Injective χ) {q : J} (hq : q ∈ Om)
    (hr : ∀ x ∈ Om, x ∈ LinearMap.range χ → sqrtJ x ∈ LinearMap.range χ ∧
      invJ x ∈ LinearMap.range χ) (hm : q ∈ LinearMap.range χ) :
    ∃ a : Herm3, (a : M3).PosDef ∧ q = χ (hsq a) := by
  obtain ⟨a, ha⟩ := (hr q hq hm).1
  have hO := sqrtJ_mem hq
  obtain ⟨c, hc⟩ := (hr _ hO ⟨a, ha⟩).1
  have hO' := sqrtJ_mem hO
  obtain ⟨d, hd⟩ := (hr _ hO' ⟨c, hc⟩).2
  refine ⟨a, ?_, by rw [h.map_sq, ha, sqrtJ_mul_self hq]⟩
  have ec : (c : M3)ᴴ = c := c.2
  have h1 : (c : M3) * c = a := by
    have : χ (hsq c) = χ a := by rw [h.map_sq, hc, ha, sqrtJ_mul_self hO]
    exact congrArg Subtype.val (hi this)
  have h2 : (c : M3) * ((d : M3) * d) * c = 1 := by
    have h3 := h.map_P c (hsq d)
    have h4 : P (χ c) (χ d * χ d) = 1 := by
      rw [← P_apply_one, hc, hd]
      exact DFunLike.congr_fun (P_mul_invJ (nrm_pos hO').ne') 1
    rw [h.map_sq, h4, ← h.map_one] at h3
    have h5 := (congrArg Subtype.val (hi h3)).symm
    change (c : M3) * ((d : M3) * d) * (c : M3)ᴴ = 1 at h5
    rwa [ec] at h5
  have h5 : IsUnit (c : M3) := by
    rw [mul_assoc] at h2
    exact IsUnit.of_mul_eq_one _ h2
  have h6 : ((c : M3) * 1 * (c : M3)ᴴ).PosDef := PosDef.mul_mul_conjTranspose_same
    PosDef.one ((vecMul_injective_iff_isUnit (A := (c : M3))).2 h5)
  rwa [mul_one, ec, h1] at h6

end

/-- **Theorem 6.15**(1): for a generic pair the fixed space `B` of the stabilizer is isomorphic to
`H₃(ℂ)` as a Jordan algebra. One isomorphism is the standard copy followed by an automorphism of
`J`. -/
theorem fixStab_iso {q K : J} (h : IsGeneric q K) :
    ∃ (g : F4) (χ : Herm3 ≃ₗ[ℝ] fixStab q K),
      IsCopy ((fixStab q K).subtype ∘ₗ χ.toLinearMap) ∧ ∀ y, (χ y : J) = g⁻¹ (phi (y : M3)) := by
  obtain ⟨⟨g, hg⟩, hd, -⟩ := fixStab_generic h
  let f : Herm3 →ₗ[ℝ] fixStab q K :=
    { toFun := fun y => ⟨g⁻¹ (phi (y : M3)), (hg _).2 (by rw [F4.apply_inv]; exact phi_mem_HC _)⟩
      map_add' := fun x y => Subtype.ext (by
        change g⁻¹ (phi ((x : M3) + y)) = _
        rw [map_add, F4.map_add]; rfl)
      map_smul' := fun r x => Subtype.ext (by
        change g⁻¹ (phi (r • (x : M3))) = _
        rw [map_smul, F4.map_smul]; rfl) }
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      exact Subtype.ext (phi_injective x.2 y.2 (F4.injective g⁻¹ (congrArg Subtype.val hxy)))
    · intro x
      have h1 := mem_HC.1 ((hg _).1 x.2)
      refine ⟨⟨yp (g x), yp_herm _⟩, Subtype.ext ?_⟩
      change g⁻¹ (phi (yp (g x))) = x
      rw [← eq_phi h1, F4.inv_apply]
  refine ⟨g, LinearEquiv.ofBijective f hf, ⟨?_, fun x y => ?_⟩, fun _ => rfl⟩
  · change g⁻¹ (phi 1) = 1
    rw [phi_one, F4.map_one]
  · change g⁻¹ (phi ((1 / 2 : ℝ) • ((x : M3) * y + (y : M3) * x))) =
      g⁻¹ (phi (x : M3)) * g⁻¹ (phi (y : M3))
    rw [← phi_mul x.2 y.2, F4.map_mul]

/-- **Theorem 6.15**(2): let `(q, K)` be a generic pair of the cone and `χ` any isomorphism of
Jordan algebras of `H₃(ℂ)` onto `B`. Then `q = χ(a²)` and `K = χ(b²)` for positive definite
matrices `a = q^{1/2}`, `b = K^{1/2}`, there is a polar decomposition `a b = s W` with
`s² = a b² a` and `W` in `SU(3)`, and `𝒰(q, K)` acts on `B` as `y ↦ W y W*`. -/
theorem generic_Uc_iso {q K : J} (hq : q ∈ Om) (hK : K ∈ Om) (χ : Herm3 ≃ₗ[ℝ] fixStab q K)
    (hχ : IsCopy ((fixStab q K).subtype ∘ₗ χ.toLinearMap)) :
    ∃ (a b s : Herm3) (W : M3), (a : M3).PosDef ∧ (b : M3).PosDef ∧ (s : M3).PosDef ∧
      q = χ (hsq a) ∧ K = χ (hsq b) ∧
      (a : M3) * b = (s : M3) * W ∧ (s : M3) * s = (a : M3) * ((b : M3) * b) * a ∧
      W ∈ specialUnitaryGroup (Fin 3) ℂ ∧
      ∀ y : Herm3, Uc q K (χ y) = χ (hconj W y) := by
  have hi : Function.Injective ((fixStab q K).subtype ∘ₗ χ.toLinearMap) :=
    Subtype.val_injective.comp χ.injective
  have hm : ∀ x, x ∈ LinearMap.range ((fixStab q K).subtype ∘ₗ χ.toLinearMap) ↔
      x ∈ fixStab q K := fun x => by
    constructor
    · rintro ⟨y, rfl⟩; exact (χ y).2
    · intro hx; exact ⟨χ.symm ⟨x, hx⟩, congrArg Subtype.val (χ.apply_symm_apply ⟨x, hx⟩)⟩
  have hr : ∀ x ∈ Om, x ∈ LinearMap.range ((fixStab q K).subtype ∘ₗ χ.toLinearMap) →
      sqrtJ x ∈ LinearMap.range ((fixStab q K).subtype ∘ₗ χ.toLinearMap) ∧
      invJ x ∈ LinearMap.range ((fixStab q K).subtype ∘ₗ χ.toLinearMap) := fun x _ hx => by
    rw [hm] at hx
    rw [hm, hm]
    exact ⟨fun f hf => by rw [← sqrtJ_map, hx f hf], fun f hf => by rw [← invJ_map, hx f hf]⟩
  obtain ⟨a, ha, hqa⟩ := hχ.exists_sq hi hq hr ((hm q).2 fun f hf => hf.1)
  obtain ⟨b, hb, hKb⟩ := hχ.exists_sq hi hK hr ((hm K).2 fun f hf => hf.2)
  obtain ⟨s, W, hs, hW, hp⟩ := exists_polar_factor ha hb
  obtain ⟨h1, h2, h3⟩ := hχ.Uc_apply (s := ⟨s, hs.1⟩) ha hb hs hW hp
  refine ⟨a, b, ⟨s, hs.1⟩, W, ha, hb, hs, hqa, hKb, hp, h2, h1, fun y => ?_⟩
  have := h3 y
  rw [← hqa, ← hKb] at this
  exact this

end AlbertPairChannels
