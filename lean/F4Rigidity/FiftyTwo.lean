/-
"Eiconal Algebras in Dimension Twenty-Six", Theorem 11.2 (The 52-plane constructor).

Lemma 11.1 gives a linear isomorphism `g` of `V` with the elements of trace zero of `H₃(𝕆)` that
carries `𝔥` onto `f4 k`. So the invariant forms of `𝔥` are the pull-backs of the invariant forms of
`f4 k`, which are the multiples of the trace form `B_std` and of the cubic tensor `c_std` by
Proposition 9.1. With `B = u₀ B_std` and `C₀ = t₀ C_std` this gives `x ⋆₀ (x ⋆₀ x) = r₀ B(x,x) x`
with `r₀ = t₀²/(6 u₀³) ≠ 0`, and the normalization of `EiconalAlgebra.fiftyTwo` applies.

A cubic form is given by its symmetric trilinear form `F`, as `C₀(x) = ⅓ F(x,x,x)`.
-/
import EiconalAlgebra.Constructors
import EiconalAlgebra.InvariantForms
import F4Rigidity.Rigidity

namespace F4Rigidity

open Module LieAlgebra EiconalAlgebra EiconalAlgebra.MetricAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-! ### Invariant forms -/

/-- `(Sym² V*)^𝔥`: the symmetric bilinear forms on `V` that are invariant under `𝔥`. -/
def invForms2 (h : LieSubalgebra k (Module.End k V)) : Submodule k (LinearMap.BilinForm k V) where
  carrier := {Q | (∀ x y, Q x y = Q y x) ∧ ∀ X ∈ h, ∀ x y, Q (X x) y + Q x (X y) = 0}
  add_mem' {Q R} hQ hR := ⟨fun x y => by
      simp only [LinearMap.add_apply]; rw [hQ.1, hR.1],
    fun A hA x y => by
      simp only [LinearMap.add_apply]
      linear_combination hQ.2 A hA x y + hR.2 A hA x y⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ => add_zero 0⟩
  smul_mem' a Q hQ := ⟨fun x y => by
      simp only [LinearMap.smul_apply]; rw [hQ.1],
    fun A hA x y => by
      simp only [LinearMap.smul_apply, smul_eq_mul]
      linear_combination a * hQ.2 A hA x y⟩

/-- `(Sym³ V*)^𝔥`: the symmetric trilinear forms on `V` that are invariant under `𝔥`. -/
def invForms3 (h : LieSubalgebra k (Module.End k V)) :
    Submodule k (V →ₗ[k] V →ₗ[k] V →ₗ[k] k) where
  carrier := {F | (∀ x y z, F x y z = F y x z) ∧ (∀ x y z, F x y z = F x z y) ∧
    ∀ X ∈ h, ∀ x y z, F (X x) y z + F x (X y) z + F x y (X z) = 0}
  add_mem' {Q R} hQ hR := ⟨fun x y z => by
      simp only [LinearMap.add_apply]; rw [hQ.1, hR.1],
    fun x y z => by simp only [LinearMap.add_apply]; rw [hQ.2.1, hR.2.1],
    fun A hA x y z => by
      simp only [LinearMap.add_apply]
      linear_combination hQ.2.2 A hA x y z + hR.2.2 A hA x y z⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => by simp⟩
  smul_mem' a Q hQ := ⟨fun x y z => by simp only [LinearMap.smul_apply]; rw [hQ.1],
    fun x y z => by simp only [LinearMap.smul_apply]; rw [hQ.2.1],
    fun A hA x y z => by
      simp only [LinearMap.smul_apply, smul_eq_mul]
      linear_combination a * hQ.2.2 A hA x y z⟩

/-- A submodule whose elements are the multiples of one nonzero element has dimension 1. -/
private lemma finrank_one {W : Type*} [AddCommGroup W] [Module k W] {S : Submodule k W} {w : W}
    (hw : w ∈ S) (h0 : w ≠ 0) (h : ∀ x ∈ S, ∃ t : k, x = t • w) : finrank k S = 1 :=
  (finrank_eq_one_iff_of_nonzero' (⟨w, hw⟩ : S) fun h1 => h0 (congrArg Subtype.val h1)).2
    fun x => (h x x.2).imp fun _ ht => Subtype.ext ht.symm

variable [CharZero k]

/-! ### Transport from the standard model -/

section Transport

variable {h : LieSubalgebra k (Module.End k V)} {g : V ≃ₗ[k] Std k}
  (hg : ∀ X : Module.End k V, X ∈ h ↔ g.conj X ∈ f4 k)

/-- The trace form of the standard model on `V`. -/
def pull2 (g : V ≃ₗ[k] Std k) : LinearMap.BilinForm k V :=
  (albertModel k).B.compl₁₂ g.toLinearMap g.toLinearMap

lemma pull2_apply (x y : V) : pull2 g x y = (albertModel k).B (g x) (g y) := rfl

/-- The cubic tensor of the standard model on `V`. -/
def pull3 (g : V ≃ₗ[k] Std k) : V →ₗ[k] V →ₗ[k] V →ₗ[k] k where
  toFun x := ((albertModel k).cTri (g x)).compl₁₂ g.toLinearMap g.toLinearMap
  map_add' x y := by ext z w; simp
  map_smul' a x := by ext z w; simp

lemma pull3_apply (x y z : V) : pull3 g x y z = (albertModel k).c (g x) (g y) (g z) := rfl

omit [CharZero k] in
lemma conj_apply' (X : Module.End k V) (x : V) : g.conj X (g x) = g (X x) := by
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]

include hg

lemma pull2_mem : pull2 g ∈ invForms2 h := by
  refine ⟨fun x y => (albertModel k).symm _ _, fun X hX x y => ?_⟩
  have h1 := mem_so.1 ((hg X).1 hX).1 (g x) (g y)
  rw [conj_apply', conj_apply'] at h1
  rw [pull2_apply, pull2_apply, h1]
  ring

lemma pull3_mem : pull3 g ∈ invForms3 h := by
  refine ⟨fun x y z => ?_, fun x y z => ?_, fun X hX x y z => ?_⟩
  · rw [pull3_apply, pull3_apply, c_swap]
  · rw [pull3_apply, pull3_apply, c_swap']
  have h1 := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun
    ((hg X).1 hX).2 (g x)) (g y)) (g z)
  rw [Dc_apply, conj_apply', conj_apply', conj_apply'] at h1
  rw [pull3_apply, pull3_apply, pull3_apply, h1]
  rfl

lemma symm_conj_mem {A : Module.End k (Std k)} (hA : A ∈ f4 k) : g.symm.conj A ∈ h := by
  rw [hg]
  convert! hA using 1
  exact LinearMap.ext fun x => by simp

/-- The invariant symmetric bilinear forms of `𝔥` are the multiples of the trace form. -/
lemma forms2_eq {Q : LinearMap.BilinForm k V} (hQ : Q ∈ invForms2 h) :
    ∃ u : k, Q = u • pull2 g := by
  let Q' : LinearMap.BilinForm k (Std k) := Q.compl₁₂ g.symm.toLinearMap g.symm.toLinearMap
  have h1 : Q' ∈ invSym2 (albertModel k) := by
    refine ⟨fun x y => hQ.1 _ _, fun A hA x y => ?_⟩
    have h2 := hQ.2 _ (symm_conj_mem hg hA) (g.symm x) (g.symm y)
    simpa [LinearEquiv.conj_apply_apply, Q'] using h2
  obtain ⟨u, hu⟩ := invSym2_eq (albertModel_nondegenerate k) (albertModel_rho k)
    (by rw [finrank_albertModel]; norm_num) h1
  refine ⟨u, LinearMap.ext fun x => LinearMap.ext fun y => ?_⟩
  have h2 : Q (g.symm (g x)) (g.symm (g y)) = u * (albertModel k).B (g x) (g y) :=
    LinearMap.congr_fun (LinearMap.congr_fun hu (g x)) (g y)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h2
  exact h2

/-- The invariant symmetric trilinear forms of `𝔥` are the multiples of the cubic tensor. -/
lemma forms3_eq {F : V →ₗ[k] V →ₗ[k] V →ₗ[k] k} (hF : F ∈ invForms3 h) :
    ∃ t : k, F = t • pull3 g := by
  let F' : (albertModel k).Tri :=
    { toFun := fun x => (F (g.symm x)).compl₁₂ g.symm.toLinearMap g.symm.toLinearMap
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun a x => by ext <;> simp }
  have hF' : ∀ x y z, F' x y z = F (g.symm x) (g.symm y) (g.symm z) := fun _ _ _ => rfl
  have h1 : F' ∈ invSym3 (albertModel k) := by
    refine ⟨fun x y z => hF.1 _ _ _, fun x y z => hF.2.1 _ _ _, fun A hA x y z => ?_⟩
    have h2 := hF.2.2 _ (symm_conj_mem hg hA) (g.symm x) (g.symm y) (g.symm z)
    simpa [LinearEquiv.conj_apply_apply, hF'] using h2
  obtain ⟨t, ht⟩ := invSym3_eq (albertModel_nondegenerate k) (albertModel_rho k)
    (by rw [finrank_albertModel]; norm_num) h1
  refine ⟨t, LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_⟩
  have h2 : F (g.symm (g x)) (g.symm (g y)) (g.symm (g z)) =
      t * (albertModel k).c (g x) (g y) (g z) :=
    LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun ht (g x)) (g y)) (g z)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply] at h2
  exact h2

omit hg in
lemma pull2_ne_zero : pull2 g ≠ 0 := fun h0 => by
  refine albertModel_B_ne_zero (k := k) (LinearMap.ext fun x => LinearMap.ext fun y => ?_)
  have h1 := LinearMap.congr_fun (LinearMap.congr_fun h0 (g.symm x)) (g.symm y)
  simpa [pull2_apply] using h1

omit hg in
lemma pull3_ne_zero : pull3 g ≠ 0 := fun h0 => by
  have h1 : (albertModel k).cTri = 0 := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_
    have h1 := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h0 (g.symm x))
      (g.symm y)) (g.symm z)
    simpa [pull3_apply, cTri_apply] using h1
  have h2 := finrank_invSym3_rho_zero (albertModel_nondegenerate k) (albertModel_rho k)
    (by rw [finrank_albertModel]; norm_num)
  have h3 : invSym3 (albertModel k) = ⊥ := by
    rw [eq_bot_iff]
    intro F hF
    obtain ⟨t, ht⟩ := invSym3_eq (albertModel_nondegenerate k) (albertModel_rho k)
      (by rw [finrank_albertModel]; norm_num) hF
    rw [Submodule.mem_bot, ht, h1, smul_zero]
  rw [h3, finrank_bot] at h2
  exact zero_ne_one h2

/-- `dim (Sym² V*)^𝔥 = 1`. -/
lemma finrank_invForms2 : finrank k (invForms2 h) = 1 :=
  finrank_one (pull2_mem hg) pull2_ne_zero fun _ hQ => forms2_eq hg hQ

/-- `dim (Sym³ V*)^𝔥 = 1`. -/
lemma finrank_invForms3 : finrank k (invForms3 h) = 1 :=
  finrank_one (pull3_mem hg) pull3_ne_zero fun _ hF => forms3_eq hg hF

/-- The step "`x ⋆₀ (x ⋆₀ x) = r₀ B(x,x) x` with `r₀ ≠ 0`" in the proofs of Theorems 11.2 and 12.1,
for a product whose form and cubic tensor are invariant and not zero. -/
lemma exists_ratio (A : MetricAlgebra k V) (h2 : A.B ∈ invForms2 h) (h20 : A.B ≠ 0)
    (h3 : A.cTri ∈ invForms3 h) (h30 : A.cTri ≠ 0) :
    ∃ r₀ : k, r₀ ≠ 0 ∧ ∀ x, A.mul x (A.mul x x) = (r₀ * A.B x x) • x := by
  obtain ⟨u, hu⟩ := forms2_eq hg h2
  obtain ⟨t, ht⟩ := forms3_eq hg h3
  have hu0 : u ≠ 0 := fun h => h20 (by rw [hu, h, zero_smul])
  have ht0 : t ≠ 0 := fun h => h30 (by rw [ht, h, zero_smul])
  have hB : ∀ x y, A.B x y = u * (albertModel k).B (g x) (g y) := fun x y => by rw [hu]; rfl
  have hc : ∀ x y z, A.B (A.mul x y) z = t * (albertModel k).c (g x) (g y) (g z) :=
    fun x y z => by
      have h1 := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun ht x) y) z
      exact h1
  have hmul : ∀ x y, g (A.mul x y) = (t / u) • (albertModel k).mul (g x) (g y) := fun x y => by
    refine eq_of_form (albertModel_nondegenerate k) fun z => ?_
    obtain ⟨z, rfl⟩ := g.surjective z
    have h1 := hc x y z
    rw [hB] at h1
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    change _ = t / u * (albertModel k).c (g x) (g y) (g z)
    field_simp
    linear_combination h1
  refine ⟨t ^ 2 / (6 * u ^ 3), div_ne_zero (pow_ne_zero 2 ht0)
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 hu0)), fun x => g.injective ?_⟩
  rw [hmul, hmul, map_smul, (albertModel k).eiconal, map_smul, hB, smul_smul, smul_smul]
  congr 1
  field_simp

end Transport

/-! ### Theorem 11.2 -/

variable [FiniteDimensional k V]

/-- The construction of Theorem 11.2 for a symmetric form `B` and a cubic form `C₀` with the product
`⋆₀` (the metric algebra `A`): there is `r₀ ≠ 0` with `x ⋆₀ (x ⋆₀ x) = r₀ B(x,x) x`; there are `t`
with `t² r₀ = 1/6`; for each of them `(V, B, t ⋆₀)`, which is `EiconalAlgebra.fiftyTwo`, is a
nondegenerate eiconal algebra whose unitization is an Albert algebra; and `ae + x ↦ ae - x` is an
isomorphism from the algebra for `t` to that for `-t`. The form, the product and the cubic form of
`fiftyTwo` are `B`, `t ⋆₀` and `t C₀` by `EiconalAlgebra.fiftyTwo_spec`. -/
def ConstructsAlbert (A : MetricAlgebra k V) : Prop :=
  ∃ (r₀ : k) (hr : ∀ x, A.mul x (A.mul x x) = (r₀ * A.B x x) • x), r₀ ≠ 0 ∧
    (∃ t : k, t ^ 2 * r₀ = 1 / 6) ∧
    (∀ (t : k) (ht : t ^ 2 * r₀ = 1 / 6),
      (fiftyTwo A hr ht).B.Nondegenerate ∧ IsAlbert k (fiftyTwo A hr ht).J) ∧
    ∀ (t : k) (ht : t ^ 2 * r₀ = 1 / 6) (ht' : (-t) ^ 2 * r₀ = 1 / 6),
      ∃ φ : JordanEquiv k (fiftyTwo A hr ht).J (fiftyTwo A hr ht').J,
        ∀ z, φ.toLinearEquiv z = ⟨z.re, -z.im⟩

lemma constructsAlbert [IsAlgClosed k] (hV : finrank k V = 26)
    {h : LieSubalgebra k (Module.End k V)} (hirr : ActsIrr h) {g : V ≃ₗ[k] Std k}
    (hg : ∀ X : Module.End k V, X ∈ h ↔ g.conj X ∈ f4 k) (A : MetricAlgebra k V)
    (h2 : A.B ∈ invForms2 h) (h20 : A.B ≠ 0) (h3 : A.cTri ∈ invForms3 h) (h30 : A.cTri ≠ 0) :
    ConstructsAlbert A := by
  obtain ⟨r₀, h0, hr⟩ := exists_ratio hg A h2 h20 h3 h30
  have hB : A.B.Nondegenerate := nondegenerate_of_irreducible h2.1 h20 (h : Set (Module.End k V))
    h2.2 fun U hU => hirr U hU
  obtain ⟨t, ht, -⟩ := fiftyTwo_choices h0
  refine ⟨r₀, hr, h0, ⟨t, ht⟩, fun t ht => fiftyTwo_isAlbert A hr ht hB hV fun U hU =>
    hirr U fun X hX => hU X ⟨mem_so.2 fun x y => eq_neg_of_add_eq_zero_left (h2.2 X hX x y), ?_⟩,
    fun t ht ht' => fiftyTwo_neg A hr ht ht'⟩
  exact LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => h3.2.2 X hX x y z

/-- The conclusion of Theorem 11.2 for a nondegenerate quadratic space `(V, B)` and a Lie algebra
`𝔥` of operators on `V`: `𝔥` is of type `F₄` and isomorphic to `f4 k`; `V` is its 26-dimensional
module; the invariant symmetric bilinear forms are the line of `B`, and the invariant cubic forms
are a line; and for each nonzero invariant cubic form `C₀(x) = ⅓ F(x,x,x)` the product defined by
`B(x ⋆₀ y, z) = F(x,y,z)` constructs an Albert algebra. -/
def FiftyTwoConclusion {B : LinearMap.BilinForm k V} (hs : ∀ x y, B x y = B y x)
    (hB : B.Nondegenerate) (h : LieSubalgebra k (Module.End k V)) [IsAlgClosed k] : Prop :=
  (IsTypeF4 k h ∧ Nonempty (h ≃ₗ⁅k⁆ f4 k) ∧
    ∃ g : V ≃ₗ[k] Std k, ∀ X : Module.End k V, X ∈ h ↔ g.conj X ∈ f4 k) ∧
  (finrank k (invForms2 h) = 1 ∧ B ∈ invForms2 h ∧ finrank k (invForms3 h) = 1) ∧
  ∀ (F : V →ₗ[k] V →ₗ[k] V →ₗ[k] k) (hF : F ∈ invForms3 h), F ≠ 0 →
    ConstructsAlbert (MetricAlgebra.ofCubic B hB hs F hF.1 hF.2.1)

omit [CharZero k] [FiniteDimensional k V] in
lemma form_ne_zero (hV : finrank k V = 26) {B : LinearMap.BilinForm k V} (hB : B.Nondegenerate) :
    B ≠ 0 := fun h0 => by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  exact hx (hB.1 x fun y => by rw [h0]; rfl)

/-- Lemma 11.1 for a subalgebra of `𝔰𝔬(V, B)`. It contains no nonzero scalar, and `B` is one of its
invariant forms. -/
lemma rigidity_so [IsAlgClosed k] (hV : finrank k V = 26) {B : LinearMap.BilinForm k V}
    (hs : ∀ x y, B x y = B y x) (hB : B.Nondegenerate) (h : LieSubalgebra k (Module.End k V))
    (hso : h ≤ skewAdjointLieSubalgebra B) (hd : finrank k h = 52) (hirr : ActsIrr h) :
    B ∈ invForms2 h ∧ IsTypeF4 k h ∧ Nonempty (h ≃ₗ⁅k⁆ f4 k) ∧
      ∃ g : V ≃ₗ[k] Std k, ∀ X : Module.End k V, X ∈ h ↔ g.conj X ∈ f4 k := by
  have hso' : ∀ X ∈ h, ∀ x y, B (X x) y = -B x (X y) := fun X hX x y => by
    have h1 := (LinearMap.mem_skewAdjointSubmodule X).1 (hso hX) x y
    rwa [Pi.neg_apply, map_neg] at h1
  exact ⟨⟨hs, fun X hX x y => by rw [hso' X hX]; ring⟩,
    rigidity hV h hirr (fun a ha => scalar_eq_zero (form_ne_zero hV hB) (hso' _ ha)) hd⟩

/-- Theorem 11.2 (The 52-plane constructor). Let `k` be algebraically closed of characteristic zero,
let `(V, B)` be a 26-dimensional nondegenerate quadratic space, and let `𝔥` be a Lie subalgebra of
`𝔰𝔬(V, B)` of dimension 52 that acts irreducibly on `V`. Then `𝔥` is of type `F₄`, `V` is its
26-dimensional module, `(Sym² V*)^𝔥` and `(Sym³ V*)^𝔥` are lines, and every nonzero invariant cubic
form gives, after the normalization `t² r₀ = 1/6`, a nondegenerate eiconal algebra `(V, B, t ⋆₀)`
with an Albert unitization; the two choices of `t` give isomorphic algebras. -/
theorem fiftyTwo_plane [IsAlgClosed k] (hV : finrank k V = 26) {B : LinearMap.BilinForm k V}
    (hs : ∀ x y, B x y = B y x) (hB : B.Nondegenerate) (h : LieSubalgebra k (Module.End k V))
    (hso : h ≤ skewAdjointLieSubalgebra B) (hd : finrank k h = 52) (hirr : ActsIrr h) :
    FiftyTwoConclusion hs hB h := by
  have h1 := rigidity_so hV hs hB h hso hd hirr
  obtain ⟨g, hg⟩ := h1.2.2.2
  refine ⟨h1.2, ⟨finrank_invForms2 hg, h1.1, finrank_invForms3 hg⟩, fun F hF hF0 => ?_⟩
  have h3 : (MetricAlgebra.ofCubic B hB hs F hF.1 hF.2.1).cTri = F :=
    LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z =>
      ofCubic_c B hB hs F hF.1 hF.2.1 x y z
  exact constructsAlbert hV hirr hg _ h1.1 (form_ne_zero hV hB) (by rw [h3]; exact hF)
    (by rw [h3]; exact hF0)

end F4Rigidity
