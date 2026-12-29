/-
"Eiconal Algebras in Dimension Twenty-Six", Remark 11.1 (When irreducibility is needed), the case of
a positive definite form over `ℝ`.

Let `(V, B)` be a real space of dimension 26 with a positive definite form, and let `𝔥` be a Lie
algebra of `B`-skew operators of dimension 52. If `B` is, up to a factor, the only invariant
symmetric bilinear form, then `𝔥` acts irreducibly on `V`, and `𝔥 ⊗ ℂ` acts irreducibly on `V ⊗ ℂ`.
So Theorem 11.2 applies to `𝔥 ⊗ ℂ`.

The proof of the second part follows the remark, with two changes. That a proper invariant subspace
`U` of `V ⊗ ℂ` has dimension 13 and is irreducible is proved with the conjugation `σ`: `U ∩ σU` and
`U + σU` are invariant and stable under `σ`, so they come from invariant subspaces of `V` and are
`0` and `V ⊗ ℂ`. In the remark the complement of `U` is the dual `U*`, so an operator that is zero
on `U` is zero on `V ⊗ ℂ`. Here the complement is `σU`, and that `𝔥 ⊗ ℂ` acts faithfully on `U` is
proved from the positive definite form: if `X + iY` is zero on `U`, then for `x + iy` in `U` one
gets `B(Xx,Xx) + B(Xy,Xy) = 0`. The last step, that a Lie algebra of dimension 52 does not act
irreducibly on a space of dimension 13, is `finrank_ne_of_thirteen`; it uses the root count instead
of the classification.
-/
import EiconalAlgebra.Constructors
import F4Rigidity.Complexify
import F4Rigidity.FiftyTwo
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.NormNum.Prime

namespace F4Rigidity

open Module LieAlgebra TensorProduct EiconalAlgebra EiconalAlgebra.MetricAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Dimension 13 -/

section Thirteen

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The operators of trace zero in `𝔥 + k·1`. -/
def traceless (h : LieSubalgebra k (Module.End k V)) : LieSubalgebra k (Module.End k V) where
  carrier := {X | LinearMap.trace k V X = 0 ∧ ∃ c : k, X + c • (1 : Module.End k V) ∈ h}
  add_mem' := by
    rintro X Y ⟨hX, c, hc⟩ ⟨hY, d, hd⟩
    refine ⟨by rw [map_add, hX, hY, add_zero], c + d, ?_⟩
    convert! h.add_mem hc hd using 1
    module
  zero_mem' := ⟨map_zero _, 0, by simp⟩
  smul_mem' := by
    rintro a X ⟨hX, c, hc⟩
    refine ⟨by rw [map_smul, hX, smul_zero], a * c, ?_⟩
    convert! h.smul_mem a hc using 1
    module
  lie_mem' := by
    rintro X Y ⟨hX, c, hc⟩ ⟨hY, d, hd⟩
    refine ⟨LinearMap.trace_lie _ _, 0, ?_⟩
    convert! h.lie_mem hc hd using 1
    simp only [LieRing.of_associative_ring_bracket, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one]
    module

variable [IsAlgClosed k] [CharZero k] [FiniteDimensional k V]

/-- The last step of Remark 11.1: a Lie algebra of operators that acts irreducibly on a space of
dimension 13, over an algebraically closed field of characteristic zero, does not have dimension 52.
Its operators of trace zero, up to scalars, form a simple Lie algebra of dimension 51 or 52, because
13 is a prime; the first dimension does not occur, and `F₄` has no
nontrivial 13-dimensional module. -/
theorem finrank_ne_of_thirteen (hV : finrank k V = 13) (h : LieSubalgebra k (Module.End k V))
    (hirr : ActsIrr h) : finrank k h ≠ 52 := by
  intro hd
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  have h13 : (13 : k) ≠ 0 := by norm_num
  have ht1 : LinearMap.trace k V 1 = 13 := by rw [LinearMap.trace_one, hV]; norm_num
  -- the projection of `𝔥` to the operators of trace zero
  let p : Module.End k V →ₗ[k] Module.End k V :=
    LinearMap.id - (LinearMap.trace k V).smulRight ((13 : k)⁻¹ • (1 : Module.End k V))
  have hp : ∀ X, p X = X - LinearMap.trace k V X • ((13 : k)⁻¹ • (1 : Module.End k V)) :=
    fun X => rfl
  have hpt : ∀ X, LinearMap.trace k V (p X) = 0 := fun X => by
    rw [hp, map_sub, map_smul, map_smul, ht1, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ h13,
      mul_one, sub_self]
  have hpm : ∀ X ∈ h, p X ∈ traceless h := fun X hX =>
    ⟨hpt X, LinearMap.trace k V X * 13⁻¹, by rw [hp, smul_smul, sub_add_cancel]; exact hX⟩
  let q : h →ₗ[k] traceless h :=
    { toFun := fun X => ⟨p X, hpm X X.2⟩
      map_add' := fun X Y => Subtype.ext (map_add p X.1 Y.1)
      map_smul' := fun a X => Subtype.ext (map_smul p a X.1) }
  have hq : LinearMap.range q = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨X, hX, c, hc⟩
    refine ⟨⟨_, hc⟩, Subtype.ext ?_⟩
    change p (X + c • 1) = X
    rw [hp, map_add, map_smul, hX, ht1, zero_add, smul_smul, smul_eq_mul, mul_assoc,
      mul_inv_cancel₀ h13, mul_one, add_sub_cancel_right]
  have hker : finrank k (LinearMap.ker q) ≤ 1 := by
    let t : LinearMap.ker q →ₗ[k] k :=
      LinearMap.trace k V ∘ₗ h.toSubmodule.subtype ∘ₗ (LinearMap.ker q).subtype
    have ht : Function.Injective t := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨⟨X, hX⟩, h1⟩ h2
      have h3 : p X = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 h1)
      have h4 : LinearMap.trace k V X = 0 := h2
      rw [hp, h4, zero_smul, sub_zero] at h3
      exact Subtype.ext (Subtype.ext h3)
    exact (LinearMap.finrank_le_finrank_of_injective ht).trans (finrank_self k).le
  have hdim := LinearMap.finrank_range_add_finrank_ker q
  rw [hq, finrank_top] at hdim
  change _ = finrank k h at hdim
  have hirr' : ActsIrr (traceless h) := fun U hU => hirr U fun X hX u hu => by
    have h1 := hU _ (hpm X hX) u hu
    have h2 : X u = p X u + (LinearMap.trace k V X * 13⁻¹) • u := by
      rw [hp, smul_smul]; simp
    rw [h2]
    exact U.add_mem h1 (U.smul_mem _ hu)
  have hs : ∀ a : k, a • (1 : Module.End k V) ∈ traceless h → a = 0 := fun a ha => by
    have h1 := ha.1
    rw [map_smul, ht1, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_right h13
  have := isKilling_of_irr _ hirr' hs
  have := isSimple_of_prime (traceless h).incl Subtype.val_injective hirr'.irr
    (by rw [hV]; norm_num)
  have h52 : finrank k (traceless h) = 52 := by
    have := finrank_ne_of_isSimple (k := k) (L := traceless h)
    omega
  have h26 := (isTypeF4_of_finrank h52).finrank_module (traceless h).incl hirr'.irr
    (hirr'.irr.ne_zero (by omega)) (by omega)
  omega

end Thirteen

/-! ### The complexification acts irreducibly -/

section Real

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- An invariant subspace that is stable under conjugation is `0` or everything. -/
lemma eq_bot_or_top_of_conj {h : LieSubalgebra ℝ (Module.End ℝ V)} (hirr : ActsIrr h)
    {U : Submodule ℂ (ℂ ⊗[ℝ] V)} (hU : ∀ Z ∈ complexify h, ∀ u ∈ U, Z u ∈ U)
    (hσ : ∀ z ∈ U, cConj z ∈ U) : U = ⊥ ∨ U = ⊤ := by
  rcases hirr (realPoints U) fun X hX x hx => by
    have h1 := hU _ (baseChange_mem hX) _ (mem_realPoints.1 hx)
    rwa [LinearMap.baseChange_tmul] at h1 with h1 | h1
  · left
    rw [Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨h2, h3⟩ := parts_mem hσ hz
    rw [h1, Submodule.mem_bot] at h2 h3
    rw [← re_add_im z, h2, h3, tmul_zero, tmul_zero, add_zero]
  · right
    rw [eq_top_iff]
    intro z _
    have h2 : ∀ x : V, (1 : ℂ) ⊗ₜ[ℝ] x ∈ U := fun x =>
      mem_realPoints.1 (h1 ▸ Submodule.mem_top)
    have h3 : Complex.I ⊗ₜ[ℝ] cIm z = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] cIm z) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    rw [← re_add_im z, h3]
    exact U.add_mem (h2 _) (U.smul_mem _ (h2 _))

/-- The conjugate of an invariant subspace is invariant. -/
lemma conjSub_stable {h : LieSubalgebra ℝ (Module.End ℝ V)} {U : Submodule ℂ (ℂ ⊗[ℝ] V)}
    (hU : ∀ Z ∈ complexify h, ∀ u ∈ U, Z u ∈ U) :
    ∀ Z ∈ complexify h, ∀ u ∈ conjSub U, Z u ∈ conjSub U := by
  rintro _ ⟨X, hX, Y, hY, rfl⟩ u hu
  rw [mem_conjSub] at hu ⊢
  have h1 := hU _ (baseChange_mem hX) _ hu
  have h2 := hU _ (baseChange_mem hY) _ hu
  rw [LinearMap.add_apply, LinearMap.smul_apply, map_add, cConj_smul, cConj_baseChange,
    cConj_baseChange]
  exact U.add_mem h1 (U.smul_mem _ h2)

/-- For an invariant subspace `U` that is not `0` and not everything, `V ⊗ ℂ = U ⊕ σU`. -/
lemma isCompl_conjSub {h : LieSubalgebra ℝ (Module.End ℝ V)} (hirr : ActsIrr h)
    {U : Submodule ℂ (ℂ ⊗[ℝ] V)} (hU : ∀ Z ∈ complexify h, ∀ u ∈ U, Z u ∈ U) (h0 : U ≠ ⊥)
    (h1 : U ≠ ⊤) : U ⊓ conjSub U = ⊥ ∧ U ⊔ conjSub U = ⊤ := by
  have hU' := conjSub_stable hU
  constructor
  · refine (eq_bot_or_top_of_conj (U := U ⊓ conjSub U) hirr
      (fun Z hZ u hu => ⟨hU Z hZ u hu.1, hU' Z hZ u hu.2⟩)
      fun z hz => ⟨hz.2, ?_⟩).resolve_right fun h => h1 (eq_top_iff.2 (h ▸ inf_le_left))
    change cConj (cConj z) ∈ U
    rw [cConj_conj]
    exact hz.1
  · refine (eq_bot_or_top_of_conj (U := U ⊔ conjSub U) hirr (fun Z hZ u hu => ?_)
      fun z hz => ?_).resolve_left fun h => h0 (eq_bot_iff.2 (h ▸ le_sup_left))
    · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hu
      rw [map_add]
      exact Submodule.add_mem_sup (hU Z hZ a ha) (hU' Z hZ b hb)
    · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
      rw [map_add, add_comm]
      exact Submodule.add_mem_sup hb (by rw [mem_conjSub, cConj_conj]; exact ha)

variable [FiniteDimensional ℝ V]

lemma finrank_of_stable (hV : finrank ℝ V = 26) {h : LieSubalgebra ℝ (Module.End ℝ V)}
    (hirr : ActsIrr h) {U : Submodule ℂ (ℂ ⊗[ℝ] V)}
    (hU : ∀ Z ∈ complexify h, ∀ u ∈ U, Z u ∈ U) (h0 : U ≠ ⊥) (h1 : U ≠ ⊤) :
    finrank ℂ U = 13 := by
  obtain ⟨h2, h3⟩ := isCompl_conjSub hirr hU h0 h1
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq U (conjSub U)
  rw [h2, h3, finrank_top, finrank_bot, finrank_conjSub, Module.finrank_baseChange, hV] at h4
  omega

omit [FiniteDimensional ℝ V] in
/-- The faithfulness in Remark 11.1: if `𝔥` is skew for a positive definite form and `X + iY`, with
`X` and `Y` in `𝔥`, is zero on an invariant subspace `U` with `U + σU = V ⊗ ℂ`, then `X = Y = 0`. -/
lemma eq_zero_of_restrict {B : LinearMap.BilinForm ℝ V} (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    {h : LieSubalgebra ℝ (Module.End ℝ V)} (hso : ∀ X ∈ h, ∀ x y, B (X x) y = -B x (X y))
    {U : Submodule ℂ (ℂ ⊗[ℝ] V)} (hU : ∀ Z ∈ complexify h, ∀ u ∈ U, Z u ∈ U)
    (htop : U ⊔ conjSub U = ⊤) {X Y : Module.End ℝ V} (hX : X ∈ h) (hY : Y ∈ h)
    (h0 : ∀ u ∈ U, (X.baseChange ℂ + Complex.I • Y.baseChange ℂ) u = 0) : X = 0 ∧ Y = 0 := by
  have hnn : ∀ x, 0 ≤ B x x := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (hpos x hx).le
  have hz : ∀ x, B x x = 0 → x = 0 := fun x hx => by
    by_contra h
    exact (hpos x h).ne' hx
  have key : ∀ u ∈ U, X (cRe u) = Y (cIm u) ∧ X (cIm u) = -Y (cRe u) := fun u hu => by
    have h1 := h0 u hu
    rw [LinearMap.add_apply, LinearMap.smul_apply] at h1
    have h2 := congrArg cRe h1
    have h3 := congrArg cIm h1
    rw [map_add, cRe_I_smul, cRe_baseChange, cIm_baseChange, map_zero] at h2
    rw [map_add, cIm_I_smul, cRe_baseChange, cIm_baseChange, map_zero] at h3
    exact ⟨by rwa [← sub_eq_add_neg, sub_eq_zero] at h2, eq_neg_of_add_eq_zero_left h3⟩
  have hX0 : ∀ u ∈ U, (X (cRe u) = 0 ∧ X (cIm u) = 0) ∧ Y (cRe u) = 0 ∧ Y (cIm u) = 0 :=
    fun u hu => by
      obtain ⟨h1, h2⟩ := key u hu
      obtain ⟨h3, h4⟩ := key _ (hU _ (baseChange_mem hX) u hu)
      rw [cRe_baseChange, cIm_baseChange] at h3 h4
      have h5 : B (X (cRe u)) (X (cRe u)) = -B (X (cIm u)) (X (cIm u)) := by
        rw [hso X hX, h3, ← hso Y hY]
        have h6 : Y (cRe u) = -X (cIm u) := by rw [h2, neg_neg]
        rw [h6, map_neg, LinearMap.neg_apply]
      have h6 := hnn (X (cRe u))
      have h7 := hnn (X (cIm u))
      have h8 : X (cRe u) = 0 := hz _ (by linarith)
      have h9 : X (cIm u) = 0 := hz _ (by linarith)
      exact ⟨⟨h8, h9⟩, by rw [← neg_eq_zero, ← h2, h9], by rw [← h1, h8]⟩
  have hall : ∀ v : V, X v = 0 ∧ Y v = 0 := fun v => by
    have h1 : (1 : ℂ) ⊗ₜ[ℝ] v ∈ U ⊔ conjSub U := htop ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h1
    have h2 : v = cRe a + cRe (cConj b) := by
      rw [cRe_conj, ← map_add, hab, cRe_tmul, Complex.one_re, one_smul]
    have h3 := hX0 a ha
    have h4 := hX0 _ (mem_conjSub.1 hb)
    rw [h2]
    exact ⟨by rw [map_add, h3.1.1, h4.1.1, add_zero], by rw [map_add, h3.2.1, h4.2.1, add_zero]⟩
  exact ⟨LinearMap.ext fun v => (hall v).1, LinearMap.ext fun v => (hall v).2⟩

/-- Remark 11.1, "with `dim 𝔥 = 52` it persists over `ℂ`": let `V` be a real space of dimension 26
with a positive definite form `B`, and let `𝔥` be a Lie algebra of `B`-skew operators of dimension
52 that acts irreducibly on `V`. Then `𝔥 ⊗ ℂ` acts irreducibly on `V ⊗ ℂ`. -/
theorem complexify_actsIrr (hV : finrank ℝ V = 26) {B : LinearMap.BilinForm ℝ V}
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) (h : LieSubalgebra ℝ (Module.End ℝ V))
    (hso : h ≤ skewAdjointLieSubalgebra B) (hd : finrank ℝ h = 52) (hirr : ActsIrr h) :
    ActsIrr (complexify h) := by
  intro U hU
  by_contra! hne
  obtain ⟨h0, h1⟩ := hne
  have h13 := finrank_of_stable hV hirr hU h0 h1
  have htop := (isCompl_conjSub hirr hU h0 h1).2
  have hso' : ∀ X ∈ h, ∀ x y, B (X x) y = -B x (X y) := fun X hX x y => by
    have h1 := (LinearMap.mem_skewAdjointSubmodule X).1 (hso hX) x y
    rwa [Pi.neg_apply, map_neg] at h1
  let r : complexify h →ₗ⁅ℂ⁆ Module.End ℂ U :=
    { toFun := fun Z => (Z : Module.End ℂ (ℂ ⊗[ℝ] V)).restrict fun u hu => hU Z Z.2 u hu
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := rfl }
  have hr : ∀ Z u, ((r Z u : U) : ℂ ⊗[ℝ] V) = (Z : Module.End ℂ (ℂ ⊗[ℝ] V)) u := fun _ _ => rfl
  have hinj : Function.Injective r := by
    rw [← LieHom.ker_eq_bot, LieSubmodule.eq_bot_iff]
    rintro ⟨_, X, hX, Y, hY, rfl⟩ hZ
    rw [LieHom.mem_ker] at hZ
    obtain ⟨h2, h3⟩ := eq_zero_of_restrict hpos hso' hU htop hX hY fun u hu => by
      rw [← hr ⟨_, X, hX, Y, hY, rfl⟩ ⟨u, hu⟩, hZ]; rfl
    have h4 : X.baseChange ℂ + Complex.I • Y.baseChange ℂ = 0 := by rw [h2, h3]; simp
    exact Subtype.ext h4
  have hd' : finrank ℂ r.range = 52 :=
    (LinearMap.finrank_range_of_inj (f := (r : complexify h →ₗ[ℂ] Module.End ℂ U)) hinj).trans
      ((finrank_complexify h).trans hd)
  refine finrank_ne_of_thirteen h13 r.range (fun W hW => ?_) hd'
  have hW' : ∀ Z ∈ complexify h, ∀ u ∈ W.map U.subtype, Z u ∈ W.map U.subtype := by
    rintro Z hZ _ ⟨w, hw, rfl⟩
    exact ⟨r ⟨Z, hZ⟩ w, hW _ ⟨⟨Z, hZ⟩, rfl⟩ w hw, rfl⟩
  by_cases hW0 : W = ⊥
  · exact Or.inl hW0
  refine Or.inr (Submodule.eq_top_of_finrank_eq ?_)
  have h2 : finrank ℂ (W.map U.subtype) = finrank ℂ W := Submodule.finrank_map_subtype_eq U W
  rw [h13, ← h2]
  refine finrank_of_stable hV hirr hW' (fun h3 => hW0 ?_) fun h3 => h1 ?_
  · exact Submodule.map_injective_of_injective U.injective_subtype
      (h3.trans (Submodule.map_bot _).symm)
  · exact eq_top_iff.2 (h3 ▸ Submodule.map_subtype_le U W)

/-! ### Theorem 11.2 over `ℝ` -/

omit [FiniteDimensional ℝ V] in
lemma baseChange_form_re (B : LinearMap.BilinForm ℝ V) (z w : ℂ ⊗[ℝ] V) :
    (LinearMap.BilinForm.baseChange ℂ B z w).re = B (cRe z) (cRe w) - B (cIm z) (cIm w) := by
  conv_lhs => rw [← re_add_im z, ← re_add_im w]
  simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.baseChange_tmul]
  simp [sub_eq_add_neg]

omit [FiniteDimensional ℝ V] in
lemma baseChange_form_im (B : LinearMap.BilinForm ℝ V) (z w : ℂ ⊗[ℝ] V) :
    (LinearMap.BilinForm.baseChange ℂ B z w).im = B (cRe z) (cIm w) + B (cIm z) (cRe w) := by
  conv_lhs => rw [← re_add_im z, ← re_add_im w]
  simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.baseChange_tmul]
  simp [add_comm]

omit [FiniteDimensional ℝ V] in
/-- The complexification of a symmetric form is symmetric. -/
lemma baseChange_symm {B : LinearMap.BilinForm ℝ V} (hs : ∀ x y, B x y = B y x)
    (z w : ℂ ⊗[ℝ] V) : LinearMap.BilinForm.baseChange ℂ B z w =
      LinearMap.BilinForm.baseChange ℂ B w z := by
  apply Complex.ext
  · rw [baseChange_form_re, baseChange_form_re, hs (cRe z), hs (cIm z)]
  · rw [baseChange_form_im, baseChange_form_im, hs (cRe z), hs (cIm z), add_comm]

omit [FiniteDimensional ℝ V] in
/-- The complexification of a positive definite form is nondegenerate. -/
lemma baseChange_nondegenerate {B : LinearMap.BilinForm ℝ V} (hs : ∀ x y, B x y = B y x)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) : (LinearMap.BilinForm.baseChange ℂ B).Nondegenerate := by
  have key : ∀ z, (∀ w, LinearMap.BilinForm.baseChange ℂ B z w = 0) → z = 0 := fun z hz => by
    have hz' : ∀ x, B x x = 0 → x = 0 := fun x hx => by
      by_contra h
      exact (hpos x h).ne' hx
    have h1 := congrArg Complex.re (hz ((1 : ℂ) ⊗ₜ[ℝ] cRe z))
    have h2 := congrArg Complex.im (hz ((1 : ℂ) ⊗ₜ[ℝ] cIm z))
    rw [baseChange_form_re] at h1
    rw [baseChange_form_im] at h2
    simp only [cRe_tmul, cIm_tmul, Complex.one_re, Complex.one_im, one_smul, zero_smul, map_zero,
      sub_zero, zero_add, Complex.zero_re, Complex.zero_im] at h1 h2
    exact ext_re_im (by rw [hz' _ h1, map_zero]) (by rw [hz' _ h2, map_zero])
  exact ⟨key, fun w hw => key w fun z => by rw [baseChange_symm hs]; exact hw z⟩

omit [FiniteDimensional ℝ V] in
/-- The operators in `𝔥 ⊗ ℂ` are skew for the complexification of `B`. -/
lemma complexify_le_so {B : LinearMap.BilinForm ℝ V} {h : LieSubalgebra ℝ (Module.End ℝ V)}
    (hso : h ≤ skewAdjointLieSubalgebra B) :
    complexify h ≤ skewAdjointLieSubalgebra (LinearMap.BilinForm.baseChange ℂ B) := by
  have hso' : ∀ X ∈ h, ∀ x y, B (X x) y = -B x (X y) := fun X hX x y => by
    have h1 := (LinearMap.mem_skewAdjointSubmodule X).1 (hso hX) x y
    rwa [Pi.neg_apply, map_neg] at h1
  have key : ∀ X ∈ h, ∀ z w, LinearMap.BilinForm.baseChange ℂ B (X.baseChange ℂ z) w =
      -LinearMap.BilinForm.baseChange ℂ B z (X.baseChange ℂ w) := fun X hX z w => by
    apply Complex.ext
    · rw [Complex.neg_re, baseChange_form_re, baseChange_form_re, cRe_baseChange, cIm_baseChange,
        cRe_baseChange, cIm_baseChange, hso' X hX, hso' X hX]
      ring
    · rw [Complex.neg_im, baseChange_form_im, baseChange_form_im, cRe_baseChange, cIm_baseChange,
        cRe_baseChange, cIm_baseChange, hso' X hX, hso' X hX]
      ring
  rintro _ ⟨X, hX, Y, hY, rfl⟩
  refine (LinearMap.mem_skewAdjointSubmodule _).2 fun z w => ?_
  rw [Pi.neg_apply, map_neg, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, map_add, map_add, LinearMap.add_apply, map_smul, map_smul,
    LinearMap.smul_apply, key X hX, key Y hY, smul_neg, neg_add]

/-- Remark 11.1 (When irreducibility is needed), the real case. Let `V` be a real space of dimension
26 with a positive definite symmetric form `B`, and let `𝔥` be a Lie algebra of `B`-skew operators
of dimension 52. If `dim (Sym² V*)^𝔥 = 1`, equation (42), then `𝔥` acts irreducibly on `V`, `𝔥 ⊗ ℂ`
acts irreducibly on `V ⊗ ℂ`, and the whole conclusion of Theorem 11.2 holds for `𝔥 ⊗ ℂ` and the
complexification of `B`. -/
theorem real_fiftyTwo (hV : finrank ℝ V = 26) {B : LinearMap.BilinForm ℝ V}
    (hs : ∀ x y, B x y = B y x) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (h : LieSubalgebra ℝ (Module.End ℝ V)) (hso : h ≤ skewAdjointLieSubalgebra B)
    (hd : finrank ℝ h = 52) (h1 : finrank ℝ (invForms2 h) = 1) :
    ActsIrr h ∧ ActsIrr (complexify h) ∧
      FiftyTwoConclusion (baseChange_symm hs) (baseChange_nondegenerate hs hpos)
        (complexify h) := by
  have hB : B ∈ symInvariants (h : Set (Module.End ℝ V)) := ⟨hs, fun X hX x y => by
    have h1 := (LinearMap.mem_skewAdjointSubmodule X).1 (hso hX) x y
    rw [Pi.neg_apply, map_neg] at h1
    rw [h1, neg_add_cancel]⟩
  have he : invForms2 h = symInvariants (h : Set (Module.End ℝ V)) := Submodule.ext fun _ => Iff.rfl
  rw [he] at h1
  have hirr : ActsIrr h := fun U hU => irreducible_of_symInvariants B _ hB hpos h1 U hU
  have hirr' := complexify_actsIrr hV hpos h hso hd hirr
  exact ⟨hirr, hirr', fiftyTwo_plane (by rw [Module.finrank_baseChange, hV]) _ _ _
    (complexify_le_so hso) ((finrank_complexify h).trans hd) hirr'⟩

end Real

end F4Rigidity
