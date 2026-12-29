/-
Section 13 of "Eiconal Algebras in Dimension Twenty-Six": the norm of the Albert algebra `H₃(𝕆)` as
an example for the hypotheses of Theorem 13.1.

`e6 k` is the stabilizer of the norm of `H₃(𝕆)`. It has dimension 78 and acts irreducibly on the
algebra (`e6_irr`), and it is a simple Lie algebra (`e6_isSimple`). As a module for
`f4 = Der(H₃(𝕆))` it is the sum of `f4` and the space `V` of the elements of trace zero, by the map
`X ↦ X e`. An ideal `I ≠ 0` is not contained in `f4`, so its image in `V` is `V`. If `I` contains
`f4`, then it is everything. Otherwise it meets `f4` in zero and has dimension 26, and the
complementary ideal has dimension 52 and meets `f4` in dimension 26, which is not possible because
`f4` is simple.
-/
import BareCubic.Transport

namespace BareCubic

open Module EiconalAlgebra F4Rigidity LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The stabilizer of the norm of `J = ke ⊕ V` -/

section General

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {E : EiconalAlgebra k V}

omit [FiniteDimensional k V] in
lemma mulV_mem_stab (x : V) : mulV E x ∈ cubicStab E.cubicNorm.n :=
  mem_normStab_iff.1 (mulV_mem E x)

/-- The inclusion of `ker D_c`, that is, of the derivations of `J`, in the stabilizer of the
norm. -/
noncomputable def derIncl (hB : E.B.Nondegenerate) (h2 : 2 ≤ finrank k V) :
    E.kerDefect →ₗ⁅k⁆ cubicStab E.cubicNorm.n :=
  { toFun := fun A => ⟨J.ofV E ∘ₗ (A : Module.End k V) ∘ₗ J.imL E,
      mem_normStab_iff.1 (der_mem hB h2 (extend_mem_Der hB A.2))⟩
    map_add' := fun _ _ => Subtype.ext (LinearMap.ext fun _ => map_add (J.ofV E) _ _)
    map_smul' := fun a _ => Subtype.ext (LinearMap.ext fun _ => map_smul (J.ofV E) a _)
    map_lie' := fun {_ _} => Subtype.ext (LinearMap.ext fun _ => map_sub (J.ofV E) _ _) }

variable (hB : E.B.Nondegenerate) (h2 : 2 ≤ finrank k V)

lemma derIncl_apply (A : E.kerDefect) (z : E.J) :
    (derIncl hB h2 A : Module.End k E.J) z = J.ofV E ((A : Module.End k V) z.im) := rfl

omit [FiniteDimensional k V] in
/-- The value at the unit has trace zero. -/
lemma stab_one {X : Module.End k E.J} (hX : X ∈ cubicStab E.cubicNorm.n) :
    X 1 = J.ofV E (X 1).im := by
  have h := mem_normStab.1 (mem_normStab_iff.2 hX) 1
  have h3 := three_ne (k := k)
  exact J.ext (by simpa [EiconalAlgebra.sharp, h3] using h) rfl

/-- An element of the stabilizer that kills the unit is a derivation. -/
lemma exists_derIncl {X : cubicStab E.cubicNorm.n} (h : (X : Module.End k E.J) 1 = 0) :
    ∃ A, derIncl hB h2 A = X := by
  have hX := mem_Der_of_mem_normStab hB (mem_normStab_iff.2 X.2) h
  refine ⟨derEquiv hB h2 ⟨X, hX⟩, Subtype.ext (LinearMap.ext fun z => ?_)⟩
  rw [derIncl_apply, ← derEquiv_apply]
  exact (J.der_apply hX z).symm

include hB h2 in
/-- If the derivations of `J` act irreducibly on `V`, then the stabilizer of the norm acts
irreducibly on `J`. -/
theorem stab_irr (hirr : ActsIrr E.kerDefect) : ActsIrr (cubicStab E.cubicNorm.n) := by
  intro U hU
  have hf : ∀ (A : E.kerDefect), ∀ u ∈ U, J.ofV E ((A : Module.End k V) u.im) ∈ U :=
    fun A u hu => hU _ (derIncl hB h2 A).2 u hu
  have hm : ∀ (x : V), ∀ u ∈ U, J.ofV E x * u ∈ U := fun x u hu => hU _ (mulV_mem_stab x) u hu
  have h1 : (1 : E.J) ∈ U → U = ⊤ := fun h => by
    refine eq_top_iff.2 fun z _ => ?_
    have h3 : z = z.re • (1 : E.J) + J.ofV E z.im * 1 := by
      rw [mul_one]
      ext <;> simp
    rw [h3]
    exact U.add_mem (U.smul_mem _ h) (hm _ _ h)
  rcases hirr (U.comap (J.ofV E)) fun A hA x hx => hf ⟨A, hA⟩ _ hx with h | h
  · refine or_iff_not_imp_left.2 fun h0 => h1 ?_
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 h0
    -- the component of `u` in `V` is killed by all derivations, so it is zero
    have h4 : ∀ A ∈ E.kerDefect, A u.im = 0 := fun A hA => by
      have h3 : A u.im ∈ U.comap (J.ofV E) := hf ⟨A, hA⟩ u hu
      rwa [h] at h3
    have h3 : u.im = 0 := by
      rcases hirr (k ∙ u.im) fun A hA x hx => by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
        rw [map_smul, h4 A hA, smul_zero]
        exact Submodule.zero_mem _ with h5 | h5
      · exact Submodule.span_singleton_eq_bot.1 h5
      · by_contra h6
        have h7 := finrank_span_singleton (K := k) h6
        rw [h5, finrank_top] at h7
        omega
    have h4 : u = u.re • (1 : E.J) := by
      ext
      · simp
      · simp [h3]
    have h5 : u.re ≠ 0 := fun h5 => hu0 (by rw [h4, h5, zero_smul])
    rw [h4] at hu
    exact (U.smul_mem_iff h5).1 hu
  · right
    refine h1 ?_
    have h3 : ∀ x, J.ofV E x ∈ U := fun x => by
      have : x ∈ U.comap (J.ofV E) := by rw [h]; trivial
      exact this
    have hV : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
    obtain ⟨x, hx⟩ : ∃ x, E.B x x ≠ 0 := by
      by_contra! h5
      obtain ⟨x, hx⟩ := exists_ne (0 : V)
      refine hx (hB.1 x fun y => ?_)
      have h4 := h5 (x + y)
      simp only [map_add, LinearMap.add_apply, h5, zero_add, add_zero] at h4
      rw [E.symm y x] at h4
      have h6 : (2 : k) * E.B x y = 0 := by linear_combination h4
      exact (mul_eq_zero.1 h6).resolve_left two_ne_zero
    have h5 := U.sub_mem (hm x _ (h3 x)) (h3 (E.mul x x))
    have h4 : J.ofV E x * J.ofV E x - J.ofV E (E.mul x x) =
        (3⁻¹ * E.B x x) • (1 : E.J) := by
      ext <;> simp
    rw [h4] at h5
    exact (U.smul_mem_iff (mul_ne_zero (inv_ne_zero three_ne) hx)).1 h5

/-- The bracket of a derivation and an element of the stabilizer. -/
lemma lie_derIncl (A : E.kerDefect) (X : cubicStab E.cubicNorm.n) :
    ((⁅derIncl hB h2 A, X⁆ : cubicStab E.cubicNorm.n) : Module.End k E.J) 1 =
      J.ofV E ((A : Module.End k V) ((X : Module.End k E.J) 1).im) := by
  change (derIncl hB h2 A : Module.End k E.J) ((X : Module.End k E.J) 1) -
    (X : Module.End k E.J) ((derIncl hB h2 A : Module.End k E.J) 1) = _
  rw [derIncl_apply, derIncl_apply, J.one_im, map_zero, map_zero, map_zero, sub_zero]

include hB h2 in
/-- Let the derivations act irreducibly on `V`. For an ideal `I ≠ 0` of the stabilizer the image of
`X ↦ X e` is `V`. -/
lemma ideal_image (hirr : ActsIrr E.kerDefect) (I : LieIdeal k (cubicStab E.cubicNorm.n))
    (hI : I ≠ ⊥) (x : V) : ∃ X ∈ I, (X : Module.End k E.J) 1 = J.ofV E x := by
  let U : Submodule k V :=
    { carrier := {x | ∃ X ∈ I, (X : Module.End k E.J) 1 = J.ofV E x}
      add_mem' := by
        rintro x y ⟨X, hX, hx⟩ ⟨Y, hY, hy⟩
        refine ⟨X + Y, I.add_mem hX hY, ?_⟩
        rw [map_add, ← hx, ← hy]
        rfl
      zero_mem' := ⟨0, I.zero_mem, by rw [map_zero]; rfl⟩
      smul_mem' := by
        rintro a x ⟨X, hX, hx⟩
        refine ⟨a • X, I.smul_mem a hX, ?_⟩
        rw [map_smul, ← hx]
        rfl }
  have h1 : U = ⊤ := by
    refine (hirr U ?_).resolve_left fun h => hI ?_
    · rintro A hA x ⟨X, hX, hx⟩
      refine ⟨⁅derIncl hB h2 ⟨A, hA⟩, X⁆, lie_mem_right k _ I _ _ hX, ?_⟩
      rw [lie_derIncl, hx, J.ofV_im]
    · have h3 : ∀ X ∈ I, (X : Module.End k E.J) 1 = 0 := fun X hX => by
        have h4 : ((X : Module.End k E.J) 1).im ∈ U := ⟨X, hX, stab_one X.2⟩
        rw [h, Submodule.mem_bot] at h4
        rw [stab_one X.2, h4, map_zero]
      rw [LieSubmodule.eq_bot_iff]
      intro X hX
      obtain ⟨A, rfl⟩ := exists_derIncl hB h2 (h3 X hX)
      have h4 : A = 0 := Subtype.ext (LinearMap.ext fun x => J.ofV_injective (by
        have h5 : ⁅derIncl hB h2 A, (⟨_, mulV_mem_stab x⟩ : cubicStab E.cubicNorm.n)⁆ ∈ I := by
          rw [← lie_skew]
          exact I.neg_mem (lie_mem_right k _ I _ _ hX)
        have h6 := h3 _ h5
        rw [lie_derIncl] at h6
        change J.ofV E ((A : Module.End k V) (mulV E x 1).im) = 0 at h6
        rw [mulV_apply, mul_one, J.ofV_im] at h6
        exact h6.trans (map_zero _).symm))
      rw [h4, map_zero]
  have h3 : x ∈ U := by rw [h1]; trivial
  exact h3

include hB h2 in
/-- If moreover the Lie algebra of the derivations is simple, then an ideal of the stabilizer that
is not zero has dimension `dim V` or is everything. -/
lemma ideal_finrank (hirr : ActsIrr E.kerDefect) (hs : IsSimple k E.kerDefect)
    (I : LieIdeal k (cubicStab E.cubicNorm.n)) (hI : I ≠ ⊥) :
    I = ⊤ ∨ finrank k I = finrank k V := by
  rcases IsSimple.eq_bot_or_eq_top (I.comap (derIncl hB h2)) with h | h
  · right
    let π : I →ₗ[k] V :=
      { toFun := fun X => (((X : cubicStab E.cubicNorm.n) : Module.End k E.J) 1).im
        map_add' := fun X Y => rfl
        map_smul' := fun a X => rfl }
    have h1 : Function.Surjective π := fun x => by
      obtain ⟨X, hX, hx⟩ := ideal_image hB h2 hirr I hI x
      exact ⟨⟨X, hX⟩, congrArg J.im hx⟩
    have h3 : Function.Injective π := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨X, hX⟩ hx
      have h3 : (X : Module.End k E.J) 1 = 0 := by
        rw [stab_one X.2]
        exact (congrArg _ hx).trans (map_zero _)
      obtain ⟨A, rfl⟩ := exists_derIncl hB h2 h3
      have h4 : A ∈ I.comap (derIncl hB h2) := LieIdeal.mem_comap.2 hX
      rw [h, LieSubmodule.mem_bot] at h4
      exact Subtype.ext (by change derIncl hB h2 A = 0; rw [h4, map_zero])
    exact (LinearEquiv.ofBijective π ⟨h3, h1⟩).finrank_eq
  · left
    refine eq_top_iff.2 fun X _ => ?_
    obtain ⟨Y, hY, hy⟩ := ideal_image hB h2 hirr I hI ((X : Module.End k E.J) 1).im
    have h1 : ((X - Y : cubicStab E.cubicNorm.n) : Module.End k E.J) 1 = 0 := by
      change (X : Module.End k E.J) 1 - (Y : Module.End k E.J) 1 = 0
      rw [hy, ← stab_one X.2, sub_self]
    obtain ⟨A, hA⟩ := exists_derIncl hB h2 h1
    have h3 : A ∈ I.comap (derIncl hB h2) := by rw [h]; trivial
    have h4 : X - Y ∈ I := hA ▸ LieIdeal.mem_comap.1 h3
    have h5 := I.add_mem h4 hY
    rwa [sub_add_cancel] at h5

omit [FiniteDimensional k V] in
/-- The trilinear form of the norm is not zero, because `N(e) = 1`. -/
lemma cubicNorm_n_ne_zero : E.cubicNorm.n ≠ 0 := fun h => by
  have h1 := E.cubicNorm.norm_e
  rw [CubicData.norm, h] at h1
  exact zero_ne_one h1

include hB in
/-- Let `dim V = 26` and let the derivations be a simple Lie algebra of dimension 52 that acts
irreducibly on `V`. Then the stabilizer of the norm is a simple Lie algebra. -/
theorem stab_isSimple [IsAlgClosed k] (hn : finrank k V = 26) (hirr : ActsIrr E.kerDefect)
    (hs : IsSimple k E.kerDefect) (hd : finrank k (cubicStab E.cubicNorm.n) = 78) :
    IsSimple k (cubicStab E.cubicNorm.n) := by
  have h2 : 2 ≤ finrank k V := by omega
  have : IsKilling k (cubicStab E.cubicNorm.n) :=
    isKilling_of_irr _ (stab_irr hB h2 hirr) fun _ ha =>
      scalar_eq_zero_of_mem cubicNorm_n_ne_zero ha
  have : Nontrivial (cubicStab E.cubicNorm.n) :=
    Module.nontrivial_of_finrank_pos (R := k) (by omega)
  refine isSimple_of_isAtom_top ⟨top_ne_bot, fun I hI => ?_⟩
  by_contra h0
  have h1 := I.isCompl_killingCompl
  have h4 := (ideal_finrank hB h2 hirr hs I h0).resolve_left hI.ne
  have h3 := finrank_add_of_isCompl h1
  rw [h4, hd] at h3
  have h5 : I.killingCompl ≠ ⊥ := fun h => by
    rw [h] at h3
    have h5 : finrank k (⊥ : LieIdeal k (cubicStab E.cubicNorm.n)) = 0 := finrank_bot k _
    omega
  rcases ideal_finrank hB h2 hirr hs _ h5 with h6 | h6
  · rw [h6] at h3
    have h7 : finrank k (⊤ : LieIdeal k (cubicStab E.cubicNorm.n)) = 78 :=
      (finrank_top k _).trans hd
    omega
  · omega

end General

/-! ### The norm of `H₃(𝕆)` -/

variable (k : Type*) [Field k] [CharZero k]

/-- The stabilizer of the norm of `H₃(𝕆)` in `𝔤𝔩₂₇`. For algebraically closed `k` it is a simple Lie
algebra of type `E₆`, see `isTypeE6_e6`. -/
abbrev e6 : LieSubalgebra k (Module.End k (albertModel k).J) :=
  cubicStab (albertModel k).cubicNorm.n

theorem finrank_e6 : finrank k (e6 k) = 78 := by
  rw [finrank_cubicStab_eq]
  exact (basepoint (albertModel_nondegenerate k) (finrank_albertModel k)
    (albert_branch_occurs k).2.2.1).1

lemma finrank_model : finrank k (albertModel k).J = 27 := by
  rw [J.finrank_eq, finrank_albertModel]

/-- `e6 k` acts irreducibly on `H₃(𝕆)`. -/
theorem e6_irr : ActsIrr (e6 k) :=
  stab_irr (albertModel_nondegenerate k) (by rw [finrank_albertModel]; norm_num) f4_irr

/-- `e6 k` is a simple Lie algebra. -/
theorem e6_isSimple [IsAlgClosed k] : IsSimple k (e6 k) :=
  stab_isSimple (albertModel_nondegenerate k) (finrank_albertModel k) f4_irr
    (isTypeF4_f4 (k := k)).choose (finrank_e6 k)

end BareCubic
