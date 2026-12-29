/-
The standard module in Lemma 11.1 of "Eiconal Algebras in Dimension Twenty-Six": the derivation
algebra of the Albert algebra `H₃(𝕆)` acts irreducibly on the elements of trace zero, and it is a
simple Lie algebra of dimension 52.

Here `𝔣₄` is the Lie algebra `(albertModel k).kerDefect` of operators on the 26-dimensional space
`S = k × k × 𝕆 × 𝕆 × 𝕆` of hermitian matrices of trace zero; it is isomorphic to `Der(J)` by
`EiconalAlgebra.derEquiv`. The proof of irreducibility uses only the derivations `δ_{x,y}`. Let
`v` be the diagonal matrix with the entries `0, 1, -1` and `F(p)` the matrix with the entries `p`
and `p̄` off the diagonal in the rows 2 and 3. For `D = δ_{v,F(p)}` with `n(p) ≠ 0` a polynomial in
`D` is a multiple of the projection onto the span of `v` and `F(p)`, and for orthogonal `p` and `q`
the product of the two projections is a multiple of `x ↦ B(v,x) v`. So an invariant subspace
contains `v` or is orthogonal to `v`, and `v` generates `S`.
-/
import EiconalAlgebra.AlbertModel

namespace F4Rigidity

open EiconalAlgebra EiconalAlgebra.MetricAlgebra
open Module (finrank)

attribute [local instance 100] LieRing.ofAssociativeRing

section Model

variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [CharZero k] (S : SymComp k C)

/-- The operator `δ_{v,F(p)}` with `v = diag(0,1,-1)`. -/
lemma delta_diag (p : C) (y : k × k × C × C × C) :
    (hermModel S).delta (0, 1, 0, 0, 0) (0, 0, p, 0, 0) y =
      (0, S.n p y.2.2.1, -((y.1 + 2 * y.2.1) / 2) • p, -(2⁻¹ : k) • S.P y.2.2.2.2 p,
        (2⁻¹ : k) • S.P p y.2.2.2.1) := by
  obtain ⟨a, b, y1, y2, y3⟩ := y
  rw [delta_apply]
  change hermMul S _ (hermMul S _ _) - hermMul S _ (hermMul S _ _) +
    (3⁻¹ : k) • (hermForm S _ _ • _ - hermForm S _ _ • _) = _
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · simp [hermMul_apply, hermForm_apply]; ring
  · simp [hermMul_apply, hermForm_apply]; ring
  all_goals
    simp only [hermMul_apply, hermForm_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, map_zero, LinearMap.zero_apply, map_smul,
      LinearMap.smul_apply, map_add, map_sub, LinearMap.add_apply, smul_zero, smul_eq_mul]
    module

/-- For `D = δ_{v,F(p)}` the operator `16 D² (D² + n(p)/4)` is a multiple of the projection onto the
span of `v` and `F(p)`. -/
lemma delta_diag_four (p : C) (y : k × k × C × C × C) :
    let D := (hermModel S).delta (0, 1, 0, 0, 0) (0, 0, p, 0, 0)
    D (D (D (D y))) + (S.n p p / 4) • D (D y) =
      (0, 3 / 8 * S.n p p ^ 2 * (y.1 + 2 * y.2.1), (3 / 4 * S.n p p * S.n p y.2.2.1) • p,
        0, 0) := by
  intro D
  have h2 : ∀ y, D (D y) = (0, -((y.1 + 2 * y.2.1) / 2 * S.n p p), -S.n p y.2.2.1 • p,
      -(S.n p p / 4) • y.2.2.2.1, -(S.n p p / 4) • y.2.2.2.2) := fun y => by
    simp only [D, delta_diag, map_smul, LinearMap.smul_apply, S.left, S.right]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · rfl
    · simp only [smul_eq_mul]; ring
    all_goals simp only []; module
  rw [h2, h2]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · simp
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]; ring
  all_goals
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, map_smul, smul_eq_mul]
    module

/-- Three more values of the operators `δ`. -/
lemma delta_second (x : C) : (hermModel S).delta (1, 0, 0, 0, 0) (0, 0, 0, x, 0) (0, 1, 0, 0, 0) =
    (0, 0, 0, -(2⁻¹ : k) • x, 0) := by
  rw [delta_apply]
  change hermMul S _ (hermMul S _ _) - hermMul S _ (hermMul S _ _) +
    (3⁻¹ : k) • (hermForm S _ _ • _ - hermForm S _ _ • _) = _
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · simp [hermMul_apply, hermForm_apply]
  · simp [hermMul_apply, hermForm_apply]
  all_goals
    simp only [hermMul_apply, hermForm_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, map_zero, LinearMap.zero_apply, map_smul,
      LinearMap.smul_apply, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, smul_zero,
      smul_eq_mul]
    module

lemma delta_third (x : C) : (hermModel S).delta (1, 0, 0, 0, 0) (0, 0, 0, 0, x) (0, 1, 0, 0, 0) =
    (0, 0, 0, 0, (4⁻¹ : k) • x) := by
  rw [delta_apply]
  change hermMul S _ (hermMul S _ _) - hermMul S _ (hermMul S _ _) +
    (3⁻¹ : k) • (hermForm S _ _ • _ - hermForm S _ _ • _) = _
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · simp [hermMul_apply, hermForm_apply]
  · simp [hermMul_apply, hermForm_apply]
  all_goals
    simp only [hermMul_apply, hermForm_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, map_zero, LinearMap.zero_apply, map_smul,
      LinearMap.smul_apply, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, smul_zero,
      smul_eq_mul]
    module

lemma delta_back (x : C) : (hermModel S).delta (1, 0, 0, 0, 0) (0, 0, 0, x, 0) (0, 0, 0, x, 0) =
    (S.n x x, 0, 0, 0, 0) := by
  rw [delta_apply]
  change hermMul S _ (hermMul S _ _) - hermMul S _ (hermMul S _ _) +
    (3⁻¹ : k) • (hermForm S _ _ • _ - hermForm S _ _ • _) = _
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · simp [hermMul_apply, hermForm_apply]; ring
  · simp [hermMul_apply, hermForm_apply]; ring
  all_goals
    simp only [hermMul_apply, hermForm_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, map_zero, LinearMap.zero_apply, map_smul,
      LinearMap.smul_apply, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, smul_zero,
      smul_eq_mul]
    module

variable {S}

/-- An invariant subspace that contains `v = diag(0,1,-1)` is the whole space. -/
lemma eq_top_of_mem (hn : S.n.Nondegenerate) {p : C} (hp : S.n p p ≠ 0)
    {W : Submodule k (k × k × C × C × C)}
    (hW : ∀ X ∈ (hermModel S).kerDefect, ∀ u ∈ W, X u ∈ W)
    (hv : ((0, 1, 0, 0, 0) : k × k × C × C × C) ∈ W) : W = ⊤ := by
  have hB := hermModel_nondegenerate S hn
  have hd : ∀ x y, ∀ w ∈ W, (hermModel S).delta x y w ∈ W :=
    fun x y w hw => hW _ (delta_mem_kerDefect hB x y) w hw
  have h1 : ∀ x : C, ((0, 0, x, 0, 0) : k × k × C × C × C) ∈ W := fun x => by
    have h := hd (0, 1, 0, 0, 0) (0, 0, -x, 0, 0) _ hv
    rw [delta_diag] at h
    convert! h using 1
    simp
  have h2 : ∀ x : C, ((0, 0, 0, x, 0) : k × k × C × C × C) ∈ W := fun x => by
    have h := hd (1, 0, 0, 0, 0) (0, 0, 0, -(2 : k) • x, 0) _ hv
    rw [delta_second] at h
    convert! h using 1
    simp [smul_smul]
  have h3 : ∀ x : C, ((0, 0, 0, 0, x) : k × k × C × C × C) ∈ W := fun x => by
    have h := hd (1, 0, 0, 0, 0) (0, 0, 0, 0, (4 : k) • x) _ hv
    rw [delta_third] at h
    convert! h using 1
    simp [smul_smul]
  have h4 : ((1, 0, 0, 0, 0) : k × k × C × C × C) ∈ W := by
    have h := hd (1, 0, 0, 0, 0) (0, 0, 0, p, 0) _ (h2 p)
    rw [delta_back] at h
    convert! W.smul_mem (S.n p p)⁻¹ h using 1
    simp [inv_mul_cancel₀ hp]
  rw [eq_top_iff]
  rintro ⟨a, b, x, y, z⟩ -
  convert! W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.smul_mem a h4) (W.smul_mem b hv))
    (h1 x)) (h2 y)) (h3 z) using 1
  simp

/-- The derivation algebra of the hermitian model acts irreducibly, if the norm of the composition
is nondegenerate and there are orthogonal elements of nonzero norm. -/
theorem hermModel_irreducible (hn : S.n.Nondegenerate) {p q : C} (hp : S.n p p ≠ 0)
    (hq : S.n q q ≠ 0) (hpq : S.n q p = 0) (U : Submodule k (k × k × C × C × C))
    (hU : ∀ X ∈ (hermModel S).kerDefect, ∀ u ∈ U, X u ∈ U) : U = ⊥ ∨ U = ⊤ := by
  have hB := hermModel_nondegenerate S hn
  have hd : ∀ x y, ∀ w ∈ U, (hermModel S).delta x y w ∈ U :=
    fun x y w hw => hU _ (delta_mem_kerDefect hB x y) w hw
  by_cases hv : ∀ u ∈ U, u.1 + 2 * u.2.1 = 0
  · -- the orthogonal space of `U` contains `v`
    left
    let W : Submodule k (k × k × C × C × C) :=
      { carrier := {x | ∀ u ∈ U, (hermModel S).B x u = 0}
        add_mem' := fun hx hy u hu => by
          rw [map_add, LinearMap.add_apply, hx u hu, hy u hu, add_zero]
        zero_mem' := fun u _ => by rw [map_zero, LinearMap.zero_apply]
        smul_mem' := fun a x hx u hu => by
          rw [map_smul, LinearMap.smul_apply, hx u hu, smul_zero] }
    have hW : W = ⊤ := eq_top_of_mem hn hp
      (fun X hX x hx u hu => by
        rw [mem_so.1 (mem_kerDefect.1 hX).1, hx _ (hU X hX u hu), neg_zero])
      (fun u hu => by
        have h := hv u hu
        change hermForm S _ _ = 0
        rw [hermForm_apply]
        simp only [map_zero, LinearMap.zero_apply]
        linear_combination h)
    rw [eq_bot_iff]
    intro u hu
    exact (Submodule.mem_bot k).2 (hB.2 u fun x => by
      have hx : x ∈ W := by rw [hW]; trivial
      exact hx u hu)
  · right
    push Not at hv
    obtain ⟨u, hu, hu0⟩ := hv
    refine eq_top_of_mem hn hp hU ?_
    have hf : ∀ r, ∀ w ∈ U, ((0, 3 / 8 * S.n r r ^ 2 * (w.1 + 2 * w.2.1),
        (3 / 4 * S.n r r * S.n r w.2.2.1) • r, 0, 0) : k × k × C × C × C) ∈ U := fun r w hw => by
      have h := delta_diag_four S r w
      simp only at h
      rw [← h]
      have hD := hd (0, 1, 0, 0, 0) (0, 0, r, 0, 0)
      exact U.add_mem (hD _ (hD _ (hD _ (hD _ hw)))) (U.smul_mem _ (hD _ (hD _ hw)))
    have h1 := hf q _ (hf p u hu)
    simp only [map_smul, hpq, smul_zero, mul_zero, zero_smul, zero_add] at h1
    set c : k := 3 / 8 * S.n q q ^ 2 * (2 * (3 / 8 * S.n p p ^ 2 * (u.1 + 2 * u.2.1))) with hc
    have h38 : (3 / 8 : k) ≠ 0 := by norm_num
    have hc0 : c ≠ 0 := mul_ne_zero (mul_ne_zero h38 (pow_ne_zero 2 hq))
      (mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero h38 (pow_ne_zero 2 hp)) hu0))
    convert! U.smul_mem c⁻¹ h1 using 1
    simp [inv_mul_cancel₀ hc0]

end Model

variable {k : Type*} [Field k] [CharZero k]

variable (k) in
/-- `Der(H₃(𝕆))` acts irreducibly on the elements of trace zero, over every field of characteristic
zero. -/
theorem albertModel_irreducible (U : Submodule k (k × k × Oct k × Oct k × Oct k))
    (hU : ∀ X ∈ (albertModel k).kerDefect, ∀ u ∈ U, X u ∈ U) : U = ⊥ ∨ U = ⊤ := by
  let p : Oct k := ((1, 0) : Quaternion k × Quaternion k)
  let q : Oct k := ((0, 1) : Quaternion k × Quaternion k)
  have h1 : (compEight k).n p p = 1 := by
    change Oct.form k p p = 1
    rw [Oct.form_apply, quatForm_apply, quatForm_apply]
    simp [p]
  have h2 : (compEight k).n q q = 1 := by
    change Oct.form k q q = 1
    rw [Oct.form_apply, quatForm_apply, quatForm_apply]
    simp [q]
  have h3 : (compEight k).n q p = 0 := by
    change Oct.form k q p = 0
    rw [Oct.form_apply, quatForm_apply, quatForm_apply]
    simp [p, q]
  exact hermModel_irreducible Oct.form_nondegenerate (by rw [h1]; exact one_ne_zero)
    (by rw [h2]; exact one_ne_zero) h3 U hU

/-- `dim Der(H₃(𝕆)) = 52`. -/
theorem finrank_albertModel_kerDefect : finrank k (albertModel k).kerDefect = 52 := by
  rw [← finrank_Der (albertModel_nondegenerate k) (by rw [finrank_albertModel]; norm_num)]
  exact (finrank_Der_hermModel (compEight k) Oct.form_nondegenerate).2.2.2 (Oct.finrank_eq k)

end F4Rigidity
