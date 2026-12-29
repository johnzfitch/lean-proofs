/-
"Eiconal Algebras in Dimension Twenty-Six", Corollaries 11.3 to 11.8: the ways to give the Lie
algebra `𝔥` of Theorem 11.2.

`Λ²V` is the Lie algebra `𝔰𝔬(V, B)` of the `B`-skew operators, as in the library `EiconalAlgebra`,
where the parts of the corollaries that are linear algebra are proved. In Corollaries 11.3 to 11.6
the data give a subspace `W` of `𝔰𝔬(V, B)` that is closed under the bracket, and `ofClosed` is the
Lie algebra of operators with the elements of `W`. The conclusion is `FiftyTwoConclusion`, the whole
conclusion of Theorem 11.2.
-/
import EiconalAlgebra.Dichotomy
import EiconalAlgebra.Projection
import EiconalAlgebra.Projectors
import F4Rigidity.FiftyTwo

namespace F4Rigidity

open Module LieAlgebra EiconalAlgebra EiconalAlgebra.MetricAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A subspace of `𝔰𝔬(V, B)` that is closed under the bracket, as a Lie algebra of operators. -/
def ofClosed {B : LinearMap.BilinForm k V} (W : Submodule k (skewAdjointLieSubalgebra B))
    (hW : ∀ X ∈ W, ∀ Y ∈ W, ⁅X, Y⁆ ∈ W) : LieSubalgebra k (Module.End k V) :=
  { W.map (skewAdjointLieSubalgebra B).toSubmodule.subtype with
    lie_mem' := by
      rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
      let X' : skewAdjointLieSubalgebra B := ⟨X.1, X.2⟩
      let Y' : skewAdjointLieSubalgebra B := ⟨Y.1, Y.2⟩
      exact ⟨⁅X', Y'⁆, hW X' hX Y' hY, rfl⟩ }

lemma mem_ofClosed {B : LinearMap.BilinForm k V} {W : Submodule k (skewAdjointLieSubalgebra B)}
    {hW : ∀ X ∈ W, ∀ Y ∈ W, ⁅X, Y⁆ ∈ W} {X : Module.End k V} :
    X ∈ ofClosed W hW ↔ ∃ Y ∈ W, (Y : Module.End k V) = X := Iff.rfl

lemma ofClosed_le {B : LinearMap.BilinForm k V} (W : Submodule k (skewAdjointLieSubalgebra B))
    (hW : ∀ X ∈ W, ∀ Y ∈ W, ⁅X, Y⁆ ∈ W) : ofClosed W hW ≤ skewAdjointLieSubalgebra B := by
  rintro _ ⟨X, -, rfl⟩
  exact X.2

lemma finrank_ofClosed {B : LinearMap.BilinForm k V}
    (W : Submodule k (skewAdjointLieSubalgebra B)) (hW : ∀ X ∈ W, ∀ Y ∈ W, ⁅X, Y⁆ ∈ W) :
    finrank k (ofClosed W hW) = finrank k W :=
  Submodule.finrank_map_subtype_eq (skewAdjointLieSubalgebra B).toSubmodule W

/-- The quadratic space `(V, B)` with the zero product. It is used to apply the lemmas of
`EiconalAlgebra` on `𝔰𝔬(V, B)`, which are stated for a form with a product. -/
def quad (B : LinearMap.BilinForm k V) (hs : ∀ x y, B x y = B y x) : MetricAlgebra k V where
  B := B
  mul := 0
  symm := hs
  comm _ _ := rfl
  assoc_form x y z := by simp

variable [CharZero k] [IsAlgClosed k] [FiniteDimensional k V] (hV : finrank k V = 26)
  {B : LinearMap.BilinForm k V} (hs : ∀ x y, B x y = B y x) (hB : B.Nondegenerate)

include hV

/-- Corollary 11.3 (Projector). Let `P` be a linear map of `𝔰𝔬(V, B) = Λ²V` with `P² = P` and rank
52. Its image is closed under the bracket if and only if `(1 - P)[P X, P Y] = 0` for all `X` and
`Y`, equation (41). If this holds and the image acts irreducibly on `V`, then Theorem 11.2 applies
to the image: `P` constructs an Albert algebra. No self-adjointness of `P` is assumed. -/
theorem projector (P : Module.End k (skewAdjointLieSubalgebra B)) (hP : P * P = P)
    (hr : finrank k (LinearMap.range P) = 52) :
    ((∀ X ∈ LinearMap.range P, ∀ Y ∈ LinearMap.range P, ⁅X, Y⁆ ∈ LinearMap.range P) ↔
      ∀ X Y, (1 - P) ⁅P X, P Y⁆ = 0) ∧
    ∀ hc : ∀ X ∈ LinearMap.range P, ∀ Y ∈ LinearMap.range P, ⁅X, Y⁆ ∈ LinearMap.range P,
      ActsIrr (ofClosed (LinearMap.range P) hc) →
        FiftyTwoConclusion hs hB (ofClosed (LinearMap.range P) hc) :=
  ⟨bracket_closed_iff (A := quad B hs) P hP, fun hc hirr =>
    fiftyTwo_plane hV hs hB _ (ofClosed_le _ hc) ((finrank_ofClosed _ hc).trans hr) hirr⟩

/-- Corollary 11.4 (Embedded 273). Let `W` be a subspace of `𝔰𝔬(V, B) = Λ²V` of dimension 273. Its
orthogonal complement for the form (20), `⟨X, Y⟩ = -½ Tr(X Y)`, has dimension 52, whether or not `W`
is nondegenerate. If the complement is closed under the bracket and acts irreducibly on `V`, then
`W` constructs an Albert algebra. -/
theorem embedded (W : Submodule k (skewAdjointLieSubalgebra B)) (hW : finrank k W = 273) :
    finrank k ((quad B hs).pair.orthogonal W) = 52 ∧
    ∀ hc : ∀ X ∈ (quad B hs).pair.orthogonal W, ∀ Y ∈ (quad B hs).pair.orthogonal W,
        ⁅X, Y⁆ ∈ (quad B hs).pair.orthogonal W,
      ActsIrr (ofClosed (B := B) ((quad B hs).pair.orthogonal W) hc) →
        FiftyTwoConclusion hs hB (ofClosed (B := B) ((quad B hs).pair.orthogonal W) hc) := by
  have h1 := finrank_orthogonal_273 (A := quad B hs) hB hV W hW
  exact ⟨h1, fun hc hirr => fiftyTwo_plane hV hs hB _ (ofClosed_le (B := B) _ hc)
    ((finrank_ofClosed (B := B) _ hc).trans h1) hirr⟩

/-- Corollary 11.5 (Two-level operator). Let `K` be a linear map of `𝔰𝔬(V, B) = Λ²V` with
`(K - α)(K - β) = 0` and `α ≠ β`, such that the `α`-eigenspace has dimension 52, is closed under the
bracket and acts irreducibly on `V`. Then `P = (K - β)/(α - β)` is a projector of rank 52 whose
image is the `α`-eigenspace, and `K` constructs an Albert algebra. The paper also assumes that `K`
is self-adjoint, which is not needed. -/
theorem two_level (K : Module.End k (skewAdjointLieSubalgebra B)) {α β : k} (hαβ : α ≠ β)
    (hK : (K - α • (1 : Module.End k (skewAdjointLieSubalgebra B))) *
      (K - β • (1 : Module.End k (skewAdjointLieSubalgebra B))) = 0)
    (hd : finrank k (Module.End.eigenspace K α) = 52)
    (hc : ∀ X ∈ Module.End.eigenspace K α, ∀ Y ∈ Module.End.eigenspace K α,
      ⁅X, Y⁆ ∈ Module.End.eigenspace K α)
    (hirr : ActsIrr (ofClosed (Module.End.eigenspace K α) hc)) :
    (∃ P : Module.End k (skewAdjointLieSubalgebra B),
      P = (α - β)⁻¹ • (K - β • (1 : Module.End k (skewAdjointLieSubalgebra B))) ∧ P * P = P ∧
      LinearMap.range P = Module.End.eigenspace K α ∧ finrank k (LinearMap.range P) = 52) ∧
    FiftyTwoConclusion hs hB (ofClosed (Module.End.eigenspace K α) hc) := by
  obtain ⟨h1, h2⟩ := two_level_projector K hαβ hK
  exact ⟨⟨_, rfl, h1, h2, by rw [h2, hd]⟩,
    fiftyTwo_plane hV hs hB _ (ofClosed_le _ hc) ((finrank_ofClosed _ hc).trans hd) hirr⟩

/-- Corollary 11.6 (Curvature), for an arbitrary `R`. Let `R` be a linear map of `𝔰𝔬(V, B) = Λ²V`
with `R² = κ R`, `κ ≠ 0` and rank 52 whose image is closed under the bracket and acts irreducibly on
`V`. Then `P = κ⁻¹ R` is a projector of rank 52 with the image of `R`, and it constructs an Albert
algebra. The paper also assumes that `R` is self-adjoint and an algebraic curvature operator, which
is not needed. The last sentence of the corollary, on the curvature of an eiconal product, is
`curvature_of_eiconal`. -/
theorem curvature (R : Module.End k (skewAdjointLieSubalgebra B)) {κ : k} (hκ : κ ≠ 0)
    (hR : R * R = κ • R) (hd : finrank k (LinearMap.range R) = 52)
    (hc : ∀ X ∈ LinearMap.range R, ∀ Y ∈ LinearMap.range R, ⁅X, Y⁆ ∈ LinearMap.range R)
    (hirr : ActsIrr (ofClosed (LinearMap.range R) hc)) :
    ((κ⁻¹ • R) * (κ⁻¹ • R) = κ⁻¹ • R ∧ LinearMap.range (κ⁻¹ • R) = LinearMap.range R) ∧
    FiftyTwoConclusion hs hB (ofClosed (LinearMap.range R) hc) :=
  ⟨curvature_projector R hκ hR,
    fiftyTwo_plane hV hs hB _ (ofClosed_le _ hc) ((finrank_ofClosed _ hc).trans hd) hirr⟩

omit hV [IsAlgClosed k] in
/-- Corollary 11.6, last sentence: if `R = R_*` is the curvature operator of an eiconal product,
then its image is closed under the bracket, and in dimension 26 the rank 52 alone proves that the
unitization is an Albert algebra (`EiconalAlgebra.curvature_rank`, Corollary 8.2). The field need
not be algebraically closed. -/
theorem curvature_of_eiconal (E : EiconalAlgebra k V) (hB : E.B.Nondegenerate)
    (hn : finrank k V = 26) :
    (∀ X ∈ LinearMap.range (Rstar hB), ∀ Y ∈ LinearMap.range (Rstar hB),
      ⁅X, Y⁆ ∈ LinearMap.range (Rstar hB)) ∧
    (finrank k (LinearMap.range (Rstar hB)) = 52 → IsAlbert k E.J) := by
  refine ⟨?_, (curvature_rank hB hn).1.2⟩
  rw [range_Rstar hB (by omega)]
  intro X hX Y hY
  rw [mem_kerSo] at hX hY ⊢
  exact E.kerDefect.lie_mem hX hY

omit hV [IsAlgClosed k] [CharZero k] [FiniteDimensional k V] in
/-- The trilinear form `c` of a cubic form `C ≠ 0` is not zero. -/
lemma cTri_ne_zero {A : MetricAlgebra k V} (hC : ∃ x, A.C x ≠ 0) : A.cTri ≠ 0 := fun h => by
  obtain ⟨x, hx⟩ := hC
  refine hx ?_
  have h1 : A.c x x x = 0 := by
    rw [← cTri_apply, h]; rfl
  rw [C, h1, mul_zero]

omit hV [IsAlgClosed k] [CharZero k] [FiniteDimensional k V] in
/-- The cubic tensor of `A` is invariant under `ker D_c`. -/
lemma cTri_mem (A : MetricAlgebra k V) : A.cTri ∈ invForms3 A.kerDefect := by
  refine ⟨fun x y z => ?_, fun x y z => ?_, fun X hX x y z => ?_⟩
  · rw [cTri_apply, cTri_apply, c_swap]
  · rw [cTri_apply, cTri_apply, c_swap']
  · rw [cTri_apply, cTri_apply, cTri_apply, ← Dc_apply, hX.2]
    rfl

/-- Theorem 11.2 for a metric algebra `A` whose cubic tensor is invariant under `𝔥` and not zero:
the invariant cubic forms are the multiples of that of `A`, and `A` constructs an Albert algebra. -/
lemma of_invariant (A : MetricAlgebra k V) (hB : A.B.Nondegenerate)
    (h : LieSubalgebra k (Module.End k V)) (hso : h ≤ skewAdjointLieSubalgebra A.B)
    (hd : finrank k h = 52) (hirr : ActsIrr h) (h3 : A.cTri ∈ invForms3 h) (h0 : A.cTri ≠ 0) :
    FiftyTwoConclusion A.symm hB h ∧
      (∀ F ∈ invForms3 h, ∃ t : k, F = t • A.cTri) ∧ ConstructsAlbert A := by
  obtain ⟨h2, -, -, g, hg⟩ := rigidity_so hV A.symm hB h hso hd hirr
  refine ⟨fiftyTwo_plane hV A.symm hB h hso hd hirr, fun F hF => ?_,
    constructsAlbert hV hirr hg A h2 (form_ne_zero hV hB) h3 h0⟩
  obtain ⟨s, hs⟩ := forms3_eq hg h3
  obtain ⟨t, ht⟩ := forms3_eq hg hF
  have hs0 : s ≠ 0 := fun h => h0 (by rw [hs, h, zero_smul])
  exact ⟨t / s, by rw [ht, hs, smul_smul, div_mul_cancel₀ _ hs0]⟩

/-- Corollary 11.7 (Defect only). Let `(V, B)` be a 26-dimensional nondegenerate quadratic space and
`C` a nonzero cubic form, and define `⋆` by `B(x ⋆ x, y) = dC_x(y)`. (These data are a metric
algebra `A`; every symmetric form and cubic form give one by `MetricAlgebra.ofCubic`.) If the kernel
of the defect `D_c`, the operators in `𝔰𝔬(V, B)` that annihilate the cubic tensor, has dimension 52
and acts irreducibly on `V`, then Theorem 11.2 applies to it, the invariant cubic forms are the
multiples of `C`, and `C` itself constructs an Albert algebra. The sentences of the proof on the
spectrum of `D_c* D_c` are `EiconalAlgebra.defect_projector` and `EiconalAlgebra.defect_scaled`.
The irreducibility cannot be omitted, see `irreducibility_needed` in `Reducible.lean`. -/
theorem defect_only (A : MetricAlgebra k V) (hB : A.B.Nondegenerate) (hC : ∃ x, A.C x ≠ 0)
    (hd : finrank k A.kerDefect = 52) (hirr : ActsIrr A.kerDefect) :
    FiftyTwoConclusion A.symm hB A.kerDefect ∧
      (∀ F ∈ invForms3 A.kerDefect, ∃ t : k, F = t • A.cTri) ∧ ConstructsAlbert A :=
  of_invariant hV A hB A.kerDefect (fun _ hX => (mem_kerDefect.1 hX).1) hd hirr (cTri_mem A)
    (cTri_ne_zero hC)

section Abstract

variable {L : Type*} [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]

omit hV in
/-- Corollary 11.8 (From an abstract `F₄`), the module: a Lie algebra `L` of type `F₄` over an
algebraically closed field of characteristic zero has an irreducible representation of dimension 26,
and every other one is equivalent to it. (It is given here by an isomorphism of `L` with the
derivations of `H₃(𝕆)`, not by the construction of a highest weight module.) -/
theorem abstract_module (hL : IsTypeF4 k L) :
    ∃ ρ : L →ₗ⁅k⁆ Module.End k (Std k), Irr ρ ∧ finrank k (Std k) = 26 ∧
      ∀ σ : L →ₗ⁅k⁆ Module.End k V, Irr σ → finrank k V = 26 →
        ∃ g : V ≃ₗ[k] Std k, ∀ x v, g (σ x v) = ρ x (g v) := by
  obtain ⟨ρ, h1, h2, -⟩ := hL.exists_rep
  exact ⟨ρ, h1, finrank_albertModel k, fun σ hσ hV => hL.exists_equiv σ ρ hσ h1
    (hσ.ne_zero (by omega)) h2 hV.le (finrank_albertModel k).le⟩

/-- Corollary 11.8 (From an abstract `F₄`), the construction. Let `L` be of type `F₄` and let `ρ` be
an irreducible representation of `L` on a space `V` of dimension 26; by `abstract_module` there is
one, and it is unique up to equivalence. Then the spaces of the invariant symmetric bilinear forms
and of the invariant symmetric trilinear forms are lines; every nonzero invariant symmetric bilinear
form `B` is nondegenerate; and every nonzero invariant cubic form `C(x) = ⅓ F(x,x,x)` constructs,
after the normalization by (E), an Albert algebra. The remark that the route is algorithmic is not
formalized. -/
theorem abstract_construct (hL : IsTypeF4 k L) (ρ : L →ₗ⁅k⁆ Module.End k V) (hirr : Irr ρ) :
    finrank k (invForms2 ρ.range) = 1 ∧ finrank k (invForms3 ρ.range) = 1 ∧
    ∀ B (h2 : B ∈ invForms2 ρ.range), B ≠ 0 → ∃ hB : B.Nondegenerate,
      ∀ F (h3 : F ∈ invForms3 ρ.range), F ≠ 0 →
        ConstructsAlbert (MetricAlgebra.ofCubic B hB h2.1 F h3.1 h3.2.1) := by
  have hd := hL.finrank_eq
  have h0 := hirr.ne_zero (by omega)
  obtain ⟨_, -⟩ := hL
  have hirr' : ActsIrr ρ.range := fun U hU => hirr U fun x u hu => hU _ ⟨x, rfl⟩ u hu
  have hker : ρ.ker = ⊥ := (IsSimple.eq_bot_or_eq_top ρ.ker).resolve_right fun h =>
    h0 (LieHom.ext fun x => ρ.mem_ker.1 (h ▸ LieSubmodule.mem_top x))
  have hinj : Function.Injective ρ := (LieHom.ker_eq_bot ρ).1 hker
  have hd' : finrank k ρ.range = 52 :=
    (LinearMap.finrank_range_of_inj (f := (ρ : L →ₗ[k] Module.End k V)) hinj).trans hd
  have hs : ∀ a : k, a • (1 : Module.End k V) ∈ ρ.range → a = 0 := fun a ha => by
    obtain ⟨x, hx⟩ := ha
    have h1 := trace_eq_zero ρ x
    rw [show ρ x = a • (1 : Module.End k V) from hx, map_smul, LinearMap.trace_one, hV,
      smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_right (by norm_num)
  obtain ⟨g, hg⟩ := (rigidity hV ρ.range hirr' hs hd').2.2
  refine ⟨finrank_invForms2 hg, finrank_invForms3 hg, fun B h2 h20 => ?_⟩
  have hB : B.Nondegenerate := nondegenerate_of_irreducible h2.1 h20
    (ρ.range : Set (Module.End k V)) h2.2 fun U hU => hirr' U hU
  refine ⟨hB, fun F h3 h30 => ?_⟩
  have h4 : (MetricAlgebra.ofCubic B hB h2.1 F h3.1 h3.2.1).cTri = F :=
    LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z =>
      ofCubic_c B hB h2.1 F h3.1 h3.2.1 x y z
  exact constructsAlbert hV hirr' hg _ h2 h20 (by rw [h4]; exact h3) (by rw [h4]; exact h30)

end Abstract

end F4Rigidity
