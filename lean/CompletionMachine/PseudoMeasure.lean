/-
"Ramanujan's Completion Machine", two unnumbered statements that the paper proves in passing.

Section 18, "Boundary realization and pseudo-measures": an equivariant pseudo-measure gives a
`1`-cocycle. Section 20, Problem 20.3: a function `F` is the first entry of a vector that transforms
by a constant representation exactly when its translates span a finite-dimensional space.
-/
import CompletionMachine.Slash
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace CompletionMachine

open MulOpposite

/-! ### Pseudo-measures -/

section PseudoMeasure

variable {P W : Type*} [AddCommGroup W]

/-- **Section 18**: a pseudo-measure on a set `P` of boundary points, in the paper `P = ℙ¹(ℚ)`, with
values in an abelian group `W`. -/
structure IsPseudoMeasure (μ : P → P → W) : Prop where
  /-- `μ(α, α) = 0` -/
  diag : ∀ a, μ a a = 0
  /-- `μ(α, β) + μ(β, α) = 0` -/
  symm : ∀ a b, μ a b + μ b a = 0
  /-- `μ(α, β) + μ(β, γ) + μ(γ, α) = 0` -/
  triangle : ∀ a b c, μ a b + μ b c + μ c a = 0

variable {G : Type*} [Group G] [MulAction G P] [DistribMulAction Gᵐᵒᵖ W]

/-- **Section 18**: let `μ` be a pseudo-measure with `μ(γ⁻¹α, γ⁻¹β) = μ(α, β)|γ`. Then
`c_γ = μ(γ⁻¹α₀, α₀)` satisfies `c_{γη} = c_γ|η + c_η`, for every base point `α₀`. The group `G` can
be any group that acts on `P`, in the paper a subgroup of `SL₂(ℤ)`. -/
theorem pseudoMeasure_isCocycle {μ : P → P → W} (hμ : IsPseudoMeasure μ)
    (heq : ∀ (g : G) (a b : P), μ (g⁻¹ • a) (g⁻¹ • b) = op g • μ a b) (a₀ : P) :
    IsCocycle fun g : G => μ (g⁻¹ • a₀) a₀ := by
  intro g h
  have h1 := hμ.triangle ((g * h)⁻¹ • a₀) (h⁻¹ • a₀) a₀
  have h2 := hμ.symm ((g * h)⁻¹ • a₀) a₀
  have h3 := heq h (g⁻¹ • a₀) a₀
  rw [← mul_smul, ← mul_inv_rev] at h3
  change μ ((g * h)⁻¹ • a₀) a₀ = op h • μ (g⁻¹ • a₀) a₀ + μ (h⁻¹ • a₀) a₀
  rw [← h3, eq_neg_of_add_eq_zero_left h2, ← eq_neg_of_add_eq_zero_left h1]

end PseudoMeasure

/-! ### Constant representations -/

section Lift

variable {K M G : Type*} [Field K] [AddCommGroup M] [Module K M] [Group G]
  [DistribMulAction Gᵐᵒᵖ M] [SMulCommClass Gᵐᵒᵖ K M]

/-- The translates `F|γ` span a subspace that is stable under the action. -/
lemma smul_mem_span_translates (F : M) (g : G) {x : M}
    (hx : x ∈ Submodule.span K (Set.range fun h : G => op h • F)) :
    op g • x ∈ Submodule.span K (Set.range fun h : G => op h • F) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    refine Submodule.subset_span ⟨h * g, ?_⟩
    simp only [op_mul, mul_smul]
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx

/-- The action of `G` on the span of the translates, as a homomorphism into linear maps with the
order of the products reversed. -/
def spanAct (K : Type*) [Field K] [Module K M] [SMulCommClass Gᵐᵒᵖ K M] (F : M) (g : G) :
    Submodule.span K (Set.range fun h : G => op h • F) →ₗ[K]
      Submodule.span K (Set.range fun h : G => op h • F) where
  toFun x := ⟨op g • (x : M), smul_mem_span_translates F g x.2⟩
  map_add' _ _ := Subtype.ext (smul_add _ _ _)
  map_smul' _ _ := Subtype.ext (smul_comm _ _ _)

/-- **Problem 20.3**, the criterion stated there: there are `F₁ = F, F₂, …, F_n` and a constant
representation `ρ : G → GL_n(K)` with `𝐆|γ = ρ(γ) 𝐆` for `𝐆 = (F₁, …, F_n)ᵀ` if and only if the
translates `F|γ` span a finite-dimensional space. Here `F` is an element of any vector space with a
right action of `G`; for functions with a slash action see `representation_lift_slash`. -/
theorem representation_lift (F : M) :
    (∃ (n : ℕ) (v : Fin (n + 1) → M) (ρ : G →* Matrix.GeneralLinearGroup (Fin (n + 1)) K),
      v 0 = F ∧ ∀ (g : G) (i : Fin (n + 1)), op g • v i = ∑ j, (ρ g).1 i j • v j) ↔
    FiniteDimensional K (Submodule.span K (Set.range fun g : G => op g • F)) := by
  constructor
  · rintro ⟨n, v, ρ, h0, h⟩
    have hfin : FiniteDimensional K (Submodule.span K (Set.range v)) :=
      FiniteDimensional.span_of_finite K (Set.finite_range v)
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span K (Set.range v)) ?_
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    change op g • F ∈ _
    rw [← h0, h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro hfin
    by_cases hF : F = 0
    · refine ⟨0, fun _ => 0, 1, hF.symm, fun g i => ?_⟩
      simp
    set W := Submodule.span K (Set.range fun g : G => op g • F) with hW
    have hFW : F ∈ W := Submodule.subset_span ⟨1, by simp⟩
    -- a basis of the span that begins with `F`
    obtain ⟨n, b, hb⟩ : ∃ (n : ℕ) (b : Module.Basis (Fin (n + 1)) K W), b 0 = ⟨F, hFW⟩ := by
      have hli : LinearIndepOn K id ({⟨F, hFW⟩} : Set W) :=
        LinearIndepOn.singleton (by simpa [Subtype.ext_iff] using hF)
      set b₀ := Module.Basis.extend hli with hb₀
      have hfi : Finite (hli.extend (Set.subset_univ _)) := Module.Finite.finite_basis b₀
      have hmem : (⟨F, hFW⟩ : W) ∈ hli.extend (Set.subset_univ _) :=
        hli.subset_extend _ (Set.mem_singleton _)
      have hcard : 0 < Nat.card (hli.extend (Set.subset_univ _)) :=
        Nat.card_pos_iff.2 ⟨⟨⟨_, hmem⟩⟩, hfi⟩
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hcard.ne'
      let e : hli.extend (Set.subset_univ _) ≃ Fin (n + 1) := Finite.equivFinOfCardEq hn
      let e' := e.trans (Equiv.swap (e ⟨_, hmem⟩) 0)
      refine ⟨n, b₀.reindex e', ?_⟩
      have : e'.symm 0 = ⟨_, hmem⟩ := by
        rw [Equiv.symm_apply_eq]; simp [e']
      rw [Module.Basis.reindex_apply, this, hb₀, Module.Basis.extend_apply_self]
    -- the matrices of the action
    let ρ₀ : G →* Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      { toFun := fun g => (LinearMap.toMatrix b b (spanAct K F g)).transpose
        map_one' := by
          have : spanAct K F (1 : G) = LinearMap.id :=
            LinearMap.ext fun x => Subtype.ext (by simp [spanAct])
          rw [this, LinearMap.toMatrix_id, Matrix.transpose_one]
        map_mul' := fun g h => by
          have : spanAct K F (g * h) = (spanAct K F h).comp (spanAct K F g) :=
            LinearMap.ext fun x => Subtype.ext (by simp [spanAct, mul_smul])
          rw [this, LinearMap.toMatrix_comp b b b, Matrix.transpose_mul] }
    refine ⟨n, fun i => (b i : M), ρ₀.toHomUnits, congrArg Subtype.val hb, fun g i => ?_⟩
    have h2 := congrArg (Submodule.subtype W) (b.sum_repr (spanAct K F g (b i)))
    rw [map_sum] at h2
    refine Eq.trans h2.symm (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_smul]
    have h3 : (ρ₀.toHomUnits g).1 i j = b.repr (spanAct K F g (b i)) j := by
      change LinearMap.toMatrix b b (spanAct K F g) j i = _
      rw [LinearMap.toMatrix_apply]
    rw [h3]; rfl

/-- **Problem 20.3**, the criterion stated there, for functions on a set `X` with the slash action
of an automorphy factor `J`. -/
theorem representation_lift_slash {G X : Type*} [Group G] [MulAction G X] {J : G → X → ℂˣ}
    (hJ : IsAutomorphyFactor J) (F : SlashFun hJ) :
    (∃ (n : ℕ) (v : Fin (n + 1) → SlashFun hJ)
        (ρ : G →* Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ),
      v 0 = F ∧ ∀ (g : G) (i : Fin (n + 1)), op g • v i = ∑ j, (ρ g).1 i j • v j) ↔
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun g : G => op g • F)) :=
  representation_lift F

end Lift

end CompletionMachine
