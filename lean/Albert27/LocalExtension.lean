/-
"Albert 27", Theorem 9.6: no ordinary local extension at level nine, and equation (30) for the
conformal weight of the affine **26**.

Let `A` be a vector space over a field `K` that contains `ℝ`, with operators `J_n(B)` for `n ∈ ℤ`
and `B` in `𝔣₄ = Der(J)`, and with an operator `L_0`. This is what a vertex operator algebra or
superalgebra `𝒜 ⊇ L_9(𝔣₄)` gives: the modes of the currents of `𝔣₄` and the zero mode of the
conformal vector. "The same conformal vector" means that `L_0` is the zero mode of the Sugawara
vector, `L_0 = (1/(2(k+9))) Σ_a (J_0(e^a)J_0(e_a) + 2 Σ_{n>0} J_{-n}(e^a)J_n(e_a))` for dual bases
of the form with `h^∨ = 9`. Only its value on the vectors that the positive modes kill is used,
where the second sum is 0.

A top vector of type **26** is an equivariant map `ι` of `V` into the vectors that the positive
modes kill. On its image `L_0` is `C₂(26)/(2(k+9)) = 6/(k+9)`, by `IsCarrier.casimir_26`. At level
9 this is `1/3`. If `A` is the sum of subspaces `A_m`, `m = 0, 1, 2, …`, on which `L_0` is `m/2`,
as in a vertex operator superalgebra, then `ι = 0`, since `1/3` is not half an integer. So `A` does
not contain a module with top the **26**, which is the grading argument of the paper.
-/
import Albert27.NoWeightThree

namespace Albert27

open EiconalAlgebra
open Module (Basis finrank)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V} (hE : IsCarrier E)
  {K A : Type*} [Field K] [Algebra ℝ K] [AddCommGroup A] [Module K A] [Module ℝ A]
  [IsScalarTower ℝ K A]

include hE

/-- Equation (30): the conformal weight of the affine **26** of `𝔣₄` at level `k ≠ -9` is
`Δ₂₆(k) = C₂(26)/(2(k+h^∨)) = 6/(k+9)`. Let `n = 26`, let `X`, `Y` be dual bases of `𝔣₄ = Der(J)`
for the form with `h^∨ = 9`, and let `L_0` be the zero mode of the Sugawara vector on the vectors
that the positive modes kill. If `ι` maps `V` equivariantly into these vectors, then `L_0` is
`6/(k+9)` on the image of `ι`. -/
theorem IsCarrier.top_vector_weight (hn : finrank ℝ V = 26) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (X Y : Basis κ ℝ E.kerDefect)
    (hXY : ∀ a b, normForm E (X a) (Y b) = if a = b then 1 else 0)
    (J : ℤ → E.kerDefect →ₗ[ℝ] Module.End K A) (L0 : Module.End K A) {k : K} (hk : k + 9 ≠ 0)
    (hsug : ∀ u, (∀ n : ℤ, 0 < n → ∀ B, J n B u = 0) →
      (2 * (k + 9)) • L0 u = ∑ a, J 0 (Y a) (J 0 (X a) u))
    (ι : V →ₗ[ℝ] A) (hι : ∀ (B : E.kerDefect) z, J 0 B (ι z) = ι ((B : Module.End ℝ V) z))
    (hpos : ∀ n : ℤ, 0 < n → ∀ B z, J n B (ι z) = 0) (z : V) :
    L0 (ι z) = (6 / (k + 9)) • ι z := by
  have h1 := hsug (ι z) fun n hn B => hpos n hn B z
  have h2 : ∑ a, J 0 (Y a) (J 0 (X a) (ι z)) = (12 : K) • ι z := by
    have h3 : ∀ a, J 0 (Y a) (J 0 (X a) (ι z)) =
        ι ((Y a : Module.End ℝ V) ((X a : Module.End ℝ V) z)) := fun a => by rw [hι, hι]
    rw [Finset.sum_congr rfl fun a _ => h3 a, ← map_sum, hE.casimir_26 hn X Y hXY z, map_smul,
      ← algebraMap_smul K (12 : ℝ), map_ofNat]
  rw [h2] at h1
  have hc0 : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  rw [← (smul_right_injective A (mul_ne_zero (two_ne_zero (α := K)) hk)).eq_iff, h1, smul_smul]
  congr 1
  field_simp
  norm_num

/-- **Theorem 9.6 (No ordinary local extension at level nine).** Let `n = 26`. Let `A` be a vector
space with operators `J_n(B)`, `B ∈ 𝔣₄`, and an operator `L_0` that is the zero mode of the Sugawara
vector at level 9 on the vectors that the positive modes kill; this holds if `A` is a vertex
operator algebra or superalgebra that contains `L_9(𝔣₄)` with the same conformal vector. Let `A` be
graded by `L_0` with weights in `½ℤ_{≥0}`: it is the sum of subspaces `𝒜 m` on which `L_0` is
`m/2`. Then every equivariant map `ι` of the **26** into the vectors that the positive modes kill
is 0: there is no vector of conformal weight `1/3`. -/
theorem IsCarrier.no_local_extension (hn : finrank ℝ V = 26) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (X Y : Basis κ ℝ E.kerDefect)
    (hXY : ∀ a b, normForm E (X a) (Y b) = if a = b then 1 else 0)
    (J : ℤ → E.kerDefect →ₗ[ℝ] Module.End K A) (L0 : Module.End K A)
    (hsug : ∀ u, (∀ n : ℤ, 0 < n → ∀ B, J n B u = 0) →
      (2 * (9 + 9) : K) • L0 u = ∑ a, J 0 (Y a) (J 0 (X a) u))
    (𝒜 : ℕ → Submodule K A) (htop : ⨆ m, 𝒜 m = ⊤)
    (hgr : ∀ m, ∀ u ∈ 𝒜 m, L0 u = ((m : K) / 2) • u)
    (ι : V →ₗ[ℝ] A) (hι : ∀ (B : E.kerDefect) z, J 0 B (ι z) = ι ((B : Module.End ℝ V) z))
    (hpos : ∀ n : ℤ, 0 < n → ∀ B z, J n B (ι z) = 0) : ι = 0 := by
  have hc0 : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  refine LinearMap.ext fun z => ?_
  have h1 : ι z ∈ L0.eigenspace (6 / (9 + 9)) :=
    Module.End.mem_eigenspace_iff.2
      (hE.top_vector_weight hn X Y hXY J L0 (by norm_num) hsug ι hι hpos z)
  have h2 : (⊤ : Submodule K A) ≤ ⨆ μ ∈ {μ : K | μ ≠ 6 / (9 + 9)}, L0.eigenspace μ := by
    rw [← htop]
    refine iSup_le fun m => ?_
    have hm : (m : K) / 2 ≠ 6 / (9 + 9) := fun h => by
      have h3 : (3 * m : K) = 2 := by linear_combination 6 * h
      have h4 : 3 * m = 2 := by exact_mod_cast h3
      omega
    exact le_trans (fun u hu => Module.End.mem_eigenspace_iff.2 (hgr m u hu))
      (le_biSup (fun μ => L0.eigenspace μ) hm)
  exact (L0.eigenspaces_iSupIndep.disjoint_biSup (x := 6 / (9 + 9))
    (y := {μ : K | μ ≠ 6 / (9 + 9)}) (fun h => h rfl)).le_bot ⟨h1, h2 Submodule.mem_top⟩

/-- **Theorem 9.6** in the words of the paper. Let `M` be a module whose top is the **26**: a space
with operators `J_n(B)` and a nonzero equivariant map `τ` of `V` into the vectors that the positive
modes kill, for example `L_9(𝔣₄; ω₄)`. Let `A` be as in `IsCarrier.no_local_extension`, a space
that is graded by `½ℤ_{≥0}` and has the Sugawara operator `L_0` of level 9. Then no linear map
`M → A` that commutes with the modes is injective. So `A` does not contain `M` as a direct summand,
or as a submodule. -/
theorem IsCarrier.not_summand (hn : finrank ℝ V = 26) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (X Y : Basis κ ℝ E.kerDefect)
    (hXY : ∀ a b, normForm E (X a) (Y b) = if a = b then 1 else 0)
    (J : ℤ → E.kerDefect →ₗ[ℝ] Module.End K A) (L0 : Module.End K A)
    (hsug : ∀ u, (∀ n : ℤ, 0 < n → ∀ B, J n B u = 0) →
      (2 * (9 + 9) : K) • L0 u = ∑ a, J 0 (Y a) (J 0 (X a) u))
    (𝒜 : ℕ → Submodule K A) (htop : ⨆ m, 𝒜 m = ⊤)
    (hgr : ∀ m, ∀ u ∈ 𝒜 m, L0 u = ((m : K) / 2) • u)
    {M : Type*} [AddCommGroup M] [Module K M] [Module ℝ M] [IsScalarTower ℝ K M]
    (JM : ℤ → E.kerDefect →ₗ[ℝ] Module.End K M) (τ : V →ₗ[ℝ] M) (hτ : τ ≠ 0)
    (hτ0 : ∀ (B : E.kerDefect) z, JM 0 B (τ z) = τ ((B : Module.End ℝ V) z))
    (hτpos : ∀ n : ℤ, 0 < n → ∀ B z, JM n B (τ z) = 0)
    (f : M →ₗ[K] A) (hf : ∀ n B u, f (JM n B u) = J n B (f u)) : ¬Function.Injective f := by
  intro hinj
  refine hτ (LinearMap.ext fun z => hinj ?_)
  have h := hE.no_local_extension hn X Y hXY J L0 hsug 𝒜 htop hgr (f.restrictScalars ℝ ∘ₗ τ)
    (fun B z => by
      change J 0 B (f (τ z)) = f (τ _)
      rw [← hf, hτ0])
    (fun n hn B z => by
      change J n B (f (τ z)) = 0
      rw [← hf, hτpos n hn, map_zero])
  rw [LinearMap.zero_apply, map_zero]
  exact LinearMap.congr_fun h z

end Albert27
