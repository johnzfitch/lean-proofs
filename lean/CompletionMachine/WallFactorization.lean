/-
"Ramanujan's Completion Machine", Theorem 18.5 (Renormalized shadow factorization), the last
paragraph: the factorization for a Hopf algebra of decorated wall data.

The paragraph is conditional. Its hypothesis is a connected graded commutative Hopf algebra `H`
whose elements `X` are wall arrangements, with the coproduct
`Δ(X) = X ⊗ 1 + 1 ⊗ X + ∑ X' ⊗ X/X'`, the sum over a finite set `sub(X)` of sub-arrangements
`X'` of `X`, without the empty one and `X`. The paper does not construct such an algebra. Here the
hypothesis is `IsWallCoproduct`: a family `X_i` in `H`, for each `i` a finite set of indices `j` of
sub-arrangements, and the index of the quotient `X_i / X_j`.

Under this hypothesis the factorization `φ = φ₋⁻¹ ⋆ φ₊` of Theorem 18.5 exists and is unique, and
the recursion runs over the sub-arrangements. The paper calls `φ₊` the completed-shadow realization
and `φ₋` the counter-shadow; these are names, and nothing more is claimed.
-/
import CompletionMachine.Birkhoff

namespace CompletionMachine

open TensorProduct Coalgebra WithConv

variable {K H A ι : Type*} [CommRing K] [CommRing H] [HopfAlgebra K H] [CommRing A] [Algebra K A]

/-- The hypothesis of the last paragraph of **Theorem 18.5** on a family `X_i` of elements of the
Hopf algebra `H`, the decorated wall arrangements: `ε(X_i) = 0`, and
`Δ(X_i) = X_i ⊗ 1 + 1 ⊗ X_i + ∑_{j ∈ sub i} X_j ⊗ X_{quot i j}`. Here `sub i` is the finite set of
sub-arrangements `X_j` of `X_i` other than the empty one and `X_i`, and `X_{quot i j}`
is the quotient `X_i / X_j`. -/
structure IsWallCoproduct (K : Type*) [CommRing K] [HopfAlgebra K H] (X : ι → H)
    (sub : ι → Finset ι) (quot : ι → ι → ι) : Prop where
  counit_eq : ∀ i, counit (R := K) (X i) = 0
  comul_eq : ∀ i, comul (R := K) (X i) =
    X i ⊗ₜ[K] 1 + 1 ⊗ₜ[K] X i + ∑ j ∈ sub i, X j ⊗ₜ[K] X (quot i j)

/-- With no sub-arrangements the hypothesis says that the element is primitive. -/
theorem isWallCoproduct_of_primitive {x : H} (h0 : counit (R := K) x = 0)
    (hx : comul (R := K) x = x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x) :
    IsWallCoproduct K (fun _ : Unit => x) (fun _ => ∅) fun _ _ => () :=
  ⟨fun _ => h0, fun _ => by rw [hx, Finset.sum_empty, add_zero]⟩

variable {X : ι → H} {sub : ι → Finset ι} {quot : ι → ι → ι} {R : A →ₗ[K] A}

/-- The recursion of **Theorem 18.5** over sub-arrangements. Let `(φ₋, φ₊)` be the factorization
of the character `φ`, and put `W_i = φ(X_i) + ∑_{j ∈ sub i} φ₋(X_j) φ(X_i / X_j)`. Then
`φ₋(X_i) = -R(W_i)`, the counterterm, and `φ₊(X_i) = (1 - R)(W_i) = W_i + φ₋(X_i)`. -/
theorem wall_recursion (hR : IsRotaBaxterProj R) (hX : IsWallCoproduct K X sub quot)
    {φ : H →ₐ[K] A} {p : (H →ₐ[K] A) × (H →ₐ[K] A)} (hp : IsBirkhoff R φ p) (i : ι) :
    p.1 (X i) = -R (φ (X i) + ∑ j ∈ sub i, p.1 (X j) * φ (X (quot i j))) ∧
      p.2 (X i) = (φ (X i) + ∑ j ∈ sub i, p.1 (X j) * φ (X (quot i j))) -
        R (φ (X i) + ∑ j ∈ sub i, p.1 (X j) * φ (X (quot i j))) ∧
      p.2 (X i) = (φ (X i) + ∑ j ∈ sub i, p.1 (X j) * φ (X (quot i j))) + p.1 (X i) := by
  have h1 : p.2 (X i) = p.1 (X i) + (φ (X i) + ∑ j ∈ sub i, p.1 (X j) * φ (X (quot i j))) := by
    have h2 : p.2 (X i) = conv p.1.toLinearMap φ.toLinearMap (X i) := by
      rw [conv_toLinearMap, eq_charInv_mul_iff.1 hp.factor]; rfl
    rw [h2, conv_apply, hX.comul_eq]
    simp only [map_add, map_sum, mul'_map_tmul, AlgHom.toLinearMap_apply, map_one, mul_one,
      one_mul, add_assoc]
  have h2 : R (p.1 (X i)) = p.1 (X i) := hR.apply_of_mem (hp.minus_mem _ (hX.counit_eq i))
  have h3 : R (p.2 (X i)) = 0 := hp.plus_mem _ (hX.counit_eq i)
  set w := φ (X i) + ∑ j ∈ sub i, p.1 (X j) * φ (X (quot i j))
  have h4 : R (p.2 (X i)) = p.1 (X i) + R w := by rw [h1, map_add, h2]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h3 - h4
  · linear_combination h1 + h3 - h4
  · linear_combination h1

/-- **Theorem 18.5**, the last paragraph. Let `H` be a connected graded commutative Hopf algebra
with a family `X_i` of wall arrangements whose coproduct is the sum over sub-arrangements
(`IsWallCoproduct`), and let `φ : H → A` be a character with values in a commutative algebra with a
Rota-Baxter projection `R`. Then there is exactly one pair of characters `(φ₋, φ₊)` with
`φ = φ₋⁻¹ ⋆ φ₊`, `φ₋(ker ε) ⊆ R(A)` and `φ₊(ker ε) ⊆ ker R`. It satisfies, for every `i`, with
`W_i = φ(X_i) + ∑_{j ∈ sub i} φ₋(X_j) φ(X_i / X_j)`:
`φ₋(X_i) = -R(W_i)` (the counter-shadow, or trivialization recursion) and
`φ₊(X_i) = (1 - R)(W_i) = W_i + φ₋(X_i)` (the completed-shadow realization). -/
theorem wall_factorization {𝒜 : ℕ → Submodule K H} [GradedAlgebra 𝒜] (h𝒜 : IsConnectedGraded 𝒜)
    (hR : IsRotaBaxterProj R) (hX : IsWallCoproduct K X sub quot) (φ : H →ₐ[K] A) :
    ∃! p : (H →ₐ[K] A) × (H →ₐ[K] A), IsBirkhoff R φ p ∧ ∀ i,
      p.1 (X i) = -R (φ (X i) + ∑ j ∈ sub i, p.1 (X j) * φ (X (quot i j))) ∧
      p.2 (X i) = (φ (X i) + ∑ j ∈ sub i, p.1 (X j) * φ (X (quot i j))) -
        R (φ (X i) + ∑ j ∈ sub i, p.1 (X j) * φ (X (quot i j))) ∧
      p.2 (X i) = (φ (X i) + ∑ j ∈ sub i, p.1 (X j) * φ (X (quot i j))) + p.1 (X i) := by
  obtain ⟨p, hp, hu⟩ := birkhoff_factorization h𝒜 hR φ
  exact ⟨p, ⟨hp, wall_recursion hR hX hp⟩, fun q hq => hu q hq.1⟩

end CompletionMachine
