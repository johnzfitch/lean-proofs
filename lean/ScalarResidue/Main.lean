/-
"The Scalar Residue Completion Theorem", Theorem 6.1: the five parts (A) to (E) in one statement.

The parts are the results of the other files. Three conditions are added that the paper does not
state: a primitive idempotent in (C) is not zero, the number `c` of the Virasoro bracket in the last
clause of (D) is not zero, and at least one of the spaces in (E) is not zero. Each of them is needed
(`zero_printed_primitive`, `vir_grammar`, `transport_zero_space`).
-/
import ScalarResidue.Grammar
import ScalarResidue.Peirce
import ScalarResidue.Transport

namespace ScalarResidue

open AlbertPairChannels Submodule TripleCoincidence
open Module (finrank)

universe u v w x

/-- **Theorem 6.1** (Scalar Residue Completion).

(A) Let `A` be a unital algebra over a field `𝕜`, not necessarily associative, `τ : A → 𝕜` linear
with `τ(1) = 1`, `V = ker τ` and `B(x, y) = τ(x ∘ y)`. Then `A = V ⊕ 𝕜1`; for `x, y ∈ V`,
`x ∘ y = x ∗ y + B(x, y) 1` with `x ∗ y ∈ V`; `V` is closed under `∘` if and only if `B ≡ 0` on `V`;
and if `B ≢ 0`, then `V ⊕ 𝕜1` is the least subspace that contains `V` and all products of elements
of `V`.

(B) For `J = H₃(𝕆)` and `τ = tr / 3`: `J = J° ⊕ ℝ1` with `dim J° = 26`, `J° ∘ J° ⊆ J° ⊕ ℝ1`, and the
residue `(1/3) tr(X ∘ Y)` is not zero for some `X, Y ∈ J°`.

(C) For a primitive idempotent `p` of `J` and `h_p = p - (1/3) 1`:
`J = J₁(p) ⊕ J_{1/2}(p) ⊕ J₀(p)` with the dimensions `1, 16, 10`; `J° = J_{1/2}(p) ⊕ J₀°(p) ⊕ ℝ h_p`
with the dimensions `16, 9, 1`; `J₁(p) = ℝp ≠ ℝ1`; and the traceless elements of the plane of `1`
and `p` are the multiples of `h_p`.

(D) For the bracket of `Vir = Witt ⊕ ℂC`, with `e = C` in place of `1` and the coordinate of `C` in
place of `τ`, the statements of (A) hold: `V` is the copy of `Witt`, `Vir = V ⊕ ℂC`, the projected
bracket of `x, y ∈ Witt` is `[x, y]_Witt`, and the residue is `c ω(x, y)`, with the values
`(c/12)(m³ - m) δ_{m+n,0}` at `(L_m, L_n)`; `V` is closed if and only if `c = 0`, and for `c ≠ 0`
the least subspace that contains `V` and all brackets is `V ⊕ ℂC`. `Vir` is a `ℤ`-graded Lie
algebra, with `L_n` in degree `n` and `C`, which is central, in degree `0`.

(E) For invertible linear maps `R_{i←j}` between spaces of which one is not zero, with
`R_{i←j} R_{j←k} = ω_{ijk} R_{i←k}`: `ω` satisfies the 2-cocycle identity
`ω_{ijk} ω_{ikl} = ω_{jkl} ω_{ijl}`, and the maps determine `ω`. -/
theorem scalar_residue_completion :
    -- (A)
    (∀ (𝕜 : Type u) (A : Type v) [Field 𝕜] [NonAssocRing A] [Module 𝕜 A] [IsScalarTower 𝕜 A A]
        [SMulCommClass 𝕜 A A] (τ : A →ₗ[𝕜] 𝕜), τ 1 = 1 →
      IsCompl (visible τ) (𝕜 ∙ (1 : A)) ∧
      (∀ x ∈ visible τ, ∀ y ∈ visible τ,
        x * y - τ (x * y) • (1 : A) ∈ visible τ ∧
          x * y = (x * y - τ (x * y) • (1 : A)) + τ (x * y) • (1 : A)) ∧
      ((∀ x ∈ visible τ, ∀ y ∈ visible τ, x * y ∈ visible τ) ↔
        ∀ x ∈ visible τ, ∀ y ∈ visible τ, τ (x * y) = 0) ∧
      ((∃ x ∈ visible τ, ∃ y ∈ visible τ, τ (x * y) ≠ 0) →
        IsLeast {W : Submodule 𝕜 A | visible τ ≤ W ∧
          ∀ x ∈ visible τ, ∀ y ∈ visible τ, x * y ∈ W} (visible τ ⊔ 𝕜 ∙ (1 : A)))) ∧
    -- (B)
    (IsCompl (visible tau) (ℝ ∙ (1 : J)) ∧ finrank ℝ (visible tau) = 26 ∧
      (∀ X ∈ visible tau, ∀ Y ∈ visible tau, X * Y ∈ visible tau ⊔ ℝ ∙ (1 : J)) ∧
      ∃ X ∈ visible tau, ∃ Y ∈ visible tau, 1 / 3 * tr (X * Y) ≠ 0) ∧
    -- (C)
    (∀ p : J, IsPrimitive p →
      DirectSum.IsInternal (fun i : Fin 3 => peirceSpace ℝ p (![1, 2⁻¹, 0] i)) ∧
      finrank ℝ (peirceSpace ℝ p 1) = 1 ∧ finrank ℝ (peirceSpace ℝ p (2⁻¹)) = 16 ∧
      finrank ℝ (peirceSpace ℝ p 0) = 10 ∧
      iSupIndep ![peirceSpace ℝ p (2⁻¹), peirceSpace ℝ p 0 ⊓ visible tau, ℝ ∙ hP p] ∧
      peirceSpace ℝ p (2⁻¹) ⊔ (peirceSpace ℝ p 0 ⊓ visible tau) ⊔ ℝ ∙ hP p = visible tau ∧
      finrank ℝ (peirceSpace ℝ p 0 ⊓ visible tau : Submodule ℝ J) = 9 ∧
      finrank ℝ (ℝ ∙ hP p) = 1 ∧
      peirceSpace ℝ p 1 = ℝ ∙ p ∧ (ℝ ∙ (1 : J)) ≠ ℝ ∙ p ∧
      span ℝ {1, p} ⊓ visible tau = ℝ ∙ hP p) ∧
    -- (D)
    (∀ c : ℂ, cc c (C c) = 1 ∧ visible (cc c) = LinearMap.range (iota c) ∧
      IsCompl (visible (cc c)) (ℂ ∙ C c) ∧
      (∀ x y : Witt, vprod (vbr c) (cc c) (C c) (iota c x) (iota c y) = iota c ⁅x, y⁆ ∧
        residue (vbr c) (cc c) (iota c x) (iota c y) = c * om x y) ∧
      (∀ m n : ℤ, ⁅iota c (L m), iota c (L n)⁆ = ((m : ℂ) - n) • iota c (L (m + n)) +
        (c / 12 * ((m : ℂ) ^ 3 - m) * if m + n = 0 then 1 else 0) • C c) ∧
      (∀ x : Vir c, ⁅x, C c⁆ = 0) ∧
      (ClosedUnder (vbr c) (visible (cc c)) ↔ c = 0) ∧
      (c ≠ 0 → IsLeast {W : Submodule ℂ (Vir c) | visible (cc c) ≤ W ∧
        ∀ x ∈ visible (cc c), ∀ y ∈ visible (cc c), ⁅x, y⁆ ∈ W} (visible (cc c) ⊔ ℂ ∙ C c)) ∧
      Nonempty (GradedLieAlgebra (deg c)) ∧ (∀ n, iota c (L n) ∈ deg c n) ∧ C c ∈ deg c 0) ∧
    -- (E)
    (∀ (𝕜 : Type u) (ι : Type w) (V : ι → Type x) [Field 𝕜] [∀ i, AddCommGroup (V i)]
        [∀ i, Module 𝕜 (V i)] (R : ∀ i j, V j ≃ₗ[𝕜] V i) (ω : ι → ι → ι → 𝕜ˣ),
      ProjTransport R ω → (∃ o, Nontrivial (V o)) →
        (∀ i j k l, ω i j k * ω i k l = ω j k l * ω i j l) ∧
          ∀ ω' : ι → ι → ι → 𝕜ˣ, ProjTransport R ω' → ω' = ω) := by
  refine ⟨fun 𝕜 A _ _ _ _ _ τ h1 => ?_, ?_, fun p hp => ?_, fun c => ?_,
    fun 𝕜 ι V _ _ _ R ω h ⟨o, _⟩ => ?_⟩
  · exact ⟨(linear_splitting h1).1, fun x hx y hy => residue_projection_one h1 hx hy,
      closed_iff_one, least_completion_one h1⟩
  · exact ⟨albert_split.1, albert_split.2.2.1, albert_closure.1, albert_residue_ne⟩
  · obtain ⟨a1, a2, a3, a4, -, a5⟩ := peirce hp
    obtain ⟨-, b1, b2, -, b3, b4, -⟩ := refinement hp
    obtain ⟨-, d1, -⟩ := lines_ne hp
    exact ⟨a1, a2, a3, a4, b1, b2, b3, b4, a5, by rwa [a5] at d1, (span_pair_inf hp).1⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := vir_grammar c
    obtain ⟨-, -, b1, b2, b3⟩ := vir_graded c
    exact ⟨a1, a2, a3, fun x y => ⟨(a4 x y).1, (a4 x y).2.1⟩, fun m n => (vir_bracket c m n).1,
      lie_C, a5, a6, b1, b2, b3⟩
  · exact ⟨fun i j k l => transport_cocycle h (o := o) i j k l,
      fun ω' h' => transport_residue_unique h' h (o := o)⟩

end ScalarResidue
