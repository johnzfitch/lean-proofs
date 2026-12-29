/-
"The Albert-Griess Carrier", Sections 6 and 7: the cyclic tensor
`𝒪(a, b, c) = D_{a,b} ⊗ c + D_{b,c} ⊗ a + D_{c,a} ⊗ b`, and the branchings (7) to (9).

The paper takes these results from its companion "The Weight-Four Datum". They are proved in the
library `WeightFourDatum`; this file states them in the form in which the present paper uses them.
`cyclic_mod_descendants` and `products_mod_descendants` are Remark 6.1: in a vertex algebra with
(15) the products `A_D(0) X_a` satisfy the cyclic identity modulo the descendants `∂U`, and so they
have no `273` and no `1053` part modulo `∂U`. `exceptional_part` is what (O2) in Section 8 says
about a carrier with the field `B`.
-/
import AlbertCarrier.NoCarrier
import AlbertCarrier.Field273
import WeightFourDatum.SchurForm
import WeightFourDatum.Branching
import WeightFourDatum.SymChannels
import WeightFourDatum.Irreducible

namespace AlbertCarrier

noncomputable section

open WeightFourDatum WeightFourDatum.Albert VertexAlgebra
open Representation hiding prod
open Module (finrank)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The branchings (7), (8), (9) -/

/-- (7): `𝔣₄ ⊗ V = 26 ⊕ 273 ⊕ 1053`, with irreducible summands of these dimensions on which the
Casimir operator is `12`, `24` and `32`. -/
theorem branching_T : Ch26 ⊔ Ch273 ⊔ Ch1053 = ⊤ ∧
    (finrank ℝ Ch26 = 26 ∧ finrank ℝ Ch273 = 273 ∧ finrank ℝ Ch1053 = 1053) ∧
    ((repT (-9)).toRepresentation.IsIrreducible ∧ (repT (-3)).toRepresentation.IsIrreducible ∧
      (repT 1).toRepresentation.IsIrreducible) ∧
    ∀ {κ : Type*} [Fintype κ] (t : OrthonormalBasis κ ℝ f4),
      (∀ u ∈ Ch26, (-∑ c, lieT (t c) * lieT (t c)) u = (12 : ℝ) • u) ∧
        (∀ u ∈ Ch273, (-∑ c, lieT (t c) * lieT (t c)) u = (24 : ℝ) • u) ∧
          ∀ u ∈ Ch1053, (-∑ c, lieT (t c) * lieT (t c)) u = (32 : ℝ) • u := by
  refine ⟨eq_top_iff.2 fun t _ => ?_, finrank_channels, irreducible_channels,
    fun t => casimir_channels t⟩
  rw [← Pi_sum t]
  exact Submodule.add_mem_sup (Submodule.add_mem_sup (isProj_Pi26.map_mem t)
    (isProj_Pi273.map_mem t)) (isProj_Pi1053.map_mem t)

/-- (8): `Λ³V = 273 ⊕ 1053 ⊕ 1274`, with summands of these dimensions on which the Casimir operator
is `24`, `32` and `36`. The first two summands are irreducible; that the third one is irreducible is
proved in the library `AlbertModules`. -/
theorem branching_L3 : La273 ⊔ La1053 ⊔ La1274 = ⊤ ∧
    (finrank ℝ La273 = 273 ∧ finrank ℝ La1053 = 1053 ∧ finrank ℝ La1274 = 1274) ∧
    ((repL (-6)).toRepresentation.IsIrreducible ∧ (repL (-2)).toRepresentation.IsIrreducible) ∧
    (∀ x ∈ La273, (-∑ c, lieL (stdOrthonormalBasis ℝ f4 c) *
      lieL (stdOrthonormalBasis ℝ f4 c)) x = (24 : ℝ) • x) ∧
    (∀ x ∈ La1053, (-∑ c, lieL (stdOrthonormalBasis ℝ f4 c) *
      lieL (stdOrthonormalBasis ℝ f4 c)) x = (32 : ℝ) • x) ∧
    ∀ x ∈ La1274, (-∑ c, lieL (stdOrthonormalBasis ℝ f4 c) *
      lieL (stdOrthonormalBasis ℝ f4 c)) x = (36 : ℝ) • x := by
  have h : -∑ c, lieL (stdOrthonormalBasis ℝ f4 c) * lieL (stdOrthonormalBasis ℝ f4 c) =
      (2 : ℝ) • Om + (36 : ℝ) • 1 := by
    rw [Om_eq]; simp only [lieL]; module
  have key : ∀ {r s : ℝ}, 2 * r + 36 = s → ∀ x ∈ Module.End.eigenspace Om r,
      ((2 : ℝ) • Om + (36 : ℝ) • 1 : Module.End ℝ _) x = s • x := fun {r s} hs x hx => by
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply,
      Module.End.mem_eigenspace_iff.1 hx, ← hs]
    module
  rw [h]
  exact ⟨sup_La, finrank_La, irreducible_La, key (by norm_num), key (by norm_num),
    key (by norm_num)⟩

/-- (9): `Sym²𝔣₄ = 1 ⊕ 324 ⊕ 1053`, as symmetric endomorphisms of `𝔣₄`, with summands of these
dimensions on which the Casimir operator is `0`, `26` and `40`. An `𝔣₄`-linear map from this `1053`
to `𝔣₄ ⊗ V` or to `Λ³V` is zero, so it is not equivalent to the `1053` in (7) and (8), where the
Casimir operator is `32`. That the summands `324` and `1053` are irreducible is proved in
the library `AlbertModules`. -/
theorem branching_S2 : Sy1 ⊔ Sy324 ⊔ Sy1053 = Sy ∧
    (finrank ℝ Sy1 = 1 ∧ finrank ℝ Sy324 = 324 ∧ finrank ℝ Sy1053 = 1053) ∧
    ((∀ S ∈ Sy1, (-∑ c, lieE (stdOrthonormalBasis ℝ f4 c) *
        lieE (stdOrthonormalBasis ℝ f4 c)) S = 0) ∧
      (∀ S ∈ Sy324, (-∑ c, lieE (stdOrthonormalBasis ℝ f4 c) *
        lieE (stdOrthonormalBasis ℝ f4 c)) S = (26 : ℝ) • S) ∧
      ∀ S ∈ Sy1053, (-∑ c, lieE (stdOrthonormalBasis ℝ f4 c) *
        lieE (stdOrthonormalBasis ℝ f4 c)) S = (40 : ℝ) • S) ∧
    (∀ f : Sy1053 →ₗ[ℝ] T, (∀ (Z : f4) (S S' : Sy1053), (S' : Module.End ℝ f4) = lieE Z S →
      f S' = lieT Z (f S)) → f = 0) ∧
    ∀ f : Sy1053 →ₗ[ℝ] ⋀[ℝ]^3 V, (∀ (Z : f4) (S S' : Sy1053), (S' : Module.End ℝ f4) = lieE Z S →
      f S' = lieL Z (f S)) → f = 0 :=
  ⟨sup_Sy, finrank_Sy, casimir_Sy, diag1053.2.2⟩

/-! ### Section 6 -/

/-- **Lemma 6.1**: `𝒪` is alternating in `(a, b, c)` and `F₄`-equivariant, and `q 𝒪 = 0`. -/
theorem Ob_properties : (∀ a b c : V, Ob b a c = -Ob a b c ∧ Ob b c a = Ob a b c ∧
      Ob a a c = 0) ∧
    (∀ (g : F4) (a b c : V), F4.onT g (Ob a b c) = Ob (F4.onV g a) (F4.onV g b) (F4.onV g c)) ∧
    ∀ a b c : V, q (Ob a b c) = 0 ∧
      act (dd (a : Albert) b) c + act (dd (b : Albert) c) a + act (dd (c : Albert) a) b = 0 :=
  ⟨fun a b c => ⟨Ob_swap a b c, by rw [Ob, Ob]; abel, Ob_self a c⟩, F4.onT_Ob,
    fun a b c => ⟨q_Ob a b c, cyclic_V a b c⟩⟩

/-- **Theorem 6.2**: `im 𝒪 = ker q = 273 ⊕ 1053` and `ker 𝒪 = 1274`. With equivariant isometries
`φ` and `ψ` from the channels `273` and `1053` of `Λ³V` onto those of `𝔣₄ ⊗ V` one has
`𝒪 = α φ ⊕ β ψ ⊕ 0`, where `α = √(3/2)` and `β = √(1/2)` are not zero. -/
theorem cyclic_target : LinearMap.range ObL = Ch273 ⊔ Ch1053 ∧
    LinearMap.range ObL = LinearMap.ker q ∧ LinearMap.ker ObL = La1274 ∧
    ∃ (φ : La273 ≃ₗᵢ[ℝ] Ch273) (ψ : La1053 ≃ₗᵢ[ℝ] Ch1053) (α β : ℝ), α ≠ 0 ∧ β ≠ 0 ∧
      (∀ x : La273, ObL x = α • (φ x : T)) ∧ (∀ x : La1053, ObL x = β • (ψ x : T)) ∧
      (∀ x ∈ La1274, ObL x = 0) ∧
      (∀ (g : F4) (x y : La273), (y : ⋀[ℝ]^3 V) = F4.onL g x → (φ y : T) = F4.onT g (φ x)) ∧
      ∀ (g : F4) (x y : La1053), (y : ⋀[ℝ]^3 V) = F4.onL g x → (ψ y : T) = F4.onT g (ψ x) := by
  obtain ⟨φ, ψ, h⟩ := schur_form
  exact ⟨range_ObL.trans ker_q, range_ObL, ker_ObL, φ, ψ, √(3 / 2), √(1 / 2),
    (Real.sqrt_pos.2 (by norm_num)).ne', (Real.sqrt_pos.2 (by norm_num)).ne', h⟩

/-- **Corollary 6.3**: let `M` be an `F₄`-module and `Y : 𝔣₄ ⊗ V → M` equivariant. Then `Y`
satisfies the cyclic identity `Y(D_{a,b} ⊗ c) + Y(D_{b,c} ⊗ a) + Y(D_{c,a} ⊗ b) = 0` if and only if
`Y = Y' ∘ q` for an equivariant `Y' : V → M`. In this case `Y'` is unique, and `Y` is zero on
`273 ⊕ 1053`. -/
theorem cyclic_leaves_26 {M : Type*} [AddCommGroup M] [Module ℝ M] (ρ : Representation ℝ F4 M)
    (Y : F4.onT.IntertwiningMap ρ) :
    ((∀ a b c : V, Y (dd (a : Albert) b ⊗ₜ[ℝ] c) + Y (dd (b : Albert) c ⊗ₜ[ℝ] a) +
        Y (dd (c : Albert) a ⊗ₜ[ℝ] b) = 0) →
      (∃! Y' : F4.onV.IntertwiningMap ρ, ∀ t, Y t = Y' (q t)) ∧ ∀ t ∈ Ch273 ⊔ Ch1053, Y t = 0) ∧
    ((∃ Y' : F4.onV.IntertwiningMap ρ, ∀ t, Y t = Y' (q t)) →
      ∀ a b c : V, Y (dd (a : Albert) b ⊗ₜ[ℝ] c) + Y (dd (b : Albert) c ⊗ₜ[ℝ] a) +
        Y (dd (c : Albert) a ⊗ₜ[ℝ] b) = 0) := by
  refine ⟨fun h => (weight_four_vanishing ρ Y h).symm, fun ⟨Y', h⟩ a b c => ?_⟩
  rw [h, h, h, ← map_add, ← map_add, q_tmul, q_tmul, q_tmul, cyclic_V, map_zero]

/-! ### Remark 6.1 -/

section Descendants

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [VertexAlgebra U] {ω : U} {μ : ℂ}
  {X : V →ₗ[ℝ] U}

/-- Remark 6.1: let `X_a(0) X_b = ½ ∂(X_{a*b} + μ⟨a,b⟩ω) + F(a, b)` with `F` antisymmetric. Then
the Jacobi identity makes `F(a, b)_(0) X_c` satisfy the cyclic identity modulo descendants. -/
theorem cyclic_mod_descendants {F : V → V → U} (hF : ∀ a b, F b a = -F a b)
    (h : ∀ a b, prod 0 (X a) (X b) =
      (1 / 2 : ℂ) • transl (X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω) + F a b)
    (a b c : V) : prod 0 (F a b) (X c) + prod 0 (F b c) (X a) + prod 0 (F c a) (X b) ∈
      LinearMap.range (transl : U →ₗ[ℂ] U) := by
  have hs : ∀ x y : U, prod 0 x y + prod 0 y x ∈ LinearMap.range (transl : U →ₗ[ℂ] U) :=
    fun x y => by
      obtain ⟨N, hN⟩ := truncation y x
      rw [skew_sum x y (N := N.toNat) fun k hk => hN k (by omega)]
      refine sum_mem fun j _ => Submodule.smul_mem _ _ ?_
      rw [pow_succ', Module.End.mul_apply]
      exact ⟨_, rfl⟩
  have ht : ∀ (z : ℂ) (x : U), z • transl x ∈ LinearMap.range (transl : U →ₗ[ℂ] U) :=
    fun z x => Submodule.smul_mem _ z ⟨x, rfl⟩
  have h1 := jacobi h a b c
  have h2 : prod 0 (F a b) (X c) + prod 0 (F b c) (X a) + prod 0 (F c a) (X b) =
      ((1 / 4 : ℂ) • transl (transl (X (vmul a (vmul b c) - vmul b (vmul a c)))) +
        (1 / 2 : ℂ) • transl (F a (vmul b c) - F b (vmul a c)) +
        (μ / 2) • transl (prod 0 (X ((inner ℝ b c : ℝ) • a - (inner ℝ a c : ℝ) • b)) ω)) +
      ((prod 0 (X a) (F b c) + prod 0 (F b c) (X a)) +
        (prod 0 (X b) (F c a) + prod 0 (F c a) (X b))) := by
    rw [← h1, hF c a, map_neg (prod 0 (X b))]
    abel
  rw [h2]
  exact add_mem (add_mem (add_mem (ht _ _) (ht _ _)) (ht _ _)) (add_mem (hs _ _) (hs _ _))

/-- Remark 6.1: if the products `A_D(0) X_a` satisfy the cyclic identity modulo descendants, then
they have no `273` and no `1053` part modulo descendants. -/
theorem products_mod_descendants (A : f4 →ₗ[ℝ] U)
    (h : ∀ a b c : V, prod 0 (A (dd (a : Albert) b)) (X c) + prod 0 (A (dd (b : Albert) c)) (X a) +
      prod 0 (A (dd (c : Albert) a)) (X b) ∈ LinearMap.range (transl : U →ₗ[ℂ] U)) :
    ∀ t ∈ Ch273 ⊔ Ch1053, TensorProduct.lift ((rprod 0).compl₁₂ A X) t ∈
      LinearMap.range (transl : U →ₗ[ℂ] U) := by
  let R : Submodule ℝ U := (LinearMap.range (transl : U →ₗ[ℂ] U)).restrictScalars ℝ
  intro t ht
  obtain ⟨Y', hY, -⟩ := exists_unique_factor
    (R.mkQ ∘ₗ TensorProduct.lift ((rprod 0).compl₁₂ A X)) fun a b c => by
      have h1 := h a b c
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← map_add, ← map_add]
      exact (Submodule.Quotient.mk_eq_zero R).2 ((Submodule.restrictScalars_mem ℝ _ _).2 h1)
  rw [← ker_q, LinearMap.mem_ker] at ht
  have h2 := LinearMap.congr_fun hY t
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ht, map_zero] at h2
  exact (Submodule.restrictScalars_mem ℝ _ _).1 ((Submodule.Quotient.mk_eq_zero R).1 h2)

/-- (O2) of Section 8, the sentence taken from the companion: in a vertex algebra with (24) the
products `A_D(0) X_c` and `B_u(0) X_c`, modulo descendants, are opposite to each other on the
corresponding parts. For `x ∈ Λ³V` the first is taken at `𝒪(x) ∈ 𝔣₄ ⊗ V`, which runs through
`273 ⊕ 1053`, and the second at `𝒪'(x) ∈ 273 ⊗ V`, where
`𝒪'(a ∧ b ∧ c) = π(a∧b) ⊗ c + π(b∧c) ⊗ a + π(c∧a) ⊗ b`. The map `𝒪'` is injective. -/
theorem exceptional_part {A : f4 →ₗ[ℝ] U} {B : W273 →ₗ[ℝ] U}
    (h : ∀ a b, prod 0 (X a) (X b) =
      (1 / 2 : ℂ) • transl (X (vmul a b) + (μ * ((inner ℝ a b : ℝ) : ℂ)) • ω) +
        (A (dd (a : Albert) b) + B (pi273 (wedge2 a b)))) :
    (∀ x : ⋀[ℝ]^3 V, TensorProduct.lift ((rprod 0).compl₁₂ A X) (ObL x) +
      TensorProduct.lift ((rprod 0).compl₁₂ B X) (ObL' x) ∈
        LinearMap.range (transl : U →ₗ[ℂ] U)) ∧ Function.Injective ObL' := by
  let R : Submodule ℝ U := (LinearMap.range (transl : U →ₗ[ℂ] U)).restrictScalars ℝ
  have hF : ∀ a b : V, A (dd (b : Albert) a) + B (pi273 (wedge2 b a)) =
      -(A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) := fun a b => by
    rw [dd_swap (a : Albert) b, show wedge2 b a = -wedge2 a b from wedge2_swap a b]
    simp only [map_neg]
    abel
  have key : R.mkQ ∘ₗ (TensorProduct.lift ((rprod 0).compl₁₂ A X) ∘ₗ ObL +
      TensorProduct.lift ((rprod 0).compl₁₂ B X) ∘ₗ ObL') = 0 := wedge_ext fun a b c => by
    refine (Submodule.Quotient.mk_eq_zero R).2 ((Submodule.restrictScalars_mem ℝ _ _).2 ?_)
    have h1 := cyclic_mod_descendants
      (F := fun a b : V => A (dd (a : Albert) b) + B (pi273 (wedge2 a b))) hF h a b c
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, ObL_wedge, ObL'_wedge, Ob,
      Ob']
    simp only [map_add, LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
      rprod_apply] at h1 ⊢
    convert h1 using 1
    abel
  refine ⟨fun x => ?_, ObL'_injective⟩
  have h2 := LinearMap.congr_fun key x
  exact (Submodule.restrictScalars_mem ℝ _ _).1 ((Submodule.Quotient.mk_eq_zero R).1 h2)

end Descendants

/-! ### Section 7 -/

/-- `a = diag(1, -1, 0)`. -/
def mA : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, 0]
/-- `b = E₁₂ + E₂₁`. -/
def mB : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]
/-- `c = E₁₃ + E₃₁`. -/
def mC : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; 1, 0, 0]

/-- Section 7: the vectors `wa`, `wb`, `wc` are the matrices `a`, `b`, `c`; on real symmetric
matrices `D_{x,y} = ¼ ad_{[x,y]}`; and `[a, b] = 2K₁₂`, `[b, c] = K₂₃`, `[c, a] = -K₁₃` for
`K_{ij} = E_{ij} - E_{ji}`. -/
theorem witness_brackets :
    ((wa : Albert) = ofReal3 mA ∧ (wb : Albert) = ofReal3 mB ∧ (wc : Albert) = ofReal3 mC) ∧
    (∀ {A B C : Matrix (Fin 3) (Fin 3) ℝ}, A.IsSymm → B.IsSymm → C.IsSymm →
      ev (dd (ofReal3 A) (ofReal3 B)) (ofReal3 C) =
        ofReal3 ((4⁻¹ : ℝ) • ((A * B - B * A) * C - C * (A * B - B * A)))) ∧
    mA * mB - mB * mA = (2 : ℝ) • (Matrix.single 0 1 1 - Matrix.single 1 0 1) ∧
    mB * mC - mC * mB = Matrix.single 1 2 1 - Matrix.single 2 1 1 ∧
    mC * mA - mA * mC = -(Matrix.single 0 2 1 - Matrix.single 2 0 1) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun hA hB hC => dd_real hA hB hC, ?_, ?_, ?_⟩
  · simp only [wa, rl, ofReal3, mA]
    congr 1 <;> funext i <;> fin_cases i <;> simp
  · simp only [wb, rl, ofReal3, mB]
    congr 1 <;> funext i <;> fin_cases i <;> simp
  · simp only [wc, rl, ofReal3, mC]
    congr 1 <;> funext i <;> fin_cases i <;> simp
  all_goals
    simp only [mA, mB, mC]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply]

/-- Section 7: `𝒜(x, y) = ⟨x∘x, y∘y⟩ - ‖x∘y‖²` (this is `curv`), `‖D_{x,y}‖² = ½ 𝒜(x, y)`,
`𝒜(a, b) = 2`, `𝒜(b, c) = 𝒜(c, a) = ½` and `‖a‖² = ‖b‖² = ‖c‖² = 2`. -/
theorem witness_gram : (∀ x y : Albert, (inner ℝ (dd x y) (dd x y) : ℝ) = 2⁻¹ * curv x y) ∧
    (curv wa wb = 2 ∧ curv wb wc = 1 / 2 ∧ curv wc wa = 1 / 2) ∧
    (inner ℝ wa wa : ℝ) = 2 ∧ (inner ℝ wb wb : ℝ) = 2 ∧ (inner ℝ wc wc : ℝ) = 2 := by
  obtain ⟨⟨i1, i2, i3, -⟩, -⟩ := inner_table
  obtain ⟨n1, n2, n3⟩ := norm_table
  refine ⟨inner_dd_self, ⟨curv_witness, ?_, ?_⟩, i1, i2, i3⟩
  · have h := inner_dd_self (wb : Albert) wc
    rw [n2] at h; linarith
  · have h := inner_dd_self (wc : Albert) wa
    rw [n3] at h; linarith

/-- One of the three cyclic terms of the first moment `M₁ = ⟨𝒪, Δ 𝒪⟩`:
`⟨D_{b,c} c, D_{a,b} a⟩ - ⟨D_{a,b} c, D_{b,c} a⟩`. -/
def cycTerm (a b c : V) : ℝ :=
  inner ℝ (act (dd (b : Albert) c) c) (act (dd (a : Albert) b) a) -
    inner ℝ (act (dd (a : Albert) b) c) (act (dd (b : Albert) c) a)

/-- Section 7: `M₀ = ½ [𝒜(a,b)‖c‖² + 𝒜(b,c)‖a‖² + 𝒜(c,a)‖b‖²] = 3`; `M₁` is twice the sum of three
cyclic terms, each equal to `-¼`, so `M₁ = -3/2`; and `η = M₁/M₀ = -½`. -/
theorem witness_values : (‖Ob wa wb wc‖ ^ 2 = 1 / 2 * (curv wa wb * inner ℝ wc wc +
        curv wb wc * inner ℝ wa wa + curv wc wa * inner ℝ wb wb) ∧ ‖Ob wa wb wc‖ ^ 2 = 3) ∧
    ((∀ a b c : V, (inner ℝ (Ob a b c) (cross (Ob a b c)) : ℝ) =
        2 * (cycTerm a b c + cycTerm b c a + cycTerm c a b)) ∧
      cycTerm wa wb wc = -1 / 4 ∧ cycTerm wb wc wa = -1 / 4 ∧ cycTerm wc wa wb = -1 / 4) ∧
    (inner ℝ (Ob wa wb wc) (cross (Ob wa wb wc)) : ℝ) = -3 / 2 ∧
    (inner ℝ (Ob wa wb wc) (cross (Ob wa wb wc)) : ℝ) / ‖Ob wa wb wc‖ ^ 2 = -1 / 2 := by
  obtain ⟨-, ⟨g1, g2, g3⟩, k1, k2, k3⟩ := witness_gram
  obtain ⟨m0, m1⟩ := witness_moments
  refine ⟨⟨by rw [m0, g1, g2, g3, k1, k2, k3]; norm_num, m0⟩,
    ⟨moment_Ob, ?_⟩, m1, witness_eta⟩
  · obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ⟨h7, h8, h9⟩, -⟩ := act_table
    obtain ⟨⟨i1, i2, i3, i4, i5⟩, j1, j2, j3, j4⟩ := inner_table
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [cycTerm, h1, h2, h3, h4, h5, h6, h7, h8, h9, real_inner_smul_left,
        real_inner_smul_right, i2, i3, i5, j4] <;> norm_num

/-- Section 7: `w₂₇₃` and `w₁₀₅₃` are the squares of the norms of the components of `𝒪(a, b, c)` in
the two channels. Whenever `𝒪(a, b, c) ≠ 0`, one has `w₂₇₃/M₀ = (1 - η)/4` and
`w₁₀₅₃/M₀ = (3 + η)/4` with `η = M₁/M₀`. For the witness these are `3/8` and `5/8`, and
`w₂₇₃ = 9/8`, `w₁₀₅₃ = 15/8`. -/
theorem witness_channel_weights :
    (∀ a b c : V, w273 (Ob a b c) = ‖Pi273 (Ob a b c)‖ ^ 2 ∧
      w1053 (Ob a b c) = ‖Pi1053 (Ob a b c)‖ ^ 2 ∧ (Ob a b c ≠ 0 →
      w273 (Ob a b c) / ‖Ob a b c‖ ^ 2 =
          (1 - inner ℝ (Ob a b c) (cross (Ob a b c)) / ‖Ob a b c‖ ^ 2) / 4 ∧
        w1053 (Ob a b c) / ‖Ob a b c‖ ^ 2 =
          (3 + inner ℝ (Ob a b c) (cross (Ob a b c)) / ‖Ob a b c‖ ^ 2) / 4)) ∧
    (w273 (Ob wa wb wc) / ‖Ob wa wb wc‖ ^ 2 = 3 / 8 ∧
      w1053 (Ob wa wb wc) / ‖Ob wa wb wc‖ ^ 2 = 5 / 8) ∧
    w273 (Ob wa wb wc) = 9 / 8 ∧ w1053 (Ob wa wb wc) = 15 / 8 := by
  obtain ⟨h1, h2⟩ := witness_weights
  refine ⟨fun a b c => ⟨rfl, rfl, weights_Ob a b c⟩, ?_, h1, h2⟩
  rw [h1, h2, witness_moments.1]
  norm_num

end

end AlbertCarrier
