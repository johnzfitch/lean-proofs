/-
Section 13 of "Eiconal Algebras in Dimension Twenty-Six": the adjoint identity for a cubic form on a
space of dimension 27 with an irreducible stabilizer of dimension 78.

Let `L`, `W`, `F` be as in `PsiSpectrum.lean`, `N(x) = F(x,x,x)` and `x^# = F(x,x,·)`. There is a
symmetric invariant trilinear form `G` on `W*` with `G(x^#, x^#, η) = N(x) η(x)`.

The operator `2ψ - 4/9` vanishes on the kernel of `S²W → W*`, so on `S²W` it is the composition of
this map with a homomorphism `φ : W* → S²W`, and `G(ξ, η, ζ)` is a multiple of `(η ⊗ ζ)(φ(ξ))`. It
is symmetric in `η` and `ζ`. The part that is alternating in `ξ` and `η` is a homomorphism
`W* → Λ²W`. It is zero, because the Casimir operator is `26/9` on `W*` and `50/9` on `Λ²W`. The
identity is the value of `η ⊗ x^#` on both sides of

`2 ψ(x ⊗ x) = (4/9) x ⊗ x + φ(x^#)`,

since `(η ⊗ x^#)(ψ(x ⊗ x)) = ∑ η(b_i x) F(x, x, c_i x) = 0` by the invariance of `F`.
-/
import BareCubic.PsiSpectrum
import BareCubic.Springer

namespace BareCubic

open Module LieModule LieAlgebra TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section Pairing

variable {k L W : Type*} [Field k] [LieRing L] [LieAlgebra k L] [AddCommGroup W] [Module k W]
  [LieRingModule L W] [LieModule k L W]

variable (k W) in
/-- The value of `η ⊗ ζ` on a tensor in `W ⊗ W`. -/
def pair : Dual k W →ₗ[k] Dual k W →ₗ[k] Dual k (W ⊗[k] W) :=
  (TensorProduct.mk k (Dual k W) (Dual k W)).compr₂ (TensorProduct.dualDistrib k W W)

omit [LieRing L] [LieAlgebra k L] [LieRingModule L W] [LieModule k L W] in
lemma pair_tmul (η ζ : Dual k W) (v w : W) : pair k W η ζ (v ⊗ₜ w) = η v * ζ w := rfl

lemma pair_comm (η ζ : Dual k W) (m : W ⊗[k] W) :
    pair k W η ζ (TensorProduct.comm k W W m) = pair k W ζ η m := by
  induction m with
  | add m n hm hn => rw [map_add, map_add, hm, hn, map_add]
  | tmul v w => rw [TensorProduct.comm_tmul, pair_tmul, pair_tmul, mul_comm]

lemma pair_lie (x : L) (η ζ : Dual k W) (m : W ⊗[k] W) :
    pair k W η ζ ⁅x, m⁆ = - pair k W ⁅x, η⁆ ζ m - pair k W η ⁅x, ζ⁆ m := by
  induction m with
  | add m n hm hn => rw [lie_add, map_add, hm, hn, map_add, map_add]; ring
  | tmul v w =>
    rw [TensorProduct.LieModule.lie_tmul_right, map_add, pair_tmul, pair_tmul, pair_tmul,
      pair_tmul, Module.Dual.lie_apply, Module.Dual.lie_apply]
    ring

variable (k W) in
/-- A tensor in `W ⊗ W` as a bilinear form on `W*`, as a linear map. -/
def toBilₗ : W ⊗[k] W →ₗ[k] (Dual k W →ₗ[k] Dual k W →ₗ[k] k) where
  toFun m := (pair k W).compr₂ (Dual.eval k (W ⊗[k] W) m)
  map_add' m n := LinearMap.ext fun η => LinearMap.ext fun ζ => map_add (pair k W η ζ) m n
  map_smul' a m := LinearMap.ext fun η => LinearMap.ext fun ζ => map_smul (pair k W η ζ) a m

variable (k L W) in
/-- A tensor in `W ⊗ W` as a bilinear form on `W*`, as a homomorphism of modules. -/
def toBil : W ⊗[k] W →ₗ⁅k,L⁆ (Dual k W →ₗ[k] Dual k W →ₗ[k] k) :=
  { toBilₗ k W with
    map_lie' := fun {x m} => LinearMap.ext fun η => LinearMap.ext fun ζ => by
      change pair k W η ζ ⁅x, m⁆ = -(pair k W η ⁅x, ζ⁆ m) - pair k W ⁅x, η⁆ ζ m
      rw [pair_lie]
      ring }

lemma toBil_apply (m : W ⊗[k] W) (η ζ : Dual k W) : toBil k L W m η ζ = pair k W η ζ m := rfl

variable [FiniteDimensional k W]

variable (k L W) in
lemma toBil_bijective : Function.Bijective (toBil k L W) := by
  have h1 : Function.Injective (toBil k L W).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    refine (forall_dual_apply_eq_zero_iff k m).1 fun f => ?_
    obtain ⟨u, rfl⟩ := (TensorProduct.dualDistribEquiv k W W).surjective f
    induction u with
    | add u v hu hv => rw [map_add, LinearMap.add_apply, hu, hv, add_zero]
    | tmul η ζ =>
      have h1 := LinearMap.congr_fun (LinearMap.congr_fun
        (TensorProduct.toLinearMap_dualDistribEquiv (R := k) (M := W) (N := W)) (η ⊗ₜ[k] ζ)) m
      exact h1.trans (LinearMap.congr_fun (LinearMap.congr_fun hm η) ζ)
  refine ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 h1⟩
  rw [finrank_tensorProduct, finrank_linearMap]
  simp only [Subspace.dual_finrank_eq]

/-- The trilinear form `G(ξ, η, ζ)` as a function of `ζ` first. -/
def rot {M : Type*} [AddCommGroup M] [Module k M] (G : M →ₗ[k] M →ₗ[k] M →ₗ[k] k) :
    M →ₗ[k] M →ₗ[k] M →ₗ[k] k where
  toFun ζ := G.compr₂ (Dual.eval k M ζ)
  map_add' m n := LinearMap.ext fun ξ => LinearMap.ext fun η => map_add (G ξ η) m n
  map_smul' a m := LinearMap.ext fun ξ => LinearMap.ext fun η => map_smul (G ξ η) a m

end Pairing

variable {k L W : Type*} [Field k] [IsAlgClosed k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L] [IsKilling k L] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  [LieRingModule L W] [LieModule k L W] [IsFaithful k L W] [LieModule.IsIrreducible k L W]
  {F : W →ₗ[k] W →ₗ[k] W →ₗ[k] k}

/-- A nonzero invariant cubic form `F(x,x,x)` on a faithful irreducible module `W` of dimension 27
of a semisimple Lie algebra of dimension 78 satisfies an adjoint identity: there is a symmetric
invariant trilinear form `G` on `W*` with `G(x^#, x^#, η) = F(x,x,x) η(x)` for `x^# = F(x,x,·)`. -/
theorem exists_adjoint (hW : finrank k W = 27) (hL : finrank k L = 78) (hF : InvariantCubic L F)
    (h12 : ∀ x y z, F x y z = F y x z) (h23 : ∀ x y z, F x y z = F x z y) (h0 : F ≠ 0) :
    ∃ G : Dual k W →ₗ[k] Dual k W →ₗ[k] Dual k W →ₗ[k] k,
      (∀ ξ η ζ, G ξ η ζ = G η ξ ζ) ∧ (∀ ξ η ζ, G ξ η ζ = G ξ ζ η) ∧ InvariantCubic L G ∧
      AdjointIdentity F G := by
  obtain ⟨b, c, h⟩ := exists_isDual (traceForm k L W) (traceForm_nondegenerate k L W)
  have hs := traceForm_comm k L W
  have hi := traceForm_lieInvariant k L W
  have hc := casimir_scalar' h hW hL
  -- the operator `T = Ω - 56/9 = 2 (ψ - 2/9)`
  let σ : W ⊗[k] W →ₗ⁅k,L⁆ W ⊗[k] W :=
    { (TensorProduct.comm k W W).toLinearMap with map_lie' := fun {x m} => comm_lie x m }
  let T : W ⊗[k] W →ₗ[k] W ⊗[k] W := casimir k b c (W ⊗[k] W) - (56 / 9 : k) • 1
  have hT : ∀ m, T m = casimir k b c (W ⊗[k] W) m - (56 / 9 : k) • m := fun m => rfl
  have hTσ : ∀ m, TensorProduct.comm k W W m = m → TensorProduct.comm k W W (T m) = T m := by
    intro m hm
    have h1 : σ (casimir k b c (W ⊗[k] W) m) = casimir k b c (W ⊗[k] W) (σ m) := map_casimir σ m
    have h2 : TensorProduct.comm k W W (casimir k b c (W ⊗[k] W) m) =
        casimir k b c (W ⊗[k] W) (TensorProduct.comm k W W m) := h1
    rw [hT, map_sub, map_smul, h2, hm]
  have hTL : ∀ (x : L) m, T ⁅x, m⁆ = ⁅x, T m⁆ := fun x m => by
    rw [hT, hT, ← lie_casimir h hi, lie_sub, lie_smul]
  have hTK := (casimir_ker_and_index h hW hL hF h12 h0).1
  -- the map `φ`
  let p : symPart k L W →ₗ[k] Dual k W := (contr hF).toLinearMap ∘ₗ (symPart k L W).subtype
  have hp : LinearMap.range p = ⊤ := LinearMap.range_eq_top.2 fun f => by
    obtain ⟨m, hm, hm'⟩ := contr_surjective hF h12 h0 f
    exact ⟨⟨m, hm⟩, hm'⟩
  obtain ⟨s, hs'⟩ := p.exists_rightInverse_of_surjective hp
  have hsp : ∀ f, contr hF (s f : W ⊗[k] W) = f := fun f => LinearMap.congr_fun hs' f
  let φ : Dual k W →ₗ[k] W ⊗[k] W := T ∘ₗ (symPart k L W).subtype ∘ₗ s
  have hφ : ∀ m, TensorProduct.comm k W W m = m → φ (contr hF m) = T m := by
    intro m hm
    have h1 : TensorProduct.comm k W W (m - (s (contr hF m) : W ⊗[k] W)) =
        m - (s (contr hF m) : W ⊗[k] W) := by
      rw [map_sub, hm, mem_symPart.1 (s (contr hF m)).2]
    have h2 : contr hF (m - (s (contr hF m) : W ⊗[k] W)) = 0 := by
      rw [map_sub, hsp, sub_self]
    have h3 : T (m - (s (contr hF m) : W ⊗[k] W)) = 0 := by
      rw [hT, hTK _ h1 h2, sub_self]
    rw [map_sub, sub_eq_zero] at h3
    exact h3.symm
  have hφσ : ∀ f, TensorProduct.comm k W W (φ f) = φ f := fun f =>
    hTσ _ (mem_symPart.1 (s f).2)
  have hφL : ∀ (x : L) f, φ ⁅x, f⁆ = ⁅x, φ f⁆ := fun x f => by
    have h1 := mem_symPart.1 (s f).2
    have h2 : φ f = T (s f) := rfl
    have h3 : ⁅x, f⁆ = contr hF ⁅x, (s f : W ⊗[k] W)⁆ := by rw [LieModuleHom.map_lie, hsp]
    rw [h3, hφ _ (by rw [comm_lie, h1]), hTL, h2]
  -- the trilinear form
  let G₀ : Dual k W →ₗ[k] Dual k W →ₗ[k] Dual k W →ₗ[k] k := (toBil k L W).toLinearMap ∘ₗ φ
  have hG₀ : ∀ ξ η ζ, G₀ ξ η ζ = pair k W η ζ (φ ξ) := fun ξ η ζ => rfl
  have g23 : ∀ ξ η ζ, G₀ ξ η ζ = G₀ ξ ζ η := fun ξ η ζ => by
    rw [hG₀, hG₀, ← pair_comm, hφσ]
  have gL : InvariantCubic L G₀ := fun x ξ η ζ => by
    rw [hG₀, hG₀, hG₀, hφL, pair_lie]
    ring
  let A : Dual k W →ₗ⁅k,L⁆ (Dual k W →ₗ[k] Dual k W →ₗ[k] k) :=
    { rot (G₀ - G₀.flip) with
      map_lie' := fun {x ζ} => LinearMap.ext fun ξ => LinearMap.ext fun η => by
        change G₀ ξ η ⁅x, ζ⁆ - G₀ η ξ ⁅x, ζ⁆ = -(G₀ ξ ⁅x, η⁆ ζ - G₀ ⁅x, η⁆ ξ ζ) -
          (G₀ ⁅x, ξ⁆ η ζ - G₀ η ⁅x, ξ⁆ ζ)
        linear_combination gL x ξ η ζ - gL x η ξ ζ }
  have hA : ∀ ζ ξ η, A ζ ξ η = G₀ ξ η ζ - G₀ η ξ ζ := fun ζ ξ η => rfl
  have hA0 : ∀ ζ, A ζ = 0 := by
    intro ζ
    obtain ⟨m, hm⟩ := (toBil_bijective k L W).2 (A ζ)
    have h1 : TensorProduct.comm k W W m = -m := by
      refine (toBil_bijective k L W).1 (LinearMap.ext fun ξ => LinearMap.ext fun η => ?_)
      rw [map_neg, LinearMap.neg_apply, LinearMap.neg_apply, toBil_apply, pair_comm,
        ← toBil_apply (L := L), hm, hA, hA]
      ring
    have h2 : A (casimir k b c (Dual k W) ζ) = (26 / 9 : k) • A ζ := by
      have h3 : casimir k b c (Dual k W) ζ = (26 / 9 : k) • ζ := LinearMap.ext fun w => by
        rw [casimir_dual h hs, hc, LinearMap.smul_apply, Module.End.one_apply, map_smul]
        rfl
      rw [h3, map_smul]
    rw [map_casimir, ← hm, ← map_casimir, casimir_alt h hW hL hF h12 h0 m h1, map_smul,
      ← sub_eq_zero, ← sub_smul, smul_eq_zero] at h2
    rw [← hm]
    exact h2.resolve_left (by norm_num)
  have g12 : ∀ ξ η ζ, G₀ ξ η ζ = G₀ η ξ ζ := fun ξ η ζ => by
    rw [← sub_eq_zero, ← hA, hA0]
    rfl
  have gA : ∀ x η, G₀ (F x x) (F x x) η = -(4 / 9) * (F x x x * η x) := by
    intro x η
    have h1 : φ (F x x) = (2 : k) • psi k b c W W (x ⊗ₜ x) - (4 / 9 : k) • (x ⊗ₜ[k] x) := by
      rw [← contr_tmul hF, hφ _ (TensorProduct.comm_tmul k W W x x), hT, casimir_tensor_eq h hc,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply]
      module
    have h2 : pair k W η (F x x) (psi k b c W W (x ⊗ₜ x)) = 0 := by
      rw [psi_tmul, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h3 := hF (c i) x x x
      rw [h12 ⁅c i, x⁆ x x, h23 x ⁅c i, x⁆ x] at h3
      have h4 : (3 : k) * F x x ⁅c i, x⁆ = 0 := by linear_combination h3
      rw [pair_tmul, (mul_eq_zero.1 h4).resolve_left (by norm_num), mul_zero]
    rw [g23, hG₀, h1, map_sub, map_smul, map_smul, h2, pair_tmul, smul_zero, zero_sub, smul_eq_mul]
    ring
  refine ⟨(-(9 / 4) : k) • G₀, fun ξ η ζ => ?_, fun ξ η ζ => ?_, fun x ξ η ζ => ?_, fun x η => ?_⟩
  · simp only [LinearMap.smul_apply, g12 ξ η ζ]
  · simp only [LinearMap.smul_apply, g23 ξ η ζ]
  · simp only [LinearMap.smul_apply, smul_eq_mul]
    linear_combination (-(9 / 4) : k) * gL x ξ η ζ
  · simp only [LinearMap.smul_apply, smul_eq_mul, gA]
    ring

end BareCubic
