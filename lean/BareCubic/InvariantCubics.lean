/-
"Eiconal Algebras in Dimension Twenty-Six", proof of Theorem 13.1 (ii): the invariant cubic forms on
the 27-dimensional module are the multiples of one of them.

The paper reads this off from `S²(27) = 27* ⊕ 351'`. Here it follows from the Casimir operator. Let
`F ≠ 0` be an invariant cubic form. The Casimir operator is `56/9` on the kernel of the map
`S²W → W*` of `F`, and it is `26/9` on `W*`. So the map of any other invariant cubic form `F'` is
zero on this kernel, and it is the map of `F` followed by an operator `φ` on `W*`. If `a` is an
eigenvalue of `φ`, then the map of `F' - a F` is not surjective, and `F' = a F`.
-/
import BareCubic.PsiSpectrum

namespace BareCubic

open Module LieModule LieAlgebra TensorProduct

variable {k L W : Type*} [Field k] [IsAlgClosed k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L] [IsKilling k L] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  [LieRingModule L W] [LieModule k L W] [IsFaithful k L W] [LieModule.IsIrreducible k L W]
  {F F' : W →ₗ[k] W →ₗ[k] W →ₗ[k] k}

/-- From the proof of Theorem 13.1 (ii): the space of the invariant cubic forms on a faithful
irreducible module of dimension 27 of a semisimple Lie algebra of dimension 78 is at most a line. If
`F ≠ 0` is one, then every other one is a multiple of `F`. -/
theorem invariant_cubic_unique (hW : finrank k W = 27) (hL : finrank k L = 78)
    (hF : InvariantCubic L F) (h12 : ∀ x y z, F x y z = F y x z) (h0 : F ≠ 0)
    (hF' : InvariantCubic L F') (h12' : ∀ x y z, F' x y z = F' y x z) : ∃ a : k, F' = a • F := by
  obtain ⟨b, c, h⟩ := exists_isDual (traceForm k L W) (traceForm_nondegenerate k L W)
  have hc := casimir_scalar' h hW hL
  have hK := (casimir_ker_and_index h hW hL hF h12 h0).1
  have hD : ∀ f : Dual k W, casimir k b c (Dual k W) f = (26 / 9 : k) • f := fun f =>
    LinearMap.ext fun w => by
      rw [casimir_dual h (traceForm_comm k L W), hc, LinearMap.smul_apply, Module.End.one_apply,
        map_smul]
      rfl
  -- the map of `F'` is zero on the kernel of the map of `F`
  have h1 : ∀ m : W ⊗[k] W, TensorProduct.comm k W W m = m → contr hF m = 0 →
      contr hF' m = 0 := fun m hm hm0 => by
    have h2 := map_casimir (b := b) (c := c) (contr hF') m
    rw [hK m hm hm0, hD, map_smul, ← sub_eq_zero, ← sub_smul] at h2
    exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
  let p : symPart k L W →ₗ[k] Dual k W := (contr hF).toLinearMap ∘ₗ (symPart k L W).subtype
  have hp : LinearMap.range p = ⊤ := LinearMap.range_eq_top.2 fun f => by
    obtain ⟨m, hm, hm'⟩ := contr_surjective hF h12 h0 f
    exact ⟨⟨m, hm⟩, hm'⟩
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective hp
  have hs' : ∀ f, contr hF (s f : W ⊗[k] W) = f := fun f => LinearMap.congr_fun hs f
  let φ : Module.End k (Dual k W) :=
    (contr hF').toLinearMap ∘ₗ (symPart k L W).subtype ∘ₗ s
  have hφ : ∀ m, TensorProduct.comm k W W m = m → contr hF' m = φ (contr hF m) := fun m hm => by
    have h2 := h1 (m - (s (contr hF m) : W ⊗[k] W))
      (by rw [map_sub, hm, mem_symPart.1 (s (contr hF m)).2]) (by rw [map_sub, hs', sub_self])
    rw [map_sub, sub_eq_zero] at h2
    exact h2
  have hn : Nontrivial W := LieModule.nontrivial_of_isIrreducible k L W
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue φ
  refine ⟨a, ?_⟩
  by_contra h2
  have hG : InvariantCubic L (F' - a • F) := fun x u v w => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination hF' x u v w - a * hF x u v w
  have h3 : Function.Surjective (φ - a • (1 : Module.End k (Dual k W))) := fun f => by
    obtain ⟨m, hm, hm'⟩ := contr_surjective hG (fun x y z => by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, h12' x y z, h12 x y z])
      (sub_ne_zero.2 h2) f
    refine ⟨contr hF m, ?_⟩
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      ← hφ m (mem_symPart.1 hm), ← hm']
    have h4 : (contr hG).toLinearMap = (contr hF').toLinearMap - a • (contr hF).toLinearMap :=
      TensorProduct.ext' fun u v => rfl
    exact (LinearMap.congr_fun h4 m).symm
  obtain ⟨f, hf, hf0⟩ := ha.exists_hasEigenvector
  have h4 : (φ - a • (1 : Module.End k (Dual k W))) f = 0 := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      Module.End.mem_eigenspace_iff.1 hf, sub_self]
  exact hf0 (LinearMap.injective_iff_surjective.2 h3 (h4.trans (map_zero _).symm))

end BareCubic
