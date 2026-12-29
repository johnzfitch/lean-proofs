/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Corollary 6.2, the part that does not need the invariant theory of the Weyl group: every derivation
of `J` is conjugate under `F₄` to a generator of the torus. So a function on the Lie algebra `f₄`
that is invariant under the adjoint action is determined by its values on the Lie algebra of the
torus, of dimension four. The traces `tr_J(D^k)` are invariant polynomials of degree `k`, and on
the torus they are, up to the sign and the factor two, the sums of the powers `α_p(τ)^k` of the
twelve angles.

The proof of the conjugacy is the one of `exists_conj_regular`: the function `z ↦ ⟨Ad(z) D, H⟩`
has a maximum on the compact group `F₄`, and there `Ad(z) D` commutes with the generator `H` of the
regular element.
-/
import AlbertPairChannels.WeylConj

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] F4.topology F4.compactSpace F4.t2Space

/-- Every derivation of `J` is conjugate under `F₄` to a generator of the torus. -/
theorem exists_AdJ_eq_torGen (D : DerJ) : ∃ (g : F4) (τ : Fin 4 → ℝ), AdJ g D = torGen τ := by
  obtain ⟨z, -, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨1, trivial⟩
    (continuous_inner_AdJ D (torGen tau0)).continuousOn
  obtain ⟨c, hc⟩ := exists_curve 1 ⁅AdJ z D, torGen tau0⁆
  simp only [toCLM_one, one_mul] at hc
  have hc0 : c 0 = 1 := F4.toCLM_injective (by rw [hc, zero_smul, NormedSpace.exp_zero]; rfl)
  have hloc : IsLocalMax (fun s => ⟪AdJ (c s) (AdJ z D), torGen tau0⟫) 0 := by
    refine Filter.Eventually.of_forall fun s => ?_
    have h1 := hmax (Set.mem_univ (c s * z))
    change ⟪AdJ (c s * z) D, torGen tau0⟫ ≤ ⟪AdJ z D, torGen tau0⟫ at h1
    rw [AdJ_mul] at h1
    change ⟪AdJ (c s) (AdJ z D), torGen tau0⟫ ≤ ⟪AdJ (c 0) (AdJ z D), torGen tau0⟫
    rw [hc0, AdJ_one]
    exact h1
  have h0 := hloc.hasDerivAt_eq_zero
    (hasDerivAt_inner_AdJ ⁅AdJ z D, torGen tau0⁆ (AdJ z D) (torGen tau0) hc)
  rw [inner_lie, inner_self_eq_zero] at h0
  have hcomm : Commute (AdJ z D : Module.End ℝ J) (torGenE tau0) :=
    sub_eq_zero.1 (congrArg (fun D : DerJ => (D : Module.End ℝ J)) h0)
  obtain ⟨τ, hτ⟩ := range_torGen.symm ▸ mem_torDer_of_commute hcomm
  exact ⟨z, τ, hτ.symm⟩

/-- **Corollary 6.2**, the restriction to the torus: a function on the Lie algebra of `F₄` that is
invariant under the adjoint action is determined by its values on the generators of the torus. -/
theorem invariant_eq_of_torGen {Y : Type*} {f f' : DerJ → Y} (hf : ∀ g D, f (AdJ g D) = f D)
    (hf' : ∀ g D, f' (AdJ g D) = f' D) (h : ∀ τ, f (torGen τ) = f' (torGen τ)) : f = f' := by
  funext D
  obtain ⟨g, τ, e⟩ := exists_AdJ_eq_torGen D
  rw [← hf g, ← hf' g, e, h]

/-- The invariant polynomial `D ↦ tr_J(D^k)` of degree `k` on the Lie algebra of `F₄`. -/
noncomputable def trPow (k : ℕ) (D : DerJ) : ℝ := LinearMap.trace ℝ J ((D : Module.End ℝ J) ^ k)

lemma trPow_AdJ (k : ℕ) (g : F4) (D : DerJ) : trPow k (AdJ g D) = trPow k D := by
  have e : (AdJ g D : Module.End ℝ J) = g.1.conjAlgEquiv ℝ (D : Module.End ℝ J) := rfl
  rw [trPow, e, ← map_pow]
  exact LinearMap.trace_conj' _ _

lemma trPow_smul (k : ℕ) (r : ℝ) (D : DerJ) : trPow k (r • D) = r ^ k * trPow k D := by
  change LinearMap.trace ℝ J ((r • (D : Module.End ℝ J)) ^ k) = _
  rw [smul_pow, map_smul, smul_eq_mul]
  rfl

/-- On the generators of the torus the invariant `tr_J(D^{2m})` is `2 (-1)^m` times the sum of the
powers `α_p(τ)^{2m}` of the twelve angles. -/
theorem trPow_torGen {m : ℕ} (hm : m ≠ 0) (τ : Fin 4 → ℝ) : trPow (2 * m) (torGen τ) =
    2 * (-1) ^ m * ∑ p, RotationSeparation.ang p τ ^ (2 * m) := by
  have e1 : (torGen τ : Module.End ℝ J) = torE.symm.conjAlgEquiv ℝ
      (LinearMap.prodMapAlgHom ℝ (Fin 3 → ℝ) (Pl → ℂ)
        (0, mulV fun p => (RotationSeparation.ang p τ : ℂ) * Complex.I)) := rfl
  have e2 : ∀ (c : Pl → ℂ) (k : ℕ), mulV c ^ k = mulV fun p => c p ^ k := fun c k => by
    induction k with
    | zero => exact LinearMap.ext fun z => funext fun p => by simp
    | succ k ih =>
      rw [pow_succ, ih]
      exact LinearMap.ext fun z => funext fun p => by
        simp [pow_succ, mul_assoc]
  have e3 : ((0 : Module.End ℝ (Fin 3 → ℝ)), mulV fun p =>
      (RotationSeparation.ang p τ : ℂ) * Complex.I) ^ (2 * m) =
      (0, mulV fun p => ((RotationSeparation.ang p τ : ℂ) * Complex.I) ^ (2 * m)) := by
    rw [Prod.pow_mk, e2, zero_pow (by omega)]
  rw [trPow, e1, ← map_pow, ← map_pow, e3]
  change LinearMap.trace ℝ J (torE.symm.conj (LinearMap.prodMap 0 (mulV _))) = _
  rw [LinearMap.trace_conj', LinearMap.trace_prodMap', map_zero, zero_add, trace_mulV, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have e4 : ((RotationSeparation.ang p τ : ℂ) * Complex.I) ^ (2 * m) =
      (((-1) ^ m * RotationSeparation.ang p τ ^ (2 * m) : ℝ) : ℂ) := by
    rw [mul_pow, pow_mul Complex.I, Complex.I_sq]
    push_cast
    ring
  rw [e4, Complex.ofReal_re]
  ring

end AlbertPairChannels
