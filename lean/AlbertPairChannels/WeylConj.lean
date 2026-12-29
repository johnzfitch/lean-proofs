/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 6.1(2), the Weyl group: two elements of the torus `T` of `F₄` are conjugate in `F₄`
exactly if they are conjugate under the normalizer `N(T)`. So the space of the conjugacy classes
of `F₄` is the quotient `T/W` of the torus by the Weyl group `W = N(T)/T`.

Let `g t g⁻¹ = t'` with `t, t'` in `T`, and let `H` be the generator of the regular element. On the
compact centralizer of `t'` the function `z ↦ ⟨Ad(z g) H, H⟩` has a maximum at some `z`. With
`A = Ad(z g) H` and `X = [A, H]` the curve `exp(s X)` lies in this centralizer, and the derivative
of `⟨Ad(exp(s X)) A, H⟩` at `s = 0` is `‖X‖²`. So `X = 0`, and `A` commutes with the torus. Then
`n = z g` maps the Lie algebra of the torus onto itself, so `n` normalizes the torus, and
`n t n⁻¹ = t'`.
-/
import AlbertPairChannels.TorusGenerator

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] F4.topology F4.compactSpace F4.t2Space

/-! ### The invariant form along a curve -/

/-- The trace as a continuous functional on the operators of `J`. -/
noncomputable def trC : (J →L[ℝ] J) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.trace ℝ J ∘ₗ ContinuousLinearMap.coeLM ℝ)

lemma inner_AdJ_eq (z : F4) (A H : DerJ) : ⟪AdJ z A, H⟫ =
    -trC (F4.toCLM z * toC (A : Module.End ℝ J) * F4.toCLM z⁻¹ * toC (H : Module.End ℝ J)) :=
  rfl

lemma F4.toCLM_inv (z : F4) : F4.toCLM z⁻¹ = ContinuousLinearMap.adjoint (F4.toCLM z) := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  change ⟪z⁻¹ x, y⟫ = ⟪x, z y⟫
  rw [← F4.inner_map z (z⁻¹ x) y, F4.apply_inv]

lemma continuous_inner_AdJ (A H : DerJ) : Continuous fun z : F4 => ⟪AdJ z A, H⟫ := by
  simp only [inner_AdJ_eq]
  have h1 : Continuous fun z : F4 => F4.toCLM z := F4.isInducing_toCLM.continuous
  have h2 : Continuous fun z : F4 => F4.toCLM z⁻¹ := by
    simp only [F4.toCLM_inv]
    exact (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := J) (F := J)).continuous.comp h1
  exact (trC.continuous.comp (((h1.mul continuous_const).mul h2).mul continuous_const)).neg

/-- The form of `Der(J)` is invariant: `⟨[X, A], H⟩ = ⟨X, [A, H]⟩`. -/
lemma inner_lie (X A H : DerJ) : ⟪⁅X, A⁆, H⟫ = ⟪X, ⁅A, H⁆⟫ := by
  rw [inner_der, inner_der]
  change -LinearMap.trace ℝ J ((X.1 * A.1 - A.1 * X.1) * H.1) =
    -LinearMap.trace ℝ J (X.1 * (A.1 * H.1 - H.1 * A.1))
  rw [sub_mul, mul_sub, map_sub, map_sub, mul_assoc, mul_assoc,
    LinearMap.trace_mul_comm ℝ A.1 (X.1 * H.1), mul_assoc]

/-- The derivative of `⟨Ad(exp(s X)) A, H⟩` at `s = 0` is `⟨[X, A], H⟩`. -/
lemma hasDerivAt_inner_AdJ (X A H : DerJ) {c : ℝ → F4}
    (hc : ∀ s, F4.toCLM (c s) = NormedSpace.exp (s • toC (X : Module.End ℝ J))) :
    HasDerivAt (fun s => ⟪AdJ (c s) A, H⟫) ⟪⁅X, A⁆, H⟫ 0 := by
  have hi : ∀ s, F4.toCLM (c s)⁻¹ = NormedSpace.exp (s • -toC (X : Module.End ℝ J)) := fun s => by
    refine ContinuousLinearMap.ext fun y => ?_
    have h1 := exp_neg_apply (-(s • toC (X : Module.End ℝ J))) y
    rw [neg_neg, ← hc] at h1
    change (c s)⁻¹ y = _
    rw [smul_neg]
    conv_lhs => rw [← h1]
    exact F4.inv_apply (c s) _
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (toC (X : Module.End ℝ J)) 0
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-toC (X : Module.End ℝ J)) 0
  have h3 := (((h1.mul_const (toC (A : Module.End ℝ J))).mul h2).mul_const
    (toC (H : Module.End ℝ J)))
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one] at h3
  have h4 : HasDerivAt (fun s : ℝ => -trC (NormedSpace.exp (s • toC (X : Module.End ℝ J)) *
      toC (A : Module.End ℝ J) * NormedSpace.exp (s • -toC (X : Module.End ℝ J)) *
      toC (H : Module.End ℝ J)))
      (-trC ((toC (X : Module.End ℝ J) * toC (A : Module.End ℝ J) +
        toC (A : Module.End ℝ J) * -toC (X : Module.End ℝ J)) * toC (H : Module.End ℝ J))) 0 :=
    (trC.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3).neg
  simp only [inner_AdJ_eq, hc, hi]
  convert h4 using 1
  rw [inner_der]
  change -LinearMap.trace ℝ J ((X.1 * A.1 - A.1 * X.1) * H.1) =
    -LinearMap.trace ℝ J ((X.1 * A.1 + A.1 * -X.1) * H.1)
  rw [mul_neg, sub_eq_add_neg]

/-! ### The maximum on a centralizer -/

lemma toCLM_one : F4.toCLM 1 = 1 := rfl

lemma AdJ_one (D : DerJ) : AdJ 1 D = D := rfl

/-- If `g t g⁻¹ = t'` for two elements of the torus, then there is an `n` with `n t n⁻¹ = t'` for
which `Ad(n)` maps the generator of the regular element to a derivation that commutes with the
torus. -/
theorem exists_conj_regular {t t' : Fin 4 → ℝ} {g : F4} (hg : g * torF t * g⁻¹ = torF t') :
    ∃ n : F4, n * torF t * n⁻¹ = torF t' ∧ AdJ n (torGen tau0) ∈ torDer := by
  have hgt : torF t' * g = g * torF t := by rw [← hg]; group
  -- the maximum
  have hZ : IsCompact {z : F4 | z * torF t' = torF t' * z} :=
    (isClosed_eq (F4.continuous_mul continuous_id continuous_const)
      (F4.continuous_mul continuous_const continuous_id)).isCompact
  obtain ⟨z, hz, hmax⟩ := hZ.exists_isMaxOn ⟨1, by simp⟩
    (continuous_inner_AdJ (AdJ g (torGen tau0)) (torGen tau0)).continuousOn
  have hz' : z * torF t' = torF t' * z := hz
  set A : DerJ := AdJ z (AdJ g (torGen tau0)) with hA
  -- `A` and the bracket are fixed by `t'`
  have hH : AdJ (torF t') (torGen tau0) = torGen tau0 := torGen_mem_torDer tau0 t'
  have hAf : AdJ (torF t') A = A := by
    rw [hA, ← AdJ_mul, ← AdJ_mul, ← hz', mul_assoc, hgt, ← mul_assoc, AdJ_mul, AdJ_mul,
      torGen_mem_torDer tau0 t]
  have hXf : ∀ s : ℝ, AdJ (torF t') (s • ⁅A, torGen tau0⁆) = s • ⁅A, torGen tau0⁆ := fun s => by
    rw [map_smul, AdJ_lie, hAf, hH]
  -- the curve
  obtain ⟨c, hc⟩ := exists_curve 1 ⁅A, torGen tau0⁆
  simp only [toCLM_one, one_mul] at hc
  have hc0 : c 0 = 1 := F4.toCLM_injective (by rw [hc, zero_smul, NormedSpace.exp_zero]; rfl)
  have hcz : ∀ s, c s * z ∈ {z : F4 | z * torF t' = torF t' * z} := fun s => by
    have h2 : F4.toCLM (c s) =
        NormedSpace.exp (toC ((s • ⁅A, torGen tau0⁆ : DerJ) : Module.End ℝ J)) := by
      rw [hc]; rfl
    have h3 : F4.toCLM (torF t' * c s * (torF t')⁻¹) = F4.toCLM (c s) := by
      rw [F4.toCLM_mul, F4.toCLM_mul, h2, ← exp_conj, ← toC_AdJ, hXf]
    have h1 : torF t' * c s = c s * torF t' :=
      mul_inv_eq_iff_eq_mul.1 (F4.toCLM_injective h3)
    change c s * z * torF t' = torF t' * (c s * z)
    rw [mul_assoc, hz', ← mul_assoc, ← h1, mul_assoc]
  have hloc : IsLocalMax (fun s => ⟪AdJ (c s) A, torGen tau0⟫) 0 := by
    refine Filter.Eventually.of_forall fun s => ?_
    have h1 := hmax (hcz s)
    change ⟪AdJ (c s * z) (AdJ g (torGen tau0)), torGen tau0⟫ ≤
      ⟪AdJ z (AdJ g (torGen tau0)), torGen tau0⟫ at h1
    rw [AdJ_mul] at h1
    change ⟪AdJ (c s) A, torGen tau0⟫ ≤ ⟪AdJ (c 0) A, torGen tau0⟫
    rw [hc0, AdJ_one]
    exact h1
  have h0 := hloc.hasDerivAt_eq_zero (hasDerivAt_inner_AdJ ⁅A, torGen tau0⁆ A (torGen tau0) hc)
  rw [inner_lie, inner_self_eq_zero] at h0
  -- so `A` commutes with the generator
  have hcomm : Commute (A : Module.End ℝ J) (torGenE tau0) := by
    have h1 := congrArg (fun D : DerJ => (D : Module.End ℝ J)) h0
    exact sub_eq_zero.1 h1
  refine ⟨z * g, ?_, ?_⟩
  · rw [mul_inv_rev]
    calc z * g * torF t * (g⁻¹ * z⁻¹) = z * (g * torF t * g⁻¹) * z⁻¹ := by group
      _ = torF t' := by rw [hg, hz', mul_inv_cancel_right]
  · rw [AdJ_mul]
    exact mem_torDer_of_commute hcomm

/-! ### The normalizer of the torus -/

/-- If `Ad(n)` maps the generator of the regular element into the Lie algebra of the torus, then
`Ad(n⁻¹)` maps this Lie algebra into itself. -/
lemma AdJ_inv_mem_torDer {n : F4} (h : AdJ n (torGen tau0) ∈ torDer) {D : DerJ}
    (hD : D ∈ torDer) : AdJ n⁻¹ D ∈ torDer := by
  obtain ⟨τ, hτ⟩ := range_torGen.symm ▸ h
  have h1 : ∀ x, n (torGenE tau0 x) = torGenE τ (n x) := fun x => by
    have h2 := congrArg (fun E : DerJ => (E : Module.End ℝ J) (n x)) hτ
    change torGenE τ (n x) = n (torGenE tau0 (n⁻¹ (n x))) at h2
    rw [h2, F4.inv_apply]
  refine mem_torDer_of_commute (LinearMap.ext fun x => ?_)
  change n⁻¹ ((D : Module.End ℝ J) (n⁻¹⁻¹ (torGenE tau0 x))) =
    torGenE tau0 (n⁻¹ ((D : Module.End ℝ J) (n⁻¹⁻¹ x)))
  rw [inv_inv, h1]
  have h3 := LinearMap.congr_fun (commute_torGenE hD τ) (n x)
  change (D : Module.End ℝ J) (torGenE τ (n x)) = torGenE τ ((D : Module.End ℝ J) (n x)) at h3
  rw [h3]
  refine F4.injective n ?_
  rw [F4.apply_inv, h1, F4.apply_inv]

/-- Then `Ad(n)` maps the Lie algebra of the torus onto itself. -/
lemma AdJ_mem_torDer {n : F4} (h : AdJ n (torGen tau0) ∈ torDer) {D : DerJ}
    (hD : D ∈ torDer) : AdJ n D ∈ torDer := by
  let φ : torDer →ₗ[ℝ] torDer :=
    (AdJ n⁻¹).toLinearMap.restrict fun D hD => AdJ_inv_mem_torDer h hD
  have hφ : Function.Injective φ := fun D D' e =>
    Subtype.ext ((AdJ n⁻¹).injective (congrArg Subtype.val e))
  obtain ⟨D', hD'⟩ := (LinearMap.injective_iff_surjective.1 hφ) ⟨D, hD⟩
  have h1 : AdJ n⁻¹ D' = D := congrArg Subtype.val hD'
  rw [← h1, ← AdJ_mul, mul_inv_cancel]
  exact D'.2

/-- A conjugation that maps the Lie algebra of the torus into itself maps the torus into itself. -/
lemma conj_torF {n : F4} (h : ∀ D ∈ torDer, AdJ n D ∈ torDer) (τ : Fin 4 → ℝ) :
    ∃ τ', n * torF τ * n⁻¹ = torF τ' := by
  obtain ⟨τ', hτ'⟩ := range_torGen.symm ▸ h _ (torGen_mem_torDer τ)
  refine ⟨τ', F4.toCLM_injective ?_⟩
  have h1 : toC (torGenE τ') = toC (AdJ n (torGen τ) : Module.End ℝ J) :=
    congrArg (fun E : DerJ => toC (E : Module.End ℝ J)) hτ'
  rw [F4.toCLM_mul, F4.toCLM_mul, toCLM_torF, toCLM_torF, h1, toC_AdJ, exp_conj]
  rfl

/-- The torus of `F₄` as a subgroup. -/
noncomputable def torusF : Subgroup F4 where
  carrier := Set.range torF
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s + t, torF_add s t⟩
  one_mem' := ⟨0, torF_zero⟩
  inv_mem' := by
    rintro _ ⟨s, rfl⟩
    refine ⟨-s, eq_inv_of_mul_eq_one_left ?_⟩
    rw [← torF_add, neg_add_cancel, torF_zero]

/-- The torus is abelian. So the conjugation by an element of the normalizer `N(T)` depends only
on its class in the Weyl group `W = N(T)/T`. -/
lemma conj_mul_torusF (n : F4) {s u : F4} (hs : s ∈ torusF) (hu : u ∈ torusF) :
    n * s * u * (n * s)⁻¹ = n * u * n⁻¹ := by
  obtain ⟨a, rfl⟩ := hs
  obtain ⟨b, rfl⟩ := hu
  have h : torF a * torF b = torF b * torF a := by rw [← torF_add, ← torF_add, add_comm]
  rw [mul_inv_rev, mul_assoc n, h]
  group

/-- **Proposition 6.1**(2), the Weyl group: two elements of the torus `T` are conjugate in `F₄`
exactly if one is mapped to the other by the conjugation with an element of the normalizer `N(T)`,
that is, exactly if they lie in one orbit of the Weyl group `W = N(T)/T`. -/
theorem isConj_torF_iff (t t' : Fin 4 → ℝ) : IsConj (torF t) (torF t') ↔
    ∃ n ∈ Subgroup.normalizer (torusF : Set F4), n * torF t * n⁻¹ = torF t' := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := isConj_iff.1 h
    obtain ⟨n, hn, hreg⟩ := exists_conj_regular hg
    refine ⟨n, fun u => ⟨?_, fun hu => ?_⟩, hn⟩
    · rintro ⟨τ, rfl⟩
      exact (conj_torF (fun D hD => AdJ_mem_torDer hreg hD) τ).imp fun τ' e => e.symm
    · obtain ⟨τ, hτ⟩ := hu
      obtain ⟨τ', hτ'⟩ := conj_torF (n := n⁻¹) (fun D hD => AdJ_inv_mem_torDer hreg hD) τ
      refine ⟨τ', ?_⟩
      rw [← hτ', hτ, inv_inv]
      group
  · rintro ⟨n, -, hn⟩
    exact isConj_iff.2 ⟨n, hn⟩

/-- **Proposition 6.1**(2): the continuous class functions on `F₄` are the continuous functions on
the torus that are invariant under the Weyl group. Here a function on the torus is a function `φ`
of `t ∈ ℝ⁴` that takes the same value at `t` and `t'` whenever an element of the normalizer `N(T)`
conjugates `torF t` to `torF t'`. So the space of the conjugacy classes of `F₄` is the quotient
`T/W`, and every continuous invariant function of `𝒰` factors through it. -/
theorem class_functions_weyl {Y : Type*} [TopologicalSpace Y] (φ : (Fin 4 → ℝ) → Y) :
    (Continuous φ ∧ ∀ t t', (∃ n ∈ Subgroup.normalizer (torusF : Set F4),
        n * torF t * n⁻¹ = torF t') → φ t = φ t') ↔
      ∃! f : F4 → Y, Continuous f ∧ (∀ g u, f (g * u * g⁻¹) = f u) ∧ ∀ t, f (torF t) = φ t := by
  rw [← class_functions_torus]
  simp only [isConj_torF_iff]

end AlbertPairChannels
