/-
"Eiconal Algebras in Dimension Twenty-Six", equation (23): the Casimir operator on `V` and on the
operators of `V`, on the Albert branch.

The Albert branch is `ρ = 0`, `n = 26`. There `R_*` is `3/2` on `ker D_c`, which contains the
operators `δ(x, y)`, and `R_*` is self-adjoint. So in a sum over dual bases a factor `δ(eⁱ, eʲ)` can
be replaced by `(3/2) eⁱ ∧ eʲ` (`sum_delta_delta`). This gives the Casimir operator `12` on `V`. An
operator `X` of the Lie algebra acts on `End V` by the commutator, and the Casimir operator there is
`T ↦ 24 T + 4 P(T)` with `P(T) z = ∑ δ(eⁱ, z) T eᵢ`. For `T` in `so(V, B)` one has `P(T) = -R_* T`.
So the Casimir operator is `18` on `ker D_c` and `24` on the kernel of `R_*`. For a self-adjoint `T`
with `tr T = 0` and `∑ T eᵢ ⋆ eⁱ = 0` the polarized identity (E) gives `P(T) = T/2`, so the Casimir
operator is `26`.
-/
import AlbertModules.Tensors
import EiconalAlgebra.Projection

namespace AlbertModules

open EiconalAlgebra EiconalAlgebra.MetricAlgebra
open Module (Basis finrank End)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [CharZero k]
  [FiniteDimensional k V] {E : EiconalAlgebra k V}

/-! ### The Casimir operator and equivariant maps -/

omit [CharZero k] in
/-- An equivariant map commutes with the Casimir operators. -/
lemma casimir_map (hB : E.B.Nondegenerate) {W W' : Type*} [AddCommGroup W] [Module k W]
    [AddCommGroup W'] [Module k W'] {φ : End k V →ₗ[k] End k W} {φ' : End k V →ₗ[k] End k W'}
    (j : W →ₗ[k] W') (h : ∀ x y w, j (φ (E.delta x y) w) = φ' (E.delta x y) (j w)) (w : W) :
    j (casimir hB φ w) = casimir hB φ' (j w) := by
  simp only [casimir, casSum, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply,
    map_smul, map_sum, h]

/-! ### Sums over the operators `δ(eᵢ, eⱼ)` -/

section Sums

variable (hB : E.B.Nondegenerate) (h0 : E.rho hB = 0) (hn : finrank k V = 26)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι k V)

include h0 hn in
/-- On the Albert branch `R_*` is `3/2` on `ker D_c`. -/
lemma Rstar_eq {A : End k V} (hA : A ∈ E.kerDefect) : RstarEnd hB A = (3 / 2 : k) • A := by
  have h1 := Rstar_of_mem_rho_zero hB h0 (A := ⟨A, hA.1⟩) ((E.mem_kerSo _).2 hA)
  have h2 := congrArg Subtype.val h1
  rw [hn] at h2
  refine h2.trans ?_
  change _ • A = _
  norm_num

include h0 hn in
/-- `∑ F(δ(eᵢ, eⱼ), δ(eⁱ, eʲ)) = 3/2 ∑ F(δ(eⁱ, eʲ), eᵢ ∧ eⱼ)`. -/
theorem sum_delta_delta {N : Type*} [AddCommGroup N] [Module k N]
    (F : End k V →ₗ[k] End k V →ₗ[k] N) :
    ∑ i, ∑ j, F (E.delta (e i) (e j)) (E.delta (E.B.dualBasis hB e i) (E.B.dualBasis hB e j)) =
      (3 / 2 : k) • ∑ i, ∑ j, F (E.delta (E.B.dualBasis hB e i) (E.B.dualBasis hB e j))
        (E.wedge (e i) (e j)) := by
  let f := E.B.dualBasis hB e
  have h1 : ∀ i j, F (E.delta (e i) (e j)) (E.delta (f i) (f j)) =
      ∑ l, ∑ m, (-(2⁻¹) * E.B (E.delta (f l) (f m) (f i)) (f j)) •
        F (E.delta (e i) (e j)) (E.wedge (e l) (e m)) := fun i j => by
    conv_lhs => rw [so_eq_sum hB e (E.delta_mem (f i) (f j))]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    rw [(E.curvature_symmetries (f l) (f m) (f i) (f j)).2.2.1]
  have h2 : ∀ l m, ∑ i, ∑ j, (-(2⁻¹) * E.B (E.delta (f l) (f m) (f i)) (f j)) •
      F (E.delta (e i) (e j)) (E.wedge (e l) (e m)) =
      (3 / 2 : k) • F (E.delta (f l) (f m)) (E.wedge (e l) (e m)) := fun l m => by
    have h3 := congrArg (fun T => F (RstarEnd hB T) (E.wedge (e l) (e m)))
      (so_eq_sum hB e (E.delta_mem (f l) (f m)))
    simp only [Rstar_eq hB h0 hn (delta_mem_kerDefect hB _ _), map_sum, map_smul, RstarEnd_wedge,
      LinearMap.sum_apply, LinearMap.smul_apply] at h3
    exact h3.symm
  change ∑ i, ∑ j, F (E.delta (e i) (e j)) (E.delta (f i) (f j)) = _
  simp only [h1]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
  rw [Finset.sum_comm, Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ => h2 l m

include h0 hn in
/-- The Casimir operator is 12 on `V`. -/
theorem casimir_V (x : V) : casimir hB LinearMap.id x = (12 : k) • x := by
  let e := Module.finBasis k V
  let f := E.B.dualBasis hB e
  let F : End k V →ₗ[k] End k V →ₗ[k] V := (LinearMap.mul k (End k V)).compr₂ (LinearMap.applyₗ x)
  have h1 := sum_delta_delta hB h0 hn e F
  have h2 : ∀ i, ∑ j, E.delta (f i) (f j) (E.wedge (e i) (e j) x) =
      E.delta (f i) x (e i) - ∑ j, E.B (e i) x • E.delta (f i) (f j) (e j) := fun i => by
    have h3 := sum_left hB e ((deltaL E (f i)).flip (e i)) x
    simp only [LinearMap.flip_apply, deltaL_apply] at h3
    rw [← h3, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [wedge_apply, map_sub, map_smul, map_smul]
  have h4 : ∀ z, ∑ i, E.delta (f i) z (e i) = (-6 : k) • z := fun z => by
    have h5 := ricci hB e z
    have h6 := sum_swap hB e ((deltaL E).flip z)
    simp only [LinearMap.flip_apply, deltaL_apply] at h6
    rw [h6] at h5
    refine h5.trans ?_
    rw [h0, map_zero, LinearMap.zero_apply, smul_zero, sub_zero, hn, ← neg_smul]
    norm_num
  have h7 : ∑ i, ∑ j, E.B (e i) x • E.delta (f i) (f j) (e j) = (6 : k) • x := by
    have h8 := fun i => h4 (f i)
    simp only [← Finset.smul_sum]
    have h9 : ∀ i, ∑ j, E.delta (f i) (f j) (e j) = (6 : k) • f i := fun i => by
      rw [← neg_neg ((6 : k) • f i), ← neg_smul, ← h4 (f i), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [E.delta_swap (f j) (f i)]; rfl
    simp only [h9, smul_comm _ (6 : k), ← Finset.smul_sum]
    congr 1
    exact sum_left hB e LinearMap.id x
  have h10 : ∑ i, ∑ j, E.delta (e i) (e j) (E.delta (f i) (f j) x) = (-18 : k) • x := by
    refine h1.trans ?_
    change (3 / 2 : k) • ∑ i, ∑ j, E.delta (f i) (f j) (E.wedge (e i) (e j) x) = _
    simp only [h2, Finset.sum_sub_distrib, h4, h7]
    module
  rw [casimir_eq hB e, casSum]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply, LinearMap.id_apply]
  rw [h10]
  module

/-! ### The Casimir operator on `End V` -/

variable (k V) in
/-- The commutator `T ↦ X T - T X`, as a linear map in `X`. -/
noncomputable def adL : End k V →ₗ[k] End k (End k V) :=
  LinearMap.mul k (End k V) - (LinearMap.mul k (End k V)).flip

omit [CharZero k] [FiniteDimensional k V] in
lemma adL_apply (X T : End k V) : adL k V X T = X * T - T * X := rfl

omit [CharZero k] [FiniteDimensional k V] in
lemma adL_commutator (X Y : End k V) :
    adL k V (X * Y - Y * X) = adL k V X * adL k V Y - adL k V Y * adL k V X :=
  LinearMap.ext fun T => by
    simp only [adL_apply, LinearMap.sub_apply, Module.End.mul_apply]
    noncomm_ring

/-- The operator `T ↦ P(T)`, `P(T) z = ∑ δ(eⁱ, z) T eᵢ`. -/
noncomputable def crossP (T : End k V) (z : V) : V :=
  ∑ i, E.delta (E.B.dualBasis hB e i) z (T (e i))

include h0 hn in
/-- The Casimir operator on `End V` is `T ↦ 24 T + 4 P(T)`. -/
theorem casimir_adL (T : End k V) (z : V) :
    casimir hB (adL k V) T z = (24 : k) • T z + (4 : k) • crossP hB e T z := by
  let f := E.B.dualBasis hB e
  -- the terms with both factors on one side
  have hc : ∑ i, ∑ j, E.delta (e i) (e j) * E.delta (f i) (f j) = (-18 : k) • (1 : End k V) := by
    refine LinearMap.ext fun x => ?_
    have h1 := casimir_V hB h0 hn x
    rw [casimir_eq hB e, casSum] at h1
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at h1
    rw [LinearMap.smul_apply, Module.End.one_apply]
    linear_combination (norm := module) (-(3 / 2) : k) • h1
  -- the mixed terms
  let F : End k V →ₗ[k] End k V →ₗ[k] V :=
    LinearMap.mk₂ k (fun A A' => A (T (A' z))) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => by rw [LinearMap.add_apply, map_add, map_add])
      (fun _ _ _ => by rw [LinearMap.smul_apply, map_smul, map_smul])
  have h1 : ∑ i, ∑ j, E.delta (e i) (e j) (T (E.delta (f i) (f j) z)) =
      (3 : k) • crossP hB e T z := by
    refine (sum_delta_delta hB h0 hn e F).trans ?_
    change (3 / 2 : k) • ∑ i, ∑ j, E.delta (f i) (f j) (T (E.wedge (e i) (e j) z)) = _
    have h2 : ∀ i, ∑ j, E.B (e j) z • E.delta (f i) (f j) (T (e i)) =
        E.delta (f i) z (T (e i)) := fun i => by
      have h3 := sum_left hB e ((deltaL E (f i)).flip (T (e i))) z
      simpa only [LinearMap.flip_apply, deltaL_apply] using h3
    have h4 : ∀ j, ∑ i, E.B (e i) z • E.delta (f i) (f j) (T (e j)) =
        -E.delta (f j) z (T (e j)) := fun j => by
      have h3 := sum_left hB e (((deltaL E).flip (f j)).flip (T (e j))) z
      simp only [LinearMap.flip_apply, deltaL_apply] at h3
      rw [h3, E.delta_swap (f j) z]; rfl
    have h5 : ∑ i, ∑ j, E.delta (f i) (f j) (T (E.wedge (e i) (e j) z)) =
        (2 : k) • crossP hB e T z := by
      simp only [wedge_apply, map_sub, map_smul, Finset.sum_sub_distrib, h2]
      rw [Finset.sum_comm (f := fun i j => E.B (e i) z • E.delta (f i) (f j) (T (e j)))]
      simp only [h4, Finset.sum_neg_distrib, crossP]
      module
    rw [h5]; module
  have h6 : ∑ i, ∑ j, E.delta (f i) (f j) (T (E.delta (e i) (e j) z)) =
      ∑ i, ∑ j, E.delta (e i) (e j) (T (E.delta (f i) (f j) z)) := by
    have h7 : ∀ i, ∑ j, E.delta (f i) (f j) (T (E.delta (e i) (e j) z)) =
        ∑ j, E.delta (f i) (e j) (T (E.delta (e i) (f j) z)) := fun i =>
      (sum_swap hB e ((F.compl₁₂ (deltaL E (f i)) (deltaL E (e i))).flip)).trans rfl
    simp only [h7]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (sum_swap hB e ((F.compl₁₂ ((deltaL E).flip (e j)) ((deltaL E).flip (f j))).flip)).trans
      rfl
  have h8 : ∀ i j, adL k V (E.delta (e i) (e j)) (adL k V (E.delta (f i) (f j)) T) z =
      (E.delta (e i) (e j) * E.delta (f i) (f j)) (T z) +
        T ((E.delta (f i) (f j) * E.delta (e i) (e j)) z) -
        E.delta (e i) (e j) (T (E.delta (f i) (f j) z)) -
        E.delta (f i) (f j) (T (E.delta (e i) (e j) z)) := fun i j => by
    simp only [adL_apply, LinearMap.sub_apply, Module.End.mul_apply, map_sub]
    abel
  have hc' : ∑ i, ∑ j, E.delta (f i) (f j) * E.delta (e i) (e j) = (-18 : k) • (1 : End k V) := by
    let G := (LinearMap.mul k (End k V))
    rw [← hc]
    have h7 : ∀ i, ∑ j, E.delta (f i) (f j) * E.delta (e i) (e j) =
        ∑ j, E.delta (f i) (e j) * E.delta (e i) (f j) := fun i =>
      (sum_swap hB e ((G.compl₁₂ (deltaL E (f i)) (deltaL E (e i))).flip)).trans rfl
    simp only [h7]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (sum_swap hB e ((G.compl₁₂ ((deltaL E).flip (e j)) ((deltaL E).flip (f j))).flip)).trans
      rfl
  rw [casimir_eq hB e, casSum]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply]
  change (-(2 / 3) : k) • ∑ i, ∑ j, adL k V (E.delta (e i) (e j))
    (adL k V (E.delta (f i) (f j)) T) z = _
  have h9 : ∀ x, ∑ i, ∑ j, (E.delta (e i) (e j) * E.delta (f i) (f j)) x = (-18 : k) • x :=
    fun x => by
      have h10 := LinearMap.congr_fun hc x
      simp only [LinearMap.sum_apply] at h10
      exact h10
  have h9' : ∑ i, ∑ j, T ((E.delta (f i) (f j) * E.delta (e i) (e j)) z) = (-18 : k) • T z := by
    have h10 := congrArg T (LinearMap.congr_fun hc' z)
    simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul] at h10
    exact h10
  simp only [h8, Finset.sum_sub_distrib, Finset.sum_add_distrib, h9, h9', h1, h6]
  module

omit [CharZero k] [FiniteDimensional k V] in
/-- `∑ eⁱ ⋆ (z ⋆ T eᵢ) = ∑ T' eᵢ ⋆ (eⁱ ⋆ z)` for the adjoint `T'` of `T`. -/
lemma sum_mul_mul {T T' : End k V} (hT : ∀ x y, E.B (T x) y = E.B x (T' y)) (z : V) :
    ∑ i, E.mul (E.B.dualBasis hB e i) (E.mul z (T (e i))) =
      ∑ i, E.mul (T' (e i)) (E.mul (E.B.dualBasis hB e i) z) := by
  let G : V →ₗ[k] V →ₗ[k] V := (E.mul.flip.compl₁₂ (E.mul z) LinearMap.id)
  have h1 : ∑ i, E.mul (E.B.dualBasis hB e i) (E.mul z (T (e i))) =
      ∑ i, E.mul (T' (E.B.dualBasis hB e i)) (E.mul z (e i)) := sum_adj hB e hT G
  have h2 : ∑ i, E.mul (T' (E.B.dualBasis hB e i)) (E.mul z (e i)) =
      ∑ i, E.mul (T' (e i)) (E.mul z (E.B.dualBasis hB e i)) := sum_swap hB e (G.compl₂ T')
  rw [h1, h2]
  exact Finset.sum_congr rfl fun i _ => by rw [E.comm z]

omit [CharZero k] [FiniteDimensional k V] in
/-- `P(T) z = ∑ T' eᵢ ⋆ (eⁱ ⋆ z) + ⅓ T' z` for an operator `T` with the adjoint `T'` and with
`tr T = 0` and `∑ T eᵢ ⋆ eⁱ = 0`. -/
lemma crossP_eq {T T' : End k V} (hT : ∀ x y, E.B (T x) y = E.B x (T' y))
    (h1 : ∑ i, E.mul (T (e i)) (E.B.dualBasis hB e i) = 0) (h2 : LinearMap.trace k V T = 0)
    (z : V) : crossP hB e T z =
      ∑ i, E.mul (T' (e i)) (E.mul (E.B.dualBasis hB e i) z) + (3⁻¹ : k) • T' z := by
  have h3 : ∑ i, E.B z (T (e i)) • E.B.dualBasis hB e i = T' z := by
    have h4 := sum_left hB e LinearMap.id (T' z)
    simp only [LinearMap.id_apply] at h4
    rw [← h4]
    exact Finset.sum_congr rfl fun i _ => by rw [E.symm, hT]
  have h5 : ∑ i, E.B (E.B.dualBasis hB e i) (T (e i)) = 0 := by
    rw [← h2, trace_eq_sum hB e]
    exact Finset.sum_congr rfl fun i _ => E.symm _ _
  have h6 : ∑ i, E.mul (E.B.dualBasis hB e i) (T (e i)) = 0 := by
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => E.comm _ _
  simp only [crossP, delta_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.smul_sum, ← Finset.sum_smul, ← map_sum, h3, h5, h6, sum_mul_mul hB e hT]
  rw [map_zero, zero_smul, sub_zero, sub_zero]

/-- `P(T) = -R_* T` for `T` in `so(V, B)`. -/
lemma crossP_of_so {T : End k V} (hT : T ∈ E.so) (z : V) :
    crossP hB e T z = -RstarEnd hB T z := by
  have hs : ∀ x y, E.B (T x) y = E.B x ((-T) y) := fun x y => by
    rw [mem_so.1 hT, LinearMap.neg_apply, map_neg]
  have h2 : ∑ i, E.mul (T (e i)) (E.B.dualBasis hB e i) = 0 := by
    have h3 := sum_adj hB e hs E.mul
    have h4 : ∑ i, E.mul (e i) (T (E.B.dualBasis hB e i)) =
        ∑ i, E.mul (E.B.dualBasis hB e i) (T (e i)) := sum_swap hB e (E.mul.compl₂ T)
    simp only [LinearMap.neg_apply, map_neg, Finset.sum_neg_distrib] at h3
    rw [h4] at h3
    have h5 : ∑ i, E.mul (E.B.dualBasis hB e i) (T (e i)) =
        ∑ i, E.mul (T (e i)) (E.B.dualBasis hB e i) := Finset.sum_congr rfl fun i _ => E.comm _ _
    rw [h5] at h3
    have h6 : (2 : k) • ∑ i, E.mul (T (e i)) (E.B.dualBasis hB e i) = 0 := by
      rw [two_smul]; nth_rw 1 [h3]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h6).resolve_left two_ne_zero
  have h3 : LinearMap.trace k V T = 0 := by
    have h4 := trace_adj hB hs
    rw [map_neg] at h4
    exact self_eq_neg.1 h4
  rw [crossP_eq hB e hs h2 h3, RstarEnd_apply hB e]
  simp only [LinearMap.neg_apply, map_neg, Finset.sum_neg_distrib, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, L]
  module

omit [FiniteDimensional k V] in
/-- `P(T) = T/2` for a self-adjoint `T` with `tr T = 0` and `∑ T eᵢ ⋆ eⁱ = 0`. -/
lemma crossP_of_symm {T : End k V} (hT : ∀ x y, E.B (T x) y = E.B x (T y))
    (h1 : ∑ i, E.mul (T (e i)) (E.B.dualBasis hB e i) = 0) (h2 : LinearMap.trace k V T = 0)
    (z : V) : crossP hB e T z = (2⁻¹ : k) • T z := by
  let f := E.B.dualBasis hB e
  let Q := ∑ i, E.mul (T (e i)) (E.mul (f i) z)
  have h3 : ∑ i, (E.mul (f i) (E.mul z (T (e i))) + E.mul z (E.mul (T (e i)) (f i)) +
      E.mul (T (e i)) (E.mul (f i) z)) = ∑ i, (6 : k)⁻¹ • (E.B (f i) z • T (e i) +
        E.B z (T (e i)) • f i + E.B (T (e i)) (f i) • z) :=
    Finset.sum_congr rfl fun i _ => E.polarized _ _ _
  have h4 : ∑ i, E.mul (f i) (E.mul z (T (e i))) = Q := sum_mul_mul hB e hT z
  have h5 : ∑ i, E.B z (T (e i)) • f i = T z := by
    have h6 := sum_left hB e LinearMap.id (T z)
    simp only [LinearMap.id_apply] at h6
    rw [← h6]
    exact Finset.sum_congr rfl fun i _ => by rw [E.symm, hT]
  have h6 : ∑ i, E.B (f i) z • T (e i) = T z := sum_right hB e T z
  have h7 : ∑ i, E.B (T (e i)) (f i) = 0 := by rw [← h2, trace_eq_sum hB e]
  have h1' : ∑ i, E.mul (T (e i)) (f i) = 0 := h1
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, ← map_sum, ← Finset.sum_smul, h1', h4, h5,
    h6, h7] at h3
  rw [map_zero, zero_smul, add_zero, add_zero] at h3
  rw [crossP_eq hB e hT h1 h2]
  change Q + _ = _
  linear_combination (norm := module) (2⁻¹ : k) • h3

include h0 hn in
/-- The Casimir operator is 18 on the Lie algebra `ker D_c`. -/
theorem casimir_kerDefect {T : End k V} (hT : T ∈ E.kerDefect) :
    casimir hB (adL k V) T = (18 : k) • T := LinearMap.ext fun z => by
  rw [casimir_adL hB h0 hn (Module.finBasis k V), crossP_of_so hB _ hT.1, Rstar_eq hB h0 hn hT]
  simp only [LinearMap.smul_apply]
  module

include h0 hn in
/-- The Casimir operator is 24 on the elements of `so(V, B)` in the kernel of `R_*`. -/
theorem casimir_ker_Rstar {T : End k V} (hT : T ∈ E.so) (h1 : RstarEnd hB T = 0) :
    casimir hB (adL k V) T = (24 : k) • T := LinearMap.ext fun z => by
  rw [casimir_adL hB h0 hn (Module.finBasis k V), crossP_of_so hB _ hT, h1]
  simp

include h0 hn in
/-- The Casimir operator is 26 on the self-adjoint operators `T` with `tr T = 0` and
`∑ T eᵢ ⋆ eⁱ = 0`. -/
theorem casimir_symm {T : End k V} (hT : ∀ x y, E.B (T x) y = E.B x (T y))
    (h1 : ∑ i, E.mul (T (e i)) (E.B.dualBasis hB e i) = 0) (h2 : LinearMap.trace k V T = 0) :
    casimir hB (adL k V) T = (26 : k) • T := LinearMap.ext fun z => by
  rw [casimir_adL hB h0 hn e, crossP_of_symm hB e hT h1 h2]
  simp only [LinearMap.smul_apply]
  module

end Sums

end AlbertModules
