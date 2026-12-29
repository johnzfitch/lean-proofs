/-
"Albert 27", Theorem 10.1: the Sugawara vectors of `𝔣₄` and of `𝔢₆` at level -3.

`S` is an `AffineModule` of level `k` for a carrier of dimension 26, so it is a vacuum module of the
affine algebra of `𝔢₆ = 𝔣₄ ⊕ 𝟐𝟔`. The invariant form of `𝔢₆` is `1/24` of its Killing form, and its
restriction to `𝔣₄` is `1/18` of the Killing form of `𝔣₄`. So the currents of `𝔣₄` have the same
level `k`, and the two Sugawara vectors are

  `T(𝔢₆) = (1/(2(k+12))) Σ_a u^a_{-1}u_{a,-1}|0⟩`,  `T(𝔣₄) = (1/(2(k+9))) Σ_a J^a_{-1}J_{a,-1}|0⟩`.

The theorem of this file is that `T(𝔢₆) - T(𝔣₄)` is 0 in the simple quotient exactly for `k = -3`
and for the trivial level `k = 0`. At `k = -3` all positive modes kill the difference. So the image
of `V⁻³(𝔣₄)` in `L₋₃(𝔢₆)` has the conformal vector of `L₋₃(𝔢₆)`, which is what "conformal embedding"
means. The proof is the Casimir computation: the mode `X_{x,1}` maps `T(𝔣₄)` to `Δ X_{x,-1}|0⟩` with
`Δ = 12/(2(k+9))`, the lowest conformal weight of the 𝟐𝟔, and `Δ = 1` for `k = -3`. That this image
is the simple quotient `L₋₃(𝔣₄)`, and the decomposition of `L₋₃(𝔢₆)` into two modules, are not
proved.
-/
import Albert27.CubicE6
import Albert27.NoWeightThree
import Albert27.UniversalE6

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open LinearMap (trace)
open Module (Basis finrank)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

section AffineModuleDecls

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}
  {hE : IsCarrier E} {K M : Type*} [Field K] [Algebra ℝ K] [AddCommGroup M]
  [Module K M] [Module ℝ M] [IsScalarTower ℝ K M] {k : K} (S : AffineModule hE K M k)

/-! ### The positive modes of a square -/

lemma AffineModule.pos_mode {n : ℤ} (hn : 1 ≤ n) (u q : Env hE) :
    S.mode n u (S.mode (-1) q S.vac) =
      if n = 1 then k • ((1 / 24 : ℝ) * killingForm ℝ (Env hE) u q) • S.vac else 0 := by
  rw [S.comm, S.mode_vac n (by omega), map_zero, zero_add, S.mode_vac _ (by omega), zero_add]
  by_cases h : n = 1
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (by omega)]

lemma AffineModule.big_square {n : ℤ} (hn : 2 ≤ n) (u p : Env hE) :
    S.mode n u (S.mode (-1) p (S.mode (-1) p S.vac)) = 0 := by
  have h : killingForm ℝ (Env hE) ⁅u, p⁆ p = 0 := by
    rw [LieModule.traceForm_apply_lie_apply, lie_self, map_zero]
  rw [S.comm, S.pos_mode (by omega), ite_eq_right (by omega), map_zero, zero_add,
    S.pos_mode (by omega), h, mul_zero, zero_smul, smul_zero, ite_self, zero_add,
    ite_eq_right (by omega)]

lemma AffineModule.one_square (u p : Env hE) :
    S.mode 1 u (S.mode (-1) p (S.mode (-1) p S.vac)) = S.mode (-1) ⁅⁅u, p⁆, p⁆ S.vac +
      (2 * k) • S.mode (-1) (((1 / 24 : ℝ) * killingForm ℝ (Env hE) u p) • p) S.vac := by
  have h : S.mode (1 + -1) ⁅u, p⁆ (S.mode (-1) p S.vac) = S.mode (-1) ⁅⁅u, p⁆, p⁆ S.vac := by
    rw [S.comm, S.mode_vac _ (by norm_num), map_zero, zero_add, ite_eq_right (by norm_num),
      add_zero, show (1 + -1 + -1 : ℤ) = -1 by norm_num]
  rw [S.comm, S.pos_mode le_rfl, ite_eq_left rfl, h, ite_eq_left (by norm_num), map_smul,
    LinearMap.map_smul_of_tower, map_smul, LinearMap.smul_apply, Int.cast_one, one_mul]
  module

lemma AffineModule.sum_mode {ι : Type*} [Fintype ι] (n : ℤ) (f : ι → Env hE) (u : M) :
    ∑ i, S.mode n (f i) u = S.mode n (∑ i, f i) u := by
  rw [map_sum, LinearMap.sum_apply]

lemma AffineModule.J_smul (n : ℤ) (r : ℝ) (A : E.kerDefect) (u : M) :
    S.J n (r • A) u = algebraMap ℝ K r • S.J n A u := by
  rw [algebraMap_smul, J, show (Env.mk (r • A) 0 : Env hE) = r • Env.mk A 0 from
    Env.ext (by simp) (by simp), map_smul, LinearMap.smul_apply]; rfl

lemma AffineModule.X_smul (n : ℤ) (r : ℝ) (x : V) (u : M) :
    S.X n (r • x) u = algebraMap ℝ K r • S.X n x u := by
  rw [algebraMap_smul, X, show (Env.mk 0 (r • x) : Env hE) = r • Env.mk 0 x from
    Env.ext (by simp) (by simp), map_smul, LinearMap.smul_apply]; rfl

lemma AffineModule.J_zero (n : ℤ) (u : M) : S.J n 0 u = 0 := by simpa using S.J_smul n 0 0 u

lemma AffineModule.X_zero (n : ℤ) (u : M) : S.X n 0 u = 0 := by simpa using S.X_smul n 0 0 u

/-! ### The two Sugawara vectors -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `Σ_i X_{b_i,-1}X_{b_i,-1}|0⟩`. -/
def AffineModule.sqVec (b : Basis ι ℝ V) : M := ∑ i, S.X (-1) (b i) (S.X (-1) (b i) S.vac)

/-- `Σ_a J_{e_a,-1}J_{e_a,-1}|0⟩`. -/
def AffineModule.sqDer (e : Basis κ ℝ E.kerDefect) : M :=
  ∑ a, S.J (-1) (e a) (S.J (-1) (e a) S.vac)

/-- The Sugawara vector of `𝔣₄` at level `k`. The basis `e` is orthonormal for minus the invariant
form, hence the sign. -/
def AffineModule.sugaF (e : Basis κ ℝ E.kerDefect) : M := -((2 * (k + 9))⁻¹ • S.sqDer e)

/-- The Sugawara vector of `𝔢₆` at level `k`. The basis `b` of `V` is orthonormal for `q`, and the
invariant form is `½q` on `V`, hence the factor 2. -/
def AffineModule.sugaE (b : Basis ι ℝ V) (e : Basis κ ℝ E.kerDefect) : M :=
  (2 * (k + 12))⁻¹ • ((2 : K) • S.sqVec b - S.sqDer e)

variable [DecidableEq ι] [DecidableEq κ] {b : Basis ι ℝ V} {e : Basis κ ℝ E.kerDefect}

omit [Algebra ℝ K] [Module ℝ M] [IsScalarTower ℝ K M] [Module K M] [AddCommGroup M] [Fintype κ]
  [DecidableEq κ] [Field K] in
include hE in
/-- `Σ_i D_{Ab_i,b_i} = 3A` for a derivation `A`. -/
lemma sum_delta_self (hn : finrank ℝ V = 26) (hb : IsONB E b) (A : E.kerDefect) :
    ∑ i, E.delta ((A : Module.End ℝ V) (b i)) (b i) = (3 : ℝ) • (A : Module.End ℝ V) := by
  have := hE.finite
  set T := ∑ i, E.delta ((A : Module.End ℝ V) (b i)) (b i) - (3 : ℝ) • (A : Module.End ℝ V) with hT
  have hTd : T ∈ E.kerDefect := sub_mem (sum_mem fun i _ => delta_mem_kerDefect hE.nondeg _ _)
    (E.kerDefect.smul_mem _ A.2)
  by_contra h0
  have h1 := trace_sq_neg (β := E.B) E.symm hE.pos (der_skew hTd) (sub_ne_zero.2 h0)
  have h2 : trace ℝ V (T * T) = 0 := by
    conv_lhs => rw [show T * T = (∑ i, E.delta ((A : Module.End ℝ V) (b i)) (b i) -
      (3 : ℝ) • (A : Module.End ℝ V)) * T from congrArg (· * T) hT]
    rw [sub_mul, Finset.sum_mul, map_sub, map_sum, smul_mul_assoc, map_smul,
      Finset.sum_congr rfl fun i _ => hE.trace_delta_der _ _ hTd, ← Finset.mul_sum, hn,
      LinearMap.trace_mul_comm ℝ (A : Module.End ℝ V) T, hb.trace (T * (A : Module.End ℝ V))]
    simp only [Module.End.mul_apply, smul_eq_mul]
    norm_num
  linarith

/-- `X_{x,1}` and `J_{A,1}` on `Σ_i X_{b_i,-1}X_{b_i,-1}|0⟩`. -/
lemma AffineModule.one_sqVec (hn : finrank ℝ V = 26) (hb : IsONB E b) (p : Env hE) :
    S.mode 1 p (S.sqVec b) = (3 : K) • S.J (-1) p.der S.vac +
      (k + 6) • S.X (-1) p.vec S.vac := by
  have h1 : ∑ i, ⁅⁅p, (Env.mk 0 (b i) : Env hE)⁆, (Env.mk 0 (b i) : Env hE)⁆ =
      Env.mk ((3 : ℝ) • p.der) ((6 : ℝ) • p.vec) := by
    have e : ∀ i, ⁅⁅p, (Env.mk 0 (b i) : Env hE)⁆, (Env.mk 0 (b i) : Env hE)⁆ =
        Env.mk ⟨E.delta ((p.der : Module.End ℝ V) (b i)) (b i),
          delta_mem_kerDefect hE.nondeg _ _⟩ (E.delta p.vec (b i) (b i)) := fun i => by
      refine Env.ext (Subtype.ext ?_) ?_
      · rw [Env.der_lie, Env.vec_lie]
        simp
      · rw [Env.vec_lie, Env.der_lie]
        simp
    rw [Finset.sum_congr rfl fun i _ => e i]
    refine Env.ext (Subtype.ext ?_) ?_
    · refine Eq.trans ?_ (sum_delta_self (hE := hE) hn hb p.der)
      exact map_sum (E.kerDefect.subtype ∘ₗ LinearMap.fst ℝ E.kerDefect V) _ _
    · refine Eq.trans (map_sum (LinearMap.snd ℝ E.kerDefect V) _ _) ?_
      refine (contr_der_one hE hb p.vec).trans ?_
      rw [hn]; norm_num
  have h2 : ∑ i, ((1 / 24 : ℝ) * killingForm ℝ (Env hE) p (Env.mk 0 (b i))) •
      (Env.mk 0 (b i) : Env hE) = Env.mk 0 ((1 / 2 : ℝ) • p.vec) := by
    have e : ∀ i, (1 / 24 : ℝ) * killingForm ℝ (Env hE) p (Env.mk 0 (b i)) =
        1 / 2 * E.B p.vec (b i) := fun i => by
      rw [show p = Env.mk p.der 0 + Env.mk 0 p.vec from Env.ext (by simp) (by simp), map_add,
        LinearMap.add_apply, Env.killing_der_vec, zero_add, (Env.killing_vec hE _ _).2.2 hn]
      simp
    rw [Finset.sum_congr rfl fun i _ => by rw [e i]]
    refine Env.ext ?_ ?_
    · refine Eq.trans (map_sum (LinearMap.fst ℝ E.kerDefect V) _ _) ?_
      exact Finset.sum_eq_zero fun i _ => smul_zero _
    · refine Eq.trans (map_sum (LinearMap.snd ℝ E.kerDefect V) _ _) ?_
      change ∑ i, (1 / 2 * E.B p.vec (b i)) • b i = (1 / 2 : ℝ) • p.vec
      conv_rhs => rw [← hb.sum_form p.vec, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
  have h3 : ∀ i, S.mode 1 p (S.X (-1) (b i) (S.X (-1) (b i) S.vac)) = _ := fun i =>
    S.one_square p (Env.mk 0 (b i))
  rw [sqVec, map_sum, Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_add_distrib,
    ← Finset.smul_sum, S.sum_mode, S.sum_mode, h1, h2, S.mode_eq, S.mode_eq]
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  simp only [Env.der_mk, Env.vec_mk]
  rw [S.J_smul, S.X_smul, S.X_smul, S.J_zero, map_ofNat, map_ofNat, map_div₀, map_one, map_ofNat]
  module

/-- `X_{x,1}` and `J_{A,1}` on `Σ_a J_{e_a,-1}J_{e_a,-1}|0⟩`. The numbers are the Casimir
eigenvalues 18 and 12 of `𝔣₄` on `𝔣₄` and on the 𝟐𝟔. -/
lemma AffineModule.one_sqDer (hn : finrank ℝ V = 26)
    (he : ∀ i j, -normForm E (e i) (e j) = if i = j then 1 else 0) (p : Env hE) :
    S.mode 1 p (S.sqDer e) = -((2 * (k + 9)) • S.J (-1) p.der S.vac +
      (12 : K) • S.X (-1) p.vec S.vac) := by
  have h1 : ∑ i, ⁅⁅p, (Env.mk (e i) 0 : Env hE)⁆, (Env.mk (e i) 0 : Env hE)⁆ =
      Env.mk ((-18 : ℝ) • p.der) ((-12 : ℝ) • p.vec) := by
    have h : ∀ i, ⁅⁅p, (Env.mk (e i) 0 : Env hE)⁆, (Env.mk (e i) 0 : Env hE)⁆ =
        Env.mk ⁅⁅p.der, e i⁆, e i⁆ ((e i : Module.End ℝ V) ((e i : Module.End ℝ V) p.vec)) :=
      fun i => by
        refine Env.ext (Subtype.ext ?_) ?_
        · rw [Env.der_lie, Env.vec_lie, Env.der_lie]
          have hz : ∀ v : V, E.delta v 0 = 0 := fun v => by ext z; simp [delta_apply]
          simp only [Env.der_mk, Env.vec_mk, hz, add_zero]
          rfl
        · rw [Env.vec_lie, Env.vec_lie]
          simp only [Env.der_mk, Env.vec_mk, map_zero, zero_sub, map_neg, neg_neg]
    rw [Finset.sum_congr rfl fun i _ => h i]
    refine Env.ext ?_ ?_
    · refine (map_sum (LinearMap.fst ℝ E.kerDefect V) _ _).trans ?_
      exact sum_lie_lie hE hn he p.der
    · refine (map_sum (LinearMap.snd ℝ E.kerDefect V) _ _).trans ?_
      change ∑ i, (e i : Module.End ℝ V) ((e i : Module.End ℝ V) p.vec) = (-12 : ℝ) • p.vec
      have h2 := hE.casimir_26 hn e (e.isUnitSMul (w := fun _ => (-1 : ℝ)) fun _ => isUnit_neg_one)
        (fun i j => by
          rw [Basis.isUnitSMul_apply, map_smul, ← he i j]
          change (1 / 18 : ℝ) * (-1 * killingForm ℝ E.kerDefect (e i) (e j)) =
            -(1 / 18 * killingForm ℝ E.kerDefect (e i) (e j))
          ring) p.vec
      simp only [Basis.isUnitSMul_apply, neg_smul, one_smul] at h2
      rw [neg_smul, ← h2, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => (neg_neg _).symm
  have h2 : ∑ i, ((1 / 24 : ℝ) * killingForm ℝ (Env hE) p (Env.mk (e i) 0)) •
      (Env.mk (e i) 0 : Env hE) = Env.mk ((-1 : ℝ) • p.der) 0 := by
    have h : ∀ i, (1 / 24 : ℝ) * killingForm ℝ (Env hE) p (Env.mk (e i) 0) =
        normForm E p.der (e i) := fun i => by
      rw [show p = Env.mk 0 p.vec + Env.mk p.der 0 from Env.ext (by simp) (by simp), map_add,
        LinearMap.add_apply, LieModule.traceForm_comm ℝ (Env hE) (Env hE) (Env.mk 0 p.vec),
        Env.killing_der_vec, zero_add, Env.killing_der, hn]
      change _ = (1 / 18 : ℝ) * killingForm ℝ E.kerDefect _ (e i)
      rw [hE.killing_kerDefect, hn]
      simp only [Env.der_add, Env.der_mk, zero_add]
      norm_num
      ring
    rw [Finset.sum_congr rfl fun i _ => by rw [h i]]
    refine Env.ext ?_ ?_
    · refine (map_sum (LinearMap.fst ℝ E.kerDefect V) _ _).trans ?_
      change ∑ i, normForm E p.der (e i) • e i = (-1 : ℝ) • p.der
      conv_rhs => rw [CurrentModule.onb_expand (β := -normForm E) he p.der]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.neg_apply, LinearMap.neg_apply, neg_smul, one_smul, neg_smul, neg_neg]
    · refine (map_sum (LinearMap.snd ℝ E.kerDefect V) _ _).trans ?_
      exact Finset.sum_eq_zero fun i _ => smul_zero _
  have h3 : ∀ i, S.mode 1 p (S.J (-1) (e i) (S.J (-1) (e i) S.vac)) = _ := fun i =>
    S.one_square p (Env.mk (e i) 0)
  rw [sqDer, map_sum, Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_add_distrib,
    ← Finset.smul_sum, S.sum_mode, S.sum_mode, h1, h2, S.mode_eq, S.mode_eq]
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  simp only [Env.der_mk, Env.vec_mk]
  rw [S.J_smul, S.J_smul, S.X_smul, S.X_zero, map_neg, map_neg, map_neg, map_one, map_ofNat,
    map_ofNat]
  module

/-- The positive modes of the two Sugawara vectors. The first two statements say that `T(𝔢₆)` is the
Sugawara vector of `𝔢₆`, and the third and the fourth that `T(𝔣₄)` is the Sugawara vector for the
currents of `𝔣₄`. On `X_{x,1}` the vector `T(𝔣₄)` gives the lowest conformal weight
`Δ = 12/(2(k+9))` of the 𝟐𝟔. -/
theorem AffineModule.sugawara_modes (hn : finrank ℝ V = 26) (hb : IsONB E b)
    (he : ∀ i j, -normForm E (e i) (e j) = if i = j then 1 else 0) :
    (k ≠ -12 → ∀ p, S.mode 1 p (S.sugaE b e) = S.mode (-1) p S.vac) ∧
    (∀ n, 2 ≤ n → ∀ p, S.mode n p (S.sugaE b e) = 0) ∧
    (k ≠ -9 → ∀ A, S.J 1 A (S.sugaF e) = S.J (-1) A S.vac) ∧
    (∀ n, 2 ≤ n → ∀ p, S.mode n p (S.sugaF e) = 0) ∧
    (k ≠ -9 → ∀ x, S.X 1 x (S.sugaF e) = (12 / (2 * (k + 9))) • S.X (-1) x S.vac) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  have z1 : ∀ n, 2 ≤ n → ∀ p, S.mode n p (S.sqVec b) = 0 := fun n hn p => by
    rw [sqVec, map_sum]
    exact Finset.sum_eq_zero fun i _ => S.big_square hn p _
  have z2 : ∀ n, 2 ≤ n → ∀ p, S.mode n p (S.sqDer e) = 0 := fun n hn p => by
    rw [sqDer, map_sum]
    exact Finset.sum_eq_zero fun i _ => S.big_square hn p _
  have f1 : k ≠ -9 → ∀ p, S.mode 1 p (S.sugaF e) = S.J (-1) p.der S.vac +
      (12 / (2 * (k + 9))) • S.X (-1) p.vec S.vac := fun hk p => by
    have h9 : k + 9 ≠ 0 := fun h => hk (eq_neg_of_add_eq_zero_left h)
    rw [sugaF, map_neg, map_smul, S.one_sqDer hn he, smul_neg, neg_neg, smul_add, smul_smul,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero h9), one_smul, smul_smul, inv_mul_eq_div]
  refine ⟨fun hk p => ?_, fun n h p => ?_, fun hk A => ?_, fun n h p => ?_, fun hk x => ?_⟩
  · have h12 : k + 12 ≠ 0 := fun h => hk (eq_neg_of_add_eq_zero_left h)
    rw [sugaE, map_smul, map_sub, map_smul, S.one_sqVec hn hb, S.one_sqDer hn he,
      show (2 : K) • ((3 : K) • S.J (-1) p.der S.vac + (k + 6) • S.X (-1) p.vec S.vac) -
        -((2 * (k + 9)) • S.J (-1) p.der S.vac + (12 : K) • S.X (-1) p.vec S.vac) =
        (2 * (k + 12)) • (S.J (-1) p.der S.vac + S.X (-1) p.vec S.vac) by module, smul_smul,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero h12), one_smul, ← S.mode_eq]
  · rw [sugaE, map_smul, map_sub, map_smul, z1 n h, z2 n h, smul_zero, sub_zero, smul_zero]
  · rw [J, f1 hk, Env.der_mk, Env.vec_mk, S.X_zero, smul_zero, add_zero]
  · rw [sugaF, map_neg, map_smul, z2 n h, smul_zero, neg_zero]
  · rw [X, f1 hk, Env.der_mk, Env.vec_mk, S.J_zero, zero_add]

variable {F : LinearMap.BilinForm K M}

/-- **Theorem 10.1**, the equality of the conformal vectors. Let `F` be an invariant form with
`(|0⟩,|0⟩) = 1`; its radical is the largest proper submodule. For `k ≠ -9, -12` the image of
`T(𝔢₆) - T(𝔣₄)` in the quotient by the radical is 0 exactly for `k = -3` and for `k = 0`. For
`k = -3` all positive modes of the affine algebra of `𝔢₆` kill the difference. -/
theorem AffineModule.conformal_pair (hF : S.IsInvariant F) (h1 : F S.vac S.vac = 1)
    (hg : S.Generated) (hn : finrank ℝ V = 26) (hb : IsONB E b)
    (he : ∀ i j, -normForm E (e i) (e j) = if i = j then 1 else 0) (h9 : k ≠ -9) (h12 : k ≠ -12) :
    (S.sugaE b e - S.sugaF e ∈ rad F ↔ k = 0 ∨ k = -3) ∧
      (k = -3 → ∀ n, 1 ≤ n → ∀ p, S.mode n p (S.sugaE b e - S.sugaF e) = 0) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  obtain ⟨a1, a2, a3, a4, a5⟩ := S.sugawara_modes hn hb he
  have k9 : k + 9 ≠ 0 := fun h => h9 (eq_neg_of_add_eq_zero_left h)
  have m1 : ∀ p, S.mode 1 p (S.sugaE b e - S.sugaF e) =
      ((k + 3) / (k + 9)) • S.X (-1) p.vec S.vac := fun p => by
    have e1 : (k + 3) / (k + 9) = 1 - 12 / (2 * (k + 9)) := by field_simp; ring
    rw [map_sub, a1 h12, S.mode_eq 1 p, a3 h9, a5 h9, S.mode_eq, e1]
    module
  have m2 : ∀ n, 2 ≤ n → ∀ p, S.mode n p (S.sugaE b e - S.sugaF e) = 0 := fun n h p => by
    rw [map_sub, a2 n h, a4 n h, sub_zero]
  have m3 : ∀ x p n, 1 ≤ n → S.mode n p (S.X (-1) x S.vac) =
      if n = 1 then (k * algebraMap ℝ K (1 / 2 * E.B p.vec x)) • S.vac else 0 := fun x p n h => by
    rw [X, S.pos_mode h]
    split_ifs
    · have hp : killingForm ℝ (Env hE) p (Env.mk 0 x) =
          killingForm ℝ (Env hE) (Env.mk 0 p.vec) (Env.mk 0 x) := by
        conv_lhs => rw [show p = Env.mk p.der 0 + Env.mk 0 p.vec from
          Env.ext (by simp) (by simp)]
        rw [map_add, LinearMap.add_apply, Env.killing_der_vec, zero_add]
      rw [hp, (Env.killing_vec hE _ _).2.2 hn, mul_smul k, algebraMap_smul]
    · rfl
  have z : ∀ n, 1 ≤ n → k = -3 → ∀ p, S.mode n p (S.sugaE b e - S.sugaF e) = 0 := fun n h hk p => by
    rcases h.eq_or_lt with rfl | h
    · have h0 : k + 3 = 0 := by rw [hk, neg_add_cancel]
      rw [m1, h0, zero_div, zero_smul]
    · exact m2 n h p
  have h0 : F S.vac (S.sugaE b e - S.sugaF e) = 0 := by
    have hv := fun p u => form_vac_neg hF (n := -1) (by norm_num) p u
    have i1 : F S.vac (S.sqVec b) = 0 := by
      rw [sqVec, map_sum]; exact Finset.sum_eq_zero fun i _ => hv _ _
    have i2 : F S.vac (S.sqDer e) = 0 := by
      rw [sqDer, map_sum]; exact Finset.sum_eq_zero fun i _ => hv _ _
    rw [sugaE, sugaF, map_sub, map_smul, map_sub, map_smul, map_neg, map_smul, i1, i2]
    simp
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun hk n h => z n h hk⟩
  · obtain ⟨x, hx⟩ : ∃ x : V, x ≠ 0 := by
      have := hE.nontrivial
      exact exists_ne 0
    have r1 := rad_stable hF 1 (Env.mk 0 x) _ (rad_stable hF 1 (Env.mk 0 x) _ h)
    rw [m1, map_smul, m3 _ _ 1 le_rfl, ite_eq_left rfl, smul_smul] at r1
    have r2 := mem_rad.1 r1 S.vac
    rw [map_smul, h1, smul_eq_mul, mul_one, Env.vec_mk] at r2
    have hp : algebraMap ℝ K (1 / 2 * E.B x x) ≠ 0 :=
      (map_ne_zero _).2 (mul_pos one_half_pos (hE.pos x hx)).ne'
    rcases mul_eq_zero.1 r2 with h | h
    · rcases div_eq_zero_iff.1 h with h | h
      · exact .inr (eq_neg_of_add_eq_zero_left h)
      · exact absurd h k9
    · exact .inl ((mul_eq_zero.1 h).resolve_right hp)
  · refine mem_rad_of_pos hF hg h0 fun n hn' p => ?_
    rcases h with h | h
    · rcases hn'.eq_or_lt with rfl | hn'
      · rw [m1]
        refine Submodule.smul_mem _ _ (mem_rad_of_pos hF hg ?_ fun n h' q => ?_)
        · exact form_vac_neg hF (by norm_num) _ _
        · have h0 : k * algebraMap ℝ K (1 / 2 * E.B q.vec p.vec) = 0 := by rw [h, zero_mul]
          rw [m3 _ _ n h', h0, zero_smul, ite_self]
          exact Submodule.zero_mem _
      · rw [m2 n hn']; exact Submodule.zero_mem _
    · rw [z n hn' h]; exact Submodule.zero_mem _

end AffineModuleDecls

open AffineModule

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V} {hE : IsCarrier E}
  {K : Type*} [Field K] [Algebra ℝ K] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] {b : Basis ι ℝ V} {e : Basis κ ℝ E.kerDefect}

/-- **Theorem 10.1**, the equality of the conformal vectors, for the universal module `V^k(𝔢₆)`,
with the operator `L_0`. For `k ≠ -9, -12` the vector `T(𝔢₆) - T(𝔣₄)` lies in a proper submodule,
that is, its image in the simple quotient `L_k(𝔢₆)` is 0, exactly for `k = -3` and for `k = 0`. So
`L₋₃(𝔢₆)` contains a quotient of `V⁻³(𝔣₄)` with the same conformal vector. It is not proved that
this quotient is `L₋₃(𝔣₄)`, and the decomposition of `L₋₃(𝔢₆)` is not proved. The central charges
are in `negative_level`. Orthonormal bases `b` and `e` exist by `IsCarrier.exists_onb` and
`exists_onb_der`. -/
theorem univ_conformal_pair (hn : finrank ℝ V = 26) (hb : IsONB E b)
    (he : ∀ i j, -normForm E (e i) (e j) = if i = j then 1 else 0) {k : K} (h9 : k ≠ -9)
    (h12 : k ≠ -12) :
    ∃ D : Module.End K (Vk hE K k), (univ hE K k).IsEnergy D ∧
      ((∃ N : Submodule K (Vk hE K k), (univ hE K k).Stable N ∧ (∀ u ∈ N, D u ∈ N) ∧
        (univ hE K k).vac ∉ N ∧ (univ hE K k).sugaE b e - (univ hE K k).sugaF e ∈ N) ↔
          k = 0 ∨ k = -3) ∧
      (k = -3 → ∀ n, 1 ≤ n → ∀ p,
        (univ hE K k).mode n p ((univ hE K k).sugaE b e - (univ hE K k).sugaF e) = 0) := by
  obtain ⟨hg, ⟨D, hD⟩, F, f1, f2, -⟩ := univ_properties hE K k
  obtain ⟨n1, n2⟩ := (univ hE K k).conformal_pair f1 f2 hg hn hb he h9 h12
  obtain ⟨r1, r2, r3, r4⟩ := rad_maximal f1 hg hD f2
  exact ⟨D, hD, ⟨fun ⟨N, i1, i2, i3, i4⟩ => n1.1 (r4 N i1 i2 i3 i4),
    fun h => ⟨rad F, r1, r2, r3, n1.2 h⟩⟩, n2⟩

end

end Albert27
