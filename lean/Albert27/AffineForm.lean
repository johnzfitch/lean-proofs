/-
"Albert 27", Sections 9 and 10 (Theorems 9.9, 10.2, 10.3), second part: the Virasoro modes of the
cubic, its norm, and the radical of the invariant form.

The setting is that of `Affine.lean`. For an invariant form with `(|0⟩,|0⟩) = 1` we compute
`(Ŵ,Ŵ)` for every carrier. For the converse in Theorem 10.2 the paper counts invariants with the
branching rules of `F₄`. Here the proof is direct. A vector lies in the radical if it is orthogonal
to the vacuum and all its positive modes lie in the radical. At `k = -6` the positive modes of `Ŵ`
are 0. At `k = -3` they are 0 or multiples of `Σ_j X_{-1}(x * e_j)X_{-1}(e_j)|0⟩`, and the positive
modes of these vectors are 0. At `k = 0` the vectors `X_{-1}(x)|0⟩` lie in the radical. The first
mode `J_1(A)` of the middle vector is 0 by the trace identity of `DerTrace.lean`.
-/
import Albert27.Affine

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)
open LinearMap (trace)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

section VacuumModuleDecls

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}
  {hE : IsCarrier E} {K M : Type*} [Field K] [Algebra ℝ K] [AddCommGroup M]
  [Module K M] [Module ℝ M] [IsScalarTower ℝ K M] {ℓ : K} (S : VacuumModule hE K M ℓ)
  {ι : Type*} [Fintype ι] {b : Basis ι ℝ V}

/-! ### The Virasoro modes -/

section Virasoro

omit [Fintype ι] in
lemma VacuumModule.cSum_smul [Fintype ι] (r : ℝ) (f : V → V → V → M) :
    cSum E b (fun u v w => r • f u v w) = r • cSum E b f := by
  simp only [cSum, Finset.smul_sum, smul_comm r]

variable {L : ℤ → Module.End K M}
  (hL : ∀ n, -1 ≤ n → ∀ m x u, L n (S.X m x u) = S.X m x (L n u) - (m : K) • S.X (m + n) x u)
  (h0 : ∀ n, -1 ≤ n → L n S.vac = 0)

include hL h0

omit [Fintype ι] in
lemma VacuumModule.vir_one {n : ℤ} (hn : -1 ≤ n) (w : V) :
    L n (S.X (-1) w S.vac) = S.X (-1 + n) w S.vac := by
  rw [hL n hn, h0 n hn, map_zero, zero_sub]
  push_cast; module

lemma VacuumModule.vir_two {n : ℤ} (hn : -1 ≤ n) (v w : V) : L n (S.two v w) =
    S.X (-1) v (S.X (-1 + n) w S.vac) + S.X (-1 + n) v (S.X (-1) w S.vac) := by
  rw [two, hL n hn, S.vir_one hL h0 hn]
  push_cast; module

lemma VacuumModule.vir_three {n : ℤ} (hn : -1 ≤ n) (u v w : V) : L n (S.three u v w) =
    S.X (-1) u (S.X (-1) v (S.X (-1 + n) w S.vac)) +
      S.X (-1) u (S.X (-1 + n) v (S.X (-1) w S.vac)) + S.X (-1 + n) u (S.two v w) := by
  rw [three, hL n hn, S.vir_two hL h0 hn, map_add]
  push_cast; module

/-- **Theorem 9.9 (ii)**, the Virasoro part, for every carrier: `L_0 Ŵ = 3Ŵ` and `L_n Ŵ = 0` for
`n ≥ 1`. The operators `L_n`, `n ≥ -1`, are assumed to have the brackets of a conformal vector with
the modes of the currents and to kill the vacuum. -/
theorem VacuumModule.vir_cubic [DecidableEq ι] (hb : IsONB E b) : L 0 (S.cubic b) =
    (3 : K) • S.cubic b ∧
    ∀ n, 1 ≤ n → L n (S.cubic b) = 0 := by
  have := hE.finite
  constructor
  · rw [S.map_cubic]
    have : ∀ u v w, L 0 (S.three u v w) = (3 : ℝ) • S.three u v w := fun u v w => by
      rw [S.vir_three hL h0 (by norm_num), add_zero]
      simp only [three, two]
      module
    simp only [this]
    rw [cSum_smul, cubic, smul_comm (3 : K), ← algebraMap_smul K (3 : ℝ), map_ofNat]
  · intro n hn
    rw [S.map_cubic]
    rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | h3
    · have key : ∀ u v w, L 1 (S.three u v w) =
          S.X (-1) u (S.J (-1) (innerDer hE v w) S.vac) +
          S.X (-2) (E.delta u v w) S.vac + S.X (-1) w (S.J (-1) (innerDer hE u v) S.vac) +
          S.X (-1) v (S.J (-1) (innerDer hE u w) S.vac) := fun u v w => by
        rw [S.vir_three hL h0 (by norm_num), neg_add_cancel, S.X_vac 0 le_rfl, map_zero, map_zero,
          zero_add, S.X_zero_one, S.X_zero_two]
        abel
      have p1 : cSum E b (fun u v w => S.X (-1) w (S.J (-1) (innerDer hE u v) S.vac)) = 0 :=
        cSum_alt fun u v w => by
          rw [innerDer_swap, map_neg, LinearMap.neg_apply, map_neg]
      have p2 : cSum E b (fun u v w => S.X (-1) v (S.J (-1) (innerDer hE u w) S.vac)) = 0 := by
        rw [cSum_swap', p1]
      have p3 : cSum E b (fun u v w => S.X (-1) u (S.J (-1) (innerDer hE v w) S.vac)) = 0 := by
        rw [cSum_swap, p2]
      have p4 : cSum E b (fun u v w => S.X (-2) (E.delta u v w) S.vac) = 0 :=
        cSum_alt fun u v w => by
          rw [E.delta_swap, LinearMap.neg_apply, map_neg, LinearMap.neg_apply]
      simp only [key]
      rw [cSum_add, cSum_add, cSum_add, p1, p2, p3, p4, add_zero, add_zero, add_zero, smul_zero]
    · have key : ∀ u v w, L 2 (S.three u v w) = ℓ • E.B v w • S.X (-1) u S.vac +
          S.X (-1) (E.delta u v w) S.vac + ℓ • E.B u v • S.X (-1) w S.vac +
          ℓ • E.B u w • S.X (-1) v S.vac := fun u v w => by
        rw [S.vir_three hL h0 (by norm_num), show (-1 : ℤ) + 2 = 1 by norm_num, S.X_vac 1 (by simp),
          map_zero, map_zero, zero_add, S.X_one le_rfl, ite_eq_left rfl, S.X_one_two, map_smul,
          LinearMap.map_smul_of_tower]
        abel
      have p1 : cSum E b (fun u v w => ℓ • E.B u v • S.X (-1) w S.vac) = 0 := by
        have lin : ∀ u w, IsLinearMap ℝ fun v => ℓ • E.B u v • S.X (-1) w S.vac := fun u w =>
          ⟨fun x y => by rw [map_add, add_smul, smul_add], fun a x => by
            rw [map_smul, smul_eq_mul, mul_smul, smul_comm ℓ a]⟩
        rw [cSum_mid hb lin, Finset.sum_comm]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [← Finset.smul_sum, ← Finset.sum_smul]
        have h : ∑ i, E.B (b i) (E.mul (b i) (b l)) = E.B (∑ i, E.mul (b i) (b i)) (b l) := by
          rw [map_sum, LinearMap.sum_apply]
          exact Finset.sum_congr rfl fun i _ => (E.assoc_form _ _ _).symm
        rw [h, contr_zero hE hb, map_zero, LinearMap.zero_apply, zero_smul, smul_zero]
      have p2 : cSum E b (fun u v w => ℓ • E.B u w • S.X (-1) v S.vac) = 0 := by
        rw [cSum_swap', p1]
      have p3 : cSum E b (fun u v w => ℓ • E.B v w • S.X (-1) u S.vac) = 0 := by
        rw [cSum_swap, p2]
      have p4 : cSum E b (fun u v w => S.X (-1) (E.delta u v w) S.vac) = 0 :=
        cSum_alt fun u v w => by
          rw [E.delta_swap, LinearMap.neg_apply, map_neg, LinearMap.neg_apply]
      simp only [key]
      rw [cSum_add, cSum_add, cSum_add, p1, p2, p3, p4, add_zero, add_zero, add_zero, smul_zero]
    · have key : ∀ u v w, L n (S.three u v w) = 0 := fun u v w => by
        rw [S.vir_three hL h0 (by omega), S.X_vac _ (by omega), map_zero, map_zero, zero_add,
          S.X_one (by omega), ite_eq_right (by omega), map_zero, zero_add, S.X_big_two (by omega)]
      simp only [key]
      rw [cSum_zero, smul_zero]

end Virasoro

/-! ### The norm -/

section Norm

variable [DecidableEq ι] (hb : IsONB E b)

include hb

/-- `Σ c(e_i,e_j,e_l)² = n(n+2)/12`. -/
lemma VacuumModule.sum_c_sq (hE : IsCarrier E) : cSum E b (fun u v w => E.c u v w) =
    (finrank ℝ V : ℝ) * ((finrank ℝ V : ℝ) + 2) / 12 := by
  have := hE.finite
  have h : ∀ i, ∑ j, ∑ l, E.c (b i) (b j) (b l) • E.c (b i) (b j) (b l) =
      ((finrank ℝ V : ℝ) + 2) / 12 := fun i => by
    have := contr_gram hE hb (b i) (b i)
    rw [hb, ite_eq_left rfl, mul_one] at this
    exact this
  rw [cSum, Finset.sum_congr rfl fun i _ => h i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_eq b]
  ring

/-- The norm of the cubic, for every carrier and every form `F` for which `-X_1(x)` is the adjoint
of `X_{-1}(x)`: `(Ŵ,Ŵ) = -(ℓ/6)(ℓ/2 + (n-2)/16)(2ℓ + (n-2)/8) n(n+2)/12`. This is the formula of
Remark 10.1 (third comment). -/
theorem VacuumModule.norm_cubic {F : LinearMap.BilinForm K M}
    (hF : ∀ x u v, F (S.X (-1) x u) v = -F u (S.X 1 x v)) (h1 : F S.vac S.vac = 1) :
    F (S.cubic b) (S.cubic b) = -(ℓ / 6 *
      (ℓ / 2 + algebraMap ℝ K (((finrank ℝ V : ℝ) - 2) / 16)) *
      (2 * ℓ + algebraMap ℝ K (((finrank ℝ V : ℝ) - 2) / 8)) *
      algebraMap ℝ K ((finrank ℝ V : ℝ) * ((finrank ℝ V : ℝ) + 2) / 12)) := by
  set κ := (ℓ / 2 + algebraMap ℝ K (((finrank ℝ V : ℝ) - 2) / 16)) *
    (2 * ℓ + algebraMap ℝ K (((finrank ℝ V : ℝ) - 2) / 8)) with hκ
  have key : ∀ u v w, F (S.three u v w) (S.cubic b) = -(κ * ℓ) * algebraMap ℝ K (E.c u v w) :=
    fun u v w => by
      rw [three, hF, two, hF, hF, S.X_one_X_one_cubic hb, map_smul, S.X_one le_rfl,
        ite_eq_left rfl, map_smul, map_smul, ← algebraMap_smul K (E.B _ _), map_smul, h1, E.symm]
      simp only [smul_eq_mul, MetricAlgebra.c]
      ring
  have h2 : ∀ y, F (S.cubic b) y = (6 : ℝ)⁻¹ • cSum E b fun u v w => F (S.three u v w) y :=
    fun y => by
      rw [cubic, LinearMap.map_smul_of_tower, LinearMap.smul_apply]
      congr 1
      exact cSum_map ((LinearMap.flip F y).restrictScalars ℝ) _
  have h3 : cSum E b (fun u v w => -(κ * ℓ) * algebraMap ℝ K (E.c u v w)) =
      -(κ * ℓ) * algebraMap ℝ K (cSum E b fun u v w => E.c u v w) :=
    (cSum_map (LinearMap.mulLeft ℝ (-(κ * ℓ)) ∘ₗ Algebra.linearMap ℝ K)
      (fun u v w => E.c u v w)).symm
  rw [h2]
  simp only [key]
  rw [h3, sum_c_sq hb hE, Algebra.smul_def, map_inv₀, map_ofNat, hκ]
  field_simp

end Norm

/-! ### The radical of an invariant form -/

section Radical

variable [DecidableEq ι] (hb : IsONB E b)

include hb

/-- `J_1(A)` kills `Σ_j X_{-1}(x * e_j)X_{-1}(e_j)|0⟩` in dimension 26. -/
lemma VacuumModule.J_one_pairSum (hn : finrank ℝ V = 26) (A : E.kerDefect) (x : V) :
    S.J 1 A (S.pairSum b x) = 0 := by
  have hsk : ∀ x y, E.B ((A : Module.End ℝ V) x) y = E.B x ((-(A : Module.End ℝ V)) y) :=
    fun x y => by rw [der_skew A.2, LinearMap.neg_apply, map_neg]
  let g : V → V → M := fun u v => S.J (-1) (innerDer hE u v) S.vac
  have g1 : ∀ v, IsLinearMap ℝ fun u => g u v := fun v =>
    lin_comp (S.lin_J (-1) S.vac) ((innerDer hE).flip v)
  have g2 : ∀ u, IsLinearMap ℝ (g u) := fun u => lin_comp (S.lin_J (-1) S.vac) (innerDer hE u)
  -- `Σ D_{A(x * e_j), e_j} = Σ D_{Ae_j, x * e_j}`
  have h1 := sum_move hb g1 g2 (A := (A : Module.End ℝ V) ∘ₗ E.L x)
    (A' := E.L x ∘ₗ (-(A : Module.End ℝ V))) fun u v => by
      rw [LinearMap.comp_apply, hsk]; exact E.mul_adj x u _
  have h2 := sum_move hb (g := fun u v => g u (E.mul x v)) (fun v => g1 _)
    (fun u => lin_comp (g2 u) (E.L x)) hsk
  have h3 : ∑ i, g ((A : Module.End ℝ V) (b i)) (E.mul x (b i)) = 0 := by
    have h := map_sum ((S.lin_J (-1) S.vac).mk')
      (fun i => innerDer hE ((A : Module.End ℝ V) (b i)) (E.mul x (b i))) Finset.univ
    rw [show ∑ i, innerDer hE ((A : Module.End ℝ V) (b i)) (E.mul x (b i)) = 0 from
      Subtype.ext (by
        refine Eq.trans ?_ (hE.sum_delta_der hn hb x A.2)
        simp only [AddSubmonoidClass.coe_finsetSum, innerDer_coe]), map_zero] at h
    exact h.symm
  rw [pairSum, map_sum]
  simp only [S.J_one_two]
  exact h1.trans (h2.symm.trans h3)

/-- All positive modes of `Σ_j X_{-1}(x * e_j)X_{-1}(e_j)|0⟩` other than `X_1(y)` are 0 in
dimension 26. -/
lemma VacuumModule.pos_pairSum (hn : finrank ℝ V = 26) (x : V) :
    (∀ n, 1 ≤ n → ∀ A, S.J n A (S.pairSum b x) = 0) ∧
      ∀ n, 2 ≤ n → ∀ y, S.X n y (S.pairSum b x) = 0 := by
  have := hE.finite
  refine ⟨fun n h A => ?_, fun n h y => ?_⟩
  · rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | h
    · exact S.J_one_pairSum hb hn A x
    · rw [pairSum, map_sum]
      simp only [S.J_big_two h]
      by_cases h2 : n = 2
      · simp only [h2, ite_true]
        have e : ∑ i, E.B ((A : Module.End ℝ V) (E.mul x (b i))) (b i) = 0 := by
          rw [← hE.trace_mul_der x A.2, LinearMap.trace_mul_comm, hb.trace]
          rfl
        rw [← Finset.smul_sum, ← Finset.sum_smul, e, zero_smul, smul_zero]
      · simp only [h2, ite_false, Finset.sum_const_zero]
  · rw [pairSum, map_sum]
    exact Finset.sum_eq_zero fun i _ => S.X_big_two h _ _ _

/-- **Theorem 10.3**, first sentence, in the notation of this file: for `ℓ = -3`, that is `k = -6`,
all positive modes of the currents kill `Ŵ`. -/
theorem VacuumModule.singular_cubic (hn : finrank ℝ V = 26) (hℓ : ℓ = -3) :
    (∀ n, 1 ≤ n → ∀ A, S.J n A (S.cubic b) = 0) ∧
      ∀ n, 1 ≤ n → ∀ x, S.X n x (S.cubic b) = 0 := by
  refine ⟨fun n h A => ?_, fun n h x => ?_⟩
  · rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | h
    · exact S.J_one_cubic hb hn A
    · exact S.J_two_cubic hb hn A
    · exact S.J_big_cubic h A
  · rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | h
    · rw [S.X_one_cubic hb, hn]
      have e : (ℓ / 2 + algebraMap ℝ K ((((26 : ℕ) : ℝ) - 2) / 16) : K) = 0 := by
        rw [hℓ, show (((26 : ℕ) : ℝ) - 2) / 16 = 3 / 2 by norm_num, map_div₀, map_ofNat, map_ofNat]
        ring
      rw [e, zero_smul]
    · exact S.X_two_cubic hb x
    · exact S.X_three_cubic hb x
    · exact S.X_big_cubic h x

end Radical

end VacuumModuleDecls

end

end Albert27
