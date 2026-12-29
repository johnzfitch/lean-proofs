/-
"Albert 27", Theorem 10.1: the **26** at conformal weight one in the vacuum module of `𝔢₆`.

The theorem says that `L₋₃(𝔢₆) ≅ L₋₃(𝔣₄) ⊕ L₋₃(𝔣₄; ω₄)`, where the second summand has the top
component **26** and the lowest conformal weight `Δ₂₆(-3) = 1`, and that the finite decomposition
is `𝔢₆ = 𝔣₄ ⊕ 26`. This file proves what this says about the vectors of weight one.

`S` is an `AffineModule` of level `k` for a carrier of dimension 26, so it is a vacuum module of
the affine algebra of `𝔢₆ = 𝔣₄ ⊕ 26`, for example `V^k(𝔢₆)` or `L_k(𝔢₆)`. `AffineModule.top_26`:
the vectors `X_{x,-1}|0⟩`, `x ∈ V`, are a top component of type **26** for the currents of `𝔣₄`.
The zero modes act on them as on `V`, the positive modes of `𝔣₄` kill them, and they have
conformal weight 1. `AffineModule.top_26_weight`: the zero mode of the Sugawara vector of `𝔣₄` has
the value `6/(k + 9)` on them, and this is the conformal weight 1 only for `k = -3`.

That the currents of `𝔣₄` generate from these vectors a simple module, and that `L₋₃(𝔢₆)` is the
sum of this module and of the image of `V⁻³(𝔣₄)`, is not proved.
-/
import Albert27.ConformalPair
import Albert27.LocalExtension

namespace Albert27

open EiconalAlgebra
open EiconalAlgebra.MetricAlgebra
open Module (Basis finrank)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : EiconalAlgebra ℝ V}
  {hE : IsCarrier E} {K M : Type*} [Field K] [Algebra ℝ K] [AddCommGroup M]
  [Module K M] [Module ℝ M] [IsScalarTower ℝ K M] {k : K} (S : AffineModule hE K M k)

/-- **Theorem 10.1**, the top component of the second summand. In a vacuum module of the affine
algebra of `𝔢₆ = 𝔣₄ ⊕ 26`, at every level, the vectors `X_{x,-1}|0⟩` with `x ∈ V` are a top
component of type **26** for the currents of `𝔣₄`: `J_{A,0}X_{x,-1}|0⟩ = X_{Ax,-1}|0⟩`, the modes
`J_{A,n}` with `n > 0` kill them, and an operator `L_0` with `[L_0, u_n] = -n u_n` and
`L_0|0⟩ = 0` has the value 1 on them. -/
theorem AffineModule.top_26 :
    (∀ (A : E.kerDefect) (x : V),
      S.J 0 A (S.X (-1) x S.vac) = S.X (-1) ((A : Module.End ℝ V) x) S.vac) ∧
    (∀ n : ℤ, 0 < n → ∀ (A : E.kerDefect) (x : V), S.J n A (S.X (-1) x S.vac) = 0) ∧
    ∀ D, S.IsEnergy D → ∀ x : V, D (S.X (-1) x S.vac) = S.X (-1) x S.vac := by
  refine ⟨fun A x => ?_, fun n hn A x => ?_, fun D hD x => ?_⟩
  · have e : ⁅(Env.mk A 0 : Env hE), (Env.mk 0 x : Env hE)⁆ =
        Env.mk 0 ((A : Module.End ℝ V) x) := by
      rw [Env.lie_def]
      refine Env.ext (Subtype.ext ?_) (by simp)
      ext z
      simp [delta_apply]
    rw [AffineModule.J, AffineModule.X, S.comm, S.mode_vac 0 le_rfl, map_zero, zero_add, e,
      ite_eq_right (by norm_num), add_zero]
    rfl
  · rw [AffineModule.J, AffineModule.X, S.pos_mode (by omega), Env.killing_der_vec, mul_zero,
      zero_smul, smul_zero, ite_self]
  · rw [AffineModule.X, hD.1, hD.2, map_zero, zero_sub, Int.cast_neg, Int.cast_one, neg_smul,
      one_smul, neg_neg]

/-- **Theorem 10.1**, the lowest conformal weight `Δ₂₆(-3) = 1`. Let `n = 26`, let `X`, `Y` be
dual bases of `𝔣₄ = Der(J)` for the form with `h^∨ = 9`, and let `L_0` be the zero mode of the
Sugawara vector of `𝔣₄` on the vectors that the positive modes of `𝔣₄` kill. Then `L_0` has the
value `6/(k + 9)` on the vectors `X_{x,-1}|0⟩`. If it agrees there with the operator `L_0` of
`𝔢₆`, which has the value 1, and one of these vectors is not 0, then `k = -3`. -/
theorem AffineModule.top_26_weight (hn : finrank ℝ V = 26) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (X Y : Basis κ ℝ E.kerDefect)
    (hXY : ∀ a b, normForm E (X a) (Y b) = if a = b then 1 else 0) (L0 : Module.End K M)
    (hk : k + 9 ≠ 0)
    (hsug : ∀ u, (∀ n : ℤ, 0 < n → ∀ B, S.J n B u = 0) →
      (2 * (k + 9)) • L0 u = ∑ a, S.J 0 (Y a) (S.J 0 (X a) u)) :
    (∀ x : V, L0 (S.X (-1) x S.vac) = (6 / (k + 9)) • S.X (-1) x S.vac) ∧
      ∀ D, S.IsEnergy D → ∀ x : V, S.X (-1) x S.vac ≠ 0 →
        L0 (S.X (-1) x S.vac) = D (S.X (-1) x S.vac) → k = -3 := by
  obtain ⟨t1, t2, t3⟩ := S.top_26
  let τ : V →ₗ[ℝ] M :=
    { toFun := fun x => (S.toVacuum hn).X (-1) x S.vac
      map_add' := fun x y => by rw [map_add, LinearMap.add_apply]
      map_smul' := fun r x => by rw [map_smul, LinearMap.smul_apply]; rfl }
  have h1 : ∀ x : V, L0 (S.X (-1) x S.vac) = (6 / (k + 9)) • S.X (-1) x S.vac := fun x =>
    hE.top_vector_weight hn X Y hXY (S.toVacuum hn).J L0 hk hsug τ t1 t2 x
  refine ⟨h1, fun D hD x hx h => ?_⟩
  rw [h1, t3 D hD] at h
  have h' : (6 / (k + 9) - 1) • S.X (-1) x S.vac = 0 := by rw [sub_smul, one_smul, h, sub_self]
  have h2 := (smul_eq_zero.1 h').resolve_right hx
  field_simp at h2
  linear_combination -h2

end Albert27
