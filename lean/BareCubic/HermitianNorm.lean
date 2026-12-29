/-
The norm of the Albert algebras in the coordinates of a hermitian `3 × 3` matrix, for the models of
the paper "Eiconal Algebras in Dimension Twenty-Six" over a symmetric composition `(C, n, P)`. For
the octonions `P(x, y)` is the conjugate of `xy`, so `2 n(P(x₁, x₂), x₃)` is the trace of
`(x₁ x₂) x₃`.
-/
import EiconalAlgebra.HermitianModel

namespace BareCubic

open EiconalAlgebra

/-- The norm of the hermitian matrix with the diagonal `r + a, r + b, r - a - b` and the entries
`x, y, w`. -/
theorem hermModel_norm {k C : Type*} [Field k] [CharZero k] [AddCommGroup C] [Module k C]
    (S : SymComp k C) (r a b : k) (x y w : C) :
    (hermModel S).norm ⟨r, a, b, x, y, w⟩ = (r + a) * (r + b) * (r - a - b) -
      (r + a) * S.n x x - (r + b) * S.n y y - (r - a - b) * S.n w w + 2 * S.n (S.P x y) w := by
  have hB : ∀ u v, (hermModel S).B u v = hermForm S u v := fun _ _ => rfl
  have hm : ∀ u v, (hermModel S).mul u v = hermMul S u v := fun _ _ => rfl
  have c1 : S.n (S.P y w) x = S.n (S.P x y) w := by rw [S.cyc x, S.symm]
  have c2 : S.n (S.P w x) y = S.n (S.P x y) w := by rw [S.cyc, S.symm]
  rw [EiconalAlgebra.norm, MetricAlgebra.C_def]
  simp only [hB, hm, hermMul_apply, hermForm_apply, map_add, map_sub, map_smul,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, c1, c2]
  field_simp
  ring

end BareCubic
