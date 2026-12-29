# Limit-Circle Jacobi Matrices in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *Bohr–Sommerfeld Asymptotics for Limit-Circle
Jacobi Matrices* ([`limit-circle-jacobi-asymptotics/spectral_limit_circle.tex`](https://github.com/johnzfitch/limit-circle-jacobi-asymptotics)).

This library is a beginning. It has the definitions of Section 2 and the identities (3), (4), (8) and (9) about them. No
theorem on eigenvalues is proved. Names about a Jacobi matrix are in the namespace `LimitCircle.Jacobi`. `CORRESPONDENCE.md` prints the Lean statements next to the paper's statements.

## Statements

The numbers are those of the PDF.

| Paper | Lean | File |
|---|---|---|
| Section 2.1, the Jacobi equation (2) and the regular solution | `Jacobi`, `SolvesAt`, `reg`; `solvesAt_reg`, `eq_reg_of_solvesAt`, `eq_of_solvesAt` | `Basic.lean` |
| Equation (3), the Wronskian is constant; the Green identity | `W_succ`, `W_eq_W_zero`; `W_succ_sub`, `W_zero`, `W_succ_sub_of_solvesAt`, `W_succ_sub_of_solvesAt_zeroDiag`, `W_reg_reg` | `Basic.lean` |
| Equation (4), the solutions `P` and `R` at `λ = 0`, `a_{2m+1} P_{2m} R_{2m+1} = 1`, `W(P, R) = 1` | `P_even`, `R_odd`, `P_odd`, `R_even`, `a_mul_P_mul_R`, `W_P_R`; `solvesAt_P`, `solvesAt_R`, `eq_P_R_of_solvesAt` | `Basic.lean` |
| The limit-circle condition, on the solutions at `λ = 0` | `IsLimitCircle`, `IsLimitCircle₀`; `isLimitCircle₀_iff` | `Basic.lean` |
| Hypotheses 2.2 and 2.3 and the links of Proposition 2.1; that this class contains Hypothesis 2.1; an example | `SlowlyVarying`, `SmallDiagonal`, `Dimerised`; `dimerised_of_hypD`, `slowlyVarying_of_bound`; `exists_dimerised` | `Basic.lean` |
| Proposition 2.1(c), only `W(P̃, R̃) = 1` | `W_Pt_Rt` | `Basic.lean` |
| Equation (8), the ratio of consecutive blocks | `exp_two_mul_eps`, `a_mul_P_sq_succ` | `Basic.lean` |
| Section 2.3, the canonical increment of an angle: range, sign and continuity for shears | `incr`, `mulVec_cos_sin`; `incr_shearL`, `incr_shearU`, `incr_shearL_mem_Ioo`, `incr_shearU_mem_Ioo`, `incr_shearL_pos_iff`, `incr_shearL_neg_iff`, `incr_shearU_pos_iff`, `incr_shearU_neg_iff`, `continuous_incr_shearL`, `continuous_incr_shearU` | `Basic.lean` |
| Equation (9), the shear weights, the partial phases `ψ_k` and the phase `ψ` | `gam`, `shear`, `vec`, `psiPartial`, `psi`; `gam_eq`, `vec_ne_zero`, `vec_eq_smul` | `Basic.lean` |

## Where the formal statement differs from the paper

- **No operator.** All statements are about real sequences that solve the three-term recurrence. The operator `J_min` on `ℓ²` and its
  self-adjoint extensions are not defined. "Limit-circle" means here that every solution at `λ = 0` is square-summable. That this is
  the case in which `J_min` is not self-adjoint is Weyl's alternative, which the paper cites.
- **The normalised solutions.** `ϖ` is any positive number here. The limit by which the paper defines it is not proved to exist.
- **The phase** `ψ` is defined as a limit of the partial phases. That the limit exists is not proved.
- **The sign of the increment.** The paper says that `δ_S` has the sign of `γ`. Exactly, it has the sign of `γ cos²ϑ` for `L(γ)` and of
  `γ sin²ϑ` for `U(γ)`, so it is `0` where the cosine, or the sine, is `0`.

## Not formalized

- Proposition 2.1, except for the Wronskian in (c), and Theorem 2.2, the exact count of the eigenvalues.
- The quantities of equations (5) to (7).
- Sections 3 to 11 and the appendices: the block rotation, the turning region, the Bohr–Sommerfeld rules, the rates, and the
  applications to moment problems.

## Trust

Every theorem in `CORRESPONDENCE.md` was checked with `#print axioms`. They depend only on
`propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no
`sorry`, and no check is delegated to compiled code.
