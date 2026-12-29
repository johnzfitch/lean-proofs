# Rotation, Dilation, Shear in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *Rotation, Dilation, Shear*
([`rotation-dilation-shear/rotation-dilation-shear.tex`](https://github.com/johnzfitch/rotation-dilation-shear)).

All numbered results of the paper are proved. `CORRESPONDENCE.md` prints the Lean statements next to the
paper's statements.

## Statements

| Paper | Lean | File |
|---|---|---|
| eq. (1) and the text after it: one frame for both laws exists locally exactly when the curvature vanishes | `exists_isFrame_iff` | `Frame.lean` |
| Section 1, "the metaplectic lift is parallel": the cover `Mp₂(ℝ) → SL₂(ℝ)` | `proj₂`, `isCoveringMap_proj₂`, `proj₂_eq_one_iff`, `phi_sq` | `Metaplectic.lean` |
| Section 1, the lift of a frame and of the two transports | `exists_lift_frame`, `transports_lift`, `lifts_commute_step`, `lifts_commute_iff` | `Metaplectic.lean` |
| Section 1, the lifts of rotation, dilation and shear | `exists_lift_subgroup`, `liftExp_R`, `liftExp_R_turn`, `liftExp_D`, `liftExp_S` | `Metaplectic.lean` |
| eq. (2)–(3), the basis `(R, D, S)` of `𝔰𝔩₂(ℝ)` | `trace_eq_zero_iff` | `Basis.lean` |
| Section 2, the one-parameter subgroups | `exp_R`, `exp_D`, `exp_S` | `Basis.lean` |
| Section 4, RoPE, ALiBi, layer recurrence | `rope`, `alibi`, `uniform_rescaling` | `Basis.lean` |
| Proposition 5.1, structure constants | `lie_D_S`, `lie_R_S`, `lie_D_R` | `Basis.lean` |
| Section 6, the curvature and its three components | `curvature`, `curvature_comb`, `curvature_eq_comb` | `Holonomy.lean`, `Basis.lean` |
| Theorem 6.1, commutation diagnostic, and the expansion in its proof | `Transports.commutation_diagnostic`, `Transports.holonomy_isLittleO` | `Holonomy.lean` |
| eq. for locally constant fits | `curvature_const` | `Holonomy.lean` |
| Section 7 and Corollary 7.1, shear emergence | `worked_example`, `shear_emergence` | `Basis.lean` |
| Definition 8.1, `exp(tR)` acts as `e^{it}` | `toC_exp_R` | `Scalar.lean` |
| Proposition 8.2, shear blind spot | `shear_blind_spot` | `Scalar.lean` |
| The rates `i`, `e^{-2iφ}`, `(i/2)(1 - e^{-2iφ})` and their averages | `rates`, `hasDerivAt_log_read`, `average_rate` | `Scalar.lean` |
| Corollary 8.3, the order mismatch | `order_mismatch_first_axis` | `Scalar.lean` |
| Corollary 8.3, mixed coefficients are not curvature | `mixed_coefficient` | `Scalar.lean` |
| The example `Vₙ = D`, `Vₗ = S` | `curvature_missed` | `Scalar.lean` |
| The second probe | `order_mismatch_second_axis`, `two_probes` | `Scalar.lean` |

## Where the formal statement differs from the paper

- **What a transport is.** The paper writes a step as `1 + ε V + O(ε²)`. Here a step is a
  solution of `∂P = P V` that starts at the identity (`IsTransport`), and the expansion is
  proved from that. `exists_transports` proves that such steps exist. The velocities are
  assumed `C¹` near the point.
- **The size of the error.** The paper says "up to terms of third order". The Lean
  statements say that the error is small compared with `ε η` (`=o`), which is what "to
  leading order" means in Theorem 6.1. A bound of third order would need velocities with
  more than a continuous derivative.
- **The frame.** In the paper `U` lies in `SL₂(ℝ)`. In `exists_isFrame_iff` it is only required to be
  invertible. For velocities of trace zero this is the same condition: `det U` is then locally constant,
  so `U(p)⁻¹ U` is a frame of determinant one.
- **"The metaplectic lift is parallel."** The paper gives this as a remark. The library takes it to
  mean the following. `Mp₂` consists of the pairs `(g, φ)` with `g ∈ SL₂(ℝ)` and `φ` a continuous
  square root of `cz + d` on the upper half plane, and the projection to `SL₂(ℝ)` is a covering map
  with the kernel `{1, ε}`. A continuous frame on a simply connected surface has exactly one lift with
  a given value at one point (`exists_lift_frame`). Near a point the transports along `n` and along
  `ℓ` have continuous lifts that start at the identity, and the two orders around a small rectangle
  agree in `Mp₂` exactly when they agree in `SL₂(ℝ)` (`transports_lift`). For constant velocities this
  holds for steps of any length (`lifts_commute_step`), and all steps commute exactly when
  `[V_n, V_ℓ] = 0` (`lifts_commute_iff`). `Mp₂` is given as a topological group, not as a Lie group, so
  the velocity of a path in `Mp₂` is the velocity of its projection. One thing changes: the lift of the
  rotation has the period `4π` and not `2π` (`liftExp_R_turn`).
- **Generality.** Theorem 6.1 and the statement about frames are proved in any complete
  real normed algebra, and the `2 × 2` matrices are a special case.

## What the formalization found in the paper

No error was found.

## Not formalized

The approximate signs in the architecture table, and the empirical reading of the three tiers. Remark 2.1
and Definition 3.1 fix letters and a name. Remark 5.2 reads off `lie_R_S` and `lie_D_R`. The matrix in
Remark 7.2 is the second part of `worked_example`. The formula there for `-det F` is not in the library.

`Metaplectic.lean` uses the metaplectic group of the library `HouseholderSeam`, in the case of `2 × 2`
matrices. The other files use only Mathlib.
