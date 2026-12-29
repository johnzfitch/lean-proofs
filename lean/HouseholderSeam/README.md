# The Householder Seam is the Self-Cup of the Tautological Class in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *The Householder Seam is the
Self-Cup of the Tautological Class: a Metaplectic Lift Theorem on Reflector Space*
([`householder-seam/householder-seam.tex`](https://github.com/johnzfitch/householder-seam)).

A Householder reflector `H(u) = I - 2uuᵀ/uᵀu` depends only on the line `[u]`, so the space of reflectors is
`ℝP^{m-1}`, and the line on which a reflector is `-1` is the tautological line bundle. The library proves the
main theorem: for `m ≥ 3` the obstruction to a metaplectic lift of the signed axis is `a² ≠ 0` in
`H²(ℝP^{m-1}; ℤ/2)`, and for `m = 2` it is zero. Mathlib has the Čech complex of a family of objects in a category,
but not the Čech cohomology groups of a space as a limit over the open covers, and it has no
Stiefel–Whitney classes, no Steenrod operations, no metaplectic group and no topology on projective space. The
library defines what it needs of these and proves the facts that the paper cites for them. `CORRESPONDENCE.md`
prints the Lean statements next to the paper's statements.

The proof of `a² ≠ 0` does not use the cohomology ring of `ℝP^{m-1}`. If `a²` were zero, `a` would lift to a
class with coefficients in `ℤ/4` (`cupSq_cob_iff`). The sphere `S^{m-1}`, `m ≥ 3`, is simply connected, so the
pull-back of this class to the sphere is a coboundary, and the values of the cochain at `x` and at `-x` give an
element `c` of `ℤ/4` with `2c = 0` that is odd.

The classes `w₂` and `𝔪` are defined as obstruction classes. For a double cover `G' → G` of topological groups
with the kernel `{1, ε}` and a principal `G`-bundle, the transition functions have local lifts to `G'`, the
defect of the lifts is a cocycle `ε^k`, and the class of `k` in `H²(X; ℤ/2)` depends only on the bundle
(`DoubleCover.cls`). For `Pin(n) → O(n)`, with `v² = |v|²` in the Clifford algebra, this is `w₂`; for
`Mp(2r, ℝ) → Sp(2r, ℝ)` it is `𝔪`. The Whitney formula for `w₂` is proved with these lifts, and
`w₂(E ⊕ E) = w₁(E)²` follows from it.

## Statements

| Paper | Lean | File |
|---|---|---|
| **Scope note 2.1**, `g_{αβ} = Q_αᵀ Q_β` is an `O(r)`-cocycle, `Q_β = Q_α g_{αβ}`, and `[det g] = w₁(E)` | `Framing`, `Framing.eq_mul`, `Framing.toOBundle`, `Framing.w1_eq` | `Bundle.lean` |
| Scope note 2.1, the carrier with its trace form | the space `𝒥°` and the group are in `Carrier.lean`, with orthonormal coordinates (`exists_coord`); there is no bundle over them | |
| **Proposition 3.1**(1) and (2), all equalities `[κ] = β(w₁(E)) = Sq¹(w₁(E)) = w₁(E)² = w₂(E ⊕ E) = 𝔪(ρ(E))` | `kappaClass_chain` | `ClassChain.lean` |
| **Proposition 3.1**(1), `κ` is a cocycle with values in `μ₂`, and `[κ] = β(w₁(E)) = w₁(E)²` | `EdgeLift`, `EdgeLift.kappa_eq`, `EdgeLift.kappa_cocycle`, `EdgeLift.kappaClass_eq_bock`, `EdgeLift.kappaClass_eq_sq`, `nonempty_edgeLift`, `H1.bock_eq_sq` | `EdgeLift.lean`, `CechGroups.lean` |
| **Proposition 3.1**(1), the name `Sq¹`: `β = Sq¹` and `Sq¹(x) = x²` in degree one | `H1.Sq1`, `H1.Sq1_spec`, `H1.Sq1_map`, `H1.cup_comm`, `EdgeLift.kappaClass_eq_Sq1` | `Steenrod.lean` |
| Proposition 3.1, the integral witness `κ = (-1)^{xy}`, and the extension does not split | `EdgeLift.kappa_ordered`, `lift4_add`, `no_section` | `EdgeLift.lean`, `Cech.lean` |
| **Proposition 3.1**(2), `ρ(O(r)) ⊂ Sp(2r, ℝ)`, and the image lies in `U(r)` | `rhoMat_mem`, `rho`, `rhoMat_mul_J` | `Metaplectic.lean` |
| **Proposition 3.1**(2), the double cover `Mp(2r, ℝ) → Sp(2r, ℝ)` | `act_mem`, `Mp.proj_eq_one_iff`, `Mp.proj_surjective`, `Mp.isCoveringMap_proj`, `Mp.joined_one_eps`, `Mp.no_section` | `Siegel.lean`, `Metaplectic.lean`, `MetaplecticCover.lean` |
| **Proposition 3.1**(2), `[κ]` is the obstruction to a lift of `E ⊕ E` through `Mp(2r, ℝ)` | `MpCochain.defect_class`, `MpCochain.defectClass_eq_kappaClass`, `mpLifts_iff`, `mpStructure_iff_mpLifts`, `mpStructure_iff` | `MetaplecticLift.lean`, `MetaplecticCover.lean` |
| **Proposition 3.1**(2), "by the Whitney formula": the deduction with the Whitney formula as a hypothesis | `w2_double_of_whitney`, `OBundle.w1_sum` | `Whitney.lean` |
| **Proposition 3.1**(2), the class `w₂` and its Whitney formula | `OBundle.w2`, `OBundle.w2_congr`, `OBundle.w2_map`, `OBundle.w2_line`, `OBundle.w2_rank_lt_two`, `OBundle.w2_sum` | `StiefelWhitney.lean`, `DoubleCover.lean`, `PinGroup.lean`, `PinCover.lean`, `PinSum.lean` |
| **Proposition 3.1**(2), `w₂(E ⊕ E) = w₁(E)²`, without a hypothesis on `w₂` | `OBundle.w2_double` | `StiefelWhitney.lean` |
| **Proposition 3.1**(2), the class `𝔪` of the metaplectic cover, and `𝔪(ρ(E)) = w₁(E)²` | `mClass`, `mClass_congr`, `mClass_map`, `mClass_eq_zero_iff`, `mClass_rho`, `exists_mClass_ne_zero` | `SymplecticClass.lean` |
| **Proposition 3.1**(3), representatives | `secCocycle_spec`, `kappa_eq_section_iff`, `kappa_eq_section`, `kappa_ne_section`, `exists_edgeLift_ne_section`, `Mp.mul_self_eq_eps` | `MetaplecticLift.lean`, `Metaplectic.lean` |
| **Remark 3.1**, the squarings `μ₈ → μ₄ → μ₂` and the Weil index `e^{iπ/4}` | `isPrimitiveRoot_weilIndex`, `weilIndex_sq`, `weilIndex_pow_four`, `weil_tower_squarings`, `tendsto_fourier_weilIndex`; not the weight `k_P = 3/2`, the field `ℚ(ζ₈)` and the integer Maslov index | `WeilTower.lean` |
| **Definition 4.1** | `hou`, `hou_mem_orthogonalGroup`, `hou_eq_reflection`, `Refl`, `q` | `Reflector.lean`, `ReflectorSpace.lean`, `Projective.lean` |
| **Lemma 4.1**, `q` is a smooth embedding and `Refl_m ≅ ℝP^{m-1}` | `q_bijective`, `qHomeo`, `isSmoothEmbedding_q` | `Projective.lean`, `ProjectiveSmooth.lean` |
| **Lemma 4.1**, the two factorizations, and `(ℝ^m ∖ 0)/{±1} ≅ (0, ∞) × ℝP^{m-1}` | `factor_reflector`, `factor_reflector_continuous`, `factor_normal`, `polar_eq_iff`, `isQuotientMap_polar` | `Projective.lean` |
| **Lemma 5.1**, the axis is the tautological line, and `w₁(q^*ℓ) = a` | `ker_hou_add_one`, `ker_hou_sub_one`, `axis_q`, `w1_axis` | `Reflector.lean`, `AxisBundle.lean`, `Bundle.lean` |
| **Lemma 6.1**, the unit eigenvectors, the sections `û^{(i)}` and the transition `sign(u_i u_j)` | `unit_eigenvector_iff`, `sec_mk`, `sec_transition`, `isCocycle1_pivot`, `axisTriv`, `axisTriv_transition` | `Reflector.lean`, `ReflectorSpace.lean`, `AxisBundle.lean` |
| **Lemma 6.1**, the double cover `S^{m-1} → ℝP^{m-1}` | `isCoveringMap_ax`, `ax_eq_iff`, `pivotHomeo` | `AxisBundle.lean`, `ReflectorSpace.lean` |
| **Lemma 6.1**, `det E ≅ λ` gives `w₁(E) = a` | `OBundle.w1_eq_iff`, `w1_eq_aClass_iff` | `Bundle.lean` |
| The two cautions after Lemma 6.1 | `qr_vectors_orthogonal`, `qr_reflectors_ne`, `OBundle.w1_double`, `w1_trivial` | `Reflector.lean`, `Bundle.lean`, `AxisBundle.lean` |
| Remark 6.1, a fixed frame that is transported by the reflector has `w₁ = 0` | `w1_transported_frame`; the rest is commentary | `AxisBundle.lean` |
| **Proposition 7.1**, an irreducible group `G ⊂ O(m)`, and `G = O(m)` | `quartic_normal_form`, `orthogonal_irreducible`, `quartic_normal_form_orthogonal` | `Quartic.lean` |
| **Proposition 7.1**, `G = F₄` on `𝒥°`, `m = 26` | `carrier_irreducible`, `carrierGroup_irreducible`, `quartic_normal_form_carrier` | `Carrier.lean` |
| **Proposition 7.1**, the link `S^{m-1}/{±1} = ℝP^{m-1}` | `ax_eq_iff`, `isQuotientMap_ax`, `qHomeo` | `ReflectorSpace.lean`, `Projective.lean` |
| Proof of Proposition 7.1, last part: the diagonal form under `F₄`, and the permutations of the diagonal | `exists_diagonal`, `exists_permute` | `InvariantQuartic.lean` |
| **Remark 7.1**, every invariant quartic on `𝒥°` is a multiple of `(tr x²)²` | `invariant_quartic`; the rest is commentary | `InvariantQuartic.lean` |
| **Theorem 8.1**(1), `w₁(λ) = a`, the generator of `H¹(ℝP^{m-1}; ℤ/2)` | on `ℝP^{m-1}`: `seam_projective`, `w1_taut`, `aRP_ne_zero`, `eq_zero_or_eq_aRP`; on `Refl_m`: `seam`, `aClass_ne_zero`, `eq_zero_or_eq_aClass`, `pivot_not_cob` | `ProjectiveSeam.lean`, `Main.lean`, `Obstruction.lean` |
| **Theorem 8.1**(2), `[κ] = β(a) = a² ≠ 0` for `m ≥ 3` | on `ℝP^{m-1}`: `seam_projective`, `sq_aRP_ne_zero_iff`; on `Refl_m`: `seam`, `axis_defect_class`, `sq_aClass_ne_zero`, `cupSq_pivot_not_cob` | `ProjectiveSeam.lean`, `Main.lean`, `MetaplecticLift.lean`, `Obstruction.lean` |
| **Theorem 8.1**(1), (2) with the names `Sq¹(a)`, `w₂(λ ⊕ λ)` and `𝔪(ρ(λ))` | `seam_chain_projective`, `classes_ne_zero_iff`, `seam_chain`, `w2_double_axis`, `mClass_axis` | `ClassChain.lean`, `StiefelWhitney.lean`, `SymplecticClass.lean` |
| **Theorem 8.1**(3), projective links and the sphere link | `link_projective`, `sphere_link_projective`, `link_sq_ne_zero`, `sphere_link` | `ProjectiveSeam.lean`, `Main.lean` |
| **Theorem 8.1**(4), the transport realization of the Scalar Residue Completion at each point: the signs close, their square roots close up to `κ = ±1`, and for `m ≥ 3` some `κ` is `-1` for every cover and every choice of `ζ` | on `ℝP^{m-1}`: `seam_scalar_residue_projective`; on `Refl_m`, with the normal form of `Φ`: `seam_scalar_residue`; the parts: `OBundle.signMap_closes`, `EdgeLift.mulMap_mulMap`, `EdgeLift.projTransport`, `EdgeLift.kappaUnit_eq`, `EdgeLift.transport_residue`, `EdgeLift.exists_kappaUnit_eq_neg_one` | `TransportResidue.lean` |
| Proof of Theorem 8.1(4), at one point the square roots can be made to close; for `m ≤ 2` everywhere | `EdgeLift.transport_strict_at`; `axis_transport_closes` | `TransportResidue.lean` |
| **Theorem 8.1**, the clause `m = 2` | `seam_two`, `sq_aClass_eq_zero`, `sq_aRP_ne_zero_iff` | `Main.lean`, `ProjectiveSeam.lean` |
| **Corollary 8.2**, first sentence, and FIG. 1: the lift through `Mp₂(ℝ)` exists iff `m ≤ 2` | `mem_symplectic_unit_iff`, `taut_mpStructure_iff`, `axis_mpStructure_iff`, `axis_mpLifts_iff`, `axis_defect_class` | `Metaplectic.lean`, `ProjectiveSeam.lean`, `MetaplecticCover.lean`, `MetaplecticLift.lean` |
| **Corollary 8.2**, second sentence: the class of the cover `Mp₂(ℝ) → SL₂(ℝ)`, pulled back along the axis line, is `a²` | `mClass_axis` | `SymplecticClass.lean` |
| **Corollary 8.2**, third sentence, without the name `k_P = 3/2`: `ζ` lies in `μ₄`, `ζ² = det g`, and `ζ` is an even power of `e^{iπ/4}` | `edge_phase_weil_tower`, `EdgeLift.ζ_mem_tower`; in `Mp(2r, ℝ)`: `Mp.existsUnique_quarter`, `Mp.orderOf_quarter`, `Mp.quarter_pow_two_mul`, `EdgeLift.toMpCochain_eq_quarter_pow`; the Weil index: `fourier_gaussian_quarter`, `tendsto_fourier_weilIndex`, `tendsto_fresnel` | `WeilTower.lean` |
| **Theorem 9.1**, `θ` generates `H²(ℤ/2; ℤ/2) = ℤ/2` | `theta_cocycle`, `theta_defect`, `thetaClass_ne_zero`, `eq_zero_or_eq_thetaClass` | `BottCarry.lean` |
| **Theorem 9.1**(1), the two pull-backs | `EdgeLift.kappa_ordered`, `beta_eq_theta` | `EdgeLift.lean`, `BottCarry.lean` |
| **Theorem 9.1**(2), for spaces and for groups | `H1.bock_eq_sq`, `H1.sq_eq_zero_iff`, `cupSq_cob_iff`, `theta_cob_iff`, `theta_bockstein` | `CechGroups.lean`, `Cech.lean`, `BottCarry.lean` |
| **Theorem 9.1**(3) | `aRP_no_lift`, `sq_aRP_ne_zero_iff`, `aClass_no_lift`, `id_no_lift` | `ProjectiveSeam.lean`, `Main.lean`, `BottCarry.lean` |
| **Theorem 9.1**(4) | `omega_eq`, `floor_cob`, `floor_isGCob`, `theta_zmod_cob_iff`, `omega_period`, `four_dvd_period` | `BottCarry.lean` |
| **Theorem 9.1**, the closing paragraph | `omega_raw`, `omega_not_hom` | `BottCarry.lean` |
| **Scope note 9.1**, families with a continuous Householder vector | `pullback_vector_cob`, `map_vector`, `map_vector_sq`; the first paragraph is commentary | `Main.lean` |
| **Non-example 10.1**, `Refl_2 ≅ S¹`, `a ≠ 0`, `a² = 0`, and `m = 3` is the smallest dimension with `a² ≠ 0` | `circleHomeo`, `aClass_ne_zero`, `sq_aClass_eq_zero`, `sq_aClass_ne_zero_iff`, `cupSq_pivot_cob` | `ProjectiveSeam.lean`, `Main.lean`, `Obstruction.lean` |
| **Non-example 10.2**, the sphere of vectors | `H1_sphere`, `sphere_link` | `Main.lean` |
| **Corollary 10.1**, `f^*(a²) = 0` on a closed orientable surface; a closed surface of reflectors with a class that is not zero is nonorientable; the linear projective planes are examples | `map_sq_aRP_eq_zero`, `map_sq_aClass_eq_zero`; `not_orientable_of_map_sq_ne_zero`; `projective_plane`, `exists_plane` | `OrientableSurface.lean`, `ProjectivePlanes.lean` |
| **Corollary 10.1**, closed surfaces with a finite triangulation, and `H²(Σ; ℤ)` has no torsion; the sphere, the torus and the projective plane | `TriSurface`, `IsClosedOrientableSurface`, `H1.mod_surjective_iff`, `IsClosedOrientableSurface.isAddTorsionFree_H2`; `tetrahedron_orientable`, `torus7_orientable`, `isClosedSurface_RP3`, `plane9_not_orientable` | `TriangulatedSurface.lean`, `TorsionLift.lean`, `StarCover.lean`, `SurfaceCocycles.lean`, `OrientableSurface.lean`, `SurfaceExamples.lean`, `PlaneTriangulation.lean`, `ProjectivePlanes.lean` |
| The example after Corollary 10.1: an embedded projective plane in `ℝP⁴` on which `a` and `a²` are zero | `embedded_plane`, with `embAff_mk_of_unit`, `embPlane_injective`, `isEmbedding_embPlane`, `map_embPlane_aRP` | `EmbeddedPlane.lean` |
| Remark 10.1 | only `H²(S⁰) = 0`: `H2_discrete` | `Main.lean` |
| Section 11, the exact identities: `H(cu) = H(u)`, `H(u)² = I`, `det H(u) = -1`, `ker(H(u) + I) = ℝu`, the sign cocycle, Table 1, the ledger `ω(2), …, ω(24)`, the tower `e^{iπ/4} → i → -1` | `hou_smul`, `hou_mul_self`, `det_hou`, `ker_hou_add_one`, `isCocycle1_pivot`, `theta_defect`, `omega_ledger`, `weil_tower` | `Reflector.lean`, `ReflectorSpace.lean`, `BottCarry.lean` |
| Section 11, the triangulation of `ℝP²` with six vertices: the counts, the Betti numbers `(1, 1, 1)`, and `a ⌣ a = β(a)` at every facet, not a coboundary, with the sum `1` | `SixVertex.counts`, `SixVertex.edge_two_facets`, `SixVertex.link_cycle`, `SixVertex.six_le_vertices`, `SixVertex.finrank_h0`, `SixVertex.finrank_h1`, `SixVertex.finrank_h2`, `SixVertex.bockstein_eq_cup`, `SixVertex.cup_gen_not_mem`, `SixVertex.sum_cup` | `SixVertex.lean` |
| Section 11, the random tests | not formalized | |

## Where the formal statement differs from the paper

- **Cohomology.** `H1 X A` and `H2 X A` are the Čech groups with locally constant coefficients: cocycles on open
  covers, and two cocycles are identified if they differ by a coboundary on a common refinement. That these are
  the singular groups for the spaces of the paper is a classical theorem and is not proved. Non-vanishing in
  these groups means that no refinement of any cover makes the cocycle a coboundary.
- **Cup-square and Bockstein.** `H1.sq` is the Alexander–Whitney product `a_{ij} a_{jl}` and `H1.bock` is "lift to
  `ℤ/4`, apply `δ`, divide by two". `H1.bock_eq_sq` proves that they are equal, which the paper takes from
  the properties of `Sq¹`.
- **`Sq¹`** is defined only in degree one, as the connecting map `β` (`H1.Sq1`). `H1.Sq1_spec` proves that it is
  additive and equal to the cup square. The equality with the cup square is the unstable axiom, and it determines
  `Sq¹` in this degree. The Steenrod operations in other degrees are not defined.
- **First Stiefel–Whitney class.** `w₁(E)` is defined as the class of `det g_{αβ}`, as in Scope note 2.1.
  `Framing.w1_eq` proves that it does not depend on the frames, and `OBundle.w1_eq_iff` that `w₁(E) = w₁(E')` iff
  `det E ≅ det E'`. `OBundle` is a cocycle with values in `O(r)` on an open cover; the total space of a bundle
  occurs only for the axis line (`AxisTotal`, `axisTriv`).
- **Second Stiefel–Whitney class.** `w₂(E)` is defined as the obstruction class of the double cover `Pin(n) → O(n)`,
  where `Pin(n)` is the group that the unit vectors and `-1` generate in the Clifford algebra with `v² = |v|²` (in
  the literature also `Pin⁺(n)`). With the other sign, `v² = -|v|²`, the class would be `w₂ + w₁²`. Mathlib's
  `pinGroup` is not used: its elements satisfy `x* x = 1` with `v* = -v`, so for the form `|v|²` it does not contain
  the unit vectors. It is proved that `w₂` depends only on the isomorphism class of the bundle, is natural under
  pull-back, is zero for bundles of rank less than two, and satisfies the Whitney formula. That these properties
  determine `w₂`, and that the class agrees with other definitions (Thom class, cells), is not proved. The base is a
  paracompact Hausdorff space, because the existence of local lifts on all intersections `U_i ∩ U_j` of one cover
  needs a refinement.
- **The Whitney formula as a hypothesis.** `w2_double_of_whitney` is the deduction in the paper: it holds for every
  assignment `w₂` that is invariant under isomorphisms and satisfies the Whitney formula. The formula is a hypothesis
  there, a field of the structure `WhitneyClasses`. `OBundle.w2_double` has no such hypothesis, since
  `OBundle.w2_sum` proves the formula for the class above.
- **The generator `a`** is the class of the pivot signs `sign(u_i u_j)`. `aRP_ne_zero` and `eq_zero_or_eq_aRP` prove
  for `m ≥ 2` that `H¹(ℝP^{m-1}; ℤ/2)` has the two elements `0` and `a`.
- **The base space.** Most proofs work on the space `Refl m` of the reflectors, a space of matrices, with the axis line
  `ker(H + I)`. `qHomeo` is the homeomorphism of `ℝP^{m-1}` with it, and `ProjectiveSeam.lean` states the main theorem on
  `ℝP^{m-1}` for the tautological line bundle.
- **Edge lifts.** In `EdgeLift` the `ζ_{αβ}` are locally constant on `U_α ∩ U_β`, which the paper does not write
  but uses, since `κ` is a cochain. `nonempty_edgeLift` proves that they exist for every bundle.
- **The metaplectic group** `Mp n` consists of the pairs `(M, φ)` with `M ∈ Sp(2r, ℝ)` and `φ` a continuous function
  on the Siegel upper half space with `φ(Z)² = det(CZ + D)`. It is proved that the action of `Sp(2r, ℝ)` on
  this space is well defined, that `Mp n` is a group, and that the projection to `Sp(2r, ℝ)` is onto with the
  kernel `{1, ε}`. `Mp.no_section` proves that this extension does not split, so `Mp n` is not
  `Sp(2r, ℝ) × {1, ε}`. The topology is induced by the map to the pairs, with the compact-open topology on the
  functions. `Mp.isCoveringMap_proj` proves that the projection is a covering map, and `Mp.joined_one_eps` that for
  `r ≥ 1` the elements `1` and `ε` are joined by a path, so the cover is not trivial. That `Sp(2r, ℝ)` has only one
  connected double cover (`π₁ = ℤ`) is not proved.
- **Proposition 3.1(3).** The paper describes the cover over `U(r)` as the pairs `(g, z)` with `z² = det g`, by comparing
  fundamental groups. The library proves this over `O(r)`, in its own model of the group (`Mp.eq_const`, `Mp.eq_hat`,
  `Mp.hat_mul`).
- **The universal class.** There is no classifying space `B Sp(2r, ℝ)` in the library, so `𝔪` is not a class of a
  space. In place of the pull-back of `𝔪` along a classifying map the library has the class `mClass P` of every
  principal `Sp(2r, ℝ)`-bundle `P` over a paracompact Hausdorff space, given by transition functions. It is the
  obstruction class of `Mp(2r, ℝ) → Sp(2r, ℝ)`; it is natural, depends only on the isomorphism class, and is zero iff
  `P` lifts to `Mp(2r, ℝ)`. `mClass (ρ(E))` stands for `(Bρ ∘ f)^* 𝔪`. The statement in `MetaplecticLift.lean` works
  without a condition on the space: every system of local lifts of `ρ(g_{αβ})` to `Mp(2r, ℝ)` has a triple defect
  with values in `{1, ε}`, its class is `[κ] = w₁(E)²`, and `ρ(g_{αβ})` lifts to a cocycle with values in `Mp(2r, ℝ)`
  on some refinement iff this class is zero (`mpLifts_iff`).
- **The lift of FIG. 1.** The dashed arrow `X → B Mp` lifts `Bρ ∘ f` up to homotopy, so it stands for a principal
  `Mp(2r, ℝ)`-bundle whose image in `Sp(2r, ℝ)` is isomorphic to the bundle of `ρ(g_{αβ})`. `MpStructure` states this
  with cocycles, and `mpStructure_iff_mpLifts` proves that the isomorphism can be removed.
- **Smooth embedding.** Mathlib has no topology and no manifold structure on projective space. Here `ℝP^{m-1}`
  has the quotient topology and the affine charts, with `m = d + 1`. `isSmoothEmbedding_q` says that `q` is a `C^n`
  embedding for every `n ≤ ω` in the space of `m × m` matrices, in the sense of Mathlib's `IsSmoothEmbedding`. The
  group `O(m)` is not given a manifold structure.
- **Proposition 7.1.** `Y` is any set, since the statement holds for each `y`. For `F₄` the group is
  `Aut H₃(𝕆)`, the group of all linear automorphisms of the Jordan algebra, from the library
  `RotationSeparation`, and `u₁² + ⋯ + u₂₆²` is `tr (x ∘ x)`. The paper cites the irreducibility and
  `carrier_irreducible` proves it. `carrierGroup` is the same group as a subgroup of `O(26)`.
- **Remark 7.1.** An invariant quartic is a homogeneous polynomial of degree four in linear coordinates of `𝒥°` whose
  values are invariant under `Aut H₃(𝕆)`. Only this degree is treated, not the ring of all invariants.
- **Theorem 8.1(3).** A projective link is the set `{(y, t)} × ℝP^{m-1}` in the model
  `Y × (0, ε) × ℝP^{m-1}` of Lemma 4.1.
- **Theorem 8.1(4).** The transport realization is `ScalarResidue.ProjTransport`, from the library of the *Scalar
  Residue Completion*. The index set at `x` is `OBundle.At T x`, the charts of the cover that contain `x`, and the map
  is "multiply by `ζ_{ij}(x)`" on `ℂ` (`EdgeLift.mulMap`). `seam_scalar_residue` also has the data of Proposition 7.1
  as hypotheses, a group that acts irreducibly and nonzero invariant quadratic forms. They are used only for the form
  of `Φ`.
- **Corollary 8.2, third sentence, and Remark 3.1.** `e^{iπx²}` is not integrable, so its Fourier transform
  `e^{iπ/4} e^{-iπt²}` is the limit `ε → 0+` of the transforms of `e^{-π(ε - i)x²}`, and the Fresnel integral is a
  limit in the same way. `Mp.quarter i` is the element of `Mp(2r, ℝ)` over the quarter turn in the plane `(p_i, q_i)`
  with the value `e^{iπ/4}` at the base point. It has order eight, and for `r = 1` it describes the Fourier transform
  of the Gaussians. The Weil representation on `L²` is not built.
- **Scope note 9.1.** `map_vector` and `map_vector_sq` take a space `X` in the lowest universe, `X : Type`, because the
  pull-back of classes is defined for two spaces in the same universe. `pullback_vector_cob`, for cochains, has no such
  restriction.
- **Section 11, the triangulation.** `SixVertex.lean` works with the simplicial cochains of the complex over the
  field with two elements. The complex is a closed surface (`SixVertex.link_cycle`) with Euler number `1`; that it is
  `ℝP²` is the classification of surfaces, which is not used. "Minimal" is proved in the form that a closed surface
  with Euler number `1` needs at least six vertices (`SixVertex.six_le_vertices`). The groups of the complex are not
  compared with the Čech groups of `ℝP²`; `a² ≠ 0` in the Čech group is `sq_aRP_ne_zero_iff`, with a different proof.
- **Non-example 10.1.** It is proved that `a² = 0` for `m = 2`. That the whole group `H²(S¹; ℤ/2)` is zero is not proved.
- **Corollary 10.1.** Mathlib has no orientable surfaces. Here a closed surface is a space that is homeomorphic to the
  realization of a finite triangulated surface, in which every edge lies in exactly two triangles and the links of the
  vertices are connected. It is orientable if it has such a triangulation with coherent cyclic orders of the triangles.
  That the realization of such a triangulation is a surface, that every closed surface has a triangulation (Radó), and
  that this is the usual notion of orientability, is not proved. That the examples `tetrahedron` and `torus7` are the
  sphere and the torus is not proved either; for `plane9` it is proved that it is `ℝP²` (`planeHomeo`). The surface need
  not be connected, and it may be empty. The paper takes from Poincaré duality that `H²(Σ; ℤ)` has no torsion. Here
  it is proved with cocycles on the triangulation, for the Čech groups. The spaces are in the lowest universe, as in
  Scope note 9.1.
- **Theorem 9.1.** For groups the cochains have values in `{1, -1}` and the action is trivial. The statement about
  `H²(ℤ/2; ℤ/2)` uses Mathlib's group cohomology. `omega_period` speaks of periods in the floor count
  `q = Δ/2`, so the period in `Δ` is eight.

## What the formalization found in the paper

The paper was corrected from 25 to 27 December 2026; each point below describes the text before its correction.

- **Proposition 3.1(3)**, wording. The words "holds only when the edge lifts are drawn from coordinated local sections"
  did not say what "coordinated" means, and the equality of representatives is not possible on all triples in general. If
  some `g_{αβ}` is an involution of determinant `-1`, for instance `-1` on a line bundle, then with `ζ_{βα} = ζ_{αβ}⁻¹`
  the equality `κ_{αβγ} = c(g_{αβ}, g_{βγ})` fails on one of the triples `(α, α, α)`, `(α, β, α)`, for every section
  (`kappa_ne_section`). The reason was already in the proof of (3): no section has `s(g)² = -1` and `s(g) = s(g)⁻¹`.
  The equality of the classes was not affected. The paper now says that the equality of representatives holds for
  `α < β < γ` if `ζ_{αβ} = s(g_{αβ})` for `α < β`, but not for an arbitrary choice of the square roots
  (`kappa_eq_section`, `exists_edgeLift_ne_section`). Its proof gives the exact condition on one triple: the signs
  `η = ζ/s(g)` satisfy `η_{αβ} η_{βγ} = η_{αγ}` (`kappa_eq_section_iff`).
- **Remark 7.1**, wording. It said that the factorization and the zero locus of `(u² + v² + w²)²` are verified in
  Section 11. Section 11 did not mention them; they are in part D of `code/verify_output.txt` in the folder of the
  paper. The paper now says in place of this that the function vanishes only at the origin, a case of
  `quartic_normal_form_orthogonal`.

- **Section 11**, the paragraph on `ℝP²`, wording. It said that `a ⌣ a` is "nonzero on the facets". For every cocycle
  that represents `a`, `a ⌣ a` is nonzero on an odd number of the ten facets, so it is zero on some of them
  (`SixVertex.sum_cup`). The paper now says that it is `1` on three of the ten facets, as in the output of the script. The
  conclusions of the paragraph did not depend on this.

- **Corollary 10.1**, a missing word. The corollary said that "the projective planes in `ℝP^{m-1}`" are examples. Its
  proof is about the linear ones, the lines in a subspace of dimension three. For `m ≥ 5` there are embedded
  projective planes on which the class is zero: `[x, y, z] ↦ (xy, xz, y² - z², 2yz)` embeds `ℝP²` in `ℝ⁴`, an affine
  chart of `ℝP⁴` (`embedded_plane`). Since 26 December 2026 the paper says "linear" and has this example.

- **Theorem 8.1(4)**, the setting. The theorem did not say what the index set and the spaces of the transport are, and
  `ζ_{αβ}` is defined only over `U_α ∩ U_β`. So the family has to be formed at each point. But at one point the
  scalars can always be made `1` by changing the signs of the roots (`EdgeLift.transport_strict_at`), so the transport
  realization alone does not show that the square roots do not close. That is the statement `[κ] = a² ≠ 0` on the
  whole space (`seam_scalar_residue`, `seam_scalar_residue_projective`). The paper has the setting and this argument
  since 27 December 2026.

Apart from the missing word in Corollary 10.1 no false mathematical statement was found.

## Not formalized

- **Classifying spaces.** `BO(r)`, `B Sp(2r, ℝ)`, the map `Bρ` and the universal class in `H²(B Sp(2r, ℝ); ℤ/2)` in
  Proposition 3.1(2) and FIG. 1. In their place are statements about bundles given by transition functions.
- **Stiefel–Whitney classes and Steenrod operations in general.** Only `w₁`, `w₂` and `Sq¹` in degree one are
  defined.
- **The weight `k_P = 3/2`** in Corollary 8.2 and Remark 3.1. It is a name from the unpublished Atlas, and the paper
  does not define it. The rest of **Remark 3.1** is about conventions.
- **The Weil representation** of `Mp(2r, ℝ)` on `L²(ℝ^r)`, and the Maslov cocycle of Lion and Vergne.
- **Remark 10.1** is commentary on walls of codimension one, except for `H²(S⁰) = 0`.
- **Section 11**: the tests on random input, and the remark that `ℝP²` does not bound, which uses the cobordism
  invariance of Stiefel–Whitney numbers. The identities that the tests check are proved for all inputs.

## Files

| File | Contents |
|---|---|
| `Cech.lean` | cochains on an open cover, the Bockstein, `χ ⌣ χ` is a coboundary iff `χ` lifts to `ℤ/4`, and cocycles on simply connected spaces |
| `CechGroups.lean` | the groups `H¹` and `H²`, pull-backs, the cup-square and the Bockstein on classes |
| `Reflector.lean` | the reflector as a matrix |
| `ReflectorSpace.lean` | the space of reflectors, the charts, the pivot signs, the sphere of vectors |
| `Sphere.lean` | cocycles on `S^{m-1}`, `m ≥ 3`, and on the circle `Refl_2` |
| `Obstruction.lean` | the pivot signs have no lift to `ℤ/4` for `m ≥ 3` and have one for `m = 2` |
| `Bundle.lean` | bundles with structure group `O(r)`, `w₁`, frames, the axis line |
| `EdgeLift.lean` | the choice of the fourth roots of unity and its triple defect |
| `Steenrod.lean` | the cup product of two classes of degree one and `Sq¹` in degree one |
| `DoubleCover.lean` | principal bundles given by transition functions, and the obstruction class of a double cover of groups |
| `Whitney.lean` | isomorphisms and direct sums of bundles, and `w₂(E ⊕ E) = w₁(E)²` from the Whitney formula |
| `PinGroup.lean`, `PinCover.lean`, `PinSum.lean` | the group `Pin(n)`, the double cover `Pin(n) → O(n)`, and `Pin` of a direct sum |
| `StiefelWhitney.lean` | the class `w₂`, its Whitney formula, and `w₂(E ⊕ E) = w₁(E)²` |
| `SymplecticClass.lean` | the class `𝔪` of a principal `Sp(2r, ℝ)`-bundle |
| `ClassChain.lean` | Proposition 3.1 and Theorem 8.1(2) with all the names of the class |
| `SixVertex.lean` | the triangulation of `ℝP²` with six vertices |
| `TriangulatedSurface.lean`, `SurfaceExamples.lean` | closed triangulated surfaces, their orientations and realizations; the sphere, the torus and the projective plane |
| `TorsionLift.lean` | the reduction `H¹(X; ℤ) → H¹(X; ℤ/n)` and the torsion of `H²(X; ℤ)` |
| `StarCover.lean`, `SurfaceCocycles.lean` | classes of degree one on a triangulated surface as cocycles on its edges, and their integral lifts |
| `OrientableSurface.lean` | Corollary 10.1 for closed orientable surfaces |
| `PlaneTriangulation.lean`, `ProjectivePlanes.lean` | `ℝP²` is a closed surface; the linear projective planes in `ℝP^{m-1}` |
| `Main.lean` | Theorem 8.1 on the space of reflectors, Theorem 9.1(3), Scope note 9.1 and the non-examples |
| `BottCarry.lean` | Theorem 9.1 for groups |
| `Siegel.lean`, `Metaplectic.lean`, `MetaplecticLift.lean` | the Siegel upper half space, the metaplectic group, the lifting problem |
| `MetaplecticCover.lean` | the metaplectic group is a topological group and a double cover; the lifting problem up to isomorphism |
| `Quartic.lean`, `Carrier.lean` | Proposition 7.1, for a group `G ⊂ O(m)` and for `F₄` |
| `InvariantQuartic.lean` | Remark 7.1: the diagonal form under `F₄` and the invariant quartics |
| `Projective.lean`, `ProjectiveSmooth.lean` | `ℝP^{m-1}`, Lemma 4.1 |
| `AxisBundle.lean` | the total space of the axis line and the double cover |
| `ProjectiveSeam.lean` | Theorem 8.1 on `ℝP^{m-1}` for the tautological line bundle, and `Refl_2 ≅ S¹` |
| `TransportResidue.lean` | Theorem 8.1(4): the square roots of the transition signs as a transport realization |
| `WeilTower.lean` | the tower `μ₈ → μ₄ → μ₂`, the element of order eight of the metaplectic group, and the Weil index |
| `EmbeddedPlane.lean` | the embedded projective plane after Corollary 10.1 |

`Carrier.lean` and `InvariantQuartic.lean` use the library `RotationSeparation` for the octonions, the Jordan
algebra `H₃(𝕆)` and the transitivity of its automorphisms on the primitive idempotents. `TransportResidue.lean` uses the
library `ScalarResidue` for the transport realization. The other files use only Mathlib.

## Trust

Lean checks the proofs. What a reader has to check is that the definitions and statements say what the paper
says; `CORRESPONDENCE.md` is meant for that. The theorems depend only on the axioms `propext`,
`Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.
