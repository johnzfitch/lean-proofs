# The 27-dimensional counterpart: Section 13 of Eiconal Algebras in Dimension Twenty-Six in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for Theorem 13.1 (Bare cubic on a 27-space)
of the paper *Eiconal Algebras in Dimension Twenty-Six* ([`eiconal-algebras/eiconal26.tex`](https://github.com/johnzfitch/eiconal-algebras)), and for
the types `E₆` and `F₄` in Corollary 13.2. The other sections are in the libraries `EiconalAlgebra`
(Sections 3 to 10 and the linear algebra of Corollary 13.2) and `F4Rigidity` (Sections 11 and 12), which
this library imports.

The proofs do not use the classification of simple Lie algebras, a table of their modules, or complete
reducibility. `CORRESPONDENCE.md` prints the Lean statements next to the paper's statements. Hypotheses
that stand in a `variable` line of the source are not repeated there. They are these.

- `k` is a field of characteristic zero. In `CasimirSpectrum.lean`, `PsiSpectrum.lean`,
  `InvariantCubics.lean`, `AdjointIdentity.lean`, `Minimal.lean` and `Theorem.lean` and in
  `isTypeE6_e6` it is also algebraically closed.
- In the files on the Casimir operator `L` is a finite-dimensional semisimple Lie algebra (`IsKilling`),
  and `W` and `M` are finite-dimensional modules. `W` is faithful, and in `PsiSpectrum.lean`,
  `InvariantCubics.lean` and `AdjointIdentity.lean` it is irreducible. `b` and `c` are families in `L` that
  are dual for the trace form of `W` (`IsDual`). Such families exist (`exists_isDual`,
  `traceForm_nondegenerate`).
- In `PsiSpectrum.lean` the hypotheses `h : IsDual (traceForm k L W) b c`, `hW : finrank k W = 27` and
  `hL : finrank k L = 78` are in a `variable` line, and for `casimir_ker_and_index` and `casimir_alt` also
  an invariant trilinear form `F ≠ 0` that is symmetric in the first two arguments.
- In `Springer.lean` they are the symmetry of `F` (`h12`, `h23`), the symmetry of `G` in the first two
  arguments (`g12`), the adjoint identity (`hG`), and `F(e,e,e) = 1` (`he`).
- In `Theorem.lean` they are the hypotheses of Theorem 13.1. `bare_cubic_27` and `exists_springer` have all
  of them in their statements.

## Statements

| Paper | Lean | File |
|---|---|---|
| **Theorem 13.1** (Bare cubic on a 27-space) | `bare_cubic_27`; the hypotheses occur: `hypotheses_occur` | `Theorem.lean` |
| Theorem 13.1 (i), `𝔥_N ≅ 𝔢₆` | `stabilizer_isTypeE6`; `IsTypeE6`, `IsTypeE6.nonempty_equiv`, `isTypeE6_e6` | `Theorem.lean`; `TypeE6.lean` |
| Theorem 13.1 (i), "minimal" | `IsTypeE6.finrank_ge` | `Minimal.lean` |
| Theorem 13.1 (ii) | `exists_cartanCubic`, `isAlbert_of_norm`, `isotopes_of_norm`; `cartanCubic`, `cartanCubic_apply` | `Theorem.lean`; `CartanCubic.lean` |
| Theorem 13.1 (iii) | `exists_springer`, `exists_unital` | `Theorem.lean` |
| Proof of (i), "`𝔥_N` is semisimple" | `F4Rigidity.isKilling_of_irr`, `scalar_eq_zero_of_mem` | `F4Rigidity/TensorFactor.lean`; `Transport.lean` |
| Proof of (ii), "the space of invariant cubics on `W` is a line" | `invariant_cubic_unique` | `InvariantCubics.lean` |
| Proof of (iii), Springer's construction (1) from a cubic form with an adjoint identity | `springer`, `springer_norm`, `springer_nondegenerate`; `exists_adjoint` | `Springer.lean`; `AdjointIdentity.lean` |
| Corollary 13.2 (From 78 to 52 dimensions), the types `E₆` and `F₄` | `basepoint_costs_26` | `Basepoint.lean` |

## The proof

The paper finds the type of `𝔥_N` first, from the list of the simple Lie algebras of dimension 78 and the
dimensions of their modules. It gets the cubic form from the decomposition `S²(27) = 27* ⊕ 351'`. Here the
order is reversed: the algebra comes first and the type of `𝔥_N` last.

1. `𝔥_N` is semisimple, and the trace form of `W` on it is nondegenerate. Let `Ω` be the Casimir operator of
   this form. On every finite-dimensional module it can be diagonalized, and its eigenvalues are rational
   (`casimir_eigenvalue`, `casimir_isSemisimple`, `iSup_eigenspace`). Mathlib has no theorem of complete
   reducibility. The proof here uses only one operator, and a trace argument.
2. On `W` the operator `Ω` is `78/27 = 26/9`. The traces of `Ω` and `Ω²` on `S²W` and on `Λ²W` depend on
   one number, the trace `A` of `Ω` on `𝔥_N`, and those on `End W` are 4212 and 24648. The inequality
   `(Tr T)² ≤ m Tr T²` holds for diagonalizable operators with rational eigenvalues on an `m`-dimensional
   space. On `𝔥_N` and on `End W/(k ⊕ 𝔥_N)` it gives `A ≥ 312` (`index_ge`). On the kernel of the map
   `S²W → W*` of the cubic form it gives `A ≤ 312`.
   So `A = 312` and there is equality: `Ω = 56/9` on this kernel (`casimir_ker_and_index`) and `Ω = 50/9`
   on `Λ²W` (`casimir_alt`).
3. So the operator `Ω - 56/9` on `S²W` factors through `W*`. This gives a map `W* → S²W`, that is, a
   trilinear form `G` on `W*`, and `G` is symmetric because `Ω` does not have the eigenvalue `26/9` on `Λ²W`.
   In a suitable scale `G(x^#, x^#, η) = N(x) η(x)` for `x^# = F(x,x,·)` (`exists_adjoint`). This is the
   adjoint identity `(x^#)^# = N(x) x`.
4. With the adjoint identity Springer's construction gives a cubic norm structure on `W` with the norm
   `N/N(e)` and the unit `e` (`springer`). By `EiconalAlgebra.finrank_normStab` and
   `EiconalAlgebra.finrank_Der_cases` the stabilizer of its norm has dimension 78 only if it is an Albert
   algebra (`isAlbert_of_finrank`). Over `k` it is then isomorphic to `H₃(𝕆)`.
5. So `𝔥_N` is the stabilizer of the norm of `H₃(𝕆)`. In 27 coordinates the norm is a sum of 45 monomials
   with coefficients `±1` (`cubicTable`), and 72 root vectors and 6 diagonal operators are written out in
   `RootTables.lean`. They are a basis of the stabilizer, and it is generated by `h_i`, `e_i`, `f_i`,
   `i = 1, …, 6`, with `[h_i, h_j] = 0`, `[h_j, e_i] = A_ij e_i`, `[h_j, f_i] = -A_ij f_i` and
   `[e_i, f_j] = δ_ij h_i` for the Cartan matrix `A` of `E₆`. So the root system has this Cartan matrix
   (`basisE6`, `isTypeE6_e6`).

## The names `𝔢₆` and "type `E₆`"

- `e6 k` is the stabilizer in `𝔤𝔩₂₇` of the norm of the Albert algebra `H₃(𝕆)`. As a definition it is
  `cubicStab (albertModel k).cubicNorm.n`. It has dimension 78 (`finrank_e6`), acts irreducibly (`e6_irr`)
  and is simple (`e6_isSimple`).
- `splitE6 k` is the stabilizer of the sum of the 45 monomials on `k²⁷`. It has dimension 78 over every
  field of characteristic zero (`finrank_splitE6`), and it is isomorphic to `e6 k` if `k` is algebraically
  closed (`nonempty_splitE6_equiv`).
- `IsTypeE6 k L` says that `L` is simple and that, for some Cartan subalgebra, the root system has a base
  whose Cartan matrix is Mathlib's `CartanMatrix.E 6`. Two such Lie algebras are isomorphic
  (`IsTypeE6.nonempty_equiv`).

## Where the formal statement differs from the paper

- **Cubic forms** are given by their symmetric trilinear form `F`, as `N(x) = F(x,x,x)`. In characteristic
  zero this is the same as an element of `S³W*`. The stabilizer `𝔥_N` is `cubicStab F`, the operators `X`
  with `F(Xx,y,z) + F(x,Xy,z) + F(x,y,Xz) = 0`. "Irreducible" is `ActsIrr`: the only invariant subspaces are
  `0` and `W`.
- **Theorem 13.1 (i).** "`𝔥_N ≅ 𝔢₆`" is stated as: `𝔥_N` is of type `E₆`. "`W` is a minimal 27-dimensional
  `E₆`-module" is stated in two parts. There is a linear bijection of `W` with the unitization of
  `albertModel`, which is `H₃(𝕆)`, that carries `𝔥_N` onto `e6 k`. And every nontrivial module of `𝔥_N`, not
  only the irreducible ones, has dimension at least 27. That there are exactly two irreducible modules of
  dimension 27, which the proof in the paper says, is not formalized. The two are dual to each other and
  give the same subalgebra of `𝔤𝔩₂₇` up to a linear bijection, so the statement on `𝔥_N` as a subalgebra
  does not tell them apart.
- **Theorem 13.1 (ii).** "`N` is the Cartan cubic" is stated as `N(x) = cartanCubic (g x)` for a linear
  bijection `g` of `W` with `H₃(𝕆)`. `cartanCubic` is the formula
  `αβγ - α n(x₁) - β n(x₂) - γ n(x₃) + tr((x₁x₂)x₃)`. "It fixes an isotopy class of Albert algebras on `W`"
  is stated as follows. There is a cubic norm structure `D` on `W` whose norm is a multiple of `N`. Each
  such `D` is an Albert algebra, and the cubic norm structures on `W` whose norm is a multiple of `N` are
  exactly the isotopes of `D` on the same space `W`, with the product `x∘(u∘y) + y∘(u∘x) - u∘(x∘y)`
  (`EiconalAlgebra.CubicNorm.isoProd`) for a `u` with `N(u) ≠ 0`. A weaker statement, with any linear
  bijection in place of the identity of `W`, would say nothing about `N`: over `k` all Albert algebras are
  isomorphic, and so any two on `W` are isotopic in this sense.
- **Theorem 13.1 (iii).** The algebra has the unit `e` and the norm `N/N(e)`, and its product is the only
  one with these two properties. The statement adds that it is isomorphic to `H₃(𝕆)`. An Albert algebra
  on `W` is a `CubicNorm` structure `D` on `W` for which `D.toEiconal.J`, the unitization of its trace-zero
  space, satisfies `EiconalAlgebra.IsAlbert`. By `CubicNorm.unitizationEquiv` in `EiconalAlgebra` this
  unitization is `W` with the product of `D`. `IsAlbert` says that the algebra is simple and exceptional.
  That it is central, as Definition 2.1 asks, follows in this dimension (`EiconalAlgebra.IsAlbert.central`).
- **Corollary 13.2.** The numbers and the linear algebra are in `EiconalAlgebra` (`basepoint`,
  `recovery_albert`). `basepoint_costs_26` adds that `𝔥_N` is of type `E₆`, that the elements of `𝔥_N` that
  kill `e` are a Lie algebra isomorphic to `f4 k`, of type `F₄` and dimension 52, and that the vectors `X e`
  are the 26-dimensional space of the vectors of trace zero.

## What the formalization found in the paper

No statement of Section 13 was found to be false, and no gap was found in the proof of Theorem 13.1. The
following can be added.

- **The classification is not needed.** Section 14.1 counts "the classification and small representations
  of simple Lie algebras" among the results used as black boxes, and Step 2 of the proof of Theorem 13.1
  uses them. This is correct for the proof in the paper. The proof here shows that Theorem 13.1 does not
  need them. The README of `F4Rigidity` says the same of Sections 11 and 12.
- **Theorem 13.1 (iii).** The proof of the paper transports Springer's construction from the Cartan cubic.
  It can also be made directly from `N`: the adjoint identity follows from `dim 𝔥_N = 78` and the
  irreducibility, before `N` is known to be the Cartan cubic.

## Not formalized

- The decomposition `S²(27) = 27* ⊕ 351'` into irreducible modules. What is proved is that the Casimir
  operator is the scalar `56/9` on the kernel of `S²W → W*`, which has dimension 351, and that the
  invariant cubic forms are a line. That the kernel is irreducible is not proved.
- Steps 1 and 2 of the proof of Theorem 13.1 as they stand: the factorizations `3·9` and `3·3·3`, the list
  of the simple Lie algebras of dimension 78 and the small modules of `B₆` and `C₆`. The library has another
  proof.
- That `𝔢₆` has exactly two irreducible modules of dimension 27, which Step 2 also says.
- That the group of the linear bijections that preserve the norm of an Albert algebra is of type `E₆`, and
  that the group that also fixes the unit is of type `F₄`, which Step 4 cites. Only the Lie algebras are
  treated. The transitivity in Step 4 is `EiconalAlgebra.exists_isometry`.
- Figure 3.

## Files

| File | Content |
|---|---|
| `Casimir.lean` | dual families, the Casimir operator of a module and of a tensor product |
| `TraceForm.lean` | the trace form of a faithful module is nondegenerate; it is positive on the rational part of a Cartan subalgebra |
| `CasimirSpectrum.lean` | the Casimir operator can be diagonalized and has rational eigenvalues |
| `TraceTools.lean` | traces and exact sequences; the inequality `(Tr T)² ≤ m Tr T²` |
| `PsiTraces.lean` | the traces of the Casimir operators on `S²W`, `Λ²W` and `End W` |
| `PsiSpectrum.lean` | the eigenvalues `56/9` and `50/9`, and the trace 312 on the adjoint module |
| `InvariantCubics.lean` | the invariant cubic forms are a line |
| `Springer.lean` | Springer's construction from a cubic form with an adjoint identity |
| `AdjointIdentity.lean` | the adjoint identity of the cubic form |
| `Transport.lean` | stabilizers under linear bijections; dimension 78 gives an Albert algebra |
| `Model.lean` | the stabilizer `e6 k` of the norm of `H₃(𝕆)` is simple and acts irreducibly |
| `HermitianNorm.lean`, `CartanCubic.lean` | the norm of `H₃(𝕆)` as a formula in the matrix entries |
| `ZornModel.lean`, `SplitCubic.lean` | the split octonions; the norm as a sum of 45 monomials |
| `Sparse.lean`, `RootTables.lean`, `RootVectors.lean` | the 78 matrices and their relations, as computations with integers |
| `TypeE6.lean` | type `E₆` |
| `Minimal.lean` | nontrivial modules have dimension at least 27 |
| `Theorem.lean` | Theorem 13.1 |
| `Basepoint.lean` | Corollary 13.2, the types |
