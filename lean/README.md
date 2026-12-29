# Lean formalizations

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for my papers. Each paper is in its own public repository. Most
papers have their own library; some have more than one, and some libraries serve several papers. A library is
a folder with two documents:

- `README.md` lists the numbered results of the paper with their Lean names, says where the formal
  statement differs, what the formalization found in the paper, and what is not formalized.
- `CORRESPONDENCE.md` prints the Lean statements next to the paper's statements.

<!-- libraries -->
| Paper | Library | What is proved |
|---|---|---|
| *The Wobble Bound for Mayer Partitions* ([`mayer-wobble`](https://github.com/johnzfitch/mayer-wobble)) | [`MayerWobble`](MayerWobble/README.md) | all numbered results, and the numbers, the limit and the statements on the QR factorization in Section 8 |
| *Rotation, Dilation, Shear* ([`rotation-dilation-shear`](https://github.com/johnzfitch/rotation-dilation-shear)) | [`RotationDilationShear`](RotationDilationShear/README.md) | all numbered results, and the remark on the metaplectic lift |
| *Reading the Residual* ([`kl-shampoo-gindikin-bridge`](https://github.com/johnzfitch/kl-shampoo-gindikin-bridge)) | [`ReadingTheResidual`](ReadingTheResidual/README.md) | all numbered results and all displayed equations, with a proof of the theorem of Gindikin that it cites |
| *Rotation Maps and Copying* ([`rotations-not-orientation`](https://github.com/johnzfitch/rotations-not-orientation)) | [`RotationsNotOrientation`](RotationsNotOrientation/README.md) | all numbered results, Theorem 3.1 to Proposition 3.6, with the multiplicities and the operation counts in the text |
| *Entropy-Stratified Filesystem Reconstruction* ([`entropy-stratified-reconstruction`](https://github.com/johnzfitch/entropy-stratified-reconstruction)) | [`EntropyStratified`](EntropyStratified/README.md) | all four theorems, Lemma A.1, Propositions 4.5 and A.2, the cited greedy bound, and a model of the correction procedure of Section 4.3 |
| *On the Eliminability of Isomorphic Intermediate Representations* ([`eliminability`](https://github.com/johnzfitch/eliminability)) | [`Eliminability`](Eliminability/README.md) | all six results, and Remark 7.4 for the paper's own double category |
| *Ground-State Absoluteness* ([`ground-state-absoluteness`](https://github.com/johnzfitch/ground-state-absoluteness)) | [`GroundState`](GroundState/README.md) | the signal model, the weights, also for sessions at unequal steps, the filter and the printed numbers; the operator `L_k` is in `RecencyOperator` |
| *Ground-State Absoluteness* ([`ground-state-absoluteness`](https://github.com/johnzfitch/ground-state-absoluteness)) | [`RecencyOperator`](RecencyOperator/README.md) | the operator `L_k`: Theorem 2.8(a) to (c), its eigenvalues and its eigenbasis. Used by other papers of the series |
| *Shadow Tokens: Mathematical Proofs* ([`shadow-tokens-proofs`](https://github.com/johnzfitch/shadow-tokens-proofs)) | [`EichlerKernel`](EichlerKernel/README.md) | the operators with the kernel `(y + y')^{-k}`: Theorem 4.1, the theorem of Gantmacher and Krein, how the eigenvalues depend on the interval, and that for `0 < k ≠ 1` no differential operator of positive order commutes with the convolution operator `T_PT` that belongs to them. Used by other papers of the series |
| *Polynomial-Coefficient Continued Fractions of the NAK Trinity* ([`nak-continued-fractions`](https://github.com/johnzfitch/nak-continued-fractions)) | [`NAKFractions`](NAKFractions/README.md) | all numbered theorems, lemmas, propositions and corollaries, and most of the results they cite, among them the convergence of the Gauss fraction off the cut and Entry 25 for general `n` |
| *The Astroid Tower* ([`astroid-tower`](https://github.com/johnzfitch/astroid-tower)) | [`AstroidTower`](AstroidTower/README.md) | all numbered results; of Proposition 8.2, on the curves in a book, that its six exceptions are not panalgebraic |
| *Eiconal Algebras in Dimension Twenty-Six* ([`eiconal-algebras`](https://github.com/johnzfitch/eiconal-algebras)) | [`EiconalAlgebra`](EiconalAlgebra/README.md) | all numbered results of Sections 3 to 10, without a classification theorem, the decomposition (23) in `AlbertModules`; the linear algebra of Section 13. Sections 11 and 12 are in `F4Rigidity`, Theorem 13.1 is in `BareCubic` |
| *How Many Points Can a Rotation Separate?* ([`rotation-separation`](https://github.com/johnzfitch/rotation-separation)) | [`RotationSeparation`](RotationSeparation/README.md) | all numbered results except two remarks, for `H₃(ℂ)`, `H₃(ℍ)` and `H₃(𝕆)`, and the facts on orthogonal polynomials that the paper quotes. Also Example 4.9 of *When Is Operator-Valued Attention More Than Scalar Attention?* ([`operator-attention-gauge`](https://github.com/johnzfitch/operator-attention-gauge)) |
| *Shadow Tokens: Mathematical Proofs* ([`shadow-tokens-proofs`](https://github.com/johnzfitch/shadow-tokens-proofs)) | [`ShadowTokens`](ShadowTokens/README.md) | all theorems, propositions, lemmas and corollaries, on top of `RecencyOperator` and `EichlerKernel`; also Appendix A of *Shadow KV* ([`shadow-kv`](https://github.com/johnzfitch/shadow-kv)) and, from its Appendix B on the weight `1`, Theorem B.1 in part and Proposition B.2 |
| *Scoped Spectral Memory* ([`scoped-spectral-memory`](https://github.com/johnzfitch/scoped-spectral-memory)) | [`ScopedMemory`](ScopedMemory/README.md) | Theorem 3.1 and Proposition 5.1, the claims in the text of Sections 2, 3, 5, 6.1 and 7 that go with them, among them the rule for the token budget, and Appendix C |
| *The Measure Deformation Bridge* ([`measure-deformation-bridge`](https://github.com/johnzfitch/measure-deformation-bridge)) | [`MeasureDeformation`](MeasureDeformation/README.md) | all numbered theorems, propositions, lemmas and corollaries of the paper and of its supplement, apart from their numerical values |
| *The Substrate* ([`the-substrate`](https://github.com/johnzfitch/the-substrate)) | [`Substrate`](Substrate/README.md) | Theorem 5.1, Corollary 6.1, Proposition 3.1 and the claims in the text that go with them |
| *The Householder Seam* ([`householder-seam`](https://github.com/johnzfitch/householder-seam)) | [`HouseholderSeam`](HouseholderSeam/README.md) | all numbered results in terms of Čech classes, with `Sq¹` in degree one, the class `w₂` with its Whitney formula, and the class of the metaplectic cover constructed; Theorem 8.1(4) with the realization (E) of `ScalarResidue`; not the classifying spaces and the weight `k_P = 3/2` of Corollary 8.2 |
| *The Barnes–Gindikin Symbol at Fractional Rank* ([`gindikin-rank`](https://github.com/johnzfitch/gindikin-rank)) | [`GindikinRank`](GindikinRank/README.md) | all numbered theorems, propositions, lemmas and corollaries except Theorem 12.3 and Corollary 12.4 on Jack functions, which are in the library `JackFunctions`, with the Barnes double zeta function, the Barnes factor and its continuation constructed; the `b`-functions of eq. (26) for the ranks 1 and 2, `J₃(ℂ)`, `J₃(ℍ)` and the Albert algebra; the first question of Section 12.4 for `n = 1`, and for every `n` when `rD` and `s` are large |
| *The Weight-Four Datum* ([`weight-four-datum`](https://github.com/johnzfitch/weight-four-datum)) | [`WeightFourDatum`](WeightFourDatum/README.md) | the statements on the Albert algebra, on the cyclic tensor and on its three channels, among them Theorems 5.3, 5.5, 7.1 to 7.3 and H.2, the Heisenberg vertex algebra of Definition 3.1, Lemma 4.1 with Appendix I, and both questions of (O2); not the construction of a carrier. The highest weights and the irreducibility of the **1274** are in `AlbertModules` |
| *Every Context Casts a Shadow* ([`every-context-casts-a-shadow`](https://github.com/johnzfitch/every-context-casts-a-shadow)) | [`ContextShadow`](ContextShadow/README.md) | the Eichler integral, the operators `ξ_k` and `Δ_k`, the transformation laws, the period cocycle, the trapezoidal sum with the explicit constant of Lemma 5.5, the sum over the heads of Proposition 8.2, the entropies and the appendices, on top of `EichlerKernel` and `RecencyOperator`; not the cited theorems of Eichler–Shimura and Knopp–Mawi. Also the mathematical facts in the withdrawal notice of *The Reversal Curse* (`shadow-series/reversal-curse`) |
| *Identity-Protected Recency Transport* ([`identity-protected-recency`](https://github.com/johnzfitch/identity-protected-recency)) | [`RecencyTransport`](RecencyTransport/README.md) | every numbered lemma, proposition, theorem and corollary: the self-adjoint extensions and Krein's formula, the spectrum, the protected mode, the criterion for keeping a grading, and the limit of the spectral measures |
| *Beyond the Communication Map* ([`communication-transport`](https://github.com/johnzfitch/communication-transport)) | [`CommunicationTransport`](CommunicationTransport/README.md) | Theorem 4.1, Propositions 4.4 and B.1 and the other statements on Gram pairs, polar factors and the Haar law, for every simple Euclidean Jordan algebra where the paper says so, with `H₃(𝕆)` constructed as such an algebra; not the measurements |
| *Ramanujan's Completion Machine* ([`ramanujans-completion-machine`](https://github.com/johnzfitch/ramanujans-completion-machine)) | [`CompletionMachine`](CompletionMachine/README.md) | the lemmas, propositions and theorems that the paper proves, among them Theorems 3.4, 13.4, 16.21, 18.1 and 18.5, with the transformation law of the unary theta series, the effective rank of an extension, and Remark 20.4 on representations of finite dimension; of the quoted theorems the transformation of the Appell–Lerch sum (Proposition 6.2(2)) and parts of 6.2(1), (4) and 7.3(3); not the programme statements |
| *The Mock Ending Completed* ([`mock-ending-completed`](https://github.com/johnzfitch/mock-ending-completed)) | [`MockEnding`](MockEnding/README.md) | the lemmas, theorems and corollaries that the paper proves, with the definitions they need, among them Theorems 2.2, 8.2, 12.1 and 14.2, on top of `CompletionMachine`; of the five quoted theorems in Theorem 3.1(B), three are proved in `CompletionMachine` and one in part; not Theorem 15.1 and not the programme |
| *Three Models, One Forcing* ([`three-models-one-forcing`](https://github.com/johnzfitch/three-models-one-forcing)) | [`ThreeModels`](ThreeModels/README.md) | the metaplectic group `Mp₂(ℝ)`, its principal series as spaces of functions, the three symbols at every weight, and the statements that connect them at weight 3/2; not the theorems that the paper cites, and not the measurements |
| *Eiconal Algebras in Dimension Twenty-Six* ([`eiconal-algebras`](https://github.com/johnzfitch/eiconal-algebras)) | [`F4Rigidity`](F4Rigidity/README.md) | Sections 11 and 12: Lemma 11.1, Theorem 11.2, Corollaries 11.3 to 11.8 and Theorem 12.1, without the classification of simple Lie algebras |
| *The Barnes–Gindikin Symbol at Fractional Rank* ([`gindikin-rank`](https://github.com/johnzfitch/gindikin-rank)) | [`JackFunctions`](JackFunctions/README.md) | the theory of Jack symmetric functions that Section 12.3 takes from the literature: their construction, orthogonality, the Pieri formula, the evaluation formula and the harmonicity of the pivots; Theorem 12.3 in the direction from `s` to the measure, and the converse under one hypothesis; Corollary 12.4, with the Laguerre symmetric functions and their orthogonality; the measure at the retained points `s = jD` as the image of a Laguerre law in `j` variables |
| *Mock Modular Forms and the Geometry of Forgetting: Classical Foundations* ([`mock-modular-foundations`](https://github.com/johnzfitch/mock-modular-foundations)) | [`ClassicalFoundations`](ClassicalFoundations/README.md) | the results that are not in papers 01 and 05, among them the extension to `A²_k(ℍ)` and Theorem 5.3; the others are in `ContextShadow`, `MeasureDeformation`, `EichlerKernel` and `RecencyOperator`. Not the cited theorems, and not Hypothesis 10.2 and Conjecture 10.4 |
| *The Albert–Griess Carrier* ([`albert-griess-carrier`](https://github.com/johnzfitch/albert-griess-carrier)) | [`AlbertCarrier`](AlbertCarrier/README.md) | Theorem 4.2, that there is no minimal carrier, for every vertex algebra; Proposition 5.1, Lemmas 1.1, 4.1, 5.2 and 6.1, Theorem 6.2, Corollary 6.3 and the numbers of Section 7, on top of `WeightFourDatum`. Not Theorem 5.3, which rests on a theorem of Roitman |
| *Research Note: The Transformer as Harmonic Completion Solver* ([`harmonic-completion-solver`](https://github.com/johnzfitch/harmonic-completion-solver)) | [`HarmonicCompletion`](HarmonicCompletion/README.md) | the mathematical facts that Sections 1, 2, 3.2 and 5 use, on top of the libraries for papers 01, 01b and 05; not Hypotheses 3.1 and 3.2, which are predictions about trained models |
| *Albert 27* ([`albert-27`](https://github.com/johnzfitch/albert-27)) | [`Albert27`](Albert27/README.md) | the statements on the Albert algebra and its cubic (Sections 2 to 7), on the Heisenberg algebra (Sections 8 and 11, Appendix B), Theorems 9.3, 9.9, 10.2 and 10.3 on the affine modules `V^k`, which are constructed, Theorem 9.6 on local extensions at level 9, and the fusion coefficients of Theorem 9.4 and Corollary 9.5 by the formula of Kac and Walton; not the Jacobi operator, the statements on manifolds, intertwining operators, and the decomposition in Theorem 10.1 |
| *Softmax Beyond the Simplex* ([`gibbs-chart`](https://github.com/johnzfitch/gibbs-chart)) | [`GibbsChart`](GibbsChart/README.md) | the theory of Euclidean Jordan algebras that the paper uses, without a classification (the spectral theorem, the cone, transitivity on frames, the decomposition into simple ideals), and on it the numbered results on the Gibbs chart and the polar transporter. The stabilizer of a frame of `H₃(𝕆)` is the spin group of the norm of `𝕆` with its vector and half-spin representations, and `Aut(H₃(𝕆))` is compact and connected with a Lie algebra of dimension 52; not that it is a simple Lie group of type `F₄` |
| *The Weight-Four Datum* ([`weight-four-datum`](https://github.com/johnzfitch/weight-four-datum)) | [`AlbertModules`](AlbertModules/README.md) | the irreducibility and the highest weights of the modules in Lemmas 2.1 and 2.2, the **324** in Proposition I.3 for every central charge, and the decomposition (23) of *Eiconal Algebras in Dimension Twenty-Six* over every field of characteristic zero, without tables or a computer algebra system |
| *Eiconal Algebras in Dimension Twenty-Six* ([`eiconal-algebras`](https://github.com/johnzfitch/eiconal-algebras)) | [`BareCubic`](BareCubic/README.md) | Theorem 13.1, on cubic forms in 27 variables, without the classification of simple Lie algebras, and the types `E₆` and `F₄` in Corollary 13.2 |
| *Every Context Casts a Shadow* ([`every-context-casts-a-shadow`](https://github.com/johnzfitch/every-context-casts-a-shadow)) | [`KernelCertificates`](KernelCertificates/README.md) | the numerical tables: Table 1, the tables of *Shadow KV* (Section 3), *Scoped Spectral Memory* (Appendix B) and *The Measure Deformation Bridge* (Appendix A), and the thresholds. Each eigenvalue lies in a proved interval, and Lean's kernel does the arithmetic |
| *Two Apparatuses Stop Just Short* ([`two-apparatuses`](https://github.com/johnzfitch/two-apparatuses)) | [`TwoApparatuses`](TwoApparatuses/README.md) | the Bridge Theorem, the theorem on the weights of the oscillator representation, with proofs of the theorems of Stone–von Neumann and Shale–Weil, and the results of Section 6 on the Lambert sum, the Weyl–Hankel transform and the Mordell integral. Entry 2.1.1 of Ramanujan (Theorem 6.7), which the paper cites, only after integration in `x` and with smoothed terms |
| *A Mapping Calculus for the Hyperbolic Atlas* ([`hyperbolic-atlas-mapping`](https://github.com/johnzfitch/hyperbolic-atlas-mapping)) | [`AtlasMapping`](AtlasMapping/README.md) | Propositions 4.1 and 5.1, Theorem 6.1 and Remark 6.2, for the category of totally geodesic embeddings, and the identities behind the composition table of Section 8; not the theta correspondence, the Hopf fibrations and the Deligne categories |
| *Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra* ([`albert-pair-channels`](https://github.com/johnzfitch/albert-pair-channels)) | [`AlbertPairChannels`](AlbertPairChannels/README.md) | Sections 2 to 7: the decomposition of `V⊗V`, the five channels, the type ledger, polar transport, the stabilizers of generic pairs and triples, the separation theorem, strong regularity, and the generic rank of the pair words of `n` elements. Lemma 4.2 and the polar theorems of Section 5 for every Euclidean Jordan algebra. Not the alcove in Proposition 6.1(2) and the ring of the invariant polynomials on `𝔣₄` (Corollary 6.2); Theorem 5.7 for the units of a Banach algebra, Proposition 6.21 for `F₄` |
| *The Triple Coincidence at c = 26* ([`triple-coincidence`](https://github.com/johnzfitch/triple-coincidence)) | [`TripleCoincidence`](TripleCoincidence/README.md) | the theorem of Chevalley and Schafer, the uniqueness of the **26**, Theorem 5.1, Propositions 5.2, 7.1 and 8.1, Theorems 8.3 and 8.4, and the **26** in Theorem 8.2; not the space of weight 3 in Theorem 8.2 and not Theorem 9.1 |
| *The Scalar Residue Completion Theorem* ([`scalar-residue-completion`](https://github.com/johnzfitch/scalar-residue-completion)) | [`ScalarResidue`](ScalarResidue/README.md) | all numbered results, among them Theorem 6.1 (A) to (E), with the Witt and Virasoro algebras constructed and the class of the Virasoro cocycle, which the paper cites, and the remarks that have a mathematical statement; the other three remarks are left out |
| *The Shadow Line* ([`shadow-line`](https://github.com/johnzfitch/shadow-line)) | [`ShadowLine`](ShadowLine/README.md) | Propositions 1.1, 4.1, 5.1, 6.1 and 7.1 and Lemmas 2.1, 3.1, 8.1 and 9.1, for `ℂHⁿ` with `n ≥ 2` and for the octonions in Section 6: the horospheres, the hypersurfaces `M_r`, the helices, the root system of `F₄`, the Cartan involution and the Cayley plane; not the two classifications that Lemma 9.1 and Definition 6.1 cite, and not the framework remarks |
| *Exactly Three Channels Generate F₄-Equivariant Pair Transport, and Invariant Scores Cannot See Its Rotation* ([`albert-edge-transport`](https://github.com/johnzfitch/albert-edge-transport)) | [`AlbertEdgeTransport`](AlbertEdgeTransport/README.md) | the propositions, theorems, lemmas and corollaries that the paper proves, with the constructions of Sections 6 and 10, on top of `AlbertPairChannels` and `GibbsChart`: the block of equation (6.1) is defined in full, and Theorem 6.31 is proved for it. The results that the paper quotes are in `AlbertPairChannels` and in the project of the gauge note; not the measured values and the operation counts |
| *The Volume Gap at Five-Valent Vertices* ([`five-valent-volume-gap`](https://github.com/johnzfitch/five-valent-volume-gap)) | [`VolumeGap`](VolumeGap/README.md) | a beginning, for the explicit matrices: the four-valent law (Theorem 3.1), the gap for one triple product (Theorem 5.4) and the recoupling grid with one identity; not the other theorems, and not that the matrices are the volume operator |
| *Bohr–Sommerfeld Asymptotics for Limit-Circle Jacobi Matrices* ([`limit-circle-jacobi-asymptotics`](https://github.com/johnzfitch/limit-circle-jacobi-asymptotics)) | [`LimitCircle`](LimitCircle/README.md) | a beginning: the definitions of Section 2 with equations (2) to (4), (8) and (9); no theorem on eigenvalues |
<!-- end -->

The formalization of *When Is Operator-Valued Attention More Than Scalar Attention?* is a
separate project, next to its paper in [`operator-attention-gauge/lean`](https://github.com/johnzfitch/operator-attention-gauge).
What each library leaves out is in the section "Not formalized" of its own `README.md`.

## What the formalization found

The main points that touch a statement or a proof. The papers were corrected from 24 to 27 December 2026, and this
is what the text before that said and what it says now. Each library's `README.md` has the details, and also
the smaller remarks on wording.

**Statements that needed a change**

- **Ground-State Absoluteness, Theorem 2.1(d).** For `k < 2` the paper called the coefficient "not
  consistent" because its variance has a positive limit. Consistency in the sense of part (c),
  convergence in probability, is not ruled out by that: `consistent_example` satisfies the whole signal
  model and converges. The paper now makes the claim in mean square (`tendsto_variance`), and in
  probability if the noise has the same distribution in every session (`not_consistent_of_identDistrib`).
- **On the Eliminability, Theorem 5.2, "at least two `memcpy` operations".** This needs a host that
  changes memory only by `memcpy`, and a first phase that is fixed before the result is known. The
  theorem stated neither, and without either one there are calls with a single `memcpy`
  (`one_memcpy_with_store`, `one_memcpy_of_known_result`). With both it holds (`two_memcpys`), and the
  paper now has both.
- **Entropy-Stratified Reconstruction, Theorem 3.4.** The theorem did not say that the reconstruction
  must not depend on which files the oracle covers (`detect_one_dependent` is an example where it does and
  the formula fails). This is now a hypothesis of the theorem.
- **Ground-State Absoluteness, Theorem 2.8(a) to (c).** The bound `‖R_⊥‖² ≤ E/λ_1` was stated for any
  error `R`. It needs `R ∈ H¹`: there is a step function with `R' = 0` almost everywhere, so that the
  integral `E` is `0`, but `R_⊥ ≠ 0` (`isolation_step`). The paper now assumes `R ∈ H¹` in these parts.
- **The Astroid Tower, Theorem 6.2 and Proposition 5.1.** For `a < 0` the equation `ρ² = as² + bs + c` gives an
  ellipse only if `b² > 4ac` (`intrinsic_conic`, `intrinsic_empty`), and `ρⁿ = cos nω` with rational `n` is an
  algebraic curve only if `n ≠ 0` (`sinSpiral_zero`). Neither condition was stated, and both are now.
- **Eiconal Algebras in Dimension Twenty-Six, Definition 2.1 and Remark 2.1.** A simple exceptional Jordan algebra
  has dimension 27 only if it is central: `H₃(𝕆)` over `ℂ`, read as an algebra over `ℝ`, has dimension 54
  (`exists_albert_dim_54`). `J_spin(W, q)` is simple only for `dim W ≥ 2` (`JSpin.not_isSimpleRing_line`). The
  paper now has both conditions.
- **Reading the Residual, abstract and summary.** Both said "for independent tokens, precisely when the
  cross-moment has rank at least two". This also needs that all tokens have the same law and that there
  are at least two of them, as Section 4.2 says (`rank_criterion_needs_identical_laws`). Both now say "for
  two or more i.i.d. tokens".
- **Shadow Tokens: Mathematical Proofs, Theorems 5.1 and 8.1; Shadow KV, Theorem A.4; The Measure Deformation Bridge,
  Proposition 6.3.** The bound on the truncation error with the factor `λ_r^{-2m}` is false for `r = 0`: a constant shadow has
  `L_k ĝ = 0` (`truncation_bound_zero`, `kv_truncation_false_at_zero`, `truncation_bound_fails`). All of them now say `r ≥ 1`.
- **The Measure Deformation Bridge, Definition 2.1.** `L = log(Y/ε)` and `[a, b] = [log ε, 0]` agree only for `Y = 1`, which was not
  said. On an interval with `ε ≥ 1`, Theorem 4.2(iii) and Corollary 4.3 are false (`main_iii_fails`, `conservative_fails`). The
  definition now has `Y = 1`.
- **The Measure Deformation Bridge, supplement, Remark 3.1.** It called its list of weight-shifting operators exhaustive. `F ↦ y^k conj F`
  is missing (`conj_slash`). The set of weights is complete, for every intertwiner and not only for chains of the listed ones
  (`intertwiner_iff`), and the remark now says and proves this. It also says now that the Eichler integral commutes with the action only up
  to polynomials (`eichler_slash`, `eichler_unique`).
- **Scoped Spectral Memory, Section 5.4.** At small `λ` "all resolved modes have similar fidelity" was not right: at the session level the four
  resolved modes have `0.99`, `0.97`, `0.91` and `0.70` (`lambda_table_F3_F4`). The paper now says so.
- **Scoped Spectral Memory, Section 5.1.** For large `λ` the text said "only mode `0` survives" and `F_0/F_1 ≫ 1`. The ratio stays
  below `σ_0/σ_1`, which tends to `1` on long spans (`Scope.ratio_bounds`, `ratio_lt_of_long`), and for `λ > σ_0` mode `0` does not
  reach half-fidelity either (`Scope.only_identity_iff`). The paper now says this. Its Theorem 3.1(a) now has `0 < λ < ∞`
  (`Scope.not_order_lam_zero`).
- **The Substrate, (L2) and (11).** The bound in (L2) needs `u ∈ H¹` (`gap_step`), and the symbol in (11) is strictly decreasing only
  under a condition such as `k > 0` (`symbol_neg_weight`). The paper now has both.
- **The Householder Seam, Proposition 3.1(3).** It said that two representatives of the class agree only for "coordinated local
  sections", without saying what that means. It now gives a condition under which they agree, and the proof gives the exact one
  (`kappa_eq_section_iff`). The equality of the classes was right.
- **The Householder Seam, Corollary 10.1.** "The projective planes in `ℝP^{m-1}`" are examples only if they are linear
  (`projective_plane`). For `m ≥ 5` there are embedded planes on which the class is zero (`embedded_plane`). The paper now says "linear".
- **The Householder Seam, Theorem 8.1(4).** The theorem did not say on which index set and which spaces the transport acts. It is formed at
  each point, and at one point the square roots can always be made to close (`EdgeLift.transport_strict_at`). That they do not close is a
  statement on the whole space, for every cover and every choice (`seam_scalar_residue_projective`). The paper now says both.
- **The Barnes–Gindikin Symbol at Fractional Rank, Proposition 7.7.** The growth (46) of `log |𝒢_h(x + iT, s)|` was stated for every
  `s`. If `B_h` has a pole at `s + h`, the symbol is `0` for all `T > 0` (`symbol_eq_zero`, `symbol_rank_growth_fails`). These `s` are now
  excluded, and for all others the formula holds (`symbol_rank_growth`).
- **The Weight-Four Datum, Theorem 7.1(i).** The quotient `Q₄` was used in Theorems 7.1 and 7.3 and never defined. The paper now
  defines it as `V₄/L_{-1}V₃`.
- **Every Context Casts a Shadow, Definition 3.1.** It allowed a shadow for which the integral `g*` diverges, such as `E₄` for `k = -2`
  (`eisenstein_diverges`), and a completion that is not a harmonic Maass form, such as `exp(j)` (`exp_jFun_not_isHarmonicMaass`). The shadow
  is now a cusp form if `k ≤ 1`, and the growth at the cusps is a condition.
- **Every Context Casts a Shadow, Theorems 4.6 and 4.8 and Appendices A and B.** The bounds need `k ≥ 0` (`session_bound_fails`,
  `trapezoid_convergence_fails`, `integrand_bounds_fail`). The paper now says so. It uses `k = 3/2`, where they hold.
- **Every Context Casts a Shadow, Lemmas A.1 and B.3.** Lemma A.1 used that the coefficients of a cusp form grow at most polynomially and
  gave no reason. It is Hecke's bound (`IsCuspForm.coeff_sq_le`). The proof of Lemma 5.5 by Lemma B.3 left out the parts of the integral
  outside `[ε, Y]` (`differentiated_residual`). The paper now says both.
- **Every Context Casts a Shadow, Proposition 4.11.** The proof said that `‖F''‖_∞` is larger off the imaginary axis. For a single term of
  the shadow, and for coefficients `b_n ≥ 0`, it is the other way round (`single_second_deriv_lt_axis`, `norm_second_deriv_lt_axis`). The
  proposition now claims the constant phase of the kernel, and for a single term that `|F''|` is largest on the axis. For a whole cusp form
  it compares nothing: there the maximum can be larger or smaller off the axis, as computed values for `η(24τ)` show.
- **Ramanujan's Completion Machine, Definition 2.5 and Remark 2.6.** Under conditions (i) and (ii) the effective rank depends on the
  extension (`deff_depends_on_extension`, `hyperbolic_extension`). The author had meant a further condition, and the definition now has it.
  An extension of this kind does not make a divergent series converge either (`Datum.Extension.converges_of_converges`), which the
  remark had said.
- **Ramanujan's Completion Machine, Definition 2.1.** The level clause did not bound the denominators of the exponents
  (`level_clause_insufficient`), and with a product of signs the series of indefinite type does not converge
  (`Datum.not_converges_of_signs`). The clause now speaks of the dual lattice, and the factor is a product of differences of two signs.
- **Ramanujan's Completion Machine, Proposition 6.2 and Theorem 18.5.** Proposition 6.2 used the theta function `ϑ` and the function `R`
  without a definition and did not say where equation (25) holds. The last paragraph of Theorem 18.5 did not say which sub-arrangements
  occur in the recursion. The paper now defines both and states the hypothesis (`appell_mordell`, `wall_factorization`).
- **The Mock Ending Completed, Theorem 2.2.** For the decorated tower the statement needs that the walls are listed according to an order on the
  decorations (`decorated_ordered_fails`). The paper now asks for it and has the proof (`sorted_functoriality`).
- **Three Models, One Forcing, Definitions 3.1 and 4.5 and Section 2.3.** The Poisson integral needs `Re s > 1/2`
  (`not_integrable_poissonKernel`), and the Eichler integral `k > 1` and a decay at `i∞` (`not_integrableOn_mode`). The left action by
  inverses has the `K`-types `-k + 2ℤ` where the text had `k + 2ℤ` (`slash_inv_kUp_lowV`). All three are corrected. A second correction makes an exception in Theorem 4.2, where the
  spectrum does not have both signs of `n` for every `s` (`jacquetConst_eq_zero_iff`), and puts two of the three symbols of
  Theorem 1.2 at `s = 3/4` (`unified`).
- **Beyond the Communication Map, Proposition 4.4 and Definition B.1.** The chance law needs rank `r ≥ 2` (`traceless_eq_bot`). The
  compact angle of a 2 × 2 operator exists only for positive determinant (`compactAngle_needs_det`). Neither was said. The second
  point reaches the measurements: 243 of the 564 rows behind Table 11 have no compact angle, and the paper now says so and gives
  the medians without them.
- **Beyond the Communication Map, Theorem 4.1(d).** The rotation is left open on `ker(q^{1/2} K^{1/2})`, not only on the common
  nullspace of `q` and `K`, which can be smaller (`open_space_example`).

- **Classical Foundations, Theorem 3.5(i), Theorem 4.6 and Corollary 5.6.** The extension lies in `A²_k(ℍ)` only for `k > 1`
  (`extension_not_mem_bergman`), the session cocycle needs `k ≥ 0` (`session_period_integral_fails`), and the correction of a mock form
  is not unique, because harmonic Maass forms can be added (`correction_not_unique`).
- **Classical Foundations, Proposition 4.11 and Definition 6.1.** No nonzero cusp form has only coefficients `b_n ≥ 0`
  (`cuspForm_coeff_eq_zero`); the condition is now `g(it) > 0`. The definition works only for `Y = 1`, as in *The Measure Deformation Bridge*.
- **The Astroid Tower, Proposition 8.2.** The Mercator–Sumner lines that are images of parallels or meridians are straight, and so
  panalgebraic (`panalgebraic_sumner_pole`). Only the others belong on the list (`not_panalgebraic_sumner`).

- **The Albert–Griess Carrier, Remarks 3.1 and 3.2.** An identity from skew-symmetry was claimed for all even fields of weight two. It holds
  for the fields of the paper and not for all (`skew_counterexample`). The value `σ = 3/4` needs `X ≠ 0` (`sigma_primary`).
- **The Weight-Four Datum, Definition 3.1, Lemma 4.1 and (O2).** Without a field in the **273** the fields of the carrier are zero
  (`no_carrier`). The definition now has this field, and Lemma 4.1 no longer excludes the **273** (`composite_span`). Both questions of (O2)
  are answered: `η ≥ -2` is sharp over `ℝ` (`eta_lower_sharp`), and over `ℂ` the intersection is not empty (`complex_grassmannian`).
- **The Barnes–Gindikin Symbol at Fractional Rank, Sections 8.2 and 12.4.** The factor between the pivots and the weights of the Jack
  `z`-measures depends on the partition (`hookBO_not_const`); only its sign is the same on each degree. The first question of Section
  12.4 is answered for `n = 1` (`exists_normMeasure_one_iff_locus`), and with no for every `n` when `rD` and `s` are large.
- **Every Context Casts a Shadow, Remark 6.4.** Which modes carry the disagreement of two weight profiles depends on the sessions. It is
  not always the rapidly varying ones (`modeOne_share_gt`, `short_session_share`).
- **Research Note: The Transformer as Harmonic Completion Solver, Section 5.** The note said that its harmonicity prediction fails if the
  activation norms at position 0 are not maximal. There are activations for which the prediction holds exactly in the limit while the norm at
  position 0 is the smallest at every layer (`harmonicity_not_sink`). The norms at position 0 test the other hypothesis only, and the note now
  says so. It also called the completion "a harmonic Maass form when its residual modularity defect vanishes", which never happens unless the
  reconstruction is zero (`completion_isHarmonicMaass_iff_zero`).
- **Continued Fractions of the NAK Trinity, after (14) and before (19).** Two cited results were stated without their exceptions: the Gauss
  fraction has the value infinity at a zero of the denominator (`gauss_fraction_cut_pole`), and Entry 25 has both sides infinite for some `n`
  (`entry25_pole`). The paper uses neither case, and it names both now.
- **Reading the Residual, Section 5.2.** "The EMA update equations are equivariant" is true for the two-sided recursion with whitened
  gradients (`emaPair_gauge`) and false for the one-sided rule (`one_sided_gauge_iff`). The section now says which one is meant.
- **Two Apparatuses, Proposition 6.4.** `W(s) W(1-s) = 1` was stated for all `s`. At an integer one factor is `0`
  and the other has a pole (`tendsto_W_one`). The paper now says "for every `s ∉ ℤ`" (`W_mul_W`), which is all that the
  involution needs.
- **A Mapping Calculus for the Hyperbolic Atlas, Section 2.2 and Proposition 5.1.** The category was generated by all
  seven families of maps, and the proof that the ladder has no colimit turned each map into a nonzero homomorphism of Lie
  algebras. For two of the families there is none (`hom_to_sphere_eq_zero`, `eq_zero_of_sl2`). The morphisms are now the
  totally geodesic embeddings, and for them the proposition and its proof hold (`no_cocone_of_not_isConst`).
- **A Mapping Calculus for the Hyperbolic Atlas, Section 4, N3.** The Wick flip was `(p,q) → (p,q+1)`. It makes a
  spacelike coordinate timelike, so it is `(p,q) → (p-1,q+1)` (`Q_N3`).
- **The Triple Coincidence, Proposition 7.1.** "No `F₄`-invariant subspace except `{0}`" lacked the word "proper" (`invariant_V`).
- **The Shadow Line, Lemma 8.1.** "The reverse of a bicolored path is not a bicolored path" was false: Definition 8.1 let the two graphs
  have a common edge (`reverse_false_common_edge`) and allowed `p = 0` or `q = 0` (`reverse_false_one_color`). The definition now has both
  conditions. Definition 1.2 and Lemma 3.1 now say `n ≥ 2` (`hopf_of_dim_one`) and that the subgroups are connected.
- **The Scalar Residue Completion Theorem.** Three conditions were missing: a primitive idempotent is not zero (`zero_printed_primitive`), `c ≠ 0` for
  the Virasoro part (`vir_grammar`), and the spaces in Proposition 5.1 are not zero (`transport_zero_space`). The reduction in the proof of Lemma 3.1
  needed automorphisms, not the structure group (`structure_group_spectrum`). The paper has the conditions and new proofs since December 2026; its
  source was rebuilt from the PDF.
- **Exactly Three Channels Generate F₄-Equivariant Pair Transport, Theorem 6.15.** The formula for the mixed derivative of `Γ_c` needs a lift
  that is defined on a neighborhood of `(e, e)` and continuous there. Without continuity it is false (`lift_continuity_needed`). The proof was
  right for the lift that the paper uses, the local logarithm. The theorem now has the condition, and Section 6.8 assumes it for the later
  expansions.
- **Exactly Three Channels Generate F₄-Equivariant Pair Transport, Proposition A.1(2).** The leading term of the Jacobian near a collision has
  the printed constant only where all three eigenvalues collide. Where two collide, the order is the same and the constant is smaller
  (`polar_jacobian_collision`). The paper now says both.

**Gaps in proofs**

- **Two Apparatuses, Corollary 3.3 and Theorem 6.7.** The proof of the corollary said that only one pair of weights is lowest in
  both parity sectors; there are two orders (`shadow_pair_unordered`), and it now names the order. The sketch for the
  theorem counted the terms at an integer `x` fully, and now with weight `1/2` (`sharp_cutoff_at_integer`).
- **The Mock Ending Completed, Theorem 14.2.** The proof that vanishing projections do not suffice named no datum with a nonzero class. It has
  one now. The Lean example is a simpler one (`projection_converse_fails`).
- **The Wobble Bound, Corollary 6.3.** The step from the points on the circle to the tabulated values
  compared with the runner-up among 117 partitions, not among all. The corollary is true, and the paper
  now proves it for the tabulated values directly, as `mayer_optimal_table` does.
- **Continued Fractions of the NAK Trinity, Theorem 5.1, last sentence.** The convergents `A_n(ξ)` "do not
  converge" for real `ξ`. The proof compared consecutive convergents, but at `ξ = 0` one of any two is a pole and
  the others are `0` (`convA_zero`). The statement now says that a pole counts as the value infinity and that there
  is no finite limit, and the proof covers every real `ξ`. The library proves more: there is no limit in
  `ℝ ∪ {∞}` either (`convA_not_tendsto`).
- **Every Context Casts a Shadow, Remark 5.4.** The crossing of the two fidelities was claimed for every `k > 1` and `λ > 0`, with an
  argument for long intervals only. The claim is true, and the remark now has the argument for short intervals (`robin_short`).
- **Pair Channels, Proposition 7.6.** For `n ≥ 11` the proof ended with the rank of the differential and did not say why the words
  then separate nearby orbits. The paper now has this step (`arity_separation`).

**Questions that the papers called open**

- **Every Context Casts a Shadow, Section 8.8, item (iv); Classical Foundations, Section 10.7; The Measure Deformation Bridge,
  Section 3.1.** A differential operator that commutes with the memory operator was expected for `k = 3/2`. For `0 < k ≠ 1` there is
  none of positive order with smooth coefficients (`EichlerKernel.no_commuting`), and none that has all its eigenfunctions
  (`EichlerKernel.no_common_equation`). The first two papers now have a proof.
- **Eiconal Algebras in Dimension Twenty-Six, Section 14.2, first point.** `dimensions` and `exists_coordinates`
  prove both halves of it without a classification of Jordan or Lie algebras. The paper now has both proofs, as
  Theorems 10.10 and 10.13. The methods are known, from Cartan, Springer and Tkachev, and Section 1.5 of the paper
  says from where. It also says that the dichotomy of Theorem 5.1 is contained in the classification of
  pseudocomposition algebras.
- **Eiconal Algebras in Dimension Twenty-Six, Section 14.2.** `MetricAlgebra.defect_converse` proves the converse to the
  defect identity for `n ≥ 3`, and `Herm3.glennie_value` computes a nonzero value of Glennie's identity. The paper now has them as
  Proposition 10.14 and in Remark 6.1.

## Building

Run these in this folder, `lean/`. `elan` installs the version of Lean that `lean-toolchain` names.

    lake exe cache get        # once: download compiled Mathlib
    lake build                # all libraries
    lake env lean Axioms.lean # checks the axioms behind every theorem

`lake exe cache get` downloads from `cache.mathlib.org`. Where only the older server can be reached,
`MATHLIB_CACHE_DEBUG_USE_LEGACY=1 lake exe cache get` uses that one.

## Trust

Lean checks the proofs. What a reader has to check is that the statements say what the papers say, and
`CORRESPONDENCE.md` in each folder is meant for that.

`Axioms.lean` goes through every theorem of every library and fails if one depends on an axiom other
than `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no
`sorry`, and finite computations are run by Lean's kernel (`decide +kernel`), not by compiled code.
