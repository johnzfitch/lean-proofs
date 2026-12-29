# Entropy-Stratified Filesystem Reconstruction in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *Entropy-Stratified
Filesystem Reconstruction from Carved File Collections*
([`entropy-stratified-reconstruction/entropy-stratified-reconstruction.tex`](https://github.com/johnzfitch/entropy-stratified-reconstruction)).

All four theorems, Propositions 4.5 and A.2 and Lemma A.1 are proved. The theorem of
Nemhauser, Wolsey and Fisher, which the paper cites for the greedy bound, is proved too, so no cited
result is assumed.
`CORRESPONDENCE.md` prints the Lean statements next to the paper's statements.

## Statements

| Paper | Lean | File |
|---|---|---|
| Definition 2.1, placements, and their number `\|Nodes\|^N` | `card_placements_all` | `Graph.lean` |
| Definition 2.2, reference graph | `RefGraph`, `relPath`, `relPath_down_iff`, `relPath_up_iff` | `Graph.lean` |
| Definition 2.3, rigid component; an isolated file is one; an unknown `..` is not reversible | `RefGraph.Rigid`, `rigid_of_original`, `rigid_of_isolated`, `resolveUp_not_injective`, `resolveUp_eq_iff` | `Graph.lean` |
| **Theorem 2.4**, dimensionality reduction | `placements_bijective`, `card_placements` | `Graph.lean` |
| Remark 2.5, typical reduction | not formalized | |
| Definition 2.6, the score `e(f)`, its range and its equality case | `score`, `score_mem`, `score_eq_half_iff` | `Score.lean` |
| Definition 2.7, the three strata | `strata_partition`, `no_information_stochastic` | `Score.lean` |
| Remark 2.8, the stratum determines the algorithm | not formalized | |
| Definition 2.9, gap sequence and burst; every file lies in exactly one burst | `gap`, `IsBurst`, `existsUnique_burst` | `Burst.lean` |
| Remark 2.10, DFS traversal heuristic | not formalized | |
| Remark 2.11, interaction with the reference graph | not formalized | |
| Definition 3.1, log oracle | `Oracle`, `Oracle.Correct` | `Oracle.lean` |
| Remark 3.2, coverage that varies from file to file (last sentence only) | `prob_exposed`, `detect_one_of_le`, `detect_all_of_le`, `detect_one_min_not_eq` | `Oracle.lean` |
| Definition 3.3, conflict set and consistency score | `conflicts`, `consistencyScore`, `consistencyScore_mem` | `Oracle.lean` |
| **Theorem 3.4**, error detection | `detect_one`, `detect_all`, `expected_misplaced_eq`, `expected_misplaced`, `detect_one_dependent` | `Oracle.lean` |
| Definition 4.1, question value, and the text after it | `questionValue`, `information_gain`, `no_information` | `Questions.lean`, `Entropy.lean` |
| **Theorem 4.2**, submodularity and the greedy batch | `cumulative_eq_value`, `value_monotone`, `value_submodular`, `greedy_batch`, `exists_greedyBatch` | `Questions.lean` |
| The cited theorem of Nemhauser, Wolsey and Fisher | `greedy_bound`, `greedy_ratio` | `Greedy.lean` |
| Definition 4.3, propagation operator and update | `propagation`, `update`, `update_isDist`, `update_eq_self`, `factor_cancels` | `Stability.lean` |
| **Theorem 4.4**(a), spectral radius | `spectralRadius_propagation_le` | `Stability.lean` |
| **Theorem 4.4**(b), the effect of one answer | `total_change_le` | `Stability.lean` |
| **Theorem 4.4**(c), contraction of the errors | `norm_contraction` | `Stability.lean` |
| Text after Theorem 4.4, the choice of `λ₀` | `rowBound_le`, `rowBound_lt_one`, `exists_rowBound_lt_one`, `rpow_at_half` | `Stability.lean` |
| Section 4.3, step size of the kernel update | `posDef_update_iff` | `StepSize.lean` |
| **Proposition 4.5**, all statements, and the example before it | `kernelDist_kernelUpdate`, `weight_kernelUpdate_le`, `rowBound_kernelUpdate_le`, `stability_kernelUpdate`, `kernelUpdate_example` | `KernelWeights.lean`, from `StepSize.lean` and `Correction.lean` |
| Section 4.3, the kernel after one and after several corrections | `kernelUpdate_inv`, `step_bound_update`, `repeated_update_posDef_iff`, `corrections_posDef` | `Correction.lean` |
| Section 4.3, retraction and re-propagation | `Session.correct`, `correct_isDist`, `correct_dist`; `update_injective`, `update_one_not_injective`, `update_order` | `Correction.lean` |
| Section 4.3, conflict check | `new_conflicts`, `no_conflict_iff` | `Correction.lean` |
| Lemma A.1, path independence | `path_independence`, `rigid_iff_cycles` | `Graph.lean` |
| Appendix A.2, the XOR example, and entropy as coverage | `xor_information`, `sumInfo_monotone`, `not_submodular_sumInfo`, `entropy_coverage` | `Information.lean` |
| **Proposition A.2**, Cartesian tree recovery | `contract_cartesian`, `cartesian_recovery` | `CartesianTree.lean`, `CartesianTime.lean` |

## Where the formal statement differs from the paper

- **Labels (Definitions 2.2 and 2.3).** A reversible label is a bijection of a space `X` of
  conceivable positions, and the nodes of the tree are a subset `N` of `X`. So reversibility is part
  of the type of a label. `relPath` gives the case the paper has in mind: positions are reduced
  words in the names, and leaving a directory with the known name `s` multiplies by `s⁻¹`. On
  directories this is the usual resolution of paths (`relPath_down_iff`, `relPath_up_iff`), and
  labels taken from an actual tree make every component rigid (`rigid_of_original`). `Pos(C)` asks
  that every file resolves to a node along every path from the anchor. In a rigid component one path
  is enough (`mem_Pos_iff`).
- **Theorem 2.4.** The isomorphism is stated as what it is, evaluation at the anchors, for any
  choice of one anchor in each component. The "effective dimension" is the number of factors.
- **Definition 2.6.** Degree and depth are given natural numbers, and the two indicators are given
  truth values. They are not computed from a graph.
- **Definition 2.9.** The paper only defines a burst. `existsUnique_burst` is an addition.
- **Definition 3.3.** Nodes and paths are the same type, so `π(f) ≠ ℒ(f)` makes sense. The case
  `κ = 1` of an oracle with empty domain is not written out, because Lean sets `0/0 = 0`.
- **Theorem 3.4.** The oracle is a random partial function. "Independently" is asked of the events
  that a file lies in its domain. In (a) and (b) the reconstruction is a fixed function. The paper
  only asks that it does not depend on which files the oracle covers. For a random reconstruction that
  is independent of the coverage, the statement follows by conditioning on it, and this step is not
  formalized. In (b) the misplaced sets need not be disjoint.
- **Theorem 3.4, last sentence.** "About `mεc̄`" is read as in the paper's proof: the `m` answers are
  about different components, each is wrong with probability `ε`, and a wrong answer misplaces just
  its own component. Then the expected number of misplaced files is `ε` times the number of files in
  these components (`expected_misplaced_eq`), and that is `mεc̄`. `expected_misplaced` is the case
  in which their average size `c̄` is `N/K`.
- **Definition 4.1.** The size `|C_k|` is a given natural number. The placements `X_k` are
  measurable functions with finitely many values on an arbitrary probability space. Mathlib has no
  Shannon entropy for random variables, so `Entropy.lean` defines it, in bits, and proves the chain
  rule and that conditioning reduces entropy.
- **Theorem 4.2.** Each greedy step adds a question that has not been asked, with ties broken in any
  way, so `L` is at most the number of components, as the phrase "a set of `L` questions" implies.
  `exists_greedyBatch` proves that such a sequence of steps exists for every such `L`.
- **Theorem 4.4.** The feature vectors are points of any metric space. The hypothesis that they are
  distinct is not used. It follows from `r₀ < 1` (`injective_of_rowBound_lt_one`). Part (b) does not
  need `r₀ < 1` either. The spectral radius is taken over the complex numbers, so it covers all
  eigenvalues. A placement distribution lives on a finite set of paths, and the set of paths
  consistent with the answer may differ from component to component.
- **Theorem 4.4(b).** Total variation distance is half the `ℓ¹` distance. `tv_isGreatest` proves
  that this is the largest difference between the probabilities of an event.
- **Theorem 4.4(c).** That errors satisfy `e_{t+1} ≤ P_t e_t` is a hypothesis here, as in the paper.
- **Proposition 4.5.** `KernelSpace hK` is `ℝⁿ` with the metric of the kernel `K`, so the definitions of
  Theorem 4.4 are used for the same feature vectors in two metric spaces. `λ ≥ 0` is enough.
- **Section 4.3.** The condition on the step size is proved for `δφ ≠ 0`, since `1/0` has no
  meaning. The paper writes `Σ` for the kernel, and the Lean files write `K`. The paper describes the
  procedure in words. In `Correction.lean` the system stores the
  kernel and the list of the answers, and everything else is derived from them. An answer places a
  component on a path and updates the other components as in Definition 4.3. In the paper
  the weights are `exp(-λ d)` with the metric `d` of the kernel. In Lean they are an arbitrary function
  of `K` with values in `[0, 1]`, which includes this case. The weight `1` occurs in Definition 4.3 exactly when two components have the same
  feature vector. A correction removes an answer from the list and updates the kernel. "Retraction"
  is then a theorem: the derived distributions are those of a session in which the answer was never
  given (`correct_dist`). The procedure derives everything again instead of undoing single updates.
  `update_one_not_injective` shows why that is needed for the weight `1`, and `update_order` that
  the answers have to be applied in their old order. For answers that are given or corrected with
  the oracle, Theorem 3.4 says nothing; `new_conflicts` and `no_conflict_iff` only describe the
  result of the check for a correct oracle. They hold for any two placements `π` and `π'`. The paper
  does not say how a placement is read off from the distributions, so the check is not connected
  with the distributions of a session.
- **Proposition A.2, "in `O(n)` time".** Lean has no built-in notion of running time. The stack
  algorithm and the contraction are written as functions that also return the number of calls they
  make. Outside the recursive calls, one call compares two numbers at most once and applies a fixed
  number of constructors. `cartesian_recovery` proves that at most `10 n` calls are needed. That
  reading the numbers takes constant time is a convention of the model.

## What the formalization found in the paper

The paper was corrected on 24 December 2026; the points below describe the text before that.

Theorem 3.4 lacked a hypothesis, and without it part (a) can fail. No other theorem was false. Four
more passages said slightly more than what is true, or left a case open.

- **Theorem 3.4.** The reconstruction must not depend on which files the oracle covers. The paper
  did not state this, and its system also uses the log oracle to score files and to correct
  placements. `detect_one_dependent` has two files, each covered with probability `1/2`, and a
  reconstruction that misplaces the first file if the oracle misses it, and otherwise the second.
  One file is misplaced in every case, a conflict appears with probability `1/4`, and the formula of
  part (a) gives `1/2`. The condition is now a hypothesis of the theorem. Section 5 says that a
  reconstruction made or corrected with the help of the oracle is not covered, and the conclusion
  has the condition too.
- **Theorem 3.4, last sentence.** The average size that enters is the one of the components asked
  about, not of all components. The question value of Section 4.1 favours large components. For
  example, take two components with `1` and `99` files, one question, and `μ = 0`. The greedy choice
  asks about the larger one, and the expected number is `99ε`. The paper gave `mεN/K`, here `50ε`.
  It now gives `mεc̄`, where `c̄` is the average size of the `m` components asked about.
- **Remark 3.2.** The paper said that Theorem 3.4 "holds with `p` replaced by the least coverage
  probability among the misplaced files". That is right for the lower bounds (`detect_one_of_le`,
  `detect_all_of_le`). The equality in part (a) becomes an inequality. `detect_one_min_not_eq` has
  two misplaced files with coverage `0.1` and `0.5`: a conflict appears with probability `0.55`, and
  the formula with the least probability gives `0.19`. The remark now claims only the lower bounds.
- **Definition 3.3.** If the oracle covers no file, `κ = 1 - |𝒦|/|dom ℒ|` is `0/0`. Theorem 4.4
  needs `κ_t ∈ (0, 1]`, and the paper did not fix a value. The value `1`, for no conflict seen, fits
  `consistencyScore_eq_one_iff`, and the definition now says `κ = 1` in this case.
- **Proof of Theorem 4.4(b).** The proof bounded the "total variation norm" of `q_j' - q_j` by
  `w_jk`. This holds for the total variation distance, half the `ℓ¹` norm, which is what the theorem
  uses. In measure theory the total variation norm is the `ℓ¹` norm itself, and that can be close to
  `2 w_jk`: for `q = (1/100, 99/100)` conditioned on the first path it is `1.98 w_jk`
  (`l1_change_example`). The proof now speaks of the total variation distance.

One hypothesis is redundant: in Theorem 4.4 the feature vectors are distinct as soon as `r₀ < 1`. The
paper keeps it, because it is what makes the choice of `λ₀` possible (`exists_rowBound_lt_one`).

## Not formalized

- Remark 2.5 (typical reduction), the table of source trees after it, the 10 percent coverage in
  Remark 3.2, and Section 5: numbers that are measured or assumed.
- Remark 2.8 (the stratum determines the algorithm), Remarks 2.10 and 2.11 (bursts as a signal for
  the tree): advice and heuristics.
- The hardness statements of Appendix A.2: the paper cites them. The identity they rest on,
  `H(X_S) = |⋃_{k ∈ S} U_k|`, is proved (`entropy_coverage`).
- In Section 4.3 the choice of the step and of the feature difference `δφ`. The paper leaves them open.

## Trust

Every theorem in `CORRESPONDENCE.md` was checked with `#print axioms`. They depend only on
`propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no
`sorry`, and no check is delegated to compiled code.
