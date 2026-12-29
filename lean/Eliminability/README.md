# Eliminability

Lean 4 formalization of *On the Eliminability of Isomorphic Intermediate Representations in
Polyglot Runtime Boundaries* ([`eliminability/eliminability.tex`](https://github.com/johnzfitch/eliminability)), with Lean 4.35.0 and
Mathlib v4.35.0.

All six theorems, propositions and corollaries of the paper are proved: 4.2, 4.4, 4.5, 5.2, 7.2
and 7.8. `CORRESPONDENCE.md` prints the Lean statements next to the paper's statements. The proofs
use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| File | Contents |
|---|---|
| `Basic.lean` | Section 2: `Rep`, the payload functor `U`, payload isomorphisms, costs |
| `Factorization.lean` | Section 4: chains, Theorem 4.2, Corollary 4.4 |
| `Buffers.lean` | The hypothesis of Theorem 4.2(c), and `Rep` for buffers in one memory |
| `Decomposition.lean` | Corollary 4.5 |
| `Contents.lean` | Base64 and zero-terminated strings |
| `Memory.lean` | Section 5: memory, round-trip calls, Theorem 5.2 and the average bound |
| `DoubleCategory.lean` | Section 7: strict double categories, Definition 7.3, Proposition 7.8 |
| `Equipment.lean` | Section 7: Remark 7.4, the companions as a pseudofunctor |
| `Routes.lean` | Section 7: Proposition 7.2, Remarks 7.5 and 7.7 |
| `Triangle.lean` | Section 7: the PHP-Go-Wasm triangle, and a fibrant instance |

## Statements

| Paper | Lean | File |
|---|---|---|
| Definition 2.1, the category `Rep` | `MemoryOps`, `MemoryOps.model`, `CostModel` | `Basic.lean` |
| Definition 2.2, the byte-payload functor | `ByteSeq`, `MemoryOps.payload`, `MemoryOps.model_map`; the last sentence: `CostModel.payloadIso_iff` | `Basic.lean` |
| Definition 2.3, section-retraction pair | `CostModel.IsSectionRetraction`, `CostModel.IsPayloadRetraction` | `Basic.lean` |
| Remark 2.4, idempotency | `CostModel.idempotent`, `MemoryOps.idempotent_bytes` | `Basic.lean` |
| Definition 2.5, payload isomorphism; the Base64 example | `CostModel.PayloadIso`; `base64_injective`, `base64_pair` | `Basic.lean`, `Contents.lean` |
| Remark 2.6, two-out-of-three and two-out-of-six; the counterexample for identities | `CostModel.PayloadIso.comp`, `CostModel.PayloadIso.of_comp_left`, `CostModel.PayloadIso.of_comp_right`, `two_out_of_three_iso`, `two_out_of_six`, `CostModel.two_out_of_six`; `reversal_counterexample` | `Basic.lean` |
| Definition 2.7, the cost functor, the least cost, the triangle inequality | `CostModel.costFunctor`, `CostModel.d`, `CostModel.d_self`, `CostModel.d_triangle`, `CostModel.d_eq_top_iff`, `CostModel.IsNontrivial` | `Basic.lean` |
| Remark 2.8, the componentwise order and scalar costs (in part) | `cost_incomparable`, `scalarCost`, `scalarCost_strictMono` | `Basic.lean` |
| Remark 2.9, asymmetric costs (in part: `d(x, y) ≠ d(y, x)` is possible, also with finite values) | `d_not_symmetric` | `Basic.lean` |
| Definition 4.1, representation chain | `CostModel.IsChain`, `CostModel.IsRun`, `factor`, `between` | `Factorization.lean` |
| Theorem 4.2, (a) and (b) | `CostModel.factorization` | `Factorization.lean` |
| Theorem 4.2, (c) | `CostModel.direct_least` | `Factorization.lean` |
| Text after Theorem 4.2: the copy hypothesis is needed; only the composite has to preserve the payload, as for Base64 | `CostModel.oneCopy_le_minCost_iff`, `copy_hypothesis_needed`; `CostModel.factorization_of_composite`, `base64_pair` | `Factorization.lean`, `Contents.lean` |
| Text after Theorem 4.2: the hypothesis of (c) holds in disjoint address spaces if the payload is not already in place | `MemoryOps.one_le_copies`, `directCopy_least`, `directCopy_factorization` | `Buffers.lean` |
| Remark 4.3, information-theoretic and implementation eliminability | not formalized | |
| Corollary 4.4, Extism elimination | `extism` | `Factorization.lean` |
| Corollary 4.5, decomposition | `exists_partition`, `IsPartition.range_eq`, `existsUnique_piece`, `CostModel.collapse`, `CostModel.collapse_factor`, `CostModel.collapse_total` | `Decomposition.lean` |
| Definition 5.1, disjoint address-space separation | `Separated`, `Guest`, `RoundTrip`, `roundWrites`, `run`, `Memcpy`, `HostOp` | `Memory.lean` |
| Theorem 5.2, at least `n + m` byte-writes | `writes_lower_bound` | `Memory.lean` |
| Theorem 5.2, at least two `memcpy`s | `two_memcpys` | `Memory.lean` |
| Theorem 5.2, two `memcpy`s suffice | `two_memcpys_suffice`, `exists_two_memcpys`, `echo_writes` | `Memory.lean` |
| Text after Theorem 5.2, the average `255/256 (n + m)` | `expected_writes`, `expected_writes_byte` | `Memory.lean` |
| Text after Theorem 5.2, what the bounds `n + m` and two `memcpy`s use | `writes_lower_bound_of_injective`, `one_memcpy_of_overlap` | `Memory.lean` |
| Remark 5.3, shared-memory proposals | not formalized; `one_memcpy_of_overlap` shows that the count of two `memcpy`s needs disjointness | `Memory.lean` |
| Remark 6.1, output-path subtlety | not formalized | |
| Definition 7.1, arrow classes (in part: "lossy") | `Lossy`, `Programs` | `Routes.lean` |
| Proposition 7.2, non-invertibility | `non_invertibility`, `Lossy.not_leftInverse`, `lossy_example` | `Routes.lean` |
| Definition 7.3, the double category `𝒫` | `StrictDouble`, `Runtimes`, `Runtimes.double`, `Runtimes.nonempty_sq_iff` | `DoubleCategory.lean` |
| Remark 7.4, the last two sentences, for `𝒫`: the double category and the bicategory with companions determine each other | `Runtimes.exists_equipment`, from `Runtimes.companionFunctor`, `Runtimes.companionFunctor_map₂_bijective`, `Runtimes.fibrant_iff_leftAdjoint`, `Runtimes.nonempty_sq_iff_hCell` | `Equipment.lean` |
| Remark 7.5, relation to Theorem 4.2; minimal costs | `Runtimes.nonempty_sq_id_iff`, `Runtimes.factorization_square`, `CostModel.exists_minimal_cost`, `minimal_costs_incomparable` | `Routes.lean` |
| Section 7.3, the triangle commutes on `U` and not on `R` | `triangle_commutes` | `Triangle.lean` |
| Definition 7.6, interface plane | not formalized | |
| Remark 7.7, least cost over all paths (in part) | `Runtimes.Costs.routesModel`, `Runtimes.routes_metric`, `Runtimes.nonempty_sq_iff_routes` | `Routes.lean` |
| Proposition 7.8(a), strictness | `Runtimes.double`, `Runtimes.subsingleton_sq` | `DoubleCategory.lean` |
| Proposition 7.8(b), companions and conjoints | `Runtimes.nonempty_companion_iff`, `Runtimes.nonempty_conjoint_iff` | `DoubleCategory.lean` |
| Proposition 7.8(c), fibrancy | `Runtimes.fibrant_iff_companion_conjoint`, `Runtimes.fibrant_iff` | `DoubleCategory.lean` |
| Text after Proposition 7.8, the triangle is not fibrant | `compile_from_wasm`, `wazero_isEmpty_conjoint`, `triangle_not_fibrant`, `Runtimes.not_fibrant`; `mutualRuntimes_fibrant` for the other case | `Triangle.lean`, `DoubleCategory.lean` |

## Where the formal statement differs from the paper

Added condition:

- **Corollary 4.4.** The costs `R(φ₂) = (1,1,1)` and `R(φ₃) ≥ (2,1,4)` and the equalities
  `U(φ₂) = id`, `U(φ₃) = id` are statements about the code, and they are hypotheses of `extism`.

Changes of definition:

- **`Rep`.** `MemoryOps.model` is Definition 2.1: sequences of operations, equal when the sequences
  are. Each operation has a source and a target space, so the state between two operations lies in a
  space too. An operation counts as one copy, one allocation, one dispatch or nothing. The theorems
  of Sections 2 and 4 are proved for every `CostModel`, that is, for every category with a functor
  to `ByteSeq` and an additive cost.
- **Indices.** The factors `φ_i, …, φ_j` are given by the ends `a = i - 1` and `b = j`. So `j > i` is
  `a + 1 < b`, and `j - i` is `b - a - 1`. In Section 5 the paper's `m` is `k`.
- **Theorem 4.2.** The run need not be maximal, and the nontrivial costs of Definition 4.1 are not
  assumed, because the copy hypothesis gives them for the factors in the run.
- **The hypothesis of Theorem 4.2(c).** `MemoryOps.one_le_copies` assumes that only copies change the
  memory, and it reads "not already in place" as: in some state of the memory the target space does
  not hold the payload. `directCopy_least` applies it to two disjoint buffers.
- **Corollary 4.5.** A partition is given by its cut places, and `range_eq` shows that the cuts are
  determined by the chain. `collapse` builds the new chain. In it a longer run that does not satisfy
  the hypotheses of Theorem 4.2 is one factor, the composite of the run. The paper gives no bound
  for the whole chain; `collapse_total` adds that the payload is kept and that the cost does not
  rise.
- **Definition 5.1, last condition.** "What the host does before the guest runs does not depend on
  the result" compares calls with different results, so it is not a field of `RoundTrip`. It is the
  order of the quantifiers in `two_memcpys`: there is an input such that for every first phase there
  is a result for which two `memcpy`s are needed, one before the guest starts and one later.
  `writes_lower_bound` does not use the condition.
- **Memory.** It need not be finite, and a byte only needs two possible values. A `memcpy` may read
  and write any cells, not only contiguous blocks. This makes the lower bound stronger. In
  `two_memcpys_suffice` the copies are contiguous if the blocks are.
- **Calls.** After its first phase the host may act several times between runs of the guest, so a
  guest that calls functions of the host is covered. `RoundTrip.writes` also counts the byte-writes
  of the guest. The two copies of `two_memcpys_suffice` are `n + m` byte-writes besides those of the
  guest, and `echo_writes` reaches `n + m` for the whole call when `m = n`.
- **Initial contents.** The input and the result of `writes_lower_bound` work for every initial
  memory that agrees with the given one on the two buffers. So the memory may hold the input
  somewhere else. In the average bound the old contents of the two buffers do not depend on the
  input and the result.
- **Proposition 7.2.** The paper draws a host-class arrow from the host to the guest, and the arrow
  sends programs of the guest to programs of the host. In `Programs` it goes from the guest to the
  host. The first part of `non_invertibility` is about every map of programs, so it covers the
  paper's arrows.
- **Double categories.** Mathlib has none, so `StrictDouble`, companions, conjoints and cartesian
  squares are defined here. Laws between squares whose sides agree only by an equation are stated
  with `HEq`. Fibrant means that every niche has a cartesian filler. The paper gets 7.8(c) from
  Shulman's Theorem A.2; here it is proved directly for `𝒫`, and the general theorem is not proved.
- **Remark 7.4.** "Interchangeable" is made precise for the double category `𝒫` only. The compile-class
  arrows form a bicategory `P.Hor` and the host-class arrows a bicategory `P.Ver`, whose 2-cells are the
  squares with identities on the other two sides. If `𝒫` is fibrant, the companions are a pseudofunctor
  from `P.Ver` to `P.Hor` that is the identity on objects and bijective on 2-cells, every companion has a
  right adjoint, and the squares of `𝒫` are the 2-cells from `f ≫ v'_*` to `v_* ≫ f'`. This is a proarrow
  equipment, and the squares are read off from it. Mathlib has bicategories and pseudofunctors, but no
  proarrow equipments, so the three properties are stated one by one. That `𝒫` has at most one
  square on a boundary makes all coherence laws hold.
- **The triangle.** The payload maps are identities, and the costs of the Wazero and Wasmtime arrows
  are chosen for the example, `(1,0,1)` each. The paper gives no numbers for them.

## What the formalization found in the paper

The paper was corrected on 24 December 2026; the points below describe the text before that.

**Theorem 5.2, "at least two `memcpy` operations", needed two conditions.** The theorem stated
neither. A host that stores the input bytes directly makes one `memcpy`, for every input and every
result, if `W` has room for the result (`one_memcpy_with_store`). The text after the theorem
describes this host. And the theorem fixed the initial contents, then the input and the result, then
the call. In this order it was false also for a host that only copies: there is a memory of 131074
cells in which for every one-byte input and one-byte result a single copy of two neighbouring bytes
fills both buffers (`one_memcpy_of_known_result`). With both conditions the claim holds
(`two_memcpys`). The bound on byte-writes was right (`writes_lower_bound`). Now Definition 5.1 says
that what the host does before the guest runs does not depend on the result, and the theorem is about
a host that changes memory only by `memcpy`. The proof uses both. The theorem also says when two
copies suffice: the input lies in `H` and the guest leaves the result in `W`, as in
`two_memcpys_suffice`. The abstract, the introduction and
the conclusion name the host that writes only by copying.

**The bound of `n + m` byte-writes does not use disjoint regions.** It holds for any two buffers that
are fixed in advance, also if they overlap (`writes_lower_bound_of_injective`). Disjointness is what
the count of two `memcpy`s needs: if the output buffer lies in the guest's region, the guest can
write the result there itself (`one_memcpy_of_overlap`). The paper said "Without it, the host could
pass a pointer and write nothing", which describes a call whose input buffer is not fixed in advance.
Now it says what each of the two bounds uses, for buffers that share no cell, and the sentence on the
pointer says that the input buffer is not fixed in advance.

**Definition 2.2 said "`U(φ) = id` if and only if `φ` preserves the byte content exactly", which needs
`U(T_A) = U(T_B)`.** Copying a JSON text into a `char*` with a length changes no byte, but the byte
strings of `T_C` are more than the JSON texts, so `U(φ)` is an inclusion and not an identity.
`preservesBytes_not_payloadIso` proves this for a small example. The difference matters for
Remark 2.6: "changes no byte" does not satisfy two-out-of-three
(`preservesBytes_not_two_out_of_three`). Now the definition asks also for the same set of contents,
and Section 3.2 takes the contents of `T_C`, `T_Go` and `T_Wasm` on the input path to be the JSON
texts.

**Section 3.2: `U(φ₂) = id` holds for contents without a zero byte.** `C.GoString` reads a
zero-terminated string, so it cuts the content at the first zero byte, and `T_C` was introduced as
`char*` with a length. Such a transfer is a payload isomorphism exactly when no content has a zero
byte (`payloadIso_cut_iff`). JSON texts have none, so Corollary 4.4 is right for them. The paper
made this remark for the return path in Section 3.4, not for `φ₂`. Now Section 3.2 makes it too.

**Wording.**

- The abstract and Section 2.3 spoke of one enrichment over `([0,∞], ≥, +, 0)`, and Remark 7.7 of one
  Lawvere metric. The least cost of Definition 2.7 is a triple, so it is three such enrichments. Now
  the paper has one for each component.
- Remark 2.9 said that the enrichment captures the difference between an allocation on the Go heap
  and one on the C heap. Both count as one allocation in `ℕ³`, so the cost vector does not show it.
  `d_not_symmetric` proves that `d` need not be symmetric. Now the remark says that both count one
  allocation, and its example is the code of Section 6.2, which allocates in one direction only.
- In Section 7.1 a host-class arrow went from the guest to the host, and in Section 7.3 it is drawn
  from the host to the guest, from Go to Wasm. The conclusion that `𝒫` is not fibrant holds for both
  directions, as the paper says (`Runtimes.not_fibrant`). Now both sections draw it from the host to
  the guest.

## Not formalized

- Remark 4.3, on what can be implemented, and Remarks 5.3 and 6.1, on proposals and library
  functions: they are not mathematical statements.
- Remark 7.4 cites Shulman's theorem that framed bicategories and proarrow equipments are equivalent.
  Only the case of the double category `𝒫` is proved, not the general theorem. The strictification
  theorem of Grandis and Paré is not proved either. The remarks on the choice of the notion are not
  mathematical statements.
- Definition 7.6 names the set of Wasm ABI contracts and is not used in a statement.
- In part only: Remark 2.8 without the sentence on compiler fusion, Remark 2.9 without the
  examples from the code, Definition 7.1 without the informal description of the two classes (its
  examples are arrows of `Triangle.lean`), Remark 7.7 without the comment on graded comonads.
- The measured times and throughputs of Sections 3 and 6, the code of Section 6 and the architecture
  of Section 8.
- The comparisons with Hong and Kung, with Yao and with separation logic after Theorem 5.2. The
  paper does not use them in the proof.
