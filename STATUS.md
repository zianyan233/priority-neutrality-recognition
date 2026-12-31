# Scope of version 1.0.0

**Research preprint.** No peer review or priority claim. AI assistance included development of arguments, formalization, programming, drafting and editing.

## Question and model

The source is Clayton Thomas, [IEEE FOCS 2025, 445–454](https://doi.org/10.1109/FOCS63196.2025.00024). The [full paper](https://arxiv.org/pdf/2404.02142v2#page=36) states the running-time question on printed p. 34, footnote 24. We address recognition of a given matching from raw lists, not computation of an extremal outcome or representation of an entire lattice.

* Strict one-to-one rankings. All applicants are acceptable to each institution. In the formal model higher natural scores are preferred. In the program lists run best first. The complete balanced subproblem uses a bijection; the original problem permits vacancies, partial applicant lists and unequal sides.
* The two clauses of Definition 2.4 are formalized directly. The improved applicant was violated in the proposal, but need not improve at the school of the violation. Every applicant violated after the change must be weakly better off. Applicants who can never improve need not be identified first.
* A vacant seat admits a claim from any applicant who prefers it. For conventional partial lists take feasible acceptable proposals, ranking omitted schools below the outside option. Requiring an acceptable alternative gives the same criterion. The proof also permits the literal pairwise definition on feasible proposals with schools ranked below the outside option.
* Worst-case time and space count RAM words, N is the sum of both side sizes. The lower bound is on individual probes to explicit array entries, not input-independent preprocessing, batched queries or succinct encodings. No claim for capacities greater than one or ties is made.

## Lean proof map

The [paper](paper/main.pdf) uses a proposal-specific rotation sequence. No theorem characterizing the entire priority-neutral lattice is a formal premise. All names below are in namespace `Neutral`.

| File | Role |
| --- | --- |
| [Trace](lean/Trace.lean) | Complete-market correction predicate, local trajectory conditions, dense edges, positive-length flag. |
| [Cut](lean/Cut.lean) | Replays a closed cut; `live_hit`, `hit_live`, `violation_cut` and the holder bounds prove the cut rules. |
| [Region](lean/Region.lean) | Strict downstream cut, component membership and decreasing return distance. |
| [Front](lean/Front.lean) | First unfinished change and higher-priority claimant alternatives. |
| [Obstruction](lean/Obstruction.lean) | `correction_flagged`: an injection among gainers would have to fill one extra seat. |
| [Winners](lean/Winners.lean) | Selects protected claimants; `closed_win` proves an improvement of a marked applicant. |
| [Criterion](lean/Criterion.lean) | Extracts an actual permutation, protects all losers and proves `Trace.criterion` in both directions. |
| [Sparse](lean/Sparse.lean) | `Trace.paths` and `Trace.sparse_criterion` for all traces, including positive returns. |
| [Sweep](lean/Sweep.lean) | Constructs a single-cycle step and a finite capped sequence from a stable lower bound. |
| [Proposals](lean/Proposals.lean) | Proposal invariant, stable starting assignment, early rejection and balanced `Market.recognition`. |
| [PartialMarket](lean/PartialMarket.lean) | Vacancies, partial feasibility, `normalize` and `ir_iff`. |
| [Completion](lean/Completion.lean) | Explicit private schools, dummy assignments and strict extended rankings. |
| [Reduction](lean/Reduction.lean) | Both directions of projection and lifting, `School.reduction` and `School.recognition`. |

The final theorem quantifies over arbitrary finite sides and a feasible proposal. It characterizes neutrality by existence of a trace ending at the completion with no positive return at a marked terminal. The sparse criterion is separately proved for **every** valid trace. The stable base and sweep theorems justify how to obtain such a test or an immediate correction. The clock is padded by a constant assignment after its last change; unused rotation indices are isolated.

**Not formalized:** array and stack implementations, the depth-first and breadth-first searches, the runtime analysis, the query lower bound, or correspondence of Python execution to the formal definitions. The paper supplies the algorithmic arguments. The Lean statements are not a formal complexity certificate.

## Replay

Lean 4.36.0, mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [single-threaded verifier](lean/verify.sh) uses temporary objects and treats warnings as errors. [All 13 module compilations](lean/axioms.log) exited 0; 31 axiom checks use only subsets of propext, Classical.choice and Quot.sound.

* [check.py](verification/check.py) evaluates the correction predicate without rotation theory. It includes exhaustive partial cases through 2 by 2 and all 59,904 and 101,088 proposals with rankings on the 2 by 3 and 3 by 2 markets, respectively. On all 46,656 complete three-pair profiles with the identity proposal, the oracle considers 34 partial assignments each. Another 6,240 seeded partial cases cover larger markets.
* The same program separately recomputes dense reachability at every vertex on 2,960 profiles and compares it to sparse reachability and the component criterion. It checks the disjoint swap lower-bound family at five sizes.
* [examples.py](verification/examples.py) checks both manuscript examples against all 209 and 1,546 possible assignments. The second correction is unique; there is no Pareto-only correction in that example.
* [Replay output](verification/verify.log) records commands and exits. These tests are finite checks, not a substitute for proof. Both clean replays exited 0 with empty stderr. The [README](README.md) gives commands; SHA256SUMS covers every distributed file except itself.
