# Recognizing priority-neutral matchings in quadratic time

[Zenodo archive](https://doi.org/10.5281/zenodo.25833990)

**Yuanhongde Wang · Research preprint · December 2026 · v1.0.0**

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Proof scope](STATUS.md) · [Lean axioms](lean/axioms.log) · [Test results](verification/verify.log)

A school can give a seat to a lower-priority applicant without making the matching non-neutral. The question is whether someone whose priority was violated can improve **without any loser having a priority violation in the new assignment**.

We answer the recognition question in [Thomas, FOCS 2025](https://doi.org/10.1109/FOCS63196.2025.00024), [full version, p. 34, footnote 24](https://arxiv.org/pdf/2404.02142v2#page=36). For strict one-to-one school choice the algorithm takes **O(N²) time and space** for N applicants and schools in total. It starts with the input rankings, not a precomputed lattice. It produces a correcting assignment on every rejection. The time bound is tight in the worst case for explicit ranking arrays with one entry per word.

The construction caps each applicant's progress at the proposed seat. It records threshold crossings in one sequence of rotations and checks all marked terminals in one strong-component pass. A cut below a marked component gives a way to reconstruct an exchange while protecting every possible loser.

## Try the five-pair example

Run from the repository root with Python 3.12. All lists are best first. Applicants and schools each have their own zero-based numbering. A preference list may include `None` for the outside option. If omitted it follows all listed schools; unlisted schools follow it in index order. Each school gives a complete priority order. The proposal is indexed by applicant and may use `None` for an unmatched applicant.

~~~python
from verification.priority import recognize

preferences = [[2,3,1,4,0], [1,2,4,3,0], [3,1,0,2,4], [0,1,4,2,3], [1,0,3,2,4]]
priorities = [[0,1,2,3,4], [2,1,4,3,0], [4,1,2,3,0], [1,4,2,3,0], [2,3,4,1,0]]
answer = recognize(preferences, priorities, (0,2,3,4,1))
print(answer)  # (False, (2, 1, 3, 4, 0))
~~~

Applicant 1 can improve only by taking school 1 from applicant 4. Applicant 4 must therefore lose, but can receive school 0 and is then outranked at the only better school. This is the unique correction among all 1,546 feasible assignments. A neutral input returns `(True, None)`.

## Reproduce

~~~sh
sh verification/replay.sh
(cd lean && lake env ./verify.sh)
sha256sum -c SHA256SUMS
~~~

The [Python implementation](verification/priority.py) uses only the standard library. The [Lean script](lean/verify.sh) needs Lean 4.36.0 and the compiled mathlib revision in [lakefile.toml](lean/lakefile.toml). With a fresh installation, run `lake update` and `lake exe cache get` in `lean/` first. Alternatively, when that mathlib and its dependencies are already on LEAN_PATH, run `sh lean/verify.sh` directly.

The Lean proof establishes the mathematical recognition test. Running time, the probe lower bound and implementation details are paper arguments. The [scope and proof map](STATUS.md) state exactly what was checked.

This is an AI-assisted independent preprint, not a peer-reviewed article. AI assistance included proof development, Lean and Python code, drafting and editing. No priority or endorsement claim is made. See [LICENSE](LICENSE) and [CITATION.cff](CITATION.cff).
