# Adversarial review and reproducible checks

On 19 December 2026 three fresh AI reviewers were asked to look for counterexamples, gaps and prior solutions, one per manuscript. A fourth fresh reviewer checked the revised arguments across the three drafts. They worked separately from the original derivations. This was an AI review. Independent human peer review remains outstanding. See [prior work](LITERATURE.md) for the attribution changes.

## What changed

* **Rank differences, §5.** The review challenged the justification for a basis change and the count of nonunit factors in an application of a published lifting argument. A gap at distance three can tie even when the two-step comparison is strict. The revised proof constructs a primitive lift directly and checks the last-coordinate cases of absolute modulus two and three. It no longer needs the disputed steps. The proof of rank-gap divergence and its Lean formalization are independent of the Smith argument.
* **Critical groups, §§1, 5, 6 and 8.** The definition now specifies the domain of multiplication. The boundary formula now determines the exact first Smith entry by working modulo each prime power. The paper gives credit for the previously displayed lower matrix and the corrected conjecture. The proof for at least three colors includes the integral basis construction. A calculator printing failure on very large computed integers was fixed and tested without changing Python’s global settings.
* **Torsion realization, exceptional points.** The proof specifies the disjoint cyclic matchings explicitly. The citations identify Chen’s previously known binary families and annihilator argument. The general proof still invokes the dense graph decomposition theorem for sufficiently large orders.

## What is formally checked

Follow [the main instructions](README.md#check-the-formal-proofs). Lean proves the rank-gap limit and both answers to Question 15 from the order-theoretic hypotheses. A clean build reproduced the axiom report for 25 selected theorems. Kernel replay checked 1,106 local declarations from 23 project modules. The replay omits five generated execution helpers and assumes the external dependencies. The [audit](lean/Audit.lean) and [replay code](lean/ReplayProofs.lean) state exactly what was checked.

The companion manuscripts and the additional written results identified in the README rely on mathematical proofs. The tests below can expose errors in those proofs or implementations. Finite tests alone cannot settle their universal claims.

## Additional checks from the reviewers

The following scripts supplement the regular suite in `verify.py`. Run them from the repository root with assertions enabled. The counts below refer to the included scripts. A separate reviewer also applied the individual letters directly on all 66,194 boundary words.

| Script | Independent test and observed result |
| --- | --- |
| [audit_tables.py](rank/audit_tables.py) | Rebuilds the printed lists from the TeX source. Checks 36 incidence matrices, 1,158 rows and 17 marks against the Lean masks, allowing a permutation of unmarked trailing pairs. Checks two explicit extensions and 300 rank transfers for each parameter, then signs through order 100. |
| [audit_bounds.py](rank/audit_bounds.py) | Uses weighted involutions directly for 58,644 coefficient cases, including 32,644 eligible power bounds. Tests 47 local trades, 5,040 sign cases at square ranks and all pair counts in the 286,992-vertex construction through rank 25. |
| [audit_minima.py](rank/audit_minima.py) | Uses a separate exact-cover model with one variable per clique. Reproduces the 566 numerical candidates and 1,163 terminal labelled prefixes in the [finite search](rank/Young-minima.md). |
| [audit_words.py](critical/audit_words.py) | Builds down maps by deleting boxes. Checks 650 full Smith forms, 8,450 modular nullities, 180 comparisons for matched weights and 111 upper/lower matrix pairs. Enumerates all 66,194 balanced words for $2\le n=k\le9$ and checks the gcd on all 2,813 distinct normal forms. Tests decimal output past 4,300 digits. |
| [audit_core.py](checks/audit_core.py) | Checks the midpoint rule and local relations for ten groups, including $C_2^4$, $C_3^3$ and $C_6^2$. |
| [audit_ordinary.py](checks/audit_ordinary.py) | Uses a projective plane of order seven with 126 core points. Checks eight choices on ranks of sizes 1, 128, 8,384 and 401,826. For $T=C_4$ it obtains both $G=C_2\oplus C_8$ and $G=C_4^2$. |
| [audit_exceptional.py](checks/audit_exceptional.py) | Checks deleted edges, degrees, divisibility and cyclic matchings at block sizes 8, 9, 10, 11, 12, 15 and 16, plus edge supply at exponents two through six. The asymptotic clique decompositions are supplied by the cited theorem. |
| [audit_profiles.py](checks/audit_profiles.py) | Enumerates necessary local profiles at parameters 11 and 12 and checks the mixed-line bounds in (15). These are local constraints. The script does not enumerate every poset. |

### Running the supplementary checks

The first three commands need only Python 3.10 or later. The remaining commands use optional packages. The reviewers used python-flint 0.9.0, SymPy 1.14.0, NumPy 2.5.5, NetworkX 3.2.1 and OR-Tools 9.15.6755. Compatible versions can be installed in separate virtual environments when required by the Python version.

```sh
python3 rank/audit_tables.py
python3 rank/audit_bounds.py
python3 checks/audit_profiles.py

python3 -m venv .review
.review/bin/python -m pip install python-flint==0.9.0 sympy==1.14.0 numpy
.review/bin/python critical/audit_words.py
.review/bin/python checks/audit_core.py
.review/bin/python checks/audit_ordinary.py
.review/bin/python checks/audit_exceptional.py

python3 -m venv .minima
.minima/bin/python -m pip install networkx==3.2.1 ortools==9.15.6755
.minima/bin/python rank/audit_minima.py
```

The calculator assumes a prime when given `--prime`. Its group parameters are inputs, so it does not check whether a group with those data exists. Scripts in this repository are research computations. Use the pinned Lean toolchain and a fresh checkout to verify the original checksums.
