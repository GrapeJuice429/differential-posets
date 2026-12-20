# Adversarial review and reproducible checks

On 19 December 2026 three fresh AI reviewers were asked to look for counterexamples, gaps and prior solutions, one per manuscript. A fourth fresh reviewer checked the revised arguments across the three drafts. They worked separately from the original derivations. This was an AI review. Independent human peer review remains outstanding. See [prior work](LITERATURE.md) for the attribution changes.

## What changed

* **Rank differences, §5.** The review challenged the justification for a basis change and the count of nonunit factors in an application of a published lifting argument. A gap at distance three can tie even when the two-step comparison is strict. The revised proof constructs a primitive lift directly and checks the last-coordinate cases of absolute modulus two and three. It no longer needs the disputed steps. The proof of rank-gap divergence and its Lean formalization are independent of the Smith argument.
* **Critical groups, §§1, 5, 6 and 8.** The definition now specifies the domain of multiplication. The boundary formula now determines the exact first Smith entry by working modulo each prime power. The paper gives credit for the previously displayed lower matrix and the corrected conjecture. The proof for at least three colors includes the integral basis construction. A calculator printing failure on very large computed integers was fixed and tested without changing Python’s global settings.
* **Torsion realization, exceptional points.** The proof specifies the disjoint cyclic matchings explicitly. The citations identify Chen’s previously known binary families and annihilator argument. The general proof still invokes the dense graph decomposition theorem for sufficiently large orders.

## Independent Lean review

The [formalization guide](FORMALIZATION.md) gives the paper-to-theorem correspondence. Fresh AI reviewers compared the Lean statements with the manuscripts, tried to disprove them, built isolated copies of the sources, traversed their dependencies and replayed their declarations with the Lean kernel. The reviews used cached external libraries. Their independent harnesses checked the exit codes and diagnostics. These counts overlap because the torsion proof uses 27 modules also used by another paper.

| Scope | Isolated verification |
| --- | --- |
| Critical groups | All 134 modules, with 3,714 distinct logical declarations including 3,004 theorems. The reviewer compared all six numbered results, the worked examples and equations (1)–(4) with the manuscript. |
| Tower argument of §9 alone | Replayed the 393 required project declarations, including 321 theorems from 28 modules, with the prior classification and the Young branching results excluded. The [dependency notes](FORMALIZATION.md#two-proofs-of-the-tower-result) explain the shared ingredients. |
| Torsion realization | All 274 modules plus their 27 shared dependencies, with 7,663 distinct logical declarations including 5,734 theorems. The reviewer checked all sixteen numbered results, the actual cover matrices and pairings, the exact eventual modulus, the finite witnesses, and the upper bounds against arbitrary ordinary orders. |

The isolated checks found only `propext`, `Classical.choice` and `Quot.sound`. The [combined replay](lean/replay.log) also covers the rank paper. During testing we found that some generated equation lemmas could collide across import branches and that a Lean panic could leave the process with a success code. The shared equations and reductions were made explicit. The [replay](lean/ReplayProofs.lean) now checks that every repeated declaration is a theorem with identical universe parameters, type and proof. It replays the repeated occurrences under fresh names and rejects different declarations whose private names collapse to the same name. The [driver](verify.py) checks both output streams for Lean diagnostics as well as checking the exit status, signatures and reference output.

The mathematical review distinguished the prime-local lifting step in the critical-groups paper from the subsequent gap comparison. The latter uses splitting at the relevant primes. The revised manuscript states the integral hypothesis explicitly. [A formal counterexample](lean/CritOnePrime.lean) shows the need for care at a single prime. The critical-groups abstract also makes the nonempty word hypotheses explicit. In the torsion paper the cycle construction now specifies at least four core points, which the [reserved matchings](lean/BlocksTour.lean) guarantee. The formal torsion construction goes beyond a single arithmetic progression of unknown step by [proving the required graph cases](DESIGNS.md) with the paper's stated modulus. Independent test files also specialized the torsion construction to both signs of the order-four cyclic pairing, derived exact zero-or-one pair counts on a labeled graph and checked the modular dimension formula without natural subtraction. These were AI reviews of the proof terms and mathematical statements.

### Reproduce the independent Lean review

From the repository root, with the [pinned Lean toolchain and mathlib cache](README.md#check-the-formal-proofs) available, run

```sh
python3 review/check.py
```

This separate command uses Python 3.10 or later with assertions enabled. It builds the libraries, tests the public imports and runs three kernel replays. To compare directly with the [earlier manuscripts](https://github.com/GrapeJuice429/differential-posets/tree/bda2febe4a5754c2e054b00ae0cc057db1322ea3/sources), add `--git` in a checkout containing that commit. The default comparison uses [digests of the original numbered statements](review/baseline.sha256) and also works in an extracted archive. For an additional [numerical test](review/numerical.py), add `--numeric` in an environment with NumPy installed. This command runs separately from `verify.py --all`.

The [driver](review/check.py) checks the 19 review files against the repository manifest and the 438 proof, configuration and manuscript inputs against their frozen digest before and after the run. The [independent replay program](review/KernelAudit.lean) checks compiled imports against a traversal of the source files. It imports only the external dependencies, replays the local declarations at trust level zero, checks the resulting types and values, and inspects the axioms they use. Both harnesses rely on the same Lean kernel and imported libraries. The [control test](review/Control.lean) requires the kernel to accept a proof of `True` and [reject](review/Control.log) the same term at type `False`.

| Library | Selected theorem types | Independent replay |
| --- | --- | --- |
| Critical groups | [21 names](review/CriticalGroupsStatements.lean) and [types](review/CriticalGroupsStatements.log) | [3,714 declarations](review/CriticalGroups.log) |
| Torsion realization | [46 names](review/TorsionRealizationStatements.lean) and [types](review/TorsionRealizationStatements.log) | [7,663 declarations](review/TorsionRealization.log) |
| Both imports | The six shared modules contribute 213 declarations, including 167 theorems. | [11,164 distinct declarations, including 8,571 theorems](review/Combined.log) |

All 22 numbered TeX statements match the previous versions byte for byte. Checking how their mathematical meaning corresponds to Lean's definitions required a separate reading. The [statement guide](FORMALIZATION.md) gives the correspondence. The independent scripts check 67 distinct theorem types against their printed signatures. They also require the selected names to be theorems in the corresponding replay.

The reviewers wrote Lean tests for [critical groups](review/CritUse.lean), [the cyclic tour and marked pairings](review/TorsionUse.lean), [the exact modulus for two inequivalent marked pairings](review/ExactModulusCheck.lean) and [applications combining all three libraries](review/Connect.lean). The driver checks the axiom lists of these fourteen proofs. [Three more examples](review/ExternalExamples.lean) combine the critical formula with faithfulness and the split quotient, specialize simultaneous realization to finite lists and derive vanishing at 9 and 11 for arbitrary ordinary orders. The [NumPy run](review/numerical.log) checks 11,520 modular dimensions, both tour conventions at 4,095 centers, and 66 residual graphs.

## Numerical checks from the Lean review

Run `.venv/bin/python verify.py --review` with [python-flint installed](README.md#reproduce-the-finite-calculations), or include them with `--all`. The counts are for one run. The different programs can exercise overlapping examples.

| Script | Independent calculation |
| --- | --- |
| [audit_remainders.py](critical/audit_remainders.py) | Checked 2,235 Smith and order cases, 13,410 modular cases and 126 weighted specializations. Cases include overlong legal walks, zero polynomials modulo a prime, the exceptional unit count and the two groups of order 32. |
| [audit_modulus.py](checks/audit_modulus.py) | Tested 54,932 modulus and sign cases, matching shifts, mixed-order allocations, 199,998 group sizes for the unpaired bounds and 99,997 binary parameters. |
| [audit_six.py](checks/audit_six.py) | Checked 2,080,134 explicit block pairs on 166,020 active vertices across 33 cases, before the residual clique designs. |
| [audit_families.py](checks/audit_families.py) | Independently rebuilt 15 examples at parameters 8, 12, 16 and 64 with the Python standard library. Checked the incidence equations, residual relations, both torsion groups and witness data. |
| [audit_reduction.py](checks/audit_reduction.py) | Compared the forest reduction with direct Smith forms for 682 tests, 215 of them with no retained generators. Also tested small binary and ternary examples. |
| [audit_spread.py](checks/audit_spread.py) | Verified all five rows at parameter 64 with common stars, actual slot swaps and both Smith forms. |

## Earlier checks from the manuscript reviews

The following scripts supplement the regular suite in `verify.py`. Run them from the repository root with assertions enabled. The counts below refer to the included scripts. A separate reviewer also applied the individual letters directly on all 66,194 boundary words.

| Script | Independent test and observed result |
| --- | --- |
| [audit_tables.py](rank/audit_tables.py) | Rebuilds the printed lists from the TeX source. Checks 36 incidence matrices, 1,158 rows and 17 marks against the Lean masks, allowing a permutation of unmarked trailing pairs. Checks two explicit extensions and 300 rank transfers for each parameter, then signs through order 100. |
| [audit_bounds.py](rank/audit_bounds.py) | Uses weighted involutions directly for 58,644 coefficient cases, including 32,644 eligible power bounds. Tests 47 local trades, 5,040 sign cases at square ranks and all pair counts in the 286,992-vertex construction through rank 25. |
| [audit_minima.py](rank/audit_minima.py) | Uses a separate exact-cover model with one variable per clique. Reproduces the 566 numerical candidates and 1,163 terminal labelled prefixes in the [finite search](rank/Young-minima.md). |
| [audit_words.py](critical/audit_words.py) | Builds down maps by deleting boxes. Checks 650 full Smith forms, 8,450 modular nullities, 180 comparisons for matched weights and 111 upper/lower matrix pairs. Enumerates all 66,194 balanced words for $2\le n=k\le9$ and checks the gcd on all 2,813 distinct normal forms. Tests decimal output past 4,300 digits. |
| [audit_core.py](checks/audit_core.py) | Checks the midpoint rule and local relations for ten groups, including $C_2^4$, $C_3^3$ and $C_6^2$. |
| [audit_ordinary.py](checks/audit_ordinary.py) | Uses a projective plane of order seven with 126 core points. Checks eight choices on ranks of sizes 1, 128, 8,384 and 401,826. For $T=C_4$ it obtains both $G=C_2\oplus C_8$ and $G=C_4^2$. |
| [audit_exceptional.py](checks/audit_exceptional.py) | Checks deleted edges, degrees, divisibility and cyclic matchings at block sizes 8, 9, 10, 11, 12, 15 and 16, plus edge supply at exponents two through six. The script stops before the asymptotic clique decompositions, which are proved in the Lean library. |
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
