# Rank differences, critical groups and torsion in differential posets

**Do the gaps between consecutive rank sizes tend to infinity?** Yes. In every ordinary $r$-differential poset, the gap at rank $n$ is at least $\lfloor n/2\rfloor$. The gaps can still fall infinitely often. The first paper proves both statements, and the Lean files verify them from the poset axioms.

[Rank differences](papers/Rank-differences.pdf) · [Critical groups](papers/Critical-groups.pdf) · [Torsion realization](papers/Torsion-realization.pdf) · [Prior work](LITERATURE.md) · [Review and extra tests](REVIEW.md)

These AI-assisted research drafts were prepared on 16–19 December 2026. They have undergone adversarial AI review and computational checks. Independent human peer review remains outstanding. The search through 19 December 2026 found no earlier public resolution of the general rank-gap question. It cannot establish priority.

## Start here

**[Rank differences](papers/Rank-differences.pdf)** gives the main argument on pages 1–3. In an ordinary differential poset with parameter $r$, rank $n$ contains $p_n$ elements. The rank gap is $p_n-p_{n-1}$. The paper proves [Gaetz and Venkataramana, Conjecture 3.5](https://arxiv.org/pdf/1806.03509#page=9) and answers both parts of [Stanley and Zanello, Question 15](https://arxiv.org/pdf/1111.4371#page=14). The $r$-th differences are positive from rank two on, answering part (i). One infinite example has a negative second difference at every positive multiple of twelve, disproving part (ii).

The positive result follows by factoring the rank series into an explicit factor and a series whose coefficients are squared norms. For $0\le k\le r$ the paper proves $\Delta^k p_n\ge \lfloor n/2\rfloor$. Equality at $r=k=1$ and $n=3$ shows that $1/2$ is best possible in a bound $c(n-1)$ uniform in all three variables. Section 9 gives an explicit bound of $5^t$ for all orders through $r$ once $rn\ge5(t+r)^2$. It also shows that for $r=1,2$ a single example at each parameter has exponentially large excursions in both directions at every higher order. A separate question about comparisons of two gaps, Miller and Reiner's Conjecture 2.3, is proved for $r\ge2$. At $r=1$ the comparison at distance three remains open in general here.

**[Critical groups](papers/Critical-groups.pdf)** addresses the structural question raised in [Agarwal and Gaetz, Section 4.2](https://www.numdam.org/item/10.5802/alco.70.pdf#page=13). Equation (1) gives the full invariant factors for sums of balanced words, including for wreath products with nonabelian base groups. Proposition 4 gives the exact first Smith entry at the boundary of their Proposition 5.5(a). Section 6 credits the [earlier counterexample and proposed repair](https://probxiv.com/problems/differential-posets-and-restriction-in-critical-groups) and a four-page note that had already proved the correction to Conjecture 5.7. The note itself is not redistributed. Section 9 credits [Ali Uyar's tower classification](https://aliuyar.dev/math/gaetz-dual-towers-lean4/).

**[Torsion realization](papers/Torsion-realization.pdf)** addresses [Chen, Section 8.2](https://doi.org/10.5281/zenodo.23573381). With $C$ the up map from rank two to rank three and $r$ allowed to vary, every finite abelian group occurs as torsion of the cokernel of $C$. Exactly the finite abelian groups of square order occur for $CC^{\mathsf T}$. The proofs include the realization of pairings with a specified self-annihilating subgroup and a classification of the pairs of groups through $r=12$.

## Why infinitely many drops are possible

A gap can be large and still be smaller than the preceding gap. In the same $1$-differential poset, the rank sizes at the first two marked stages give the following numbers.

| Ranks | Three consecutive sizes | Two successive gaps | Change in the gap |
| --- | --- | --- | --- |
| 10–12 | 47, 80, 112 | 33, 32 | $-1$ |
| 22–24 | 7,984, 13,600, 19,104 | 5,616, 5,504 | $-112$ |

The construction repeats every twelve ranks. The change at $12j+12$ is exactly $-p_{12j}$ for every $j\ge0$. The Lean proof constructs an infinite order, so the counterexample does not rely on extrapolation from a finite table.

## The short argument for divergence

Write $P(z)=\sum p_n z^n$. The key step on page 2 of the rank paper is the factorization

$$
P(z) = Q(z)\,\frac{\exp(rz/(1-z))}{\sqrt{1-z^2}}, \qquad Q(0)=1,\quad [z^i]Q(z)\ge 0.
$$

Each coefficient of $Q$ is a squared length. It measures the part of the all-ones vector in that rank perpendicular to the image of the preceding up map. For $0\le k\le r$, multiplication by $(1-z)^k$ forms the successive rank differences. This gives $(1-z)^k P(z)=Q(z)\exp(L(z))$ with

$$
[z^j]L(z) = \frac{rj-k+\mathbf{1}_{2\mid j}}{j}\qquad (j\ge 1),\qquad L(0)=0.
$$

All these coefficients are nonnegative, and from degree two on each is at least $2/3$. For $n\ge 3$, keep just $L$ and $L^2/2$ in the exponential. The $n-3$ ordered pairs of integers at least two with sum $n$ give

$$
\Delta^k p_n \ge \frac23+\frac{n-3}{2}\left(\frac23\right)^2=\frac{2n}{9}.
$$

Taking $k=1$ proves the conjectured limit. The paper uses a recurrence and integrality to obtain the stronger bound $\lfloor n/2\rfloor$. The series also explains why this argument stops at order $r$. When $k=r+1$, the coefficient of $z$ in $L$ is negative. The infinite examples in the paper show that actual drops can occur.

## Run the calculator

Use Python 3.10 or later. The calculator requires only the standard library. Run these commands from the repository root.

```sh
python3 critical/critical.py 1 6 UUUDDD --blocks --prime 2
python3 critical/critical.py 1 2 UDUD
python3 critical/critical.py 2 5 UUDD '3*UD' DDUU --blocks
python3 critical/critical.py 32 2 UDUD --colors 11
```

The first two numbers are the order of the base group and the rank. Words act from right to left. Use equal numbers of U and D and omit words that descend below rank zero. Additional words are added. A positive coefficient can be prefixed with an asterisk, as in the third command. By default the base group is abelian. With a nonabelian base, set `--colors` to its number of conjugacy classes. The program assumes the specified parameters describe a group or the intended primitive weighted example. It does not test whether such a group exists. The optional modulus must be prime.

The first command should print `C_120^5 + C_240 + C_109440`. The notation denotes a direct sum of cyclic groups. The full matrix is 11 by 11, with three unit Smith entries and one free generator in the cokernel. The critical group is the finite part. The second command gives zero unit entries and critical group `C_2`.

## Reproduce the finite calculations

Run without Python's optimization option so that assertions are active. The eight [additional reviewer checks](REVIEW.md#running-the-supplementary-checks) have separate commands and optional dependencies.

```sh
python3 verify.py
python3 verify.py --minima
```

The first command checks the files against `SHA256SUMS`, reconstructs both marked examples through two iterations, reproduces three calculator examples, checks torsion constructions and regenerates six Lean modules in a temporary directory to compare with the included sources. The second command adds the exhaustive searches described in [Young-minima.md](rank/Young-minima.md). These searches prove only the stated finite ranges of the rank-minimum comparison.

For direct integer Smith forms, install python-flint in a virtual environment. Alternatively use an environment where it is already installed. The commands shown use a Unix shell.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install python-flint==0.9.0
.venv/bin/python verify.py --flint
```

The FLINT tests build the actual branching matrices and compare 2,447 full Smith forms and 12,235 modular nullities. They also compute direct Smith forms for the three parameter-eight examples and two parameter-twelve examples. The large examples at parameter 64 use smaller exact presentations after eliminating relations. The argument for arbitrarily large parameters uses a graph decomposition theorem cited in the paper. To export the explicit small-rank examples as lists of lower covers, use `python3 checks/verify.py --export examples`.

## Check the formal proofs

Use [Lean 4](https://lean-lang.org/) with Lake. The toolchain and mathlib are pinned to v4.24.0. The mathlib revision is `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. A new checkout needs internet access for dependencies. Lean and mathlib build products are omitted from this repository. The following commands use the manifest and mathlib's build cache.

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run ReplayProofs.lean
cd ..
```

From the repository root, `python3 verify.py --lean` runs the standard checks, builds the proof, checks the axiom report and replays the compiled declarations. Use `.venv/bin/python verify.py --all` for the full suite including Lean, the exhaustive finite search and FLINT. The audit checks 25 statements and reports only `propext`, `Classical.choice` and `Quot.sound` for the listed theorems. The main statements and the reference report are in [axioms.txt](lean/axioms.txt).

[ReplayProofs.lean](lean/ReplayProofs.lean) opens a fresh environment containing the external dependencies. It reads the project's compiled modules as data, rejects local axioms and proof placeholders, and sends the logical declarations through the Lean kernel again with trust level zero. Five compiler-generated copies of recursive functions used for execution are omitted. Their logical definitions are checked. This uses the same Lean kernel as the original build and assumes the external libraries. The expected result is in [replay.log](lean/replay.log).

The order-theoretic statements are in [Ordinary.lean](lean/Ordinary.lean). Start with `Ordinary.rank_gap_limit`, `Ordinary.positive_rth` and `infinitely_many_drops`. These prove the three answers directly in terms of partially ordered sets and their rank sizes. The file verifies both the passage to incidence matrices and the construction of the orders for the counterexamples. Each rank has $p_n$ vertices, indexed by integers from zero through $p_n-1$. The bottom rank is a singleton. A matrix entry of one means the row vertex covers the column vertex. The diagonal part of the matrix identity says that each vertex has $r$ more upper covers than lower covers. The off-diagonal part says that two distinct vertices have equally many common upper and common lower covers. The negative examples also supply a predecessor for every vertex above rank zero. Taking the transitive closure therefore gives a graded poset with a least element. The positive bounds hold even without the predecessor hypothesis.

| Claim | Lean source |
| --- | --- |
| Cover counts, partial orders, both conversions and final statements | [Ordinary.lean](lean/Ordinary.lean) |
| Kernel factorization by orthogonal projection | [Factorization.lean](lean/Factorization.lean), [Incidence.lean](lean/Incidence.lean) |
| Sharp linear bound, rank gaps tend to infinity, strict positivity | [Integral.lean](lean/Integral.lean), [Main.lean](lean/Main.lean), [Positive.lean](lean/Positive.lean) |
| Bound $5^t$ in equation (13) | [Growth.lean](lean/Growth.lean) |
| Gap comparisons and the remaining estimate | [Lags.lean](lean/Lags.lean) |
| Finite incidence data using kernel reduction | [Masks.lean](lean/Masks.lean), four Marked modules |
| Infinite extensions and negative differences | [Splice.lean](lean/Splice.lean), [Chain.lean](lean/Chain.lean), [Negative.lean](lean/Negative.lean), [Third.lean](lean/Third.lean) |
| Exponential oscillation, equation (14) for rational bases | [Oscillation.lean](lean/Oscillation.lean) |

The generating-series interpretation, sharper asymptotics, exact periodic signs, square-rank constructions, thread comparisons and integral Smith implications are written proofs. The critical-group and torsion manuscripts are also written proofs, supported by finite tests. Only the statements listed in the Lean files have been formally checked.

## Rebuild the papers

From `sources/`, run `tectonic rank-gaps.tex`, `tectonic critical.tex` and `tectonic realization.tex`. The two vector figures are included. Their optional regeneration scripts use ReportLab and Liberation fonts. Adjust the font directory in the scripts if needed. The bibliography of each paper contains links to the relevant original sources.
