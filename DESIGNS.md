# The clique decompositions used in the Lean proof

[Back to the formalization guide](FORMALIZATION.md) · [Torsion paper, §4](sources/realization.tex#L386) · [Exact Lean statement](lean/DesignSixCover.lean)

The torsion paper uses the dense graph decomposition theorem of [Barber, Kühn, Lo and Osthus](https://arxiv.org/abs/1410.5750). Lean proves the **three graph families needed here** by a separate construction. This note explains the quantifiers and how the proof removes an intermediate divisibility restriction. It makes no claim of priority for the design results.

## What is proved

Fix $d\ge3$. For every sufficiently large $x$ divisible by $2d(d-1)$, each graph below admits an edge partition into copies of $K_d$. The same threshold works for all three.

| Graph | Pairs omitted from the complete graph |
| --- | --- |
| Ordinary, $3x+1$ vertices | None |
| Positive, $3x+1$ vertices | Arrange $2x$ vertices in disjoint grids with $2d$ rows and $d-1$ columns. Omit each pair in a common row or column of a grid. The remaining $x+1$ vertices have full degree. |
| Negative, $3x+2$ vertices | Split $2x+2$ vertices into $x+1$ pairs and the other $x$ vertices into sets of size $2d$. Omit the pairs and all edges inside the sets. |

[`Design.Cover.paper_x`](lean/DesignSixCover.lean) spells this out using explicit finite sets. Every block has size $d$, every allowed pair of distinct vertices occurs in exactly one block, and no forbidden pair occurs in any block. [The degree and edge calculations](lean/DesignSixCounts.lean) check, in particular, that the last two graphs have twice-edge counts $x(9x+9-6d)$ and $x(9x+8-2d)$.

For the paper, let $d\ge8$, $r=2du$ and $6d\mid u$. Then $x=(d-1)u/3$ is an integer divisible by $2d(d-1)$. [`paper_u` and `nonvacuous`](lean/DesignSixCover.lean) include the conversion and allow the further constraint $N^2\mid u$. The proof supplies existence of a threshold. It gives no practical numerical cutoff and does not construct decompositions at arbitrary small admissible values.

## One general statement about omitted edges

Let $R$ be a fixed simple graph on $p>0$ vertices. Suppose $d(d-1)\mid p$, every vertex degree is a multiple of $d-1$, and $d(d-1)$ divides the degree sum. Write $D(n)$ for a decomposition of $K_{n+1}$ after removing disjoint copies of $R$ covering $n$ vertices. One vertex is spare. In Lean this is [`FullCovered d n R`](lean/DesignFullDefs.lean).

[`all_large_copies`](lean/DesignAdmissible.lean) proves $D(n)$ for **every sufficiently large multiple of $p$**. The proof has three ingredients.

### 1. A progression of decompositions

First find one integer $L>0$ for which $D(n)$ holds at every positive multiple of $L$. The [proof](lean/DesignFullScale.lean) has a finite part and a scaling part.

* A finite auxiliary graph can be decomposed with or without a specified collection of edges. The [transformer construction](lean/DesignTransformer.lean) follows the method of Barber, Kühn, Lo and Osthus. For an edge-bijective homomorphism between disjoint graphs with every source degree divisible by $d-1$, it builds the same auxiliary pairs on the two sides. [Two expansions](lean/DesignDouble.lean) allow two graphs with equal edge counts to map onto a common graph. [Gluing](lean/DesignBridge.lean) and [comparison with disjoint cliques](lean/DesignAbsorption.lean) supply the required pair of decompositions. Repeating $R$ once per edge of a $d$-clique takes care of divisibility of the edge count at this stage.
* In a [sufficiently large prime field](lean/DesignFieldPrime.lean), color nonzero differences by the cosets of a multiplicative subgroup containing $-1$. For $J$ colors, field order $q$, and a target set of size $m>0$, at most $8J^2q/m$ sources see fewer than $m/(2J)$ targets in a specified color. The [moment estimate](lean/DesignFieldMoment.lean) uses the ratio $(z-u)/(z-v)$ for two distinct targets. It determines $z$ and lies in the subgroup when the colors agree. The resulting [variance bound](lean/DesignFieldVariance.lean) permits a [greedy embedding](lean/DesignFieldEmbed.lean) with all the required difference colors.
* [Scaling and translating](lean/DesignFieldDevelop.lean) the labeled patterns accounts for each pair once. A [row and column arrangement](lean/DesignFullFieldGrid.lean) makes the marked points range over the nonzero elements. In [`field_full`](lean/DesignFullField.lean) the two signs give $h(x-y)$ and $-h(x-y)$, with $h$ chosen from representatives of the opposite scale pairs. The color recovers the cell and the translation index. The point then determines the sign and scale. The cardinality calculation shows that these disjoint copies use exactly $q-1$ points. The field can be chosen so any prescribed positive integer divides $q-1$.
* A group-divisible design with $m$ groups of size $g$ covers precisely the pairs in different groups. [`gdd`](lean/DesignGDD.lean) proves existence with block size $d$ for every $m\ge d$ and every positive $g$ divisible by one constant depending on $d$. [Interpolation over products of finite fields](lean/DesignGDDCode.lean) and [a construction for fixed group count](lean/DesignGDDSeed.lean) provide the initial cases. [Truncating a transversal design](lean/DesignGDDMaster.lean) gives the induction. Take $g=q-1$ divisible by the required constant. Place a copy of $D(g)$ on each group together with the **same spare point**. The group-divisible design covers all cross pairs and produces $D(mg)$. In particular $L=dg$ works.

### 2. A seed in every required residue class

The progression alone could force extra factors in the paper's modulus. To remove them, [`Residue.seeds`](lean/DesignAdmissible.lean) proves that for any $M>0$ and any multiple $z$ of $p$, there is a positive $b\equiv z\pmod M$ with $D(b)$.

Begin with a [finite set of boundary vertices](lean/DesignInterpolateRim.lean) carrying sufficiently many copies of $R$, with total size congruent to $z$ modulo $M$. Partition the boundary into rows of length $d-1$ meeting distinct copies. A row with the spare point is a clique. Let $X$ consist of the remaining boundary edges after excluding both the rows' internal pairs and the prescribed copies of $R$.

A [rooted construction](lean/DesignRooted.lean) produces auxiliary vertices and a graph $T$ with no boundary edges such that both $T$ and $T\cup X$ decompose. [Replicate](lean/DesignResidueSwitch.lean) the auxiliary vertices with the same boundary. Use the version containing $X$ exactly once. [Complete the links](lean/DesignResidueAxis.lean) by indexing the copies with one coordinate of $d-1$ values per boundary vertex. For a missing link to vertex $v$, take a line parallel to coordinate $v$ together with $v$. Two different points lie on a common coordinate line in at most one direction.

[Reserve a second coordinate](lean/DesignResidueTile.lean) for fresh copies of $R$. This keeps their edges disjoint from the auxiliary edges that will be restored. Apply the progression from step 1 to the combined missing graph, choosing the number of new vertices divisible by $M$. [Joining the two sets](lean/DesignResidueJoin.lean) restores the auxiliary edges, includes the boundary rows through the spare point, and leaves just the requested copies of $R$ missing. The boundary determines the residue.

The same method applied to an empty missing graph yields complete designs of orders $v+1$ and $v+d$ for a common positive multiple $v$ of $d-1$. [Delete one point and the blocks containing it](lean/DesignInterpolateAdjacent.lean) in each design. The other points in these blocks become groups of size $d-1$. This gives two group-divisible designs with consecutive group counts $k$ and $k+1$.

### 3. Interpolate to all large multiples

[`interpolate`](lean/DesignInterpolate.lean) chooses a positive $\mu$ divisible by $L$ and by the factor needed for a transversal design on $k+1$ groups. Put $M=k\mu(d-1)$. For each $0\le i<M$ take one seed $b_i\equiv pi\pmod M$ from step 2. Let $B$ be the sum of the $b_i$.

For $n=pq\ge M(B+p)+B$, take $i=q\bmod M$. Then

$$
n=Mv+b_i=(ks+t)(d-1),\qquad s=\mu v,\quad t=b_i/(d-1),\quad 0<t\le s.
$$

This choice uses no inverse of $p$ modulo $M$. Truncate one group of the transversal design from $s$ to $t$ points. Each transversal block now has size $k$ or $k+1$. Replace each point by $d-1$ vertices and use the corresponding group-divisible design from step 2 inside each block. To cover within the groups, use $D(s(d-1))$ from the progression and $D(b_i)$ from the seed, sharing the spare point throughout. This proves $D(n)$.

## Return to the six exceptional points

[`six_all_large`](lean/DesignSixAll.lean) takes $p=6d(d-1)$ and $n=3x$. It applies the result three times, with degree sums $0$, $12d(d-1)^2$ and $10d(d-1)^2$ for the three fixed missing graphs. In the [negative case](lean/DesignSixNegative.lean) the intermediate missing graph consists of rows and columns. A second spare point restores every row by completing it to a clique. The columns remain uncovered, as does the pair of spare points. These are exactly the required omissions.

[`Special.construction`](lean/SpecialLocal.lean) incorporates these decompositions in the local blocks. [`Paper.displayed_modulus`](lean/TorsionPaper.lean) then yields the paper's full range of sufficiently large multiples of $\operatorname{lcm}(6h,12d^2,2dN^2)$ with the specified pairing and marked subgroup. The [replay verifier](lean/ReplayProofs.lean) follows the proof terms from this last statement through the all-multiples theorem and interpolation.
