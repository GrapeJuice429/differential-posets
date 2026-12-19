## Finite rank minima

This computation concerns [Stanley and Zanello, Question 17](https://arxiv.org/pdf/1111.4371#page=15). [Byrnes, Chapter 5](https://www-users.cse.umn.edu/~reiner/ByrnesThesis.pdf#page=48) reports the $r=1$ comparison through rank ten. [Dai, Deng, Shi, Wu and Yang](https://arxiv.org/abs/2607.22988) give counterexamples at rank four for every $r\ge3$. The bounds below concern the two remaining parameters, in finite ranges.

Write $y_j=[t^j]\prod_{a\ge1}(1-t^a)^{-r}$ for the rank sizes of $Y^r$. The exact computation below proves
$$
p_j\ge y_j \quad\text{for }r=1,\ 0\le j\le17,
\qquad
p_j\ge y_j \quad\text{for }r=2,\ 0\le j\le7.
$$
Both bounds are attained simultaneously in their respective ranges by $Y^r$. Only the upper endpoints of the verified ranges are computational cutoffs. No failure at either next rank is asserted.

To check a first failure at rank $n$, start with $p_0=q_0=1$. In the convolution $p=c*q$ from Lemma 3 of the rank-differences paper, the coefficients $c_i$ are positive and $q_i$ are nonnegative. For $1\le j<n$, given a prefix through $j-1$, put
$$
L_j=\sum_{i<j}c_{j-i}q_i,\qquad
B_j=y_n-1-\sum_{i<j}c_{n-i}q_i.
$$
Discard if $B_j<0$. Otherwise the only candidates are the integers
$$
\max(y_j,\lceil L_j\rceil)\le p_j\le
\left\lfloor L_j+B_j/c_{n-j}\right\rfloor,
\qquad q_j=p_j-L_j.
$$
Finally require $\sum_{i<n} c_{n-i}q_i\le y_n-1$. These are necessary conditions even when equality of preceding ranks with the Young ranks is not assumed.

For each retained prefix build all its possible consecutive ranks starting at the minimum. Prefixes common to multiple target ranks are searched together. At a current rank, join vertices sharing a lower cover. Two distinct vertices share at most one lower cover by induction from the bottom using the differential identities. A new rank is therefore exactly a partition of this graph's edges into cliques, completed by singleton blocks so that each vertex $v$ lies in $u_v=r+d_v$ blocks. Here $d_v$ denotes its number of lower covers. Any block order gives the same possibilities at later ranks up to relabelling.

The script lists every clique of cardinality at least three. At each $v$, partition its incident edges by taking the first unused edge either alone as a pair or in each still feasible listed clique containing it. Fill unused slots by singletons. Choices at all vertices agree precisely when each listed clique is chosen at all or none of its vertices. The remaining edges are then pairs. Each local list is exhaustive, and a branch fixes one such list entry.

A size-$k$ block contributes $1/k$ to each of its $k$ vertices. Thus the sum of the local costs is the new rank size, and costs can be scaled by a common multiple to give integer arithmetic. The preliminary lower bound at $v$ minimizes the reciprocal sum over $u_v$ positive integer sizes of sum $u_v+\deg(v)$, attained when they differ by at most one. During the search, reject any local choice whose cost plus the minimum costs at all other vertices exceeds the permitted size. A clique required or forbidden at any one vertex propagates that requirement to all its vertices. These operations exclude no permissible extension.

Run `python3 verify_minima.py` in Python 3.10 or later, using only the standard library. For the nonempty prefix searches, the counts of numerical candidates and of constructed prefixes reaching rank $n-1$ are respectively

| $r$ | $n$ | Numerical candidates | Prefixes at $n-1$ |
|---|---|---|---|
| 1 | 10 | 1 | 12 |
| 1 | 12 | 3 | 21 |
| 1 | 14 | 8 | 1 |
| 1 | 15 | 15 | 3 |
| 1 | 16 | 186 | 6 |
| 1 | 17 | 350 | 1 |
| 2 | 4 | 1 | 1 |
| 2 | 6 | 1 | 10 |
| 2 | 7 | 1 | 1108 |

All other tested ranks have zero numerical candidates. None of the constructed prefixes admits a final extension of size at most $y_n-1$. The prefix counts include isomorphic copies and serve as reproducibility checks.
