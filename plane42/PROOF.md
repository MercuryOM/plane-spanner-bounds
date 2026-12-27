# Proof guide

## Statement and quantifiers

The input consists of 42 ordered pairs of integers in [points.csv](points.csv), numbered 0 through 41 in row order. Write $D(S)$ for the minimum all-pairs Euclidean stretch over straight-line plane graphs with vertex set exactly $S$. Put $\Delta=\sup_S D(S)$ over finite planar point sets with at least two distinct sites. The motivating question is [Open Problem 3 in Geometric Spanner Networks](https://people.scs.carleton.ca/~michiel/SpannerBook/openproblems.html). The graph can depend on the point set. Each graph must work for every pair at once.

For the supplied set $Z$, write $d_{ij}=\|Z_i-Z_j\|_2$, $\pi=(2,0,19,9,21)$ and $T=d_{2,0}+d_{0,19}+d_{19,9}+d_{9,21}$. The original theorem gives $D(Z)=R=T/d_{2,21}$. In radicals,

$$
 R=\frac{\sqrt{79395033224216442065}+\sqrt{435143519199356616980}
 +\sqrt{6613544923730995442}+\sqrt{63003656197362473073}}
 {\sqrt{776624975298112388552}}.
$$

With $q=1.44537319606880949147073482061546068$, we have $q<R<q+10^{-35}$. The supplementary argument gives a second set $P$ for which $D(P)>1.4453731960688094917>R$. These are lower bounds for $\Delta$. Its value is undetermined here.

[The base definitions](RBase.lean) use a real coordinate pair with the square root of the sum of the two squared coordinate differences, independent of the default product metric. The graph is a symmetric irreflexive relation. The interiors of distinct undirected edges are disjoint. Injectivity and noncollinearity ensure no third site lies on an edge. Strict separation on both supporting lines is equivalent to a proper crossing for distinct edges on this input. For one direction solve for the two affine parameters, for the other write the zero determinant at an interior point as a convex combination. The endpoints of a segment on the same supporting line would violate general position or identify the same edge. See [RGeometry](RGeometry.lean).

A walk uses only sites and has additive Euclidean cost. Every ordered pair, including the diagonal, has a walk within its budget. Nontrivial cycles have positive cost, so a shortest walk reduces to a simple path. A feasible graph is connected. Edge addition preserves all routes. Finite inclusion maximality gives the same optimum for maximal plane graphs. No uniqueness of the graph is asserted.

The [relaxed model](RMixed.lean) permits an interior crossing when either the sine of the smaller angle is at most $9/50$ or some site is within $1/20000$ of the longer edge's length from the crossing. All 42 sites are eligible, including the endpoints. No transfer at a crossing is allowed. The tests are inclusive. If $u,v$ are opposite-side determinant magnitudes at $a,b$ with respect to the other edge, the intersection is $(va+ub)/(u+v)$. The two strict failure tests use squared lengths. A preliminary mask is safe because the distance to a supporting line is at most the distance to a point on that line, and all squared lengths are at most $10^{21}$. If the masks overlap, the definitive test considers every site. The standalone checker bypasses the masks and intersects homogeneous lines directly.

## Original lower bound

Let $W_e=\lfloor10^6 d_e\rfloor$, $C=\sum_{e\in\pi} W_e=40279648592087222$ and $D=W_{2,21}=27867991949512838$. Set the price of an edge to $W_e$ on the chain and $W_e-4$ elsewhere. Then $C\le10^6T<C+4$ and $C<R(D+1)$, $RD<C+4$. All prices are positive.

The proof in [exact.gz](exact.gz) uses the lexicographic, zero-based index of an unordered edge. For a leaf consisting of a demand $ij$ and 42 heights $f_k$, form the set of edges with absolute height difference exceeding their price. Missing this set bounds each price from below by the corresponding absolute height change. For an ordinary demand the leaf requires

$$
 D(f_j-f_i)>(W_{ij}+1)(C+4).
$$

This is impossible if there is a route of length at most $R d_{ij}$ missing the set. For the special demand the required height difference is at least $C$. A walk of length at most $T$ using any off-chain edge costs less than $C$ in total price. A walk entirely on the chain has length at least $T$, with equality only in the forward order. Positive lengths rule out detours. The [walk induction](RPay.lean) uses the disjunction of four units of slack and a bound by the cumulative length on the chain. [The equality proof](RRun.lean) consumes the remaining suffix of the vertex list one step at a time.

Thus, if all ordinary demands meet their budgets and the special demand has a shorter walk or a different walk of length at most $T$, every leaf set must be hit by a selected edge. A merge has a pivot $e$ and two earlier sets $A,B$. Write $X_e$ for forbidden partners. The new set is

$$
 (A\setminus X_e)\cup (B\setminus\{e\}).
$$

If $e$ is selected, the left set supplies a witness. Otherwise the right set does. The [formal merge](RLogic.lean) only needs coverage inclusions and the conflicts actually used. The last line is the empty set. The 3,667 leaves use 96 distinct demands, all implied by the all-pairs condition. All 20,023 merges and all leaves are reachable from the last line. The contradiction proves the lower bound and, given feasibility at $R$, the unique shortest route for the special pair. A list in the formal Run predicate omits the starting site.

## Original upper bound

The [100-edge graph](upper.json) is plane and contains the chain. Use $W+1$ as integer upper weights. For each nonspecial unordered pair, the upper route price $U$ satisfies $U(D+1)<W_{ij}C$, so the true length is strictly below $R d_{ij}$. The special pair uses the chain itself. [RUpper](RUpper.lean) proves existence by decreasing upper budgets, avoiding an assumption that the next hops are optimal. The checker independently computes shortest upper prices by Floyd–Warshall. The plane witness works in the relaxed model as well. [RDigits](RDigits.lean) bounds each radical by squaring integers. The checker uses a separate scale of $10^{60}$.

## Supplementary strict uniform lower bound

Define $s=14453731960688094917/10^{19}$. Translate both coordinates by $15\cdot10^9$, multiply by $10^8$, then decrease the vertical coordinate of site 19 by one. This gives integer sites $P$. In the original units the only change, up to translation, is a downward movement of $10^{-8}$ at site 19.

[Shift](Shift.lean) checks that all orientation signs remain unchanged and

$$
 100 W_{ij}\le d'_{ij}=\|P_i-P_j\|_2<100(W_{ij}+1).
$$

A plane graph on $P$ therefore avoids every forbidden pivot conflict from the original proof. The implication only uses preservation of proper crossings. It requires no invariance of the angle and distance exemptions. As $sD<C+4$, the ordinary leaf argument applies with length divided by 100 in place of the old scaled length.

For the four legs take the cumulative sums $A_i$ of the integer lower bounds $\lfloor 10^{20} d'_e\rfloor$, starting with $A_2=0$ and defining $A_i=0$ off the chain. Direct square and rational comparisons prove

$$
 |A_i-A_j|\le10^{20}d'_{ij}\quad (ij\in\pi),\qquad
 s d'_{2,21}<100(C+4),\qquad
 10^{20}s d'_{2,21}< A_{21}-A_2.
$$

For a missed leaf set, [ShiftPay](ShiftPay.lean) proves for any walk of length $x$ from $i$ to $j$ that $100(f_j-f_i)\le x$ and either $100(f_j-f_i+4)\le x$ or $A_j-A_i\le10^{20}x$. Both alternatives contradict the special budget. Thus every leaf is hit. The same verified merge proof produces a contradiction.

[General](General.lean) shows that every plane graph on this new input meeting a common bound $t$ has $t>s$. It separately quantifies over all sizes and general-position inputs in Uniform. Any bound for unrestricted finite sets must work on this subclass. The fixed connected graph choices are finite, each with a finite maximum over shortest simple paths. A spanning plane graph exists, for instance by joining a site to every other site here. Hence the minimum on this specific input is attained and $\Delta\ge D(P)>s$. The Lean statements avoid any formal assumption about attainment of a supremum. They give no exact optimum for $P$ and no general upper bound.
