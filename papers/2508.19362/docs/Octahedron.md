# Geodesic complexity of the regular octahedron

An alternative proof of Theorem 1.1 of [Frick and Rajbhandari, arXiv:2508.19362](https://arxiv.org/abs/2508.19362).
The Lean statement is in [OctaBound.lean](../GeodesicComplexity/OctaBound.lean).

Let $R=\sqrt 6$ and equip the surface

$$
X=\{p\in\mathbb R^3: |p_0|+|p_1|+|p_2|=R\}
$$

with its intrinsic metric $d$. A rule on $E\subset X\times X$ chooses a constant-speed
shortest path for each pair in $E$, continuously in the uniform topology. We prove that the
minimum number of locally compact parts in a partition admitting such rules is five.
With the paper's reduced convention this gives $\mathrm{GC}(X)=4$.

The common ingredient in the two bounds is a formula for $d$ involving at most six lengths.
For the lower bound we vary the endpoints near opposite face centres so that we can control
which lengths tie. For the upper bound we group all endpoint pairs into five locally closed
sets on which these comparisons are locally constant.

## The distance formula

Write $a=|p|$ and $b=|q|$ coordinatewise. These points belong to the nonnegative triangle
$T$ in the plane $H$ given by $\sum z_i=R$. Let $J=\{i:p_iq_i<0\}$. An order is a list
$\ell$ containing each member of $J$ exactly once and no other index. In particular the sole
order when $J$ is empty is the empty list.

On $H$ the reflection $B_i$ across the line $z_i=0$ is given by

$$
(B_i z)_i=-z_i,\qquad (B_i z)_j=z_j+z_i \quad(j\ne i).
$$

Indeed the displacement is perpendicular to that line, the coordinate sum is preserved,
and the midpoint has coordinate $i$ equal to zero. Put
$U_\ell=B_{i_1}\cdots B_{i_k}$ for $\ell=(i_1,\ldots,i_k)$, with $U_\varnothing=1$.
We claim

$$
d(p,q)=\min_\ell \|a-U_\ell b\|_2. \tag{1}
$$

**From paths to orders.** On any rectifiable path from $p$ to $q$, choose one zero of
each coordinate in $J$ and sort the chosen times, breaking ties arbitrarily. Taking absolute
values does not increase length. Develop the folded path by applying $B_{i_1}\cdots B_{i_j}$
between the $j$th and $(j+1)$st contacts, with the endpoints understood. Successive pieces
agree at the chosen contacts because the corresponding reflections fix them. This gives a
path in $H$ from $a$ to $U_\ell b$ no longer than the original one. Thus the right side of
(1) is at most $d(p,q)$. This argument allows other contacts and repeated zeros.

**From orders to paths.** Each order can be realized with exactly the indicated length.
Suppose the first index is $i$ and the tail is $m$. Put $v=U_m b$. Then

$$
v_i\ge b_i>0,\qquad v_i+v_j\ge 0\quad(j\ne i).
$$

To see this, start at $b$ and apply the reflections of $m$ from right to left. Maintain
these weak inequalities for every unused index, with its original coordinate as lower
bound. Reflecting in $k$ increases each other unused coordinate by the old $k$th coordinate,
which is nonnegative. Its sum with the reflected coordinate becomes its old value, and
its sum with each other coordinate increases by twice the old $k$th coordinate.

Consequently $B_i v$ has only its $i$th coordinate negative. The segment from $a$ to
$B_i v$ meets the side $i$ of $T$ at

$$
u=\frac{v_i a+a_i B_i v}{v_i+a_i}.
$$

Since $B_i u=u$, we have
$\|a-u\|_2+\|u-v\|_2=\|a-B_i v\|_2$. Continue from $u$ with the tail $m$, ending with a
straight segment to $b$ when the list is empty. The induction only needs $a\in T$ and
$b_j>0$ for the indices yet to be crossed. Lift the segments to $X$ by changing the sign
of coordinate $i$ at its assigned contact. When an endpoint coordinate is zero, use the
sign of the other endpoint there, choosing either fixed sign for a double zero. This lift
preserves each segment length and joins $p$ to $q$, proving (1).

**Continuity.** For fixed endpoint signs, with zero distinguished, and fixed order, the
vertices of this broken line depend continuously on the pair. Each denominator above is
positive. On a set where the order minimizes, parametrize the path on $[0,1]$ at constant
speed. It is a geodesic since shortening any subarc would shorten the whole path. To see
joint continuity in the pair and time, use the successive segment lengths divided by the
total length as time increments. Away from total length zero, a segment of positive limiting
length has continuous affine interpolation up to its endpoints. On a collapsing segment
the distance to either endpoint is bounded by its length. Both descriptions agree at a
breakpoint, and there are only finitely many segments. At total length zero the entire path
lies within the total length of its starting point. Compactness of $[0,1]$ gives continuity
in the uniform topology.

The formalization constructs the intrinsic metric in [OctaSurface.lean](../GeodesicComplexity/OctaSurface.lean).
A chord in a common face realizes intrinsic distance. Every point sufficiently near a
fixed point shares a face with it, so the two topologies agree. The resulting compact
length space has shortest paths. See [OctaMin.lean](../GeodesicComplexity/OctaMin.lean),
[OctaSegments.lean](../GeodesicComplexity/OctaSegments.lean),
[OctaConcat.lean](../GeodesicComplexity/OctaConcat.lean) and the distance formula
in [OctaUpper.lean](../GeodesicComplexity/OctaUpper.lean).

## Why four domains cannot suffice

Consider $p=a$ and $q=-b$ with $a,b$ near the centre $(r,r,r)$ of $T$, where $r=R/3$.
Write $C_i=\|a-U_{\ell_i}b\|_2^2$, ordering the permutations as

$$
012,\quad120,\quad201,\quad021,\quad102,\quad210.
$$

The first three are even. At the centre pair all six squared lengths coincide.

**An order is determined by a geodesic near this pair.** Choose any three contacts as
in (1), one per coordinate, on a constant-speed shortest path. The developed path has
length at most $d(p,q)$ and its endpoints have distance at least $d(p,q)$. Hence every
inequality is an equality. The developed path travels on the straight segment at the
original constant speed, since no subinterval can have lost length. In particular the
chosen contacts are on that segment at their original parameters.

For order $012$ at the centre pair, the developed endpoint is $(-4,2,5)r$.
On the segment $z(t)=(1-5t,1+t,1+4t)r$, the successive contact equations are

$$
z_0(t)=0,\qquad (B_0z(t))_1=0,\qquad (B_1B_0z(t))_2=0.
$$

Their solutions are $1/5,1/2,4/5$, respectively. Permuting coordinates gives the other
five cases. The three equations have nonzero slopes, so on a common neighbourhood of
the centre pair the three times lie in the interiors of the first, second and last
thirds, respectively. This holds for *every* choice of the three zeros. Holding two
zeros fixed shows that any zero of the remaining coordinate is in the same third.
Thus each shortest path has exactly one order, and its order minimizes $C_i$.

For each order the condition of having three zeros in that weak time order is closed
in path space. Indeed it is the projection of a closed subset of path space times the
compact simplex $0\le t_1\le t_2\le t_3\le 1$. The six closed conditions are exhaustive
and mutually exclusive for the geodesics under consideration, so the order selected by
a continuous rule is locally constant relative to its domain.

**Which costs can be prescribed?** Use endpoint coordinates

$$
a=(r+x,r+y,r-x-y),\qquad b=(r+z,r+w,r-z-w).
$$

Expanding the reflections gives the balance identity

$$
C_0+C_1+C_2=C_3+C_4+C_5.
$$

For an explicit check, put $A=wx+xz+yz$, $B=xz-wy$ and $h=(x,y,z,w)^{\mathsf T}$.
The first four differences are

$$
\frac16
\begin{pmatrix}C_1-C_0\\ C_2-C_0\\ C_3-C_0\\ C_4-C_0\end{pmatrix}
=r\begin{pmatrix}
-4&1&5&1\\
-5&-4&4&5\\
-1&-2&2&4\\
-2&2&1&-1
\end{pmatrix}h+
\begin{pmatrix}A\\ B\\ A\\ B\end{pmatrix},
$$

and $(C_5-C_0)/6=r(-6x-3y+6z+3w)$. The displayed matrix has determinant $81$.
The inverse function theorem gives a continuous choice of endpoint pairs for every
sufficiently small balanced vector $t\in\mathbb R^6$ such that
$C_i-C_0=t_i-t_0$ for all $i$. The choice sends $0$ to the centre pair.
In particular the indices minimizing $C$ are precisely those minimizing $t$.

**Excluding four domains.** Pull back a putative partition and its rules by this choice
of endpoints. Each domain now carries a locally constant choice of a minimizing index.
At $t=0$ let the rule choose index $i$. In some open neighbourhood relative to the
balanced subspace, all points belonging to this domain must select $i$. Increase $t_i$
and one coordinate of opposite parity by the same small positive amount inside this
neighbourhood. Exactly four minima remain. Since $i$ is strictly above the minimum,
a smaller open neighbourhood of the resulting vector misses the entire first domain.

At the resulting point, increase the selected minimum and an already positive coordinate
of opposite parity equally. The first step supplied a positive coordinate of each parity,
so this is always possible. As before, stay in the open set avoiding the first domain and
in a neighbourhood where the second rule would have to keep its selection. Shrink again
to avoid both domains. This step removes exactly one minimum. Repeating twice more leaves
one minimum and a point outside four distinct domains. A fifth domain is necessary.
No local compactness was used.

The Lean argument is assembled in [OctaLower.lean](../GeodesicComplexity/OctaLower.lean).
See [OctaTimes.lean](../GeodesicComplexity/OctaTimes.lean) for the contact times,
[OctaChart.lean](../GeodesicComplexity/OctaChart.lean) for the local inverse, and
[OctaPlanner.lean](../GeodesicComplexity/OctaPlanner.lean) for the exclusion argument.

## Why five domains suffice

We use the following elementary consequence of the dimension of a polynomial ring.

**Sign lemma.** For any finite list of real polynomials in four variables, $\mathbb R^4$
has a partition into five locally closed sets, possibly empty, on each of which all
their signs, including zero, are locally constant.

Start with the family $\mathcal P_0=\{(0)\}$ of prime ideals in
$\mathbb R[X_1,X_2,X_3,X_4]$. For each $P\in\mathcal P_k$ and each test polynomial
$f\notin P$, include in $\mathcal P_{k+1}$ all minimal primes over $P+(f)$.
These families are finite by Noetherianity. Every transition strictly increases the
prime ideal, so $\mathcal P_5$ is empty by Krull dimension four. Let $V_k$ be the union
of the real zero sets of the primes in $\mathcal P_k$. These are closed sets with

$$
\mathbb R^4=V_0\supseteq V_1\supseteq\cdots\supseteq V_5=\varnothing.
$$

Take $u\in V_k\setminus V_{k+1}$. If $f(u)=0$, then $f$ belongs to every
$P\in\mathcal P_k$ whose zero set contains $u$. Otherwise the prime kernel of evaluation
at $u$ contains $P+(f)$, hence a minimal prime over it, placing $u$ in $V_{k+1}$.
Near $u$ we can avoid all the finitely many zero sets at level $k$ that miss $u$.
Thus $f$ vanishes locally on the layer. Nonzero signs persist by continuity. This proves
the lemma on the five differences $V_k\setminus V_{k+1}$.

**Application.** Record a folded pair by $(a_0,a_1,b_0,b_1)$. The two missing
coordinates are affine functions of these four. Test all six folded coordinates and
all pairwise differences of the squared lengths $\|a-U_\ell b\|_2^2$ for the 16 lists
of distinct indices from $\{0,1,2\}$, including the empty list. These are polynomials.
Pull the five layers back to $X\times X$ by the continuous folded-coordinate map.
The preimages are locally closed, hence locally compact in this compact metric space.

On each preimage the endpoint signs are locally constant. Indeed zeros persist by the
coordinate tests and nonzero signs persist by continuity of the original coordinates.
Thus the admissible orders are locally fixed, as are all comparisons of their costs,
including ties. Choose the first minimizing order in a fixed enumeration. Locally this
is a fixed order with fixed signs, so the continuous construction following (1) gives
a rule on the entire preimage. These five domains give the upper bound, as required.

For the sign lemma see [OctaStrata.lean](../GeodesicComplexity/OctaStrata.lean).
The application appears in [OctaPolynomial.lean](../GeodesicComplexity/OctaPolynomial.lean),
[OctaGlue.lean](../GeodesicComplexity/OctaGlue.lean) and
[OctaUpper.lean](../GeodesicComplexity/OctaUpper.lean).
