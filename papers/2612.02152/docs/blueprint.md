# Blueprint: Theorem 1.3 of *The admissible-prescribable conjecture*

Paper: P. V. M. Blagojević, F. Frick, N. Sadovek, *The admissible-prescribable conjecture*,
arXiv:2612.02152v1. Numbers like "[paper, Lemma 8.2]" refer to the paper. Unprefixed numbers
refer to this blueprint.

This document gives every proof needed for the Lean formalization of Theorem 1.3, and the Lean
proof follows it. Comments in the Lean code cite it as "Blueprint". The formal statements are
listed in the repository's README.

---

## 0. Statement, proof map, and changes from the paper

### 0.1 The theorem

> **Theorem 1.3 [paper].** Let $r\ge 2$, $d\ge 3$, and $0\le d_1\le\dots\le d_r\le d$ be
> integers. Let $G$ be the diagram of [paper, Def. 3.3] associated with $(d_1,\dots,d_r)$ and the
> simplex $\Delta_N$, where $N\ge r(d+2)$. Then there is **no** $\mathfrak S_r$-equivariant map
> $\operatorname{hocolim}(G)\to S(W_r^{\oplus d})$ **if and only if**
> $\dim(\operatorname{hocolim}(G))\ge (r-1)d$ **and** $r$ is a prime power.

### 0.2 The two literature inputs

The proof uses two published results. Their precise forms are in §7.0 and §8.0. Both are proved
in the formalization: (OZ) as `ozaydinInput`, from Volovikov's theorem
(`Volovikov.volovikovInput`), and (AKS) as `AKS.aksInput`. So Theorem 1.3 is proved with no
hypotheses beyond those of the paper (`Final.theorem_1_3`). This blueprint covers the proof of
Theorem 1.3 from (OZ) and (AKS), and the proof of (OZ) for primes (Appendix C).

* **(OZ)** Özaydin [paper ref. 32, Thm. 4.2]; also a consequence of Volovikov's theorem
  [paper ref. 47]. If $r$ is a prime power, there is no $\mathfrak S_r$-map
  $(\Delta_{(r-1)(D+1)})^{\ast r}_\Delta\to S(W_r^{\oplus(D+1)})$. This is the equivariant form of
  the prime-power topological Tverberg theorem. It is used only in the "if" direction, with
  $D=d+1$.
* **(AKS)** Avvakumov–Karasev–Skopenkov, *Stronger counterexamples to the topological Tverberg
  conjecture*, Combinatorica 43 (2023), arXiv:1908.08731v4, **Theorem 2.2**. If $r$ is not a prime
  power and $X$ is a finite simplicial complex with a free $\mathfrak S_r$-action, then there is an
  $\mathfrak S_r$-map $X\to\mathbb R^{2\times r}\setminus\delta_r$, where $\delta_r$ is the
  diagonal. It is used only in the "only if" direction, when $r$ is not a prime power.

For every **prime** $r=p$, (OZ) is proved in Appendix C. The proof uses Dold's theorem and
join connectivity from DeepMind's PaperLib, plus an explicit radial map. For prime $r$, (AKS) is
vacuous. The theorem is therefore unconditional for all primes $r$.

For $r=2$ there is also the elementary route of Appendix B, via Borsuk–Ulam. It is not
formalized, since Appendix C covers $r=2$.

### 0.3 Proof map

Write $\mathcal H:=\operatorname{hocolim}(G)$ and $\widehat d_i:=\min\lbrace d_i,d_1+1\rbrace$.
Lemma 3.5 shows $\dim\mathcal H=\sum_i\widehat d_i$ (since $N\ge r(d+2)$). The theorem then reads:

$$\nexists\ \mathfrak S_r\text{-map }\mathcal H\to S(W_r^{\oplus d})\iff \textstyle\sum_i\widehat d_i\ge(r-1)d\ \text{ and } r \text{ is a prime power}.$$

* **"If" (⇐), §8.** Assume $r$ is a prime power, $\sum\widehat d_i\ge (r-1)d$, and that
  $F:\mathcal H\to W_r^{\oplus d}\setminus 0$ is an $\mathfrak S_r$-map.
  1. Lower $\widehat d$ to a balanced tuple $d'\le\widehat d$ with $\sum d'_i=(r-1)d$ (Lemma 2.2).
  2. Write down an explicit $\mathfrak S_r$-map $\Psi:\Pi^{d'}_{N'}\to\mathcal H$, where
     $N'=(r-1)(d+2)$ (Prop. 8.1).
  3. The deleted-join lift [paper, Lemma 2.3] gives an $\mathfrak S_r$-map
     $\Sigma^{d'}_{N'}\to W_r^{\oplus(d+1)}\setminus 0$ (Prop. 8.2).
  4. The constraint map [paper, Lemma 8.2] is an $\mathfrak S_r$-map
     $\Phi:J_{N'}\to W_r$ with $\Phi^{-1}(0)\subseteq\Sigma^{d'}_{N'}$ (Prop. 8.3).
  5. Extend equivariantly (Lemma 8.4) and pair with $\Phi$. This gives an $\mathfrak S_r$-map
     $J_{N'}\to W_r^{\oplus(d+2)}\setminus 0$, which contradicts (OZ) for $D=d+1$ (Prop. 8.5).
* **"Only if" (⇒), contrapositive, §6–§7.**
  * *Case A:* $\sum\widehat d_i<(r-1)d$. Prop. 6.5 constructs the map by equivariant general
    position. This step is elementary.
  * *Case B:* $r$ is not a prime power. Prop. 7.1 uses (AKS) together with a join of maps.

### 0.4 Changes from the paper's proof

Each change simplifies the formalization. None of them changes the mathematics being proved.

* **D1. Model of $\operatorname{hocolim}(G)$.** We define $\mathcal H$ as the join
  $G(\hat 1)\ast|\Delta(Q_{\prec\hat 1})|$, realized concretely in a finite-dimensional real vector
  space (§3.3–3.4). The paper makes this identification in the proof of [paper, Lemma 3.4].
  Appendix A proves that the Bousfield–Kan quotient model used in the paper is
  $\mathfrak S_r$-homeomorphic to this join. Appendix A is formalized: the
  quotient model is `HocolimG` (`Spaces/BKModel.lean`, trusted surface), the homeomorphism is
  `HocolimG.homeomorph`, and `theorem_1_3_bk` states Theorem 1.3 for the quotient model.
* **D2. Case A without obstruction theory.** The paper's proof of [paper, Lemma 3.4] uses relative
  equivariant obstruction theory [tom Dieck, II.3]. We instead triangulate $G(\hat 1)$ by the
  staircase triangulation and choose generic equivariant vertex values in $W_r^{\oplus d}$. The
  resulting map is piecewise linear and avoids $0$ for dimension reasons. Only linear algebra is
  needed (§5–§6).
* **D3. "If" direction without the projection lemma.** The paper passes through
  $\operatorname{hocolim}F\to\operatorname{colim}F$ (Equivariant Projection Lemma, [tom Dieck,
  II.2.6], and the cofinality theorem). All that is needed is *some* $\mathfrak S_r$-map from the
  symmetrized deleted product to $\mathcal H$. Prop. 8.1 gives one by a closed formula.
* **D4. Lemma 8.2 by a closed formula.** The paper defines $\Psi$ affinely on the barycentric
  subdivision. We write barycentric-subdivision coordinates with the explicit superlevel-set
  formula (Lemma 4.1), so $\Phi$ is a closed-form continuous function. The combinatorial core is
  the paper's argument, unchanged.
* **D5. Dimension.** We read "$\dim(\operatorname{hocolim}(G))$" as the dimension of the cell
  structure, as the paper does ("a cellular complex of dimension
  $\widehat d_1+\dots+\widehat d_r$"). See Lemma 3.5.

---

## 1. Conventions and representation-theoretic preliminaries

**1.1 Indices.** $[a]=\lbrace 1,\dots,a\rbrace$. The vertex set of $\Delta_N$ is
$\mathcal V_N:=\lbrace 0,1,\dots,N\rbrace$ with its natural order (Lean: `Fin (N+1)`).
We write $(a)_+:=\max(a,0)$ and $\operatorname{supp}z:=\lbrace v: z_v\ne 0\rbrace$.

**1.2 The action.** $\mathfrak S_r$ acts on $r$-tuples by $(\pi\cdot x)_i:=x_{\pi^{-1}(i)}$, which
is a left action. It acts on subsets $S\subseteq[r]$ by $S\mapsto\pi(S)$. It acts on functions
$z$ on $[r]\times A$ by $(\pi\cdot z)(i,a):=z(\pi^{-1}(i),a)$. An **$\mathfrak S_r$-map** is a
continuous equivariant map.

**1.3 Representations.** On $\mathbb R^r$ (with the action of 1.2) let
$D_r:=\mathbb R\mathbf 1$ be the diagonal and $W_r:=\lbrace x:\sum_i x_i=0\rbrace$. Let
$\mathrm{pr}:\mathbb R^r\to W_r$ be $x\mapsto x-\tfrac1r(\sum_i x_i)\mathbf 1$; it is linear,
equivariant, and has kernel $D_r$. More generally set

$$W_r^{\oplus d}:=\lbrace (y_1,\dots,y_r)\in(\mathbb R^d)^r:\ y_1+\dots+y_r=0\rbrace ,$$

with $\mathfrak S_r$ permuting the $y_i$. Its projection is
$\mathrm{pr}_d(y)=y-\tfrac1r(\sum_i y_i,\dots,\sum_i y_i)$, with kernel
$D_r(\mathbb R^d)=\lbrace y_1=\dots=y_r\rbrace$. The map
$(y_i)_i\mapsto((y_{i,j})_{i})_{j\in[d]}$ is an $\mathfrak S_r$-isomorphism onto the direct sum
of $d$ copies of $W_r$. Hence this matches the paper's $W_r^{\oplus d}$, and $W_r^{\oplus1}=W_r$.

* *Coordinate inclusions.* For $j\in[d]$ let $\iota_j:W_r\to W_r^{\oplus d}$ be
  $(\iota_j w)_i:=w_i e_j$. More generally, for $a+b\le d$ there is an equivariant linear
  injection $W_r^{\oplus a}\times W_r^{\oplus b}\to W_r^{\oplus d}$ that places the
  coordinates in disjoint blocks of $[d]$.
* *Splitting.* The map $\big((y_i)_i,(w_i)_i\big)\mapsto((y_i,w_i))_i$ is an equivariant linear
  isomorphism $W_r^{\oplus a}\times W_r^{\oplus b}\cong W_r^{\oplus(a+b)}$.

**Lemma 1.1.** $\dim W_r^{\oplus d}=(r-1)d$.

*Proof.* The sum map $(\mathbb R^d)^r\to\mathbb R^d$, $(y_i)\mapsto\sum y_i$, is surjective (use
$y_1=y$ and all other $y_i=0$). Its kernel is $W_r^{\oplus d}$. Rank–nullity gives
$rd-d=(r-1)d$. ∎

**1.4 Spheres.** Give $(\mathbb R^d)^r$ the Euclidean norm. Permuting the blocks is an isometry.
$S(W_r^{\oplus d})$ is the unit sphere of $W_r^{\oplus d}$.

**Lemma 1.2.** For an $\mathfrak S_r$-space $Z$, there is an $\mathfrak S_r$-map
$Z\to S(W_r^{\oplus d})$ iff there is an $\mathfrak S_r$-map $Z\to W_r^{\oplus d}\setminus\lbrace
0\rbrace$.

*Proof.* (⇒) Compose with the inclusion. (⇐) Compose with $v\mapsto v/\lVert v\rVert$. This is
continuous on $W\setminus 0$ and equivariant, because the action is linear and isometric. ∎

**Lemma 1.3 (averaging).** Let a finite group $\Gamma$ act continuously on $Z$ and linearly on a
finite-dimensional real vector space $E$. Let $h:Z\to E$ be continuous, and put
$\bar h(z):=\frac1{|\Gamma|}\sum_{\gamma}\gamma^{-1}h(\gamma z)$.
Then $\bar h$ is continuous and equivariant. If $Z_0\subseteq Z$ is invariant and $h|_{Z_0}$ is
equivariant, then $\bar h|_{Z_0}=h|_{Z_0}$.

*Proof.* Continuity is clear. For equivariance,
$\bar h(\sigma z)=\frac1{|\Gamma|}\sum_\gamma\gamma^{-1}h(\gamma\sigma z)$. Substitute
$\tau=\gamma\sigma$, so $\gamma^{-1}=\sigma\tau^{-1}$. This gives
$\sigma\cdot\frac1{|\Gamma|}\sum_\tau\tau^{-1}h(\tau z)=\sigma\bar h(z)$. On $Z_0$ we have
$\gamma^{-1}h(\gamma z)=h(z)$ for every $\gamma$. ∎

---

## 2. Combinatorics of the dimension tuple

Fix $0\le d_1\le\dots\le d_r$. Set $k_1:=d_1$, $n_1:=\#\lbrace i:d_i=d_1\rbrace\ (\ge1)$, and
$s:=r-n_1\in\lbrace 0,\dots,r-1\rbrace$. Let $\widehat d_i:=\min\lbrace d_i,d_1+1\rbrace$.

**Lemma 2.1 (balanced replacement).** $\widehat d_i=k_1$ for $i\le n_1$ and $\widehat d_i=k_1+1$
for $i>n_1$. Hence $\sum_i\widehat d_i=rk_1+s$.

*Proof.* The tuple is sorted, so $d_i=k_1$ for $i\le n_1$ and $d_i\ge k_1+1$ for $i>n_1$. Take
minima with $k_1+1$. ∎

**Lemma 2.2 (lowering).** Let $T\ge0$ with $T\le\sum_i\widehat d_i$. Write $T=rq+\rho$ with
$0\le\rho<r$. Define $d'_i:=q$ for $i\le r-\rho$ and $d'_i:=q+1$ for $i>r-\rho$. Then $d'$ is
nondecreasing and balanced, $\sum_i d'_i=T$, and $d'_i\le\widehat d_i$ for all $i$. In particular
$d'_i\le k_1$ for $i\le n_1$.

*Proof.* The sum is $rq+\rho=T$. For $d'\le\widehat d$, compare $k_1$ with $q$.
* If $k_1\ge q+1$, then $\widehat d_i\ge k_1\ge q+1\ge d'_i$.
* If $k_1=q$, then $rq+(r-n_1)=\sum\widehat d_i\ge T=rq+\rho$, so $\rho\le r-n_1$. Hence
  $d'_i=q+1$ only for $i>r-\rho\ge n_1$, and there $\widehat d_i=k_1+1=q+1$. Elsewhere
  $d'_i=q=k_1\le\widehat d_i$.
* If $k_1<q$, then $\sum\widehat d_i\le rk_1+r-1<r(k_1+1)\le rq\le T$, a contradiction.

The last claim follows from $\widehat d_i=k_1$ for $i\le n_1$. ∎

**Definition (fitting).** A size vector $a\in\mathbb N^r$ *fits* $e\in\mathbb N^r$ if there is
$\pi\in\mathfrak S_r$ with $a_i\le e_{\pi(i)}+1$ for all $i$.
Fitting is invariant under permuting $a$ or $e$. It is monotone: decreasing $a$ or increasing $e$
pointwise preserves it.

**Lemma 2.3 (fitting a balanced tuple).** Suppose $e$ has $t$ entries equal to $k$ and $r-t$
entries equal to $k+1$. Then $a$ fits $e$ iff $a_i\le k+2$ for all $i$ and
$\#\lbrace i:a_i=k+2\rbrace\le r-t$.

*Proof.* (⇒) $a_i\le e_{\pi(i)}+1\le k+2$. If $a_i=k+2$ then $e_{\pi(i)}=k+1$, and $\pi$ is
injective, so at most $r-t$ such $i$ exist. (⇐) Let $B:=\lbrace i:a_i=k+2\rbrace$ with
$|B|\le r-t$, and let $C$ be the positions of $e$ with value $k+1$, so $|C|=r-t$. Choose a
bijection $\pi$ with $\pi(B)\subseteq C$. Then $a_i\le k+2=e_{\pi(i)}+1$ for $i\in B$. For
$i\notin B$, $a_i\le k+1\le e_{\pi(i)}+1$. ∎

**Lemma 2.4 (few large blocks).** If $e_i\le k$ for at least $n$ indices $i$ and $a$ fits $e$,
then $\#\lbrace i: a_i\ge k+2\rbrace\le r-n$.

*Proof.* Let $\pi$ witness the fit. The $n$ indices $i$ with $e_{\pi(i)}\le k$ satisfy
$a_i\le k+1$. ∎

---

## 3. The spaces

All spaces are subsets of finite-dimensional real vector spaces with the subspace topology.
There are no quotient topologies; see Appendix A for the comparison.

### 3.1 Simplices, deleted products, deleted joins

* $\Delta_N:=\lbrace x\in\mathbb R^{\mathcal V_N}_{\ge0}:\sum_v x_v=1\rbrace$. Faces correspond to
  nonempty $\sigma\subseteq\mathcal V_N$, and $\dim\sigma=|\sigma|-1$. A point $x$ lies in
  $\operatorname{sk}_k\Delta_N$ iff $|\operatorname{supp}x|\le k+1$, and lies in the relative
  interior of the face $\operatorname{supp}x$.
* **Symmetrized deleted product** [paper, Def. 2.1]. For $e\in\mathbb N^r$,
  $$\Pi^e_N:=\lbrace x\in(\Delta_N)^r:\ \operatorname{supp}x_i\cap\operatorname{supp}x_j=\varnothing\ (i\ne j),\ (|\operatorname{supp}x_i|)_i \text{ fits } e\rbrace .$$
  A point of $\operatorname{sk}_{e_{\sigma(1)}}\times_\Delta\dots\times_\Delta\operatorname{sk}_{e_{\sigma(r)}}$
  is one with $|\operatorname{supp}x_i|\le e_{\sigma(i)}+1$. So this is the paper's
  $\Pi^{e_1,\dots,e_r}_{N,r}$.
* $X_{N,k}:=\Pi^{(k,\dots,k)}_N=(\operatorname{sk}_k\Delta_N)^{\times r}_\Delta$. This is
  $G(\hat 1)$ for $k=k_1$.
* **Deleted join** $(\Delta_N)^{\ast r}_\Delta$:
  $$J_N:=\lbrace z=(z_1,\dots,z_r)\in(\mathbb R^{\mathcal V_N}_{\ge0})^r:\ \textstyle\sum_{i,v}z_{i,v}=1,\ \operatorname{supp}z_i\ \text{pairwise disjoint}\rbrace .$$
  The point $t_1x_1+\dots+t_rx_r$ of the abstract deleted join corresponds to $z_i=t_ix_i$.
  We write $t_i(z):=\sum_v z_{i,v}$.
* **Symmetric multiple chessboard complex** [paper, Def. 2.2]:
  $\Sigma^e_N:=\lbrace z\in J_N:(|\operatorname{supp}z_i|)_i\text{ fits }e\rbrace$.
  This is the paper's $\Sigma^{e_1+1,\dots,e_r+1}_{N+1,r}$.
* All of these sets are $\mathfrak S_r$-invariant: if $\pi$ witnesses a fit for $x$, then
  $\pi\circ\sigma^{-1}$ witnesses one for $\sigma\cdot x$.

**Lemma 3.1 (closed, compact).** On the nonnegative orthant, $|\operatorname{supp}z|\le c$ is a
closed condition. Hence $\Pi^e_N$, $X_{N,k}$, $J_N$ and $\Sigma^e_N$ are compact, and
$\Sigma^e_N$ is closed in $J_N$.

*Proof.* For $z\ge0$: $|\operatorname{supp}z|\le c$ iff $\min_{v\in T}z_v=0$ for every $T$ with
$|T|=c+1$. Each of these is a closed condition. Disjointness of supports of $z,z'\ge0$ is
$z_vz'_v=0$ for all $v$, which is closed. "Fits $e$" is a finite union over $\pi$ of finite
intersections of such conditions. All sets are closed subsets of the compact set
$(\Delta_N)^r$, or of the compact simplex $\lbrace z\ge0,\sum z=1\rbrace$. ∎

### 3.2 The poset $Q$ [paper, Def. 3.2–3.3]

Let $k_1<\dots<k_m$ be the distinct values of $d$, with multiplicities $n_1,\dots,n_m$. Let
$\varphi_0:[r]\to[m]$ be $\varphi_0(i)=j$ iff $d_i=k_j$. On $[m]^{[r]}$ set $\varphi\preceq\psi$
iff $\psi(i)\le\varphi(i)$ for all $i$, with action $\sigma\cdot\varphi:=\varphi\circ\sigma^{-1}$.
Define:

* $P:=\lbrace\varphi:\exists\sigma,\ \sigma\cdot\varphi_0\preceq\varphi\rbrace$;
* $Q:=\lbrace\varphi\in P:\operatorname{im}\varphi\subseteq\lbrace1,2\rbrace\rbrace$ (if $m=1$,
  read $\lbrace1,2\rbrace\cap[m]=\lbrace 1\rbrace$);
* $\hat 1:\equiv 1$, and $Q_{\prec\hat1}:=Q\setminus\lbrace\hat1\rbrace$.

**Lemma 3.2 (structure of $Q$).** The map $\varphi\mapsto S_\varphi:=\varphi^{-1}(2)$ is a
bijection from $Q$ onto $\lbrace S\subseteq[r]:|S|\le s\rbrace$. It is order-reversing
($\varphi\preceq\psi\iff S_\psi\subseteq S_\varphi$), equivariant ($S_{\sigma\cdot\varphi}=
\sigma(S_\varphi)$), and sends $\hat 1$ to $\varnothing$. Hence $Q_{\prec\hat1}$ is
equivariantly anti-isomorphic to $\lbrace S\subseteq[r]:1\le|S|\le s\rbrace$.

*Proof.* Let $\varphi:[r]\to\lbrace1,2\rbrace$. By definition $\sigma\cdot\varphi_0\preceq\varphi$
iff $\varphi(i)\le\varphi_0(\sigma^{-1}(i))$ for all $i$. This is automatic where $\varphi(i)=1$.
Where $\varphi(i)=2$ it means $\sigma^{-1}(i)>n_1$, because $\varphi_0(i')\ge2\iff i'>n_1$.
So $\varphi\in P$ iff some permutation maps $S_\varphi$ injectively into
$\lbrace n_1+1,\dots,r\rbrace$, which holds iff $|S_\varphi|\le r-n_1=s$. The order and
equivariance statements are immediate from the definitions. ∎

**Lemma 3.3 (chains).** A chain in $Q_{\prec\hat1}$ corresponds to
$S_1\subsetneq\dots\subsetneq S_\ell$ with $1\le|S_1|$ and $|S_\ell|\le s$. Hence $\ell\le s$.
If $s\ge1$, a chain with $\ell=s$ exists: take $S_j=\lbrace1,\dots,j\rbrace$.

**Order complex.**
$Y:=|\Delta(Q_{\prec\hat1})|:=\lbrace y\in\mathbb R^{Q_{\prec\hat1}}_{\ge0}:\sum y=1,\ \operatorname{supp}y\text{ is a chain}\rbrace$,
with $(\sigma\cdot y)(\varphi)=y(\sigma^{-1}\cdot\varphi)$. $Y$ is compact by the same argument as
Lemma 3.1: $\operatorname{supp}y$ is a chain iff $y_\varphi y_\psi=0$ for all incomparable
$\varphi,\psi$, a finite intersection of closed conditions. If $s=0$,
then $Y=\varnothing$.

### 3.3 Joins

Let $X\subseteq E_1$ and $Y\subseteq E_2$, and let $\omega_\ell:E_\ell\to\mathbb R$ be linear with
$\omega_1\equiv1$ on $X$ and $\omega_2\equiv1$ on $Y$. Put
$\operatorname{Cone}(X):=\lbrace0\rbrace\cup\lbrace cx:c>0,x\in X\rbrace$ and define

$$X\ast Y:=\lbrace (A,B)\in\operatorname{Cone}(X)\times\operatorname{Cone}(Y):\ \omega_1(A)+\omega_2(B)=1\rbrace .$$

**Lemma 3.4 (join coordinates).** For $(A,B)\in X\ast Y$ let $t:=\omega_2(B)$. Then
$t\in[0,1]$. If $t<1$ then $A=(1-t)x$ for a unique $x\in X$, and if $t=1$ then $A=0$. If $t>0$
then $B=ty$ for a unique $y\in Y$, and if $t=0$ then $B=0$. Conversely, every
$((1-t)x,ty)$ with $t\in[0,1]$ lies in $X\ast Y$, as do $(x,0)$ and $(0,y)$.

*Proof.* Write $A=c x$ with $c\ge0$ ($c=0$ if $A=0$). Then $\omega_1(A)=c$. Similarly
$B=c'y$ with $\omega_2(B)=c'$. Then $c+c'=1$, and $x=A/c$ when $c>0$. ∎

If $\mathfrak S_r$ acts linearly on $E_1,E_2$, preserving $X$, $Y$ and $\omega_\ell$, then $X\ast
Y$ is invariant under the diagonal action. For compact $X,Y$ this space is homeomorphic to the
classical join $X\times Y\times[0,1]/\!\sim$ (Appendix A).

### 3.4 The model of $\operatorname{hocolim}(G)$ and its dimension

**Definition.** $\mathcal H=\mathcal H_{r,N}(d):=X_{N,k_1}\ast Y$. Here
$E_1=(\mathbb R^{\mathcal V_N})^r$ with $\omega_1(A)=\frac1r\sum_{i,v}A_{i,v}$, and
$E_2=\mathbb R^{Q_{\prec\hat 1}}$ with $\omega_2(B)=\sum_\varphi B_\varphi$.

By Appendix A, this is $\mathfrak S_r$-homeomorphic to the paper's model of
$\operatorname{hocolim}G$. The paper notes the same identification $G(\hat1)\ast\Delta(Q_{\prec\hat1})$
in the proof of [paper, Lemma 3.4].

**Cells and dimension.** $X_{N,k}$ is the union of the product cells
$\sigma_1\times\dots\times\sigma_r$, with $\sigma_i$ pairwise disjoint and $|\sigma_i|\le k+1$.
$Y$ is a simplicial complex whose simplices are the chains. The join cells are
$(\sigma_1\times\dots\times\sigma_r)\ast\tau$. Define:

* $\dim X_{N,k}:=\max\sum_i(|\sigma_i|-1)$ over such cells, or $-1$ if there are none;
* $\dim Y:=\max(|\tau|-1)$ over nonempty chains, or $-1$ if there are none;
* $\dim\mathcal H:=\dim X+\dim Y+1$.

**Lemma 3.5 (dimension).** If $N+1\ge r(k_1+1)$, then $\dim\mathcal H=rk_1+s=\sum_i\widehat d_i$.
This holds in particular when $N\ge r(d+2)$, since $k_1\le d$.

*Proof.* Each $|\sigma_i|-1\le k_1$, and $r$ disjoint $(k_1+1)$-sets exist because
$N+1\ge r(k_1+1)$. So $\dim X=rk_1$. By Lemma 3.3, $\dim Y=s-1$, which is $-1$ when $s=0$. So
$\dim\mathcal H=rk_1+s$, and Lemma 2.1 finishes. ∎

---

## 4. Three elementary decompositions

These three lemmas replace "affine on a subdivision" constructions by closed formulas. They are
used repeatedly.

### Lemma 4.1 (superlevel decomposition = barycentric-subdivision coordinates)

Let $E$ be finite and $z\in\mathbb R^E$. For $\varnothing\ne S\subseteq E$ put

$$a_S(z):=\max\big(\lbrace0\rbrace\cup\lbrace z_v:v\notin S\rbrace\big),\qquad b_S(z):=\min_{v\in S}z_v,\qquad \lambda_S(z):=|S|\,(b_S(z)-a_S(z))_+ .$$

Then:

* **(a)** each $\lambda_S$ is continuous on $\mathbb R^E$, and $\lambda_S(cz)=c\lambda_S(z)$ for
  $c\ge0$. For a bijection $\pi$ of $E$, $\lambda_{\pi(S)}(z\circ\pi^{-1})=\lambda_S(z)$.

For $z\ge0$:

* **(b)** if $\lambda_S(z)>0$, then $S=\lbrace v:z_v>c\rbrace$ for every $c\in[a_S,b_S)$, and
  $S\subseteq\operatorname{supp}z$;
* **(c)** $\lbrace S:\lambda_S(z)>0\rbrace$ is a chain under inclusion;
* **(d)** $\sum_{S\ne\varnothing}\lambda_S(z)=\sum_v z_v$;
* **(e)** if $z\ne0$, then $\lambda_{\operatorname{supp}z}(z)>0$.

*Proof.* (a) Finite max/min of continuous functions. All terms scale by $c$; relabeling
permutes the terms.

For $c\ge0$ let $U_c:=\lbrace v:z_v>c\rbrace$.

*Key claim:* for $S\ne\varnothing$ and $c\ge0$, $c\in[a_S,b_S)\iff U_c=S$.
(⇒) If $v\in S$ then $z_v\ge b_S>c$. If $v\notin S$ then $z_v\le a_S\le c$.
(⇐) Every $v\in S$ has $z_v>c$, and $S$ is finite and nonempty, so $b_S>c$. Every $v\notin S$
has $z_v\le c$, and also $0\le c$, so $a_S\le c$.

Note $[a_S,b_S)\subseteq[0,\infty)$, because $a_S\ge0$.

(b) is the key claim. Then $S\subseteq\operatorname{supp} z$ because $b_S>a_S\ge0$.

(c) Pick $c\in[a_S,b_S)$ and $c'\in[a_T,b_T)$. Then $S=U_c$ and $T=U_{c'}$, and superlevel sets
are nested.

(e) For $S=\operatorname{supp}z$: $a_S=0$, and $b_S$ is the least positive value of $z$.

(d) Let $\mu$ be Lebesgue measure and $I_S:=[a_S,b_S)$, so $\mu(I_S)=(b_S-a_S)_+$.
* The $I_S$ ($S\ne\varnothing$) are pairwise disjoint, by the key claim.
* For each $v$: $\bigcup_{S\ni v}I_S=[0,z_v)$. For ⊆: if $c\in I_S$ then $c\ge0$ and
  $v\in S=U_c$, so $c<z_v$. For ⊇: if $c\in[0,z_v)$ then $v\in U_c\ne\varnothing$ and
  $c\in I_{U_c}$.

Hence
$\sum_{S\ne\varnothing}|S|\mu(I_S)=\sum_{S}\sum_{v\in S}\mu(I_S)=\sum_v\sum_{S\ni v}\mu(I_S)
=\sum_v\mu\big(\bigcup_{S\ni v}I_S\big)=\sum_v z_v$. ∎

*Combinatorial alternative for (d), if the measure theory is inconvenient.* Let
$c_1>\dots>c_p>0$ be the distinct positive values and $c_{p+1}:=0$. Then $\lambda_S>0$ iff
$S=U^{(j)}:=\lbrace z\ge c_j\rbrace$ for some $j$, and then $\lambda_S=|U^{(j)}|(c_j-c_{j+1})$.
Summing over $j$ and exchanging the order of summation telescopes to $\sum_v z_v$.

*Interpretation.* $z=\sum_S\lambda_S(z)\cdot\mathbf 1_S/|S|$. So
$(\lambda_S(z))_S$ are the coordinates of $z$ in the barycentric subdivision. They are used in
§8 for the subdivision of the deleted join, and to map into the order complex $Y$.

### Lemma 4.2 (staircase decomposition = coordinates in the staircase triangulation)

Let $I$ be a finite index set and $\mathcal V=\lbrace0,\dots,N\rbrace$. Let
$A=(A_i)_{i\in I}$ with $A_i\in\mathbb R^{\mathcal V}$. Put
$\ell_i(v):=\sum_{u<v}A_{i,u}$ and $u_i(v):=\sum_{u\le v}A_{i,u}$. For $w\in\mathcal V^I$ define

$$\Theta(A)(w):=\Big(\min_{i\in I}u_i(w_i)-\max_{i\in I}\ell_i(w_i)\Big)_+ .$$

Then:

* **(a)** $\Theta$ is continuous, positively homogeneous, and equivariant:
  $\Theta(\pi\cdot A)(\pi\cdot w)=\Theta(A)(w)$, with $\pi$ permuting $I$.

If moreover $A_i\ge0$ and $\sum_vA_{i,v}=T$ for all $i$, then:

* **(b)** $\Theta(A)(w)>0\Rightarrow A_{i,w_i}>0$ for all $i$;
* **(c)** $\lbrace w:\Theta(A)(w)>0\rbrace$ is a chain for the componentwise order on
  $\mathcal V^I$;
* **(d)** $\sum_w\Theta(A)(w)=T$.

*Proof.* (a) is clear. Let $B_i(v):=[\ell_i(v),u_i(v))$.

* For fixed $i$, the $B_i(v)$ are pairwise disjoint, since $v<v'$ implies
  $u_i(v)\le\ell_i(v')$. Their union is $[0,T)$: given $c\in[0,T)$, let $v$ be minimal with
  $u_i(v)>c$, which exists since $u_i(N)=T$. Then $\ell_i(v)\le c$.
* $E_w:=\bigcap_iB_i(w_i)=[\max_i\ell_i(w_i),\min_iu_i(w_i))$, so $\mu(E_w)=\Theta(A)(w)$.
* The $E_w$ are pairwise disjoint (if $w\ne w'$ they differ at some $i$). They cover $[0,T)$:
  for each $c$, choose $w_i$ with $c\in B_i(w_i)$.

This gives (d). For (b): $E_w\ne\varnothing$ implies $B_i(w_i)\ne\varnothing$, which means
$A_{i,w_i}>0$. For (c): take $c\in E_w$ and $c'\in E_{w'}$, with $c\le c'$ after relabeling. If
$w'_i<w_i$ for some $i$, then $u_i(w'_i)\le\ell_i(w_i)\le c\le c'<u_i(w'_i)$, which is absurd.
So $w\le w'$. ∎

*Interpretation.* $c\mapsto(q_i(c))_i$ with $q_i(c)$ the $i$-th quantile is a monotone staircase.
$\Theta(A)$ is the pushforward of Lebesgue measure on $[0,T)$, so it is the barycentric
coordinate vector of $A$ in the staircase triangulation of a product of simplices. We never need
that $\Theta$ is a homeomorphism.

### Lemma 4.3 (order statistic and pushing into a skeleton)

Let $\mathcal V$ be finite, $k\ge0$, and $z\in\mathbb R^{\mathcal V}$. Put

$$\rho_k(z):=\max\Big(\lbrace0\rbrace\cup\big\lbrace\min_{v\in T}z_v:\ T\subseteq\mathcal V,\ |T|=k+2\big\rbrace\Big),\qquad P_k(z)_v:=(z_v-\rho_k(z))_+ .$$

For $z\ge0$:

* **(a)** $\rho_k$ is continuous and $\rho_k\ge0$;
* **(b)** $\rho_k(z)=0\iff|\operatorname{supp}z|\le k+1$;
* **(c)** $\operatorname{supp}P_k(z)\subseteq\operatorname{supp}z$, and
  $|\operatorname{supp}P_k(z)|\le k+1$;
* **(d)** $\sum_vP_k(z)_v\ge\max_vz_v-\rho_k(z)$.

*Proof.*
(b) If $|\operatorname{supp}z|\le k+1$, every $(k+2)$-set contains a zero coordinate. Conversely
a $(k+2)$-subset of the support has positive minimum.
(c) $P_k(z)_v>0$ implies $z_v>\rho_k\ge0$. If $k+2$ coordinates exceeded $\rho_k$, their set
$T$ would have $\min_T z>\rho_k$, contradicting the definition.
(d) Keep only the maximal coordinate's term. ∎

---

## 5. Linear algebra

**Lemma 5.1.** A real vector space is not a finite union of proper subspaces.

*Proof.* Induct on the number $m$ of subspaces $H_1,\dots,H_m$. Pick $u\notin H_1\cup\dots\cup
H_{m-1}$ and $w\notin H_m$. For $j<m$ at most one $s\in\mathbb R$ has $u+sw\in H_j$: two values
would give $w\in H_j$, and then $u\in H_j$. For $j=m$ at most one $s$ works for the same reason,
with $w\notin H_m$. So some $s$ gives $u+sw\notin\bigcup_jH_j$. Alternatively, proper subspaces
have Haar measure zero. ∎

**Lemma 5.2.** Let $L\subseteq V$ be a subspace and $(v_u)_{u\in c'}$ linearly independent modulo
$L$, i.e. its image in $V/L$ is linearly independent. If $w\notin L+\operatorname{span}(v_u)$,
then $(v_u)_{u\in c'}$ together with $w$ is linearly independent modulo $L$. ∎

**Lemma 5.3 (equivariant general position).** Let a finite group $\Gamma$ act linearly on
$V$, with $\dim V=n$, and freely on a finite set $U$. Let $\mathcal C$ be a finite family of pairs
$(c,L)$, where $c\subseteq U$ meets every $\Gamma$-orbit in at most one point, $L\le V$, and
$|c|+\dim L\le n$. Then there is an equivariant $f:U\to V$ such that for every $(c,L)\in\mathcal
C$, the family $(f(u))_{u\in c}$ is linearly independent modulo $L$.

*Proof.* Let $O_1,\dots,O_q$ be the orbits, with representatives $u_j\in O_j$. By freeness,
every choice of $f(u_1),\dots,f(u_q)$ extends uniquely to an equivariant $f$ via
$f(\gamma u_j)=\gamma f(u_j)$.

We choose the values inductively. Let $(P_j)$ say: for every $(c,L)\in\mathcal C$, the family
$f(c\cap O_{\le j})$ is independent modulo $L$, where $O_{\le j}:=O_1\cup\dots\cup O_j$. This
depends only on $f(u_1),\dots,f(u_j)$. $(P_0)$ is trivial.

(Correction found during formalization: an earlier version required this only for $c\subseteq
O_{\le j}$. The step below applies $(P_j)$ to $c'$, which need not belong to $\mathcal C$, since
$\mathcal C$ is not closed under subsets. The strengthened $(P_j)$ fixes this.)

Given $(P_j)$, consider the pairs $(c,L)$ with $c\cap O_{j+1}\ne\varnothing$. Then
$c\cap O_{j+1}=\lbrace\gamma_cu_{j+1}\rbrace$ is a single point. Put
$c':=(c\cap O_{\le j})$ and
$H_{c,L}:=\gamma_c^{-1}\big(L+\operatorname{span}f(c')\big)$. Then
$\dim H_{c,L}\le\dim L+|c|-1\le n-1$, so $H_{c,L}$ is proper. By Lemma 5.1, choose
$f(u_{j+1})\notin\bigcup H_{c,L}$. Then $\gamma_cf(u_{j+1})\notin L+\operatorname{span}f(c')$,
and $f(c')$ is independent modulo $L$ by $(P_j)$. Lemma 5.2 gives independence of
$f(c\cap O_{\le j+1})$ modulo $L$. Pairs with $c\cap O_{j+1}=\varnothing$ are unchanged. This
gives $(P_{j+1})$. ∎

---

## 6. "Only if", Case A: $\sum\widehat d_i<(r-1)d$

Throughout this section $k:=k_1$, $n:=(r-1)d=\dim W_r^{\oplus d}$, and
$rk+s\le n-1$.

**Definition 6.1 (staircase complex).** Let $U:=\mathcal V_N^{\,r}$, with the componentwise partial
order and the action of 1.2. For finite $c\subseteq U$ write $c_i:=\lbrace w_i:w\in c\rbrace$.
A nonempty $c$ is a **face** if:
1. $c$ is a chain;
2. $c_1,\dots,c_r$ are pairwise disjoint;
3. $|c_i|\le k+1$ for all $i$.

Let $\mathcal K$ be the set of faces and $U_0:=\lbrace w\in U:w_i\text{ pairwise distinct}\rbrace$.
The realization is
$|\mathcal K|:=\lbrace p\in\mathbb R^{U}_{\ge0}:\sum p=1,\ \operatorname{supp}p\in\mathcal K\rbrace$.

**Lemma 6.2 (properties of $\mathcal K$).**
* **(a)** $\mathcal K$ is closed under nonempty subsets, is $\mathfrak S_r$-invariant, and
  contains $\lbrace w\rbrace$ for every $w\in U_0$.
* **(b)** Every face lies in $U_0$.
* **(c)** $\mathfrak S_r$ acts freely on $U_0$.
* **(d)** A face contains at most one point of each orbit.
* **(e)** $|c|\le1+\sum_i(|c_i|-1)\le rk+1$.
* **(f)** If $\pi\cdot c=c$ for a face $c$, then $\pi=1$.

*Proof.*
(a) Subsets of chains are chains, and projections shrink. A singleton $\lbrace w\rbrace$ with
$w\in U_0$ has projections $\lbrace w_i\rbrace$, which are pairwise disjoint. For invariance,
$(\pi\cdot c)_i=c_{\pi^{-1}(i)}$, and the action preserves the componentwise order.
(b) $w\in c$ has $w_i\in c_i$, and the $c_i$ are pairwise disjoint.
(c) $\pi\cdot w=w$ means $w_{\pi^{-1}(i)}=w_i$, so $\pi=1$ by distinctness.
(d) $\sum_iw_i$ is invariant. Two distinct comparable tuples have different sums.
(e) Let $\operatorname{rk}(w):=\sum_i\#\lbrace a\in c_i:a<w_i\rbrace$. For $w<w'$ in $c$, each
summand weakly increases. Some $i$ has $w_i<w'_i$, and then $w_i$ is counted for $w'$ but not for
$w$. So $\operatorname{rk}$ is strictly increasing along the chain, with values in
$[0,\sum_i(|c_i|-1)]$.
(f) Take $w\in c$. Then $\pi w\in c$ is in the same orbit, so $\pi w=w$ by (d), and $\pi=1$ by
(c). ∎

**Lemma 6.3 (staircase coordinates on $X$).** For $x\in X_{N,k}$, the vector
$\theta(x):=\Theta(x)$ (Lemma 4.2 with $I=[r]$, $T=1$) lies in $|\mathcal K|$. The map $\Theta$ is
continuous, equivariant and positively homogeneous on all of $(\mathbb R^{\mathcal V_N})^r$.

*Proof.* By 4.2(d), $\theta(x)$ is a probability vector. By 4.2(c), its support $c$ is a chain.
By 4.2(b), $c_i\subseteq\operatorname{supp}x_i$, so the $c_i$ are pairwise disjoint and
$|c_i|\le k+1$. ∎

**Lemma 6.4 (vertex values on $Y$).** For $\varphi\in Q_{\prec\hat1}$ put
$g(\varphi):=\mathrm{pr}(\mathbf 1_{S_\varphi})\in W_r$ and $\hat g(\varphi):=\iota_1g(\varphi)$.
Then:
* **(a)** $g(\sigma\cdot\varphi)=\sigma g(\varphi)$;
* **(b)** for every nonempty chain $\tau$ and every $\beta\ge0$ on $\tau$ with $\sum\beta=1$,
  $\sum_{\varphi\in\tau}\beta_\varphi g(\varphi)\ne0$.

(This $g$ is the paper's map $\varphi\mapsto(\varphi(1),\dots,\varphi(r))$ followed by $\mathrm{pr}$,
since $\varphi=\mathbf 1+\mathbf 1_{S_\varphi}$.)

*Proof.*
(a) By Lemma 3.2.
(b) Let $S_{\min}\subseteq S_{\max}$ be the smallest and largest sets of the chain. Then
$v:=\sum\beta_\varphi\mathbf 1_{S_\varphi}$ has $v_i=1$ for $i\in S_{\min}\ne\varnothing$, and
$v_i=0$ for $i\notin S_{\max}$. Such $i$ exists because $|S_{\max}|\le s\le r-1$. So $v\notin D_r$,
and $\mathrm{pr}(v)\ne0$. ∎

**Proposition 6.5 (Case A).** If $\sum_i\widehat d_i<(r-1)d$, there is an $\mathfrak S_r$-map
$\mathcal H\to W_r^{\oplus d}\setminus\lbrace0\rbrace$. Here $N$ is arbitrary and $r\ge2$.

*Proof.*
1. *Generic vertex values.* Let $\mathcal C:=\lbrace(c,L_\tau)\rbrace$, where $c\in\mathcal K$,
   $\tau$ ranges over chains of $Q_{\prec\hat1}$ (including $\tau=\varnothing$), and
   $L_\tau:=\operatorname{span}\lbrace\hat g(\varphi):\varphi\in\tau\rbrace$. The hypotheses of
   Lemma 5.3 hold for $\Gamma=\mathfrak S_r$ acting on $U_0$ and $V=W_r^{\oplus d}$:
   * the action is free (6.2c);
   * each $c$ meets each orbit at most once (6.2d);
   * $|c|+\dim L_\tau\le(rk+1)+s\le n$, by 6.2(e), Lemma 3.3, and $rk+s\le n-1$.

   Lemma 5.3 gives an equivariant $f:U_0\to W_r^{\oplus d}$ with $f(c)$ independent modulo
   $L_\tau$ for all pairs. Extend $f$ by $0$ on $U\setminus U_0$; it stays equivariant because
   $U_0$ is invariant.
2. *The map.* On the ambient space define
   $$F(A,B):=\sum_{w\in U}\Theta(A)(w)\,f(w)+\sum_{\varphi}B_\varphi\,\hat g(\varphi).$$
   It is continuous, and equivariant by 4.2(a) and 6.4(a), reindexing the sums.
3. *No zeros on $\mathcal H$.* Let $(A,B)\in\mathcal H$ and $t=\omega_2(B)$, as in Lemma 3.4.
   * If $t<1$, then $A=(1-t)x$, and $\Theta(A)=(1-t)\theta(x)$ is supported on a face $c$
     (Lemma 6.3). If $t=1$, then $c=\varnothing$.
   * If $t>0$, then $B=ty$ with $\tau:=\operatorname{supp}y$ a chain. If $t=0$, then
     $\tau=\varnothing$.

   So $F(A,B)=\sum_{w\in c}\alpha_wf(w)+\sum_{\varphi\in\tau}\beta_\varphi\hat g(\varphi)$, with
   $\alpha,\beta\ge0$ and $\sum\alpha+\sum\beta=1$. Suppose $F(A,B)=0$. Then
   $\sum\alpha_wf(w)\in L_\tau$, and independence modulo $L_\tau$ forces $\alpha=0$. Hence
   $t=1$, $\beta=y$, and $0=\sum y_\varphi\hat g(\varphi)=\iota_1\big(\sum y_\varphi g(\varphi)\big)$.
   This contradicts 6.4(b), since $\iota_1$ is injective. ∎

---

## 7. "Only if", Case B: $r$ not a prime power

### 7.0 The input (AKS)

> **(AKS$_r$)** If $r$ is not a prime power, the following holds. Let $U$ be a finite set with an
> $\mathfrak S_r$-action. Let $\mathcal K$ be an $\mathfrak S_r$-invariant abstract simplicial
> complex on $U$ (nonempty faces, closed under nonempty subsets) such that $\pi\cdot c=c$ for a
> face $c$ implies $\pi=1$. Then there is an $\mathfrak S_r$-map
> $|\mathcal K|\to(\mathbb R^2)^r\setminus D_r(\mathbb R^2)$.

This is [AKS, Thm. 2.2]. In that paper a "complex" is a collection of closed faces of a simplex,
i.e. a finite simplicial complex. The condition on faces is exactly freeness of the induced
action on $|\mathcal K|$: a point fixed by $\pi$ has a support $c$ with $\pi c=c$. Composing with
$\mathrm{pr}_2$ gives an $\mathfrak S_r$-map $|\mathcal K|\to W_r^{\oplus2}\setminus0$.

**Proposition 7.1 (Case B).** If $r$ is not a prime power, $d\ge3$, and (AKS$_r$) holds, then
there is an $\mathfrak S_r$-map $\mathcal H\to W_r^{\oplus d}\setminus0$. Here $N$ is
arbitrary.

*Proof.*
1. $\mathcal K$ (Def. 6.1, $k=k_1$, vertex set $U_0$) satisfies the hypotheses of (AKS) by
   Lemma 6.2(a,f). This gives an $\mathfrak S_r$-map $a:|\mathcal K|\to W_r^{\oplus2}\setminus0$.
   $|\mathcal K|$ is compact, so $M:=\max\lVert a\rVert<\infty$.
2. Let $\iota_{23}:W_r^{\oplus2}\to W_r^{\oplus d}$ use coordinates $2,3$, which needs $d\ge3$,
   and let $\iota_1$ be as before. Define
   $$F(A,B):=\iota_{23}\big(h(A)\big)+\iota_1\Big(\sum_\varphi B_\varphi g(\varphi)\Big),\qquad h(A):=\begin{cases}\omega_1(A)\,a\big(\Theta(A)/\omega_1(A)\big)&\omega_1(A)>0\\0&\omega_1(A)=0.\end{cases}$$
   On $\mathcal H$, if $\omega_1(A)>0$ then $\Theta(A)/\omega_1(A)=\theta(x)\in|\mathcal K|$ by
   homogeneity and Lemma 6.3.
3. *Continuity of $h$ on $\mathcal H$.* On $\lbrace\omega_1>0\rbrace$, $h$ is a composition of
   continuous maps. At a point with $\omega_1(A_0)=0$ we have $h(A_0)=0$ and
   $\lVert h(A)\rVert\le M\omega_1(A)\to0$.
4. *Equivariance* is clear.
5. *No zeros.* The two summands lie in complementary subspaces. If $\omega_1(A)>0$, the first
   summand is nonzero. Otherwise $t=1$ and $B=y\in Y$, so the second summand is nonzero by
   6.4(b). ∎

---

## 8. "If": the obstruction

### 8.0 Setup and the input (OZ)

> **(OZ$_{r,D}$)** If $r$ is a prime power, there is no $\mathfrak S_r$-map
> $J_{(r-1)(D+1)}\to W_r^{\oplus(D+1)}\setminus\lbrace0\rbrace$.

By Lemma 1.2 this is the nonexistence of $\mathfrak S_r$-maps
$(\Delta_{(r-1)(D+1)})^{\ast r}_\Delta\to S(W_r^{\oplus(D+1)})$, which is [paper ref. 32, Thm. 4.2]
as cited in the paper's proof of Theorem 8.1. It follows from Volovikov's theorem: $J_N$ is
$(N-1)$-connected, and the elementary abelian $p$-subgroup acts without fixed points on the
$(N-1)$-dimensional sphere. The Blagojević–Ziegler survey (arXiv:1605.07321) proves the join form
for primes and the deleted-product form for prime powers. For $r=2$ it is Borsuk–Ulam
(Appendix B). For prime $r$ it is proved in Appendix C. We use it with $D=d+1$.

Assume from now on:
* $\sum_i\widehat d_i\ge(r-1)d$;
* $d'$ is the tuple of Lemma 2.2 with $T=(r-1)d$: $t:=r-\rho\in[1,r]$ entries equal $k:=q$, and
  $r-t$ entries equal $k+1$;
* $\sum d'_i=r(k+1)-t=(r-1)d$;
* $N':=(r-1)(d+2)$, so $N'+1=r(k+3)-t-1$, and $N'\le N$.

### Proposition 8.1 (explicit map into $\mathcal H$)

There is an $\mathfrak S_r$-map $\Psi:\Pi^{d'}_{N'}\to\mathcal H_{r,N}(d)$.

*Construction.* Let $x\in\Pi^{d'}_{N'}$, and let $\tilde x\in(\Delta_N)^r$ be its zero-padding
(vertices $0,\dots,N'$). Put:

* $\rho_i:=\rho_{k_1}(\tilde x_i)$ (Lemma 4.3), $R:=\sum_i\rho_i$, and $\varepsilon:=\frac1{2(N+1)}$;
* $D_i:=\sum_vP_{k_1}(\tilde x_i)_v$;
* $A_{i}:=\big(1-R/\varepsilon\big)_+\cdot P_{k_1}(\tilde x_i)\,/\max(D_i,\varepsilon)$;
* $B_\varphi:=\lambda_{S_\varphi}(\rho)/\max(R,\varepsilon)$ for $\varphi\in Q_{\prec\hat1}$, with
  $\lambda$ from Lemma 4.1 on $E=[r]$.

Set $\Psi(x):=(A,B)$.

*Proof.*
* **Continuity.** Every ingredient is continuous, by Lemmas 4.1 and 4.3. The denominators are
  $\ge\varepsilon>0$.
* **Equivariance.** $\rho(\pi\cdot x)=\pi\cdot\rho(x)$, and $R$ is invariant. $P_{k_1}$ acts
  blockwise. Also $\lambda_{\pi S}(\pi\cdot\rho)=\lambda_S(\rho)$ (4.1a) and
  $S_{\pi\cdot\varphi}=\pi(S_\varphi)$ (Lemma 3.2).
* **$\Psi(x)\in\mathcal H$.** Let $t:=\min(1,R/\varepsilon)$, so $(1-R/\varepsilon)_+=1-t$.
  * *$B$-part.* $|\operatorname{supp}\tilde x_i|$ fits $d'$, and $d'_i\le k_1$ for $i\le n_1$
    (Lemma 2.2). By Lemma 2.4 (with $n=n_1$, $k=k_1$),
    $\operatorname{supp}\rho=\lbrace i:|\operatorname{supp}x_i|\ge k_1+2\rbrace$
    (Lemma 4.3b) has at most $s$ elements. By 4.1(b), $\lambda_S(\rho)>0$ implies
    $\varnothing\ne S\subseteq\operatorname{supp}\rho$, so $|S|\le s$ and $S=S_\varphi$ for a
    unique $\varphi$ (Lemma 3.2). Hence by 4.1(d),
    $\sum_\varphi\lambda_{S_\varphi}(\rho)=\sum_{S\ne\varnothing}\lambda_S(\rho)=R$. By 4.1(c)
    the support is a chain. So $\omega_2(B)=R/\max(R,\varepsilon)=t$. If $t>0$, then $B=t\cdot
    y$ with $y:=\lambda(\rho)/R\in Y$. If $t=0$, then $B=0$.
  * *$A$-part.* If $t<1$, then $R<\varepsilon$, so every $\rho_i<\varepsilon$. By 4.3(d),
    $D_i\ge\max_v\tilde x_{i,v}-\rho_i>\frac1{N'+1}-\varepsilon\ge2\varepsilon-\varepsilon=\varepsilon$,
    using $\max_v\tilde x_{i,v}\ge\frac1{N'+1}$ and $N'\le N$. Hence
    $A=(1-t)x'$ with $x'_i:=P_{k_1}(\tilde x_i)/D_i$. Each $x'_i\in\Delta_N$; the supports
    satisfy $\operatorname{supp}x'_i\subseteq\operatorname{supp}x_i$ (so they are pairwise
    disjoint) and $|\operatorname{supp}x'_i|\le k_1+1$ (4.3c). So $x'\in X_{N,k_1}$ and
    $\omega_1(A)=1-t$. If $t=1$, then $A=0$.
  * By Lemma 3.4, $(A,B)\in\mathcal H$. ∎

### Proposition 8.2 (deleted-join lift; [paper, Lemma 2.3])

Let $e\in\mathbb N^r$, $M\ge0$, and let $g:\Pi^e_M\to W_r^{\oplus d}\setminus0$ be an
$\mathfrak S_r$-map. Then there is an $\mathfrak S_r$-map
$L:\Sigma^e_M\to W_r^{\oplus(d+1)}\setminus0$.

*Proof.* For $z\in J_M$ let $t_i=t_i(z)$ and $\mathcal T(z):=\prod_it_i$. Define
$$L(z):=\big(\mathrm{pr}(t),\ G(z)\big)\in W_r\times W_r^{\oplus d}\cong W_r^{\oplus(d+1)},\qquad G(z):=\begin{cases}\mathcal T(z)\,g\big((z_i/t_i)_i\big)&\mathcal T(z)>0\\0&\text{else}.\end{cases}$$

* **Well-defined.** For $z\in\Sigma^e_M$ with $\mathcal T(z)>0$, the tuple
  $(z_i/t_i)_i\in(\Delta_M)^r$ has the same supports as $z$, so it lies in $\Pi^e_M$.
* **Continuity.** On $\lbrace\mathcal T>0\rbrace$ this is clear. $\Pi^e_M$ is compact
  (Lemma 3.1), so $C:=\max\lVert g\rVert<\infty$. At $z_0$ with $\mathcal T(z_0)=0$:
  $\lVert G(z)\rVert\le C\,\mathcal T(z)\to0$.
* **Equivariance.** $t(\pi z)=\pi t(z)$, $\mathcal T$ is invariant, and $g$ is equivariant.
* **No zeros.** $\mathrm{pr}(t)=0$ iff $t=\frac1r\mathbf 1$, because $\sum t_i=1$. Then
  $\mathcal T=r^{-r}>0$ and $G(z)=r^{-r}g(\dots)\ne0$. ∎

### Proposition 8.3 (constraint map; [paper, Lemma 8.2])

There is an $\mathfrak S_r$-map $\Phi:J_{N'}\to W_r$ such that $\Phi(z)=0$ implies
$z\in\Sigma^{d'}_{N'}$.

*Setup.* Let $E:=[r]\times\mathcal V_{N'}$, with $\mathfrak S_r$ acting on the first factor. For
$S\subseteq E$ the *columns* are $S_i:=\lbrace v:(i,v)\in S\rbrace$. $S$ is a **join face** if it
is nonempty and its columns are pairwise disjoint. Then $|S|=\sum_i|S_i|\le N'+1$ (F3). A join
face is a **$\Sigma$-face** if $(|S_i|)_i$ fits $d'$. For a join face $S$ put:

* $I(S):=\lbrace i:|S_i|\le k+1\rbrace$ and $J(S):=\lbrace i:|S_i|=k+2\rbrace$;
* $j(S)\in J(S)$ (when $J(S)\ne\varnothing$): the index whose column contains
  $\min\bigcup_{i\in J(S)}S_i$. It is unique by disjointness.

Define $\Psi_0(S)\in\mathbb R^r$ by:

$$\Psi_0(S):=\begin{cases}0 & S\text{ not a join face, or a }\Sigma\text{-face}\\ \sum_{i\in I(S)}e_i & \text{otherwise, if } I(S)\ne\varnothing\\ e_{j(S)} & \text{otherwise, if } I(S)=\varnothing\ne J(S)\\ 0&\text{otherwise.}\end{cases}$$

For $z\in J_{N'}$ let $\hat z:E\to\mathbb R_{\ge0}$, $\hat z(i,v)=z_{i,v}$. Then
$\operatorname{supp}\hat z$ is a join face and $\sum\hat z=1$. Set

$$\Psi(z):=\sum_{\varnothing\ne S\subseteq E}\lambda_S(\hat z)\,\Psi_0(S)\in\mathbb R^r,\qquad \Phi:=\mathrm{pr}\circ\Psi .$$

*Facts.*
* **(F1)** $\Psi_0(\pi S)=\pi\Psi_0(S)$: the vertex labels in $\mathcal V_{N'}$ are fixed by
  $\pi$, so $I,J,j$ transform correctly. Being a join face or a $\Sigma$-face is invariant.
* **(F2)** For join faces $S\subseteq S'$: $I(S)\supseteq I(S')$, and subsets of
  $\Sigma$-faces are $\Sigma$-faces (fitting is monotone).
* **(F4)** If $S$ is a join face but not a $\Sigma$-face, then $\Psi_0(S)\ne0$, with nonnegative
  entries. Indeed, if $I(S)=J(S)=\varnothing$, then all $|S_i|\ge k+3$, and
  $|S|\ge r(k+3)>N'+1$, contradicting (F3).
* **(F5)** $\Psi_0(S)_\ell=0$ whenever $\ell\notin I(S)\cup J(S)$.

*Proof of the proposition.*
* **Continuity and equivariance.** Continuity follows from 4.1(a). Equivariance follows from
  4.1(a), (F1), and reindexing $S\mapsto\pi S$.

* **Main claim:** $\Phi(z)=0$ implies $z\in\Sigma^{d'}_{N'}$. Let $\mathcal C:=\lbrace
  S:\lambda_S(\hat z)>0\rbrace$. This is a chain (4.1c) of subsets of $\operatorname{supp}\hat
  z$ (4.1b), hence of join faces, and it contains $\operatorname{supp}\hat z$ (4.1e).
  Suppose $z\notin\Sigma^{d'}_{N'}$, i.e. $\operatorname{supp}\hat z$ is not a $\Sigma$-face.
  Let $\mathcal C'\subseteq\mathcal C$ be the members that are not $\Sigma$-faces. By (F2),
  $\mathcal C'$ is an up-set of the chain, and it contains $\operatorname{supp}\hat z$. Write
  $\mathcal C'=\lbrace S^{(1)}\subsetneq\dots\subsetneq S^{(m)}\rbrace$ with weights
  $\lambda_a>0$. Then $\Psi(z)=\sum_a\lambda_a\Psi_0(S^{(a)})$. This vector has nonnegative
  entries and is nonzero (F4). Since $\mathrm{pr}(\Psi(z))=0$, we get $\Psi(z)=c\mathbf 1$ with
  $c>0$: every coordinate is positive.

  1. *$I(S^{(1)})\sqcup J(S^{(1)})=[r]$.* If $\ell$ is in neither, then $|S^{(1)}_\ell|\ge k+3$,
     hence $|S^{(a)}_\ell|\ge k+3$ for all $a$, so $\ell\notin I(S^{(a)})\cup J(S^{(a)})$. By
     (F5), $\Psi(z)_\ell=0$, a contradiction.
  2. Consequently all $|S^{(1)}_i|\le k+2$. Since $S^{(1)}$ is not a $\Sigma$-face, Lemma 2.3
     gives $|J(S^{(1)})|\ge r-t+1$, i.e. $|I(S^{(1)})|\le t-1$.
  3. *$I(S^{(m)})=\varnothing$.* Otherwise every $I(S^{(a)})\supseteq I(S^{(m)})\ne\varnothing$,
     so every $\Psi_0(S^{(a)})\in\operatorname{span}\lbrace e_i:i\in I(S^{(1)})\rbrace$. Positivity
     of all coordinates forces $I(S^{(1)})=[r]$. But then $J(S^{(1)})=\varnothing$, and
     $S^{(1)}$ would be a $\Sigma$-face by Lemma 2.3.
  4. Let $p:=\min\lbrace a:I(S^{(a)})=\varnothing\rbrace$. For $a<p$,
     $\Psi_0(S^{(a)})\in\operatorname{span}\lbrace e_i:i\in I(S^{(1)})\rbrace$. For $a\ge p$,
     $\Psi_0(S^{(a)})=e_{j(a)}$ with $j(a)\in J(S^{(a)})$. Here $J(S^{(a)})\ne\varnothing$ by
     the argument of (F4). Every $\ell\notin I(S^{(1)})$ has
     $\Psi(z)_\ell>0$, so $\ell\in\lbrace j(p),\dots,j(m)\rbrace$. Hence
     $m-p+1\ge r-|I(S^{(1)})|\ge r-t+1$.
  5. $I(S^{(p)})=\varnothing$ gives $|S^{(p)}_i|\ge k+2$ for all $i$, so $|S^{(p)}|\ge r(k+2)$.
     The chain is strict, so
     $|S^{(m)}|\ge|S^{(p)}|+(m-p)\ge r(k+2)+r-t=r(k+3)-t>N'+1$. This contradicts (F3). ∎

### Lemma 8.4 (equivariant extension)

Let $L:\Sigma^{d'}_{N'}\to W_r^{\oplus(d+1)}$ be an $\mathfrak S_r$-map. Then there is an
$\mathfrak S_r$-map $\bar E:J_{N'}\to W_r^{\oplus(d+1)}$ with $\bar E|_{\Sigma}=L$.

*Proof.* $\Sigma^{d'}_{N'}$ is closed in the metric space $J_{N'}$ (Lemma 3.1). Apply Tietze
coordinatewise to extend $L$ into $(\mathbb R^{d+1})^r$. Compose with $\mathrm{pr}_{d+1}$, which is
the identity on $W$, and average (Lemma 1.3). ∎

### Proposition 8.5 ("if" direction)

Let $r$ be a prime power, $\sum\widehat d_i\ge(r-1)d$, $N\ge(r-1)(d+2)$, and assume
(OZ$_{r,d+1}$). Then there is no $\mathfrak S_r$-map $\mathcal H\to W_r^{\oplus d}\setminus0$.

*Proof.* Suppose $F$ is one. Then:
1. $g:=F\circ\Psi:\Pi^{d'}_{N'}\to W_r^{\oplus d}\setminus0$ (Prop. 8.1).
2. Prop. 8.2 gives $L:\Sigma^{d'}_{N'}\to W_r^{\oplus(d+1)}\setminus0$.
3. Lemma 8.4 extends $L$ to $\bar E$ on $J_{N'}$.
4. Prop. 8.3 gives $\Phi$.
5. $H(z):=(\bar E(z),\Phi(z))\in W_r^{\oplus(d+1)}\times W_r\cong W_r^{\oplus(d+2)}$ is an
   $\mathfrak S_r$-map.
6. If $H(z)=0$, then $\Phi(z)=0$, so $z\in\Sigma^{d'}_{N'}$ and $\bar E(z)=L(z)\ne0$. So $H$ has
   no zeros.
7. Since $N'=(r-1)((d+1)+1)$, this contradicts (OZ$_{r,d+1}$). ∎

---

## 9. Assembly

**Theorem 9.1 (Theorem 1.3, formal reading).** Let $r\ge2$, $d\ge3$, $0\le d_1\le\dots\le
d_r\le d$, and $N\ge r(d+2)$. Assume (OZ$_{r,d+1}$) and (AKS$_r$). Then there is no
$\mathfrak S_r$-map $\mathcal H_{r,N}(d)\to S(W_r^{\oplus d})$ if and only if
$\dim\mathcal H_{r,N}(d)\ge(r-1)d$ and $r$ is a prime power.

*Proof.* By Lemma 3.5, $\dim\mathcal H=\sum\widehat d_i$. By Lemma 1.2, replace the sphere by
$W\setminus0$.
* (⇐) Prop. 8.5, using $N\ge r(d+2)\ge(r-1)(d+2)$.
* (⇒) Contrapositive. If $\sum\widehat d_i<(r-1)d$, use Prop. 6.5. Otherwise $r$ is not a
  prime power, so use Prop. 7.1. ∎

**Corollary 9.2 ($r=2$, unconditional).** For $r=2$ the conclusion holds with no hypotheses
beyond $d\ge3$, $0\le d_1\le d_2\le d$, $N\ge2(d+2)$. (OZ$_{2,d+1}$) holds by Appendix B, and
(AKS$_2$) is vacuous.

**Corollary 9.3 ($r=p$ prime, unconditional).** For every prime $r$ the conclusion holds with no
hypotheses beyond those of the theorem. (OZ$_{p,d+1}$) holds by Appendix C, and (AKS$_p$) is
vacuous. Corollary 9.2 is the case $p=2$.

**Bonus (cheap): [paper, Theorem 8.1] modulo (OZ).** Let $r$ be a prime power, $d'$ balanced with
$\sum d'_i=(r-1)d$, and $f:\Delta_{(r-1)(d+2)}\to\mathbb R^d$ continuous. Then some $r$ points in
pairwise disjoint faces of dimensions $\le d'_i$ have a common image.

*Proof.* Otherwise $z\mapsto(t_i,t_if(z_i/t_i))_i$, projected to $W_r^{\oplus(d+1)}$, is an
$\mathfrak S_r$-map $\Sigma^{d'}_{N'}\to W_r^{\oplus(d+1)}\setminus0$. Continuity is as in Prop.
8.2. Continue as in Prop. 8.5, steps 3–7.

---

## Appendix A. The Bousfield–Kan model (fidelity of D1)

For a finite poset $(R,\preceq)$, a **diagram** $D$ assigns a space $D(\varphi)$ to each $\varphi$,
and a map $D_{\psi\varphi}:D(\psi)\to D(\varphi)$ to each $\psi\succeq\varphi$, with
$D_{\varphi\varphi}=\mathrm{id}$ and $D_{\varphi\chi}D_{\psi\varphi}=D_{\psi\chi}$. Arrows point
downward, as in [paper, §3]. The paper's model, which agrees with Bousfield–Kan for posets, is

$$\operatorname{hocolim}D:=\Big(\bigsqcup_\varphi D(\varphi)\times|\Delta(R_{\preceq\varphi})|\Big)\Big/\!\sim,\qquad (x,y)\sim(D_{\psi\varphi}x,\,y)\ \text{ for } x\in D(\psi),\ y\in|\Delta(R_{\preceq\varphi})|\subseteq|\Delta(R_{\preceq\psi})|.$$

For $G$ on $Q$: $G(\hat1)=X:=X_{N,k_1}$, $G(\varphi)=\mathrm{pt}$ otherwise, and the non-identity
maps are constant.

**Proposition A.1.** The map $\varepsilon$ on the disjoint union, given by
* on the $\hat 1$-summand: $(x,p)\mapsto\big(p(\hat1)\,x,\ p|_{Q_{\prec\hat1}}\big)$,
* on the $\varphi$-summand ($\varphi\prec\hat1$): $(\mathrm{pt},p)\mapsto(0,p)$,

induces an $\mathfrak S_r$-homeomorphism $\operatorname{hocolim}G\to X\ast Y$.

*Proof.*
* **Lands in $X\ast Y$.** $\omega_1(p(\hat1)x)=p(\hat1)$ and
  $\omega_2(p|)=1-p(\hat1)$. The restriction $p|$ is a nonnegative multiple of a point of $Y$,
  because its support is a chain in $Q_{\prec\hat1}$.
* **Respects $\sim$.** The only nontrivial generator is $\psi=\hat1\succ\varphi$, for
  $y\in|\Delta(Q_{\preceq\varphi})|$. Then $y(\hat1)=0$, so
  $\varepsilon(x,y)=(0,y)=\varepsilon(\mathrm{pt},y)$.
* **Surjective.** Use Lemma 3.4. If $t<1$, take $(x,(1-t)\delta_{\hat1}+B)$; its support is a
  chain because $\hat1$ is the maximum. If $t=1$, take $(\mathrm{pt}_\varphi,y)$ with
  $\varphi=\max\operatorname{supp}y$.
* **Injective on classes.** Every class has a normal form:
  * (N1) $(x,p)$ on the $\hat1$-summand with $p(\hat1)>0$;
  * (N2) $(\mathrm{pt}_\varphi,p)$ with $\varphi=\max\operatorname{supp}p\prec\hat1$.

  A point $(x,p)$ with $p(\hat1)=0$ is equivalent to its (N2) form, and so is
  $(\mathrm{pt}_\psi,p)$ for $\psi\succeq\max\operatorname{supp}p$. $\varepsilon$ is injective
  on (N1), since $p(\hat1)=\omega_1$, $x=A/\omega_1$, and $p|=B$. It is injective on (N2). The
  two images are disjoint ($\omega_1>0$ versus $\omega_1=0$).
* **Homeomorphism.** The disjoint union is compact and $X\ast Y$ is Hausdorff. So the induced
  continuous bijection from the compact quotient is a homeomorphism.
* **Equivariance.** $\sigma$ maps the $\varphi$-summand to the $\sigma\varphi$-summand by
  $(x,p)\mapsto(\sigma x,\sigma p)$, and $\varepsilon$ commutes with this. ∎

The same compact-to-Hausdorff argument identifies $X\ast Y$ with the classical join
$X\times Y\times[0,1]/\!\sim$.

## Appendix B. (OZ) for $r=2$ from Borsuk–Ulam

Let $D\ge1$ and $M:=D+1$. Suppose $H:J_M\to W_2^{\oplus(D+1)}\setminus0$ is an $\mathfrak S_2$-map.

* $W_2^{\oplus(D+1)}=\lbrace(a,-a)\rbrace\cong\mathbb R^{D+1}$, and the swap acts by $-1$.
* For $z\in J_M$, $\kappa(z):=z_1-z_2\in\mathbb R^{M+1}$ has $\lVert\kappa(z)\rVert_1=1$ (the
  supports are disjoint) and $\kappa(\mathrm{swap}\,z)=-\kappa(z)$.
* Inverse: for $y\ne0$, $\beta(y):=(y^+,y^-)/\lVert y\rVert_1\in J_M$, and
  $\beta(-y)=\mathrm{swap}\,\beta(y)$.
* Define $f:\mathbb R^{M+1}\to\mathbb R^{D+1}$ by $f(y):=\lVert y\rVert_\infty\cdot
  \mathrm{first}(H(\beta(y)))$ for $y\ne0$, and $f(0)=0$. It is continuous ($H$ is bounded on
  compact $J_M$) and odd.
* On the $\ell^\infty$ unit sphere, $f$ has no zeros. But $M+1=(D+1)+1$, so
  the Borsuk–Ulam theorem (with $n=D+1$) gives a zero. Contradiction. ∎

## Appendix C. (OZ) for every prime $r=p$ via Dold's theorem

This appendix makes the theorem unconditional for every prime $r$. For prime $r$ Case B is
vacuous, so (AKS) is not needed either. It uses two theorems proved in DeepMind's PaperLib
(`google-deepmind/formal-papers` at commit `e40841e`), which this project vendors unmodified.

* **(SD)** `AbstractSimplicialComplex.isEmpty_equivariantMap_realization`
  (`PaperLib/Topology/BorsukUlam/SimplicialDold.lean`). Let $G$ be a nontrivial finite group,
  $X$ a $G$-space with `IsConnBelow (e+1) X`, and $K$ a simplicial $G$-complex with
  $\dim K\le e$ that acts freely on $|K|$. Then there is no $G$-map $X\to|K|$.
  Freeness follows from `IsSimplicialAction.isFreeAction_realization_of_trivial_stabilizer`:
  it suffices that no $g\ne1$ maps a face onto itself setwise.
* **(JC)** `isConnBelow_indexedJoin_realization`
  (`PaperLib/AlgebraicTopology/SimplicialComplex/IndexedJoinConnectivity.lean`). For $n\ge1$
  nonempty sets $A_1,\dots,A_n$, the realization of `TauCeti.indexedJoin A` satisfies
  `IsConnBelow (n-1)`.

Fix a prime $p$, $D\ge0$ and $M:=(p-1)(D+1)\ge1$. Let $C_p=\langle\gamma\rangle\le\mathfrak S_p$ be
generated by the $p$-cycle $\gamma=(1\,2\,\cdots\,p)$. An $\mathfrak S_p$-map is in particular a
$C_p$-map.

**C.1 Domain.** Let $X:=|\mathrm{indexedJoin}(v\mapsto[p])|$ over $v\in\mathcal V_M$
($M+1$ factors). Its vertices are pairs $(v,i)$. A point is a probability vector $x$ on
$\mathcal V_M\times[p]$ with at most one nonzero entry $x_{(v,i)}$ for each $v$. $C_p$ acts on
labels by $g\cdot(v,i)=(v,g(i))$. By (JC) with $n=M+1$, `IsConnBelow M X`.

The map $\iota:X\to J_M$, $\iota(x)_{i,v}:=x_{(v,i)}$, is linear. Its image lies in $J_M$: the
entries sum to $1$, and $v\in\operatorname{supp}z_i\cap\operatorname{supp}z_{i'}$ would give two
nonzero entries at $v$. It is $C_p$-equivariant:
$\iota(g\cdot x)_{i,v}=x_{(v,g^{-1}i)}=\iota(x)_{g^{-1}i,v}=(g\cdot\iota(x))_{i,v}$. Check the
convention of TauCeti's realization action, $(g\cdot x)_w=x_{g^{-1}w}$, once against
`realizationMulAction`.

**C.2 Target complex.** $K$ has vertex set $[D+1]\times[p]$, with blocks $j$ and labels $i$. Its
faces are the nonempty $\sigma$ such that every block slice
$\sigma_j:=\lbrace i:(j,i)\in\sigma\rbrace$ is a proper subset of $[p]$. This is the join of
$D+1$ copies of $\partial\Delta^{p-1}$. It is closed under subsets, and
$\dim K=(D+1)(p-1)-1=M-1$, since a maximal face has $p-1$ labels in each block. $C_p$ acts on
labels and preserves faces.

*Trivial stabilizers.* Suppose $g\ne1$ and $g\sigma=\sigma$. Then every $\sigma_j$ is
$\langle g\rangle$-invariant. Since $p$ is prime, $\langle g\rangle=C_p$ acts transitively on
$[p]$, so $\sigma_j\in\lbrace\emptyset,[p]\rbrace$. A face has no full slice, so every slice is
empty and $\sigma=\emptyset$. That is not a face. So the action on $|K|$ is free.

**C.3 The radial map.** For $y=(y_1,\dots,y_p)\in W_p^{\oplus(D+1)}$, with $y_i\in\mathbb R^{D+1}$
and $\sum_iy_i=0$, put
$$m_j(y):=\max_iy_{i,j},\qquad a_{j,i}(y):=m_j(y)-y_{i,j}\ \ge0,\qquad
A(y):=\sum_{j,i}a_{j,i}(y)=p\sum_jm_j(y).$$
For each block, $\sum_iy_{i,j}=0$ gives $m_j\ge0$, with equality only when block $j$ of $y$
vanishes. So $A(y)>0$ for $y\ne0$. Define
$$\Phi(y)_{(j,i)}:=a_{j,i}(y)/A(y)\qquad(y\ne0).$$
* It is continuous on $W\setminus0$: max, differences and a positive denominator.
* It is a probability vector.
* Its block-$j$ support misses every $i$ attaining the maximum, so each slice is proper and
  $\Phi(y)\in|K|$. If all of block $j$ is zero, the slice is empty, which is allowed.
* It is $\mathfrak S_p$-equivariant: permuting the $y_i$ permutes the $a_{j,i}$ the same way, and
  $m_j$ and $A$ are invariant.

No norms or case splits are needed.

**C.4 Conclusion.** Let $H:J_M\to W_p^{\oplus(D+1)}\setminus0$ be an $\mathfrak S_p$-map. Then
$\Phi\circ H\circ\iota:X\to|K|$ is a $C_p$-map, with `IsConnBelow M X` and $\dim K=M-1$.
Applying (SD) with $e=M-1$ gives a contradiction. Hence (OZ$_{p,D}$) holds. ∎

For $p=2$ this argument replaces Appendix B.

**Beyond primes.** Prime powers $p^k$ with $k\ge2$ need Volovikov's theorem, and $r$ that is not a
prime power needs (AKS). The formalization proves both (`Volovikov/`, `AKS/`); their proofs are
outside this blueprint.
