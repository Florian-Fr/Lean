# Roots of real-valued zero mean maps: Compositions of linear functionals and equivariant maps

> F. Cantor, J. D'Amico, F. Frick, E. Myzelev, *Roots of real-valued zero mean maps: Compositions
> of linear functionals and equivariant maps*, [arXiv:2503.19729](https://arxiv.org/abs/2503.19729).

This package formalizes zeros of compositions of linear functionals with equivariant maps from
the circle (Theorems 1.1, 1.3, 2.1) and from the torus (Lemma 5.1, Theorems 5.2, 1.2), the
configuration space / test map scheme of Sections 2 and 3, the cubature Theorem 1.4, and convex
curves (Theorem 2.8, Lemma 4.1, Theorem 4.2 and Babenko's theorem for Chebyshev spaces). The
results not formalized are listed under "Not formalized". The refined form of Remark 4.3 is stated
for some interval, not every interval, and Proposition 2.12 for compact sets; see "Differences
from the paper".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`ZeroMeanRoots`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1` | [`Theorem11.lean`](ZeroMeanRoots/Theorem11.lean) |
| Theorem 1.2 | `theorem_1_2` | [`Multivariate.lean`](ZeroMeanRoots/Multivariate.lean) |
| Theorem 1.3 | `theorem_1_3`, `theorem_1_3_convexHull` | [`Theorem13.lean`](ZeroMeanRoots/Theorem13.lean) |
| Section 1, application of Theorem 1.3 | `theorem_1_3_trigPoly` | [`Theorem13.lean`](ZeroMeanRoots/Theorem13.lean) |
| Theorem 1.4, mean zero | `theorem_1_4` | [`Cubature.lean`](ZeroMeanRoots/Cubature.lean) |
| Theorem 1.4, invariant measure | `theorem_1_4_invariant` | [`Cubature.lean`](ZeroMeanRoots/Cubature.lean) |
| Theorem 1.4 for finite simplicial complexes, mean zero | `theorem_1_4_complex` | [`Cubature.lean`](ZeroMeanRoots/Cubature.lean) |
| Theorem 1.4 for finite simplicial complexes, invariant measure | `theorem_1_4_complex_invariant` | [`Cubature.lean`](ZeroMeanRoots/Cubature.lean) |
| Theorem 2.1 (Babenko, cited) | `theorem_2_1` | [`Babenko.lean`](ZeroMeanRoots/Babenko.lean) |
| Theorem 2.4 (Dold, cited) | `theorem_2_4` | [`Cited.lean`](ZeroMeanRoots/Cited.lean) |
| Theorem 2.5 (Volovikov, cited) | `theorem_2_5` | [`Cited.lean`](ZeroMeanRoots/Cited.lean) |
| Theorem 2.6 (Carathéodory, cited) | `theorem_2_6` | [`Cited.lean`](ZeroMeanRoots/Cited.lean) |
| Theorem 2.8 (Carathéodory for convex curves, cited) | `theorem_2_8` | [`ConvexCurve.lean`](ZeroMeanRoots/ConvexCurve.lean) |
| Lemma 2.9 | `lemma_2_9` | [`SignChange.lean`](ZeroMeanRoots/SignChange.lean) |
| Proposition 2.12 | `proposition_2_12`, `proposition_2_12_of_compactSpace` | [`SignChange.lean`](ZeroMeanRoots/SignChange.lean) |
| Lemma 2.15 (Matoušek, cited) | `lemma_2_15`, `lemma_2_15_isConnBelow` | [`Cited.lean`](ZeroMeanRoots/Cited.lean) |
| Lemma 3.1 | `lemma_3_1`, `lemma_3_1_zero` | [`Scheme.lean`](ZeroMeanRoots/Scheme.lean) |
| Remark 3.2 | `remark_3_2`, `remark_3_2_closedBall`, `exists_zero_arc_of_rotation` | [`Babenko.lean`](ZeroMeanRoots/Babenko.lean) |
| Lemma 3.3, test map | `continuous_meanMap`, `meanMap_map` | [`Scheme.lean`](ZeroMeanRoots/Scheme.lean) |
| Lemma 3.3, free and elementary abelian cases | `lemma_3_3`, `lemma_3_3_elementary` | [`Scheme.lean`](ZeroMeanRoots/Scheme.lean) |
| Lemma 3.4 | `lemma_3_4` | [`Scheme.lean`](ZeroMeanRoots/Scheme.lean) |
| Remark 4.3, intervals of length `(p − 1)/p` | `remark_4_3_a` | [`Remark43.lean`](ZeroMeanRoots/Remark43.lean) |
| Remark 4.3, some interval of length `r/(r+1)` | `remark_4_3_some_arc`, `remark_4_3_some_arc_trigPoly`, `remark_4_3_some_arc_limit` | [`Remark43.lean`](ZeroMeanRoots/Remark43.lean) |
| Remark 4.3, every interval, distinct residues | `remark_4_3_every_arc` | [`Remark43.lean`](ZeroMeanRoots/Remark43.lean) |
| Remark 4.3, the example for `p = 3` | `remark_4_3_example` | [`Remark43.lean`](ZeroMeanRoots/Remark43.lean) |
| Lemma 4.1 | `lemma_4_1` | [`CyclicAction.lean`](ZeroMeanRoots/CyclicAction.lean) |
| Theorem 4.2 | `theorem_4_2` | [`ConvexCurve.lean`](ZeroMeanRoots/ConvexCurve.lean) |
| Section 4, Babenko's theorem for Chebyshev spaces (Theorem 1.1 of v1) | `babenko_chebyshev`, `babenko_chebyshev_volume` | [`Chebyshev.lean`](ZeroMeanRoots/Chebyshev.lean) |
| Lemma 5.1 | `lemma_5_1` | [`TorusGrid.lean`](ZeroMeanRoots/TorusGrid.lean) |
| Theorem 5.2 | `theorem_5_2` | [`Theorem52.lean`](ZeroMeanRoots/Theorem52.lean) |
| Remark 5.3, first part, Čech complex | `remark_5_3` | [`Remark53.lean`](ZeroMeanRoots/Remark53.lean) |
| Remark 5.3, first part, metric thickening | `remark_5_3_equivariantMap`, `remark_5_3_not_isNConnected`, `remark_5_3_thickening` | [`Remark53Thickening.lean`](ZeroMeanRoots/Remark53Thickening.lean) |

**Not formalized:** the sentence after Theorem 1.3 that any `(2d+1)`-dimensional Chebyshev space
has a set `A` of diameter at most `d/(2d+1)` on which every zero-mean function changes sign, since
its approximation argument applies Theorem 1.3 to the piecewise-linear action of Lemma 4.1, and
Theorem 1.3 is proved here for linear actions (the test map commutes with linear actions only; leaving this sentence out is confirmed by the
author);
the cited Theorems 2.2, 2.3 (Kozma–Oravecz, Steinerberger), 2.7 (Steinitz, which the proof here
of Lemma 4.1 does not use), 2.10, 2.11
(Richter–Tchakaloff, Gauss–Legendre), 2.13 and 2.14 (Adams–Frick–Virk, Adamaszek–Adams), which no
proof here uses (Theorem 1.3 uses finite samples of the circle instead); the remark after
Theorem 1.3 on the regular `(2d+1)`-gon, which no result here uses, and the optimality remark
after it, cited from arXiv:1907.06276, Theorem 4; and the second part of Remark 5.3, an open
conjecture.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| the circle `S¹ = [0, 1]/(0 ∼ 1)` of circumference one | `S1` (`AddCircle 1`) | [`Defs.lean`](ZeroMeanRoots/Defs.lean) |
| a closed interval of `S¹` of length `ℓ` | `arc a ℓ` (the image of `[a, a + ℓ]`) | [`Defs.lean`](ZeroMeanRoots/Defs.lean) |
| `f` changes sign on `A` | `ChangesSign f A` | [`Defs.lean`](ZeroMeanRoots/Defs.lean) |
| a convex closed curve in `ℝ^n` (every affine hyperplane meets it at most `m` times) | `IsConvexCurve m γ` | [`ConvexCurve.lean`](ZeroMeanRoots/ConvexCurve.lean) |
| points `x_1, …, x_p` of a convex curve in cyclic order, as used in Lemma 4.1 | `IsCyclicConfig n v` (`v : ZMod p → V n`) | [`CyclicAction.lean`](ZeroMeanRoots/CyclicAction.lean) |
| a facet of `P = conv{x_1, …, x_p}` | `IsFacet v F` | [`CyclicAction.lean`](ZeroMeanRoots/CyclicAction.lean) |
| the torus `(S¹)^n` with the `ℓ²` metric | `Torus n` (`PiLp 2` of circles), `toTorus` | [`Defs.lean`](ZeroMeanRoots/Defs.lean) |
| `r = √((n − 1)/4 + ((p − 2)/(2p))²)` | `radius n p` | [`Defs.lean`](ZeroMeanRoots/Defs.lean) |
| trigonometric polynomials with spectrum contained in `S` (univariate, multivariate) | `IsTrigPoly S f`, `IsMultiTrigPoly S f` | [`Defs.lean`](ZeroMeanRoots/Defs.lean) |
| the Fourier coefficient `f̂(n)` | `fourierCoeff (fun t => (f t : ℂ)) n` (Mathlib) | [`Remark43.lean`](ZeroMeanRoots/Remark43.lean) |
| the Fourier expansion `Σ_{|n| ≤ N} f̂(n) e^{2πint}` | `fourierPartialSum` | [`Remark43.lean`](ZeroMeanRoots/Remark43.lean) |
| the residues mod `p` of `S`, of the spectrum of `f` | `residuesMod p S`, `posSpectrumResidues` | [`Remark43.lean`](ZeroMeanRoots/Remark43.lean) |
| the curve `t ↦ (e^{2πikt})_{k ∈ S}` | `trigCurve S` | [`Babenko.lean`](ZeroMeanRoots/Babenko.lean) |
| the grid `L` of the points `(k₁/p, …, kₙ/p)` of `(S¹)^n` | `grid n p`, `gridPt n p` | [`TorusGrid.lean`](ZeroMeanRoots/TorusGrid.lean) |
| the group `(ℤ/p)^n` and its action on `(S¹)^n` by translations | `GridGroup n p`, `translate g` | [`Theorem52.lean`](ZeroMeanRoots/Theorem52.lean), [`TorusGrid.lean`](ZeroMeanRoots/TorusGrid.lean) |
| `γ = (g_α)_{α ∈ S}`, `g_α(t) = (cos 2π⟨α, t⟩, sin 2π⟨α, t⟩)`, in the proof of Theorem 1.2 | `trigMap S` (into `ℂ^S`), `pairing α` | [`Multivariate.lean`](ZeroMeanRoots/Multivariate.lean) |
| the action of `(ℤ/p)^n` (and of all translations) on `ℝ^{2|S|}` by rotations of the planes | `trigRep S p`, `trigRot S v` | [`Multivariate.lean`](ZeroMeanRoots/Multivariate.lean) |
| the nerve (Čech complex) of the closed balls of radius `r` in `(S¹)^n` | `cechTorus n hr` | [`Remark53.lean`](ZeroMeanRoots/Remark53.lean) |
| the set `𝓕_r` of closed balls of radius `r` in `(S¹)^n` | `ballSets n r` | [`Remark53Thickening.lean`](ZeroMeanRoots/Remark53Thickening.lean) |
| the actions of `(ℤ/p)^n` on `(S¹)^n` and on `P((S¹)^n, 𝓕_r)` | `gridAction`, `thickeningGridAction` | [`Remark53Thickening.lean`](ZeroMeanRoots/Remark53Thickening.lean) |
| the test map `μ ↦ ∫ γ dμ` into `ℂ^S` in Remark 5.3 | `trigMean S` | [`Remark53Thickening.lean`](ZeroMeanRoots/Remark53Thickening.lean) |
| the coordinates of a family of functions | `coordMap` | [`SignChange.lean`](ZeroMeanRoots/SignChange.lean) |
| the metric thickening `P(X, 𝓕)` | `thickening 𝓕` | [`Scheme.lean`](ZeroMeanRoots/Scheme.lean) |
| the test map `Γ μ = ∫ γ dμ` | `meanMap γ` | [`Scheme.lean`](ZeroMeanRoots/Scheme.lean) |
| the action `g · μ` of `G` on `P(X, 𝓕)` | `thickeningAction` | [`Scheme.lean`](ZeroMeanRoots/Scheme.lean) |
| the finitely supported measure `∑ w(x) δ_x` | `finsetMeasure` | [`Scheme.lean`](ZeroMeanRoots/Scheme.lean) |
| `n`-connected | `TopologicalSpace.IsNConnected n` | [`HurewiczWhitehead.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/Duality/HurewiczWhitehead.lean) |
| the `k`-fold join `K^{∗k}` | `joinPow K k` (`TopComb.iJoin`) | [`Cubature.lean`](ZeroMeanRoots/Cubature.lean) |
| the map `λ_1 x_1 ⊕ ⋯ ⊕ λ_k x_k ↦ ∑ λ_i γ(x_i)` | `joinMap γ` | [`Cubature.lean`](ZeroMeanRoots/Cubature.lean) |

**Spaces of functions.** In Lemmas 2.9, 3.1, 3.3 and 3.4 a finite-dimensional space `V` of
continuous functions with basis `f_1, …, f_d` is given by the map `γ = (f_1, …, f_d) : X → ℝ^d`; its
elements are the maps `f_a = ⟪a, γ ·⟫`. In Proposition 2.12 the space is a finite-dimensional
`W : Submodule ℝ (X → ℝ)` of continuous integrable functions that contains the constants. A function
`w : A → [0, 1]` with finite support is a finite set `s ⊆ A` with weights `w` in `[0, 1]` on `s`.

**Linear actions.** The `ℤ/p`-equivariance of `γ : S¹ → ℝ^{2d}` for a linear action
(Theorems 1.1, 1.3) is given by a linear map `T` with `T ^ p = 1` and no nonzero fixed vector
(`∀ v, T v = v → v = 0`), and `γ (t + 1/p) = T (γ t)`: the generator of `ℤ/p` rotates `S¹` by
`1/p`.

**Metric thickenings.** `P(X, 𝓕)` is the set of probability measures `μ` with `μ(X ∖ A) = 0` for
some `A ∈ 𝓕`, a subspace of `MeasureTheory.ProbabilityMeasure X` with the topology of weak
convergence; the paper uses the `1`-Wasserstein metric and notes that the choice of metric does not
matter (on compact metric spaces the two topologies agree, which is not formalized). This encoding
is confirmed by the author. In Section 3, `X` is a compact topological space with its Borel
σ-algebra (the paper's compact metric spaces are a special case), and `G` acts on `P(X, 𝓕)` by
push-forward, `g · μ = (x ↦ g • x)_* μ`.

**Spaces, simplicial actions and joins.** In Theorem 1.4, `X` is a compact topological space with
its Borel σ-algebra (the paper's compact metric spaces are a special case), and `G` acts on `X` by
homeomorphisms (`ContinuousConstSMul G X`). In `theorem_1_4_complex`, `X = |K|` is `K.Realization`
for a finite complex `K : AbstractSimplicialComplex ι`; `G` acts on the vertices with
`K.IsSimplicialAction G`, and the action on `|K|` permutes barycentric coordinates:
`(g • x) v = x (g⁻¹ • v)`. The `k`-fold join is `TopComb.iJoin` of `k` copies of `K`, on the
vertices `Σ _ : Fin k, ι`, with the diagonal action. For a general `X` the formal proof uses a
different argument: it maps `E_{c+1} G = G^{∗(c+2)}` equivariantly to `X` (Lemma 6.2.2 of
J. Matoušek, *Using the Borsuk–Ulam Theorem*) and applies the case of complexes to the composition
with `γ`. An elementary abelian group `(ℤ/p)^k` (Theorem 2.5, `lemma_3_3_elementary`) is a finite
commutative group of exponent `p`.

## Differences from the paper

**Theorem 1.1.** The paper allows any action of `ℤ/p` on `ℝ^{2d}` whose only fixed point is `0` and
that preserves rays through the origin. `theorem_1_1` assumes a linear action: a linear map `T` of
`ℝ^{2d}` with `T^p = 1` whose only fixed point is `0`, and `γ(t + 1/p) = T γ(t)`. This restriction
to linear actions is confirmed by the author. The conclusion "a convex combination of at most
`d + 1` points" is stated with `d + 1` points `x : Fin (d + 1) → S1`, not necessarily distinct.

**Theorem 1.3.** The paper prints Theorem 1.3 for a `ℤ/p`-action on `ℝ^{2d}` whose only fixed
point is `0`. `theorem_1_3` takes a linear action: a continuous linear map `T` of `ℝ^{2d}` with
`T^p = 1` whose only fixed vector is `0`, and `γ(t + 1/p) = T γ(t)`, so the generator of `ℤ/p`
rotates `S¹` by `1/p`. The proof uses that the map `Γ` commutes with the action, which holds for
linear actions. This restriction to linear actions is confirmed by the author. The set `A` of
`theorem_1_3` is finite.

**Theorem 1.4.** The paper states Theorem 1.4 for a `c`-connected compact metric space with an
action of a nontrivial group `G`, an action on `ℝ^n` that is free on `ℝ^n ∖ {0}`, and any
probability measure `μ`. `theorem_1_4` takes a finite group `G` acting linearly on `ℝ^n`, and
adds the hypothesis `∫ γ dμ = 0`: the proof applies Proposition 2.12 with the coordinates of `γ` as
a basis of the zero-mean part of `V`, which requires `∫ γ dμ = 0`. `theorem_1_4_invariant`
replaces it by the `G`-invariance of `μ`, from which it follows. These restrictions and the
hypothesis `∫ γ dμ = 0` are confirmed by the author. `theorem_1_4_complex` and
`theorem_1_4_complex_invariant` are the same statements for the realization of a finite simplicial
complex with a simplicial action.

**Theorems 2.4 and 2.5.** The paper states Dold's and Volovikov's theorems for cellular actions on
CW complexes and equivariant maps to a sphere `S^n` with a free (fixed-point free) action.
`theorem_2_4` and `theorem_2_5` are the library forms: `G` acts on an arbitrary space and linearly
on `ℝ^{n+1}`, freely on `ℝ^{n+1} ∖ {0}` (without nonzero fixed vectors), and an `n`-connected space
admits no equivariant map to `ℝ^{n+1} ∖ {0}`. This form is confirmed by the author.

**Proposition 2.12.** The paper states Proposition 2.12 for a metric measure space of total
measure `1` and a closed set `A`. `proposition_2_12` assumes that `A` is compact, for a probability
measure on any topological space `X`; `proposition_2_12_of_compactSpace` is the form for a compact
space `X` and a closed set `A`, the setting of Lemma 2.9 and of the uses of the proposition in
Lemma 3.1 and Theorem 1.4. For a closed set `A` that is not compact the forward direction needs
additional assumptions: in `ℝ²` with `V` spanned by the constants and the coordinates and the
uniform measure on `(±1, 0), (0, ±1)`, every zero-mean `f ∈ V` changes sign on the closed set
`A = {(x, y) : x > 0, xy ≥ 1} ∪ {(0, −1)}`, but `0 ∉ conv A`, so no weights integrate `V`
exactly. This correction is confirmed by the author.

**Theorem 2.8.** The paper cites Carathéodory's theorem for convex curves from Barvinok's book
and calls a closed curve in `ℝ^{2d}` convex if it meets every affine hyperplane in at most
`2d + 1` points (the definition in Section 4 has `2d`). `theorem_2_8` assumes the weaker condition,
at most `2d + 1` parameters on every affine hyperplane (`IsConvexCurve (2 * d + 1) γ`), and gives
`d + 1` points of the curve, not necessarily distinct. The proof is direct: a supporting
hyperplane at a boundary point `z` of `conv γ(S¹)` meets the curve in a set `Z` with
`z ∈ conv γ(Z)`, and moving the hyperplane inwards gives `2|Z|` intersection points, so
`|Z| ≤ d`; every point of the hull lies on a segment from a curve point to such a `z`. This
reading is confirmed by the author.

**Lemma 2.15.** The paper states Lemma 2.15 for simplicial complexes; `lemma_2_15` and
`lemma_2_15_isConnBelow` are for finite simplicial complexes, the case Theorem 1.4 uses. This
version is confirmed by the author.

**Lemma 3.1.** The paper takes `V` to be a space of functions of mean zero. `lemma_3_1` does not
assume this, since the proof does not use it.

**Remark 3.2.** The paper states the remark for a `G`-equivariant `γ` into `ℝ^n` with `0` the only
fixed point, in terms of measures in `P(X, 𝓕)` supported in geodesic balls. `remark_3_2` states
its conclusion about zeros for linear equivariance: if `γ(σ x) = L(γ x)` for a map `σ` and a
linear map `L`, and every `⟨a, γ⟩` has a zero on `A`, then every `⟨a, γ⟩` has a zero on `σ(A)`.
`remark_3_2_closedBall` is the form for a group acting transitively by isometries and closed
balls, and `exists_zero_arc_of_rotation` the form for the rotations of `S¹` and closed intervals.
No condition on fixed points is needed. This version is confirmed by the author.

**Lemmas 3.3 and 3.4.** As in Lemma 3.1, the space `V` need not consist of zero-mean functions.
The action on `ℝ^n` is linear, as the proof uses for
`Γ(g · μ) = g · Γ(μ)`; this restriction is confirmed by the author. The hypothesis "`P(X, 𝓕)` is
`(n − 1)`-connected" uses truncated subtraction, so for `n = 0` it reads `0`-connected. In
Lemma 3.4, "no `G`-map `Y → S^{n−1}`" reads "no `G`-equivariant map `Y → ℝ^n ∖ {0}`"; this reading
is confirmed by the author. `lemma_3_4` does not assume that `G` is finite and nontrivial, that
the action on `ℝ^n ∖ {0}` is free and that `𝓕` is invariant, since its proof does not use these
hypotheses.

**Lemma 4.1.** The paper gives a `ℤ/p`-action on `ℝ^{2d}` that preserves rays, is free on
`ℝ^{2d} ∖ {0}` and moves `γ(x_k)` to `γ(x_{k+1})`, for points `x_1, …, x_p` that are `ε`-dense in
`S¹`. `lemma_4_1` gives the action by one homeomorphism `T` with `T^p = id` (the generator of
`ℤ/p`), with `T(c v) = c T(v)` for `c ≥ 0`, with no fixed point but `0` for `T^j`, `0 < j < p`,
and with `T(γ(x_k)) = γ(x_{k+1})` for indices `k ∈ ℤ/p`. The points are given by parameters
`0 ≤ u_0 < ⋯ < u_{p−1} < 1`, and every point of `S¹` is within `ε` of one of them. The prime `p`
can be taken larger than any given `N`. The proof follows the paper with two changes: finitely
many curve points with `0` in the interior of their hull come from the compactness of the unit
sphere (no Steinitz), and the facets of `P` are found by counting the sign changes of an affine
function along the cyclic sequence of vertices: they are the sets of `2d` vertices satisfying
Gale's evenness condition, so the cyclic shift permutes them, and `T` is linear on the cone over
each facet. This reading is confirmed by the author.

**Theorem 4.2 and Babenko's theorem for Chebyshev spaces.** `theorem_4_2` is the case `y = 0` of
`theorem_2_8`. Babenko's theorem for Chebyshev spaces is Theorem 1.1 of the first arXiv version,
which Section 4 proves from Theorem 4.2. `babenko_chebyshev` takes a `(2d+1)`-dimensional space
`W` of continuous functions on `S¹` that contains the constants and in which every nonconstant
function takes each value at most `2d` times, and any probability measure `μ` on `S¹`; it gives
one closed interval of length `d/(d+1)` on which every `f ∈ W` with `∫ f dμ = 0` has a zero.
`babenko_chebyshev_volume` is the form for the normalized arc length.

**Remark 4.3.** The first statement, a zero on every closed interval of length `(p − 1)/p` when
`f̂(pk) = 0` for all `k`, is `remark_4_3_a`; "the Fourier expansion converges uniformly to `f`" is
the uniform convergence of the symmetric partial sums `Σ_{|n| ≤ N} f̂(n) e^{2πint}`. The paper also
states that `f` has a zero in every closed interval of length `r/(r+1)`, where `r` is the number of
residues mod `p` of the spectrum. Theorem 1.1, applied as in the remark, gives one closed interval
of length `r/(r+1)` on which `f` and the functions `t ↦ Re Σ_j u_j γ_j(t)` have a zero:
`remark_4_3_some_arc` and `remark_4_3_some_arc_trigPoly` for trigonometric polynomials,
`remark_4_3_some_arc_limit` for uniform limits. The statement for every interval holds when the
elements of the spectrum are pairwise incongruent mod `p` (`remark_4_3_every_arc`); in general it
does not: for `p = 3`, `f(t) = cos 2πt + (1/10) cos 8πt` has `f̂(3k) = 0` and `r = 1`, and
`f ≥ 1/10` on `[−1/4, 1/4]`, a closed interval of length `1/2` (`remark_4_3_example`). This
correction is confirmed by the author.

**Theorem 5.2.** The paper allows any action of `(ℤ/p)^n` on `ℝ^d` whose only fixed point is `0`.
`theorem_5_2` and `theorem_5_2_le` assume a linear action: a representation `ρ` of
`GridGroup n p` on `V d` without nonzero fixed vectors, with `γ (translate g t) = ρ g (γ t)`. This
restriction to linear actions is confirmed by the author. Closed geodesic balls of `(S¹)^n` are the
closed balls `Metric.closedBall c (radius n p)` of `Torus n`; this encoding is confirmed by the
author.

**Remark 5.3.** The paper defines `Σ` as the simplicial complex of all finite subsets of the set
`F_r` of closed balls of radius `r`, the nerve (Čech complex) of these balls. `cechTorus n hr` has
the points of the torus (the centers of the balls) as vertices; a nonempty finite set of centers
is a face when the closed balls of radius `r` around them have a common point. Its realization
carries the weak topology, and `remark_5_3` assumes it `c`-connected and `0 ≤ r`. "Spectrum of size
at most `(c + 1)/2`" is the hypothesis `|S| ≤ (c + 1)/2` for `S ⊆ ℕ^n ∖ {0}`. The remark states no
divisibility condition, and `remark_5_3` assumes none: the formal proof takes a prime `p` larger
than every coordinate of every `α ∈ S`. The paper states the contrapositive for the metric
thickening `P((S¹)^n, 𝓕_r)` (`thickening (ballSets n r)`): if some trigonometric polynomial with
spectrum `S` is positive on some closed ball of radius `r`, then `P((S¹)^n, 𝓕_r)` admits a
`(ℤ/p)^n`-equivariant map to `ℝ^{2|S|} ∖ {0}` and is not `(2|S| − 1)`-connected. The remark does
not specify `p`. `remark_5_3_equivariantMap` gives the test map `μ ↦ ∫ γ dμ` (`trigMean S`) into
`ℂ^S ∖ {0}`, `ℂ^S ≅ ℝ^{2|S|}`, equivariant for the block rotations `trigRep S p`, for every
`p ≥ 1`; `remark_5_3_not_isNConnected` applies Volovikov's theorem with the prime `p` above, for
which `trigRep S p` has no nonzero fixed vector. `remark_5_3_thickening` is the form with
`P((S¹)^n, 𝓕_r)` `c`-connected in place of `Σ`. This reading is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Theorem 1.1 in any `2d`-dimensional inner product space | `theorem_1_1_of_finrank` | [`Theorem11.lean`](ZeroMeanRoots/Theorem11.lean) |
| Any `d + 1` points of `S¹` lie in an interval of length `d/(d+1)` | `exists_arc_of_fin` | [`Theorem11.lean`](ZeroMeanRoots/Theorem11.lean) |
| Theorem 1.2 for every prime `p`, without `0 ∉ S` | `theorem_1_2_of_prime` | [`Multivariate.lean`](ZeroMeanRoots/Multivariate.lean) |
| Theorem 1.3 for representations of dimension at most `2d + 1` | `theorem_1_3_convexHull_rep` | [`Theorem13.lean`](ZeroMeanRoots/Theorem13.lean) |
| Theorem 2.1 for any finite spectrum `S ⊆ ℤ_{>0}` | `trigPoly_exists_zero_arc` | [`Babenko.lean`](ZeroMeanRoots/Babenko.lean) |
| Lemma 2.9 for compact sets in any space | `zero_mem_convexHull_iff_of_isCompact` | [`SignChange.lean`](ZeroMeanRoots/SignChange.lean) |
| Theorem 5.2 for every `d ≤ p^n − 2` | `theorem_5_2_le` | [`Theorem52.lean`](ZeroMeanRoots/Theorem52.lean) |
| Theorem 5.2 on any finite-dimensional representation | `exists_closedBall_forall_eq_zero` | [`Theorem52.lean`](ZeroMeanRoots/Theorem52.lean) |
| Closed balls of `(S¹)^n` are preconnected | `isPreconnected_closedBall_torus` | [`TorusGrid.lean`](ZeroMeanRoots/TorusGrid.lean) |
| Tchakaloff-type positive cubature with the dimension of restricted polynomials as node bound | `polynomial_cubature`, `polynomial_cubature_on_support`, `polynomial_cubature_of_relation` | [`PositiveCubature.lean`](ZeroMeanRoots/PositiveCubature.lean) |
| Carathéodory (1911), positive quadrature and uniqueness on the boundary of the normalized moment body | `trig_quadrature`, `mem_frontier_trigMomentBody_iff`, `boundary_exists_unique` | [`TrigMoments.lean`](ZeroMeanRoots/TrigMoments.lean) |
| Piazzon–Sommariva–Vianello ([Theorem 1](https://arxiv.org/abs/1611.02065)). The node bound is the dimension of the restricted test space. A nonzero moment vector gives a nonempty formula. For a zero moment vector the empty formula can be necessary, as the two-node example shows. | `finite_subsampling`, `finite_subsampling_nonempty`, `finite_subsampling_of_one_mem`, `zero_moment_subsampling_example` | [`FiniteSubsampling.lean`](ZeroMeanRoots/FiniteSubsampling.lean) |
| Bayer–Teichmann ([Theorem 2](https://arxiv.org/abs/math/0502473)). For a nonzero finite measure, positive integer degrees and integrable monomials up to the cutoff, the nodes lie in any specified set of full measure. The number of nodes is at most the dimension of the polynomial space. | `integrable_cubature`, `bayer_teichmann_theorem_2`, `integrable_polynomial_cubature` | [`IntegrableCubature.lean`](ZeroMeanRoots/IntegrableCubature.lean) |
| Putinar (1997), Theorem 2, in part. Integrability through degree `2d` gives a positive formula in the support through degree `2d − 1`. The node bound has not been compared with the printed one. | `putinar_theorem_2` | [`SupportCubature.lean`](ZeroMeanRoots/SupportCubature.lean) |
| Kozma–Oravecz ([Theorem 1](https://arxiv.org/abs/math/0601021)). For a real-valued trigonometric polynomial with finite symmetric spectrum omitting zero, every closed ball of radius `D(S)/2` contains a zero. | `kozma_oravecz_theorem_1`, `spectral_zero_lift` | [`SpectralBall.lean`](ZeroMeanRoots/SpectralBall.lean) |

`theorem_1_2_of_prime` is Theorem 1.2 without the hypotheses `p ≥ 3` and `0 ∉ S`:
`2|S| ≤ p^n − 2` follows from `|S| ≤ p^n/2 − 1` for every prime, and `0 ∉ S` follows from the
divisibility hypothesis. `theorem_1_3_convexHull_rep` gives a finite set `A ⊆ S¹` of diameter at
most `d/(2d+1)` with `0 ∈ conv γ(A)` for every linear representation `ρ` of `ℤ/p` without nonzero
fixed vectors on a real vector space of dimension at most `2d + 1` and every continuous `γ` with
`γ(t + 1/p) = ρ(1) γ(t)`; for `p = 2` and `ρ = −1` these are the odd maps `S¹ → ℝ^{2d+1}`.
`trigPoly_exists_zero_arc`: a trigonometric polynomial with finite spectrum `S` has a zero on every
closed interval of length `|S|/(|S|+1)`. `theorem_5_2_le` is Theorem 5.2 for every `d ≤ p^n − 2`
(the paper states `d = p^n − 3`), and `exists_closedBall_forall_eq_zero` is the same statement for
a representation on any finite-dimensional real vector space `W` with `dim W ≤ p^n − 2` and all
linear functionals on `W`; `theorem_5_2` and `theorem_5_2_le` do not assume `n ≥ 1`. Since closed
balls of the torus are preconnected, a continuous function that changes sign on one has a zero
there.

### Related results

Positive harmonic functions, after C. Carathéodory (1911):

| Result | Lean | File |
| --- | --- | --- |
| Moment vectors of the probability measures on the circle form the convex hull of the trigonometric moment curve; uniqueness on the boundary | `mem_trigMomentBody_iff_exists_measure`, `measure_eq_of_frontier` | [`PositiveHarmonic.lean`](ZeroMeanRoots/PositiveHarmonic.lean) |
| Fourier constants of positive harmonic functions on the disk; uniqueness on the boundary | `mem_trigMomentBody_iff_exists_harmonic`, `exists_eq_sum_poissonKernel_of_frontier` | [`PositiveHarmonic.lean`](ZeroMeanRoots/PositiveHarmonic.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* Dold's and Volovikov's theorems for linear representations
  (`TopComb.exists_eq_zero_of_freeRepresentation`, `TopComb.exists_eq_zero_of_representation` in
  `TopComb/Volovikov/FreeRepresentation.lean`, `TopComb/Volovikov/Representation.lean`);
* the connectivity of spheres, of skeleta of simplices and of joins of finite simplicial
  complexes (`TopComb/Index/Connectivity.lean`, `TopComb/Polytope/Connectivity.lean`,
  `TopComb.isConnBelow_join` in `TopComb/Connectivity/Join.lean`,
  `TopComb.isConnBelow_iJoin_const` in `TopComb/Connectivity/IJoin.lean`);
* for Theorem 1.3, the clique complexes `N̄(n, k)` of evenly spaced points of the circle and their
  homotopy types (`TopComb/Nerve/Circular/Clique.lean`), and
  [`Nerve/Circular/Shift.lean`](../../lib/TopComb/Nerve/Circular/Shift.lean): the cyclic shifts of
  `N̄(n, k)`, the action of `ℤ/p` on its realization, equivariant affine extensions
  (`TopComb.OddMaps.affineExtension_smul`) and zeros of equivariant vertex maps on faces of
  `N̄(pm, k)` (`TopComb.Nerve.Circular.exists_mem_cliqueComplex_zero_mem_convexHull`), with its
  audit [`Audit/NerveShift.lean`](../../lib/Audit/NerveShift.lean);
* for Theorem 1.4, equivariant maps from free simplicial `G`-complexes to highly connected
  `G`-spaces (`TopComb.GIndex.nonempty_equivariantMap_of_isConnBelow` in
  `TopComb/Index/GIndexExtension.lean`) and the complexes `E_m G = G^{∗(m+1)}`
  (`TopComb.GIndex.EG` in `TopComb/Index/GIndex.lean`);
* for Theorem 1.3, [`Convex/LimitCombination.lean`](../../lib/TopComb/Convex/LimitCombination.lean)
  (shared with arXiv:1907.06276): convex combinations of small sets under limits
  (`TopComb.exists_finset_diam_le_of_forall_lt`);
* realizations of simplicial complexes with group actions from the vendored PaperLib (see
  [`../../lib/Vendor/PaperLib/NOTICE`](../../lib/Vendor/PaperLib/NOTICE)).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also builds, audits and replays the
library module `TopComb.Nerve.Circular.Shift`. [`verification.log`](verification.log) is the output
of a run.

## Layout

```
ZeroMeanRoots.lean                     root module; imports the files below
ZeroMeanRoots/Defs.lean                circle, torus, sign changes, trigonometric polynomials
ZeroMeanRoots/Theorem11.lean           Theorem 1.1
ZeroMeanRoots/Multivariate.lean        Theorem 1.2
ZeroMeanRoots/Theorem13.lean           Theorem 1.3 and its application to trigonometric polynomials
ZeroMeanRoots/Babenko.lean             Remark 3.2, Theorem 2.1
ZeroMeanRoots/Remark43.lean            Remark 4.3
ZeroMeanRoots/TorusGrid.lean           Lemma 5.1, the grid and translations, balls of the torus
ZeroMeanRoots/Theorem52.lean           Theorem 5.2
ZeroMeanRoots/Remark53.lean            Remark 5.3, first part, for the Čech complex
ZeroMeanRoots/Remark53Thickening.lean  Remark 5.3, first part, for the metric thickening
ZeroMeanRoots/SignChange.lean          Lemma 2.9 and Proposition 2.12
ZeroMeanRoots/Scheme.lean              metric thickenings and the test map; Lemmas 3.1, 3.3, 3.4
ZeroMeanRoots/Cited.lean               Theorems 2.4, 2.5, 2.6 and Lemma 2.15 from the libraries
ZeroMeanRoots/Cubature.lean            Theorem 1.4
ZeroMeanRoots/ConvexCurve.lean         convex curves; Theorems 2.8 and 4.2
ZeroMeanRoots/Chebyshev.lean           Babenko's theorem for Chebyshev spaces
ZeroMeanRoots/CyclicAction.lean        cyclic configurations, facets, Lemma 4.1
Audit.lean                             statements and axiom checks
scripts/verify.sh                      verification of this package
ZeroMeanRoots/PositiveCubature.lean             Positive cubature on compact carriers
ZeroMeanRoots/TrigMoments.lean                  The trigonometric moment body
ZeroMeanRoots/FiniteSubsampling.lean            Subsampling and the zero moment vector
ZeroMeanRoots/IntegrableCubature.lean           Cubature for integrable monomials
ZeroMeanRoots/SupportCubature.lean              Odd-degree cubature in the support
ZeroMeanRoots/SpectralBall.lean                 Zeros in balls on the flat torus
ZeroMeanRoots/PositiveHarmonic.lean    Fourier constants of positive harmonic functions
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
