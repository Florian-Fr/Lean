# Rigidity and the lower bound theorem 1

Gil Kalai, *Rigidity and the lower bound theorem 1*, Invent. Math. 88 (1987), 125–151.

Source: doi:10.1007/BF01405094 — https://doi.org/10.1007/BF01405094

Formalized in this collection; the authors of the paper were not involved.

The graph of a triangulated manifold is generically rigid in the dimension of the manifold plus one.
This gives the smallest possible numbers of faces for a given number of vertices, and equality
characterizes the stacked spheres. The lower bound theorem for closed manifolds with the case of
equality (Theorem 1.1) and the generic rigidity of their graphs (Theorem 1.2).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 (i) | `TopComb.Rigidity.lowerBound_of_chartedSpace` | proved | The lower bounds for all face numbers of a triangulated connected manifold without boundary of dimension n = d − 1 ≥ 1. The triangulation need not be combinatorial. |
| Theorem 1.1 (ii) | `TopComb.Rigidity.isStacked_of_chartedSpace` | proved | If one of the bounds is attained by a triangulated connected manifold without boundary of dimension d − 1 ≥ 3, then it is a stacked sphere. |
| Theorem 1.2 | `TopComb.Rigidity.genericallyRigid_of_chartedSpace` | proved | The graph of a triangulated connected manifold without boundary of dimension d − 1 ≥ 2 is generically d-rigid, over every infinite field. |
| Theorems 1.1 and 1.2 (compare) | `TopComb.Rigidity.isNormalPseudomanifold_of_chartedSpace` | proved | Triangulated connected manifolds without boundary of dimension at least 1 are normal pseudomanifolds. With this the theorems on manifolds follow from the theorems on normal pseudomanifolds below. |
| Theorem 6.2, k ≤ d − 2 | `TopComb.Rigidity.choose_mul_faceCount_zero_le` | proved | C(d, k) f_0 ≤ f_k + k C(d + 1, k + 1) for 1 ≤ k ≤ d − 2 and every finite normal pseudomanifold of dimension d − 1. In Lean the dimension is n = d − 1. |
| Theorem 6.2, k = d − 1 | `TopComb.Rigidity.mul_faceCount_zero_le_facets` | proved | (d − 1) f_0 ≤ f_{d−1} + (d + 1)(d − 2) for every finite normal pseudomanifold of dimension d − 1 ≥ 1. |
| Theorem 7.1, k ≤ d − 2 | `TopComb.Rigidity.isStacked_iff_faceCount_eq` | proved | For d ≥ 4 and 1 ≤ k ≤ d − 2 a finite normal pseudomanifold of dimension d − 1 has the smallest number of faces of dimension k if and only if it is a stacked sphere. |
| Theorem 7.1, k = d − 1 | `TopComb.Rigidity.isStacked_iff_faceCount_facets_eq` | proved | The same for the number of facets, d ≥ 4. |
| Theorem 7.1, k = 1 | `TopComb.Rigidity.isStacked_iff_faceCount_one_eq` | proved | The case γ(C) = 0, that is f_1 = d f_0 − C(d + 1, 2), as a separate statement. |
| Theorem 6.1 | `TopComb.Rigidity.genericallyRigid_of_isNormalPseudomanifold` | proved | The graph of a finite normal pseudomanifold of dimension d − 1 ≥ 2 is generically d-rigid, over every infinite field. The class 𝒞_d of the paper consists of normal pseudomanifolds, by the remark after Definition 10.1. |
| Definition 3.2 (compare) | `TopComb.Rigidity.genericallyRigid_iff_eventually` | proved | Generic rigidity is defined in Lean by one infinitesimally rigid framework. For a finite graph and an infinite field this holds if and only if all frameworks outside the zero set of some nonzero polynomial are infinitesimally rigid. |
| Cone Lemma, Section 3 (W. Whiteley) | `TopComb.Rigidity.genericallyRigid_coneGraph_iff` | proved | A finite graph is generically d-rigid if and only if the cone over it is generically (d + 1)-rigid. |
| Theorem G, Section 4 (H. Gluck) | `TopComb.Rigidity.genericallyRigid_three_of_homeomorph_sphere` | proved | The graph of a triangulated 2-sphere is generically 3-rigid. |
| Lower bound theorem (1.1) (D. Barnette) | `TopComb.Rigidity.lowerBound_boundaryComplex` | proved | The bounds for the face numbers of simplicial polytopes of dimension d ≥ 3. |
| Conjecture G, Section 10 | `TopComb.Rigidity.genericallyRigid_oneSkeleton` | proved | The graph of a finite strongly connected closed pseudomanifold of dimension n ≥ 2 is generically (n + 1)-rigid. This is a theorem of A. Fogelsanger (1988). The case n = 2 contains Conjecture G for connected surfaces. |
| Section 10, conjecture (a) for k = 1 | `TopComb.Rigidity.mul_faceCount_zero_le` | proved | The bound for the number of edges for all pseudomanifolds of dimension d − 1 ≥ 2, normal or not. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Rigidity.lowerBound_of_chartedSpace` | [Lean file](../../lib/TopComb/Rigidity/Manifolds.lean) | [Audit](../../lib/Audit/Rigidity.lean) |
| `TopComb.Rigidity.isStacked_of_chartedSpace` | [Lean file](../../lib/TopComb/Rigidity/Manifolds.lean) | [Audit](../../lib/Audit/Rigidity.lean) |
| `TopComb.Rigidity.genericallyRigid_of_chartedSpace` | [Lean file](../../lib/TopComb/Rigidity/Manifolds.lean) | [Audit](../../lib/Audit/Rigidity.lean) |
| `TopComb.Rigidity.isNormalPseudomanifold_of_chartedSpace` | [Lean file](../../lib/TopComb/Rigidity/Manifolds.lean) | [Audit](../../lib/Audit/Rigidity.lean) |
| `TopComb.Rigidity.choose_mul_faceCount_zero_le` | [Lean file](../../lib/TopComb/Rigidity/LowerBound.lean) | [Audit](../../lib/Audit/Rigidity.lean) |
| `TopComb.Rigidity.mul_faceCount_zero_le_facets` | [Lean file](../../lib/TopComb/Rigidity/LowerBound.lean) | [Audit](../../lib/Audit/Rigidity.lean) |
| `TopComb.Rigidity.isStacked_iff_faceCount_eq` | [Lean file](../../lib/TopComb/Rigidity/StackedEquality.lean) | [Audit](../../lib/Audit/Rigidity.lean) |
| `TopComb.Rigidity.isStacked_iff_faceCount_facets_eq` | [Lean file](../../lib/TopComb/Rigidity/StackedEquality.lean) | [Audit](../../lib/Audit/Rigidity.lean) |
| `TopComb.Rigidity.isStacked_iff_faceCount_one_eq` | [Lean file](../../lib/TopComb/Rigidity/StackedEquality.lean) | [Audit](../../lib/Audit/Rigidity.lean) |
| `TopComb.Rigidity.genericallyRigid_of_isNormalPseudomanifold` | [Lean file](../../lib/TopComb/Rigidity/Pseudomanifold.lean) | [Audit](../../lib/Audit/Rigidity.lean) |
| `TopComb.Rigidity.genericallyRigid_iff_eventually` | [Lean file](../../lib/TopComb/Rigidity/Generically.lean) | [Audit](../../lib/Audit/Rigidity.lean) |
| `TopComb.Rigidity.genericallyRigid_coneGraph_iff` | [Lean file](../../lib/TopComb/Rigidity/Cone.lean) | [Audit](../../lib/Audit/Rigidity.lean) |
| `TopComb.Rigidity.genericallyRigid_three_of_homeomorph_sphere` | [Lean file](../../lib/TopComb/Rigidity/Pseudomanifold.lean) | [Audit](../../lib/Audit/Rigidity.lean) |
| `TopComb.Rigidity.lowerBound_boundaryComplex` | [Lean file](../../lib/TopComb/Rigidity/LowerBound.lean) | [Audit](../../lib/Audit/Rigidity.lean) |
| `TopComb.Rigidity.genericallyRigid_oneSkeleton` | [Lean file](../../lib/TopComb/Rigidity/Pseudomanifold.lean) | [Audit](../../lib/Audit/Rigidity.lean) |
| `TopComb.Rigidity.mul_faceCount_zero_le` | [Lean file](../../lib/TopComb/Rigidity/LowerBound.lean) | [Audit](../../lib/Audit/Rigidity.lean) |

## Differences from the paper

The paper proves Theorems 1.1 and 1.2 for the class 𝒞_d of pseudomanifolds whose links of faces with
d − 3 vertices are triangulated 2-spheres. Lean proves them for finite normal pseudomanifolds: every
face with d − 1 vertices lies in exactly two facets, and the complex and the links of the faces with
at most d − 2 vertices are connected. The statements for triangulated connected manifolds without
boundary are separate theorems.

Rigidity in the paper means that small perturbations with the same edge lengths are isometric, and a
graph is generically d-rigid if the rigid embeddings form an open dense set. Lean uses infinitesimal
rigidity. The paper recalls in Section 3 that the two notions agree for generic embeddings.

The proof is different. The paper reduces the rigidity to links of dimension two and uses the
theorem of H. Gluck for 2-spheres. Lean uses the theorem of A. Fogelsanger on minimal cycles, which
needs no assumption on the links.

The inequalities are written without subtraction: the subtracted term of the paper is added on the
other side.

The printed Theorem G reads “generically 2-rigid”; the formalization uses the intended “generically
3-rigid”, as in the discussion that follows it. The printed range d ≥ k ≥ 1 in Theorem 6.2 is read
as d > k ≥ 1, since the numbers φ_k(n, d) are defined for k ≤ d − 1.


## Not formalized

- Theorem 1.3 and Theorem 11.1: the lower bounds for the face numbers of a triangulated manifold
  with boundary with given numbers of interior and boundary vertices, and the case of equality
  (stacked balls).
- Theorem 1.4: the inequality for the numbers of vertices, edges and polygons of an arbitrary
  polytope, with Theorem W of W. Whiteley and Theorem 12.2 on k-simplicial polytopes. The case of
  simplicial polytopes is covered by the lower bound theorem.
- Theorem 1.5 and Theorem 13.1: for d ≥ 4 the graph of a triangulated manifold of dimension d − 1
  contains a subdivision of the complete graph on d + 2 vertices if and only if the manifold is not
  a stacked sphere.
- Section 8: Theorem 8.2 and Corollary 8.4 on manifolds whose vertex links are stacked spheres, and
  Theorem 8.5, the characterization of stacked spheres by chordal graphs and missing faces.
- Theorem 9.3: for a simply connected triangulated manifold of dimension at least 4, γ(C) = 0 if γ
  vanishes for all vertex links.
- Lemma 6.2 and Theorem 14.4: strongly connected complexes of dimension d are generically d-rigid,
  and a sufficient condition for the rigidity of all triangulations of a space.
- Proposition 5.1, Theorem 6.3, Proposition 6.4, Theorem 7.3 and the normalization in Section 10 as
  separate statements. The conjectures of Sections 12 and 14 are not treated.

## Sources consulted

- https://gdz.sub.uni-goettingen.de/id/PPN356556735_0088 (volume 88 in the digital collection of the
  Göttingen State and University Library, pp. 125–151, full text)
