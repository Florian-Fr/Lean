# Equivariant cohomology and lower bounds for chromatic numbers

Igor Kříž, *Equivariant cohomology and lower bounds for chromatic numbers*, Transactions of the
American Mathematical Society 333(2), 567–577 (1992); correction 352(4), 1951–1952 (2000).

Source: doi:10.1090/S0002-9947-1992-1081939-3 — https://doi.org/10.1090/S0002-9947-1992-1081939-3

Formalized in this collection; the authors of the paper were not involved.

A colorability-defect lower bound for the chromatic number of generalized Kneser hypergraphs. The
numerical inequality of Theorem 2.4 for all multiplicities r ≥ 2, with the 2000 correction.

Formalization: TopComb; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.4, p. 568 | `TopComb.colorabilityDefect_le_familyChromatic` | proved | For any family of nonempty subsets of Fin n, cd_r(F)≤(r−1)χ(KG^r(F)) for any r≥2. |
| Theorem 2.4, noncolorability form | `TopComb.not_familyColorable_of_colorabilityDefect` | proved | If (r−1)c<cd_r(F), no proper coloring with c colors exists; equivalent given the nonempty-edge convention. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.colorabilityDefect_le_familyChromatic` | [Lean file](../../lib/TopComb/Kneser/Product.lean) | [Audit](../../lib/Audit/Kneser.lean) |
| `TopComb.not_familyColorable_of_colorabilityDefect` | [Lean file](../../lib/TopComb/Kneser/Product.lean) | [Audit](../../lib/Audit/Kneser.lean) |

## Differences from the paper

The ground set N is Fin n in Lean. The paper uses n for the uniformity, denoted by r in Lean.
Vertices of the intersection hypergraph are the members of a family of nonempty sets. An edge is an
r-tuple of pairwise disjoint members.

The width in Definition 2.3 is the least number of ground elements outside a union of r subsets
containing no member of the family. Overlaps can be removed by assigning each covered element to one
of its sets. The minimum is therefore the r-colorability defect. Multiplying Theorem 2.4 by r − 1
gives the first Lean inequality.

The correction retains Theorem 2.4 for every r. Page 1952 uses induction on the factors of r, and
the formalization proceeds similarly. The correction restricts Theorems 2.2 and 2.6 to prime
multiplicity, with the example t = 2, n = 6 for Theorem 2.6. The formalization states Theorem 2.4
for every r ≥ 2 and does not state Theorems 2.2 or 2.6.


## Not formalized

- The homology of resolutions in Theorem 2.2 and the implications for free cyclic complexes in
  Theorem 2.6, even in their prime cases.

## Sources consulted

- https://www.ams.org/journals/tran/1992-333-02/S0002-9947-1992-1081939-3/S0002-9947-1992-1081939-3.pdf
  (pp. 567–569, Definition 2.3, Theorems 2.2, 2.4 and 2.6)
- https://www.ams.org/journals/tran/2000-352-04/S0002-9947-99-02494-0/S0002-9947-99-02494-0.pdf
  (correction, pp. 1951–1952, proof of Theorem 2.4)
