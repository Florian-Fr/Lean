# A short proof of Kneser's conjecture

Imre Bárány, *A short proof of Kneser's conjecture*, Journal of Combinatorial Theory, Series A
25(3), 325–326 (1978).

Source: doi:10.1016/0097-3165(78)90023-7 — https://doi.org/10.1016/0097-3165(78)90023-7

Formalized in this collection; the authors of the paper were not involved.

A concise geometric proof of Kneser's conjecture using Gale's hemisphere theorem and the Borsuk–Ulam
theorem. Kneser chromatic lower bound and the strengthened box-complex coindex form in TopComb.

Formalization: TopComb; the hemisphere result is reused from vendored PaperLib; the box-complex
proofs are in the collection.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem (p. 325) | `TopComb.Lovasz.le_chromaticNumber_kneserGraph` | proved | For n=d+2k and k≥1, χ(KG(n,k))≥d+2, equivalent to the partition statement. The proof uses a Gale-type hemisphere theorem and equivariant map. |
| Theorem (p. 325), coindex strengthening | `TopComb.BoxComplex.coindexGE_kneserGraph_gale` | proved | A ℤ₂-map S^{n−2k+1} → B₀(KG(n, k)), n = d + 2k, through the stable Kneser graph; a modern strengthening, the paper uses a sphere cover. |
| Proof (p. 326), as a ℤ₂-map to the box complex | `TopComb.Lovasz.coindexGE_boxComplex_kneserGraph` | proved | For n = d + 2k and k ≥ 1, a ℤ₂-map S^{n−2k} → \|B(KG(n, k))\| (Matoušek's box complex), through the stable Kneser graph; C. Schultz (arXiv:1003.5688, Remark 3.4) reads Bárány's covering as such a map. A modern reading of the argument, not a statement of the paper. |
| Theorem (p. 325), exact value | `TopBounds.BoxComplex.chromaticNumber_kneser` | proved | Catalogue exact chromatic number formulation; equality using the upper bound. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Lovasz.le_chromaticNumber_kneserGraph` | [Lean file](../../lib/TopComb/Index/SchrijverBoxComplex.lean) | [Audit](../../lib/Audit/SchrijverBoxComplex.lean) |
| `TopComb.BoxComplex.coindexGE_kneserGraph_gale` | [Lean file](../../lib/TopComb/Index/SchrijverBoxComplex.lean) | [Audit](../../lib/Audit/SchrijverBoxComplex.lean) |
| `TopComb.Lovasz.coindexGE_boxComplex_kneserGraph` | [Lean file](../../lib/TopComb/Index/SchrijverBoxComplex.lean) | [Audit](../../lib/Audit/SchrijverBoxComplex.lean) |
| `TopBounds.BoxComplex.chromaticNumber_kneser` | [Lean file](../../catalogue/TopBounds/BoxComplex.lean) | [Audit](../../catalogue/Audit.lean) |

## Differences from the paper

Bárány partitions the n-subsets of a (2n + k)-set into k + 1 classes. In Lean the subset size is
positive and the excess d is his k. The lower bound d + 2 gives the stated disjoint pair. The exact
chromatic number also uses an upper bound.

Bárány's argument becomes a box-complex/coindex argument in the library; this is a modern
strengthening, not a printed indexed-complex assertion.

The hemisphere lemma itself is supplied by vendored PaperLib; the box-complex and chromatic
arguments are separate library statements.

Bárány covers the sphere S^{n−2k} by open sets indexed by the colors, using Gale's lemma, and
applies the Lyusternik–Shnirelman form of the Borsuk–Ulam theorem. In Lean the construction is read
as equivariant maps (S^{n−2k} → |B(KG(n, k))| and S^{n−2k+1} → B₀(KG(n, k))), and the chromatic
bound follows from the coindex. Both maps pass through the stable Kneser graph, using the stable
form of Gale's lemma (exists_cyclicallyStable_in_open_hemisphere, vendored PaperLib).


## Not formalized

- Gale's lemma and the coloring with n − 2k + 2 colors are vendored code (lib/Vendor/PaperLib) and
  are not counted as library results.

## Sources consulted

- https://www.renyi.hu/~barany/cikkek/1.pdf (author copy, unnumbered theorem, p. 325, and proof, p.
  326)
