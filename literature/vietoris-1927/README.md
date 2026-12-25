# Über den höheren Zusammenhang kompakter Räume und eine Klasse von zusammenhangstreuen Abbildungen

Leopold Vietoris, *Über den höheren Zusammenhang kompakter Räume und eine Klasse von
zusammenhangstreuen Abbildungen*, Mathematische Annalen 97, 454–472 (1927).

Source: https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0097/PPN235181684_0097.pdf — https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0097/PPN235181684_0097.pdf

Formalized in this collection; the authors of the paper were not involved.

Homology of compact metric spaces, defined with cycles of finite simplices of diameter tending to
zero, and the mapping theorem: a continuous map of compact spaces whose fibers have the homology of
a point in degrees up to n − 1 induces isomorphisms of the homology groups in these degrees. The
mapping theorem in its cohomological form, for closed maps of paracompact Hausdorff spaces and Čech
cohomology.

Formalization: TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Vietoris mapping theorem, cohomological form with acyclic fibers | `TopComb.Cech.vietorisBegle_of_acyclic` | proved-weaker | For a closed continuous map q : Y → B of paracompact Hausdorff spaces whose fibers have the Čech cohomology of a point in degrees n < N, the map Ȟⁿ(B, K; M) → Ȟⁿ(Y, q⁻¹(K); M) is bijective for n < N, and injective for n = N if N ≥ 1; K ⊆ B is closed. |
| Vietoris mapping theorem, bijectivity below N | `TopComb.Cech.vietorisBegle_bijective` | proved-weaker | The bijectivity part as a separate statement. |
| Vietoris mapping theorem, injectivity in degree N | `TopComb.Cech.vietorisBegle_injective` | proved-weaker | The injectivity part as a separate statement. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Cech.vietorisBegle_of_acyclic` | [Lean file](../../lib/TopComb/Cech/VietorisBegle.lean) | [Audit](../../lib/Audit/VietorisBegle.lean) |
| `TopComb.Cech.vietorisBegle_bijective` | [Lean file](../../lib/TopComb/Cech/VietorisBegle.lean) | [Audit](../../lib/Audit/VietorisBegle.lean) |
| `TopComb.Cech.vietorisBegle_injective` | [Lean file](../../lib/TopComb/Cech/VietorisBegle.lean) | [Audit](../../lib/Audit/VietorisBegle.lean) |

## Differences from the paper

The paper works with homology of compact metric spaces with cycles mod 2 and with oriented cycles;
by statements (7′b), (8b), (8c) and (9c), p. 470, the k-th groups of both spaces are identical for k
< n. The Lean theorem is the form of Begle and later authors: Čech cohomology with coefficients in
any module, paracompact Hausdorff spaces, closed maps, and relative groups.

The degree range in Lean is bijectivity for n < N and injectivity for n = N, for fibers with the
cohomology of a point below N. Over a field the cohomological statement below N is dual to the
printed one.


## Not formalized

- The homology groups defined in the paper (Sections I and II) and the mapping theorem for them.
- The statements (8d) and (8e) on multivalued maps with acyclic values (Section IV, p. 472).

## Sources consulted

- https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0097/PPN235181684_0097.pdf (volume 97
  of the journal, pp. 454–472)
- https://eudml.org/doc/182647 (bibliographic data)
