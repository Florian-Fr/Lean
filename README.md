# Lean formalizations of papers by Florian Frick and coauthors, and of results from books

Lean 4 / Mathlib formalizations of these papers, one package per paper, of results from the books
listed below, one package per book, and `TopComb`, a shared library of the methods, results and
definitions they have in common.

Every result is proved without `sorry` and depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`: each package has an audit that prints its main statements
and checks their axioms, and its `scripts/verify.sh` replays every module through Lean's kernel.

**Website: [TopComb.org](https://topcomb.org/)**, with a search by
subject and by name, the statement of each result next to its Lean form, and the differences from
the printed statements. [Get started](https://topcomb.org/get-started/) explains how to
use the library in a project of your own. How to cite a result:
[website](https://topcomb.org/about/#cite), [`CITATION.cff`](CITATION.cff).

## Papers

Each paper is a Lake package in `papers/<arXiv id>/`; its `README.md` maps the paper's results to
Lean declarations and explains where the formal statements differ from the printed ones, and its
`formalization.yaml` records the same in machine-readable form.

| Folder | Paper | Lake package | Requires |
| --- | --- | --- | --- |
| [`papers/1401.0690`](papers/1401.0690/) | Blagojević, Frick, Ziegler, *Tverberg plus constraints*, [arXiv:1401.0690](https://arxiv.org/abs/1401.0690) | `tverbergConstraints` | `lib/` |
| [`papers/1410.4336`](papers/1410.4336/) | Adamaszek et al., *Nerve complexes of circular arcs*, [arXiv:1410.4336](https://arxiv.org/abs/1410.4336) | `nerveArcs` | `lib/` |
| [`papers/1411.4417`](papers/1411.4417/) | Blagojevic, Frick, Ziegler, *Barycenters of points that are constrained to a polytope skeleton*, [arXiv:1411.4417](https://arxiv.org/abs/1411.4417) | `constrainedBarycenters` | `lib/` |
| [`papers/1502.00947`](papers/1502.00947/) | Frick, *Counterexamples to the topological Tverberg conjecture*, [arXiv:1502.00947](https://arxiv.org/abs/1502.00947) | `tverbergCounterexamples` | `papers/2612.02152/` |
| [`papers/1502.02975`](papers/1502.02975/) | Blagojević, Frick, Haase, Ziegler, *Topology of the Grünbaum–Hadwiger–Ramos hyperplane mass partition problem*, [arXiv:1502.02975](https://arxiv.org/abs/1502.02975) | `ghrTopology` | `lib/` |
| [`papers/1509.02959`](papers/1509.02959/) | Blagojević, Frick, Haase, Ziegler, *Hyperplane mass partitions via relative equivariant obstruction theory*, [arXiv:1509.02959](https://arxiv.org/abs/1509.02959) | `hyperplaneEOT` | `lib/` |
| [`papers/1510.07984`](papers/1510.07984/) | Blagojevic, Frick, Ziegler, *Barycenters of Polytope Skeleta and Counterexamples to the Topological Tverberg Conjecture, via Constraints*, [arXiv:1510.07984](https://arxiv.org/abs/1510.07984) | `tverbergViaConstraints` | `papers/1502.00947/` |
| [`papers/1602.04131`](papers/1602.04131/) | Adamaszek, Frick, Vakili, *On homotopy types of Euclidean Rips complexes*, [arXiv:1602.04131](https://arxiv.org/abs/1602.04131) | `euclideanRips` | `lib/` |
| [`papers/1607.01003`](papers/1607.01003/) | Frick, *Intersection patterns of finite sets and of convex sets*, [arXiv:1607.01003](https://arxiv.org/abs/1607.01003) | `intersectionPatterns` | `papers/1502.00947/` |
| [`papers/1607.07814`](papers/1607.07814/) | Frick, Sanyal, *Minkowski complexes and convex threshold dimension*, [arXiv:1607.07814](https://arxiv.org/abs/1607.07814) | `minkowskiComplexes` | Mathlib only |
| [`papers/1608.04279`](papers/1608.04279/) | Asada et al., *On Reay's relaxed Tverberg conjecture and generalizations of Conway's thrackle conjecture*, [arXiv:1608.04279](https://arxiv.org/abs/1608.04279) | `reayThrackles` | `lib/` |
| [`papers/1701.04955`](papers/1701.04955/) | Asada et al., *Fair division and generalizations of Sperner- and KKM-type results*, [arXiv:1701.04955](https://arxiv.org/abs/1701.04955) | `fairDivisionKKM` | `papers/1702.07325/` |
| [`papers/1702.05466`](papers/1702.05466/) | Frick, *On affine Tverberg-type results without continuous generalization*, [arXiv:1702.05466](https://arxiv.org/abs/1702.05466) | `affineTverbergType` | `papers/2612.02152/` |
| [`papers/1702.07325`](papers/1702.07325/) | Frick, Houston-Edwards, Meunier, *Achieving rental harmony with a secretive roommate*, [arXiv:1702.07325](https://arxiv.org/abs/1702.07325) | `secretPreferences` | `lib/` |
| [`papers/1706.04876`](papers/1706.04876/) | Adamaszek, Adams, Frick, *Metric reconstruction via optimal transport*, [arXiv:1706.04876](https://arxiv.org/abs/1706.04876) | `metricReconstruction` | `lib/` |
| [`papers/1710.07722`](papers/1710.07722/) | Frick, Zerbib, *Colorful coverings of polytopes and piercing numbers of colorful d-intervals*, [arXiv:1710.07722](https://arxiv.org/abs/1710.07722) | `colorfulKomiya` | `lib/` |
| [`papers/1710.09434`](papers/1710.09434/) | Frick, *Chromatic numbers of stable Kneser hypergraphs via topological Tverberg-type theorems*, [arXiv:1710.09434](https://arxiv.org/abs/1710.09434) | `stableKneser` | `lib/`, `papers/1607.01003/` |
| [`papers/1712.03456`](papers/1712.03456/) | Aslam et al., *On the generalized Erdos-Kneser conjecture: proofs and reductions*, [arXiv:1712.03456](https://arxiv.org/abs/1712.03456) | `erdosKneser` | `lib/` |
| [`papers/1803.11516`](papers/1803.11516/) | Chen, Frick, Shiu, *Neural codes, decidability, and a new local obstruction to convexity*, [arXiv:1803.11516](https://arxiv.org/abs/1803.11516) | `neuralCodes` | `lib/` |
| [`papers/1806.02484`](papers/1806.02484/) | Aslam et al., *Splitting loops and necklaces: Variants of the square peg problem*, [arXiv:1806.02484](https://arxiv.org/abs/1806.02484) | `splittingLoops` | `lib/` |
| [`papers/1809.01613`](papers/1809.01613/) | Dobbins, Frick, *Barycenters of points in polytope skeleta*, [arXiv:1809.01613](https://arxiv.org/abs/1809.01613) | `skeletonBarycenters` | `lib/` |
| [`papers/1809.03268`](papers/1809.03268/) | Black et al., *Fair splittings by independent sets in sparse graphs*, [arXiv:1809.03268](https://arxiv.org/abs/1809.03268) | `fairSplittings` | `lib/` |
| [`papers/1902.00935`](papers/1902.00935/) | Chan, Chen, Frick, Hull, *Borsuk-Ulam theorems for products of spheres and Stiefel manifolds revisited*, [arXiv:1902.00935](https://arxiv.org/abs/1902.00935) | `stiefelBU` | `lib/` |
| [`papers/1906.04417`](papers/1906.04417/) | Frick, Superdock, *A nonlinear Lazarev-Lieb theorem: L2-orthogonality via motion planning*, [arXiv:1906.04417](https://arxiv.org/abs/1906.04417) | `nonlinearLL` | `lib/` |
| [`papers/1907.06276`](papers/1907.06276/) | Adams, Bush, Frick, *Metric thickenings, Borsuk–Ulam theorems, and orbitopes*, [arXiv:1907.06276](https://arxiv.org/abs/1907.06276) | `thickeningsOrbitopes` | `lib/` |
| [`papers/2004.01049`](papers/2004.01049/) | Frick, Peng, *What can you draw?*, [arXiv:2004.01049](https://arxiv.org/abs/2004.01049) | `drawable` | `lib/` |
| [`papers/2005.05251`](papers/2005.05251/) | Frick, Soberón, *The topological Tverberg problem beyond prime powers*, [arXiv:2005.05251](https://arxiv.org/abs/2005.05251) | `beyondPrimePowers` | `lib/` |
| [`papers/2010.11996`](papers/2010.11996/) | Frick, Harrison, *Spaces of embeddings: Nonsingular bilinear maps, chirality, and their generalizations*, [arXiv:2010.11996](https://arxiv.org/abs/2010.11996) | `spacesOfEmbeddings` | `lib/` |
| [`papers/2106.14677`](papers/2106.14677/) | Adams, Bush, Frick, *The topology of projective codes and the distribution of zeros of odd maps*, [arXiv:2106.14677](https://arxiv.org/abs/2106.14677) | `projectiveCodes` | `lib/` |
| [`papers/2107.09816`](papers/2107.09816/) | Frick, Harrison, *Coupled embeddability*, [arXiv:2107.09816](https://arxiv.org/abs/2107.09816) | `coupledEmbeddability` | `lib/` |
| [`papers/2109.04855`](papers/2109.04855/) | Frick, Hu, Scheel, Simon, *Embedding dimensions of simplicial complexes on few vertices*, [arXiv:2109.04855](https://arxiv.org/abs/2109.04855) | `embeddingFewVertices` | `lib/` |
| [`papers/2109.05985`](papers/2109.05985/) | Frick, Harrison, *On inscribed trapezoids and affinely 3-regular maps*, [arXiv:2109.05985](https://arxiv.org/abs/2109.05985) | `inscribedTrapezoids` | `lib/` |
| [`papers/2109.11952`](papers/2109.11952/) | Frick, Superdock, *Vertex numbers of simplicial complexes with free abelian fundamental group*, [arXiv:2109.11952](https://arxiv.org/abs/2109.11952) | `freeAbelianPi1` | `lib/` |
| [`papers/2205.04776`](papers/2205.04776/) | Frick, Jeffs, *Colorful Words and d-Tverberg Complexes*, [arXiv:2205.04776](https://arxiv.org/abs/2205.04776) | `colorfulWords` | `lib/` |
| [`papers/2206.08812`](papers/2206.08812/) | Adams, Frick, Virk, *Vietoris thickenings and complexes have isomorphic homotopy groups*, [arXiv:2206.08812](https://arxiv.org/abs/2206.08812) | `vietorisThickening` | `lib/` |
| [`papers/2210.11316`](papers/2210.11316/) | Frick, Newman, *Random complexes with free involution*, [arXiv:2210.11316](https://arxiv.org/abs/2210.11316) | `randomInvolution` | `lib/` |
| [`papers/2210.13981`](papers/2210.13981/) | Asimov, Frick, Harrison, Pegden, *Unit sphere fibrations in Euclidean space*, [arXiv:2210.13981](https://arxiv.org/abs/2210.13981) | `unitSphereFib` | `lib/` |
| [`papers/2210.15423`](papers/2210.15423/) | Frick, Murray, Simon, Stemmler, *Transversal generalizations of hyperplane equipartitions*, [arXiv:2210.15423](https://arxiv.org/abs/2210.15423) | `transversalEquipartitions` | `lib/`, `papers/1509.02959/` |
| [`papers/2301.00246`](papers/2301.00246/) | Adams et al., *Gromov–Hausdorff distances, Borsuk–Ulam theorems, and Vietoris–Rips complexes*, [arXiv:2301.00246](https://arxiv.org/abs/2301.00246) | `ghSpheres` | `lib/` |
| [`papers/2309.14539`](papers/2309.14539/) | Frick, Wellner, *Colorful Borsuk–Ulam theorems and applications*, [arXiv:2309.14539](https://arxiv.org/abs/2309.14539) | `colorfulBU` | `lib/` |
| [`papers/2309.16648`](papers/2309.16648/) | Adams, Frick, Majhi, McBride, *Hausdorff vs Gromov–Hausdorff distances*, [arXiv:2309.16648](https://arxiv.org/abs/2309.16648) | `hausdorffGH` | `lib/` |
| [`papers/2310.17065`](papers/2310.17065/) | Frick et al., *Topological methods in zero-sum Ramsey theory*, [arXiv:2310.17065](https://arxiv.org/abs/2310.17065) | `zeroSumRamsey` | `lib/` |
| [`papers/2407.02589`](papers/2407.02589/) | Frick, Newman, Pegden, *Youden’s demon is Sylvester’s problem*, [arXiv:2407.02589](https://arxiv.org/abs/2407.02589) | `youdensDemon` | `lib/` |
| [`papers/2503.19729`](papers/2503.19729/) | Cantor, D'Amico, Frick, Myzelev, *Roots of real-valued zero mean maps: Compositions of linear functionals and equivariant maps*, [arXiv:2503.19729](https://arxiv.org/abs/2503.19729) | `zeroMeanRoots` | `lib/` |
| [`papers/2508.19362`](papers/2508.19362/) | Frick, Rajbhandari, *Geodesic complexity of the octahedron, and an algorithm for cut loci on convex polyhedra*, [arXiv:2508.19362](https://arxiv.org/abs/2508.19362) | `geodesicComplexity` | `lib/` |
| [`papers/2509.07247`](papers/2509.07247/) | Frick, Wellner, *Covering and labeling generalizations of the Borsuk-Ulam theorem*, [arXiv:2509.07247](https://arxiv.org/abs/2509.07247) | `fanCovering` | `lib/` |
| [`papers/2511.07636`](papers/2511.07636/) | Adams et al., *Quantifying discontinuity*, [arXiv:2511.07636](https://arxiv.org/abs/2511.07636) | `quantifyingDiscontinuity` | `lib/`, `papers/1706.04876/` |
| [`papers/2512.14934`](papers/2512.14934/) | Adams, Frick, *An optimal Brouwer's fixed point theorem for discontinuous functions*, [arXiv:2512.14934](https://arxiv.org/abs/2512.14934) | `optimalBrouwer` | `lib/` |
| [`papers/2604.01510`](papers/2604.01510/) | Frick, Hosseini, Vasileuski, *A Z2-Topological Framework for Sign-rank Lower Bounds*, [arXiv:2604.01510](https://arxiv.org/abs/2604.01510) | `signRank` | `papers/2609.10402/`, `lib/` |
| [`papers/2607.18447`](papers/2607.18447/) | Adams et al., *Gromov–Hausdorff distance and Jung constant of finite-dimensional normed spaces*, [arXiv:2607.18447](https://arxiv.org/abs/2607.18447) | `normedGH` | `lib/` |
| [`papers/2609.10402`](papers/2609.10402/) | Frick et al., *A Topological Figiel–Lindenstrauss–Milman Theorem and its Applications*, [arXiv:2609.10402](https://arxiv.org/abs/2609.10402) | `topologicalFLM` | `lib/` |
| [`papers/2609.26723`](papers/2609.26723/) | Frick, *Counterexamples to the Ramos conjecture for two hyperplanes*, [arXiv:2609.26723](https://arxiv.org/abs/2609.26723) | `ramosCounterexamples` | `lib/` |
| [`papers/2612.02152`](papers/2612.02152/) | Blagojević, Frick, Sadovek, *The admissible-prescribable conjecture*, [arXiv:2612.02152](https://arxiv.org/abs/2612.02152) | `admissiblePrescribable` | `lib/` |
| [`papers/2607.06524`](papers/2607.06524/) | McCabe, *Lower Bounds for Approximating the Vietoris–Rips Filtration*, [arXiv:2607.06524](https://arxiv.org/abs/2607.06524) | `ripsApproximation` | `lib/` |
| [`papers/2607.20717`](papers/2607.20717/) | Gómez, *Shellability of relative squeezed balls and spheres*, [arXiv:2607.20717](https://arxiv.org/abs/2607.20717) | `squeezedShellings` | `lib/` |
| [`papers/2609.19938`](papers/2609.19938/) | Lauff, *The face lattice of any simplicial polytope is Hamiltonian*, [arXiv:2609.19938](https://arxiv.org/abs/2609.19938) | `hamiltonFaceLattices` | `lib/` |
| [`papers/2609.36242`](papers/2609.36242/) | Rao, *Dimensional colorful Helly theorems and topological variants*, [arXiv:2609.36242](https://arxiv.org/abs/2609.36242) | `dimensionalHelly` | `lib/` |
| [`papers/2609.38628`](papers/2609.38628/) | Anholcer et al., *A rainbow partition theorem for trees and connected maximin share allocations of chores*, [arXiv:2609.38628](https://arxiv.org/abs/2609.38628) | `rainbowTrees` | `lib/` |
| [`papers/2610.41125`](papers/2610.41125/) | Wang, Xue, *Bounds for lattice points in terms of volume and successive minima*, [arXiv:2610.41125](https://arxiv.org/abs/2610.41125) | `latticePointBounds` | `lib/` |
| [`papers/2611.17183`](papers/2611.17183/) | Chandran, Sahoo, *New bounds on the boxicity of Kneser graphs*, [arXiv:2611.17183](https://arxiv.org/abs/2611.17183) | `kneserBoxicity` | `lib/` |
| [`papers/2611.20240`](papers/2611.20240/) | Krachun, *A Proof of Stein's Equidissection Conjecture*, [arXiv:2611.20240](https://arxiv.org/abs/2611.20240) | `steinEquidissection` | `lib/` |
| [`papers/2611.20820`](papers/2611.20820/) | Selvaraja, *Collapsibility of Vietoris–Rips complexes of hypercube graphs in codimension two*, [arXiv:2611.20820](https://arxiv.org/abs/2611.20820) | `hypercubeRips` | `lib/` |
| [`papers/2611.31219`](papers/2611.31219/) | Baralić, Škrekovski, *Upper bound 2ⁿ − 1 for chromatic number of orbit polytope of a small cover is attained for every n ≥ 4*, [arXiv:2611.31219](https://arxiv.org/abs/2611.31219) | `smallCoverColoring` | `lib/` |
| [`papers/2612.09956`](papers/2612.09956/) | Alon, Grabarz, Grytczuk, Więcławska, *Fair splitting of necklaces with valued beads*, [arXiv:2612.09956](https://arxiv.org/abs/2612.09956) | `valuedNecklaces` | `lib/` |
| [`papers/2612.31138`](papers/2612.31138/) | Mighdoll, Soberón, *Partitions of mass assignments with hypercubes*, [arXiv:2612.31138](https://arxiv.org/abs/2612.31138) | `hypercubeHalving` | `lib/` |

## Books

Formalizations of results from books by other authors, one Lake package per book in
`books/<name>/`. The statements follow the book's numbering; the `README.md` of each package maps
the numbered results to Lean declarations, chapter by chapter, lists what is not formalized and
explains where the formal statements differ from the printed ones.

| Folder | Book | Lake package | Requires |
| --- | --- | --- | --- |
| [`books/using-borsuk-ulam`](books/using-borsuk-ulam/) | J. Matoušek, *Using the Borsuk–Ulam Theorem. Lectures on Topological Methods in Combinatorics and Geometry*, written in cooperation with A. Björner and G. M. Ziegler, Universitext, Springer, 2003; corrected 2nd printing 2008, ISBN 978-3-540-00362-5 | `usingBorsukUlam` | `lib/` |
| [`books/compact-transformation-groups`](books/compact-transformation-groups/) | G. E. Bredon, *Introduction to Compact Transformation Groups*, Pure and Applied Mathematics 46, Academic Press, New York and London, 1972; Library of Congress Catalog Card Number 75-180794 | `compactTransformationGroups` | `lib/` |
| [`books/transformation-groups`](books/transformation-groups/) | T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, Walter de Gruyter, Berlin and New York, 1987; ISBN 3-11-009745-1 | `transformationGroupsTomDieck` | `lib/` |
| [`books/degree-theory-equivariant-maps`](books/degree-theory-equivariant-maps/) | A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, Lecture Notes in Mathematics 1632, Springer, Berlin and Heidelberg, 1996. ISBN 3-540-61529-6 | `degreeTheoryKushkuleyBalanov` | `lib/` |
| [`books/combinatorial-algebraic-topology`](books/combinatorial-algebraic-topology/) | D. Kozlov, *Combinatorial Algebraic Topology*, Algorithms and Computation in Mathematics 21, Springer, 2008, ISBN 978-3-540-71961-8 | `combinatorialAlgebraicTopology` | `lib/` |
| [`books/equivariant-cohomology-configuration-spaces`](books/equivariant-cohomology-configuration-spaces/) | P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant Cohomology of Configuration Spaces Mod 2: The State of the Art*, Lecture Notes in Mathematics 2282, Springer, 2021, ISBN 978-3-030-84137-9, [doi:10.1007/978-3-030-84138-6](https://doi.org/10.1007/978-3-030-84138-6); [arXiv:2004.12350](https://arxiv.org/abs/2004.12350) | `configurationSpacesModTwo` | `lib/` |
| [`books/metric-geometry`](books/metric-geometry/) | D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in Mathematics 33, American Mathematical Society, 2001, ISBN 978-0-8218-2129-9 | `metricGeometry` | `lib/` |
| [`books/topological-methods`](books/topological-methods/) | A. Björner, *Topological methods*, Chapter 34 of the *Handbook of Combinatorics* (R. L. Graham, M. Grötschel, L. Lovász, eds.), Volume 2, Elsevier, 1995, pp. 1819–1872, ISBN 978-0-444-82351-9 | `topologicalMethods` | `lib/` |
| [`books/lectures-on-polytopes`](books/lectures-on-polytopes/) | G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995, corrected and updated printing 2007, ISBN 978-0-387-94365-7 | `lecturesOnPolytopes` | `lib/` |
| [`books/lectures-on-discrete-geometry`](books/lectures-on-discrete-geometry/) | J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002, ISBN 978-0-387-95374-8 | `lecturesOnDiscreteGeometry` | `lib/` |

## New results

Results that were formalized before a paper about them has appeared, one Lake package per entry in
`new-results/<name>/`. The `README.md` of each package states the results, names the earlier work that
they continue, and lists what is not formalized.

| Folder | Results | Lake package | Requires |
| --- | --- | --- | --- |
| [`new-results/topological-pach`](new-results/topological-pach/) | Topological Pach families in nonspherical manifolds | `sharpPach` | `lib/` |
| [`new-results/symmetric-restrictions`](new-results/symmetric-restrictions/) | Torus weights and symmetric restrictions of forms and norms | `symmetricRestrictions` | `lib/`, `papers/2609.26723/` |
| [`new-results/metric-thickenings`](new-results/metric-thickenings/) | Vietoris complexes and their metric thickenings are homotopy equivalent | `vietorisThickenings` | `lib/`, `papers/1706.04876/` |
| [`new-results/random-flag-complexes`](new-results/random-flag-complexes/) | The subcritical collapse phase of random flag complexes | `randomFlagComplexes` | `lib/` |
| [`new-results/homological-fractional-helly`](new-results/homological-fractional-helly/) | Fractional Helly theorems and forbidden homological minors | `homologicalFractionalHelly` | `lib/` |
| [`new-results/random-complex-torsion`](new-results/random-complex-torsion/) | Torsion in the homology of random simplicial complexes | `randomComplexTorsion` | `lib/` |
| [`new-results/heawood-inequalities`](new-results/heawood-inequalities/) | Higher-dimensional Heawood inequalities and ranks of partial matrices | `heawoodInequalities` | `lib/` |
| [`new-results/topological-hedetniemi`](new-results/topological-hedetniemi/) | Counterexamples to the topological Hedetniemi conjecture | `topologicalHedetniemi` | `lib/` |
| [`new-results/evasiveness-four-fifths`](new-results/evasiveness-four-fifths/) | A four-fifths lower bound for the query complexity of monotone graph properties | `evasivenessFourFifths` | `lib/` |
| [`new-results/random-simple-connectivity`](new-results/random-simple-connectivity/) | Sharp thresholds for simple connectivity of random complexes | `randomThresholds` | `lib/` |
| [`new-results/spherical-rips`](new-results/spherical-rips/) | Vietoris–Rips complexes of spheres beyond the simplex scale | `sphericalRips` | `lib/` |
| [`new-results/hanani-tutte-genus-three`](new-results/hanani-tutte-genus-three/) | A counterexample to the strong Hanani–Tutte theorem in orientable genus three | `hananiTutteGenusThree` | `lib/` |

## The library

[`lib/`](lib/README.md) is the Lake package `topcomb` (library `TopComb`, namespace `TopComb`):
everything that is not specific to one package, such as equivariant topology and Tverberg-type
theory, PL topology and PL manifolds, obstruction theory, convex geometry, simplicial complexes, the
Z/2-index, singular and mod-2 cohomology, and Skopenkov's theorem on the removal of `r`-fold
intersections. This release contains the part of the library that the papers, books and new results
above and the catalogue use, and further modules: 14,742 modules, about 4,175,000 lines, plus 201
modules vendored from the PaperLib library of
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)
(`lib/Vendor/PaperLib`), 291 modules vendored from
[leanprover/cslib](https://github.com/leanprover/cslib) and
[cslib-community/cslib-frontier](https://github.com/cslib-community/cslib-frontier)
(`lib/Vendor/Cslib`, `lib/Vendor/CslibFrontier`), and one module adapted from
[qinz1yang/differential-geometry](https://github.com/qinz1yang/differential-geometry)
(`lib/Vendor/TopCombDG`), and 799 modules vendored from the same project
(`lib/Vendor/DifferentialGeometry`). The further modules contain results of general use and results
from the literature; [`lib/README.md`](lib/README.md) describes them. The library's `Audit/` files
check the axioms of its main results.

## The Catalogue of Topological Bounds

[`catalogue/`](catalogue/README.md) is the Lake package `topBounds` (library `TopBounds`): bounds
for the spaces of topological combinatorics (index, coindex, height, connectivity, genus and
equivariant maps), one YAML file per entry with its sources and status, Lean statements tagged
with the entry labels and checked against the library, and a static website. Its data and text
are licensed under CC BY 4.0, its code under the Apache License 2.0.

## Results from the literature

[`literature/`](literature/) has one folder per paper by other authors whose main results are
formalized in this collection (493 papers); the authors of these papers were not involved. Each
`README.md` maps the paper's numbered results to the Lean declarations that state them (in the
library, a paper package or a book package), lists the differences from the printed statements
and what is not formalized, and names the sources consulted; `formalization.yaml` records the
same in machine-readable form, and `literature/index.json` lists the folders. These folders
contain no Lean code.

## Layout

```
README.md, LICENSE, CITATION.cff
scripts/         fetch-cache.sh: prebuilt Mathlib and TauCeti oleans; lake-cache.toml: the
                 TauCeti cache service; verify-all.sh: verifies every package
lib/             the library TopComb (Lake package `topcomb`); lib/scripts/verify.sh
papers/<id>/     one Lake package per paper; papers/<id>/scripts/verify.sh
books/<name>/    one Lake package per book; books/<name>/scripts/verify.sh
new-results/<name>/ one Lake package per entry; new-results/<name>/scripts/verify.sh
catalogue/       the Catalogue of Topological Bounds (Lake package `topBounds`)
literature/<key>/  results from papers by other authors: README.md, formalization.yaml
examples/        using-topcomb/: a small project that uses the library, with worked examples
.github/         the continuous-integration workflow (build, audits)
```

All packages use Lean `v4.36.0`, Mathlib `fc4f59e5` and [TauCeti](https://github.com/TauCetiProject/TauCeti)
`d91980bd` (the revisions used by google-deepmind/formal-papers), pinned in `lib/lakefile.toml`,
and share one package directory, `.lake/packages` at the repository root (each `lakefile.toml`
sets `packagesDir`). Do not run `lake update`: it would move the pins.

## Building and verifying

With [elan](https://lean-lang.org/install/) installed, from the repository root:

```bash
scripts/fetch-cache.sh                # once: prebuilt Mathlib and TauCeti oleans
lib/scripts/verify.sh                 # the library: build, axiom audit, kernel replay
papers/2612.02152/scripts/verify.sh   # one paper: the same for the paper's own modules
scripts/verify-all.sh                 # everything
```

Each `verify.sh` builds its package with warnings as errors, runs its audit (`Audit.lean`, for the
library the files `lib/Audit/*.lean`) and replays its own modules through Lean's kernel with
`leanchecker`, one process per module (`REPLAY_JOBS` sets the number of parallel processes).
Without the caches, Lake compiles the needed part of TauCeti (about 700 modules) from source,
which takes hours; building the library itself also takes a while.

The largest import closures need almost all of the 65,530 memory maps that Linux allows a process
by default (`vm.max_map_count`). If Lean or `leanchecker` fails to map a file, raise the limit,
for example with `sudo sysctl -w vm.max_map_count=262144`.

## License

Apache License 2.0 ([`LICENSE`](LICENSE)), except:

* `lib/Vendor/PaperLib`: copied unmodified from
  [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), Apache License
  2.0 (see its `LICENSE` and `NOTICE`);
* `lib/Vendor/Cslib` and `lib/Vendor/CslibFrontier`: copied unmodified from
  [leanprover/cslib](https://github.com/leanprover/cslib) and
  [cslib-community/cslib-frontier](https://github.com/cslib-community/cslib-frontier), Apache
  License 2.0 (see their `LICENSE` and `NOTICE`);
* `lib/Vendor/TopCombDG`: extracted and adapted from
  [qinz1yang/differential-geometry](https://github.com/qinz1yang/differential-geometry) at
  `260d78bd`, Apache License 2.0 (see its `LICENSE`, `NOTICE` and `PROVENANCE.json`);
  `lib/TopComb/PLMfd/EquivariantTriangulation.lean` adapts code from it;
* `lib/Vendor/DifferentialGeometry`: copied from
  [qinz1yang/differential-geometry](https://github.com/qinz1yang/differential-geometry) at
  `260d78bd`, Apache License 2.0, with five declarations renamed in four files (see its `README.md`,
  `LICENSE`, `NOTICE` and `SHA256SUMS`);
* `lib/TopComb/Homotopy/Backport`: files backported from
  [TauCeti](https://github.com/TauCetiProject/TauCeti), Apache License 2.0 (see its `NOTICE`).

`papers/2609.10402/NOTICE` lists the files of that formalization that adapt code from PaperLib and
TauCeti.

## How it was made

The Lean code was written by AI coding agents under the direction of Florian Frick, an author of
every paper here; he is not an author of the books. Formal statements that differ from the
printed ones are listed in each package's `README.md`. For the papers they were adopted only with
the approval of an author of the paper; for the books, a note confirmed by the maintainer of the
formalization says so. Each package's `README.md` and `formalization.yaml` give the details.
