# TopComb: a Lean library for topological combinatorics

`TopComb` is the shared Lean 4 / Mathlib library of the formalizations in this repository. It holds
the methods, results and definitions that are not specific to one paper: equivariant topology and
Tverberg-type theory, PL topology, obstruction theory, convex geometry and simplicial complexes.

Much of it is the general part of the formalization of arXiv:2612.02152 (Blagojević, Frick,
Sadovek, *The admissible-prescribable conjecture*, `papers/2612.02152`). That paper's own theorems,
the model of `hocolim(G)` of its Theorem 1.3 and their proofs are in its package, which requires
this library.

* Lake package `topcomb` (this directory), library `TopComb`, namespace `TopComb`;
* Lean `v4.36.0`, Mathlib `fc4f59e5`, [TauCeti](https://github.com/TauCetiProject/TauCeti)
  `d91980bd` (the revisions used by `google-deepmind/formal-papers`);
* 1,092 modules, about 233,000 lines, plus 63 vendored PaperLib modules;
* no `sorry`, no `axiom`: every result depends only on `propext`, `Classical.choice` and
  `Quot.sound` (the files `Audit/*.lean` check the main results; `scripts/verify.sh` replays every
  module through Lean's kernel).

## Contents

Paths are relative to `TopComb/`. "Input" names a statement from the literature, formalized as a
`Prop`; in the parts from arXiv:2612.02152 the theorem of the same name in lower camel case proves
it (`PorInput`, `porInput`).

### Equivariant maps and the basic spaces

* `Basic/Defs.lean`: the basic definitions. The action `tupAct` of `𝔖_r` on `r`-tuples,
  `𝔖_r`-maps `IsSrMap`, the representation `W r d = W_r^{⊕d}` and its sphere `SW r d`, supports
  `supp`, the simplex `Simplex N = Δ_N`, the deleted product `X r N k = (sk_k Δ_N)^{×r}_Δ`, the
  deleted join `J r N = (Δ_N)^{*r}_Δ`, `Cone`, `Join`, geometric realizations `Realization`, and
  the statements `OzaydinInput` and `AKSInput`.
* `Basic/`: `Action.lean` (lemmas on `tupAct`, `IsSrMap`, `supp`), `Rep.lean` (`pr`, `Wne`,
  `normalize`), `Average.lean` (averaging; `exists_equivariant_extension`), `Continuity.lean`.
* `Spaces/`: `Basic.lean` (closedness, compactness, invariance of `X`, `J`), `Deleted.lean`
  (symmetrized deleted products `PiSet` and chessboard spaces `SigmaSet`), `Join.lean` (join
  coordinates), `Chessboard.lean` (the chessboard complex `sigmaCx`, `isPure_sigmaCx`),
  `JoinLift.lean` (the deleted-join lift `exists_srMap_Sigma_of_Pi`,
  `exists_srMap_SigmaK_of_PiK`), `Constraint.lean` (the constraint map `exists_constraint_map`).
* `Decomp/Superlevel.lean`: the superlevel decomposition `lam` (coordinates in the barycentric
  subdivision).

### Tverberg-type theory and prescribable dimensions

* `Prescribable/Defs.lean`: subcomplexes `Cx N` of `Δ_N`, `face`, `PiK`, `SigmaK`, `DisjFaces`,
  `ImagesMeet`; topological and affine prescribability (`TopPrescribable`, `TopPrescribableAt`,
  `AffPrescribable`, `AffPrescribableAt`), `Admissible`, `Balanced`, and the AP-conjectures
  `TopAPConjecture`, `AffAPConjecture`.
* `Prescribable/Exact.lean`: exact dimensions `dim σᵢ = dᵢ` (`DisjFacesEq`, `TopPrescribableEq`,
  `TopPrescribableEqAt`, `AffPrescribableEq`, `AffPrescribableEqAt`) and their equivalence with the
  `≤`-forms (`topPrescribableEq_iff`, `affPrescribableEq_iff`); face inclusions `pushVert`,
  `pushJ` along injections of vertex sets; monotonicity of prescribability in `N`
  (`TopPrescribableAt.mono`, …); padding of faces (`exists_pad`); the point-set form of affine
  prescribability (`affPrescribableEq_iff_points`).
* `Prescribable/Balanced.lean`: the chessboard complex of a balanced tuple depends only on its
  sum, `Σ^dd_N = Σ^{lower r T}_N` (`SigmaSet_eq_lower_of_balanced`).
* `Prescribable/Complex.lean`: the space `|K|` (`Cx.isClosed_space`, `Cx.space_eq_biUnion`,
  `Cx.full_space`), skeleta `Cx.skel`, `PiK_skel`, and the test map on `Π(K)`:
  `isSrMap_testPi_PiK`.
* `Prescribable/TestMap.lean`: the deleted-product test map `testPi`.
* `Prescribable/Inputs.lean`: `NoCoincidence`, and the statements `MWInput`, `MWPosInput`
  (Skopenkov's theorem, case `∑ dᵢ > (r-1)d`; proved by `mwPosInput`, `MW/Main/LMLFinal.lean`),
  `PerlesSigronInput`, `PorInput`, `OzaydinCyclicInput`, `VolovikovInput`.
* `Combinatorics/Tuple.lean` (`dhat`, `lower`, `Fits`), `Combinatorics/Colorful.lean`
  (`exists_colorful`: colorful partitions with prescribed class sizes).
* [`ColoredTverberg/`](TopComb/ColoredTverberg/README.md): the optimal colored Tverberg theorem
  of Blagojević–Matschke–Ziegler (`optimal_colored_tverberg`), its standard-coloring theorem
  (`bmz_core`), the whole-simplex interface (`bmzInput`), the prime-successor corollary, and
  the factor-two bound for arbitrary multiplicity (`colored_tverberg_two_mul`).
  The proof constructs the reference map, verifies its intersection signs, and evaluates
  the equivariant obstruction on the full rainbow deleted product. The main theorem includes
  `d=0`, arbitrary color types, larger simplices, and maps continuous only on the rainbow complex.

### Equivariant topology: Dold, Özaydin, Volovikov, Avvakumov–Karasev–Skopenkov

* `Prime/`: Dold's theorem for `r` prime (`lemma_9_6_cyclic`, `ozaydinInput_of_prime`,
  `volovikovInput_prime`), the regular embedding `(ℤ/p)^α ↪ 𝔖_r` (`exists_regular_subgroup`),
  and `not_isNConnected_of_map_Wne`.
* `Volovikov/`: Volovikov's theorem `Volovikov.volovikovInput` (characters of elementary abelian
  subgroups, Borel constructions, Künneth, periodicity of `H*(B(ℤ/p); 𝔽_p)`);
  `Volovikov/Ozaydin.lean`: Özaydin's theorem for prime powers `ozaydinInput`, and the
  connectivity lemmas `isConnBelow_succ_iff_isNConnected`, `isNConnected_of_homotopyEquiv`,
  `isNConnected_of_isShellable` (Kozlov).
* `AKS/`: Avvakumov–Karasev–Skopenkov, Theorem 2.2 (`r` not a prime power): `AKS.aksInput`.
* `Cyclic/`: Özaydin's `ℤ/r`-map for composite `r`: `ozaydinCyclicInput`.

### Convex geometry and linear algebra

* `Por/`: Pór's theorem, occurrence direction: `porInput`, `occurs_of_generic`, with universality
  (`universal`, `stage`, `plines`), the finite Ramsey theorem (`ramsey_fin`) and density of
  general position (`dense_generic`); `Por/Occurs.lean`: the limiting argument
  `isClosed_occurs`.
* `LinAlg/GeneralPosition.lean`: equivariant general position.
* `LinAlg/PerlesSigron.lean`: Perles–Sigron, strong general position exists:
  `perlesSigronInput`.

### Simplex maps and fair division

* `FairDivision/Basic.lean`, `Surjectivity.lean`: barycenters and surjectivity of continuous
  face-preserving simplex maps, proved directly from Tau Ceti Brouwer.
* `FairDivision/Weighted.lean`: strict Hall counting for rectangular stochastic matrices
  and positive matchings after any one room is removed.
* `FairDivision/ClosedCover.lean`, `OpenCover.lean`: robust matchings for closed and open
  preference covers, including the empty-set and whole-space distance conventions.
* `FairDivision/Interpolation.lean`, `Sperner.lean`: common barycentric coordinates for
  piecewise affine interpolation, simplex-face cardinality, weighted-labeling surjectivity,
  and the fully labeled facet form of Sperner existence.
* `FairDivision/Demand.lean`: demand sets on the price simplex; every free room is acceptable
  under closed, nonempty, miserly demand (`free_mem_demand`); completing a matching that avoids
  any one room to a permutation (`exists_perm_of_secretive`).
* `FairDivision/KKM.lean`: KKM and dual KKM covers (`IsKKMCover`, `IsDualKKMCover`, faces
  `simplexFace`); the strong colorful KKM theorem and its dual (`strong_colorful_kkm`,
  `strong_dual_colorful_kkm`; arXiv:1701.04955, Theorems 3.6 and 3.8), and the colorful KKM
  theorem (`colorful_kkm`, Gale; ibid., Theorem 3.3) and its dual (`dual_colorful_kkm`). The
  cover sets live in the ambient coordinate space, and closedness is required there.

These modules are in namespace `TopComb.FairDivision` and are used by
[`papers/1702.07325`](../papers/1702.07325/README.md) and `papers/1701.04955` (§3).
`Audit/FairDivision.lean` checks their main results.

### PL topology

* `PL/`: cells and equivariant cellular cochains of `Π_r^{d₁,…,d_r}(K)`, the coboundary
  `cobdry`, general position `IsGP` and strong general position `IsStrongGP`, local signs
  `localSign`, the intersection cochain `phi`; the statements `PLApproxInput`, `ObstructionInput`,
  `FingerMove` and `GlobalDisjunction`; `corollary_5_2`, `exists_noCoincidence_of_phi_eq_zero`.
* `PLApprox/`, `CoreLemma/`: PL approximation in strong general position. The Core Lemma
  (`TransverseInput`, proved by `CoreLemma.coreLemma_dense`), `plApprox_of_transverse`;
  `PLApprox/Unconditional.lean`: `transverseInput`, `plApproxInput`, and the `r`-fold finger move
  `fingerMove_unconditional`.
* `PLGen/`, `RelCore/`: relative general position: the relative Core Lemma `RelCore.relCore`,
  extension into a ball `gpExtendInput` (C4′, `PLGen/C4.lean`) and relative approximation
  `gpApproxRelInput` (C5, `PLGen/C5.lean`).
* `RegNbhd/`: regular neighbourhoods of cone disks: `regNbhdConeInput`.
* `PLTop/`: the finger move (`fingerConstruction`, `fingerMove_of_dc_pl`); global disjunction of
  `r`-fold points (an `r`-fold Whitney trick; Theorem 6.1 of 2612.02152): `GlobalDisjunctionStmt`,
  `globalDisjunctionStmt_of_inputs`, `globalDisjunction_of_inputs`; surgery of intersection
  `surgeryCone` (`PLTop/Surgery/`) and the Whitney move `whitneyCone` (`PLTop/Whitney/`), which are
  Avvakumov–Mabillard–Skopenkov–Wagner, Lemma 2.1 (a), (b), in the forms Theorem 6.1 uses;
  `PLTop/PLKit/`: algebra of PL maps, frames, polygons.

### PL manifolds, unknotting and homotopy

* `PLMfd/`: compact polyhedra and convex cells (`IsConvexCell`), PL maps and PL equivalences of
  subsets of finite-dimensional spaces, PL balls and spheres (`IsPLBallE`, `IsPLSphere`), cones
  and joins, links and their invariance, PL manifolds and their boundaries, collapses, derived
  subdivisions and derived neighbourhoods. It overlaps in part with `PLTop/` and `RegNbhd/`.
* `Unknot/`: Zeeman's unknotting of ball pairs in codimension `≥ 3` in all dimensions
  (`TopComb.MW.unknotBallStmt_all'` assembles it), collars, the PL annulus theorem, the complement
  of a ball in a sphere, and Zeeman's Lemma 23.
* `Homotopy/`: Freudenthal's suspension theorem for spheres (`Homotopy/Freudenthal/`), join
  suspensions, cubes and slabs, low connectivity of products, maps to the off-diagonal
  `OffDiag`; `Homotopy/Backport/`: Tau Ceti files newer than the pin, backported with small
  adaptations (namespace `TauCeti`; see their `NOTICE`).
* `Tverberg/`: the topological Tverberg theorem for prime powers (`topological_tverberg`) and the
  `r`-fold van Kampen–Flores theorem (`van_kampen_flores`); almost
  `r`-embeddings `IsAlmostEmb`, the constraint lemma (`constraint_lemma`), join powers of almost
  embeddings (Blagojević–Frick–Ziegler).
* `Tverberg/Constraints/`: the full constraint method of arXiv:1401.0690:
  unavoidable subcomplexes, weak colored results, sharp uniform and nonuniform dimensions,
  j-wise disjoint partitions, affine constraints for all multiplicities, equal barycentric
  coordinates, and the crosspolytope Borsuk–Ulam corollary. The generic mixed-color and
  colored-dimension deductions take `BMZInput` as a hypothesis, which `TopComb.bmzInput`
  (`ColoredTverberg/Main.lean`) proves for every prime `r`; the numbered results of
  `papers/1401.0690` use it.
  The audit is `Audit/TverbergConstraints.lean`.

### Obstruction theory

* `Obstruction/`: tom Dieck's obstruction theory (II.3.10) for `𝔖_r`-maps on `Π(K)`:
  `obstructionInput`, with `Obstruction.brouwerDegree_eq_interNum`.
* `DiffCochain/`: difference cochains (tom Dieck II.3.14): `differenceCochainInput`.

The files `Audit/*.lean` list these and the other main results, each with a check of its axioms:
one file per area (`Prescribable`, `Equivariant`, `Convex`, `PL`, `Obstruction`, and `Index`,
`Cohomology`, `SphericalCodes` for the part from arXiv:2609.10402, and `MW`, `LML`, `Unknot`, `PLMfd`,
`Homotopy`, `Tverberg` for Skopenkov's theorem and the PL topology it uses, `WeightedVariance`
for the part from arXiv:2512.14934, `FairDivision` for the part from arXiv:1702.07325,
`MotionPlanning`, `HobbyRice` for the part from arXiv:1906.04417, `TverbergConstraints` for the part from
arXiv:1401.0690, and `ColoredTverberg` for the part from arXiv:0910.4987), each importing only
the modules it checks.

## Skopenkov's theorem

`MW/` (namespace `TopComb.MW`) formalizes the removal of `r`-fold intersections in the
`r`-metastable range by Mabillard–Wagner and Skopenkov, and proves `MWPosInput r d` (Skopenkov 2017,
Theorem 4.1, case `w > 0`) for all `r`, `d`, a result that arXiv:2612.02152 cites from the
literature:
`GenPos/` (general position and push-offs), `R2/` (the case `r = 2`), `PLB/`, `LinearFrame/`,
`L4/` (cone-building and cut-down), `LML/` (the relative local model LML(k)), `Global/` (the
globalization) and `Main/` (the endpoints). The PL unknotting used by LML (Hudson's
fixed-boundary product unknotting, ball pairs with a face) is in `Unknot/LML*.lean`, in the
namespace `TopComb.MW.LML` of the rest of LML.

* **Skopenkov's theorem**: `TopComb.mwPosInput : ∀ r d, MWPosInput r d` (`MW/Main/LMLFinal.lean`),
  from the relative local model `TopComb.MW.lmlInput : ∀ k, LMLInput k`
  (`MW/Main/LMLAll.lean`; the statement `LMLInput` is in `MW/LML/Statement.lean`).
* `TopComb.MW.mwPosInput_two` (`MWPosInput 2 d` for every `d`, by a separate proof that does not
  use LML).
* `TopComb.MW.mwPosInput_all_of_lml` (`MWPosInput r d` for all `r`, `d` from `∀ k, LMLInput k`,
  `MW/Main/Final.lean`), the reduction to LML.

The bridge to 2612.02152's own statements (`MWInput` through its split, and its codimension-3
theorems) is in that paper's package, `papers/2612.02152/AdmissiblePrescribable/MWPos/`; the
later strengthenings of the counterexample to the topological Tverberg conjecture (AMSW, AKS) are
in `papers/1502.00947`. The audits are `Audit/{MW,LML,Unknot,PLMfd,Homotopy,Tverberg}.lean`.

## Vendored code

`Vendor/PaperLib/` holds 63 modules copied unmodified from
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) under the Apache
License 2.0 (`Vendor/PaperLib/LICENSE`; provenance in `Vendor/PaperLib/NOTICE`): the simplicial Dold
theorem, indexed-join connectivity, Bárány's colorful Carathéodory theorem, Kozlov's theorem on
shellable complexes and the connectivity of sphere bouquets (commit `e40841e3`), and Brouwer degree,
sphere degree and the Hopf classification theorem (commit `b2c4f738`), and collapses through derived
subdivisions, `AlgebraicTopology/SimplicialComplex/SubdivisionCollapse.lean` (commit `367d5ee4`),
and the Hurwitz–Radon sum-of-squares formula and the hairy ball theorem
(`LinearAlgebra/QuadraticForm/HurwitzRadon.lean`, `AlgebraicTopology/Sphere/RadonHurwitz.lean`,
`AlgebraicTopology/Sphere/HairyBall.lean`, commit `7308d778`, for `papers/2109.05985`), and
metric correspondences and the Kalton–Ostrovskii formulas (`Topology/MetricSpace/Correspondence.lean`,
commit `7308d778`, for `papers/2301.00246`).
They form the Lean library `PaperLib` of this package, with the upstream options.

Everything else here is released under the Apache License 2.0 ([`LICENSE`](LICENSE)).

## Conventions

* Namespace `TopComb`. Declarations that extend another namespace keep it (for example
  `TauCeti.IsPiecewiseAffineOn.min`).
* No `sorry` and no `axiom` declarations. Literature results enter as `Prop`-valued definitions
  named `…Input` (or `SurgeryCone`, `WhitneyCone`, …), used as explicit hypotheses and never as
  axioms. Each of them is proved in the library (for example `MWPosInput` by `mwPosInput`, and
  `BMZInput r d` for prime `r` by `bmzInput`).
* Lean's module system: every file starts with `module`, imports with `public import`, and
  declarations are in an `@[expose] public section`. Options: `autoImplicit = false`,
  `warningAsError = true` (`lakefile.toml`).
* A library module never imports a paper package.
* No package module and no audit file imports the root module `TopComb`; import the specific
  modules you use. The root exists only to build the whole library (`lake build TopComb`):
  importing all of it, with Mathlib and TauCeti, exceeds the memory-map limit of a default Linux
  system (`vm.max_map_count` 65530) when the importing file is not a `module`.
* Doc comments cite where a result was first needed: "[paper, …]" is arXiv:2612.02152, and
  "Blueprint §…" is `papers/2612.02152/docs/blueprint.md`.

### Legacy names

Some names follow the numbering of arXiv:2612.02152:

* `corollary_5_2` (`PL/Moves.lean`): from an equivariant coboundary to a map without `r`-fold
  coincidences, given `FingerMove`;
* `lemma_9_6_cyclic` (`Prime/Ozaydin.lean`): Dold's theorem for `ℤ/p`;
* the module names `PLGen/C4.lean`, `PLGen/C4Aux.lean` and `PLGen/C5.lean`, after the labels C4′
  and C5 of the paper's PL inputs.

## Using the library from a paper package

A paper package lives in `papers/<arXiv id>/` and requires the library by path; all packages
share the package directory `.lake/packages` at the repository root:

```toml
name = "..."
packagesDir = "../../.lake/packages"

[[require]]
name = "topcomb"
path = "../../lib"
```

Start its `lake-manifest.json` from the one of `papers/2612.02152` (a path entry for `topcomb`
and the inherited, pinned Mathlib and TauCeti entries). Do not run `lake update`: it would move
the pins. In Lean, import the modules you use (`TopComb.PLTop.Codim`; not the root `TopComb`, see
"Conventions") and `open TopComb`.

## Adding to the library

* General results (no objects specific to one paper) go here, in the directory of their topic,
  in namespace `TopComb`; results that serve one paper stay in that paper's package.
* Add the module to `TopComb.lean`. Add a `#print axioms` guard for a main result to the file of
  its area in `Audit/` (or a new file there), importing the module that proves it.
* State a literature result that is not proved yet as a `Prop` (`…Input`) and use it as a
  hypothesis.
* Run `scripts/verify.sh` before committing.

## Building and checking

```bash
../scripts/fetch-cache.sh   # prebuilt Mathlib and TauCeti oleans (once)
lake build                  # the library
scripts/verify.sh           # build, axiom audit, kernel replay of every module
```

Without the caches, Lake compiles the needed part of TauCeti (about 700 modules) from source,
which takes hours.

## The part from arXiv:2609.10402

These modules come from the formalization of arXiv:2609.10402 (Frick, Hosseini, Myzelev,
Narnapatti, Vasileuski, *A Topological Figiel–Lindenstrauss–Milman Theorem and its
Applications*, `papers/2609.10402`, namespace `TopologicalFLM`). That paper's numbered theorems
and corollaries, its vertex bounds, the FLM inequality and everything built on it stay in its
package, which requires this library. Doc comments cite the paper as "[2609.10402, Lemma 20]", and
each module's header names the files of that formalization it comes from.

The statements of this part were checked against the paper by AI agents, not line by line by a
human; each module's header names its source.

### Contents

Paths are relative to `TopComb/`.

* `Index/`: the Z/2-index. `Basic.lean` (`IndexLE τ d`, `index τ`), `Sphere.lean` (Borsuk–Ulam:
  `sphere_obstruction`, `index_sphere`; `CoindexGE`, `CoindexGE.le_index`; the radial projection
  `CubeBoundary.radial` from the cube boundary to the sphere), `Antipodal.lean`
  (`Examples.Sphere`, `Examples.RP`, the antipodal double cover), `DoubleCover.lean`
  (`IsDoubleCover`; the index is at most the dimension of a CW model of the base,
  `IsDoubleCover.indexLE_of_cwModel`), `OrbitCover.lean` (orbit spaces of free involutions),
  `Connectivity.lean` (`ConnectedCover.ConnectedBelow`, `ConnectedCover.coindex`), `Signed.lean`
  (signed labels), `FlagComplex.lean` (flag complexes of graphs with a free involution,
  `FlagComplex.Data`, `FlagComplex.complex`), `BoxComplex.lean` (box complexes of graphs:
  `χ(G) ≥ ind + 1 ≥ coind + 1 ≥ ω(G)`, `BoxComplex.coloring_index`, `BoxComplex.clique_coindex`).
* `Rips/`: Vietoris–Rips complexes of spheres. `Basic.lean` (`Rips.Model`, `Rips.vr`),
  `Angular.lean`, and the Adams–Bush–Frick bounds `Rips.packing_coindex` (`Coindex.lean`) and
  `Rips.index_le_covering` (`CoverIndex.lean`).
* `CW/Cells.lean` (cells, vertices, facets of a CW complex), `CW/Hemispheres.lean` (the
  hemisphere CW structure on `Sⁿ`), `Simplicial/Stars.lean` (open vertex stars).
* `Cohomology/`: singular cohomology. `Singular.lean` (`Postnikov.H`, `Postnikov.pull`),
  `Generated.lean` (cup products, classes generated in low degrees), `Powers.lean` (powers of
  classes; `SO n`, `Unitary n`, `SU n`); `ModTwo/` (mod-2 classes `Height.H`, cup powers
  `Height.power` and their vanishing on covers, binomial cup powers); `DoubleCover/` (the
  characteristic class `Height.DoubleCover.w₁` of a principal double cover, its naturality, products
  and powers, and the bound of cup-heights by the index); `Projective/` (the mod-2 cohomology of
  `ℝPᵈ` and detection of `w₁`); `Steenrod/` (Steenrod's higher diagonals, cup-`i` products,
  Steenrod squares `Geometry.CupOne.sq` with `sq_natural`, `sq_self`, `sq_eq_zero_of_lt`,
  `sq_eq_cupIWith`; cup-1 squares and transgression); `DeRham/` (de Rham's theorem for smooth
  singular cochains, `Geometry.DeRham.quasiIso_deRhamIntegration`, and
  `Geometry.deRhamToSingular_wedge`: integration takes wedge products to cup products).
* `Homotopy/`: `Truncated.lean` (`Truncated.IsType`; [2609.10402, Lemma 20]
  `Truncated.precomposition`), `TruncatedAux.lean`, `PostnikovSection.lean` (Postnikov sections
  for all basepoints, `Postnikov.sectionCW`).

`Audit/Index.lean` and `Audit/Cohomology.lean` have a guard for each of these main results.

### Vendored code from 2609.10402

`Vendor/PaperLib/Combinatorics/Configuration/BorsukUlam.lean` (Borsuk–Ulam via Ky Fan's and
Tucker's lemmas, used by `Index/Sphere.lean`) and
`Vendor/PaperLib/Geometry/Manifold/Transversality/MorseGenericity.lean` (generic Morse functions,
used by the paper's Morse step) are unmodified copies from google-deepmind/formal-papers at
`e40841e3` (see `Vendor/PaperLib/NOTICE`). Eight modules adapt TauCeti proofs
(`Homotopy/TruncatedAux.lean`, `Homotopy/PostnikovSection.lean`, `CW/Hemispheres.lean`,
`Index/Connectivity.lean`, `Homotopy/ComplexStiefel.lean`, `Homotopy/UnitaryStability.lean`,
`Homotopy/GrassmannHomotopy.lean`, `Cohomology/Integral/Polarization.lean`); their headers say
which, with TauCeti's attribution.

### Conventions of this part

* Exceptions to the module-system conventions above: some modules
  use `public section` without `@[expose]` (definition bodies are not exported), some imports are
  private (`import` without `public`), and some modules `import all` another library module (for
  example `Cohomology/Steenrod/Squares.lean` imports all of `Cohomology/Steenrod/CupOne.lean`).
  The package of 2609.10402 also `import all`s a few library modules.
* Declarations use the sub-namespaces of the 2609.10402 formalization, except the box and flag
  complexes (see below).

### Namespaces from 2609.10402

The sub-namespaces follow the 2609.10402 formalization: `Height` (mod-2 cohomology, `Height.H`,
`Height.power`, `Height.DoubleCover`), `Geometry` (including `Geometry.CupOne` for cup-`i`
products and Steenrod squares and `Geometry.DeRham`),
`Postnikov` for plain singular cohomology (`Postnikov.H`, `Postnikov.pull`, `Postnikov.cup`),
`Examples` (`Sⁿ`, `ℝPⁿ`), `ConnectedCover`, `Hemispheres`, `Signed`, `Stars`, `OrbitCover`,
`Steenrod`, `Truncated`, `Rips`. The box and flag complexes are in `BoxComplex` and
`FlagComplex` (`TopComb.Box` is unrelated, and Mathlib's `Flag` and `Flag.map` would be ambiguous
under `open TopComb`); the paper's own declarations are under `TopologicalFLM.Box` and
`TopologicalFLM.Flag`.

### Known duplicates

Some notions have more than one definition:

* `simplex K` (`Index/FlagComplex.lean`, the probability simplex in `K → ℝ`), Mathlib's
  `stdSimplex ℝ K` and `Simplex N` (`Basic/Defs.lean`);
* `ConnectedCover.ConnectedBelow` (`Index/Connectivity.lean`), Mathlib's `IsNConnected` and
  PaperLib's `IsConnBelow` (bridged by `isConnBelow_succ_iff_isNConnected`);
* `Examples.Sphere n` (`Index/Antipodal.lean`) and the spheres `SW r d` of `Basic/Defs.lean`.

### Further modules from arXiv:2609.10402

Further general modules from 2609.10402 (129 modules). Paths are relative to `TopComb/`.

* `Cohomology/Integral/`: integral cup products as operators, cup monomials, change of
  coefficients, polarization, the regular-fiber top-homology isomorphism;
  `Cohomology/EulerPeriodicity.lean` (Euler classes and periodicity).
* `Cohomology/Projective/`: the cohomology rings of `ℂPⁿ` and `ℍPⁿ` and their generators,
  tautological lines, hyperplane powers mod 2, products and Segre coordinates, projectivized
  linear maps.
* `Cohomology/Grassmann/`, `Cohomology/Flags/`, `Homotopy/{ComplexStiefel, GrassmannFrames,
  GrassmannHomotopy, GrassmannStability}.lean`: complex Stiefel manifolds, homotopy and
  cohomology of complex and real Grassmannians (presentations, Plücker powers, orientation
  covers), full flag manifolds (`Flags/FullFlags.lean`: a nonzero top product of degree-two
  classes).
* `Cohomology/LieGroups/`, `Homotopy/UnitaryStability.lean`: cohomology of `U(n)`, `SU(n)`,
  `SO(n)` and `Spin(n)` (Bott classes, line rotations, cup-1 squares, the Spin class).
* `Cohomology/{Configurations, ConfigurationQuotients, SphereProducts}.lean`,
  `Cohomology/Dimension/` (cohomological dimension, aspherical spaces, local systems),
  `Cohomology/DeRham/Symplectic.lean`, `Cohomology/Steenrod/CupOneIterates.lean`.
* `Covering/`: pullbacks and classification of principal covers, free actions on spheres, Dold's
  theorem for finite groups (`Covering/FiniteDold.lean`), free G-CW models and cells;
  `CW/FiniteModel.lean` (finite CW models, `Sampling.FiniteModel`).
* `Morse/`: density and stability of Morse functions, superlevel sets and their CW structures,
  index bounds from Morse functions (`Morse/IndexOfSublevel.lean`, `Morse/InvariantIndex.lean`;
  the step of [2609.10402, Lemma 10]).
* `SphericalCodes/`: zonal harmonics, the Delsarte linear programming bound
  (`Zonal.sphere_lp`), the Kabatiansky–Levenshtein bound (`Rips.kabatiansky_levenshtein`,
  `Rips.codeInput`), the Welch bound, caps and coverings of the sphere.
* `Simplicial/VertexComponents.lean`.

`Audit/SphericalCodes.lean` guards `Zonal.sphere_lp`, `Rips.kabatiansky_levenshtein` and
`Rips.codeInput`. Notes:

* The module-system exceptions above apply here too; `Geometry.DegreeThreeOperation.Detected` is
  `@[expose]`, and a few lemmas are public because the paper package uses them
  (`Postnikov.gap_surj`, `Geometry.FlagCup.generated`, `Geometry.exists_su_three`,
  `ConnectedCover.classify_map`, `ConnectedCover.lift_factor`, `Geometry.configuration_cover`,
  `Geometry.area_le`).
* `Cohomology/EulerPeriodicity.lean` uses `ContinuousMap.HomotopyEquiv.isIso_singularCohomologyMap`
  instead of importing `TauCeti.AlgebraicTopology.Cohomology.WeakHomotopyEquivalence`, whose
  `ContinuousMap.IsWeakHomotopyEquivalence.isIso_singularCohomologyMap` clashes with the vendored
  `PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead`.

## Finite weighted variance (arXiv:2512.14934)

`TopComb/Convex/WeightedVariance.lean` provides finite weighted inner-product
identities: expansion about a center, variance, the parallel-axis identity,
and the pairwise squared-distance identity. It also proves the diameter
bound with the diagonal correction `1 - ∑ wᵢ²` and the Cauchy–Schwarz bound
on squared weights. All declarations are in namespace `TopComb.Convex`.

The application to sharp convex-hull proximity and approximate fixed points
is in [`papers/2512.14934`](../papers/2512.14934/README.md).
`Audit/WeightedVariance.lean` guards the transitive axioms of these reusable
lemmas. The module depends only on Mathlib.

## Lifted motion planning (arXiv:1906.04417)

`TopComb/MotionPlanning/` proves the abstract lifted motion-planning theorem of
Frick–Superdock (Theorem 3.5) and its full-planner corollary (Corollary 3.6).
`LiftedSystem.exists_equivariant_sphere_map` constructs equivariant sphere maps,
including the order bounds on positive lifts. The unbundled
`exists_equivariant_sphere_map` has the paper's explicit hypotheses. The corollary
requires an initial point, excluding the empty-space case.

`Basic.lean` proves the shrinking-window continuity argument. `Geometry.lean`,
`GeometryExtra.lean`, and `Extension.lean` implement the sphere-to-ball extension;
`Theorem.lean` proves the induction. `Cap.lean` and `FirstCoordinate.lean` support
the quantitative refinement in Section 5. `BorsukUlam.lean` supplies Euclidean
sphere and finite-dimensional target forms of the vendored theorem in
`PaperLib.Combinatorics.Configuration.BorsukUlam`.

The spheres are the library's `Examples.Sphere n` (`Index/Antipodal.lean`), and
`BorsukUlam.lean` uses the radial projection `CubeBoundary.radial` of
`Index/Sphere.lean`; otherwise these modules depend only on Mathlib and that
PaperLib module, and they use no literature inputs. `Audit/MotionPlanning.lean`
guards the transitive axioms of the public results. The application is
[`papers/1906.04417`](../papers/1906.04417/README.md).

## The Hobby–Rice theorem (from arXiv:1906.04417)

`TopComb/HobbyRice/` (namespace `TopComb`, technical helpers in `TopComb.HobbyRice`) proves the
Hobby–Rice theorem, cited as Theorem 1.1 in arXiv:1906.04417: for `n` real functions integrable
on `[0,1]` there is a `±1`-valued function with at most `n` sign changes that is orthogonal to
all of them. The proof is Pinkus's construction from Borsuk–Ulam
(`MotionPlanning.exists_zero_of_continuous_odd_sphere`).

* `Cuts.lean`: the signed-partition form `exists_signed_integral_partition`, `n + 1` signed
  intervals whose signed integrals sum to zero. A point of `Sⁿ` gives intervals of lengths
  `xᵢ²` with the signs of `xᵢ`; repeated cuts and `n = 0` are allowed.
* `SignChanges.lean`: `AtMostSignChanges h n`, at most `n` changes of value along every
  increasing finite sequence of points of `[0,1]`; a monotone counter bounded by `n` certifies
  it (`atMostSignChanges_of_counter`).
* `SignPrefix.lean`, `StepIntegral.lean`: signs recovered from the parity of preceding changes;
  integration against a step function on the open cells of a monotone partition.
* `Theorem.lean`: `hobby_rice_counter` (a monotone counter `g : ℝ → ℕ` bounded by `n` with
  `∫ fⱼ (-1)^g = 0`, with integrability), `hobby_rice` (the same on `[0,1]`) and
  `hobby_rice_sign` (a measurable `h` with values `±1`, `AtMostSignChanges h n`, every `fⱼ h`
  integrable with integral zero).

`Audit/HobbyRice.lean` guards these four results. The paper package restates the sign-function
form as `NonlinearLL.theorem_1_1`.

## The optimal colored Tverberg theorem (arXiv:0910.4987)

`TopComb/ColoredTverberg/` (namespace `TopComb`) proves the optimal colored Tverberg theorem of
Blagojević–Matschke–Ziegler (*Optimal bounds for the colored Tverberg problem*, J. Eur. Math. Soc.
17 (2015), 739–754, arXiv:0910.4987); its own [README](TopComb/ColoredTverberg/README.md)
describes the proof and the modules.

| Result | Lean name | File |
|---|---|---|
| BMZ, Theorem 2.1: for `r` prime, `N ≥ (r−1)(d+1)` and color classes of size `≤ r−1`, a rainbow Tverberg `r`-partition; continuity only on the rainbow complex, any `d`, any color type | `TopComb.optimal_colored_tverberg` | `Main.lean` |
| The whole-simplex form (Theorem 9.1 of arXiv:1401.0690) | `TopComb.optimal_colored_tverberg_simplex` | `Main.lean` |
| The interface `BMZInput r d`, for every prime `r` | `TopComb.bmzInput` | `Main.lean` |
| BMZ, Theorem 2.2: the standard coloring, `d ≥ 1` | `TopComb.bmz_core` | `Core.lean` |
| BMZ, Corollary 2.3 (prime successor) | `TopComb.colored_tverberg_of_succ_prime` | `Corollaries.lean` |
| BMZ, Corollary 2.4(i): the factor-two bound for every `r ≥ 2` | `TopComb.colored_tverberg_two_mul` | `Bertrand.lean` |

`Audit/ColoredTverberg.lean` guards these and the obstruction-theoretic steps
(`not_isEqCoboundary_bmz`, `not_exists_srMap_bmz`). The application is Section 9 of
[`papers/1401.0690`](../papers/1401.0690/README.md).
