# Neural codes, decidability, and a new local obstruction to convexity

> A. Chen, F. Frick, A. Shiu, *Neural codes, decidability, and a new local obstruction to
> convexity*, SIAM J. Appl. Algebra Geom. 3 (2019),
> [arXiv:1803.11516](https://arxiv.org/abs/1803.11516).

The formalization covers the realizations and obstructions of Sections 2 and 3, including Theorem
3.13, the collapses and local greatness of Section 5, the examples and both appendices. It
includes Lemma 4.2, Theorem 4.3 and Proposition 4.4. Contractibility is undecidable in
dimension four and even in dimension three. Local goodness and good-cover recognition are
undecidable for five-sparse codes. For the sparsity in the cone argument, Proposition 3.10(2)
and general position in Lemma 5.7, see "Differences from the paper".

Lemma 5.17 and Theorem 5.18 use explicit incidence tables. Collapsibility is NP-complete even
in dimension at most three. Local greatness is decidable and NP-hard. For every fixed sparsity
bound of at least five, local greatness is NP-complete. The proofs include Cook–Levin, a
polynomial time construction of the complexes and codes, and polynomial time certificate
verifiers.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`NeuralCodes`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Example 2.4 | `example_2_4` | [`Connected.lean`](NeuralCodes/Connected.lean) |
| Remark 2.5 | `remark_2_5` | [`EmptyWord.lean`](NeuralCodes/EmptyWord.lean) |
| Example 2.10 | `example_2_10` | [`Connected.lean`](NeuralCodes/Connected.lean) |
| Remark 2.12 | `Realization.inter_nonempty_iff` | [`Realization.lean`](NeuralCodes/Realization.lean) |
| Proposition 2.13 (Hatcher, cited) | `AbstractSimplicialComplex.nerveHomotopyEquiv_of_t2`, `AbstractSimplicialComplex.nerveHomotopyEquiv_of_pseudoMetric` | [`HomotopyNerve.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/HomotopyNerve.lean) |
| Definition 2.14, independence of the realization | `Code.locallyGood_iff`, `Realization.localObstruction_iff` | [`Realization.lean`](NeuralCodes/Realization.lean) |
| Proposition 2.15 | `proposition_2_15`, `Code.IsConvex.isGoodCover`, `Code.IsGoodCover.locallyGood`, `Code.IsConvex.locallyGood`, `Realization.isContractible_link` | [`GoodCover.lean`](NeuralCodes/GoodCover.lean) |
| Proposition 2.16 (Lienkaemper–Shiu–Woodstock) | `proposition_2_16` | [`Nonconvex.lean`](NeuralCodes/Nonconvex.lean) |
| After Proposition 2.16, closed realization | `closed_example_2_16` | [`ClosedExample.lean`](NeuralCodes/ClosedExample.lean) |
| Proposition 2.18 | `proposition_2_18`, `proposition_2_18_inter` | [`Mandatory.lean`](NeuralCodes/Mandatory.lean) |
| Proposition 2.19 | `proposition_2_19`, `Code.IsGoodCover.isConnected` | [`Connected.lean`](NeuralCodes/Connected.lean) |
| Proposition 3.2 | `proposition_3_2`, `codeComplexRealization` | [`CodeComplex.lean`](NeuralCodes/CodeComplex.lean) |
| Remark 3.3, the sets `V_1` and `⋃ V_i` of Examples 3.5 and 3.6 are not closed | `remark_3_3` | [`CodeComplex.lean`](NeuralCodes/CodeComplex.lean) |
| Examples 3.5 and 3.6, local goodness | `example_3_5`, `example_3_6` | [`Chambers.lean`](NeuralCodes/Chambers.lean) |
| Examples 3.5 and 3.6, the comparison after them (`V_3` of Example 3.6 is not connected) | `examples_3_5_3_6_codeV` | [`CodeComplex.lean`](NeuralCodes/CodeComplex.lean) |
| Lemma 3.7 | `lemma_3_7` | [`CodeComplex.lean`](NeuralCodes/CodeComplex.lean) |
| Proposition 3.9 | `proposition_3_9` | [`Chambers.lean`](NeuralCodes/Chambers.lean) |
| Proposition 3.10(1) | `proposition_3_10`, `proposition_3_10_erase` | [`Chambers.lean`](NeuralCodes/Chambers.lean) |
| Proposition 3.10(2), the code `{123, 1, ∅}` | `proposition_3_10_two_code310` | [`Chambers.lean`](NeuralCodes/Chambers.lean) |
| Remark after Question 3.12, closures | `closure_code312` | [`Chambers.lean`](NeuralCodes/Chambers.lean) |
| Theorem 3.13 | `theorem_3_13`, `Code.ContainsMandatory.isGoodCover` | [`GoodRealization.lean`](NeuralCodes/GoodRealization.lean) |
| Proposition 3.14 | `proposition_3_14` | [`Embedding.lean`](NeuralCodes/Embedding.lean) |
| Lemma 4.2 (Tancer) | `lemma_4_2` | [`RecognitionHardness.lean`](NeuralCodes/RecognitionHardness.lean) |
| Theorem 4.3 | `theorem_4_3`, `theorem_4_3_six`, `theorem_4_3_cover` | [`RecognitionHardness.lean`](NeuralCodes/RecognitionHardness.lean) |
| Lemma 4.2 and Theorem 4.3, promised inputs | `Hardness.exact_promise`, `Hardness.cone_promise` | [`PromisedInstances.lean`](NeuralCodes/PromisedInstances.lean) |
| Theorem 4.3, the reduction | `theorem_4_3_reduction`, `coneCode_isSparse`, `exists_card_eq_of_mem` | [`Reductions.lean`](NeuralCodes/Reductions.lean) |
| Theorem 4.3, effective reduction | `lemma_4_2_iff_theorem_4_3` | [`ExactDimension.lean`](NeuralCodes/ExactDimension.lean) |
| Theorem 4.3, good-cover formulation | `theorem_4_3_goodCover` | [`Recognition.lean`](NeuralCodes/Recognition.lean) |
| Theorems 4.3 and 5.18, machine | `length_coneTape`, `coneMachine_run`, `coneMachine_time`, `coneTapePolyTime` | [`ConeMachine.lean`](NeuralCodes/ConeMachine.lean) |
| Theorems 4.3 and 5.18, correctness | `coneTape_correct` | [`Incidence.lean`](NeuralCodes/Incidence.lean) |
| Theorems 4.3 and 5.18, polynomial time | `theorem_4_3_polyTime`, `theorem_5_18_polyTime` | [`PolynomialReduction.lean`](NeuralCodes/PolynomialReduction.lean) |
| Proposition 4.4 | `proposition_4_4`, `locallyGreatDecide_eq_true_iff_locallyGood` | [`Graphs.lean`](NeuralCodes/Graphs.lean) |
| Proposition 4.4, lists of codewords | `recognizeGreat_iff_locallyGood` | [`Recognition.lean`](NeuralCodes/Recognition.lean) |
| Example 5.3 | `example_5_3`, `example_5_3_elemDCollapse` | [`Examples.lean`](NeuralCodes/Examples.lean) |
| Example 5.4 | `example_5_4` | [`Examples.lean`](NeuralCodes/Examples.lean) |
| Lemma 5.5 | `lemma_5_5`, `lemma_5_5_contractible` | [`Collapse.lean`](NeuralCodes/Collapse.lean) |
| Lemma 5.6 | `lemma_5_6` | [`Collapse.lean`](NeuralCodes/Collapse.lean) |
| Lemma 5.7 (Wegner), general position | `HalfSpaces.lemma_5_7` | [`Sweep.lean`](NeuralCodes/Sweep.lean) |
| Lemma 5.9 | `lemma_5_9`, `lemma_5_9_collapsible` | [`Approx.lean`](NeuralCodes/Approx.lean) |
| Theorem 5.10 | `theorem_5_10` | [`LocallyGreat.lean`](NeuralCodes/LocallyGreat.lean) |
| Corollary 5.12 | `corollary_5_12`, `Code.IsConvex.locallyGreat`, `Code.LocallyGreat.locallyGood`, `Code.LocallyGreat.containsMandatory` | [`LocallyGreat.lean`](NeuralCodes/LocallyGreat.lean) |
| Example 5.13, locally great | `example_5_13`, `example_5_13_containsMandatory` | [`Examples.lean`](NeuralCodes/Examples.lean) |
| Example 5.13, non-convexity | `example_5_13_not_isConvex`, `example_5_13_locallyGreat_not_isConvex` | [`Nonconvex.lean`](NeuralCodes/Nonconvex.lean) |
| Example 5.14 | `example_5_14` | [`Examples.lean`](NeuralCodes/Examples.lean) |
| Lemma 5.17, certificates | `CollapseCert.paperCollapsible_iff_certificate` | [`CollapseCertificate.lean`](NeuralCodes/CollapseCertificate.lean) |
| Lemma 5.17, ordered free pairs | `OrderCert.collapsible_iff`, `OrderCert.Valid.length_eq` | [`CollapseOrder.lean`](NeuralCodes/CollapseOrder.lean) |
| Lemma 5.17, NP on valid tables | `lemma_5_17_inNP` | [`OrderMachine.lean`](NeuralCodes/OrderMachine.lean) |
| Lemma 5.17, NP on arbitrary strings | `lemma_5_17_verifier`, `lemma_5_17_language_inNP` | [`CollapseNP.lean`](NeuralCodes/CollapseNP.lean) |
| Lemma 5.17, executable verifier | `OrderCert.verify_polyTime`, `OrderCert.collapsibleTapes_iff` | [`OrderRun.lean`](NeuralCodes/OrderRun.lean) |
| Lemma 5.17, reduction from 3-SAT | `SAT.numbered_iff`, `SAT.formulaTape_correct`, `SAT.formulaTape_iff` | [`Satisfiability.lean`](NeuralCodes/Satisfiability.lean) |
| Theorem 5.18, reduction from 3-SAT | `SAT.formulaCode_iff`, `SAT.formulaCode_sparse`, `SAT.formulaTape_cone` | [`Satisfiability.lean`](NeuralCodes/Satisfiability.lean) |
| Lemma 5.17 and Theorem 5.18, binary inputs | `SAT.toCollapse_correct`, `SAT.toCollapse_dim`, `SAT.toGreat_correct`, `SAT.toGreat_sparse` | [`BinaryReduction.lean`](NeuralCodes/BinaryReduction.lean) |
| Lemma 5.17, hardness criterion | `Cook.lemma_5_17_iff` | [`Hardness.lean`](NeuralCodes/Hardness.lean) |
| Lemma 5.17 and Theorem 5.18, joint hardness criterion | `Cook.hardness_pair_iff` | [`Hardness.lean`](NeuralCodes/Hardness.lean) |
| Lemma 5.17 and Theorem 5.18, polynomial size tables | `Cook.VerifierNP.small_tables` | [`SmallTables.lean`](NeuralCodes/SmallTables.lean) |
| Lemma 5.17 (Tancer), NP-completeness | `lemma_5_17` | [`TableHardness.lean`](NeuralCodes/TableHardness.lean) |
| Theorem 5.18, decidability and NP-hardness | `theorem_5_18` | [`TableHardness.lean`](NeuralCodes/TableHardness.lean) |
| Theorem 5.18, decidability | `locallyGreatDecide_eq_true_iff` | [`Decide.lean`](NeuralCodes/Decide.lean) |
| Theorem 5.18, reduction | `theorem_5_18_reduction` | [`Reductions.lean`](NeuralCodes/Reductions.lean) |
| Theorem 5.18, lists of codewords | `theorem_5_18_primrec`, `recognizeGreat_iff` | [`Recognition.lean`](NeuralCodes/Recognition.lean) |
| Section 6, `3`-sparse codes | `proposition_4_4`, `collapsible_of_isContractible_of_card_le_two` | [`Graphs.lean`](NeuralCodes/Graphs.lean) |
| Lemma A.1 | `lemma_A_1` | [`CodeComplex.lean`](NeuralCodes/CodeComplex.lean) |
| Lemma A.2 | `lemma_A_2`, `map_nerve_starCover`, `nonempty_homotopyEquiv_oc` | [`CodeComplex.lean`](NeuralCodes/CodeComplex.lean) |
| Proposition A.3 | `proposition_A_3`, `contractibleSpace_oc_sdiff` | [`CodeComplex.lean`](NeuralCodes/CodeComplex.lean), [`OrderComplex.lean`](NeuralCodes/OrderComplex.lean) |
| Remark 5.2, Proposition B.2 | `proposition_B_2` | [`Collapse.lean`](NeuralCodes/Collapse.lean) |

**Not formalized:** The first sentence of Remark 3.3 compares the sets `V_i` with subcomplexes
of `|Δ(C)|` informally. The non-closed sets of its examples are formalized. Also omitted are
Remark 3.8 on the proof of Proposition 3.2, Remarks 3.4, 5.8 and
5.16 on related work, Questions 3.12, 4.5 and 5.15 (open or answered elsewhere), the discussion
of neural ideals, three-sparse convexity and closed realizations in Section 6, and the pictures
of Examples 3.5, 3.6 and 3.11. The remark after Proposition 4.4 on four-sparse codes is not
addressed: with the cone construction, contractibility in dimension three gives sparsity five
(Theorem 4.3), so four-sparse codes would need dimension two.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| code (Definition 2.1(1)) | `Code` | [`Basic.lean`](NeuralCodes/Basic.lean) |
| realization (Definition 2.1(2), Remark 2.2) | `Realization` | [`Realization.lean`](NeuralCodes/Realization.lean) |
| convex, good-cover code (Definition 2.3(1), (2)) | `Code.IsConvex`, `Code.IsGoodCover` | [`Realization.lean`](NeuralCodes/Realization.lean) |
| connected code (Definition 2.3(3)) | `Code.IsConnected` | [`Connected.lean`](NeuralCodes/Connected.lean) |
| restriction of a complex to a face (Definition 2.7) | `TopComb.Nerve.fullSub` | [`MappingCylinder.lean`](../../lib/TopComb/Nerve/MappingCylinder.lean) |
| link `Lk_σ(Δ)` (Definition 2.7) | `PreAbstractSimplicialComplex.link` | [`LinkStar.lean`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/AlgebraicTopology/SimplicialComplex/LinkStar.lean) |
| cone code `cone_v(Δ) ∖ {v}` (Definition 2.8) | `coneCode` | [`Reductions.lean`](NeuralCodes/Reductions.lean) |
| simplicial complex `Δ(C)` (Definition 2.9) | `Code.complex` | [`Basic.lean`](NeuralCodes/Basic.lean) |
| open face `int(σ)`, realization `|Σ|` (Section 3.1) | `faceInterior`, `geomReal` | [`CodeComplex.lean`](NeuralCodes/CodeComplex.lean) |
| code-complex realization (Definition 3.1) | `codeV` | [`CodeComplex.lean`](NeuralCodes/CodeComplex.lean) |
| open star `St_{v(τ)}(Σ')` in the barycentric subdivision (Appendix A) | `subdivStar`, `starCover` | [`CodeComplex.lean`](NeuralCodes/CodeComplex.lean) |
| nerve of a family of sets (Definition 2.11) | `nerveSets` | [`Approx.lean`](NeuralCodes/Approx.lean) |
| local obstruction, locally good (Definition 2.14) | `Realization.LocalObstruction`, `Code.IsLocalObstruction`, `Code.LocallyGood` | [`Realization.lean`](NeuralCodes/Realization.lean) |
| mandatory face (Definition 2.17) | `mandatory`, `Code.ContainsMandatory` | [`Basic.lean`](NeuralCodes/Basic.lean) |
| `k`-sparse code (Definition 4.1) | `Code.IsSparse` | [`Basic.lean`](NeuralCodes/Basic.lean) |
| elementary (`d`-)collapse, collapsible (Definition 5.1) | `ElemDCollapse`, `ElemCollapse`, `PaperCollapsible` | [`Basic.lean`](NeuralCodes/Basic.lean) |
| polytopes of Lemma 5.7, general position | `HalfSpaces`, `HalfSpaces.GP`, `HalfSpaces.nerve` | [`Sweep.lean`](NeuralCodes/Sweep.lean) |
| locally great (Definition 5.11) | `Code.LocallyGreat` | [`Basic.lean`](NeuralCodes/Basic.lean) |
| collapse through free pairs (Definition B.1) | `PreAbstractSimplicialComplex.Collapsible` | [`Collapse/Basic.lean`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/AlgebraicTopology/SimplicialComplex/Collapse/Basic.lean) |
| Recognition on labelled lists | `wordSet`, `listComplex`, `goodLists`, `contractibleDim`, `sparseGood` | [`ListModel.lean`](NeuralCodes/ListModel.lean) |
| Local greatness on lists | `greatLists` | [`ComputableGreat.lean`](NeuralCodes/ComputableGreat.lean) |
| Explicit complexes of dimension `d` | `exactContractible` | [`ExactDimension.lean`](NeuralCodes/ExactDimension.lean) |
| Incidence tables | `incidenceRow`, `Encodes` | [`Incidence.lean`](NeuralCodes/Incidence.lean) |
| Polynomial time reductions | `PolyReduces` | [`PolynomialReduction.lean`](NeuralCodes/PolynomialReduction.lean) |
| Collapse certificate and verification | `CollapseCert.Steps`, `CollapseCert.verify` | [`CollapseCertificate.lean`](NeuralCodes/CollapseCertificate.lean) |
| Ordered free pairs | `OrderCert.Valid` | [`OrderSpec.lean`](NeuralCodes/OrderSpec.lean) |
| Input and certificate encoding | `OrderCert.pack`, `OrderCert.ProofTape` | [`OrderTape.lean`](NeuralCodes/OrderTape.lean) |
| NP on valid tables | `TableNP` | [`OrderMachine.lean`](NeuralCodes/OrderMachine.lean) |
| NP and the collapsibility language | `InNP`, `collapsibleTapes` | [`CollapseNP.lean`](NeuralCodes/CollapseNP.lean) |
| Boolean verifier | `OrderCert.verify` | [`OrderRun.lean`](NeuralCodes/OrderRun.lean) |
| Three literals per clause | `SAT.Formula`, `SAT.Satisfiable`, `SAT.Gate`, `SAT.Wire`, `SAT.Vertex` | [`Network.lean`](NeuralCodes/Network.lean) |
| Variable complexes | `SAT.ball`, `SAT.side`, `SAT.equator`, `SAT.signal` | [`Switch.lean`](NeuralCodes/Switch.lean) |
| Disk with a specified boundary walk | `SAT.DiskData`, `SAT.disk` | [`Disk.lean`](NeuralCodes/Disk.lean) |
| Complex of a formula | `SAT.network` | [`Circuit.lean`](NeuralCodes/Circuit.lean) |
| Finite vertex set and size bounds | `SAT.vertices`, `SAT.vertexBound`, `SAT.faceBound` | [`CircuitSize.lean`](NeuralCodes/CircuitSize.lean) |
| Face enumeration and cone code | `SAT.numberedFaces`, `SAT.formulaCode` | [`FastCode.lean`](NeuralCodes/FastCode.lean) |
| Face table of a formula | `SAT.formulaTape` | [`Satisfiability.lean`](NeuralCodes/Satisfiability.lean) |
| Binary 3-SAT and the two output tapes | `SAT.encode`, `SAT.decode`, `SAT.threeSAT`, `SAT.toCollapse`, `SAT.toGreat` | [`BinaryReduction.lean`](NeuralCodes/BinaryReduction.lean) |
| Binary verifiers and joint inputs | `Cook.VerifierNP`, `Cook.joint` | [`Checker.lean`](NeuralCodes/Checker.lean) |
| Nondeterministic stack machines | `Cook.NMachine`, `Cook.NMachine.Accepts` | [`Tableau.lean`](NeuralCodes/Tableau.lean) |
| Local constraints on square tableaux | `Cook.System`, `Cook.Tiles` | [`Tiling.lean`](NeuralCodes/Tiling.lean) |
| Polynomial time reductions and hardness | `Cook.Reduces`, `Cook.Hard`, `Cook.TableHard` | [`CookLevin.lean`](NeuralCodes/CookLevin.lean) |
| Assignment checker | `Cook.Cert.Accept` | [`SatTest.lean`](NeuralCodes/SatTest.lean) |
| Cursor programs | `Cook.Ctx`, `Cook.Test`, `Cook.Write` | [`Cursor.lean`](NeuralCodes/Cursor.lean) |
| Four-column test | `Cook.QuadTest` | [`FacePrinter.lean`](NeuralCodes/FacePrinter.lean) |
| Formula indexed by positions | `Cook.padFormula` | [`PadFormula.lean`](NeuralCodes/PadFormula.lean) |
| Gate walk with equal length blocks | `SAT.uniformWalk` | [`UniformWalk.lean`](NeuralCodes/UniformWalk.lean) |
| Numbering of the columns | `Cook.Ink`, `Cook.column` | [`Column.lean`](NeuralCodes/Column.lean) |
| Complex and face test | `Cook.tableComplex`, `Cook.query` | [`NetworkTable.lean`](NeuralCodes/NetworkTable.lean) |
| Polynomial time face table | `Cook.faceOutput` | [`QueryMachine.lean`](NeuralCodes/QueryMachine.lean) |
| Bounded recognition problems | `collapseThree`, `greatnessFive` | [`TableHardness.lean`](NeuralCodes/TableHardness.lean) |
| Joint link certificate | `LinkCert.select`, `LinkCert.group`, `LinkCert.Good`, `LinkCert.Accept` | [`LinkCertificate.lean`](NeuralCodes/LinkCertificate.lean) |
| Sparse table syntax | `OrderCert.sparseShape` | [`SparseSyntax.lean`](NeuralCodes/SparseSyntax.lean) |
| Local greatness at fixed sparsity | `sparseGreat` | [`SparseGreat.lean`](NeuralCodes/SparseGreat.lean) |
| Counter programs | `Counter.Store`, `Counter.Cmd`, `Counter.Exec` | [`CounterCmd.lean`](NeuralCodes/CounterCmd.lean) |
| Machines with finitely many labels | `Counter.Instr`, `Counter.Stops` | [`CounterMachine.lean`](NeuralCodes/CounterMachine.lean) |
| Arithmetic transitions | `Counter.tick`, `Counter.Finishes` | [`ArithmeticStep.lean`](NeuralCodes/ArithmeticStep.lean) |
| Group relations for affine rules | `Counter.Rule`, `Counter.Model`, `Counter.Invariant` | [`Rule.lean`](NeuralCodes/Rule.lean) |
| Marker and translation letters | `Counter.Gen`, `Counter.rels`, `Counter.standard` | [`RulePresentation.lean`](NeuralCodes/RulePresentation.lean) |
| Word problem | `Counter.TrivialWord`, `Counter.markerWord` | [`RuleWords.lean`](NeuralCodes/RuleWords.lean) |
| Halting at zero | `Counter.Halts` | [`WordProblem.lean`](NeuralCodes/WordProblem.lean) |
| Two copies of a group presentation | `Rabin.glue`, `Rabin.relations` | [`Rabin.lean`](NeuralCodes/Rabin.lean) |
| Presentation with centrality relations | `Rabin.centralize`, `Rabin.cover` | [`CentralRel.lean`](NeuralCodes/CentralRel.lean) |
| Triviality of a presentation | `Rabin.Trivial` | [`GroupTriviality.lean`](NeuralCodes/GroupTriviality.lean) |
| Indexed identities | `Rabin.Factor`, `Rabin.signedCount`, `Rabin.productWord` | [`IdentityWord.lean`](NeuralCodes/IdentityWord.lean) |
| Signed multiplicities | `Rabin.UnitIdentity` | [`IdentityFamily.lean`](NeuralCodes/IdentityFamily.lean) |
| Evaluation in abelian groups | `Rabin.ExactCochains` | [`PresentationCochains.lean`](NeuralCodes/PresentationCochains.lean) |
| Presentation family | `Rabin.Family`, `Rabin.SplitsCentral` | [`PresentationFamily.lean`](NeuralCodes/PresentationFamily.lean) |
| Realization in bounded dimension | `Rabin.RealizedAt` | [`PresentationReduction.lean`](NeuralCodes/PresentationReduction.lean) |
| List of relators | `Cells.Input`, `Cells.rels` | [`CellLayout.lean`](NeuralCodes/CellLayout.lean) |
| Presentation complex | `Cells.rows` | [`CellRows.lean`](NeuralCodes/CellRows.lean) |
| Simple connectivity | `Cells.Simple` | [`CellRealization.lean`](NeuralCodes/CellRealization.lean) |
| Integral chains and splittings | `Cells.Chains`, `Cells.Splitting` | [`CellContraction.lean`](NeuralCodes/CellContraction.lean) |
| Signed face lists | `Cells.Terms`, `Cells.value` | [`ChainLists.lean`](NeuralCodes/ChainLists.lean) |
| Maps of chains | `Cells.Table`, `Cells.applyTable` | [`ChainMatrix.lean`](NeuralCodes/ChainMatrix.lean) |
| Enlargement certificate | `Cells.Certificate`, `Cells.Check`, `Cells.Completion` | [`CellCompletion.lean`](NeuralCodes/CellCompletion.lean) |
| Polygon fillings | `Cells.Fill` | [`Polygon.lean`](NeuralCodes/Polygon.lean) |
| Basis of tetrahedron boundaries | `Cells.BoundaryBasis` | [`TetraChains.lean`](NeuralCodes/TetraChains.lean) |
| Recognition promises | `Hardness.Exact`, `Hardness.OneMissing` | [`PromisedInstances.lean`](NeuralCodes/PromisedInstances.lean) |
| Grid witnesses for contractions | `Grid.cube`, `Grid.Node`, `Grid.Witness` | [`Grid.lean`](NeuralCodes/Grid.lean) |
| Search for a contraction | `Grid.trial`, `Grid.search`, `Grid.searchLinks` | [`GridSearch.lean`](NeuralCodes/GridSearch.lean) |
| Bounds on grid resolution | `Grid.Bounds` | [`GridResolution.lean`](NeuralCodes/GridResolution.lean) |
| Local greatness certificate and verification | `GreatCert.Witness`, `GreatCert.verify` | [`GreatCertificate.lean`](NeuralCodes/GreatCertificate.lean) |

**Complexes.** Complexes are Mathlib's precomplexes `PreAbstractSimplicialComplex`, whose faces
are the nonempty faces of the paper's complexes; the void complex is `⊥`. Links and collapses
through free pairs are TauCeti's, and a precomplex is contractible when its polyhedron
`TopComb.Nerve.Poly` is. The link of a facet is void and not contractible, so facets are
mandatory, as in the paper.

**Realizations.** A realization in `ℝ^d` consists of a stimulus space `X ⊆ ℝ^d` and sets
`U i ⊆ X`; open, convex and connected realizations ask that the sets `U i` be open, convex or
connected as subsets of `ℝ^d`. A code is locally good when no realization by open sets has a
local obstruction; by `Code.locallyGood_iff` this does not depend on the realization. This
convention is confirmed by the author.

**Geometric realizations.** A complex `Σ` on `[n]` is realized in the standard simplex of `ℝ^n`
in barycentric coordinates: `int(σ)` is the set of points of the simplex whose positive
coordinates are exactly `σ`, and `|Σ|` is the union of the sets `int(σ)`, `σ ∈ Σ`; it is homotopy
equivalent to the polyhedron of `Σ` (`nonempty_homotopyEquiv_geomReal`). The barycentric
subdivision `Σ'` has the same polyhedron, and the open star `St_{v(τ)}(Σ')` is the set of points
of `|Σ|` of which `τ` is a superlevel set `{i | x_i ≥ c}`, `c > 0` (`mem_subdivStar_iff`).

**Faces.** The faces `σ` in Definitions 2.14, 2.17 and 5.11 and in Theorem 5.10 are nonempty, and
in Definition 2.14 `σ` is a face of `Δ(C)` disjoint from `τ`. This convention is confirmed by the
author.

**Lists of labels.** A row lists the active neurons of a word. Order, repeated words and
repeated labels do not affect the code. Every list represents a code on some `Fin n`
(`exists_numbering`). The predicates `goodLists` and `greatLists` agree with the geometric and
combinatorial definitions under every injective labelling (`goodLists_iff` and
`greatLists_iff_locallyGreat`). The same rows can generate a simplicial complex by downward
closure. The predicate `contractibleDim d` requires dimension at most `d`. The predicate
`exactContractible d` requires dimension exactly `d` and a list of all nonempty faces.
Inputs outside these bounds are rejected.

**Incidence tables.** Each row has one bit per neuron and a delimiter. A table has at least one
row. Rows can repeat and columns can be all zero. The input to the cone machine lists all
nonempty faces of a nonvoid complex. The machine appends a zero bit to each row in one copy
and a one bit in the other. These are all the nonempty words of the cone code. Removing the
empty word preserves local goodness and local greatness (`Code.locallyGood_iff_of_erase_eq`,
`Code.locallyGreat_iff_of_erase_eq`). On `n` symbols with `r` delimiters, the machine writes
`2(n + r)` symbols in `3n + 3` steps of Mathlib's
`Turing.FinTM2`. `PolyReduces` requires valid output on every input and finite alphabets on all
stacks. The polynomial time statements concern explicit face tables. Enumerating the faces from
generators can increase the input size exponentially.

**Polynomial time verification.** A certificate lists both faces of each free pair side by side
in removal order, followed by the final vertex written twice. Each input face must occur, each
certificate face must be in the input, and the lower face of an earlier pair must have no coface
in a later row. For `r` distinct faces, a valid certificate has `(r + 1)/2` rows. The two bits in
a column form one symbol in a fixed finite alphabet. The certificate uses at most as many symbols
as the input. The joint encoding `OrderCert.pack` has two extra markers and is injective in the
input and certificate together.

**Validity of tables.** `TableNP` specifies the verifier on the valid instances of a decision
problem. `InNP` specifies its behavior on every input string. The language `collapsibleTapes`
rejects unequal row widths, empty faces, missing delimiters and violations of downward closure. A
third cursor checks each one-vertex deletion. `OrderCert.verify_polyTime` gives a machine for the
Boolean test on all words. Every stack, including each work stack, has a finite alphabet.

**Sparse tables.** The input to `sparseGreat k` lists codewords with at most `k` active neurons
each. An all-zero row represents the empty codeword. A single delimiter represents a table of
width zero with one such row. A string with no rows is invalid. The input to `collapseThree`
must be a face table with at most four active vertices per row. Both languages reject
malformed tables and violations of the size bound.

**Formulas with three literals per clause.** An element of `SAT.Formula m n` gives the literals of
`n` clauses on `m` variables. A literal is a variable and the Boolean value that satisfies
it. Repetition is allowed. The empty conjunction is true. The complex `SAT.numbered φ` uses
one index for each vertex of `SAT.network φ`. Its nonempty faces form `SAT.numberedFaces φ`.
The tape `SAT.formulaTape φ` lists their incidence vectors in lexicographic order, with a
delimiter after each row. The cone code `SAT.formulaCode φ` includes the empty word. Applying
`coneTape` to the face table omits the empty word, which preserves local greatness.

**Binary inputs.** `SAT.encode` writes a natural number as that many ones followed by a zero.
The first number is the variable count. The remaining numbers occur in triples, one per
clause. The number for a literal is twice its zero-based variable index plus the value that
satisfies it, with false represented by zero and true by one. `SAT.decode` rejects incomplete
blocks, missing headers, incomplete triples and indices outside the variable set.
`SAT.threeSAT` consists of the encodings of satisfiable formulas. On a malformed string
`SAT.toCollapse` and `SAT.toGreat` use two opposing unit clauses written with repeated literals.

**Binary verifiers.** In `Cook.VerifierNP L`, a polynomial time machine reads the input
bits, a delimiter and the certificate bits. Every accepted certificate implies membership
in `L`. Each member has an accepted certificate of length at most a polynomial in the input
length. The time bound uses the entire joint input length and applies to all strings.
`Cook.Hard` uses polynomial time many-one reductions from every such `L`. The variant
`Cook.TableHard` requires a valid output table for every string, including negative instances.
Both definitions use Mathlib's `TM2ComputableInPolyTime` with finite stack alphabets.

**Finite presentations.** A signed word on `I` is a list of pairs in `I × Bool`. A true sign
denotes the generator and a false sign its inverse. `Counter.TrivialWord S w` tests the image
of `w` in Mathlib's `PresentedGroup S`. In `Rabin.Trivial` the input lists the relators and
the question is whether every element of the group equals the identity. The input words
can have arbitrary lengths. The reductions use Mathlib's primitive recursive and computable
functions on encoded data.

**Identities among relators.** The generators have labels in a finite type `I`. A relator
index in `Fin k ⊕ I` labels a commutator on the left or a gluing word on the right. An
identity lists conjugating words, relator indices and signs. The product of the signed
conjugates must reduce to the empty word in the free group. The signed counts record
positive occurrences minus negative occurrences separately at each index, even when
different indices denote the same word.

**Enlargement certificates.** A signed face list represents an integral chain. Each row gives
a list of vertices and a sign. Equal faces combine with their signs, even when the vertex
orders differ. A table specifies the images of individual faces under a linear map. The test
in degree `j` checks `∂H + L∂ = id` on the `j`-faces and checks that `H` takes values in
chains on the complex. A certificate consists of an expansion of the input, a second complex
with the same two-skeleton as the expansion, and a pair of tables for each of degrees two
and three. The second complex has dimension at most three.

**Recognition promises.** `Hardness.Exact d L` requires a list of all nonempty faces of a
complex of dimension exactly `d`. In `Hardness.OneMissing k L` the largest codeword has
`k + 1` elements and the only nonempty face missing from the code is `{0}`. The empty word
plays no role in the test.

**Contraction grids.** In `Grid.cube K`, points have coordinates in `[0,1]`, maximum coordinate
one and positive support in `K`. For an integer `m > 0`, label the grid of spacing `1/m` on this
space times the unit interval by vertices of `K`. At time zero each label must be in the
corresponding support. At time one all labels must be the same vertex. Around each grid point the
labels within two steps in each coordinate, including time, must lie in a common face. A
contraction supplies such a labelling for sufficiently fine grids. In the reverse direction
continuous weights interpolate the labels. The search for a certificate terminates exactly on
contractible inputs. On a negative input it runs indefinitely.

**Indexed certificates.** Each free pair is specified by its indices in the face table.
A table of `m` rows requires at most `(3m + 2)(m + 1)` face comparisons to check a certificate.
For local greatness, there is one certificate per missing face. For `m` words of length at most
`k`, put `B = m(2^k − 1)`. Accepted certificates use at most `B^2` indices and separators.
The verifier uses at most `Bm + B(B(m + 1) + (3B + 2)(B + 1))` face comparisons. This counts
tests of equality, containment, disjointness and singleton size. It excludes the cost of
enumerating sublists, manipulating indices and comparing individual labels.

## Differences from the paper

**Definition 2.3(2).** A good cover (`Code.IsGoodCover`) consists of open sets whose nonempty
intersections are contractible; a good cover may have empty receptive fields, as the paper
implicitly does. A code with a neuron in no codeword, such as `{∅}` on one neuron, is locally
good, and its realizations have an empty receptive field, so Theorem 3.13 uses this convention. This
convention is confirmed by the author.

**Definition 2.3(3).** A connected realization uses preconnected sets (`IsPreconnected`), so that
an empty receptive field counts as connected. This convention is confirmed by the author.

**Propositions 3.9 and 3.10.** The chamber `R_σ` is the region of `ℝ^n` whose positive
coordinates are exactly those in `σ` (`chamber`); the paper's chambers lie on the hyperplane
`∑ λ_i = 1`. Proposition 3.9 realizes `C ∖ {∅}` with stimulus space `⋃ W_i`
(`proposition_3_9`). Proposition 3.10(1) assumes `∅ ∈ C` and has stimulus space `ℝ^n`
(`proposition_3_10`). These conventions are confirmed by the author. For every code `C`, the
sets `int W_i` realize `C ∖ {∅}` with stimulus space `⋃ int W_i` (`proposition_3_10_erase`).

**Proposition 3.10(2) and Theorem 3.13.** Proposition 3.10(2) states that if `C` is locally good,
then the sets `int W_i` form a good-cover realization of `C ∖ {∅}`, and the proof of Theorem 3.13
(a code is locally good if and only if it is a good-cover code) uses it for the forward direction.
The statement holds for some locally good codes but not for all: for the locally good code
`{123, 1, ∅}` the set `int W_1` is not connected (`proposition_3_10_two_code310`), so the sets
`int W_i` do not form a good cover for this code. Theorem 3.13 is stated as printed
(`theorem_3_13`); its good cover is built from the open regions on which `σ` is a superlevel set
of the positive part of `x` in place of the sets `int W_i`. This correction is confirmed by the
author.

**Proposition 3.14.** The statement is for `n = m + 2` (`proposition_3_14`); for `n ≤ 1` there is
no space `ℝ^{n−2}`. This convention is confirmed by the author.

**Theorem 4.3.** The statement for five-sparse codes holds as printed (`theorem_4_3`),
using contractibility in dimension three. The cone construction in the paper starts from
dimension four in Lemma 4.2. A face with five vertices acquires a sixth vertex in the cone
(`coneCode_isSparse`, `exists_card_eq_of_mem`), so this argument gives sparsity six
(`theorem_4_3_six`). This observation about the sparsity count of the cone argument is
confirmed by the author.

**Proposition 4.4 and Theorem 5.18.** Decidability is stated through explicit decision
procedures with correctness theorems. This convention is confirmed by the author.
`recognizeGreat` is also primitive recursive on lists of codewords. The paper states NP-hardness
for a given code. In `theorem_5_18` the input lists the codewords as incidence vectors.

**Lemma 5.17.** The paper states NP-completeness for a given simplicial complex. In
`lemma_5_17` the input lists every nonempty face of a nonvoid complex, so the verifier can
check each face directly. A list of facets alone can be exponentially shorter. Membership
concerns the total language, with rejection of malformed inputs. Hardness in both statements
uses polynomial time reductions from binary languages with polynomial time verifiers. Each
reduction must produce valid tables even on negative instances.

**Lemma 5.7.** The paper states Wegner's lemma for any finite collection of nonempty convex sets
`W_1, …, W_n ⊆ ℝ^m`: some open half-space `H` makes the passage from the nerve of the `W_i` to the
nerve of the `W_i ∩ H` an elementary `d`-collapse. The lemma is formalized for finitely many
polytopes given by closed half-spaces in general position (`HalfSpaces`, `HalfSpaces.GP`): the sets
are `P_i ∩ K` for a bounded polytope `K`, and `HalfSpaces.lemma_5_7` gives an open half-space `H`
such that passing to the nerve of the sets `P_i ∩ K ∩ H` is an elementary `m`-collapse (the
paper lets `d` be arbitrarily large, and an elementary `m`-collapse is an elementary `d`-collapse
for every `d ≥ m`). As in Wegner's setting the sets are in general position: for
`W_1 = W_2 = [0, 1]` and `W_3 = W_4 = [2, 3]` in `ℝ` no open half-space gives a single elementary
`d`-collapse. Lemma 5.9 is proved as printed by
passing to polytopes in general position with the same nerve (`HalfSpaces.exists_offsets_gp`). This
version is confirmed by the author. With nonempty faces, `HalfSpaces.lemma_5_7` also assumes that
the sets `P_i ∩ K` have no common point, so that their nerve has at least two facets: when the nerve
is a simplex, the elementary `d`-collapse is induced by the empty face, and an open half-space
disjoint from `K` leaves the void complex. Lemma 5.9 uses Lemma 5.7 for nerves with at least two
facets. This reading is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| collapsibility decided by exhaustive search | `collapsibleSearch_eq_true_iff`, `collapsibleDecide_eq_true_iff` | [`Decide.lean`](NeuralCodes/Decide.lean) |
| the realization `|Σ|` is homotopy equivalent to the polyhedron of `Σ` | `nonempty_homotopyEquiv_geomReal` | [`CodeComplex.lean`](NeuralCodes/CodeComplex.lean) |
| every code has an open realization in `ℝ` | `exists_open_realization` | [`Realization.lean`](NeuralCodes/Realization.lean) |
| the sweep: covered polytopes in general position have collapsible nerves | `HalfSpaces.paperCollapsible_nerve` | [`Sweep.lean`](NeuralCodes/Sweep.lean) |
| Minimum code without local obstructions and the facet intersection criterion (arXiv:1508.00150), with local obstructions in the combinatorial form of Definition 2.14 and codes containing the empty word | `theorem_1_3`, `lemma_1_4`, `minimumCode_no_obstructions_iff` | [`MinimumCode.lean`](NeuralCodes/MinimumCode.lean) |
| generic lowering of offsets gives general position | `HalfSpaces.exists_offsets_gp` | [`Approx.lean`](NeuralCodes/Approx.lean) |
| invariance under changing the empty word | `properties_of_erase_eq` | [`EmptyWord.lean`](NeuralCodes/EmptyWord.lean) |
| sharp sparsity and dimension thresholds | `good_implies_great_iff_sparsity_le_three`, `contractible_implies_collapsible_iff_dimension_le_one` | [`SmallLinks.lean`](NeuralCodes/SmallLinks.lean) |
| Proposition B.2 for finitely many faces | `proposition_B_2_of_finite_faces` | [`ComputableCollapse.lean`](NeuralCodes/ComputableCollapse.lean) |
| primitive recursive tests for valid inputs | `primrec_validFaceList`, `primrec_collapsibleFaceList`, `primrec_sparseLists` | [`ValidLists.lean`](NeuralCodes/ValidLists.lean) |
| computable cone reductions | `contractibleDim_reduces`, `collapsible_reduces_greatLists` | [`ListCone.lean`](NeuralCodes/ListCone.lean) |
| union along a vertex, contractibility | `isContractible_sup_iff` | [`Wedge.lean`](NeuralCodes/Wedge.lean) |
| union along a vertex, collapsibility | `collapsible_sup_iff` | [`CollapseWedge.lean`](NeuralCodes/CollapseWedge.lean) |
| combining link tests | `primrec_combine`, `combine_iff`, `sparseLists_combine` | [`JoinQueries.lean`](NeuralCodes/JoinQueries.lean) |
| many-one equivalences via the links | `contractibleDim_manyOneEquiv`, `collapsibility_manyOneEquiv_greatLists` | [`Equivalence.lean`](NeuralCodes/Equivalence.lean) |
| exact and bounded dimensions | `exactContractible_manyOneEquiv_sparseGood` | [`ExactDimension.lean`](NeuralCodes/ExactDimension.lean) |
| bounds on enumerating links | `length_missingFaces_le`, `length_all_linkFaces_le` | [`ComputableGreat.lean`](NeuralCodes/ComputableGreat.lean) |
| bounded certificates for local greatness | `GreatCert.locallyGreat_iff_certificate`, `GreatCert.verify_tests_le` | [`GreatCertificate.lean`](NeuralCodes/GreatCertificate.lean) |
| cubical realization and normalization | `Grid.normalize`, `Grid.contractible_cube_iff` | [`GridGeometry.lean`](NeuralCodes/GridGeometry.lean) |
| labels from a contraction | `Grid.witness_of_isContractible` | [`GridComplete.lean`](NeuralCodes/GridComplete.lean) |
| continuous interpolation weights | `Grid.continuous_weight`, `Grid.sum_weight` | [`GridWeights.lean`](NeuralCodes/GridWeights.lean) |
| contraction from a grid witness | `Grid.isContractible_of_witness` | [`GridSound.lean`](NeuralCodes/GridSound.lean) |
| grid labels on natural-number lists | `Grid.check_iff_witness` | [`GridBridge.lean`](NeuralCodes/GridBridge.lean) |
| primitive recursive table check | `Grid.checkBool_eq_true_iff`, `Grid.primrec_checkBool` | [`GridPrimrec.lean`](NeuralCodes/GridPrimrec.lean) |
| contraction criterion and semidecision | `Grid.exists_witness_iff`, `Grid.search_dom`, `Grid.contractibility_re` | [`GridSearch.lean`](NeuralCodes/GridSearch.lean) |
| semidecision for local goodness | `Grid.searchLinks_dom`, `Grid.localGoodness_re`, `Grid.sparseGoodCover_re` | [`GridSearch.lean`](NeuralCodes/GridSearch.lean) |
| deciding existence at fixed resolution | `Grid.hasWitness_iff`, `Grid.primrec_hasWitness` | [`GridBounded.lean`](NeuralCodes/GridBounded.lean) |
| computability of least grid bounds | `Grid.least_bound_of_decidable`, `Grid.computable_iff_bound`, `Grid.theorem_4_3_iff_unbounded` | [`GridResolution.lean`](NeuralCodes/GridResolution.lean) |
| finite stack compilation | `Stack.Machine.compile` | [`StackCompile.lean`](NeuralCodes/StackCompile.lean) |
| quantification over tape suffixes | `Stack.Tests.allSuffix` | [`StackQuantifier.lean`](NeuralCodes/StackQuantifier.lean) |
| polynomial time composition | `postCone`, `postCone_finite` | [`ConeComposition.lean`](NeuralCodes/ConeComposition.lean) |
| scheduling relative collapses | `SAT.schedule`, `SAT.attach_leaves` | [`Assembly.lean`](NeuralCodes/Assembly.lean) |
| two choices of filling a square | `SAT.ball_collapses`, `SAT.side_collapses` | [`Switch.lean`](NeuralCodes/Switch.lean) |
| a signal survives while the square survives | `SAT.switch_triangle`, `SAT.switch_signal` | [`SwitchInvariant.lean`](NeuralCodes/SwitchInvariant.lean) |
| first loss of a disk | `SAT.DiskData.first_loss`, `SAT.DiskData.lost_port_of_collapses` | [`Disk.lean`](NeuralCodes/Disk.lean) |
| collapse along a singly traversed edge | `SAT.DiskData.collapse`, `SAT.DiskData.fixed` | [`DiskCollapse.lean`](NeuralCodes/DiskCollapse.lean) |
| constructing boundary walks | `SAT.makeRoute`, `SAT.makeRoute_bound` | [`RouteBuilder.lean`](NeuralCodes/RouteBuilder.lean) |
| recovering an assignment from a collapse | `SAT.network_sound` | [`Sound.lean`](NeuralCodes/Sound.lean) |
| collapsing along a satisfying assignment | `SAT.network_to_residue`, `SAT.network_complete` | [`Completeness.lean`](NeuralCodes/Completeness.lean) |
| linear bounds on vertices and faces | `SAT.vertices_bound`, `SAT.network_faces_bound` | [`CircuitSize.lean`](NeuralCodes/CircuitSize.lean) |
| dimension of the numbered complex | `SAT.numbered_dim` | [`Numbering.lean`](NeuralCodes/Numbering.lean) |
| face and codeword counts | `SAT.numberedFaces_bound`, `SAT.formulaCode_card`, `SAT.formulaCode_bound` | [`FastCode.lean`](NeuralCodes/FastCode.lean) |
| attainment of sparsity five | `SAT.formulaCode_five` | [`Satisfiability.lean`](NeuralCodes/Satisfiability.lean) |
| tape length and certificates | `SAT.formulaTape_bound`, `SAT.satisfiable_iff_certificate` | [`Satisfiability.lean`](NeuralCodes/Satisfiability.lean) |
| binary encoding and size bounds | `SAT.decode_iff`, `SAT.encode_lower`, `SAT.encode_upper` | [`BinaryReduction.lean`](NeuralCodes/BinaryReduction.lean) |
| output lengths on all bit strings | `SAT.toCollapse_bound`, `SAT.toGreat_bound` | [`BinaryReduction.lean`](NeuralCodes/BinaryReduction.lean) |
| compilation of primitive recursive functions | `Counter.compile` | [`CounterPrim.lean`](NeuralCodes/CounterPrim.lean) |
| undecidable halting set of a counter program | `Counter.universal`, `Counter.fixed_halting` | [`CounterHalting.lean`](NeuralCodes/CounterHalting.lean) |
| finite control | `Counter.finite_control` | [`CounterControl.lean`](NeuralCodes/CounterControl.lean) |
| finite affine rules for the arithmetic machine | `Counter.finite_rules` | [`CounterRules.lean`](NeuralCodes/CounterRules.lean) |
| simulation using exponents of primes | `Counter.finishes_iff` | [`CounterSimulation.lean`](NeuralCodes/CounterSimulation.lean) |
| permutation model for each invariant | `Counter.Action.exists_model`, `Counter.marked_iff` | [`PatternAction.lean`](NeuralCodes/PatternAction.lean) |
| halting as a marker relation | `Counter.machine_group` | [`RuleHalting.lean`](NeuralCodes/RuleHalting.lean) |
| Novikov–Boone theorem | `Counter.halting_words`, `Counter.novikov_boone` | [`WordProblem.lean`](NeuralCodes/WordProblem.lean) |
| free action on the gluing words | `Rabin.action` | [`RabinAction.lean`](NeuralCodes/RabinAction.lean) |
| amalgamation of the two copies | `Rabin.amalgam` | [`RabinAmalgam.lean`](NeuralCodes/RabinAmalgam.lean) |
| embedding and triviality criterion | `Rabin.embeds`, `Rabin.trivial_iff` | [`RabinEmbedding.lean`](NeuralCodes/RabinEmbedding.lean) |
| preservation of triviality under centralization | `Rabin.cover_iff` | [`CentralCollapse.lean`](NeuralCodes/CentralCollapse.lean) |
| Adian–Rabin construction for triviality | `Rabin.halting_presentations`, `Rabin.adian_rabin` | [`GroupTriviality.lean`](NeuralCodes/GroupTriviality.lean) |
| splitting of all central extensions | `Rabin.splits` | [`CentralSplit.lean`](NeuralCodes/CentralSplit.lean) |
| identities with unit signed counts | `Rabin.spherical` | [`SphericalIdentity.lean`](NeuralCodes/SphericalIdentity.lean) |
| computing identities by search | `Rabin.find_identities` | [`IdentitySearch.lean`](NeuralCodes/IdentitySearch.lean) |
| exactness for every abelian coefficient group | `Rabin.exact_cochains` | [`PresentationCochains.lean`](NeuralCodes/PresentationCochains.lean) |
| presentation data for recursively enumerable predicates | `Rabin.presentation_family` | [`PresentationFamily.lean`](NeuralCodes/PresentationFamily.lean) |
| recognition problems in Section 4 and geometric realization | `Rabin.section_four_families`, `Rabin.Family.undecidable`, `Rabin.realized_iff_complete` | [`PresentationReduction.lean`](NeuralCodes/PresentationReduction.lean) |
| fundamental groups of presentation complexes | `Cells.poly_equiv`, `Cells.simple_iff` | [`CellPoly.lean`](NeuralCodes/CellPoly.lean) |
| undecidable simple connectivity in dimension at most two | `Cells.realize`, `Cells.simple_reduction`, `Cells.simple_undecidable` | [`CellRealization.lean`](NeuralCodes/CellRealization.lean) |
| contractibility from simple connectivity and vanishing homology | `Cells.contractible_iff_hZero` | [`CellWhitehead.lean`](NeuralCodes/CellWhitehead.lean) |
| central extensions and triangle relations | `Cells.central_vanish` | [`SplitKernel.lean`](NeuralCodes/SplitKernel.lean) |
| two polygon fillings realizing an integral cycle | `Cells.cycle_polygon` | [`CyclePolygon.lean`](NeuralCodes/CyclePolygon.lean) |
| cycles represented by tetrahedron boundaries | `Cells.cap_expose`, `Cells.expose_cycle` | [`CycleExposure.lean`](NeuralCodes/CycleExposure.lean) |
| basis of boundaries after elementary expansions | `Cells.boundary_basis` | [`BoundaryBasis.lean`](NeuralCodes/BoundaryBasis.lean) |
| homology after filling the tetrahedra | `Cells.attach_hZero` | [`TetraChains.lean`](NeuralCodes/TetraChains.lean) |
| correctness and existence of certificates | `Cells.Check.correct`, `Cells.Completion.certificate` | [`CellCompletion.lean`](NeuralCodes/CellCompletion.lean) |
| search for the enlargement | `Cells.find_completion` | [`CompletionSearch.lean`](NeuralCodes/CompletionSearch.lean) |
| reduction to contractibility in dimension at most three | `Cells.completion`, `Cells.family_reduction`, `Cells.contractible_reduction` | [`AcyclicCompletion.lean`](NeuralCodes/AcyclicCompletion.lean) |
| completeness for recursively enumerable predicates | `Hardness.complete`, `Hardness.complete_good`, `Hardness.complete_cover` | [`RecognitionHardness.lean`](NeuralCodes/RecognitionHardness.lean) |
| no computable bound on contraction grids | `Hardness.no_bound`, `Hardness.unbounded` | [`RecognitionHardness.lean`](NeuralCodes/RecognitionHardness.lean) |
| reductions respecting the dimension and sparsity promises | `Hardness.exact_instances`, `Hardness.cone_instances` | [`PromisedInstances.lean`](NeuralCodes/PromisedInstances.lean) |
| composition of polynomial time machines | `poly_comp` | [`TM2Composition.lean`](NeuralCodes/TM2Composition.lean) |
| simulation of a deterministic verifier | `Cook.tm_checked` | [`Simulate.lean`](NeuralCodes/Simulate.lean) |
| nondeterministic certificate generation | `Cook.checked_inStackNP` | [`Guess.lean`](NeuralCodes/Guess.lean) |
| stack computations and tilings | `Cook.tableau_iff` | [`Tableau.lean`](NeuralCodes/Tableau.lean) |
| a common polynomial time horizon | `Cook.np_tiles` | [`PolynomialClock.lean`](NeuralCodes/PolynomialClock.lean) |
| local 3-CNF constraints | `Cook.tiles_iff_cnf` | [`TileCNF.lean`](NeuralCodes/TileCNF.lean) |
| the formula for the square | `Cook.grid_iff` | [`TileFormula.lean`](NeuralCodes/TileFormula.lean) |
| generation of the encoded formula | `Cook.grid_polyTime` | [`GridPrinter.lean`](NeuralCodes/GridPrinter.lean) |
| Cook–Levin theorem for binary 3-SAT | `Cook.threeSAT_hard` | [`CookLevin.lean`](NeuralCodes/CookLevin.lean) |
| polynomial time checking of assignments | `Cook.Cert.accept_machine` | [`SatMachine.lean`](NeuralCodes/SatMachine.lean) |
| NP-completeness of the source language | `Cook.threeSAT_complete` | [`Hardness.lean`](NeuralCodes/Hardness.lean) |
| printing incidence tables by face tests | `Cook.QuadTest.reduces`, `Cook.hardness_of_columns` | [`FaceReduction.lean`](NeuralCodes/FaceReduction.lean) |
| satisfiability under padding | `Cook.pad_iff` | [`PadCorrect.lean`](NeuralCodes/PadCorrect.lean) |
| boundary walks of uniform length | `SAT.uniformWalk_edges`, `SAT.uniformWalk_unique` | [`UniformRoute.lean`](NeuralCodes/UniformRoute.lean) |
| collapsibility after renumbering | `Cook.tableComplex_iff`, `Cook.query_iff` | [`NetworkTable.lean`](NeuralCodes/NetworkTable.lean) |
| polynomial time generation of the face table | `Cook.query_test`, `Cook.faceOutput_polyTime`, `Cook.faceOutput_encodes` | [`QueryMachine.lean`](NeuralCodes/QueryMachine.lean) |
| hardness with bounded row sizes | `Cook.collapseThree_hard`, `Cook.greatnessFive_hard` | [`TableHardness.lean`](NeuralCodes/TableHardness.lean) |
| NP-completeness in dimension at most three | `collapseThree_complete` | [`BoundedCollapse.lean`](NeuralCodes/BoundedCollapse.lean) |
| NP-completeness of perfect Morse matchings in dimension at most three (Tancer, arXiv:1211.6254, Theorem 2) | `perfectMorseThree_complete`, `hasPerfectMorseMatching_iff` | [`PerfectMatching.lean`](NeuralCodes/PerfectMatching.lean) |
| size of the joint link certificate | `LinkCert.link_sum`, `LinkCert.length_bound` | [`LinkSize.lean`](NeuralCodes/LinkSize.lean) |
| validity of the joint link certificate | `LinkCert.iff_certificate` | [`LinkCompleteness.lean`](NeuralCodes/LinkCompleteness.lean) |
| polynomial time checking of sparse codes | `LinkCert.sparse_machine` | [`SparseCheck.lean`](NeuralCodes/SparseCheck.lean) |
| complexity of local greatness at fixed sparsity | `sparseGreat_verifier`, `sparseGreat_inNP`, `sparseGreat_complete` | [`SparseGreat.lean`](NeuralCodes/SparseGreat.lean) |

**From halting to the word problem.** A counter program runs successive bounded evaluations of
a partial recursive function at zero. The exponent of the `i`-th prime records register `i`.
Increment multiplies by that prime. Branching on a positive value divides by it. The other
residue classes give the zero branch. A halting label advances by one without changing label.
Consequently every position of a halting label is connected to position zero.

Each arithmetic rule pairs `(i, m x + r)` with `(j, n x + s)` for all integers `x`.
The configuration at label `i` and position `y` is represented by `a⁻ʸ qᵢ aʸ`. A rule letter
conjugates `a^m` to `a^n` and the configuration at `(i, r)` to the one at `(j, s)`.
It commutes with the marker. Hence commutation of configurations with the marker propagates
along the rules in both directions. The presentation imposes this commutation at each
halting label at zero.

For the converse, any predicate invariant along the rules and true at these marked positions
has a permutation model. At a distinguished point the marker exchanges two bits. Each state
letter flips the first bit where the predicate is false. Matching the patterns on arithmetic
progressions gives permutations for the rule letters, all fixing the distinguished point.
Taking eventual halting as the predicate separates every nonhalting input from the identity.
The input `n` uses position `2^n`. The signed query word is primitive recursive in `n`.

**From a word to group triviality.** Each of two copies of the group has two extra letters
`a` and `b`. One family of words consists of conjugates of a commutator of the test word
with `b`. The other consists of conjugates of `b⁻¹ a b`, `b` and `x b` for each old
generator `x`. Each family is identified with the other family on the opposite side.
A trivial test word kills the generators of both copies. For a nontrivial test word the
gluing words act by the generators of a free group on a subset of a permutation space.
The two permutation groups embed in their amalgamated product. This gives an embedding
of each original group into the presented group.

**The presentations for Section 4.** Replace the old defining relators on both sides by
their commutators with every generator. The gluing words alone force every abelian image
to be trivial, so the resulting group is perfect. Its quotient by the central subgroup
generated by the old relators is the two-copy group. Triviality is preserved in both
directions. Every central extension of the resulting group splits.

There are as many gluing relators as generators. Evaluation of these words gives a bijection
on assignments in every abelian group. In the quotient where all defining relators become
central, each commutator relator vanishes. This gives an identity with signed count one
at that index and zero elsewhere. Searching through lists of factors computes such identities.

The same finite index sets work for every recursively enumerable predicate. In particular
the group in the halting family is trivial exactly when the input program halts at zero.
The grid search also gives families representing contractibility and local goodness.

**From presentations to two-cycles.** Given the words in the presentation, a primitive
recursive construction lists the edges and triangles of a path-connected complex with the
specified fundamental group. Perfectness gives vanishing first homology. The integral
two-cycles form a finite free abelian group. Choose a basis and express each cycle in terms
of oriented triangles.

The boundary condition makes the product of the corresponding triangle relators trivial
in every abelian target. Centralizing the relators gives a central extension of the
edge-path group. A section of this extension gives a retraction to its central kernel.
Applying the retraction shows that the product is trivial in the central extension.
It follows that there is an identity among conjugates of triangle relators with the
prescribed signed counts.

**From two-cycles to tetrahedra.** Tree paths lift each conjugate to a walk based at the
same vertex. These walks concatenate to a polygon with two fillings. One uses the prescribed
triangles, and the other follows free cancellation and gives the zero two-chain. Copying
vertices separates the positions on the boundary. The two fillings can overlap. Coning
them from distinct apices and joining the apices along all but the closing edge leaves the
boundary of a tetrahedron. Up to orientation, this boundary represents the original cycle
modulo boundaries.

All the steps before filling the tetrahedron are elementary expansions. Repeating the
construction for the basis gives a single expansion where the tetrahedron boundaries
generate second homology freely. Filling them kills second homology and creates no third
homology. The two-skeleton is unchanged by filling, so simple connectivity is preserved.

**Effective recognition reductions.** The existence proof supplies a certificate for
each presentation complex. A search with a primitive recursive test therefore terminates,
including for nontrivial groups. Any accepted certificate preserves simple connectivity
and gives an output of dimension at most three with zero homology in degrees two and
three. The Hurewicz and Whitehead theorems identify contractibility of the output with
simple connectivity of the input. This yields a computable reduction from every recursively
enumerable predicate (`Cells.contractible_reduction`).

For each `d ≥ 3`, attaching a simplex at one vertex and enumerating faces gives dimension
exactly `d` on every input. Taking the cone gives maximum word size `d + 2`, with just
one missing nonempty face. Even on these inputs no computable predicate decides local
goodness. Together with grid search this proves many-one completeness for recursively
enumerable predicates for contractibility in dimension `d` and for local goodness and
good-cover recognition at sparsity `d + 2`. For these problems the complements are not
recursively enumerable. For any computable function of the vertex count some contractible
complex of dimension at most three requires a finer contraction grid than it predicts.

**Cook–Levin.** A nondeterministic machine guesses a certificate and simulates the verifier.
A square tableau has one row per time and one column per stack depth. Each cell records
the finite control, the choice of transition, the stack tops and the symbols at three
consecutive depths. Horizontal constraints identify data shared within a row. Vertical
constraints check the updates. For a square of side `h + 1` it suffices to recover the
stacks at time `t` through depth `h − t`. The last row therefore determines acceptance.

Each site has a Boolean variable per tile. Extra variables encode the requirement that
some admissible tile be selected. Clauses for adjacent sites exclude every incompatible
pair. Selecting one tile from the true variables at each site recovers a tiling. For
each fixed verifier, a machine enumerates the sites and the local clauses. The time
bound includes writing each signed literal index in unary. For the converse membership
result a certificate gives the assignment bits in variable order. A cursor checks
the variable bound and a second cursor looks up the assignment, advancing once per
two ones in a literal block. The parity determines the sign.

**Polynomial time construction of face tables.** The Cook–Levin machine produces a valid
encoding of a formula on every input. For a string of length `s − 1`, `Cook.padFormula` uses
`s` variables and `s` clauses. A zero just before a clause locates that clause. All other
positions carry tautologies. Suffix lengths index the variables. On encodings, satisfiability
is preserved. Thus `Cook.positionalSAT_hard` applies without any condition on how the positional
reading treats malformed strings.

The gate disks in this construction use boundary walks of length `8s + 9`. Each position
contributes eight steps. An unused occurrence gives a trip along the axis and back. The
terminal nine steps include the edges that may initiate a collapse. A column is specified
by a finite label and two digits in base `s`. This numbering is injective on the vertices
of the complex. Some columns can be unused.

The machine tests four columns by searching for a variable tetrahedron or gate triangle
containing them. It enumerates ordered quadruples, allowing repeated indices to cover faces
of size less than four. `Cook.faceOutput_polyTime` accounts for writing every incidence bit
and row delimiter. The output is a face table of dimension at most three. Applying the cone
machine gives a table of codewords of size at most five.

**Local greatness at fixed sparsity.** For each row the verifier tries all masks of length
`k` on its set bits. This enumerates every nonempty face. Each face missing from the code
requires an ordered collapse of its link. A certificate row combines the missing face with
a pair from this collapse. The bit pair `10` marks the missing face, `11` the lower face and
`01` the other vertices of the upper face. The verifier groups the rows by missing face and
checks the order and coverage conditions in each link.

A missing face and a face of its link are both subsets of a common codeword. Each codeword
therefore accounts for at most `4^k` such pairs. A certificate of length at most `4^k` times
the input length suffices. The verifier runs in polynomial time for each fixed `k`. This
bound depends exponentially on `k` and gives no NP upper bound for unrestricted codes.

**The construction for 3-SAT.** Each variable contributes the join of two paths of length
two. Its four tetrahedra can collapse in either of two ways while preserving the square
spanned by the endpoints. The choice exposes one of two signal edges. A gate is a
triangulated disk with identifications along a boundary walk. Its first collapse must use
an edge traversed exactly once. A return trip along another edge prevents that edge from
being used to start a collapse while the disk is intact.

Two binary disjunctions represent each clause. The final gate holds all the squares in
place until every clause has opened its second disjunction. At that point a mod-two
cocycle argument shows that at least one signal edge per variable survives. Thus the
missing signals are consistent and satisfy every clause. Conversely, a satisfying assignment
orders the collapses of the variable complexes and gates. The remaining graph is a tree.
This construction is the package's own; it does not follow Tancer's proof of Lemma 5.17.

The executable functions `SAT.toCollapse` and `SAT.toGreat` use walks of variable length and
enumerate subsets of individual triangles and tetrahedra. Their bounds concern output size.
For `m` variables and `n` clauses this construction uses at most `70m + 40n + 26` vertices
and at most `F = 64m + 24(50m + 30n + 19)` nonempty faces. The face tape has at most
`F(70m + 40n + 27)` symbols. The code has exactly two words per nonempty face and the
empty word. For a binary input of length `k`, including a malformed one, `SAT.outputBound k`
uses the same face tape bound with `m = k + 1` and `n = k + 2`. The local greatness tape
has at most four times that length. The separate polynomial time theorem for generating
tables uses the uniform walks and the four-column test above.

### Related results

Related results on convex codes and nerves of convex sets:

| Result | Lean | File |
| --- | --- | --- |
| Franke and Muthiah (arXiv:1711.03185): every code has a realization by convex sets, in dimension `k - 1` for `k` nonempty words; the bound is optimal | `isConvexRealizable_card_sub_one`, `isLeast_codimOneCode` | [`ConvexSets.lean`](NeuralCodes/ConvexSets.lean) |
| Giusti and Itskov (arXiv:1310.3796): contractible links and the no-go theorem, for convex sets that are open in the stimulus space; codes of feedforward networks | `Realization.isContractible_link_of_notMem`, `not_isRelOpenConvex_of_restrict`, `feedforwardCode_ne_of_restrict`, `exists_feedforwardCode_maximalWords_eq` | [`Feedforward.lean`](NeuralCodes/Feedforward.lean) |
| A code with the properties of the no-go theorem that is realized by convex sets, not all of them open | `exists_restrict_isConvexRealizable` | [`Feedforward.lean`](NeuralCodes/Feedforward.lean) |
| Curto et al. (arXiv:1508.00150): max intersection-complete codes are convex; on at most four neurons the two properties agree | `Code.IsMaxInterComplete.isConvex`, `isConvex_iff_isMaxInterComplete` | [`MaxIntersection.lean`](NeuralCodes/MaxIntersection.lean) |
| Wegner (1975): nerves of convex sets in `ℝ^d` are `d`-collapsible, and `d`-collapsible complexes are `d`-Leray | `dCollapsible_nerveSets`, `DCollapsible.isLeray`, `isLeray_nerveSets` | [`WegnerCollapse.lean`](NeuralCodes/WegnerCollapse.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* Mathlib's primitive and partial recursive functions, many-one reductions and polynomial
  time stack machines (`Primrec`, `Partrec`, `REPred`, `ManyOneEquiv`,
  `Turing.TM2ComputableInPolyTime`),
* TauCeti's Hurewicz theorem in degree one and Whitehead theorem
  (`TauCeti.HurewiczOne.hurewiczHomologyAddEquiv`,
  `TauCeti.contractibleSpace_of_subsingleton_homotopyGroup`),
* TauCeti's collapses, links, simplices and Bing's house
  (`PreAbstractSimplicialComplex.Collapsible`, `PreAbstractSimplicialComplex.link`,
  `PreAbstractSimplicialComplex.collapsible_simplex`);
* `TopComb.Nerve` for polyhedra of precomplexes, full subcomplexes, gluing, the two-cones lemma
  and barycentric subdivisions (`TopComb.Nerve.Poly`, `TopComb.Nerve.fullSub`,
  `TopComb.Nerve.nonempty_homotopyEquiv_suspension_inf`,
  `TopComb.Nerve.orderComplexFaceHomeomorph`);
* `TopComb.Simplicial.EdgePathPresentation` and `TopComb.Simplicial.VertexComponents` for
  Proposition 4.4, and `TopComb.Manifold.OpenSubset` for Proposition 3.14
  (`TopComb.isZero_singularHomology_opens_of_ne_univ`);
* `TopComb.Simplicial.PresentationR4` for presentation complexes and
  `TopComb.Simplicial.Homology.Bridge` and `TopComb.Connectivity.Bridge` for integral
  simplicial homology, singular homology and connectivity,
* the vendored homotopy nerve theorem, edge-path group and Minkowski–Weyl theorem in `PaperLib`,
  with provenance and licenses in [`NOTICE`](../../lib/Vendor/PaperLib/NOTICE).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`.
[`verification.log`](verification.log) is the output of a run.

## Layout

```
NeuralCodes/Basic.lean            codes, Δ(C), mandatory faces, collapses, local greatness
NeuralCodes/Collapse.lean         Proposition B.2, Lemmas 5.5 and 5.6
NeuralCodes/Decide.lean           decision procedures for collapsibility and local greatness
NeuralCodes/Graphs.lean           Proposition 4.4
NeuralCodes/Reductions.lean       cone codes, reductions of Theorems 4.3 and 5.18
NeuralCodes/Examples.lean         Examples 5.3, 5.4, 5.13, 5.14
NeuralCodes/Realization.lean      realizations, convex and good-cover codes, local obstructions
NeuralCodes/Mandatory.lean        Proposition 2.18
NeuralCodes/GoodCover.lean        Proposition 2.15
NeuralCodes/OrderComplex.lean     order complexes of codewords above a face, core of Prop. A.3
NeuralCodes/CodeComplex.lean      Proposition 3.2, Remark 3.3, the comparison after Example 3.6,
                                  Lemma 3.7, Appendix A
NeuralCodes/GoodRealization.lean  Theorem 3.13
NeuralCodes/Embedding.lean        Proposition 3.14
NeuralCodes/Connected.lean        connected codes, Proposition 2.19, Examples 2.4 and 2.10
NeuralCodes/Chambers.lean         Propositions 3.9, 3.10, Examples 3.5, 3.6, the remark after 3.12
NeuralCodes/Sweep.lean            Lemma 5.7 for polytopes in general position, the sweep
NeuralCodes/Approx.lean           Lemma 5.9
NeuralCodes/LocallyGreat.lean     Theorem 5.10, Corollary 5.12
NeuralCodes/MinimumCode.lean      Unique minimum code and facet intersections
NeuralCodes/EmptyWord.lean        Remark 2.5
NeuralCodes/Nonconvex.lean        Proposition 2.16 and Example 5.13
NeuralCodes/ClosedExample.lean    closed convex realization in the plane
NeuralCodes/SmallLinks.lean       dimension and sparsity thresholds
NeuralCodes/ComputableCollapse.lean  collapse search on face lists
NeuralCodes/ComputableGreat.lean  link enumeration and primitive recursive local greatness
NeuralCodes/ListModel.lean        natural-number labels and recognition predicates
NeuralCodes/ValidLists.lean       face-list validity and sparsity checks
NeuralCodes/ListCone.lean         many-one reductions by coning
NeuralCodes/Wedge.lean            contractibility of a union along a vertex
NeuralCodes/CollapseWedge.lean    collapsibility of a union along a vertex
NeuralCodes/JoinQueries.lean      combining a finite list of tests
NeuralCodes/Equivalence.lean      reverse reductions using links
NeuralCodes/ExactDimension.lean   explicit face lists of a prescribed dimension
NeuralCodes/Recognition.lean      uniform program on lists and the good-cover formulation
NeuralCodes/ConeMachine.lean      linear time machine on incidence tables
NeuralCodes/Incidence.lean        correctness of the table transformation
NeuralCodes/ConeComposition.lean  composition and its polynomial time bound
NeuralCodes/PolynomialReduction.lean  transfer of polynomial time reductions
NeuralCodes/CollapseCertificate.lean  verification of free pairs by indices
NeuralCodes/GreatCertificate.lean  verification of certificates for all missing faces
NeuralCodes/Grid.lean                cubical realization and finite contraction witnesses
NeuralCodes/GridGeometry.lean        normalization of barycentric coordinates
NeuralCodes/GridComplete.lean        discretization of a contraction
NeuralCodes/GridWeights.lean         weights for interpolation on a grid
NeuralCodes/GridSound.lean           contraction from a labelling
NeuralCodes/GridLists.lean           encoding grid nodes and label tables
NeuralCodes/GridBridge.lean          correspondence with the finite geometry
NeuralCodes/GridPrimrec.lean         executable primitive recursive label check
NeuralCodes/GridSearch.lean          semidecision of contractibility and local goodness
NeuralCodes/GridBounded.lean         finite search at a prescribed resolution
NeuralCodes/GridEnumeration.lean     enumeration of codes on a fixed vertex set
NeuralCodes/GridMaximum.lean         computable maxima over a finite family
NeuralCodes/GridResolution.lean      decidability and computable resolution bounds
NeuralCodes/OrderSpec.lean           free pairs in removal order
NeuralCodes/CollapseOrder.lean       characterization by ordered certificates
NeuralCodes/OrderTape.lean           joint input and certificate alphabet
NeuralCodes/OrderRows.lean           pairs of incidence vectors
NeuralCodes/OrderParse.lean          enumeration of row starts and encoding of pairs
NeuralCodes/OrderCheck.lean          soundness and completeness on valid tables
NeuralCodes/StackModel.lean          finite controller and simultaneous stack operations
NeuralCodes/StackProgram.lean        Boolean subroutines and runs
NeuralCodes/StackCompile.lean        compilation to Mathlib stack machines
NeuralCodes/StackDriver.lean         input copying, working stacks and output
NeuralCodes/StackTest.lean           resource bounds for tests on suffixes
NeuralCodes/StackScan.lean           synchronous scans and restoration
NeuralCodes/StackQuantifier.lean     bounded loops over suffixes
NeuralCodes/StackLogic.lean          logical operations and machine initialization
NeuralCodes/StackLift.lean           preservation of a spare cursor
NeuralCodes/OrderAtoms.lean          bit comparisons and delimiter detection
NeuralCodes/TableSyntax.lean         conditions on input rows
NeuralCodes/TableShape.lean          width and nonempty rows
NeuralCodes/TableClosed.lean         single-vertex deletions and downward closure
NeuralCodes/EraseScan.lean           comparing two rows after clearing a column
NeuralCodes/OrderMachine.lean        polynomial time verification of free pairs
NeuralCodes/CollapseNP.lean          NP membership on all input strings
NeuralCodes/OrderRun.lean            executable certificate test
NeuralCodes/Assembly.lean            gluing and scheduling relative collapses
NeuralCodes/Switch.lean              four tetrahedra for each variable
NeuralCodes/SwitchInvariant.lean     cocycle extension through elementary collapses
NeuralCodes/Network.lean             formulas and labelled graph
NeuralCodes/SwitchMap.lean           embeddings of the variable complexes
NeuralCodes/Wires.lean               gates, input edges and signal edges
NeuralCodes/Walk.lean                closed walks with prescribed multiplicities
NeuralCodes/GateWalk.lean            boundary conditions for formula gates
NeuralCodes/RouteBuilder.lean        construction by three scans of the wires
NeuralCodes/Disk.lean                triangulated disks and first removal of a face
NeuralCodes/DiskCollapse.lean        free pairs of an opened disk
NeuralCodes/Gates.lean               attaching disks to the graph
NeuralCodes/GateCollapse.lean        collapse along a chosen input
NeuralCodes/Timing.lean              order of the gates for an assignment
NeuralCodes/Residue.lean             final tree and its collapse
NeuralCodes/Circuit.lean             complex of the formula and intersections of its pieces
NeuralCodes/Sound.lean               assignment from a collapse
NeuralCodes/Completeness.lean        collapse from an assignment
NeuralCodes/CircuitSize.lean         bounds on the numbers of vertices and faces
NeuralCodes/Label.lean               numbering the vertices
NeuralCodes/NetworkDecide.lean       enumeration by subsets of cells
NeuralCodes/Numbering.lean           finite complex on numbered vertices
NeuralCodes/FastCode.lean            codewords from the enumerated faces
NeuralCodes/Satisfiability.lean      equivalences, incidence tape and certificate test
NeuralCodes/UnaryBlocks.lean         unary numbers on a binary alphabet
NeuralCodes/Triples.lean             parsing triples of signed literal indices
NeuralCodes/BinaryReduction.lean     reductions on arbitrary binary strings
NeuralCodes/Writer.lean              output stacks for polynomial time programs
NeuralCodes/WriterLogic.lean         composition and branching of output programs
NeuralCodes/WriterLoop.lean          output for each suffix of a word
NeuralCodes/PrintDriver.lean         compilation of an output program
NeuralCodes/InputBridge.lean         changing input alphabets
NeuralCodes/OutputBridge.lean        changing output alphabets
NeuralCodes/TM2Composition.lean      composition of polynomial time machines
NeuralCodes/Cursor.lean              access to the input and selected suffixes
NeuralCodes/CursorLogic.lean         closure of tests and output programs
NeuralCodes/CursorAtoms.lean         position, adjacency and symbol tests
NeuralCodes/CursorLoop.lean          enumeration of positions
NeuralCodes/Digits.lean              polynomial ranges of cursor tuples
NeuralCodes/DigitTests.lean          comparisons of indices
NeuralCodes/DigitLoop.lean           enumeration over polynomial ranges
NeuralCodes/DigitCount.lean          printing unary lengths and variable indices
NeuralCodes/Tiling.lean              constraints on a square grid
NeuralCodes/Tableau.lean             finite stack machine computations as tilings
NeuralCodes/PolynomialClock.lean     polynomial witness bounds and absorbing states
NeuralCodes/Checker.lean             verification of binary languages
NeuralCodes/SimulateSize.lean        finite sets of instructions
NeuralCodes/Simulate.lean            simulating Mathlib verifiers
NeuralCodes/Guess.lean               guessing a certificate and running the checker
NeuralCodes/TileCNF.lean             local clauses for tiles and adjacent pairs
NeuralCodes/TileSyntax.lean          clauses at numbered sites
NeuralCodes/TileFormula.lean         correctness of the square formula
NeuralCodes/GridWord.lean            unary blocks of the tableau formula
NeuralCodes/GridEncode.lean          agreement with the binary 3-SAT encoding
NeuralCodes/GridPrinter.lean         polynomial time formula writer
NeuralCodes/CookLevin.lean           reduction of binary NP languages to 3-SAT
NeuralCodes/Drive.lean               cursors advancing at different rates
NeuralCodes/DrivenScan.lean          restored asynchronous scans
NeuralCodes/SatTest.lean             assignment certificate conditions
NeuralCodes/SatBlocks.lean           literal bounds and truth conditions
NeuralCodes/SatCheck.lean            clauses and satisfying assignments
NeuralCodes/SatParse.lean            recognition of the block syntax
NeuralCodes/SatShape.lean            finite scans for the header and clause starts
NeuralCodes/SatLiteral.lean          checking individual signed literals
NeuralCodes/SatMachine.lean          assignment verifier
NeuralCodes/Hardness.lean            NP-completeness of 3-SAT and hardness criteria
NeuralCodes/SmallTables.lean         polynomial size bounds for both output tables
NeuralCodes/FaceColumns.lean         enumeration by four columns
NeuralCodes/FacePrinter.lean         polynomial time output from a face test
NeuralCodes/FaceReduction.lean       hardness criterion using four columns
NeuralCodes/PadFormula.lean          formula indexed by positions of a string
NeuralCodes/PadCorrect.lean          preservation of satisfiability by padding
NeuralCodes/UniformWalk.lean         eight-step blocks and terminal walks
NeuralCodes/WalkCounts.lean          multiplicities of the edges of each gate
NeuralCodes/UniformRoute.lean        gate boundaries of uniform length
NeuralCodes/SupportMap.lean          renumbering the vertices of a complex
NeuralCodes/Column.lean              labels and digits of column indices
NeuralCodes/ColumnBounds.lean        injectivity and range of the numbering
NeuralCodes/NetworkTable.lean        formula complexes on a finite column set
NeuralCodes/CursorMove.lean          injective relabelling of cursors
NeuralCodes/ExistsTest.lean          quantification over input positions
NeuralCodes/ColumnTest.lean          testing digits of a column
NeuralCodes/Occurrence.lean          reading a signed variable from a clause
NeuralCodes/SeenRing.lean            cursors for consecutive vertices on the rim
NeuralCodes/SeenWalk.lean            tests for the boundary vertices
NeuralCodes/FaceTest.lean            four columns in a variable complex
NeuralCodes/DiskTest.lean            four columns in a gate disk
NeuralCodes/QueryMachine.lean        polynomial time generation of the face table
NeuralCodes/TableHardness.lean       NP-completeness and NP-hardness in Section 5
NeuralCodes/LinkCertificate.lean     masks, link faces and grouped collapse sequences
NeuralCodes/LinkFaces.lean           finding faces in sparse codeword tables
NeuralCodes/LinkOrder.lean           soundness of the joint certificate
NeuralCodes/LinkPack.lean            encoding ordered collapses of multiple links
NeuralCodes/LinkSize.lean            linear certificate length at fixed sparsity
NeuralCodes/LinkCompleteness.lean    existence of a joint certificate
NeuralCodes/LinkView.lean            reading masked rows and pairs
NeuralCodes/LinkAtoms.lean           finite scans for containment and disjointness
NeuralCodes/LinkPredicates.lean      cursor tests for faces of links
NeuralCodes/LinkGood.lean            checking a single group of certificate rows
NeuralCodes/LinkMachine.lean         checking all missing faces
NeuralCodes/SparseSyntax.lean        syntax of sparse codeword tables
NeuralCodes/SparseCount.lean         testing the number of active bits
NeuralCodes/SparseCheck.lean         polynomial time verification with syntax checks
NeuralCodes/BoundedCollapse.lean     NP-completeness in dimension at most three
NeuralCodes/PerfectMatching.lean     NP-completeness of perfect Morse matchings
NeuralCodes/SparseGreat.lean         NP-completeness at fixed sparsity at least five
NeuralCodes/CounterCmd.lean              counter programs and their execution
NeuralCodes/CounterCopy.lean             clearing, copying and iterating registers
NeuralCodes/CounterPrim.lean             compilation of primitive recursive functions
NeuralCodes/CounterHalting.lean          universal counter program
NeuralCodes/CounterMachine.lean          instructions and halting labels
NeuralCodes/CounterControl.lean          finite control for structured programs
NeuralCodes/CounterPrimes.lean           prime exponents representing a store
NeuralCodes/Rule.lean                    affine rules, group models and invariants
NeuralCodes/ArithmeticStep.lean          arithmetic transitions
NeuralCodes/CounterSimulation.lean       preservation of the control label
NeuralCodes/CounterRules.lean            residue classes for the branches
NeuralCodes/RulePropagation.lean         conjugation along progressions
NeuralCodes/RulePresentation.lean        generators and relators of the machine group
NeuralCodes/PatternMatch.lean            matching observations on progressions
NeuralCodes/PatternMove.lean             permutations intertwining two shifts
NeuralCodes/PatternAction.lean           permutation model of an invariant
NeuralCodes/RuleHalting.lean             marker criterion for halting
NeuralCodes/RuleWords.lean               signed query words
NeuralCodes/WordProblem.lean             undecidability of the word problem
NeuralCodes/HaltingComplete.lean         reductions to halting at zero
NeuralCodes/Rabin.lean                   generators and gluing words for two copies
NeuralCodes/RabinMaps.lean               evaluation of the defining relations
NeuralCodes/RabinAction.lean             free action of the gluing words
NeuralCodes/RabinAmalgam.lean            embeddings into an amalgamated product
NeuralCodes/RabinCollapse.lean           trivial test words and abelian images
NeuralCodes/RabinEmbedding.lean          nontrivial test words and embeddings
NeuralCodes/RabinWords.lean              computing the two-copy presentation
NeuralCodes/CentralRel.lean              centrality relations and perfectness
NeuralCodes/CentralCollapse.lean         triviality of the central presentation
NeuralCodes/CentralWords.lean            computing the central presentation
NeuralCodes/GroupTriviality.lean         undecidability of group triviality
NeuralCodes/RabinBasis.lean              gluing words in abelian coefficient groups
NeuralCodes/CentralIdentity.lean         commutators in the central quotient
NeuralCodes/CentralAdjust.lean           correction of lifts by central elements
NeuralCodes/CentralSplit.lean            sections of central extensions
NeuralCodes/SphericalIdentity.lean       products of conjugates with unit signed counts
NeuralCodes/WordReduction.lean           primitive recursive free reduction
NeuralCodes/IdentityWord.lean            signed conjugating words and relators
NeuralCodes/IdentitySearch.lean          search for identities of relators
NeuralCodes/IndexedCover.lean            labelling the two families of relators
NeuralCodes/IdentityFamily.lean          simultaneous search for the identities
NeuralCodes/PresentationCochains.lean    exactness in abelian coefficients
NeuralCodes/PresentationFamily.lean      effective families of presentations
NeuralCodes/PresentationReduction.lean   geometric realization and Section 4
NeuralCodes/NumberPresentation.lean      numbering the generators and relators
NeuralCodes/CellLayout.lean              parameters of the presentation complex
NeuralCodes/CellCode.lean                encoding the attaching cycles
NeuralCodes/CellGrid.lean                edges and cone triangles
NeuralCodes/CellCones.lean               enumeration of all cones
NeuralCodes/CellRows.lean                primitive recursive list of generating faces
NeuralCodes/CellPoly.lean                fundamental group of the numbered complex
NeuralCodes/CellRealization.lean         realization and simple connectivity
NeuralCodes/CellSkeleton.lean            simple connectivity on the two-skeleton
NeuralCodes/CellHomology.lean            simplicial chains on the active vertices
NeuralCodes/CellHurewicz.lean            first homology and perfectness
NeuralCodes/CellWhitehead.lean           contractibility from connectivity and homology
NeuralCodes/CellContraction.lean         chain splittings and vanishing homology
NeuralCodes/ChainLists.lean              signed face lists as integral chains
NeuralCodes/ChainBoundary.lean           alternating boundary on lists
NeuralCodes/ChainMatrix.lean             tables of linear maps of chains
NeuralCodes/ChainTest.lean               checking a splitting on faces
NeuralCodes/ChainCertificate.lean        equivalence of splittings and table certificates
NeuralCodes/RelativeCollapse.lean        testing collapse onto a specified subcomplex
NeuralCodes/SkeletonCheck.lean           finite tests for equality of skeleta
NeuralCodes/CellCompletion.lean          enlargement certificates
NeuralCodes/CompletionSearch.lean        computable choice of an enlargement
NeuralCodes/ActiveVertices.lean          finite vertex set and edge-path group
NeuralCodes/TriangleLabels.lean          triangles in the edge-path presentation
NeuralCodes/TriangleBoundary.lean        two-cycles and abelian relations
NeuralCodes/SplitKernel.lean             splitting a central extension
NeuralCodes/RelatorCycle.lean            identities with specified signed multiplicities
NeuralCodes/Polygon.lean                 edge words and polygon fillings
NeuralCodes/TreeLift.lean                lifting generators along a spanning tree
NeuralCodes/PolygonGraft.lean            gluing fillings at a boundary edge
NeuralCodes/PolygonProduct.lean          concatenation and conjugation of fillings
NeuralCodes/PolygonCancel.lean           filling by free cancellation
NeuralCodes/CycleBasis.lean              integral basis of triangle cycles
NeuralCodes/CyclePolygon.lean            two fillings for each basis cycle
NeuralCodes/CellStep.lean                polygonal disks on natural number labels
NeuralCodes/CellBasis.lean               two-cycles and representative boundaries
NeuralCodes/BasisImage.lean              change of labels for a cycle basis
NeuralCodes/CollapseCycles.lean          cycles and boundaries under elementary collapses
NeuralCodes/CycleRetract.lean            transfer of cycles by a simplicial retraction
NeuralCodes/CellClones.lean              copies of vertices by elementary expansions
NeuralCodes/DiskCopy.lean                separating the boundary labels of two fillings
NeuralCodes/OnePair.lean                 expansion by one free pair
NeuralCodes/DiskCap.lean                 coning a triangulated disk
NeuralCodes/JoinCap.lean                 joining the apices along a path
NeuralCodes/CapBoundary.lean             chain identity for the two cones
NeuralCodes/CycleExposure.lean           tetrahedron boundary representing a cycle
NeuralCodes/ExposureFamily.lean          simultaneous representatives of a finite family
NeuralCodes/TetraChains.lean             integral homology after attaching tetrahedra
NeuralCodes/BoundaryBasis.lean           spanning and independence modulo boundaries
NeuralCodes/TetraCompletion.lean         lists for a complex with filled tetrahedra
NeuralCodes/AcyclicCompletion.lean       computable reduction to contractibility
NeuralCodes/RecognitionHardness.lean     undecidability and completeness in Section 4
NeuralCodes/PromisedInstances.lean       reductions on valid lists of exact sizes
Audit.lean                        statements and axiom checks
scripts/verify.sh                 verification of this package
NeuralCodes/ConvexSets.lean         realizations by convex sets that need not be open
NeuralCodes/Feedforward.lean        one-layer feedforward networks
NeuralCodes/MaxIntersection.lean    max intersection-complete codes
NeuralCodes/WegnerCollapse.lean     d-collapsible and d-Leray nerves
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
