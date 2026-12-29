import TopComb.StellarMoves.FlagGraphs
import TopComb.StellarMoves.FlagSpheres
import TopComb.StellarMoves.MissingFaceSizes

/-! # Axiom audit of the library: Subdivisions of edges and flag complexes

Source: F. H. Lutz, E. Nevo, *Stellar theory for flag complexes*, arXiv:1302.5197. Each result is
checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/FlagStellarMoves.lean`. The file imports only the modules of the results it checks, not the
root `TopComb`. -/

-- Reduction of stellar subdivisions to edges.
#check TopComb.StellarMoves.stellarSubdivision_induction

/-- info:
  'TopComb.StellarMoves.stellarSubdivision_induction'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.stellarSubdivision_induction

-- The exchange of two edges.
#check TopComb.StellarMoves.stellarSubdivision_supportedCliqueComplex_eq

/-- info:
  'TopComb.StellarMoves.stellarSubdivision_supportedCliqueComplex_eq'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.stellarSubdivision_supportedCliqueComplex_eq

-- Barycentric subdivisions and the subdivision of an edge.
#check TopComb.StellarMoves.sameEdgeType_faceChains

/-- info:
  'TopComb.StellarMoves.sameEdgeType_faceChains'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.sameEdgeType_faceChains

-- The complex of the chains of faces.
#check TopComb.StellarMoves.map_barycentricSubdivision

/-- info:
  'TopComb.StellarMoves.map_barycentricSubdivision'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.map_barycentricSubdivision

-- Proposition 3.1.
#check TopComb.StellarMoves.reflTransGen_barycentricSubdivision

/-- info:
  'TopComb.StellarMoves.reflTransGen_barycentricSubdivision'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.reflTransGen_barycentricSubdivision

-- Corollary 4.1.
#check TopComb.StellarMoves.plHomeomorphic_iff_exists_edge_sequence

/-- info:
  'TopComb.StellarMoves.plHomeomorphic_iff_exists_edge_sequence'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.plHomeomorphic_iff_exists_edge_sequence

-- Main Theorem 1.2.
#check TopComb.StellarMoves.plHomeomorphic_iff_exists_flag_sequence

/-- info:
  'TopComb.StellarMoves.plHomeomorphic_iff_exists_flag_sequence'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.plHomeomorphic_iff_exists_flag_sequence

-- The subdivision of an edge of a clique complex.
#check TopComb.StellarMoves.isEdgeSubdivision_middleSubdivision

/-- info:
  'TopComb.StellarMoves.isEdgeSubdivision_middleSubdivision'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.isEdgeSubdivision_middleSubdivision

-- Corollary 1.3.
#check TopComb.StellarMoves.plHomeomorphic_cliqueComplex_iff

/-- info:
  'TopComb.StellarMoves.plHomeomorphic_cliqueComplex_iff'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.plHomeomorphic_cliqueComplex_iff

-- Subdivisions of edges preserve flag complexes (Lemma 5.2).
#check TopComb.StellarMoves.IsEdgeSubdivision.isFlag

/-- info:
  'TopComb.StellarMoves.IsEdgeSubdivision.isFlag'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.IsEdgeSubdivision.isFlag

-- The sizes of the missing faces, an edge in no missing face.
#check TopComb.StellarMoves.exists_missingFaceSizeSum_lt

/-- info:
  'TopComb.StellarMoves.exists_missingFaceSizeSum_lt'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.exists_missingFaceSizeSum_lt

-- The sizes of the missing faces, an edge in a missing face.
#check TopComb.StellarMoves.exists_missingFaceSizeSum_eq

/-- info:
  'TopComb.StellarMoves.exists_missingFaceSizeSum_eq'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.exists_missingFaceSizeSum_eq

-- Admissible contractions preserve flag complexes.
#check TopComb.StellarMoves.IsAdmissibleContraction.isFlag

/-- info:
  'TopComb.StellarMoves.IsAdmissibleContraction.isFlag'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.IsAdmissibleContraction.isFlag

-- Contractions of flag spheres.
#check TopComb.StellarMoves.isCombinatorialSphere_map_contractTo

/-- info:
  'TopComb.StellarMoves.isCombinatorialSphere_map_contractTo'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.isCombinatorialSphere_map_contractTo

-- The inverse of the subdivision of an edge.
#check TopComb.StellarMoves.IsEdgeSubdivision.isAdmissibleContraction

/-- info:
  'TopComb.StellarMoves.IsEdgeSubdivision.isAdmissibleContraction'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.IsEdgeSubdivision.isAdmissibleContraction

-- The octahedral sphere.
#check TopComb.StellarMoves.isCombinatorialSphere_octahedralSphere

/-- info:
  'TopComb.StellarMoves.isCombinatorialSphere_octahedralSphere'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.isCombinatorialSphere_octahedralSphere

-- Corollary 6.2.
#check TopComb.StellarMoves.isFlag_and_isCombinatorialSphere_iff_reflTransGen

/-- info:
  'TopComb.StellarMoves.isFlag_and_isCombinatorialSphere_iff_reflTransGen'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StellarMoves.isFlag_and_isCombinatorialSphere_iff_reflTransGen
