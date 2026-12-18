import TopComb.Index.SchrijverBoxComplex

/-! # Axiom audit of the box complexes of Schrijver graphs

Prints the main results of `Index/SchrijverBoxComplex.lean` (odd maps from spheres to the box
complexes `B₀` and `B` of Schrijver graphs through Gale's lemma, and `ind = coind = ht` for `B`)
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
Run with `lake env lean -DwarningAsError=true Audit/SchrijverBoxComplex.lean`. -/

-- Odd maps from weights into B₀(G) (Index/SchrijverBoxComplex.lean).
#check TopComb.BoxComplex.coindexGE_of_weights

/-- info: 'TopComb.BoxComplex.coindexGE_of_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.coindexGE_of_weights

-- Graph homomorphisms push B₀ coindex bounds forward (Index/SchrijverBoxComplex.lean).
#check TopComb.BoxComplex.coindexGE_of_hom

/-- info: 'TopComb.BoxComplex.coindexGE_of_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.coindexGE_of_hom

-- Odd maps from weights into |B(G)| (Index/SchrijverBoxComplex.lean).
#check TopComb.Lovasz.coindexGE_boxComplex_of_weights

/-- info: 'TopComb.Lovasz.coindexGE_boxComplex_of_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.coindexGE_boxComplex_of_weights

-- The involution on |B(G)| is free (Index/SchrijverBoxComplex.lean).
#check TopComb.Lovasz.boxComplex_neg_one_smul_ne

/-- info: 'TopComb.Lovasz.boxComplex_neg_one_smul_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.boxComplex_neg_one_smul_ne

-- The action on |B(G)| is free, as IsFreeAction (Index/SchrijverBoxComplex.lean).
#check TopComb.Lovasz.isFreeAction_boxComplex

/-- info: 'TopComb.Lovasz.isFreeAction_boxComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.isFreeAction_boxComplex

-- Colourings bound the index of |B(G)| (Index/SchrijverBoxComplex.lean).
#check TopComb.Lovasz.indexLE_boxComplex_of_colorable

/-- info: 'TopComb.Lovasz.indexLE_boxComplex_of_colorable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.indexLE_boxComplex_of_colorable

-- Odd maps from S^d into |B(G)| give χ(G) ≥ d + 2 (Index/SchrijverBoxComplex.lean).
#check TopComb.Lovasz.le_chromaticNumber_of_coindexGE

/-- info: 'TopComb.Lovasz.le_chromaticNumber_of_coindexGE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.le_chromaticNumber_of_coindexGE

-- Gale's lemma at the lifted moment points (Index/SchrijverBoxComplex.lean).
#check TopComb.SchrijverBox.exists_stable_liftedGaleValue_pos

/-- info: 'TopComb.SchrijverBox.exists_stable_liftedGaleValue_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SchrijverBox.exists_stable_liftedGaleValue_pos

-- An odd map S^{d+1} → B₀(SG(d + 2k, k)) (Index/SchrijverBoxComplex.lean).
#check TopComb.BoxComplex.coindexGE_schrijverGraph

/-- info: 'TopComb.BoxComplex.coindexGE_schrijverGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.coindexGE_schrijverGraph

-- ind B₀(SG(d + 2k, k)) ≤ d + 1 (Index/SchrijverBoxComplex.lean).
#check TopComb.BoxComplex.indexLE_schrijverGraph

/-- info: 'TopComb.BoxComplex.indexLE_schrijverGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.indexLE_schrijverGraph

-- An odd map S^{d+1} → B₀(KG(d + 2k, k)) through SG(d + 2k, k) (Index/SchrijverBoxComplex.lean).
#check TopComb.BoxComplex.coindexGE_kneserGraph_gale

/-- info: 'TopComb.BoxComplex.coindexGE_kneserGraph_gale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.coindexGE_kneserGraph_gale

-- An odd map S^d → |B(SG(d + 2k, k))| (Index/SchrijverBoxComplex.lean).
#check TopComb.Lovasz.coindexGE_boxComplex_schrijverGraph

/-- info: 'TopComb.Lovasz.coindexGE_boxComplex_schrijverGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.coindexGE_boxComplex_schrijverGraph

-- An odd map |B(SG(d + 2k, k))| → S^d from the colouring (Index/SchrijverBoxComplex.lean).
#check TopComb.Lovasz.indexLE_boxComplex_schrijverGraph

/-- info: 'TopComb.Lovasz.indexLE_boxComplex_schrijverGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.indexLE_boxComplex_schrijverGraph

-- ind B(SG(d + 2k, k)) = d (Index/SchrijverBoxComplex.lean).
#check TopComb.Lovasz.ind_boxComplex_schrijverGraph

/-- info: 'TopComb.Lovasz.ind_boxComplex_schrijverGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.ind_boxComplex_schrijverGraph

-- coind B(SG(d + 2k, k)) = d (Index/SchrijverBoxComplex.lean).
#check TopComb.Lovasz.coind_boxComplex_schrijverGraph

/-- info: 'TopComb.Lovasz.coind_boxComplex_schrijverGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.coind_boxComplex_schrijverGraph

-- ht B(SG(d + 2k, k)) = d (Index/SchrijverBoxComplex.lean).
#check TopComb.Lovasz.ht_boxComplex_schrijverGraph

/-- info: 'TopComb.Lovasz.ht_boxComplex_schrijverGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.ht_boxComplex_schrijverGraph

-- ind B(KG(d + 2k, k)) = d (Index/SchrijverBoxComplex.lean).
#check TopComb.Lovasz.ind_boxComplex_kneserGraph

/-- info: 'TopComb.Lovasz.ind_boxComplex_kneserGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.ind_boxComplex_kneserGraph

-- coind B(KG(d + 2k, k)) = d (Index/SchrijverBoxComplex.lean).
#check TopComb.Lovasz.coind_boxComplex_kneserGraph

/-- info: 'TopComb.Lovasz.coind_boxComplex_kneserGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.coind_boxComplex_kneserGraph

-- ht B(KG(d + 2k, k)) = d (Index/SchrijverBoxComplex.lean).
#check TopComb.Lovasz.ht_boxComplex_kneserGraph

/-- info: 'TopComb.Lovasz.ht_boxComplex_kneserGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.ht_boxComplex_kneserGraph

-- Schrijver's bound χ(SG(d + 2k, k)) ≥ d + 2 through B (Index/SchrijverBoxComplex.lean).
#check TopComb.Lovasz.le_chromaticNumber_schrijverGraph

/-- info: 'TopComb.Lovasz.le_chromaticNumber_schrijverGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.le_chromaticNumber_schrijverGraph

-- Lovász's bound χ(KG(d + 2k, k)) ≥ d + 2 through B (Index/SchrijverBoxComplex.lean).
#check TopComb.Lovasz.le_chromaticNumber_kneserGraph

/-- info: 'TopComb.Lovasz.le_chromaticNumber_kneserGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.le_chromaticNumber_kneserGraph

-- Further guards (2026-12-18).

#check TopComb.Lovasz.coindexGE_boxComplex_kneserGraph
/--
info: 'TopComb.Lovasz.coindexGE_boxComplex_kneserGraph' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lovasz.coindexGE_boxComplex_kneserGraph

#check SimpleGraph.chromaticNumber_kneserGraph_fin
/--
info: 'SimpleGraph.chromaticNumber_kneserGraph_fin' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.chromaticNumber_kneserGraph_fin
