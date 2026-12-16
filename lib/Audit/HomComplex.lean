import TopComb.Index.HomComplex

/-! # Axiom audit of Hom complexes from complete graphs

Prints the main results of `Index/HomComplex.lean` (`Hom(Kₘ, G)` with the exchange of two
vertices of `Kₘ`, the index, coindex and height of `Hom(Kₘ, Kₙ)`, and Babson–Kozlov's bound)
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
Run with `lake env lean -DwarningAsError=true Audit/HomComplex.lean`. -/

-- The exchange of two vertices of Kₘ is a free involution.
#check TopComb.HomComplex.HomK.neg_one_smul_ne

/-- info: 'TopComb.HomComplex.HomK.neg_one_smul_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomK.neg_one_smul_ne

-- A graph homomorphism induces an equivariant map.
#check TopComb.HomComplex.HomK.mapEquivariant

/-- info: 'TopComb.HomComplex.HomK.mapEquivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomK.mapEquivariant

-- Hom(Kₘ, Kₙ) is empty for n < m.
#check TopComb.HomComplex.HomK.le_card

/-- info: 'TopComb.HomComplex.HomK.le_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomK.le_card

-- Index bound for Hom(Kₘ, Kₘ₊ₐ) through moment vectors.
#check TopComb.HomComplex.HomK.indexLE_complete

/-- info: 'TopComb.HomComplex.HomK.indexLE_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomK.indexLE_complete

-- Coindex bound for Hom(Kₘ, Kₘ₊ₐ).
#check TopComb.HomComplex.HomK.coindexGE_complete

/-- info: 'TopComb.HomComplex.HomK.coindexGE_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomK.coindexGE_complete

-- ind Hom(Kₘ, Kₘ₊ₐ) = d.
#check TopComb.HomComplex.HomK.ind_complete

/-- info: 'TopComb.HomComplex.HomK.ind_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomK.ind_complete

-- coind Hom(Kₘ, Kₘ₊ₐ) = d.
#check TopComb.HomComplex.HomK.coind_complete

/-- info: 'TopComb.HomComplex.HomK.coind_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomK.coind_complete

-- ht Hom(Kₘ, Kₘ₊ₐ) = d.
#check TopComb.HomComplex.HomK.ht_complete

/-- info: 'TopComb.HomComplex.HomK.ht_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomK.ht_complete

-- A colouring bounds the index of Hom(Kₘ, G).
#check TopComb.HomComplex.HomK.indexLE_of_colorable

/-- info: 'TopComb.HomComplex.HomK.indexLE_of_colorable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomK.indexLE_of_colorable

-- Height against the number of colours.
#check TopComb.HomComplex.HomK.le_of_heightGE_of_colorable

/-- info: 'TopComb.HomComplex.HomK.le_of_heightGE_of_colorable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomK.le_of_heightGE_of_colorable

-- Babson–Kozlov's bound from the height.
#check TopComb.HomComplex.HomK.le_chromaticNumber_of_heightGE

/-- info: 'TopComb.HomComplex.HomK.le_chromaticNumber_of_heightGE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomK.le_chromaticNumber_of_heightGE

-- Babson–Kozlov's bound from ht.
#check TopComb.HomComplex.HomK.le_chromaticNumber_of_le_ht

/-- info: 'TopComb.HomComplex.HomK.le_chromaticNumber_of_le_ht' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomK.le_chromaticNumber_of_le_ht

-- Babson–Kozlov's bound from the coindex.
#check TopComb.HomComplex.HomK.le_chromaticNumber_of_coindexGE

/-- info: 'TopComb.HomComplex.HomK.le_chromaticNumber_of_coindexGE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomK.le_chromaticNumber_of_coindexGE
