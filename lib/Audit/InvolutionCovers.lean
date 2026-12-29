import TopComb.Index.InvolutionCovers.Equivalences

/-! # Axiom audit: equivalent formulations of the Borsuk–Ulam theorem

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/InvolutionCovers.lean`.

Source: P. Bacon, *Equivalent formulations of the Borsuk–Ulam theorem*, Canad. J. Math. 18 (1966),
492–502. -/

#check TopComb.InvolutionCovers.tfae

/--
info: 'TopComb.InvolutionCovers.tfae' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.tfae

#check TopComb.InvolutionCovers.ClosedSeveredBound.openSeveredBound

/--
info: 'TopComb.InvolutionCovers.ClosedSeveredBound.openSeveredBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.ClosedSeveredBound.openSeveredBound

#check TopComb.InvolutionCovers.HasHalvings.of_succ

/--
info: 'TopComb.InvolutionCovers.HasHalvings.of_succ' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.HasHalvings.of_succ

#check TopComb.InvolutionCovers.OpenSeveredBound.hasHalvings

/--
info: 'TopComb.InvolutionCovers.OpenSeveredBound.hasHalvings' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.OpenSeveredBound.hasHalvings

#check TopComb.InvolutionCovers.HasHalvings.complementaryPoint

/--
info: 'TopComb.InvolutionCovers.HasHalvings.complementaryPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.HasHalvings.complementaryPoint

#check TopComb.InvolutionCovers.ComplementaryPoint.noSmallCover

/--
info: 'TopComb.InvolutionCovers.ComplementaryPoint.noSmallCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.ComplementaryPoint.noSmallCover

#check TopComb.InvolutionCovers.NoSmallCover.closedSeveredBound

/--
info: 'TopComb.InvolutionCovers.NoSmallCover.closedSeveredBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.NoSmallCover.closedSeveredBound

#check TopComb.InvolutionCovers.HasHalvings.alternatingCover

/--
info: 'TopComb.InvolutionCovers.HasHalvings.alternatingCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.HasHalvings.alternatingCover

#check TopComb.InvolutionCovers.AlternatingCover.noSmallCover

/--
info: 'TopComb.InvolutionCovers.AlternatingCover.noSmallCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.AlternatingCover.noSmallCover

#check TopComb.InvolutionCovers.HasHalvings.alternatingHalfCover

/--
info: 'TopComb.InvolutionCovers.HasHalvings.alternatingHalfCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.HasHalvings.alternatingHalfCover

#check TopComb.InvolutionCovers.AlternatingHalfCover.alternatingPairs

/--
info: 'TopComb.InvolutionCovers.AlternatingHalfCover.alternatingPairs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.AlternatingHalfCover.alternatingPairs

#check TopComb.InvolutionCovers.AlternatingPairs.alternatingHalfCover

/--
info: 'TopComb.InvolutionCovers.AlternatingPairs.alternatingHalfCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.AlternatingPairs.alternatingHalfCover

#check TopComb.InvolutionCovers.AlternatingHalfCover.halfCoverPoint

/--
info: 'TopComb.InvolutionCovers.AlternatingHalfCover.halfCoverPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.AlternatingHalfCover.halfCoverPoint

#check TopComb.InvolutionCovers.HalfCoverPoint.signedCoverPoint

/--
info: 'TopComb.InvolutionCovers.HalfCoverPoint.signedCoverPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.HalfCoverPoint.signedCoverPoint

#check TopComb.InvolutionCovers.SignedCoverPoint.halfCoverPoint

/--
info: 'TopComb.InvolutionCovers.SignedCoverPoint.halfCoverPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.SignedCoverPoint.halfCoverPoint

#check TopComb.InvolutionCovers.HalfCoverPoint.closedSeveredBound

/--
info: 'TopComb.InvolutionCovers.HalfCoverPoint.closedSeveredBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.HalfCoverPoint.closedSeveredBound

#check TopComb.InvolutionCovers.AlternatingHalfCover.closedSeveredIntersection

/--
info: 'TopComb.InvolutionCovers.AlternatingHalfCover.closedSeveredIntersection'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.AlternatingHalfCover.closedSeveredIntersection

#check TopComb.InvolutionCovers.ClosedSeveredIntersection.openSeveredIntersection

/--
info: 'TopComb.InvolutionCovers.ClosedSeveredIntersection.openSeveredIntersection'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.ClosedSeveredIntersection.openSeveredIntersection

#check TopComb.InvolutionCovers.OpenSeveredIntersection.openSeveredBound

/--
info: 'TopComb.InvolutionCovers.OpenSeveredIntersection.openSeveredBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.OpenSeveredIntersection.openSeveredBound

#check TopComb.InvolutionCovers.OpenSeveredBound.noMapToSphere

/--
info: 'TopComb.InvolutionCovers.OpenSeveredBound.noMapToSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.OpenSeveredBound.noMapToSphere

#check TopComb.InvolutionCovers.NoMapToSphere.oddMapsVanish

/--
info: 'TopComb.InvolutionCovers.NoMapToSphere.oddMapsVanish' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.NoMapToSphere.oddMapsVanish

#check TopComb.InvolutionCovers.OddMapsVanish.antipodesIdentified

/--
info: 'TopComb.InvolutionCovers.OddMapsVanish.antipodesIdentified' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.OddMapsVanish.antipodesIdentified

#check TopComb.InvolutionCovers.AntipodesIdentified.closedSeveredBound

/--
info: 'TopComb.InvolutionCovers.AntipodesIdentified.closedSeveredBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.AntipodesIdentified.closedSeveredBound

#check TopComb.InvolutionCovers.hasHalvings_image_iff

/--
info: 'TopComb.InvolutionCovers.hasHalvings_image_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.hasHalvings_image_iff

#check TopComb.InvolutionCovers.antipodesIdentified_of_map

/--
info: 'TopComb.InvolutionCovers.antipodesIdentified_of_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.antipodesIdentified_of_map

#check TopComb.InvolutionCovers.closedSeveredBound_sphere

/--
info: 'TopComb.InvolutionCovers.closedSeveredBound_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionCovers.closedSeveredBound_sphere
