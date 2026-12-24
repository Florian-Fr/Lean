module

import TomDieck.ChapterII.Section6Spectra
import TomDieck.ChapterII.Section7Boundary

/-! The statements of `TomDieck/ChapterII/Section6Spectra.lean` and
`TomDieck/ChapterII/Section7Boundary.lean` (Chapter II: spectra indexed by representations, relative
groups, additivity and connectivity, pp. 141-147, and the maps `ζ_H` as transformations of homology
theories, p. 153): each `#print axioms` is guarded to list only Lean's three standard axioms. -/

#check @TomDieck.definition_II_6_2
/--
info: 'TomDieck.definition_II_6_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.definition_II_6_2

#check @TomDieck.spectrumGroup_II_6
/--
info: 'TomDieck.spectrumGroup_II_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.spectrumGroup_II_6

#check @TomDieck.spectrumGroup_II_6_limit
/--
info: 'TomDieck.spectrumGroup_II_6_limit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.spectrumGroup_II_6_limit

#check @TomDieck.spectrumGroup_II_6_map
/--
info: 'TomDieck.spectrumGroup_II_6_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.spectrumGroup_II_6_map

#check @TomDieck.proposition_II_6_3_spectrum
/--
info: 'TomDieck.proposition_II_6_3_spectrum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_II_6_3_spectrum

#check @TomDieck.proposition_II_6_4_spectrum
/--
info: 'TomDieck.proposition_II_6_4_spectrum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_II_6_4_spectrum

#check @TomDieck.proposition_II_6_4_spectrum_finite
/--
info: 'TomDieck.proposition_II_6_4_spectrum_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.proposition_II_6_4_spectrum_finite

#check @TomDieck.display_II_6_5_spectrum
/--
info: 'TomDieck.display_II_6_5_spectrum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_6_5_spectrum

#check @TomDieck.display_II_6_6_spectrum
/--
info: 'TomDieck.display_II_6_6_spectrum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_6_6_spectrum

#check @TomDieck.display_II_6_5_spectrum_natural
/--
info: 'TomDieck.display_II_6_5_spectrum_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.display_II_6_5_spectrum_natural

#check @TomDieck.homology_II_6_spectrum
/--
info: 'TomDieck.homology_II_6_spectrum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.homology_II_6_spectrum

#check @TomDieck.cohomology_II_6_spectrum
/--
info: 'TomDieck.cohomology_II_6_spectrum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.cohomology_II_6_spectrum

#check @TomDieck.spheres_II_6
/--
info: 'TomDieck.spheres_II_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.spheres_II_6

#check @TomDieck.spheres_II_6_equiv
/--
info: 'TomDieck.spheres_II_6_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.spheres_II_6_equiv

#check @TomDieck.spheres_II_6_equiv_rep
/--
info: 'TomDieck.spheres_II_6_equiv_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.spheres_II_6_equiv_rep

#check @TomDieck.spheres_II_6_equiv_natural
/--
info: 'TomDieck.spheres_II_6_equiv_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.spheres_II_6_equiv_natural

#check @TomDieck.isPairOf_II_6
/--
info: 'TomDieck.isPairOf_II_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.isPairOf_II_6

#check @TomDieck.relativeGroup_II_6
/--
info: 'TomDieck.relativeGroup_II_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.relativeGroup_II_6

#check @TomDieck.exactSequence_II_6
/--
info: 'TomDieck.exactSequence_II_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.exactSequence_II_6

#check @TomDieck.excision_II_6
/--
info: 'TomDieck.excision_II_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.excision_II_6

#check @TomDieck.transformation_II_6
/--
info: 'TomDieck.transformation_II_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.transformation_II_6

#check @TomDieck.additive_II_6_spectrum
/--
info: 'TomDieck.additive_II_6_spectrum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.additive_II_6_spectrum

#check @TomDieck.connectivity_II_6_wedge
/--
info: 'TomDieck.connectivity_II_6_wedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.connectivity_II_6_wedge

#check @TomDieck.fixedPoints_II_6
/--
info: 'TomDieck.fixedPoints_II_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.fixedPoints_II_6

#check @TomDieck.connectivity_II_6_j
/--
info: 'TomDieck.connectivity_II_6_j' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.connectivity_II_6_j

#check @TomDieck.suspension_II_7
/--
info: 'TomDieck.suspension_II_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.suspension_II_7

#check @TomDieck.weylTheory_II_7
/--
info: 'TomDieck.weylTheory_II_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.weylTheory_II_7

#check @TomDieck.stableTheory_II_7
/--
info: 'TomDieck.stableTheory_II_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.stableTheory_II_7

#check @TomDieck.transformation_II_7
/--
info: 'TomDieck.transformation_II_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.transformation_II_7

#check @TomDieck.transformation_II_7_apply
/--
info: 'TomDieck.transformation_II_7_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.transformation_II_7_apply

#check @TomDieck.weylClass_II_7
/--
info: 'TomDieck.weylClass_II_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.weylClass_II_7

#check @TomDieck.boundary_II_7
/--
info: 'TomDieck.boundary_II_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.boundary_II_7

#check @TomDieck.pairBoundary_II_7
/--
info: 'TomDieck.pairBoundary_II_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.pairBoundary_II_7

#check @TomDieck.stablePairs_II_7
/--
info: 'TomDieck.stablePairs_II_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TomDieck.stablePairs_II_7
