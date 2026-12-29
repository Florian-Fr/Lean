import TopComb.SkeletonChordal.Geometric
import TopComb.SkeletonChordal.Splitting
import TopComb.SkeletonChordal.Vertex
import TopComb.SkeletonChordal.Strict
import TopComb.SkeletonChordal.ConePath

/-! # Skeleton chordalities

B. Benedetti and M. Pavelka, arXiv:2607.21166. Main Theorems I–V,
Corollaries 41, 117, 135 and 142, and Theorems 40, 50, 88(II), 91(i), (ii),
126, 134 and 140.
-/

#check TopComb.SkeletonChordal.chordal_iff
/-- info: 'TopComb.SkeletonChordal.chordal_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.chordal_iff

#check TopComb.SkeletonChordal.emtander_iff
/-- info: 'TopComb.SkeletonChordal.emtander_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.emtander_iff

#check TopComb.SkeletonChordal.Subflag.chordal_iff
/-- info: 'TopComb.SkeletonChordal.Subflag.chordal_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.Subflag.chordal_iff

#check TopComb.SkeletonChordal.Chordal.nonadjacent
/-- info: 'TopComb.SkeletonChordal.Chordal.nonadjacent' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.Chordal.nonadjacent

#check TopComb.SkeletonChordal.Subflag.split_iff
/-- info: 'TopComb.SkeletonChordal.Subflag.split_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.Subflag.split_iff

#check TopComb.SkeletonChordal.Subflag.decomposition
/-- info: 'TopComb.SkeletonChordal.Subflag.decomposition' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.Subflag.decomposition

#check TopComb.SkeletonChordal.Simplicial.shedding
/-- info: 'TopComb.SkeletonChordal.Simplicial.shedding' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.Simplicial.shedding

#check TopComb.SkeletonChordal.Chordal.decomposable
/-- info: 'TopComb.SkeletonChordal.Chordal.decomposable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.Chordal.decomposable

#check TopComb.SkeletonChordal.Decomposable.clique
/-- info: 'TopComb.SkeletonChordal.Decomposable.clique' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.Decomposable.clique

#check TopComb.SkeletonChordal.Subflag.decomposable_iff
/-- info: 'TopComb.SkeletonChordal.Subflag.decomposable_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.Subflag.decomposable_iff

#check TopComb.SkeletonChordal.Decomposable.shellings
/-- info: 'TopComb.SkeletonChordal.Decomposable.shellings' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.Decomposable.shellings

#check TopComb.SkeletonChordal.Decomposable.sequential
/-- info: 'TopComb.SkeletonChordal.Decomposable.sequential' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.Decomposable.sequential

#check TopComb.SkeletonChordal.clique_of_sequential
/-- info: 'TopComb.SkeletonChordal.clique_of_sequential' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.clique_of_sequential

#check TopComb.SkeletonChordal.Subflag.tfae
/-- info: 'TopComb.SkeletonChordal.Subflag.tfae' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.Subflag.tfae

#check TopComb.SkeletonChordal.geometric_of_layer_cm
/-- info: 'TopComb.SkeletonChordal.geometric_of_layer_cm' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.geometric_of_layer_cm

#check TopComb.SkeletonChordal.geochordal_of_sequential
/-- info: 'TopComb.SkeletonChordal.geochordal_of_sequential' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.geochordal_of_sequential

#check TopComb.SkeletonChordal.FacetChordal.vertex
/-- info: 'TopComb.SkeletonChordal.FacetChordal.vertex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.FacetChordal.vertex

#check TopComb.SkeletonChordal.vertex_iff
/-- info: 'TopComb.SkeletonChordal.vertex_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.vertex_iff

#check TopComb.SkeletonChordal.FacetChordal.weak_vertex
/-- info: 'TopComb.SkeletonChordal.FacetChordal.weak_vertex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.FacetChordal.weak_vertex

#check TopComb.SkeletonChordal.FacetChordal.weak_ridge
/-- info: 'TopComb.SkeletonChordal.FacetChordal.weak_ridge' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.FacetChordal.weak_ridge

#check TopComb.SkeletonChordal.UnitInterval.chordal
/-- info: 'TopComb.SkeletonChordal.UnitInterval.chordal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.UnitInterval.chordal

#check TopComb.SkeletonChordal.Underclosed.chordal
/-- info: 'TopComb.SkeletonChordal.Underclosed.chordal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.Underclosed.chordal

#check TopComb.SkeletonChordal.strict_interval
/-- info: 'TopComb.SkeletonChordal.strict_interval' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.strict_interval

#check TopComb.SkeletonChordal.Underclosed.weaklyClosed
/-- info: 'TopComb.SkeletonChordal.Underclosed.weaklyClosed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.Underclosed.weaklyClosed

#check TopComb.SkeletonChordal.weaklyClosed_not_underclosed
/-- info: 'TopComb.SkeletonChordal.weaklyClosed_not_underclosed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SkeletonChordal.weaklyClosed_not_underclosed
