import TopComb.BorsukUlam
import TopComb.BorsukUlamLyusternikShnirelman
import TopComb.Index.Relations
import TopComb.Volovikov.FreeRepresentation
import TopComb.Tverberg.Tverberg
import TopComb.ColoredTverberg.Main
import TopComb.FairDivision.Sperner
import TopComb.FairDivision.KKM
import TopComb.MassPartition.HamSandwich
import TopComb.Necklace.Measures
import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic
import TopComb.Kneser.AFL
import TopComb.Nerve.NerveLemma
import TopComb.Connectivity.SpaceJoin
import TopComb.GCW.Whitehead
import TopComb.GCW.WhiteheadSets
import TopComb.TransformationGroups.SliceTheorem
import TopComb.Smith.Spheres
import TopComb.Smith.Singular
import TopComb.BurnsideRing.Congruences

/-!
# The stable names of the entry modules

The names listed in the section "Entry modules" of `lib/README.md`. This file does not compile if
one of them is missing or deprecated. To see a statement, write `#check` in place of `stable`.
-/

/-- `stable name` checks that `name` exists and is not deprecated. -/
macro "stable " name:ident : command => `(#guard_msgs (drop info) in #check @$name)

-- 1. Borsuk–Ulam, Lyusternik–Shnirel'man
stable TopComb.BorsukUlam.exists_antipodal_eq
stable TopComb.BorsukUlam.exists_zero_of_odd
stable TopComb.BorsukUlam.no_odd_map
stable TopComb.BorsukUlam.exists_antipodal_mem_of_closed_cover
-- 2. ℤ/2-index, coindex, height
stable TopComb.Z2.ind_sphere
stable TopComb.Z2.coind_le_ht
stable TopComb.Z2.ht_le_ind
-- 3. Dold's theorem for representations
stable TopComb.exists_eq_zero_of_freeRepresentation
-- 4. Topological Tverberg, van Kampen–Flores
stable TopComb.topological_tverberg
stable TopComb.van_kampen_flores
stable TopComb.k5_not_planar
-- 5. Optimal colored Tverberg
stable TopComb.optimal_colored_tverberg
-- 6. Sperner, KKM, colorful KKM
stable TopComb.FairDivision.sperner
stable TopComb.FairDivision.colorful_kkm
stable TopComb.FairDivision.strong_colorful_kkm
-- 7. Ham sandwich, equipartitions
stable TopComb.MassPartition.exists_hyperplane_bisecting
stable TopComb.MassPartition.exists_hyperplane_bisecting_of_absolutelyContinuous
-- 8. Necklace splitting, Hobby–Rice
stable TopComb.Necklace.necklace_unitInterval
stable TopComb.Necklace.hobby_rice_unitInterval
-- 9. Colorings of Kneser graphs and hypergraphs
stable SimpleGraph.chromaticNumber_kneserGraph
stable TopComb.familyChromatic_kSets_of_isPrimePow
-- 10. Nerve lemma
stable TopComb.Nerve.nonempty_homotopyEquiv_nerve_of_finite_cover
-- 11. Connectivity of joins
stable TopComb.isConnBelow_quotientJoin
stable TopComb.isNConnected_quotientJoin
-- 12. `G`-CW complexes, equivariant Whitehead theorem
stable TopComb.RelGCWComplex
stable TopComb.RelGCWComplex.exists_cellular_homotopy
stable TopComb.RelGCWComplex.exists_gHomotopyEquiv
-- 13. Slice theorem for compact Lie groups
stable TopComb.exists_isSlice_of_lieGroup
stable TopComb.exists_isTube_of_lieGroup
-- 14. Smith theory for `p`-groups
stable TopComb.Smith.fixed_isModHomologySphere
stable TopComb.Smith.fixed_isModHomologyDisk
stable TopComb.Smith.singular_fixed_isModHomologySphere
-- 15. Burnside ring, Dress's congruences
stable TopComb.BurnsideRing.mem_range_ghostHom_iff
