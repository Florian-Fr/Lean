import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic
import TopComb.Kneser.AFL

/-!
# Chromatic numbers of Kneser graphs and hypergraphs

`SimpleGraph.kneserGraph V k` is the graph of the `k`-element subsets of `V`, adjacent when they are
disjoint, and `SimpleGraph.chromaticNumber_kneserGraph` Lovász's theorem on its chromatic number.

For hypergraphs, `TopComb.kSets n k` is the family of `k`-element subsets of `Fin n`, and
`familyChromatic r F` the least number of colors for which no `r` pairwise disjoint members of `F`
have the same color; `familyChromatic_kSets_of_isPrimePow` is the theorem of Alon, Frankl and Lovász
for prime powers `r`.
-/

open TopComb

/-- The chromatic number of the Petersen graph, the Kneser graph of the two-element subsets of a
set with five elements, is three. -/
example : (SimpleGraph.kneserGraph (Fin 5) 2).chromaticNumber = 3 := by
  simpa using SimpleGraph.chromaticNumber_kneserGraph_fin (n := 5) (k := 2) (by norm_num) (by norm_num)

/-- Two colors, and no fewer, are needed for the pairs in a set with seven elements such that no
three pairwise disjoint pairs have the same color. -/
example : familyChromatic 3 (kSets 7 2) = 2 := by
  simpa using familyChromatic_kSets_of_isPrimePow Nat.prime_three.isPrimePow
    (k := 2) (n := 7) (by norm_num) (by norm_num)
