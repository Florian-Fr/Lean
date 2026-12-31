module

public import TopComb.Hedetniemi.Endgame.Counterexample
public import TopComb.Hedetniemi.Join.Defect

/-!
# A join of defect at least three

The finite free simplicial `ℤ/2`-complexes `L` and `K` with `ind L = ind K = 398` and
`ind (L × K) = 395` of `Endgame.topological_hedetniemi_counterexample` satisfy
`ind (L ∗ K) ≤ ind L + ind K + 1 - 3`.
-/

@[expose] public section

namespace TopComb.Hedetniemi

/-- There are finite free simplicial `ℤ/2`-complexes of index `398` with a product of index
`395`. -/
theorem isIndexPair_398_395 : IsIndexPair 398 395 :=
  Endgame.topological_hedetniemi_counterexample

/-- **There are finite free simplicial `ℤ/2`-complexes with defect at least three**:
`δ(L, K) = ind L + ind K + 1 - ind (L ∗ K) ≥ 398 - 395`, by Corollary 3 of *Counterexamples to the
topological Hedetniemi conjecture*. -/
theorem existsJoinDefectGE_three : ExistsJoinDefectGE 3 :=
  (existsJoinDefectGE_of_isIndexPair isIndexPair_398_395).mono (by norm_num)

end TopComb.Hedetniemi
