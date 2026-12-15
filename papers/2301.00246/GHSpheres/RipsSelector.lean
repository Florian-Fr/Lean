module

public import TopComb.Rips.Critical.OddSelector

@[expose] public section

/-! # Selecting a vertex near each point of a Rips realization

The selection results are proved in `TopComb.Rips` (`Rips/Critical/OddSelector.lean` of the
library); this module gives them their names in this package. -/

namespace GHSpheres

/-- Near `p`, every vertex of maximum weight belongs to the support of `p`. -/
alias max_vertex_in_support_near := TopComb.Rips.max_vertex_in_support_near

/-- A fixed-point-free flag complex admits an equivariant choice of a maximum-weight vertex. -/
alias exists_odd_vertex_selector := TopComb.Rips.exists_odd_vertex_selector

/-- Lemma 7.7 for a metric realization of a free flag complex. Adjacency bounds
the distances between labels. No continuity of the selected labels is required. -/
alias lemma77_flag := TopComb.Rips.exists_odd_modDisc_le_of_flagMap

end GHSpheres
