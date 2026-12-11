module

public import SecretPreferences.Weighted
public import TopComb.FairDivision.ClosedCover

@[expose] public section

/-! Paper-facing names for the shared preference matching theorem. -/

namespace SecretPreferences

export TopComb.FairDivision (
  preferenceWeight
  continuous_preferenceWeight
  preferenceWeight_nonneg
  preferenceWeight_pos_of_mem
  preferenceWeight_pos_iff
  closed_cover_matching
)

end SecretPreferences
