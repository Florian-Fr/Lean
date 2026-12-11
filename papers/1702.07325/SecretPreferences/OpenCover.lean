module

public import SecretPreferences.Weighted
public import TopComb.FairDivision.OpenCover

@[expose] public section

/-! Paper-facing names for shared fair-division tools. -/

namespace SecretPreferences

export TopComb.FairDivision (
  openPreferenceWeight
  continuous_openPreferenceWeight
  openPreferenceWeight_nonneg
  openPreferenceWeight_pos_iff
  open_cover_matching
)

end SecretPreferences
