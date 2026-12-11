module

public import SecretPreferences.Surjectivity
public import TopComb.FairDivision.Weighted

@[expose] public section

/-! Paper-facing names for the shared preference matching theorem. -/

namespace SecretPreferences

export TopComb.FairDivision (
  card_lt_positive_columns
  matching_of_row_col_sums
  weighted_matching
)

end SecretPreferences
