module

public import SecretPreferences.Interpolation
public import SecretPreferences.Surjectivity
public import TopComb.FairDivision.Sperner

@[expose] public section

/-! Paper-facing names for the shared Sperner labeling interface. -/

namespace SecretPreferences

export TopComb.FairDivision (
  IsSpernerLabeling
  labelingMap
  labelingMap_eq_sum
  labelingMap_mem
  labelingMap_zero_coordinate
  labelingMap_zero_of_not_mem_image
  weighted_labelingMap_surjective
  sperner
)

end SecretPreferences
