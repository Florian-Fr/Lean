module

public import SecretPreferences.Basic
public import TopComb.FairDivision.Interpolation

@[expose] public section

/-! Paper-facing names for shared fair-division tools. -/

namespace SecretPreferences

export TopComb.FairDivision (
  VertexInterpolation
  exists_vertexInterpolation
  vertexInterpolation
  card_face_le
  mem_facets_of_card_eq
)

namespace VertexInterpolation

export TopComb.FairDivision.VertexInterpolation (exists_weights)

end VertexInterpolation

end SecretPreferences
