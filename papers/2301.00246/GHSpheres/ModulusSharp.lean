module

public import TopComb.Rips.Critical.ModulusSharp
public import GHSpheres.RipsSelector

@[expose] public section

/-! # Sharpness of the geodesic modulus bound

Theorem 7.6 is proved in `TopComb.Rips` (`Rips/Critical/ModulusSharp.lean` of the library);
this module gives it and its consequences their names in this package. -/

namespace GHSpheres

/-- An attained coindex scale gives an odd function with the same modulus bound. -/
alias exists_odd_modDisc_le_of_coindex := TopComb.Rips.exists_odd_modDisc_le_of_coindex

/-- Theorem 7.6. Odd functions approach the critical coindex scale to arbitrary precision. -/
alias exists_odd_modDisc_le := TopComb.Rips.exists_odd_modDisc_le

/-- The critical scale equals the infimum of the moduli of all odd functions. -/
alias odd_modDisc_iInf_eq_cnk := TopComb.Rips.odd_modDisc_iInf_eq_cnk

end GHSpheres
