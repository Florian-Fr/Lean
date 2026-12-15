module

public import TopComb.Rips.Critical.ModulusSharp
public import GHSpheres.ModulusSharp

@[expose] public section

/-! # Exact Dubins–Schwarz modulus for odd functions on consecutive spheres

Theorem 7.1 is proved in `TopComb.Rips` (`Rips/Critical/ModulusSharp.lean` of the library);
this module gives it its names in this package. -/

namespace GHSpheres

/-- The regular simplex angle bounds the oscillation of every odd function whenever
the source dimension exceeds the target dimension. -/
alias simplexAngle_le_modDisc := TopComb.Rips.simplexAngle_le_modDisc

/-- Theorem 7.1. For consecutive spheres the Dubins–Schwarz bound is attained. -/
alias dubinsSchwarz_attained := TopComb.Rips.dubinsSchwarz_attained

/-- The attained lower bound includes the two-point target sphere, whose simplex angle is π. -/
alias dubinsSchwarz_attained_all := TopComb.Rips.dubinsSchwarz_attained_all

end GHSpheres
