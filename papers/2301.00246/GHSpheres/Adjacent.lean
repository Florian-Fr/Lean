module

public import GHSpheres.HemisphereGeometry
public import GHSpheres.HemisphereRelation

@[expose] public section

/-! # The Gromov–Hausdorff upper bound for adjacent spheres -/

namespace GHSpheres

open TopComb.Rips

/-- **Theorem 1.2.** For every n ≥ 1 the distance between the unit geodesic
spheres of dimensions n and n+1 is at most π/3. -/
theorem two_ghDist_le (n : ℕ) (hn : 1 ≤ n) :
    2 * GromovHausdorff.ghDist (GeoSphere n) (GeoSphere (n+1)) ≤ 2*Real.pi/3 :=
  (exists_hemisphereGeometry n hn).some.two_ghDist_le

end GHSpheres
