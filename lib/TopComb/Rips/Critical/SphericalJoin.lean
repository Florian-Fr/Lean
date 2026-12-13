module

public import TopComb.Rips.Critical.GeoSphere
public import TopComb.Index.JoinMaps

@[expose] public section

/-! # A quotient presentation of the join of a sphere and the circle

The case `b = 1` of `TopComb.SphereJoin` and `TopComb.coindexGE_of_sphereJoin`
(`TopComb/Index/JoinMaps.lean`), in the coordinates used for the critical scales. -/

noncomputable section
namespace TopComb.Rips

open TopComb TopComb.Examples

abbrev JoinInterval := SphereJoin.Interval

/-- The coordinate domain for the join of the n-sphere and the circle. -/
abbrev SphereJoinDomain (n : ℕ) := SphereJoin.Domain n 1

def sphereJoinFlip {n : ℕ} (x : SphereJoinDomain n) : SphereJoinDomain n :=
  (-x.1,-x.2.1,x.2.2)

/-- An equivariant continuous map on the join parameters gives coindex at
least n+2 when each of the two ends forgets its collapsed sphere coordinate. -/
theorem coindex_of_sphereJoin {n : ℕ} {X : Type*} [TopologicalSpace X] {τ : X → X}
    (F : C(SphereJoinDomain n,X)) (hflip : ∀ p, F (sphereJoinFlip p) = τ (F p))
    (h0 : ∀ x (z z' : Sphere 1) (u : JoinInterval), u.val = 0 → F (x,z,u) = F (x,z',u))
    (h1 : ∀ x x' (z : Sphere 1) (u : JoinInterval), u.val = 1 → F (x,z,u) = F (x',z,u)) :
    CoindexGE τ (n+2) :=
  coindexGE_of_sphereJoin (a := n) (b := 1) F hflip h0 h1

end TopComb.Rips
