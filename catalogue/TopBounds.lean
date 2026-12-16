module

public import TopBounds.Attr
public import TopBounds.BoxComplex
public import TopBounds.Chessboard
public import TopBounds.Conf
public import TopBounds.CyclicSphere
public import TopBounds.DeletedJoin
public import TopBounds.DeletedProduct
public import TopBounds.Grassmannian
public import TopBounds.HomComplex
public import TopBounds.Kneser
public import TopBounds.Neighbourhood
public import TopBounds.Nerve
public import TopBounds.PolytopeSkeleton
public import TopBounds.RepSphere
public import TopBounds.RipsCircle
public import TopBounds.RipsSphere
public import TopBounds.Sphere
public import TopBounds.SphereProduct
public import TopBounds.Spin
public import TopBounds.Stiefel
public import TopBounds.Thickening

/-!
# The Catalogue of Topological Bounds

The root module: it imports every module of entries, so that `lake build` builds them and
`lake exe topbounds-export` finds every tagged declaration.
-/
