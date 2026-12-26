module

public import TopComb.HyperbolicPlane.Area
public import TopComb.HyperbolicPlane.ConstantCurvature
public import TopComb.HyperbolicPlane.CurvatureContinuation
public import TopComb.HyperbolicPlane.DiscMotions
public import TopComb.HyperbolicPlane.GeodesicCurvature
public import TopComb.HyperbolicPlane.Homogeneity
public import TopComb.HyperbolicPlane.LengthMetric
public import TopComb.HyperbolicPlane.Lines
public import TopComb.HyperbolicPlane.ModelBridge
public import TopComb.HyperbolicPlane.Motions
public import TopComb.HyperbolicPlane.PolarCoordinates
public import TopComb.HyperbolicPlane.SphericalPolygons
public import TopComb.HyperbolicPlane.SphericalTriangles
public import TopComb.HyperbolicPlane.Trigonometry
public import TopComb.HyperbolicPlane.VerticalLines

/-!
# The hyperbolic plane

The hyperbolic plane is the upper half-plane `ℍ` of Mathlib with its metric, of curvature `-1`.
The unit disc with the factor `2` (`ScaledSpace 2 PoincareDisc`) and the hyperboloid
(`HyperbolicSpace E`, `dim E = 2`) are isometric to it.

* `ModelBridge`: the isometries between the three models.
* `LengthMetric`: the metric as the distance of the lengths `∫ |γ'| / y` and `∫ 2|γ'| / (1 - |γ|²)`.
* `Motions`, `DiscMotions`: the isometries of the two models, their formulas and generators; the
  groups `PSL(2, ℝ)` and `PGL(2, ℝ)`.
* `Lines`, `VerticalLines`: the lines as rays, half circles and arcs, shortest paths, parallels.
* `Homogeneity`: the plane is isotropic and fully homogeneous.
* `Trigonometry`: the laws of cosines and sines, comparison angles, congruence by three angles.
* `PolarCoordinates`: polar coordinates and the length of circles.
* `Area`, `SphericalTriangles`, `SphericalPolygons`: the area and the angle sum of triangles and
  polygons.
* `GeodesicCurvature`, `ConstantCurvature`: circles, horocycles and equidistants as the curves of
  constant geodesic curvature.
* `CurvatureContinuation`: analytic continuation in the curvature.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Section 5.3.
-/
