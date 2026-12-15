import TopComb.MetricThickening.SphereSmall

/-!
# Audit of spherical metric thickenings at small scales

Statements and axiom dependencies of the normalized-barycenter estimate and the homotopy equivalences
from Proposition 5.3 of arXiv:1706.04876 and Section 3 of arXiv:2106.14677.
-/

#check TopComb.MetricThickening.norm_barycenter_le
/--
info: 'TopComb.MetricThickening.norm_barycenter_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.MetricThickening.norm_barycenter_le

#check TopComb.MetricThickening.dist_normalize_barycenter_le
/--
info: 'TopComb.MetricThickening.dist_normalize_barycenter_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.MetricThickening.dist_normalize_barycenter_le

#check TopComb.MetricThickening.mapIsometryEquiv
/--
info: 'TopComb.MetricThickening.mapIsometryEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.MetricThickening.mapIsometryEquiv

#check TopComb.MetricThickening.compatible_dirac_normalizedBarycenter
/--
info: 'TopComb.MetricThickening.compatible_dirac_normalizedBarycenter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.MetricThickening.compatible_dirac_normalizedBarycenter

#check TopComb.MetricThickening.sphereHomotopyEquiv
/--
info: 'TopComb.MetricThickening.sphereHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.MetricThickening.sphereHomotopyEquiv

#check TopComb.MetricThickening.geoSphereHomotopyEquiv
/--
info: 'TopComb.MetricThickening.geoSphereHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.MetricThickening.geoSphereHomotopyEquiv
