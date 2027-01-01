import TopComb.RipsOperations.Reduced
import TopComb.RipsOperations.Product
import TopComb.RipsOperations.Upper
import TopComb.RipsOperations.Concrete

/-! # Metric wedge sums, products and critical radii in arXiv:2503.17130 -/

#check TopComb.RipsOperations.Wedge.joint
/-- info: 'TopComb.RipsOperations.Wedge.joint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.Wedge.joint

#check TopComb.RipsOperations.image_wedge
/-- info: 'TopComb.RipsOperations.image_wedge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.image_wedge

#check TopComb.RipsOperations.kernel_wedge
/-- info: 'TopComb.RipsOperations.kernel_wedge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.kernel_wedge

#check TopComb.RipsOperations.mem_reduced_image
/-- info: 'TopComb.RipsOperations.mem_reduced_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.mem_reduced_image

#check TopComb.RipsOperations.mem_reduced_kernel
/-- info: 'TopComb.RipsOperations.mem_reduced_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.mem_reduced_kernel

#check TopComb.RipsOperations.Box.marginal_couple
/-- info: 'TopComb.RipsOperations.Box.marginal_couple' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.Box.marginal_couple

#check TopComb.RipsOperations.Box.marginal_iso
/-- info: 'TopComb.RipsOperations.Box.marginal_iso' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.Box.marginal_iso

#check TopComb.RipsOperations.projections_iso
/-- info: 'TopComb.RipsOperations.projections_iso' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.projections_iso

#check TopComb.RipsOperations.projections_natural
/-- info: 'TopComb.RipsOperations.projections_natural' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.projections_natural

#check TopComb.RipsOperations.totalTensor_natural
/-- info: 'TopComb.RipsOperations.totalTensor_natural' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.totalTensor_natural

#check TopComb.RipsOperations.totalCross_bijective
/-- info: 'TopComb.RipsOperations.totalCross_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.totalCross_bijective

#check TopComb.RipsOperations.totalCross_natural
/-- info: 'TopComb.RipsOperations.totalCross_natural' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.totalCross_natural

#check TopComb.RipsOperations.vrCross_bijective
/-- info: 'TopComb.RipsOperations.vrCross_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.vrCross_bijective

#check TopComb.RipsOperations.vrCross_natural
/-- info: 'TopComb.RipsOperations.vrCross_natural' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.vrCross_natural

#check TopComb.RipsOperations.TotalOperation.injective
/-- info: 'TopComb.RipsOperations.TotalOperation.injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.TotalOperation.injective

#check TopComb.RipsOperations.TotalOperation.cross_image
/-- info: 'TopComb.RipsOperations.TotalOperation.cross_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.TotalOperation.cross_image

#check TopComb.RipsOperations.TotalOperation.cross_image_natural
/-- info: 'TopComb.RipsOperations.TotalOperation.cross_image_natural' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.TotalOperation.cross_image_natural

#check TopComb.RipsOperations.TotalOperation.image_product
/-- info: 'TopComb.RipsOperations.TotalOperation.image_product' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.TotalOperation.image_product

#check TopComb.RipsOperations.TotalOperation.image_product_of_finite
/-- info: 'TopComb.RipsOperations.TotalOperation.image_product_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.TotalOperation.image_product_of_finite

#check TopComb.RipsOperations.TotalOperation.kernel_product
/-- info: 'TopComb.RipsOperations.TotalOperation.kernel_product' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.TotalOperation.kernel_product

#check TopComb.RipsOperations.Profile.distance
/-- info: 'TopComb.RipsOperations.Profile.distance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.Profile.distance

#check TopComb.RipsOperations.distance_lower
/-- info: 'TopComb.RipsOperations.distance_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.distance_lower

#check TopComb.RipsOperations.difference_lt
/-- info: 'TopComb.RipsOperations.difference_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.difference_lt

#check TopComb.RipsOperations.matching_cost_lt
/-- info: 'TopComb.RipsOperations.matching_cost_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.matching_cost_lt

#check TopComb.RipsOperations.matching_cost_lt_min
/-- info: 'TopComb.RipsOperations.matching_cost_lt_min' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.matching_cost_lt_min

#check TopComb.RipsOperations.max_cost
/-- info: 'TopComb.RipsOperations.max_cost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.max_cost

#check TopComb.RipsOperations.round_distance
/-- info: 'TopComb.RipsOperations.round_distance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.round_distance

#check TopComb.RipsOperations.round_lower
/-- info: 'TopComb.RipsOperations.round_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.round_lower

#check TopComb.RipsOperations.sample
/-- info: 'TopComb.RipsOperations.sample' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.sample

#check TopComb.RipsOperations.Round.factor
/-- info: 'TopComb.RipsOperations.Round.factor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.Round.factor

#check TopComb.RipsOperations.Projective.coherent_orient
/-- info: 'TopComb.RipsOperations.Projective.coherent_orient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.Projective.coherent_orient

#check TopComb.RipsOperations.Projective.retract
/-- info: 'TopComb.RipsOperations.Projective.retract' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.Projective.retract

#check TopComb.RipsOperations.square_pull
/-- info: 'TopComb.RipsOperations.square_pull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.square_pull

#check TopComb.RipsOperations.square_projective
/-- info: 'TopComb.RipsOperations.square_projective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.square_projective

#check TopComb.RipsOperations.square_sphere
/-- info: 'TopComb.RipsOperations.square_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.square_sphere

#check TopComb.RipsOperations.Bouquet.kills
/-- info: 'TopComb.RipsOperations.Bouquet.kills' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.Bouquet.kills

#check TopComb.RipsOperations.Projective.survives
/-- info: 'TopComb.RipsOperations.Projective.survives' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.Projective.survives

#check TopComb.RipsOperations.square_distance
/-- info: 'TopComb.RipsOperations.square_distance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.square_distance

#check TopComb.RipsOperations.Approximation.distance
/-- info: 'TopComb.RipsOperations.Approximation.distance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.Approximation.distance

#check TopComb.RipsOperations.Round.natural
/-- info: 'TopComb.RipsOperations.Round.natural' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.Round.natural

#check TopComb.RipsOperations.Projective.natural
/-- info: 'TopComb.RipsOperations.Projective.natural' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.Projective.natural

#check TopComb.RipsOperations.Wedge.joint_epi
/-- info: 'TopComb.RipsOperations.Wedge.joint_epi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.Wedge.joint_epi

#check TopComb.RipsOperations.Wedge.joint_epi_reduced
/-- info: 'TopComb.RipsOperations.Wedge.joint_epi_reduced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.Wedge.joint_epi_reduced

#check TopComb.RipsOperations.Bouquet.approximation
/-- info: 'TopComb.RipsOperations.Bouquet.approximation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.Bouquet.approximation

#check TopComb.RipsOperations.Projective.betti
/-- info: 'TopComb.RipsOperations.Projective.betti' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.Projective.betti

#check TopComb.RipsOperations.homology_distance
/-- info: 'TopComb.RipsOperations.homology_distance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.homology_distance

#check TopComb.RipsOperations.separation
/-- info: 'TopComb.RipsOperations.separation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.separation

#check TopComb.RipsOperations.separationAngle_triangle
/-- info: 'TopComb.RipsOperations.separationAngle_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.separationAngle_triangle

#check TopComb.RipsOperations.lineAngle_triangle
/-- info: 'TopComb.RipsOperations.lineAngle_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.lineAngle_triangle

#check TopComb.RipsOperations.ArcSphere.model
/-- info: 'TopComb.RipsOperations.ArcSphere.model' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.ArcSphere.model

#check TopComb.RipsOperations.ArcProjective.model
/-- info: 'TopComb.RipsOperations.ArcProjective.model' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.ArcProjective.model

#check TopComb.RipsOperations.Glue.wedge
/-- info: 'TopComb.RipsOperations.Glue.wedge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.Glue.wedge

#check TopComb.RipsOperations.sphereWedge_bouquet
/-- info: 'TopComb.RipsOperations.sphereWedge_bouquet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.sphereWedge_bouquet

#check TopComb.RipsOperations.projective_separation
/-- info: 'TopComb.RipsOperations.projective_separation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RipsOperations.projective_separation
