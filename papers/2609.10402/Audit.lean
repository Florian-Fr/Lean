import TopologicalFLM

/-! Statements of the paper's results, grouped as in the paper, with a guard on their
transitive axioms. See RESULTS.md for the correspondence and conventions. The guard
does not discharge hypotheses in a statement; `#check` shows them. -/

/-! ## Section 2: the topological FLM inequality -/

/-! ### Theorem 2 -/

#check TopologicalFLM.topologicalFLM

/-- info: 'TopologicalFLM.topologicalFLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.topologicalFLM

#check TopologicalFLM.topologicalFLM_index

/-- info: 'TopologicalFLM.topologicalFLM_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.topologicalFLM_index

/-! ### Theorem 2 for a free simplicial involution, with facets as the cover -/

#check TopologicalFLM.Simplicial.simplicialFLM

/-- info: 'TopologicalFLM.Simplicial.simplicialFLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Simplicial.simplicialFLM

/-! ### Remark 3 (classical FLM) -/

#check TopologicalFLM.Ball.classical_flm

/-- info: 'TopologicalFLM.Ball.classical_flm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Ball.classical_flm

#check TopologicalFLM.Ball.classical_flm_vertices

/-- info: 'TopologicalFLM.Ball.classical_flm_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Ball.classical_flm_vertices

#check TopologicalFLM.Ball.polytope_flm

/-- info: 'TopologicalFLM.Ball.polytope_flm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Ball.polytope_flm

/-! ### Borsuk–Ulam: the index of the antipodal sphere -/

#check TopologicalFLM.index_sphere

/-- info: 'TopologicalFLM.index_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.index_sphere

/-! ### Lemma 10 and Remark 11 -/

#check TopologicalFLM.EquivariantMorse.superlevel_cw

/-- info: 'TopologicalFLM.EquivariantMorse.superlevel_cw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.EquivariantMorse.superlevel_cw

#check TopologicalFLM.EquivariantMorse.superlevel_index

/-- info: 'TopologicalFLM.EquivariantMorse.superlevel_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.EquivariantMorse.superlevel_index

/-! ### Theorem 12 -/

#check TopologicalFLM.matrixBound

/-- info: 'TopologicalFLM.matrixBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.matrixBound

#check TopologicalFLM.matrixBound_index

/-- info: 'TopologicalFLM.matrixBound_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.matrixBound_index

/-! ### Remark 13 -/

#check TopologicalFLM.Hemispheres.regular_example

/-- info: 'TopologicalFLM.Hemispheres.regular_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Hemispheres.regular_example

/-! ### Remark 14 -/

#check TopologicalFLM.Information.entropic_flm

/-- info: 'TopologicalFLM.Information.entropic_flm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Information.entropic_flm

#check TopologicalFLM.Information.radius_bounds

/-- info: 'TopologicalFLM.Information.radius_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Information.radius_bounds

/-! ## Section 3: projective space triangulations -/

/-! ### Corollary 4 -/

#check TopologicalFLM.projective_triangulation

/-- info: 'TopologicalFLM.projective_triangulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.projective_triangulation

/-! ### Theorem 5 -/

#check TopologicalFLM.projective_triangulation_upper

/-- info: 'TopologicalFLM.projective_triangulation_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.projective_triangulation_upper

/-! ### Remark 6 -/

#check TopologicalFLM.projective_good_cover_lower

/-- info: 'TopologicalFLM.projective_good_cover_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.projective_good_cover_lower

#check TopologicalFLM.projective_good_cover_upper

/-- info: 'TopologicalFLM.projective_good_cover_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.projective_good_cover_upper

#check TopologicalFLM.projective_cover

/-- info: 'TopologicalFLM.projective_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.projective_cover

/-! ### Remark 15 -/

#check TopologicalFLM.ConnectedCover.spherical_explicit

/-- info: 'TopologicalFLM.ConnectedCover.spherical_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.ConnectedCover.spherical_explicit

/-! ### Lemma 16 -/

#check TopologicalFLM.Radial.polytope_quotient

/-- info: 'TopologicalFLM.Radial.polytope_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Radial.polytope_quotient

/-! ### Lemma 17 -/

#check TopologicalFLM.Exchange.Family.triangulation

/-- info: 'TopologicalFLM.Exchange.Family.triangulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Exchange.Family.triangulation

/-! ### Lemma 18 -/

#check TopologicalFLM.Cographs.maximal_meet

/-- info: 'TopologicalFLM.Cographs.maximal_meet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Cographs.maximal_meet

/-! ### Lemma 19 -/

#check TopologicalFLM.Cographs.weak_exchange

/-- info: 'TopologicalFLM.Cographs.weak_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Cographs.weak_exchange

/-! ### Bound (20) on the cograph families -/

#check TopologicalFLM.Exchange.small

/-- info: 'TopologicalFLM.Exchange.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Exchange.small

/-! ## Section 4: low-dimensional factorization and vertex bounds -/

/-! ### Theorem 7 -/

#check TopologicalFLM.Postnikov.postnikov_factor

/-- info: 'TopologicalFLM.Postnikov.postnikov_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Postnikov.postnikov_factor

#check TopologicalFLM.Postnikov.universal_factor

/-- info: 'TopologicalFLM.Postnikov.universal_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Postnikov.universal_factor

#check TopologicalFLM.Postnikov.constant_eq

/-- info: 'TopologicalFLM.Postnikov.constant_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Postnikov.constant_eq

#check TopologicalFLM.Postnikov.constant_bound

/-- info: 'TopologicalFLM.Postnikov.constant_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Postnikov.constant_bound

/-! ### Lemma 20 -/

#check TopologicalFLM.Truncated.precomposition

/-- info: 'TopologicalFLM.Truncated.precomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Truncated.precomposition

/-! ### Lemma 21 -/

#check TopologicalFLM.Neighborhood.neighborhood_extension

/-- info: 'TopologicalFLM.Neighborhood.neighborhood_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Neighborhood.neighborhood_extension

/-! ### Lemma 22 -/

#check TopologicalFLM.Sampling.sampling_factor

/-- info: 'TopologicalFLM.Sampling.sampling_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Sampling.sampling_factor

#check TopologicalFLM.EquivariantMorse.sampling_cw

/-- info: 'TopologicalFLM.EquivariantMorse.sampling_cw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.EquivariantMorse.sampling_cw

/-! ### Corollary 23 -/

#check TopologicalFLM.Postnikov.detection

/-- info: 'TopologicalFLM.Postnikov.detection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Postnikov.detection

#check TopologicalFLM.Postnikov.detection_skeleton

/-- info: 'TopologicalFLM.Postnikov.detection_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Postnikov.detection_skeleton

#check TopologicalFLM.Postnikov.detection_class

/-- info: 'TopologicalFLM.Postnikov.detection_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Postnikov.detection_class

/-! ### Corollary 24 -/

#check TopologicalFLM.Postnikov.cohomology_surj

/-- info: 'TopologicalFLM.Postnikov.cohomology_surj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Postnikov.cohomology_surj

#check TopologicalFLM.Postnikov.generated_bound

/-- info: 'TopologicalFLM.Postnikov.generated_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Postnikov.generated_bound

/-! ### Topologically essential maps -/

#check TopologicalFLM.Postnikov.essential_vertices

/-- info: 'TopologicalFLM.Postnikov.essential_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Postnikov.essential_vertices

/-! ### Natural cohomology operations -/

#check TopologicalFLM.Postnikov.natural_operation

/-- info: 'TopologicalFLM.Postnikov.natural_operation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Postnikov.natural_operation

/-! ### The Steenrod-square example after Corollary 24 -/

#check TopologicalFLM.Postnikov.steenrod_bound

/-- info: 'TopologicalFLM.Postnikov.steenrod_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Postnikov.steenrod_bound

#check TopologicalFLM.Geometry.CupOne.sq_natural

/-- info: 'TopologicalFLM.Geometry.CupOne.sq_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Geometry.CupOne.sq_natural

#check TopologicalFLM.Geometry.CupOne.sq_self

/-- info: 'TopologicalFLM.Geometry.CupOne.sq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Geometry.CupOne.sq_self

#check TopologicalFLM.Geometry.CupOne.sq_eq_zero_of_lt

/-- info: 'TopologicalFLM.Geometry.CupOne.sq_eq_zero_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Geometry.CupOne.sq_eq_zero_of_lt

#check TopologicalFLM.Geometry.CupOne.sq_eq_cupIWith

/-- info: 'TopologicalFLM.Geometry.CupOne.sq_eq_cupIWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Geometry.CupOne.sq_eq_cupIWith

/-! ### Corollary 25 -/

#check TopologicalFLM.ConnectedCover.principal_uniform

/-- info: 'TopologicalFLM.ConnectedCover.principal_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.ConnectedCover.principal_uniform

#check TopologicalFLM.ConnectedCover.principal_uniform_numeric

/-- info: 'TopologicalFLM.ConnectedCover.principal_uniform_numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.ConnectedCover.principal_uniform_numeric

/-! ### Corollaries 8 and 26 -/

#check TopologicalFLM.projective_homotopy_triangulation

/-- info: 'TopologicalFLM.projective_homotopy_triangulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.projective_homotopy_triangulation

#check TopologicalFLM.Geometry.complex_projective

/-- info: 'TopologicalFLM.Geometry.complex_projective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Geometry.complex_projective

#check TopologicalFLM.Geometry.quaternion_projective

/-- info: 'TopologicalFLM.Geometry.quaternion_projective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Geometry.quaternion_projective

#check TopologicalFLM.Geometry.real_grassmannian_vertices_verified

/-- info: 'TopologicalFLM.Geometry.real_grassmannian_vertices_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Geometry.real_grassmannian_vertices_verified

#check TopologicalFLM.Geometry.complex_grassmannian_vertices_verified

/-- info: 'TopologicalFLM.Geometry.complex_grassmannian_vertices_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Geometry.complex_grassmannian_vertices_verified

#check TopologicalFLM.Geometry.flags_vertices_verified

/-- info: 'TopologicalFLM.Geometry.flags_vertices_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Geometry.flags_vertices_verified

#check TopologicalFLM.Geometry.cohomologically_symplectic

/-- info: 'TopologicalFLM.Geometry.cohomologically_symplectic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Geometry.cohomologically_symplectic

#check TopologicalFLM.Geometry.symplectic_vertices

/-- info: 'TopologicalFLM.Geometry.symplectic_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Geometry.symplectic_vertices

#check TopologicalFLM.Geometry.closed_surface_vertices

/-- info: 'TopologicalFLM.Geometry.closed_surface_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Geometry.closed_surface_vertices

#check TopologicalFLM.Postnikov.aspherical

/-- info: 'TopologicalFLM.Postnikov.aspherical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Postnikov.aspherical

#check TopologicalFLM.ConnectedCover.spherical_uniform

/-- info: 'TopologicalFLM.ConnectedCover.spherical_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.ConnectedCover.spherical_uniform

#check TopologicalFLM.Postnikov.sphere_product

/-- info: 'TopologicalFLM.Postnikov.sphere_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Postnikov.sphere_product

#check TopologicalFLM.Geometry.unitary_vertices_verified

/-- info: 'TopologicalFLM.Geometry.unitary_vertices_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Geometry.unitary_vertices_verified

/-! ### Configuration spaces -/

#check TopologicalFLM.Geometry.ordered

/-- info: 'TopologicalFLM.Geometry.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Geometry.ordered

#check TopologicalFLM.Geometry.unordered

/-- info: 'TopologicalFLM.Geometry.unordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Geometry.unordered

/-! ### Corollary 27 -/

#check TopologicalFLM.Height.cup_power_bound

/-- info: 'TopologicalFLM.Height.cup_power_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Height.cup_power_bound

/-! ### Corollary 28 (also SO(n) in Corollary 8) -/

#check TopologicalFLM.Geometry.special_orthogonal_verified

/-- info: 'TopologicalFLM.Geometry.special_orthogonal_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Geometry.special_orthogonal_verified

#check TopologicalFLM.Geometry.special_orthogonal_estimates

/-- info: 'TopologicalFLM.Geometry.special_orthogonal_estimates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Geometry.special_orthogonal_estimates

/-! ### Theorem 29 -/

#check TopologicalFLM.Algorithms.TapeMachine.FaceWords.theorem29_height_verified

/-- info: 'TopologicalFLM.Algorithms.TapeMachine.FaceWords.theorem29_height_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Algorithms.TapeMachine.FaceWords.theorem29_height_verified

#check TopologicalFLM.Algorithms.TapeMachine.OrderedFaces.theorem29_algebra_verified

/-- info: 'TopologicalFLM.Algorithms.TapeMachine.OrderedFaces.theorem29_algebra_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Algorithms.TapeMachine.OrderedFaces.theorem29_algebra_verified

#check TopologicalFLM.Algorithms.TapeMachine.OrderedFaces.theorem29_algebra_classes

/-- info: 'TopologicalFLM.Algorithms.TapeMachine.OrderedFaces.theorem29_algebra_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Algorithms.TapeMachine.OrderedFaces.theorem29_algebra_classes

#check TopologicalFLM.Algorithms.TapeMachine.OrderedFaces.represents_unique

/-- info: 'TopologicalFLM.Algorithms.TapeMachine.OrderedFaces.represents_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Algorithms.TapeMachine.OrderedFaces.represents_unique

/-! ## Section 5: combinatorial and geometric applications -/

/-! ### Theorem 30 -/

#check TopologicalFLM.Sign.shattering_bound

/-- info: 'TopologicalFLM.Sign.shattering_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Sign.shattering_bound

#check TopologicalFLM.Sign.vc_paper_bound

/-- info: 'TopologicalFLM.Sign.vc_paper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Sign.vc_paper_bound

#check TopologicalFLM.Flag.complex_bound

/-- info: 'TopologicalFLM.Flag.complex_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Flag.complex_bound

/-! ### Corollary 31 -/

#check TopologicalFLM.Sign.total_bound

/-- info: 'TopologicalFLM.Sign.total_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Sign.total_bound

#check TopologicalFLM.Sign.fixed_vc

/-- info: 'TopologicalFLM.Sign.fixed_vc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Sign.fixed_vc

/-! ### Section 5.3 -/

#check TopologicalFLM.Sign.vc_both

/-- info: 'TopologicalFLM.Sign.vc_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Sign.vc_both

#check TopologicalFLM.Sign.spherical_both

/-- info: 'TopologicalFLM.Sign.spherical_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Sign.spherical_both

#check TopologicalFLM.Sign.equivalent_questions

/-- info: 'TopologicalFLM.Sign.equivalent_questions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Sign.equivalent_questions

#check TopologicalFLM.Sign.coindex_vc_bound

/-- info: 'TopologicalFLM.Sign.coindex_vc_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Sign.coindex_vc_bound

#check TopologicalFLM.Sign.coindex_fixed_vc

/-- info: 'TopologicalFLM.Sign.coindex_fixed_vc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Sign.coindex_fixed_vc

/-! ### Corollary 32 -/

#check TopologicalFLM.Box.index_bound

/-- info: 'TopologicalFLM.Box.index_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Box.index_bound

#check TopologicalFLM.Box.chromatic_bound

/-- info: 'TopologicalFLM.Box.chromatic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Box.chromatic_bound

/-! ### Section 5.4: box complexes, colourings and cliques -/

#check TopologicalFLM.Box.coloring_index

/-- info: 'TopologicalFLM.Box.coloring_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Box.coloring_index

#check TopologicalFLM.Box.index_le_colors

/-- info: 'TopologicalFLM.Box.index_le_colors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Box.index_le_colors

#check TopologicalFLM.Box.clique_coindex

/-- info: 'TopologicalFLM.Box.clique_coindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Box.clique_coindex

#check TopologicalFLM.Box.cliqueNum_coindex

/-- info: 'TopologicalFLM.Box.cliqueNum_coindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Box.cliqueNum_coindex

/-! ### The hardness remark in the introduction -/

#check TopologicalFLM.Box.clique_approximation

/-- info: 'TopologicalFLM.Box.clique_approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Box.clique_approximation

#check TopologicalFLM.Box.clique_approximation_index

/-- info: 'TopologicalFLM.Box.clique_approximation_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Box.clique_approximation_index

#check TopologicalFLM.Box.clique_approximation_coindex

/-- info: 'TopologicalFLM.Box.clique_approximation_coindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Box.clique_approximation_coindex

/-! ### Corollary 33 -/

#check TopologicalFLM.antipodal_vertices

/-- info: 'TopologicalFLM.antipodal_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.antipodal_vertices

/-! ### Corollary 34 -/

#check TopologicalFLM.antipodal_contacts

/-- info: 'TopologicalFLM.antipodal_contacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.antipodal_contacts

/-! ### Lemma 35 -/

#check TopologicalFLM.Ball.facet_index

/-- info: 'TopologicalFLM.Ball.facet_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Ball.facet_index

#check TopologicalFLM.Ball.one_le_vc

/-- info: 'TopologicalFLM.Ball.one_le_vc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Ball.one_le_vc

#check TopologicalFLM.Ball.vc_realized

/-- info: 'TopologicalFLM.Ball.vc_realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Ball.vc_realized

#check TopologicalFLM.Ball.pair_shattered_iff

/-- info: 'TopologicalFLM.Ball.pair_shattered_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Ball.pair_shattered_iff

#check TopologicalFLM.Ball.lone_vertices

/-- info: 'TopologicalFLM.Ball.lone_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Ball.lone_vertices

/-! ### Theorem 36 -/

#check TopologicalFLM.Ball.equilateral_and_lone

/-- info: 'TopologicalFLM.Ball.equilateral_and_lone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Ball.equilateral_and_lone

#check TopologicalFLM.Ball.equilateral_set

/-- info: 'TopologicalFLM.Ball.equilateral_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Ball.equilateral_set

#check TopologicalFLM.Ball.quotient_map

/-- info: 'TopologicalFLM.Ball.quotient_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Ball.quotient_map

#check TopologicalFLM.Ball.quotient_space

/-- info: 'TopologicalFLM.Ball.quotient_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Ball.quotient_space

/-! ### Section 5.5: quotients of the ℓ1 ball -/

#check TopologicalFLM.Ball.polyBall_quotNorm

/-- info: 'TopologicalFLM.Ball.polyBall_quotNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Ball.polyBall_quotNorm

#check TopologicalFLM.Ball.quotient_no_pair

/-- info: 'TopologicalFLM.Ball.quotient_no_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Ball.quotient_no_pair

#check TopologicalFLM.Ball.quotient_polynomial

/-- info: 'TopologicalFLM.Ball.quotient_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Ball.quotient_polynomial

#check TopologicalFLM.Ball.no_pair_theta

/-- info: 'TopologicalFLM.Ball.no_pair_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Ball.no_pair_theta

#check TopologicalFLM.Exchange.no_pair

/-- info: 'TopologicalFLM.Exchange.no_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Exchange.no_pair

/-! ### Corollary 37 -/

#check TopologicalFLM.Rips.antipodal_sample

/-- info: 'TopologicalFLM.Rips.antipodal_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Rips.antipodal_sample

#check TopologicalFLM.Rips.whole_sphere

/-- info: 'TopologicalFLM.Rips.whole_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Rips.whole_sphere

/-! ### Section 5.6: the Adams–Bush–Frick lower bound -/

#check TopologicalFLM.Rips.packing_coindex

/-- info: 'TopologicalFLM.Rips.packing_coindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Rips.packing_coindex

#check TopologicalFLM.Rips.packing_covering_sandwich

/-- info: 'TopologicalFLM.Rips.packing_covering_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Rips.packing_covering_sandwich

/-! ### Section 5.6: covering bounds and (50) -/

#check TopologicalFLM.Rips.index_le_covering

/-- info: 'TopologicalFLM.Rips.index_le_covering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Rips.index_le_covering

#check TopologicalFLM.Rips.covering_log_rate

/-- info: 'TopologicalFLM.Rips.covering_log_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Rips.covering_log_rate

#check TopologicalFLM.Rips.fixed_angle_covering

/-- info: 'TopologicalFLM.Rips.fixed_angle_covering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Rips.fixed_angle_covering

#check TopologicalFLM.Rips.covering_log_rate_pi_six

/-- info: 'TopologicalFLM.Rips.covering_log_rate_pi_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Rips.covering_log_rate_pi_six

/-! ### Section 5.6: the Kabatiansky–Levenshtein bound [44] -/

#check TopologicalFLM.Zonal.sphere_lp

/-- info: 'TopologicalFLM.Zonal.sphere_lp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Zonal.sphere_lp

#check TopologicalFLM.Rips.kabatiansky_levenshtein

/-- info: 'TopologicalFLM.Rips.kabatiansky_levenshtein' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Rips.kabatiansky_levenshtein

#check TopologicalFLM.Rips.codeInput

/-- info: 'TopologicalFLM.Rips.codeInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Rips.codeInput

/-! ### Section 5.6: (51) and the 1.321^d example -/

#check TopologicalFLM.Rips.fixed_angle

/-- info: 'TopologicalFLM.Rips.fixed_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Rips.fixed_angle

#check TopologicalFLM.Rips.exponential_gap

/-- info: 'TopologicalFLM.Rips.exponential_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Rips.exponential_gap

#check TopologicalFLM.Rips.two_thirds

/-- info: 'TopologicalFLM.Rips.two_thirds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Rips.two_thirds

/-! ### Section 5.6: comparison of exponents -/

#check TopologicalFLM.Rips.rate_comparison

/-- info: 'TopologicalFLM.Rips.rate_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Rips.rate_comparison

#check TopologicalFLM.Rips.fixed_angle_cap

/-- info: 'TopologicalFLM.Rips.fixed_angle_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Rips.fixed_angle_cap

#check TopologicalFLM.Rips.exponential_gap_cap

/-- info: 'TopologicalFLM.Rips.exponential_gap_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Rips.exponential_gap_cap

#check TopologicalFLM.Rips.two_thirds_cap

/-- info: 'TopologicalFLM.Rips.two_thirds_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Rips.two_thirds_cap

/-! ### Section 5.6: bounds near r = π/2, (52) and (53) -/

#check TopologicalFLM.Rips.packing_welch

/-- info: 'TopologicalFLM.Rips.packing_welch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Rips.packing_welch

#check TopologicalFLM.Rips.near_sample

/-- info: 'TopologicalFLM.Rips.near_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Rips.near_sample

#check TopologicalFLM.Rips.near_whole

/-- info: 'TopologicalFLM.Rips.near_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Rips.near_whole

#check TopologicalFLM.Rips.covering_sine

/-- info: 'TopologicalFLM.Rips.covering_sine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Rips.covering_sine

#check TopologicalFLM.Rips.covering_exponential

/-- info: 'TopologicalFLM.Rips.covering_exponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Rips.covering_exponential

/-! ## Results beyond the paper -/

/-! ### A linear VC bound for partial sign matrices -/

#check TopologicalFLM.Sign.vc_bound

/-- info: 'TopologicalFLM.Sign.vc_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Sign.vc_bound

/-! ### Same-sign and opposite-sign contacts -/

#check TopologicalFLM.signed_contacts

/-- info: 'TopologicalFLM.signed_contacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.signed_contacts

/-! ### De Rham's theorem for smooth singular cochains -/

#check TopologicalFLM.Geometry.DeRham.quasiIso_deRhamIntegration

/-- info: 'TopologicalFLM.Geometry.DeRham.quasiIso_deRhamIntegration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Geometry.DeRham.quasiIso_deRhamIntegration

#check TopologicalFLM.Geometry.DeRham.integration_bijective

/-- info: 'TopologicalFLM.Geometry.DeRham.integration_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Geometry.DeRham.integration_bijective

/-! ### Integration takes wedge products to cup products -/

#check TopologicalFLM.Geometry.deRhamToSingular_wedge

/-- info: 'TopologicalFLM.Geometry.deRhamToSingular_wedge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopologicalFLM.Geometry.deRhamToSingular_wedge
