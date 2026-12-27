import TopComb.TensorRank.DeterminantBound
import TopComb.OrderedCellComplexes.Examples
import TopComb.OrderedCellComplexes.ProjectiveSharpness
import TopComb.PeriodicTriangulations.TorusBound
import TopComb.PeriodicTriangulations.TorusTriangulations
import TopComb.PeriodicTriangulations.StaircaseSimplices

/-! # Axiom audit of the library: Tensor rank of the determinant and periodic triangulations

Source: S. Avvakumov, R. Karasev, *Tensor rank of the determinant and periodic triangulations of
ℝⁿ*, arXiv:2509.22333. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/PeriodicTriangulations.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- The rank of the determinant.
#check TopComb.detRank_le_iff

/-- info: 'TopComb.detRank_le_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.detRank_le_iff

-- The lower bound for the rank of the determinant (Han, Ju and Kim).
#check TopComb.pow_div_factorial_le_detRank

/-- info: 'TopComb.pow_div_factorial_le_detRank' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pow_div_factorial_le_detRank

-- The growth of the bound.
#check TopComb.exp_div_sqrt_le_detRank

/-- info: 'TopComb.exp_div_sqrt_le_detRank' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exp_div_sqrt_le_detRank

-- The asymptotic form of the bound.
#check TopComb.isEquivalent_pow_div_factorial

/-- info: 'TopComb.isEquivalent_pow_div_factorial' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivalent_pow_div_factorial

-- Theorem 1.1.
#check TopComb.two_pow_le_card_cells_of_cupProd_ne_zero

/-- info: 'TopComb.two_pow_le_card_cells_of_cupProd_ne_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_pow_le_card_cells_of_cupProd_ne_zero

-- Theorem 1.3.
#check TopComb.detRank_le_card_cells_of_cupProd_ne_zero

/-- info: 'TopComb.detRank_le_card_cells_of_cupProd_ne_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.detRank_le_card_cells_of_cupProd_ne_zero

-- Theorem 1.3, explicit form.
#check TopComb.pow_le_factorial_mul_card_cells_of_cupProd_ne_zero

/-- info: 'TopComb.pow_le_factorial_mul_card_cells_of_cupProd_ne_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pow_le_factorial_mul_card_cells_of_cupProd_ne_zero

-- Theorem 1.3 for trisps and other fields.
#check TopComb.GluingData.detRank_le_card_simplex_of_cupProd_ne_zero

/-- info: 'TopComb.GluingData.detRank_le_card_simplex_of_cupProd_ne_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.detRank_le_card_simplex_of_cupProd_ne_zero

-- The torus, first bound.
#check TopComb.two_pow_le_card_cells_torus

/-- info: 'TopComb.two_pow_le_card_cells_torus' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_pow_le_card_cells_torus

-- The torus, bound by the rank of the determinant.
#check TopComb.detRank_le_card_cells_torus

/-- info: 'TopComb.detRank_le_card_cells_torus' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.detRank_le_card_cells_torus

-- Real projective spaces.
#check TopComb.two_pow_le_card_cells_realProjectiveSpace

/-- info: 'TopComb.two_pow_le_card_cells_realProjectiveSpace' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_pow_le_card_cells_realProjectiveSpace

-- Complex projective spaces.
#check TopComb.two_pow_le_card_cells_complexProjectiveSpace

/-- info: 'TopComb.two_pow_le_card_cells_complexProjectiveSpace' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_pow_le_card_cells_complexProjectiveSpace

-- Products of two-dimensional spheres.
#check TopComb.two_pow_le_card_cells_pi_sphere_two

/-- info: 'TopComb.two_pow_le_card_cells_pi_sphere_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_pow_le_card_cells_pi_sphere_two

-- Products of spheres of odd dimension.
#check TopComb.detRank_le_card_cells_pi_sphere

/-- info: 'TopComb.detRank_le_card_cells_pi_sphere' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.detRank_le_card_cells_pi_sphere

-- The bound for real projective spaces is attained.
#check TopComb.exists_card_cells_realProjectiveSpace_eq

/-- info: 'TopComb.exists_card_cells_realProjectiveSpace_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_card_cells_realProjectiveSpace_eq

#check TopComb.succ_le_card_vertices_realProjectiveSpace

/-- info: 'TopComb.succ_le_card_vertices_realProjectiveSpace' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.succ_le_card_vertices_realProjectiveSpace

-- Theorem 1.5.
#check TopComb.detRank_le_encard_simplexOrbits

/-- info: 'TopComb.detRank_le_encard_simplexOrbits' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.detRank_le_encard_simplexOrbits

-- Theorem 1.5, explicit form.
#check TopComb.pow_le_factorial_mul_encard_simplexOrbits

/-- info: 'TopComb.pow_le_factorial_mul_encard_simplexOrbits' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pow_le_factorial_mul_encard_simplexOrbits

-- The standard triangulation of Euclidean space.
#check TopComb.PeriodicTriangulations.standardRealizationHomeomorph

/-- info: 'TopComb.PeriodicTriangulations.standardRealizationHomeomorph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicTriangulations.standardRealizationHomeomorph

-- The simplices of the standard triangulation.
#check TopComb.PeriodicTriangulations.mem_standardTriangulation_iff_exists_staircase

/-- info: 'TopComb.PeriodicTriangulations.mem_standardTriangulation_iff_exists_staircase'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicTriangulations.mem_standardTriangulation_iff_exists_staircase

-- Proposition 3.1.
#check TopComb.PeriodicTriangulations.isCrystallization_cellQuotient_sumLattice

/-- info: 'TopComb.PeriodicTriangulations.isCrystallization_cellQuotient_sumLattice'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicTriangulations.isCrystallization_cellQuotient_sumLattice

-- Proposition 3.2.
#check TopComb.PeriodicTriangulations.powerMatrix_triangulation

/-- info: 'TopComb.PeriodicTriangulations.powerMatrix_triangulation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicTriangulations.powerMatrix_triangulation

-- Proposition 3.3.
#check TopComb.PeriodicTriangulations.two_pow_sub_one_le_natAbs_det

/-- info: 'TopComb.PeriodicTriangulations.two_pow_sub_one_le_natAbs_det' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicTriangulations.two_pow_sub_one_le_natAbs_det

-- Proposition 3.3 for quotients that are simplicial complexes.
#check TopComb.PeriodicTriangulations.two_pow_sub_one_le_natAbs_det_of_injective_vert

/-- info: 'TopComb.PeriodicTriangulations.two_pow_sub_one_le_natAbs_det_of_injective_vert'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicTriangulations.two_pow_sub_one_le_natAbs_det_of_injective_vert
