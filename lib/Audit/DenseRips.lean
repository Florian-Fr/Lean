import TopComb.DenseRips.Spectrum
import TopComb.DenseRips.Plane
import TopComb.DenseRips.Rectangle

/-! # Wang and Zhou on dense subsets of normed spaces, arXiv:2406.08664 -/

#check TopComb.DenseRips.jung_le_dimension
#check TopComb.DenseRips.half_le_jung
#check TopComb.DenseRips.contractible_of_centers
#check TopComb.DenseRips.open_contractible
#check TopComb.DenseRips.closed_contractible
#check TopComb.DenseRips.lattice_contractible
#check TopComb.DenseRips.open_dimension
#check TopComb.DenseRips.closed_dimension
#check TopComb.DenseRips.gap_contractible
#check TopComb.DenseRips.grid_one
#check TopComb.DenseRips.lpBound_formula
#check TopComb.DenseRips.jung_lp
#check TopComb.DenseRips.jung_top
#check TopComb.DenseRips.covers_grid
#check TopComb.DenseRips.grid_finite_p
#check TopComb.DenseRips.grid_top
#check TopComb.DenseRips.open_lp
#check TopComb.DenseRips.open_top
#check TopComb.DenseRips.tendsto_lpScale
#check TopComb.DenseRips.grid_line
#check TopComb.DenseRips.grid_integral
#check TopComb.DenseRips.gapCut_lt
#check TopComb.DenseRips.square_retract
#check TopComb.DenseRips.grid_plane
#check TopComb.DenseRips.jung_taxicab
#check TopComb.DenseRips.open_taxicab
#check TopComb.DenseRips.closed_plane
#check TopComb.DenseRips.covers_rectangle
#check TopComb.DenseRips.covers_rectangle_top
#check TopComb.DenseRips.rectangle_finite_p
#check TopComb.DenseRips.rectangle_top

/-- info: 'TopComb.DenseRips.jung_le_dimension' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.jung_le_dimension

/-- info: 'TopComb.DenseRips.half_le_jung' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.half_le_jung

/-- info: 'TopComb.DenseRips.contractible_of_centers' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.contractible_of_centers

/-- info: 'TopComb.DenseRips.open_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.open_contractible

/-- info: 'TopComb.DenseRips.closed_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.closed_contractible

/-- info: 'TopComb.DenseRips.lattice_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.lattice_contractible

/-- info: 'TopComb.DenseRips.open_dimension' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.open_dimension

/-- info: 'TopComb.DenseRips.closed_dimension' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.closed_dimension

/-- info: 'TopComb.DenseRips.gap_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.gap_contractible

/-- info: 'TopComb.DenseRips.grid_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.grid_one

/-- info: 'TopComb.DenseRips.lpBound_formula' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.lpBound_formula

/-- info: 'TopComb.DenseRips.jung_lp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.jung_lp

/-- info: 'TopComb.DenseRips.jung_top' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.jung_top

/-- info: 'TopComb.DenseRips.covers_grid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.covers_grid

/-- info: 'TopComb.DenseRips.grid_finite_p' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.grid_finite_p

/-- info: 'TopComb.DenseRips.grid_top' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.grid_top

/-- info: 'TopComb.DenseRips.open_lp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.open_lp

/-- info: 'TopComb.DenseRips.open_top' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.open_top

/-- info: 'TopComb.DenseRips.tendsto_lpScale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.tendsto_lpScale

/-- info: 'TopComb.DenseRips.grid_line' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.grid_line

/-- info: 'TopComb.DenseRips.grid_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.grid_integral

/-- info: 'TopComb.DenseRips.gapCut_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.gapCut_lt

/-- info: 'TopComb.DenseRips.square_retract' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.square_retract

/-- info: 'TopComb.DenseRips.grid_plane' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.grid_plane

/-- info: 'TopComb.DenseRips.jung_taxicab' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.jung_taxicab

/-- info: 'TopComb.DenseRips.open_taxicab' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.open_taxicab

/-- info: 'TopComb.DenseRips.closed_plane' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.closed_plane

/-- info: 'TopComb.DenseRips.covers_rectangle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.covers_rectangle

/-- info: 'TopComb.DenseRips.covers_rectangle_top' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.covers_rectangle_top

/-- info: 'TopComb.DenseRips.rectangle_finite_p' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.rectangle_finite_p

/-- info: 'TopComb.DenseRips.rectangle_top' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.rectangle_top

#check TopComb.DenseRips.FiniteSpectrum.scales
/-- info: 'TopComb.DenseRips.FiniteSpectrum.scales' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.FiniteSpectrum.scales

#check TopComb.DenseRips.affine_spectrum
/-- info: 'TopComb.DenseRips.affine_spectrum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.affine_spectrum

#check TopComb.DenseRips.closed_lattice_via_spectrum
/-- info: 'TopComb.DenseRips.closed_lattice_via_spectrum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DenseRips.closed_lattice_via_spectrum
