module

public import TopComb.ConstructibleComplexes.ProjectiveSpaces
public import TopComb.ConstructibleComplexes.Pseudomanifolds
public import TopComb.ConstructibleComplexes.RegularCells
public import TopComb.ConstructibleComplexes.Wedges
public import TopComb.Evasive.DecomposableExamples

/-!
# Constructible complexes and coefficients

A complex of dimension `d` is constructible (`TopComb.IsConstructible`) if it is a simplex, or the
union of two constructible complexes of dimension `d` that meet in a constructible complex of
dimension `d - 1`. Shellable complexes are constructible, and there are constructible complexes that
are not shellable. This module collects the results on their topology and the comparison of
acyclicity and the Cohen–Macaulay property for different coefficients.

**Constructible complexes.**

* `TopComb.IsConstructible.isConnBelow_poly`: a constructible complex of dimension `d` is
  `(d - 1)`-connected.
* `TopComb.IsConstructible.link`, `TopComb.IsConstructible.isHomotopyCohenMacaulay`,
  `TopComb.IsConstructible.isCohenMacaulay`: links are constructible. So constructible complexes are
  homotopy Cohen–Macaulay, and Cohen–Macaulay over every commutative ring.
* `TopComb.IsConstructible.nonempty_homotopyEquiv_sphereBouquet`: they are wedges of `d`-spheres.
* `TopComb.IsConstructible.isCombinatorialBall_or_isCombinatorialSphere`: a constructible complex of
  dimension `d` in which every face of dimension `d - 1` is in at most two facets is a combinatorial
  ball or a combinatorial sphere.
* `TopComb.ConstructibleComplexes.exists_regular_sphere_of_isThinPoset`: a thin poset with a
  constructible order complex is the face poset of a regular CW sphere.

**Coefficients**, for finite complexes.

* `TopComb.IsAcyclicBelow.of_field`, `TopComb.IsCohenMacaulay.of_field`: acyclicity and the
  Cohen–Macaulay property over some field imply those over `ℚ`.
* `TopComb.Coefficients.isAcyclicBelow_int_iff`, `TopComb.Coefficients.isCohenMacaulay_int_iff`:
  they hold over `ℤ` if and only if they hold modulo every prime number.
* `TopComb.Coefficients.isCohenMacaulay_iff_of_homeomorph_realProjectiveSpace`: a triangulation of
  the real projective space of dimension at least two is Cohen–Macaulay over `R` if and only if `2`
  is a unit of `R`.

**Examples.** The complex `TopComb.gluedTriangles` with ten vertices and 21 triangles is not
shellable, but it is constructible. So it is homotopy Cohen–Macaulay, and it is simply connected.
The triangulation of the projective plane with six vertices is Cohen–Macaulay modulo `3`, so it is
Cohen–Macaulay over `ℚ`. It is not Cohen–Macaulay over `ℤ`, so it is not constructible.

## References

* A. Björner, *Topological methods*, in: Handbook of Combinatorics, Elsevier (1995), 1819–1872,
  Sections 11 and 12.
-/

@[expose] public section

namespace TopComb

open MonomialIdeals TopologicalSpace

example : (∀ d, ¬ gluedTriangles.IsShellable d) ∧ IsHomotopyCohenMacaulay gluedTriangles ∧
    IsConnBelow 2 (Nerve.Poly gluedTriangles) :=
  ⟨not_isShellable_gluedTriangles, isConstructible_gluedTriangles.isHomotopyCohenMacaulay,
    isConstructible_gluedTriangles.isConnBelow_poly⟩

example : IsCohenMacaulay (ZMod 3) projectivePlaneSix ∧ IsCohenMacaulay ℚ projectivePlaneSix ∧
    ¬ IsCohenMacaulay ℤ projectivePlaneSix ∧ ∀ n, ¬ IsConstructible projectivePlaneSix n := by
  obtain ⟨e⟩ := Coefficients.nonempty_projectivePlaneSix_homeomorph_realProjectiveSpace
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h : IsCohenMacaulay (ZMod 3) projectivePlaneSix :=
    (Coefficients.isCohenMacaulay_field_iff_of_homeomorph_realProjectiveSpace le_rfl e).2 h2
  exact ⟨h, h.of_field (Set.toFinite _) ℚ,
    Coefficients.not_isCohenMacaulay_int_of_homeomorph_realProjectiveSpace le_rfl e,
    Coefficients.not_isConstructible_of_homeomorph_realProjectiveSpace le_rfl e⟩

end TopComb
