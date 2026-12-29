# Proof of László Fejes Tóth's zone conjecture

Zilin Jiang, Alexandr Polyanskii, *Proof of László Fejes Tóth's zone conjecture*, Geom. Funct. Anal.
27 (2017), 1367–1377.

Source: arXiv:1703.10550 — https://arxiv.org/abs/1703.10550

Formalized in this collection; the authors of the paper were not involved.

A zone of width ω on the unit sphere is the set of points within spherical distance ω/2 of a great
sphere. The paper shows that zones covering the sphere have total width at least π, as conjectured
by L. Fejes Tóth in 1973, describes the case of equality, and derives consequences for caps, great
spheres and centrally symmetric convex domains. Theorem 1 with the case of equality, and the
corollaries in Sections 1 and 3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, the inequality | `TopComb.PolynomialPlanks.pi_le_sum_width_of_sphere_subset_zones` | proved | Finitely many zones that cover the unit sphere of a Euclidean space of dimension at least two have total width at least π. |
| Theorem 1, the case of equality | `TopComb.PolynomialPlanks.sphere_subset_zones_and_sum_width_eq_pi_iff` | proved | Zones of positive widths cover the sphere with total width π if and only if, after reordering, their normal lines lie in one plane and neighbouring lines in cyclic order enclose the sum of the half-widths of their zones. |
| Theorem 1, angles in the plane | `TopComb.PolynomialPlanks.angle_planeVector` | proved | The angle between two vectors of the plane is the difference of their polar angles, if this is at most π. |
| Section 1, corollary on caps | `TopComb.PolynomialPlanks.pi_div_two_le_sum_radius_of_forall_greatSphere` | proved | If every great sphere meets at least one of finitely many caps, then the sum of the spherical radii is at least π/2. |
| Section 3, first corollary | `TopComb.PolynomialPlanks.exists_forall_mem_antipodal_cap` | proved | Antipodal caps with n radii of sum at least (n - 1)π/2 have a common point. |
| Section 3, second corollary | `TopComb.PolynomialPlanks.exists_forall_pi_div_le_angle_greatSphere` | proved | For n great spheres there is an open cap of spherical radius π/(2n) that meets none of them. |
| Section 3, third corollary | `TopComb.PolynomialPlanks.exists_zone_of_centrallySymmetric` | proved | If zones of total width w cover a centrally symmetric convex spherical domain, then one zone of width w covers it. |
| Section 3, third corollary, caps | `TopComb.PolynomialPlanks.two_mul_radius_le_sum_width_of_cap_subset_zones` | proved | Zones that cover a cap of spherical radius r ≤ π/2 have total width at least 2r. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PolynomialPlanks.pi_le_sum_width_of_sphere_subset_zones` | [Lean file](../../lib/TopComb/PolynomialPlanks/Segments.lean) | [Audit](../../lib/Audit/ZoneEquality.lean) |
| `TopComb.PolynomialPlanks.sphere_subset_zones_and_sum_width_eq_pi_iff` | [Lean file](../../lib/TopComb/PolynomialPlanks/ZoneEquality.lean) | [Audit](../../lib/Audit/ZoneEquality.lean) |
| `TopComb.PolynomialPlanks.angle_planeVector` | [Lean file](../../lib/TopComb/PolynomialPlanks/ZoneEquality.lean) | [Audit](../../lib/Audit/ZoneEquality.lean) |
| `TopComb.PolynomialPlanks.pi_div_two_le_sum_radius_of_forall_greatSphere` | [Lean file](../../lib/TopComb/PolynomialPlanks/ZoneCorollaries.lean) | [Audit](../../lib/Audit/ZoneEquality.lean) |
| `TopComb.PolynomialPlanks.exists_forall_mem_antipodal_cap` | [Lean file](../../lib/TopComb/PolynomialPlanks/ZoneCorollaries.lean) | [Audit](../../lib/Audit/ZoneEquality.lean) |
| `TopComb.PolynomialPlanks.exists_forall_pi_div_le_angle_greatSphere` | [Lean file](../../lib/TopComb/PolynomialPlanks/ZoneCorollaries.lean) | [Audit](../../lib/Audit/ZoneEquality.lean) |
| `TopComb.PolynomialPlanks.exists_zone_of_centrallySymmetric` | [Lean file](../../lib/TopComb/PolynomialPlanks/ZoneCorollaries.lean) | [Audit](../../lib/Audit/ZoneEquality.lean) |
| `TopComb.PolynomialPlanks.two_mul_radius_le_sum_width_of_cap_subset_zones` | [Lean file](../../lib/TopComb/PolynomialPlanks/ZoneCorollaries.lean) | [Audit](../../lib/Audit/ZoneEquality.lean) |

## Differences from the paper

The inequality is a special case of a theorem on spherical segments by Glazyrin, Karasev and
Polyanskii in the library. Its proof uses polynomials; the paper extends the method of Bang.

The case of equality is deduced from the inequality. As in the paper, several zones are replaced by
one zone, and three caps with centres that are not coplanar lie in a smaller cap. The cyclic order
is obtained by adding the inequalities for neighbouring lines.

The polar angles φ₀ < … < φₙ of the lines are part of the statement on equality. The widths are
assumed to be positive, since a zone of width 0 can have any normal line.

A convex spherical domain is given by a closed convex cone. The centre of symmetry need not be
assumed to lie in the domain.

The antipodal caps have radii at most π/2, and the cap covered by zones has spherical radius at most
π/2.


## Not formalized

- The planar theorem of Goodman and Goodman quoted as Theorem 2, and the conjectures of the last
  section.
- The two lemmas on caps in Section 2 as separate statements.

## Sources consulted

- arXiv:1703.10550v2 (full text)
