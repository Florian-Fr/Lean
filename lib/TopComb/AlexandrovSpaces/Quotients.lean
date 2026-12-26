module

public import TopComb.AlexandrovSpaces.Submetries
public import TopComb.MetricGluing.Orbits

/-!
# Quotients of Alexandrov spaces by groups of isometries

Let a group `G` act by isometries on a metric space `X`. The space of orbits
`MulAction.orbitRel.Quotient G X` has the distance `inf {dist x (g • y) | g : G}` of the orbits of
`x` and `y` (TauCeti). It is a metric space if and only if the orbits are closed.

* `isWeakSubmetry_quotientMk`: the projection to the space of orbits is a weak submetry. It is a
  submetry if `X` is proper and the orbits are closed (`isSubmetry_quotientMk`), or if the orbits
  are compact (`isSubmetry_quotientMk_of_isCompact`).
* `quotientMetricSpace`: the metric space of orbits, if the orbits are closed.
* `completeSpace_quotient`: the quotient of a complete space is complete. The quotient of a length
  space is a length space by an instance in `TopComb.MetricGluing.Orbits`.
* `curvatureGE_quotient`: **the quotient of a locally compact length space of curvature at least `κ`
  by a group of isometries with closed orbits has curvature at least `κ`** (D. Burago, Y. Burago, S.
  Ivanov, *A Course in Metric Geometry*, 2001, Proposition 10.2.4). Without local compactness there
  are statements with the quadruple condition (`exists_quadrupleOn_quotient`).
* `isAlexandrov_quotient`: the same for proper Alexandrov spaces, with the comparison in the large;
  `isAlexandrov_quotient_of_isCompact` for compact orbits, for example for finite groups
  (`isAlexandrov_quotient_of_finite`) and for continuous actions of compact groups
  (`isAlexandrov_quotient_of_compactSpace`), without a compactness condition on `X`.
* `isAlexandrov_separationQuotient`: if the orbits are not closed, the same holds for the space of
  closures of orbits.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces MulAction
open scoped Topology

namespace TopComb.AlexandrovSpaces

variable {G X : Type*} [Group G] {κ : ℝ}

/-! ### The projection -/

section Pseudo

variable [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

variable (G X) in
/-- The projection to the space of orbits of a group of isometries is a weak submetry. -/
theorem isWeakSubmetry_quotientMk :
    IsWeakSubmetry (Quotient.mk (orbitRel G X) : X → orbitRel.Quotient G X) :=
  ⟨Quotient.mk_surjective, fun x r => (orbitRel.Quotient.ball_mk x r).symm⟩

/-- If the orbits are compact, then the projection to the space of orbits is a submetry. -/
theorem isSubmetry_quotientMk_of_isCompact (h : ∀ x : X, IsCompact (orbit G x)) :
    IsSubmetry (Quotient.mk (orbitRel G X) : X → orbitRel.Quotient G X) := by
  refine (isWeakSubmetry_quotientMk G X).isSubmetry_of_exists fun x q => ?_
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
  obtain ⟨z, hz, hd⟩ := (h y).exists_infDist_eq_dist ⟨y, mem_orbit_self y⟩ x
  exact ⟨z, Quotient.sound hz, by rw [← hd, ← orbitRel.Quotient.dist_mk_mk_eq_infDist]⟩

variable (G X) in
/-- The space of orbits of a complete space is complete. -/
theorem completeSpace_quotient [CompleteSpace X] : CompleteSpace (orbitRel.Quotient G X) :=
  (isWeakSubmetry_quotientMk G X).completeSpace

/-- The space of orbits of a geodesic space is a geodesic space if the orbits are compact. -/
theorem isGeodesicSpace_quotient_of_isCompact [IsGeodesicSpace X]
    (h : ∀ x : X, IsCompact (orbit G x)) : IsGeodesicSpace (orbitRel.Quotient G X) :=
  (isSubmetry_quotientMk_of_isCompact h).isGeodesicSpace

variable (G) in
/-- **The quadruple condition for the space of orbits**: if it holds near the points of `X`, then it
holds near the points of the space of orbits. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Proposition 10.2.4, for the bound in the form of Proposition 10.1.1.) -/
theorem exists_quadrupleOn_quotient (h : ∀ x : X, ∃ U ∈ 𝓝 x, QuadrupleOn κ U)
    (q : orbitRel.Quotient G X) : ∃ V ∈ 𝓝 q, QuadrupleOn κ V :=
  (isWeakSubmetry_quotientMk G X).exists_quadrupleOn h q

end Pseudo

/-! ### Closed orbits -/

section Closed

variable [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- **The metric space of orbits** of a group of isometries with closed orbits. The distance of two
orbits is the infimum of the distances of their points. -/
noncomputable abbrev quotientMetricSpace (h : ∀ x : X, IsClosed (orbit G x)) :
    MetricSpace (orbitRel.Quotient G X) where
  toPseudoMetricSpace := orbitRel.Quotient.instPseudoMetricSpace
  eq_of_dist_eq_zero {p q} hpq := by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective p
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
    exact (orbitRel.Quotient.dist_mk_mk_eq_zero_iff (h y)).1 hpq

/-- The space of orbits is a metric space, that is, orbits at distance zero are equal, if and only
if the orbits are closed. -/
theorem forall_eq_of_dist_eq_zero_iff :
    (∀ p q : orbitRel.Quotient G X, dist p q = 0 → p = q) ↔ ∀ x : X, IsClosed (orbit G x) := by
  refine ⟨fun h x => ?_, fun h p q hpq => ?_⟩
  · refine isClosed_of_closure_subset fun y hy => ?_
    have : dist (⟦y⟧ : orbitRel.Quotient G X) ⟦x⟧ = 0 := by
      rw [orbitRel.Quotient.dist_mk_mk_eq_infDist]
      exact (mem_closure_iff_infDist_zero ⟨x, mem_orbit_self x⟩).1 hy
    exact Quotient.exact (h _ _ this)
  · let := quotientMetricSpace h
    exact eq_of_dist_eq_zero hpq

end Closed

section Curvature

variable [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- The projection of a proper space to the space of closed orbits is a submetry. -/
theorem isSubmetry_quotientMk [ProperSpace X] (h : ∀ x : X, IsClosed (orbit G x)) :
    IsSubmetry (Quotient.mk (orbitRel G X) : X → orbitRel.Quotient G X) :=
  letI := quotientMetricSpace h
  (isWeakSubmetry_quotientMk G X).isSubmetry

/-- **Quotients of spaces of curvature at least `κ`.** Let a group `G` act by isometries with closed
orbits on a locally compact length space `X` of curvature at least `κ`. Then the space of orbits has
curvature at least `κ`. It is a length space by an instance in `TopComb.MetricGluing.Orbits`. (D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition 10.2.4.) -/
theorem curvatureGE_quotient [LocallyCompactSpace X] [IsLengthSpace X] [CurvatureGE κ X]
    (h : ∀ x : X, IsClosed (orbit G x)) : CurvatureGE κ (orbitRel.Quotient G X) :=
  letI := quotientMetricSpace h
  (isWeakSubmetry_quotientMk G X).curvatureGE

/-- **Quotients of Alexandrov spaces.** Let a group `G` act by isometries with closed orbits on a
proper Alexandrov space `X` of curvature at least `κ`. Then the space of orbits is an Alexandrov
space of curvature at least `κ`. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Proposition 10.2.4, for the comparison in the large.) -/
theorem isAlexandrov_quotient [ProperSpace X] [IsAlexandrov κ X]
    (h : ∀ x : X, IsClosed (orbit G x)) :
    letI := quotientMetricSpace h
    IsAlexandrov κ (orbitRel.Quotient G X) :=
  letI := quotientMetricSpace h
  (isSubmetry_quotientMk h).isAlexandrov

/-- **Quotients of Alexandrov spaces by groups with compact orbits.** The space `X` need not be
proper. -/
theorem isAlexandrov_quotient_of_isCompact [IsAlexandrov κ X]
    (h : ∀ x : X, IsCompact (orbit G x)) :
    letI := quotientMetricSpace fun x => (h x).isClosed
    IsAlexandrov κ (orbitRel.Quotient G X) :=
  letI := quotientMetricSpace fun x => (h x).isClosed
  (isSubmetry_quotientMk_of_isCompact h).isAlexandrov

omit [IsIsometricSMul G X] in
/-- The orbits of a finite group are closed. -/
theorem isClosed_orbit_of_finite [Finite G] (x : X) : IsClosed (orbit G x) :=
  (finite_range _).isClosed

/-- **Quotients of Alexandrov spaces by finite groups of isometries.** -/
theorem isAlexandrov_quotient_of_finite [Finite G] [IsAlexandrov κ X] :
    letI := quotientMetricSpace (isClosed_orbit_of_finite (G := G) (X := X))
    IsAlexandrov κ (orbitRel.Quotient G X) :=
  isAlexandrov_quotient_of_isCompact fun _ => (finite_range _).isCompact

/-- **Quotients of Alexandrov spaces by compact groups of isometries** that act continuously, with
TauCeti's metric on the space of orbits. -/
instance isAlexandrov_quotient_of_compactSpace [TopologicalSpace G] [CompactSpace G]
    [ContinuousSMul G X] [IsAlexandrov κ X] : IsAlexandrov κ (orbitRel.Quotient G X) :=
  (isSubmetry_quotientMk_of_isCompact fun _ =>
    isCompact_range (continuous_id.smul continuous_const)).isAlexandrov

variable (G X) in
/-- **Quotients by arbitrary groups of isometries.** If the orbits are not closed, the distance of
two different orbits may be zero. After the identification of such orbits the quotient of a proper
Alexandrov space of curvature at least `κ` is an Alexandrov space of curvature at least `κ`. -/
theorem isAlexandrov_separationQuotient [ProperSpace X] [IsAlexandrov κ X] :
    IsAlexandrov κ (SeparationQuotient (orbitRel.Quotient G X)) :=
  (isWeakSubmetry_separationQuotient.comp (isWeakSubmetry_quotientMk G X)).isSubmetry.isAlexandrov

end Curvature

end TopComb.AlexandrovSpaces
