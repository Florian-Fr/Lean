module

public import TopComb.MetricGluing.Overview

/-!
# Chapter 3, Section 3: isometries and quotients

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 3.3, pp. 74–77.

An isometry onto its image is `Isometry f`, and a surjective one is an isometry `X ≃ᵢ Y`. The group
of isometries of `X` is `X ≃ᵢ X`. An action by isometries is `MulAction G X` with `IsIsometricSMul`,
and `TopComb.MetricGluing.smulRel G x y` says that `x` lies in the orbit of `y`.
-/

@[expose] public section

open Set TauCeti TopComb.MetricGluing
open scoped Topology ENNReal

namespace MetricGeometry

/-- **Definition 3.3.1** (p. 74), isometry onto its image: `f` preserves distances. Such a map is
injective. -/
theorem definition_3_3_1 {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) :
    (Isometry f ↔ ∀ x y, dist (f x) (f y) = dist x y) ∧ (Isometry f → Function.Injective f) :=
  ⟨isometry_iff_dist_eq, Isometry.injective⟩

/-- **Definition 3.3.1** (p. 74), isometry: the maps `X ≃ᵢ Y` are the surjective maps that preserve
distances. -/
theorem definition_3_3_1_surjective {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) :
    (∃ e : X ≃ᵢ Y, ⇑e = f) ↔ (∀ x y, dist (f x) (f y) = dist x y) ∧ Function.Surjective f := by
  rw [← isometry_iff_dist_eq]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.isometry, e.surjective⟩
  · exact fun ⟨h, hs⟩ => ⟨⟨Equiv.ofBijective f ⟨h.injective, hs⟩, h⟩, rfl⟩

/-- **Definition 3.3.2** (p. 75): a space is homogeneous if for any two points `x`, `y` there is an
isometry `I` of the space with `I x = y`. -/
theorem definition_3_3_2 {X : Type*} [MetricSpace X] :
    IsHomogeneous X ↔ ∀ x y : X, ∃ I : X ≃ᵢ X, I x = y := .rfl

/-- **Definition 3.3.4** (p. 75): `X` is locally isometric to `Y` if each point of `X` has a
neighbourhood that is isometric to an open subset of `Y`, and it is flat if it is locally isometric
to a Euclidean space. -/
theorem definition_3_3_4 {X Y : Type*} [MetricSpace X] [MetricSpace Y] :
    (IsLocallyIsometricTo X Y ↔
      ∀ x : X, ∃ U ∈ 𝓝 x, ∃ V : Set Y, IsOpen V ∧ Nonempty (U ≃ᵢ V)) ∧
    (IsFlat X ↔ ∃ n : ℕ, IsLocallyIsometricTo X (EuclideanSpace ℝ (Fin n))) :=
  ⟨.rfl, .rfl⟩

/-- **Definition 3.3.5** (p. 75): the actions of a group `G` on a set `X` are the maps
`φ : G × X → X` with `φ (g h, x) = φ (g, φ (h, x))` and `φ (e, x) = x`. -/
theorem definition_3_3_5 {G X : Type*} [Group G] (φ : G × X → X) :
    (∃ a : MulAction G X, ∀ g x, a.smul g x = φ (g, x)) ↔
      (∀ g h x, φ (g * h, x) = φ (g, φ (h, x))) ∧ ∀ x, φ (1, x) = x := by
  constructor
  · rintro ⟨a, h⟩
    refine ⟨fun g g' x => ?_, fun x => ?_⟩
    · rw [← h, ← h, ← h]
      exact a.mul_smul g g' x
    · rw [← h]
      exact a.one_smul x
  · exact fun ⟨h1, h2⟩ => ⟨{ smul := fun g x => φ (g, x), one_smul := h2, mul_smul := h1 },
      fun _ _ => rfl⟩

/-- **Lemma 3.3.6** (p. 76): for a group of isometries the quotient distance of `x` and `y` is the
infimum of the distances of the points of the orbits of `x` and `y`, and it is also the infimum of
the distances `d(x, g y)`. Finite distances and intrinsic metrics are not needed. -/
theorem lemma_3_3_6 {G X : Type*} [Group G] [EMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    (x y : X) :
    gluingEDist (smulRel G) x y =
      ⨅ (a ∈ MulAction.orbit G x) (b ∈ MulAction.orbit G y), edist a b ∧
    gluingEDist (smulRel G) x y = ⨅ g : G, edist x (g • y) := by
  refine ⟨le_antisymm (le_iInf₂ fun a ha => le_iInf₂ fun b hb => ?_) ?_, gluingEDist_smulRel x y⟩
  · have ha' : gluingEDist (smulRel G) a x = 0 := gluingEDist_eq_zero_of_rel ha
    have hb' : gluingEDist (smulRel G) b y = 0 := gluingEDist_eq_zero_of_rel hb
    rw [← gluingEDist_congr_left ha', ← gluingEDist_congr_right hb']
    exact gluingEDist_le_edist _ a b
  · rw [gluingEDist_smulRel]
    exact le_iInf fun g => (iInf₂_le x (MulAction.mem_orbit_self x)).trans
      (iInf₂_le (g • y) (MulAction.mem_orbit y g))

/-- **Lemma 3.3.6** (p. 76), the points of the quotient: two points of `X` have the same image in
the metric quotient if and only if one lies in the closure of the orbit of the other. If the orbits
are closed, then the metric quotient is the space of orbits. -/
theorem lemma_3_3_6_points {G X : Type*} [Group G] [EMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] :
    (∀ x y : X, MetricQuotient.mk (smulRel G) x = .mk _ y ↔ x ∈ closure (MulAction.orbit G y)) ∧
      ((∀ y : X, IsClosed (MulAction.orbit G y)) → ∀ x y : X,
        MetricQuotient.mk (smulRel G) x = .mk _ y ↔ x ∈ MulAction.orbit G y) :=
  ⟨fun _ _ => mk_smulRel_eq_iff, fun h _ y => mk_smulRel_eq_iff_of_isClosed (h y)⟩

/-- **Exercise 3.3.7** (p. 77): if a group acts on a length space by isometries, then the distance
of orbits is an intrinsic metric. `MulAction.orbitRel.Quotient G X` is the set of orbits with the
infimum of the distances of their points. -/
theorem exercise_3_3_7 {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] [IsLengthSpace X] :
    (∀ x y : X, edist (⟦x⟧ : MulAction.orbitRel.Quotient G X) ⟦y⟧ = ⨅ g : G, edist x (g • y)) ∧
      IsLengthSpace (MulAction.orbitRel.Quotient G X) :=
  ⟨fun x y => (edist_orbitRel_eq_gluingEDist_smulRel x y).trans (gluingEDist_smulRel x y),
    inferInstance⟩

/-- **Exercise 3.3.7** (p. 77), the hint: if in addition any two points `x`, `y` have
representatives of their orbits at smallest distance, and points of `X` are joined by shortest
paths, then the same holds for the quotient. -/
theorem exercise_3_3_7_shortest {G X : Type*} [Group G] [EMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] [TopComb.LengthStructures.IsStrictlyIntrinsic X]
    (h : ∀ x y : X, ∃ g : G, edist x (g • y) = ⨅ g : G, edist x (g • y)) :
    TopComb.LengthStructures.IsStrictlyIntrinsic (MetricQuotient (smulRel G (X := X))) :=
  isStrictlyIntrinsic_smulRel h

end MetricGeometry
