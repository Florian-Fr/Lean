module

public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
public import TopComb.Spaces.SphereJoin

/-!
# The quotient of a ball by its boundary sphere

For a subset `A` of a topological space `X` the space `SubspaceQuotient A` is the quotient `X / A`:
all points of `A` are identified with each other. If `A` is empty, this is `X`.

The map `x ↦ (2 √(1 - |x|²) x, 2 |x|² - 1)` from the closed unit ball `B^d` to the unit sphere
`S^d` in `ℝ^(d+1)` (`TauCeti.closedBallToSphere`) sends the boundary sphere to the north pole, and
it is a bijection from the open ball to the other points of the sphere. So it induces a
homeomorphism `B^d / S^(d-1) ≅ S^d` for `d ≥ 1` (`ballQuotientHomeomorph`). For `d = 0` the boundary
is empty, and the quotient is a point, while `S^0` has two points.
-/

@[expose] public section

noncomputable section

open Metric Topology Set

namespace TopComb.SimplicialTopology

/-! ### The quotient by a subspace -/

section Quotient

variable {X : Type*}

/-- The equivalence relation whose only class with more than one point is `A`. -/
def subspaceSetoid (A : Set X) : Setoid X where
  r x y := x = y ∨ (x ∈ A ∧ y ∈ A)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro x y (h | h)
        exacts [Or.inl h.symm, Or.inr h.symm]
      trans := by
        rintro x y z (rfl | h) (rfl | h')
        exacts [Or.inl rfl, Or.inr h', Or.inr h, Or.inr ⟨h.1, h'.2⟩] }

/-- The quotient `X / A` of a space by a subset: the points of `A` are identified with each
other. -/
def SubspaceQuotient (A : Set X) : Type _ := Quotient (subspaceSetoid A)

/-- The quotient map from `X` to `X / A`. -/
def SubspaceQuotient.mk (A : Set X) (x : X) : SubspaceQuotient A :=
  Quotient.mk (subspaceSetoid A) x

instance [TopologicalSpace X] (A : Set X) : TopologicalSpace (SubspaceQuotient A) :=
  inferInstanceAs (TopologicalSpace (Quotient (subspaceSetoid A)))

theorem SubspaceQuotient.isQuotientMap_mk [TopologicalSpace X] (A : Set X) :
    IsQuotientMap (SubspaceQuotient.mk A) := isQuotientMap_quotient_mk'

/-- Two points of `X` have the same image in `X / A` if and only if they are equal or both lie in
`A`. -/
theorem SubspaceQuotient.mk_eq_mk_iff {A : Set X} {x y : X} :
    SubspaceQuotient.mk A x = SubspaceQuotient.mk A y ↔ x = y ∨ (x ∈ A ∧ y ∈ A) :=
  Quotient.eq (r := subspaceSetoid A)

end Quotient

/-! ### The quotient of the ball -/

variable {d : ℕ}

/-- The boundary sphere of the closed unit ball, as a subset of the ball. -/
def ballBoundary (d : ℕ) : Set (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := {x | ‖x.1‖ = 1}

/-- The map from `B^d / S^(d-1)` to `S^d` induced by `closedBallToSphere`. -/
def ballQuotientMap (d : ℕ) : SubspaceQuotient (ballBoundary d) → Examples.Sphere d :=
  Quotient.lift (s := subspaceSetoid (ballBoundary d)) (TauCeti.closedBallToSphere d)
    fun _ _ h => TauCeti.closedBallToSphere_eq_closedBallToSphere_iff.2 h

theorem isHomeomorph_ballQuotientMap (hd : d ≠ 0) : IsHomeomorph (ballQuotientMap d) := by
  have : NeZero d := ⟨hd⟩
  have hc : Continuous (ballQuotientMap d) := (map_continuous _).quotient_lift _
  have hq : IsQuotientMap (TauCeti.closedBallToSphere d) :=
    (map_continuous _).isClosedMap.isQuotientMap (map_continuous _)
      TauCeti.closedBallToSphere_surjective
  refine isHomeomorph_iff_isQuotientMap_injective.2 ⟨IsQuotientMap.of_comp
    (SubspaceQuotient.isQuotientMap_mk _).continuous hc hq, ?_⟩
  intro z w h
  obtain ⟨x, rfl⟩ := (SubspaceQuotient.isQuotientMap_mk (ballBoundary d)).surjective z
  obtain ⟨y, rfl⟩ := (SubspaceQuotient.isQuotientMap_mk (ballBoundary d)).surjective w
  exact SubspaceQuotient.mk_eq_mk_iff.2
    (TauCeti.closedBallToSphere_eq_closedBallToSphere_iff.1 h)

/-- **The quotient of a ball by its boundary.** For `d ≥ 1` the quotient `B^d / S^(d-1)` is
homeomorphic to the sphere `S^d`. -/
def ballQuotientHomeomorph (hd : d ≠ 0) : SubspaceQuotient (ballBoundary d) ≃ₜ Examples.Sphere d :=
  (isHomeomorph_ballQuotientMap hd).homeomorph

/-- The homeomorphism is induced by the map `closedBallToSphere`. -/
theorem ballQuotientHomeomorph_mk (hd : d ≠ 0)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ballQuotientHomeomorph hd (SubspaceQuotient.mk _ x) = TauCeti.closedBallToSphere d x := rfl

end TopComb.SimplicialTopology
