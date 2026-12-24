module

public import TopComb.GCW.ClassicalCW
public import TopComb.GCW.OrbitCohomology

/-!
# The ordinary CW structure on the full orbit pair

Exercise II.1.17.2 of tom Dieck's *Transformation Groups*. The cells of the
orbit pair are indexed by the original equivariant cells. We use the actual
orbit space, with its quotient topology, as the ambient space.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  {A B : Set X} {n : ℕ}

namespace OrbitProjection

/-- Projection to full orbits. -/
def full (G : Type) [Group G] {X : Type} [MulAction G X] : X → orbitRel.Quotient G X :=
  Quotient.mk _

omit [TopologicalSpace G] [TopologicalSpace X] in
theorem full_preimage {S : Set X} (h : ∀ g : G, ∀ x ∈ S, g • x ∈ S) :
    full G ⁻¹' (full G '' S) = S :=
  toOrbit_preimage_image h

omit [TopologicalSpace G] in
theorem full_closed {S : Set X} (h : ∀ g : G, ∀ x ∈ S, g • x ∈ S) (hs : IsClosed S) :
    IsClosed (full G '' S) :=
  isClosed_image_toOrbit h hs

omit [TopologicalSpace G] [TopologicalSpace X] in
theorem full_smul (g : G) (x : X) : full G (g • x) = full G x :=
  toOrbit_smul g x

end OrbitProjection

open OrbitProjection

/-- The ordinary disks attached on passage to full orbits. -/
def GCellAttachment.fullAttachment (c : GCellAttachment.{0, 0, 0} G A B n) :
    GCellAttachment.{0, 0, 0} Unit (full G '' A) (full G '' B) n :=
  c.toOrbitSpace

namespace RelGCWComplex

variable (K : RelGCWComplex.{0, 0} G B A)

/-- Full orbits as a complex for the trivial group. -/
def fullOrbitComplex : RelGCWComplex Unit (full G '' B) (full G '' A) :=
  K.toOrbitSpace

/-- **Exercise II.1.17.2.** The images of the skeleta are exactly the
skeleta of a relative CW structure on the orbit pair. -/
theorem orbitCW [T2Space (orbitRel.Quotient G X)] :
    ∃ _ : RelCWComplex (full G '' B) (full G '' A),
      ∀ i : ℕ, (RelCWComplex.skeletonLT (full G '' B) (i : ℕ∞) : Set _) =
        full G '' K.skeletonLT i :=
  K.exists_orbitRelCW

end RelGCWComplex

end TopComb
