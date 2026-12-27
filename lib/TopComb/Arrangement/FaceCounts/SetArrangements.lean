module

public import Mathlib.Order.Setoid.Partition
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Instances.Sign

/-!
# Arrangements of arbitrary sets

Let `A i`, `i : ι`, be subsets of a topological space `X`. Two points belong to the same class if
they lie in the same sets `A i`. The faces of the arrangement of the sets `A i` are the connected
components of the classes: they are the largest connected sets that cross no boundary of a set
`A i`. The faces form a partition of the space.

For the zero sets of continuous functions `p i : X → ℝ` the faces are also the components of the
sets on which the functions have prescribed signs.

## Main definitions

* `SetArrangement.membershipClass A x`: the points in the same sets `A i` as `x`.
* `SetArrangement.face A x`: the face of the point `x`; `SetArrangement.faces A`: all faces.

## Main results

* `SetArrangement.subset_face`: a connected set that lies in one class lies in one face.
* `SetArrangement.isPartition_faces`: the faces form a partition of the space.
* `SetArrangement.face_zeroSets`: the description by signs for zero sets.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.2.
-/

@[expose] public section

open Set

namespace TopComb.SetArrangement

variable {ι X : Type*} [TopologicalSpace X] {A : ι → Set X} {x y : X} {C : Set X}

/-- The points that lie in the same sets `A i` as the point `x`. -/
def membershipClass (A : ι → Set X) (x : X) : Set X := {y | ∀ i, y ∈ A i ↔ x ∈ A i}

/-- **The face of the point `x`** in the arrangement of the sets `A i`: the connected component of
`x` in the set of the points that lie in the same sets `A i` as `x`. -/
noncomputable def face (A : ι → Set X) (x : X) : Set X :=
  connectedComponentIn (membershipClass A x) x

/-- **The faces of the arrangement** of the sets `A i`. -/
noncomputable def faces (A : ι → Set X) : Set (Set X) := range (face A)

omit [TopologicalSpace X] in
theorem mem_membershipClass_self : x ∈ membershipClass A x := fun _ => Iff.rfl

omit [TopologicalSpace X] in
theorem membershipClass_eq (h : y ∈ membershipClass A x) :
    membershipClass A y = membershipClass A x := by
  ext z
  exact forall_congr' fun i => iff_congr Iff.rfl (h i)

theorem mem_face_self : x ∈ face A x := mem_connectedComponentIn mem_membershipClass_self

theorem face_subset : face A x ⊆ membershipClass A x := connectedComponentIn_subset _ _

theorem isConnected_face : IsConnected (face A x) :=
  isConnected_connectedComponentIn_iff.2 mem_membershipClass_self

/-- **A face is the largest connected set that contains a given point and crosses no boundary.** -/
theorem subset_face (hC : IsPreconnected C) (hx : x ∈ C) (h : C ⊆ membershipClass A x) :
    C ⊆ face A x := hC.subset_connectedComponentIn hx h

/-- Every point of a face determines the face. -/
theorem face_eq (h : y ∈ face A x) : face A y = face A x := by
  rw [face, membershipClass_eq (face_subset h), face]
  exact (connectedComponentIn_eq h).symm

/-- **The faces form a partition of the space.** -/
theorem isPartition_faces : Setoid.IsPartition (faces A) := by
  refine ⟨?_, fun x => ⟨face A x, ⟨⟨x, rfl⟩, mem_face_self⟩, ?_⟩⟩
  · rintro ⟨x, hx⟩
    exact (hx ▸ mem_face_self (A := A) (x := x) : x ∈ (∅ : Set X)).elim
  · rintro _ ⟨⟨y, rfl⟩, h⟩
    exact (face_eq h).symm

/-! ### Zero sets of continuous functions -/

variable {p : ι → X → ℝ}

/-- The signs of the functions are constant on the faces of the arrangement of the zero sets. -/
theorem sign_eq_of_mem_face (hp : ∀ i, Continuous (p i))
    (hy : y ∈ face (fun i => {x | p i x = 0}) x) (i : ι) :
    SignType.sign (p i y) = SignType.sign (p i x) := by
  have h1 : ∀ z ∈ face (fun i => {x | p i x = 0}) x, p i z = 0 ↔ p i x = 0 :=
    fun z hz => face_subset hz i
  by_cases h0 : p i x = 0
  · rw [(h1 y hy).2 h0, h0]
  · exact isConnected_face.isPreconnected.sign_eq_of_continuousOn (hp i).continuousOn
      (fun z hz h => h0 ((h1 z hz).1 h)) hy mem_face_self

/-- **The faces of an arrangement of zero sets** are the connected components of the sets on which
the functions have given signs. -/
theorem face_zeroSets (hp : ∀ i, Continuous (p i)) (x : X) :
    face (fun i => {x | p i x = 0}) x =
      connectedComponentIn {y | ∀ i, SignType.sign (p i y) = SignType.sign (p i x)} x := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono x fun y hy i => ?_)
  · exact isConnected_face.isPreconnected.subset_connectedComponentIn mem_face_self
      fun y hy i => sign_eq_of_mem_face hp hy i
  · have h := hy i
    change p i y = 0 ↔ p i x = 0
    rw [← sign_eq_zero_iff, h, sign_eq_zero_iff]

end TopComb.SetArrangement
