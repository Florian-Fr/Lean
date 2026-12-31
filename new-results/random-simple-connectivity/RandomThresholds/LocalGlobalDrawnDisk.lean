import RandomThresholds.LocalGlobal
import TopComb.Simplicial.EdgePathPresentation
import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Realization
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Powerset

/-! Domain area of a simplicial drawing. This model has an actual abstract
simplicial complex on finitely many domain vertices, a homeomorphism of its
realization to the closed disk, and a cyclic enumeration of its boundary
edges. The map to the target is simplicial, not necessarily injective and
not required to carry a triangle to a nondegenerate triangle.

Incidence/boundary conditions are explicit certificates on the disk domain.
The general boundary-characterization theorem and the realization of
geometric region divisions are not proved here. -/

namespace RandomThresholds.LocalGlobal

open Finset TopComb

noncomputable section

/-- All actual simplices with precisely k vertices. -/
def sizeFaces {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    Finset (Finset (Fin n)) := by
  classical exact univ.filter fun S => S ∈ K ∧ S.card = k

@[simp] theorem mem_sizeFaces {n k : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (S : Finset (Fin n)) : S ∈ sizeFaces K k ↔ S ∈ K ∧ S.card = k := by
  classical simp [sizeFaces]

/-- Actual simplicial triangle-side incidence: edges are graph edges of the
domain, and triangles are distinct domain simplices. -/
def simplexIncidence {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (hdegree : ∀ e ∈ sizeFaces K 2,
      ((sizeFaces K 3).filter fun f => e ∈ f.powersetCard 2).card ≤ 2) :
    TriangleIncidence (Finset (Fin n)) (Finset (Fin n)) where
  faces := sizeFaces K 3
  edges := sizeFaces K 2
  sides f := f.powersetCard 2
  sides_subset := by
    intro f hf e he
    obtain ⟨hfK,hfcard⟩ := (mem_sizeFaces K f).mp hf
    obtain ⟨hef,hecard⟩ := mem_powersetCard.mp he
    exact (mem_sizeFaces K e).mpr
      ⟨(K.isRelLowerSet_faces hfK).2 hef (card_pos.mp (by omega)), hecard⟩
  sides_card := by
    intro f hf
    rw [card_powersetCard, ((mem_sizeFaces K f).mp hf).2]
    decide
  degree_le_two := hdegree

/-- A triangulated disk domain with b+3 actual boundary edges. In addition to
the disk homeomorphism, the finite incidence and boundary conditions provide
exact combinatorial area/perimeter data for use in counting arguments. -/
structure DiskDomain (b : ℕ) where
  n : ℕ
  complex : AbstractSimplicialComplex (Fin n)
  dimension_two : ∀ s ∈ complex, s.card ≤ 3
  diskHomeo : Nonempty (complex.Realization ≃ₜ ↥(Metric.closedBall (0 : ℝ × ℝ) 1))
  degree_le_two : ∀ e ∈ sizeFaces complex 2,
    ((sizeFaces complex 3).filter fun f => e ∈ f.powersetCard 2).card ≤ 2
  edge_in_triangle : ∀ e ∈ sizeFaces complex 2,
    0 < ((sizeFaces complex 3).filter fun f => e ∈ f.powersetCard 2).card
  boundaryVertex : Fin (b+3) → Fin n
  boundary_inj : Function.Injective boundaryVertex
  boundarySide_inj : Function.Injective (fun i : Fin (b+3) =>
    ({boundaryVertex i, boundaryVertex (i+1)} : Finset (Fin n)))
  boundary_exact : (simplexIncidence complex degree_le_two).boundary (sizeFaces complex 3) =
    univ.image (fun i : Fin (b+3) => ({boundaryVertex i, boundaryVertex (i+1)} : Finset (Fin n)))

namespace DiskDomain

variable {b : ℕ} (D : DiskDomain b)

abbrev incidence : TriangleIncidence (Finset (Fin D.n)) (Finset (Fin D.n)) :=
  simplexIncidence D.complex D.degree_le_two

/-- The area counts all domain triangles. -/
def area : ℕ := (sizeFaces D.complex 3).card

def perimeter (_D : DiskDomain b) : ℕ := b+3

@[simp] theorem area_eq_faces_card : D.area = D.incidence.faces.card := rfl

theorem perimeter_eq_boundary : D.perimeter = D.incidence.perimeter D.incidence.faces := by
  unfold perimeter TriangleIncidence.perimeter
  change b+3 = ((simplexIncidence D.complex D.degree_le_two).boundary (sizeFaces D.complex 3)).card
  rw [D.boundary_exact, card_image_of_injective _ D.boundarySide_inj, card_univ, Fintype.card_fin]

theorem perimeter_le_three_area : D.perimeter ≤ 3*D.area := by
  rw [D.perimeter_eq_boundary, D.area_eq_faces_card]
  exact D.incidence.perimeter_le_three_area (subset_rfl : D.incidence.faces ⊆ D.incidence.faces)

end DiskDomain

/-- A drawn circle consists of actual consecutive edges in the target, with
fixed cyclic vertex positions (repetitions at nonconsecutive positions are
permitted). -/
structure DrawnCircle {ι : Type*} (K : AbstractSimplicialComplex ι) (b : ℕ) where
  vertex : Fin (b+3) → ι
  edge : ∀ i, K.IsEdge (vertex i) (vertex (i+1))
  nondegenerate_edge : ∀ i, vertex i ≠ vertex (i+1)

/-- A drawn disk is a simplicial map from an actual finite triangulated disk
with the specified perimeter; images of triangles may be degenerate. -/
structure DrawnDisk {ι : Type*} {K : AbstractSimplicialComplex ι} {b : ℕ}
    (γ : DrawnCircle K b) where
  domain : DiskDomain b
  vertexMap : Fin domain.n → ι
  simplicial : IsSimplicialVertexMap domain.complex K vertexMap
  boundary_agrees : ∀ i, vertexMap (domain.boundaryVertex i) = γ.vertex i

namespace DrawnCircle

variable {ι : Type*} {K : AbstractSimplicialComplex ι} {b : ℕ}
variable (γ : DrawnCircle K b)

def fillingAreas : Set ℕ := {a | ∃ d : DrawnDisk γ, d.domain.area = a}

/-- Defined as zero if there is no drawing; all minimum theorems below
explicitly require existence of a drawing. -/
def minimumArea : ℕ := sInf γ.fillingAreas

theorem minimum_le (d : DrawnDisk γ) : γ.minimumArea ≤ d.domain.area :=
  Nat.sInf_le ⟨d,rfl⟩

theorem exists_minimum (hd : Nonempty (DrawnDisk γ)) :
    ∃ d : DrawnDisk γ, d.domain.area = γ.minimumArea := by
  obtain ⟨d⟩ := hd
  exact Nat.sInf_mem (s := γ.fillingAreas) ⟨d.domain.area, d, rfl⟩

theorem perimeter_le_three_minimum (hd : Nonempty (DrawnDisk γ)) : b+3 ≤ 3*γ.minimumArea := by
  obtain ⟨d, h⟩ := γ.exists_minimum hd
  rw [← h]
  exact d.domain.perimeter_le_three_area

end DrawnCircle
end
end RandomThresholds.LocalGlobal
