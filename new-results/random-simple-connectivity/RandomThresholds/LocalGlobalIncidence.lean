import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite triangular face-side incidence for the local-to-global argument.
The face labels are domain triangles, not labels in their target. Thus the
cardinalities count every domain occurrence, even for a degenerate drawing.
The hypothesis `degree_le_two` is the incidence part of a triangulated disk.
No planarity or disk decomposition is inferred from incidence alone. -/

namespace RandomThresholds.LocalGlobal

open Finset

variable {F E : Type*} [DecidableEq F] [DecidableEq E]

/-- A finite family of triangles, each with three distinct sides, with at most
    two triangles incident to any side. -/
structure TriangleIncidence (F E : Type*) [DecidableEq F] [DecidableEq E] where
  faces : Finset F
  edges : Finset E
  sides : F → Finset E
  sides_subset : ∀ f ∈ faces, sides f ⊆ edges
  sides_card : ∀ f ∈ faces, (sides f).card = 3
  degree_le_two : ∀ e ∈ edges, (faces.filter fun f => e ∈ sides f).card ≤ 2

namespace TriangleIncidence

variable (D : TriangleIncidence F E)

/-- Number of incidences at an edge in a specified set of domain faces. -/
def degree (S : Finset F) (e : E) : ℕ := (S.filter fun f => e ∈ D.sides f).card

def boundary (S : Finset F) : Finset E := D.edges.filter fun e => D.degree S e = 1

def interior (S : Finset F) : Finset E := D.edges.filter fun e => D.degree S e = 2

def cut (S T : Finset F) : Finset E :=
  D.edges.filter fun e => D.degree S e = 1 ∧ D.degree T e = 1

abbrev perimeter (S : Finset F) : ℕ := (D.boundary S).card

theorem degree_mono {S T : Finset F} (h : S ⊆ T) (e : E) : D.degree S e ≤ D.degree T e :=
  card_le_card (filter_subset_filter _ h)

theorem degree_le_two_of_subset {S : Finset F} (h : S ⊆ D.faces) {e : E} (he : e ∈ D.edges) :
    D.degree S e ≤ 2 := (D.degree_mono h e).trans (D.degree_le_two e he)

theorem degree_union {S T : Finset F} (hd : Disjoint S T) (e : E) :
    D.degree (S ∪ T) e = D.degree S e + D.degree T e := by
  unfold degree
  rw [filter_union, card_union_of_disjoint]
  exact hd.mono (filter_subset _ _) (filter_subset _ _)

theorem degree_sum {S : Finset F} (hS : S ⊆ D.faces) :
    ∑ e ∈ D.edges, D.degree S e = 3 * S.card := by
  classical
  calc
    ∑ e ∈ D.edges, D.degree S e = ∑ e ∈ D.edges, ∑ f ∈ S, if e ∈ D.sides f then 1 else 0 := by
      apply sum_congr rfl
      intro e he
      simp [degree, sum_boole]
    _ = ∑ f ∈ S, ∑ e ∈ D.edges, if e ∈ D.sides f then 1 else 0 := sum_comm
    _ = ∑ f ∈ S, (D.sides f).card := by
      apply sum_congr rfl
      intro f hf
      have hs : D.edges.filter (fun e => e ∈ D.sides f) = D.sides f := by
        ext e
        simp only [mem_filter]
        constructor
        · exact And.right
        · intro he
          exact ⟨D.sides_subset f (hS hf) he, he⟩
      rw [← card_filter, hs]
    _ = 3 * S.card := by
      calc
        ∑ f ∈ S, (D.sides f).card = ∑ _f ∈ S, 3 := sum_congr rfl fun f hf => D.sides_card f (hS hf)
        _ = 3 * S.card := by simp [Nat.mul_comm]

theorem perimeter_add_twice_interior {S : Finset F} (hS : S ⊆ D.faces) :
    D.perimeter S + 2 * (D.interior S).card = 3 * S.card := by
  classical
  rw [← D.degree_sum hS]
  simp only [perimeter, boundary, interior]
  simp only [card_filter, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have hd := D.degree_le_two_of_subset hS he
  split_ifs <;> omega

theorem perimeter_le_three_area {S : Finset F} (hS : S ⊆ D.faces) :
    D.perimeter S ≤ 3 * S.card := by
  have := D.perimeter_add_twice_interior hS
  omega

/-- Every cut edge contributes once to the perimeter of each half. All other
boundary edges contribute once. This uses actual side labels. -/
theorem perimeter_union {S T : Finset F} (hS : S ⊆ D.faces) (hT : T ⊆ D.faces)
    (hd : Disjoint S T) :
    D.perimeter S + D.perimeter T = D.perimeter (S ∪ T) + 2 * (D.cut S T).card := by
  classical
  simp only [perimeter, boundary, cut]
  simp only [card_filter, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have hdeg := D.degree_le_two_of_subset (union_subset hS hT) he
  rw [D.degree_union hd] at hdeg ⊢
  split_ifs <;> omega

end TriangleIncidence
end RandomThresholds.LocalGlobal
