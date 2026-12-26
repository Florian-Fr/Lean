module

public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TopComb.CoxeterComplex.ChamberComplex

/-!
# Chamber systems and order complexes

The faces of many complexes of chambers are the chains of a partially ordered set `P`. In this case
the vertex of type `i` of the chamber `c` is an element `φ i c` of `P`. If different vertices
correspond to different elements, the vertices of a chamber form a chain, and every finite chain of
`P` belongs to a chamber, then the complex of the chamber system is the order complex of `P`:

* `TopComb.ChamberSystem.map_eq_orderComplex`: the equality of simplicial complexes after the
  identification `TopComb.ChamberSystem.vertexEquivOfOrder` of the vertices with the elements of
  `P`;
* `TopComb.ChamberSystem.nonempty_homeomorph_orderComplex`: the homeomorphism of polyhedra.
-/

@[expose] public section

open Finset TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex

namespace TopComb.ChamberSystem

variable {B C P : Type*} [PartialOrder P] {r : B → Setoid C} {φ : B → C → P}
  (h₁ : ∀ i j c d, φ i c = φ j d ↔ i = j ∧ r i c d)
  (h₂ : ∀ c i j, φ i c ≤ φ j c ∨ φ j c ≤ φ i c)
  (h₃ : ∀ s : Finset P, s.Nonempty → IsChain (· ≤ ·) (s : Set P) → ∃ c, ∀ p ∈ s, ∃ i, φ i c = p)

/-- The vertices of a chamber system as elements of a partially ordered set. -/
noncomputable def vertexEquivOfOrder : Vertex r ≃ P :=
  Equiv.ofBijective
    (fun v => Quotient.lift (φ v.1) (fun c d h => (h₁ _ _ c d).mpr ⟨rfl, h⟩) v.2) <| by
    constructor
    · intro v w hvw
      obtain ⟨c, hc⟩ := exists_eq_vertexAt v
      obtain ⟨d, hd⟩ := exists_eq_vertexAt w
      rw [hc, hd] at hvw ⊢
      exact vertexAt_eq_vertexAt_iff.mpr ((h₁ _ _ _ _).mp hvw)
    · intro p
      obtain ⟨c, hc⟩ := h₃ {p} (singleton_nonempty p) (by simp)
      obtain ⟨i, hi⟩ := hc p (mem_singleton_self p)
      exact ⟨vertexAt r c i, hi⟩

theorem vertexEquivOfOrder_vertexAt (c : C) (i : B) :
    vertexEquivOfOrder h₁ h₃ (vertexAt r c i) = φ i c := rfl

include h₂ in
/-- **The complex of a chamber system as an order complex.** -/
theorem map_eq_orderComplex [DecidableEq P] :
    (complex r).toPreAbstractSimplicialComplex.map (vertexEquivOfOrder h₁ h₃) =
      (orderComplex P).toPreAbstractSimplicialComplex := by
  refine SetLike.ext fun s => PreAbstractSimplicialComplex.mem_map_iff.trans
    (Iff.trans ⟨?_, fun hs => ?_⟩ mem_orderComplex_iff.symm)
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨c, I, hI, rfl⟩ := exists_eq_face hσ
    refine ⟨(face_nonempty.mpr hI).image _, ?_⟩
    intro p hp q hq _
    obtain ⟨v, hv, rfl⟩ := mem_image.mp (mem_coe.mp hp)
    obtain ⟨w, hw, rfl⟩ := mem_image.mp (mem_coe.mp hq)
    rw [(mem_face.mp hv).2, (mem_face.mp hw).2]
    exact h₂ c _ _
  · obtain ⟨c, hc⟩ := h₃ s hs.1 hs.2
    have : Nonempty B := hs.1.elim fun p hp => ⟨(hc p hp).choose⟩
    choose! i hi using hc
    classical
    refine ⟨face r c (s.image i), face_mem_complex (hs.1.image i), ?_⟩
    ext p
    constructor
    · intro hp
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
      obtain ⟨hvi, e⟩ := mem_face.mp hv
      obtain ⟨q, hq, hqi⟩ := mem_image.mp hvi
      have : vertexEquivOfOrder h₁ h₃ v = q := by
        rw [e, ← hqi]
        exact hi q hq
      rwa [this]
    · intro hp
      exact mem_image.mpr ⟨vertexAt r c (i p), vertexAt_mem_face.mpr
        ⟨mem_image_of_mem i hp, (r _).refl _⟩, hi p hp⟩

include h₁ h₂ h₃ in
/-- The polyhedron of the complex of a chamber system is the polyhedron of the order complex. -/
theorem nonempty_homeomorph_orderComplex :
    Nonempty ((complex r).Realization ≃ₜ (orderComplex P).Realization) := by
  classical
  exact ⟨(Nerve.realizationHomeomorph _).trans
    ((Nerve.relabelHomeomorph _ (vertexEquivOfOrder h₁ h₃).toEmbedding).trans
      ((Nerve.congrHomeomorph (map_eq_orderComplex h₁ h₂ h₃)).trans
        (Nerve.realizationHomeomorph _).symm))⟩

end TopComb.ChamberSystem
