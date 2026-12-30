module

public import TopComb.GraphDiagrams.Pieces
public import TopComb.GraphDiagrams.Cells

/-!
# Finite CW types from subdivisions

The realization of the multigraph of retained pieces maps continuously
and bijectively to the subspace. Compactness of the source gives the
homeomorphism.
-/

@[expose] public section

noncomputable section

open Set TauCeti TopComb.MetricGraphs
open scoped NNReal

universe u

namespace TopComb.GraphDiagrams.Subdivision

variable {V E : Type u} {Γ : Multigraph V E} {ℓ : E → ℝ≥0}
  {S : Set (MetricGraph Γ ℓ)} (D : Subdivision S)

/-- The graph of retained pieces. -/
def graph : Multigraph (↥D.verts) D.Piece where
  ends p b := if b then ⟨_,p.right⟩ else ⟨_,p.left⟩

/-- The canonical parametrization into the original metric space. -/
def toSpace : D.graph.Realization → MetricGraph Γ ℓ
  | .vertex v => v.val
  | .edge p t => p.atTime t

theorem continuous_toSpace : Continuous D.toSpace := by
  apply Multigraph.continuous_of_continuousOn (g := fun p => p.atTime)
    (fun p => p.cont.continuousOn)
  intro p t ht
  rcases ht.1.eq_or_lt with h | h
  · rw [← h,Multigraph.char_zero]
    rfl
  rcases ht.2.eq_or_lt with h' | h'
  · rw [h',Multigraph.char_one]
    rfl
  rw [Multigraph.char_of_mem ⟨h,h'⟩]
  rfl

theorem injective : Function.Injective D.toSpace := by
  rintro (v | ⟨p,t⟩) (w | ⟨q,s⟩) h
  · exact congrArg _ (Subtype.ext h)
  · change v.val = q.atTime s at h
    exact (q.not_vertex s.2 (h ▸ v.2)).elim
  · change p.atTime t = w.val at h
    exact (p.not_vertex t.2 (h.symm ▸ w.2)).elim
  · obtain ⟨rfl,hs⟩ := p.eq_of_same q t.2 s.2 h
    exact congrArg _ (Subtype.ext hs)

theorem lands : ∀ y, D.toSpace y ∈ S
  | .vertex v => v.2.1
  | .edge p t => p.kept _ (Ioo_subset_Icc_self (p.interior t.2))

theorem onto : Function.Surjective (Set.codRestrict D.toSpace S D.lands) := by
  rintro ⟨x,hx⟩
  rcases D.cover x hx with h | ⟨p,t,ht,he⟩
  · exact ⟨.vertex ⟨x,h⟩,rfl⟩
  exact ⟨.edge p ⟨t,ht⟩,Subtype.ext he⟩

/-- The sublevel set is homeomorphic to a finite multigraph. -/
def homeo [Finite V] [Finite E] : D.graph.Realization ≃ₜ S := by
  have := D.finite_verts.to_subtype
  let e := Equiv.ofBijective _ (show Function.Bijective (Set.codRestrict D.toSpace S D.lands)
    from ⟨fun _ _ h => D.injective (congrArg Subtype.val h), D.onto⟩)
  exact Continuous.homeoOfEquivCompactToT2 (f := e) (D.continuous_toSpace.subtype_mk _)

include D in
theorem finiteCW [Finite V] [Finite E] : FiniteCWType S := by
  have := D.finite_verts.to_subtype
  have := finite_graph D.graph
  exact D.homeo.symm.finiteCWType

end TopComb.GraphDiagrams.Subdivision
