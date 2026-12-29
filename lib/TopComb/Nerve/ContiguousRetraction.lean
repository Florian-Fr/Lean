module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import TopComb.Nerve.Polyhedron

/-!
# Retractions by contiguous simplicial maps

Let `L` be a subcomplex of `K`, and let `ρ` be a map on the vertices that sends the faces of `K` to
faces of `L` and fixes the vertices of `L`. If `σ ∪ ρ(σ)` is a face of `K` for every face `σ` of
`K`, then `ρ` is contiguous to the identity of `K`, and the polyhedra of `L` and `K` are homotopy
equivalent (`TopComb.Nerve.nonempty_homotopyEquiv_poly_of_retraction`).
-/

public section

open PreAbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.Nerve

variable {α : Type*} [DecidableEq α] {K L : PreAbstractSimplicialComplex α}

/-- Strongly homotopy equivalent precomplexes have homotopy equivalent polyhedra. -/
theorem nonempty_homotopyEquiv_poly_of_isStrongHomotopyEquiv {f : SimplicialMap L K}
    (hf : IsStrongHomotopyEquiv f) : Nonempty (Poly L ≃ₕ Poly K) := by
  obtain ⟨g, h₁, h₂⟩ := hf
  have hf' : IsStrongHomotopyEquiv f.onVertexComplex :=
    ⟨g.onVertexComplex, by simpa using h₁.onVertexComplex, by simpa using h₂.onVertexComplex⟩
  have e : ∀ P : PreAbstractSimplicialComplex α, P.vertexComplex.Realization ≃ₜ Poly P := fun P =>
    AbstractSimplicialComplex.subcomplexPolyhedronHomeomorph
      (K := (⊤ : AbstractSimplicialComplex α)) (PreAbstractSimplicialComplex.le_top P)
  exact ⟨((e L).symm.toHomotopyEquiv.trans hf'.realizationHomotopyEquiv).trans
    (e K).toHomotopyEquiv⟩

/-- **Contiguous retractions.** Let `L ≤ K`, and let `ρ` send the faces of `K` to faces of `L` and
fix the vertices of `L`. If `σ ∪ ρ(σ)` is a face of `K` for every face `σ` of `K`, then the
polyhedra of `L` and `K` are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_poly_of_retraction (hLK : L ≤ K) (ρ : α → α)
    (hρ : ∀ σ ∈ K, σ.image ρ ∈ L) (hid : ∀ σ ∈ L, ∀ v ∈ σ, ρ v = v)
    (hc : ∀ σ ∈ K, σ ∪ σ.image ρ ∈ K) : Nonempty (Poly L ≃ₕ Poly K) := by
  let i : SimplicialMap L K := ⟨id, fun σ hσ => by rw [Finset.image_id]; exact hLK hσ⟩
  let r : SimplicialMap K L := ⟨ρ, fun σ hσ => hρ σ hσ⟩
  refine nonempty_homotopyEquiv_poly_of_isStrongHomotopyEquiv (f := i) ⟨r, ?_, ?_⟩
  · refine SameContiguityClass.of_areContiguous (AreContiguous.of_eqOn fun v hv => ?_)
    rw [SimplicialMap.comp_apply, SimplicialMap.id_apply]
    exact hid _ hv v (Finset.mem_singleton_self v)
  · refine SameContiguityClass.of_areContiguous fun σ hσ => ?_
    have e : ⇑(i.comp r) = ρ := funext fun v => by rw [SimplicialMap.comp_apply]; rfl
    rw [e, SimplicialMap.coe_id, Finset.image_id, Finset.union_comm]
    exact hc σ hσ

end TopComb.Nerve
