module

public import NeuralCodes.Basic

/-!
# Contractibility of a union along a vertex

For a union of two complexes whose only common face is the vertex `0`, each summand is a
retract of the union. Conversely, gluing a contractible summand along the common vertex
preserves the homotopy type. This tests contractibility of several links by a single complex.
-/

@[expose] public section

open TopComb TopComb.Nerve PreAbstractSimplicialComplex

namespace NeuralCodes

variable {M N : _root_.PreAbstractSimplicialComplex ℕ}

/-- Collapse the second summand to the common vertex to retract onto the first summand. -/
private theorem isContractible_left_of_sup (h : M ⊓ N = point 0)
    (hc : IsContractible (M ⊔ N)) : IsContractible M := by
  classical
  let T : AbstractSimplicialComplex ℕ := ⊤
  have hv : T.vertex 0 ∈ poly T M := by
    have hm : point 0 ≤ M := h ▸ inf_le_left
    exact hm (mem_point.mpr (AbstractSimplicialComplex.support_vertex T 0))
  let r : T.Realization → T.Realization := fun x => if x ∈ poly T M then x else T.vertex 0
  have hleft : Set.EqOn r id (poly T M) := fun _ hx => ite_eq_left hx
  have hright : Set.EqOn r (fun _ => T.vertex 0) (poly T N) := by
    intro x hx
    by_cases hm : x ∈ poly T M
    · have hp : x ∈ poly T (M ⊓ N) := ⟨hm, hx⟩
      rw [h] at hp
      exact (hleft hm).trans
        (AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq T x (mem_point.mp hp))
    · exact ite_eq_right hm
  have hcont : ContinuousOn r (poly T (M ⊔ N)) := by
    rw [poly_sup]
    exact (continuousOn_id.congr hleft).union_of_isClosed (continuousOn_const.congr hright)
      (isClosed_poly_top M) (isClosed_poly_top N)
  have hmem : ∀ x, r x ∈ poly T M := by
    intro x
    unfold r
    split
    · assumption
    · exact hv
  let ρ : C(Poly (M ⊔ N), Poly M) :=
    ⟨fun x => ⟨r x, hmem x⟩, hcont.domRestrict.subtype_mk _⟩
  let ι : C(Poly M, Poly (M ⊔ N)) := polyInclusion le_sup_left
  have hρι : ρ.comp ι = ContinuousMap.id _ :=
    ContinuousMap.ext fun x => Subtype.ext (hleft x.property)
  have hnull := (((contractible_iff_id_nullhomotopic _).mp hc).comp_left ι).comp_right ρ
  rw [ContinuousMap.id_comp, hρι] at hnull
  exact (contractible_iff_id_nullhomotopic _).mpr hnull

/-- A union along the vertex `0` is contractible exactly when both summands are contractible. -/
theorem isContractible_sup_iff (h : M ⊓ N = point 0) :
    IsContractible (M ⊔ N) ↔ IsContractible M ∧ IsContractible N := by
  constructor
  · intro hc
    exact ⟨isContractible_left_of_sup h hc, isContractible_left_of_sup
      ((inf_comm N M).trans h) (by rwa [sup_comm])⟩
  · rintro ⟨hm, hn⟩
    have : ContractibleSpace (Poly N) := hn
    have : ContractibleSpace (Poly (M ⊓ N)) := by
      rw [h]
      apply contractibleSpace_poly_top_of_isCone (v := 0)
      refine ⟨mem_point.mpr rfl, ?_⟩
      intro σ hσ
      rw [mem_point.mp hσ, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
      exact mem_point.mpr rfl
    obtain ⟨e, -⟩ := exists_homotopyEquiv_inclusion_sup M N
    exact e.contractibleSpace_iff.mp hm

end NeuralCodes
