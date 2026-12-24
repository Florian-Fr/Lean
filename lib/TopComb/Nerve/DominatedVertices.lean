module

public import TopComb.Nerve.Gluing

/-!
# Removing dominated vertices one after the other

A vertex `v` of a simplicial complex `P` is dominated by the vertex `w ≠ v` if every face of `P`
that contains `v` stays a face after adding `w`. The removal of a dominated vertex does not change
the homotopy type. `TopComb.Nerve.avoiding P D` is the complex of the faces of `P` without vertices
in the set `D`. If `v` is dominated by `w` in `avoiding P D` and `avoiding P (insert v D)` is
contractible, then `avoiding P D` is contractible
(`TopComb.Nerve.contractibleSpace_avoiding_of_dominated`). This reduces the proof that a finite
complex is contractible to conditions on its faces.
-/

@[expose] public section

namespace TopComb.Nerve

open PreAbstractSimplicialComplex TauCeti.SetLike

variable {ι : Type*} [DecidableEq ι]

/-- The complex of the faces of `P` that have no vertex in `D`. -/
def avoiding (P : PreAbstractSimplicialComplex ι) (D : Finset ι) :
    PreAbstractSimplicialComplex ι where
  faces := {σ | σ ∈ P ∧ Disjoint σ D}
  isRelLowerSet_faces _ hσ := ⟨(P.isRelLowerSet_faces hσ.1).1, fun _ hτ hne =>
    ⟨(P.isRelLowerSet_faces hσ.1).2 hτ hne, Finset.disjoint_of_subset_left hτ hσ.2⟩⟩

omit [DecidableEq ι] in
theorem mem_avoiding {P : PreAbstractSimplicialComplex ι} {D σ : Finset ι} :
    σ ∈ avoiding P D ↔ σ ∈ P ∧ Disjoint σ D := Iff.rfl

omit [DecidableEq ι] in
theorem avoiding_empty (P : PreAbstractSimplicialComplex ι) : avoiding P ∅ = P :=
  SetLike.ext fun _ => and_iff_left (Finset.disjoint_empty_right _)

theorem deletion_avoiding (P : PreAbstractSimplicialComplex ι) (D : Finset ι) (v : ι) :
    deletion (avoiding P D) {v} = avoiding P (insert v D) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_deletion, mem_avoiding, mem_avoiding, Finset.disjoint_insert_right,
    Finset.singleton_subset_iff]
  tauto

/-- **Removing a dominated vertex.** Let `v` be dominated by `w` in the complex of the faces of `P`
without vertices in `D`. If this complex is contractible after the removal of `v`, it is
contractible. -/
theorem contractibleSpace_avoiding_of_dominated {P : PreAbstractSimplicialComplex ι} {D : Finset ι}
    {v w : ι} (hwv : w ≠ v) (hw : w ∉ D)
    (hdom : ∀ σ ∈ P, Disjoint σ D → v ∈ σ → insert w σ ∈ P)
    (h : ContractibleSpace (Poly (avoiding P (insert v D)))) :
    ContractibleSpace (Poly (avoiding P D)) := by
  rw [← deletion_avoiding] at h
  have := h
  exact contractibleSpace_of_deletion_dominated hwv fun σ hσ hv =>
    ⟨hdom σ hσ.1 hσ.2 hv, Finset.disjoint_insert_left.mpr ⟨hw, hσ.2⟩⟩

/-- The complex of the faces of `P` without vertices in `D` is contractible if all of them stay
faces of `P` after adding a vertex `w ∉ D` of `P`. -/
theorem contractibleSpace_avoiding_of_cone {P : PreAbstractSimplicialComplex ι} {D : Finset ι}
    {w : ι} (hw : w ∉ D) (hwP : {w} ∈ P) (h : ∀ σ ∈ P, Disjoint σ D → insert w σ ∈ P) :
    ContractibleSpace (Poly (avoiding P D)) :=
  contractibleSpace_poly_top_of_isCone (v := w) ⟨⟨hwP, Finset.disjoint_singleton_left.mpr hw⟩,
    fun σ hσ => ⟨h σ hσ.1 hσ.2, Finset.disjoint_insert_left.mpr ⟨hw, hσ.2⟩⟩⟩

end TopComb.Nerve
