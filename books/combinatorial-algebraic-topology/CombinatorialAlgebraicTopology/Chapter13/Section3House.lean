module

public import CombinatorialAlgebraicTopology.Chapter13.Section3
public import TopComb.Evasive.Subdivision

/-!
# Chapter 13, Section 3: the house with two rooms

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.3.1, pp. 238–239: a complex that is
NE-equivalent to a point but not nonevasive.

The house with two rooms is triangulated in two ways: by the complex `TauCeti.bingsHouse` with
eleven vertices, and by its barycentric subdivision. In both triangulations every edge is in at
least two triangles. The vertices of `houseSubdivision` are the faces of `TauCeti.bingsHouse`; the
ambient set of vertices is the set of all finite subsets of the eleven vertices.
-/

@[expose] public section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TauCeti.PreAbstractSimplicialComplex TauCeti TopComb TopComb.Nerve

namespace CombinatorialAlgebraicTopology

/-- The house with two rooms (Figure 13.5, p. 239), triangulated by the barycentric subdivision of
the complex `TauCeti.bingsHouse`. -/
noncomputable def houseSubdivision : PreAbstractSimplicialComplex (Finset (Fin 11)) :=
  (barycentricSubdivision bingsHouse.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex
    |>.map Subtype.val

private theorem mem_bingsHouse_triangle : ({0, 1, 3} : Finset (Fin 11)) ∈ bingsHouse :=
  mem_bingsHouse_of_mem_bingsHouseTriangles (by rw [bingsHouseTriangles_def]; decide)

/-- **The house with two rooms** (pp. 238–239), for the triangulation with eleven vertices: it is
contractible, but not collapsible, and therefore evasive. -/
theorem section_13_3_1_house :
    ContractibleSpace (Realization bingsHouse) ∧
      ¬ Collapsible bingsHouse.toPreAbstractSimplicialComplex ∧
      IsEvasive bingsHouse.toPreAbstractSimplicialComplex :=
  ⟨contractibleSpace_realization_bingsHouse, not_collapsible_bingsHouse, finite_faces_bingsHouse,
    fun h => (h ▸ mem_bingsHouse_triangle :
      ({0, 1, 3} : Finset (Fin 11)) ∈ (⊥ : PreAbstractSimplicialComplex (Fin 11))).elim,
    fun h => not_collapsible_bingsHouse h.collapsible⟩

/-- **The house with two rooms** (pp. 238–239), for the barycentric subdivision: it is not
collapsible, and therefore evasive. The realization is homeomorphic to that of the triangulation
with eleven vertices. -/
theorem section_13_3_1_house_subdivision :
    ¬ Collapsible houseSubdivision ∧ IsEvasive houseSubdivision ∧
      Nonempty (Realization (barycentricSubdivision bingsHouse.toPreAbstractSimplicialComplex) ≃ₜ
        Realization bingsHouse) := by
  have hmem := mem_bingsHouse_triangle
  have h : ¬ Collapsible houseSubdivision := by
    rw [houseSubdivision, Collapsible.map_iff_of_injective _ Subtype.val_injective]
    exact not_collapsible_barycentricSubdivision not_isFreePair_bingsHouse hmem (by decide)
  refine ⟨h, ⟨finite_faces_map (Set.toFinite _) _, fun hbot => ?_, fun h' => h h'.collapsible⟩, ?_⟩
  · have hv : ({(⟨{0, 1, 3}, hmem⟩ : TauCeti.SetLike.Face _)} : Finset _) ∈
        (barycentricSubdivision
          bingsHouse.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex :=
      mem_barycentricSubdivision_iff'.2 ⟨Finset.singleton_nonempty _, fun x hx y hy =>
        Or.inl (Finset.mem_singleton.1 hx ▸ Finset.mem_singleton.1 hy ▸ le_rfl)⟩
    have h' : Finset.image Subtype.val _ ∈ houseSubdivision := mem_map_iff.2 ⟨_, hv, rfl⟩
    rw [hbot] at h'
    exact h'.elim
  · exact ⟨barycentricSubdivisionRealizationHomeomorph bingsHouse⟩

/-- **The house with two rooms** (p. 239), the reduction: there is a nonevasive complex `C` that
NE-reduces to the house. The complex `C` is the barycentric subdivision of a three-dimensional
complex with eleven vertices. The book describes `C` as a triangulated filled cylinder; that the
realization of `C` is a ball is not part of this statement. -/
theorem section_13_3_1_house_neReducesTo :
    ∃ C : PreAbstractSimplicialComplex (Finset (Fin 11)), C.faces.Finite ∧ IsNonevasive C ∧
      NEReducesTo C houseSubdivision := by
  obtain ⟨K, hK, h⟩ := exists_collapsible_collapsesTo_bingsHouse
  refine ⟨(barycentricSubdivision K).toPreAbstractSimplicialComplex.map Subtype.val,
    finite_faces_map (Set.toFinite _) _,
    (isNonevasive_barycentricSubdivision hK).map Subtype.val_injective, ?_⟩
  rw [houseSubdivision, ← subdivisionSubcomplex_self, ← subdivisionSubcomplex_self,
    map_subdivisionSubcomplex_eq_fullSub le_rfl, map_subdivisionSubcomplex_eq_fullSub le_rfl]
  exact neReducesTo_fullSub_faces h

/-- **The answer to the question on p. 238**: a complex that is NE-equivalent to a point need not be
nonevasive. The example is the house with two rooms. -/
theorem section_13_3_1_house_neEquivalent :
    (∃ v, NEEquivalent houseSubdivision (point v)) ∧ ¬ IsNonevasive houseSubdivision := by
  obtain ⟨C, -, hC, h⟩ := section_13_3_1_house_neReducesTo
  obtain ⟨v, hv⟩ := hC.exists_neEquivalent_point
  exact ⟨⟨v, (NEEquivalent.of_neReducesTo h).symm.trans hv⟩,
    fun h => section_13_3_1_house_subdivision.1 h.collapsible⟩

end CombinatorialAlgebraicTopology
