module

public import TopComb.Simplicial.CategoricalProduct

/-!
# The coproduct of abstract simplicial complexes

The coproduct of two abstract simplicial complexes in the category `SimplicialComplexCat` is their
disjoint union: the complex on the disjoint union of the vertex sets whose faces are the images of
the faces of the two complexes.

## Main declarations

* `TopComb.simplicialSum`: the disjoint union of two abstract simplicial complexes;
* `TopComb.SimplicialComplexCat.isColimitSum`: it is the coproduct in the category of abstract
  simplicial complexes.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Example 4.19, p. 65.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace TopComb

variable {V W : Type*}

/-- The disjoint union of two abstract simplicial complexes: the vertices are the elements of the
disjoint union of the vertex sets, and the faces are the images of the faces of the two
complexes. -/
def simplicialSum (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W) :
    AbstractSimplicialComplex (V ⊕ W) where
  faces := {σ | (∃ τ ∈ K, σ = τ.map .inl) ∨ ∃ τ ∈ L, σ = τ.map .inr}
  isRelLowerSet_faces := by
    rintro σ (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
    · refine ⟨(K.isRelLowerSet_faces hτ).1.map, fun ρ hρ hne => Or.inl ?_⟩
      obtain ⟨ρ', hρ', rfl⟩ := Finset.subset_map_iff.1 hρ
      exact ⟨ρ', (K.isRelLowerSet_faces hτ).2 hρ' (Finset.map_nonempty.1 hne), rfl⟩
    · refine ⟨(L.isRelLowerSet_faces hτ).1.map, fun ρ hρ hne => Or.inr ?_⟩
      obtain ⟨ρ', hρ', rfl⟩ := Finset.subset_map_iff.1 hρ
      exact ⟨ρ', (L.isRelLowerSet_faces hτ).2 hρ' (Finset.map_nonempty.1 hne), rfl⟩
  singleton_mem := by
    rintro (v | w)
    · exact Or.inl ⟨{v}, K.singleton_mem v, rfl⟩
    · exact Or.inr ⟨{w}, L.singleton_mem w, rfl⟩

/-- The faces of the disjoint union are the images of the faces of the two complexes. -/
theorem mem_simplicialSum {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {σ : Finset (V ⊕ W)} :
    σ ∈ simplicialSum K L ↔ (∃ τ ∈ K, σ = τ.map .inl) ∨ ∃ τ ∈ L, σ = τ.map .inr := Iff.rfl

namespace SimplicialComplexCat

variable (X Y : SimplicialComplexCat.{u})

open Classical in
/-- The disjoint union of two complexes, with its inclusions. -/
noncomputable def sumCofan : BinaryCofan X Y :=
  BinaryCofan.mk (P := of (X.carrier ⊕ Y.carrier) (simplicialSum X.complex Y.complex))
    (ofMap Sum.inl fun σ h => Or.inl ⟨σ, h, (Finset.map_eq_image .inl σ).symm⟩)
    (ofMap Sum.inr fun σ h => Or.inr ⟨σ, h, (Finset.map_eq_image .inr σ).symm⟩)

/-- **The disjoint union of two simplicial complexes is their coproduct in the category of abstract
simplicial complexes.** -/
noncomputable def isColimitSum : IsColimit (sumCofan X Y) := by
  classical
  refine BinaryCofan.isColimitMk (fun s => ofMap (Sum.elim (vertexMap s.inl) (vertexMap s.inr))
    fun σ hσ => ?_) (fun _ => rfl) (fun _ => rfl) fun s m h₁ h₂ => hom_ext fun v => ?_
  · rcases hσ with ⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩
    · rw [Finset.map_eq_image, Finset.image_image]
      exact image_mem s.inl hτ
    · rw [Finset.map_eq_image, Finset.image_image]
      exact image_mem s.inr hτ
  · cases v with
    | inl v => exact congrFun (congrArg vertexMap h₁) v
    | inr v => exact congrFun (congrArg vertexMap h₂) v

end SimplicialComplexCat

end TopComb
