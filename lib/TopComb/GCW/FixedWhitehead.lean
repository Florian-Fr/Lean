module

public import TopComb.GCW.WhiteheadSets

/-!
# Equivariant Whitehead with weak equivalences on fixed spaces

For T. Matumoto, *On G-CW complexes and a theorem of J. H. C. Whitehead*.
Test path components and homotopy groups at every base point using the weak
equivalence predicate. No uniform dimension bound on the cells is required.
-/

@[expose] public section

namespace TopComb

open Set

variable {G X Y Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction G Y] [MulAction G Z]
  [ContinuousSMul G X] [ContinuousSMul G Y] [ContinuousSMul G Z]
  (f : GMap G Y Z)
  (hf : ∀ H : Subgroup G, IsClosed (H : Set G) →
    (fixedSetMap f.1 f.2 H).IsWeakHomotopyEquivalence)

include hf

/-- A fixed-space weak equivalence induces a bijection on equivariant
homotopy classes out of every equivariant CW complex. -/
theorem RelGCWComplex.bijective_mapRight_of_weak (K : GCWComplex G (univ : Set X)) :
    Function.Bijective (GHomotopySet.mapRight (X := X) f) := by
  exact K.bijective_mapRight (ν := fun _ => ⊤) (fun _ _ _ _ => ENat.natCast_lt_top _) f
    (fun H hc m _ => (hf H hc).isNConnected m)

/-- Matumoto's Whitehead criterion. Weak equivalences on all closed-subgroup
fixed spaces give an equivariant homotopy inverse and both homotopies. -/
theorem RelGCWComplex.exists_gHomotopyEquiv_of_weak
    (KY : GCWComplex G (univ : Set Y)) (KZ : GCWComplex G (univ : Set Z)) :
    ∃ g : GMap G Z Y, IsGHomotopic G (g.1.comp f.1) (ContinuousMap.id Y) ∧
      IsGHomotopic G (f.1.comp g.1) (ContinuousMap.id Z) := by
  obtain ⟨q, hq⟩ := (KZ.bijective_mapRight_of_weak f hf).surjective
    (Quotient.mk _ (GMap.id : GMap G Z Z))
  obtain ⟨g, rfl⟩ := Quotient.exists_rep q
  have hfg : IsGHomotopic G (f.1.comp g.1) (ContinuousMap.id Z) := Quotient.exact hq
  have he : (Quotient.mk _ (g.comp f) : GHomotopySet G Y Y) =
      Quotient.mk _ (GMap.id : GMap G Y Y) :=
    (KY.bijective_mapRight_of_weak f hf).injective (Quotient.sound (hfg.comp_right f))
  exact ⟨g, Quotient.exact he, hfg⟩

end TopComb
