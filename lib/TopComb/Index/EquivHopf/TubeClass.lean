module

public import TopComb.Index.EquivHopf.LocalProduct
public import TauCeti.AlgebraicTopology.Cohomology.Excision

/-!
# Extension of a normal class from an open product tube

Excision identifies cohomology relative to the complement of a closed zero
section in the ambient space with the corresponding group in the tube.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set Module TauCeti Topology
open CartesianMonoidalCategory

namespace TopComb.EquivHopf

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {M N F : Type} [TopologicalSpace M] [TopologicalSpace N] [NormedAddCommGroup F]
  {j : C(F × N, M)} (hj : IsOpenEmbedding j)

/-- The image of the zero section of the tube. -/
def tubeCore (j : C(F × N, M)) : Set M := range fun x => j (0, x)

include hj in
/-- The punctured normal directions map off the core. -/
theorem mapsTo_tubeCore_compl :
    MapsTo j ((fst (TopCat.of F) (TopCat.of N)) ⁻¹' {0}ᶜ) (tubeCore j)ᶜ := by
  rintro x hx ⟨y, hy⟩
  exact hx (congrArg Prod.fst (hj.injective hy).symm)

variable (h : IsClosed (tubeCore j)) (p : ℕ)

/-- Excision identifies the two relative cohomology groups. -/
def tubeCoreIso :
    (ofSubset (X := TopCat.of M) (tubeCore j)ᶜ).singularCohomology intCoeff ℤ intCoeff p ≅
      (ofSubset ((fst (TopCat.of F) (TopCat.of N)) ⁻¹' {0}ᶜ)).singularCohomology
        intCoeff ℤ intCoeff p := by
  let f := ofSubsetMap (TopCat.ofHom j) (mapsTo_tubeCore_compl hj)
  have hi : IsIso (TopPair.singularCohomologyMap (R := intCoeff) (M := intCoeff) (k := ℤ) f p) := by
    have hf : TopPair.Hom.fst f = TopCat.ofHom j := ofSubsetMap_fst _ _
    refine TopPair.isIso_singularCohomologyMap_of_open_cover f (by rw [hf]; exact hj.isEmbedding) ?_
      ![(tubeCore j)ᶜ, range j] ?_ ?_ ?_ p
    · rintro x ⟨z, hz⟩
      rw [hf] at hz
      have hx : x.1 ≠ 0 := by
        intro e
        have ex : (0, x.2) = x := Prod.ext e.symm rfl
        exact z.property ⟨x.2, (congrArg j ex).trans hz.symm⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · intro i
      fin_cases i
      exacts [h.isOpen_compl, hj.isOpen_range]
    · refine eq_univ_of_forall fun x => ?_
      by_cases hx : x ∈ tubeCore j
      · obtain ⟨y, rfl⟩ := hx
        exact mem_iUnion.mpr ⟨1, (show j (0, y) ∈ range j from ⟨(0, y), rfl⟩)⟩
      exact mem_iUnion.mpr ⟨0, hx⟩
    · intro i
      fin_cases i
      · exact Or.inl fun x hx => ⟨⟨x, hx⟩, rfl⟩
      rw [hf]
      exact Or.inr Subset.rfl
  exact @asIso _ _ _ _ _ hi

variable {p}

/-- Extend the normal pullback uniquely to an ambient class supported on the core. -/
def tubeClass (a : PointClass (0 : F) p) :
    (ofSubset (X := TopCat.of M) (tubeCore j)ᶜ).singularCohomology intCoeff ℤ intCoeff p :=
  (tubeCoreIso hj h p).inv (TopPair.singularCohomologyMap
    (ofSubsetMap (fst (TopCat.of F) (TopCat.of N)) (mapsTo_preimage _ {0}ᶜ)) p a)

/-- Restriction of the extended class to the tube. -/
theorem tubeClass_restrict (a : PointClass (0 : F) p) :
    TopPair.singularCohomologyMap (ofSubsetMap (TopCat.ofHom j) (mapsTo_tubeCore_compl hj)) p
      (tubeClass hj h a) =
    TopPair.singularCohomologyMap
      (ofSubsetMap (fst (TopCat.of F) (TopCat.of N)) (mapsTo_preimage _ {0}ᶜ)) p a :=
  ConcreteCategory.congr_hom (tubeCoreIso hj h p).inv_hom_id _

end TopComb.EquivHopf
