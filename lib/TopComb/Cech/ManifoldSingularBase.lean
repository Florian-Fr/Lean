module

public import TopComb.Cech.SingularComparisonIso
public import TopComb.Cech.SingularComparisonNaturality

@[expose] public section

/-!
# Čech and singular cohomology: retracts and homeomorphisms

The comparison map `Ȟⁿ(X; M) → Hⁿ(X; M)` from Čech to singular cohomology
(`Cech.cechToSingular`) is natural (`Cech.cohomologyMap_comp_cechToSingular`). So if `X` is a
retract of a space `Y` for which the comparison map is an isomorphism, it is an isomorphism for `X`
(`Cech.isIso_cechToSingular_of_comp_eq_id`): the composite of `r^*`, the inverse of the comparison
map of `Y` and `i^*` is an inverse. In particular the property is invariant under homeomorphisms
(`Cech.isIso_cechToSingular_of_homeomorph`), and it holds for retracts of open subsets of real
normed spaces (`Cech.isIso_cechToSingular_of_retract_isOpen`).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace

namespace TopComb.Cech

variable (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

/-- The map `f^* : Ȟⁿ(Y; M) → Ȟⁿ(X; M)` of a map of spaces `f : X → Y`. -/
abbrev cechMap {X Y : TopCat.{0}} (f : X ⟶ Y) :
    cohomology PUnit.{1} Y ∅ M n ⟶ cohomology PUnit.{1} X ∅ M n :=
  cohomologyMap (G := PUnit.{1}) .rel M n f.hom.continuous (fun _ _ => rfl)
    (Set.empty_subset (f ⁻¹' ∅))

/-- The map `f^* : Hⁿ(Y; M) → Hⁿ(X; M)` of a map of spaces `f : X → Y` in singular cohomology. -/
abbrev singularMap {X Y : TopCat.{0}} (f : X ⟶ Y) :
    singularCohomologyOf Y R M n ⟶ singularCohomologyOf X R M n :=
  Smith.cohomologyMap (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
    (ModuleCat.of R R)).map f) M n

/-- **The Čech map of a composite** is the composite of the Čech maps. -/
theorem cechMap_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    cechMap R M n (f ≫ g) = cechMap R M n g ≫ cechMap R M n f :=
  cohomologyMap_comp (G := PUnit.{1}) f.hom.continuous (fun _ _ => rfl) g.hom.continuous
    (fun _ _ => rfl) (f ≫ g).hom.continuous (fun _ _ => rfl) (Set.empty_subset _)
    (Set.empty_subset _) (Set.empty_subset _)

/-- **The Čech map of the identity** is the identity. -/
theorem cechMap_id (X : TopCat.{0}) : cechMap R M n (𝟙 X) = 𝟙 _ :=
  cohomologyMap_id (G := PUnit.{1}) _ _ _

/-- **The singular map of a composite** is the composite of the singular maps. -/
theorem singularMap_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    singularMap R M n (f ≫ g) = singularMap R M n g ≫ singularMap R M n f := by
  rw [singularMap, CategoryTheory.Functor.map_comp, Smith.cohomologyMap_comp]

/-- **The singular map of the identity** is the identity. -/
theorem singularMap_id (X : TopCat.{0}) : singularMap R M n (𝟙 X) = 𝟙 _ := by
  rw [singularMap, CategoryTheory.Functor.map_id, Smith.cohomologyMap_id]

/-- **Naturality of the comparison map**, in terms of `Cech.cechMap` and `Cech.singularMap`. -/
@[reassoc]
theorem cechMap_comp_cechToSingular {X Y : TopCat.{0}} (f : X ⟶ Y) :
    cechMap R M n f ≫ cechToSingular X R M n = cechToSingular Y R M n ≫ singularMap R M n f :=
  cohomologyMap_comp_cechToSingular f R M n

/-- **Retracts**: if `i : X → Y` and `r : Y → X` satisfy `r ∘ i = id` and the comparison map
`Ȟⁿ(Y; M) → Hⁿ(Y; M)` is an isomorphism, then so is `Ȟⁿ(X; M) → Hⁿ(X; M)`. -/
theorem isIso_cechToSingular_of_comp_eq_id {X Y : TopCat.{0}} (i : X ⟶ Y) (r : Y ⟶ X)
    (h : i ≫ r = 𝟙 X) [IsIso (cechToSingular Y R M n)] : IsIso (cechToSingular X R M n) := by
  have ha : cechMap R M n r ≫ cechMap R M n i = 𝟙 _ := by
    rw [← cechMap_comp, h, cechMap_id]
  have hs : singularMap R M n r ≫ singularMap R M n i = 𝟙 _ := by
    rw [← singularMap_comp, h, singularMap_id]
  refine ⟨⟨singularMap R M n r ≫ inv (cechToSingular Y R M n) ≫ cechMap R M n i, ?_, ?_⟩⟩
  · rw [← cechMap_comp_cechToSingular_assoc, IsIso.hom_inv_id_assoc, ha]
  · rw [Category.assoc, Category.assoc, cechMap_comp_cechToSingular, IsIso.inv_hom_id_assoc, hs]

/-- **Homeomorphic spaces**: the comparison map is an isomorphism for `X` if it is one for a
space `Y` homeomorphic to `X`. -/
theorem isIso_cechToSingular_of_homeomorph {X Y : TopCat.{0}} (e : X ≃ₜ Y)
    [IsIso (cechToSingular Y R M n)] : IsIso (cechToSingular X R M n) :=
  isIso_cechToSingular_of_comp_eq_id R M n (TopCat.ofHom ⟨e, e.continuous⟩)
    (TopCat.ofHom ⟨e.symm, e.symm.continuous⟩) (by ext x; exact e.symm_apply_apply x)

/-- **Retracts of open subsets of real normed spaces**: if `X` is a retract of an open subset `W`
of a real normed space, the comparison map `Ȟⁿ(X; M) → Hⁿ(X; M)` is an isomorphism. -/
theorem isIso_cechToSingular_of_retract_isOpen {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : TopCat.{0}} {W : Set E} (hW : IsOpen W) (i : X ⟶ TopCat.of W)
    (r : TopCat.of W ⟶ X) (h : i ≫ r = 𝟙 X) : IsIso (cechToSingular X R M n) :=
  have := isIso_cechToSingular_of_isOpen R M n hW
  isIso_cechToSingular_of_comp_eq_id R M n i r h

end TopComb.Cech
