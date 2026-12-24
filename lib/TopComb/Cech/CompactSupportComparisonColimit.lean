module

public import TopComb.Cech.CompactSupportComparisonFamily
public import TopComb.Cech.Sequence

@[expose] public section

/-!
# Čech and singular cohomology: the relative comparison map

For a subset `A` of a space `X`, the relative comparison maps of the families of the open
coverings `𝒰` of `X` (`Cech.coveringRelLeg`) form a cocone over the diagram of the cohomology of
the pairs of nerves `(K(𝒰), K(𝒰|A))`, so they induce the relative comparison map
`Ȟⁿ(X, A; M) → Hⁿ(X, A; M)` from Čech to singular cohomology (`Cech.cechToSingularRel`). For the
empty subset, it is the comparison map `Cech.cechToSingular` followed by the inverse of
`Hⁿ(X, ∅; M) ≅ Hⁿ(X; M)` (`Cech.cechToSingularRel_comp_cohomologyMap_pairπ`).

For subsets `B ⊆ A`, the same construction gives the comparison map `Ȟⁿ_X(A, B; M) → Hⁿ(A, B; M)`
(`Cech.cechToSingularIn`), and the comparison maps form a map from the Čech long exact sequence of
the triple `(X, A, B)` to the singular one (`Cech.cohomologyMapOfSubset_comp_cechToSingularRel`,
`Cech.cohomologyToIn_comp_cechToSingularIn`,
`Cech.cohomologyInConnecting_comp_cechToSingularRel`). With `B = ∅` this is the map of the long
exact sequences of the pair `(X, A)`.

The relative cohomology `Ȟⁿ(X, A; M)` is taken relative to the faces of the nerves whose
intersection meets `A`. The comparison map is defined for all subsets; for an open subset it is
not an isomorphism in general (for `X = ℝ` and `A = ℝ ∖ {0}`, every face meets `A`, so
`Ȟ¹(X, A; M) = 0`, while `H¹(X, A; M) ≅ M`).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace AbstractSimplicialComplex

namespace TopComb.Cech

section ToNerve

variable {X : TopCat.{0}} {ι : Type} [LinearOrder ι] {U : ι → Opens X} {𝒰 : Covering X}
  (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

omit [LinearOrder ι] in
/-- A vertex map with `U_i ⊆ g(i)` sends the faces meeting `A` to faces meeting `A`. -/
theorem toNerveMap_mem_subnerve {g : FamilyVertex U → 𝒰.Vertex}
    {hg : ∀ i, (U i.1 : Set X) ⊆ (g i).val} {A : Set X} {t : Finset (FamilyVertex U)}
    (ht : t ∈ familyRelNerve U A) : t.image (toNerveMap g hg) ∈ 𝒰.subnerve .rel A := by
  obtain ⟨hne, x, hx, hxA⟩ := ht
  refine ⟨hne.image _, x, ?_, hxA⟩
  simp only [Set.mem_iInter, Finset.mem_image] at hx ⊢
  rintro _ ⟨i, hi, rfl⟩
  exact hg i (hx i hi)

omit [LinearOrder ι] in
/-- Two vertex maps with `U_i ⊆ g(i)` send the faces meeting `A` to faces meeting `A` jointly. -/
theorem toNerveMap_union_mem_subnerve {g g' : FamilyVertex U → 𝒰.Vertex}
    {hg : ∀ i, (U i.1 : Set X) ⊆ (g i).val} {hg' : ∀ i, (U i.1 : Set X) ⊆ (g' i).val}
    {A : Set X} {t : Finset (FamilyVertex U)} (ht : t ∈ familyRelNerve U A) :
    t.image (toNerveMap g hg) ∪ t.image (toNerveMap g' hg') ∈ 𝒰.subnerve .rel A := by
  obtain ⟨hne, x, hx, hxA⟩ := ht
  refine ⟨(hne.image _).mono Finset.subset_union_left, x, ?_, hxA⟩
  simp only [Set.mem_iInter, Finset.mem_union, Finset.mem_image] at hx ⊢
  rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
  · exact hg i (hx i hi)
  · exact hg' i (hx i hi)

omit [LinearOrder ι] in
/-- Two vertex maps with `U_i ⊆ g(i)` are contiguous. -/
theorem areContiguous_toNerveMap (g g' : FamilyVertex U → 𝒰.Vertex)
    (hg : ∀ i, (U i.1 : Set X) ⊆ (g i).val) (hg' : ∀ i, (U i.1 : Set X) ⊆ (g' i).val) :
    PreAbstractSimplicialComplex.AreContiguous (toNerveMap g hg) (toNerveMap g' hg') := by
  intro t ⟨hne, x, hx⟩
  refine ⟨(hne.image _).mono Finset.subset_union_left, x, ?_⟩
  simp only [Set.mem_iInter, Finset.mem_union, Finset.mem_image] at hx ⊢
  rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
  · exact hg i (hx i hi)
  · exact hg' i (hx i hi)

/-- **Any two vertex maps with `U_i ⊆ g(i)` give the same map in relative cohomology**. -/
theorem cohomologyMap_toNerveMap_rel_eq {A : Set X} (g g' : FamilyVertex U → 𝒰.Vertex)
    (hg : ∀ i, (U i.1 : Set X) ⊆ (g i).val) (hg' : ∀ i, (U i.1 : Set X) ⊆ (g' i).val) :
    Smith.cohomologyMap (Smith.relChainComplexMap R (L := familyRelNerve U A)
        (L' := 𝒰.subnerve .rel A) (toNerveMap g hg) fun _ ht => toNerveMap_mem_subnerve ht) M n =
      Smith.cohomologyMap (Smith.relChainComplexMap R (L := familyRelNerve U A)
        (L' := 𝒰.subnerve .rel A) (toNerveMap g' hg')
          fun _ ht => toNerveMap_mem_subnerve ht) M n :=
  Smith.cohomologyMap_eq_of_areContiguous (f := toNerveMap g' hg') (g := toNerveMap g hg)
    (fun _ ht => toNerveMap_union_mem_subnerve ht) (areContiguous_toNerveMap g' g hg' hg) M n

/-- **The relative comparison map through the nerve of a covering does not change when the
family is enlarged**. -/
theorem toNerveMap_relComparison_eq {A : Set X} {V : ι → Opens X} (hUV : ∀ i, U i ≤ V i)
    (hU : ⋃ i, (U i : Set X) = Set.univ) (hV : ⋃ i, (V i : Set X) = Set.univ)
    (g : FamilyVertex U → 𝒰.Vertex) (hg : ∀ i, (U i.1 : Set X) ⊆ (g i).val)
    (ρ : FamilyVertex V → 𝒰.Vertex) (hρ : ∀ i, (V i.1 : Set X) ⊆ (ρ i).val) :
    Smith.cohomologyMap (Smith.relChainComplexMap R (L := familyRelNerve U A)
        (L' := 𝒰.subnerve .rel A) (toNerveMap g hg) fun _ ht => toNerveMap_mem_subnerve ht) M n ≫
        familyRelComparison U R A M n hU =
      Smith.cohomologyMap (Smith.relChainComplexMap R (L := familyRelNerve V A)
        (L' := 𝒰.subnerve .rel A) (toNerveMap ρ hρ) fun _ ht => toNerveMap_mem_subnerve ht) M n ≫
        familyRelComparison V R A M n hV := by
  have hf : ∀ i, Set.MapsTo (𝟙 X : X ⟶ X) (U i) (V i) := fun i _ hx => hUV i hx
  have hA : Set.MapsTo (𝟙 X : X ⟶ X) A A := fun _ hx => hx
  have nat := familyRelComparison_naturality U V (𝟙 X) hf hA R M n hU hV
  rw [TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id, Category.comp_id] at nat
  rw [← nat, ← Category.assoc, cohomologyMap_relChainComplexMap_comp
    (familyNerveMap U V (𝟙 X) hf) _ (toNerveMap ρ hρ) _
    (toNerveMap (fun i => ρ (familyNerveMap U V (𝟙 X) hf i))
      (fun i => (show (U i.1 : Set X) ⊆ V i.1 from hUV i.1).trans
        (hρ (familyNerveMap U V (𝟙 X) hf i))))
    (fun _ ht => toNerveMap_mem_subnerve ht) (fun _ => rfl),
    cohomologyMap_toNerveMap_rel_eq R M n g]

end ToNerve

section Covering

variable {X : TopCat.{0}} (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ) (A : Set X)

/-- **The relative comparison map of a covering** `𝒰`: `Hⁿ(K(𝒰), K(𝒰|A); M) → Hⁿ(X, A; M)`. -/
def coveringRelLeg (𝒰 : Covering X) :
    Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M n ⟶
      (TopPair.ofSubset A).singularCohomology (ModuleCat.of R R) R M n :=
  Smith.cohomologyMap (Smith.relChainComplexMap R (L := familyRelNerve (coveringFamily 𝒰) A)
      (L' := 𝒰.subnerve .rel A)
      (toNerveMap (coveringVertex 𝒰) (coe_coveringFamily_subset_coveringVertex 𝒰))
      fun _ ht => toNerveMap_mem_subnerve ht) M n ≫
    familyRelComparison (coveringFamily 𝒰) R A M n (iUnion_coveringFamily 𝒰)

/-- **The relative comparison maps of the coverings are compatible with refinement
projections**. -/
theorem GCovering.IsProjection.cohomologyMap_comp_coveringRelLeg {𝒰 𝒱 : Covering X}
    {p : 𝒱.Vertex → 𝒰.Vertex} (hp : GCovering.IsProjection 𝒱 𝒰 p) :
    hp.cohomologyMap .rel A M n ≫ coveringRelLeg R M n A 𝒱 = coveringRelLeg R M n A 𝒰 := by
  have hW : ⋃ S, (unionFamily 𝒰 𝒱 S : Set X) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 <|
      let ⟨S, hS⟩ := Set.mem_iUnion.1 ((iUnion_coveringFamily 𝒰).symm ▸ Set.mem_univ x)
      ⟨S, (le_sup_left : coveringFamily 𝒰 S ≤ unionFamily 𝒰 𝒱 S) hS⟩
  have hp' : GCovering.IsProjectionAlong id 𝒱 𝒰 p := GCovering.isProjectionAlong_id_iff.2 hp
  have e : hp.cohomologyMap .rel A M n = Smith.cohomologyMap (Smith.relChainComplexMap R
      (L := 𝒱.subnerve .rel A) (L' := 𝒰.subnerve .rel A) hp'.simplicialMap
      (fun _ hs => by
        rw [GCovering.IsProjectionAlong.coe_simplicialMap]
        exact hp'.image_mem_subnerve subset_rfl hs)) M n := rfl
  rw [e, coveringRelLeg, coveringRelLeg, ← Category.assoc,
    cohomologyMap_relChainComplexMap_comp _ _ _ _
      (toNerveMap (fun i => p (coveringVertex 𝒱 i))
        (fun i => (coe_coveringFamily_subset_coveringVertex 𝒱 i).trans (hp _)))
      (fun _ ht => toNerveMap_mem_subnerve ht) (fun _ => rfl),
    toNerveMap_relComparison_eq R M n (V := unionFamily 𝒰 𝒱) (fun S => le_sup_right) _ hW _ _
      (unionVertex p) (coe_unionFamily_subset_unionVertex hp),
    toNerveMap_relComparison_eq R M n (V := unionFamily 𝒰 𝒱) (fun S => le_sup_left) _ hW _ _
      (unionVertex p) (coe_unionFamily_subset_unionVertex hp)]

variable (X) in
/-- **The cocone of the relative comparison maps of the coverings**. -/
def relComparisonCocone : Cocone (cohomologyDiagram PUnit.{1} X .rel A M n) where
  pt := (TopPair.ofSubset A).singularCohomology (ModuleCat.of R R) R M n
  ι :=
    { app := fun 𝒰 => coveringRelLeg R M n A 𝒰
      naturality := fun _ 𝒱 h =>
        (congrArg (· ≫ coveringRelLeg R M n A 𝒱)
          (cohomologyDiagram_map h (leOfHom h).isProjection_projection)).trans
          (((leOfHom h).isProjection_projection.cohomologyMap_comp_coveringRelLeg R M n A).trans
            (Category.comp_id _).symm) }

variable (X) in
/-- **The relative comparison map from Čech to singular cohomology**:
`Ȟⁿ(X, A; M) → Hⁿ(X, A; M)`, induced by the relative comparison maps
`Hⁿ(K(𝒰), K(𝒰|A); M) → Hⁿ(X, A; M)` of the open coverings `𝒰` of `X`. -/
def cechToSingularRel :
    cohomology PUnit.{1} X A M n ⟶
      (TopPair.ofSubset A).singularCohomology (ModuleCat.of R R) R M n :=
  colimit.desc _ (relComparisonCocone X R M n A)

/-- On the cohomology of the nerve of a covering, the relative comparison map is the relative
comparison map of the covering. -/
@[reassoc (attr := simp)]
theorem toCohomology_cechToSingularRel (𝒰 : Covering X) :
    toCohomology .rel A M n 𝒰 ≫ cechToSingularRel X R M n A = coveringRelLeg R M n A 𝒰 :=
  colimit.ι_desc _ _

end Covering

section ToNerveTriple

variable {X : TopCat.{0}} {ι : Type} [LinearOrder ι] {U : ι → Opens X} {𝒰 : Covering X}
  (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ) {A B : Set X} (hBA : B ⊆ A)

/-- The chain map `C(K(U|A), K(U|B)) → C(K(𝒰|A), K(𝒰|B))` of a vertex map with `U_i ⊆ g(i)`. -/
abbrev toNerveTripleMap (g : FamilyVertex U → 𝒰.Vertex) (hg : ∀ i, (U i.1 : Set X) ⊆ (g i).val) :
    Smith.tripleChainComplex (familyNerve U) R (familyRelNerve_mono U hBA) ⟶
      Smith.tripleChainComplex 𝒰.nerve R (𝒰.subnerve_mono (k := .rel) hBA) :=
  Smith.tripleChainMap R (f := toNerveMap g hg) (fun _ ht => toNerveMap_mem_subnerve ht)
    (fun _ ht => toNerveMap_mem_subnerve ht) (familyRelNerve_mono U hBA)
    (𝒰.subnerve_mono (k := .rel) hBA)

/-- **Any two vertex maps with `U_i ⊆ g(i)` give the same map on the cohomology of the pairs of
nerves**. -/
theorem cohomologyMap_toNerveTripleMap_eq (g g' : FamilyVertex U → 𝒰.Vertex)
    (hg : ∀ i, (U i.1 : Set X) ⊆ (g i).val) (hg' : ∀ i, (U i.1 : Set X) ⊆ (g' i).val) :
    Smith.cohomologyMap (toNerveTripleMap R hBA g hg) M n =
      Smith.cohomologyMap (toNerveTripleMap R hBA g' hg') M n :=
  Smith.tripleCohomologyMap_eq_of_areContiguous (f := toNerveMap g' hg') (g := toNerveMap g hg)
    (familyRelNerve_mono U hBA) (𝒰.subnerve_mono (k := .rel) hBA)
    (fun _ ht => toNerveMap_union_mem_subnerve ht) (fun _ ht => toNerveMap_union_mem_subnerve ht)
    (areContiguous_toNerveMap g' g hg' hg) M n

/-- **The comparison map of pairs of subsets through the nerve of a covering does not change
when the family is enlarged**. -/
theorem toNerveTripleMap_comparison_eq {V : ι → Opens X} (hUV : ∀ i, U i ≤ V i)
    (hU : ⋃ i, (U i : Set X) = Set.univ) (hV : ⋃ i, (V i : Set X) = Set.univ)
    (g : FamilyVertex U → 𝒰.Vertex) (hg : ∀ i, (U i.1 : Set X) ⊆ (g i).val)
    (ρ : FamilyVertex V → 𝒰.Vertex) (hρ : ∀ i, (V i.1 : Set X) ⊆ (ρ i).val) :
    Smith.cohomologyMap (toNerveTripleMap R hBA g hg) M n ≫
        familyTripleComparison U R hBA M n hU =
      Smith.cohomologyMap (toNerveTripleMap R hBA ρ hρ) M n ≫
        familyTripleComparison V R hBA M n hV := by
  have hf : ∀ i, Set.MapsTo (𝟙 X : X ⟶ X) (U i) (V i) := fun i _ hx => hUV i hx
  rw [← familyTripleComparison_naturality U V hUV hBA R M n hU hV, ← Category.assoc,
    ← Smith.cohomologyMap_comp, Smith.tripleChainMap_comp_eq R _ _ _
      (familyNerveMap U V (𝟙 X) hf) _ _ (toNerveMap ρ hρ) _ _
      (toNerveMap (fun i => ρ (familyNerveMap U V (𝟙 X) hf i))
        (fun i => (show (U i.1 : Set X) ⊆ V i.1 from hUV i.1).trans
          (hρ (familyNerveMap U V (𝟙 X) hf i))))
      (fun _ ht => toNerveMap_mem_subnerve ht) (fun _ ht => toNerveMap_mem_subnerve ht)
      (fun _ => rfl),
    cohomologyMap_toNerveTripleMap_eq R M n hBA g]

end ToNerveTriple

section CoveringTriple

variable {X : TopCat.{0}} (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ) {A B : Set X}
  (hBA : B ⊆ A)

/-- **The comparison map of a covering for a pair of subsets** `B ⊆ A`:
`Hⁿ(K(𝒰|A), K(𝒰|B); M) → Hⁿ(A, B; M)`. -/
def coveringTripleLeg (𝒰 : Covering X) :
    𝒰.tripleCohomology .rel hBA M n ⟶
      (TauCeti.TopTriple.innerPair.obj (TauCeti.TopTriple.ofSubset hBA)).singularCohomology
        (ModuleCat.of R R) R M n :=
  Smith.cohomologyMap (toNerveTripleMap R hBA (coveringVertex 𝒰)
      (coe_coveringFamily_subset_coveringVertex 𝒰)) M n ≫
    familyTripleComparison (coveringFamily 𝒰) R hBA M n (iUnion_coveringFamily 𝒰)

/-- **The comparison maps of the coverings for a pair of subsets are compatible with refinement
projections**. -/
theorem GCovering.IsProjection.tripleCohomologyMap_comp_coveringTripleLeg {𝒰 𝒱 : Covering X}
    {p : 𝒱.Vertex → 𝒰.Vertex} (hp : GCovering.IsProjection 𝒱 𝒰 p) :
    hp.tripleCohomologyMap .rel hBA M n ≫ coveringTripleLeg R M n hBA 𝒱 =
      coveringTripleLeg R M n hBA 𝒰 := by
  have hW : ⋃ S, (unionFamily 𝒰 𝒱 S : Set X) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 <|
      let ⟨S, hS⟩ := Set.mem_iUnion.1 ((iUnion_coveringFamily 𝒰).symm ▸ Set.mem_univ x)
      ⟨S, (le_sup_left : coveringFamily 𝒰 S ≤ unionFamily 𝒰 𝒱 S) hS⟩
  have hp' : GCovering.IsProjectionAlong id 𝒱 𝒰 p := GCovering.isProjectionAlong_id_iff.2 hp
  have e : hp.tripleCohomologyMap .rel hBA M n = Smith.cohomologyMap (Smith.tripleChainMap R
      (f := hp'.simplicialMap)
      (fun _ hs => by
        rw [GCovering.IsProjectionAlong.coe_simplicialMap]
        exact hp'.image_mem_subnerve subset_rfl hs)
      (fun _ hs => by
        rw [GCovering.IsProjectionAlong.coe_simplicialMap]
        exact hp'.image_mem_subnerve subset_rfl hs)
      (𝒱.subnerve_mono (k := .rel) hBA) (𝒰.subnerve_mono (k := .rel) hBA)) M n := rfl
  rw [e, coveringTripleLeg, coveringTripleLeg, ← Category.assoc, ← Smith.cohomologyMap_comp,
    Smith.tripleChainMap_comp_eq R _ _ _ _ _ _ _ _ _
      (toNerveMap (fun i => p (coveringVertex 𝒱 i))
        (fun i => (coe_coveringFamily_subset_coveringVertex 𝒱 i).trans (hp _)))
      (fun _ ht => toNerveMap_mem_subnerve ht) (fun _ ht => toNerveMap_mem_subnerve ht)
      (fun _ => rfl),
    toNerveTripleMap_comparison_eq R M n hBA (V := unionFamily 𝒰 𝒱) (fun S => le_sup_right) _ hW
      _ _ (unionVertex p) (coe_unionFamily_subset_unionVertex hp),
    toNerveTripleMap_comparison_eq R M n hBA (V := unionFamily 𝒰 𝒱) (fun S => le_sup_left) _ hW
      _ _ (unionVertex p) (coe_unionFamily_subset_unionVertex hp)]

variable (X) in
/-- **The cocone of the comparison maps of the coverings for a pair of subsets**. -/
def tripleComparisonCocone : Cocone (cohomologyInDiagram PUnit.{1} X .rel hBA M n) where
  pt := (TauCeti.TopTriple.innerPair.obj (TauCeti.TopTriple.ofSubset hBA)).singularCohomology
    (ModuleCat.of R R) R M n
  ι :=
    { app := fun 𝒰 => coveringTripleLeg R M n hBA 𝒰
      naturality := fun _ 𝒱 h =>
        (congrArg (· ≫ coveringTripleLeg R M n hBA 𝒱)
          (cohomologyInDiagram_map h (leOfHom h).isProjection_projection)).trans
          (((leOfHom h).isProjection_projection.tripleCohomologyMap_comp_coveringTripleLeg
            R M n hBA).trans (Category.comp_id _).symm) }

variable (X) in
/-- **The comparison map from Čech to singular cohomology for a pair of subsets** `B ⊆ A ⊆ X`:
`Ȟⁿ_X(A, B; M) → Hⁿ(A, B; M)`. -/
def cechToSingularIn :
    cohomologyIn PUnit.{1} X hBA M n ⟶
      (TauCeti.TopTriple.innerPair.obj (TauCeti.TopTriple.ofSubset hBA)).singularCohomology
        (ModuleCat.of R R) R M n :=
  colimit.desc _ (tripleComparisonCocone X R M n hBA)

/-- On the cohomology of the pair of nerves of a covering, the comparison map is the comparison map
of the covering. -/
@[reassoc (attr := simp)]
theorem toCohomologyIn_cechToSingularIn (𝒰 : Covering X) :
    toCohomologyIn .rel hBA M n 𝒰 ≫ cechToSingularIn X R M n hBA =
      coveringTripleLeg R M n hBA 𝒰 :=
  colimit.ι_desc _ _

end CoveringTriple

section Ladder

variable {X : TopCat.{0}} (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ) {A B : Set X}
  (hBA : B ⊆ A)

/-- **The comparison maps commute with the maps `Ȟⁿ(X, A) → Ȟⁿ(X, B)` and
`Hⁿ(X, A) → Hⁿ(X, B)`**. -/
theorem cohomologyMapOfSubset_comp_cechToSingularRel :
    cohomologyMapOfSubset PUnit.{1} .rel hBA M n ≫ cechToSingularRel X R M n B =
      cechToSingularRel X R M n A ≫ Smith.cohomologyMap (singularPairMap R hBA) M n := by
  refine cohomology_hom_ext fun 𝒰 => ?_
  rw [toCohomology_cohomologyMapOfSubset_assoc, toCohomology_cechToSingularRel,
    toCohomology_cechToSingularRel_assoc, coveringRelLeg, coveringRelLeg, Category.assoc,
    ← tripleProjection_comp_familyRelComparison, ← Category.assoc, ← Category.assoc]
  have h1 := cohomologyMap_relChainComplexMap_comp (R := R)
    (toNerveMap (coveringVertex 𝒰) (coe_coveringFamily_subset_coveringVertex 𝒰))
    (L₁ := familyRelNerve (coveringFamily 𝒰) B) (L₂ := 𝒰.subnerve .rel B)
    (fun _ ht => toNerveMap_mem_subnerve ht) (PreAbstractSimplicialComplex.SimplicialMap.id _)
    (L₃ := 𝒰.subnerve .rel A) (Smith.image_id_mem (𝒰.subnerve_mono (k := .rel) hBA))
    (toNerveMap (coveringVertex 𝒰) (coe_coveringFamily_subset_coveringVertex 𝒰))
    (fun _ ht => toNerveMap_mem_subnerve (familyRelNerve_mono _ hBA ht))
    (fun _ => (PreAbstractSimplicialComplex.SimplicialMap.id_apply _).symm) M n
  have h2 := cohomologyMap_relChainComplexMap_comp (R := R)
    (PreAbstractSimplicialComplex.SimplicialMap.id _)
    (L₁ := familyRelNerve (coveringFamily 𝒰) B) (L₂ := familyRelNerve (coveringFamily 𝒰) A)
    (Smith.image_id_mem (familyRelNerve_mono (coveringFamily 𝒰) hBA))
    (toNerveMap (coveringVertex 𝒰) (coe_coveringFamily_subset_coveringVertex 𝒰))
    (L₃ := 𝒰.subnerve .rel A) (fun _ ht => toNerveMap_mem_subnerve ht)
    (toNerveMap (coveringVertex 𝒰) (coe_coveringFamily_subset_coveringVertex 𝒰))
    (fun _ ht => toNerveMap_mem_subnerve (familyRelNerve_mono _ hBA ht))
    (fun _ => congrArg (toNerveMap _ _)
      (PreAbstractSimplicialComplex.SimplicialMap.id_apply _).symm) M n
  exact (congrArg (· ≫ _) h1).trans (congrArg (· ≫ _) h2).symm

/-- **The comparison maps commute with the maps `Ȟⁿ(X, B) → Ȟⁿ_X(A, B)` and
`Hⁿ(X, B) → Hⁿ(A, B)`**. -/
theorem cohomologyToIn_comp_cechToSingularIn :
    cohomologyToIn PUnit.{1} .rel hBA M n ≫ cechToSingularIn X R M n hBA =
      cechToSingularRel X R M n B ≫ Smith.cohomologyMap (innerPairMap R hBA) M n := by
  refine cohomology_hom_ext fun 𝒰 => ?_
  have hc := congrArg (fun φ => Smith.cohomologyMap φ M n)
    (Smith.tripleShortComplexMap R
      (f := toNerveMap (coveringVertex 𝒰) (coe_coveringFamily_subset_coveringVertex 𝒰))
      (fun _ ht => toNerveMap_mem_subnerve ht) (fun _ ht => toNerveMap_mem_subnerve ht)
      (familyRelNerve_mono (coveringFamily 𝒰) hBA) (𝒰.subnerve_mono (k := .rel) hBA)).comm₁₂
  simp only [Smith.cohomologyMap_comp] at hc
  rw [toCohomology_cohomologyToIn_assoc, toCohomologyIn_cechToSingularIn,
    toCohomology_cechToSingularRel_assoc, coveringTripleLeg, coveringRelLeg, Category.assoc,
    ← tripleInclusion_comp_familyTripleComparison, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) hc

/-- **The comparison maps commute with the connecting maps** `Ȟⁿ_X(A, B) → Ȟⁿ⁺¹(X, A)` and
`Hⁿ(A, B) → Hⁿ⁺¹(X, A)`. -/
theorem cohomologyInConnecting_comp_cechToSingularRel :
    cohomologyInConnecting PUnit.{1} .rel hBA M n ≫ cechToSingularRel X R M (n + 1) A =
      cechToSingularIn X R M n hBA ≫ singularTripleConnecting R hBA M n := by
  refine colimit.hom_ext fun 𝒰 => ?_
  change toCohomologyIn .rel hBA M n 𝒰 ≫ _ = toCohomologyIn .rel hBA M n 𝒰 ≫ _
  rw [toCohomologyIn_cohomologyInConnecting_assoc, toCohomology_cechToSingularRel,
    toCohomologyIn_cechToSingularIn_assoc, coveringRelLeg, coveringTripleLeg, Category.assoc,
    ← tripleCohomologyConnecting_comp_familyRelComparison, ← Category.assoc, ← Category.assoc,
    Smith.tripleCohomologyConnecting_naturality]

end Ladder

section Absolute

variable (X : TopCat.{0}) (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

/-- **The relative comparison map extends the absolute one**: for the empty subset,
`Ȟⁿ(X, ∅; M) → Hⁿ(X, ∅; M) → Hⁿ(X; M)` is the comparison map `Ȟⁿ(X; M) → Hⁿ(X; M)`
(`Cech.cechToSingular`); the second map is an isomorphism. -/
theorem cechToSingularRel_comp_cohomologyMap_pairπ :
    cechToSingularRel X R M n ∅ ≫ Smith.cohomologyMap (pairπ R ∅) M n =
      cechToSingular X R M n := by
  refine cohomology_hom_ext fun 𝒰 => ?_
  rw [toCohomology_cechToSingularRel_assoc, toCohomology_cechToSingular, coveringRelLeg,
    coveringLeg, Category.assoc, ← familyRelComparison_comp_cohomologyMap_pairπ,
    ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  rw [Smith.tripleProjection]
  exact cohomologyMap_relChainComplexMap_comp _ _ _ _ _ _
    (fun _ => congrArg (toNerveMap _ _)
      (PreAbstractSimplicialComplex.SimplicialMap.id_apply _).symm) M n

/-- The map `Hⁿ(X, ∅; M) → Hⁿ(X; M)` is an isomorphism. -/
theorem isIso_cohomologyMap_pairπ_empty :
    IsIso (Smith.cohomologyMap (pairπ (X := X) R ∅) M n) :=
  have : IsEmpty (TopPair.ofSubset (∅ : Set X)).snd :=
    inferInstanceAs (IsEmpty (∅ : Set X))
  TopPair.isIso_singularCohomologyπ_of_isEmpty (R := ModuleCat.of R R) (k := R) (M := M)
    (TopPair.ofSubset (∅ : Set X)) n

end Absolute

end TopComb.Cech
