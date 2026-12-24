module

public import TopComb.Cech.CompactSupportComparisonColimit
public import TopComb.Cech.SingularComparisonNaturality

@[expose] public section

/-!
# Čech and singular cohomology: naturality of the relative comparison map

For a map `f : X → Y` carrying a subset `A ⊆ X` into `B ⊆ Y`, the relative comparison maps
`Ȟⁿ(X, A; M) → Hⁿ(X, A; M)` and `Ȟⁿ(Y, B; M) → Hⁿ(Y, B; M)` (`Cech.cechToSingularRel`) commute
with the maps `f^*` (`Cech.cohomologyMap_comp_cechToSingularRel`).

The proof follows the absolute case (`Cech.cohomologyMap_comp_cechToSingular`). The map of the
Čech–singular total complexes induced by an order embedding of the index sets and a map carrying
`U i` into `V (φ i)` (`Cech.reindexTotalMap`) restricts to the total complexes of the traces on
`A` and `B` (`Cech.reindexTotalMap_comp_traceTotalι`), so it passes to the relative total
complexes (`Cech.relReindexTotalMap`), compatibly with the augmentations onto the relative chains
of the nerves and onto the relative singular chains. This gives the naturality of the relative
comparison maps of families (`Cech.familyRelComparison_reindex`); with the families of the
coverings indexed by an ordered sum of index types, it gives the compatibility of the relative
comparison maps of the coverings with projections along `f`
(`Cech.GCovering.IsProjectionAlong.cohomologyMap_comp_coveringRelLeg`).
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AbstractSimplicialComplex

namespace TopComb.Cech

section Reindex

variable {X Y : TopCat.{0}} {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
  (U : ι → Opens X) (V : κ → Opens Y) (φ : ι ↪o κ) (f : X ⟶ Y)
  (hf : ∀ i, Set.MapsTo f (U i) (V (φ i))) {A : Set X} {B : Set Y} (hAB : Set.MapsTo f A B)
  (R : Type) [CommRing R]

include hf in
/-- The restriction `A → B` of `f` carries the traces of `U` on `A` into the traces of `V` on
`B`. -/
theorem mapsTo_traceFamily_reindex (i : ι) :
    Set.MapsTo (restrictSubsetMap f hAB) (traceFamily U A i : Set (TopCat.of A))
      (traceFamily V B (φ i) : Set (TopCat.of B)) :=
  fun _ hx => hf i hx

/-- **The reindexing maps of total complexes restrict to the traces**. -/
theorem reindexTotalMap_comp_traceTotalι :
    reindexTotalMap (traceFamily U A) (traceFamily V B) φ (restrictSubsetMap f hAB)
        (mapsTo_traceFamily_reindex U V φ f hf hAB) R ≫ traceTotalι V R B =
      traceTotalι U R A ≫ reindexTotalMap U V φ f hf R := by
  have hcol (p : ℕ) :
      reindexColumnMap (traceFamily U A) (traceFamily V B) φ (restrictSubsetMap f hAB)
          (mapsTo_traceFamily_reindex U V φ f hf hAB) R p ≫
          (TauCeti.cechDoubleComplexMap (traceFamily V B) V (subsetInclusion B)
            (mapsTo_traceFamily V B) (ModuleCat.of R R)).f p =
        (TauCeti.cechDoubleComplexMap (traceFamily U A) U (subsetInclusion A)
            (mapsTo_traceFamily U A) (ModuleCat.of R R)).f p ≫
          reindexColumnMap U V φ f hf R p := by
    refine TauCeti.cechDoubleComplex_hom_ext _ (ModuleCat.of R R) fun s => ?_
    rw [ι_reindexColumnMap_assoc, TauCeti.ι_cechDoubleComplexMap_f,
      TauCeti.ι_cechDoubleComplexMap_f_assoc, ι_reindexColumnMap, ← Category.assoc,
      ← Category.assoc]
    congr 1
    rw [TauCeti.cechSingularChainsMap_app_eq _ _ _ _ _ _
        (infMap _ _ (subsetInclusion B) (mapsTo_traceFamily V B) _) (by ext; rfl),
      TauCeti.cechSingularChainsMap_app_eq _ _ _ _ _ _
        (infMap _ _ (subsetInclusion A) (mapsTo_traceFamily U A) _) (by ext; rfl),
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    rfl
  ext n : 1
  refine HomologicalComplex₂.total.hom_ext _ fun p q h => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, reindexTotalMap,
    HomologicalComplex₂.ιTotal_map_assoc, traceTotalι, TauCeti.ιTotal_cechTotalMap_f,
    traceTotalι, TauCeti.ιTotal_cechTotalMap_f_assoc, reindexTotalMap,
    HomologicalComplex₂.ιTotal_map, ← Category.assoc, ← Category.assoc]
  congr 1
  exact congrArg (fun g => HomologicalComplex.Hom.f g q) (hcol p)

/-- **The map of relative total complexes** `Tot(U) / Tot(U ∩ A) → Tot(V) / Tot(V ∩ B)` induced
by `φ` and `f`. -/
def relReindexTotalMap : relTotal U R A ⟶ relTotal V R B :=
  cokernel.map _ _ _ _ (reindexTotalMap_comp_traceTotalι U V φ f hf hAB R).symm

/-- The map of relative total complexes on the total complex of `U`. -/
@[reassoc (attr := simp)]
theorem π_relReindexTotalMap :
    cokernel.π (traceTotalι U R A) ≫ relReindexTotalMap U V φ f hf hAB R =
      reindexTotalMap U V φ f hf R ≫ cokernel.π (traceTotalι V R B) :=
  cokernel.π_desc _ _ _

include hAB in
/-- The map of nerves induced by `φ` and `f` sends the faces meeting `A` to faces meeting `B`. -/
theorem reindexNerveMap_mem_familyRelNerve {t : Finset (FamilyVertex U)}
    (ht : t ∈ familyRelNerve U A) :
    t.image (reindexNerveMap U V φ f hf) ∈ familyRelNerve V B := by
  obtain ⟨hne, x, hx, hxA⟩ := ht
  refine ⟨hne.image _, f x, ?_, hAB hxA⟩
  simp only [Set.mem_iInter, Finset.mem_image] at hx ⊢
  rintro _ ⟨i, hi, rfl⟩
  exact hf i.1 (hx i hi)

/-- **Reindexing and the augmentation onto the relative nerve chains**. -/
theorem relReindexTotalMap_comp_relNerveAugmentation :
    relReindexTotalMap U V φ f hf hAB R ≫ relNerveAugmentation V R B =
      relNerveAugmentation U R A ≫ Smith.relChainComplexMap R (reindexNerveMap U V φ f hf)
        (fun _ ht => reindexNerveMap_mem_familyRelNerve U V φ f hf hAB ht) := by
  refine coequalizer.hom_ext ?_
  rw [π_relReindexTotalMap_assoc, relNerveAugmentation, relNerveAugmentation, cokernel.π_desc,
    cokernel.π_desc_assoc, ← Category.assoc, reindexTotalMap_comp_familyAugmentation,
    Category.assoc, Category.assoc, Smith.tripleProjection, Smith.tripleProjection,
    Smith.relChainComplexMap_comp_eq R (h := reindexNerveMap U V φ f hf)
      (hh := fun _ h => (h : False).elim)
      (hgf := fun _ => PreAbstractSimplicialComplex.SimplicialMap.id_apply _),
    Smith.relChainComplexMap_comp_eq R (f := PreAbstractSimplicialComplex.SimplicialMap.id _)
      (g := reindexNerveMap U V φ f hf) (h := reindexNerveMap U V φ f hf)
      (hh := fun _ h => (h : False).elim)
      (hgf := fun _ => congrArg (reindexNerveMap U V φ f hf)
        (PreAbstractSimplicialComplex.SimplicialMap.id_apply _))]

/-- **Reindexing and the augmentation onto the relative singular chains**. -/
theorem relReindexTotalMap_comp_relSingularAugmentation :
    relReindexTotalMap U V φ f hf hAB R ≫ relSingularAugmentation V R B =
      relSingularAugmentation U R A ≫
        TopPair.singularChainComplexMap (TopPair.ofSubsetMap f hAB) (ModuleCat.of R R) := by
  refine coequalizer.hom_ext ?_
  rw [π_relReindexTotalMap_assoc, relSingularAugmentation, relSingularAugmentation,
    cokernel.π_desc, cokernel.π_desc_assoc, ← Category.assoc,
    reindexTotalMap_comp_cechTotalAugmentation, Category.assoc, Category.assoc]
  have h := TopPair.singularChainComplexπ_pair_naturality (TopPair.ofSubsetMap f hAB)
    (ModuleCat.of R R)
  rw [TopPair.ofSubsetMap_fst] at h
  exact congrArg (_ ≫ ·) h

/-- **Naturality of the relative comparison maps of families under reindexing**: for families `U`
of `X` and `V` of `Y` covering the spaces, an order embedding `φ` of the indices and a map
`f : (X, A) → (Y, B)` carrying `U i` into `V (φ i)`, the relative comparison maps intertwine the
map of nerves and the singular cohomology map of `f`. -/
theorem familyRelComparison_reindex (M : ModuleCat.{0} R) (n : ℕ)
    (hU : ⋃ i, (U i : Set X) = Set.univ) (hV : ⋃ i, (V i : Set Y) = Set.univ) :
    Smith.cohomologyMap (Smith.relChainComplexMap R (reindexNerveMap U V φ f hf)
        (fun _ ht => reindexNerveMap_mem_familyRelNerve U V φ f hf hAB ht)) M n ≫
        familyRelComparison U R A M n hU =
      familyRelComparison V R B M n hV ≫
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap f hAB) n := by
  have := isIso_cohomologyMap_relSingularAugmentation U R A M n hU
  have := isIso_cohomologyMap_relSingularAugmentation V R B M n hV
  exact cohomologyMap_comp_spanComparison M n _ _ _ _ _ _ _
    (relReindexTotalMap_comp_relNerveAugmentation U V φ f hf hAB R)
    (relReindexTotalMap_comp_relSingularAugmentation U V φ f hf hAB R)

end Reindex

section Along

variable {X : TopCat.{0}} {Y : Type} [TopologicalSpace Y] {ι : Type} [LinearOrder ι]
  {U : ι → Opens X} {𝒰 : Covering Y} {f : X → Y} {A : Set X} {B : Set Y}

omit [LinearOrder ι] in
/-- A vertex map with `U_i ⊆ f⁻¹(g(i))` sends the faces meeting `A` to faces meeting `B`, for
`f(A) ⊆ B`. -/
theorem toNerveMapAlong_mem_subnerve (hAB : A ⊆ f ⁻¹' B) {g : FamilyVertex U → 𝒰.Vertex}
    {hg : ∀ i, (U i.1 : Set X) ⊆ f ⁻¹' (g i).val} {t : Finset (FamilyVertex U)}
    (ht : t ∈ familyRelNerve U A) : t.image (toNerveMapAlong f g hg) ∈ 𝒰.subnerve .rel B := by
  obtain ⟨hne, x, hx, hxA⟩ := ht
  refine ⟨hne.image _, f x, ?_, hAB hxA⟩
  simp only [Set.mem_iInter, Finset.mem_image] at hx ⊢
  rintro _ ⟨i, hi, rfl⟩
  exact hg i (hx i hi)

variable (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

/-- **Any two vertex maps with `U_i ⊆ f⁻¹(g(i))` give the same map in relative cohomology**:
they are contiguous. -/
theorem cohomologyMap_toNerveMapAlong_rel_eq (hAB : A ⊆ f ⁻¹' B)
    (g g' : FamilyVertex U → 𝒰.Vertex) (hg : ∀ i, (U i.1 : Set X) ⊆ f ⁻¹' (g i).val)
    (hg' : ∀ i, (U i.1 : Set X) ⊆ f ⁻¹' (g' i).val) :
    Smith.cohomologyMap (Smith.relChainComplexMap R (L := familyRelNerve U A)
        (L' := 𝒰.subnerve .rel B) (toNerveMapAlong f g hg)
        fun _ ht => toNerveMapAlong_mem_subnerve hAB ht) M n =
      Smith.cohomologyMap (Smith.relChainComplexMap R (L := familyRelNerve U A)
        (L' := 𝒰.subnerve .rel B) (toNerveMapAlong f g' hg')
        fun _ ht => toNerveMapAlong_mem_subnerve hAB ht) M n := by
  refine Smith.cohomologyMap_eq_of_areContiguous (f := toNerveMapAlong f g' hg')
    (g := toNerveMapAlong f g hg) ?_ ?_ M n
  · intro t ⟨hne, x, hx, hxA⟩
    refine ⟨(hne.image _).mono Finset.subset_union_left, f x, ?_, hAB hxA⟩
    simp only [Set.mem_iInter, Finset.mem_union, Finset.mem_image] at hx ⊢
    rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact hg' i (hx i hi)
    · exact hg i (hx i hi)
  · intro t ⟨hne, x, hx⟩
    refine ⟨(hne.image _).mono Finset.subset_union_left, f x, ?_⟩
    simp only [Set.mem_iInter, Finset.mem_union, Finset.mem_image] at hx ⊢
    rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact hg' i (hx i hi)
    · exact hg i (hx i hi)

/-- **The relative comparison map through the nerve of a covering does not change when the
family is enlarged along an order embedding**. -/
theorem toNerveMapAlong_relComparison_eq (hAB : A ⊆ f ⁻¹' B) {κ : Type} [LinearOrder κ]
    {W : κ → Opens X} (φ : ι ↪o κ) (hUW : ∀ i, U i ≤ W (φ i))
    (hU : ⋃ i, (U i : Set X) = Set.univ) (hW : ⋃ k, (W k : Set X) = Set.univ)
    (g : FamilyVertex U → 𝒰.Vertex) (hg : ∀ i, (U i.1 : Set X) ⊆ f ⁻¹' (g i).val)
    (ρ : FamilyVertex W → 𝒰.Vertex) (hρ : ∀ k, (W k.1 : Set X) ⊆ f ⁻¹' (ρ k).val) :
    Smith.cohomologyMap (Smith.relChainComplexMap R (L := familyRelNerve U A)
        (L' := 𝒰.subnerve .rel B) (toNerveMapAlong f g hg)
        fun _ ht => toNerveMapAlong_mem_subnerve hAB ht) M n ≫
        familyRelComparison U R A M n hU =
      Smith.cohomologyMap (Smith.relChainComplexMap R (L := familyRelNerve W A)
        (L' := 𝒰.subnerve .rel B) (toNerveMapAlong f ρ hρ)
        fun _ ht => toNerveMapAlong_mem_subnerve hAB ht) M n ≫
        familyRelComparison W R A M n hW := by
  have hf : ∀ i, Set.MapsTo (𝟙 X : X ⟶ X) (U i) (W (φ i)) := fun i _ hx => hUW i hx
  have hA : Set.MapsTo (𝟙 X : X ⟶ X) A A := fun _ hx => hx
  have nat := familyRelComparison_reindex U W φ (𝟙 X) hf hA R M n hU hW
  rw [TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id, Category.comp_id] at nat
  rw [← nat, ← Category.assoc, cohomologyMap_relChainComplexMap_comp
    (reindexNerveMap U W φ (𝟙 X) hf) _ (toNerveMapAlong f ρ hρ) _
    (toNerveMapAlong f (fun i => ρ (reindexNerveMap U W φ (𝟙 X) hf i))
      (fun i => (show (U i.1 : Set X) ⊆ W (φ i.1) from hUW i.1).trans
        (hρ (reindexNerveMap U W φ (𝟙 X) hf i))))
    (fun _ ht => toNerveMapAlong_mem_subnerve hAB ht) (fun _ => rfl),
    cohomologyMap_toNerveMapAlong_rel_eq R M n hAB g]

end Along

section Map

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (𝒰 : Covering Y) {𝒱 : Covering X}
  {p : 𝒱.Vertex → 𝒰.Vertex} {A : Set X} {B : Set Y} (hAB : A ⊆ f ⁻¹' B)
  (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

/-- **The relative comparison maps of the coverings are natural**: for a map `f : (X, A) → (Y, B)`,
a covering `𝒰` of `Y`, a covering `𝒱` of `X` and a projection `p : 𝒱 → 𝒰` along `f`, `p^*`
followed by the relative comparison map of `𝒱` is the relative comparison map of `𝒰` followed by
`f^*`. -/
theorem GCovering.IsProjectionAlong.cohomologyMap_comp_coveringRelLeg
    (hp : GCovering.IsProjectionAlong f 𝒱 𝒰 p) :
    hp.cohomologyMap .rel hAB M n ≫ coveringRelLeg R M n A 𝒱 =
      coveringRelLeg R M n B 𝒰 ≫ TopPair.singularCohomologyMap (TopPair.ofSubsetMap f hAB) n := by
  have e : hp.cohomologyMap .rel hAB M n = Smith.cohomologyMap (Smith.relChainComplexMap R
      (L := 𝒱.subnerve .rel A) (L' := 𝒰.subnerve .rel B) hp.simplicialMap
      (fun _ hs => by
        rw [GCovering.IsProjectionAlong.coe_simplicialMap]
        exact hp.image_mem_subnerve hAB hs)) M n := rfl
  have hf : ∀ S, Set.MapsTo f (comapFamily f 𝒰 S)
      (coveringFamily 𝒰 ((OrderIso.refl _).toOrderEmbedding S)) :=
    fun _ _ hx => hx
  rw [e, coveringRelLeg, coveringRelLeg, ← Category.assoc, cohomologyMap_relChainComplexMap_comp _
      _ _ _ (toNerveMapAlong f (fun i => p (coveringVertex 𝒱 i))
        (fun i => (coe_coveringFamily_subset_coveringVertex 𝒱 i).trans (hp _)))
      (fun _ ht => toNerveMapAlong_mem_subnerve hAB ht) (fun _ => rfl), Category.assoc,
    ← familyRelComparison_reindex (comapFamily f 𝒰) (coveringFamily 𝒰)
      (OrderIso.refl _).toOrderEmbedding f hf hAB R M n (iUnion_comapFamily f 𝒰)
      (iUnion_coveringFamily 𝒰), ← Category.assoc,
    cohomologyMap_relChainComplexMap_comp _ _ _ _
      (toNerveMapAlong f (fun i => coveringVertex 𝒰 (reindexNerveMap _ _ _ f hf i))
        (fun i => Set.Subset.trans (hf i.1)
          (Set.preimage_mono (coe_coveringFamily_subset_coveringVertex 𝒰 _))))
      (fun _ ht => toNerveMapAlong_mem_subnerve hAB ht) (fun _ => rfl)]
  exact (toNerveMapAlong_relComparison_eq R M n hAB (U := coveringFamily 𝒱)
    (W := sumFamily f 𝒰 𝒱) (lexInl _ _) (fun _ => le_rfl) (iUnion_coveringFamily 𝒱)
    (iUnion_sumFamily f 𝒰 𝒱) _ _ (sumVertex f 𝒰 p) (coe_sumFamily_subset_sumVertex f 𝒰 hp)).trans
    (toNerveMapAlong_relComparison_eq R M n hAB (U := comapFamily f 𝒰) (W := sumFamily f 𝒰 𝒱)
      (lexInr _ _) (fun _ => le_rfl) (iUnion_comapFamily f 𝒰) (iUnion_sumFamily f 𝒰 𝒱) _ _
      (sumVertex f 𝒰 p) (coe_sumFamily_subset_sumVertex f 𝒰 hp)).symm

/-- **Naturality of the relative comparison map**: for a map `f : X → Y` with `f(A) ⊆ B`,
`f^* : Ȟⁿ(Y, B; M) → Ȟⁿ(X, A; M)` followed by the relative comparison map of `(X, A)` is the
relative comparison map of `(Y, B)` followed by `f^* : Hⁿ(Y, B; M) → Hⁿ(X, A; M)`. -/
theorem cohomologyMap_comp_cechToSingularRel :
    cohomologyMap (G := PUnit.{1}) .rel M n f.hom.continuous (fun _ _ => rfl) hAB ≫
        cechToSingularRel X R M n A =
      cechToSingularRel Y R M n B ≫
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap f hAB) n := by
  refine cohomology_hom_ext fun 𝒰 => ?_
  have hp := GCovering.isProjectionAlong_comapProjection (G := PUnit.{1}) f.hom.continuous
    (fun _ _ => rfl) 𝒰
  rw [toCohomology_comp_cohomologyMap_assoc f.hom.continuous (fun _ _ => rfl) hp,
    toCohomology_cechToSingularRel, toCohomology_cechToSingularRel_assoc]
  exact hp.cohomologyMap_comp_coveringRelLeg f 𝒰 hAB R M n

end Map

end TopComb.Cech
