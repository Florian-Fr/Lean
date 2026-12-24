module

public import TopComb.Cech.SingularComparisonColimit
public import TopComb.Cech.SingularComparisonReindex

@[expose] public section

/-!
# Čech and singular cohomology: naturality of the comparison map

The comparison map `Ȟⁿ(X; M) → Hⁿ(X; M)` (`Cech.cechToSingular`) is natural in maps
`f : X → Y` (`Cech.cohomologyMap_comp_cechToSingular`).

For a covering `𝒰` of `Y`, the Čech map of `f` sends the cohomology of the nerve of `𝒰` through a
projection `p : f⁻¹𝒰 → 𝒰` along `f`. The two composites are compared on the family indexed by
the ordered sum of the index types of the families of `f⁻¹𝒰` and of `S ↦ f⁻¹(𝒰_S)`: the
comparison map of a family does not change, after a vertex map to the nerve of `𝒰`, when the
family is enlarged along an order embedding of its indices (`Cech.toNerveMapAlong_comparison_eq`).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace AbstractSimplicialComplex

namespace TopComb.Cech

section Along

variable {X : TopCat.{0}} {Y : Type} [TopologicalSpace Y] {ι : Type} [LinearOrder ι]
  {U : ι → Opens X} {𝒰 : Covering Y} {f : X → Y}

variable (f) in
/-- **The simplicial map to the nerve of a covering of `Y`** given by a vertex map `g` with
`U_i ⊆ f⁻¹(g(i))`. -/
def toNerveMapAlong (g : FamilyVertex U → 𝒰.Vertex)
    (hg : ∀ i, (U i.1 : Set X) ⊆ f ⁻¹' (g i).val) :
    PreAbstractSimplicialComplex.SimplicialMap (familyNerve U).toPreAbstractSimplicialComplex
      𝒰.nerve.toPreAbstractSimplicialComplex where
  toFun := g
  map_face' := by
    intro t ⟨hne, x, hx⟩
    refine ⟨hne.image g, f x, ?_⟩
    simp only [Set.mem_iInter, Finset.mem_image] at hx ⊢
    rintro _ ⟨i, hi, rfl⟩
    exact hg i (hx i hi)

/-- **Any two vertex maps with `U_i ⊆ f⁻¹(g(i))` give the same map in cohomology**: they are
contiguous. -/
theorem cohomologyMap_toNerveMapAlong_eq (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)
    (g g' : FamilyVertex U → 𝒰.Vertex) (hg : ∀ i, (U i.1 : Set X) ⊆ f ⁻¹' (g i).val)
    (hg' : ∀ i, (U i.1 : Set X) ⊆ f ⁻¹' (g' i).val) :
    Smith.cohomologyMap (Smith.relChainComplexMap R (L := ⊥) (L' := 𝒰.subnerve .rel ∅)
        (toNerveMapAlong f g hg) (fun _ h => (h : False).elim)) M n =
      Smith.cohomologyMap (Smith.relChainComplexMap R (L := ⊥) (L' := 𝒰.subnerve .rel ∅)
        (toNerveMapAlong f g' hg') (fun _ h => (h : False).elim)) M n := by
  refine Smith.cohomologyMap_eq_of_areContiguous (f := toNerveMapAlong f g' hg')
    (g := toNerveMapAlong f g hg) (L := ⊥) (L' := 𝒰.subnerve .rel ∅)
    (fun _ h => (h : False).elim) ?_ M n
  intro t ⟨hne, x, hx⟩
  refine ⟨(hne.image _).mono Finset.subset_union_left, f x, ?_⟩
  simp only [Set.mem_iInter, Finset.mem_union, Finset.mem_image] at hx ⊢
  rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
  · exact hg' i (hx i hi)
  · exact hg i (hx i hi)

/-- **The comparison map through the nerve of a covering does not change when the family is
enlarged along an order embedding**: for families `U` and `W` of `X` covering `X`, an order
embedding `φ` of the indices with `U i ⊆ W (φ i)`, and vertex maps `g`, `ρ` to the nerve of a
covering `𝒰` of `Y` with `U_i ⊆ f⁻¹(g(i))` and `W_k ⊆ f⁻¹(ρ(k))`, `g^*` followed by the comparison
map of `U` is `ρ^*` followed by the comparison map of `W`. -/
theorem toNerveMapAlong_comparison_eq (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)
    {κ : Type} [LinearOrder κ] {W : κ → Opens X} (φ : ι ↪o κ) (hUW : ∀ i, U i ≤ W (φ i))
    (hU : ⋃ i, (U i : Set X) = Set.univ) (hW : ⋃ k, (W k : Set X) = Set.univ)
    (g : FamilyVertex U → 𝒰.Vertex) (hg : ∀ i, (U i.1 : Set X) ⊆ f ⁻¹' (g i).val)
    (ρ : FamilyVertex W → 𝒰.Vertex) (hρ : ∀ k, (W k.1 : Set X) ⊆ f ⁻¹' (ρ k).val) :
    Smith.cohomologyMap (Smith.relChainComplexMap R (L := ⊥) (L' := 𝒰.subnerve .rel ∅)
        (toNerveMapAlong f g hg) (fun _ h => (h : False).elim)) M n ≫
        familyComparison U R M n hU =
      Smith.cohomologyMap (Smith.relChainComplexMap R (L := ⊥) (L' := 𝒰.subnerve .rel ∅)
        (toNerveMapAlong f ρ hρ) (fun _ h => (h : False).elim)) M n ≫
        familyComparison W R M n hW := by
  have hf : ∀ i, Set.MapsTo (𝟙 X : X ⟶ X) (U i) (W (φ i)) := fun i _ hx => hUW i hx
  have nat := familyComparison_reindex U W φ (𝟙 X) hf R M n hU hW
  rw [CategoryTheory.Functor.map_id, Smith.cohomologyMap_id, Category.comp_id] at nat
  rw [← nat, ← Category.assoc, cohomologyMap_relChainComplexMap_comp
    (reindexNerveMap U W φ (𝟙 X) hf) (fun _ h => (h : False).elim) (toNerveMapAlong f ρ hρ)
    (fun _ h => (h : False).elim)
    (toNerveMapAlong f (fun i => ρ (reindexNerveMap U W φ (𝟙 X) hf i))
      (fun i => (show (U i.1 : Set X) ⊆ W (φ i.1) from hUW i.1).trans
        (hρ (reindexNerveMap U W φ (𝟙 X) hf i))))
    (fun _ h => (h : False).elim) (fun _ => rfl),
    cohomologyMap_toNerveMapAlong_eq R M n g]

end Along

section Map

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (𝒰 : Covering Y)

/-- **The preimages of the family of a covering** `𝒰` of `Y` under `f`. -/
def comapFamily (S : CoveringIndex Y) : Opens X :=
  ⟨f ⁻¹' (coveringFamily 𝒰 S : Set Y), (coveringFamily 𝒰 S).2.preimage f.hom.continuous⟩

theorem iUnion_comapFamily : ⋃ S, (comapFamily f 𝒰 S : Set X) = Set.univ := by
  simp only [comapFamily, Opens.coe_mk, ← Set.preimage_iUnion, iUnion_coveringFamily,
    Set.preimage_univ]

theorem nonempty_coveringFamily_of_comapFamily {S : CoveringIndex Y}
    (h : (comapFamily f 𝒰 S : Set X).Nonempty) : (coveringFamily 𝒰 S : Set Y).Nonempty :=
  let ⟨x, hx⟩ := h
  ⟨f x, hx⟩

/-- The vertex of `K(𝒰)` of a nonempty member of the family of preimages. -/
def comapVertex (i : FamilyVertex (comapFamily f 𝒰)) : 𝒰.Vertex :=
  coveringVertex 𝒰 ⟨i.1, nonempty_coveringFamily_of_comapFamily f 𝒰 i.2⟩

theorem coe_comapFamily_subset_comapVertex (i : FamilyVertex (comapFamily f 𝒰)) :
    (comapFamily f 𝒰 i.1 : Set X) ⊆ f ⁻¹' (comapVertex f 𝒰 i).val :=
  Set.preimage_mono (coe_coveringFamily_subset_coveringVertex 𝒰
    ⟨i.1, nonempty_coveringFamily_of_comapFamily f 𝒰 i.2⟩)

variable {𝒱 : Covering X} {p : 𝒱.Vertex → 𝒰.Vertex}

/-- **The family on the ordered sum of the index types** of the family of a covering `𝒱` of `X`
and of the preimages of the family of `𝒰`. -/
def sumFamily (𝒱 : Covering X) (s : CoveringIndex X ⊕ₗ CoveringIndex Y) : Opens X :=
  Sum.elim (coveringFamily 𝒱) (comapFamily f 𝒰) (ofLex s)

theorem iUnion_sumFamily (𝒱 : Covering X) : ⋃ s, (sumFamily f 𝒰 𝒱 s : Set X) = Set.univ :=
  Set.eq_univ_of_forall fun x =>
    let ⟨S, hS⟩ := Set.mem_iUnion.1 ((iUnion_coveringFamily 𝒱).symm ▸ Set.mem_univ x)
    Set.mem_iUnion.2 ⟨toLex (Sum.inl S), hS⟩

/-- The vertex of `K(𝒰)` of a nonempty member of the sum family, for a projection `p` along `f`
from `𝒱` to `𝒰`. -/
def sumVertex (p : 𝒱.Vertex → 𝒰.Vertex) : FamilyVertex (sumFamily f 𝒰 𝒱) → 𝒰.Vertex
  | ⟨Sum.inl S, h⟩ => p (coveringVertex 𝒱 ⟨S, h⟩)
  | ⟨Sum.inr S, h⟩ => comapVertex f 𝒰 ⟨S, h⟩

theorem coe_sumFamily_subset_sumVertex (hp : GCovering.IsProjectionAlong f 𝒱 𝒰 p)
    (i : FamilyVertex (sumFamily f 𝒰 𝒱)) :
    (sumFamily f 𝒰 𝒱 i.1 : Set X) ⊆ f ⁻¹' (sumVertex f 𝒰 p i).val :=
  match i with
  | ⟨Sum.inl S, h⟩ => (coe_coveringFamily_subset_coveringVertex 𝒱 ⟨S, h⟩).trans (hp _)
  | ⟨Sum.inr S, h⟩ => coe_comapFamily_subset_comapVertex f 𝒰 ⟨S, h⟩

/-- The left summand of an ordered sum, as an order embedding. -/
def lexInl (α β : Type) [LinearOrder α] [LinearOrder β] : α ↪o α ⊕ₗ β :=
  OrderEmbedding.ofStrictMono (toLex ∘ Sum.inl) Sum.Lex.inl_strictMono

/-- The right summand of an ordered sum, as an order embedding. -/
def lexInr (α β : Type) [LinearOrder α] [LinearOrder β] : β ↪o α ⊕ₗ β :=
  OrderEmbedding.ofStrictMono (toLex ∘ Sum.inr) Sum.Lex.inr_strictMono

variable (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

/-- **The comparison maps of the coverings are natural**: for a map `f : X → Y`, a covering `𝒰`
of `Y`, a covering `𝒱` of `X` and a projection `p : 𝒱 → 𝒰` along `f`, `p^*` followed by the
comparison map of `𝒱` is the comparison map of `𝒰` followed by `f^*`. -/
theorem GCovering.IsProjectionAlong.cohomologyMap_comp_coveringLeg
    (hp : GCovering.IsProjectionAlong f 𝒱 𝒰 p) (hAB : (∅ : Set X) ⊆ f ⁻¹' ∅) :
    hp.cohomologyMap .rel hAB M n ≫ coveringLeg R M n 𝒱 =
      coveringLeg R M n 𝒰 ≫ Smith.cohomologyMap
        (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
          (ModuleCat.of R R)).map f) M n := by
  have e : hp.cohomologyMap .rel hAB M n = Smith.cohomologyMap (Smith.relChainComplexMap R
      (L := 𝒱.subnerve .rel ∅) (L' := 𝒰.subnerve .rel ∅) hp.simplicialMap
      (fun _ hs => by
        rw [GCovering.IsProjectionAlong.coe_simplicialMap]
        exact hp.image_mem_subnerve hAB hs)) M n := rfl
  have hf : ∀ S, Set.MapsTo f (comapFamily f 𝒰 S)
      (coveringFamily 𝒰 ((OrderIso.refl _).toOrderEmbedding S)) :=
    fun _ _ hx => hx
  rw [e, coveringLeg, coveringLeg, ← Category.assoc, cohomologyMap_relChainComplexMap_comp _ _ _ _
      (toNerveMapAlong f (fun i => p (coveringVertex 𝒱 i))
        (fun i => (coe_coveringFamily_subset_coveringVertex 𝒱 i).trans (hp _)))
      (fun _ h => (h : False).elim) (fun _ => rfl), Category.assoc,
    ← familyComparison_reindex (comapFamily f 𝒰) (coveringFamily 𝒰)
      (OrderIso.refl _).toOrderEmbedding f hf R M n (iUnion_comapFamily f 𝒰)
      (iUnion_coveringFamily 𝒰), ← Category.assoc,
    cohomologyMap_relChainComplexMap_comp _ _ _ _
      (toNerveMapAlong f (fun i => coveringVertex 𝒰 (reindexNerveMap _ _ _ f hf i))
        (fun i => Set.Subset.trans (hf i.1)
          (Set.preimage_mono (coe_coveringFamily_subset_coveringVertex 𝒰 _))))
      (fun _ h => (h : False).elim) (fun _ => rfl)]
  exact (toNerveMapAlong_comparison_eq R M n (U := coveringFamily 𝒱) (W := sumFamily f 𝒰 𝒱)
    (lexInl _ _) (fun _ => le_rfl) (iUnion_coveringFamily 𝒱) (iUnion_sumFamily f 𝒰 𝒱) _ _
    (sumVertex f 𝒰 p) (coe_sumFamily_subset_sumVertex f 𝒰 hp)).trans
    (toNerveMapAlong_comparison_eq R M n (U := comapFamily f 𝒰) (W := sumFamily f 𝒰 𝒱)
      (lexInr _ _) (fun _ => le_rfl) (iUnion_comapFamily f 𝒰) (iUnion_sumFamily f 𝒰 𝒱) _ _
      (sumVertex f 𝒰 p) (coe_sumFamily_subset_sumVertex f 𝒰 hp)).symm

end Map

section Natural

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

/-- **Naturality of the comparison map from Čech to singular cohomology**: for a map
`f : X → Y`, `f^* : Ȟⁿ(Y; M) → Ȟⁿ(X; M)` followed by the comparison map of `X` is the comparison
map of `Y` followed by `f^* : Hⁿ(Y; M) → Hⁿ(X; M)`. -/
theorem cohomologyMap_comp_cechToSingular :
    cohomologyMap (G := PUnit.{1}) .rel M n f.hom.continuous (fun _ _ => rfl)
        (Set.empty_subset (f ⁻¹' ∅)) ≫ cechToSingular X R M n =
      cechToSingular Y R M n ≫ Smith.cohomologyMap
        (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
          (ModuleCat.of R R)).map f) M n := by
  refine cohomology_hom_ext fun 𝒰 => ?_
  have hp := GCovering.isProjectionAlong_comapProjection (G := PUnit.{1}) f.hom.continuous
    (fun _ _ => rfl) 𝒰
  rw [toCohomology_comp_cohomologyMap_assoc f.hom.continuous (fun _ _ => rfl) hp,
    toCohomology_cechToSingular, toCohomology_cechToSingular_assoc]
  exact hp.cohomologyMap_comp_coveringLeg f 𝒰 R M n _

end Natural

end TopComb.Cech
