module

public import TopComb.Cech.SingularComparison

@[expose] public section

/-!
# Čech and singular cohomology: the comparison map

The comparison maps of the coverings of a space `X` (`Cech.familyComparison`) form a cocone over
the diagram of the cohomology of the nerves, so they induce the comparison map
`Ȟⁿ(X; M) → Hⁿ(X; M)` from Čech to singular cohomology (`Cech.cechToSingular`).

A covering `𝒰` of `X` is turned into a family of open sets indexed by a well-ordered copy of the
subsets of `X` (`Cech.CoveringIndex`): a subset goes to itself if it is a member of `𝒰`, and to the
empty set otherwise (`Cech.coveringFamily`). The map from the nerve of this family to the nerve
`K(𝒰)` gives the map `Hⁿ(K(𝒰); M) → Hⁿ(X; M)` of `𝒰` (`Cech.coveringLeg`). For any vertex map
`g` from the nerve of a family `U` to `K(𝒰)` with `U i ⊆ g(i)`, the composite of `g^*` with the
comparison map of `U` does not change when `U` is enlarged (`Cech.toNerveMap_comparison_eq`);
the compatibility of the maps of the coverings with refinement projections follows, applied to the
family `S ↦ 𝒰_S ∪ 𝒱_S` of a refinement `𝒱` of `𝒰`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace AbstractSimplicialComplex

namespace TopComb.Cech

section ToNerve

variable {X : TopCat.{0}} {ι : Type} [LinearOrder ι] {U : ι → Opens X} {𝒰 : Covering X}

/-- **The simplicial map to the nerve of a covering** given by a vertex map `g` with
`U_i ⊆ g(i)`. -/
def toNerveMap (g : FamilyVertex U → 𝒰.Vertex) (hg : ∀ i, (U i.1 : Set X) ⊆ (g i).val) :
    PreAbstractSimplicialComplex.SimplicialMap (familyNerve U).toPreAbstractSimplicialComplex
      𝒰.nerve.toPreAbstractSimplicialComplex where
  toFun := g
  map_face' := by
    intro t ⟨hne, x, hx⟩
    refine ⟨hne.image g, x, ?_⟩
    simp only [Set.mem_iInter, Finset.mem_image] at hx ⊢
    rintro _ ⟨i, hi, rfl⟩
    exact hg i (hx i hi)

/-- **Any two vertex maps with `U_i ⊆ g(i)` give the same map in cohomology**: they are
contiguous. -/
theorem cohomologyMap_toNerveMap_eq (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)
    (g g' : FamilyVertex U → 𝒰.Vertex) (hg : ∀ i, (U i.1 : Set X) ⊆ (g i).val)
    (hg' : ∀ i, (U i.1 : Set X) ⊆ (g' i).val) :
    Smith.cohomologyMap (Smith.relChainComplexMap R (L := ⊥) (L' := 𝒰.subnerve .rel ∅)
        (toNerveMap g hg) (fun _ h => (h : False).elim)) M n =
      Smith.cohomologyMap (Smith.relChainComplexMap R (L := ⊥) (L' := 𝒰.subnerve .rel ∅)
        (toNerveMap g' hg') (fun _ h => (h : False).elim)) M n := by
  refine Smith.cohomologyMap_eq_of_areContiguous (f := toNerveMap g' hg') (g := toNerveMap g hg)
    (L := ⊥) (L' := 𝒰.subnerve .rel ∅) (fun _ h => (h : False).elim) ?_ M n
  intro t ⟨hne, x, hx⟩
  refine ⟨(hne.image _).mono Finset.subset_union_left, x, ?_⟩
  simp only [Set.mem_iInter, Finset.mem_union, Finset.mem_image] at hx ⊢
  rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
  · exact hg' i (hx i hi)
  · exact hg i (hx i hi)

/-- **The comparison map through the nerve of a covering does not change when the family is
enlarged**: for families `U ≤ V` covering `X` and vertex maps `g`, `ρ` to `K(𝒰)` with `U_i ⊆ g(i)`
and `V_i ⊆ ρ(i)`, `g^*` followed by the comparison map of `U` is `ρ^*` followed by the comparison
map of `V`. -/
theorem toNerveMap_comparison_eq (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)
    {V : ι → Opens X} (hUV : ∀ i, U i ≤ V i) (hU : ⋃ i, (U i : Set X) = Set.univ)
    (hV : ⋃ i, (V i : Set X) = Set.univ)
    (g : FamilyVertex U → 𝒰.Vertex) (hg : ∀ i, (U i.1 : Set X) ⊆ (g i).val)
    (ρ : FamilyVertex V → 𝒰.Vertex) (hρ : ∀ i, (V i.1 : Set X) ⊆ (ρ i).val) :
    Smith.cohomologyMap (Smith.relChainComplexMap R (L := ⊥) (L' := 𝒰.subnerve .rel ∅)
        (toNerveMap g hg) (fun _ h => (h : False).elim)) M n ≫ familyComparison U R M n hU =
      Smith.cohomologyMap (Smith.relChainComplexMap R (L := ⊥) (L' := 𝒰.subnerve .rel ∅)
        (toNerveMap ρ hρ) (fun _ h => (h : False).elim)) M n ≫ familyComparison V R M n hV := by
  have hf : ∀ i, Set.MapsTo (𝟙 X : X ⟶ X) (U i) (V i) := fun i _ hx => hUV i hx
  have nat := familyComparison_naturality U R V (𝟙 X) hf M n hU hV
  rw [CategoryTheory.Functor.map_id, Smith.cohomologyMap_id, Category.comp_id] at nat
  rw [← nat, ← Category.assoc, cohomologyMap_relChainComplexMap_comp
    (familyNerveMap U V (𝟙 X) hf) (fun _ h => (h : False).elim) (toNerveMap ρ hρ)
    (fun _ h => (h : False).elim)
    (toNerveMap (fun i => ρ (familyNerveMap U V (𝟙 X) hf i))
      (fun i => (show (U i.1 : Set X) ⊆ V i.1 from hUV i.1).trans
        (hρ (familyNerveMap U V (𝟙 X) hf i))))
    (fun _ h => (h : False).elim) (fun _ => rfl),
    cohomologyMap_toNerveMap_eq R M n g]
end ToNerve

section Covering

/-- **The index type of the family of a covering**: a copy of the subsets of `X`, well-ordered
(`WellOrderingRel`). -/
structure CoveringIndex (X : Type) where
  /-- The subset. -/
  val : Set X

/-- The well-order of the indices. -/
instance (X : Type) : LinearOrder (CoveringIndex X) :=
  IsWellOrder.linearOrder WellOrderingRel

variable {X : TopCat.{0}}

open Classical in
/-- **The family of open sets of a covering** `𝒰`: a subset of `X` goes to itself if it is a
member of `𝒰`, and to the empty set otherwise. -/
def coveringFamily (𝒰 : Covering X) (S : CoveringIndex X) : Opens X :=
  if h : S.val ∈ 𝒰.sets then ⟨S.val, 𝒰.isOpen S.val h⟩ else ⊥

theorem coe_coveringFamily_of_mem {𝒰 : Covering X} {S : CoveringIndex X} (h : S.val ∈ 𝒰.sets) :
    (coveringFamily 𝒰 S : Set X) = S.val := by
  simp only [coveringFamily, h, ↓reduceDIte]
  rfl

theorem coe_coveringFamily_subset (𝒰 : Covering X) (S : CoveringIndex X) :
    (coveringFamily 𝒰 S : Set X) ⊆ S.val := by
  by_cases h : S.val ∈ 𝒰.sets
  · rw [coe_coveringFamily_of_mem h]
  · simp only [coveringFamily, h, ↓reduceDIte]
    exact Set.empty_subset _

theorem mem_of_nonempty_coveringFamily {𝒰 : Covering X} {S : CoveringIndex X}
    (h : (coveringFamily 𝒰 S : Set X).Nonempty) : S.val ∈ 𝒰.sets := by
  by_contra hS
  simp only [coveringFamily, hS, ↓reduceDIte] at h
  exact Set.not_nonempty_empty h

/-- The family of a covering covers `X`. -/
theorem iUnion_coveringFamily (𝒰 : Covering X) :
    ⋃ S, (coveringFamily 𝒰 S : Set X) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨V, hV, hx⟩ := 𝒰.exists_mem x
  exact Set.mem_iUnion.2 ⟨⟨V⟩, by rwa [coe_coveringFamily_of_mem (S := ⟨V⟩) hV]⟩

/-- The vertex of `K(𝒰)` of a vertex of the nerve of the family of `𝒰`. -/
def coveringVertex (𝒰 : Covering X) (i : FamilyVertex (coveringFamily 𝒰)) : 𝒰.Vertex :=
  ⟨i.1.val, mem_of_nonempty_coveringFamily i.2, i.2.mono (coe_coveringFamily_subset 𝒰 i.1)⟩

theorem coe_coveringFamily_subset_coveringVertex (𝒰 : Covering X)
    (i : FamilyVertex (coveringFamily 𝒰)) :
    (coveringFamily 𝒰 i.1 : Set X) ⊆ (coveringVertex 𝒰 i).val :=
  coe_coveringFamily_subset 𝒰 i.1

variable (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

variable (X) in
/-- **Singular cohomology** `Hⁿ(X; M)`, written as the cohomology of the cochains of the singular
chain complex `((AlgebraicTopology.singularChainComplexFunctor _).obj R).obj X`: it is
`TopCat.singularCohomology X R R M n` (`Cech.singularCohomologyOf_eq`). -/
abbrev singularCohomologyOf : ModuleCat.{0} R :=
  ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
    (ModuleCat.of R R)).obj X).linearYonedaObj R M).homology n

variable (X) in
theorem singularCohomologyOf_eq :
    singularCohomologyOf X R M n = X.singularCohomology (ModuleCat.of R R) R M n :=
  rfl

/-- **The comparison map of a covering** `𝒰`: `Hⁿ(K(𝒰); M) → Hⁿ(X; M)`, the map of the nerve of
the family of `𝒰` into `K(𝒰)` followed by the comparison map of the family. -/
def coveringLeg (𝒰 : Covering X) :
    Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel ∅) R M n ⟶
      singularCohomologyOf X R M n :=
  Smith.cohomologyMap (Smith.relChainComplexMap R (L := ⊥) (L' := 𝒰.subnerve .rel ∅)
      (toNerveMap (coveringVertex 𝒰) (coe_coveringFamily_subset_coveringVertex 𝒰))
      (fun _ h => (h : False).elim)) M n ≫
    familyComparison (coveringFamily 𝒰) R M n (iUnion_coveringFamily 𝒰)

section Refinement

variable {𝒰 𝒱 : Covering X} {p : 𝒱.Vertex → 𝒰.Vertex}

variable (𝒰 𝒱) in
/-- The family `S ↦ 𝒰_S ∪ 𝒱_S` of two coverings. -/
def unionFamily (S : CoveringIndex X) : Opens X :=
  coveringFamily 𝒰 S ⊔ coveringFamily 𝒱 S

theorem coe_unionFamily_subset (S : CoveringIndex X) : (unionFamily 𝒰 𝒱 S : Set X) ⊆ S.val := by
  rw [unionFamily, Opens.coe_sup]
  exact Set.union_subset (coe_coveringFamily_subset 𝒰 S) (coe_coveringFamily_subset 𝒱 S)

theorem mem_of_nonempty_unionFamily {S : CoveringIndex X}
    (h : (unionFamily 𝒰 𝒱 S : Set X).Nonempty) (hS : S.val ∉ 𝒰.sets) : S.val ∈ 𝒱.sets := by
  refine mem_of_nonempty_coveringFamily ?_
  rw [unionFamily, Opens.coe_sup] at h
  refine h.mono (Set.union_subset (fun x hx => ?_) subset_rfl)
  exact absurd (mem_of_nonempty_coveringFamily ⟨x, hx⟩) hS

variable (p) in
/-- The vertex map from the nerve of `S ↦ 𝒰_S ∪ 𝒱_S` to `K(𝒰)`: a member of `𝒰` goes to itself,
a member of `𝒱` which is not a member of `𝒰` goes to its image under `p`. -/
def unionVertex (i : FamilyVertex (unionFamily 𝒰 𝒱)) : 𝒰.Vertex :=
  have hne : i.1.val.Nonempty := i.2.mono (coe_unionFamily_subset i.1)
  open Classical in
  if h : i.1.val ∈ 𝒰.sets then ⟨i.1.val, h, hne⟩
  else p ⟨i.1.val, mem_of_nonempty_unionFamily i.2 h, hne⟩

theorem coe_unionFamily_subset_unionVertex (hp : GCovering.IsProjection 𝒱 𝒰 p)
    (i : FamilyVertex (unionFamily 𝒰 𝒱)) :
    (unionFamily 𝒰 𝒱 i.1 : Set X) ⊆ (unionVertex p i).val := by
  refine (coe_unionFamily_subset i.1).trans ?_
  by_cases h : i.1.val ∈ 𝒰.sets
  · simp only [unionVertex, h, ↓reduceDIte]
    exact subset_rfl
  · simp only [unionVertex, h, ↓reduceDIte]
    exact hp ⟨i.1.val, mem_of_nonempty_unionFamily i.2 h, i.2.mono (coe_unionFamily_subset i.1)⟩

/-- **The comparison maps of the coverings are compatible with refinement projections**: for a
refinement projection `p : K(𝒱) → K(𝒰)`, `p^*` followed by the comparison map of `𝒱` is the
comparison map of `𝒰`. -/
theorem GCovering.IsProjection.cohomologyMap_comp_coveringLeg (hp : GCovering.IsProjection 𝒱 𝒰 p) :
    hp.cohomologyMap .rel ∅ M n ≫ coveringLeg R M n 𝒱 = coveringLeg R M n 𝒰 := by
  have hW : ⋃ S, (unionFamily 𝒰 𝒱 S : Set X) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 <|
      let ⟨S, hS⟩ := Set.mem_iUnion.1 ((iUnion_coveringFamily 𝒰).symm ▸ Set.mem_univ x)
      ⟨S, (le_sup_left : coveringFamily 𝒰 S ≤ unionFamily 𝒰 𝒱 S) hS⟩
  have hp' : GCovering.IsProjectionAlong id 𝒱 𝒰 p := GCovering.isProjectionAlong_id_iff.2 hp
  have e : hp.cohomologyMap .rel ∅ M n = Smith.cohomologyMap (Smith.relChainComplexMap R
      (L := 𝒱.subnerve .rel ∅) (L' := 𝒰.subnerve .rel ∅) hp'.simplicialMap
      (fun _ hs => by
        rw [GCovering.IsProjectionAlong.coe_simplicialMap]
        exact hp'.image_mem_subnerve subset_rfl hs)) M n := rfl
  rw [e, coveringLeg, coveringLeg, ← Category.assoc, cohomologyMap_relChainComplexMap_comp _ _ _ _
      (toNerveMap (fun i => p (coveringVertex 𝒱 i))
        (fun i => (coe_coveringFamily_subset_coveringVertex 𝒱 i).trans (hp _)))
      (fun _ h => (h : False).elim) (fun _ => rfl),
    toNerveMap_comparison_eq R M n (V := unionFamily 𝒰 𝒱) (fun S => le_sup_right) _ hW _ _
      (unionVertex p) (coe_unionFamily_subset_unionVertex hp),
    toNerveMap_comparison_eq R M n (V := unionFamily 𝒰 𝒱) (fun S => le_sup_left) _ hW _ _
      (unionVertex p) (coe_unionFamily_subset_unionVertex hp)]

end Refinement

variable (X) in
/-- **The cocone of the comparison maps of the coverings** over the diagram of the cohomology of
the nerves. -/
def comparisonCocone : Cocone (cohomologyDiagram PUnit.{1} X .rel ∅ M n) where
  pt := singularCohomologyOf X R M n
  ι :=
    { app := fun 𝒰 => coveringLeg R M n 𝒰
      naturality := fun _ 𝒱 h =>
        (congrArg (· ≫ coveringLeg R M n 𝒱)
          (cohomologyDiagram_map h (leOfHom h).isProjection_projection)).trans
          (((leOfHom h).isProjection_projection.cohomologyMap_comp_coveringLeg R M n).trans
            (Category.comp_id _).symm) }

variable (X) in
/-- **The comparison map from Čech to singular cohomology**: `Ȟⁿ(X; M) → Hⁿ(X; M)`, induced by
the comparison maps `Hⁿ(K(𝒰); M) → Hⁿ(X; M)` of the open coverings `𝒰` of `X`
(`Cech.coveringLeg`). -/
def cechToSingular : cohomology PUnit.{1} X ∅ M n ⟶ singularCohomologyOf X R M n :=
  colimit.desc _ (comparisonCocone X R M n)

/-- On the cohomology of the nerve of a covering, the comparison map is the comparison map of the
covering. -/
@[reassoc (attr := simp)]
theorem toCohomology_cechToSingular (𝒰 : Covering X) :
    toCohomology .rel ∅ M n 𝒰 ≫ cechToSingular X R M n = coveringLeg R M n 𝒰 :=
  colimit.ι_desc _ _

end Covering

end TopComb.Cech
