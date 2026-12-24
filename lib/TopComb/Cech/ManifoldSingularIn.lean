module

public import TopComb.Cech.ManifoldSingularRel
public import TopComb.Cech.ManifoldSingularBase
public import TopComb.Cech.ClosedSubspace

@[expose] public section

/-!
# Čech and singular cohomology: the groups `Ȟⁿ_X(S)` and the cohomology of `S`

For a subset `S` of a space `X`, the library compares the Čech groups `Ȟⁿ_X(S; M)` (the
cohomology of the faces of the nerves meeting `S`) with the singular cohomology of `S`
(`Cech.cechToSingularIn`). This file relates this comparison map to the absolute comparison map of
the subspace `S`.

* `Cech.cohomologyInRestriction`: the map `ρ : Ȟⁿ_X(S) → Ȟⁿ(S)` of the inclusion `S → X`. It is
  natural in `S` (`Cech.cohomologyInRes_comp_cohomologyInRestriction`), and the map
  `Ȟⁿ(X) → Ȟⁿ_X(S)` of the sequence of the pair followed by `ρ` is the restriction to `S`.
* `Cech.cohomologyInExtension`: for a Hausdorff space `X` and `closure S' ⊆ S`, a map
  `Ȟⁿ(S) → Ȟⁿ_X(S')` through `Ȟⁿ(closure S') ≅ Ȟⁿ_X(closure S')`, inverse to `ρ` up to the
  restrictions from `S` to `S'`.
* `Cech.cechToSingularIn_comp_innerPairπ`: the comparison map `Ȟⁿ_X(S) → Hⁿ(S, ∅)` followed by
  `Hⁿ(S, ∅) ≅ Hⁿ(S)` is `ρ` followed by the comparison map of `S`.

The last statement rests on the naturality of the comparison maps of families of open sets for
pairs of subsets under maps of spaces (`Cech.familyTripleComparison_naturality_map`).
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AbstractSimplicialComplex Set

namespace TopComb.Cech

section TripleMap

variable {X Y : TopCat.{0}} {ι : Type} [LinearOrder ι] (U : ι → Opens X) (V : ι → Opens Y)
  (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) {A B : Set X} {A' B' : Set Y}
  (hBA : B ⊆ A) (hBA' : B' ⊆ A') (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B')
  (R : Type) [CommRing R]

/-- **The map of triples** `(X, A, B) → (Y, A', B')` of a map `f` with `f(A) ⊆ A'` and
`f(B) ⊆ B'`. -/
def tripleOfSubsetMap : TauCeti.TopTriple.ofSubset hBA ⟶ TauCeti.TopTriple.ofSubset hBA' :=
  TauCeti.TopTriple.homMk (restrictSubsetMap f hB) (restrictSubsetMap f hA) f rfl rfl

/-- **Naturality of the augmentation of the pairs of traces onto the singular chains of `(A, B)`**
under a map `f`. -/
theorem innerTotalMap_comp_tripleSingularMap_τ₁_map :
    innerTotalMap U V f hf hBA hBA' hA hB R ≫ (tripleSingularMap V R hBA').τ₁ =
      (tripleSingularMap U R hBA).τ₁ ≫ TopPair.singularChainComplexMap
        (TauCeti.TopTriple.innerPair.map (tripleOfSubsetMap f hBA hBA' hA hB))
        (ModuleCat.of R R) := by
  have : Mono (innerPairMap R hBA') := HomologicalComplex.mono_of_mono_f _ fun n =>
    inferInstanceAs (Mono ((TopPair.singularChainComplexMap (TauCeti.TopTriple.innerToTotal.app
      (TauCeti.TopTriple.ofSubset hBA')) (ModuleCat.of R R)).f n))
  refine (cancel_mono (innerPairMap R hBA')).1 ?_
  have h1 := (tripleSingularMap V R hBA').comm₁₂
  have h2 := (tripleSingularMap U R hBA).comm₁₂
  have h3 := innerTotalMap_comp_innerToRel U V f hf hBA hBA' hA hB R
  have h4 := relTotalMap_comp_relSingularAugmentation U V f hf hB R
  have h5 : TopPair.singularChainComplexMap
      (TauCeti.TopTriple.innerPair.map (tripleOfSubsetMap f hBA hBA' hA hB))
        (ModuleCat.of R R) ≫ innerPairMap R hBA' =
      innerPairMap R hBA ≫
        TopPair.singularChainComplexMap (TopPair.ofSubsetMap f hB) (ModuleCat.of R R) := by
    have e2 : (TauCeti.TopTriple.totalPair.map (tripleOfSubsetMap f hBA hBA' hA hB) :
        TopPair.ofSubset B ⟶ TopPair.ofSubset B') = TopPair.ofSubsetMap f hB :=
      TopPair.hom_ext_of_fst _ (by rw [TopPair.ofSubsetMap_fst]; rfl)
    exact (TopPair.singularChainComplexMap_comp _ _ _).symm.trans
      ((congrArg (fun g => TopPair.singularChainComplexMap g (ModuleCat.of R R))
        (TauCeti.TopTriple.innerToTotal.naturality (tripleOfSubsetMap f hBA hBA' hA hB))).trans
      ((TopPair.singularChainComplexMap_comp _ _ _).trans (congrArg (innerPairMap R hBA ≫ ·)
        (congrArg (fun g => TopPair.singularChainComplexMap g (ModuleCat.of R R)) e2))))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h4).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h5.symm).trans
    (Category.assoc _ _ _).symm)))))))))

/-- **Naturality of the comparison maps of families for pairs of subsets** under a map `f`
carrying `U i` into `V i`, `A` into `A'` and `B` into `B'`. -/
theorem familyTripleComparison_naturality_map (M : ModuleCat.{0} R) (n : ℕ)
    (hU : ⋃ i, (U i : Set X) = Set.univ) (hV : ⋃ i, (V i : Set Y) = Set.univ) :
    Smith.cohomologyMap (Smith.tripleChainMap R (f := familyNerveMap U V f hf)
        (fun _ ht => familyNerveMap_mem_familyRelNerve U V f hf hB ht)
        (fun _ ht => familyNerveMap_mem_familyRelNerve U V f hf hA ht)
        (familyRelNerve_mono U hBA) (familyRelNerve_mono V hBA')) M n ≫
        familyTripleComparison U R hBA M n hU =
      familyTripleComparison V R hBA' M n hV ≫
        TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
          (TauCeti.TopTriple.innerPair.map (tripleOfSubsetMap f hBA hBA' hA hB)) n := by
  have := isIso_cohomologyMap_tripleSingularMap_τ₁ U R hBA M n hU
  have := isIso_cohomologyMap_tripleSingularMap_τ₁ V R hBA' M n hV
  exact cohomologyMap_comp_spanComparison M n _ _ _ _ _ _ _
    (innerTotalMap_comp_tripleNerveMap_τ₁ U V f hf hBA hBA' hA hB R)
    (innerTotalMap_comp_tripleSingularMap_τ₁_map U V f hf hBA hBA' hA hB R)

end TripleMap

section Restriction

variable {Y : TopCat.{0}} (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

/-- The inclusion `S' → S` of subsets, as a map of spaces. -/
abbrev subsetInclusionOfSubset {S' S : Set Y} (h : S' ⊆ S) : TopCat.of S' ⟶ TopCat.of S :=
  TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩

/-- **The map `Ȟⁿ_X(S) → Ȟⁿ(S)` of the inclusion** `S → X`: the map `Ȟⁿ_X(S) → Ȟⁿ_S(S)` of the
inclusion followed by `Ȟⁿ_S(S) ≅ Ȟⁿ(S)`. -/
def cohomologyInRestriction (S : Set Y) :
    cohomologyIn PUnit.{1} Y (empty_subset S) M n ⟶ cohomology PUnit.{1} (TopCat.of S) ∅ M n :=
  haveI := isIso_cohomologyToIn_univ PUnit.{1} .rel M n (∅ : Set (TopCat.of S))
  cohomologyInMap (G := PUnit.{1}) .rel M n continuous_subtype_val (fun _ _ => rfl)
      (empty_subset (univ : Set (TopCat.of S))) (empty_subset S) (fun x _ => x.2)
      (empty_subset _) ≫
    inv (cohomologyToIn PUnit.{1} .rel (subset_univ (∅ : Set (TopCat.of S))) M n)

/-- **The restriction `Ȟⁿ_X(S) → Ȟⁿ_X(S')`** for `S' ⊆ S`. -/
abbrev cohomologyInRes {S' S : Set Y} (h : S' ⊆ S) :
    cohomologyIn PUnit.{1} Y (empty_subset S) M n ⟶
      cohomologyIn PUnit.{1} Y (empty_subset S') M n :=
  cohomologyInMap (G := PUnit.{1}) .rel M n continuous_id (fun _ _ => rfl) (empty_subset S')
    (empty_subset S) h (empty_subset _)

/-- **The restrictions of `Ȟⁿ_X(S)` compose**. -/
theorem cohomologyInRes_comp {S'' S' S : Set Y} (h : S'' ⊆ S') (h' : S' ⊆ S) :
    cohomologyInRes R M n h' ≫ cohomologyInRes R M n h = cohomologyInRes R M n (h.trans h') :=
  (cohomologyInMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := n) continuous_id
    (fun _ _ => rfl) continuous_id (fun _ _ => rfl) continuous_id (fun _ _ => rfl) (empty_subset S)
    h (empty_subset _) h' (empty_subset _) (h.trans h') (empty_subset _)).symm

/-- **The map of the sequence of the pair followed by `ρ` is the restriction**:
`Ȟⁿ(X) → Ȟⁿ_X(S) → Ȟⁿ(S)` is the map of the inclusion `S → X`. -/
@[reassoc]
theorem cohomologyToIn_comp_cohomologyInRestriction (S : Set Y) :
    cohomologyToIn PUnit.{1} .rel (empty_subset S) M n ≫ cohomologyInRestriction R M n S =
      cechMap R M n (subsetInclusion S) := by
  have := isIso_cohomologyToIn_univ PUnit.{1} .rel M n (∅ : Set (TopCat.of S))
  rw [cohomologyInRestriction, ← Category.assoc,
    ← (cohomologyMap_comp_cohomologyToIn (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
      continuous_subtype_val (fun _ _ => rfl) (hBA := empty_subset (univ : Set (TopCat.of S)))
      (hBA' := empty_subset S) (fun x _ => x.2) (empty_subset _)), Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

/-- **Naturality of `ρ` in the subset**: for `S' ⊆ S`, the restriction `Ȟⁿ_X(S) → Ȟⁿ_X(S')`
followed by `ρ` is `ρ` followed by the map of the inclusion `S' → S`. -/
@[reassoc]
theorem cohomologyInRes_comp_cohomologyInRestriction {S' S : Set Y} (h : S' ⊆ S) :
    cohomologyInRes R M n h ≫ cohomologyInRestriction R M n S' =
      cohomologyInRestriction R M n S ≫ cechMap R M n (subsetInclusionOfSubset h) := by
  have := isIso_cohomologyToIn_univ PUnit.{1} .rel M n (∅ : Set (TopCat.of S))
  have := isIso_cohomologyToIn_univ PUnit.{1} .rel M n (∅ : Set (TopCat.of S'))
  have e1 := cohomologyMap_comp_cohomologyToIn (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    (subsetInclusionOfSubset h).hom.continuous (fun _ _ => rfl)
    (hBA := subset_univ (∅ : Set (TopCat.of S'))) (hBA' := subset_univ (∅ : Set (TopCat.of S)))
    (subset_univ _) (empty_subset _)
  have e2 : inv (cohomologyToIn PUnit.{1} .rel (subset_univ (∅ : Set (TopCat.of S))) M n) ≫
      cechMap R M n (subsetInclusionOfSubset h) =
      cohomologyInMap (G := PUnit.{1}) .rel M n (subsetInclusionOfSubset h).hom.continuous
        (fun _ _ => rfl) (subset_univ (∅ : Set (TopCat.of S')))
        (subset_univ (∅ : Set (TopCat.of S))) (subset_univ _) (empty_subset _) ≫
        inv (cohomologyToIn PUnit.{1} .rel (subset_univ (∅ : Set (TopCat.of S'))) M n) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← e1, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have c1 := cohomologyInMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    (f := (Subtype.val : S' → Y))
    (g := id) continuous_subtype_val (fun _ _ => rfl) continuous_id (fun _ _ => rfl)
    continuous_subtype_val (fun _ _ => rfl) (hBA := empty_subset (univ : Set (TopCat.of S')))
    (hBA' := empty_subset S') (empty_subset S) (fun x _ => x.2) (empty_subset _) h
    (empty_subset _) (fun x _ => h x.2) (empty_subset _)
  have c2 := cohomologyInMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    (f := (Set.inclusion h : S' → S)) (g := (Subtype.val : S → Y)) (continuous_inclusion h)
    (fun _ _ => rfl) continuous_subtype_val (fun _ _ => rfl) continuous_subtype_val
    (fun _ _ => rfl) (hBA := empty_subset (univ : Set (TopCat.of S')))
    (hBA' := empty_subset (univ : Set (TopCat.of S))) (empty_subset S) (subset_univ _)
    (empty_subset _) (fun x _ => x.2) (empty_subset _) (fun x _ => h x.2) (empty_subset _)
  rw [cohomologyInRestriction, cohomologyInRestriction, Category.assoc, e2, ← Category.assoc,
    ← Category.assoc]
  exact congrArg (· ≫ _) (c1.symm.trans c2)

/-- **The cohomology of `S` extended to `Ȟⁿ_X(S')`**, for `closure S' ⊆ S` in a Hausdorff space:
the restriction `Ȟⁿ(S) → Ȟⁿ(closure S')`, the isomorphism `Ȟⁿ(closure S') ≅ Ȟⁿ_X(closure S')` and
the restriction to `S'`. -/
def cohomologyInExtension [T2Space Y] {S' S : Set Y} (h : closure S' ⊆ S) :
    cohomology PUnit.{1} (TopCat.of S) ∅ M n ⟶ cohomologyIn PUnit.{1} Y (empty_subset S') M n :=
  cechMap R M n (subsetInclusionOfSubset h) ≫
    (cohomologyInIsoOfClosed (closure S') M n isClosed_closure).inv ≫
    cohomologyInRes R M n (subset_closure (s := S'))

/-- `ρ` on a closed subset is the isomorphism `Ȟⁿ_X(S) ≅ Ȟⁿ(S)`. -/
theorem cohomologyInRestriction_eq_hom [T2Space Y] {S : Set Y} (hS : IsClosed S) :
    cohomologyInRestriction R M n S = (cohomologyInIsoOfClosed S M n hS).hom :=
  rfl

/-- **`ρ` followed by the extension is the restriction** `Ȟⁿ_X(S) → Ȟⁿ_X(S')`. -/
theorem cohomologyInRestriction_comp_cohomologyInExtension [T2Space Y] {S' S : Set Y}
    (h : closure S' ⊆ S) :
    cohomologyInRestriction R M n S ≫ cohomologyInExtension R M n h =
      cohomologyInRes R M n (subset_closure.trans h) := by
  rw [cohomologyInExtension, ← Category.assoc,
    ← cohomologyInRes_comp_cohomologyInRestriction, cohomologyInRestriction_eq_hom R M n
      isClosed_closure, Category.assoc, Iso.hom_inv_id_assoc, cohomologyInRes_comp]

/-- **The extension followed by `ρ` is the restriction** `Ȟⁿ(S) → Ȟⁿ(S')`. -/
theorem cohomologyInExtension_comp_cohomologyInRestriction [T2Space Y] {S' S : Set Y}
    (h : closure S' ⊆ S) :
    cohomologyInExtension R M n h ≫ cohomologyInRestriction R M n S' =
      cechMap R M n (subsetInclusionOfSubset (subset_closure.trans h)) := by
  rw [cohomologyInExtension, Category.assoc, Category.assoc,
    cohomologyInRes_comp_cohomologyInRestriction, cohomologyInRestriction_eq_hom R M n
      isClosed_closure, Iso.inv_hom_id_assoc, ← cechMap_comp]

end Restriction

section Along

variable {X : TopCat.{0}} {Y : Type} [TopologicalSpace Y] {ι : Type} [LinearOrder ι]
  {U : ι → Opens X} {𝒰 : Covering Y} {f : X → Y} {A B : Set X} {A' B' : Set Y}
  (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

/-- **Any two vertex maps with `U_i ⊆ f⁻¹(g(i))` give the same map on the cohomology of the pairs
of nerves**: they are contiguous. -/
theorem cohomologyMap_tripleChainMap_toNerveMapAlong_eq (hBA : B ⊆ A) (hBA' : B' ⊆ A')
    (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') (g g' : FamilyVertex U → 𝒰.Vertex)
    (hg : ∀ i, (U i.1 : Set X) ⊆ f ⁻¹' (g i).val)
    (hg' : ∀ i, (U i.1 : Set X) ⊆ f ⁻¹' (g' i).val) :
    Smith.cohomologyMap (Smith.tripleChainMap R (f := toNerveMapAlong f g hg)
        (fun _ ht => toNerveMapAlong_mem_subnerve hB ht)
        (fun _ ht => toNerveMapAlong_mem_subnerve hA ht) (familyRelNerve_mono U hBA)
        (𝒰.subnerve_mono (k := .rel) hBA')) M n =
      Smith.cohomologyMap (Smith.tripleChainMap R (f := toNerveMapAlong f g' hg')
        (fun _ ht => toNerveMapAlong_mem_subnerve hB ht)
        (fun _ ht => toNerveMapAlong_mem_subnerve hA ht) (familyRelNerve_mono U hBA)
        (𝒰.subnerve_mono (k := .rel) hBA')) M n := by
  have key : ∀ {C : Set X} {C' : Set Y}, C ⊆ f ⁻¹' C' → ∀ ⦃t⦄, t ∈ familyRelNerve U C →
      t.image (toNerveMapAlong f g' hg') ∪ t.image (toNerveMapAlong f g hg) ∈
        𝒰.subnerve .rel C' := by
    intro C C' hC t ⟨hne, x, hx, hxC⟩
    refine ⟨(hne.image _).mono Finset.subset_union_left, f x, ?_, hC hxC⟩
    simp only [Set.mem_iInter, Finset.mem_union, Finset.mem_image] at hx ⊢
    rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact hg' i (hx i hi)
    · exact hg i (hx i hi)
  refine Smith.tripleCohomologyMap_eq_of_areContiguous (f := toNerveMapAlong f g' hg')
    (g := toNerveMapAlong f g hg) (familyRelNerve_mono U hBA) (𝒰.subnerve_mono (k := .rel) hBA')
    (key hB) (key hA) ?_ M n
  intro t ⟨hne, x, hx⟩
  refine ⟨(hne.image _).mono Finset.subset_union_left, f x, ?_⟩
  simp only [Set.mem_iInter, Finset.mem_union, Finset.mem_image] at hx ⊢
  rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
  · exact hg' i (hx i hi)
  · exact hg i (hx i hi)

end Along

section Subspace

variable {Y : TopCat.{0}} (S : Set Y) (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

/-- **`Hⁿ(S, ∅) ≅ Hⁿ(S)`** for the pair `(S, ∅)` of the triple `(Y, S, ∅)`. -/
abbrev innerPairπ :
    (TauCeti.TopTriple.innerPair.obj
      (TauCeti.TopTriple.ofSubset (empty_subset S))).singularCohomology
        (ModuleCat.of R R) R M n ⟶ singularCohomologyOf (TopCat.of S) R M n :=
  (TauCeti.TopTriple.innerPair.obj
    (TauCeti.TopTriple.ofSubset (empty_subset S))).singularCohomologyπ (ModuleCat.of R R) R M n

/-- **The projection `Hⁿ(S, ∅) → Hⁿ(S)` is an isomorphism.** -/
instance isIso_innerPairπ : IsIso (innerPairπ S R M n) :=
  have : IsEmpty (TauCeti.TopTriple.innerPair.obj
      (TauCeti.TopTriple.ofSubset (empty_subset S))).snd :=
    inferInstanceAs (IsEmpty (∅ : Set Y))
  TopPair.isIso_singularCohomologyπ_of_isEmpty (R := ModuleCat.of R R) (k := R) (M := M) _ n

/-- If the subset is the whole space, `Hⁿ(K(U), K(U|B)) → Hⁿ(K(U|X), K(U|B))` is an
isomorphism. -/
theorem isIso_cohomologyMap_tripleInclusion_univ {X : TopCat.{0}} {ι : Type} [LinearOrder ι]
    (V : ι → Opens X) (B : Set X) :
    IsIso (Smith.cohomologyMap (Smith.tripleInclusion (K := familyNerve V) R
      (familyRelNerve_mono V (subset_univ B))) M n) := by
  have : IsIso (Smith.tripleInclusion (K := familyNerve V) R
      (familyRelNerve_mono V (subset_univ B))) := (Smith.tripleTopIso R
    (familyRelNerve_mono V (subset_univ B))
    fun s hs => let ⟨hne, x, hx⟩ := mem_familyNerve.1 hs; ⟨hne, x, hx, trivial⟩).isIso_hom
  exact GCovering.isIso_cohomologyMap_of_isIso M n _

/-- The identification `S → univ` of a space with its subset `univ`. -/
abbrev toUnivMap : TopCat.of S ⟶ TopCat.of (univ : Set (TopCat.of S)) :=
  TopCat.ofHom ⟨fun x => ⟨x, trivial⟩, by fun_prop⟩

/-- The map `Hⁿ(univ, ∅) → Hⁿ(univ) → Hⁿ(S)` for a subset `S`. -/
abbrev univPairπ :
    (TauCeti.TopTriple.innerPair.obj (TauCeti.TopTriple.ofSubset
      (empty_subset (univ : Set (TopCat.of S))))).singularCohomology (ModuleCat.of R R) R M n ⟶
      singularCohomologyOf (TopCat.of S) R M n :=
  (TauCeti.TopTriple.innerPair.obj (TauCeti.TopTriple.ofSubset
      (empty_subset (univ : Set (TopCat.of S))))).singularCohomologyπ (ModuleCat.of R R) R M n ≫
    TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M) (toUnivMap S) n

/-- The map of triples `(S, S, ∅) → (Y, S, ∅)` of the inclusion of `S`. -/
abbrev subsetTripleMap :
    TauCeti.TopTriple.ofSubset (empty_subset (univ : Set (TopCat.of S))) ⟶
      TauCeti.TopTriple.ofSubset (empty_subset S) :=
  tripleOfSubsetMap (subsetInclusion S) (empty_subset (univ : Set (TopCat.of S)))
    (empty_subset S) (fun x _ => x.2) (fun _ h => h)

/-- `Hⁿ(S, ∅) → Hⁿ(univ, ∅) → Hⁿ(S)` is `Hⁿ(S, ∅) ≅ Hⁿ(S)`. -/
theorem singularCohomologyMap_subsetTripleMap_comp_univPairπ :
    TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (TauCeti.TopTriple.innerPair.map (subsetTripleMap S)) n ≫ univPairπ S R M n =
      innerPairπ S R M n := by
  have h := TopPair.singularCohomologyπ_naturality (R := ModuleCat.of R R) (k := R) (M := M)
    (TauCeti.TopTriple.innerPair.map (subsetTripleMap S)) n
  have e : toUnivMap S ≫ TopPair.Hom.fst (TauCeti.TopTriple.innerPair.map
      (subsetTripleMap S)) = 𝟙 _ := rfl
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans ?_)
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (TopCat.singularCohomologyMap_comp _ _ n).symm).trans ?_)
  exact (congrArg (fun g => _ ≫ TopCat.singularCohomologyMap g n) e).trans
    ((congrArg (_ ≫ ·) (TopCat.singularCohomologyMap_id _ n)).trans (Category.comp_id _))

/-- `Hⁿ(S, ∅) → Hⁿ(univ, ∅) → Hⁿ(S)` for the pair `(S, ∅)` of the space `S` is the map
`Hⁿ(S, ∅) → Hⁿ(S)`. -/
theorem cohomologyMap_innerPairMap_comp_univPairπ :
    Smith.cohomologyMap (innerPairMap R (empty_subset (univ : Set (TopCat.of S)))) M n ≫
      univPairπ S R M n = Smith.cohomologyMap (pairπ R (∅ : Set (TopCat.of S))) M n := by
  have h := TopPair.singularCohomologyπ_naturality (R := ModuleCat.of R R) (k := R) (M := M)
    (TauCeti.TopTriple.innerToTotal.app (TauCeti.TopTriple.ofSubset
      (empty_subset (univ : Set (TopCat.of S))))) n
  have e : toUnivMap S ≫ TopPair.Hom.fst (TauCeti.TopTriple.innerToTotal.app
      (TauCeti.TopTriple.ofSubset (empty_subset (univ : Set (TopCat.of S))))) = 𝟙 _ := rfl
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans ?_)
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (TopCat.singularCohomologyMap_comp _ _ n).symm).trans ?_)
  exact (congrArg (fun g => _ ≫ TopCat.singularCohomologyMap g n) e).trans
    ((congrArg (_ ≫ ·) (TopCat.singularCohomologyMap_id _ n)).trans (Category.comp_id _))

variable {ι : Type} [LinearOrder ι] (U : ι → Opens Y)

/-- **The comparison map of a family for the pair `(S, ∅)` through the traces on `S`**: the
comparison map `Hⁿ(K(U|S)) → Hⁿ(S, ∅)` followed by `Hⁿ(S, ∅) ≅ Hⁿ(S)` is the map of the nerve of
the traces `S ∩ U i` into `K(U|S)` followed by the comparison map of the traces. -/
theorem familyTripleComparison_comp_innerPairπ (hU : ⋃ i, (U i : Set Y) = Set.univ) :
    haveI := isIso_cohomologyMap_tripleInclusion_univ R M n (traceFamily U S) ∅
    familyTripleComparison U R (empty_subset S) M n hU ≫ innerPairπ S R M n =
      Smith.cohomologyMap (Smith.tripleChainMap R
          (f := familyNerveMap (traceFamily U S) U (subsetInclusion S) (mapsTo_traceFamily U S))
          (fun _ ht => familyNerveMap_mem_familyRelNerve (traceFamily U S) U (subsetInclusion S)
            (mapsTo_traceFamily U S) (fun _ h => h) ht)
          (fun _ ht => familyNerveMap_mem_familyRelNerve (traceFamily U S) U (subsetInclusion S)
            (mapsTo_traceFamily U S) (fun x _ => x.2) ht)
          (familyRelNerve_mono (traceFamily U S) (empty_subset univ))
          (familyRelNerve_mono U (empty_subset S))) M n ≫
        inv (Smith.cohomologyMap (Smith.tripleInclusion (K := familyNerve (traceFamily U S)) R
          (familyRelNerve_mono (traceFamily U S) (subset_univ ∅))) M n) ≫
        Smith.cohomologyMap (Smith.tripleProjection (K := familyNerve (traceFamily U S)) R
          (L := ⊥) (L' := familyRelNerve (traceFamily U S) ∅) bot_le) M n ≫
        familyComparison (traceFamily U S) R M n (iUnion_traceFamily S hU) := by
  have hT := iUnion_traceFamily S hU
  have := isIso_cohomologyMap_tripleInclusion_univ R M n (traceFamily U S) ∅
  have i := familyTripleComparison_naturality_map (traceFamily U S) U (subsetInclusion S)
    (mapsTo_traceFamily U S) (empty_subset univ) (empty_subset S) (fun x _ => x.2)
    (fun _ h => h) R M n hT hU
  have ii := tripleInclusion_comp_familyTripleComparison (traceFamily U S) R
    (empty_subset (univ : Set (TopCat.of S))) M n hT
  have iii := familyRelComparison_comp_cohomologyMap_pairπ (traceFamily U S) R ∅ M n hT
  have iv := singularCohomologyMap_subsetTripleMap_comp_univPairπ S R M n
  have v := cohomologyMap_innerPairMap_comp_univPairπ S R M n
  rw [← iv, ← Category.assoc, ← i, Category.assoc, (IsIso.eq_inv_comp _).2 ii, Category.assoc,
    Category.assoc, v, ← iii]

end Subspace

section Covering

variable {Y : TopCat.{0}} (S : Set Y) (𝒰 : Covering Y)

/-- The trace `𝒰 ∩ S` of a covering, as a covering of the space `S`. -/
abbrev traceCovering : Covering (TopCat.of S) :=
  𝒰.trace S

/-- The member of the trace `𝒰 ∩ S` containing the trace of a member of the family of `𝒰`. -/
def traceVertex (i : FamilyVertex (traceFamily (coveringFamily 𝒰) S)) :
    (traceCovering S 𝒰).Vertex :=
  𝒰.meetTrace S ⟨comapVertex (subsetInclusion S) 𝒰 i,
    let ⟨x, hx⟩ := i.2
    ⟨x.1, coe_comapFamily_subset_comapVertex (subsetInclusion S) 𝒰 i hx, x.2⟩⟩

/-- **The traced members lie in their vertices.** -/
theorem coe_traceFamily_subset_traceVertex (i : FamilyVertex (traceFamily (coveringFamily 𝒰) S)) :
    (traceFamily (coveringFamily 𝒰) S i.1 : Set (TopCat.of S)) ⊆ id ⁻¹' (traceVertex S 𝒰 i).val :=
  fun _ hx => coe_comapFamily_subset_comapVertex (subsetInclusion S) 𝒰 i hx

/-- The vertices of the trace `𝒰 ∩ S` for the sum of the family of `𝒰 ∩ S` and of the traces of
the family of `𝒰`. -/
def traceSumVertex :
    FamilyVertex (sumFamily (subsetInclusion S) 𝒰 (traceCovering S 𝒰)) → (traceCovering S 𝒰).Vertex
  | ⟨Sum.inl T, h⟩ => coveringVertex (traceCovering S 𝒰) ⟨T, h⟩
  | ⟨Sum.inr T, h⟩ => traceVertex S 𝒰 ⟨T, h⟩

/-- **The members of the sum family lie in their vertices.** -/
theorem coe_sumFamily_subset_traceSumVertex
    (i : FamilyVertex (sumFamily (subsetInclusion S) 𝒰 (traceCovering S 𝒰))) :
    (sumFamily (subsetInclusion S) 𝒰 (traceCovering S 𝒰) i.1 : Set (TopCat.of S)) ⊆
      id ⁻¹' (traceSumVertex S 𝒰 i).val :=
  match i with
  | ⟨Sum.inl T, h⟩ => coe_coveringFamily_subset_coveringVertex (traceCovering S 𝒰) ⟨T, h⟩
  | ⟨Sum.inr T, h⟩ => coe_traceFamily_subset_traceVertex S 𝒰 ⟨T, h⟩

variable (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

/-- The comparison map of the trace `𝒰 ∩ S` through the traces of the family of `𝒰`. -/
theorem traceVertex_comparison_eq :
    Smith.cohomologyMap (Smith.relChainComplexMap R (L := ⊥)
        (L' := (traceCovering S 𝒰).subnerve .rel ∅)
        (toNerveMapAlong id (traceVertex S 𝒰) (coe_traceFamily_subset_traceVertex S 𝒰))
        (fun _ h => (h : False).elim)) M n ≫
        familyComparison (traceFamily (coveringFamily 𝒰) S) R M n
          (iUnion_traceFamily S (iUnion_coveringFamily 𝒰)) =
      coveringLeg R M n (traceCovering S 𝒰) :=
  (toNerveMapAlong_comparison_eq R M n (U := traceFamily (coveringFamily 𝒰) S)
    (W := sumFamily (subsetInclusion S) 𝒰 (traceCovering S 𝒰)) (lexInr _ _) (fun _ => le_rfl)
    (iUnion_traceFamily S (iUnion_coveringFamily 𝒰)) (iUnion_sumFamily _ _ _)
    (traceVertex S 𝒰) (coe_traceFamily_subset_traceVertex S 𝒰) (traceSumVertex S 𝒰)
    (coe_sumFamily_subset_traceSumVertex S 𝒰)).trans
  (toNerveMapAlong_comparison_eq R M n (f := id) (U := coveringFamily (traceCovering S 𝒰))
    (W := sumFamily (subsetInclusion S) 𝒰 (traceCovering S 𝒰)) (lexInl _ _) (fun _ => le_rfl)
    (iUnion_coveringFamily _) (iUnion_sumFamily _ _ _) (coveringVertex (traceCovering S 𝒰))
    (coe_coveringFamily_subset_coveringVertex (traceCovering S 𝒰)) (traceSumVertex S 𝒰)
    (coe_sumFamily_subset_traceSumVertex S 𝒰)).symm

/-- **The comparison map for `(S, ∅)` against the comparison map of `S` on a covering**: on
the image of `Hⁿ(K(𝒰|S))`, the comparison map `Ȟⁿ_Y(S) → Hⁿ(S, ∅) ≅ Hⁿ(S)` is `ρ` followed by the
comparison map of `S`. -/
theorem toCohomologyIn_cechToSingularIn_innerPairπ :
    toCohomologyIn .rel (empty_subset S) M n 𝒰 ≫ cechToSingularIn Y R M n (empty_subset S) ≫
        innerPairπ S R M n =
      toCohomologyIn .rel (empty_subset S) M n 𝒰 ≫ cohomologyInRestriction R M n S ≫
        cechToSingular (TopCat.of S) R M n := by
  have hp := GCovering.isProjectionAlong_traceProjection 𝒰 S
  have := isIso_cohomologyMap_tripleInclusion_univ R M n (traceFamily (coveringFamily 𝒰) S) ∅
  have := isIso_cohomologyToIn_univ PUnit.{1} .rel M n (∅ : Set (TopCat.of S))
  have hV : IsIso (Smith.cohomologyMap (Smith.tripleInclusion R
      ((traceCovering S 𝒰).subnerve_mono (k := .rel) (subset_univ (∅ : Set (TopCat.of S)))))
        M n) :=
    (Smith.cohomologyIsoOfIso M (Smith.tripleTopIso R ((traceCovering S 𝒰).subnerve_mono
      (k := .rel) (subset_univ ∅)) fun _ hs =>
        (traceCovering S 𝒰).mem_subnerve_univ .rel hs).symm n).isIso_hom
  have e1 : toCohomologyIn .rel (subset_univ (∅ : Set (TopCat.of S))) M n (traceCovering S 𝒰) ≫
      inv (cohomologyToIn PUnit.{1} .rel (subset_univ (∅ : Set (TopCat.of S))) M n) =
      inv (Smith.cohomologyMap (Smith.tripleInclusion R ((traceCovering S 𝒰).subnerve_mono
        (k := .rel) (subset_univ (∅ : Set (TopCat.of S))))) M n) ≫
        toCohomology .rel ∅ M n (traceCovering S 𝒰) := by
    rw [IsIso.comp_inv_eq, Category.assoc, toCohomology_cohomologyToIn, IsIso.inv_hom_id_assoc]
  have hE : (∅ : Set (TopCat.of S)) ⊆ Subtype.val ⁻¹' (∅ : Set Y) := empty_subset _
  have hU' : (univ : Set (TopCat.of S)) ⊆ Subtype.val ⁻¹' S := fun x _ => x.2
  have hEid : (∅ : Set (TopCat.of S)) ⊆ id ⁻¹' (∅ : Set (TopCat.of S)) := empty_subset _
  have hUid : (univ : Set (TopCat.of S)) ⊆ id ⁻¹' (univ : Set (TopCat.of S)) := fun _ h => h
  have hv := coe_traceFamily_subset_traceVertex S 𝒰
  have hg₁ : ∀ i : FamilyVertex (traceFamily (coveringFamily 𝒰) S),
      (traceFamily (coveringFamily 𝒰) S i.1 : Set (TopCat.of S)) ⊆ Subtype.val ⁻¹'
        (coveringVertex 𝒰 (familyNerveMap (traceFamily (coveringFamily 𝒰) S) (coveringFamily 𝒰)
          (subsetInclusion S) (mapsTo_traceFamily _ S) i)).val :=
    fun i _ hx => coe_coveringFamily_subset_coveringVertex 𝒰 _ hx
  have hg₂ : ∀ i : FamilyVertex (traceFamily (coveringFamily 𝒰) S),
      (traceFamily (coveringFamily 𝒰) S i.1 : Set (TopCat.of S)) ⊆ Subtype.val ⁻¹'
        (𝒰.traceProjection S (traceVertex S 𝒰 i)).val := fun i => by
    rw [GCovering.preimage_traceProjection]
    exact coe_traceFamily_subset_traceVertex S 𝒰 i
  have a : Smith.cohomologyMap (toNerveTripleMap R (empty_subset S) (coveringVertex 𝒰)
      (coe_coveringFamily_subset_coveringVertex 𝒰)) M n ≫
      Smith.cohomologyMap (Smith.tripleChainMap R
        (f := familyNerveMap (traceFamily (coveringFamily 𝒰) S) (coveringFamily 𝒰)
          (subsetInclusion S) (mapsTo_traceFamily _ S))
        (fun _ ht => familyNerveMap_mem_familyRelNerve _ _ (subsetInclusion S)
          (mapsTo_traceFamily _ S) (fun _ h => h) ht)
        (fun _ ht => familyNerveMap_mem_familyRelNerve _ _ (subsetInclusion S)
          (mapsTo_traceFamily _ S) (fun x _ => x.2) ht)
        (familyRelNerve_mono (traceFamily (coveringFamily 𝒰) S) (empty_subset univ))
        (familyRelNerve_mono (coveringFamily 𝒰) (empty_subset S))) M n =
      Smith.cohomologyMap (Smith.tripleChainMap R (f := toNerveMapAlong Subtype.val _ hg₁)
        (fun _ ht => toNerveMapAlong_mem_subnerve (hg := hg₁) hE ht)
        (fun _ ht => toNerveMapAlong_mem_subnerve (hg := hg₁) hU' ht)
        (familyRelNerve_mono (traceFamily (coveringFamily 𝒰) S) (empty_subset univ))
        (𝒰.subnerve_mono (k := .rel) (empty_subset S))) M n := by
    rw [← Smith.cohomologyMap_comp]
    exact congrArg (Smith.cohomologyMap · M n)
      (Smith.tripleChainMap_comp_eq R (hgf := fun _ => rfl) ..)
  have b := cohomologyMap_tripleChainMap_toNerveMapAlong_eq R M n
    (empty_subset (univ : Set (TopCat.of S))) (empty_subset S) (fun x _ => x.2)
    (empty_subset _) _ _ hg₁ hg₂
  have b' : hp.tripleCohomologyMap .rel (empty_subset univ) (empty_subset S) (fun x _ => x.2)
      (empty_subset _) M n ≫ Smith.cohomologyMap (Smith.tripleChainMap R
        (f := toNerveMapAlong id (traceVertex S 𝒰) (coe_traceFamily_subset_traceVertex S 𝒰))
        (fun _ ht => toNerveMapAlong_mem_subnerve (hg := hv) hEid ht)
        (fun _ ht => toNerveMapAlong_mem_subnerve (hg := hv) hUid ht)
        (familyRelNerve_mono (traceFamily (coveringFamily 𝒰) S) (empty_subset univ))
        ((traceCovering S 𝒰).subnerve_mono (k := .rel)
          (empty_subset (univ : Set (TopCat.of S))))) M n =
      Smith.cohomologyMap (Smith.tripleChainMap R (f := toNerveMapAlong Subtype.val _ hg₂)
        (fun _ ht => toNerveMapAlong_mem_subnerve (hg := hg₂) hE ht)
        (fun _ ht => toNerveMapAlong_mem_subnerve (hg := hg₂) hU' ht)
        (familyRelNerve_mono (traceFamily (coveringFamily 𝒰) S) (empty_subset univ))
        (𝒰.subnerve_mono (k := .rel) (empty_subset S))) M n := by
    change Smith.cohomologyMap _ M n ≫ _ = _
    rw [← Smith.cohomologyMap_comp]
    exact congrArg (Smith.cohomologyMap · M n)
      (Smith.tripleChainMap_comp_eq R (hgf := fun _ => rfl) ..)
  have c := Smith.cohomologyMap_comm (Smith.tripleShortComplexMap R
    (f := toNerveMapAlong id (traceVertex S 𝒰) (coe_traceFamily_subset_traceVertex S 𝒰))
    (fun _ ht => toNerveMapAlong_mem_subnerve (hg := hv) hEid ht)
    (fun _ ht => toNerveMapAlong_mem_subnerve (hg := hv) hUid ht)
    (familyRelNerve_mono (traceFamily (coveringFamily 𝒰) S) (empty_subset univ))
    ((traceCovering S 𝒰).subnerve_mono (k := .rel)
      (empty_subset (univ : Set (TopCat.of S))))).comm₁₂ M n
  dsimp only [Smith.tripleShortComplexMap, Smith.tripleShortComplex] at c
  have d : Smith.cohomologyMap (Smith.relChainComplexMap R
      (toNerveMapAlong id (traceVertex S 𝒰) (coe_traceFamily_subset_traceVertex S 𝒰))
      (L := familyRelNerve (traceFamily (coveringFamily 𝒰) S) ∅)
      (L' := (traceCovering S 𝒰).subnerve .rel ∅)
      (fun _ ht => toNerveMapAlong_mem_subnerve (hg := hv) hEid ht)) M n ≫
      Smith.cohomologyMap (Smith.tripleProjection (K := familyNerve
        (traceFamily (coveringFamily 𝒰) S)) R (L := ⊥)
        (L' := familyRelNerve (traceFamily (coveringFamily 𝒰) S) ∅) bot_le) M n =
      Smith.cohomologyMap (Smith.relChainComplexMap R (L := ⊥)
        (L' := (traceCovering S 𝒰).subnerve .rel ∅)
        (toNerveMapAlong id (traceVertex S 𝒰) (coe_traceFamily_subset_traceVertex S 𝒰))
        (fun _ h => (h : False).elim)) M n := by
    rw [Smith.tripleProjection, ← Smith.cohomologyMap_comp, Smith.relChainComplexMap_comp_eq R
      (hh := fun _ h => (h : False).elim)
      (hgf := fun v => congrArg _ (PreAbstractSimplicialComplex.SimplicialMap.id_apply v))]
  have r := toCohomologyIn_comp_cohomologyInMap (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    continuous_subtype_val (fun _ _ => rfl) (hBA := empty_subset (univ : Set (TopCat.of S)))
    (hBA' := empty_subset S) hp (fun x _ => x.2) (empty_subset _)
  rw [toCohomologyIn_cechToSingularIn_assoc, coveringTripleLeg, Category.assoc,
    familyTripleComparison_comp_innerPairπ S R M n (coveringFamily 𝒰) (iUnion_coveringFamily 𝒰),
    cohomologyInRestriction, Category.assoc, reassoc_of% r,
    ← Category.assoc (toCohomologyIn _ _ _ _ _), e1, Category.assoc,
    toCohomology_cechToSingular, ← traceVertex_comparison_eq S 𝒰 R M n,
    ← Category.assoc (Smith.cohomologyMap (toNerveTripleMap _ _ _ _) M n), a, b, ← b',
    Category.assoc, ← d]
  congr 1
  simp only [← Category.assoc]
  congr 2
  rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
  exact c

/-- **The comparison map for `(S, ∅)` and the comparison map of `S`**: the comparison map
`Ȟⁿ_Y(S; M) → Hⁿ(S, ∅; M)` followed by `Hⁿ(S, ∅) ≅ Hⁿ(S)` is the map `ρ : Ȟⁿ_Y(S) → Ȟⁿ(S)` of the
inclusion followed by the comparison map `Ȟⁿ(S; M) → Hⁿ(S; M)` of the space `S`. -/
theorem cechToSingularIn_comp_innerPairπ :
    cechToSingularIn Y R M n (empty_subset S) ≫ innerPairπ S R M n =
      cohomologyInRestriction R M n S ≫ cechToSingular (TopCat.of S) R M n := by
  refine colimit.hom_ext fun 𝒰 => ?_
  change toCohomologyIn .rel (empty_subset S) M n 𝒰 ≫ _ =
    toCohomologyIn .rel (empty_subset S) M n 𝒰 ≫ _
  exact toCohomologyIn_cechToSingularIn_innerPairπ S 𝒰 R M n

end Covering

end TopComb.Cech
