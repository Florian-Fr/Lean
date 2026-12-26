module

public import TopComb.HomologyInference.HomologyMaps
public import TopComb.Leray.Wegner
public import TopComb.Nerve.ConvexNerve
public import TopComb.Nerve.CoverMorphism
public import TopComb.Persistence.CorrespondenceInterleaving

/-!
# The persistent nerve theorem for convex covers

Let `B p`, for `p` in a preorder `P`, be an increasing family of subsets of a space `X`, and let
`A p i ⊆ X` be increasing in `p`, such that the sets `A p i` cover `B p`. The nerves of these covers
form a filtered simplicial complex.

* `IsNerveCover A B`: the family `A` covers the set `B`, and the two projections of Hatcher's
  homotopy colimit `Δ` of the cover, to `B` and to the realization of the nerve, are homotopy
  equivalences.
* `isNerveCover_of_isOpen_of_convex`: families of open convex sets in a normed space have this
  property. `isNerveCover_of_isCompact_of_convex`: so have finite families of compact convex sets in
  a finite-dimensional normed space.
* `exists_homotopyEquiv_inclusion_iff`: for two such covers with `A i ⊆ A' i`, the inclusion
  `B ⊆ B'` is a homotopy equivalence if and only if the inclusion of the nerves is.
* `persistentNerveIso`: **the persistent nerve theorem.** If all covers have the property, then the
  persistent homology of the family `B p` is isomorphic to the persistent homology of the nerves.

F. Chazal and S. Y. Oudot, *Towards persistence-based reconstruction in Euclidean spaces*,
arXiv:0712.2638, prove such a statement for balls about finitely many points of `ℝᵈ`.
-/

@[expose] public section

noncomputable section

open Set Metric CategoryTheory AlgebraicTopology AbstractSimplicialComplex
open TopComb.Nerve TopComb.Persistence
open scoped Classical ContinuousMap

universe u v w

namespace TopComb.HomologyInference

/-! ### The cover of a set by the nonempty members of a family -/

section Cover

variable {X ι : Type u} [TopologicalSpace X] {A A' : ι → Set X} {B B' : Set X}

omit [TopologicalSpace X] in
theorem mem_vertexSet_nerve {i : ι} :
    i ∈ vertexSet (PreAbstractSimplicialComplex.nerve univ A) ↔ (A i).Nonempty := by
  change {i} ∈ PreAbstractSimplicialComplex.nerve univ A ↔ _
  rw [PreAbstractSimplicialComplex.mem_nerve_iff]
  simp

variable (A B) in
/-- The nonempty sets of a family, as subsets of a set `B`. They are indexed by the vertices of the
nerve. -/
def restrictedCover (i : vertexSet (PreAbstractSimplicialComplex.nerve univ A)) : Set B :=
  Subtype.val ⁻¹' A i

omit [TopologicalSpace X] in
theorem restrictedCover_nonempty (h : ⋃ i, A i = B)
    (i : vertexSet (PreAbstractSimplicialComplex.nerve univ A)) :
    (restrictedCover A B i).Nonempty := by
  obtain ⟨x, hx⟩ := mem_vertexSet_nerve.1 i.2
  exact ⟨⟨x, h ▸ mem_iUnion.2 ⟨i, hx⟩⟩, hx⟩

omit [TopologicalSpace X] in
theorem iUnion_restrictedCover (h : ⋃ i, A i = B) : ⋃ i, restrictedCover A B i = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h.symm ▸ x.2 : (x : X) ∈ ⋃ i, A i)
  exact mem_iUnion.2 ⟨⟨i, mem_vertexSet_nerve.2 ⟨x, hi⟩⟩, hi⟩

omit [TopologicalSpace X] in
/-- The intersections of the sets of the restricted cover are the intersections of the sets of the
family. -/
theorem image_iInter_restrictedCover (h : ⋃ i, A i = B)
    {σ : Finset (vertexSet (PreAbstractSimplicialComplex.nerve univ A))} (hσ : σ.Nonempty) :
    Subtype.val '' (⋂ i ∈ σ, restrictedCover A B i) = ⋂ i ∈ σ, A i := by
  obtain ⟨j, hj⟩ := hσ
  ext y
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact mem_iInter₂.2 fun i hi => mem_iInter₂.1 hy i hi
  · intro hy
    exact ⟨⟨y, h ▸ mem_iUnion.2 ⟨j, mem_iInter₂.1 hy j hj⟩⟩,
      mem_iInter₂.2 fun i hi => mem_iInter₂.1 hy i hi, rfl⟩

omit [TopologicalSpace X] in
/-- The nerve of the restricted cover is the nerve of the family, as a complex on its vertices. -/
theorem nerve_restrictedCover (h : ⋃ i, A i = B) :
    (nerve (restrictedCover A B) (restrictedCover_nonempty h)).toPreAbstractSimplicialComplex =
      (onVertices (PreAbstractSimplicialComplex.nerve univ A)).toPreAbstractSimplicialComplex := by
  refine SetLike.ext fun σ => ?_
  refine AbstractSimplicialComplex.mem_nerve_iff.trans ?_
  rw [mem_onVertices, PreAbstractSimplicialComplex.mem_nerve_iff,
    and_iff_right (subset_univ _), Finset.image_nonempty]
  refine and_congr_right fun hσ => ?_
  rw [← image_nonempty (f := Subtype.val), image_iInter_restrictedCover h hσ]
  refine exists_congr fun x => ?_
  simp

/-- The identification of the nerve of the restricted cover with the nerve of the family. -/
def nerveVertexMap (h : ⋃ i, A i = B) : PreAbstractSimplicialComplex.SimplicialMap
    (nerve (restrictedCover A B) (restrictedCover_nonempty h)).toPreAbstractSimplicialComplex
    (onVertices (PreAbstractSimplicialComplex.nerve univ A)).toPreAbstractSimplicialComplex where
  toFun := id
  map_face' σ hσ := by
    rw [Finset.image_id]
    exact nerve_restrictedCover h ▸ hσ

/-- A simplicial map between equal complexes that is the identity on the vertices induces a homotopy
equivalence. -/
theorem exists_homotopyEquiv_realizationMap_of_eq {V : Type*} [DecidableEq V]
    {K L : AbstractSimplicialComplex V}
    (h : K.toPreAbstractSimplicialComplex = L.toPreAbstractSimplicialComplex)
    (φ : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex) (hφ : ⇑φ = id) :
    ∃ e : Realization K ≃ₕ Realization L, e.toFun = φ.realizationMap := by
  obtain rfl : K = L := by
    cases K
    cases L
    cases h
    rfl
  have : φ = PreAbstractSimplicialComplex.SimplicialMap.id _ :=
    DFunLike.coe_injective (by rw [hφ, PreAbstractSimplicialComplex.SimplicialMap.coe_id])
  exact ⟨.refl _, by
    rw [this, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id]; rfl⟩

theorem exists_homotopyEquiv_onVerticesMap_id {V : Type*} {K L : PreAbstractSimplicialComplex V}
    (h : K = L) (hid : ∀ σ ∈ K, σ.image id ∈ L) :
    ∃ e : Realization (onVertices K) ≃ₕ Realization (onVertices L),
      e.toFun = (onVerticesMap id hid).realizationMap := by
  subst h
  exact exists_homotopyEquiv_realizationMap_of_eq rfl _ rfl

/-- Hatcher's homotopy colimit of the cover of `B` by the nonempty sets `A i`. -/
abbrev CoverColimit (h : ⋃ i, A i = B) : Type u :=
  NerveHomotopyColimit (restrictedCover A B) (restrictedCover_nonempty h)

/-- The projection of the homotopy colimit of a cover to the space. -/
def colimitToSpace (h : ⋃ i, A i = B) : C(CoverColimit h, B) := NerveHomotopyColimit.projSpace _ _

/-- The projection of the homotopy colimit of a cover to the realization of the nerve. -/
def colimitToNerve (h : ⋃ i, A i = B) : C(CoverColimit h,
    Realization (onVertices (PreAbstractSimplicialComplex.nerve univ A))) :=
  (nerveVertexMap h).realizationMap.comp (NerveHomotopyColimit.projRealization _ _)

section Maps

variable (h : ⋃ i, A i = B) (h' : ⋃ i, A' i = B') (hA : ∀ i, A i ⊆ A' i)

omit [TopologicalSpace X] in
include h h' hA in
theorem subset_of_iUnion_eq : B ⊆ B' := h ▸ h' ▸ iUnion_mono hA

/-- The inclusion of the covered sets, for an inclusion of families of sets. -/
def coverInclusion : C(B, B') :=
  ⟨inclusion (subset_of_iUnion_eq h h' hA), continuous_inclusion _⟩

/-- The inclusion of a family of sets in a family of larger sets, as a morphism of covers. -/
def inclusionCoverMorphism : CoverMorphism (restrictedCover A B) (restrictedCover A' B') where
  base := coverInclusion h h' hA
  index i := ⟨i, mem_vertexSet_nerve.2 ((mem_vertexSet_nerve.1 i.2).mono (hA i))⟩
  mapsTo i _ hx := hA i hx

/-- The map of the homotopy colimits for the inclusion of a family in a family of larger sets. -/
def colimitMap : C(CoverColimit h, CoverColimit h') :=
  (inclusionCoverMorphism h h' hA).onColimit _ _

theorem colimitToSpace_comp_colimitMap : (colimitToSpace h').comp (colimitMap h h' hA) =
    (coverInclusion h h' hA).comp (colimitToSpace h) := rfl

omit [TopologicalSpace X] in
include hA in
/-- The nerve of a family of sets is contained in the nerve of a family of larger sets. -/
theorem image_id_mem_nerve :
    ∀ σ ∈ PreAbstractSimplicialComplex.nerve univ A,
      σ.image id ∈ PreAbstractSimplicialComplex.nerve univ A' := fun σ hσ => by
  rw [Finset.image_id]
  exact PreAbstractSimplicialComplex.nerve_mono_cover (fun i _ => hA i) hσ

theorem colimitToNerve_comp_colimitMap : (colimitToNerve h').comp (colimitMap h h' hA) =
    (onVerticesMap id (image_id_mem_nerve hA)).realizationMap.comp (colimitToNerve h) := by
  refine ContinuousMap.ext fun x => Subtype.ext ?_
  change ((nerveVertexMap h').realizationMap ((inclusionCoverMorphism h h' hA).onNerve
    (restrictedCover_nonempty h) (restrictedCover_nonempty h') x.coord)).val =
      ((onVerticesMap id (image_id_mem_nerve hA)).realizationMap
        ((nerveVertexMap h).realizationMap x.coord)).val
  simp only [CoverMorphism.onNerve, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    ← Finsupp.mapDomain_comp]
  rfl

end Maps

/-! ### Covers for which the nerve theorem holds -/

variable (A B) in
/-- A family `A` of subsets of `X` with union `B`, for which the projections of Hatcher's homotopy
colimit of the cover to `B` and to the realization of the nerve are homotopy equivalences. -/
structure IsNerveCover : Prop where
  iUnion_eq : ⋃ i, A i = B
  exists_toSpace : ∃ e : CoverColimit iUnion_eq ≃ₕ B, e.toFun = colimitToSpace iUnion_eq
  exists_toNerve : ∃ e : CoverColimit iUnion_eq ≃ₕ
    Realization (onVertices (PreAbstractSimplicialComplex.nerve univ A)),
      e.toFun = colimitToNerve iUnion_eq

/-- If the nonempty intersections of the sets of a family are contractible, then the projection of
the homotopy colimit to the realization of the nerve is a homotopy equivalence. -/
theorem exists_homotopyEquiv_colimitToNerve (h : ⋃ i, A i = B)
    (hgood : ∀ σ : Finset ι, σ.Nonempty → (⋂ i ∈ σ, A i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, A i)) :
    ∃ e : CoverColimit h ≃ₕ Realization (onVertices (PreAbstractSimplicialComplex.nerve univ A)),
      e.toFun = colimitToNerve h := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_projRealization (restrictedCover A B)
    (restrictedCover_nonempty h) fun σ hσ hne => by
      have h1 := image_iInter_restrictedCover h hσ
      have h2 : ⋂ i ∈ σ, A i = ⋂ i ∈ σ.image Subtype.val, A i := by simp
      have h3 := hne.image Subtype.val
      rw [h1, h2] at h3
      have := hgood _ (hσ.image _) h3
      exact ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
        (Homeomorph.setCongr (h1.trans h2))).contractibleSpace
  obtain ⟨e', he'⟩ := exists_homotopyEquiv_realizationMap_of_eq
    (nerve_restrictedCover h) (nerveVertexMap h) rfl
  refine ⟨e.trans e', ?_⟩
  rw [colimitToNerve, ← he, ← he']
  rfl

/-- **Two covers of this kind.** Let `A i ⊆ A' i` be families of sets for which the nerve theorem
holds, with unions `B ⊆ B'`. The inclusion of `B` in `B'` is a homotopy equivalence if and only if
the inclusion of the nerve of `A` in the nerve of `A'` is. -/
theorem exists_homotopyEquiv_inclusion_iff (h : IsNerveCover A B) (h' : IsNerveCover A' B')
    (hA : ∀ i, A i ⊆ A' i) :
    (∃ e : B ≃ₕ B', e.toFun = coverInclusion h.iUnion_eq h'.iUnion_eq hA) ↔
      ∃ e : Realization (onVertices (PreAbstractSimplicialComplex.nerve univ A)) ≃ₕ
        Realization (onVertices (PreAbstractSimplicialComplex.nerve univ A')),
        e.toFun = (onVerticesMap id (image_id_mem_nerve hA)).realizationMap := by
  have key {Y Y' : Type u} [TopologicalSpace Y] [TopologicalSpace Y']
      {q : C(CoverColimit h.iUnion_eq, Y)} {q' : C(CoverColimit h'.iUnion_eq, Y')} {f : C(Y, Y')}
      (hq : ∃ e : CoverColimit h.iUnion_eq ≃ₕ Y, e.toFun = q)
      (hq' : ∃ e : CoverColimit h'.iUnion_eq ≃ₕ Y', e.toFun = q')
      (hf : q'.comp (colimitMap h.iUnion_eq h'.iUnion_eq hA) = f.comp q) :
      (∃ e : CoverColimit h.iUnion_eq ≃ₕ CoverColimit h'.iUnion_eq,
        e.toFun = colimitMap h.iUnion_eq h'.iUnion_eq hA) ↔ ∃ e : Y ≃ₕ Y', e.toFun = f := by
    constructor
    · rintro ⟨e, he⟩
      obtain ⟨e', he'⟩ := hq'
      exact exists_homotopyEquiv_of_comp_right hq ⟨e.trans e', by rw [← hf, ← he, ← he']; rfl⟩
    · rintro ⟨e, he⟩
      obtain ⟨e', he'⟩ := hq
      exact exists_homotopyEquiv_of_comp_left hq' ⟨e'.trans e, by rw [hf, ← he, ← he']; rfl⟩
  exact (key h.exists_toSpace h'.exists_toSpace (colimitToSpace_comp_colimitMap _ _ hA)).symm.trans
    (key h.exists_toNerve h'.exists_toNerve (colimitToNerve_comp_colimitMap _ _ hA))

end Cover

/-! ### Convex covers -/

section Convex

variable {E ι : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : ι → Set E}

/-- **Open convex sets.** The nerve theorem, with the projections of the homotopy colimit, holds for
a family of open convex sets in a normed space. -/
theorem isNerveCover_of_isOpen_of_convex (hopen : ∀ i, IsOpen (A i))
    (hconv : ∀ i, Convex ℝ (A i)) : IsNerveCover A (⋃ i, A i) where
  iUnion_eq := rfl
  exists_toSpace := exists_homotopyEquiv_projSpace (restrictedCover A _)
    (fun i => (hopen i.1).preimage continuous_subtype_val) _ (iUnion_restrictedCover rfl)
  exists_toNerve := exists_homotopyEquiv_colimitToNerve rfl fun _ _ hne =>
    (convex_iInter₂ fun i _ => hconv i).contractibleSpace hne

/-- If `j ∘ p` is a homotopy equivalence and `j` has a left inverse, then `p` is a homotopy
equivalence. -/
theorem exists_homotopyEquiv_of_comp_of_leftInverse {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {p : C(X, Y)} {j : C(Y, Z)} {r : C(Z, Y)}
    (hr : r.comp j = ContinuousMap.id Y) (h : ∃ e : X ≃ₕ Z, e.toFun = j.comp p) :
    ∃ e : X ≃ₕ Y, e.toFun = p := by
  obtain ⟨e, he⟩ := h
  refine ⟨⟨p, e.invFun.comp j, ?_, ?_⟩, rfl⟩
  · have := e.left_inv
    rwa [he, ← ContinuousMap.comp_assoc] at this
  · have h1 := ((ContinuousMap.Homotopic.refl r).comp e.right_inv).comp
      (ContinuousMap.Homotopic.refl j)
    rw [he] at h1
    have h2 : (r.comp ((j.comp p).comp e.invFun)).comp j =
        (r.comp j).comp (p.comp (e.invFun.comp j)) := rfl
    rwa [h2, hr, ContinuousMap.id_comp, ContinuousMap.comp_id, hr] at h1

variable [FiniteDimensional ℝ E] [Finite ι]

/-- **Compact convex sets.** The nerve theorem, with the projections of the homotopy colimit, holds
for a finite family of compact convex sets in a finite-dimensional normed space. -/
theorem isNerveCover_of_isCompact_of_convex (hcomp : ∀ i, IsCompact (A i))
    (hconv : ∀ i, Convex ℝ (A i)) : IsNerveCover A (⋃ i, A i) := by
  have hN := exists_homotopyEquiv_colimitToNerve (A := A) rfl fun _ _ hne =>
    (convex_iInter₂ fun i _ => hconv i).contractibleSpace hne
  refine ⟨rfl, ?_, hN⟩
  -- open neighbourhoods of the sets with the same nerve, whose union retracts to the union
  have hB : IsCompact (⋃ i, A i) := isCompact_iUnion hcomp
  obtain ⟨U, hU, hBU, r, hr, hrB⟩ := (isENR_iUnion_of_convex (fun i => (hcomp i).isClosed)
    hconv).exists_retraction_of_isClosed hB.isClosed
  obtain ⟨ε₁, hε₁, h₁⟩ := hB.exists_thickening_subset_open hU hBU
  obtain ⟨ε₂, hε₂, h₂⟩ := Leray.exists_forall_nerveFaces_eq hcomp
  let δ := min ε₁ ε₂
  have hδ : 0 < δ := lt_min hε₁ hε₂
  let A' : ι → Set E := fun i => thickening δ (A i)
  have hAA' (i : ι) : A i ⊆ A' i := self_subset_thickening hδ _
  have h' : IsNerveCover A' (⋃ i, A' i) :=
    isNerveCover_of_isOpen_of_convex (fun _ => isOpen_thickening) fun i => (hconv i).thickening _
  have hnerve : PreAbstractSimplicialComplex.nerve univ A =
      PreAbstractSimplicialComplex.nerve univ A' := by
    have h3 := h₂ A' hAA' fun i => thickening_mono (min_le_right _ _) _
    refine SetLike.ext fun σ => ?_
    rw [PreAbstractSimplicialComplex.mem_nerve_iff, PreAbstractSimplicialComplex.mem_nerve_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    exact (Set.ext_iff.1 h3 σ).symm
  have hB' : ⋃ i, A' i ⊆ U := by
    refine (iUnion_subset fun i => ?_).trans h₁
    exact (thickening_subset_of_subset _ (subset_iUnion A i)).trans
      (thickening_mono (min_le_left _ _) _)
  -- the map of the homotopy colimits is a homotopy equivalence
  have hmap : ∃ e : CoverColimit (A := A) rfl ≃ₕ CoverColimit h'.iUnion_eq,
      e.toFun = colimitMap rfl h'.iUnion_eq hAA' := by
    refine exists_homotopyEquiv_of_comp_left h'.exists_toNerve ?_
    obtain ⟨e, he⟩ := hN
    obtain ⟨e', he'⟩ := exists_homotopyEquiv_onVerticesMap_id hnerve (image_id_mem_nerve hAA')
    exact ⟨e.trans e', by rw [colimitToNerve_comp_colimitMap, ← he, ← he']; rfl⟩
  refine exists_homotopyEquiv_of_comp_of_leftInverse (j := coverInclusion rfl h'.iUnion_eq hAA')
    (r := ⟨fun x => r ⟨x, hB' x.2⟩, hr.comp (continuous_inclusion hB')⟩) ?_ ?_
  · exact ContinuousMap.ext fun x => hrB ⟨x, _⟩ x.2
  · obtain ⟨e, he⟩ := hmap
    obtain ⟨e', he'⟩ := h'.exists_toSpace
    exact ⟨e.trans e', by rw [← colimitToSpace_comp_colimitMap, ← he, ← he']; rfl⟩

end Convex

/-! ### Persistent homology -/

section Persistent

variable {P : Type*} [Preorder P] {X ι : Type u} [TopologicalSpace X]

/-- An increasing family of subsets of a topological space, as a functor. -/
def filteredSet (B : P → Set X) (hB : Monotone B) : P ⥤ TopCat.{u} where
  obj p := TopCat.of (B p)
  map a := TopCat.ofHom ⟨inclusion (hB (leOfHom a)), continuous_inclusion _⟩

variable {A : P → ι → Set X} {B : P → Set X}

omit [TopologicalSpace X] in
theorem monotone_nerve (hA : Monotone A) :
    Monotone fun p => PreAbstractSimplicialComplex.nerve univ (A p) :=
  fun _ _ hpq => PreAbstractSimplicialComplex.nerve_mono_cover fun i _ => hA hpq i

variable (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
  [CategoryWithHomology C] (R : C) (i : ℕ)

omit [Limits.HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C] in
theorem comp_inv_comp_eq {D D' S S' N N' : C} {s : D ⟶ S} {s' : D' ⟶ S'} [IsIso s] [IsIso s']
    {n : D ⟶ N} {n' : D' ⟶ N'} {m : D ⟶ D'} {f : S ⟶ S'} {g : N ⟶ N'} (h : m ≫ s' = s ≫ f)
    (h' : m ≫ n' = n ≫ g) : f ≫ inv s' ≫ n' = (inv s ≫ n) ≫ g := by
  rw [Category.assoc, IsIso.eq_inv_comp, ← reassoc_of% h, IsIso.hom_inv_id_assoc, h']

/-- The isomorphism of the homology of a set with the homology of the nerve of a cover for which the
nerve theorem holds: the composite of the projections of the homotopy colimit. -/
def nerveHomologyIso {A : ι → Set X} {B : Set X} (h : IsNerveCover A B) :
    ((singularHomologyFunctor C i).obj R).obj (TopCat.of B) ≅
      ((singularHomologyFunctor C i).obj R).obj
        (TopCat.of (Realization (onVertices (PreAbstractSimplicialComplex.nerve univ A)))) :=
  (@asIso _ _ _ _ _ (isIso_singularHomologyMap C R i h.exists_toSpace)).symm ≪≫
    @asIso _ _ _ _ _ (isIso_singularHomologyMap C R i h.exists_toNerve)

/-- The isomorphisms with the homology of the nerve are natural for inclusions. -/
theorem nerveHomologyIso_naturality {A A' : ι → Set X} {B B' : Set X} (h : IsNerveCover A B)
    (h' : IsNerveCover A' B') (hA : ∀ i, A i ⊆ A' i) :
    ((singularHomologyFunctor C i).obj R).map
        (TopCat.ofHom (coverInclusion h.iUnion_eq h'.iUnion_eq hA)) ≫
        (nerveHomologyIso C R i h').hom =
      (nerveHomologyIso C R i h).hom ≫ ((singularHomologyFunctor C i).obj R).map
        (realizationHom id (image_id_mem_nerve hA)) := by
  have h3 := congrArg (fun f => ((singularHomologyFunctor C i).obj R).map (TopCat.ofHom f))
    (colimitToSpace_comp_colimitMap h.iUnion_eq h'.iUnion_eq hA)
  have h4 := congrArg (fun f => ((singularHomologyFunctor C i).obj R).map (TopCat.ofHom f))
    (colimitToNerve_comp_colimitMap h.iUnion_eq h'.iUnion_eq hA)
  simp only [TopCat.ofHom_comp, CategoryTheory.Functor.map_comp] at h3 h4
  have := isIso_singularHomologyMap C R i h.exists_toSpace
  have := isIso_singularHomologyMap C R i h'.exists_toSpace
  exact comp_inv_comp_eq C h3 h4

/-- **The persistent nerve theorem.** Let `B p` be an increasing family of subsets of a space, and
let the sets `A p i`, increasing in `p`, cover `B p`. If the nerve theorem holds for these covers
with the projections of the homotopy colimits, for example if the sets are open and convex, or
compact, convex and finite in number, then the persistent homology of `B` is isomorphic to the
persistent homology of the filtered nerve. -/
def persistentNerveIso (hA : Monotone A) (hB : Monotone B) (h : ∀ p, IsNerveCover (A p) (B p)) :
    filteredSet B hB ⋙ (singularHomologyFunctor C i).obj R ≅
      persistentHomology (fun p => PreAbstractSimplicialComplex.nerve univ (A p))
        (monotone_nerve hA) C R i :=
  NatIso.ofComponents (fun p => nerveHomologyIso C R i (h p)) fun {p q} a =>
    nerveHomologyIso_naturality C R i (h p) (h q) (hA (leOfHom a))

end Persistent

end TopComb.HomologyInference
