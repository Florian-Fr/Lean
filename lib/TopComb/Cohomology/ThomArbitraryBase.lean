module

public import TauCeti.Topology.VectorBundle.Thom.Bijective
public import TopComb.Cohomology.FieldDirectedUnion

/-!
# The Thom isomorphism over an arbitrary base, field coefficients

TauCeti proves the Thom isomorphism `Hᵖ(B; M) ≅ Hᵖ⁺ʳ(E, E₀; M)`, `a ↦ π^*a ⌣ u`, for a real
vector bundle of rank `r ≥ 2` whose base is covered by finitely many trivializing open sets
(`TauCeti.IsThomClass.bijective_thomMap_of_biUnion_eq_univ`), by Mayer–Vietoris over the
trivializing sets. This file passes to an arbitrary base when the coefficients are a field `k`
(and the values any `k`-module `M`), by the colimit argument of Milnor and Stasheff (§10): the
base is the directed union of the finite unions of trivializing sets, singular homology has
compact supports, and over a field cohomology of such a union is the limit of the cohomology of the
members (`TopComb.existsUnique_singularCohomology_of_directedUnion_field`).

* `TopComb.bijective_pullbackCup_of_iUnion_field`: for a map `q : X → Y`, a subset `Z ⊆ X` and a
  class `u ∈ Hⁿ(X, Z; k)`, if `a ↦ q^*a ⌣ u` is bijective over every finite union of the members
  of an open cover of `Y` (with values in the pairs `(q⁻¹W, q⁻¹W ∩ Z)`), it is bijective over `Y`.
* `TopComb.IsThomClass.bijective_thomMap_of_field`: **the Thom isomorphism over an arbitrary
  base**, field coefficients.

This is the form of the Thom isomorphism used for the Borel construction `X_G = EG ×_G X` of a
discrete group (T. tom Dieck, *Transformation Groups*, de Gruyter 1987, III.(1.10), p. 180), whose
base is an infinite complex.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology Set Bundle Module TauCeti

universe w

namespace TopComb

section Cover

variable {k : Type w} [Field k] (M : ModuleCat.{w} k) {X Y : TopCat.{w}} (q : X ⟶ Y) (Z : Set X)
  {ι : Type w} (V : ι → Set Y)

/-- The finite unions of the members of a cover, as a diagram of spaces. -/
private def baseDiagram : Finset ι ⥤ TopCat.{w} where
  obj s := TopCat.of ↥(⋃ i ∈ s, V i)
  map f := TopCat.ofHom (ContinuousMap.inclusion
    (biUnion_subset_biUnion_left (Finset.coe_subset.2 f.le)))
  map_id _ := TopCat.ext fun _ ↦ rfl
  map_comp _ _ := TopCat.ext fun _ ↦ rfl

/-- The inclusions of the finite unions into the whole space (as the subspace `univ`). -/
private def baseCocone : Cocone (baseDiagram V) where
  pt := TopCat.of ↥(univ : Set Y)
  ι :=
    { app s := TopCat.ofHom (ContinuousMap.inclusion (subset_univ (⋃ i ∈ s, V i)))
      naturality _ _ _ := TopCat.ext fun _ ↦ rfl }

/-- The map of pairs over `S ⊆ T`. -/
abbrev coverPairMap {S T : Set Y} (h : S ⊆ T) :
    TopPair.ofInclusion (inter_subset_left : q ⁻¹' S ∩ Z ⊆ q ⁻¹' S) ⟶
      TopPair.ofInclusion (inter_subset_left : q ⁻¹' T ∩ Z ⊆ q ⁻¹' T) :=
  TopPair.ofInclusionMap _ _ (ContinuousMap.inclusion (preimage_mono h))
    fun _ hx ↦ ⟨h hx.1, hx.2⟩

/-- The map of ambient spaces of `coverPairMap` is the inclusion. -/
theorem coverPairMap_fst {S T : Set Y} (h : S ⊆ T) :
    TopPair.Hom.fst (coverPairMap q Z h) =
      TopCat.ofHom (ContinuousMap.inclusion (preimage_mono h)) :=
  TopPair.ofInclusionMap_fst _ _

/-- `coverPairMap` is the inclusion on points of the ambient spaces. -/
theorem coverPairMap_fst_apply {S T : Set Y} (h : S ⊆ T) (x : ↥(q ⁻¹' S)) :
    (TopPair.Hom.fst (coverPairMap q Z h) x).1 = x.1 := by
  rw [coverPairMap_fst]; rfl

/-- `coverPairMap` is the inclusion on points of the subspaces. -/
theorem coverPairMap_snd_apply {S T : Set Y} (h : S ⊆ T) (x : ↥(q ⁻¹' S ∩ Z)) :
    (TopPair.Hom.snd (coverPairMap q Z h) x).1 = x.1 :=
  TopPair.ofInclusionMap_snd_apply _ _ _

/-- The maps of pairs over `S ⊆ T ⊆ U` compose. -/
theorem coverPairMap_comp {S T U : Set Y} (h : S ⊆ T) (h' : T ⊆ U) :
    coverPairMap q Z h ≫ coverPairMap q Z h' = coverPairMap q Z (h.trans h') :=
  TopPair.hom_ext_of_fst _ (by
    rw [TopPair.Hom.fst_comp, coverPairMap_fst, coverPairMap_fst, coverPairMap_fst]; rfl)

/-- The map of pairs over `S ⊆ S` is the identity. -/
theorem coverPairMap_self {S : Set Y} : coverPairMap q Z (subset_refl S) = 𝟙 _ :=
  TopPair.hom_ext_of_fst _ (by rw [coverPairMap_fst, TopPair.Hom.fst_id]; rfl)

/-- The pairs over the finite unions of the members of a cover. -/
private def pairDiagram : Finset ι ⥤ TopPair.{w} where
  obj s := TopPair.ofInclusion
    (inter_subset_left : q ⁻¹' (⋃ i ∈ s, V i) ∩ Z ⊆ q ⁻¹' (⋃ i ∈ s, V i))
  map f := coverPairMap q Z (biUnion_subset_biUnion_left (Finset.coe_subset.2 f.le))
  map_id _ := coverPairMap_self q Z
  map_comp _ _ := (coverPairMap_comp q Z _ _).symm

/-- The inclusions of the pairs over the finite unions into the pair over `univ`. -/
private def pairCocone : Cocone (pairDiagram q Z V) where
  pt := TopPair.ofInclusion (inter_subset_left : q ⁻¹' (univ : Set Y) ∩ Z ⊆ q ⁻¹' univ)
  ι :=
    { app s := coverPairMap q Z (subset_univ (⋃ i ∈ s, V i))
      naturality _ t f := (coverPairMap_comp q Z
        (biUnion_subset_biUnion_left (Finset.coe_subset.2 f.le))
        (subset_univ (⋃ i ∈ t, V i))).trans (Category.comp_id _).symm }

variable {V}

/-- A compact subset of `Y` lies in a finite union of members of an open cover. -/
private theorem exists_finset_of_isCompact (hVo : ∀ i, IsOpen (V i)) (hV : ⋃ i, V i = univ)
    {K : Set Y} (hK : IsCompact K) : ∃ s : Finset ι, K ⊆ ⋃ i ∈ s, V i :=
  hK.elim_finite_subcover V hVo (hV ▸ subset_univ K)

/-- The inclusion of a subset into a larger one, as a map of spaces. -/
abbrev coverBaseMap {S T : Set Y} (h : S ⊆ T) : TopCat.of ↥S ⟶ TopCat.of ↥T :=
  TopCat.ofHom (ContinuousMap.inclusion h)

/-- The inclusions of `S ⊆ T ⊆ U` compose. -/
theorem coverBaseMap_comp {S T U : Set Y} (h : S ⊆ T) (h' : T ⊆ U) :
    coverBaseMap h ≫ coverBaseMap h' = coverBaseMap (h.trans h') :=
  TopCat.ext fun _ ↦ rfl

/-- Classes on the pairs over the finite unions, compatible under restriction, extend uniquely. -/
theorem existsUnique_coverPair (hVo : ∀ i, IsOpen (V i)) (hV : ⋃ i, V i = univ) (m : ℕ)
    (y : ∀ s : Finset ι, (TopPair.ofInclusion (inter_subset_left :
      q ⁻¹' (⋃ i ∈ s, V i) ∩ Z ⊆ q ⁻¹' (⋃ i ∈ s, V i))).singularCohomology
        (ModuleCat.of k k) k M m)
    (hy : ∀ {s t : Finset ι} (hst : s ⊆ t), TopPair.singularCohomologyMap
      (coverPairMap q Z (biUnion_subset_biUnion_left (Finset.coe_subset.2 hst))) m (y t) = y s) :
    ∃! x : (TopPair.ofInclusion (inter_subset_left :
        q ⁻¹' (univ : Set Y) ∩ Z ⊆ q ⁻¹' univ)).singularCohomology (ModuleCat.of k k) k M m,
      ∀ s, TopPair.singularCohomologyMap (coverPairMap q Z (subset_univ (⋃ i ∈ s, V i))) m x =
        y s := by
  refine existsUnique_singularCohomology_of_directedUnion_field M (pairCocone q Z V)
    (fun s ↦ by
      erw [coverPairMap_fst q Z (subset_univ (⋃ i ∈ s, V i))]
      exact IsEmbedding.inclusion (preimage_mono (subset_univ _)))
    (fun K hK ↦ ?_) (fun K hK ↦ ?_) m y (fun f ↦ hy f.le)
  · obtain ⟨s, hs⟩ := exists_finset_of_isCompact hVo hV
      (hK.image (q.hom.continuous.comp continuous_subtype_val))
    exact ⟨s, fun x hx ↦ ⟨⟨x.1, hs ⟨x, hx, rfl⟩⟩,
      Subtype.ext (coverPairMap_fst_apply q Z (subset_univ _) _)⟩⟩
  · obtain ⟨s, hs⟩ := exists_finset_of_isCompact hVo hV
      (hK.image (q.hom.continuous.comp continuous_subtype_val))
    exact ⟨s, fun x hx ↦ ⟨⟨x.1, hs ⟨x, hx, rfl⟩, x.2.2⟩,
      Subtype.ext (coverPairMap_snd_apply q Z (subset_univ _) _)⟩⟩

/-- Classes on the finite unions, compatible under restriction, extend uniquely. -/
theorem existsUnique_coverBase (hVo : ∀ i, IsOpen (V i)) (hV : ⋃ i, V i = univ) (p : ℕ)
    (a : ∀ s : Finset ι, (TopCat.of ↥(⋃ i ∈ s, V i)).singularCohomology (ModuleCat.of k k) k M p)
    (ha : ∀ {s t : Finset ι} (hst : s ⊆ t), TopCat.singularCohomologyMap
      (coverBaseMap (biUnion_subset_biUnion_left (Finset.coe_subset.2 hst))) p (a t) = a s) :
    ∃! x : (TopCat.of ↥(univ : Set Y)).singularCohomology (ModuleCat.of k k) k M p,
      ∀ s, TopCat.singularCohomologyMap (coverBaseMap (subset_univ (⋃ i ∈ s, V i))) p x = a s := by
  refine existsUnique_singularCohomology_of_directedUnion_field' M (baseCocone V)
    (fun s ↦ IsEmbedding.inclusion (subset_univ _)) (fun K hK ↦ ?_) p a (fun f ↦ ha f.le)
  obtain ⟨s, hs⟩ := exists_finset_of_isCompact hVo hV (hK.image continuous_subtype_val)
  exact ⟨s, fun x hx ↦ ⟨⟨x.1, hs ⟨x, hx, rfl⟩⟩, rfl⟩⟩

variable (V)

/-- **`a ↦ q^*a ⌣ u` is bijective over an arbitrary base if it is over the finite unions of an open
cover, field coefficients.** Let `q : X → Y` be a map, `Z ⊆ X`, `u ∈ Hⁿ(X, Z; k)` with `k` a field,
and let `V` be an open cover of `Y`. If for every finite union `W` of members of `V` the map
`Hᵖ(W; M) → Hᵐ(q⁻¹W, q⁻¹W ∩ Z; M)`, `a ↦ q^*a ⌣ u` (`TopCat.pullbackCupRestrict`), is bijective,
then so is `Hᵖ(Y; M) → Hᵐ(X, Z; M)`, `a ↦ q^*a ⌣ u`. -/
theorem bijective_pullbackCup_of_iUnion_field (hVo : ∀ i, IsOpen (V i)) (hV : ⋃ i, V i = univ)
    {n p m : ℕ} (h : p + n = m)
    (u : (TopPair.ofSubset Z).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n)
    (hfin : ∀ s : Finset ι,
      Function.Bijective (TopCat.pullbackCupRestrict q Z M (⋃ i ∈ s, V i) n p m h u)) :
    Function.Bijective ((TopPair.ofSubset Z).pullbackCup M q n p m h u) := by
  refine (TopCat.bijective_pullbackCupRestrict_univ_iff q Z M h u).1 ?_
  set Φ := TopCat.pullbackCupRestrict q Z M univ n p m h u
  -- Restriction from `univ` to the finite unions commutes with the maps `Φ`.
  have hnat (s : Finset ι) (a) :
      TopCat.pullbackCupRestrict q Z M (⋃ i ∈ s, V i) n p m h u
          (TopCat.singularCohomologyMap (coverBaseMap (subset_univ (⋃ i ∈ s, V i))) p a) =
        TopPair.singularCohomologyMap (coverPairMap q Z (subset_univ (⋃ i ∈ s, V i))) m (Φ a) :=
    TopCat.pullbackCupRestrict_naturality q Z M (subset_univ _) h u a
  have hbase {s t : Finset ι} (hst : s ⊆ t)
      (a : (TopCat.of ↥(univ : Set Y)).singularCohomology (ModuleCat.of k k) k M p) :
      TopCat.singularCohomologyMap (coverBaseMap (biUnion_subset_biUnion_left
        (Finset.coe_subset.2 hst))) p
          (TopCat.singularCohomologyMap (coverBaseMap (subset_univ (⋃ i ∈ t, V i))) p a) =
        TopCat.singularCohomologyMap (coverBaseMap (subset_univ (⋃ i ∈ s, V i))) p a := by
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, coverBaseMap_comp]
  have hpair {s t : Finset ι} (hst : s ⊆ t) (z : (TopPair.ofInclusion (inter_subset_left :
      q ⁻¹' (univ : Set Y) ∩ Z ⊆ q ⁻¹' univ)).singularCohomology (ModuleCat.of k k) k M m) :
      TopPair.singularCohomologyMap (coverPairMap q Z (biUnion_subset_biUnion_left
        (Finset.coe_subset.2 hst))) m
          (TopPair.singularCohomologyMap (coverPairMap q Z (subset_univ (⋃ i ∈ t, V i))) m z) =
        TopPair.singularCohomologyMap (coverPairMap q Z (subset_univ (⋃ i ∈ s, V i))) m z := by
    rw [← TopPair.singularCohomologyMap_comp_apply, coverPairMap_comp]
  constructor
  · -- Injectivity: classes with the same image restrict to the same classes on every finite
    -- union, by injectivity there, so they agree by uniqueness of extensions.
    intro a b hab
    have hres (s : Finset ι) :
        TopCat.singularCohomologyMap (coverBaseMap (subset_univ (⋃ i ∈ s, V i))) p a =
          TopCat.singularCohomologyMap (coverBaseMap (subset_univ (⋃ i ∈ s, V i))) p b :=
      (hfin s).1 ((hnat s a).trans ((congrArg _ hab).trans (hnat s b).symm))
    obtain ⟨_, _, huniq⟩ := existsUnique_coverBase M hVo hV p
      (fun s ↦ TopCat.singularCohomologyMap (coverBaseMap (subset_univ (⋃ i ∈ s, V i))) p b)
      (fun hst ↦ hbase hst b)
    exact (huniq a hres).trans (huniq b fun _ ↦ rfl).symm
  · -- Surjectivity: the preimages of the restrictions of `y` on the finite unions are compatible,
    -- so they extend to a class `a`, and `Φ a` restricts like `y`.
    intro y
    set ys := fun s : Finset ι ↦
      TopPair.singularCohomologyMap (coverPairMap q Z (subset_univ (⋃ i ∈ s, V i))) m y
    choose a ha using fun s ↦ (hfin s).2 (ys s)
    have hcompat {s t : Finset ι} (hst : s ⊆ t) : TopCat.singularCohomologyMap
        (coverBaseMap (biUnion_subset_biUnion_left (Finset.coe_subset.2 hst))) p (a t) = a s := by
      refine (hfin s).1 ?_
      rw [TopCat.pullbackCupRestrict_naturality q Z M _ h u (a t), ha, ha]
      exact hpair hst y
    obtain ⟨x, hx, -⟩ := existsUnique_coverBase M hVo hV p a hcompat
    refine ⟨x, ?_⟩
    obtain ⟨_, _, huniq⟩ := existsUnique_coverPair M q Z hVo hV m ys (fun hst ↦ hpair hst y)
    exact (huniq (Φ x) fun s ↦ by rw [← hnat, hx, ha]).trans (huniq y fun _ ↦ rfl).symm

end Cover

section Thom

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E] {k : Type w} [Field k] (M : ModuleCat.{w} k)

/-- **The Thom isomorphism over an arbitrary base, field coefficients.** Let `E → B` be a real
vector bundle of rank `r ≥ 2` over any base, and `u ∈ Hʳ(E, E₀; k)` a Thom class with coefficients
in a field `k`. Then the Thom map `a ↦ π^*a ⌣ u` is bijective from `Hᵖ(B; M)` onto
`Hᵖ⁺ʳ(E, E₀; M)`, for every degree `p` and every `k`-module `M`. -/
theorem IsThomClass.bijective_thomMap_of_field (hF : 2 ≤ finrank ℝ F)
    {u : (thomPair F E).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) (finrank ℝ F)}
    (hu : IsThomClass F E u) {p m : ℕ} (h : p + finrank ℝ F = m) :
    Function.Bijective (thomMap F E M (finrank ℝ F) p m h u) := by
  rw [thomMap_def, thomPairProj_def]
  refine bijective_pullbackCup_of_iUnion_field M
    (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) (zeroSectionCompl F E)
    (fun b : B ↦ (trivializationAt F E b).baseSet)
    (fun b ↦ (trivializationAt F E b).open_baseSet)
    (eq_univ_of_forall fun b ↦ mem_iUnion.2 ⟨b, FiberBundle.mem_baseSet_trivializationAt' b⟩) h u
    fun s ↦ hu.bijective_pullbackCupRestrict_biUnion M hF s
      (fun b _ ↦ (trivializationAt F E b).open_baseSet)
      (fun b _ ↦ ⟨trivializationAt F E b, inferInstance, subset_rfl⟩) h

end Thom

end TopComb
