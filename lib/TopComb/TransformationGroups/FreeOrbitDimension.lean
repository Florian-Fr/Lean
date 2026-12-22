module

public import TopComb.Dimension.OrbitSpace
public import TopComb.Dimension.EmptyInterior
public import TopComb.TransformationGroups.FreeActionBundle
public import TopComb.TransformationGroups.LieRank

/-!
# Dimension of inverse images under an orbit map

For a single orbit type, a bundle chart restricts to a product over any
subset of the orbit space. This gives an upper bound for the covering
dimension of the inverse image by adding the dimension of an orbit to
that of the subset. For a free action the fiber is the group itself.
Even when the bundle is nontrivial the inverse image has the same covering
dimension as the product. Local Euclidean charts in the base then give
the matching lower bound, also for countable locally closed covers.
If instead the total space is a manifold, slices of free actions of
infinite compact Lie groups have empty interior and strictly lower dimension.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace MulAction

namespace TopComb

section Bundle

variable {X Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]
  {p : X → Y}

/-- Restriction of a bundle chart to any subspace of the base. Both
domains have the relative topology, even if the subspace is not open. -/
def BundleChart.preimageHomeomorph (φ : BundleChart F p) (hp : Continuous p) (B : Set Y) :
    ((Subtype.val : p ⁻¹' B → X) ⁻¹' (p ⁻¹' φ.base)) ≃ₜ
      ((Subtype.val : B → Y) ⁻¹' φ.base) × F where
  toFun x := (⟨⟨p x.val.val, x.val.property⟩, x.property⟩, (φ.inv x.val.val x.property).1)
  invFun y :=
    ⟨⟨φ (y.2, ⟨y.1.val.val, y.1.property⟩), by
      rw [mem_preimage, φ.proj_apply]
      exact y.1.val.property⟩, φ.apply_mem _⟩
  left_inv x := by
    refine Subtype.ext (Subtype.ext ((φ.inv_eq_iff x.property).mp ?_))
    exact Prod.ext rfl (Subtype.ext (φ.coe_inv_snd _ _))
  right_inv y := by
    refine Prod.ext (Subtype.ext (Subtype.ext (φ.proj_apply _))) ?_
    exact congrArg Prod.fst (φ.inv_apply _ _)
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact ((hp.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
        _).subtype_mk _
    · exact continuous_fst.comp (φ.continuous_inv.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x => x.property))
  continuous_invFun := by
    exact ((φ.continuous_apply.comp (continuous_snd.prodMk
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
        _))).subtype_mk _).subtype_mk _

variable (hp : Continuous p) (hc : ∀ y, ∃ φ : BundleChart F p, y ∈ φ.base)
  {n d : ℕ} (hF : ∀ z : F, IsLocallyEuclideanAt z d)

include hp hc hF

/-- The inverse image of an arbitrary set under a bundle projection with a
`d`-manifold as fiber has dimension at most the dimension of the set plus `d`. -/
theorem coveringDim_preimage_le_add_of_bundleCharts [MetrizableSpace X] [MetrizableSpace Y]
    (B : Set Y) : coveringDim (p ⁻¹' B) ≤ coveringDim B + d := by
  refine coveringDim_le_add_of_forall_exists_prod (fun z => ⟨d, le_rfl, hF z⟩) fun x => ?_
  obtain ⟨φ, hx⟩ := hc (p x.val)
  exact ⟨_, _, (φ.isOpen_base.preimage hp).preimage continuous_subtype_val, hx,
    ⟨φ.preimageHomeomorph hp B⟩⟩

/-- Local dimensions add in the inverse image of a locally Euclidean
subspace under a bundle with manifold fiber. -/
theorem isLocallyEuclideanAt_preimage_of_bundleCharts {B : Set Y}
    (hB : ∀ y : B, IsLocallyEuclideanAt y n) (x : p ⁻¹' B) :
    IsLocallyEuclideanAt x (n + d) := by
  obtain ⟨φ, hx⟩ := hc (p x.val)
  let U := (Subtype.val : p ⁻¹' B → X) ⁻¹' (p ⁻¹' φ.base)
  let V := (Subtype.val : B → Y) ⁻¹' φ.base
  have hu : IsOpen U := (φ.isOpen_base.preimage hp).preimage continuous_subtype_val
  have hv : IsOpen V := φ.isOpen_base.preimage continuous_subtype_val
  let e := φ.preimageHomeomorph hp B
  let u : U := ⟨x, hx⟩
  have h₁ : IsLocallyEuclideanAt (e u).1 n :=
    (hB (e u).1.val).of_map hv.isOpenEmbedding_subtypeVal
  have h₂ : IsLocallyEuclideanAt (e u) (n + d) := h₁.prod (hF _)
  exact (h₂.of_map e.isOpenEmbedding).map hu.isOpenEmbedding_subtypeVal

omit hF in
/-- Local triviality suffices to identify the covering dimension with that
of a product. This remains true after restriction to any base subspace. -/
theorem coveringDim_preimage_eq_prod_of_bundleCharts [MetrizableSpace X] [MetrizableSpace Y]
    [MetrizableSpace F] (B : Set Y) : coveringDim (p ⁻¹' B) = coveringDim (B × F) := by
  let U (φ : BundleChart F p) := (Subtype.val : p ⁻¹' B → X) ⁻¹' (p ⁻¹' φ.base)
  let V (φ : BundleChart F p) := (Subtype.val : B → Y) ⁻¹' φ.base
  let j (φ : BundleChart F p) : V φ × F → B × F := Prod.map Subtype.val id
  have hj (φ) : IsOpenEmbedding (j φ) :=
    (φ.isOpen_base.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal.prodMap
      IsOpenEmbedding.id
  refine le_antisymm (coveringDim_le_of_forall_exists_isOpen_of_metrizable fun x => ?_)
    (coveringDim_le_of_forall_exists_isOpen_of_metrizable fun y => ?_)
  · obtain ⟨φ, hx⟩ := hc (p x.val)
    exact ⟨U φ, (φ.isOpen_base.preimage hp).preimage continuous_subtype_val, hx,
      ((hj φ).isEmbedding.comp (φ.preimageHomeomorph hp B).isEmbedding).coveringDim_le⟩
  · obtain ⟨φ, hy⟩ := hc y.1.val
    refine ⟨range (j φ), (hj φ).isOpen_range, ⟨(⟨y.1, hy⟩, y.2), rfl⟩, ?_⟩
    rw [← (hj φ).isEmbedding.toHomeomorph.coveringDim_congr,
      ← (φ.preimageHomeomorph hp B).coveringDim_congr]
    exact coveringDim_subtype_le (U φ)

end Bundle

section Product

variable {Y F : Type*} [TopologicalSpace Y] [TopologicalSpace F]
    [MetrizableSpace Y] [MetrizableSpace F] {d : ℕ}

/-- A lower bound for a product with a manifold when the first factor is
locally Euclidean, possibly of different dimensions on different components. -/
theorem coveringDim_add_le_prod_of_locallyEuclidean [Nonempty F]
    (hY : ∀ y : Y, ∃ n, IsLocallyEuclideanAt y n)
    (hF : ∀ f : F, IsLocallyEuclideanAt f d) :
    coveringDim Y + d ≤ coveringDim (Y × F) := by
  obtain ⟨z⟩ : Nonempty F := inferInstance
  refine coveringDim_add_le_of_forall_exists_isOpen fun y => ?_
  obtain ⟨n, hy⟩ := hY y
  have hprod := (hy.prod (hF z)).le_coveringDim
  obtain ⟨φ, hφ, h⟩ := hy
  refine ⟨range φ, hφ.isOpen_range, h, ?_⟩
  rw [coveringDim_range_of_isOpenEmbedding hφ, ← Nat.cast_add]
  exact hprod

/-- The same lower bound extends to a countable locally closed cover by
manifolds, using the sum theorem on the first factor. -/
theorem coveringDim_add_le_prod_of_locallyClosed_cover [Nonempty F]
    {ι : Type*} [Countable ι] {A : ι → Set Y} (hc : ∀ i, IsLocallyClosed (A i))
    (hcov : ⋃ i, A i = univ) (hA : ∀ i, ∀ a : A i, ∃ n, IsLocallyEuclideanAt a n)
    (hF : ∀ f : F, IsLocallyEuclideanAt f d) :
    coveringDim Y + d ≤ coveringDim (Y × F) := by
  refine coveringDim_add_le_of_countable_isLocallyClosed_cover hc hcov fun i =>
    (coveringDim_add_le_prod_of_locallyEuclidean (hA i) hF).trans ?_
  exact (IsEmbedding.subtypeVal.prodMap IsEmbedding.id).coveringDim_le

/-- A nonempty manifold factor can be replaced by its Euclidean model
without changing the dimension of the product. The other factor is any
metrizable space. -/
theorem coveringDim_prod_eq_prod_euclidean_of_locallyEuclidean [Nonempty F]
    (Y : Type*) [TopologicalSpace Y] [MetrizableSpace Y]
    (hF : ∀ f : F, IsLocallyEuclideanAt f d) :
    coveringDim (Y × F) = coveringDim (Y × EuclideanSpace ℝ (Fin d)) := by
  refine le_antisymm (coveringDim_le_of_forall_exists_isOpen_of_metrizable fun z => ?_) ?_
  · obtain ⟨φ, hφ, v, hv⟩ := hF z.2
    have he := (IsOpenEmbedding.id (X := Y)).prodMap hφ
    exact ⟨_, he.isOpen_range, ⟨(z.1, v), Prod.ext rfl hv⟩,
      he.isEmbedding.toHomeomorph.coveringDim_congr.ge⟩
  · obtain ⟨z⟩ : Nonempty F := inferInstance
    obtain ⟨φ, hφ, -⟩ := hF z
    exact (IsEmbedding.id.prodMap hφ.isEmbedding).coveringDim_le

end Product

private theorem orbit_bot_of_free {G X : Type*} [Group G] [MulAction G X]
    (h : ∀ x : X, stabilizer G x = ⊥) (x : X) : IsOrbitOfType (orbit G x) (⊥ : Subgroup G) :=
  orbitTypeOf_eq_mk_iff_isOrbitOfType.mp (congrArg OrbitType.mk (h x))

section Orbit

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MetrizableSpace X] [MulAction G X] [ContinuousSMul G X]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {H : Subgroup G} (ht : ∀ x : X, IsOrbitOfType (orbit G x) H)
  (hf : ∀ x : X, stabilizer G x = ⊥)
  {n d : ℕ} {B : Set (orbitRel.Quotient G X)}

include hG

private theorem orbitSpaceMetrizable : MetrizableSpace (orbitRel.Quotient G X) := by
  have := hG.isTopologicalGroup
  exact metrizableSpace_orbitRel_quotient_of_metrizableSpace

include ht in
/-- Bundle charts of the orbit map when every orbit has the same type. -/
theorem exists_bundleChart_orbitRel_of_oneType (q : orbitRel.Quotient G X) :
    ∃ φ : BundleChart (G ⧸ H) (Quotient.mk (orbitRel G X)), q ∈ φ.base := by
  have := hG.isTopologicalGroup
  obtain ⟨A, e, ho, hq, he, -⟩ := exists_localTrivialization_of_isSlice ht
    (exists_isSlice_of_isFiniteDimRealLieGroup hG) q
  exact ⟨⟨A, ho, e, he⟩, hq⟩

include ht in
/-- Dimension of an arbitrary inverse image for a compact Lie group action
of one orbit type. Here `d` is the dimension of the homogeneous space `G/H`. -/
theorem hasCoveringDimLE_preimage_orbitRel_of_oneType
    (hg : ∀ q : G ⧸ H, IsLocallyEuclideanAt q d) (hd : HasCoveringDimLE B n) :
    HasCoveringDimLE (Quotient.mk (orbitRel G X) ⁻¹' B : Set X) (n + d) := by
  have := orbitSpaceMetrizable (X := X) hG
  rw [← coveringDim_le_iff, Nat.cast_add]
  exact (coveringDim_preimage_le_add_of_bundleCharts continuous_quotient_mk'
    (exists_bundleChart_orbitRel_of_oneType hG ht) hg B).trans
      (add_le_add_left (coveringDim_le_iff.mpr hd) _)

include hf in
/-- Lifting a dimension bound through a free compact Lie action adds at most
the dimension of the group. The subset of the orbit space is arbitrary. -/
theorem hasCoveringDimLE_preimage_orbitRel_of_free
    (hg : ∀ g : G, IsLocallyEuclideanAt g d) (hd : HasCoveringDimLE B n) :
    HasCoveringDimLE (Quotient.mk (orbitRel G X) ⁻¹' B : Set X) (n + d) := by
  have := hG.isTopologicalGroup
  exact hasCoveringDimLE_preimage_orbitRel_of_oneType hG (orbit_bot_of_free hf)
    (fun q => (hg _).of_map (quotientBotHomeomorph G).symm.isOpenEmbedding) hd

omit [CompactSpace G] in
/-- The local dimension of a Lie group is constant. -/
theorem exists_isLocallyEuclideanAt_group : ∃ d : ℕ, ∀ g : G, IsLocallyEuclideanAt g d := by
  obtain ⟨-, d, cs, -⟩ := hG
  let _ := cs
  exact ⟨d, fun g => by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin d)) g⟩

/-- The local dimension of a compact Lie group agrees with its covering dimension. -/
theorem exists_coveringDim_group_eq :
    ∃ d : ℕ, coveringDim G = d ∧ ∀ g : G, IsLocallyEuclideanAt g d := by
  obtain ⟨d, hd⟩ := exists_isLocallyEuclideanAt_group hG
  have := metrizableSpace_of_isFiniteDimRealLieGroup hG
  exact ⟨d, coveringDim_eq_of_forall_isLocallyEuclideanAt hd, hd⟩

include hf

/-- The local product charts of a free action have fiber `G`. -/
theorem exists_bundleChart_orbitRel_of_free (q : orbitRel.Quotient G X) :
    ∃ φ : BundleChart G (Quotient.mk (orbitRel G X)), q ∈ φ.base := by
  have := hG.isTopologicalGroup
  obtain ⟨φ, hq⟩ := exists_bundleChart_orbitRel_of_oneType hG (orbit_bot_of_free hf) q
  exact ⟨⟨φ.base, φ.isOpen_base,
    ((quotientBotHomeomorph G).prodCongr (Homeomorph.refl _)).trans φ.toHomeomorph,
    fun _ => φ.proj_apply _⟩, hq⟩

/-- Inverse images of any subset of the orbit space have the same covering
dimension as the product of that subset with the group. -/
theorem coveringDim_preimage_orbitRel_eq_prod_of_free (B : Set (orbitRel.Quotient G X)) :
    coveringDim (Quotient.mk (orbitRel G X) ⁻¹' B : Set X) = coveringDim (B × G) := by
  have := orbitSpaceMetrizable (X := X) hG
  have := metrizableSpace_of_isFiniteDimRealLieGroup hG
  exact coveringDim_preimage_eq_prod_of_bundleCharts continuous_quotient_mk'
    (exists_bundleChart_orbitRel_of_free hG hf) B

/-- The dimension bound for a free action, including the cases of the empty
set and an infinite-dimensional base. -/
theorem coveringDim_preimage_orbitRel_le_add_of_free (B : Set (orbitRel.Quotient G X)) :
    coveringDim (Quotient.mk (orbitRel G X) ⁻¹' B : Set X) ≤ coveringDim B + coveringDim G := by
  have := orbitSpaceMetrizable (X := X) hG
  obtain ⟨d, hd, hg⟩ := exists_coveringDim_group_eq hG
  rw [hd]
  exact coveringDim_preimage_le_add_of_bundleCharts continuous_quotient_mk'
    (exists_bundleChart_orbitRel_of_free hG hf) hg B

/-- Exact dimension shift for any locally Euclidean subset of the base. -/
theorem coveringDim_preimage_orbitRel_eq_add_of_free
    (hB : ∀ b : B, ∃ n, IsLocallyEuclideanAt b n) :
    coveringDim (Quotient.mk (orbitRel G X) ⁻¹' B : Set X) = coveringDim B + coveringDim G := by
  refine le_antisymm (coveringDim_preimage_orbitRel_le_add_of_free hG hf B) ?_
  have := orbitSpaceMetrizable (X := X) hG
  obtain ⟨d, hd, hg⟩ := exists_coveringDim_group_eq hG
  have := metrizableSpace_of_isFiniteDimRealLieGroup hG
  rw [coveringDim_preimage_orbitRel_eq_prod_of_free hG hf, hd]
  exact coveringDim_add_le_prod_of_locallyEuclidean hB hg

/-- The orbit space of a free action of an infinite compact Lie group on an
`(n + 1)`-manifold has dimension at most `n`. In a local product the slice
at the identity is closed with empty interior. No assertion about the slice
itself being a manifold is needed. -/
theorem hasCoveringDimLE_orbitRel_of_free_infinite [Infinite G]
    (hX : ∀ x : X, IsLocallyEuclideanAt x (n + 1)) :
    HasCoveringDimLE (orbitRel.Quotient G X) n := by
  have := orbitSpaceMetrizable (X := X) hG
  have := metrizableSpace_of_isFiniteDimRealLieGroup hG
  have := hG.isTopologicalGroup
  have hi : interior ({1} : Set G) = ∅ := by
    apply eq_empty_of_subset_empty
    intro g hg
    have he : g = 1 := interior_subset hg
    subst g
    have he' : interior ({1} : Set G) = {1} :=
      Subset.antisymm interior_subset (singleton_subset_iff.mpr hg)
    have := discreteTopology_of_isOpen_singleton_one (interior_eq_iff_isOpen.mp he')
    exact Infinite.not_finite (finite_of_compact_of_discrete (X := G))
  refine hasCoveringDimLE_of_forall_exists_isOpen fun q => ?_
  obtain ⟨φ, hq⟩ := exists_bundleChart_orbitRel_of_free hG hf q
  refine ⟨φ.base, φ.isOpen_base, hq, ?_⟩
  have he : IsOpenEmbedding (fun z : G × φ.base => φ z) :=
    (φ.isOpen_base.preimage continuous_quotient_mk').isOpenEmbedding_subtypeVal.comp
      φ.toHomeomorph.isOpenEmbedding
  let S := (Prod.fst : G × φ.base → G) ⁻¹' {1}
  have hs : interior S = ∅ := interior_eq_empty_iff_dense_compl.mpr
    ((interior_eq_empty_iff_dense_compl.mp hi).preimage isOpenMap_fst)
  have hd := hasCoveringDimLE_of_interior_eq_empty
    (fun z => (hX (φ z)).of_map he) (isClosed_singleton.preimage continuous_fst) hs
  exact ((isEmbedding_prodMkRight 1).codRestrict S fun _ => rfl).hasCoveringDimLE hd

end Orbit

end TopComb
