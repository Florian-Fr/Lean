module

public import TauCeti.AlgebraicTopology.Homotopy.Whitehead
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
public import TopComb.ClosedCovers.NerveSection
public import TopComb.HomotopyLemmas.Paracompact
public import TopComb.Homotopy.EuclideanRetractExtension
public import TopComb.Dimension.RelativeExtension
public import TopComb.Nerve.LevelN
public import TopComb.Rips.Hausmann

/-!
# The nerve theorem for finite closed covers

Let a space `X` be the union of finitely many nonempty closed subsets `A i` such that every nonempty
intersection of them is contractible. The sets need not be neighborhood retracts, and their
intersections need not be locally contractible.

* `TopComb.ClosedCovers.exists_homotopyEquiv_nerve_of_hasNeighborhoodExtension`: if `X` is normal
  and all maps from closed subsets of `X × [0, 1]^m` to `X` extend to neighborhoods, then `X` is
  homotopy equivalent to the nerve of the cover.
* `TopComb.ClosedCovers.exists_homotopyEquiv_nerve_of_isEuclideanNeighborhoodRetract`: the nerve
  theorem for closed covers of Euclidean neighborhood retracts.
* `TopComb.ClosedCovers.exists_isWeakHomotopyEquivalence_nerve`: if `X` is normal and all maps from
  closed subsets of `S^n × [0, 1]^m` to `X` extend to neighborhoods, then there is a weak homotopy
  equivalence from `X` to the nerve.
* `TopComb.ClosedCovers.nonempty_homotopyEquiv_nerve_of_triangulable`: **the nerve theorem for
  finite closed covers of triangulable spaces**. The simplicial complex may be infinite, and it need
  not be locally finite.

For Euclidean neighborhood retracts a map `f` from `X` to the nerve is a homotopy inverse of the map
`G` of `TopComb.ClosedCovers.exists_nerveSection` if it is subordinate to a sufficiently small open
thickening of the cover. The product of `[0, 1]^m` and the realization of an infinite complex is not
metrizable in general. For triangulable spaces the homotopies are therefore only used on spheres:
compact subsets lie in finite subcomplexes, which are Euclidean neighborhood retracts. So `f` is a
weak homotopy equivalence, and the theorem of Whitehead applies.

## References

* A. Weil, *Sur les théorèmes de de Rham*, Comment. Math. Helv. 26 (1952).
* W.-T. Wu, *On a theorem of Leray*, Chinese Math. 2 (1962).
* M. C. McCord, *Homotopy type comparison of a space with complexes associated with its open
  covers*, Proc. Amer. Math. Soc. 18 (1967).
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, Theorem 10.7.
-/

public section

open Set Topology unitInterval AbstractSimplicialComplex Metric
open scoped ContinuousMap Topology.Homotopy

universe u v w

namespace TopComb.ClosedCovers

/-! ### Maps to the nerve -/

section Maps

variable {ι : Type v} [Finite ι]

/-- A map into the realization of a finite complex from continuous weights `v i ≥ 0` whose supports
are faces. -/
theorem exists_map_of_weights {Z : Type*} [TopologicalSpace Z] {K : AbstractSimplicialComplex ι}
    {v : Z → ι → ℝ} (hv : Continuous v) (h0 : ∀ z i, 0 ≤ v z i)
    (hK : ∀ z, ∃ J ∈ K, ∀ i, v z i ≠ 0 ↔ i ∈ J) :
    ∃ f : C(Z, K.Realization), ∀ z i, (f z).1 i ≠ 0 ↔ v z i ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  choose J hJ hvJ using hK
  have hpos : ∀ z, 0 < ∑ i, v z i := fun z => by
    obtain ⟨i, hi⟩ := (K.isRelLowerSet_faces (hJ z)).1
    exact Finset.sum_pos' (fun i _ => h0 z i)
      ⟨i, Finset.mem_univ i, (h0 z i).lt_of_ne' ((hvJ z i).2 hi)⟩
  let f : Z → K.Realization := fun z =>
    TopComb.Nerve.realizationMk (Finsupp.equivFunOnFinite.symm fun i => v z i / ∑ j, v z j) (J z)
      (hJ z) (fun i => div_nonneg (h0 z i) (hpos z).le)
      (by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        rw [← Finset.sum_div, div_self (hpos z).ne'])
      (fun i hi => (hvJ z i).1 fun h => Finsupp.mem_support_iff.1 hi (by simp [h]))
  have hf : ∀ z i, (f z).1 i = v z i / ∑ j, v z j := fun _ _ => rfl
  refine ⟨⟨f, Simplicial.continuous_realization_of_finite_faces (toFinite _) fun i => ?_⟩,
    fun z i => ?_⟩
  · simp only [hf]
    exact ((continuous_apply i).comp hv).div
      (continuous_finsetSum _ fun j _ => (continuous_apply j).comp hv) fun z => (hpos z).ne'
  · change (f z).1 i ≠ 0 ↔ _
    simp [hf, (hpos z).ne']

variable {X : Type u} [TopologicalSpace X] {A : ι → Set X} {hA : ∀ i, (A i).Nonempty}

/-- Open sets `U i` with the nerve of the sets `A i` that cover a normal space: there is a map to
the nerve of the family `A` whose `i`-th coordinate vanishes outside `U i`. -/
theorem exists_map_nerve_of_isOpen [NormalSpace X] {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hcover : ⋃ i, U i = univ)
    (hUA : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, U i).Nonempty → (⋂ i ∈ J, A i).Nonempty) :
    ∃ f : C(X, (nerve A hA).Realization), ∀ x i, (f x).1 i ≠ 0 → x ∈ U i := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ U hU
    (locallyFinite_of_finite U) hcover.ge
  have hmem : ∀ x i, ρ i x ≠ 0 → x ∈ U i := fun x i h => hρ i (subset_tsupport _ h)
  obtain ⟨f, hf⟩ := exists_map_of_weights (K := nerve A hA) (v := fun x i => ρ i x)
    (continuous_pi fun i => (ρ i).continuous) (fun x i => ρ.nonneg i x) fun x => by
      have hne : (ρ.finsupport x).Nonempty := by
        obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ x)
        exact ⟨i, (ρ.mem_finsupport x).2 hi.ne'⟩
      refine ⟨ρ.finsupport x, ⟨hne, hUA _ hne ⟨x, mem_iInter₂.2 fun i hi => ?_⟩⟩, fun i => ?_⟩
      · exact hmem x i ((ρ.mem_finsupport x).1 hi)
      · exact (ρ.mem_finsupport x).symm
  exact ⟨f, fun x i h => hmem x i ((hf x i).1 h)⟩

/-- Let `G` be a map from the nerve to `X` that sends every point with largest `i`-th coordinate
into `A i`, and let the map `f` from `X` to the nerve be subordinate to open sets `U i ⊇ A i` that
have the same nerve. Then `f ∘ G` is homotopic to the identity. -/
theorem homotopic_id_of_mapsTo {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hAU : ∀ i, A i ⊆ U i)
    (hUA : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, U i).Nonempty → (⋂ i ∈ J, A i).Nonempty)
    (G : C((nerve A hA).Realization, X)) (hG : ∀ t i, (∀ k, t.1 k ≤ t.1 i) → G t ∈ A i)
    (f : C(X, (nerve A hA).Realization)) (hf : ∀ x i, (f x).1 i ≠ 0 → x ∈ U i) :
    (f.comp G).Homotopic (.id _) := by
  classical
  let K := nerve A hA
  have hc : ∀ i, Continuous fun t : K.Realization => t.1 i := fun i =>
    (continuous_apply i).comp (continuous_realization_coe K)
  -- cut off the coordinates `i` with `G t ∉ U i`
  have hex : ∀ i, ∃ l : C(K.Realization, ℝ), EqOn l 0 (G ⁻¹' (U i)ᶜ) ∧
      EqOn l 1 {t | ∀ k, t.1 k ≤ t.1 i} ∧ ∀ t, l t ∈ Icc (0 : ℝ) 1 := fun i => by
    refine exists_continuous_zero_one_of_isClosed
      ((hU i).isClosed_compl.preimage G.continuous) ?_ ?_
    · rw [ofPred_forall]
      exact isClosed_iInter fun k => isClosed_le (hc k) (hc i)
    · exact disjoint_left.2 fun t ht ht' => ht (hAU i (hG t i ht'))
  choose l hl0 hl1 hl using hex
  obtain ⟨r, hr⟩ := exists_map_of_weights (K := K) (Z := K.Realization)
    (v := fun t i => l i t * t.1 i)
    (continuous_pi fun i => (l i).continuous.mul (hc i))
    (fun t i => mul_nonneg (hl i t).1 (Realization.nonneg K t i)) fun t => by
      refine ⟨t.1.support.filter fun i => l i t ≠ 0, (K.isRelLowerSet_faces (K.support_mem t)).2
        (Finset.filter_subset _ _) ?_, fun i => by simp [and_comm]⟩
      obtain ⟨i, hi, hmax⟩ := t.1.support.exists_max_image (fun i => t.1 i)
        (K.isRelLowerSet_faces (K.support_mem t)).1
      refine ⟨i, Finset.mem_filter.2 ⟨hi, ?_⟩⟩
      rw [hl1 i (show t ∈ {t | ∀ k, t.1 k ≤ t.1 i} from fun k => ?_)]
      · exact one_ne_zero
      · by_cases hk : k ∈ t.1.support
        · exact hmax k hk
        · rw [Finsupp.notMem_support_iff.1 hk]
          exact Realization.nonneg K t i
  have hrs : ∀ t i, (r t).1 i ≠ 0 → t.1 i ≠ 0 ∧ G t ∈ U i := fun t i h => by
    have := (hr t i).1 h
    refine ⟨right_ne_zero_of_mul this, ?_⟩
    by_contra hGt
    exact left_ne_zero_of_mul this (hl0 i hGt)
  have h1 : r.Homotopic (.id _) := (Simplicial.homotopicRel_of_finite_faces (toFinite _) _ _
    (fun t => ⟨t.1.support, K.support_mem t, fun i hi => Finsupp.mem_support_iff.2
      (hrs t i (Finsupp.mem_support_iff.1 hi)).1, subset_rfl⟩) ∅ fun _ h => h.elim).homotopic
  have h2 : (f.comp G).Homotopic r := by
    refine (Simplicial.homotopicRel_of_finite_faces (toFinite _) _ _ (fun t => ?_) ∅
      fun _ h => h.elim).homotopic
    have hJ : ((f (G t)).1.support ∪ (r t).1.support).Nonempty :=
      (K.isRelLowerSet_faces (K.support_mem (r t))).1.mono Finset.subset_union_right
    refine ⟨(f (G t)).1.support ∪ (r t).1.support,
      ⟨hJ, hUA _ hJ ⟨G t, mem_iInter₂.2 fun i hi => ?_⟩⟩,
      Finset.subset_union_left, Finset.subset_union_right⟩
    rcases Finset.mem_union.1 hi with hi | hi
    · exact hf _ i (Finsupp.mem_support_iff.1 hi)
    · exact (hrs t i (Finsupp.mem_support_iff.1 hi)).2
  exact h2.trans h1

/-- Open sets `U i ⊇ A i` with the same nerve. -/
theorem exists_isOpen_same_nerve [NormalSpace X] (hcl : ∀ i, IsClosed (A i)) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, A i ⊆ U i) ∧
      ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, U i).Nonempty → (⋂ i ∈ J, A i).Nonempty := by
  obtain ⟨U, hU, hAU, h⟩ := exists_isOpen_biInter_subset hcl
    (W := fun J => {_x | (⋂ i ∈ J, A i).Nonempty}) (fun _ _ => isOpen_const)
    fun J _ x hx => ⟨x, hx⟩
  exact ⟨U, hU, hAU, fun J hJ ⟨x, hx⟩ => h J hJ hx⟩

end Maps

/-! ### Neighborhood extensors -/

section Extension

/-- Maps from closed subsets of normal spaces to Euclidean neighborhood retracts extend to
neighborhoods. -/
theorem hasNeighborhoodExtension_of_isEuclideanNeighborhoodRetract {Z : Type u} {Y : Type*}
    [TopologicalSpace Z] [TopologicalSpace Y] [NormalSpace Z]
    (hY : IsEuclideanNeighborhoodRetract Y) : HasNeighborhoodExtension Z Y := by
  intro D hD f
  obtain ⟨m, e, N, r, he, ho, heN, hc, hre⟩ := id hY
  exact exists_extension_neighborhood_of_retract he.continuous ho heN ⟨_, hc.domRestrict⟩ hre hD f

/-- **Extension of maps from closed subsets of a compact space to a complex.** The complex may be
infinite: the image of a compact set lies in a finite subcomplex. -/
theorem hasNeighborhoodExtension_realization {Z : Type u} [TopologicalSpace Z] [CompactSpace Z]
    [T2Space Z] {V : Type*} (K : AbstractSimplicialComplex V) :
    HasNeighborhoodExtension Z K.Realization := by
  intro D hD f
  rcases isEmpty_or_nonempty D with hDe | ⟨⟨d₀⟩⟩
  · have := isEmpty_coe_sort.1 hDe
    exact ⟨∅, isOpen_empty, this.subset, ⟨fun z => (notMem_empty _ z.2).elim,
      continuous_of_const fun z => (notMem_empty _ z.2).elim⟩, fun d => hDe.elim d⟩
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  obtain ⟨S, hS⟩ := exists_finset_support_subset_of_isCompact (isCompact_range f.continuous)
  let e := K.restrictRealizationHomeomorph (S : Set V)
  have hfS : ∀ d, ((f d).1.support : Set V) ⊆ S := fun d =>
    Finset.coe_subset.2 (hS _ (mem_range_self d))
  let g : C(D, (K.restrict (S : Set V)).Realization) :=
    ⟨fun d => e.symm ⟨f d, hfS d⟩, e.symm.continuous.comp (f.continuous.subtype_mk _)⟩
  have : Nonempty (K.restrict (S : Set V)).Realization := ⟨g d₀⟩
  obtain ⟨O, hO, h, F, hF⟩ := hasNeighborhoodExtension_of_isEuclideanNeighborhoodRetract
    (IsEuclideanNeighborhoodRetract.of_homeomorph_realization _ (.refl _)) D hD g
  refine ⟨O, hO, h, ⟨fun z => (e (F z)).1,
    continuous_subtype_val.comp (e.continuous.comp F.continuous)⟩, fun d => ?_⟩
  change (e (F (inclusion h d))).1 = f d
  rw [hF d]
  exact congrArg Subtype.val (e.apply_symm_apply ⟨f d, hfS d⟩)

end Extension

/-! ### The nerve theorem -/

section NerveTheorem

variable {X : Type u} [TopologicalSpace X] {ι : Type v} [Finite ι] {A : ι → Set X}

/-- **The nerve theorem for finite closed covers of neighborhood extensors.** Let the normal space
`X` be the union of finitely many nonempty closed sets `A i` such that every nonempty intersection
of them is contractible. Assume that every map from a closed subset of `X × [0, 1]^m` to `X`, for
`m` the number of sets of indices, extends to a neighborhood. Then `X` is homotopy equivalent to the
nerve; the homotopy inverse sends a point whose `i`-th coordinate is the largest one into `A i`. -/
theorem exists_homotopyEquiv_nerve_of_hasNeighborhoodExtension [NormalSpace X]
    (hX : HasNeighborhoodExtension (X × (Finset ι → I)) X) (hA : ∀ i, (A i).Nonempty)
    (hcl : ∀ i, IsClosed (A i)) (hcover : ⋃ i, A i = univ)
    (hcontr : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, A i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ J, A i)) :
    ∃ e : X ≃ₕ (nerve A hA).Realization, ∀ t i, (∀ k, t.1 k ≤ t.1 i) → e.invFun t ∈ A i := by
  obtain ⟨G, hG, h⟩ := exists_nerveSection.{u, v, u} hA hcl hcontr
  obtain ⟨U, hU, hAU, hUG⟩ := h hX (.id X)
  obtain ⟨U', hU', hAU', hUA⟩ := exists_isOpen_same_nerve hcl
  have hAW : ∀ i, A i ⊆ U i ∩ U' i := fun i => subset_inter (hAU i) (hAU' i)
  have hWA : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, U i ∩ U' i).Nonempty →
      (⋂ i ∈ J, A i).Nonempty := fun J hJ hne =>
    hUA J hJ (hne.mono (iInter₂_mono fun i _ => inter_subset_right))
  obtain ⟨f, hf⟩ := exists_map_nerve_of_isOpen (hA := hA) (fun i => (hU i).inter (hU' i))
    (univ_subset_iff.1 (hcover.ge.trans (iUnion_mono hAW))) hWA
  exact ⟨⟨f, G, (hUG f fun x i h => (hf x i h).1).symm,
    homotopic_id_of_mapsTo (fun i => (hU i).inter (hU' i)) hAW hWA G hG f hf⟩, hG⟩

/-- **The nerve theorem for finite closed covers of Euclidean neighborhood retracts.** For example,
`X` may be a compact polyhedron or a compact manifold. The sets of the cover and their intersections
need not be neighborhood retracts. -/
theorem exists_homotopyEquiv_nerve_of_isEuclideanNeighborhoodRetract
    (hX : IsEuclideanNeighborhoodRetract X) (hA : ∀ i, (A i).Nonempty)
    (hcl : ∀ i, IsClosed (A i)) (hcover : ⋃ i, A i = univ)
    (hcontr : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, A i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ J, A i)) :
    ∃ e : X ≃ₕ (nerve A hA).Realization, ∀ t i, (∀ k, t.1 k ≤ t.1 i) → e.invFun t ∈ A i := by
  have : TopologicalSpace.MetrizableSpace X := by
    obtain ⟨N, e, -, -, he, -⟩ := id hX
    exact he.metrizableSpace
  have := Fintype.ofFinite ι
  exact exists_homotopyEquiv_nerve_of_hasNeighborhoodExtension
    (hasNeighborhoodExtension_of_isEuclideanNeighborhoodRetract hX) hA hcl hcover hcontr

/-- **The weak form of the nerve theorem for finite closed covers.** Let the normal space `X` be the
union of finitely many nonempty closed sets `A i` such that every nonempty intersection of them is
contractible. If all maps from closed subsets of `S^n × [0, 1]^m` to `X` extend to neighborhoods,
then there is a weak homotopy equivalence from `X` to the nerve of the cover. -/
theorem exists_isWeakHomotopyEquivalence_nerve [NormalSpace X]
    (hX : ∀ n : ℕ, HasNeighborhoodExtension
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × (Finset ι → I)) X)
    (hA : ∀ i, (A i).Nonempty) (hcl : ∀ i, IsClosed (A i)) (hcover : ⋃ i, A i = univ)
    (hcontr : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, A i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ J, A i)) :
    ∃ f : C(X, (nerve A hA).Realization), f.IsWeakHomotopyEquivalence := by
  classical
  obtain ⟨G, hG, h⟩ := exists_nerveSection.{u, v, 0} hA hcl hcontr
  obtain ⟨U, hU, hAU, hUA⟩ := exists_isOpen_same_nerve hcl
  obtain ⟨f, hf⟩ := exists_map_nerve_of_isOpen (hA := hA) hU
    (univ_subset_iff.1 (hcover.ge.trans (iUnion_mono hAU))) hUA
  have hfG := homotopic_id_of_mapsTo hU hAU hUA G hG f hf
  -- on spheres, `G ∘ f` is homotopic to the identity
  have key : ∀ (n : ℕ) (b : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, X)),
      b.Homotopic ((G.comp f).comp b) := fun n b => by
    obtain ⟨U', hU', hAU', hUG⟩ := h (hX n) b
    have hAW : ∀ i, b ⁻¹' A i ⊆ U' i ∩ b ⁻¹' U i := fun i =>
      subset_inter (hAU' i) (preimage_mono (hAU i))
    have hcov : ⋃ i, U' i ∩ b ⁻¹' U i = univ := by
      refine univ_subset_iff.1 (Subset.trans ?_ (iUnion_mono hAW))
      rw [← preimage_iUnion, hcover, preimage_univ]
    have hWA : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, U' i ∩ b ⁻¹' U i).Nonempty →
        (⋂ i ∈ J, A i).Nonempty := fun J hJ ⟨p, hp⟩ =>
      hUA J hJ ⟨b p, mem_iInter₂.2 fun i hi => (mem_iInter₂.1 hp i hi).2⟩
    obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ _
      (fun i => (hU' i).inter ((hU i).preimage b.continuous)) (locallyFinite_of_finite _) hcov.ge
    have hmem : ∀ x i, ρ i x ≠ 0 → x ∈ U' i ∩ b ⁻¹' U i := fun x i h => hρ i (subset_tsupport _ h)
    obtain ⟨φ, hφ⟩ := exists_map_of_weights (K := nerve A hA) (v := fun x i => ρ i x)
      (continuous_pi fun i => (ρ i).continuous) (fun x i => ρ.nonneg i x) fun x => by
        have hne : (ρ.finsupport x).Nonempty := by
          obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ x)
          exact ⟨i, (ρ.mem_finsupport x).2 hi.ne'⟩
        refine ⟨ρ.finsupport x, ⟨hne, hWA _ hne ⟨x, mem_iInter₂.2 fun i hi => ?_⟩⟩, fun i => ?_⟩
        · exact hmem x i ((ρ.mem_finsupport x).1 hi)
        · exact (ρ.mem_finsupport x).symm
    have hφU : ∀ p i, (φ p).1 i ≠ 0 → p ∈ U' i ∩ b ⁻¹' U i := fun p i h => hmem p i ((hφ p i).1 h)
    have h1 : b.Homotopic (G.comp φ) := hUG φ fun p i h => (hφU p i h).1
    have h2 : φ.Homotopic (f.comp b) := by
      refine (Simplicial.homotopicRel_of_finite_faces (toFinite _) _ _ (fun p => ?_) ∅
        fun _ h => h.elim).homotopic
      have hJ : ((φ p).1.support ∪ (f (b p)).1.support).Nonempty :=
        (((nerve A hA).isRelLowerSet_faces ((nerve A hA).support_mem (φ p))).1).mono
          Finset.subset_union_left
      refine ⟨_, ⟨hJ, hUA _ hJ ⟨b p, mem_iInter₂.2 fun i hi => ?_⟩⟩,
        Finset.subset_union_left, Finset.subset_union_right⟩
      rcases Finset.mem_union.1 hi with hi | hi
      · exact (hφU p i (Finsupp.mem_support_iff.1 hi)).2
      · exact hf _ i (Finsupp.mem_support_iff.1 hi)
    exact h1.trans ((ContinuousMap.Homotopic.refl G).comp h2)
  have hjoin : ∀ x, Joined x (G (f x)) := fun x => by
    obtain ⟨H⟩ := key 0 (.const _ x)
    exact ⟨H.evalAt (TauCeti.sphereNorthPole 0)⟩
  have hweak : (f.comp G).IsWeakHomotopyEquivalence :=
    ContinuousMap.IsWeakHomotopyEquivalence.of_homotopic
      (ContinuousMap.HomotopyEquiv.refl _).isWeakHomotopyEquivalence hfG.symm
  refine ⟨f, ContinuousMap.isWeakHomotopyEquivalence_iff_joined.2 ⟨fun y => ?_, fun a b hab => ?_,
    fun n x => ⟨?_, ?_⟩⟩⟩
  · exact ⟨G y, ⟨hfG.some.evalAt y⟩⟩
  · exact (hjoin a).trans ((hab.map G.continuous).trans (hjoin b).symm)
  · refine (injective_iff_map_eq_one (HomotopyGroup.mapHom (N := Fin (n + 1)) f rfl)).2 fun c => ?_
    induction c using Quotient.inductionOn with | h p => ?_
    intro hp
    refine (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere p).2 ?_
    have h1 : (GenLoop.toSphere (GenLoop.map f rfl p)).Nullhomotopic :=
      (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere _).1 hp
    rw [GenLoop.toSphere_map] at h1
    obtain ⟨y, hy⟩ := h1.comp_right G
    exact ⟨y, (key _ _).trans hy⟩
  · obtain ⟨γ⟩ := hjoin x
    refine (f.surjective_map_iff_of_path γ).2 (Function.Surjective.of_comp
      (g := HomotopyGroup.map (N := Fin (n + 1)) G (rfl : G (f x) = G (f x))) ?_)
    rw [HomotopyGroup.map_comp_map]
    exact (hweak.bijective (n + 1) (f x)).surjective

/-- **The nerve theorem for finite closed covers of triangulable spaces** (A. Weil, *Sur les
théorèmes de de Rham*, Comment. Math. Helv. 26 (1952); W.-T. Wu, *On a theorem of Leray*, 1962;
M. C. McCord, *Homotopy type comparison of a space with complexes associated with its open covers*,
Proc. Amer. Math. Soc. 18 (1967); A. Björner, *Topological methods*, Handbook of Combinatorics,
1995, Theorem 10.7). Let `X` be homeomorphic to the realization of a simplicial complex, finite or
not, and let `X` be the union of finitely many nonempty closed sets `A i` such that every nonempty
intersection of them is contractible. Then `X` is homotopy equivalent to the nerve of the cover. The
closed sets are arbitrary; no homotopy extension property is assumed. -/
theorem nonempty_homotopyEquiv_nerve_of_triangulable {V : Type w} (K : AbstractSimplicialComplex V)
    (e : X ≃ₜ K.Realization) (hA : ∀ i, (A i).Nonempty) (hcl : ∀ i, IsClosed (A i))
    (hcover : ⋃ i, A i = univ)
    (hcontr : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, A i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ J, A i)) :
    Nonempty (X ≃ₕ (nerve A hA).Realization) := by
  have := HomotopyLemmas.paracompactSpace_realization K
  let A' : ι → Set K.Realization := fun i => e.symm ⁻¹' A i
  have hint : ∀ J : Finset ι, ⋂ i ∈ J, A' i = e.symm ⁻¹' ⋂ i ∈ J, A i := fun J => by
    simp only [A', preimage_iInter]
  have hsurj := e.symm.surjective
  have hA' : ∀ i, (A' i).Nonempty := fun i => (hA i).preimage hsurj
  have hN : nerve A' hA' = nerve A hA := by
    ext J
    refine and_congr_right fun _ => ?_
    rw [hint, hsurj.nonempty_preimage]
  obtain ⟨f, hf⟩ := exists_isWeakHomotopyEquivalence_nerve
    (fun _ => hasNeighborhoodExtension_realization K) hA'
    (fun i => (hcl i).preimage e.symm.continuous)
    (by rw [← preimage_iUnion, hcover, preimage_univ]) fun J hJ hne => by
      rw [hint] at hne ⊢
      have := hcontr J hJ (hsurj.nonempty_preimage.1 hne)
      exact (e.symm.sets rfl).contractibleSpace
  have := cwType_realization K
  have := cwType_realization (nerve A' hA')
  rw [← hN]
  exact ⟨e.toHomotopyEquiv.trans hf.homotopyEquiv⟩

end NerveTheorem

end TopComb.ClosedCovers
