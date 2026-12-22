module

public import PaperLib.Topology.Dimension.TotallyNormal
public import TopComb.TransformationGroups.OrbitSpace
public import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Covering dimension of spaces of finite orbits

The finite-group case of Lemma 1.5 of A. Kushkuley and Z. Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps* (p. 16).
An open proper surjection preserves paracompactness. For a compact group acting on
a paracompact Hausdorff space with finite orbits, the dimension theorem for open
finite-to-one maps therefore applies to the orbit projection.
-/

@[expose] public section

open Filter Function Set Topology MulAction

namespace TopComb

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The images of a locally finite family under a proper map are locally finite. At
each point of the target, finitely many neighborhoods suffice to cover the fiber. -/
theorem locallyFinite_image_of_isProperMap {f : X → Y} (hf : IsProperMap f)
    {A : ι → Set X} (hl : LocallyFinite A) :
    LocallyFinite fun i => f '' A i := by
  intro y
  choose U hU hfin using hl
  obtain ⟨s, -, hs⟩ := (hf.isCompact_preimage (isCompact_singleton (x := y))).elim_nhds_subcover_nhdsSet
    (U := U) fun x _ => hU x
  obtain ⟨V, hV, hsub⟩ := mem_comap.mp (hf.isClosedMap.comap_nhds_le hs)
  refine ⟨V, hV, (s.finite_toSet.biUnion fun x _ => hfin x).subset ?_⟩
  rintro i ⟨_, ⟨x, hx, rfl⟩, hfx⟩
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hsub hfx)
  exact mem_iUnion₂.mpr ⟨z, hz, x, hx, hxz⟩

/-- Paracompactness descends along open proper surjections. -/
theorem paracompactSpace_of_open_proper_surjection [ParacompactSpace X]
    {f : X → Y} (hp : IsProperMap f) (ho : IsOpenMap f) (hs : Surjective f) :
    ParacompactSpace Y := by
  refine ⟨fun α A hA hcov => ?_⟩
  obtain ⟨U, hU, hcover, hfin, hsub⟩ := precise_refinement (fun i => f ⁻¹' A i)
    (fun i => (hA i).preimage hp.continuous) (by rw [← preimage_iUnion, hcov, preimage_univ])
  refine ⟨α, fun i => f '' U i, fun i => ho _ (hU i), ?_,
    locallyFinite_image_of_isProperMap hp hfin, fun i => ⟨i, image_subset_iff.mpr (hsub i)⟩⟩
  rw [← image_iUnion, hcover, image_univ_of_surjective hs]

variable {G : Type*} [Group G] [MulAction G X]

/-- If all the orbits of a compact group acting on a paracompact Hausdorff space are
finite, then the orbit space has the same covering dimension as the space. -/
theorem coveringDim_orbitRel_quotient_eq_of_finite_orbits [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] [ParacompactSpace X]
    [T2Space X] (h : ∀ x : X, (orbit G x).Finite) :
    coveringDim (orbitRel.Quotient G X) = coveringDim X := by
  have ho : IsOpenMap (Quotient.mk (orbitRel G X)) := isOpenMap_quotient_mk'_mul
  have : T2Space (orbitRel.Quotient G X) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient G X) :=
    paracompactSpace_of_open_proper_surjection isProperMap_orbitRel_mk ho Quotient.mk_surjective
  refine (ho.coveringDim_eq_of_finite_preimage continuous_quotient_mk' Quotient.mk_surjective
    ?_).symm
  intro q
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  exact (h x).subset fun _ hy => Quotient.exact hy

/-- Any action of a finite group by homeomorphisms on a paracompact Hausdorff space
preserves covering dimension on passage to the orbit space. -/
theorem coveringDim_orbitRel_quotient_eq_of_finite [Finite G] [ContinuousConstSMul G X]
    [ParacompactSpace X] [T2Space X] :
    coveringDim (orbitRel.Quotient G X) = coveringDim X := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  exact coveringDim_orbitRel_quotient_eq_of_finite_orbits fun x => finite_range fun g : G => g • x

end TopComb
