module

public import TopComb.GCW.OrbitLabels

/-!
# Projection induces isomorphisms on the cellular chain groups

For an attachment from A to B, identify the homology of (B,A) with the
homology of its parametrized disk family. Under this identification the
projection onto orbits is the map of the label spaces. It is an isomorphism
in the dimension of the cells for open path-connected normal subgroups.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology

namespace TopComb

attribute [local instance] OrbitProjection.continuousSMul

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {A B : Set X} {n : ℕ} (N : Subgroup G) [N.Normal] [DiscreteTopology (G ⧸ N)]

namespace OrbitProjection

variable (B) in
/-- The projection restricted to a subset. -/
def projectSet : C(B, proj N '' B) :=
  ⟨fun x ↦ ⟨proj N x, x, x.2, rfl⟩, (continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _⟩

/-- Projection of the pair B relative to A. -/
def onPair (h : A ⊆ B) :
    TopPair.ofInclusion (X := TopCat.of X) h ⟶
      TopPair.ofInclusion (X := TopCat.of (MulAction.orbitRel.Quotient N X))
        (image_mono (f := proj N) h) :=
  TopPair.ofInclusionMap _ _ (projectSet (N := N) (B := B)) (fun x hx ↦ ⟨x.1, hx, rfl⟩)

end OrbitProjection

namespace GCellAttachment

open OrbitProjection

variable (c : GCellAttachment.{0, 0, 0} G A B n)

/-- The characteristic maps, with the target pair expressed as an inclusion. -/
def characteristic : DiskFamily.pair c.Labels n ⟶
    TopPair.ofInclusion (X := TopCat.of X) c.subset :=
  c.chartMap ≫ (TopPair.ofSubsetPreimageValIso (X := TopCat.of X) c.subset).hom

theorem characteristic_projection :
    c.characteristic ≫ onPair N c.subset =
      DiskFamily.map (c.orbitLabels N) n ≫ (c.orbitAttachment N).characteristic := by
  apply TopPair.hom_ext_of_fst
  unfold characteristic onPair
  erw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp,
    TopPair.Hom.fst_comp, TopPair.ofInclusionMap_fst,
    TopPair.ofSubsetPreimageValIso_hom_fst, TopPair.ofSubsetPreimageValIso_hom_fst]
  apply TopCat.ext
  intro p
  exact Subtype.ext (c.orbitLabels_chart N p.1 p.2).symm

variable {C : Type 1} [Category.{0} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

theorem characteristic_isIso (hA : IsClosed A) (i : ℕ) :
    IsIso (TopPair.singularHomologyMap c.characteristic R i) := by
  have := c.chartMap_isIso R hA i
  erw [characteristic, TopPair.singularHomologyMap_comp]
  exact IsIso.comp_isIso' this (TopPair.singularHomologyMapIso R
    (TopPair.ofSubsetPreimageValIso (X := TopCat.of X) c.subset) i).isIso_hom

include c in
/-- The quotient by an open path-connected normal subgroup induces an
isomorphism on relative homology in the dimension of the cells. -/
theorem orbit_isIso [PathConnectedSpace N] (hA : IsClosed A) :
    IsIso (TopPair.singularHomologyMap (onPair N c.subset) R n) := by
  have := c.characteristic_isIso R hA n
  have := (c.orbitAttachment N).characteristic_isIso R (isClosed_image N c.smul_mem_base hA) n
  have := c.orbitLabels_discrete N
  have := DiskFamily.map_isIso R (c.orbitLabels N) (c.orbitLabels_surjective N)
    (c.orbitLabels_joined N) n
  apply (isIso_comp_left_iff (TopPair.singularHomologyMap c.characteristic R n) _).1
  rw [← TopPair.singularHomologyMap_comp, c.characteristic_projection N, TopPair.singularHomologyMap_comp]
  infer_instance

end GCellAttachment

end TopComb
