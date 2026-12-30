module

public import TopComb.PosetTowers.Comparison

/-!
# Projective implicit representations of persistence modules

Theorem 22 of arXiv:2505.08755 for arbitrary chain complex segments of
persistence modules. The comparison is a natural isomorphism induced by the
augmentations, as in Remark 19.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules
open scoped Classical

universe u

namespace TopComb.PosetTowers

variable {P : Type u} [Preorder P] {k : Type} [Field k]

variable {S T : Segment P k} {F : Lifts S}

/-- A projective implicit representation of the homology of `S`,
Definition 18 of arXiv:2505.08755. -/
structure IsPiRep (S T : Segment P k) : Prop where
  right : Nonempty (Grading T.R)
  middle : Nonempty (Grading T.C)
  left : Nonempty (Grading T.L)
  homology : Nonempty (T.homology ≅ S.homology)

/-- A map of chain complex segments together with a homology isomorphism
induced by the middle map on cycles, as in Remark 19 of arXiv:2505.08755. -/
structure Comparison (S T : Segment P k) where
  /-- Map on right terms. -/
  right : T.R ⟶ S.R
  /-- Map on middle terms. -/
  middle : T.C ⟶ S.C
  /-- Map on left terms. -/
  left : T.L ⟶ S.L
  right_comm : ∀ s x, (middle.app s).hom ((T.d.app s).hom x) =
    (S.d.app s).hom ((right.app s).hom x)
  left_comm : ∀ s x, (S.e.app s).hom ((middle.app s).hom x) =
    (left.app s).hom ((T.e.app s).hom x)
  /-- Map on cycles. -/
  onCycles : T.cycles ⟶ S.cycles
  cycle_val : ∀ s x, ((onCycles.app s).hom x).val = (middle.app s).hom x.val
  /-- Induced isomorphism. -/
  iso : T.homology ≅ S.homology
  induced : ∀ s x, (iso.hom.app s).hom ((T.π.app s).hom x) =
    (S.π.app s).hom ((onCycles.app s).hom x)

namespace Correction

variable (D : Correction F)

/-- Homology isomorphism induced by the projection in Proposition 21. -/
def homologyIso : D.segment.homology ≅ S.homology :=
  cokerIso D.projection_exact (projection_onto F)

/-- The comparison of Remark 19 for diagram (16) in arXiv:2505.08755. -/
def comparison : Comparison S D.segment where
  right := fst _ _ ≫ F.U.α
  middle := F.project
  left := F.W.α
  right_comm := D.upper_comm
  left_comm := F.project_lower
  onCycles := F.cycleProjection
  cycle_val := F.cycleProjection_val
  iso := D.homologyIso
  induced := fun _ _ => rfl

/-- Theorem 22 of arXiv:2505.08755 for arbitrary admissible data in (9).
In characteristic two `Lifts.lower_eq_row` gives the row of (16) as printed. -/
theorem isPiRep : IsPiRep S D.segment :=
  ⟨⟨F.U.graded.sum (F.V.rel.sum F.W.syz)⟩, ⟨F.V.graded.sum F.W.rel⟩,
    ⟨F.W.graded⟩, ⟨D.homologyIso⟩⟩

end Correction

/-- A finite segment on a finite poset determines the projective data,
including the lifts and the correction. -/
def Segment.blocks (S : Segment P k) [Finite P] (hR : IsPointwiseFinite S.R)
    (hC : IsPointwiseFinite S.C) (hL : IsPointwiseFinite S.L) :
    Correction (Lifts.ofFinite (S := S) hR hC hL) :=
  Classical.choice (Lifts.correction _)

/-- The projective implicit representation of any pointwise finite diagram
on a finite poset, with no choice of resolutions required as a hypothesis. -/
theorem Segment.exists_piRep (S : Segment P k) [Finite P] (hR : IsPointwiseFinite S.R)
    (hC : IsPointwiseFinite S.C) (hL : IsPointwiseFinite S.L) :
    ∃ T, IsPiRep S T ∧ Nonempty (Comparison S T) :=
  let D := S.blocks hR hC hL
  ⟨D.segment, D.isPiRep, ⟨D.comparison⟩⟩

end TopComb.PosetTowers
