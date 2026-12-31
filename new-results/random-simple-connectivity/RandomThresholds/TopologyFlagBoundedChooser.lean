import RandomThresholds.TopologyFlagBoundedCatalogue
import RandomThresholds.TopologyLiteralBoundedChooser

/-! Actual flag support: exact old lift labels and sharp bounded
marked catalogue from safe atlas, with explicit sheet bound. -/
namespace RandomThresholds
open Finset PlanarEnumeration Pruning TriComplex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n)) (S : Finset (FlagQFace G P))
noncomputable local instance flagChooserFace : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
noncomputable local instance flagChooserEdge : Fintype (FlagSupportEdge G P S) := Fintype.ofFinite _
noncomputable local instance flagChooserVertex : Fintype ((FlagQX G P).SupportVertex (↑S : Set (FlagQFace G P))) := Fintype.ofFinite _

variable {R : ℕ} (U : FlagSafeAtlasWitness G P S R)
noncomputable local instance flagChooserAtlasIndex : Fintype U.atlas.Index := @Fintype.ofFinite _ U.atlas.finiteIndex
noncomputable local instance flagChooserAtlasVertex : ∀ i,Fintype (U.atlas.Vertex i) := fun i=>@Fintype.ofFinite _ (U.atlas.finiteVertex i)
noncomputable local instance flagChooserAtlasIndexEq : DecidableEq U.atlas.Index := Classical.decEq _
noncomputable local instance flagChooserAtlasOrder : LinearOrder (Sigma U.atlas.Vertex) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

theorem FlagSafeAtlasWitness.bounded_marked_code_chooser
    (hR : 1≤R) (j : ℕ) (hj : j≤R)
    (hχ : (FlagSupport G P S).normalizedChi≤2)
    (hd : (FlagSupport G P S).freeEdges.card≤j)
    (D : ℕ) (hD : 126000*nearSurfaceRoleBound (flagSupportQ G P S) R≤D)
    (hChoose : ∀ (r : U.atlas.Index→Finset (Sigma U.atlas.Vertex))
      (trees : U.atlas.Index→BlockTree (Sigma U.atlas.Vertex)),
      (∀ i,Represents (literalSheet _ U.atlas i) (r i) (trees i)) →
      ∃ M : Finset (U.atlas.Index×Finset (Sigma U.atlas.Vertex)),
        (∀ p∈M,p.2∈literalSheet _ U.atlas p.1 ∧ p.2.card=3) ∧
        (∀ i,LeavesHit (sheetMarks M i) (trees i)) ∧ M.card≤D) :
    ∃ A : BoundedMarkedAtlas (flagSupportQ G P S) (flagTestLabels G P S).card
      D,
    ∃ l : Fin (flagTestLabels G P S).card→Fin n,univ.image l=flagTestLabels G P S ∧
      boundedMarkedTriangles A l=literalTestSupport (fun f : (↑S : Set (FlagQFace G P))=>flagLiftFaceTest G P f.val) := by
  have hV := U.vertex_bound
  have hL := U.lost_bound
  have hA := U.aux_bound
  have hqW : flagSupportQ G P S≤(flagTestLabels G P S).card := by
    change ((FlagQX G P).supportLabels (↑S : Set (FlagQFace G P))).card≤_
    rw [← flagTestLabels_projected G P S]
    exact card_image_le
  exact literal_bounded_marked_atlas_chooser _ U.atlas (flagTestLabels G P S)
    U.label_range (flag_lift_test_three G P S) (flagSupportQ G P S) D hChoose
    (by have h := U.index_bound G P S hR j hj hχ hd; omega)
    (by omega) (by omega) (by omega)


end
end RandomThresholds
