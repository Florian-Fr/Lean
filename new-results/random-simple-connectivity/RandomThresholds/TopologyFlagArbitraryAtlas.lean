import RandomThresholds.TopologyFlagBoundedChooser

/-! The exclusion argument needs only the actual atlas bounds and
the near-surface support inequalities, not a particular chosen atlas. -/
namespace RandomThresholds
open Finset PlanarEnumeration Pruning TriComplex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n)) (S : Finset (FlagQFace G P))
noncomputable local instance flagArbFace : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
noncomputable local instance flagArbEdge : Fintype (FlagSupportEdge G P S) := Fintype.ofFinite _
noncomputable local instance flagArbVertex : Fintype ((FlagQX G P).SupportVertex (↑S : Set (FlagQFace G P))) := Fintype.ofFinite _
variable (T : LiteralSphereAtlas (fun f : (↑S : Set (FlagQFace G P))=>flagLiftFaceTest G P f.val))
variable {R : ℕ}
noncomputable local instance flagArbIndex : Fintype T.Index := @Fintype.ofFinite _ T.finiteIndex
noncomputable local instance flagArbAtlasVertex : ∀ i,Fintype (T.Vertex i) := fun i=>@Fintype.ofFinite _ (T.finiteVertex i)
noncomputable local instance flagArbIndexEq : DecidableEq T.Index := Classical.decEq _
noncomputable local instance flagArbOrder : LinearOrder (Sigma T.Vertex) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

theorem flag_arbitrary_atlas_index_bound
    (hR : 1≤R) (j : ℕ) (hj : j≤R)
    (hχ : (FlagSupport G P S).normalizedChi≤2) (hd : (FlagSupport G P S).freeEdges.card≤j)
    (hV : T.vertexCount _≤flagSupportQ G P S+21200*nearSurfaceRoleBound (flagSupportQ G P S) R)
    (hLost : Nat.card T.lost≤1800*nearSurfaceRoleBound (flagSupportQ G P S) R) :
    Nat.card T.Index≤126000*nearSurfaceRoleBound (flagSupportQ G P S) R := by
  have hE := T.sphere_atlas_euler _
  have hA := T.auxCount_bound _
  have hF := flag_support_face_lower G P S j hχ hd
  have hc : Nat.card (↑S : Set (FlagQFace G P))=S.card := by simp
  rw [hc] at hA
  have hT : R≤nearSurfaceRoleBound (flagSupportQ G P S) R := by unfold nearSurfaceRoleBound; omega
  have hPos : 1≤nearSurfaceRoleBound (flagSupportQ G P S) R := hR.trans hT
  omega

theorem flag_arbitrary_atlas_bounded_code_chooser
    (hR : 1≤R) (j : ℕ) (hj : j≤R)
    (hχ : (FlagSupport G P S).normalizedChi≤2) (hd : (FlagSupport G P S).freeEdges.card≤j)
    (hV : T.vertexCount _≤flagSupportQ G P S+21200*nearSurfaceRoleBound (flagSupportQ G P S) R)
    (hLost : Nat.card T.lost≤1800*nearSurfaceRoleBound (flagSupportQ G P S) R)
    (hA : T.auxCount _≤78000*nearSurfaceRoleBound (flagSupportQ G P S) R)
    (hRange : T.labelRange _=↑(flagTestLabels G P S))
    (D : ℕ) (hD : 126000*nearSurfaceRoleBound (flagSupportQ G P S) R≤D)
    (hChoose : ∀ (r : T.Index→Finset (Sigma T.Vertex))
      (trees : T.Index→BlockTree (Sigma T.Vertex)),
      (∀ i,Represents (literalSheet _ T i) (r i) (trees i)) →
      ∃ M : Finset (T.Index×Finset (Sigma T.Vertex)),
        (∀ p∈M,p.2∈literalSheet _ T p.1 ∧ p.2.card=3) ∧
        (∀ i,LeavesHit (sheetMarks M i) (trees i)) ∧ M.card≤D) :
    ∃ A : BoundedMarkedAtlas (flagSupportQ G P S) (flagTestLabels G P S).card D,
    ∃ l : Fin (flagTestLabels G P S).card→Fin n,univ.image l=flagTestLabels G P S ∧
      boundedMarkedTriangles A l=literalTestSupport (fun f : (↑S : Set (FlagQFace G P))=>flagLiftFaceTest G P f.val) := by
  have hqW : flagSupportQ G P S≤(flagTestLabels G P S).card := by
    change ((FlagQX G P).supportLabels (↑S : Set (FlagQFace G P))).card≤_
    rw [← flagTestLabels_projected G P S]
    exact card_image_le
  exact literal_bounded_marked_atlas_chooser _ T (flagTestLabels G P S)
    hRange (flag_lift_test_three G P S) (flagSupportQ G P S) D hChoose
    (by have h := flag_arbitrary_atlas_index_bound G P S T hR j hj hχ hd hV hLost; omega)
    (by omega) (by omega) (by omega)

end
end RandomThresholds
