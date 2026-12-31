import RandomThresholds.TopologyFlagSafeAtlas
import RandomThresholds.TopologyLiteralProtectedMarks

/-! Actual protected markings for a safe flag atlas, with exact
degree-two old face identities exposed to clean-leaf surgery. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
open Finset Classical TriComplex AbstractSimplicialComplex
open PlanarEnumeration PreAbstractSimplicialComplex
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n)) (S : Finset (FlagQFace G P))
variable (T : LiteralSphereAtlas (fun a : (↑S : Set (FlagQFace G P)) => flagLiftFaceTest G P a.val))
noncomputable local instance flagProtectIndex : Fintype T.Index := @Fintype.ofFinite _ T.finiteIndex
noncomputable local instance flagProtectVertex : ∀ i,Fintype (T.Vertex i) := fun i=>@Fintype.ofFinite _ (T.finiteVertex i)
noncomputable local instance flagProtectEdge : ∀ i,Fintype (T.Edge i) := fun i=>@Fintype.ofFinite _ (T.finiteEdge i)
noncomputable local instance flagProtectFace : ∀ i,Fintype (T.Face i) := fun i=>@Fintype.ofFinite _ (T.finiteFace i)
noncomputable local instance flagProtectIndexEq : DecidableEq T.Index := Classical.decEq _
noncomputable local instance flagProtectOrder : LinearOrder (Sigma T.Vertex) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
noncomputable local instance flagProtectFaces : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _

variable (hRange : T.labelRange _=↑(flagTestLabels G P S))

include hRange in
/-- In the actual flag atlas choose the protected marks, whose
remaining clean leaves can be marked individually by the exact
allMarkedLeaves construction. -/
theorem flagLiteral_protected_marks (R : ℕ)
    (hV : T.vertexCount _≤flagSupportQ G P S+21200*nearSurfaceRoleBound (flagSupportQ G P S) R)
    (hAux : T.auxCount _≤78000*nearSurfaceRoleBound (flagSupportQ G P S) R)
    (hLost : Nat.card T.lost≤1800*nearSurfaceRoleBound (flagSupportQ G P S) R) :
    ∃ M : Finset (T.Index×Finset (Sigma T.Vertex)),
      literalAux _ T⊆M ∧
      (∀ jf∈M,jf.2∈literalSheet _ T jf.1 ∧ jf.2.card=3) ∧
      (∀ i,CleanLeafRoles (FlagQK G P) (literalSheet _ T i)
        (sheetMarks M i) (fun v=>literalProjectedLabel _ T P.classLabel (i,v))) ∧
      (∀ iv∈sheetVertices (literalSheet _ T),
        literalProjectedLabel _ T P.classLabel iv∈literalProtectedLabels _ T (FlagQK G P)
          (fun f : (↑S : Set (FlagQFace G P))=>f.val) →
        ∃ f∈sheetMarks M iv.1,f∈literalSheet _ T iv.1 ∧ f.card=3 ∧ iv.2∈f) ∧
      M.card≤126000*nearSurfaceRoleBound (flagSupportQ G P S) R := by
  obtain ⟨M,hAuxM,hOrig,hRole,hProt,hBudget⟩ := literalAtlas_protectedMarks _ T (FlagQK G P)
    P.classLabel (fun a : (↑S : Set (FlagQFace G P))=>a.val)
    (fun a=>flagLiftFaceTest_projection G P a.val)
  have hR := flagLiteral_projected_distinct_roles G P S T hRange
  have hVC := literalSheet_vertexCount _ T
  have hAC := literalSheet_auxCount _ T
  change ((sheetVertices (literalSheet _ T)).image (literalProjectedLabel _ T P.classLabel)).card =
    flagSupportQ G P S at hR
  exact ⟨M,hAuxM,hOrig,hRole,hProt,by omega⟩

/-- Exact original face identity of any unmarked chart triangle,
with the actual safe degree-two sides needed by the strict-minimum
closed support replacement. -/
theorem flagLiteral_safe_unmarked_origin
    (hSafe : ∀ i f a,T.original i f=some a→∀ j,
      (FlagSupport G P S).degree ((FlagSupport G P S).boundary a j).1=2)
    (i : T.Index) (g : Finset (Sigma T.Vertex)) (hg : g∈literalSheet _ T i)
    (hc : g.card=3) (hn : (i,g)∉literalAux _ T) :
    ∃ a : (↑S : Set (FlagQFace G P)),
      g.image (fun v=>literalProjectedLabel _ T P.classLabel (i,v)) =
        originalTriangleTest (FlagQK G P) a.val ∧
      ∀ j,(FlagSupport G P S).degree ((FlagSupport G P S).boundary a j).1=2 := by
  classical
  obtain ⟨f,a,rfl,he⟩ := dependentSheet_unmarked T.cells T.original i g hg hc hn
  refine ⟨a,?_,hSafe i f a he⟩
  have h := (dependentSheetFace_image T.cells T.lab i f).trans (T.good i f a he)
  change ((dependentSheetFace T.cells i f).image (P.classLabel ∘ fun v=>literalLabel _ T (i,v)))=_
  rw [← Finset.image_image]
  rw [h]
  exact flagLiftFaceTest_projection G P a.val

end RandomThresholds
